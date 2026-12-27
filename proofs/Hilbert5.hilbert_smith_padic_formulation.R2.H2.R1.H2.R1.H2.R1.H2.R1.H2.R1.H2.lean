import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.Cubical.GridPair
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker

namespace BasedComplex

variable {C D : Cubical.BasedComplex}

def Hom.subNull (f : BasedComplex.Hom C D) (h : Matrix D.X C.X ℚ) (hh : BasedComplex.HasDeg C D 1 h) : BasedComplex.Hom C D where
  f := f.f - (D.d * h + h * C.d)
  deg0 := f.deg0.sub (((D.d_hasDeg.mul hh).of_eq (by ring)).add ((hh.mul C.d_hasDeg).of_eq
    (by ring)))
  comm := by
    rw [Matrix.mul_sub, Matrix.sub_mul, f.comm, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_assoc, D.d_d, Matrix.zero_mul, Matrix.mul_assoc h, C.d_d, Matrix.mul_zero,
      Matrix.mul_assoc]
    abel

def Htpy.subNull (f : BasedComplex.Hom C D) (h : Matrix D.X C.X ℚ) (hh : BasedComplex.HasDeg C D 1 h) :
    BasedComplex.Htpy f (f.subNull h hh) :=
  ⟨h, hh, by simp [BasedComplex.Hom.subNull]⟩

section Interval

variable (m : ℕ)

def interval.symMat : Matrix (BasedComplex.interval (m + 1)).X (BasedComplex.interval (m + 1)).X ℚ :=
  Matrix.of fun σ τ ↦ match σ, τ with
    | .inl v, .inr e => (if v = e.castSucc then 1 / 2 else 0) + if v = e.succ then 1 / 2 else 0
    | .inr e, .inl v => (if v = e.succ then 1 / 2 else 0) + if v = e.castSucc then 1 / 2 else 0
    | _, _ => 0

def interval.halfFlipFull : Matrix (BasedComplex.interval (m + 1)).X (BasedComplex.interval (m + 1)).X ℚ :=
  Matrix.of fun σ τ ↦ match σ, τ with
    | .inr e, .inr e' => if e = e' then -(1 / 2) else 0
    | _, _ => 0

def interval.halfFlip : Matrix (BasedComplex.interval (m + 1)).X (BasedComplex.interval.rel m).X ℚ :=
  (BasedComplex.interval.halfFlipFull m).submatrix id Subtype.val

theorem interval.halfFlip_hasDeg :
    BasedComplex.HasDeg ((BasedComplex.interval.rel m).dual 1 (BasedComplex.interval.dimLE_rel m)) (BasedComplex.interval (m + 1)) 1
      (BasedComplex.interval.halfFlip m) := by
  rintro σ ⟨τ, hτ⟩ h
  rcases σ with v | e <;> rcases τ with w | f <;>
    simp [BasedComplex.interval.halfFlip, BasedComplex.interval.halfFlipFull] at h
  subst h; rfl

theorem interval.capRel_sub_symMat :
    (BasedComplex.interval.capRel m).f - (BasedComplex.interval.symMat m).submatrix id Subtype.val =
      (BasedComplex.interval (m + 1)).d * BasedComplex.interval.halfFlip m +
        BasedComplex.interval.halfFlip m * ((BasedComplex.interval.rel m).dual 1 (BasedComplex.interval.dimLE_rel m)).d := by
  ext σ ⟨τ, hτ⟩
  rw [Matrix.sub_apply, Matrix.add_apply, restrict_dual_d dimLE_oneDim, BasedComplex.interval.halfFlip,
    mul_submatrix_apply (P := fun σ ↦ ¬BasedComplex.interval.IsEnd m σ)]
  · change _ = ((BasedComplex.interval (m + 1)).d * BasedComplex.interval.halfFlipFull m) σ τ + _
    rw [BasedComplex.interval.capRel_f]
    rcases σ with v | e <;> rcases τ with w | f <;>
      simp [mul_apply, Fintype.sum_sum_type, BasedComplex.interval.symMat, BasedComplex.interval.halfFlipFull, BasedComplex.sgn,
        diagonal_apply]
    all_goals split_ifs <;> simp_all <;> norm_num
  · intro κ hκ
    rcases κ with w | f
    · simp [BasedComplex.interval.halfFlipFull] at hκ
    · simp [BasedComplex.interval.IsEnd]

def interval.symCapRel : BasedComplex.Hom ((BasedComplex.interval.rel m).dual 1 (BasedComplex.interval.dimLE_rel m)) (BasedComplex.interval (m + 1)) :=
  (BasedComplex.interval.capRel m).subNull (BasedComplex.interval.halfFlip m) (BasedComplex.interval.halfFlip_hasDeg m)

theorem interval.symCapRel_f :
    (BasedComplex.interval.symCapRel m).f = (BasedComplex.interval.symMat m).submatrix id Subtype.val := by
  rw [BasedComplex.interval.symCapRel, BasedComplex.Hom.subNull]
  change (BasedComplex.interval.capRel m).f - _ = _
  rw [← BasedComplex.interval.capRel_sub_symMat, sub_sub_cancel]

def interval.symRelDuality :
    BasedComplex.HtpyEquiv ((BasedComplex.interval.rel m).dual 1 (BasedComplex.interval.dimLE_rel m)) (BasedComplex.interval (m + 1)) :=
  (BasedComplex.interval.relDuality m).ofHtpy (BasedComplex.Htpy.subNull _ _ (BasedComplex.interval.halfFlip_hasDeg m))

theorem interval.symRelDuality_hom : (BasedComplex.interval.symRelDuality m).hom = BasedComplex.interval.symCapRel m := rfl

theorem interval.symRelDuality_inv : (BasedComplex.interval.symRelDuality m).inv = BasedComplex.interval.g m := rfl

def interval.symAbsDuality :
    BasedComplex.HtpyEquiv ((BasedComplex.interval (m + 1)).dual 1 dimLE_oneDim) (BasedComplex.interval.rel m) :=
  (BasedComplex.interval.symRelDuality m).transpose (BasedComplex.interval.dimLE_rel m) dimLE_oneDim

theorem interval.symAbsDuality_hom_f (σ : (BasedComplex.interval.rel m).X) (τ : (BasedComplex.interval (m + 1)).X) :
    (BasedComplex.interval.symAbsDuality m).hom.f σ τ = BasedComplex.interval.symMat m τ σ.1 := by
  rw [BasedComplex.interval.symAbsDuality, BasedComplex.HtpyEquiv.transpose_hom, transpose_f_apply,
    BasedComplex.interval.symRelDuality_hom, BasedComplex.interval.symCapRel_f]
  norm_num

end Interval

theorem circle.duality_arc (m M : ℕ) [NeZero M] (a : Fin M) (h : m + 1 < M)
    (x y : (BasedComplex.interval (m + 1)).X) :
    (BasedComplex.circle.duality M).hom.f ((BasedComplex.circle.arc M a (m + 1) h).toFun x)
      ((BasedComplex.circle.arc M a (m + 1) h).toFun y) = BasedComplex.interval.symMat m x y := by
  have e₁ : ∀ (j : Fin (m + 2)) (i : Fin (m + 1)), a + Fin.castLE (by omega) j =
      a + Fin.castLE (by omega) i ↔ j = i.castSucc := fun j i ↦ by
    rw [add_right_inj, Fin.ext_iff, Fin.ext_iff]; simp
  have e₂ : ∀ (j : Fin (m + 2)) (i : Fin (m + 1)), a + Fin.castLE (by omega) j =
      a + Fin.castLE (by omega) i + 1 ↔ j = i.succ := fun j i ↦ by
    rw [add_assoc, add_right_inj, Fin.ext_iff, Fin.ext_iff, fin_val_add_one,
      if_pos (by simp; omega)]
    simp
  rw [BasedComplex.circle.duality_hom]
  simp only [BasedComplex.sym, BasedComplex.Hom.smul, BasedComplex.Hom.add, Matrix.smul_apply, Matrix.add_apply, transpose_f_apply, smul_eq_mul]
  rcases x with j | i <;> rcases y with j' | i'
  · simp [BasedComplex.oneDim.cap_f, BasedComplex.interval.symMat, BasedComplex.circle.arc, BasedComplex.oneDimEmb]
  · simp only [BasedComplex.circle.arc, BasedComplex.oneDimEmb, Sum.map_inl, Sum.map_inr, BasedComplex.oneDim.cap_f, id, BasedComplex.circle.z,
      Sum.elim_inr, Pi.one_apply, BasedComplex.interval.symMat, of_apply, e₁, e₂]
    split_ifs <;> norm_num
  · simp only [BasedComplex.circle.arc, BasedComplex.oneDimEmb, Sum.map_inl, Sum.map_inr, BasedComplex.oneDim.cap_f, id, BasedComplex.circle.z,
      Sum.elim_inr, Pi.one_apply, BasedComplex.interval.symMat, of_apply, e₁, e₂]
    split_ifs <;> norm_num
  · simp [BasedComplex.oneDim.cap_f, BasedComplex.interval.symMat, BasedComplex.circle.arc, BasedComplex.oneDimEmb]

section Cube

variable (m n : ℕ)

def cube.symRelDuality : BasedComplex.HtpyEquiv ((BasedComplex.cubeRel m n).dual n (BasedComplex.cubeRel.dimLE m n)) (BasedComplex.cube (m + 1) n) :=
  BasedComplex.HtpyEquiv.dualProd n _ fun _ ↦ BasedComplex.interval.symRelDuality m

def cube.symAbsDuality : BasedComplex.HtpyEquiv ((BasedComplex.cube (m + 1) n).dual n (BasedComplex.cube.dimLE n (m + 1))) (BasedComplex.cubeRel m n) :=
  BasedComplex.HtpyEquiv.dualProd n _ fun _ ↦ BasedComplex.interval.symAbsDuality m

end Cube

end BasedComplex

end HSFormal.Cubical

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.PinchFlag
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker

namespace BasedComplex

variable {C C' D D' E : Cubical.BasedComplex}

structure CellIso (C D : Cubical.BasedComplex) where
  toEquiv : C.X ≃ D.X
  deg_eq : ∀ σ, D.deg (toEquiv σ) = C.deg σ
  d_eq : ∀ σ τ, D.d (toEquiv σ) (toEquiv τ) = C.d σ τ

namespace CellIso

def refl (C : Cubical.BasedComplex) : CellIso C C := ⟨Equiv.refl _, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

def symm (e : CellIso C D) : CellIso D C where
  toEquiv := e.toEquiv.symm
  deg_eq σ := by rw [← e.deg_eq, Equiv.apply_symm_apply]
  d_eq σ τ := by rw [← e.d_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def trans (e : CellIso C D) (e' : CellIso D E) : CellIso C E where
  toEquiv := e.toEquiv.trans e'.toEquiv
  deg_eq σ := by simp [e'.deg_eq, e.deg_eq]
  d_eq σ τ := by simp [e'.d_eq, e.d_eq]

@[simp] theorem trans_apply (e : CellIso C D) (e' : CellIso D E) (σ : C.X) :
    (e.trans e').toEquiv σ = e'.toEquiv (e.toEquiv σ) := rfl

@[simp] theorem symm_apply_apply (e : CellIso C D) (σ : C.X) :
    e.symm.toEquiv (e.toEquiv σ) = σ := e.toEquiv.symm_apply_apply σ

@[simp] theorem apply_symm_apply (e : CellIso C D) (σ : D.X) :
    e.toEquiv (e.symm.toEquiv σ) = σ := e.toEquiv.apply_symm_apply σ

theorem sgn_eq (e : CellIso C D) (σ τ : C.X) :
    D.sgn (e.toEquiv σ) (e.toEquiv τ) = C.sgn σ τ := by
  simp [BasedComplex.sgn, diagonal_apply, e.toEquiv.injective.eq_iff, e.deg_eq]

def mat (e : CellIso C D) : Matrix D.X C.X ℚ :=
  Matrix.of fun ρ σ ↦ if ρ = e.toEquiv σ then 1 else 0

theorem mat_mul_apply {Z : Type*} (e : CellIso C D) (M : Matrix C.X Z ℚ) (ρ : D.X) (z : Z) :
    (e.mat * M) ρ z = M (e.symm.toEquiv ρ) z := by
  rw [mul_apply, Finset.sum_eq_single (e.symm.toEquiv ρ)]
  · simp [mat]
  · intro σ _ hσ
    rw [mat, of_apply, if_neg, zero_mul]
    rintro rfl
    exact hσ (e.symm_apply_apply σ).symm
  · simp

theorem mul_mat_apply {Z : Type*} [Fintype Z] (e : CellIso C D) (M : Matrix Z D.X ℚ) (z : Z)
    (σ : C.X) : (M * e.mat) z σ = M z (e.toEquiv σ) := by
  rw [mul_apply, Finset.sum_eq_single (e.toEquiv σ)]
  · simp [mat]
  · intro ρ _ hρ
    rw [mat, of_apply, if_neg hρ, mul_zero]
  · simp

theorem mat_symm_mul_mat (e : CellIso C D) : e.symm.mat * e.mat = 1 := by
  ext σ τ
  rw [mat_mul_apply]
  change (if e.toEquiv σ = e.toEquiv τ then (1 : ℚ) else 0) = _
  simp [one_apply, e.toEquiv.injective.eq_iff]

theorem mat_mul_mat_symm (e : CellIso C D) : e.mat * e.symm.mat = 1 := by
  ext σ τ
  rw [mat_mul_apply]
  change (if e.symm.toEquiv σ = e.symm.toEquiv τ then (1 : ℚ) else 0) = _
  simp [one_apply, e.symm.toEquiv.injective.eq_iff]

theorem mat_hasDeg (e : CellIso C D) : BasedComplex.HasDeg C D 0 e.mat := fun ρ σ h ↦ by
  simp only [mat, of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
  subst h
  simp [e.deg_eq]

theorem d_mul_mat (e : CellIso C D) : D.d * e.mat = e.mat * C.d := by
  ext ρ σ
  rw [mul_mat_apply, mat_mul_apply, ← e.d_eq, apply_symm_apply]

def hom (e : CellIso C D) : BasedComplex.Hom C D := ⟨e.mat, e.mat_hasDeg, e.d_mul_mat⟩

def htpyEquiv (e : CellIso C D) : BasedComplex.HtpyEquiv C D :=
  BasedComplex.HtpyEquiv.ofIso e.hom e.symm.mat e.symm.mat_hasDeg e.mat_symm_mul_mat e.mat_mul_mat_symm

@[simp] theorem htpyEquiv_hom_f (e : CellIso C D) : e.htpyEquiv.hom.f = e.mat := rfl

@[simp] theorem htpyEquiv_inv_f (e : CellIso C D) : e.htpyEquiv.inv.f = e.symm.mat := rfl

theorem dimLE {N : ℕ} (e : CellIso C D) (hD : D.DimLE N) : C.DimLE N := fun σ ↦ by
  rw [← e.deg_eq]; exact hD _

def dual {N : ℕ} (e : CellIso C D) (hC : C.DimLE N) (hD : D.DimLE N) :
    CellIso (C.dual N hC) (D.dual N hD) where
  toEquiv := e.toEquiv
  deg_eq σ := by change N - D.deg _ = N - C.deg σ; rw [e.deg_eq]
  d_eq σ τ := by rw [dual_d_apply, dual_d_apply, e.d_eq, e.deg_eq]

@[simp] theorem dual_apply {N : ℕ} (e : CellIso C D) (hC : C.DimLE N) (hD : D.DimLE N)
    (σ : C.X) : (e.dual hC hD).toEquiv σ = e.toEquiv σ := rfl

def tensor (e : CellIso C C') (e' : CellIso D D') : CellIso (C.tensor D) (C'.tensor D') where
  toEquiv := e.toEquiv.prodCongr e'.toEquiv
  deg_eq p := by simp [e.deg_eq, e'.deg_eq]
  d_eq := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    change (C'.d ⊗ₖ (1 : Matrix D'.X D'.X ℚ) + C'.sgn ⊗ₖ D'.d) (e.toEquiv a, e'.toEquiv b)
      (e.toEquiv c, e'.toEquiv d) = (C.d ⊗ₖ (1 : Matrix D.X D.X ℚ) + C.sgn ⊗ₖ D.d) (a, b) (c, d)
    simp only [Matrix.add_apply, kronecker_apply, e.d_eq, e'.d_eq, e.sgn_eq, one_apply,
      e'.toEquiv.injective.eq_iff]

@[simp] theorem tensor_apply (e : CellIso C C') (e' : CellIso D D') (p : C.X × D.X) :
    (e.tensor e').toEquiv p = (e.toEquiv p.1, e'.toEquiv p.2) := rfl

end CellIso

def HtpyEquiv.transport {N : ℕ} {hC : C.DimLE N} (f : BasedComplex.HtpyEquiv (C.dual N hC) D)
    (eC : CellIso C C') (eD : CellIso D D') (hC' : C'.DimLE N) :
    BasedComplex.HtpyEquiv (C'.dual N hC') D' :=
  ((eC.symm.dual hC' hC).htpyEquiv.trans f).trans eD.htpyEquiv

theorem HtpyEquiv.transport_hom_f_apply {N : ℕ} {hC : C.DimLE N} (f : BasedComplex.HtpyEquiv (C.dual N hC) D)
    (eC : CellIso C C') (eD : CellIso D D') (hC' : C'.DimLE N) (σ : D.X) (τ : C.X) :
    (f.transport eC eD hC').hom.f (eD.toEquiv σ) (eC.toEquiv τ) = f.hom.f σ τ := by
  change (eD.mat * (f.hom.f * (eC.symm.dual hC' hC).mat)) _ _ = _
  rw [CellIso.mat_mul_apply, CellIso.mul_mat_apply, CellIso.symm_apply_apply,
    CellIso.dual_apply, CellIso.symm_apply_apply]

structure CellInj (C D : Cubical.BasedComplex) where
  toFun : C.X → D.X
  inj : Function.Injective toFun
  deg_eq : ∀ σ, D.deg (toFun σ) = C.deg σ
  d_eq : ∀ σ τ, D.d (toFun σ) (toFun τ) = C.d σ τ

namespace CellInj

def id (C : Cubical.BasedComplex) : CellInj C C := ⟨_root_.id, Function.injective_id, fun _ ↦ rfl,
  fun _ _ ↦ rfl⟩

def comp (f : CellInj D E) (g : CellInj C D) : CellInj C E where
  toFun := f.toFun ∘ g.toFun
  inj := f.inj.comp g.inj
  deg_eq σ := by simp [f.deg_eq, g.deg_eq]
  d_eq σ τ := by simp [f.d_eq, g.d_eq]

def ofEmb (e : BasedComplex.CellEmbedding C D) : CellInj C D := ⟨e.toFun, e.inj, e.deg_eq, e.d_eq⟩

def subtype (P : C.X → Prop) [DecidablePred P] (hP : C.IsLocallyClosed P) :
    CellInj (C.restrict P hP) C := ⟨Subtype.val, Subtype.val_injective, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem sgn_eq (f : CellInj C D) (σ τ : C.X) : D.sgn (f.toFun σ) (f.toFun τ) = C.sgn σ τ := by
  simp [BasedComplex.sgn, diagonal_apply, f.inj.eq_iff, f.deg_eq]

def tensor (f : CellInj C C') (g : CellInj D D') : CellInj (C.tensor D) (C'.tensor D') where
  toFun := Prod.map f.toFun g.toFun
  inj := f.inj.prodMap g.inj
  deg_eq p := by simp [f.deg_eq, g.deg_eq]
  d_eq := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    change (C'.d ⊗ₖ (1 : Matrix D'.X D'.X ℚ) + C'.sgn ⊗ₖ D'.d) (f.toFun a, g.toFun b)
      (f.toFun c, g.toFun d) = (C.d ⊗ₖ (1 : Matrix D.X D.X ℚ) + C.sgn ⊗ₖ D.d) (a, b) (c, d)
    simp only [Matrix.add_apply, kronecker_apply, f.d_eq, g.d_eq, f.sgn_eq, one_apply, g.inj.eq_iff]

@[simp] theorem tensor_toFun (f : CellInj C C') (g : CellInj D D') (p : C.X × D.X) :
    (f.tensor g).toFun p = (f.toFun p.1, g.toFun p.2) := rfl

def prod : (n : ℕ) → {C D : Fin n → Cubical.BasedComplex} → (∀ i, CellInj (C i) (D i)) →
    CellInj (BasedComplex.prodComplex n C) (BasedComplex.prodComplex n D)
  | 0, _, _, _ => CellInj.id _
  | n + 1, _, _, f => (f 0).tensor (CellInj.prod n fun i ↦ f i.succ)

theorem prod_succ_toFun {n : ℕ} {C D : Fin (n + 1) → Cubical.BasedComplex} (f : ∀ i, CellInj (C i) (D i))
    (p : (BasedComplex.prodComplex (n + 1) C).X) :
    (CellInj.prod (n + 1) f).toFun p = ((f 0).toFun p.1, (CellInj.prod n fun i ↦ f i.succ).toFun p.2) :=
  rfl

theorem coord_prod : (n : ℕ) → {C D : Fin n → Cubical.BasedComplex} → (f : ∀ i, CellInj (C i) (D i)) →
    (p : (BasedComplex.prodComplex n C).X) → (i : Fin n) →
    BasedComplex.coord n ((CellInj.prod n f).toFun p) i = (f i).toFun (BasedComplex.coord n p i)
  | 0, _, _, _, _, i => i.elim0
  | n + 1, _, _, f, p, i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact coord_prod n (fun i ↦ f i.succ) p.2 i

theorem prod_range_iff : (n : ℕ) → {C D : Fin n → Cubical.BasedComplex} → (f : ∀ i, CellInj (C i) (D i)) →
    (σ : (BasedComplex.prodComplex n D).X) →
    (∃ p, (CellInj.prod n f).toFun p = σ) ↔ ∀ i, ∃ x, (f i).toFun x = BasedComplex.coord n σ i
  | 0, _, _, _, _ => ⟨fun _ i ↦ i.elim0, fun _ ↦ ⟨(), rfl⟩⟩
  | n + 1, _, _, f, ⟨σ, σ'⟩ => by
    constructor
    · rintro ⟨⟨τ, τ'⟩, h⟩ i
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      induction i using Fin.cases with
      | zero => exact ⟨τ, h₁⟩
      | succ i => exact (prod_range_iff n (fun i ↦ f i.succ) σ').mp ⟨τ', h₂⟩ i
    · intro h
      obtain ⟨τ, hτ⟩ := h 0
      obtain ⟨τ', hτ'⟩ := (prod_range_iff n (fun i ↦ f i.succ) σ').mpr fun i ↦ h i.succ
      exact ⟨(τ, τ'), Prod.ext hτ hτ'⟩

def toIso (f : CellInj C D) (P : D.X → Prop) [DecidablePred P] (hP : D.IsLocallyClosed P)
    (h : ∀ σ, P σ ↔ ∃ x, f.toFun x = σ) : CellIso C (D.restrict P hP) where
  toEquiv := Equiv.ofBijective (fun x ↦ ⟨f.toFun x, (h _).mpr ⟨x, rfl⟩⟩)
    ⟨fun x y hxy ↦ f.inj (congrArg Subtype.val hxy), fun σ ↦ by
      obtain ⟨x, hx⟩ := (h σ.1).mp σ.2
      exact ⟨x, Subtype.ext hx⟩⟩
  deg_eq x := f.deg_eq x
  d_eq x y := f.d_eq x y

@[simp] theorem toIso_apply_val (f : CellInj C D) (P : D.X → Prop) [DecidablePred P]
    (hP : D.IsLocallyClosed P) (h : ∀ σ, P σ ↔ ∃ x, f.toFun x = σ) (x : C.X) :
    ((f.toIso P hP h).toEquiv x).1 = f.toFun x := rfl

end CellInj

theorem interval.symMat_comm (m : ℕ) (x y : (BasedComplex.interval (m + 1)).X) :
    BasedComplex.interval.symMat m x y = BasedComplex.interval.symMat m y x := by
  rcases x with v | e <;> rcases y with w | f <;> simp [BasedComplex.interval.symMat, add_comm]

section Box

variable (M m : ℕ) [NeZero M] (h : m + 1 < M)

theorem circle.arc_rel_range_iff (a : Fin M) (x : (BasedComplex.circle M).X) :
    (∃ y : (BasedComplex.interval.rel m).X, (BasedComplex.circle.arc M a (m + 1) h).toFun y.1 = x) ↔
      ¬BasedComplex.circle.OffArc M a (m + 1) x := by
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    rcases y with j | i
    · simp only [BasedComplex.interval.IsEnd, not_or] at hy
      change ¬(((a + Fin.castLE _ j - a : Fin M) : ℕ) = 0 ∨
        m + 1 ≤ ((a + Fin.castLE _ j - a : Fin M) : ℕ))
      rw [add_sub_cancel_left, Fin.val_castLE]
      have h1 : (j : ℕ) ≠ 0 := fun h' ↦ hy.1 (congrArg Sum.inl (Fin.ext (by simpa using h')))
      have h2 : (j : ℕ) ≠ m + 1 := fun h' ↦ hy.2 (congrArg Sum.inl (Fin.ext (by simpa using h')))
      have := j.2
      omega
    · change ¬(m + 1 ≤ ((a + Fin.castLE _ i - a : Fin M) : ℕ))
      rw [add_sub_cancel_left, Fin.val_castLE]
      have := i.2
      omega
  · rcases x with v | e
    · intro hv
      change ¬(((v - a : Fin M) : ℕ) = 0 ∨ m + 1 ≤ ((v - a : Fin M) : ℕ)) at hv
      refine ⟨⟨.inl ⟨((v - a : Fin M) : ℕ), by omega⟩, ?_⟩, ?_⟩
      · simp only [BasedComplex.interval.IsEnd, not_or, Sum.inl.injEq, Fin.ext_iff, Fin.val_zero,
          Fin.val_last]
        omega
      · change Sum.inl (a + Fin.castLE _ _) = Sum.inl v
        rw [show Fin.castLE _ _ = v - a from Fin.ext rfl, add_sub_cancel]
    · intro he
      change ¬(m + 1 ≤ ((e - a : Fin M) : ℕ)) at he
      refine ⟨⟨.inr ⟨((e - a : Fin M) : ℕ), by omega⟩, by simp [BasedComplex.interval.IsEnd]⟩, ?_⟩
      change Sum.inr (a + Fin.castLE _ _) = Sum.inr e
      rw [show Fin.castLE _ _ = e - a from Fin.ext rfl, add_sub_cancel]

variable {n : ℕ} (a : Fin n → Fin M)

def torus.boxInj : CellInj (BasedComplex.cube (m + 1) n) (BasedComplex.torus M n) :=
  CellInj.prod n fun i ↦ CellInj.ofEmb (BasedComplex.circle.arc M (a i) (m + 1) h)

def torus.boxRelInj : CellInj (BasedComplex.cubeRel m n) (BasedComplex.torus M n) :=
  CellInj.prod n fun i ↦ (CellInj.ofEmb (BasedComplex.circle.arc M (a i) (m + 1) h)).comp
    (CellInj.subtype _ (BasedComplex.interval.isSub_isEnd m).isLocallyClosed_compl)

theorem torus.boxInj_range_iff (σ : (BasedComplex.torus M n).X) :
    (∃ p, (BasedComplex.torus.boxInj M m h a).toFun p = σ) ↔ BasedComplex.torus.InBox M n a (fun _ ↦ m + 1) σ :=
  (CellInj.prod_range_iff n _ σ).trans
    (forall_congr' fun i ↦ BasedComplex.circle.arc_range_iff M (a i) (m + 1) h _)

theorem torus.boxRelInj_range_iff (σ : (BasedComplex.torus M n).X) :
    (∃ p, (BasedComplex.torus.boxRelInj M m h a).toFun p = σ) ↔ ¬BasedComplex.torus.OffBox M n a (fun _ ↦ m + 1) σ := by
  rw [BasedComplex.torus.boxRelInj, CellInj.prod_range_iff, BasedComplex.torus.OffBox, not_exists]
  exact forall_congr' fun i ↦ BasedComplex.circle.arc_rel_range_iff M m h (a i) _

theorem torus.duality_boxRel_box : (n : ℕ) → (a : Fin n → Fin M) → (x : (BasedComplex.cubeRel m n).X) →
    (y : (BasedComplex.cube (m + 1) n).X) →
    (BasedComplex.torus.duality M n).hom.f ((BasedComplex.torus.boxRelInj M m h a).toFun x)
      ((BasedComplex.torus.boxInj M m h a).toFun y) = (BasedComplex.cube.symAbsDuality m n).hom.f x y
  | 0, _, _, _ => rfl
  | n + 1, a, ⟨x₀, x'⟩, ⟨y₀, y'⟩ => by
    have ih := BasedComplex.torus.duality_boxRel_box n (fun i ↦ a i.succ) x' y'
    change (BasedComplex.torus.duality M (n + 1)).hom.f
        ((BasedComplex.circle.arc M (a 0) (m + 1) h).toFun x₀.1, (BasedComplex.torus.boxRelInj M m h fun i ↦ a i.succ).toFun x')
        ((BasedComplex.circle.arc M (a 0) (m + 1) h).toFun y₀, (BasedComplex.torus.boxInj M m h fun i ↦ a i.succ).toFun y') =
      (((BasedComplex.interval.symAbsDuality m).dualTensor (BasedComplex.cube.symAbsDuality m n)).castDim
        (Nat.add_comm 1 n) _).hom.f (x₀, x') (y₀, y')
    rw [BasedComplex.torus.duality_succ_hom_f, BasedComplex.HtpyEquiv.castDim_hom_f, BasedComplex.HtpyEquiv.dualTensor_hom_f, BasedComplex.koszul,
      BasedComplex.koszul, mul_diagonal, mul_diagonal, kronecker_apply, kronecker_apply, ih,
      BasedComplex.circle.duality_arc, BasedComplex.interval.symAbsDuality_hom_f, BasedComplex.interval.symMat_comm,
      (BasedComplex.circle.arc M (a 0) (m + 1) h).deg_eq, (BasedComplex.torus.boxInj M m h fun i ↦ a i.succ).deg_eq]

end Box

section BoxCP

variable (M m : ℕ) [NeZero M] (h : m + 1 < M) {n : ℕ} (a : Fin n → Fin M)

def torusCP.boxIso [DecidablePred (BasedComplex.torusCP.WB M n a fun _ ↦ m + 1)]
    (hP : (BasedComplex.torusCP M n).IsLocallyClosed (BasedComplex.torusCP.WB M n a fun _ ↦ m + 1)) :
    CellIso ((BasedComplex.cube (m + 1) n).tensor BasedComplex.CPcell)
      ((BasedComplex.torusCP M n).restrict (BasedComplex.torusCP.WB M n a fun _ ↦ m + 1) hP) :=
  ((BasedComplex.torus.boxInj M m h a).tensor (CellInj.id BasedComplex.CPcell)).toIso _ hP fun σ ↦ by
    constructor
    · intro hσ
      obtain ⟨p, hp⟩ := (BasedComplex.torus.boxInj_range_iff M m h a σ.1).mpr hσ
      exact ⟨(p, σ.2), Prod.ext hp rfl⟩
    · rintro ⟨p, rfl⟩
      exact (BasedComplex.torus.boxInj_range_iff M m h a _).mp ⟨p.1, rfl⟩

def torusCP.boxRelIso [DecidablePred (BasedComplex.torusCP.WA M n a fun _ ↦ m + 1)]
    (hP : (BasedComplex.torusCP M n).IsLocallyClosed fun σ ↦ ¬BasedComplex.torusCP.WA M n a (fun _ ↦ m + 1) σ) :
    CellIso ((BasedComplex.cubeRel m n).tensor BasedComplex.CPcell)
      ((BasedComplex.torusCP M n).restrict (fun σ ↦ ¬BasedComplex.torusCP.WA M n a (fun _ ↦ m + 1) σ) hP) :=
  ((BasedComplex.torus.boxRelInj M m h a).tensor (CellInj.id BasedComplex.CPcell)).toIso _ hP fun σ ↦ by
    constructor
    · intro hσ
      obtain ⟨p, hp⟩ := (BasedComplex.torus.boxRelInj_range_iff M m h a σ.1).mpr hσ
      exact ⟨(p, σ.2), Prod.ext hp rfl⟩
    · rintro ⟨p, rfl⟩
      exact (BasedComplex.torus.boxRelInj_range_iff M m h a _).mp ⟨p.1, rfl⟩

@[simp] theorem torusCP.boxIso_apply [DecidablePred (BasedComplex.torusCP.WB M n a fun _ ↦ m + 1)]
    (hP : (BasedComplex.torusCP M n).IsLocallyClosed (BasedComplex.torusCP.WB M n a fun _ ↦ m + 1))
    (y : ((BasedComplex.cube (m + 1) n).tensor BasedComplex.CPcell).X) :
    ((BasedComplex.torusCP.boxIso M m h a hP).toEquiv y).1 = ((BasedComplex.torus.boxInj M m h a).toFun y.1, y.2) := rfl

@[simp] theorem torusCP.boxRelIso_apply [DecidablePred (BasedComplex.torusCP.WA M n a fun _ ↦ m + 1)]
    (hP : (BasedComplex.torusCP M n).IsLocallyClosed fun σ ↦ ¬BasedComplex.torusCP.WA M n a (fun _ ↦ m + 1) σ)
    (x : ((BasedComplex.cubeRel m n).tensor BasedComplex.CPcell).X) :
    ((BasedComplex.torusCP.boxRelIso M m h a hP).toEquiv x).1 = ((BasedComplex.torus.boxRelInj M m h a).toFun x.1, x.2) :=
  rfl

variable (n) in

def cubeCP.symAbsDuality :
    BasedComplex.HtpyEquiv (((BasedComplex.cube (m + 1) n).tensor BasedComplex.CPcell).dual (n + 4)
      ((BasedComplex.cube.dimLE n (m + 1)).tensor BasedComplex.CPcell.dimLE)) ((BasedComplex.cubeRel m n).tensor BasedComplex.CPcell) :=
  (BasedComplex.cube.symAbsDuality m n).dualTensor BasedComplex.CPcell.duality.toHtpyEquiv

variable [DecidablePred (BasedComplex.torusCP.WA M n a fun _ ↦ m + 1)]
  [DecidablePred (BasedComplex.torusCP.WB M n a fun _ ↦ m + 1)]

theorem torusCP.boxCut_ladderRight_apply
    (hloc : ∀ σ τ, (BasedComplex.torusCP.duality M n).hom.f σ τ ≠ 0 →
      ¬BasedComplex.torusCP.WB M n a (fun _ ↦ m + 1) τ → BasedComplex.torusCP.WA M n a (fun _ ↦ m + 1) σ)
    (x : ((BasedComplex.cubeRel m n).tensor BasedComplex.CPcell).X) (y : ((BasedComplex.cube (m + 1) n).tensor BasedComplex.CPcell).X) :
    (BasedComplex.ladderRight (BasedComplex.torusCP.dimLE M n) (BasedComplex.torusCP.duality M n).hom (BasedComplex.torusCP.isSub_WA M n a _)
      (BasedComplex.torusCP.isSub_WB M n a _ fun _ ↦ h) hloc).f
      ((BasedComplex.torusCP.boxRelIso M m h a (BasedComplex.torusCP.isSub_WA M n a _).isLocallyClosed_compl).toEquiv x)
      ((BasedComplex.torusCP.boxIso M m h a (BasedComplex.torusCP.isSub_WB M n a _ fun _ ↦ h).isLocallyClosed).toEquiv y) =
    (cubeCP.symAbsDuality m n).hom.f x y := by
  obtain ⟨x, c⟩ := x
  obtain ⟨y, c'⟩ := y
  rw [BasedComplex.ladderRight, BasedComplex.Hom.restrictDual_f, submatrix_apply, BasedComplex.torusCP.boxRelIso_apply,
    BasedComplex.torusCP.boxIso_apply, BasedComplex.torusCP.duality, BasedComplex.SymDuality.tensor_hom_f, cubeCP.symAbsDuality,
    BasedComplex.HtpyEquiv.dualTensor_hom_f, BasedComplex.koszul, BasedComplex.koszul, mul_diagonal, mul_diagonal, kronecker_apply,
    kronecker_apply, BasedComplex.torus.duality_boxRel_box, (BasedComplex.torus.boxInj M m h a).deg_eq]

def torusCP.boxCut_ladderRightEquiv :
    BasedComplex.HtpyEquiv (((BasedComplex.torusCP M n).restrict (BasedComplex.torusCP.WB M n a fun _ ↦ m + 1)
        (BasedComplex.torusCP.isSub_WB M n a _ fun _ ↦ h).isLocallyClosed).dual (n + 4)
        ((BasedComplex.torusCP.dimLE M n).restrict _ _))
      ((BasedComplex.torusCP M n).restrict (fun σ ↦ ¬BasedComplex.torusCP.WA M n a (fun _ ↦ m + 1) σ)
        (BasedComplex.torusCP.isSub_WA M n a _).isLocallyClosed_compl) :=
  (cubeCP.symAbsDuality m n).transport (BasedComplex.torusCP.boxIso M m h a _) (BasedComplex.torusCP.boxRelIso M m h a _) _

theorem torusCP.boxCut_ladderRightEquiv_hom
    (hloc : ∀ σ τ, (BasedComplex.torusCP.duality M n).hom.f σ τ ≠ 0 →
      ¬BasedComplex.torusCP.WB M n a (fun _ ↦ m + 1) τ → BasedComplex.torusCP.WA M n a (fun _ ↦ m + 1) σ) :
    (BasedComplex.torusCP.boxCut_ladderRightEquiv M m h a).hom =
      BasedComplex.ladderRight (BasedComplex.torusCP.dimLE M n) (BasedComplex.torusCP.duality M n).hom (BasedComplex.torusCP.isSub_WA M n a _)
        (BasedComplex.torusCP.isSub_WB M n a _ fun _ ↦ h) hloc := by
  refine BasedComplex.Hom.ext (Matrix.ext fun ρ σ ↦ ?_)
  obtain ⟨x, rfl⟩ := (BasedComplex.torusCP.boxRelIso M m h a
    (BasedComplex.torusCP.isSub_WA M n a _).isLocallyClosed_compl).toEquiv.surjective ρ
  obtain ⟨y, rfl⟩ := (BasedComplex.torusCP.boxIso M m h a
    (BasedComplex.torusCP.isSub_WB M n a _ fun _ ↦ h).isLocallyClosed).toEquiv.surjective σ
  rw [BasedComplex.torusCP.boxCut_ladderRightEquiv, BasedComplex.HtpyEquiv.transport_hom_f_apply,
    BasedComplex.torusCP.boxCut_ladderRight_apply]

end BoxCP

end BasedComplex

end HSFormal.Cubical

end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.PinchPair
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker

namespace BasedComplex

variable {W : Cubical.BasedComplex} {N : ℕ} (hW : W.DimLE (N + 1)) (φ : BasedComplex.Hom (W.dual (N + 1) hW) W)

section Defect

variable (P : W.X → Prop) [DecidablePred P] (hP : W.IsLocallyClosed P)

def cutTop : Matrix {σ // P σ} {σ // P σ} ℚ := φ.f.submatrix Subtype.val Subtype.val

def cutDefect : Matrix {σ // P σ} {σ // P σ} ℚ :=
  (W.restrict P hP).d * cutTop hW φ P -
    cutTop hW φ P * ((W.restrict P hP).dual (N + 1) (hW.restrict P hP)).d

theorem cutDefect_apply (σ τ : {σ // P σ}) :
    cutDefect hW φ P hP σ τ = ∑ κ, if P κ then 0 else
      (φ.f σ.1 κ * (W.dual (N + 1) hW).d κ τ.1 - W.d σ.1 κ * φ.f κ τ.1) := by
  have hc := congr_fun (congr_fun φ.comm σ.1) τ.1
  simp only [mul_apply] at hc
  have h1 := Fintype.sum_subtype_add_sum_subtype P (fun κ ↦ W.d σ.1 κ * φ.f κ τ.1)
  have h2 := Fintype.sum_subtype_add_sum_subtype P
    (fun κ ↦ φ.f σ.1 κ * (W.dual (N + 1) hW).d κ τ.1)
  have h3 := Fintype.sum_subtype_add_sum_subtype P (fun κ ↦ if P κ then 0 else
      (φ.f σ.1 κ * (W.dual (N + 1) hW).d κ τ.1 - W.d σ.1 κ * φ.f κ τ.1))
  have h4 : ∑ κ : {κ // P κ}, (if P κ.1 then (0 : ℚ) else
      (φ.f σ.1 κ * (W.dual (N + 1) hW).d κ τ.1 - W.d σ.1 κ * φ.f κ τ.1)) = 0 :=
    Finset.sum_eq_zero fun κ _ ↦ if_pos κ.2
  have h5 : ∑ κ : {κ // ¬P κ}, (if P κ.1 then (0 : ℚ) else
      (φ.f σ.1 κ * (W.dual (N + 1) hW).d κ τ.1 - W.d σ.1 κ * φ.f κ τ.1)) =
      ∑ κ : {κ // ¬P κ}, (φ.f σ.1 κ * (W.dual (N + 1) hW).d κ τ.1 - W.d σ.1 κ * φ.f κ τ.1) :=
    Finset.sum_congr rfl fun κ _ ↦ if_neg κ.2
  rw [cutDefect, restrict_dual_d hW, Matrix.sub_apply, mul_apply, mul_apply, ← h3, h4, h5, zero_add,
    Finset.sum_sub_distrib]
  simp only [cutTop, submatrix_apply]
  linear_combination h1 - h2 + hc

variable {hW φ}

theorem cutDefect_deg {σ τ : {σ // P σ}} (h : cutDefect hW φ P hP σ τ ≠ 0) :
    W.deg σ.1 + W.deg τ.1 = N := by
  rw [cutDefect_apply] at h
  obtain ⟨κ, -, hκ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hκ with hPκ
  · exact (hκ rfl).elim
  have hτ := hW τ.1
  have hκ' := hW κ
  by_cases h₁ : φ.f σ.1 κ * (W.dual (N + 1) hW).d κ τ.1 = 0
  · rw [h₁, zero_sub, neg_ne_zero] at hκ
    have e₁ := W.d_deg _ _ (left_ne_zero_of_mul hκ)
    have e₂ := φ.deg0 _ _ (right_ne_zero_of_mul hκ)
    change (W.deg κ : ℤ) = ((N + 1 - W.deg τ.1 : ℕ) : ℤ) + 0 at e₂
    omega
  · have e₁ := φ.deg0 _ _ (left_ne_zero_of_mul h₁)
    have e₂ := (W.dual (N + 1) hW).d_deg _ _ (right_ne_zero_of_mul h₁)
    change (W.deg σ.1 : ℤ) = ((N + 1 - W.deg κ : ℕ) : ℤ) + 0 at e₁
    change N + 1 - W.deg τ.1 = N + 1 - W.deg κ + 1 at e₂
    omega

theorem d_mul_cutDefect :
    (W.restrict P hP).d * cutDefect hW φ P hP =
      -(cutDefect hW φ P hP * ((W.restrict P hP).dual (N + 1) (hW.restrict P hP)).d) := by
  rw [cutDefect, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, (W.restrict P hP).d_d,
    Matrix.zero_mul, Matrix.mul_assoc (cutTop hW φ P), ((W.restrict P hP).dual (N + 1) _).d_d,
    Matrix.mul_zero, Matrix.mul_assoc]
  abel

end Defect

section Interface

variable {A B : W.X → Prop} [DecidablePred A] {hW φ}

theorem cutDefect_ne_zero (hA : W.IsLocallyClosed A) (hB : W.IsSub B) (hcov : ∀ σ, A σ ∨ B σ)
    (hloc : ∀ σ τ, φ.f σ τ ≠ 0 → ¬B τ → A σ) (hloc' : ∀ σ τ, φ.f σ τ ≠ 0 → ¬A τ → B σ)
    {σ τ : {σ // A σ}} (h : cutDefect hW φ A hA σ τ ≠ 0) : B σ.1 ∧ B τ.1 := by
  rw [cutDefect_apply] at h
  obtain ⟨κ, -, hκ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hκ with hAκ
  · exact (hκ rfl).elim
  have hBκ := (hcov κ).resolve_left hAκ
  by_cases h₁ : φ.f σ.1 κ * (W.dual (N + 1) hW).d κ τ.1 = 0
  · rw [h₁, zero_sub, neg_ne_zero] at hκ
    refine ⟨hB _ _ (left_ne_zero_of_mul hκ) hBκ, by_contra fun hτ ↦ hAκ ?_⟩
    exact hloc _ _ (right_ne_zero_of_mul hκ) hτ
  · refine ⟨hloc' _ _ (left_ne_zero_of_mul h₁) hAκ, hB _ _ (fun h₀ ↦ ?_) hBκ⟩
    apply right_ne_zero_of_mul h₁
    rw [dual_d_apply, h₀]
    ring

end Interface

theorem cut_sign₁ {a b N : ℕ} (h : a + b = N) :
    ((-1 : ℚ) ^ (N + 1)) ^ a * ((-1 : ℚ) ^ (N + 1 + 1)) ^ b * ((-1) ^ (N + 1) * (-1) ^ a) =
      -1 := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  calc _ = (-1 : ℚ) ^ 1 := neg_one_pow_eq_of_zmod ?_
    _ = -1 := pow_one _
  subst h
  push_cast
  generalize (a : ZMod 2) = x
  generalize (b : ZMod 2) = y
  revert x y
  decide

theorem cut_sign₂ {a b N : ℕ} (h : a + b = N) :
    ((-1 : ℚ) ^ (N + 1)) ^ a * ((-1 : ℚ) ^ (N + 1 + 1)) ^ (b + 1) =
      -((-1) ^ (N + 1) * (-1) ^ b) := by
  have e : -((-1 : ℚ) ^ (N + 1) * (-1) ^ b) = (-1) ^ (N + 1 + b + 1) := by
    ring
  rw [e, ← pow_mul, ← pow_mul, ← pow_add]
  refine neg_one_pow_eq_of_zmod ?_
  subst h
  push_cast
  generalize (a : ZMod 2) = x
  generalize (b : ZMod 2) = y
  revert x y
  decide

section Bd

section Terms

variable {hW φ}

theorem cutDefect_term₁ (hφ : BasedComplex.IsSymm hW φ) (σ τ κ : W.X) :
    ((-1 : ℚ) ^ (N + 1)) ^ W.deg σ * (φ.f τ κ * (W.dual (N + 1) hW).d κ σ) =
      -(W.d σ κ * φ.f κ τ) := by
  rw [← (isSymm_iff φ).mp hφ τ κ, dual_d_apply]
  by_cases hd : W.d σ κ = 0
  · simp [hd]
  by_cases h0 : φ.f κ τ = 0
  · simp [h0]
  have e₁ := W.d_deg _ _ hd
  have e₂ := φ.deg0 _ _ h0
  change (W.deg κ : ℤ) = ((N + 1 - W.deg τ : ℕ) : ℤ) + 0 at e₂
  have hτ := hW τ
  have hs := cut_sign₁ (a := W.deg σ) (b := W.deg τ) (N := N) (by omega)
  linear_combination (W.d σ κ * φ.f κ τ) * hs

theorem cutDefect_term₂ (hφ : BasedComplex.IsSymm hW φ) (σ τ κ : W.X) :
    ((-1 : ℚ) ^ (N + 1)) ^ W.deg σ * (-(W.d τ κ * φ.f κ σ)) =
      φ.f σ κ * (W.dual (N + 1) hW).d κ τ := by
  rw [← (isSymm_iff φ).mp hφ κ σ, dual_d_apply]
  by_cases hd : W.d τ κ = 0
  · simp [hd]
  by_cases h0 : φ.f σ κ = 0
  · simp [h0]
  have e₁ := W.d_deg _ _ hd
  have e₂ := φ.deg0 _ _ h0
  change (W.deg σ : ℤ) = ((N + 1 - W.deg κ : ℕ) : ℤ) + 0 at e₂
  have hκ := hW κ
  have hs := cut_sign₂ (a := W.deg σ) (b := W.deg τ) (N := N) (by omega)
  rw [e₁]
  linear_combination (-(W.d τ κ * φ.f σ κ)) * hs

theorem cutDefect_symm (hφ : BasedComplex.IsSymm hW φ) (P : W.X → Prop) [DecidablePred P]
    (hP : W.IsLocallyClosed P) (σ τ : {σ // P σ}) :
    ((-1 : ℚ) ^ (N + 1)) ^ W.deg σ.1 * cutDefect hW φ P hP τ σ = cutDefect hW φ P hP σ τ := by
  rw [cutDefect_apply, cutDefect_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  split_ifs
  · simp
  · rw [mul_sub, sub_eq_add_neg, ← mul_neg, cutDefect_term₁ hφ, cutDefect_term₂ hφ]
    ring

end Terms

variable (P S : W.X → Prop) [DecidablePred P] [DecidablePred S] (hP : W.IsLocallyClosed P)
  (hSP : ∀ σ, S σ → P σ)

def cutBd : Matrix {σ // S σ} {σ // S σ} ℚ :=
  (cutDefect hW φ P hP).submatrix (fun σ ↦ ⟨σ.1, hSP _ σ.2⟩) (fun σ ↦ ⟨σ.1, hSP _ σ.2⟩)

omit [DecidablePred S] in
theorem cutBd_apply (σ τ : {σ // S σ}) :
    cutBd hW φ P S hP hSP σ τ = ∑ κ, if P κ then 0 else
      (φ.f σ.1 κ * (W.dual (N + 1) hW).d κ τ.1 - W.d σ.1 κ * φ.f κ τ.1) :=
  cutDefect_apply hW φ P hP _ _

omit [DecidablePred S] in
theorem sum_subtype_of_supp (f : {σ // P σ} → ℚ) (hf : ∀ κ, f κ ≠ 0 → S κ.1)
    [DecidablePred S] : ∑ κ : {σ // S σ}, f ⟨κ.1, hSP _ κ.2⟩ = ∑ κ, f κ := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun κ : {σ // P σ} ↦ S κ.1) f,
    Finset.sum_eq_zero (s := Finset.univ) (f := fun κ : {κ : {σ // P σ} // ¬S κ.1} ↦ f κ)
      fun κ _ ↦ by_contra fun h ↦ κ.2 (hf _ h), add_zero]
  exact Fintype.sum_equiv
    ⟨fun σ ↦ ⟨⟨σ.1, hSP _ σ.2⟩, σ.2⟩, fun κ ↦ ⟨κ.1.1, κ.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _
    fun _ ↦ rfl

variable (hS : W.IsSub S) (hSN : (W.restrict S hS.isLocallyClosed).DimLE N)

def cutBdHom (hsupp : ∀ σ τ : {σ // P σ}, cutDefect hW φ P hP σ τ ≠ 0 → S σ.1 ∧ S τ.1) :
    BasedComplex.Hom ((W.restrict S hS.isLocallyClosed).dual N hSN) (W.restrict S hS.isLocallyClosed) where
  f := cutBd hW φ P S hP hSP
  deg0 σ τ h := by
    have h₁ := cutDefect_deg (hW := hW) (φ := φ) P hP (σ := ⟨σ.1, hSP _ σ.2⟩)
      (τ := ⟨τ.1, hSP _ τ.2⟩) h
    have h₂ := hSN τ
    change (W.deg σ.1 : ℤ) = ((N - W.deg τ.1 : ℕ) : ℤ) + 0
    change W.deg σ.1 + W.deg τ.1 = N at h₁
    change W.deg τ.1 ≤ N at h₂
    omega
  comm := by
    ext σ τ
    have hd := congr_fun (congr_fun (d_mul_cutDefect (hW := hW) (φ := φ) P hP)
      ⟨σ.1, hSP _ σ.2⟩) ⟨τ.1, hSP _ τ.2⟩
    rw [neg_apply, mul_apply, mul_apply] at hd
    rw [← sum_subtype_of_supp P S hSP (fun κ ↦ (W.restrict P hP).d ⟨σ.1, hSP _ σ.2⟩ κ *
      cutDefect hW φ P hP κ ⟨τ.1, hSP _ τ.2⟩) (fun κ h ↦ (hsupp _ _ (right_ne_zero_of_mul h)).1),
      ← sum_subtype_of_supp P S hSP (fun κ ↦ cutDefect hW φ P hP ⟨σ.1, hSP _ σ.2⟩ κ *
      ((W.restrict P hP).dual (N + 1) (hW.restrict P hP)).d κ ⟨τ.1, hSP _ τ.2⟩)
      (fun κ h ↦ (hsupp _ _ (left_ne_zero_of_mul h)).2)] at hd
    rw [mul_apply, mul_apply]
    refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (hd.trans ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [dual_d_apply, dual_d_apply]
    change -(cutDefect hW φ P hP _ _ * ((-1 : ℚ) ^ (N + 1) * ((-1) ^ W.deg τ.1 * W.d τ.1 κ.1))) =
      cutDefect hW φ P hP _ _ * ((-1) ^ N * ((-1) ^ W.deg τ.1 * W.d τ.1 κ.1))
    rw [pow_succ]
    ring

variable (hsupp : ∀ σ τ : {σ // P σ}, cutDefect hW φ P hP σ τ ≠ 0 → S σ.1 ∧ S τ.1)

theorem cutBdHom_f : (cutBdHom hW φ P S hP hSP hS hSN hsupp).f = cutBd hW φ P S hP hSP := rfl

theorem isSymm_cutBdHom (hφ : BasedComplex.IsSymm hW φ) : BasedComplex.IsSymm hSN (cutBdHom hW φ P S hP hSP hS hSN hsupp) :=
  (isSymm_iff _).mpr fun σ τ ↦ cutDefect_symm hφ P hP ⟨σ.1, hSP _ σ.2⟩ ⟨τ.1, hSP _ τ.2⟩

end Bd

theorem IsSub.and {C : Cubical.BasedComplex} {A B : C.X → Prop} (hA : C.IsSub A) (hB : C.IsSub B) :
    C.IsSub fun σ ↦ A σ ∧ B σ :=
  fun σ τ h hτ ↦ ⟨hA σ τ h hτ.1, hB σ τ h hτ.2⟩

theorem cutDefect_eq_htpy (P : W.X → Prop) [DecidablePred P] (hP : W.IsLocallyClosed P)
    (hPN : (W.restrict P hP).DimLE N) :
    cutDefect hW φ P hP = (W.restrict P hP).d * cutTop hW φ P +
      cutTop hW φ P * ((W.restrict P hP).dual N hPN).d := by
  rw [cutDefect, dual_d, dual_d, pow_succ, mul_neg_one, neg_smul, Matrix.mul_neg, sub_neg_eq_add]

section TwoSides

variable {A B : W.X → Prop} [DecidablePred A] [DecidablePred B] (hA : W.IsSub A)
  (hB : W.IsSub B)
  (hSN : (W.restrict (fun σ ↦ A σ ∧ B σ) (hA.and hB).isLocallyClosed).DimLE N)

include hB in
omit [DecidablePred B] in
variable {hW φ} in

theorem cutDefect_supp_left (hcov : ∀ σ, A σ ∨ B σ) (hloc : ∀ σ τ, φ.f σ τ ≠ 0 → ¬B τ → A σ)
    (hloc' : ∀ σ τ, φ.f σ τ ≠ 0 → ¬A τ → B σ) (σ τ : {σ // A σ})
    (h : cutDefect hW φ A hA.isLocallyClosed σ τ ≠ 0) : (A σ.1 ∧ B σ.1) ∧ (A τ.1 ∧ B τ.1) :=
  have h' := cutDefect_ne_zero hA.isLocallyClosed hB hcov hloc hloc' h
  ⟨⟨σ.2, h'.1⟩, ⟨τ.2, h'.2⟩⟩

include hA in
omit [DecidablePred A] in
variable {hW φ} in

theorem cutDefect_supp_right (hcov : ∀ σ, A σ ∨ B σ) (hloc : ∀ σ τ, φ.f σ τ ≠ 0 → ¬B τ → A σ)
    (hloc' : ∀ σ τ, φ.f σ τ ≠ 0 → ¬A τ → B σ) (σ τ : {σ // B σ})
    (h : cutDefect hW φ B hB.isLocallyClosed σ τ ≠ 0) : (A σ.1 ∧ B σ.1) ∧ (A τ.1 ∧ B τ.1) :=
  have h' := cutDefect_ne_zero hB.isLocallyClosed hA (fun σ ↦ (hcov σ).symm) hloc' hloc h
  ⟨⟨h'.1, σ.2⟩, ⟨h'.2, τ.2⟩⟩

theorem cutDefect_add (hcov : ∀ σ, A σ ∨ B σ) (σ τ : {σ // A σ ∧ B σ}) :
    cutDefect hW φ A hA.isLocallyClosed ⟨σ.1, σ.2.1⟩ ⟨τ.1, τ.2.1⟩ +
      cutDefect hW φ B hB.isLocallyClosed ⟨σ.1, σ.2.2⟩ ⟨τ.1, τ.2.2⟩ =
    cutDefect hW φ (fun σ ↦ A σ ∧ B σ) (hA.and hB).isLocallyClosed σ τ := by
  rw [cutDefect_apply, cutDefect_apply, cutDefect_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  by_cases hAκ : A κ <;> by_cases hBκ : B κ
  · simp [hAκ, hBκ]
  · simp [hAκ, hBκ]
  · simp [hAκ, hBκ]
  · exact ((hcov κ).elim hAκ hBκ).elim

def cutBdHtpy (hcov : ∀ σ, A σ ∨ B σ)
    (hsuppA : ∀ σ τ : {σ // A σ}, cutDefect hW φ A hA.isLocallyClosed σ τ ≠ 0 →
      (A σ.1 ∧ B σ.1) ∧ (A τ.1 ∧ B τ.1))
    (hsuppB : ∀ σ τ : {σ // B σ}, cutDefect hW φ B hB.isLocallyClosed σ τ ≠ 0 →
      (A σ.1 ∧ B σ.1) ∧ (A τ.1 ∧ B τ.1)) :
    BasedComplex.Htpy (cutBdHom hW φ A (fun σ ↦ A σ ∧ B σ) hA.isLocallyClosed (fun _ h ↦ h.1) (hA.and hB) hSN
        hsuppA)
      ((cutBdHom hW φ B (fun σ ↦ A σ ∧ B σ) hB.isLocallyClosed (fun _ h ↦ h.2) (hA.and hB) hSN
        hsuppB).smul (-1)) where
  h := cutTop hW φ (fun σ ↦ A σ ∧ B σ)
  deg1 σ τ h := by
    have e := φ.deg0 _ _ h
    have := hSN τ
    change (W.deg σ.1 : ℤ) = ((N + 1 - W.deg τ.1 : ℕ) : ℤ) + 0 at e
    change W.deg τ.1 ≤ N at this
    change (W.deg σ.1 : ℤ) = ((N - W.deg τ.1 : ℕ) : ℤ) + 1
    omega
  eq := by
    rw [← cutDefect_eq_htpy hW φ _ _ hSN]
    ext σ τ
    rw [← cutDefect_add hW φ hA hB hcov σ τ]
    rw [Matrix.sub_apply]
    change cutBd hW φ A (fun σ ↦ A σ ∧ B σ) hA.isLocallyClosed (fun _ h ↦ h.1) σ τ -
      ((-1 : ℚ) • cutBd hW φ B (fun σ ↦ A σ ∧ B σ) hB.isLocallyClosed (fun _ h ↦ h.2)) σ τ = _
    simp [cutBd]

end TwoSides

end BasedComplex

end HSFormal.Cubical

end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.PinchCut
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal

open Filter

theorem IsSignTail.units_smul {s : HSFormal.Tail} (hs : HSFormal.IsSignTail s) (u : ℤˣ) : HSFormal.IsSignTail (u • s) := by
  induction s using Germ.inductionOn with
  | h s =>
  rw [Units.smul_def, ← Germ.coe_smul, isSignTail_coe]
  filter_upwards [isSignTail_coe.mp hs] with i hi
  simpa [smul_eq_mul] using (Units.isUnit u).mul hi

theorem isSignTail_units_smul_iff {s : HSFormal.Tail} (u : ℤˣ) : HSFormal.IsSignTail (u • s) ↔ HSFormal.IsSignTail s :=
  ⟨fun h ↦ by simpa [smul_smul] using h.units_smul u⁻¹, fun h ↦ h.units_smul u⟩

namespace LTheory.LowerLTheory

variable (𝕃 : LTheory.LowerLTheory)

theorem iterDown_eq_of_steps (C : ℕ → LTheory.InvCat) (d : ℤ)
    (f : ∀ k : ℕ, 𝕃.L (C (k + 1)) ((k : ℤ) + d + 1) →+ 𝕃.L (C k) ((k : ℤ) + d))
    (x : ∀ k : ℕ, 𝕃.L (C k) ((k : ℤ) + d)) (u : ℕ → ℤˣ)
    (hx : ∀ k, f k (𝕃.castDeg _ (natDeg_succ k d) (x (k + 1))) = u k • x k) (n : ℕ) :
    𝕃.iterDown C d f n (x n) =
      (∏ k ∈ Finset.range n, u k) • 𝕃.castDeg (C 0) (by simp) (x 0) := by
  induction n with
  | zero => simp [LowerLTheory.iterDown]
  | succ n ih =>
    simp only [LowerLTheory.iterDown, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [hx, Units.smul_def, map_zsmul, ih, ← Units.smul_def, smul_smul, Finset.prod_range_succ,
      mul_comm]

theorem isSignTail_iterDown_of_steps (C : ℕ → LTheory.InvCat) (d : ℤ)
    (f : ∀ k : ℕ, 𝕃.L (C (k + 1)) ((k : ℤ) + d + 1) →+ 𝕃.L (C k) ((k : ℤ) + d))
    (x : ∀ k : ℕ, 𝕃.L (C k) ((k : ℤ) + d)) (u : ℕ → ℤˣ)
    (hx : ∀ k, f k (𝕃.castDeg _ (natDeg_succ k d) (x (k + 1))) = u k • x k)
    (σ : 𝕃.L (C 0) d →+ HSFormal.Tail) (hσ : HSFormal.IsSignTail (σ (𝕃.castDeg (C 0) (by simp) (x 0)))) (n : ℕ) :
    HSFormal.IsSignTail (σ (𝕃.iterDown C d f n (x n))) := by
  rw [𝕃.iterDown_eq_of_steps C d f x u hx n, Units.smul_def, map_zsmul, ← Units.smul_def]
  exact hσ.units_smul _

end LTheory.LowerLTheory

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.PinchFace
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker

namespace BasedComplex

variable {C D : Cubical.BasedComplex} {N M : ℕ}

def defect (C : Cubical.BasedComplex) (N : ℕ) (hC : C.DimLE N) (X : Matrix C.X C.X ℚ) :
    Matrix C.X C.X ℚ :=
  C.d * X - X * (C.dual N hC).d

theorem defect_congr {N' : ℕ} (hC : C.DimLE N) (h : N = N') (hC' : C.DimLE N')
    (X : Matrix C.X C.X ℚ) : defect C N hC X = defect C N' hC' X := by
  subst h; rfl

theorem cutDefect_eq_defect {W : Cubical.BasedComplex} (hW : W.DimLE (N + 1))
    (φ : BasedComplex.Hom (W.dual (N + 1) hW) W) (P : W.X → Prop) [DecidablePred P]
    (hP : W.IsLocallyClosed P) :
    cutDefect hW φ P hP = defect (W.restrict P hP) (N + 1) (hW.restrict P hP) (cutTop hW φ P) :=
  rfl

theorem mul_dual_sgn (hC : C.DimLE N) {X : Matrix C.X C.X ℚ}
    (hX : ∀ σ τ, X σ τ ≠ 0 → C.deg σ + C.deg τ = N) : X * (C.dual N hC).sgn = C.sgn * X := by
  rw [dual_sgn]
  ext σ τ
  simp only [Matrix.mul_smul, Matrix.smul_apply, BasedComplex.sgn, mul_diagonal, diagonal_mul, smul_eq_mul]
  by_cases h : X σ τ = 0
  · simp [h]
  · rw [← hX σ τ h, pow_add]
    linear_combination ((-1 : ℚ) ^ C.deg σ * X σ τ) * neg_one_pow_mul_self (C.deg τ)

theorem defect_kronecker (hC : C.DimLE N) (hD : D.DimLE M) (X : Matrix C.X C.X ℚ)
    (Y : Matrix D.X D.X ℚ) (hX : ∀ σ τ, X σ τ ≠ 0 → C.deg σ + C.deg τ = N) :
    defect (C.tensor D) (N + M) (hC.tensor hD) ((X ⊗ₖ Y) * BasedComplex.koszul C D M) =
      (defect C N hC X ⊗ₖ Y + (C.sgn * X) ⊗ₖ defect D M hD Y) * BasedComplex.koszul C D M := by
  have hcomm := (BasedComplex.dualTensor hC hD).comm
  have hk := koszul_mul_koszul (C := C) (D := D) (M := M)
  have hδ : ((C.tensor D).dual (N + M) (hC.tensor hD)).d =
      BasedComplex.koszul C D M * (((C.dual N hC).tensor (D.dual M hD)).d * BasedComplex.koszul C D M) := by
    change _ = BasedComplex.koszul C D M * (((C.dual N hC).tensor (D.dual M hD)).d * (BasedComplex.dualTensor hC hD).f)
    rw [hcomm]
    change _ = BasedComplex.koszul C D M * (BasedComplex.koszul C D M * _)
    rw [← Matrix.mul_assoc, hk, Matrix.one_mul]
  rw [defect, hδ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (BasedComplex.koszul C D M) (BasedComplex.koszul C D M), hk, Matrix.one_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (X ⊗ₖ Y), ← Matrix.sub_mul]
  congr 1
  change (C.d ⊗ₖ (1 : Matrix D.X D.X ℚ) + C.sgn ⊗ₖ D.d) * (X ⊗ₖ Y) -
      (X ⊗ₖ Y) * ((C.dual N hC).d ⊗ₖ (1 : Matrix D.X D.X ℚ) +
        (C.dual N hC).sgn ⊗ₖ (D.dual M hD).d) = _
  rw [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, mul_dual_sgn hC hX, defect, defect, sub_kronecker, kronecker_sub]
  abel

theorem defect_hom {hC : C.DimLE N} (φ : BasedComplex.Hom (C.dual N hC) C) : defect C N hC φ.f = 0 := by
  rw [defect, φ.comm, sub_self]

theorem defect_submatrix (e : CellIso C D) (hC : C.DimLE N) (hD : D.DimLE N)
    (X : Matrix D.X D.X ℚ) :
    defect C N hC (X.submatrix e.toEquiv e.toEquiv) =
      (defect D N hD X).submatrix e.toEquiv e.toEquiv := by
  ext σ τ
  rw [submatrix_apply, defect, defect, Matrix.sub_apply, Matrix.sub_apply, mul_apply, mul_apply, mul_apply,
    mul_apply]
  congr 1
  · rw [← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [submatrix_apply, e.d_eq]
  · rw [← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [submatrix_apply, dual_d_apply, dual_d_apply, e.d_eq, e.deg_eq]

section Cube

variable (m : ℕ)

theorem interval.symMat_deg {x y : (BasedComplex.interval (m + 1)).X} (h : BasedComplex.interval.symMat m x y ≠ 0) :
    (BasedComplex.interval (m + 1)).deg x + (BasedComplex.interval (m + 1)).deg y = 1 := by
  rcases x with v | e <;> rcases y with w | f <;> simp_all [BasedComplex.interval.symMat]

def cubeSym : (k : ℕ) → Matrix (BasedComplex.cube (m + 1) k).X (BasedComplex.cube (m + 1) k).X ℚ
  | 0 => 1
  | k + 1 => (BasedComplex.interval.symMat m ⊗ₖ cubeSym k) * BasedComplex.koszul (BasedComplex.interval (m + 1)) (BasedComplex.cube (m + 1) k) k

theorem cubeSym_deg : (k : ℕ) → {x y : (BasedComplex.cube (m + 1) k).X} → cubeSym m k x y ≠ 0 →
    (BasedComplex.cube (m + 1) k).deg x + (BasedComplex.cube (m + 1) k).deg y = k
  | 0, _, _, _ => rfl
  | k + 1, ⟨x₀, x'⟩, ⟨y₀, y'⟩, h => by
    rw [cubeSym, BasedComplex.koszul, mul_diagonal, kronecker_apply] at h
    have h₁ := BasedComplex.interval.symMat_deg m (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    have h₂ := cubeSym_deg k (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    change ((BasedComplex.interval (m + 1)).deg x₀ + (BasedComplex.cube (m + 1) k).deg x') +
      ((BasedComplex.interval (m + 1)).deg y₀ + (BasedComplex.cube (m + 1) k).deg y') = k + 1
    omega

theorem torus.duality_box_box (M : ℕ) [NeZero M] (h : m + 1 < M) : (n : ℕ) →
    (a : Fin n → Fin M) → (x y : (BasedComplex.cube (m + 1) n).X) →
    (BasedComplex.torus.duality M n).hom.f ((BasedComplex.torus.boxInj M m h a).toFun x)
      ((BasedComplex.torus.boxInj M m h a).toFun y) = cubeSym m n x y
  | 0, _, _, _ => rfl
  | n + 1, a, ⟨x₀, x'⟩, ⟨y₀, y'⟩ => by
    have ih := BasedComplex.torus.duality_box_box M h n (fun i ↦ a i.succ) x' y'
    change (BasedComplex.torus.duality M (n + 1)).hom.f
        ((BasedComplex.circle.arc M (a 0) (m + 1) h).toFun x₀, (BasedComplex.torus.boxInj M m h fun i ↦ a i.succ).toFun x')
        ((BasedComplex.circle.arc M (a 0) (m + 1) h).toFun y₀, (BasedComplex.torus.boxInj M m h fun i ↦ a i.succ).toFun y') =
      ((BasedComplex.interval.symMat m ⊗ₖ cubeSym m n) * BasedComplex.koszul (BasedComplex.interval (m + 1)) (BasedComplex.cube (m + 1) n) n)
        (x₀, x') (y₀, y')
    rw [BasedComplex.torus.duality_succ_hom_f, BasedComplex.koszul, BasedComplex.koszul, mul_diagonal, mul_diagonal, kronecker_apply,
      kronecker_apply, ih, BasedComplex.circle.duality_arc, (BasedComplex.circle.arc M (a 0) (m + 1) h).deg_eq,
      (BasedComplex.torus.boxInj M m h fun i ↦ a i.succ).deg_eq]

def cubeRelInj (k : ℕ) : CellInj (BasedComplex.cubeRel m k) (BasedComplex.cube (m + 1) k) :=
  CellInj.prod k fun _ ↦ CellInj.subtype _ (BasedComplex.interval.isSub_isEnd m).isLocallyClosed_compl

theorem cubeSym_relInj : (k : ℕ) → (x : (BasedComplex.cubeRel m k).X) → (y : (BasedComplex.cube (m + 1) k).X) →
    cubeSym m k ((cubeRelInj m k).toFun x) y = (BasedComplex.cube.symAbsDuality m k).hom.f x y
  | 0, _, _ => rfl
  | k + 1, ⟨x₀, x'⟩, ⟨y₀, y'⟩ => by
    have ih := cubeSym_relInj k x' y'
    change ((BasedComplex.interval.symMat m ⊗ₖ cubeSym m k) * BasedComplex.koszul (BasedComplex.interval (m + 1)) (BasedComplex.cube (m + 1) k) k)
        (x₀.1, (cubeRelInj m k).toFun x') (y₀, y') =
      (((BasedComplex.interval.symAbsDuality m).dualTensor (BasedComplex.cube.symAbsDuality m k)).castDim
        (Nat.add_comm 1 k) _).hom.f (x₀, x') (y₀, y')
    rw [BasedComplex.HtpyEquiv.castDim_hom_f, BasedComplex.HtpyEquiv.dualTensor_hom_f]
    simp only [BasedComplex.koszul, mul_diagonal, kronecker_apply]
    rw [ih, BasedComplex.interval.symAbsDuality_hom_f, BasedComplex.interval.symMat_comm]

def cubeTop (k : ℕ) :
    Matrix ((BasedComplex.cube (m + 1) k).tensor BasedComplex.CPcell).X ((BasedComplex.cube (m + 1) k).tensor BasedComplex.CPcell).X ℚ :=
  (cubeSym m k ⊗ₖ BasedComplex.CPcell.φ.f) * BasedComplex.koszul (BasedComplex.cube (m + 1) k) BasedComplex.CPcell 4

theorem torusCP.cutTop_boxIso (M : ℕ) [NeZero M] (h : m + 1 < M) {n : ℕ} (a : Fin n → Fin M)
    [DecidablePred (BasedComplex.torusCP.WB M n a fun _ ↦ m + 1)]
    (hP : (BasedComplex.torusCP M n).IsLocallyClosed (BasedComplex.torusCP.WB M n a fun _ ↦ m + 1))
    (x y : ((BasedComplex.cube (m + 1) n).tensor BasedComplex.CPcell).X) :
    cutTop (BasedComplex.torusCP.dimLE M n) (BasedComplex.torusCP.duality M n).hom (BasedComplex.torusCP.WB M n a fun _ ↦ m + 1)
      ((BasedComplex.torusCP.boxIso M m h a hP).toEquiv x) ((BasedComplex.torusCP.boxIso M m h a hP).toEquiv y) =
      cubeTop m n x y := by
  obtain ⟨x, c⟩ := x
  obtain ⟨y, c'⟩ := y
  rw [cutTop, submatrix_apply, BasedComplex.torusCP.boxIso_apply, BasedComplex.torusCP.boxIso_apply, BasedComplex.torusCP.duality,
    BasedComplex.SymDuality.tensor_hom_f, cubeTop, BasedComplex.koszul, BasedComplex.koszul, mul_diagonal, mul_diagonal,
    kronecker_apply, kronecker_apply, BasedComplex.torus.duality_box_box, (BasedComplex.torus.boxInj M m h a).deg_eq]
  rfl

theorem interval.defect_symMat_last : defect (BasedComplex.interval (m + 1)) 1 dimLE_oneDim (BasedComplex.interval.symMat m)
    (.inl (Fin.last _)) (.inl (Fin.last _)) = 1 := by
  have hs : ∀ e : Fin (m + 1), Fin.last (m + 1) = e.succ ↔ e = Fin.last m := fun e ↦ by
    rw [Fin.ext_iff, Fin.ext_iff]; simp [eq_comm]
  have hc : ∀ e : Fin (m + 1), Fin.last (m + 1) ≠ e.castSucc := fun e h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have h₁ : ∑ κ, (BasedComplex.interval (m + 1)).d (.inl (Fin.last _)) κ *
      BasedComplex.interval.symMat m κ (.inl (Fin.last _)) = 1 / 2 := by
    rw [Finset.sum_eq_single (.inr (Fin.last m))]
    · simp [BasedComplex.interval.symMat, hc]
    · rintro (v | e) _ hκ
      · simp
      · have : e ≠ Fin.last m := fun h ↦ hκ (by rw [h])
        simp [hc, (hs e).not.mpr this]
    · simp
  have h₂ : ∑ κ, BasedComplex.interval.symMat m (.inl (Fin.last _)) κ *
      ((BasedComplex.interval (m + 1)).dual 1 dimLE_oneDim).d κ (.inl (Fin.last _)) = -(1 / 2) := by
    rw [Finset.sum_eq_single (.inr (Fin.last m))]
    · rw [dual_d_apply]; simp [BasedComplex.interval.symMat, hc]
    · rintro (v | e) _ hκ
      · simp [BasedComplex.interval.symMat]
      · have : e ≠ Fin.last m := fun h ↦ hκ (by rw [h])
        simp [BasedComplex.interval.symMat, hc, (hs e).not.mpr this]
    · simp
  rw [defect, Matrix.sub_apply, mul_apply, mul_apply, h₁, h₂]
  norm_num

theorem defect_cubeSym_top (k : ℕ) (x y : (BasedComplex.cube (m + 1) k).X) :
    defect (BasedComplex.cube (m + 1) (k + 1)) (k + 1) (BasedComplex.cube.dimLE (k + 1) (m + 1)) (cubeSym m (k + 1))
      (.inl (Fin.last _), x) (.inl (Fin.last _), y) = cubeSym m k x y := by
  rw [defect_congr (C := BasedComplex.cube (m + 1) (k + 1)) _ (Nat.add_comm k 1)
    (dimLE_oneDim.tensor (BasedComplex.cube.dimLE k (m + 1)))]
  have h := defect_kronecker (C := BasedComplex.interval (m + 1)) (D := BasedComplex.cube (m + 1) k) dimLE_oneDim
    (BasedComplex.cube.dimLE k (m + 1)) (BasedComplex.interval.symMat m) (cubeSym m k)
    (fun σ τ h ↦ BasedComplex.interval.symMat_deg m h)
  change defect ((BasedComplex.interval (m + 1)).tensor (BasedComplex.cube (m + 1) k)) (1 + k) _
    ((BasedComplex.interval.symMat m ⊗ₖ cubeSym m k) * BasedComplex.koszul _ _ k) (.inl (Fin.last _), x)
      (.inl (Fin.last _), y) = _
  rw [h, BasedComplex.koszul, mul_diagonal, Matrix.add_apply, kronecker_apply, kronecker_apply,
    BasedComplex.interval.defect_symMat_last]
  simp [BasedComplex.sgn, BasedComplex.interval.symMat]

theorem defect_cubeTop_top (k : ℕ) (x y : (BasedComplex.cube (m + 1) k).X) (c c' : BasedComplex.CPcell.X) :
    defect ((BasedComplex.cube (m + 1) (k + 1)).tensor BasedComplex.CPcell) (k + 1 + 4)
      ((BasedComplex.cube.dimLE (k + 1) (m + 1)).tensor BasedComplex.CPcell.dimLE) (cubeTop m (k + 1))
      ((.inl (Fin.last _), x), c) ((.inl (Fin.last _), y), c') = cubeTop m k (x, c) (y, c') := by
  have hd : (BasedComplex.cube (m + 1) (k + 1)).deg (Sum.inl (Fin.last (m + 1)), y) =
      (BasedComplex.cube (m + 1) k).deg y := zero_add _
  rw [cubeTop, defect_kronecker (BasedComplex.cube.dimLE (k + 1) (m + 1)) BasedComplex.CPcell.dimLE _ _
      (fun σ τ h ↦ cubeSym_deg m (k + 1) h),
    defect_hom BasedComplex.CPcell.φ, kronecker_zero, add_zero, BasedComplex.koszul, mul_diagonal, kronecker_apply,
    defect_cubeSym_top, cubeTop, BasedComplex.koszul, mul_diagonal, kronecker_apply, hd]

theorem defect_cubeTop_one_last (c c' : BasedComplex.CPcell.X) :
    defect ((BasedComplex.cube (m + 1) 1).tensor BasedComplex.CPcell) (0 + 1 + 4)
      ((BasedComplex.cube.dimLE (0 + 1) (m + 1)).tensor BasedComplex.CPcell.dimLE) (cubeTop m 1)
      ((.inl (Fin.last _), ()), c) ((.inl (Fin.last _), ()), c') = BasedComplex.CPcell.φ.f c c' := by
  rw [defect_cubeTop_top, cubeTop, BasedComplex.koszul, mul_diagonal, kronecker_apply,
    show (BasedComplex.cube (m + 1) 0).deg () = 0 from rfl]
  simp [cubeSym]

end Cube

end BasedComplex

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CutLift
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

universe u

variable {A : LTheory.InvCat} {U : ObjectProperty A} [LTheory.IsAdditiveSub U]

def homotopyEquivLift {K L : ChainComplex U.FullSubcategory ℤ}
    (e : HomotopyEquiv ((U.ι.mapHomologicalComplex _).obj K) ((U.ι.mapHomologicalComplex _).obj L)) :
    HomotopyEquiv K L where
  hom := LTheory.liftHom e.hom
  inv := LTheory.liftHom e.inv
  homotopyHomInvId := LTheory.liftHomotopy (LTheory.homotopyCongr e.homotopyHomInvId rfl rfl)
  homotopyInvHomId := LTheory.liftHomotopy (LTheory.homotopyCongr e.homotopyInvHomId rfl rfl)

omit [LTheory.IsAdditiveSub U] in
theorem isKarEquiv_of_map {K L : ChainComplex U.FullSubcategory ℤ} (f : K ⟶ L)
    (h : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) ((U.ι.mapHomologicalComplex _).map f)) :
    LTheory.IsKarEquiv (𝟙 K) (𝟙 L) f := by
  obtain ⟨e, he⟩ := (isKarEquiv_id_iff _).mp h
  refine (isKarEquiv_id_iff _).mpr ⟨homotopyEquivLift e, ?_⟩
  ext r
  exact congrArg (fun g ↦ g.f r) he

variable {N : ℤ}

def SymPair.liftSub (X : LTheory.SymPair A.inv N) (hp : X.bd.p = 𝟙 _) (hpD : X.pD = 𝟙 _)
    (hC : ∀ r, U (X.bd.C.X r)) (hD : ∀ r, U (X.D.X r)) : LTheory.SymPair (A.sub U).inv N where
  bd := X.bd.lift hC
  D := (LTheory.liftComplex U X.D hD : ChainComplex (A.sub U) ℤ)
  pD := 𝟙 _
  pD_idem := Category.id_comp _
  support r hr := ObjectProperty.hom_ext _ (by
    have := X.support r hr
    rw [hpD] at this
    exact this)
  j := LTheory.liftHom (K := LTheory.liftComplex U X.bd.C hC) (L := LTheory.liftComplex U X.D hD) X.j
  j_kar := by
    ext r
    apply ObjectProperty.hom_ext
    change X.bd.p.f r ≫ X.j.f r ≫ 𝟙 _ = X.j.f r
    rw [hp, id_f, Category.id_comp, Category.comp_id]
  δφ := LTheory.liftHomotopy (LTheory.homotopyCongr X.δφ rfl rfl)
  δφ_kar r r' := ObjectProperty.hom_ext _ (by
    erw [dualHom_id, id_f, id_f, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom, ObjectProperty.FullSubcategory.id_hom, Category.id_comp, Category.comp_id])
  symm := by
    funext r r'
    refine ObjectProperty.hom_ext _ ?_
    have h := congrFun (congrFun X.symm r) r'
    erw [transposeHomotopy_hom, LTheory.transposeHomFamily]
    erw [ObjectProperty.units_smul_hom, ObjectProperty.FullSubcategory.comp_hom, bidual_hom_f,
      ObjectProperty.units_smul_hom, ObjectProperty.eqToHom_hom]
    simp only [transposeHomotopy_hom, LTheory.transposeHomFamily, bidual_hom_f] at h
    exact h
  poincare := by
    have hp' : (X.bd.lift hC).p = 𝟙 _ := by
      ext r
      change X.bd.p.f r = 𝟙 (X.bd.C.X r)
      rw [hp]; rfl
    simp only [hp']
    erw [coneMap_id, dualHom_id]
    apply isKarEquiv_of_map
    have hX := X.poincare
    simp only [hp, hpD, coneMap_id, dualHom_id] at hX
    let LD : ChainComplex (A.sub U) ℤ := LTheory.liftComplex U X.D hD
    let LB : ChainComplex (A.sub U) ℤ := LTheory.liftComplex U X.bd.C hC
    let lj : LB ⟶ LD := LTheory.liftHom (K := LTheory.liftComplex U X.bd.C hC) (L := LTheory.liftComplex U X.D hD) X.j
    let lδ : Homotopy (Compression.dualHom (A.sub U).inv N lj ≫ (X.bd.lift hC).φ ≫ lj) 0 := LTheory.liftHomotopy (LTheory.homotopyCongr X.δφ rfl rfl)
    have e₂ := (A.subIncl U).dualHom_coneComparison_comp_relDuality lδ
    have e₃ : (A.subIncl U).mapRel lδ = X.δφ := by
      ext r r'
      erw [LTheory.InvFunctor.mapRel_hom]
      rfl
    rw [e₃] at e₂
    have e₅ : (A.subIncl U).mapH (LTheory.relDuality lδ) =
        ((A.subIncl U).mapDualIso (N + 1) _).hom ≫
          Compression.dualHom A.inv (N + 1) ((A.subIncl U).coneComparison _) ≫ LTheory.relDuality X.δφ := by
      erw [e₂, LTheory.InvFunctor.mapDual_eq, Iso.hom_inv_id_assoc]
    change LTheory.IsKarEquiv _ _ ((A.subIncl U).mapH _)
    erw [e₅]
    haveI : IsIso (Compression.dualHom A.inv (N + 1) ((A.subIncl U).coneComparison (LTheory.liftHom
        (K := LTheory.liftComplex U X.bd.C hC) (L := LTheory.liftComplex U X.D hD) X.j))) :=
      inferInstanceAs (IsIso (LTheory.dualIso A.inv (N + 1)
        (asIso ((A.subIncl U).coneComparison _))).hom)
    exact (@LTheory.IsKarEquiv.of_isIso _ _ _ _ _ _ (Iso.isIso_hom _)).comp
      ((LTheory.IsKarEquiv.of_isIso _).comp hX (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _)) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _)

variable (X : LTheory.SymPair A.inv N) (hp : X.bd.p = 𝟙 _) (hpD : X.pD = 𝟙 _)
  (hC : ∀ r, U (X.bd.C.X r)) (hD : ∀ r, U (X.D.X r))

@[simp] theorem SymPair.liftSub_bd : (X.liftSub hp hpD hC hD).bd = X.bd.lift hC := rfl
@[simp] theorem SymPair.liftSub_pD : (X.liftSub hp hpD hC hD).pD = 𝟙 _ := rfl

theorem SymPair.liftSub_top (r : ℤ) : ((X.liftSub hp hpD hC hD).top r).hom = X.top r := by
  simp only [LTheory.SymPair.top, LTheory.relTop, LTheory.SymPair.liftSub, XIsoOfEq, eqToIso.hom]
  erw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom]
  · rfl
  · exact congrArg _ (by omega)

theorem SymPair.liftSub_map_top (r : ℤ) :
    ((X.liftSub hp hpD hC hD).map (A.subIncl U)).top r = X.top r := by
  rw [LTheory.SymPair.map_top]
  exact X.liftSub_top hp hpD hC hD r

theorem SymPair.isometric_toQuot_liftSub (F : LTheory.KaroubiFiltration A)
    (hU : ∀ r, F.U (((X.liftSub hp hpD hC hD).map (A.subIncl U)).bd.C.X r))
    (P : LTheory.SymPoincare A.inv (N + 1)) (i : X.D ⟶ P.C) (hP : P.p = 𝟙 _)
    (t : ∀ r, P.C.X r ⟶ X.D.X r) (ht : ∀ r, i.f r ≫ t r = 𝟙 _)
    (hc : ∀ r, LTheory.FactorsThrough F.U (𝟙 _ - t r ≫ i.f r))
    (hcap : ∀ r, LTheory.FactorsThrough F.U ((Compression.dualHom A.inv (N + 1) i).f r ≫ X.top r ≫ i.f r - P.φ.f r)) :
    LTheory.SymPoincare.Isometric (((X.liftSub hp hpD hC hD).map (A.subIncl U)).toQuot F hU)
      (P.map F.proj) := by
  refine LTheory.SymPair.isometric_toQuot_of_split F _ hU P i ?_ hP t ht hc fun r ↦ ?_
  · ext r; rfl
  · rw [LTheory.SymPair.liftSub_map_top]
    exact hcap r

theorem SymPair.isometric_toQuot_liftSub_sub {U₂ U₃ : ObjectProperty A} [LTheory.IsAdditiveSub U₂]
    [U₂.IsStableUnderRetracts] [LTheory.IsAdditiveSub U₃] (h₁₂ : ∀ x, U x → U₂ x)
    (h₃₂ : ∀ x, U₃ x → U₂ x) (F : LTheory.KaroubiFiltration A) (hF : ∀ x, F.U x → U₂ x)
    (hU : ∀ r, (F.restrict U₂).U
      (((X.liftSub hp hpD hC hD).map (A.subMap h₁₂)).bd.C.X r))
    (P : LTheory.SymPoincare A.inv (N + 1)) (hP₃ : ∀ r, U₃ (P.C.X r)) (i : X.D ⟶ P.C) (hP : P.p = 𝟙 _)
    (t : ∀ r, P.C.X r ⟶ X.D.X r) (ht : ∀ r, i.f r ≫ t r = 𝟙 _)
    (hc : ∀ r, LTheory.FactorsThrough F.U (𝟙 _ - t r ≫ i.f r))
    (hcap : ∀ r, LTheory.FactorsThrough F.U ((Compression.dualHom A.inv (N + 1) i).f r ≫ X.top r ≫ i.f r - P.φ.f r)) :
    LTheory.SymPoincare.Isometric (((X.liftSub hp hpD hC hD).map (A.subMap h₁₂)).toQuot (F.restrict U₂) hU)
      (((P.lift hP₃).map (A.subMap h₃₂)).map (F.restrict U₂).proj) := by
  refine LTheory.SymPair.isometric_toQuot_of_split (F.restrict U₂) _ hU _
    (LTheory.liftHom (K := ((X.liftSub hp hpD hC hD).map (A.subMap h₁₂)).D)
      (L := ((P.lift hP₃).map (A.subMap h₃₂)).C) i) ?_ ?_ (fun r ↦ ObjectProperty.homMk (t r))
    (fun r ↦ ObjectProperty.hom_ext _ (ht r)) (fun r ↦ ?_) (fun r ↦ ?_)
  · ext r; rfl
  · ext r
    apply ObjectProperty.hom_ext
    change P.p.f r = 𝟙 _
    rw [hP]; rfl
  · rw [LTheory.KaroubiFiltration.factorsThrough_restrict_iff F hF]
    exact hc r
  · rw [LTheory.KaroubiFiltration.factorsThrough_restrict_iff F hF]
    refine (congrArg (LTheory.FactorsThrough F.U) ?_).mpr (hcap r)
    have hT : (((X.liftSub hp hpD hC hD).map (A.subMap h₁₂)).top r).hom = X.top r := by
      rw [LTheory.SymPair.map_top]; exact X.liftSub_top hp hpD hC hD r
    change (Compression.dualHom A.inv (N + 1) i).f r ≫
      (((X.liftSub hp hpD hC hD).map (A.subMap h₁₂)).top r).hom ≫ i.f r - P.φ.f r = _
    rw [hT]
    rfl

namespace SymPoincare

variable {P Q : LTheory.SymPoincare A.inv N} (hP : ∀ r, U (P.C.X r)) (hQ : ∀ r, U (Q.C.X r))

def HomotopyIsometry.lift (e : SymPoincare.HomotopyIsometry P Q) : SymPoincare.HomotopyIsometry (P.lift hP) (Q.lift hQ) where
  f := LTheory.liftHom (K := LTheory.liftComplex U P.C hP) (L := LTheory.liftComplex U Q.C hQ) e.f
  g := LTheory.liftHom (K := LTheory.liftComplex U Q.C hQ) (L := LTheory.liftComplex U P.C hP) e.g
  f_kar := by ext r; exact congrArg (fun g ↦ g.f r) e.f_kar
  g_kar := by ext r; exact congrArg (fun g ↦ g.f r) e.g_kar
  fg := LTheory.liftHomotopy (LTheory.homotopyCongr e.fg rfl rfl)
  gf := LTheory.liftHomotopy (LTheory.homotopyCongr e.gf rfl rfl)
  conj := LTheory.liftHomotopy (LTheory.homotopyCongr e.conj rfl rfl)

omit [LTheory.IsAdditiveSub U] in
theorem Isometric.lift (h : SymPoincare.Isometric P Q) : SymPoincare.Isometric (P.lift hP) (Q.lift hQ) :=
  ⟨h.some.lift hP hQ⟩

end SymPoincare

end HSFormal.LTheory
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.EndClass
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Filter Matrix CategoryTheory HSFormal.LTheory HSFormal.Compression AsymptoticCategory

namespace BasedComplex

instance EndClass.isIsometricSMul_punit (H : Type*) [SMul H PUnit] [PseudoEMetricSpace PUnit] :
    IsIsometricSMul H PUnit := ⟨fun _ ↦ isometry_subsingleton⟩

namespace ControlledSeq

theorem PropTendsto.punit {C D : ℕ → Cubical.BasedComplex} (u : ∀ i, Matrix (D i).X (C i).X ℚ)
    (a : ∀ i, (C i).X → PUnit.{1}) (b : ∀ i, (D i).X → PUnit.{1}) : BasedComplex.PropTendsto u a b :=
  tendsto_zero_of_forall_eq_zero fun _ ↦ prop_punit _ _ _

variable {Y : Type} [PseudoEMetricSpace Y]

def toPt (A : BasedComplex.ControlledSeq Y) : BasedComplex.ControlledSeq PUnit.{1} where
  C := A.C
  label _ _ := PUnit.unit
  tendsto_d := PropTendsto.punit _ _ _

variable {A : BasedComplex.ControlledSeq Y} {N : ℕ} {hN : A.DimLE N}

def SymDuality.toPt (P : A.SymDuality N hN) : A.toPt.SymDuality N hN :=
  ControlledSeq.SymDuality.ofSeq P.term (PropTendsto.punit _ _ _) (PropTendsto.punit _ _ _)
    (PropTendsto.punit _ _ _) (PropTendsto.punit _ _ _)

theorem PropTendsto.const {C D : ℕ → Cubical.BasedComplex} (u : ∀ i, Matrix (D i).X (C i).X ℚ)
    (ℓ : ℕ → Y) : BasedComplex.PropTendsto u (fun i (_ : (C i).X) ↦ ℓ i) (fun i (_ : (D i).X) ↦ ℓ i) :=
  tendsto_zero_of_forall_eq_zero fun _ ↦
    le_antisymm (prop_le_iff.mpr fun _ _ _ ↦ by simp) bot_le

def cpConst (ℓ : ℕ → Y) : BasedComplex.ControlledSeq Y where
  C _ := BasedComplex.CPcell
  label i _ := ℓ i
  tendsto_d := PropTendsto.const _ ℓ

theorem cpConst_dimLE (ℓ : ℕ → Y) : (cpConst ℓ).DimLE 4 := fun _ ↦ BasedComplex.CPcell.dimLE

def cpConstDuality (ℓ : ℕ → Y) : (cpConst ℓ).SymDuality 4 (cpConst_dimLE ℓ) :=
  ControlledSeq.SymDuality.ofSeq (fun _ ↦ BasedComplex.CPcell.duality) (PropTendsto.const _ ℓ) (PropTendsto.const _ ℓ)
    (PropTendsto.const _ ℓ) (PropTendsto.const _ ℓ)

variable {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H Y] [IsIsometricSMul H Y]

theorem SymDuality.symPoincare_map_forgetControl (P : A.SymDuality N hN) :
    (P.symPoincare π).map (AsymptoticCategory.forgetControl π Y) = P.toPt.symPoincare π :=
  rfl

end ControlledSeq

end BasedComplex
end HSFormal.Cubical

namespace HSFormal.LTheory.FreeQG

open CategoryTheory AsymptoticObject

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]

lemma factor_map_idem_self (M : LTheory.prodFreeQG G) (i : ℕ) :
    (FreeQG.factor G i).F.map (FreeQG.idem M {i}) = 𝟙 _ := by
  classical
  refine LTheory.PermRep.hom_ext ?_
  change (FreeQG.idem M {i}).1 i = _
  rw [idem_val, if_pos (Set.mem_singleton i)]
  exact one_eq_one

def evalFactorIso (i : ℕ) :
    LTheory.InvCat.UnitaryIso (LTheory.evalQG G i ≫ FreeQG.factorFS G i) (FreeQG.factor G i) where
  iso := NatIso.ofComponents (fun M ↦
    { hom := (FreeQG.factor G i).F.map (FreeQG.inc M {i})
      inv := (FreeQG.factor G i).F.map (FreeQG.prj M {i})
      hom_inv_id := by
        erw [← CategoryTheory.Functor.map_comp, inc_prj]; exact (FreeQG.factor G i).F.map_id _
      inv_hom_id := by
        erw [← CategoryTheory.Functor.map_comp, prj_inc, factor_map_idem_self] })
    fun {M N} f ↦ by
      change (FreeQG.factor G i).F.map (FreeQG.inc M {i} ≫ f ≫ FreeQG.prj N {i}) ≫ (FreeQG.factor G i).F.map (FreeQG.inc N {i}) =
        (FreeQG.factor G i).F.map (FreeQG.inc M {i}) ≫ (FreeQG.factor G i).F.map f
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Category.assoc,
        Category.assoc, prj_inc, ← idem_comm, ← Category.assoc, inc_idem]
  star_hom M := by
    change (LTheory.PermRep.invCat (G i) (G i)).inv.star ((FreeQG.factor G i).F.map (FreeQG.inc M {i})) =
      (FreeQG.factor G i).F.map (FreeQG.prj M {i})
    rw [← (FreeQG.factor G i).map_star, star_inc]

end HSFormal.LTheory.FreeQG

namespace HSFormal.Cubical.BasedComplex.ControlledSeq

open CategoryTheory HSFormal.LTheory HSFormal.LTheory.FreeQG HSFormal.Compression
open scoped Kronecker

abbrev πpt : ∀ _ : ℕ, Unit →* Unit := fun _ ↦ 1

variable {A B : BasedComplex.ControlledSeq PUnit.{1}}

theorem factor_map_hom (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu : BasedComplex.PropTendsto u A.label B.label)
    (r r' : ℤ) (i : ℕ) :
    (HSFormal.LTheory.FreeQG.factor (fun _ ↦ Unit) i).F.map (ControlledSeq.hom πpt u hu r r') =
      (LTheory.PermRep.matRealization Unit Unit).mat (Cubical.MatRealization.blk (u i)
        (fun σ ↦ ((A.C i).deg σ : ℤ) = r) fun σ ↦ ((B.C i).deg σ : ℤ) = r') := by
  refine LTheory.PermRep.hom_ext ?_
  ext ⟨k, ⟨⟩⟩ ⟨k', ⟨⟩⟩
  change (ControlledSeq.hom πpt u hu r r').1 i (k, ()) (k', ()) = LTheory.PermRep.kronOne Unit _ (k, ()) (k', ())
  simp [hom_val, ControlledSeq.block, LTheory.PermRep.kronOne, BasedComplex.cellEquiv] <;> rfl

variable {N : ℕ} {hN : A.DimLE N}

abbrev SymDuality.prodSymPoincare (P : A.SymDuality N hN) :
    LTheory.SymPoincare (LTheory.prodFreeQG fun _ ↦ Unit).inv N :=
  P.symPoincareObj πpt

lemma SymDuality.prodSymPoincare_map_factor_p (P : A.SymDuality N hN) (i : ℕ) :
    (P.prodSymPoincare.map (HSFormal.LTheory.FreeQG.factor (fun _ ↦ Unit) i)).p = 𝟙 _ := by
  ext r : 1
  exact (HSFormal.LTheory.FreeQG.factor (fun _ ↦ Unit) i).F.map_id _

def SymDuality.factorIsometry (P : A.SymDuality N hN) (i : ℕ) :
    (P.prodSymPoincare.map (HSFormal.LTheory.FreeQG.factor (fun _ ↦ Unit) i)).HomotopyIsometry
      ((LTheory.PermRep.matRealization Unit Unit).symPoincare (P.term i)) := by
  let e : (P.prodSymPoincare.map (HSFormal.LTheory.FreeQG.factor (fun _ ↦ Unit) i)).C ≅
      ((LTheory.PermRep.matRealization Unit Unit).symPoincare (P.term i)).C :=
    HomologicalComplex.Hom.isoOfComponents (fun r ↦ Iso.refl _) fun r r' _ ↦ by
      change 𝟙 _ ≫ (LTheory.PermRep.matRealization Unit Unit).mat _ =
        (HSFormal.LTheory.FreeQG.factor _ i).F.map (ControlledSeq.hom πpt _ A.tendsto_d r r') ≫ 𝟙 _
      erw [factor_map_hom, Category.id_comp, Category.comp_id]
  have hp := P.prodSymPoincare_map_factor_p i
  have hp' : ((LTheory.PermRep.matRealization Unit Unit).symPoincare (P.term i)).p = 𝟙 _ := rfl
  refine LTheory.SymPoincare.HomotopyIsometry.ofEq e.hom e.inv ?_ ?_ ?_ ?_ ?_
  · rw [hp, hp', Category.id_comp, Category.comp_id]
  · rw [hp, hp', Category.id_comp, Category.comp_id]
  · rw [e.hom_inv_id, hp]
  · rw [e.inv_hom_id, hp']
  · ext r : 1
    change (LTheory.PermRep.inv Unit Unit).star (𝟙 _) ≫ (HSFormal.LTheory.FreeQG.factor _ i).F.map ((ControlledSeq.dualityMap πpt hN P.hom).f r) ≫
      𝟙 _ = ((LTheory.PermRep.matRealization Unit Unit).dualityMap (P.term i).hom).f r
    erw [(LTheory.PermRep.inv Unit Unit).star_id, Category.id_comp, Category.comp_id, dualityMap_f,
      Cubical.MatRealization.dualityMap_f, factor_map_hom]
    rfl

end HSFormal.Cubical.BasedComplex.ControlledSeq

namespace HSFormal.Cubical.BasedComplex

open HSFormal.LTheory

def SymDuality.basedSig {C : Cubical.BasedComplex} {hC : C.DimLE 4} (D : BasedComplex.SymDuality C 4 hC) : ℤ :=
  LTheory.PermRep.sigHom 2 (by norm_num) even_two
    (LTheory.Lconc.cls ((LTheory.PermRep.matRealization Unit Unit).symPoincare D))

theorem CPcell.basedSig_duality : BasedComplex.CPcell.duality.basedSig = 1 := by
  apply Int.cast_injective (α := ℂ)
  rw [BasedComplex.SymDuality.basedSig, ← LTheory.PermRep.signHom_apply_one, LTheory.PermRep.signHom_cls, Int.cast_one]
  exact LTheory.PermRep.cpSymPoincare_unit_sign₄_one

end HSFormal.Cubical.BasedComplex

namespace HSFormal.Cubical

open Matrix CategoryTheory HSFormal.Compression HSFormal.LTheory

namespace BasedComplex

variable {C C' : Cubical.BasedComplex}

def permMat (e : C.X ≃ C'.X) : Matrix C'.X C.X ℚ := Matrix.of fun a b ↦ if a = e b then 1 else 0

theorem mul_permMat (e : C.X ≃ C'.X) {κ : Type*} (M : Matrix κ C'.X ℚ) :
    M * permMat e = Matrix.of fun a b ↦ M a (e b) := by
  ext a b; simp [permMat, mul_apply]

theorem permMat_mul (e : C.X ≃ C'.X) {κ : Type*} (M : Matrix C.X κ ℚ) :
    permMat e * M = Matrix.of fun a b ↦ M (e.symm a) b := by
  ext a b
  simp only [permMat, mul_apply, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e.symm a) (fun x _ hx ↦ if_neg fun h ↦ hx (by simp [h]))
    (by simp), if_pos (e.apply_symm_apply a).symm]

theorem permMat_transpose (e : C.X ≃ C'.X) : (permMat e)ᵀ = permMat e.symm := by
  ext a b; simp [permMat, Equiv.eq_symm_apply, eq_comm]

def Hom.ofEquiv (e : C.X ≃ C'.X) (hdeg : ∀ σ, C'.deg (e σ) = C.deg σ)
    (hd : ∀ σ τ, C'.d (e σ) (e τ) = C.d σ τ) : BasedComplex.Hom C C' where
  f := permMat e
  deg0 σ τ h := by
    obtain rfl : σ = e τ := by by_contra h'; exact h (by simp [permMat, h'])
    simp [hdeg]
  comm := by
    rw [mul_permMat, permMat_mul]
    ext a b
    simp only [of_apply]
    rw [← hd, e.apply_symm_apply]

end BasedComplex
end HSFormal.Cubical

namespace HSFormal.Cubical.MatRealization

open CategoryTheory Matrix HSFormal.Compression HSFormal.LTheory BasedComplex

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V}
  (R : Cubical.MatRealization J) {N : ℕ} {C C' : Cubical.BasedComplex} {hC : C.DimLE N} {hC' : C'.DimLE N}

def symPoincareIsometry (D : BasedComplex.SymDuality C N hC) (D' : BasedComplex.SymDuality C' N hC') (F : BasedComplex.Hom C C')
    (G : BasedComplex.Hom C' C) (hGF : G.f * F.f = 1) (hFG : F.f * G.f = 1)
    (hφ : F.f * D.hom.f * F.fᵀ = D'.hom.f) :
    (R.symPoincare D).HomotopyIsometry (R.symPoincare D') :=
  LTheory.SymPoincare.HomotopyIsometry.ofEq (R.hom F) (R.hom G)
    (by change 𝟙 _ ≫ R.hom F ≫ 𝟙 _ = _; simp)
    (by change 𝟙 _ ≫ R.hom G ≫ 𝟙 _ = _; simp)
    (by erw [← R.hom_comp, show G.comp F = Hom.id C from Hom.ext hGF, R.hom_id])
    (by erw [← R.hom_comp, show F.comp G = Hom.id C' from Hom.ext hFG, R.hom_id])
    (by
      ext r
      simp only [HomologicalComplex.comp_f, dualHom_f, symPoincare_φ, dualityMap_f, hom_f,
        R.star_mat, blk_transpose]
      erw [← R.mat_mul, ← R.mat_mul, blk_mul _ _ fun κ σ h hσ ↦ ?_, blk_mul _ _ fun κ σ h hσ ↦ ?_,
        ← hφ, Matrix.mul_assoc]
      · have h₁ := F.deg0 σ κ h
        change (C'.deg σ : ℤ) = _ at hσ
        change (C.deg κ : ℤ) = _
        omega
      · have h₁ : (C.deg κ : ℤ) = ((N - C.deg σ : ℕ) : ℤ) + 0 := D.hom.deg0 κ σ h
        have h₂ := hC σ
        change (C.deg σ : ℤ) = _ at hσ
        change (C.deg κ : ℤ) = _
        omega)

end HSFormal.Cubical.MatRealization

namespace HSFormal.Cubical.BasedComplex

open Matrix HSFormal.LTheory

variable {C C' : Cubical.BasedComplex}

theorem permMat_symm_mul (e : C.X ≃ C'.X) : permMat e.symm * permMat e = 1 := by
  rw [permMat_mul]
  ext a b
  simp [permMat, one_apply, e.injective.eq_iff]

theorem SymDuality.basedSig_eq_of_equiv {hC : C.DimLE 4} {hC' : C'.DimLE 4}
    (D : BasedComplex.SymDuality C 4 hC) (D' : BasedComplex.SymDuality C' 4 hC') (e : C.X ≃ C'.X)
    (hdeg : ∀ σ, C'.deg (e σ) = C.deg σ) (hd : ∀ σ τ, C'.d (e σ) (e τ) = C.d σ τ)
    (hφ : ∀ σ τ, D'.hom.f (e σ) (e τ) = D.hom.f σ τ) : D'.basedSig = D.basedSig := by
  have hdeg' (σ : C'.X) : C.deg (e.symm σ) = C'.deg σ := by
    rw [← hdeg, e.apply_symm_apply]
  have hd' (σ τ : C'.X) : C.d (e.symm σ) (e.symm τ) = C'.d σ τ := by
    rw [← hd, e.apply_symm_apply, e.apply_symm_apply]
  refine (congrArg (LTheory.PermRep.sigHom 2 (by norm_num) even_two) (LTheory.Lconc.cls_eq_of_isometry
    ((LTheory.PermRep.matRealization Unit Unit).symPoincareIsometry D D' (BasedComplex.Hom.ofEquiv e hdeg hd)
      (BasedComplex.Hom.ofEquiv e.symm hdeg' hd') (permMat_symm_mul e) (by simpa [BasedComplex.Hom.ofEquiv] using permMat_symm_mul e.symm)
      ?_))).symm
  have key (M : Matrix C.X C.X ℚ) :
      permMat e * M * (permMat e)ᵀ = of fun a b ↦ M (e.symm a) (e.symm b) := by
    rw [permMat_transpose, mul_permMat, permMat_mul]
    rfl
  refine (key D.hom.f).trans ?_
  ext a b
  rw [of_apply, ← hφ, e.apply_symm_apply, e.apply_symm_apply]

theorem SymDuality.basedSig_eq_one_of_equiv_CPcell {hC' : C'.DimLE 4} (D' : BasedComplex.SymDuality C' 4 hC')
    (e : BasedComplex.CPcell.X ≃ C'.X) (hdeg : ∀ σ, C'.deg (e σ) = BasedComplex.CPcell.deg σ)
    (hd : ∀ σ τ, C'.d (e σ) (e τ) = BasedComplex.CPcell.d σ τ)
    (hφ : ∀ σ τ, D'.hom.f (e σ) (e τ) = BasedComplex.CPcell.φ.f σ τ) : D'.basedSig = 1 :=
  (BasedComplex.SymDuality.basedSig_eq_of_equiv BasedComplex.CPcell.duality D' e hdeg hd hφ).trans BasedComplex.CPcell.basedSig_duality

end HSFormal.Cubical.BasedComplex

namespace HSFormal.LTheory.LowerLTheory

open CategoryTheory Filter HSFormal.Cubical HSFormal.Cubical.BasedComplex
  HSFormal.Cubical.BasedComplex.ControlledSeq
  FreeQG HSFormal.AsymptoticCategory

variable (𝕃 : LTheory.LowerLTheory) {H : Type} [Group H]

theorem σtail_symPoincare_pt {A : HSFormal.Cubical.BasedComplex.ControlledSeq PUnit.{1}} {hN : A.DimLE 4}
    (P : A.SymDuality 4 hN) :
    𝕃.σtail (HSFormal.scalarHom H) (𝕃.cls _ 4 (LTheory.Lconc.cls (P.symPoincare (HSFormal.scalarHom H)))) =
      ((fun i ↦ (P.term i).basedSig : ℕ → ℤ) : Germ atTop ℤ) := by
  have h : P.symPoincare (HSFormal.scalarHom H) = P.prodSymPoincare.map (LTheory.toPoint _ (HSFormal.scalarHom H)) := rfl
  rw [h, ← LTheory.Lconc.map_cls, 𝕃.cls_map, σtail_toPoint]
  congr 1
  funext i
  rw [coord_cls, FreeQG.sigAt, AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply (LTheory.Lconc.map _),
    ← LTheory.Lconc.map_comp, LTheory.Lconc.map_eq_of_unitaryIso (evalFactorIso i), LTheory.Lconc.map_cls,
    LTheory.Lconc.cls_eq_of_isometry (P.factorIsometry i)]
  rfl

theorem σtail_forgetControl_symPoincare {Y : Type} [PseudoEMetricSpace Y] [MulAction H Y]
    [IsIsometricSMul H Y] {A : HSFormal.Cubical.BasedComplex.ControlledSeq Y} {hN : A.DimLE 4} (P : A.SymDuality 4 hN) :
    𝕃.σtail (HSFormal.scalarHom H) (𝕃.map (AsymptoticCategory.forgetControl (HSFormal.scalarHom H) Y) 4
        (𝕃.cls _ 4 (LTheory.Lconc.cls (P.symPoincare (HSFormal.scalarHom H))))) =
      ((fun i ↦ (P.term i).basedSig : ℕ → ℤ) : Germ atTop ℤ) := by
  erw [← 𝕃.cls_map, LTheory.Lconc.map_cls, P.symPoincare_map_forgetControl, σtail_symPoincare_pt]
  rfl

theorem isSignTail_σtail_forgetControl {Y : Type} [PseudoEMetricSpace Y] [MulAction H Y]
    [IsIsometricSMul H Y] {A : HSFormal.Cubical.BasedComplex.ControlledSeq Y} {hN : A.DimLE 4} (P : A.SymDuality 4 hN)
    (h : ∀ᶠ i in atTop, IsUnit (P.term i).basedSig) :
    HSFormal.IsSignTail (𝕃.σtail (HSFormal.scalarHom H) (𝕃.map (AsymptoticCategory.forgetControl (HSFormal.scalarHom H) Y) 4
        (𝕃.cls _ 4 (LTheory.Lconc.cls (P.symPoincare (HSFormal.scalarHom H)))))) := by
  rw [σtail_forgetControl_symPoincare]
  exact isSignTail_coe.mpr h

variable (H) in

def endClass : 𝕃.L (LTheory.asymptoticInvCat (HSFormal.scalarHom H) PUnit) 4 :=
  𝕃.cls _ 4 (LTheory.Lconc.cls ((cpConstDuality fun _ ↦ PUnit.unit).symPoincare (HSFormal.scalarHom H)))

theorem map_forgetControl_cpConst {Y : Type} [PseudoEMetricSpace Y] [MulAction H Y]
    [IsIsometricSMul H Y] (ℓ : ℕ → Y) :
    𝕃.map (AsymptoticCategory.forgetControl (HSFormal.scalarHom H) Y) 4
        (𝕃.cls _ 4 (LTheory.Lconc.cls ((cpConstDuality ℓ).symPoincare (HSFormal.scalarHom H)))) =
      𝕃.endClass H := by
  rw [← 𝕃.cls_map, LTheory.Lconc.map_cls]
  rfl

theorem σtail_endClass : 𝕃.σtail (HSFormal.scalarHom H) (𝕃.endClass H) = 1 := by
  rw [endClass, σtail_symPoincare_pt]
  exact congrArg _ (funext fun _ ↦ HSFormal.Cubical.BasedComplex.CPcell.basedSig_duality)

theorem endClass_isSignTail : HSFormal.IsSignTail (𝕃.σtail (HSFormal.scalarHom H) (𝕃.endClass H)) := by
  rw [σtail_endClass]
  exact isSignTail_coe.mpr (Eventually.of_forall fun _ ↦ isUnit_one)

theorem isSignTail_σtail_map_forgetControl {Y : Type} [PseudoEMetricSpace Y] [MulAction H Y]
    [IsIsometricSMul H Y] {B : LTheory.InvCat} (Φ : B ⟶ LTheory.asymptoticInvCat (HSFormal.scalarHom H) Y)
    (z : 𝕃.L B 4) {A : HSFormal.Cubical.BasedComplex.ControlledSeq Y} {hN : A.DimLE 4} (P : A.SymDuality 4 hN) (u : ℤˣ)
    (hz : 𝕃.map Φ 4 z = u • 𝕃.cls _ 4 (LTheory.Lconc.cls (P.symPoincare (HSFormal.scalarHom H))))
    (h : ∀ᶠ i in atTop, IsUnit (P.term i).basedSig) :
    HSFormal.IsSignTail (𝕃.σtail (HSFormal.scalarHom H) (𝕃.map (Φ ≫ AsymptoticCategory.forgetControl (HSFormal.scalarHom H) Y) 4 z)) := by
  rw [← map_map, hz, Units.smul_def, map_zsmul, map_zsmul, ← Units.smul_def]
  exact (𝕃.isSignTail_σtail_forgetControl P h).units_smul u

theorem isSignTail_σtail_map_forgetControl_cpConst {Y : Type} [PseudoEMetricSpace Y]
    [MulAction H Y] [IsIsometricSMul H Y] {B : LTheory.InvCat} (Φ : B ⟶ LTheory.asymptoticInvCat (HSFormal.scalarHom H) Y)
    (z : 𝕃.L B 4) (ℓ : ℕ → Y) (u : ℤˣ)
    (hz : 𝕃.map Φ 4 z = u • 𝕃.cls _ 4 (LTheory.Lconc.cls ((cpConstDuality ℓ).symPoincare (HSFormal.scalarHom H)))) :
    HSFormal.IsSignTail (𝕃.σtail (HSFormal.scalarHom H) (𝕃.map (Φ ≫ AsymptoticCategory.forgetControl (HSFormal.scalarHom H) Y) 4 z)) :=
  𝕃.isSignTail_σtail_map_forgetControl Φ z _ u hz
    (Eventually.of_forall fun _ ↦ HSFormal.Cubical.BasedComplex.CPcell.basedSig_duality ▸ isUnit_one)

end HSFormal.LTheory.LowerLTheory
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CutRealize
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Filter Matrix CategoryTheory CategoryTheory.Limits HSFormal.LTheory HSFormal.Compression
open scoped ENNReal Topology

namespace BasedComplex

section BasedPair

variable {C : Cubical.BasedComplex} {N : ℕ} (hC : C.DimLE (N + 1)) (T : Matrix C.X C.X ℚ)

theorem d_mul_defect : C.d * defect C (N + 1) hC T = -(defect C (N + 1) hC T * (C.dual (N + 1) hC).d) := by
  rw [defect, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, C.d_d, Matrix.zero_mul,
    Matrix.mul_assoc T, (C.dual (N + 1) hC).d_d, Matrix.mul_zero, Matrix.mul_assoc]
  abel

variable {T}
variable (hTdeg : ∀ σ τ, T σ τ ≠ 0 → C.deg σ + C.deg τ = N + 1)
  (hT : ∀ σ τ, ((-1 : ℚ) ^ (N + 1 + 1)) ^ C.deg σ * T τ σ = T σ τ)

include hTdeg in

theorem defect_deg {σ τ : C.X} (h : defect C (N + 1) hC T σ τ ≠ 0) :
    C.deg σ + C.deg τ = N := by
  rw [defect, Matrix.sub_apply] at h
  by_cases h₁ : (C.d * T) σ τ = 0
  · rw [h₁, zero_sub, neg_ne_zero] at h
    obtain ⟨κ, hκ⟩ := exists_mul_apply_ne_zero h
    have e₁ := hTdeg _ _ hκ.1
    have e₂ := (C.dual (N + 1) hC).d_deg _ _ hκ.2
    have := hC τ
    have := hC κ
    change N + 1 - C.deg τ = N + 1 - C.deg κ + 1 at e₂
    omega
  · obtain ⟨κ, hκ⟩ := exists_mul_apply_ne_zero h₁
    have e₁ := C.d_deg _ _ hκ.1
    have e₂ := hTdeg _ _ hκ.2
    omega

include hTdeg hT in
theorem defect_term₁ (σ τ κ : C.X) :
    ((-1 : ℚ) ^ (N + 1)) ^ C.deg σ * (C.d τ κ * T κ σ) =
      -(T σ κ * (C.dual (N + 1) hC).d κ τ) := by
  rw [dual_d_apply]
  by_cases hd : C.d τ κ = 0
  · simp [hd]
  by_cases h0 : T σ κ = 0
  · rw [← hT κ σ, h0]; simp
  have e₁ := C.d_deg _ _ hd
  have e₂ := hTdeg _ _ h0
  rw [← hT κ σ, e₁]
  have hs := cut_sign₂ (a := C.deg σ) (b := C.deg τ) (N := N) (by omega)
  linear_combination (C.d τ κ * T σ κ) * hs

include hTdeg hT in
theorem defect_term₂ (σ τ κ : C.X) :
    ((-1 : ℚ) ^ (N + 1)) ^ C.deg σ * (T τ κ * (C.dual (N + 1) hC).d κ σ) =
      -(C.d σ κ * T κ τ) := by
  rw [dual_d_apply]
  by_cases hd : C.d σ κ = 0
  · simp [hd]
  by_cases h0 : T κ τ = 0
  · rw [← hT τ κ, h0]; simp
  have e₁ := C.d_deg _ _ hd
  have e₂ := hTdeg _ _ h0
  rw [← hT τ κ]
  have hs := cut_sign₁ (a := C.deg σ) (b := C.deg τ) (N := N) (by omega)
  linear_combination (C.d σ κ * T κ τ) * hs

include hTdeg hT in

theorem defect_symm (σ τ : C.X) :
    ((-1 : ℚ) ^ (N + 1)) ^ C.deg σ * defect C (N + 1) hC T τ σ = defect C (N + 1) hC T σ τ := by
  simp only [defect, Matrix.sub_apply, mul_apply, mul_sub, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun κ _ ↦ defect_term₁ hC hTdeg hT σ τ κ,
    Finset.sum_congr rfl fun κ _ ↦ defect_term₂ hC hTdeg hT σ τ κ, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib]
  ring

variable {S : C.X → Prop} [DecidablePred S] (hS : C.IsSub S)
  (hsupp : ∀ σ τ, defect C (N + 1) hC T σ τ ≠ 0 → S σ ∧ S τ)

include hTdeg hsupp in

def bdHomB (hSN : (C.restrict S hS.isLocallyClosed).DimLE N) :
    BasedComplex.Hom ((C.restrict S hS.isLocallyClosed).dual N hSN) (C.restrict S hS.isLocallyClosed) where
  f := (defect C (N + 1) hC T).submatrix Subtype.val Subtype.val
  deg0 σ τ h := by
    have := defect_deg hC hTdeg h
    have h' : C.deg τ.1 ≤ N := hSN τ
    change (C.deg σ.1 : ℤ) = ((N - C.deg τ.1 : ℕ) : ℤ) + 0
    omega
  comm := by
    ext σ τ
    have hd := congr_fun (congr_fun (d_mul_defect hC T) σ.1) τ.1
    rw [Matrix.neg_apply, mul_apply, mul_apply] at hd
    have key : ∀ x : {σ // S σ}, ((C.restrict S hS.isLocallyClosed).dual N hSN).d x τ =
        (-1) ^ N * ((-1) ^ C.deg τ.1 * C.d τ.1 x.1) := fun x ↦ dual_d_apply hSN x τ
    rw [mul_apply, mul_apply, Finset.sum_congr rfl fun x _ ↦ congrArg _ (key x)]
    change ∑ x : {σ // S σ}, C.d σ.1 x.1 * defect C (N + 1) hC T x.1 τ.1 =
      ∑ x : {σ // S σ}, defect C (N + 1) hC T σ.1 x.1 * ((-1) ^ N * ((-1) ^ C.deg τ.1 * C.d τ.1 x.1))
    rw [sum_subtype_eq (P := S) (fun κ ↦ C.d σ.1 κ * defect C (N + 1) hC T κ τ.1)
      (fun κ h ↦ (hsupp _ _ (right_ne_zero_of_mul h)).1)]
    rw [sum_subtype_eq (P := S) (fun κ ↦ defect C (N + 1) hC T σ.1 κ *
        ((-1) ^ N * ((-1) ^ C.deg τ.1 * C.d τ.1 κ)))
      (fun κ h ↦ (hsupp _ _ (left_ne_zero_of_mul h)).2), hd, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [dual_d_apply, pow_succ]
    ring

theorem bdHomB_f (hSN : (C.restrict S hS.isLocallyClosed).DimLE N) :
    (bdHomB hC hTdeg hS hsupp hSN).f = (defect C (N + 1) hC T).submatrix Subtype.val Subtype.val :=
  rfl

include hT in
theorem isSymm_bdHomB (hSN : (C.restrict S hS.isLocallyClosed).DimLE N) :
    BasedComplex.IsSymm hSN (bdHomB hC hTdeg hS hsupp hSN) :=
  (isSymm_iff _).mpr fun σ τ ↦ defect_symm hC hTdeg hT σ.1 τ.1

include hTdeg hsupp in

def relHomB : BasedComplex.Hom ((C.restrict (fun σ ↦ ¬S σ) hS.isLocallyClosed_compl).dual (N + 1)
    (hC.restrict _ _)) C where
  f := T.submatrix id Subtype.val
  deg0 σ τ h := by
    have := hTdeg σ τ.1 h
    have := hC τ.1
    change (C.deg σ : ℤ) = ((N + 1 - C.deg τ.1 : ℕ) : ℤ) + 0
    omega
  comm := by
    ext σ τ
    rw [restrict_dual_d hC, mul_submatrix_apply (P := fun σ ↦ ¬S σ)]
    · have h0 : defect C (N + 1) hC T σ τ.1 = 0 := by_contra fun h' ↦ τ.2 (hsupp _ _ h').2
      rw [defect, Matrix.sub_apply, sub_eq_zero] at h0
      simp only [mul_apply, submatrix_apply, id] at h0 ⊢
      exact h0
    · intro κ hκ hSκ
      refine τ.2 (hS _ _ (fun h₀ ↦ right_ne_zero_of_mul hκ ?_) hSκ)
      rw [dual_d_apply, h₀]; ring

theorem relHomB_f :
    (relHomB hC hTdeg hS hsupp).f = T.submatrix id Subtype.val := rfl

end BasedPair

theorem PropTendsto.of_label_eq {X : Type} [PseudoEMetricSpace X] {C D : ℕ → Cubical.BasedComplex}
    {u : ∀ i, Matrix (D i).X (C i).X ℚ} {a : ∀ i, (C i).X → X} {b : ∀ i, (D i).X → X}
    (h : ∀ i κ σ, u i κ σ ≠ 0 → b i κ = a i σ) : BasedComplex.PropTendsto u a b :=
  tendsto_zero_of_forall_eq_zero fun i ↦ le_antisymm
    (prop_le_iff.mpr fun κ σ hκσ ↦ by rw [h i κ σ hκσ, edist_self]) bot_le

theorem HasDeg.transpose0 {C D : Cubical.BasedComplex} {u : Matrix D.X C.X ℚ} (h : BasedComplex.HasDeg C D 0 u) :
    BasedComplex.HasDeg D C 0 uᵀ := fun σ τ hστ ↦ by
  have := h τ σ (by rwa [transpose_apply] at hστ); omega

namespace ControlledSeq

variable {X : Type} [PseudoEMetricSpace X]

def restrict (A : BasedComplex.ControlledSeq X) (P : ∀ i, (A.C i).X → Prop) [∀ i, DecidablePred (P i)]
    (hP : ∀ i, (A.C i).IsLocallyClosed (P i)) : BasedComplex.ControlledSeq X where
  C i := (A.C i).restrict (P i) (hP i)
  label i σ := A.label i σ.1
  tendsto_d := tendsto_zero_of_le A.tendsto_d fun i ↦
    prop_submatrix_le (u := (A.C i).d) (source := A.label i) (target := A.label i)
      Subtype.val Subtype.val

@[simp] lemma restrict_C_X : ∀ {X : Type} [PseudoEMetricSpace X] (A : HSFormal.Cubical.BasedComplex.ControlledSeq X) (P : (i : ℕ) → (A.C i).X → Prop) [(i : ℕ) → DecidablePred (P i)] (hP : ∀ (i : ℕ), (A.C i).IsLocallyClosed (P i)) (i : ℕ), ((A.restrict P hP).C i).X = { σ : (A.C i).X // P i σ } := by intros; rfl
@[simp] lemma restrict_C_d : ∀ {X : Type} [PseudoEMetricSpace X] (A : HSFormal.Cubical.BasedComplex.ControlledSeq X) (P : (i : ℕ) → (A.C i).X → Prop) [(i : ℕ) → DecidablePred (P i)] (hP : ∀ (i : ℕ), (A.C i).IsLocallyClosed (P i)) (i : ℕ), ((A.restrict P hP).C i).d = (A.C i).d.submatrix Subtype.val Subtype.val := by intros; rfl
@[simp] lemma restrict_C_dec : ∀ {X : Type} [PseudoEMetricSpace X] (A : HSFormal.Cubical.BasedComplex.ControlledSeq X) (P : (i : ℕ) → (A.C i).X → Prop) [(i : ℕ) → DecidablePred (P i)] (hP : ∀ (i : ℕ), (A.C i).IsLocallyClosed (P i)) (i : ℕ) (a b : { σ : (A.C i).X // P i σ }), ((A.restrict P hP).C i).dec a b = a.instDecidableEq b := by intros; rfl
@[simp] lemma restrict_C_deg : ∀ {X : Type} [PseudoEMetricSpace X] (A : HSFormal.Cubical.BasedComplex.ControlledSeq X) (P : (i : ℕ) → (A.C i).X → Prop) [(i : ℕ) → DecidablePred (P i)] (hP : ∀ (i : ℕ), (A.C i).IsLocallyClosed (P i)) (i : ℕ) (σ : { σ : (A.C i).X // P i σ }), ((A.restrict P hP).C i).deg σ = (A.C i).deg ↑σ := by intros; rfl
@[simp] lemma restrict_C_fin : ∀ {X : Type} [PseudoEMetricSpace X] (A : HSFormal.Cubical.BasedComplex.ControlledSeq X) (P : (i : ℕ) → (A.C i).X → Prop) [(i : ℕ) → DecidablePred (P i)] (hP : ∀ (i : ℕ), (A.C i).IsLocallyClosed (P i)) (i : ℕ), ((A.restrict P hP).C i).fin = Subtype.fintype (P i) := by intros; rfl
@[simp] lemma restrict_label : ∀ {X : Type} [PseudoEMetricSpace X] (A : HSFormal.Cubical.BasedComplex.ControlledSeq X) (P : (i : ℕ) → (A.C i).X → Prop) [(i : ℕ) → DecidablePred (P i)] (hP : ∀ (i : ℕ), (A.C i).IsLocallyClosed (P i)) (i : ℕ) (σ : ((A.C i).restrict (P i) (hP i)).X), (A.restrict P hP).label i σ = A.label i ↑σ := by intros; rfl
variable (A : BasedComplex.ControlledSeq X) {P : ∀ i, (A.C i).X → Prop} [∀ i, DecidablePred (P i)]

def inclSeq (hP : ∀ i, (A.C i).IsSub (P i)) :
    ControlledSeq.Hom (A.restrict P fun i ↦ (hP i).isLocallyClosed) A where
  f i := BasedComplex.inclHom (hP i)
  tendsto := BasedComplex.PropTendsto.of_label_eq fun i κ σ h ↦ by
    change A.label i κ = A.label i σ.1
    by_contra hne
    exact h (if_neg (by rintro rfl; exact hne rfl))

@[simp] lemma inclSeq_f : ∀ {X : Type} [PseudoEMetricSpace X] (A : HSFormal.Cubical.BasedComplex.ControlledSeq X) {P : (i : ℕ) → (A.C i).X → Prop} [(i : ℕ) → DecidablePred (P i)] (hP : ∀ (i : ℕ), (A.C i).IsSub (P i)) (i : ℕ), (A.inclSeq hP).f i = HSFormal.Cubical.BasedComplex.inclHom (hP i) := by intros; rfl
def projSeq (hP : ∀ i, (A.C i).IsSub (P i)) :
    ControlledSeq.Hom A (A.restrict (fun i σ ↦ ¬P i σ) fun i ↦ (hP i).isLocallyClosed_compl) where
  f i := BasedComplex.projHom (hP i)
  tendsto := BasedComplex.PropTendsto.of_label_eq fun i κ σ h ↦ by
    change A.label i κ.1 = A.label i σ
    by_contra hne
    exact h (if_neg (by rintro rfl; exact hne rfl))

@[simp] lemma projSeq_f : ∀ {X : Type} [PseudoEMetricSpace X] (A : HSFormal.Cubical.BasedComplex.ControlledSeq X) {P : (i : ℕ) → (A.C i).X → Prop} [(i : ℕ) → DecidablePred (P i)] (hP : ∀ (i : ℕ), (A.C i).IsSub (P i)) (i : ℕ), (A.projSeq hP).f i = HSFormal.Cubical.BasedComplex.projHom (hP i) := by intros; rfl
omit [∀ i, DecidablePred (P i)] in
theorem _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Cubical.BasedComplex.mul_projHom_transpose_apply_full {C : Cubical.BasedComplex}
    {Q : C.X → Prop} [DecidablePred Q] (hQ : C.IsSub Q) {Z : Type*} (M : Matrix Z C.X ℚ) (z : Z)
    (σ : {σ // ¬Q σ}) : (M * (BasedComplex.projHom hQ).fᵀ) z σ = M z σ.1 := by
  simp [BasedComplex.projHom, mul_apply]

theorem inclHom_transpose_mul (hP : ∀ i, (A.C i).IsSub (P i)) (i : ℕ) :
    (BasedComplex.inclHom (hP i)).fᵀ * (BasedComplex.inclHom (hP i)).f = 1 := by
  ext σ τ
  simp only [BasedComplex.inclHom, mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, one_apply, Subtype.ext_iff]

theorem projHom_mul_transpose (hP : ∀ i, (A.C i).IsSub (P i)) (i : ℕ) :
    (BasedComplex.projHom (hP i)).f * (BasedComplex.projHom (hP i)).fᵀ = 1 := by
  ext σ τ
  simp [BasedComplex.projHom, mul_apply, one_apply, Subtype.ext_iff]

section Asymptotic

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H X] [IsIsometricSMul H X]

variable {A} in

theorem hom_comp_deg0 {B B' : BasedComplex.ControlledSeq X} (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ)
    (v : ∀ i, Matrix (B'.C i).X (B.C i).X ℚ) (hu hv) {r r'' : ℤ}
    (h : ∀ i, BasedComplex.HasDeg (A.C i) (B.C i) 0 (u i)) :
    ControlledSeq.hom π u hu r r ≫ ControlledSeq.hom π v hv r r'' = ControlledSeq.hom π (fun i ↦ v i * u i) (hv.mul hu) r r'' :=
  hom_comp _ _ _ _ fun i κ σ hne hσ ↦ by have := h i κ σ hne; omega

theorem inclSeq_transpose_tendsto (hP : ∀ i, (A.C i).IsSub (P i)) :
    BasedComplex.PropTendsto (fun i ↦ (BasedComplex.inclHom (hP i)).fᵀ) A.label
      (A.restrict P fun i ↦ (hP i).isLocallyClosed).label :=
  BasedComplex.PropTendsto.transpose (A.inclSeq hP).tendsto

theorem projSeq_transpose_tendsto (hP : ∀ i, (A.C i).IsSub (P i)) :
    BasedComplex.PropTendsto (fun i ↦ (BasedComplex.projHom (hP i)).fᵀ)
      (A.restrict (fun i σ ↦ ¬P i σ) fun i ↦ (hP i).isLocallyClosed_compl).label A.label :=
  BasedComplex.PropTendsto.transpose (A.projSeq hP).tendsto

def splitSeq (hP : ∀ i, (A.C i).IsSub (P i)) :
    LTheory.DegreewiseSplit ((A.inclSeq hP).toComplex π) ((A.projSeq hP).toComplex π) where
  t n := ControlledSeq.hom (A := A) (B := A.restrict P fun i ↦ (hP i).isLocallyClosed) π
    (fun i ↦ (BasedComplex.inclHom (hP i)).fᵀ) (A.inclSeq_transpose_tendsto hP) n n
  s n := ControlledSeq.hom (A := A.restrict (fun i σ ↦ ¬P i σ) fun i ↦ (hP i).isLocallyClosed_compl) (B := A) π
    (fun i ↦ (BasedComplex.projHom (hP i)).fᵀ) (A.projSeq_transpose_tendsto hP) n n
  it n := by
    erw [ControlledSeq.Hom.toComplex_f, hom_comp_deg0 _ _ _ _ _ fun i ↦ (BasedComplex.inclHom (hP i)).deg0]
    exact (hom_congr (funext fun i ↦ A.inclHom_transpose_mul hP i) _ _ _ _).trans hom_one
  sq n := by
    erw [ControlledSeq.Hom.toComplex_f, hom_comp_deg0 _ _ _ _ _ fun i ↦ (BasedComplex.projHom (hP i)).deg0.transpose0]
    exact (hom_congr (funext fun i ↦ A.projHom_mul_transpose hP i) _ _ _ _).trans hom_one
  total n := by
    erw [ControlledSeq.Hom.toComplex_f, ControlledSeq.Hom.toComplex_f,
      hom_comp_deg0 _ _ _ _ _ fun i ↦ (BasedComplex.inclHom (hP i)).deg0.transpose0,
      hom_comp_deg0 _ _ _ _ _ fun i ↦ (BasedComplex.projHom (hP i)).deg0, ← hom_add]
    exact (hom_congr (funext fun i ↦ inclHom_split (hP i)) _ _ _ _).trans hom_one

end Asymptotic

end ControlledSeq

structure SeqPair (X : Type) [PseudoEMetricSpace X] where
  D : BasedComplex.ControlledSeq X
  N : ℕ
  hD : D.DimLE (N + 1)
  S : ∀ i, (D.C i).X → Prop
  [decS : ∀ i, DecidablePred (S i)]
  hS : ∀ i, (D.C i).IsSub (S i)
  hSN : ∀ i σ, S i σ → (D.C i).deg σ ≤ N
  T : ∀ i, Matrix (D.C i).X (D.C i).X ℚ
  T_deg : ∀ i σ τ, T i σ τ ≠ 0 → (D.C i).deg σ + (D.C i).deg τ = N + 1
  T_symm : ∀ i σ τ, ((-1 : ℚ) ^ (N + 1 + 1)) ^ (D.C i).deg σ * T i τ σ = T i σ τ
  T_tendsto : BasedComplex.PropTendsto T D.label D.label
  supp : ∀ i σ τ, defect (D.C i) (N + 1) (hD i) (T i) σ τ ≠ 0 → S i σ ∧ S i τ

namespace SeqPair

variable {X : Type} [PseudoEMetricSpace X] (P : SeqPair X)

instance inst_decS : {X : Type} → [PseudoEMetricSpace X] → (self : HSFormal.Cubical.BasedComplex.SeqPair X) → (i : ℕ) → DecidablePred (self.S i) := @HSFormal.Cubical.BasedComplex.SeqPair.decS

open ControlledSeq

abbrev Bd : BasedComplex.ControlledSeq X := P.D.restrict P.S fun i ↦ (P.hS i).isLocallyClosed

abbrev Rel : BasedComplex.ControlledSeq X :=
  P.D.restrict (fun i σ ↦ ¬P.S i σ) fun i ↦ (P.hS i).isLocallyClosed_compl

theorem hBd : P.Bd.DimLE P.N := fun i σ ↦ P.hSN i σ.1 σ.2

theorem hRel : P.Rel.DimLE (P.N + 1) := fun i σ ↦ P.hD i σ.1

theorem defect_tendsto :
    BasedComplex.PropTendsto (fun i ↦ defect (P.D.C i) (P.N + 1) (P.hD i) (P.T i))
      P.D.label P.D.label :=
  BasedComplex.PropTendsto.sub (BasedComplex.PropTendsto.mul P.D.tendsto_d P.T_tendsto)
    (BasedComplex.PropTendsto.mul P.T_tendsto (P.D.dual (P.N + 1) P.hD).tendsto_d)

def bdHom : BasedComplex.ControlledSeq.Hom (P.Bd.dual P.N P.hBd) P.Bd where
  f i := bdHomB (P.hD i) (P.T_deg i) (P.hS i) (P.supp i) (P.hBd i)
  tendsto := tendsto_zero_of_le P.defect_tendsto fun i ↦
    prop_submatrix_le (u := defect (P.D.C i) (P.N + 1) (P.hD i) (P.T i))
      (source := P.D.label i) (target := P.D.label i) Subtype.val Subtype.val

theorem bdHom_f (i : ℕ) : (P.bdHom.f i).f =
    (defect (P.D.C i) (P.N + 1) (P.hD i) (P.T i)).submatrix Subtype.val Subtype.val := rfl

theorem bdHom_symm : BasedComplex.ControlledSeq.IsSymm P.hBd P.bdHom := fun i ↦
  isSymm_bdHomB (P.hD i) (P.T_deg i) (P.T_symm i) (P.hS i) (P.supp i) (P.hBd i)

def relHom : BasedComplex.ControlledSeq.Hom (P.Rel.dual (P.N + 1) P.hRel) P.D where
  f i := relHomB (P.hD i) (P.T_deg i) (P.hS i) (P.supp i)
  tendsto := tendsto_zero_of_le P.T_tendsto fun i ↦
    prop_submatrix_le (u := P.T i) (source := P.D.label i) (target := P.D.label i)
      Subtype.val id

theorem relHom_f (i : ℕ) : (P.relHom.f i).f = (P.T i).submatrix id Subtype.val := rfl

abbrev jHom : BasedComplex.ControlledSeq.Hom P.Bd P.D := P.D.inclSeq P.hS

abbrev qHom : BasedComplex.ControlledSeq.Hom P.D P.Rel := P.D.projSeq P.hS

theorem incl_bd_incl (i : ℕ) :
    (BasedComplex.inclHom (P.hS i)).f * ((defect (P.D.C i) (P.N + 1) (P.hD i) (P.T i)).submatrix
      (Subtype.val : {σ // P.S i σ} → _) (Subtype.val : {σ // P.S i σ} → _) *
      (BasedComplex.inclHom (P.hS i)).fᵀ : Matrix {σ // P.S i σ} (P.D.C i).X ℚ) =
      defect (P.D.C i) (P.N + 1) (P.hD i) (P.T i) := by
  ext κ σ
  rw [inclHom_mul_apply]
  split_ifs with hκ
  · rw [mul_inclHom_transpose_apply]
    split_ifs with hσ
    · rfl
    · exact (by_contra fun h ↦ hσ (P.supp i _ _ h).2 :
        defect (P.D.C i) (P.N + 1) (P.hD i) (P.T i) κ σ = 0).symm
  · exact (by_contra fun h ↦ hκ (P.supp i _ _ h).1 :
      defect (P.D.C i) (P.N + 1) (P.hD i) (P.T i) κ σ = 0).symm

section Asymptotic

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H X] [IsIsometricSMul H X]

abbrev topHom (r r' : ℤ) : P.D.obj π ((P.N : ℤ) - r) ⟶ P.D.obj π r' :=
  ControlledSeq.hom (A := P.D) (B := P.D) π P.T P.T_tendsto (P.N - r) r'

theorem topHom_eq_zero {r r' : ℤ} (h : r + 1 ≠ r') : P.topHom π r r' = 0 :=
  hom_eq_zero _ _ fun i κ σ hσ hκ ↦ by_contra fun hne ↦ h (by have := P.T_deg i κ σ hne; omega)

theorem toComplex_d (A : BasedComplex.ControlledSeq X) (r r' : ℤ) :
    (A.toComplex π).d r r' = ControlledSeq.hom (A := A) (B := A) π (fun i ↦ (A.C i).d) A.tendsto_d r r' := rfl

def δφ : Homotopy (Compression.dualHom (Cubical.asymptoticObjInvolution π X) P.N ((P.jHom).toComplex π) ≫
    ControlledSeq.dualityMap π P.hBd P.bdHom ≫ (P.jHom).toComplex π) 0 where
  hom r r' := P.topHom π r r'
  zero r r' h := P.topHom_eq_zero π (by simpa using h)
  comm r := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp)]
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, add_zero, dualHom_f,
      dualityMap_f, ControlledSeq.Hom.toComplex_f, dualComplex_d, asymptoticObjInvolution_star, transpose_hom,
      toComplex_d, Linear.units_smul_comp]
    have hN : ∀ i (σ : (P.Bd.C i).X), (P.Bd.C i).deg σ ≤ P.N := fun i σ ↦ P.hBd i σ
    erw [hom_comp (A := P.Bd) (B := P.Bd) (B' := P.D) _ _ _ _
        fun i κ σ h hσ ↦ by
          have h₁ := (P.bdHom.f i).deg0 κ σ h
          have h₂ := hN i σ
          change ((P.Bd.C i).deg κ : ℤ) = ((P.N - (P.Bd.C i).deg σ : ℕ) : ℤ) + 0 at h₁
          change ((P.Bd.C i).deg σ : ℤ) = _ at hσ
          omega,
      hom_comp (A := P.D) (B := P.Bd) (B' := P.D) _ _ _ _ fun i κ σ h hσ ↦ by
          have := (P.jHom.f i).deg0.transpose0 κ σ h
          omega,
      hom_comp (A := P.D) (B := P.D) (B' := P.D) _ _ _ _ fun i κ σ h hσ ↦ by
          rw [transpose_apply] at h
          have := (P.D.C i).d_deg _ _ h
          omega,
      hom_comp (A := P.D) (B := P.D) (B' := P.D) _ _ _ _ fun i κ σ h hσ ↦ by
          have := P.T_deg i κ σ h
          omega,
      units_smul_hom, ← hom_add]
    refine hom_eq_of_block _ _ fun i κ σ hσ hκ ↦ ?_
    erw [Matrix.mul_assoc, bdHom_f, show (P.jHom.f i).f = (BasedComplex.inclHom (P.hS i)).f from rfl,
      incl_bd_incl, defect, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Cubical.MatRealization.negOnePow_cast_eq (N := P.N) (k := (P.D.C i).deg σ) (by omega)]
    simp only [mul_apply, transpose_apply, smul_eq_mul, Finset.mul_sum]
    have e : ∀ x, ((-1 : ℚ) ^ (P.N + 1) • ((P.D.C i).dᵀ * (P.D.C i).sgn)) x σ =
        (-1) ^ (P.N + 1) * ((-1) ^ (P.D.C i).deg σ * (P.D.C i).d σ x) :=
      fun x ↦ dual_d_apply (P.hD i) x σ
    simp only [e]
    have hb : ∑ x, P.T i κ x * ((-1) ^ (P.N + 1) * ((-1) ^ (P.D.C i).deg σ * (P.D.C i).d σ x)) =
        -∑ x, (-1) ^ P.N * (-1) ^ (P.D.C i).deg σ * (P.T i κ x * (P.D.C i).d σ x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hb]
    ring

theorem δφ_hom (r r' : ℤ) : (P.δφ π).hom r r' = P.topHom π r r' := rfl

theorem sign_transpose_top (a N : ℕ) :
    ((((a : ℤ).negOnePow * ((a : ℤ) * ((N : ℤ) - a)).negOnePow : ℤˣ) : ℤ) : ℚ) =
      ((-1 : ℚ) ^ (N + 1 + 1)) ^ a := by
  rw [← Int.negOnePow_add, ← pow_mul, ← Int.cast_negOnePow_natCast ℚ ((N + 1 + 1) * a)]
  congr 2
  rw [Int.negOnePow_eq_iff]
  have : (a : ℤ) + a * (N - a) - (((N + 1 + 1) * a : ℕ) : ℤ) = -(a * (a + 1)) := by
    push_cast; ring
  rw [this, even_neg]
  exact Int.even_mul_succ_self a

theorem δφ_symm : LTheory.IsSymmHomotopy (Cubical.asymptoticObjInvolution π X) P.N (P.δφ π) := by
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
  funext r r'
  by_cases hr : r + 1 = r'
  swap
  · simp only [LTheory.transposeHomFamily, δφ_hom]
    rw [P.topHom_eq_zero π (show (P.N : ℤ) - r' + 1 ≠ P.N - r by omega), P.topHom_eq_zero π hr,
      Compression.StrictInvolution.star_zero]
    simp
  subst hr
  simp only [LTheory.transposeHomFamily, δφ_hom, bidual_hom_f, asymptoticObjInvolution_star,
    transpose_hom, eqToHom_toComplex_X P.D (sub_sub_cancel (P.N : ℤ) (r + 1)),
    Linear.comp_units_smul]
  rw [hom_comp (A := P.D) (B := P.D) (B' := P.D) _ _ _ _ fun i κ σ h hσ ↦ by
      rw [transpose_apply] at h
      have := P.T_deg i σ κ h
      omega, units_smul_hom, units_smul_hom]
  refine hom_eq_of_block _ _ fun i κ σ hσ hκ ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_mul, transpose_apply, ← P.T_symm i κ σ, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul]
  by_cases h0 : P.T i σ κ = 0
  · rw [h0, mul_zero, mul_zero]
  have hdeg := P.T_deg i σ κ h0
  obtain rfl : r = (P.D.C i).deg κ - 1 := by omega
  rw [sub_add_cancel, sign_transpose_top]

abbrev split : LTheory.DegreewiseSplit ((P.jHom).toComplex π) ((P.qHom).toComplex π) :=
  P.D.splitSeq π P.hS

theorem relHom_f_eq (i : ℕ) :
    (P.relHom.f i).f = P.T i * ((1 : Matrix (P.D.C i).X (P.D.C i).X ℚ) *
      (BasedComplex.projHom (P.hS i)).fᵀ) :=
  Matrix.ext fun κ σ ↦ by erw [relHom_f, Matrix.one_mul, mul_projHom_transpose_apply_full]; rfl

theorem dualHom_coneToCoker_comp_relDuality :
    Compression.dualHom (Cubical.asymptoticObjInvolution π X) ((P.N : ℤ) + 1) (LTheory.coneToCoker (P.split π)) ≫
      LTheory.relDuality (P.δφ π) = ControlledSeq.dualityMap π P.hRel P.relHom := by
  ext r
  rw [HomologicalComplex.comp_f, dualHom_f, coneToCoker_f, relDuality_f,
    Compression.StrictInvolution.star_comp, Category.assoc, Preadditive.comp_add, Preadditive.comp_add,
    LTheory.cone.star_sndX_inrX_assoc, Linear.comp_units_smul, Linear.comp_units_smul,
    LTheory.cone.star_sndX_inlX_assoc, zero_comp, comp_zero, smul_zero, add_zero]
  simp only [LTheory.relTop, δφ_hom, HomologicalComplex.XIsoOfEq, eqToIso.hom,
    eqToHom_toComplex_X P.D (show (P.N : ℤ) + 1 - r = P.N - (r - 1) by ring),
    ControlledSeq.Hom.toComplex_f, asymptoticObjInvolution_star, transpose_hom, dualityMap_f]
  rw [hom_comp (A := P.D) (B := P.D) (B' := P.D) _ _ _ _ fun i κ σ h hσ ↦ by
      obtain rfl := eq_of_one_ne_zero h; omega,
    hom_comp (A := P.Rel) (B := P.D) (B' := P.D) _ _ _ _ fun i κ σ h hσ ↦ by
      rw [(BasedComplex.projHom (P.hS i)).deg0.transpose0 κ σ h, add_zero]; exact hσ]
  exact hom_congr (funext fun i ↦ by
    rw [Matrix.mul_assoc]; exact (P.relHom_f_eq i).symm) _ _ _ _

theorem supportedIn_D : LTheory.SupportedIn (𝟙 (P.D.toComplex π)) 0 ((P.N : ℤ) + 1) := by
  have := BasedComplex.ControlledSeq.SymDuality.supportedIn_id π P.hD
  rwa [Nat.cast_succ] at this

def toSymPair (hrel : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π P.hRel P.relHom)) :
    LTheory.SymPair (Cubical.asymptoticObjInvolution π X) P.N :=
  LTheory.SymPair.ofSplit (BasedComplex.ControlledSeq.SymDuality.supportedIn_id π P.hBd) (P.supportedIn_D π)
    (ControlledSeq.dualityMap π P.hBd P.bdHom) (isStrictSymm_dualityMap P.bdHom_symm) (P.split π) (P.δφ π)
    (P.δφ_symm π) (isKarEquiv_relDuality_of_split (P.split π) (P.δφ π) (by
      rw [P.dualHom_coneToCoker_comp_relDuality π]; exact hrel))

variable {π} (hrel : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π P.hRel P.relHom))

@[simp] theorem toSymPair_bd_C : (P.toSymPair π hrel).bd.C = P.Bd.toComplex π := rfl
@[simp] theorem toSymPair_bd_p : (P.toSymPair π hrel).bd.p = 𝟙 _ := rfl
@[simp] theorem toSymPair_bd_φ : (P.toSymPair π hrel).bd.φ = ControlledSeq.dualityMap π P.hBd P.bdHom := rfl
@[simp] theorem toSymPair_D : (P.toSymPair π hrel).D = P.D.toComplex π := rfl
@[simp] theorem toSymPair_pD : (P.toSymPair π hrel).pD = 𝟙 _ := rfl
@[simp] theorem toSymPair_j : (P.toSymPair π hrel).j = P.jHom.toComplex π := rfl
theorem toSymPair_δφ : (P.toSymPair π hrel).δφ = P.δφ π := rfl

end Asymptotic

end SeqPair

end BasedComplex

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.PinchLocal
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker

namespace BasedComplex

section Interval

variable (m : ℕ)

theorem fin_last_ne_castSucc (e : Fin (m + 1)) : Fin.last (m + 1) ≠ e.castSucc := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

theorem fin_last_eq_succ_iff (e : Fin (m + 1)) : Fin.last (m + 1) = e.succ ↔ e = Fin.last m := by
  rw [Fin.ext_iff, Fin.ext_iff]; simp [eq_comm]

def interval.locG : Matrix (BasedComplex.interval (m + 1)).X (BasedComplex.interval (m + 1)).X ℚ :=
  Matrix.of fun τ σ ↦ match τ, σ with
    | .inr e, .inl v => (if v = e.castSucc then 1 else 0) +
        (if e = Fin.last m ∧ v = Fin.last (m + 1) then 1 else 0)
    | .inl w, .inr e => if w = e.succ ∧ w ≠ Fin.last (m + 1) then 1 else 0
    | _, _ => 0

def interval.capFull : Matrix (BasedComplex.interval (m + 1)).X (BasedComplex.interval (m + 1)).X ℚ :=
  Matrix.of fun τ σ ↦ match τ, σ with
    | .inl v, .inr e => if v = e.castSucc then 1 else 0
    | .inr e, .inl v => if v = e.succ ∧ v ≠ Fin.last (m + 1) then 1 else 0
    | _, _ => 0

def interval.locH : Matrix (BasedComplex.interval (m + 1)).X (BasedComplex.interval (m + 1)).X ℚ :=
  Matrix.of fun τ σ ↦ match τ, σ with
    | .inr e, .inl v => if e = Fin.last m ∧ v = Fin.last (m + 1) then -1 else 0
    | _, _ => 0

theorem interval.capRel_f_eq (σ : (BasedComplex.interval (m + 1)).X) (τ : (BasedComplex.interval.rel m).X) :
    (BasedComplex.interval.capRel m).f σ τ = BasedComplex.interval.capFull m σ τ.1 := by
  rw [BasedComplex.interval.capRel_f]
  obtain ⟨τ, hτ⟩ := τ
  simp only [BasedComplex.interval.IsEnd, not_or] at hτ
  rcases σ with v | e <;> rcases τ with w | f
  · rfl
  · rfl
  · have hw : w ≠ Fin.last (m + 1) := fun h ↦ hτ.2 (by rw [h])
    simp [BasedComplex.interval.capFull, hw]
  · rfl

theorem interval.locG_end {κ σ : (BasedComplex.interval (m + 1)).X} (h : BasedComplex.interval.locG m κ σ ≠ 0) :
    ¬BasedComplex.interval.IsEnd m κ := by
  rintro (rfl | rfl) <;> rcases σ with v | e <;>
    simp [BasedComplex.interval.locG, (Fin.succ_ne_zero _).symm] at h

theorem interval.locG_mul_capFull (τ σ : (BasedComplex.interval (m + 1)).X) (hτ : ¬BasedComplex.interval.IsEnd m τ)
    (hσ : ¬BasedComplex.interval.IsEnd m σ) :
    (BasedComplex.interval.locG m * BasedComplex.interval.capFull m) τ σ = if τ = σ then 1 else 0 := by
  simp only [BasedComplex.interval.IsEnd, not_or] at hτ hσ
  rcases τ with v | e <;> rcases σ with w | f <;>
    simp [mul_apply, Fintype.sum_sum_type, BasedComplex.interval.locG, BasedComplex.interval.capFull] at hτ hσ ⊢
  · simp only [hσ.2, hτ.2, not_false_eq_true, and_true]
    rw [sum_ite_succ_eq, dif_neg hσ.1, Fin.succ_pred]
  · simp [eq_comm]

theorem interval.capFull_mul_locG : BasedComplex.interval.capFull m * BasedComplex.interval.locG m - 1 =
    (BasedComplex.interval (m + 1)).d * BasedComplex.interval.locH m + BasedComplex.interval.locH m * (BasedComplex.interval (m + 1)).d := by
  ext τ σ
  rcases τ with v | e <;> rcases σ with w | f <;>
    simp [mul_apply, Fintype.sum_sum_type, BasedComplex.interval.locG, BasedComplex.interval.capFull, BasedComplex.interval.locH,
      one_apply]
  all_goals simp only [ite_and]
  all_goals simp [Finset.sum_ite_eq', sum_ite_castSucc_eq]
  · by_cases hv : v = Fin.last (m + 1)
    · subst hv
      by_cases hw : w = Fin.last (m + 1)
      · subst hw; simp [fin_last_ne_castSucc m _]
      · simp [hw, Ne.symm hw]
    · rw [dif_neg hv]
      have e₁ : v.castPred hv = Fin.last m ↔ v = (Fin.last m).castSucc :=
        ⟨fun h ↦ by rw [← h, Fin.castSucc_castPred], fun h ↦ by simp [h]⟩
      by_cases hw : w = Fin.last (m + 1)
      · subst hw; simp [e₁, hv, Ne.symm hv]
      · simp [hw, eq_comm]
  · by_cases he : e = Fin.last m
    · subst he
      simp [fin_last_eq_succ_iff, eq_comm]
    · simp [he]
      by_cases hf : f = e
      · simp [hf, he]
      · simp [hf, Ne.symm hf]

theorem interval.dual_mul_locG (τ σ : (BasedComplex.interval (m + 1)).X) (hτ : ¬BasedComplex.interval.IsEnd m τ) :
    ∑ κ, -((-1 : ℚ) ^ (BasedComplex.interval (m + 1)).deg κ * (BasedComplex.interval (m + 1)).d κ τ) *
      BasedComplex.interval.locG m κ σ = (BasedComplex.interval.locG m * (BasedComplex.interval (m + 1)).d) τ σ := by
  simp only [BasedComplex.interval.IsEnd, not_or] at hτ
  rcases τ with v | e <;> rcases σ with w | f <;>
    simp [mul_apply, Fintype.sum_sum_type, BasedComplex.interval.locG] at hτ ⊢
  simp only [ite_and]
  simp [Finset.sum_ite_eq']
  simp only [add_mul, mul_sub, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq']
  have hfe : f.succ = e.castSucc → f ≠ Fin.last m := fun h h' ↦ by
    subst h'; have := congrArg Fin.val h; simp at this; omega
  by_cases he : e = Fin.last m
  · subst he
    by_cases hf : f = Fin.last m
    · subst hf; simp [eq_comm]
    · simp [hf, Ne.symm hf, fin_last_eq_succ_iff, eq_comm]
  · by_cases hf : f = Fin.last m
    · subst hf
      simp [he]
    · by_cases h1 : f = e
      · subst h1; simp [hf, eq_comm]
      · simp [hf, he, h1, Ne.symm h1, eq_comm]

def interval.gLoc : BasedComplex.Hom (BasedComplex.interval (m + 1)) ((BasedComplex.interval.rel m).dual 1 (BasedComplex.interval.dimLE_rel m)) where
  f := (BasedComplex.interval.locG m).submatrix Subtype.val id
  deg0 τ σ h := by
    obtain ⟨τ, hτ⟩ := τ
    change ((1 - (BasedComplex.interval (m + 1)).deg τ : ℕ) : ℤ) = ((BasedComplex.interval (m + 1)).deg σ : ℤ) + 0
    rcases τ with v | e <;> rcases σ with w | f <;>
      simp [BasedComplex.interval.locG] at h ⊢
  comm := by
    ext τ σ
    rw [mul_apply, show ((BasedComplex.interval.locG m).submatrix Subtype.val id * (BasedComplex.interval (m + 1)).d) τ σ =
      (BasedComplex.interval.locG m * (BasedComplex.interval (m + 1)).d) τ.1 σ from rfl,
      ← BasedComplex.interval.dual_mul_locG m τ.1 σ τ.2, ← sum_subtype_eq (P := fun κ ↦
      ¬BasedComplex.interval.IsEnd m κ) _ fun κ h ↦ BasedComplex.interval.locG_end m (right_ne_zero_of_mul h)]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [dual_d_apply]
    simp only [submatrix_apply, id]
    change (-1 : ℚ) ^ 1 * ((-1) ^ (BasedComplex.interval (m + 1)).deg κ.1 * (BasedComplex.interval (m + 1)).d κ.1 τ.1) *
      BasedComplex.interval.locG m κ.1 σ = _
    ring

def interval.relDualityLoc :
    BasedComplex.HtpyEquiv ((BasedComplex.interval.rel m).dual 1 (BasedComplex.interval.dimLE_rel m)) (BasedComplex.interval (m + 1)) where
  hom := BasedComplex.interval.capRel m
  inv := BasedComplex.interval.gLoc m
  homInv := BasedComplex.Htpy.ofEq <| BasedComplex.Hom.ext <| Matrix.ext fun τ σ ↦ by
    change ∑ κ, BasedComplex.interval.locG m τ.1 κ * (BasedComplex.interval.capRel m).f κ σ = (1 : Matrix _ _ ℚ) τ σ
    simp only [BasedComplex.interval.capRel_f_eq]
    rw [← mul_apply, BasedComplex.interval.locG_mul_capFull m _ _ τ.2 σ.2, one_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  invHom :=
    { h := BasedComplex.interval.locH m
      deg1 := by
        rintro (v | e) (w | f) h <;> simp [BasedComplex.interval.locH] at h
        rfl
      eq := by
        rw [← BasedComplex.interval.capFull_mul_locG]
        ext τ σ
        rw [Matrix.sub_apply, Matrix.sub_apply, BasedComplex.Hom.comp_f, mul_apply, mul_apply, BasedComplex.Hom.id_f]
        congr 1
        rw [← sum_subtype_eq (P := fun κ ↦ ¬BasedComplex.interval.IsEnd m κ) _ fun κ h ↦
          BasedComplex.interval.locG_end m (right_ne_zero_of_mul h)]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [BasedComplex.interval.capRel_f_eq]
        rfl }

theorem interval.relDualityLoc_hom : (BasedComplex.interval.relDualityLoc m).hom = BasedComplex.interval.capRel m := rfl

def interval.symRelDualityLoc :
    BasedComplex.HtpyEquiv ((BasedComplex.interval.rel m).dual 1 (BasedComplex.interval.dimLE_rel m)) (BasedComplex.interval (m + 1)) :=
  (BasedComplex.interval.relDualityLoc m).ofHtpy (BasedComplex.Htpy.subNull _ _ (BasedComplex.interval.halfFlip_hasDeg m))

theorem interval.symRelDualityLoc_hom :
    (BasedComplex.interval.symRelDualityLoc m).hom = (BasedComplex.interval.symRelDuality m).hom := rfl

def interval.symAbsDualityLoc :
    BasedComplex.HtpyEquiv ((BasedComplex.interval (m + 1)).dual 1 dimLE_oneDim) (BasedComplex.interval.rel m) :=
  (BasedComplex.interval.symRelDualityLoc m).transpose (BasedComplex.interval.dimLE_rel m) dimLE_oneDim

theorem interval.symAbsDualityLoc_hom :
    (BasedComplex.interval.symAbsDualityLoc m).hom = (BasedComplex.interval.symAbsDuality m).hom := rfl

end Interval

theorem HtpyEquiv.dualProd_hom_f_congr : (n : ℕ) → {C D : Fin n → Cubical.BasedComplex} →
    (hC : ∀ i, (C i).DimLE 1) → (e e' : ∀ i, BasedComplex.HtpyEquiv ((C i).dual 1 (hC i)) (D i)) →
    (∀ i, (e i).hom.f = (e' i).hom.f) →
    (BasedComplex.HtpyEquiv.dualProd n hC e).hom.f = (BasedComplex.HtpyEquiv.dualProd n hC e').hom.f
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, _, _, hC, e, e', h => by
    rw [BasedComplex.HtpyEquiv.dualProd_succ, BasedComplex.HtpyEquiv.dualProd_succ, BasedComplex.HtpyEquiv.castDim_hom_f,
      BasedComplex.HtpyEquiv.castDim_hom_f, BasedComplex.HtpyEquiv.dualTensor_hom_f, BasedComplex.HtpyEquiv.dualTensor_hom_f, h 0,
      BasedComplex.HtpyEquiv.dualProd_hom_f_congr n (fun i ↦ hC i.succ) (fun i ↦ e i.succ)
        (fun i ↦ e' i.succ) fun i ↦ h i.succ]

section Cube

variable (m n : ℕ)

def cube.symAbsDualityLoc :
    BasedComplex.HtpyEquiv ((BasedComplex.cube (m + 1) n).dual n (BasedComplex.cube.dimLE n (m + 1))) (BasedComplex.cubeRel m n) :=
  BasedComplex.HtpyEquiv.dualProd n _ fun _ ↦ BasedComplex.interval.symAbsDualityLoc m

theorem cube.symAbsDualityLoc_hom_f :
    (BasedComplex.cube.symAbsDualityLoc m n).hom.f = (BasedComplex.cube.symAbsDuality m n).hom.f :=
  BasedComplex.HtpyEquiv.dualProd_hom_f_congr n _ _ _ fun _ ↦ rfl

def cubeCP.symAbsDualityLoc :
    BasedComplex.HtpyEquiv (((BasedComplex.cube (m + 1) n).tensor BasedComplex.CPcell).dual (n + 4)
      ((BasedComplex.cube.dimLE n (m + 1)).tensor BasedComplex.CPcell.dimLE)) ((BasedComplex.cubeRel m n).tensor BasedComplex.CPcell) :=
  (BasedComplex.cube.symAbsDualityLoc m n).dualTensor BasedComplex.CPcell.duality.toHtpyEquiv

theorem cubeCP.symAbsDualityLoc_hom_f :
    (cubeCP.symAbsDualityLoc m n).hom.f = (cubeCP.symAbsDuality m n).hom.f := by
  rw [cubeCP.symAbsDualityLoc, cubeCP.symAbsDuality, BasedComplex.HtpyEquiv.dualTensor_hom_f,
    BasedComplex.HtpyEquiv.dualTensor_hom_f, BasedComplex.cube.symAbsDualityLoc_hom_f]

end Cube

end BasedComplex

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.PinchSignature
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Metric Topology CategoryTheory

namespace HSFormal

namespace RoundSphere

variable {n : ℕ}

def chartV (v : Fin n → ℝ) : HSFormal.RoundSphere n :=
  RoundSphere.toOnePoint.symm ((WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) : OnePoint _)

theorem continuous_chartV : Continuous (chartV (n := n)) :=
  RoundSphere.toOnePoint.symm.continuous.comp (OnePoint.continuous_coe.comp (PiLp.continuous_toLp 2 _))

theorem chartV_injective : Function.Injective (chartV (n := n)) := fun v w h ↦ by
  have := OnePoint.coe_injective (RoundSphere.toOnePoint.symm.injective h)
  simpa using congrArg WithLp.ofLp this

theorem isOpenMap_chartV : IsOpenMap (chartV (n := n)) :=
  RoundSphere.toOnePoint.symm.isOpenMap.comp (OnePoint.isOpenEmbedding_coe.isOpenMap.comp
    (PiLp.homeomorph 2 _).symm.isOpenMap)

theorem isClosed_image_chartV {K : Set (Fin n → ℝ)} {r : ℝ} (hK : IsClosed K)
    (hr : K ⊆ closedBall 0 r) : IsClosed (chartV '' K) :=
  ((isCompact_closedBall 0 r).of_isClosed_subset hK hr).image continuous_chartV |>.isClosed

theorem eq_infty_or_chartV (z : HSFormal.RoundSphere n) : z = RoundSphere.infty ∨ ∃ v, chartV v = z := by
  induction h : RoundSphere.toOnePoint z using OnePoint.rec with
  | infty => left; exact RoundSphere.toOnePoint.injective (by rw [h]; rfl)
  | coe w => right; exact ⟨WithLp.ofLp w, by simp [chartV, ← h]⟩

theorem chartV_ne_infty (v : Fin n → ℝ) : chartV v ≠ RoundSphere.infty := fun h ↦
  OnePoint.coe_ne_infty _ (RoundSphere.toOnePoint.symm.injective h)

theorem dist_y_eq {y : HSFormal.RoundSphere n} (hy : dist y RoundSphere.infty = 2) (z : HSFormal.RoundSphere n) :
    dist y z = dist (chartV 0) z := by
  have h0 : dist (chartV (n := n) 0) RoundSphere.infty = 2 := by
    change dist (RoundSphere.toOnePoint.symm ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n)))) OnePoint.infty = 2
    exact dist_zero_infty (n := n)
  rw [dist_eq_norm_amb, dist_eq_norm_amb, amb_eq_neg_northPole hy, amb_eq_neg_northPole h0]

end RoundSphere

open RoundSphere

section CubeSets

variable {n : ℕ} (r : ℝ)

def cubeFaceV (j : ℕ) : Set (Fin n → ℝ) := {v | ‖v‖ ≤ r ∧ ∀ i : Fin n, (i : ℕ) < j → v i = r}

def cubeBdryV (j : ℕ) : Set (Fin n → ℝ) :=
  {v | v ∈ cubeFaceV r j ∧ ∃ i : Fin n, j ≤ (i : ℕ) ∧ |v i| = r}

def cubeRestV (j : ℕ) : Set (Fin n → ℝ) :=
  {v | v ∈ cubeFaceV r j ∧ ((∃ i : Fin n, (i : ℕ) = j ∧ v i = -r) ∨
    ∃ i : Fin n, j < (i : ℕ) ∧ |v i| = r)}

def cubeEndV (s : ℝ) : Set (Fin n → ℝ) :=
  {v | v ∈ cubeFaceV r (n - 1) ∧ ∃ i : Fin n, (i : ℕ) = n - 1 ∧ v i = s}

variable {r}

theorem cubeFaceV_subset (j : ℕ) : cubeFaceV (n := n) r j ⊆ closedBall 0 r :=
  fun _ hv ↦ mem_closedBall_zero_iff.mpr hv.1

theorem isClosed_cubeFaceV (j : ℕ) : IsClosed (cubeFaceV (n := n) r j) := by
  simp only [cubeFaceV, Set.setOf_and, Set.setOf_forall]
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i) continuous_const)

theorem isClosed_abs_eq (i : Fin n) : IsClosed {v : Fin n → ℝ | |v i| = r} :=
  isClosed_eq (continuous_abs.comp (continuous_apply i)) continuous_const

theorem isClosed_cubeBdryV (j : ℕ) : IsClosed (cubeBdryV (n := n) r j) := by
  simp only [cubeBdryV, Set.setOf_and, Set.setOf_exists, Set.setOf_mem_eq]
  exact (isClosed_cubeFaceV j).inter (isClosed_iUnion_of_finite fun i ↦
    isClosed_const.inter (isClosed_abs_eq i))

theorem isClosed_cubeRestV (j : ℕ) : IsClosed (cubeRestV (n := n) r j) := by
  simp only [cubeRestV, Set.setOf_and, Set.setOf_or, Set.setOf_exists, Set.setOf_mem_eq]
  exact (isClosed_cubeFaceV j).inter ((isClosed_iUnion_of_finite fun i ↦
    isClosed_const.inter (isClosed_eq (continuous_apply i) continuous_const)).union
    (isClosed_iUnion_of_finite fun i ↦ isClosed_const.inter (isClosed_abs_eq i)))

theorem isClosed_cubeEndV (s : ℝ) : IsClosed (cubeEndV (n := n) r s) := by
  simp only [cubeEndV, Set.setOf_and, Set.setOf_exists, Set.setOf_mem_eq]
  exact (isClosed_cubeFaceV _).inter (isClosed_iUnion_of_finite fun i ↦
    isClosed_const.inter (isClosed_eq (continuous_apply i) continuous_const))

theorem exists_abs_eq_of_norm_eq {v : Fin n → ℝ} (hr : 0 < r) (hv : ‖v‖ = r) :
    ∃ i, |v i| = r := by
  by_contra h
  push_neg at h
  have : ‖v‖ < r := (pi_norm_lt_iff hr).mpr fun i ↦
    lt_of_le_of_ne (hv ▸ norm_le_pi_norm v i) (by rw [Real.norm_eq_abs]; exact h i)
  exact this.ne hv

end CubeSets

namespace ControlData

variable {p : ℕ} (cd : HSFormal.ControlData p)

theorem exists_cubeRadius : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    ∀ v : Fin cd.n → ℝ, ‖v‖ ≤ r → dist cd.y (chartV v) < cd.R := by
  have hc : Continuous fun v : Fin cd.n → ℝ ↦ dist cd.y (chartV v) :=
    continuous_const.dist continuous_chartV
  have h0 : dist cd.y (chartV 0) = 0 := by rw [dist_y_eq cd.dist_y_infty, dist_self]
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc.continuousAt cd.R (cd.r_pos.trans cd.r_lt_R)
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun v hv ↦ ?_⟩
  have := h (x := v) (by
    rw [dist_zero_right]; exact hv.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  rw [h0, Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans_lt this

def cubeRadius : ℝ := Classical.choose cd.exists_cubeRadius

theorem cubeRadius_pos : 0 < cd.cubeRadius := (Classical.choose_spec cd.exists_cubeRadius).1

theorem cubeRadius_le_one : cd.cubeRadius ≤ 1 := (Classical.choose_spec cd.exists_cubeRadius).2.1

theorem dist_lt_of_norm_le {v : Fin cd.n → ℝ} (hv : ‖v‖ ≤ cd.cubeRadius) :
    dist cd.y (chartV v) < cd.R :=
  (Classical.choose_spec cd.exists_cubeRadius).2.2 v hv

def cubeOut : Set (HSFormal.RoundSphere cd.n) := {z | ∀ v, chartV v = z → cd.cubeRadius ≤ ‖v‖}

theorem isClosed_cubeOut : IsClosed cd.cubeOut := by
  have : cd.cubeOutᶜ = chartV '' ball 0 cd.cubeRadius := by
    ext z
    simp only [cubeOut, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le, Set.mem_image,
      mem_ball_zero_iff, exists_prop]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, h, hv⟩, fun ⟨v, h, hv⟩ ↦ ⟨v, hv, h⟩⟩
  rw [← isOpen_compl_iff, this]
  exact isOpenMap_chartV _ isOpen_ball

theorem image_inter {S T : Set (Fin cd.n → ℝ)} {z : HSFormal.RoundSphere cd.n} (hS : z ∈ chartV '' S)
    (hT : z ∈ chartV '' T) : ∃ v ∈ S ∩ T, chartV v = z := by
  obtain ⟨v, hv, rfl⟩ := hS
  obtain ⟨w, hw, hwv⟩ := hT
  exact ⟨v, ⟨hv, chartV_injective hwv ▸ hw⟩, rfl⟩

def cubeFlag : LTheory.CutFlag cd.Cp (HSFormal.RoundSphere cd.n) cd.Z₀ (cd.n - 1) where
  A := cd.cubeOut
  B := chartV '' cubeFaceV cd.cubeRadius 0
  Y k := chartV '' cubeBdryV cd.cubeRadius (cd.n - 1 - k)
  a k := chartV '' cubeRestV cd.cubeRadius (cd.n - 2 - k)
  b k := chartV '' cubeFaceV cd.cubeRadius (cd.n - 1 - k)
  P := chartV '' cubeEndV cd.cubeRadius cd.cubeRadius
  Q := chartV '' cubeEndV cd.cubeRadius (-cd.cubeRadius)
  hZ := cd.isClosedInv_dist_ge cd.R
  hA := cd.isClosedInv_of_isClosed cd.isClosed_cubeOut
  hB := cd.isClosedInv_of_isClosed
    (isClosed_image_chartV (isClosed_cubeFaceV _) (cubeFaceV_subset _))
  ha k := cd.isClosedInv_of_isClosed (isClosed_image_chartV (isClosed_cubeRestV _)
    fun _ hv ↦ cubeFaceV_subset _ hv.1)
  hb k := cd.isClosedInv_of_isClosed
    (isClosed_image_chartV (isClosed_cubeFaceV _) (cubeFaceV_subset _))
  hP := cd.isClosedInv_of_isClosed (isClosed_image_chartV (isClosed_cubeEndV _)
    fun _ hv ↦ cubeFaceV_subset _ hv.1)
  hQ := cd.isClosedInv_of_isClosed (isClosed_image_chartV (isClosed_cubeEndV _)
    fun _ hv ↦ cubeFaceV_subset _ hv.1)
  cover := Set.eq_univ_of_forall fun z ↦ by
    rcases eq_infty_or_chartV z with rfl | ⟨v, rfl⟩
    · exact .inl fun v hv ↦ (chartV_ne_infty v hv).elim
    · rcases le_or_gt cd.cubeRadius ‖v‖ with h | h
      · exact .inl fun w hw ↦ chartV_injective hw ▸ h
      · exact .inr ⟨v, ⟨h.le, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, rfl⟩
  ZA z hz v hv := by
    by_contra h
    exact absurd hz (not_le.mpr (hv ▸ cd.dist_lt_of_norm_le (not_le.mp h).le))
  ZB := Set.disjoint_left.mpr fun z hz ⟨v, hv, hvz⟩ ↦
    absurd hz (not_le.mpr (hvz ▸ cd.dist_lt_of_norm_le hv.1))
  top z hz := by
    obtain ⟨v, hv, rfl⟩ := hz.2
    have hn : ‖v‖ = cd.cubeRadius := le_antisymm hv.1 (hz.1 v rfl)
    obtain ⟨i, hi⟩ := exists_abs_eq_of_norm_eq cd.cubeRadius_pos hn
    exact ⟨v, ⟨⟨hv.1, fun i hi ↦ absurd hi (by omega)⟩, i, by omega, hi⟩, rfl⟩
  succ k z hz := by
    obtain ⟨v, ⟨hv, i, hi, hvi⟩, rfl⟩ := hz
    have hj : cd.n - 1 - (k + 1) = cd.n - 2 - k := by omega
    rw [hj] at hv hi
    rcases lt_or_eq_of_le hi with hi' | hi'
    · exact .inl ⟨v, ⟨hv, .inr ⟨i, hi', hvi⟩⟩, rfl⟩
    · rcases abs_eq cd.cubeRadius_pos.le |>.mp hvi with h | h
      · refine .inr ⟨v, ⟨hv.1, fun i' hi'' ↦ ?_⟩, rfl⟩
        rcases lt_or_eq_of_le (show (i' : ℕ) ≤ cd.n - 2 - k by omega) with h' | h'
        · exact hv.2 i' h'
        · rwa [show i' = i from Fin.ext (h'.trans hi')]
      · exact .inl ⟨v, ⟨hv, .inl ⟨i, hi'.symm, h⟩⟩, rfl⟩
  inter k z hz := by
    obtain ⟨v, ⟨hrest, hface⟩, rfl⟩ := cd.image_inter hz.1 hz.2
    refine ⟨v, ⟨hface, ?_⟩, rfl⟩
    rcases hrest.2 with ⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩
    · by_cases hlt : (i : ℕ) < cd.n - 1 - k
      · have := hface.2 i hlt
        have := cd.cubeRadius_pos
        linarith
      · exact ⟨i, by omega, by rw [hvi, abs_neg, abs_of_pos cd.cubeRadius_pos]⟩
    · exact ⟨i, by omega, hvi⟩
  PY := Set.image_mono fun v ⟨hv, i, hi, hvi⟩ ↦
    ⟨by rwa [Nat.sub_zero], i, by omega, by rw [hvi, abs_of_pos cd.cubeRadius_pos]⟩
  QY := Set.image_mono fun v ⟨hv, i, hi, hvi⟩ ↦
    ⟨by rwa [Nat.sub_zero], i, by omega, by rw [hvi, abs_neg, abs_of_pos cd.cubeRadius_pos]⟩
  YPQ z hz := by
    obtain ⟨v, ⟨hv, i, hi, hvi⟩, rfl⟩ := hz
    rw [Nat.sub_zero] at hv hi
    have hi' : (i : ℕ) = cd.n - 1 := by omega
    rcases abs_eq cd.cubeRadius_pos.le |>.mp hvi with h | h
    · exact .inl ⟨v, ⟨hv, i, hi', h⟩, rfl⟩
    · exact .inr ⟨v, ⟨hv, i, hi', h⟩, rfl⟩
  PQ := Set.disjoint_left.mpr fun z hP hQ ↦ by
    obtain ⟨v, ⟨⟨-, i, hi, hvi⟩, ⟨-, i', hi', hvi'⟩⟩, -⟩ := cd.image_inter hP hQ
    have : i = i' := Fin.ext (hi.trans hi'.symm)
    subst this
    have := cd.cubeRadius_pos
    linarith

end ControlData

def cubeFlagChoice : HSFormal.FlagChoice := fun _ cd ↦ cd.cubeFlag

open LTheory AsymptoticCategory

variable (𝕃 : LTheory.LowerLTheory)

abbrev germClass {p : ℕ} (cd : HSFormal.ControlData p) : 𝕃.L cd.B1S cd.N :=
  𝕃.cls cd.B1S cd.N (LTheory.Lconc.map cd.proj (HSFormal.manifoldGerm cd (ContinuousMap.id _)))

structure CubeCutSteps {p : ℕ} (cd : HSFormal.ControlData p) where
  x : ∀ k : ℕ, 𝕃.L (cd.cubeFlag.C (HSFormal.scalarHom cd.Cp) k) ((k : ℤ) + 4)
  u₀ : ℤˣ
  u : ℕ → ℤˣ
  cut : cd.cubeFlag.cut (HSFormal.scalarHom cd.Cp) 𝕃 (((cd.n - 1 : ℕ) : ℤ) + 4)
      (𝕃.castDeg _ cd.N_eq (germClass 𝕃 cd)) = u₀ • x (cd.n - 1)
  mvCut : ∀ k, cd.cubeFlag.mvCut (HSFormal.scalarHom cd.Cp) 𝕃 k ((k : ℤ) + 4)
      (𝕃.castDeg _ (LTheory.LowerLTheory.natDeg_succ k 4) (x (k + 1))) = u k • x k
  last : HSFormal.IsSignTail (𝕃.σtail (HSFormal.scalarHom cd.Cp)
      (𝕃.map ((LTheory.supportKaroubiFiltration (HSFormal.scalarHom cd.Cp) cd.cubeFlag.P).incl ≫
        AsymptoticCategory.forgetControl (HSFormal.scalarHom cd.Cp) (HSFormal.RoundSphere cd.n)) 4
        (LTheory.projSep 𝕃 cd.cubeFlag.hP cd.cubeFlag.hQ cd.cubeFlag.PY cd.cubeFlag.QY cd.cubeFlag.YPQ
          cd.cubeFlag.PQ 4 (𝕃.castDeg _ (by simp) (x 0)))))

theorem pinchSignature_of_cutSteps
    (h : ∀ ⦃p : ℕ⦄ [Fact p.Prime] (cd : HSFormal.ControlData p), Nonempty (CubeCutSteps 𝕃 cd)) :
    HSFormal.PinchSignature (HSFormal.fibreSignatureOf 𝕃 cubeFlagChoice) HSFormal.manifoldGerm := by
  intro p _ cd
  obtain ⟨S⟩ := h cd
  change HSFormal.IsSignTail (𝕃.σtail (HSFormal.scalarHom cd.Cp) (cd.delta1 𝕃 cd.cubeFlag (germClass 𝕃 cd)))
  simp only [HSFormal.ControlData.delta1, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [LTheory.CutFlag.delta_apply, S.cut, Units.smul_def, map_zsmul,
    𝕃.iterDown_eq_of_steps _ 4 _ S.x S.u S.mvCut, Units.smul_def, map_zsmul, map_zsmul, map_zsmul,
    map_zsmul, map_zsmul, map_zsmul, ← Units.smul_def, ← Units.smul_def]
  exact (S.last.units_smul _).units_smul _

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CutStep
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Filter Matrix CategoryTheory CategoryTheory.Limits HSFormal.LTheory HSFormal.Compression
open scoped ENNReal Topology

namespace BasedComplex

namespace ControlledSeq

variable {X : Type} [PseudoEMetricSpace X]

section Asymptotic

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H X] [IsIsometricSMul H X] {A B C : BasedComplex.ControlledSeq X} {N : ℕ}

theorem dualHom_toComplex_comp_dualityMap (hA : A.DimLE N) (hB : B.DimLE N) (F : ControlledSeq.Hom A B)
    (φ : ControlledSeq.Hom (A.dual N hA) C) :
    Compression.dualHom (Cubical.asymptoticObjInvolution π X) N (F.toComplex π) ≫ ControlledSeq.dualityMap π hA φ =
      ControlledSeq.dualityMap π hB (φ.comp (F.dual N hA hB)) := by
  rw [dualHom_toComplex _ N hA hB, ControlledSeq.dualityMap, ControlledSeq.dualityMap, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ControlledSeq.Hom.toComplex_comp]

theorem dualityMap_comp_toComplex (hA : A.DimLE N) (φ : ControlledSeq.Hom (A.dual N hA) B) (F : ControlledSeq.Hom B C) :
    ControlledSeq.dualityMap π hA φ ≫ F.toComplex π = ControlledSeq.dualityMap π hA (F.comp φ) := by
  rw [ControlledSeq.dualityMap, ControlledSeq.dualityMap, Category.assoc, ControlledSeq.Hom.toComplex_comp]

theorem dualityMap_congr (hA : A.DimLE N) {φ φ' : ControlledSeq.Hom (A.dual N hA) B}
    (h : ∀ i, (φ.f i).f = (φ'.f i).f) : ControlledSeq.dualityMap π hA φ = ControlledSeq.dualityMap π hA φ' := by
  rw [ControlledSeq.Hom.ext_f fun i ↦ Cubical.BasedComplex.Hom.ext (h i)]

theorem isKarEquiv_dualityMap (hA : A.DimLE N) (E : ControlledSeq.HtpyEquiv (A.dual N hA) B) :
    LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π hA E.hom) := by
  have h := (isKarEquiv_id_iff _).mpr ⟨E.toHomotopyEquiv π, rfl⟩
  exact (LTheory.IsKarEquiv.of_isIso (ControlledSeq.dualIso π A N hA).hom).comp h (by simp) (by simp) (by simp)

theorem isIso_toComplex (F : ControlledSeq.Hom A B) (G : ControlledSeq.Hom B A) (h₁ : G.comp F = ControlledSeq.Hom.id A)
    (h₂ : F.comp G = ControlledSeq.Hom.id B) : IsIso (F.toComplex π) :=
  ⟨G.toComplex π, by rw [← ControlledSeq.Hom.toComplex_comp, h₁, ControlledSeq.Hom.toComplex_id],
    by rw [← ControlledSeq.Hom.toComplex_comp, h₂, ControlledSeq.Hom.toComplex_id]⟩

end Asymptotic

variable {A B : BasedComplex.ControlledSeq X}

def Hom.ofCellIso (e : ∀ i, CellIso (A.C i) (B.C i))
    (hl : ∀ i σ, B.label i ((e i).toEquiv σ) = A.label i σ) : ControlledSeq.Hom A B where
  f i := (e i).hom
  tendsto := BasedComplex.PropTendsto.of_label_eq fun i κ σ h ↦ by
    change (if κ = (e i).toEquiv σ then (1 : ℚ) else 0) ≠ 0 at h
    have hκ : κ = (e i).toEquiv σ := by by_contra h'; exact h (if_neg h')
    rw [hκ, hl]

theorem Hom.ofCellIso_f (e : ∀ i, CellIso (A.C i) (B.C i)) (hl) (i : ℕ) :
    ((ControlledSeq.Hom.ofCellIso e hl).f i).f = (e i).mat := rfl

theorem label_symm (e : ∀ i, CellIso (A.C i) (B.C i))
    (hl : ∀ i σ, B.label i ((e i).toEquiv σ) = A.label i σ) (i : ℕ) (σ : (B.C i).X) :
    A.label i ((e i).symm.toEquiv σ) = B.label i σ := by
  rw [← hl, CellIso.apply_symm_apply]

theorem Hom.ofCellIso_comp (e : ∀ i, CellIso (A.C i) (B.C i)) (hl) :
    (ControlledSeq.Hom.ofCellIso (fun i ↦ (e i).symm) (label_symm e hl)).comp (ControlledSeq.Hom.ofCellIso e hl) =
      ControlledSeq.Hom.id A :=
  ControlledSeq.Hom.ext_f fun i ↦ Cubical.BasedComplex.Hom.ext (CellIso.mat_symm_mul_mat (e i))

theorem Hom.ofCellIso_comp' (e : ∀ i, CellIso (A.C i) (B.C i)) (hl) :
    (ControlledSeq.Hom.ofCellIso e hl).comp (ControlledSeq.Hom.ofCellIso (fun i ↦ (e i).symm) (label_symm e hl)) =
      ControlledSeq.Hom.id B :=
  ControlledSeq.Hom.ext_f fun i ↦ Cubical.BasedComplex.Hom.ext (CellIso.mat_mul_mat_symm (e i))

section Asymptotic

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H X] [IsIsometricSMul H X]

instance isIso_ofCellIso (e : ∀ i, CellIso (A.C i) (B.C i)) (hl) :
    IsIso ((ControlledSeq.Hom.ofCellIso e hl).toComplex π) :=
  isIso_toComplex π _ _ (ControlledSeq.Hom.ofCellIso_comp e hl) (ControlledSeq.Hom.ofCellIso_comp' e hl)

end Asymptotic

def Hom.neg (F : ControlledSeq.Hom A B) : ControlledSeq.Hom A B := ⟨fun i ↦ (F.f i).smul (-1), F.tendsto.smul (-1)⟩

section Asymptotic

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H X] [IsIsometricSMul H X]

theorem Hom.neg_toComplex (F : ControlledSeq.Hom A B) : F.neg.toComplex π = -F.toComplex π := by
  ext r
  rw [ControlledSeq.Hom.toComplex_f, HomologicalComplex.neg_f_apply, ControlledSeq.Hom.toComplex_f, ← neg_one_smul ℚ,
    smul_hom]
  rfl

theorem dualityMap_neg {N : ℕ} (hA : A.DimLE N) (φ : ControlledSeq.Hom (A.dual N hA) B) :
    ControlledSeq.dualityMap π hA φ.neg = -ControlledSeq.dualityMap π hA φ := by
  rw [ControlledSeq.dualityMap, ControlledSeq.dualityMap, ControlledSeq.Hom.neg_toComplex, Preadditive.comp_neg]

variable {N : ℕ}

def symPoincareOf (hA : A.DimLE N) (φ : ControlledSeq.Hom (A.dual N hA) A) (hφ : ControlledSeq.IsSymm hA φ)
    (hP : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π hA φ)) :
    LTheory.SymPoincare (Cubical.asymptoticObjInvolution π X) N where
  C := A.toComplex π
  p := 𝟙 _
  p_idem := by simp
  support := ControlledSeq.SymDuality.supportedIn_id π hA
  φ := ControlledSeq.dualityMap π hA φ
  φ_kar := by simp
  symm := isStrictSymm_dualityMap hφ
  poincare := by rw [isPoincare_iff, dualHom_id]; exact hP

@[simp] lemma symPoincareOf_C_X_label.{_lu0} : ∀ {X : Type} [PseudoEMetricSpace.{0} X] {A : HSFormal.Cubical.BasedComplex.ControlledSeq.{0} X} {H : Type _lu0} [Group.{_lu0} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] (π : (i : ℕ) → MonoidHom.{0, _lu0} (G i) H) [MulAction.{_lu0, 0} H X] [IsIsometricSMul.{_lu0, 0} H X] {N : ℕ} (hA : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{0} A N) (φ : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.{0} (HSFormal.Cubical.BasedComplex.ControlledSeq.dual.{0} A N hA) A) (hφ : HSFormal.Cubical.BasedComplex.ControlledSeq.IsSymm.{0} hA φ) (hP : HSFormal.LTheory.IsKarEquiv.{0, 0} (CategoryTheory.CategoryStruct.id.{0, 0} (HSFormal.Compression.dualComplex.{0, 0} (HSFormal.Cubical.asymptoticObjInvolution.{0, _lu0} π X) (↑N) (HSFormal.Cubical.BasedComplex.ControlledSeq.toComplex.{0, _lu0} π A))) (CategoryTheory.CategoryStruct.id.{0, 0} (HSFormal.Cubical.BasedComplex.ControlledSeq.toComplex.{0, _lu0} π A)) (HSFormal.Cubical.BasedComplex.ControlledSeq.dualityMap.{0, _lu0} π hA φ)) (r : ℤ) (i : ℕ) (k : Fin (Fintype.card.{0} ((HSFormal.Cubical.BasedComplex.ControlledSeq.C.{0} A i).Cells r))), Eq.{1} (HSFormal.AsymptoticObject.label.{0, _lu0} (HomologicalComplex.X.{0, 0, 0} (HSFormal.LTheory.SymPoincare.C.{0, 0} (HSFormal.Cubical.BasedComplex.ControlledSeq.symPoincareOf.{_lu0} π hA φ hφ hP)) r) i k) (HSFormal.Cubical.BasedComplex.ControlledSeq.label.{0} A i ↑((Equiv.symm.{1, 1} ((HSFormal.Cubical.BasedComplex.ControlledSeq.C.{0} A i).cellEquiv r)) k)) := by intros; rfl
@[simp] lemma symPoincareOf_C_X_rank.{_lu0} : ∀ {X : Type} [PseudoEMetricSpace.{0} X] {A : HSFormal.Cubical.BasedComplex.ControlledSeq.{0} X} {H : Type _lu0} [Group.{_lu0} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] (π : (i : ℕ) → MonoidHom.{0, _lu0} (G i) H) [MulAction.{_lu0, 0} H X] [IsIsometricSMul.{_lu0, 0} H X] {N : ℕ} (hA : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{0} A N) (φ : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.{0} (HSFormal.Cubical.BasedComplex.ControlledSeq.dual.{0} A N hA) A) (hφ : HSFormal.Cubical.BasedComplex.ControlledSeq.IsSymm.{0} hA φ) (hP : HSFormal.LTheory.IsKarEquiv.{0, 0} (CategoryTheory.CategoryStruct.id.{0, 0} (HSFormal.Compression.dualComplex.{0, 0} (HSFormal.Cubical.asymptoticObjInvolution.{0, _lu0} π X) (↑N) (HSFormal.Cubical.BasedComplex.ControlledSeq.toComplex.{0, _lu0} π A))) (CategoryTheory.CategoryStruct.id.{0, 0} (HSFormal.Cubical.BasedComplex.ControlledSeq.toComplex.{0, _lu0} π A)) (HSFormal.Cubical.BasedComplex.ControlledSeq.dualityMap.{0, _lu0} π hA φ)) (r : ℤ) (i : ℕ), Eq.{1} (HSFormal.AsymptoticObject.rank.{0, _lu0} (HomologicalComplex.X.{0, 0, 0} (HSFormal.LTheory.SymPoincare.C.{0, 0} (HSFormal.Cubical.BasedComplex.ControlledSeq.symPoincareOf.{_lu0} π hA φ hφ hP)) r) i) (Fintype.card.{0} ((HSFormal.Cubical.BasedComplex.ControlledSeq.C.{0} A i).Cells r)) := by intros; rfl
@[simp] lemma symPoincareOf_C_d.{_lu0} : ∀ {X : Type} [PseudoEMetricSpace.{0} X] {A : HSFormal.Cubical.BasedComplex.ControlledSeq.{0} X} {H : Type _lu0} [Group.{_lu0} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] (π : (i : ℕ) → MonoidHom.{0, _lu0} (G i) H) [MulAction.{_lu0, 0} H X] [IsIsometricSMul.{_lu0, 0} H X] {N : ℕ} (hA : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{0} A N) (φ : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.{0} (HSFormal.Cubical.BasedComplex.ControlledSeq.dual.{0} A N hA) A) (hφ : HSFormal.Cubical.BasedComplex.ControlledSeq.IsSymm.{0} hA φ) (hP : HSFormal.LTheory.IsKarEquiv.{0, 0} (CategoryTheory.CategoryStruct.id.{0, 0} (HSFormal.Compression.dualComplex.{0, 0} (HSFormal.Cubical.asymptoticObjInvolution.{0, _lu0} π X) (↑N) (HSFormal.Cubical.BasedComplex.ControlledSeq.toComplex.{0, _lu0} π A))) (CategoryTheory.CategoryStruct.id.{0, 0} (HSFormal.Cubical.BasedComplex.ControlledSeq.toComplex.{0, _lu0} π A)) (HSFormal.Cubical.BasedComplex.ControlledSeq.dualityMap.{0, _lu0} π hA φ)) (r r' : ℤ), Eq.{1} (HomologicalComplex.d.{0, 0, 0} (HSFormal.LTheory.SymPoincare.C.{0, 0} (HSFormal.Cubical.BasedComplex.ControlledSeq.symPoincareOf.{_lu0} π hA φ hφ hP)) r r') (HSFormal.Cubical.BasedComplex.ControlledSeq.hom.{0, _lu0} π (fun (i : ℕ) => (HSFormal.Cubical.BasedComplex.ControlledSeq.C.{0} A i).d) (HSFormal.Cubical.BasedComplex.ControlledSeq.tendsto_d.{0} A) r r') := by intros; rfl
@[simp] lemma symPoincareOf_p.{_lu0} : ∀ {X : Type} [PseudoEMetricSpace.{0} X] {A : HSFormal.Cubical.BasedComplex.ControlledSeq.{0} X} {H : Type _lu0} [Group.{_lu0} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] (π : (i : ℕ) → MonoidHom.{0, _lu0} (G i) H) [MulAction.{_lu0, 0} H X] [IsIsometricSMul.{_lu0, 0} H X] {N : ℕ} (hA : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{0} A N) (φ : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.{0} (HSFormal.Cubical.BasedComplex.ControlledSeq.dual.{0} A N hA) A) (hφ : HSFormal.Cubical.BasedComplex.ControlledSeq.IsSymm.{0} hA φ) (hP : HSFormal.LTheory.IsKarEquiv.{0, 0} (CategoryTheory.CategoryStruct.id.{0, 0} (HSFormal.Compression.dualComplex.{0, 0} (HSFormal.Cubical.asymptoticObjInvolution.{0, _lu0} π X) (↑N) (HSFormal.Cubical.BasedComplex.ControlledSeq.toComplex.{0, _lu0} π A))) (CategoryTheory.CategoryStruct.id.{0, 0} (HSFormal.Cubical.BasedComplex.ControlledSeq.toComplex.{0, _lu0} π A)) (HSFormal.Cubical.BasedComplex.ControlledSeq.dualityMap.{0, _lu0} π hA φ)), Eq.{1} (HSFormal.LTheory.SymPoincare.p.{0, 0} (HSFormal.Cubical.BasedComplex.ControlledSeq.symPoincareOf.{_lu0} π hA φ hφ hP)) (CategoryTheory.CategoryStruct.id.{0, 0} (HSFormal.Cubical.BasedComplex.ControlledSeq.toComplex.{0, _lu0} π A)) := by intros; rfl
@[simp] lemma symPoincareOf_φ.{_lu0} : ∀ {X : Type} [PseudoEMetricSpace.{0} X] {A : HSFormal.Cubical.BasedComplex.ControlledSeq.{0} X} {H : Type _lu0} [Group.{_lu0} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] (π : (i : ℕ) → MonoidHom.{0, _lu0} (G i) H) [MulAction.{_lu0, 0} H X] [IsIsometricSMul.{_lu0, 0} H X] {N : ℕ} (hA : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{0} A N) (φ : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.{0} (HSFormal.Cubical.BasedComplex.ControlledSeq.dual.{0} A N hA) A) (hφ : HSFormal.Cubical.BasedComplex.ControlledSeq.IsSymm.{0} hA φ) (hP : HSFormal.LTheory.IsKarEquiv.{0, 0} (CategoryTheory.CategoryStruct.id.{0, 0} (HSFormal.Compression.dualComplex.{0, 0} (HSFormal.Cubical.asymptoticObjInvolution.{0, _lu0} π X) (↑N) (HSFormal.Cubical.BasedComplex.ControlledSeq.toComplex.{0, _lu0} π A))) (CategoryTheory.CategoryStruct.id.{0, 0} (HSFormal.Cubical.BasedComplex.ControlledSeq.toComplex.{0, _lu0} π A)) (HSFormal.Cubical.BasedComplex.ControlledSeq.dualityMap.{0, _lu0} π hA φ)), Eq.{1} (HSFormal.LTheory.SymPoincare.φ.{0, 0} (HSFormal.Cubical.BasedComplex.ControlledSeq.symPoincareOf.{_lu0} π hA φ hφ hP)) (HSFormal.Cubical.BasedComplex.ControlledSeq.dualityMap.{0, _lu0} π hA φ) := by intros; rfl
end Asymptotic

end ControlledSeq

theorem CellIso.mat_transpose {C D : Cubical.BasedComplex} (e : CellIso C D) : e.matᵀ = e.symm.mat := by
  ext σ ρ
  simp only [transpose_apply, CellIso.mat, of_apply]
  by_cases h : ρ = e.toEquiv σ
  · subst h; simp
  · rw [if_neg h, if_neg]
    rintro rfl
    exact h (e.apply_symm_apply ρ).symm

theorem CellIso.conj_apply {C D : Cubical.BasedComplex} (e : CellIso C D) (M : Matrix C.X C.X ℚ)
    (ρ κ : D.X) : (e.mat * (M * e.matᵀ)) ρ κ = M (e.symm.toEquiv ρ) (e.symm.toEquiv κ) := by
  rw [CellIso.mat_mul_apply, CellIso.mat_transpose]
  have := CellIso.mul_mat_apply e.symm M (e.symm.toEquiv ρ) κ
  rw [this]

abbrev CellIso.transportHom {C D : Cubical.BasedComplex} {N : ℕ} (c : CellIso C D) (hC : C.DimLE N)
    (hD : D.DimLE N) (M : BasedComplex.Hom (C.dual N hC) C) : BasedComplex.Hom (D.dual N hD) D :=
  c.hom.comp (M.comp (c.hom.dual N hC hD))

theorem CellIso.transportHom_apply {C D : Cubical.BasedComplex} {N : ℕ} (c : CellIso C D)
    (hC : C.DimLE N) (hD : D.DimLE N) (M : BasedComplex.Hom (C.dual N hC) C) (σ τ : C.X) :
    (c.transportHom hC hD M).f (c.toEquiv σ) (c.toEquiv τ) = M.f σ τ := by
  change (c.mat * (M.f * c.matᵀ)) _ _ = _
  rw [CellIso.conj_apply, CellIso.symm_apply_apply, CellIso.symm_apply_apply]

theorem CellIso.transportHom_ext {C D : Cubical.BasedComplex} {N : ℕ} (c : CellIso C D)
    (hC : C.DimLE N) (hD : D.DimLE N) (M : BasedComplex.Hom (C.dual N hC) C) (M' : BasedComplex.Hom (D.dual N hD) D)
    (h : ∀ σ τ, M'.f (c.toEquiv σ) (c.toEquiv τ) = M.f σ τ) : c.transportHom hC hD M = M' := by
  refine BasedComplex.Hom.ext (Matrix.ext fun ρ κ ↦ ?_)
  obtain ⟨σ, rfl⟩ := c.toEquiv.surjective ρ
  obtain ⟨τ, rfl⟩ := c.toEquiv.surjective κ
  rw [transportHom_apply, h]

open ControlledSeq

theorem IsSub.restrict_pred {C : Cubical.BasedComplex} {P Q : C.X → Prop} [DecidablePred P]
    (hP : C.IsLocallyClosed P) (hQ : C.IsSub Q) :
    (C.restrict P hP).IsSub fun x ↦ Q x.1 :=
  fun _ _ h hy ↦ hQ _ _ h hy

structure SeqCut (X : Type) [PseudoEMetricSpace X] where
  W : BasedComplex.ControlledSeq X
  N : ℕ
  hW : W.DimLE (N + 1)
  ψ : BasedComplex.ControlledSeq.Hom (W.dual (N + 1) hW) W
  hψ : BasedComplex.ControlledSeq.IsSymm hW ψ
  SA : ∀ i, (W.C i).X → Prop
  SB : ∀ i, (W.C i).X → Prop
  [decA : ∀ i, DecidablePred (SA i)]
  [decB : ∀ i, DecidablePred (SB i)]
  hA : ∀ i, (W.C i).IsSub (SA i)
  hB : ∀ i, (W.C i).IsSub (SB i)
  cover : ∀ i σ, SA i σ ∨ SB i σ
  loc : ∀ i σ τ, (ψ.f i).f σ τ ≠ 0 → ¬SB i τ → SA i σ
  loc' : ∀ i σ τ, (ψ.f i).f σ τ ≠ 0 → ¬SA i τ → SB i σ
  hSig : ∀ i σ, SA i σ → SB i σ → (W.C i).deg σ ≤ N

namespace SeqCut

variable {X : Type} [PseudoEMetricSpace X] (K : SeqCut X)

instance inst_decA : {X : Type} → [PseudoEMetricSpace X] → (self : HSFormal.Cubical.BasedComplex.SeqCut X) → (i : ℕ) → DecidablePred (self.SA i) := @HSFormal.Cubical.BasedComplex.SeqCut.decA
instance inst_decB : {X : Type} → [PseudoEMetricSpace X] → (self : HSFormal.Cubical.BasedComplex.SeqCut X) → (i : ℕ) → DecidablePred (self.SB i) := @HSFormal.Cubical.BasedComplex.SeqCut.decB

abbrev WA : BasedComplex.ControlledSeq X := K.W.restrict K.SA fun i ↦ (K.hA i).isLocallyClosed

abbrev WnB : BasedComplex.ControlledSeq X :=
  K.W.restrict (fun i σ ↦ ¬K.SB i σ) fun i ↦ (K.hB i).isLocallyClosed_compl

abbrev WB : BasedComplex.ControlledSeq X := K.W.restrict K.SB fun i ↦ (K.hB i).isLocallyClosed

abbrev WnA : BasedComplex.ControlledSeq X :=
  K.W.restrict (fun i σ ↦ ¬K.SA i σ) fun i ↦ (K.hA i).isLocallyClosed_compl

theorem hWnB : K.WnB.DimLE (K.N + 1) := fun i σ ↦ K.hW i σ.1
theorem hWB : K.WB.DimLE (K.N + 1) := fun i σ ↦ K.hW i σ.1

theorem T_deg (i : ℕ) (σ τ : (K.W.C i).X) (h : (K.ψ.f i).f σ τ ≠ 0) :
    (K.W.C i).deg σ + (K.W.C i).deg τ = K.N + 1 := by
  have h₁ := (K.ψ.f i).deg0 σ τ h
  have h₂ := K.hW i τ
  change ((K.W.C i).deg σ : ℤ) = ((K.N + 1 - (K.W.C i).deg τ : ℕ) : ℤ) + 0 at h₁
  omega

abbrev Apair : SeqPair X where
  D := K.WA
  N := K.N
  hD i σ := K.hW i σ.1
  S i x := K.SB i x.1
  hS i := BasedComplex.IsSub.restrict_pred (K.hA i).isLocallyClosed (K.hB i)
  hSN i x hx := K.hSig i x.1 x.2 hx
  T i := cutTop (K.hW i) (K.ψ.f i) (K.SA i)
  T_deg i _ _ h := K.T_deg i _ _ h
  T_symm i σ τ := (isSymm_iff (K.ψ.f i)).mp (K.hψ i) σ.1 τ.1
  T_tendsto := tendsto_zero_of_le K.ψ.tendsto fun i ↦
    prop_submatrix_le (u := (K.ψ.f i).f) (source := K.W.label i) (target := K.W.label i)
      Subtype.val Subtype.val
  supp i _ _ h := cutDefect_ne_zero (K.hA i).isLocallyClosed (K.hB i) (K.cover i) (K.loc i)
    (K.loc' i) h

def ladderL : BasedComplex.ControlledSeq.Hom (K.WnB.dual (K.N + 1) K.hWnB) K.WA where
  f i := BasedComplex.ladderLeft (K.hW i) (K.ψ.f i) (K.hA i) (K.hB i) (K.loc i)
  tendsto := tendsto_zero_of_le K.ψ.tendsto fun i ↦
    prop_submatrix_le (u := (K.ψ.f i).f) (source := K.W.label i) (target := K.W.label i)
      Subtype.val Subtype.val

def ladderR : BasedComplex.ControlledSeq.Hom (K.WB.dual (K.N + 1) K.hWB) K.WnA where
  f i := BasedComplex.ladderRight (K.hW i) (K.ψ.f i) (K.hA i) (K.hB i) (K.loc i)
  tendsto := tendsto_zero_of_le K.ψ.tendsto fun i ↦
    prop_submatrix_le (u := (K.ψ.f i).f) (source := K.W.label i) (target := K.W.label i)
      Subtype.val Subtype.val

def relIso (i : ℕ) : CellIso (K.WnB.C i) (K.Apair.Rel.C i) where
  toEquiv :=
    { toFun σ := ⟨⟨σ.1, (K.cover i σ.1).resolve_right σ.2⟩, σ.2⟩
      invFun x := ⟨x.1.1, x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  deg_eq _ := rfl
  d_eq _ _ := rfl

def relIsoHom : BasedComplex.ControlledSeq.Hom K.WnB K.Apair.Rel :=
  ControlledSeq.Hom.ofCellIso K.relIso fun _ _ ↦ rfl

theorem relHom_eq :
    K.Apair.relHom = K.ladderL.comp (K.relIsoHom.dual (K.N + 1) K.hWnB K.Apair.hRel) := by
  refine ControlledSeq.Hom.ext_f fun i ↦ Cubical.BasedComplex.Hom.ext (Matrix.ext fun ρ x ↦ ?_)
  simp only [BasedComplex.ControlledSeq.Hom.comp, Cubical.BasedComplex.Hom.comp, mul_apply]
  symm
  refine (Finset.sum_eq_single (⟨x.1.1, x.2⟩ : (K.WnB.C i).X) ?_ ?_).trans ?_
  · intro σ _ hσ
    change _ * (if x = (K.relIso i).toEquiv σ then (1 : ℚ) else 0) = 0
    rw [if_neg, mul_zero]
    rintro rfl
    exact hσ rfl
  · intro h; exact absurd (Finset.mem_univ _) h
  · change _ * (if x = (K.relIso i).toEquiv ⟨x.1.1, x.2⟩ then (1 : ℚ) else 0) = _
    rw [if_pos (by rfl), mul_one]
    rfl

abbrev Sig : BasedComplex.ControlledSeq X :=
  K.W.restrict (fun i σ ↦ K.SA i σ ∧ K.SB i σ) fun i ↦ ((K.hA i).and (K.hB i)).isLocallyClosed

theorem hSigN : K.Sig.DimLE K.N := fun i σ ↦ K.hSig i σ.1 σ.2.1 σ.2.2

theorem hBd' : K.Apair.Bd.DimLE K.N := K.Apair.hBd

def nest (i : ℕ) : CellIso (K.Sig.C i) (K.Apair.Bd.C i) where
  toEquiv :=
    { toFun σ := ⟨⟨σ.1, σ.2.1⟩, σ.2.2⟩
      invFun x := ⟨x.1.1, x.1.2, x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  deg_eq _ := rfl
  d_eq _ _ := rfl

theorem hsuppA (i : ℕ) : ∀ σ τ : {σ // K.SA i σ},
    cutDefect (K.hW i) (K.ψ.f i) (K.SA i) (K.hA i).isLocallyClosed σ τ ≠ 0 →
      (K.SA i σ.1 ∧ K.SB i σ.1) ∧ (K.SA i τ.1 ∧ K.SB i τ.1) := cutDefect_supp_left (hW := K.hW i) (φ := K.ψ.f i) (K.hA i) (K.hB i)
  (K.cover i) (K.loc i) (K.loc' i)

theorem hsuppB (i : ℕ) : ∀ σ τ : {σ // K.SB i σ},
    cutDefect (K.hW i) (K.ψ.f i) (K.SB i) (K.hB i).isLocallyClosed σ τ ≠ 0 →
      (K.SA i σ.1 ∧ K.SB i σ.1) ∧ (K.SA i τ.1 ∧ K.SB i τ.1) := cutDefect_supp_right (hW := K.hW i) (φ := K.ψ.f i) (K.hA i) (K.hB i)
  (K.cover i) (K.loc i) (K.loc' i)

abbrev bdA (i : ℕ) : Cubical.BasedComplex.Hom ((K.Sig.C i).dual K.N (K.hSigN i)) (K.Sig.C i) :=
  cutBdHom (K.hW i) (K.ψ.f i) (K.SA i) (fun σ ↦ K.SA i σ ∧ K.SB i σ) (K.hA i).isLocallyClosed
    (fun _ h ↦ h.1) ((K.hA i).and (K.hB i)) (K.hSigN i) (K.hsuppA i)

abbrev bdB (i : ℕ) : Cubical.BasedComplex.Hom ((K.Sig.C i).dual K.N (K.hSigN i)) (K.Sig.C i) :=
  cutBdHom (K.hW i) (K.ψ.f i) (K.SB i) (fun σ ↦ K.SA i σ ∧ K.SB i σ) (K.hB i).isLocallyClosed
    (fun _ h ↦ h.2) ((K.hA i).and (K.hB i)) (K.hSigN i) (K.hsuppB i)

def bdHtpy (i : ℕ) : Cubical.BasedComplex.Htpy (K.bdA i) ((K.bdB i).smul (-1)) :=
  cutBdHtpy (K.hW i) (K.ψ.f i) (K.hA i) (K.hB i) (K.hSigN i) (K.cover i) (K.hsuppA i)
    (K.hsuppB i)

theorem bdHom_nest (i : ℕ) (σ τ : (K.Sig.C i).X) :
    (K.Apair.bdHom.f i).f ((K.nest i).toEquiv σ) ((K.nest i).toEquiv τ) = (K.bdA i).f σ τ :=
  rfl

section Asymptotic

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H X] [IsIsometricSMul H X]

theorem isKarEquiv_ladderL (hψ : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hW K.ψ))
    (hR : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hWB K.ladderR)) :
    LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hWnB K.ladderL) := by
  refine isKarEquiv_left (((K.W.splitSeq π K.hB).dual (Cubical.asymptoticObjInvolution π X)
    ((K.N + 1 : ℕ) : ℤ))) (K.W.splitSeq π K.hA) ?_ ?_ hψ hR
  · rw [dualHom_toComplex_comp_dualityMap π K.hW K.hWnB, dualityMap_comp_toComplex]
    refine dualityMap_congr π _ fun i ↦ ?_
    exact congrArg Cubical.BasedComplex.Hom.f
      (ladderLeft_comm (K.hW i) (K.ψ.f i) (K.hA i) (K.hB i) (K.loc i)).symm
  · rw [dualHom_toComplex_comp_dualityMap π K.hWB K.hW, dualityMap_comp_toComplex]
    refine dualityMap_congr π _ fun i ↦ ?_
    exact congrArg Cubical.BasedComplex.Hom.f
      (ladderRight_comm (K.hW i) (K.ψ.f i) (K.hA i) (K.hB i) (K.loc i)).symm

theorem isKarEquiv_relHom (hψ : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hW K.ψ))
    (hR : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hWB K.ladderR)) :
    LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.Apair.hRel K.Apair.relHom) := by
  rw [relHom_eq, ← dualHom_toComplex_comp_dualityMap π K.hWnB K.Apair.hRel]
  haveI : IsIso (K.relIsoHom.toComplex π) := isIso_ofCellIso π _ _
  haveI : IsIso (Compression.dualHom (Cubical.asymptoticObjInvolution π X) ((K.N + 1 : ℕ) : ℤ)
      (K.relIsoHom.toComplex π)) :=
    inferInstanceAs (IsIso (LTheory.dualIso (Cubical.asymptoticObjInvolution π X) ((K.N + 1 : ℕ) : ℤ)
      (asIso (K.relIsoHom.toComplex π))).hom)
  exact (LTheory.IsKarEquiv.of_isIso _).comp (K.isKarEquiv_ladderL π hψ hR) (by simp) (by simp) (by simp)

def toSymPair (hψ : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hW K.ψ))
    (hR : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hWB K.ladderR)) :
    LTheory.SymPair (Cubical.asymptoticObjInvolution π X) K.N :=
  K.Apair.toSymPair π (K.isKarEquiv_relHom π hψ hR)

theorem prop_mat_eq_zero {C D : Cubical.BasedComplex} (e : CellIso C D) {a : C.X → X} {b : D.X → X}
    (h : ∀ σ, b (e.toEquiv σ) = a σ) : HSFormal.prop e.mat a b = 0 :=
  le_antisymm (prop_le_iff.mpr fun ρ σ hρσ ↦ by
    have : ρ = e.toEquiv σ := by
      by_contra h'; exact hρσ (by simp [CellIso.mat, h'])
    rw [this, h, edist_self]) bot_le

theorem bd_isometric (hψ : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hW K.ψ))
    (hR : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hWB K.ladderR)) {L : BasedComplex.ControlledSeq X}
    {hL : L.DimLE K.N} {ψL : BasedComplex.ControlledSeq.Hom (L.dual K.N hL) L} (hψL : BasedComplex.ControlledSeq.IsSymm hL ψL)
    (hPL : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π hL ψL)) (e : ∀ i, CellIso (K.Sig.C i) (L.C i))
    (hl : ∀ i σ, L.label i ((e i).toEquiv σ) = K.W.label i σ.1)
    (hmatch : ∀ i σ τ, (ψL.f i).f ((e i).toEquiv σ) ((e i).toEquiv τ) = (K.bdB i).f σ τ) :
    LTheory.SymPoincare.Isometric (K.toSymPair π hψ hR).bd (symPoincareOf π hL ψL hψL hPL).neg := by
  let c : ∀ i, CellIso (K.Apair.Bd.C i) (L.C i) := fun i ↦ (K.nest i).symm.trans (e i)
  have hc : ∀ i x, L.label i ((c i).toEquiv x) = K.Apair.Bd.label i x := fun i x ↦ hl i _
  let F : BasedComplex.ControlledSeq.Hom K.Apair.Bd L := ControlledSeq.Hom.ofCellIso c hc
  let Fi : BasedComplex.ControlledSeq.Hom L K.Apair.Bd := ControlledSeq.Hom.ofCellIso (fun i ↦ (c i).symm) (label_symm c hc)
  
  have h₁ : ∀ i, (e i).transportHom (K.hSigN i) (hL i) (K.bdA i) =
      ((F.comp K.Apair.bdHom).comp (F.dual K.N K.Apair.hBd hL)).f i := fun i ↦ by
    refine CellIso.transportHom_ext _ _ _ _ _ fun σ τ ↦ ?_
    have := (c i).transportHom_apply (K.hBd' i) (hL i) (K.Apair.bdHom.f i) ((K.nest i).toEquiv σ)
      ((K.nest i).toEquiv τ)
    simp only [c, CellIso.trans_apply, CellIso.symm_apply_apply] at this
    rw [← K.bdHom_nest i, ← this, CellIso.transportHom]
    exact congrArg (fun M : Cubical.BasedComplex.Hom ((L.C i).dual K.N (hL i)) (L.C i) ↦
      M.f ((e i).toEquiv σ) ((e i).toEquiv τ))
      (Cubical.BasedComplex.Hom.comp_assoc ((c i).hom) (K.Apair.bdHom.f i)
        ((c i).hom.dual K.N (K.hBd' i) (hL i)))
  have h₂ : ∀ i, (e i).transportHom (K.hSigN i) (hL i) ((K.bdB i).smul (-1)) = ψL.neg.f i :=
    fun i ↦ CellIso.transportHom_ext _ _ _ _ _ fun σ τ ↦ by
      change (-1 : ℚ) • (ψL.f i).f _ _ = (-1 : ℚ) • (K.bdB i).f σ τ
      rw [hmatch]
  let Hc : BasedComplex.ControlledSeq.Htpy ((F.comp K.Apair.bdHom).comp (F.dual K.N K.Apair.hBd hL))
      ψL.neg :=
    { h := fun i ↦ (((K.bdHtpy i).compRight ((e i).hom.dual K.N (K.hSigN i) (hL i))).compLeft
        (e i).hom).congr (h₁ i) (h₂ i)
      tendsto := by
        refine tendsto_zero_of_le K.ψ.tendsto fun i ↦ ?_
        dsimp only
        rw [BasedComplex.Htpy.congr_h, BasedComplex.Htpy.compLeft_h, BasedComplex.Htpy.compRight_h, BasedComplex.Hom.dual_f]
        change HSFormal.prop ((e i).mat * (_ * (e i).matᵀ)) (L.label i) (L.label i) ≤ _
        rw [CellIso.mat_transpose]
        refine prop_mul_le_of_le (b := K.Sig.label i) (prop_mul_le_of_le
          (b := K.Sig.label i) (le_of_eq (prop_mat_eq_zero (e i).symm fun ρ ↦ ?_))
          (prop_submatrix_le (u := (K.ψ.f i).f) (source := K.W.label i)
            (target := K.W.label i) Subtype.val Subtype.val) (by rw [zero_add]))
          (le_of_eq (prop_mat_eq_zero (e i) (hl i))) (by rw [add_zero])
        have := hl i ((e i).symm.toEquiv ρ)
        rw [CellIso.apply_symm_apply] at this
        exact this.symm }
  refine ⟨⟨F.toComplex π, Fi.toComplex π, by simp [symPoincareOf, toSymPair],
    by simp [symPoincareOf, toSymPair],
    Homotopy.ofEq ?_, Homotopy.ofEq ?_, LTheory.homotopyCongr
      (((Hc.toHomotopy π)).compLeft (ControlledSeq.dualIso π L K.N hL).hom) ?_ ?_⟩⟩
  · change ControlledSeq.Hom.toComplex π F ≫ ControlledSeq.Hom.toComplex π Fi = 𝟙 _
    rw [← ControlledSeq.Hom.toComplex_comp, ControlledSeq.Hom.ofCellIso_comp, ControlledSeq.Hom.toComplex_id]
  · change ControlledSeq.Hom.toComplex π Fi ≫ ControlledSeq.Hom.toComplex π F = 𝟙 _
    rw [← ControlledSeq.Hom.toComplex_comp, ControlledSeq.Hom.ofCellIso_comp', ControlledSeq.Hom.toComplex_id]
  · change ControlledSeq.dualityMap π hL _ = _
    rw [← dualHom_toComplex_comp_dualityMap π K.hBd' hL, ← dualityMap_comp_toComplex]
    rfl
  · change ControlledSeq.dualityMap π hL _ = _
    rw [dualityMap_neg]
    rfl

end Asymptotic

end SeqCut

end BasedComplex

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.PinchControl
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker ENNReal

namespace BasedComplex

section Transport

variable {E : Type*} [PseudoEMetricSpace E]

theorem HtpyEquiv.PropLE.transpose {C D : Cubical.BasedComplex} {N : ℕ} {hC : C.DimLE N}
    {hD : D.DimLE N} {e : BasedComplex.HtpyEquiv (C.dual N hC) D} {a : C.X → E} {b : D.X → E}
    {r s : ℝ≥0∞} (he : e.PropLE a b r s) : (e.transpose hC hD).PropLE b a r s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change HSFormal.prop (C.eps N * e.hom.fᵀ) b a ≤ r
    exact prop_mul_le_of_le (prop_transpose.trans_le he.hom) (prop_diagonal_le _ _)
      (by rw [add_zero])
  · change HSFormal.prop (e.inv.fᵀ * C.eps N) a b ≤ r
    exact prop_mul_le_of_le (prop_diagonal_le _ _) (prop_transpose.trans_le he.inv)
      (by rw [zero_add])
  · rw [BasedComplex.HtpyEquiv.transpose, BasedComplex.HtpyEquiv.trans_homInv_h]
    simp [BasedComplex.bidualEquiv, BasedComplex.HtpyEquiv.dual]
    change HSFormal.prop ((-(-1 : ℚ) ^ N) • (e.invHom.hᵀ * D.sgn)) b b ≤ s
    exact (prop_smul_le _).trans (prop_mul_le_of_le (prop_diagonal_le _ _)
      (prop_transpose.trans_le he.invHom) (by rw [zero_add]))
  · rw [BasedComplex.HtpyEquiv.transpose, BasedComplex.HtpyEquiv.trans_invHom_h]
    simp [BasedComplex.bidualEquiv, BasedComplex.HtpyEquiv.dual]
    change HSFormal.prop (C.eps N * (((-(-1 : ℚ) ^ N) • (e.homInv.hᵀ * (C.dual N hC).sgn)) * C.eps N))
      a a ≤ s
    refine prop_mul_le_of_le (prop_mul_le_of_le (prop_diagonal_le _ _) ((prop_smul_le _).trans
      (prop_mul_le_of_le (prop_diagonal_le _ _) (prop_transpose.trans_le he.homInv)
        (by rw [zero_add]))) (by rw [zero_add])) (prop_diagonal_le _ _) (by rw [add_zero])

theorem HtpyEquiv.PropLE.ofHtpy {A B : Cubical.BasedComplex} {e : BasedComplex.HtpyEquiv A B} {f : BasedComplex.Hom A B}
    (H : BasedComplex.Htpy e.hom f) {a : A.X → E} {b : B.X → E} {r s t : ℝ≥0∞} (he : e.PropLE a b r s)
    (hf : HSFormal.prop f.f a b ≤ r) (hH : HSFormal.prop H.h a b ≤ t) (hrt : r + t ≤ s) :
    (e.ofHtpy H).PropLE a b r s := by
  refine ⟨hf, he.inv, ?_, ?_⟩
  · change HSFormal.prop (e.inv.f * -H.h + e.homInv.h) a a ≤ s
    exact prop_add_le.trans (max_le (prop_mul_le_of_le (prop_neg.trans_le hH) he.inv
      (by rw [add_comm]; exact hrt)) he.homInv)
  · change HSFormal.prop (-H.h * e.inv.f + e.invHom.h) b b ≤ s
    exact prop_add_le.trans (max_le (prop_mul_le_of_le he.inv (prop_neg.trans_le hH) hrt)
      he.invHom)

end Transport

section Arc

variable (L : ℝ) [Fact (0 < L)] (M m : ℕ) [NeZero M] (h : m + 1 < M) (a : Fin M)

def interval.Adj : (BasedComplex.interval (m + 1)).X → (BasedComplex.interval (m + 1)).X → Prop
  | .inl v, .inr e => v = e.castSucc ∨ v = e.succ
  | .inr e, .inl v => v = e.castSucc ∨ v = e.succ
  | _, _ => False

theorem circle.arc_adj {x y : (BasedComplex.interval (m + 1)).X} (hxy : BasedComplex.interval.Adj m x y) :
    BasedComplex.circle.Adj M ((BasedComplex.circle.arc M a (m + 1) h).toFun x) ((BasedComplex.circle.arc M a (m + 1) h).toFun y) := by
  have key : ∀ (v : Fin (m + 2)) (e : Fin (m + 1)), v = e.castSucc ∨ v = e.succ →
      (a + Fin.castLE (by omega) v : Fin M) = a + Fin.castLE (by omega) e ∨
        (a + Fin.castLE (by omega) v : Fin M) = a + Fin.castLE (by omega) e + 1 := by
    rintro v e (rfl | rfl)
    · exact .inl (congrArg (a + ·) (Fin.ext rfl))
    · refine .inr ?_
      rw [add_assoc]
      congr 1
      ext
      simp only [Fin.val_add, Fin.val_castLE, Fin.val_succ, Fin.val_one', Nat.add_mod_mod]
      exact (Nat.mod_eq_of_lt (by have := e.2; omega)).symm
  rcases x with v | e <;> rcases y with w | f <;> simp only [BasedComplex.interval.Adj] at hxy
  · exact key v f hxy
  · exact key w e hxy

def interval.arcLabel : (BasedComplex.interval (m + 1)).X → AddCircle L :=
  BasedComplex.circle.center L M ∘ (BasedComplex.circle.arc M a (m + 1) h).toFun

variable {L M m h a}

theorem interval.prop_le_of_adj {A B : Type*} {α : A → (BasedComplex.interval (m + 1)).X}
    {β : B → (BasedComplex.interval (m + 1)).X} {u : Matrix B A ℚ}
    (hu : ∀ b a', u b a' ≠ 0 → BasedComplex.interval.Adj m (β b) (α a')) :
    HSFormal.prop u (BasedComplex.interval.arcLabel L M m h a ∘ α) (BasedComplex.interval.arcLabel L M m h a ∘ β) ≤
      ENNReal.ofReal (BasedComplex.mesh L M / 2) :=
  prop_le_iff.mpr fun b a' hba ↦ BasedComplex.circle.edist_center_le L M (BasedComplex.circle.arc_adj M m h a (hu b a' hba))

omit [Fact (0 < L)] in

theorem interval.prop_le_of_eq {A B : Type*} {α : A → (BasedComplex.interval (m + 1)).X}
    {β : B → (BasedComplex.interval (m + 1)).X} {u : Matrix B A ℚ} (hu : ∀ b a', u b a' ≠ 0 → β b = α a')
    {r : ℝ≥0∞} : HSFormal.prop u (BasedComplex.interval.arcLabel L M m h a ∘ α) (BasedComplex.interval.arcLabel L M m h a ∘ β) ≤ r :=
  prop_le_iff.mpr fun b a' hba ↦ by
    rw [Function.comp_apply, Function.comp_apply, hu b a' hba, edist_self]
    exact zero_le

theorem interval.half_le_mesh : ENNReal.ofReal (BasedComplex.mesh L M / 2) ≤ ENNReal.ofReal (BasedComplex.mesh L M) :=
  ENNReal.ofReal_le_ofReal (by linarith [mesh_pos L M])

theorem interval.half_add_half :
    ENNReal.ofReal (BasedComplex.mesh L M / 2) + ENNReal.ofReal (BasedComplex.mesh L M / 2) ≤ ENNReal.ofReal (BasedComplex.mesh L M) := by
  rw [← ENNReal.ofReal_add (by linarith [mesh_pos L M]) (by linarith [mesh_pos L M])]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem interval.relDualityLoc_propLE :
    (BasedComplex.interval.relDualityLoc m).PropLE (BasedComplex.interval.arcLabel L M m h a ∘ Subtype.val)
      (BasedComplex.interval.arcLabel L M m h a) (ENNReal.ofReal (BasedComplex.mesh L M / 2))
      (ENNReal.ofReal (BasedComplex.mesh L M)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine BasedComplex.interval.prop_le_of_adj (β := id) fun σ τ hστ ↦ ?_
    change (BasedComplex.interval.capRel m).f σ τ ≠ 0 at hστ
    rw [BasedComplex.interval.capRel_f_eq] at hστ
    rcases σ with v | e <;> rcases τ with ⟨w | f, hτ⟩ <;>
      simp [BasedComplex.interval.capFull] at hστ <;> simp [BasedComplex.interval.Adj, hστ]
  · refine BasedComplex.interval.prop_le_of_adj (α := id) fun τ σ hστ ↦ ?_
    change BasedComplex.interval.locG m τ.1 σ ≠ 0 at hστ
    obtain ⟨τ, hτ⟩ := τ
    rcases τ with v | e <;> rcases σ with w | f <;> simp [BasedComplex.interval.locG] at hστ
    · simp [BasedComplex.interval.Adj, hστ.1]
    · by_cases h₁ : w = e.castSucc
      · simp [BasedComplex.interval.Adj, h₁]
      · rw [if_neg h₁, zero_add] at hστ
        have := (ite_ne_right_iff.mp hστ).1
        simp [BasedComplex.interval.Adj, this.2, this.1]
  · change HSFormal.prop (BasedComplex.Htpy.ofEq _).h _ _ ≤ _
    erw [BasedComplex.Htpy.ofEq_h, prop_zero]
    exact zero_le
  · refine (BasedComplex.interval.prop_le_of_adj (α := id) (β := id) fun τ σ hστ ↦ ?_).trans
      BasedComplex.interval.half_le_mesh
    change BasedComplex.interval.locH m τ σ ≠ 0 at hστ
    rcases τ with v | e <;> rcases σ with w | f <;> simp [BasedComplex.interval.locH] at hστ
    simp [BasedComplex.interval.Adj, hστ.1, hστ.2]

theorem interval.symRelDualityLoc_propLE :
    (BasedComplex.interval.symRelDualityLoc m).PropLE (BasedComplex.interval.arcLabel L M m h a ∘ Subtype.val)
      (BasedComplex.interval.arcLabel L M m h a) (ENNReal.ofReal (BasedComplex.mesh L M / 2))
      (ENNReal.ofReal (BasedComplex.mesh L M)) := by
  refine BasedComplex.HtpyEquiv.PropLE.ofHtpy (t := 0) _ BasedComplex.interval.relDualityLoc_propLE ?_ ?_ ?_
  · refine BasedComplex.interval.prop_le_of_adj (β := id) fun σ τ hστ ↦ ?_
    change (BasedComplex.interval.symCapRel m).f σ τ ≠ 0 at hστ
    rw [BasedComplex.interval.symCapRel_f, submatrix_apply] at hστ
    obtain ⟨τ, hτ⟩ := τ
    rcases σ with v | e <;> rcases τ with w | f <;> simp [BasedComplex.interval.symMat] at hστ
    · by_cases h₁ : v = f.castSucc
      · simp [BasedComplex.interval.Adj, h₁]
      · simp [h₁] at hστ; simp [BasedComplex.interval.Adj, hστ]
    · by_cases h₁ : w = e.succ
      · simp [BasedComplex.interval.Adj, h₁]
      · simp [h₁] at hστ; simp [BasedComplex.interval.Adj, hστ]
  · refine BasedComplex.interval.prop_le_of_eq (β := id) fun σ τ hστ ↦ ?_
    change BasedComplex.interval.halfFlip m σ τ ≠ 0 at hστ
    obtain ⟨τ, hτ⟩ := τ
    rcases σ with v | e <;> rcases τ with w | f <;>
      simp [BasedComplex.interval.halfFlip, BasedComplex.interval.halfFlipFull] at hστ
    simp [hστ]
  · rw [add_zero]; exact BasedComplex.interval.half_le_mesh

theorem interval.symAbsDualityLoc_propLE :
    (BasedComplex.interval.symAbsDualityLoc m).PropLE (BasedComplex.interval.arcLabel L M m h a)
      (BasedComplex.interval.arcLabel L M m h a ∘ Subtype.val) (ENNReal.ofReal (BasedComplex.mesh L M / 2))
      (ENNReal.ofReal (BasedComplex.mesh L M)) :=
  BasedComplex.interval.symRelDualityLoc_propLE.transpose

end Arc

section Cube

variable (L : ℝ) [Fact (0 < L)] (M m : ℕ) [NeZero M] (h : m + 1 < M)

theorem cube.symAbsDualityLoc_propLE (n : ℕ) (a : Fin n → Fin M) :
    (BasedComplex.cube.symAbsDualityLoc m n).PropLE (BasedComplex.prodLabel n fun i ↦ BasedComplex.interval.arcLabel L M m h (a i))
      (BasedComplex.prodLabel n fun i ↦ BasedComplex.interval.arcLabel L M m h (a i) ∘ Subtype.val)
      (ENNReal.ofReal (BasedComplex.mesh L M / 2)) (ENNReal.ofReal (BasedComplex.mesh L M)) :=
  BasedComplex.HtpyEquiv.PropLE.dualProd BasedComplex.interval.half_add_half n fun _ ↦ BasedComplex.interval.symAbsDualityLoc_propLE

theorem cubeCP.symAbsDualityLoc_propLE (n : ℕ) (a : Fin n → Fin M) :
    (cubeCP.symAbsDualityLoc m n).PropLE
      (fun q ↦ BasedComplex.prodLabel n (fun i ↦ BasedComplex.interval.arcLabel L M m h (a i)) q.1)
      (fun q ↦ BasedComplex.prodLabel n (fun i ↦ BasedComplex.interval.arcLabel L M m h (a i) ∘ Subtype.val) q.1)
      (ENNReal.ofReal (BasedComplex.mesh L M / 2)) (ENNReal.ofReal (BasedComplex.mesh L M)) :=
  (BasedComplex.cube.symAbsDualityLoc_propLE L M m h n a).dualTensor_fst _

omit [Fact (0 < L)] in

theorem torus.prodLabel_boxInj : (n : ℕ) → (a : Fin n → Fin M) → (x : (BasedComplex.cube (m + 1) n).X) →
    BasedComplex.prodLabel n (fun i ↦ BasedComplex.interval.arcLabel L M m h (a i)) x =
      BasedComplex.torus.center L M n ((BasedComplex.torus.boxInj M m h a).toFun x)
  | 0, _, _ => funext fun i ↦ i.elim0
  | n + 1, a, ⟨x₀, x'⟩ => by
    change (Fin.cons _ _ : Fin (n + 1) → AddCircle L) = Fin.cons _ _
    rw [BasedComplex.torus.prodLabel_boxInj n (fun i ↦ a i.succ) x']
    rfl

end Cube

end BasedComplex

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.PinchReduction
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open CategoryTheory

namespace HSFormal

namespace LTheory.LowerLTheory

variable (𝕃 : LTheory.LowerLTheory)

theorem iterDown_eq_of_steps_lt (C : ℕ → LTheory.InvCat) (d : ℤ)
    (f : ∀ k : ℕ, 𝕃.L (C (k + 1)) ((k : ℤ) + d + 1) →+ 𝕃.L (C k) ((k : ℤ) + d))
    (x : ∀ k : ℕ, 𝕃.L (C k) ((k : ℤ) + d)) (u : ℕ → ℤˣ) (n : ℕ)
    (hx : ∀ k < n, f k (𝕃.castDeg _ (natDeg_succ k d) (x (k + 1))) = u k • x k) :
    𝕃.iterDown C d f n (x n) =
      (∏ k ∈ Finset.range n, u k) • 𝕃.castDeg (C 0) (by simp) (x 0) := by
  induction n with
  | zero => simp [LowerLTheory.iterDown]
  | succ n ih =>
    simp only [LowerLTheory.iterDown, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [hx n (Nat.lt_succ_self n), Units.smul_def, map_zsmul,
      ih fun k hk ↦ hx k (Nat.lt_succ_of_lt hk), ← Units.smul_def, smul_smul,
      Finset.prod_range_succ, mul_comm]

theorem eq_zero_of_forall_U {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) (hU : ∀ X, F.U X) {n : ℤ}
    (x : 𝕃.L F.quot n) : x = 0 := by
  have hz : ∀ X : F.quot, (𝟙 X : X ⟶ X) = 0 := fun X ↦
    (F.isZero_proj_obj (hU X.as)).eq_of_src _ _
  have hS : LTheory.InvCat.IsFinSum (fun i : Empty ↦ i.elim) (𝟙 F.quot) :=
    { inc := fun i ↦ i.elim
      inc_star_self := fun i ↦ i.elim
      inc_star_ne := fun i ↦ i.elim
      total := fun X ↦ by
        rw [Finset.univ_eq_empty, Finset.sum_empty]; exact (hz X).symm }
  have h := 𝕃.map_finSum hS n
  rw [𝕃.map_id, Finset.univ_eq_empty, Finset.sum_empty] at h
  exact DFunLike.congr_fun h x

end LTheory.LowerLTheory

open LTheory AsymptoticCategory

variable (𝕃 : LTheory.LowerLTheory)

structure CubeCutSteps' {p : ℕ} (cd : HSFormal.ControlData p) where
  x : ∀ k : ℕ, 𝕃.L (cd.cubeFlag.C (HSFormal.scalarHom cd.Cp) k) ((k : ℤ) + 4)
  u₀ : ℤˣ
  u : ℕ → ℤˣ
  cut : cd.cubeFlag.cut (HSFormal.scalarHom cd.Cp) 𝕃 (((cd.n - 1 : ℕ) : ℤ) + 4)
      (𝕃.castDeg _ cd.N_eq (germClass 𝕃 cd)) = u₀ • x (cd.n - 1)
  mvCut : ∀ k < cd.n - 1, cd.cubeFlag.mvCut (HSFormal.scalarHom cd.Cp) 𝕃 k ((k : ℤ) + 4)
      (𝕃.castDeg _ (LTheory.LowerLTheory.natDeg_succ k 4) (x (k + 1))) = u k • x k
  last : HSFormal.IsSignTail (𝕃.σtail (HSFormal.scalarHom cd.Cp)
      (𝕃.map ((LTheory.supportKaroubiFiltration (HSFormal.scalarHom cd.Cp) cd.cubeFlag.P).incl ≫
        AsymptoticCategory.forgetControl (HSFormal.scalarHom cd.Cp) (HSFormal.RoundSphere cd.n)) 4
        (LTheory.projSep 𝕃 cd.cubeFlag.hP cd.cubeFlag.hQ cd.cubeFlag.PY cd.cubeFlag.QY cd.cubeFlag.YPQ
          cd.cubeFlag.PQ 4 (𝕃.castDeg _ (by simp) (x 0)))))

theorem pinchSignature_of_cutSteps'
    (h : ∀ ⦃p : ℕ⦄ [Fact p.Prime] (cd : HSFormal.ControlData p), Nonempty (CubeCutSteps' 𝕃 cd)) :
    HSFormal.PinchSignature (HSFormal.fibreSignatureOf 𝕃 cubeFlagChoice) HSFormal.manifoldGerm := by
  intro p _ cd
  obtain ⟨S⟩ := h cd
  change HSFormal.IsSignTail (𝕃.σtail (HSFormal.scalarHom cd.Cp) (cd.delta1 𝕃 cd.cubeFlag (germClass 𝕃 cd)))
  simp only [HSFormal.ControlData.delta1, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [LTheory.CutFlag.delta_apply, S.cut, Units.smul_def, map_zsmul,
    𝕃.iterDown_eq_of_steps_lt _ 4 _ S.x S.u _ S.mvCut, Units.smul_def, map_zsmul, map_zsmul,
    map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← Units.smul_def, ← Units.smul_def]
  exact (S.last.units_smul _).units_smul _

namespace ControlData

variable {p : ℕ} (cd : HSFormal.ControlData p)

theorem cubeFlag_a_subset_b : cd.cubeFlag.a (cd.n - 1) ⊆ cd.cubeFlag.b (cd.n - 1) := by
  intro z hz
  obtain ⟨v, hv, rfl⟩ := hz
  refine ⟨v, ?_, rfl⟩
  have h1 : cd.n - 2 - (cd.n - 1) = 0 := by omega
  have h2 : cd.n - 1 - (cd.n - 1) = 0 := by omega
  simp only [h1, h2] at hv ⊢
  exact hv.1

theorem cubeFlag_mvCut_last (d : ℤ) (y : 𝕃.L (cd.cubeFlag.C (HSFormal.scalarHom cd.Cp) (cd.n - 1 + 1))
    (d + 1)) : cd.cubeFlag.mvCut (HSFormal.scalarHom cd.Cp) 𝕃 (cd.n - 1) d y = 0 := by
  rw [LTheory.CutFlag.mvCut_apply]
  simp only [LTheory.mvBdry41, LTheory.LowerLTheory.mvBdryOf, MVNilpotence.mvBdry_apply]
  rw [𝕃.eq_zero_of_forall_U _ (fun X ↦ ?_) (𝕃.map _ _ _), map_zero, map_zero, map_zero]
  have h : X.obj.as.IsSupported (cd.cubeFlag.a (cd.n - 1) ∪ cd.cubeFlag.b (cd.n - 1)) := X.2
  exact HSFormal.AsymptoticObject.IsSupported.mono (Set.union_subset cd.cubeFlag_a_subset_b le_rfl) h

end ControlData

theorem units_smul_eq_zero {M : Type*} [AddCommGroup M] {u : ℤˣ} {x : M} (h : u • x = 0) :
    x = 0 := by
  have := congrArg (u⁻¹ • ·) h
  simpa [smul_smul] using this

theorem CubeCutSteps.false {p : ℕ} {cd : HSFormal.ControlData p} (S : CubeCutSteps 𝕃 cd) : False := by
  have hx : ∀ j ≤ cd.n - 1, S.x (cd.n - 1 - j) = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      have h := S.mvCut (cd.n - 1)
      rw [cd.cubeFlag_mvCut_last 𝕃] at h
      exact units_smul_eq_zero h.symm
    | succ j ih =>
      intro hj
      have h := S.mvCut (cd.n - 1 - (j + 1))
      have e : cd.n - 1 - (j + 1) + 1 = cd.n - 1 - j := by omega
      have h' : S.x (cd.n - 1 - (j + 1) + 1) = 0 := by
        rw [e]; exact ih (by omega)
      rw [h', map_zero, map_zero] at h
      exact units_smul_eq_zero h.symm
  have h0 := hx (cd.n - 1) le_rfl
  rw [Nat.sub_self] at h0
  have h := S.last
  rw [h0, map_zero, map_zero, map_zero, map_zero] at h
  have h' : HSFormal.IsSignTail ((fun _ ↦ (0 : ℤ) : ℕ → ℤ) : HSFormal.Tail) := h
  rw [isSignTail_coe] at h'
  obtain ⟨i, hi⟩ := h'.exists
  exact not_isUnit_zero hi

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CutSupport
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Filter Matrix CategoryTheory CategoryTheory.Limits HSFormal.LTheory HSFormal.Compression
  Metric HSFormal.AsymptoticCategory HSFormal.AsymptoticObject
open scoped ENNReal Topology Pointwise

namespace BasedComplex.ControlledSeq

variable {X : Type} [PseudoEMetricSpace X]

def LabelsNear (A : BasedComplex.ControlledSeq X) (S : Set X) : Prop :=
  Tendsto (fun i ↦ ⨆ σ, infEDist (A.label i σ) S) atTop (𝓝 0)

theorem LabelsNear.mono {A : BasedComplex.ControlledSeq X} {S T : Set X} (h : A.LabelsNear S) (hST : S ⊆ T) :
    A.LabelsNear T :=
  tendsto_zero_of_le h fun _ ↦ iSup_mono fun _ ↦ infEDist_anti hST

theorem labelsNear_restrict (A : BasedComplex.ControlledSeq X) {P : ∀ i, (A.C i).X → Prop}
    [∀ i, DecidablePred (P i)] (hP : ∀ i, (A.C i).IsLocallyClosed (P i)) {S : Set X}
    (h : Tendsto (fun i ↦ ⨆ (σ) (_ : P i σ), infEDist (A.label i σ) S) atTop (𝓝 0)) :
    (A.restrict P hP).LabelsNear S :=
  tendsto_zero_of_le h fun i ↦ iSup_le fun σ ↦
    le_iSup₂_of_le (f := fun σ (_ : P i σ) ↦ infEDist (A.label i σ) S) σ.1 σ.2 le_rfl

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H X] [IsIsometricSMul H X]

theorem isSupported_obj {A : BasedComplex.ControlledSeq X} {S : Set X} (hS : ∀ h : H, h • S = S)
    (hA : A.LabelsNear S) (r : ℤ) : (A.obj π r).IsSupported S :=
  tendsto_zero_of_le hA fun i ↦ iSup_le fun b ↦ by
    rw [AsymptoticObject.fullLabel, infEDist_smul_of_invariant hS]
    exact le_iSup (fun σ ↦ infEDist (A.label i σ) S) _

theorem supportProperty_obj {A : BasedComplex.ControlledSeq X} {S : Set X} (hS : ∀ h : H, h • S = S)
    (hA : A.LabelsNear S) (r : ℤ) :
    AsymptoticCategory.supportProperty S (HSFormal.AsymptoticCategory.functor.obj (A.obj π r)) :=
  isSupported_obj π hS hA r

theorem inIdeal_hom {A B : BasedComplex.ControlledSeq X} (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu)
    (r r' : ℤ) {S : Set X} (hS : ∀ h : H, h • S = S)
    (h : Tendsto (fun i ↦ ⨆ (κ) (σ) (_ : u i κ σ ≠ 0),
      max (infEDist (B.label i κ) S) (infEDist (A.label i σ) S)) atTop (𝓝 0)) :
    AsymptoticCategory.InIdeal S (HSFormal.AsymptoticCategory.functor.map (ControlledSeq.hom (A := A) (B := B) π u hu r r')) := by
  refine (inIdeal_map_iff _).mpr (tendsto_zero_of_le h fun i ↦ endpointDist_le_iff.mpr ?_)
  intro c a hca
  rw [hom_val] at hca
  obtain ⟨-, hne⟩ := sheet_apply_ne_zero hca
  have hle : max (infEDist (B.label i ((BasedComplex.cellEquiv (B.C i) r').symm c.1).1) S)
      (infEDist (A.label i ((BasedComplex.cellEquiv (A.C i) r).symm a.1).1) S) ≤
      ⨆ (κ) (σ) (_ : u i κ σ ≠ 0), max (infEDist (B.label i κ) S) (infEDist (A.label i σ) S) :=
    le_iSup₂_of_le (f := fun κ σ ↦ ⨆ (_ : u i κ σ ≠ 0),
      max (infEDist (B.label i κ) S) (infEDist (A.label i σ) S)) _ _ (le_iSup_of_le hne le_rfl)
  rw [AsymptoticObject.fullLabel, AsymptoticObject.fullLabel, infEDist_smul_of_invariant hS, infEDist_smul_of_invariant hS]
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

end BasedComplex.ControlledSeq

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CubeFaceBased
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker ENNReal

namespace BasedComplex

instance interval.decIsVEnd (ℓ : ℕ) : DecidablePred (BasedComplex.interval.IsVEnd ℓ) := fun σ ↦
  inferInstanceAs (Decidable (σ = .inl 0 ∨ σ = .inl (Fin.last ℓ)))

instance cube.decBdry (ℓ n : ℕ) : DecidablePred (BasedComplex.cube.Bdry ℓ (n := n)) := fun σ ↦
  inferInstanceAs (Decidable (∃ i, BasedComplex.interval.IsVEnd ℓ (BasedComplex.coord n σ i)))

instance cube.decTop (ℓ n : ℕ) : DecidablePred (BasedComplex.cube.Top ℓ (n := n)) := fun σ ↦
  inferInstanceAs (Decidable (σ.1 = .inl (Fin.last ℓ)))

instance cube.decRest (ℓ n : ℕ) : DecidablePred (BasedComplex.cube.Rest ℓ (n := n)) := fun σ ↦
  inferInstanceAs (Decidable (σ.1 = .inl 0 ∨ BasedComplex.cube.Bdry ℓ σ.2))

theorem defect_eq_zero_of_rows {C : Cubical.BasedComplex} {N : ℕ} (hC : C.DimLE N)
    {T : Matrix C.X C.X ℚ} {P : C.X → Prop} [DecidablePred P] (hP : C.IsSub P)
    (H : BasedComplex.Hom (C.dual N hC) (C.restrict (fun σ ↦ ¬P σ) hP.isLocallyClosed_compl))
    (hH : ∀ σ y, H.f σ y = T σ.1 y) {x : C.X} (hx : ¬P x) (y : C.X) :
    defect C N hC T x y = 0 := by
  have hc := congr_fun (congr_fun H.comm ⟨x, hx⟩) y
  simp only [mul_apply] at hc
  rw [defect, Matrix.sub_apply, sub_eq_zero, mul_apply, mul_apply,
    ← sum_subtype_eq (P := fun σ ↦ ¬P σ) (fun κ ↦ C.d x κ * T κ y)
      (fun κ h hκ ↦ hx (hP _ _ (left_ne_zero_of_mul h) hκ))]
  simp only [hH] at hc
  exact hc

theorem prodLabel_cellInj {E : Type*} : (n : ℕ) → {C D : Fin n → Cubical.BasedComplex} →
    (f : ∀ i, CellInj (C i) (D i)) → (b : ∀ i, (D i).X → E) → (p : (BasedComplex.prodComplex n C).X) →
    BasedComplex.prodLabel n b ((CellInj.prod n f).toFun p) = BasedComplex.prodLabel n (fun i ↦ b i ∘ (f i).toFun) p
  | 0, _, _, _, _, _ => funext fun i ↦ i.elim0
  | n + 1, _, _, f, b, ⟨p, p'⟩ => by
    change (Fin.cons (b 0 ((f 0).toFun p)) (BasedComplex.prodLabel n (fun i ↦ b i.succ)
      ((CellInj.prod n fun i ↦ f i.succ).toFun p')) : Fin (n + 1) → E) = Fin.cons _ _
    rw [prodLabel_cellInj n (fun i ↦ f i.succ) (fun i ↦ b i.succ) p']
    rfl

section Transport

variable {E E' : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace E'] {C C' D D' : Cubical.BasedComplex}
  {r s : ℝ≥0∞}

theorem prop_map_le {A B : Type*} {u : Matrix B A ℚ} {a : A → E} {b : B → E} (F : E → E')
    (hF : ∀ x y, edist (F x) (F y) ≤ edist x y) : HSFormal.prop u (F ∘ a) (F ∘ b) ≤ HSFormal.prop u a b :=
  prop_le_iff.mpr fun _ _ h ↦ (hF _ _).trans (edist_le_prop h)

theorem HtpyEquiv.PropLE.map {e : BasedComplex.HtpyEquiv C D} {a : C.X → E} {b : D.X → E}
    (he : e.PropLE a b r s) (F : E → E') (hF : ∀ x y, edist (F x) (F y) ≤ edist x y) :
    e.PropLE (F ∘ a) (F ∘ b) r s :=
  ⟨(prop_map_le F hF).trans he.hom, (prop_map_le F hF).trans he.inv,
    (prop_map_le F hF).trans he.homInv, (prop_map_le F hF).trans he.invHom⟩

theorem CellIso.prop_mat {e : CellIso C D} {a : C.X → E} {b : D.X → E}
    (h : ∀ σ, b (e.toEquiv σ) = a σ) {r : ℝ≥0∞} : HSFormal.prop e.mat a b ≤ r :=
  prop_le_iff.mpr fun ρ σ hρσ ↦ by
    have : ρ = e.toEquiv σ := by
      by_contra h'; exact hρσ (by simp [CellIso.mat, h'])
    rw [this, h, edist_self]
    exact zero_le

theorem HtpyEquiv.PropLE.transport {N : ℕ} {hC : C.DimLE N} {f : BasedComplex.HtpyEquiv (C.dual N hC) D}
    {a : C.X → E} {b : D.X → E} (hf : f.PropLE a b r s) (eC : CellIso C C') (eD : CellIso D D')
    (hC' : C'.DimLE N) {a' : C'.X → E} {b' : D'.X → E} (ha : ∀ σ, a' (eC.toEquiv σ) = a σ)
    (hb : ∀ σ, b' (eD.toEquiv σ) = b σ) : (f.transport eC eD hC').PropLE a' b' r s := by
  have h₁ : HSFormal.prop (eC.symm.dual hC' hC).mat a' a ≤ 0 :=
    CellIso.prop_mat fun σ ↦ by rw [← ha, CellIso.dual_apply, CellIso.apply_symm_apply]
  have h₂ : HSFormal.prop (eC.symm.dual hC' hC).symm.mat a a' ≤ 0 :=
    CellIso.prop_mat fun σ ↦ ha σ
  have h₃ : HSFormal.prop eD.mat b b' ≤ 0 := CellIso.prop_mat hb
  have h₄ : HSFormal.prop eD.symm.mat b' b ≤ 0 :=
    CellIso.prop_mat fun σ ↦ by rw [← hb, CellIso.apply_symm_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change HSFormal.prop (eD.mat * (f.hom.f * (eC.symm.dual hC' hC).mat)) a' b' ≤ r
    exact prop_mul_le_of_le (prop_mul_le_of_le h₁ hf.hom (by rw [zero_add])) h₃
      (by rw [add_zero])
  · change HSFormal.prop (((eC.symm.dual hC' hC).symm.mat * f.inv.f) * eD.symm.mat) b' a' ≤ r
    exact prop_mul_le_of_le h₄ (prop_mul_le_of_le hf.inv h₂ (by rw [add_zero]))
      (by rw [zero_add])
  · rw [BasedComplex.HtpyEquiv.transport, BasedComplex.HtpyEquiv.trans_homInv_h, BasedComplex.HtpyEquiv.trans_homInv_h]
    simp only [CellIso.htpyEquiv, BasedComplex.HtpyEquiv.ofIso, BasedComplex.Htpy.ofEq_h, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add]
    exact prop_mul_le_of_le (prop_mul_le_of_le h₁ hf.homInv (by rw [zero_add])) h₂
      (by rw [add_zero])
  · rw [BasedComplex.HtpyEquiv.transport, BasedComplex.HtpyEquiv.trans_invHom_h, BasedComplex.HtpyEquiv.trans_invHom_h]
    simp only [CellIso.htpyEquiv, BasedComplex.HtpyEquiv.ofIso, BasedComplex.Htpy.ofEq_h, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add]
    exact prop_mul_le_of_le (prop_mul_le_of_le h₄ hf.invHom (by rw [zero_add])) h₃
      (by rw [add_zero])

end Transport

section CubeFaces

variable {ℓ : ℕ}

theorem cube.deg_lt_of_bdry : (n : ℕ) → {σ : (BasedComplex.cube ℓ n).X} → BasedComplex.cube.Bdry ℓ σ →
    (BasedComplex.cube ℓ n).deg σ + 1 ≤ n
  | 0, _, ⟨i, _⟩ => i.elim0
  | n + 1, ⟨σ₀, σ'⟩, h => by
    change (BasedComplex.interval ℓ).deg σ₀ + (BasedComplex.cube ℓ n).deg σ' + 1 ≤ n + 1
    rcases (BasedComplex.cube.bdry_succ_iff ℓ _).mp h with h₀ | h'
    · have h₁ : (BasedComplex.interval ℓ).deg σ₀ = 0 := by rcases h₀ with rfl | rfl <;> rfl
      have h₂ : (BasedComplex.cube ℓ n).deg σ' ≤ n := BasedComplex.cube.dimLE n ℓ σ'
      omega
    · have h₁ : (BasedComplex.cube ℓ n).deg σ' + 1 ≤ n := BasedComplex.cube.deg_lt_of_bdry n h'
      have h₂ : (BasedComplex.interval ℓ).deg σ₀ ≤ 1 := dimLE_oneDim σ₀
      omega

variable (m : ℕ)

theorem cube.not_bdry_iff (n : ℕ) (y : (BasedComplex.cube (m + 1) n).X) :
    ¬BasedComplex.cube.Bdry (m + 1) y ↔ ∃ x, (cubeRelInj m n).toFun x = y := by
  rw [cubeRelInj, CellInj.prod_range_iff, BasedComplex.cube.Bdry, not_exists]
  refine forall_congr' fun i ↦ ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, ?_⟩
  rintro ⟨x, hx⟩
  rw [← hx]
  exact x.2

end CubeFaces

section CubeTop

variable (m : ℕ)

theorem cubeTop_dimLE (j : ℕ) : ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).DimLE (j + 3 + 1) :=
  (BasedComplex.cube.dimLE j (m + 1)).tensor BasedComplex.CPcell.dimLE

theorem cubeCP.isSub_bdry (j : ℕ) :
    ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).IsSub fun x ↦ BasedComplex.cube.Bdry (m + 1) x.1 :=
  isSub_fst (BasedComplex.cube.isSub_bdry (m + 1))

theorem cubeTop_deg (j : ℕ) {σ τ : ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).X}
    (h : cubeTop m j σ τ ≠ 0) :
    ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).deg σ + ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).deg τ =
      j + 3 + 1 := by
  obtain ⟨x, c⟩ := σ
  obtain ⟨y, c'⟩ := τ
  rw [cubeTop, BasedComplex.koszul, mul_diagonal, kronecker_apply] at h
  have h₁ := cubeSym_deg m j (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h₂ := BasedComplex.CPcell.φ.deg0 c c' (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h₃ := BasedComplex.CPcell.dimLE c'
  change ((BasedComplex.CPcell.deg c : ℕ) : ℤ) = ((4 - BasedComplex.CPcell.deg c' : ℕ) : ℤ) + 0 at h₂
  change (BasedComplex.cube (m + 1) j).deg x + BasedComplex.CPcell.deg c + ((BasedComplex.cube (m + 1) j).deg y + BasedComplex.CPcell.deg c') =
    j + 3 + 1
  omega

theorem cubeTop_symm (j : ℕ) (σ τ : ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).X) :
    ((-1 : ℚ) ^ (j + 3 + 1 + 1)) ^ ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).deg σ * cubeTop m j τ σ =
      cubeTop m j σ τ := by
  classical
  have h : m + 1 < m + 2 := Nat.lt_succ_self _
  have hP := (BasedComplex.torusCP.isSub_WB (m + 2) j (fun _ ↦ 0) (fun _ ↦ m + 1) fun _ ↦ h).isLocallyClosed
  rw [← BasedComplex.torusCP.cutTop_boxIso m (m + 2) h (fun _ ↦ 0) hP,
    ← BasedComplex.torusCP.cutTop_boxIso m (m + 2) h (fun _ ↦ 0) hP,
    ← (BasedComplex.torusCP.boxIso (m + 2) m h (fun _ ↦ 0) hP).deg_eq σ]
  simp only [cutTop, submatrix_apply]
  exact (isSymm_iff _).mp (BasedComplex.torusCP.duality (m + 2) j).symm _ _

theorem cubeTop_relInj (j : ℕ) (x : ((BasedComplex.cubeRel m j).tensor BasedComplex.CPcell).X)
    (y : ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).X) :
    cubeTop m j ((cubeRelInj m j).toFun x.1, x.2) y = (cubeCP.symAbsDuality m j).hom.f x y := by
  obtain ⟨x, c⟩ := x
  obtain ⟨y, c'⟩ := y
  simp only [cubeTop, cubeCP.symAbsDuality, BasedComplex.HtpyEquiv.dualTensor_hom_f, BasedComplex.koszul, mul_diagonal,
    kronecker_apply]
  rw [cubeSym_relInj]
  rfl

def cubeCP.relIso (j : ℕ) : CellIso ((BasedComplex.cubeRel m j).tensor BasedComplex.CPcell)
    (((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).restrict (fun x ↦ ¬BasedComplex.cube.Bdry (m + 1) x.1)
      (cubeCP.isSub_bdry m j).isLocallyClosed_compl) :=
  ((cubeRelInj m j).tensor (CellInj.id BasedComplex.CPcell)).toIso _ _ fun σ ↦ by
    constructor
    · intro hσ
      obtain ⟨p, hp⟩ := (BasedComplex.cube.not_bdry_iff m j σ.1).mp hσ
      exact ⟨(p, σ.2), Prod.ext hp rfl⟩
    · rintro ⟨p, rfl⟩
      exact (BasedComplex.cube.not_bdry_iff m j _).mpr ⟨p.1, rfl⟩

@[simp] theorem cubeCP.relIso_apply (j : ℕ) (x : ((BasedComplex.cubeRel m j).tensor BasedComplex.CPcell).X) :
    ((cubeCP.relIso m j).toEquiv x).1 = ((cubeRelInj m j).toFun x.1, x.2) := rfl

def cubeCP.absEquiv (j : ℕ) :
    BasedComplex.HtpyEquiv (((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).dual (j + 3 + 1) (cubeTop_dimLE m j))
      (((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).restrict (fun x ↦ ¬BasedComplex.cube.Bdry (m + 1) x.1)
        (cubeCP.isSub_bdry m j).isLocallyClosed_compl) :=
  (cubeCP.symAbsDualityLoc m j).transport (CellIso.refl _) (cubeCP.relIso m j) (cubeTop_dimLE m j)

theorem cubeCP.absEquiv_hom_f (j : ℕ) (σ : {x : ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).X //
    ¬BasedComplex.cube.Bdry (m + 1) x.1}) (y : ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).X) :
    (cubeCP.absEquiv m j).hom.f σ y = cubeTop m j σ.1 y := by
  obtain ⟨x, rfl⟩ := (cubeCP.relIso m j).toEquiv.surjective σ
  rw [cubeCP.absEquiv]
  rw [show y = (CellIso.refl _).toEquiv y from rfl, BasedComplex.HtpyEquiv.transport_hom_f_apply,
    cubeCP.symAbsDualityLoc_hom_f, cubeCP.relIso_apply, cubeTop_relInj]
  rfl

theorem cubeTop_defect_supp (j : ℕ) {x y : ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).X}
    (h : defect ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell) (j + 3 + 1)
      ((BasedComplex.cube.dimLE j (m + 1)).tensor BasedComplex.CPcell.dimLE) (cubeTop m j) x y ≠ 0) :
    BasedComplex.cube.Bdry (m + 1) x.1 ∧ BasedComplex.cube.Bdry (m + 1) y.1 := by
  have rows : ∀ x, ¬BasedComplex.cube.Bdry (m + 1) x.1 → ∀ y, defect ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell)
      (j + 3 + 1) ((BasedComplex.cube.dimLE j (m + 1)).tensor BasedComplex.CPcell.dimLE) (cubeTop m j) x y = 0 :=
    fun x hx y ↦ defect_eq_zero_of_rows _ (cubeCP.isSub_bdry m j) (cubeCP.absEquiv m j).hom
      (cubeCP.absEquiv_hom_f m j) hx y
  refine ⟨by_contra fun hx ↦ h (rows x hx y), by_contra fun hy ↦ h ?_⟩
  rw [← defect_symm (cubeTop_dimLE m j) (fun σ τ h ↦ cubeTop_deg m j h) (cubeTop_symm m j),
    rows y hy x, mul_zero]

end CubeTop

section RelCap

variable (m : ℕ)

def cubePair_relEquiv (j : ℕ) :
    BasedComplex.HtpyEquiv ((((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).restrict (fun x ↦ ¬BasedComplex.cube.Bdry (m + 1) x.1)
        (cubeCP.isSub_bdry m j).isLocallyClosed_compl).dual (j + 3 + 1)
        ((cubeTop_dimLE m j).restrict _ _))
      ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell) :=
  (cubeCP.absEquiv m j).transpose (cubeTop_dimLE m j) ((cubeTop_dimLE m j).restrict _ _)

theorem cubePair_relEquiv_hom_f (j : ℕ) :
    (cubePair_relEquiv m j).hom.f = (cubeTop m j).submatrix id Subtype.val := by
  ext σ τ
  rw [cubePair_relEquiv, BasedComplex.HtpyEquiv.transpose_hom, transpose_f_apply, cubeCP.absEquiv_hom_f,
    submatrix_apply]
  exact cubeTop_symm m j σ τ.1

theorem cubePair_relEquiv_hom (j : ℕ) :
    (cubePair_relEquiv m j).hom = relHomB (cubeTop_dimLE m j) (fun _ _ h ↦ cubeTop_deg m j h)
      (cubeCP.isSub_bdry m j) (fun _ _ h ↦ cubeTop_defect_supp m j h) :=
  BasedComplex.Hom.ext (by rw [cubePair_relEquiv_hom_f, relHomB_f])

variable (L : ℝ) [Fact (0 < L)] (M : ℕ) [NeZero M] (h : m + 1 < M)

theorem cubeCP.absEquiv_propLE (j : ℕ) (a : Fin j → Fin M) :
    (cubeCP.absEquiv m j).PropLE
      (fun q ↦ BasedComplex.prodLabel j (fun i ↦ BasedComplex.interval.arcLabel L M m h (a i)) q.1)
      (fun q ↦ BasedComplex.prodLabel j (fun i ↦ BasedComplex.interval.arcLabel L M m h (a i)) q.1.1)
      (ENNReal.ofReal (BasedComplex.mesh L M / 2)) (ENNReal.ofReal (BasedComplex.mesh L M)) :=
  (cubeCP.symAbsDualityLoc_propLE L M m h j a).transport _ _ _ (fun _ ↦ rfl)
    fun x ↦ prodLabel_cellInj j _ _ x.1

theorem cubePair_relEquiv_propLE (j : ℕ) (a : Fin j → Fin M) :
    (cubePair_relEquiv m j).PropLE
      (fun q ↦ BasedComplex.prodLabel j (fun i ↦ BasedComplex.interval.arcLabel L M m h (a i)) q.1.1)
      (fun q ↦ BasedComplex.prodLabel j (fun i ↦ BasedComplex.interval.arcLabel L M m h (a i)) q.1)
      (ENNReal.ofReal (BasedComplex.mesh L M / 2)) (ENNReal.ofReal (BasedComplex.mesh L M)) :=
  (cubeCP.absEquiv_propLE m L M h j a).transpose

end RelCap

section BdHom

variable (m : ℕ)

abbrev cubeCP.bdry (j : ℕ) : Cubical.BasedComplex :=
  ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell).restrict (fun x ↦ BasedComplex.cube.Bdry (m + 1) x.1)
    (cubeCP.isSub_bdry m j).isLocallyClosed

theorem cubeCP.dimLE_bdry (j : ℕ) : (cubeCP.bdry m j).DimLE (j + 3) := fun σ ↦ by
  have h₁ : (BasedComplex.cube (m + 1) j).deg σ.1.1 + 1 ≤ j := BasedComplex.cube.deg_lt_of_bdry j σ.2
  have h₂ : BasedComplex.CPcell.deg σ.1.2 ≤ 4 := BasedComplex.CPcell.dimLE σ.1.2
  change (BasedComplex.cube (m + 1) j).deg σ.1.1 + BasedComplex.CPcell.deg σ.1.2 ≤ j + 3
  omega

def cubeCP.bdHom (j : ℕ) :
    BasedComplex.Hom ((cubeCP.bdry m j).dual (j + 3) (cubeCP.dimLE_bdry m j)) (cubeCP.bdry m j) :=
  bdHomB (cubeTop_dimLE m j) (fun _ _ h ↦ cubeTop_deg m j h) (cubeCP.isSub_bdry m j)
    (fun _ _ h ↦ cubeTop_defect_supp m j h) (cubeCP.dimLE_bdry m j)

theorem cubeCP.bdHom_f (j : ℕ) (σ τ : (cubeCP.bdry m j).X) :
    (cubeCP.bdHom m j).f σ τ = defect ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell) (j + 3 + 1)
      ((BasedComplex.cube.dimLE j (m + 1)).tensor BasedComplex.CPcell.dimLE) (cubeTop m j) σ.1 τ.1 := rfl

theorem cubeCP.isSymm_bdHom (j : ℕ) : BasedComplex.IsSymm (cubeCP.dimLE_bdry m j) (cubeCP.bdHom m j) :=
  isSymm_bdHomB (cubeTop_dimLE m j) (fun _ _ h ↦ cubeTop_deg m j h) (cubeTop_symm m j)
    (cubeCP.isSub_bdry m j) (fun _ _ h ↦ cubeTop_defect_supp m j h) (cubeCP.dimLE_bdry m j)

theorem defect_cubeTop_apply (j : ℕ) (x y : (BasedComplex.cube (m + 1) j).X) (c c' : BasedComplex.CPcell.X) :
    defect ((BasedComplex.cube (m + 1) j).tensor BasedComplex.CPcell) (j + 3 + 1)
      ((BasedComplex.cube.dimLE j (m + 1)).tensor BasedComplex.CPcell.dimLE) (cubeTop m j) (x, c) (y, c') =
    defect (BasedComplex.cube (m + 1) j) j (BasedComplex.cube.dimLE j (m + 1)) (cubeSym m j) x y * BasedComplex.CPcell.φ.f c c' *
      (-1) ^ ((BasedComplex.cube (m + 1) j).deg y * (BasedComplex.CPcell.deg c' + 4)) := by
  rw [cubeTop, defect_kronecker (BasedComplex.cube.dimLE j (m + 1)) BasedComplex.CPcell.dimLE _ _
      (fun σ τ h ↦ cubeSym_deg m j h),
    defect_hom BasedComplex.CPcell.φ, kronecker_zero, add_zero, BasedComplex.koszul, mul_diagonal, kronecker_apply]

theorem cubeSym_defect_supp (j : ℕ) {x y : (BasedComplex.cube (m + 1) j).X}
    (h : defect (BasedComplex.cube (m + 1) j) j (BasedComplex.cube.dimLE j (m + 1)) (cubeSym m j) x y ≠ 0) :
    BasedComplex.cube.Bdry (m + 1) x ∧ BasedComplex.cube.Bdry (m + 1) y :=
  cubeTop_defect_supp m j (x := (x, 1)) (y := (y, 1)) (by
    rw [defect_cubeTop_apply, BasedComplex.CPcell.φ_f]
    simp [h])

theorem interval.defect_symMat_eq {x y : (BasedComplex.interval (m + 1)).X}
    (h : defect (BasedComplex.interval (m + 1)) 1 dimLE_oneDim (BasedComplex.interval.symMat m) x y ≠ 0) : x = y := by
  have hd := defect_deg (N := 0) dimLE_oneDim (fun _ _ h ↦ BasedComplex.interval.symMat_deg m h) h
  rcases x with v | e
  · rcases y with w | f
    · by_contra hvw
      have hvw' : v ≠ w := fun h' ↦ hvw (by rw [h'])
      apply h
      rw [defect, Matrix.sub_apply, mul_apply, mul_apply, sub_eq_zero]
      simp [Fintype.sum_sum_type, BasedComplex.interval.symMat, BasedComplex.sgn, mul_diagonal]
      rw [← sub_eq_zero, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      split_ifs <;> subst_vars <;> simp_all
    · simp at hd
  · simp at hd

end BdHom

section Cut

variable (m k : ℕ)

theorem cubeTop_defect_local {x y : ((BasedComplex.cube (m + 1) (k + 2)).tensor BasedComplex.CPcell).X}
    (h : defect ((BasedComplex.cube (m + 1) (k + 2)).tensor BasedComplex.CPcell) (k + 2 + 3 + 1)
      ((BasedComplex.cube.dimLE (k + 2) (m + 1)).tensor BasedComplex.CPcell.dimLE) (cubeTop m (k + 2)) x y ≠ 0) :
    (¬BasedComplex.cube.Top (m + 1) y.1 → BasedComplex.cube.Rest (m + 1) x.1) ∧
      (¬BasedComplex.cube.Rest (m + 1) y.1 → BasedComplex.cube.Top (m + 1) x.1) := by
  obtain ⟨hx, hy⟩ := cubeTop_defect_supp m (k + 2) h
  obtain ⟨⟨x₀, x'⟩, c⟩ := x
  obtain ⟨⟨y₀, y'⟩, c'⟩ := y
  rw [defect_cubeTop_apply] at h
  have hs := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  rw [defect_congr (C := BasedComplex.cube (m + 1) (k + 2)) _ (show k + 2 = 1 + (k + 1) by omega)
    (dimLE_oneDim.tensor (BasedComplex.cube.dimLE (k + 1) (m + 1)))] at hs
  change defect ((BasedComplex.interval (m + 1)).tensor (BasedComplex.cube (m + 1) (k + 1))) (1 + (k + 1)) _
    ((BasedComplex.interval.symMat m ⊗ₖ cubeSym m (k + 1)) * BasedComplex.koszul _ _ (k + 1)) (x₀, x') (y₀, y') ≠ 0 at hs
  rw [defect_kronecker dimLE_oneDim (BasedComplex.cube.dimLE (k + 1) (m + 1)) _ _
      (fun σ τ h ↦ BasedComplex.interval.symMat_deg m h), BasedComplex.koszul, mul_diagonal, Matrix.add_apply, kronecker_apply,
    kronecker_apply] at hs
  have hs' := left_ne_zero_of_mul hs
  by_cases h₁ : defect (BasedComplex.interval (m + 1)) 1 dimLE_oneDim (BasedComplex.interval.symMat m) x₀ y₀ = 0
  · rw [h₁, zero_mul, zero_add] at hs'
    obtain ⟨hx', hy'⟩ := cubeSym_defect_supp m (k + 1) (right_ne_zero_of_mul hs')
    exact ⟨fun _ ↦ Or.inr hx', fun hr ↦ (hr (Or.inr hy')).elim⟩
  · obtain rfl := BasedComplex.interval.defect_symMat_eq m h₁
    replace hx := (BasedComplex.cube.bdry_succ_iff _ _).1 hx
    replace hy := (BasedComplex.cube.bdry_succ_iff _ _).1 hy
    simp only [BasedComplex.cube.Top, BasedComplex.cube.Rest, BasedComplex.interval.IsVEnd, BasedComplex.cube.bdry_succ_iff] at hx hy ⊢
    tauto

theorem cubeFace.isSub_rest :
    (cubeCP.bdry m (k + 2)).IsSub fun x ↦ BasedComplex.cube.Rest (m + 1) x.1.1 :=
  BasedComplex.IsSub.restrict_pred (cubeCP.isSub_bdry m (k + 2)).isLocallyClosed
    (isSub_fst (D := BasedComplex.CPcell) (BasedComplex.cube.isSub_rest (m + 1)))

theorem cubeFace.isSub_top :
    (cubeCP.bdry m (k + 2)).IsSub fun x ↦ BasedComplex.cube.Top (m + 1) x.1.1 :=
  BasedComplex.IsSub.restrict_pred (cubeCP.isSub_bdry m (k + 2)).isLocallyClosed
    (isSub_fst (D := BasedComplex.CPcell) (BasedComplex.cube.isSub_top (m + 1)))

theorem cubeFace.cover (σ : (cubeCP.bdry m (k + 2)).X) :
    BasedComplex.cube.Rest (m + 1) σ.1.1 ∨ BasedComplex.cube.Top (m + 1) σ.1.1 :=
  ((BasedComplex.cube.bdry_iff_top_or_rest (m + 1) σ.1.1).mp σ.2).symm

theorem cubeCP.bdHom_loc (σ τ : (cubeCP.bdry m (k + 2)).X)
    (h : (cubeCP.bdHom m (k + 2)).f σ τ ≠ 0) (hτ : ¬BasedComplex.cube.Top (m + 1) τ.1.1) :
    BasedComplex.cube.Rest (m + 1) σ.1.1 :=
  (cubeTop_defect_local m k h).1 hτ

theorem cubeCP.bdHom_loc' (σ τ : (cubeCP.bdry m (k + 2)).X)
    (h : (cubeCP.bdHom m (k + 2)).f σ τ ≠ 0) (hτ : ¬BasedComplex.cube.Rest (m + 1) τ.1.1) :
    BasedComplex.cube.Top (m + 1) σ.1.1 :=
  (cubeTop_defect_local m k h).2 hτ

theorem cubeFace.hSig (σ : (cubeCP.bdry m (k + 2)).X) (hA : BasedComplex.cube.Rest (m + 1) σ.1.1)
    (hB : BasedComplex.cube.Top (m + 1) σ.1.1) : (cubeCP.bdry m (k + 2)).deg σ ≤ k + 4 := by
  obtain ⟨⟨⟨x₀, x'⟩, c⟩, hσ⟩ := σ
  have hx' := ((BasedComplex.cube.top_and_rest_iff (m + 1) (by omega) _).mp ⟨hB, hA⟩).2
  change x₀ = _ at hB
  subst hB
  have h₁ : (BasedComplex.cube (m + 1) (k + 1)).deg x' + 1 ≤ k + 1 := BasedComplex.cube.deg_lt_of_bdry (k + 1) hx'
  have h₂ : BasedComplex.CPcell.deg c ≤ 4 := BasedComplex.CPcell.dimLE c
  change (0 + (BasedComplex.cube (m + 1) (k + 1)).deg x') + BasedComplex.CPcell.deg c ≤ k + 4
  omega

end Cut

def CellInj.codRestrict {C D : Cubical.BasedComplex} (f : CellInj C D) (P : D.X → Prop) [DecidablePred P]
    (hP : D.IsLocallyClosed P) (h : ∀ x, P (f.toFun x)) : CellInj C (D.restrict P hP) where
  toFun x := ⟨f.toFun x, h x⟩
  inj _ _ hxy := f.inj (congrArg Subtype.val hxy)
  deg_eq := f.deg_eq
  d_eq := f.d_eq

section FaceIso

variable (m k : ℕ)

def cubeFace.topInj : CellInj ((BasedComplex.cube (m + 1) (k + 1)).tensor BasedComplex.CPcell) (cubeCP.bdry m (k + 2)) :=
  ((CellInj.ofEmb (BasedComplex.cube.topEmb (m + 1) (n := k + 1))).tensor (CellInj.id BasedComplex.CPcell)).codRestrict _ _
    fun _ ↦ ⟨0, Or.inr rfl⟩

theorem cubeFace.topInj_apply (p : ((BasedComplex.cube (m + 1) (k + 1)).tensor BasedComplex.CPcell).X) :
    ((cubeFace.topInj m k).toFun p).1 = ((Sum.inl (Fin.last (m + 1)), p.1), p.2) := rfl

def cubeFace.topIso : CellIso ((BasedComplex.cube (m + 1) (k + 1)).tensor BasedComplex.CPcell)
    ((cubeCP.bdry m (k + 2)).restrict (fun x ↦ BasedComplex.cube.Top (m + 1) x.1.1)
      (cubeFace.isSub_top m k).isLocallyClosed) :=
  (cubeFace.topInj m k).toIso _ _ fun σ ↦ by
    obtain ⟨⟨⟨x₀, x'⟩, c⟩, hσ⟩ := σ
    constructor
    · intro h
      change x₀ = _ at h
      subst h
      exact ⟨(x', c), rfl⟩
    · rintro ⟨p, hp⟩
      rw [← hp]
      rfl

def cubeFace.relIso : CellIso ((BasedComplex.cubeRel m (k + 1)).tensor BasedComplex.CPcell)
    ((cubeCP.bdry m (k + 2)).restrict (fun x ↦ ¬BasedComplex.cube.Rest (m + 1) x.1.1)
      (cubeFace.isSub_rest m k).isLocallyClosed_compl) :=
  ((cubeFace.topInj m k).comp ((cubeRelInj m (k + 1)).tensor (CellInj.id BasedComplex.CPcell))).toIso _ _
    fun σ ↦ by
    obtain ⟨⟨⟨x₀, x'⟩, c⟩, hσ⟩ := σ
    constructor
    · intro h
      have hT := (cubeFace.cover m k ⟨((x₀, x'), c), hσ⟩).resolve_left h
      change x₀ = _ at hT
      subst hT
      have hb : ¬BasedComplex.cube.Bdry (m + 1) x' := fun hb ↦ h (.inr hb)
      obtain ⟨p, rfl⟩ := (BasedComplex.cube.not_bdry_iff m (k + 1) x').mp hb
      exact ⟨(p, c), rfl⟩
    · rintro ⟨⟨p, c'⟩, hp⟩
      rw [← hp]
      rintro (h | h)
      · have := congrArg Fin.val (Sum.inl_injective h)
        simp at this
      · exact (BasedComplex.cube.not_bdry_iff m (k + 1) _).mpr ⟨p, rfl⟩ h

def cubeFace.sigIsoInv : CellIso (cubeCP.bdry m (k + 1))
    ((cubeCP.bdry m (k + 2)).restrict
      (fun x ↦ BasedComplex.cube.Rest (m + 1) x.1.1 ∧ BasedComplex.cube.Top (m + 1) x.1.1)
      ((cubeFace.isSub_rest m k).and (cubeFace.isSub_top m k)).isLocallyClosed) :=
  ((cubeFace.topInj m k).comp (CellInj.subtype _ _)).toIso _ _ fun σ ↦ by
    obtain ⟨⟨⟨x₀, x'⟩, c⟩, hσ⟩ := σ
    constructor
    · rintro ⟨hR, hT⟩
      have hx' := ((BasedComplex.cube.top_and_rest_iff (m + 1) (by omega) _).mp ⟨hT, hR⟩).2
      change x₀ = _ at hT
      subst hT
      exact ⟨⟨(x', c), hx'⟩, rfl⟩
    · rintro ⟨⟨⟨p, c'⟩, hp'⟩, hp⟩
      rw [← hp]
      exact ⟨.inr hp', rfl⟩

end FaceIso

section Ladder

variable (m k : ℕ)

def cubeFace_ladderEquiv :
    BasedComplex.HtpyEquiv (((cubeCP.bdry m (k + 2)).restrict (fun x ↦ BasedComplex.cube.Top (m + 1) x.1.1)
        (cubeFace.isSub_top m k).isLocallyClosed).dual (k + 2 + 3)
        ((cubeCP.dimLE_bdry m (k + 2)).restrict _ _))
      ((cubeCP.bdry m (k + 2)).restrict (fun x ↦ ¬BasedComplex.cube.Rest (m + 1) x.1.1)
        (cubeFace.isSub_rest m k).isLocallyClosed_compl) :=
  (cubeCP.symAbsDualityLoc m (k + 1)).transport (cubeFace.topIso m k) (cubeFace.relIso m k)
    ((cubeCP.dimLE_bdry m (k + 2)).restrict _ _)

theorem cubeFace_ladderEquiv_hom :
    (cubeFace_ladderEquiv m k).hom = BasedComplex.ladderRight (cubeCP.dimLE_bdry m (k + 2))
      (cubeCP.bdHom m (k + 2)) (cubeFace.isSub_rest m k) (cubeFace.isSub_top m k)
      (cubeCP.bdHom_loc m k) := by
  refine BasedComplex.Hom.ext (Matrix.ext fun ρ σ ↦ ?_)
  obtain ⟨x, rfl⟩ := (cubeFace.relIso m k).toEquiv.surjective ρ
  obtain ⟨y, rfl⟩ := (cubeFace.topIso m k).toEquiv.surjective σ
  rw [cubeFace_ladderEquiv, BasedComplex.HtpyEquiv.transport_hom_f_apply, cubeCP.symAbsDualityLoc_hom_f,
    BasedComplex.ladderRight, BasedComplex.Hom.restrictDual_f, submatrix_apply, cubeCP.bdHom_f, ← cubeTop_relInj]
  exact (defect_cubeTop_top m (k + 1) _ _ _ _).symm

variable (L : ℝ) [Fact (0 < L)] (M : ℕ) [NeZero M] (h : m + 1 < M)

theorem cubeFace_ladderEquiv_propLE (a : Fin (k + 2) → Fin M) :
    (cubeFace_ladderEquiv m k).PropLE
      (fun q ↦ BasedComplex.prodLabel (k + 2) (fun i ↦ BasedComplex.interval.arcLabel L M m h (a i)) q.1.1.1)
      (fun q ↦ BasedComplex.prodLabel (k + 2) (fun i ↦ BasedComplex.interval.arcLabel L M m h (a i)) q.1.1.1)
      (ENNReal.ofReal (BasedComplex.mesh L M / 2)) (ENNReal.ofReal (BasedComplex.mesh L M)) := by
  let F : (Fin (k + 1) → AddCircle L) → Fin (k + 2) → AddCircle L := fun u ↦
    Fin.cons (α := fun _ ↦ AddCircle L) (BasedComplex.interval.arcLabel L M m h (a 0) (.inl (Fin.last (m + 1))))
      u
  have hF : ∀ u v, edist (F u) (F v) ≤ edist u v := fun u v ↦
    (edist_cons_le _ _ u v).trans (by rw [edist_self, max_eq_right (zero_le)])
  refine ((cubeCP.symAbsDualityLoc_propLE L M m h (k + 1) fun i ↦ a i.succ).map F hF).transport
    _ _ _ (fun _ ↦ rfl) fun x ↦ ?_
  change F (BasedComplex.prodLabel (k + 1) (fun i ↦ BasedComplex.interval.arcLabel L M m h (a i.succ))
    ((cubeRelInj m (k + 1)).toFun x.1)) = F _
  exact congrArg F (prodLabel_cellInj (k + 1) _ _ x.1)

end Ladder

section Interface

variable (m k : ℕ)

def cubeFace_sigIso : CellIso ((cubeCP.bdry m (k + 2)).restrict
      (fun x ↦ BasedComplex.cube.Rest (m + 1) x.1.1 ∧ BasedComplex.cube.Top (m + 1) x.1.1)
      ((cubeFace.isSub_rest m k).and (cubeFace.isSub_top m k)).isLocallyClosed)
    (cubeCP.bdry m (k + 1)) :=
  (cubeFace.sigIsoInv m k).symm

theorem cubeFace_sigIso_label (σ) :
    ((cubeFace_sigIso m k).toEquiv σ).1.1 = σ.1.1.1.2 := by
  obtain ⟨x, rfl⟩ := (cubeFace.sigIsoInv m k).toEquiv.surjective σ
  rw [cubeFace_sigIso, CellIso.symm_apply_apply]
  rfl

theorem cubeFace.cutTop_topIso :
    (cutTop (N := k + 4) (cubeCP.dimLE_bdry m (k + 2)) (cubeCP.bdHom m (k + 2))
      (fun x ↦ BasedComplex.cube.Top (m + 1) x.1.1)).submatrix (cubeFace.topIso m k).toEquiv
      (cubeFace.topIso m k).toEquiv = cubeTop m (k + 1) := by
  ext p q
  exact defect_cubeTop_top m (k + 1) p.1 q.1 p.2 q.2

theorem cubeFace_sigIso_bdHom (σ τ) :
    (cubeCP.bdHom m (k + 1)).f ((cubeFace_sigIso m k).toEquiv σ)
      ((cubeFace_sigIso m k).toEquiv τ) =
    cutBd (N := k + 4) (cubeCP.dimLE_bdry m (k + 2)) (cubeCP.bdHom m (k + 2))
      (fun x ↦ BasedComplex.cube.Top (m + 1) x.1.1)
      (fun x ↦ BasedComplex.cube.Rest (m + 1) x.1.1 ∧ BasedComplex.cube.Top (m + 1) x.1.1)
      (cubeFace.isSub_top m k).isLocallyClosed (fun _ h ↦ h.2) σ τ := by
  obtain ⟨x, rfl⟩ := (cubeFace.sigIsoInv m k).toEquiv.surjective σ
  obtain ⟨y, rfl⟩ := (cubeFace.sigIsoInv m k).toEquiv.surjective τ
  rw [cubeFace_sigIso, CellIso.symm_apply_apply, CellIso.symm_apply_apply, cubeCP.bdHom_f,
    cutBd, submatrix_apply, cutDefect_eq_defect]
  have := congr_fun (congr_fun (defect_submatrix (cubeFace.topIso m k) (cubeTop_dimLE m (k + 1))
    ((cubeCP.dimLE_bdry m (k + 2)).restrict _ (cubeFace.isSub_top m k).isLocallyClosed)
    (cutTop (N := k + 4) (cubeCP.dimLE_bdry m (k + 2)) (cubeCP.bdHom m (k + 2))
      (fun x ↦ BasedComplex.cube.Top (m + 1) x.1.1))) x.1) y.1
  rw [cubeFace.cutTop_topIso, submatrix_apply] at this
  exact this

end Interface

end BasedComplex

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CubeGeom
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical.BasedComplex.CubeGeom

open Filter Metric Topology HSFormal.RoundSphere
open scoped ENNReal

variable (r : ℝ) (M : ℕ)

def sSteps : ℕ := ⌈r / BasedComplex.mesh 16 M⌉₊

def mBox : ℕ := min (2 * sSteps r M) (M - 1) - 1

variable {r M}

theorem one_le_sSteps (hr : 0 < r) (hM : M ≠ 0) : 1 ≤ sSteps r M := by
  have : 0 < BasedComplex.mesh 16 M := by
    haveI : NeZero M := ⟨hM⟩
    exact mesh_pos 16 M
  exact Nat.one_le_iff_ne_zero.mpr fun h ↦ by
    rw [sSteps, Nat.ceil_eq_zero] at h
    exact absurd h (not_le.mpr (div_pos hr this))

theorem mBox_succ (hr : 0 < r) (hM : 2 ≤ M) :
    mBox r M + 1 = min (2 * sSteps r M) (M - 1) := by
  have := one_le_sSteps hr (by omega : M ≠ 0)
  unfold mBox
  omega

theorem mBox_lt (hr : 0 < r) (hM : 2 ≤ M) : mBox r M + 1 < M := by
  rw [mBox_succ hr hM]; omega

variable (r M)

def ivVal : (BasedComplex.interval (mBox r M + 1)).X → ℝ
  | .inl v => ((v : ℝ) - sSteps r M) * BasedComplex.mesh 16 M
  | .inr e => ((e : ℝ) + 1 / 2 - sSteps r M) * BasedComplex.mesh 16 M

def cubeCoords (n j : ℕ) (x : (BasedComplex.cube (mBox r M + 1) j).X) : Fin n → ℝ := fun t ↦
  if h : n - j ≤ t.val then ivVal r M (BasedComplex.coord j x ⟨t.val - (n - j), by have := t.isLt; omega⟩)
  else ivVal r M (.inl (Fin.last _))

def facePt (n j : ℕ) (x : (BasedComplex.cube (mBox r M + 1) j).X) : Fin n → AddCircle (16 : ℝ) :=
  fun t ↦ (cubeCoords r M n j x t : AddCircle (16 : ℝ))

def cubeLabel (n j : ℕ) (x : (BasedComplex.cube (mBox r M + 1) j).X) : HSFormal.RoundSphere n :=
  HSFormal.germCollapse n (facePt r M n j x)

def clampV {n : ℕ} (w : Fin n → ℝ) : Fin n → ℝ := fun t ↦ max (-r) (min r (w t))

def aBox [NeZero M] : Fin M := -(Fin.ofNat M (sSteps r M))

variable {r M}

theorem prodLabel_eq_coord {E : Type*} : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} →
    (a : ∀ i, (C i).X → E) → (σ : (BasedComplex.prodComplex n C).X) → (k : Fin n) →
    BasedComplex.prodLabel n a σ k = a k (BasedComplex.coord n σ k)
  | 0, _, _, _, k => k.elim0
  | n + 1, _, a, σ, k => by
    induction k using Fin.cases with
    | zero => rfl
    | succ k => exact prodLabel_eq_coord n (fun i ↦ a i.succ) σ.2 k

theorem fin_val_add_modEq {N : ℕ} (x y : Fin N) :
    (((x + y : Fin N) : ℕ) : ℤ) ≡ (x : ℤ) + (y : ℤ) [ZMOD N] := by
  rw [Fin.val_add]; push_cast; exact Int.mod_modEq _ _

theorem val_modEq_aBox [NeZero M] (u : Fin M) :
    ((u : ℕ) : ℤ) ≡ (((u - aBox r M : Fin M) : ℕ) : ℤ) - sSteps r M [ZMOD M] := by
  have h1 := fin_val_add_modEq (u - aBox r M) (aBox r M)
  rw [sub_add_cancel] at h1
  have h0 : aBox r M + Fin.ofNat M (sSteps r M) = 0 := neg_add_cancel _
  have h2 := fin_val_add_modEq (aBox r M) (Fin.ofNat M (sSteps r M))
  rw [h0, Fin.val_ofNat] at h2
  have h3 : (((sSteps r M % M : ℕ) : ℤ)) + M * ((sSteps r M / M : ℕ) : ℤ) = sSteps r M := by
    exact_mod_cast Nat.mod_add_div (sSteps r M) M
  rw [Int.modEq_iff_dvd] at h1 h2 ⊢
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 - k2 - ((sSteps r M / M : ℕ) : ℤ), ?_⟩
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at hk2
  linear_combination hk1 - hk2 + h3

theorem coe_add_mul_period (z : ℝ) (k : ℤ) :
    (((z + k * 16 : ℝ)) : AddCircle (16 : ℝ)) = (z : AddCircle (16 : ℝ)) := by
  have : (((k * 16 : ℝ)) : AddCircle (16 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (16 : ℝ)).mpr ⟨k, by simp [zsmul_eq_mul]⟩
  rw [AddCircle.coe_add, this, add_zero]

theorem coe_center_eq [NeZero M] (u : Fin M) (c : ℝ) :
    ((BasedComplex.mesh 16 M * ((u : ℝ) + c) : ℝ) : AddCircle (16 : ℝ)) =
      (((((u - aBox r M : Fin M) : ℕ) : ℝ) - sSteps r M + c) * BasedComplex.mesh 16 M : ℝ) := by
  obtain ⟨k, hk⟩ := (val_modEq_aBox (r := r) u).dvd
  have hk' : ((((u - aBox r M : Fin M) : ℕ) : ℝ) - sSteps r M - (u : ℝ)) = M * k := by
    exact_mod_cast hk
  have hmM := mesh_mul 16 M
  have : (((((u - aBox r M : Fin M) : ℕ) : ℝ) - sSteps r M + c) * BasedComplex.mesh 16 M) =
      BasedComplex.mesh 16 M * ((u : ℝ) + c) + k * 16 := by
    linear_combination (BasedComplex.mesh 16 M) * hk' + (k : ℝ) * hmM
  rw [this, coe_add_mul_period]

theorem norm_coe_of_abs_le {t : ℝ} (h : |t| ≤ 8) : ‖(t : AddCircle (16 : ℝ))‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff 16 (by norm_num)).mpr (by norm_num; linarith)

theorem le_norm_coe {a t : ℝ} (ha : 0 ≤ a) (h1 : a ≤ t) (h2 : t ≤ 16 - a) :
    a ≤ ‖(t : AddCircle (16 : ℝ))‖ := by
  rcases le_total t 8 with h | h
  · rw [norm_coe_of_abs_le (by rw [abs_le]; constructor <;> linarith), abs_of_nonneg (by linarith)]
    exact h1
  · have : ((t : ℝ) : AddCircle (16 : ℝ)) = ((t - 16 : ℝ) : AddCircle (16 : ℝ)) := by
      rw [← AddCircle.coe_add_period (16 : ℝ) (t - 16), sub_add_cancel]
    rw [this, norm_coe_of_abs_le (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonpos (by linarith)]
    linarith

theorem liftHalf_coe {t : ℝ} (h1 : -8 ≤ t) (h2 : t < 8) :
    BasedComplex.liftHalf 16 (t : AddCircle (16 : ℝ)) = t := by
  unfold BasedComplex.liftHalf
  rw [AddCircle.equivIco_coe_eq (show t ∈ Set.Ico (-((16 : ℝ) / 2)) (-(16 / 2) + 16) by
    constructor <;> linarith)]

theorem eventually_good (hr : 0 < r) (hr1 : r ≤ 1) :
    ∀ᶠ i in atTop, mBox r (HSFormal.germMesh i) + 1 = 2 * sSteps r (HSFormal.germMesh i) ∧
      r ≤ sSteps r (HSFormal.germMesh i) * BasedComplex.mesh 16 (HSFormal.germMesh i) ∧
      sSteps r (HSFormal.germMesh i) * BasedComplex.mesh 16 (HSFormal.germMesh i) < r + BasedComplex.mesh 16 (HSFormal.germMesh i) ∧
      0 < BasedComplex.mesh 16 (HSFormal.germMesh i) ∧ BasedComplex.mesh 16 (HSFormal.germMesh i) ≤ 1 / 2 := by
  filter_upwards [eventually_ge_atTop 30] with i hi
  have hM' : 32 ≤ HSFormal.germMesh i := by rw [HSFormal.germMesh]; omega
  have hM : (32 : ℝ) ≤ HSFormal.germMesh i := by exact_mod_cast hM'
  have hη : BasedComplex.mesh 16 (HSFormal.germMesh i) = 16 / HSFormal.germMesh i := rfl
  have hηpos : 0 < BasedComplex.mesh 16 (HSFormal.germMesh i) := mesh_pos 16 _
  have hηle : BasedComplex.mesh 16 (HSFormal.germMesh i) ≤ 1 / 2 := by
    rw [hη, div_le_iff₀ (by linarith)]; linarith
  have hrη : 0 ≤ r / BasedComplex.mesh 16 (HSFormal.germMesh i) := (div_pos hr hηpos).le
  have hs1 : r / BasedComplex.mesh 16 (HSFormal.germMesh i) ≤ sSteps r (HSFormal.germMesh i) := Nat.le_ceil _
  have hs2 : (sSteps r (HSFormal.germMesh i) : ℝ) < r / BasedComplex.mesh 16 (HSFormal.germMesh i) + 1 := Nat.ceil_lt_add_one hrη
  have hsη1 : r ≤ sSteps r (HSFormal.germMesh i) * BasedComplex.mesh 16 (HSFormal.germMesh i) := by
    rwa [div_le_iff₀ hηpos] at hs1
  have hsη2 : (sSteps r (HSFormal.germMesh i) : ℝ) * BasedComplex.mesh 16 (HSFormal.germMesh i) < r + BasedComplex.mesh 16 (HSFormal.germMesh i) := by
    have := mul_lt_mul_of_pos_right hs2 hηpos
    rwa [add_mul, div_mul_cancel₀ _ hηpos.ne', one_mul] at this
  have hrM : r / BasedComplex.mesh 16 (HSFormal.germMesh i) = r * HSFormal.germMesh i / 16 := by
    rw [hη]; field_simp
  have h2s : 2 * sSteps r (HSFormal.germMesh i) + 1 < HSFormal.germMesh i := by
    have : (2 * sSteps r (HSFormal.germMesh i) + 1 : ℝ) < HSFormal.germMesh i := by
      rw [hrM] at hs2
      have : r * HSFormal.germMesh i ≤ HSFormal.germMesh i := by nlinarith
      linarith
    exact_mod_cast this
  refine ⟨?_, hsη1, hsη2, hηpos, hηle⟩
  rw [mBox_succ hr (by omega)]
  omega

theorem cubeCoords_of_lt {n j : ℕ} (x : (BasedComplex.cube (mBox r M + 1) j).X) (t : Fin n)
    (h : (t : ℕ) < n - j) : cubeCoords r M n j x t = ivVal r M (.inl (Fin.last _)) := by
  unfold cubeCoords; rw [dif_neg (by omega)]

theorem cubeCoords_of_eq {n j : ℕ} (x : (BasedComplex.cube (mBox r M + 1) j).X) (t : Fin n) (u : Fin j)
    (h : (t : ℕ) = u + (n - j)) : cubeCoords r M n j x t = ivVal r M (BasedComplex.coord j x u) := by
  unfold cubeCoords; rw [dif_pos (by omega)]
  congr 2
  exact Fin.ext (by simp only; omega)

theorem ivVal_last (hm : mBox r M + 1 = 2 * sSteps r M) :
    ivVal r M (.inl (Fin.last _)) = sSteps r M * BasedComplex.mesh 16 M := by
  have : ((mBox r M + 1 : ℕ) : ℝ) = 2 * sSteps r M := by exact_mod_cast hm
  show (((Fin.last (mBox r M + 1) : ℕ) : ℝ) - _) * _ = _
  rw [Fin.val_last, this]; ring

theorem ivVal_zero : ivVal r M (.inl 0) = -(sSteps r M * BasedComplex.mesh 16 M) := by
  show ((((0 : Fin _) : ℕ) : ℝ) - _) * _ = _
  simp

theorem abs_ivVal_le (hm : mBox r M + 1 ≤ 2 * sSteps r M) (hη : 0 < BasedComplex.mesh 16 M)
    (y : (BasedComplex.interval (mBox r M + 1)).X) : |ivVal r M y| ≤ sSteps r M * BasedComplex.mesh 16 M := by
  rcases y with v | e
  · have hv : (v : ℕ) ≤ 2 * sSteps r M := by have := v.isLt; omega
    have hv' : ((v : ℕ) : ℝ) ≤ 2 * sSteps r M := by exact_mod_cast hv
    show |(((v : ℕ) : ℝ) - sSteps r M) * BasedComplex.mesh 16 M| ≤ _
    rw [abs_mul, abs_of_pos hη]
    refine mul_le_mul_of_nonneg_right ?_ hη.le
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ _)]
  · have he : (e : ℕ) + 1 ≤ 2 * sSteps r M := by have := e.isLt; omega
    have he' : ((e : ℕ) : ℝ) + 1 ≤ 2 * sSteps r M := by exact_mod_cast he
    show |(((e : ℕ) : ℝ) + 1 / 2 - sSteps r M) * BasedComplex.mesh 16 M| ≤ _
    rw [abs_mul, abs_of_pos hη]
    refine mul_le_mul_of_nonneg_right ?_ hη.le
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg (e : ℕ) : (0 : ℝ) ≤ _)]

theorem abs_cubeCoords_le (hm : mBox r M + 1 ≤ 2 * sSteps r M) (hη : 0 < BasedComplex.mesh 16 M) {n j : ℕ}
    (x : (BasedComplex.cube (mBox r M + 1) j).X) (t : Fin n) :
    |cubeCoords r M n j x t| ≤ sSteps r M * BasedComplex.mesh 16 M := by
  unfold cubeCoords; split_ifs <;> exact abs_ivVal_le hm hη _

theorem clampV_apply {n : ℕ} (w : Fin n → ℝ) (t : Fin n) :
    clampV r w t = max (-r) (min r (w t)) := rfl

theorem clamp_eq_of_le {a : ℝ} (hr : 0 ≤ r) (h : r ≤ a) : max (-r) (min r a) = r := by
  rw [min_eq_left h, max_eq_right (by linarith)]

theorem clamp_eq_of_le_neg {a : ℝ} (hr : 0 ≤ r) (h : a ≤ -r) : max (-r) (min r a) = -r := by
  rw [min_eq_right (by linarith), max_eq_left h]

theorem abs_clamp_le (hr : 0 ≤ r) (a : ℝ) : |max (-r) (min r a)| ≤ r := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem norm_clampV_le (hr : 0 ≤ r) {n : ℕ} (w : Fin n → ℝ) : ‖clampV r w‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).mpr fun t ↦ by
    rw [Real.norm_eq_abs, clampV_apply]; exact abs_clamp_le hr _

theorem abs_sub_clamp_le {a η : ℝ} (hr : 0 ≤ r) (hη : 0 ≤ η) (h : |a| ≤ r + η) :
    |a - max (-r) (min r a)| ≤ η := by
  rw [abs_le] at h ⊢
  rcases le_total a r with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-r) a with h2 | h2
    · rw [max_eq_right h2]; constructor <;> linarith
    · rw [max_eq_left h2]; constructor <;> linarith
  · rw [min_eq_left h1, max_eq_right (by linarith)]; constructor <;> linarith

theorem clampV_mem_face_of (hr : 0 < r) (hm : mBox r M + 1 = 2 * sSteps r M)
    (hs : r ≤ sSteps r M * BasedComplex.mesh 16 M) {n j : ℕ} (x : (BasedComplex.cube (mBox r M + 1) j).X) :
    clampV r (cubeCoords r M n j x) ∈ cubeFaceV r (n - j) :=
  ⟨norm_clampV_le hr.le _, fun t ht ↦ by
    rw [clampV_apply, cubeCoords_of_lt x t ht, ivVal_last hm]; exact clamp_eq_of_le hr.le hs⟩

theorem clamp_ivVal_end (hr : 0 < r) (hm : mBox r M + 1 = 2 * sSteps r M)
    (hs : r ≤ sSteps r M * BasedComplex.mesh 16 M) {y : (BasedComplex.interval (mBox r M + 1)).X}
    (hy : BasedComplex.interval.IsVEnd _ y) : |max (-r) (min r (ivVal r M y))| = r := by
  rcases hy with rfl | rfl
  · rw [ivVal_zero, clamp_eq_of_le_neg hr.le (by linarith), abs_neg, abs_of_pos hr]
  · rw [ivVal_last hm, clamp_eq_of_le hr.le hs, abs_of_pos hr]

theorem cubeCoords_topEmb {n j : ℕ} (hj : j + 1 ≤ n) (x : (BasedComplex.cube (mBox r M + 1) j).X) :
    cubeCoords r M n (j + 1) ((BasedComplex.cube.topEmb (mBox r M + 1)).toFun x) = cubeCoords r M n j x := by
  funext t
  have ht := t.isLt
  by_cases h1 : n - j ≤ (t : ℕ)
  · have hu : (t : ℕ) - (n - j) < j := by omega
    rw [cubeCoords_of_eq _ t (⟨t - (n - j), hu⟩ : Fin j).succ (by simp only [Fin.val_succ]; omega),
      cubeCoords_of_eq x t ⟨t - (n - j), hu⟩ (by simp only; omega)]
    rfl
  · rw [cubeCoords_of_lt x t (by omega)]
    by_cases h2 : (t : ℕ) < n - (j + 1)
    · rw [cubeCoords_of_lt _ t h2]
    · rw [cubeCoords_of_eq _ t 0 (by simp only [Fin.val_zero]; omega)]; rfl

theorem le_norm_of_offBox [NeZero M] (hm : mBox r M + 1 = 2 * sSteps r M)
    (hs : r ≤ sSteps r M * BasedComplex.mesh 16 M) (hs8 : sSteps r M * BasedComplex.mesh 16 M ≤ 8) (hη : 0 < BasedComplex.mesh 16 M)
    {n : ℕ} (σ : (BasedComplex.torus M n).X)
    (hσ : BasedComplex.torus.OffBox M n (fun _ ↦ aBox r M) (fun _ ↦ mBox r M + 1) σ) (v : Fin n → ℝ)
    (hv : chartV v = HSFormal.germCollapse n (BasedComplex.torus.center 16 M n σ)) : r ≤ ‖v‖ := by
  have hMη := mesh_mul 16 M
  obtain ⟨t, ht⟩ := hσ
  have hsη0 : 0 ≤ (sSteps r M : ℝ) * BasedComplex.mesh 16 M := by positivity
  have key : sSteps r M * BasedComplex.mesh 16 M ≤ ‖BasedComplex.torus.center 16 M n σ t‖ := by
    rw [BasedComplex.torus.center, prodLabel_eq_coord]
    generalize BasedComplex.coord n σ t = y at ht ⊢
    rcases y with u | e
    · change ((u - aBox r M : Fin M) : ℕ) = 0 ∨ mBox r M + 1 ≤ ((u - aBox r M : Fin M) : ℕ) at ht
      have hc := coe_center_eq (r := r) u 0
      rw [add_zero, add_zero] at hc
      show _ ≤ ‖((BasedComplex.mesh 16 M * (u : ℝ) : ℝ) : AddCircle (16 : ℝ))‖
      rw [hc]
      have hk := (u - aBox r M).isLt
      rcases ht with h | h
      · have habs : |-((sSteps r M : ℝ) * BasedComplex.mesh 16 M)| = sSteps r M * BasedComplex.mesh 16 M := by
          rw [abs_neg, abs_of_nonneg hsη0]
        rw [h, Nat.cast_zero, zero_sub, neg_mul, norm_coe_of_abs_le (by rw [habs]; exact hs8), habs]
      · have h1 : (2 * sSteps r M : ℝ) ≤ ((u - aBox r M : Fin M) : ℕ) := by exact_mod_cast hm ▸ h
        have h2 : (((u - aBox r M : Fin M) : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast hk
        apply le_norm_coe hsη0
        · nlinarith
        · nlinarith
    · change mBox r M + 1 ≤ ((e - aBox r M : Fin M) : ℕ) at ht
      have hc := coe_center_eq (r := r) e (1 / 2)
      show _ ≤ ‖((BasedComplex.mesh 16 M * ((e : ℝ) + 1 / 2) : ℝ) : AddCircle (16 : ℝ))‖
      rw [hc]
      have hk := (e - aBox r M).isLt
      have h1 : (2 * sSteps r M : ℝ) ≤ ((e - aBox r M : Fin M) : ℕ) := by exact_mod_cast hm ▸ ht
      have h2 : (((e - aBox r M : Fin M) : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast hk
      apply le_norm_coe hsη0
      · nlinarith
      · nlinarith
  calc r ≤ sSteps r M * BasedComplex.mesh 16 M := hs
    _ ≤ ‖BasedComplex.torus.center 16 M n σ t‖ := key
    _ ≤ ‖BasedComplex.torus.center 16 M n σ‖ := norm_le_pi_norm _ t
    _ ≤ ‖v‖ := by simpa using norm_le_of_germCollapse_eq (w := WithLp.toLp 2 v) hv.symm

theorem cubeLabel_eq_chartV_of (hm : mBox r M + 1 ≤ 2 * sSteps r M) (hη : 0 < BasedComplex.mesh 16 M)
    (hs : sSteps r M * BasedComplex.mesh 16 M ≤ 2) {n j : ℕ} (x : (BasedComplex.cube (mBox r M + 1) j).X) :
    cubeLabel r M n j x = chartV (cubeCoords r M n j x) := by
  have hc : ∀ t, |cubeCoords r M n j x t| ≤ 2 := fun t ↦ (abs_cubeCoords_le hm hη x t).trans hs
  have hl : BasedComplex.liftVec 16 (facePt r M n j x) = WithLp.toLp 2 (cubeCoords r M n j x) := by
    unfold BasedComplex.liftVec facePt
    congr 1
    funext t
    have := abs_le.mp (hc t)
    exact liftHalf_coe (by linarith) (by linarith)
  unfold cubeLabel
  rw [germCollapse_of_norm_le, hl]
  · rfl
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun t ↦ ?_
    unfold facePt
    rw [norm_coe_of_abs_le (by linarith [hc t])]
    linarith [hc t]

theorem cubeLabel_topEmb {n j : ℕ} (hj : j + 1 ≤ n) (x : (BasedComplex.cube (mBox r M + 1) j).X) :
    cubeLabel r M n (j + 1) ((BasedComplex.cube.topEmb (mBox r M + 1)).toFun x) = cubeLabel r M n j x := by
  unfold cubeLabel facePt
  rw [cubeCoords_topEmb hj]

theorem prodLabel_arcLabel_eq (hr : 0 < r) (hM : 2 ≤ M) [NeZero M] {n j : ℕ} (hj : j ≤ n)
    (x : (BasedComplex.cube (mBox r M + 1) j).X) (t : Fin j) :
    BasedComplex.prodLabel j (fun _ ↦ BasedComplex.interval.arcLabel 16 M (mBox r M) (mBox_lt hr hM) (aBox r M)) x t =
      facePt r M n j x ⟨t + (n - j), by omega⟩ := by
  rw [prodLabel_eq_coord]
  unfold facePt
  rw [cubeCoords_of_eq x _ t rfl]
  generalize BasedComplex.coord j x t = y
  rcases y with v | e
  · have hc := coe_center_eq (r := r) (aBox r M + Fin.castLE (mBox_lt hr hM) v) 0
    rw [add_sub_cancel_left, add_zero, add_zero, Fin.val_castLE] at hc
    exact hc
  · have hc := coe_center_eq (r := r) (aBox r M + Fin.castLE (mBox_lt hr hM).le e) (1 / 2)
    rw [add_sub_cancel_left, Fin.val_castLE] at hc
    refine hc.trans ?_
    show _ = (((((e : ℕ) : ℝ) + 1 / 2 - sSteps r M) * BasedComplex.mesh 16 M : ℝ) : AddCircle (16 : ℝ))
    congr 2; ring

theorem cubeLabel_eq_chartV (hr : 0 < r) (hr1 : r ≤ 1) (n j : ℕ) :
    ∀ᶠ i in atTop, ∀ x : (BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).X,
      cubeLabel r (HSFormal.germMesh i) n j x = chartV (cubeCoords r (HSFormal.germMesh i) n j x) := by
  filter_upwards [eventually_good hr hr1] with i ⟨hm, _, hs2, hη, hη2⟩ x
  exact cubeLabel_eq_chartV_of hm.le hη (by linarith) x

theorem germCollapse_center_offBox (hr : 0 < r) (hr1 : r ≤ 1) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ σ : (BasedComplex.torus (HSFormal.germMesh i) n).X,
      BasedComplex.torus.OffBox (HSFormal.germMesh i) n (fun _ ↦ aBox r (HSFormal.germMesh i)) (fun _ ↦ mBox r (HSFormal.germMesh i) + 1)
        σ → ∀ v, chartV v = HSFormal.germCollapse n (BasedComplex.torus.center 16 (HSFormal.germMesh i) n σ) → r ≤ ‖v‖ := by
  filter_upwards [eventually_good hr hr1] with i ⟨hm, hs1, hs2, hη, hη2⟩ σ hσ v hv
  exact le_norm_of_offBox hm hs1 (by linarith) hη σ hσ v hv

theorem tendsto_cubeLabel (hr : 0 < r) (hr1 : r ≤ 1) (n j : ℕ)
    (P : ∀ i, (BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).X → Prop) (T : Set (Fin n → ℝ))
    (hT : ∀ᶠ i in atTop, ∀ x, P i x → clampV r (cubeCoords r (HSFormal.germMesh i) n j x) ∈ T) :
    Tendsto (fun i ↦ ⨆ (x) (_ : P i x), infEDist (cubeLabel r (HSFormal.germMesh i) n j x) (chartV '' T))
      atTop (𝓝 0) := by
  have hK : IsCompact (closedBall (0 : Fin n → ℝ) 2) := isCompact_closedBall 0 2
  have hU := EMetric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous continuous_chartV.continuousOn)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := hU ε hε
  have hηδ := (tendsto_ofReal_mesh 16 tendsto_germMesh).eventually_lt_const hδ
  filter_upwards [hT, eventually_good hr hr1, hηδ] with i hTi ⟨hm, hs1, hs2, hη, hη2⟩ hηi
  refine iSup₂_le fun x hx ↦ ?_
  rw [cubeLabel_eq_chartV_of hm.le hη (by linarith) x]
  have hc := abs_cubeCoords_le (n := n) hm.le hη x
  refine (infEDist_le_edist_of_mem (Set.mem_image_of_mem chartV (hTi x hx))).trans
    (hU ?_ ?_ ?_).le
  · rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs]; linarith [hc t]
  · rw [mem_closedBall_zero_iff]; linarith [norm_clampV_le hr.le (cubeCoords r (HSFormal.germMesh i) n j x)]
  · refine lt_of_le_of_lt ?_ hηi
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ((dist_pi_le_iff hη.le).mpr fun t ↦ ?_)
    rw [Real.dist_eq, clampV_apply]
    exact abs_sub_clamp_le hr.le hη.le ((hc t).trans hs2.le)

theorem clampV_mem_face (hr : 0 < r) (hr1 : r ≤ 1) {n j : ℕ} (hj : j ≤ n) :
    ∀ᶠ i in atTop, ∀ x : (BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).X,
      clampV r (cubeCoords r (HSFormal.germMesh i) n j x) ∈ cubeFaceV r (n - j) := by
  filter_upwards [eventually_good hr hr1] with i ⟨hm, hs1, _⟩ x
  exact clampV_mem_face_of hr hm hs1 x

theorem clampV_mem_bdry (hr : 0 < r) (hr1 : r ≤ 1) {n j : ℕ} (hj : j ≤ n) :
    ∀ᶠ i in atTop, ∀ x : (BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).X, BasedComplex.cube.Bdry _ x →
      clampV r (cubeCoords r (HSFormal.germMesh i) n j x) ∈ cubeBdryV r (n - j) := by
  filter_upwards [eventually_good hr hr1] with i ⟨hm, hs1, _⟩ x hx
  refine ⟨clampV_mem_face_of hr hm hs1 x, ?_⟩
  obtain ⟨u, hu⟩ := hx
  have := u.isLt
  refine ⟨⟨u + (n - j), by omega⟩, by simp, ?_⟩
  rw [clampV_apply, cubeCoords_of_eq x _ u rfl]
  exact clamp_ivVal_end hr hm hs1 hu

theorem clampV_mem_rest (hr : 0 < r) (hr1 : r ≤ 1) {n k : ℕ} (hk : k + 1 ≤ n) :
    ∀ᶠ i in atTop, ∀ x : (BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) (k + 1)).X, BasedComplex.cube.Rest _ x →
      clampV r (cubeCoords r (HSFormal.germMesh i) n (k + 1) x) ∈ cubeRestV r (n - (k + 1)) := by
  filter_upwards [eventually_good hr hr1] with i ⟨hm, hs1, _⟩
  intro (x : (BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) (k + 1)).X) hx
  refine ⟨clampV_mem_face_of hr hm hs1 x, ?_⟩
  rcases hx with h | ⟨u, hu⟩
  · left
    refine ⟨⟨n - (k + 1), by omega⟩, rfl, ?_⟩
    rw [clampV_apply, cubeCoords_of_eq x _ 0 (by simp)]
    rw [show BasedComplex.coord (k + 1) x 0 = x.1 from rfl, h, ivVal_zero,
      clamp_eq_of_le_neg hr.le (by linarith)]
  · right
    have := u.isLt
    refine ⟨⟨u.succ + (n - (k + 1)), by simp only [Fin.val_succ]; omega⟩,
      by simp only [Fin.val_succ]; omega, ?_⟩
    rw [clampV_apply, cubeCoords_of_eq x _ u.succ rfl,
      show BasedComplex.coord (k + 1) x u.succ = BasedComplex.coord k x.2 u from rfl]
    exact clamp_ivVal_end hr hm hs1 hu

theorem clampV_mem_top (hr : 0 < r) (hr1 : r ≤ 1) {n k : ℕ} (hk : k + 1 ≤ n) :
    ∀ᶠ i in atTop, ∀ x : (BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) (k + 1)).X, BasedComplex.cube.Top _ x →
      clampV r (cubeCoords r (HSFormal.germMesh i) n (k + 1) x) ∈ cubeFaceV r (n - k) := by
  filter_upwards [eventually_good hr hr1] with i ⟨hm, hs1, _⟩
  intro (x : (BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) (k + 1)).X) hx
  refine ⟨norm_clampV_le hr.le _, fun t ht ↦ ?_⟩
  rw [clampV_apply]
  by_cases h : (t : ℕ) < n - (k + 1)
  · rw [cubeCoords_of_lt x t h, ivVal_last hm, clamp_eq_of_le hr.le hs1]
  · rw [cubeCoords_of_eq x t 0 (by simp only [Fin.val_zero]; omega),
      show BasedComplex.coord (k + 1) x 0 = x.1 from rfl, show x.1 = _ from hx, ivVal_last hm,
      clamp_eq_of_le hr.le hs1]

theorem clampV_mem_end (hr : 0 < r) (hr1 : r ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᶠ i in atTop,
      clampV r (cubeCoords r (HSFormal.germMesh i) n 1 (.inl (Fin.last _), ())) ∈ cubeEndV r r ∧
      clampV r (cubeCoords r (HSFormal.germMesh i) n 1 (.inl 0, ())) ∈ cubeEndV r (-r) := by
  filter_upwards [eventually_good hr hr1] with i ⟨hm, hs1, _⟩
  refine ⟨⟨clampV_mem_face_of hr hm hs1 _, ⟨n - 1, by omega⟩, rfl, ?_⟩,
    ⟨clampV_mem_face_of hr hm hs1 _, ⟨n - 1, by omega⟩, rfl, ?_⟩⟩
  · rw [clampV_apply, cubeCoords_of_eq _ _ 0 (by simp only [Fin.val_zero]; omega)]
    show max (-r) (min r (ivVal r (HSFormal.germMesh i) (.inl (Fin.last _)))) = r
    rw [ivVal_last hm]
    exact clamp_eq_of_le hr.le hs1
  · rw [clampV_apply, cubeCoords_of_eq _ _ 0 (by simp only [Fin.val_zero]; omega)]
    show max (-r) (min r (ivVal r (HSFormal.germMesh i) (.inl 0))) = -r
    rw [ivVal_zero]
    exact clamp_eq_of_le_neg hr.le (by linarith)

end HSFormal.Cubical.BasedComplex.CubeGeom
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CutClass
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Filter Matrix CategoryTheory CategoryTheory.Limits HSFormal.LTheory HSFormal.Compression
  Metric HSFormal.AsymptoticCategory HSFormal.AsymptoticObject
open scoped ENNReal Topology Pointwise

namespace BasedComplex

open ControlledSeq

namespace SeqCut

variable {X : Type} [PseudoEMetricSpace X] (K : SeqCut X)
  {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H X] [IsIsometricSMul H X]

abbrev iAmb : (Cubical.asymptoticQuotInv π X).mapC (K.WA.toComplex π) ⟶
    (Cubical.asymptoticQuotInv π X).mapC (K.W.toComplex π) :=
  (Cubical.asymptoticQuotInv π X).mapH ((K.W.inclSeq K.hA).toComplex π)

abbrev tAmb (r : ℤ) : HSFormal.AsymptoticCategory.functor.obj (K.W.obj π r) ⟶
    HSFormal.AsymptoticCategory.functor.obj (K.WA.obj π r) :=
  HSFormal.AsymptoticCategory.functor.map ((K.W.splitSeq π K.hA).t r)

theorem r3_ht (r : ℤ) : (K.iAmb π).f r ≫ K.tAmb π r = 𝟙 _ := by
  change HSFormal.AsymptoticCategory.functor.map _ ≫ HSFormal.AsymptoticCategory.functor.map _ = _
  rw [← CategoryTheory.Functor.map_comp, (K.W.splitSeq π K.hA).it, CategoryTheory.Functor.map_id]
  rfl

theorem r3_hc {S : Set X} (hS : ∀ h : H, h • S = S) (hc : K.WnA.LabelsNear S) (r : ℤ) :
    AsymptoticCategory.InIdeal S (𝟙 _ - K.tAmb π r ≫ (K.iAmb π).f r) := by
  have e : 𝟙 _ - K.tAmb π r ≫ (K.iAmb π).f r = HSFormal.AsymptoticCategory.functor.map
      (((K.W.projSeq K.hA).toComplex π).f r ≫ (K.W.splitSeq π K.hA).s r) := by
    have := (K.W.splitSeq π K.hA).total r
    change _ = HSFormal.AsymptoticCategory.functor.map _
    rw [← sub_eq_of_eq_add' this.symm, CategoryTheory.Functor.map_sub,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp]
    rfl
  rw [e, ControlledSeq.Hom.toComplex_f]
  change AsymptoticCategory.InIdeal S (HSFormal.AsymptoticCategory.functor.map (ControlledSeq.hom (A := K.W) (B := K.WnA) π _ _ r r ≫
    ControlledSeq.hom (A := K.WnA) (B := K.W) π (fun i ↦ (BasedComplex.projHom (K.hA i)).fᵀ)
      (K.W.projSeq_transpose_tendsto K.hA) r r))
  erw [hom_comp (A := K.W) (B := K.WnA) (B' := K.W) _ _ _ _ fun i κ σ h hσ ↦ by
    exact ((BasedComplex.projHom (K.hA i)).deg0 κ σ h).trans ((add_zero _).trans hσ)]
  refine inIdeal_hom π _ _ r r hS (tendsto_zero_of_le hc fun i ↦ iSup_le fun κ ↦ iSup_le fun σ ↦
    iSup_le fun h ↦ ?_)
  change ((BasedComplex.projHom (K.hA i)).fᵀ * (BasedComplex.projHom (K.hA i)).f) κ σ ≠ 0 at h
  rw [projHom_transpose_mul_apply] at h
  by_cases hκ : K.SA i κ
  · rw [dif_neg (not_not.mpr hκ)] at h
    exact absurd rfl h
  · rw [dif_pos hκ] at h
    have hκσ : κ = σ := by
      by_contra hne
      exact h (by simp [BasedComplex.projHom, hne])
    subst hκσ
    rw [max_self]
    exact le_iSup_of_le (⟨κ, hκ⟩ : (K.WnA.C i).X) le_rfl

abbrev Xamb (hψ : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hW K.ψ))
    (hR : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hWB K.ladderR)) :
    LTheory.SymPair (LTheory.asymptoticInvCat π X).inv K.N :=
  (K.toSymPair π hψ hR).map (Cubical.asymptoticQuotInv π X)

abbrev Wamb (hψ : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hW K.ψ)) :
    LTheory.SymPoincare (LTheory.asymptoticInvCat π X).inv ((K.N : ℤ) + 1) :=
  (symPoincareOf π K.hW K.ψ K.hψ hψ).map (Cubical.asymptoticQuotInv π X)

abbrev iX (hψ : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hW K.ψ))
    (hR : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hWB K.ladderR)) :
    (K.Xamb π hψ hR).D ⟶ (K.Wamb π hψ).C := K.iAmb π

abbrev psiM (i : ℕ) : Matrix (K.W.C i).X (K.W.C i).X ℚ := (K.ψ.f i).f

theorem hom_sub {A B : BasedComplex.ControlledSeq X} (u v : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu hv)
    (r r' : ℤ) : ControlledSeq.hom π (fun i ↦ u i - v i) (hu.sub hv) r r' = ControlledSeq.hom π u hu r r' - ControlledSeq.hom π v hv r r' := by
  rw [sub_eq_add_neg, ← neg_one_smul ℚ (ControlledSeq.hom π v hv r r'), smul_hom, ← hom_add]
  exact hom_congr (funext fun i ↦ by simp [sub_eq_add_neg]) _ _ _ _

theorem capDefect_apply (i : ℕ) (κ σ : (K.W.C i).X) :
    ((BasedComplex.inclHom (K.hA i)).f * (cutTop (K.hW i) (K.ψ.f i) (K.SA i) *
        ((1 : Matrix {σ // K.SA i σ} {σ // K.SA i σ} ℚ) * (BasedComplex.inclHom (K.hA i)).fᵀ)) -
        K.psiM i) κ σ =
      if K.SA i κ ∧ K.SA i σ then 0 else -K.psiM i κ σ := by
  rw [Matrix.one_mul, Matrix.sub_apply, inclHom_mul_apply]
  by_cases hκ : K.SA i κ
  · rw [dif_pos hκ, mul_inclHom_transpose_apply]
    by_cases hσ : K.SA i σ
    · rw [dif_pos hσ, if_pos ⟨hκ, hσ⟩]; simp [cutTop]
    · rw [dif_neg hσ, if_neg fun h ↦ hσ h.2]; ring
  · rw [dif_neg hκ, if_neg fun h ↦ hκ h.1]; ring

theorem r3_hcap (hψ : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hW K.ψ))
    (hR : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hWB K.ladderR)) {S : Set X}
    (hS : ∀ h : H, h • S = S) (hc : K.WnA.LabelsNear S) (r : ℤ) :
    AsymptoticCategory.InIdeal S ((Compression.dualHom (LTheory.asymptoticInvCat π X).inv ((K.N : ℤ) + 1) (K.iX π hψ hR)).f r ≫
      (K.Xamb π hψ hR).top r ≫ (K.iX π hψ hR).f r - (K.Wamb π hψ).φ.f r) := by
  have e₁ : (Compression.dualHom (LTheory.asymptoticInvCat π X).inv ((K.N : ℤ) + 1) (K.iX π hψ hR)).f r =
      HSFormal.AsymptoticCategory.functor.map (ControlledSeq.hom (A := K.W) (B := K.WA) π
        (fun i ↦ (BasedComplex.inclHom (K.hA i)).fᵀ) (K.W.inclSeq_transpose_tendsto K.hA)
        ((K.N : ℤ) + 1 - r) ((K.N : ℤ) + 1 - r)) := by
    change HSFormal.AsymptoticCategory.functor.map (HSFormal.AsymptoticObject.transpose
      (((K.W.inclSeq K.hA).toComplex π).f ((K.N : ℤ) + 1 - r))) = _
    rw [ControlledSeq.Hom.toComplex_f, transpose_hom]
    rfl
  have e₂ : (K.Wamb π hψ).φ.f r = HSFormal.AsymptoticCategory.functor.map (ControlledSeq.hom (A := K.W) (B := K.W) π
      (fun i ↦ K.psiM i) K.ψ.tendsto ((K.N : ℤ) + 1 - r) r) := by
    change HSFormal.AsymptoticCategory.functor.map ((ControlledSeq.dualityMap π K.hW K.ψ).f r) = _
    rw [dualityMap_f]
    rfl
  have e₃ : (K.Xamb π hψ hR).top r = HSFormal.AsymptoticCategory.functor.map
      (ControlledSeq.hom (A := K.WA) (B := K.WA) π (fun i ↦ cutTop (K.hW i) (K.ψ.f i) (K.SA i) *
        (1 : Matrix {σ // K.SA i σ} {σ // K.SA i σ} ℚ)) (K.Apair.T_tendsto.mul BasedComplex.PropTendsto.one)
        ((K.N : ℤ) + 1 - r) r) := by
    rw [LTheory.SymPair.map_top]
    change HSFormal.AsymptoticCategory.functor.map (LTheory.relTop (K.Apair.δφ π) r) = _
    simp only [LTheory.relTop, HomologicalComplex.XIsoOfEq, eqToIso.hom,
      eqToHom_toComplex_X K.Apair.D (show (K.N : ℤ) + 1 - r = K.N - (r - 1) by ring),
      SeqPair.δφ_hom, SeqPair.topHom]
    change HSFormal.AsymptoticCategory.functor.map (ControlledSeq.hom (A := K.Apair.D) (B := K.Apair.D) π (fun _ ↦ 1)
      BasedComplex.PropTendsto.one ((K.N : ℤ) + 1 - r) ((K.N : ℤ) - (r - 1)) ≫
      ControlledSeq.hom (A := K.Apair.D) (B := K.Apair.D) π K.Apair.T K.Apair.T_tendsto ((K.N : ℤ) - (r - 1))
        r) = _
    rw [hom_comp (A := K.Apair.D) (B := K.Apair.D) (B' := K.Apair.D) _ _ _ _ fun i κ σ h hσ ↦ by
      obtain rfl := eq_of_one_ne_zero h; omega]
    rfl
  have e₄ : (K.iX π hψ hR).f r = HSFormal.AsymptoticCategory.functor.map
      (ControlledSeq.hom (A := K.WA) (B := K.W) π (fun i ↦ (BasedComplex.inclHom (K.hA i)).f) (K.W.inclSeq K.hA).tendsto
        r r) := rfl
  haveI := HSFormal.AsymptoticCategory.functor_additive (π := π) (X := X)
  have hψt : BasedComplex.PropTendsto (fun i ↦ K.psiM i) K.W.label K.W.label := K.ψ.tendsto
  suffices H : AsymptoticCategory.InIdeal S (HSFormal.AsymptoticCategory.functor.map (ControlledSeq.hom (A := K.W) (B := K.WA) π
        (fun i ↦ (BasedComplex.inclHom (K.hA i)).fᵀ) (K.W.inclSeq_transpose_tendsto K.hA)
        ((K.N : ℤ) + 1 - r) ((K.N : ℤ) + 1 - r)) ≫
      HSFormal.AsymptoticCategory.functor.map (ControlledSeq.hom (A := K.WA) (B := K.WA) π
        (fun i ↦ cutTop (K.hW i) (K.ψ.f i) (K.SA i) *
          (1 : Matrix {σ // K.SA i σ} {σ // K.SA i σ} ℚ))
        (K.Apair.T_tendsto.mul BasedComplex.PropTendsto.one) ((K.N : ℤ) + 1 - r) r) ≫
      HSFormal.AsymptoticCategory.functor.map (ControlledSeq.hom (A := K.WA) (B := K.W) π
        (fun i ↦ (BasedComplex.inclHom (K.hA i)).f) (K.W.inclSeq K.hA).tendsto r r) -
      HSFormal.AsymptoticCategory.functor.map (ControlledSeq.hom (A := K.W) (B := K.W) π
        (fun i ↦ K.psiM i) hψt ((K.N : ℤ) + 1 - r) r)) by
    exact (congrArg (AsymptoticCategory.InIdeal S)
      (congrArg₂ (· - ·) (congrArg₂ (· ≫ ·) e₁ (congrArg₂ (· ≫ ·) e₃ e₄)) e₂)).mpr H
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_sub]
  erw [hom_comp (A := K.WA) (B := K.WA) (B' := K.W) _ _ _ _ fun i κ σ h hσ ↦ by
      have h' := K.Apair.T_deg i κ σ
        (by simpa using h : cutTop (K.hW i) (K.ψ.f i) (K.SA i) κ σ ≠ 0)
      change ((K.W.C i).deg κ.1 : ℤ) = r
      change ((K.W.C i).deg σ.1 : ℤ) = (K.N : ℤ) + 1 - r at hσ
      change (K.W.C i).deg κ.1 + (K.W.C i).deg σ.1 = K.N + 1 at h'
      omega,
    hom_comp (A := K.W) (B := K.WA) (B' := K.W) _ _ _ _ fun i κ σ h hσ ↦
      ((BasedComplex.inclHom (K.hA i)).deg0.transpose0 κ σ h).trans ((add_zero _).trans hσ),
    ← hom_sub]
  refine inIdeal_hom π _ _ _ _ hS (tendsto_zero_of_le (by simpa using hc.add K.ψ.tendsto)
    fun i ↦ iSup_le fun κ ↦ iSup_le fun σ ↦ iSup_le fun h ↦ ?_)
  have hM : ((BasedComplex.inclHom (K.hA i)).f * (cutTop (K.hW i) (K.ψ.f i) (K.SA i) *
      ((1 : Matrix {σ // K.SA i σ} {σ // K.SA i σ} ℚ) * (BasedComplex.inclHom (K.hA i)).fᵀ)) - K.psiM i) κ σ ≠ 0 := by
    rw [Matrix.mul_one] at h; rw [Matrix.one_mul, ← Matrix.mul_assoc]; exact h
  rw [capDefect_apply] at hM
  split_ifs at hM with hκσ
  · exact absurd rfl hM
  have hψ0 : (K.ψ.f i).f κ σ ≠ 0 := fun h0 ↦ hM (by simp [psiM, h0])
  have hp := edist_le_prop (source := K.W.label i) (target := K.W.label i) hψ0
  set c := ⨆ τ, infEDist (K.WnA.label i τ) S
  set p := HSFormal.prop (K.ψ.f i).f ((K.W.dual (K.N + 1) K.hW).label i) (K.W.label i)
  have hp' : edist (K.W.label i κ) (K.W.label i σ) ≤ p := hp
  rcases not_and_or.mp hκσ with hκ | hσ
  · have h₁ : infEDist (K.W.label i κ) S ≤ c := le_iSup_of_le (⟨κ, hκ⟩ : (K.WnA.C i).X) le_rfl
    refine max_le (h₁.trans le_self_add) ?_
    calc infEDist (K.W.label i σ) S ≤ infEDist (K.W.label i κ) S + edist (K.W.label i σ)
          (K.W.label i κ) := infEDist_le_infEDist_add_edist
      _ ≤ c + p := add_le_add h₁ (by rw [edist_comm]; exact hp')
  · have h₁ : infEDist (K.W.label i σ) S ≤ c := le_iSup_of_le (⟨σ, hσ⟩ : (K.WnA.C i).X) le_rfl
    refine max_le ?_ (h₁.trans le_self_add)
    calc infEDist (K.W.label i κ) S ≤ infEDist (K.W.label i σ) S + edist (K.W.label i κ)
          (K.W.label i σ) := infEDist_le_infEDist_add_edist
      _ ≤ c + p := add_le_add h₁ hp'

theorem supp_mapC {A : BasedComplex.ControlledSeq X} {S : Set X} (hS : LTheory.IsClosedInv H S)
    (hA : A.LabelsNear S) (r : ℤ) :
    (LTheory.supportKaroubiFiltration π S).U (((Cubical.asymptoticQuotInv π X).mapC (A.toComplex π)).X r) :=
  supportProperty_obj π hS.2 hA r

theorem _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymPoincare.lift_neg {A : LTheory.InvCat} {U : ObjectProperty A}
    [LTheory.IsAdditiveSub U] {N : ℤ} (P : LTheory.SymPoincare A.inv N) (h : ∀ r, U (P.C.X r)) :
    P.neg.lift h = (P.lift h).neg := rfl

variable [CompactSpace X] (𝕃 : LTheory.LowerLTheory)

theorem mvStep (hψ : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hW K.ψ))
    (hR : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hWB K.ladderR))
    {a b Y Y' : Set X} (ha : LTheory.IsClosedInv H a) (hb : LTheory.IsClosedInv H b) (hY : LTheory.IsClosedInv H Y)
    (hY' : LTheory.IsClosedInv H Y') (hsucc : Y' ⊆ a ∪ b) (hinter : a ∩ b ⊆ Y)
    (hW : K.W.LabelsNear Y') (hWA : K.WA.LabelsNear a) (hBd : K.Apair.Bd.LabelsNear (a ∩ b))
    (hWnA : K.WnA.LabelsNear b)
    {L : BasedComplex.ControlledSeq X} {hL : L.DimLE K.N} {ψL : BasedComplex.ControlledSeq.Hom (L.dual K.N hL) L}
    (hψL : BasedComplex.ControlledSeq.IsSymm hL ψL) (hPL : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π hL ψL))
    (e : ∀ i, CellIso (K.Sig.C i) (L.C i))
    (hl : ∀ i σ, L.label i ((e i).toEquiv σ) = K.W.label i σ.1)
    (hmatch : ∀ i σ τ, (ψL.f i).f ((e i).toEquiv σ) ((e i).toEquiv τ) = (K.bdB i).f σ τ)
    (hLY : L.LabelsNear Y) :
    𝕃.map (LTheory.supportIncl hinter) K.N (LTheory.mvBdry41 π 𝕃 ha hb K.N
      (𝕃.map (LTheory.supportIncl hsucc) ((K.N : ℤ) + 1) (𝕃.cls _ ((K.N : ℤ) + 1)
        (LTheory.Lconc.cls ((K.Wamb π hψ).lift (supp_mapC π hY' hW)))))) =
      (-𝕃.bsign K.N) • 𝕃.cls _ K.N (LTheory.Lconc.cls
        (((symPoincareOf π hL ψL hψL hPL).map (Cubical.asymptoticQuotInv π X)).lift
          (supp_mapC π hY hLY))) := by
  have hp : (K.Xamb π hψ hR).bd.p = 𝟙 _ := by
    change (Cubical.asymptoticQuotInv π X).mapH (𝟙 _) = _
    exact CategoryTheory.Functor.map_id _ _
  have hpD : (K.Xamb π hψ hR).pD = 𝟙 _ := by
    change (Cubical.asymptoticQuotInv π X).mapH (𝟙 _) = _
    exact CategoryTheory.Functor.map_id _ _
  have hC : ∀ r, (LTheory.supportKaroubiFiltration π a).U ((K.Xamb π hψ hR).bd.C.X r) := fun r ↦
    supp_mapC π ha (hBd.mono Set.inter_subset_left) r
  have hD : ∀ r, (LTheory.supportKaroubiFiltration π a).U ((K.Xamb π hψ hR).D.X r) := fun r ↦
    supp_mapC π ha hWA r
  have hYV : ∀ r, (LTheory.supportRestrictFiltration π (a ∩ b) a).U
      (((K.Xamb π hψ hR).liftSub hp hpD hC hD).bd.C.X r) := fun r ↦
    supp_mapC π (ha.inter hb) hBd r
  have hP := LTheory.SymPair.isometric_toQuot_liftSub_sub (K.Xamb π hψ hR) hp hpD hC hD
    (U₂ := (LTheory.supportKaroubiFiltration π (a ∪ b)).U) (U₃ := (LTheory.supportKaroubiFiltration π Y').U)
    (fun _ h ↦ IsSupported.mono Set.subset_union_left h) (fun _ h ↦ IsSupported.mono hsucc h)
    (LTheory.supportKaroubiFiltration π b) (fun _ h ↦ IsSupported.mono Set.subset_union_right h)
    (fun r ↦ (LTheory.excisionHom π a b).map_mem _ (hYV r)) (K.Wamb π hψ) (supp_mapC π hY' hW)
    (K.iX π hψ hR) (by
      change (Cubical.asymptoticQuotInv π X).mapH (𝟙 _) = _; exact CategoryTheory.Functor.map_id _ _) (K.tAmb π) (K.r3_ht π) (K.r3_hc π hb.2 hWnA)
    (K.r3_hcap π hψ hR hb.2 hWnA)
  have hcls := mvSystem_bdry_cls (π := π) 𝕃 ⟨a, ha⟩ ⟨b, hb⟩
    ((K.Xamb π hψ hR).liftSub hp hpD hC hD) hYV _ hP
  have hbd := K.bd_isometric π hψ hR hψL hPL e hl hmatch
  have hbd' : LTheory.SymPoincare.Isometric (K.Xamb π hψ hR).bd
      ((symPoincareOf π hL ψL hψL hPL).map (Cubical.asymptoticQuotInv π X)).neg := by
    have h2 : LTheory.SymPoincare.Isometric ((K.toSymPair π hψ hR).bd.map (Cubical.asymptoticQuotInv π X))
        ((symPoincareOf π hL ψL hψL hPL).neg.map (Cubical.asymptoticQuotInv π X)) :=
      ⟨hbd.some.map _⟩
    rw [LTheory.SymPoincare.map_neg] at h2
    exact h2
  have hYY : ∀ r, (LTheory.supportKaroubiFiltration π Y).U ((K.Xamb π hψ hR).bd.C.X r) := fun r ↦
    supp_mapC π hY (hBd.mono hinter) r
  have hlift : LTheory.Lconc.cls (A := (LTheory.supportKaroubiFiltration π Y).sub) (N := K.N)
      ((K.Xamb π hψ hR).bd.lift hYY) = -LTheory.Lconc.cls (A := (LTheory.supportKaroubiFiltration π Y).sub)
      (((symPoincareOf π hL ψL hψL hPL).map (Cubical.asymptoticQuotInv π X)).lift
        (supp_mapC π hY hLY)) := by
    erw [← LTheory.Lconc.cls_neg]
    exact LTheory.Lconc.cls_eq_of_isometric (hbd'.lift _ _)
  erw [← 𝕃.cls_map, LTheory.Lconc.map_cls]
  change 𝕃.map (LTheory.supportIncl hinter) K.N ((LTheory.mvSystem π 𝕃).bdry ⟨a, ha⟩ ⟨b, hb⟩ K.N _) = _
  refine (congrArg (𝕃.map (LTheory.supportIncl hinter) K.N) hcls).trans ?_
  rw [Units.smul_def, map_zsmul, ← 𝕃.cls_map, LTheory.Lconc.map_cls]
  change 𝕃.bsign K.N • 𝕃.cls (LTheory.supportKaroubiFiltration π Y).sub K.N
    (LTheory.Lconc.cls (A := (LTheory.supportKaroubiFiltration π Y).sub) ((K.Xamb π hψ hR).bd.lift hYY)) = _
  rw [hlift, map_neg, Units.smul_def, Units.smul_def, Units.val_neg, neg_smul, smul_neg]

theorem extStep (hψ : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hW K.ψ))
    (hR : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π K.hWB K.ladderR))
    {A B Z Y : Set X} (hA : LTheory.IsClosedInv H A) (hB : LTheory.IsClosedInv H B) (hZ : LTheory.IsClosedInv H Z)
    (hY : LTheory.IsClosedInv H Y) (hcover : A ∪ B = Set.univ) (hZA : Z ⊆ A) (hZB : Disjoint Z B)
    (htop : A ∩ B ⊆ Y)
    (hWA : K.WA.LabelsNear A) (hBd : K.Apair.Bd.LabelsNear (A ∩ B)) (hWnA : K.WnA.LabelsNear B)
    {L : BasedComplex.ControlledSeq X} {hL : L.DimLE K.N} {ψL : BasedComplex.ControlledSeq.Hom (L.dual K.N hL) L}
    (hψL : BasedComplex.ControlledSeq.IsSymm hL ψL) (hPL : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π hL ψL))
    (e : ∀ i, CellIso (K.Sig.C i) (L.C i))
    (hl : ∀ i σ, L.label i ((e i).toEquiv σ) = K.W.label i σ.1)
    (hmatch : ∀ i σ τ, (ψL.f i).f ((e i).toEquiv σ) ((e i).toEquiv τ) = (K.bdB i).f σ τ)
    (hLY : L.LabelsNear Y) :
    𝕃.map (LTheory.supportIncl htop) K.N (LTheory.cutBdry 𝕃 hA hB hZ hcover hZA hZB K.N
      (𝕃.cls _ ((K.N : ℤ) + 1)
        (LTheory.Lconc.cls ((K.Wamb π hψ).map (LTheory.supportKaroubiFiltration π Z).proj)))) =
      (-𝕃.bsign K.N) • 𝕃.cls _ K.N (LTheory.Lconc.cls
        (((symPoincareOf π hL ψL hψL hPL).map (Cubical.asymptoticQuotInv π X)).lift
          (supp_mapC π hY hLY))) := by
  have hp : (K.Xamb π hψ hR).bd.p = 𝟙 _ := by
    change (Cubical.asymptoticQuotInv π X).mapH (𝟙 _) = _
    exact CategoryTheory.Functor.map_id _ _
  have hpD : (K.Xamb π hψ hR).pD = 𝟙 _ := by
    change (Cubical.asymptoticQuotInv π X).mapH (𝟙 _) = _
    exact CategoryTheory.Functor.map_id _ _
  have hC : ∀ r, (LTheory.supportKaroubiFiltration π A).U ((K.Xamb π hψ hR).bd.C.X r) := fun r ↦
    supp_mapC π hA (hBd.mono Set.inter_subset_left) r
  have hD : ∀ r, (LTheory.supportKaroubiFiltration π A).U ((K.Xamb π hψ hR).D.X r) := fun r ↦
    supp_mapC π hA hWA r
  have hYV : ∀ r, (LTheory.supportRestrictFiltration π (A ∩ B) A).U
      (((K.Xamb π hψ hR).liftSub hp hpD hC hD).bd.C.X r) := fun r ↦
    supp_mapC π (hA.inter hB) hBd r
  have hBZ : LTheory.IsClosedInv H (B ∪ Z) := hB.union hZ
  have hQ := LTheory.SymPair.isometric_toQuot_liftSub (K.Xamb π hψ hR) hp hpD hC hD
    (LTheory.supportKaroubiFiltration π (B ∪ Z))
    (fun r ↦ IsSupported.mono (Set.inter_subset_right.trans Set.subset_union_left) (hYV r))
    (K.Wamb π hψ) (K.iX π hψ hR) (by
      change (Cubical.asymptoticQuotInv π X).mapH (𝟙 _) = _; exact CategoryTheory.Functor.map_id _ _) (K.tAmb π) (K.r3_ht π)
    (K.r3_hc π hBZ.2 (hWnA.mono Set.subset_union_left))
    (K.r3_hcap π hψ hR hBZ.2 (hWnA.mono Set.subset_union_left))
  have hWZ : (K.Wamb π hψ).map (LTheory.supportKaroubiFiltration π (B ∪ Z)).proj =
      ((K.Wamb π hψ).map (LTheory.supportKaroubiFiltration π Z).proj).map
        (LTheory.supportFiltrationHom (π := π) (Set.subset_union_right : Z ⊆ B ∪ Z)).quot := rfl
  rw [hWZ] at hQ
  have hcls := cutBdry_cls (π := π) 𝕃 hA hB hZ hcover hZA hZB
    ((K.Xamb π hψ hR).liftSub hp hpD hC hD) hYV _ hQ
  have hbd := K.bd_isometric π hψ hR hψL hPL e hl hmatch
  have hbd' : LTheory.SymPoincare.Isometric (K.Xamb π hψ hR).bd
      ((symPoincareOf π hL ψL hψL hPL).map (Cubical.asymptoticQuotInv π X)).neg := by
    have h2 : LTheory.SymPoincare.Isometric ((K.toSymPair π hψ hR).bd.map (Cubical.asymptoticQuotInv π X))
        ((symPoincareOf π hL ψL hψL hPL).neg.map (Cubical.asymptoticQuotInv π X)) :=
      ⟨hbd.some.map _⟩
    rw [LTheory.SymPoincare.map_neg] at h2
    exact h2
  have hYY : ∀ r, (LTheory.supportKaroubiFiltration π Y).U ((K.Xamb π hψ hR).bd.C.X r) := fun r ↦
    supp_mapC π hY (hBd.mono htop) r
  have hlift : LTheory.Lconc.cls (A := (LTheory.supportKaroubiFiltration π Y).sub) (N := K.N)
      ((K.Xamb π hψ hR).bd.lift hYY) = -LTheory.Lconc.cls (A := (LTheory.supportKaroubiFiltration π Y).sub)
      (((symPoincareOf π hL ψL hψL hPL).map (Cubical.asymptoticQuotInv π X)).lift
        (supp_mapC π hY hLY)) := by
    erw [← LTheory.Lconc.cls_neg]
    exact LTheory.Lconc.cls_eq_of_isometric (hbd'.lift _ _)
  refine (congrArg (𝕃.map (LTheory.supportIncl htop) K.N) hcls).trans ?_
  rw [Units.smul_def, map_zsmul, ← 𝕃.cls_map, LTheory.Lconc.map_cls]
  change 𝕃.bsign K.N • 𝕃.cls (LTheory.supportKaroubiFiltration π Y).sub K.N
    (LTheory.Lconc.cls (A := (LTheory.supportKaroubiFiltration π Y).sub) ((K.Xamb π hψ hR).bd.lift hYY)) = _
  rw [hlift, map_neg, Units.smul_def, Units.smul_def, Units.val_neg, neg_smul, smul_neg]

end SeqCut

end BasedComplex

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CubeLevels
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical.BasedComplex.CubeGeom

open Filter Matrix Metric Topology HSFormal.RoundSphere HSFormal.LTheory CategoryTheory
open scoped ENNReal
open ControlledSeq

variable {r : ℝ}

section Labels

variable {M : ℕ} [NeZero M]

abbrev arcs (hr : 0 < r) (hM : 2 ≤ M) (j : ℕ) :
    Fin j → (BasedComplex.interval (mBox r M + 1)).X → AddCircle (16 : ℝ) :=
  fun _ ↦ BasedComplex.interval.arcLabel 16 M (mBox r M) (mBox_lt hr hM) (aBox r M)

theorem edist_facePt_le (hr : 0 < r) (hM : 2 ≤ M) {n j : ℕ} (hj : j ≤ n)
    (x y : (BasedComplex.cube (mBox r M + 1) j).X) :
    edist (facePt r M n j x) (facePt r M n j y) ≤
      edist (BasedComplex.prodLabel j (arcs hr hM j) x) (BasedComplex.prodLabel j (arcs hr hM j) y) := by
  refine edist_pi_le_iff.mpr fun t ↦ ?_
  by_cases h : n - j ≤ t.val
  · have ht : (⟨t.val - (n - j) + (n - j), by omega⟩ : Fin n) = t := Fin.ext (by simp; omega)
    have ex := prodLabel_arcLabel_eq hr hM hj x ⟨t.val - (n - j), by omega⟩
    have ey := prodLabel_arcLabel_eq hr hM hj y ⟨t.val - (n - j), by omega⟩
    rw [ht] at ex ey
    rw [← ex, ← ey]
    exact edist_le_pi_edist _ _ _
  · have : facePt r M n j x t = facePt r M n j y t := by
      simp only [facePt, cubeCoords, dif_neg h]
    rw [this, edist_self]
    exact zero_le

theorem prop_facePt_le (hr : 0 < r) (hM : 2 ≤ M) {n j : ℕ} (hj : j ≤ n) {A B : Type*}
    {u : Matrix B A ℚ} (α : A → (BasedComplex.cube (mBox r M + 1) j).X) (β : B → (BasedComplex.cube (mBox r M + 1) j).X) :
    HSFormal.prop u (fun x ↦ facePt r M n j (α x)) (fun x ↦ facePt r M n j (β x)) ≤
      HSFormal.prop u (fun x ↦ BasedComplex.prodLabel j (arcs hr hM j) (α x))
        (fun x ↦ BasedComplex.prodLabel j (arcs hr hM j) (β x)) :=
  prop_le_iff.mpr fun _ _ h ↦ (edist_facePt_le hr hM hj _ _).trans
    (edist_le_prop (source := fun x ↦ BasedComplex.prodLabel j (arcs hr hM j) (α x))
      (target := fun x ↦ BasedComplex.prodLabel j (arcs hr hM j) (β x)) h)

theorem _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Cubical.BasedComplex.HtpyEquiv.PropLE.facePt (hr : 0 < r) (hM : 2 ≤ M)
    {n j : ℕ} (hj : j ≤ n) {C D : Cubical.BasedComplex} {e : BasedComplex.HtpyEquiv C D}
    {α : C.X → (BasedComplex.cube (mBox r M + 1) j).X} {β : D.X → (BasedComplex.cube (mBox r M + 1) j).X} {ρ s : ℝ≥0∞}
    (he : e.PropLE (fun x ↦ BasedComplex.prodLabel j (arcs hr hM j) (α x))
      (fun x ↦ BasedComplex.prodLabel j (arcs hr hM j) (β x)) ρ s) :
    e.PropLE (fun x ↦ facePt r M n j (α x)) (fun x ↦ facePt r M n j (β x)) ρ s :=
  ⟨(prop_facePt_le hr hM hj α β).trans he.hom, (prop_facePt_le hr hM hj β α).trans he.inv,
    (prop_facePt_le hr hM hj α α).trans he.homInv, (prop_facePt_le hr hM hj β β).trans he.invHom⟩

theorem prop_cellInj_d_le {C D : Cubical.BasedComplex} (f : CellInj C D) {E : Type*}
    [PseudoEMetricSpace E] (lab : D.X → E) :
    HSFormal.prop C.d (lab ∘ f.toFun) (lab ∘ f.toFun) ≤ HSFormal.prop D.d lab lab :=
  prop_le_iff.mpr fun κ σ h ↦ edist_le_prop (u := D.d) (by rwa [f.d_eq])

abbrev boxCP (hr : 0 < r) (hM : 2 ≤ M) (j : ℕ) :
    CellInj ((BasedComplex.cube (mBox r M + 1) j).tensor BasedComplex.CPcell) (BasedComplex.torusCP M j) :=
  (BasedComplex.torus.boxInj M (mBox r M) (mBox_lt hr hM) fun _ ↦ aBox r M).tensor (CellInj.id BasedComplex.CPcell)

theorem prodLabel_arcs_eq_center (hr : 0 < r) (hM : 2 ≤ M) (j : ℕ)
    (q : ((BasedComplex.cube (mBox r M + 1) j).tensor BasedComplex.CPcell).X) :
    BasedComplex.prodLabel j (arcs hr hM j) q.1 = BasedComplex.torus.center 16 M j ((boxCP hr hM j).toFun q).1 :=
  BasedComplex.torus.prodLabel_boxInj 16 M (mBox r M) (mBox_lt hr hM) j _ q.1

theorem prop_faceCP_d_le (hr : 0 < r) (hM : 2 ≤ M) (j : ℕ) :
    HSFormal.prop ((BasedComplex.cube (mBox r M + 1) j).tensor BasedComplex.CPcell).d (fun q ↦ BasedComplex.prodLabel j (arcs hr hM j) q.1)
      (fun q ↦ BasedComplex.prodLabel j (arcs hr hM j) q.1) ≤ ENNReal.ofReal (BasedComplex.mesh 16 M / 2) := by
  have e : (fun q : ((BasedComplex.cube (mBox r M + 1) j).tensor BasedComplex.CPcell).X ↦ BasedComplex.prodLabel j (arcs hr hM j) q.1) =
      (fun q ↦ BasedComplex.torus.center 16 M j q.1) ∘ (boxCP hr hM j).toFun :=
    funext (prodLabel_arcs_eq_center hr hM j)
  rw [e]
  exact (prop_cellInj_d_le _ _).trans (BasedComplex.torusCP.prop_d_le 16 M j)

theorem prop_cubeTop_le (hr : 0 < r) (hM : 2 ≤ M) (j : ℕ) :
    HSFormal.prop (cubeTop (mBox r M) j) (fun q ↦ BasedComplex.prodLabel j (arcs hr hM j) q.1)
      (fun q ↦ BasedComplex.prodLabel j (arcs hr hM j) q.1) ≤ ENNReal.ofReal (BasedComplex.mesh 16 M / 2) := by
  classical
  have hP := (BasedComplex.torusCP.isSub_WB M j (fun _ ↦ aBox r M) (fun _ ↦ mBox r M + 1)
    fun _ ↦ mBox_lt hr hM).isLocallyClosed
  refine prop_le_iff.mpr fun x y hxy ↦ ?_
  rw [← BasedComplex.torusCP.cutTop_boxIso (mBox r M) M (mBox_lt hr hM) (fun _ ↦ aBox r M) hP] at hxy
  rw [prodLabel_arcs_eq_center hr hM j x, prodLabel_arcs_eq_center hr hM j y]
  exact (edist_le_prop (u := (BasedComplex.torusCP.duality M j).hom.f)
    (source := fun q ↦ BasedComplex.torus.center 16 M j q.1) (target := fun q ↦ BasedComplex.torus.center 16 M j q.1)
    hxy).trans (BasedComplex.torusCP.propLE 16 M j).hom

end Labels

section Faces

variable (hr : 0 < r) (n : ℕ)

theorem ucont_germCollapse : UniformContinuous (HSFormal.germCollapse n) :=
  CompactSpace.uniformContinuous_of_continuous (HSFormal.germCollapse n).continuous

theorem tendsto_halfMesh :
    Tendsto (fun i ↦ ENNReal.ofReal (BasedComplex.mesh 16 (HSFormal.germMesh i) / 2)) atTop (𝓝 0) :=
  tendsto_zero_of_le (tendsto_ofReal_mesh 16 tendsto_germMesh) fun _ ↦ BasedComplex.interval.half_le_mesh

def faceSeq (j : ℕ) (hj : j ≤ n) : BasedComplex.ControlledSeq (HSFormal.RoundSphere n) where
  C i := (BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).tensor BasedComplex.CPcell
  label i q := cubeLabel r (HSFormal.germMesh i) n j q.1
  tendsto_d := BasedComplex.PropTendsto.of_uniformContinuous (ucont_germCollapse n)
    (a := fun i (q : ((BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).tensor BasedComplex.CPcell).X) ↦
      facePt r (HSFormal.germMesh i) n j q.1)
    (b := fun i (q : ((BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).tensor BasedComplex.CPcell).X) ↦
      facePt r (HSFormal.germMesh i) n j q.1)
    (tendsto_zero_of_le (tendsto_halfMesh) fun i ↦
      (prop_facePt_le hr (two_le_germMesh i) hj
        (u := ((BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).tensor BasedComplex.CPcell).d) Prod.fst Prod.fst).trans
        (prop_faceCP_d_le hr (two_le_germMesh i) j))

def facePair (j : ℕ) (hj : j ≤ n) : SeqPair (HSFormal.RoundSphere n) where
  D := faceSeq hr n j hj
  N := j + 3
  hD _ := cubeTop_dimLE _ j
  S i x := BasedComplex.cube.Bdry (mBox r (HSFormal.germMesh i) + 1) x.1
  hS _ := cubeCP.isSub_bdry _ j
  hSN _ σ hσ := cubeCP.dimLE_bdry _ j ⟨σ, hσ⟩
  T _ := cubeTop _ j
  T_deg _ _ _ h := cubeTop_deg _ j h
  T_symm _ σ τ := cubeTop_symm _ j σ τ
  T_tendsto := BasedComplex.PropTendsto.of_uniformContinuous (ucont_germCollapse n)
    (a := fun i (q : ((BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).tensor BasedComplex.CPcell).X) ↦
      facePt r (HSFormal.germMesh i) n j q.1)
    (b := fun i (q : ((BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).tensor BasedComplex.CPcell).X) ↦
      facePt r (HSFormal.germMesh i) n j q.1)
    (tendsto_zero_of_le (tendsto_halfMesh) fun i ↦
      (prop_facePt_le hr (two_le_germMesh i) hj (u := cubeTop _ j) Prod.fst Prod.fst).trans
        (prop_cubeTop_le hr (two_le_germMesh i) j))
  supp _ _ _ h := cubeTop_defect_supp _ j h

def facePair_relEquiv (j : ℕ) (hj : j ≤ n) :
    BasedComplex.ControlledSeq.HtpyEquiv ((facePair hr n j hj).Rel.dual ((facePair hr n j hj).N + 1)
      (facePair hr n j hj).hRel) (facePair hr n j hj).D :=
  BasedComplex.ControlledSeq.HtpyEquiv.ofPropLE (fun i ↦ cubePair_relEquiv (mBox r (HSFormal.germMesh i)) j)
    (ucont_germCollapse n)
    (a := fun i (q : {x : ((BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).tensor BasedComplex.CPcell).X //
      ¬BasedComplex.cube.Bdry (mBox r (HSFormal.germMesh i) + 1) x.1}) ↦ facePt r (HSFormal.germMesh i) n j q.1.1)
    (b := fun i (q : ((BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).tensor BasedComplex.CPcell).X) ↦
      facePt r (HSFormal.germMesh i) n j q.1) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (tendsto_halfMesh) (tendsto_ofReal_mesh 16 tendsto_germMesh) fun i ↦
      (cubePair_relEquiv_propLE (mBox r (HSFormal.germMesh i)) 16 (HSFormal.germMesh i)
        (mBox_lt hr (two_le_germMesh i)) j fun _ ↦ aBox r (HSFormal.germMesh i)).facePt hr
        (two_le_germMesh i) hj

variable {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H (HSFormal.RoundSphere n)]
  [@IsIsometricSMul H (HSFormal.RoundSphere n) _ (@SemigroupAction.toSMul _ _ _ MulAction.toSemigroupAction)]

theorem facePair_hrel (j : ℕ) (hj : j ≤ n) :
    LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π (facePair hr n j hj).hRel (facePair hr n j hj).relHom) := by
  have h := BasedComplex.ControlledSeq.isKarEquiv_dualityMap π (facePair hr n j hj).hRel
    (facePair_relEquiv hr n j hj)
  rwa [BasedComplex.ControlledSeq.dualityMap_congr π _ fun i ↦
    (cubePair_relEquiv_hom_f (mBox r (HSFormal.germMesh i)) j).trans
      ((facePair hr n j hj).relHom_f i).symm] at h

theorem levelPoincare (j : ℕ) (hj : j ≤ n) :
    LTheory.IsKarEquiv (𝟙 _) (𝟙 _)
      (ControlledSeq.dualityMap π (facePair hr n j hj).hBd (facePair hr n j hj).bdHom) := by
  have h := ((facePair hr n j hj).toSymPair π (facePair_hrel hr n π j hj)).bd.poincare
  rw [isPoincare_iff] at h
  simpa using h

end Faces

section Supports

variable (hr : 0 < r) (hr1 : r ≤ 1) (n : ℕ)

include hr hr1 in

theorem labelsNear_of_face {A : BasedComplex.ControlledSeq (HSFormal.RoundSphere n)} {j : ℕ}
    (f : ∀ i, (A.C i).X → (BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).X)
    (hf : ∀ i σ, A.label i σ = cubeLabel r (HSFormal.germMesh i) n j (f i σ))
    (P : ∀ i, (BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) j).X → Prop) (hP : ∀ i σ, P i (f i σ))
    (T : Set (Fin n → ℝ))
    (hT : ∀ᶠ i in atTop, ∀ x, P i x → clampV r (cubeCoords r (HSFormal.germMesh i) n j x) ∈ T) :
    A.LabelsNear (chartV '' T) :=
  tendsto_zero_of_le (tendsto_cubeLabel hr hr1 n j P T hT) fun i ↦ iSup_le fun σ ↦ by
    rw [hf]
    exact le_iSup₂_of_le (f := fun x (_ : P i x) ↦
      infEDist (cubeLabel r (HSFormal.germMesh i) n j x) (chartV '' T)) (f i σ) (hP i σ) le_rfl

include hr1 in

theorem labelsNear_bd (j : ℕ) (hj : j ≤ n) :
    (facePair hr n j hj).Bd.LabelsNear (chartV '' cubeBdryV r (n - j)) :=
  labelsNear_of_face hr hr1 n (A := (facePair hr n j hj).Bd) (j := j) (fun _ σ ↦ σ.1.1)
    (fun _ _ ↦ rfl)
    (fun i x ↦ BasedComplex.cube.Bdry (mBox r (HSFormal.germMesh i) + 1) x) (fun _ σ ↦ σ.2) _
    (clampV_mem_bdry hr hr1 hj)

end Supports

end HSFormal.Cubical.BasedComplex.CubeGeom
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CubeMV
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical.BasedComplex.CubeGeom

open Filter Matrix Metric Topology HSFormal.RoundSphere HSFormal.LTheory CategoryTheory
open scoped ENNReal
open ControlledSeq

variable {r : ℝ} (hr : 0 < r) (n : ℕ)

def mvSeqCut (k : ℕ) (hk : k + 2 ≤ n) : SeqCut (HSFormal.RoundSphere n) where
  W := (facePair hr n (k + 2) hk).Bd
  N := k + 4
  hW := (facePair hr n (k + 2) hk).hBd
  ψ := (facePair hr n (k + 2) hk).bdHom
  hψ := (facePair hr n (k + 2) hk).bdHom_symm
  SA i σ := BasedComplex.cube.Rest (mBox r (HSFormal.germMesh i) + 1) σ.1.1
  SB i σ := BasedComplex.cube.Top (mBox r (HSFormal.germMesh i) + 1) σ.1.1
  hA _ := cubeFace.isSub_rest _ k
  hB _ := cubeFace.isSub_top _ k
  cover _ σ := cubeFace.cover _ k σ
  loc _ σ τ h hτ := cubeCP.bdHom_loc _ k σ τ h hτ
  loc' _ σ τ h hτ := cubeCP.bdHom_loc' _ k σ τ h hτ
  hSig _ σ hA hB := cubeFace.hSig _ k σ hA hB

def mvSeqCut_ladderEquiv (k : ℕ) (hk : k + 2 ≤ n) :
    BasedComplex.ControlledSeq.HtpyEquiv ((mvSeqCut hr n k hk).WB.dual ((mvSeqCut hr n k hk).N + 1)
      (mvSeqCut hr n k hk).hWB) (mvSeqCut hr n k hk).WnA :=
  BasedComplex.ControlledSeq.HtpyEquiv.ofPropLE (fun i ↦ cubeFace_ladderEquiv (mBox r (HSFormal.germMesh i)) k)
    (ucont_germCollapse n)
    (a := fun i (q : {x : (cubeCP.bdry (mBox r (HSFormal.germMesh i)) (k + 2)).X //
      BasedComplex.cube.Top (mBox r (HSFormal.germMesh i) + 1) x.1.1}) ↦ facePt r (HSFormal.germMesh i) n (k + 2) q.1.1.1)
    (b := fun i (q : {x : (cubeCP.bdry (mBox r (HSFormal.germMesh i)) (k + 2)).X //
      ¬BasedComplex.cube.Rest (mBox r (HSFormal.germMesh i) + 1) x.1.1}) ↦ facePt r (HSFormal.germMesh i) n (k + 2) q.1.1.1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (tendsto_halfMesh) (tendsto_ofReal_mesh 16 tendsto_germMesh)
    fun i ↦ (cubeFace_ladderEquiv_propLE (mBox r (HSFormal.germMesh i)) k 16 (HSFormal.germMesh i)
      (mBox_lt hr (two_le_germMesh i)) fun _ ↦ aBox r (HSFormal.germMesh i)).facePt hr
        (two_le_germMesh i) hk

variable {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H (HSFormal.RoundSphere n)] [@IsIsometricSMul H (HSFormal.RoundSphere n) _
    (@SemigroupAction.toSMul _ _ _ MulAction.toSemigroupAction)]

theorem mvSeqCut_hR (k : ℕ) (hk : k + 2 ≤ n) :
    LTheory.IsKarEquiv (𝟙 _) (𝟙 _)
      (ControlledSeq.dualityMap π (mvSeqCut hr n k hk).hWB (mvSeqCut hr n k hk).ladderR) := by
  have h := BasedComplex.ControlledSeq.isKarEquiv_dualityMap π (mvSeqCut hr n k hk).hWB
    (mvSeqCut_ladderEquiv hr n k hk)
  have e : ∀ i, ((mvSeqCut_ladderEquiv hr n k hk).hom.f i).f =
      ((mvSeqCut hr n k hk).ladderR.f i).f := fun i ↦ by
    have e := congrArg Cubical.BasedComplex.Hom.f (cubeFace_ladderEquiv_hom (mBox r (HSFormal.germMesh i)) k)
    exact e
  rwa [BasedComplex.ControlledSeq.dualityMap_congr π _ e] at h

theorem mvSeqCut_hψ (k : ℕ) (hk : k + 2 ≤ n) :
    LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π (mvSeqCut hr n k hk).hW (mvSeqCut hr n k hk).ψ) :=
  levelPoincare hr n π (k + 2) hk

theorem mvSeqCut_hl (k : ℕ) (hk : k + 2 ≤ n) (i : ℕ) (σ) :
    (facePair hr n (k + 1) (by omega)).Bd.label i
        ((cubeFace_sigIso (mBox r (HSFormal.germMesh i)) k).toEquiv σ) =
      (mvSeqCut hr n k hk).W.label i σ.1 := by
  change cubeLabel r (HSFormal.germMesh i) n (k + 1)
      ((cubeFace_sigIso (mBox r (HSFormal.germMesh i)) k).toEquiv σ).1.1 =
    cubeLabel r (HSFormal.germMesh i) n (k + 2) σ.1.1.1
  rw [cubeFace_sigIso_label]
  obtain ⟨⟨⟨⟨x₀, x'⟩, c⟩, hb⟩, hR, hT⟩ := σ
  change x₀ = _ at hT
  subst hT
  exact (cubeLabel_topEmb (by omega) x').symm

section Supports

variable (hr1 : r ≤ 1)

include hr1

theorem mvSeqCut_W_near (k : ℕ) (hk : k + 2 ≤ n) :
    (mvSeqCut hr n k hk).W.LabelsNear (chartV '' cubeBdryV r (n - (k + 2))) :=
  labelsNear_bd hr hr1 n (k + 2) hk

theorem mvSeqCut_WA_near (k : ℕ) (hk : k + 2 ≤ n) :
    (mvSeqCut hr n k hk).WA.LabelsNear (chartV '' cubeRestV r (n - (k + 2))) :=
  labelsNear_of_face hr hr1 n (A := (mvSeqCut hr n k hk).WA) (j := k + 2) (fun _ σ ↦ σ.1.1.1)
    (fun _ _ ↦ rfl) (fun i x ↦ BasedComplex.cube.Rest (mBox r (HSFormal.germMesh i) + 1) x) (fun _ σ ↦ σ.2) _
    (clampV_mem_rest hr hr1 (k := k + 1) hk)

theorem mvSeqCut_Bd_near (k : ℕ) (hk : k + 2 ≤ n) :
    (mvSeqCut hr n k hk).Apair.Bd.LabelsNear
      (chartV '' cubeRestV r (n - (k + 2)) ∩ chartV '' cubeFaceV r (n - (k + 1))) :=
  LabelsNear.mono (labelsNear_of_face hr hr1 n (A := (mvSeqCut hr n k hk).Apair.Bd) (j := k + 2)
    (fun _ σ ↦ σ.1.1.1.1) (fun _ _ ↦ rfl)
    (fun i x ↦ BasedComplex.cube.Rest (mBox r (HSFormal.germMesh i) + 1) x ∧ BasedComplex.cube.Top (mBox r (HSFormal.germMesh i) + 1) x)
    (fun _ σ ↦ ⟨σ.1.2, σ.2⟩) (cubeRestV r (n - (k + 2)) ∩ cubeFaceV r (n - (k + 1)))
    (by
      filter_upwards [clampV_mem_rest hr hr1 (k := k + 1) hk, clampV_mem_top hr hr1 (k := k + 1) hk]
        with i h₁ h₂ x hx
      exact ⟨h₁ x hx.1, h₂ x hx.2⟩)) (Set.image_inter_subset _ _ _)

theorem mvSeqCut_WnA_near (k : ℕ) (hk : k + 2 ≤ n) :
    (mvSeqCut hr n k hk).WnA.LabelsNear (chartV '' cubeFaceV r (n - (k + 1))) :=
  labelsNear_of_face hr hr1 n (A := (mvSeqCut hr n k hk).WnA) (j := k + 2) (fun _ σ ↦ σ.1.1.1)
    (fun _ _ ↦ rfl) (fun i x ↦ BasedComplex.cube.Top (mBox r (HSFormal.germMesh i) + 1) x)
    (fun _ σ ↦ (cubeFace.cover _ k σ.1).resolve_left σ.2) _
    (clampV_mem_top hr hr1 (k := k + 1) hk)

end Supports

abbrev levelAmb (j : ℕ) (hj : j ≤ n) :
    LTheory.SymPoincare (LTheory.asymptoticInvCat π (HSFormal.RoundSphere n)).inv
      (((facePair hr n j hj).N : ℕ) : ℤ) :=
  (symPoincareOf π (facePair hr n j hj).hBd (facePair hr n j hj).bdHom
    (facePair hr n j hj).bdHom_symm (levelPoincare hr n π j hj)).map
      (Cubical.asymptoticQuotInv π (HSFormal.RoundSphere n))

theorem mvStep_cube (hr1 : r ≤ 1) (𝕃 : LTheory.LowerLTheory) (k : ℕ) (hk : k + 2 ≤ n)
    {a b Y Y' : Set (HSFormal.RoundSphere n)} (ha : LTheory.IsClosedInv H a) (hb : LTheory.IsClosedInv H b)
    (hY : LTheory.IsClosedInv H Y) (hY' : LTheory.IsClosedInv H Y') (hsucc : Y' ⊆ a ∪ b) (hinter : a ∩ b ⊆ Y)
    (hYe : chartV '' cubeBdryV r (n - (k + 1)) ⊆ Y)
    (hY'e : chartV '' cubeBdryV r (n - (k + 2)) ⊆ Y')
    (hae : chartV '' cubeRestV r (n - (k + 2)) ⊆ a)
    (hbe : chartV '' cubeFaceV r (n - (k + 1)) ⊆ b) :
    𝕃.map (LTheory.supportIncl hinter) ((k + 4 : ℕ) : ℤ) (LTheory.mvBdry41 π 𝕃 ha hb ((k + 4 : ℕ) : ℤ)
      (𝕃.map (LTheory.supportIncl hsucc) (((k + 4 : ℕ) : ℤ) + 1) (𝕃.cls _ (((k + 4 : ℕ) : ℤ) + 1)
        (LTheory.Lconc.cls ((levelAmb hr n π (k + 2) hk).lift (SeqCut.supp_mapC π hY'
          ((labelsNear_bd hr hr1 n (k + 2) hk).mono hY'e))))))) =
      (-𝕃.bsign ((k + 4 : ℕ) : ℤ)) • 𝕃.cls _ ((k + 4 : ℕ) : ℤ) (LTheory.Lconc.cls
        ((levelAmb hr n π (k + 1) (by omega)).lift (SeqCut.supp_mapC π hY
          ((labelsNear_bd hr hr1 n (k + 1) (by omega)).mono hYe)))) :=
  (mvSeqCut hr n k hk).mvStep π 𝕃 (mvSeqCut_hψ hr n π k hk) (mvSeqCut_hR hr n π k hk) ha hb hY hY'
    hsucc hinter ((mvSeqCut_W_near hr n hr1 k hk).mono hY'e)
    ((mvSeqCut_WA_near hr n hr1 k hk).mono hae)
    ((mvSeqCut_Bd_near hr n hr1 k hk).mono (Set.inter_subset_inter hae hbe))
    ((mvSeqCut_WnA_near hr n hr1 k hk).mono hbe) (facePair hr n (k + 1) (by omega)).bdHom_symm
    (levelPoincare hr n π (k + 1) (by omega)) (fun i ↦ cubeFace_sigIso (mBox r (HSFormal.germMesh i)) k)
    (mvSeqCut_hl hr n k hk) (fun i σ τ ↦ cubeFace_sigIso_bdHom (mBox r (HSFormal.germMesh i)) k σ τ)
    ((labelsNear_bd hr hr1 n (k + 1) (by omega)).mono hYe)

end HSFormal.Cubical.BasedComplex.CubeGeom
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CubeExt
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical.BasedComplex

theorem CellInj.prod_comp_apply : (k : ℕ) → {C D E : Fin k → Cubical.BasedComplex} →
    (f : ∀ i, CellInj (D i) (E i)) → (g : ∀ i, CellInj (C i) (D i)) →
    (p : (BasedComplex.prodComplex k C).X) →
    (CellInj.prod k fun i ↦ (f i).comp (g i)).toFun p =
      (CellInj.prod k f).toFun ((CellInj.prod k g).toFun p)
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, f, g, ⟨p, p'⟩ => by
    change ((f 0).toFun ((g 0).toFun p), _) = ((f 0).toFun ((g 0).toFun p), _)
    rw [CellInj.prod_comp_apply k (fun i ↦ f i.succ) (fun i ↦ g i.succ) p']
    rfl

section Box

variable (M m : ℕ) [NeZero M] (h : m + 1 < M) {n : ℕ} (a : Fin n → Fin M)

theorem torus.boxRelInj_eq (p : (BasedComplex.cubeRel m n).X) :
    (BasedComplex.torus.boxRelInj M m h a).toFun p =
      (BasedComplex.torus.boxInj M m h a).toFun ((cubeRelInj m n).toFun p) :=
  CellInj.prod_comp_apply n _ _ p

def boxSigInj : CellInj (cubeCP.bdry m n) (BasedComplex.torusCP M n) :=
  ((BasedComplex.torus.boxInj M m h a).tensor (CellInj.id BasedComplex.CPcell)).comp (CellInj.subtype _ _)

theorem boxSigInj_apply (y : (cubeCP.bdry m n).X) :
    (boxSigInj M m h a).toFun y = ((BasedComplex.torus.boxInj M m h a).toFun y.1.1, y.1.2) := rfl

theorem boxSig_range_iff (σ : (BasedComplex.torusCP M n).X) :
    (BasedComplex.torusCP.WA M n a (fun _ ↦ m + 1) σ ∧ BasedComplex.torusCP.WB M n a (fun _ ↦ m + 1) σ) ↔
      ∃ y, (boxSigInj M m h a).toFun y = σ := by
  obtain ⟨τ, c⟩ := σ
  constructor
  · rintro ⟨hO, hI⟩
    obtain ⟨x, hx⟩ := (BasedComplex.torus.boxInj_range_iff M m h a τ).mpr hI
    have hb : BasedComplex.cube.Bdry (m + 1) x := by
      by_contra hb
      obtain ⟨p, rfl⟩ := (BasedComplex.cube.not_bdry_iff m n x).mp hb
      exact (BasedComplex.torus.boxRelInj_range_iff M m h a τ).mp ⟨p, (BasedComplex.torus.boxRelInj_eq M m h a p).trans hx⟩
        hO
    exact ⟨⟨(x, c), hb⟩, Prod.ext hx rfl⟩
  · rintro ⟨⟨⟨x, c'⟩, hb⟩, hy⟩
    rw [boxSigInj_apply] at hy
    obtain ⟨h₁, -⟩ := Prod.mk.inj hy
    subst h₁
    refine ⟨?_, (BasedComplex.torus.boxInj_range_iff M m h a _).mp ⟨x, rfl⟩⟩
    by_contra hO
    obtain ⟨p, hp⟩ := (BasedComplex.torus.boxRelInj_range_iff M m h a _).mpr hO
    rw [BasedComplex.torus.boxRelInj_eq] at hp
    exact (BasedComplex.cube.not_bdry_iff m n x).mpr ⟨p, (BasedComplex.torus.boxInj M m h a).inj hp⟩ hb

variable [DecidablePred (BasedComplex.torusCP.WA M n a fun _ ↦ m + 1)]
  [DecidablePred (BasedComplex.torusCP.WB M n a fun _ ↦ m + 1)]

def boxSigIso : CellIso (cubeCP.bdry m n)
    ((BasedComplex.torusCP M n).restrict
      (fun σ ↦ BasedComplex.torusCP.WA M n a (fun _ ↦ m + 1) σ ∧ BasedComplex.torusCP.WB M n a (fun _ ↦ m + 1) σ)
      ((BasedComplex.torusCP.isSub_WA M n a _).and (BasedComplex.torusCP.isSub_WB M n a _ fun _ ↦ h)).isLocallyClosed) :=
  (boxSigInj M m h a).toIso _ _ (boxSig_range_iff M m h a)

theorem boxSigIso_apply (y : (cubeCP.bdry m n).X) :
    ((boxSigIso M m h a).toEquiv y).1 = ((BasedComplex.torus.boxInj M m h a).toFun y.1.1, y.1.2) := rfl

end Box

namespace CubeGeom

open Filter Matrix Metric Topology HSFormal.RoundSphere HSFormal.LTheory CategoryTheory
open scoped ENNReal
open ControlledSeq

variable {r : ℝ} (hr : 0 < r) (n : ℕ)

theorem facePt_full {M : ℕ} [NeZero M] (hM : 2 ≤ M) (x : (BasedComplex.cube (mBox r M + 1) n).X) :
    facePt r M n n x = BasedComplex.prodLabel n (arcs hr hM n) x := by
  funext t
  have e := prodLabel_arcLabel_eq hr hM le_rfl x t
  rw [e]
  congr 1
  exact Fin.ext (by simp)

theorem center_boxInj {M : ℕ} [NeZero M] (hM : 2 ≤ M) (x : (BasedComplex.cube (mBox r M + 1) n).X) :
    BasedComplex.torus.center 16 M n ((BasedComplex.torus.boxInj M (mBox r M) (mBox_lt hr hM) fun _ ↦ aBox r M).toFun x) =
      facePt r M n n x :=
  (BasedComplex.torus.prodLabel_boxInj 16 M (mBox r M) (mBox_lt hr hM) n _ x).symm.trans
    (facePt_full hr n hM x).symm

abbrev germDual : BasedComplex.IsControlledDuality (fun i ↦ BasedComplex.torusCP.duality (HSFormal.germMesh i) n)
    fun i σ ↦ (ContinuousMap.id (HSFormal.RoundSphere n)) (HSFormal.germCollapse n (BasedComplex.torus.center 16 (HSFormal.germMesh i) n σ.1)) :=
  germ_isControlledDuality n (ContinuousMap.id _)

variable (r) in

abbrev boxA (i : ℕ) : Fin n → Fin (HSFormal.germMesh i) := fun _ ↦ aBox r (HSFormal.germMesh i)

open Classical in

def extSeqCut : SeqCut (HSFormal.RoundSphere n) where
  W := (germDual n).seq
  N := n + 3
  hW i := BasedComplex.torusCP.dimLE (HSFormal.germMesh i) n
  ψ := (germDual n).symDuality.hom
  hψ := (germDual n).symDuality.symm
  SA i := BasedComplex.torusCP.WA (HSFormal.germMesh i) n (boxA r n i) fun _ ↦ mBox r (HSFormal.germMesh i) + 1
  SB i := BasedComplex.torusCP.WB (HSFormal.germMesh i) n (boxA r n i) fun _ ↦ mBox r (HSFormal.germMesh i) + 1
  hA _ := BasedComplex.torusCP.isSub_WA _ n _ _
  hB i := BasedComplex.torusCP.isSub_WB _ n _ _ fun _ ↦ mBox_lt hr (two_le_germMesh i)
  cover _ σ := BasedComplex.torus.offBox_or_inBox _ n _ _ σ.1
  loc i σ τ h hτ := (BasedComplex.torusCP.boxCut_local (two_le_germMesh i)
    (fun _ ↦ mBox_lt hr (two_le_germMesh i)) σ τ h).1 hτ
  loc' i σ τ h hτ := (BasedComplex.torusCP.boxCut_local (two_le_germMesh i)
    (fun _ ↦ mBox_lt hr (two_le_germMesh i)) σ τ h).2 hτ
  hSig i σ hA hB := by
    obtain ⟨y, hy⟩ := (boxSig_range_iff (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i))
      (mBox_lt hr (two_le_germMesh i)) (boxA r n i) σ).mp ⟨hA, hB⟩
    rw [← hy, (boxSigInj _ _ _ _).deg_eq]
    exact cubeCP.dimLE_bdry _ n y

variable {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H (HSFormal.RoundSphere n)] [@IsIsometricSMul H (HSFormal.RoundSphere n) _
    (@SemigroupAction.toSMul _ _ _ MulAction.toSemigroupAction)]

theorem extSeqCut_hψ :
    LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π (extSeqCut hr n).hW (extSeqCut hr n).ψ) :=
  BasedComplex.ControlledSeq.isKarEquiv_dualityMap π _ (germDual n).symDuality.toHtpyEquiv

open Classical in

def extSeqCut_ladderEquiv :
    BasedComplex.ControlledSeq.HtpyEquiv ((extSeqCut hr n).WB.dual ((extSeqCut hr n).N + 1)
      (extSeqCut hr n).hWB) (extSeqCut hr n).WnA :=
  BasedComplex.ControlledSeq.HtpyEquiv.ofPropLE (fun i ↦ (cubeCP.symAbsDualityLoc (mBox r (HSFormal.germMesh i)) n).transport
      (BasedComplex.torusCP.boxIso (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i)) (mBox_lt hr (two_le_germMesh i))
        (boxA r n i) (BasedComplex.torusCP.isSub_WB _ n _ _ fun _ ↦ mBox_lt hr (two_le_germMesh i)).isLocallyClosed)
      (BasedComplex.torusCP.boxRelIso (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i)) (mBox_lt hr (two_le_germMesh i))
        (boxA r n i) (BasedComplex.torusCP.isSub_WA _ n _ _).isLocallyClosed_compl)
      ((BasedComplex.torusCP.dimLE (HSFormal.germMesh i) n).restrict _ _))
    (ucont_germCollapse n)
    (a := fun i (q : {σ : (BasedComplex.torusCP (HSFormal.germMesh i) n).X //
      BasedComplex.torusCP.WB (HSFormal.germMesh i) n (boxA r n i) (fun _ ↦ mBox r (HSFormal.germMesh i) + 1) σ}) ↦
        BasedComplex.torus.center 16 (HSFormal.germMesh i) n q.1.1)
    (b := fun i (q : {σ : (BasedComplex.torusCP (HSFormal.germMesh i) n).X //
      ¬BasedComplex.torusCP.WA (HSFormal.germMesh i) n (boxA r n i) (fun _ ↦ mBox r (HSFormal.germMesh i) + 1) σ}) ↦
        BasedComplex.torus.center 16 (HSFormal.germMesh i) n q.1.1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (tendsto_halfMesh) (tendsto_ofReal_mesh 16 tendsto_germMesh)
    fun i ↦ (cubeCP.symAbsDualityLoc_propLE 16 (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i))
      (mBox_lt hr (two_le_germMesh i)) n (boxA r n i)).transport
      (BasedComplex.torusCP.boxIso (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i)) (mBox_lt hr (two_le_germMesh i))
        (boxA r n i) (BasedComplex.torusCP.isSub_WB _ n _ _ fun _ ↦ mBox_lt hr (two_le_germMesh i)).isLocallyClosed)
      (BasedComplex.torusCP.boxRelIso (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i)) (mBox_lt hr (two_le_germMesh i))
        (boxA r n i) (BasedComplex.torusCP.isSub_WA _ n _ _).isLocallyClosed_compl)
      ((BasedComplex.torusCP.dimLE (HSFormal.germMesh i) n).restrict _ _)
      (fun x ↦ (BasedComplex.torus.prodLabel_boxInj 16 (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i))
        (mBox_lt hr (two_le_germMesh i)) n (boxA r n i) x.1).symm)
      (fun x ↦ prodLabel_cellInj n _ _ x.1)

open Classical in
theorem extSeqCut_hR :
    LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (ControlledSeq.dualityMap π (extSeqCut hr n).hWB (extSeqCut hr n).ladderR) := by
  have h := BasedComplex.ControlledSeq.isKarEquiv_dualityMap π (extSeqCut hr n).hWB (extSeqCut_ladderEquiv hr n)
  have e : ∀ i, ((extSeqCut_ladderEquiv hr n).hom.f i).f = ((extSeqCut hr n).ladderR.f i).f :=
    fun i ↦ by
      ext ρ σ
      obtain ⟨x, rfl⟩ := (BasedComplex.torusCP.boxRelIso (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i))
        (mBox_lt hr (two_le_germMesh i)) (boxA r n i)
        (BasedComplex.torusCP.isSub_WA _ n _ _).isLocallyClosed_compl).toEquiv.surjective ρ
      obtain ⟨y, rfl⟩ := (BasedComplex.torusCP.boxIso (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i))
        (mBox_lt hr (two_le_germMesh i)) (boxA r n i)
        (BasedComplex.torusCP.isSub_WB _ n _ _ fun _ ↦ mBox_lt hr (two_le_germMesh i)).isLocallyClosed).toEquiv.surjective σ
      refine (BasedComplex.HtpyEquiv.transport_hom_f_apply _ _ _ _ x y).trans ?_
      rw [cubeCP.symAbsDualityLoc_hom_f]
      exact (BasedComplex.torusCP.boxCut_ladderRight_apply _ _ _ _ ((extSeqCut hr n).loc i) x y).symm
  rwa [BasedComplex.ControlledSeq.dualityMap_congr π _ e] at h

abbrev extSig (i : ℕ) :=
  open Classical in
  boxSigIso (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i)) (mBox_lt hr (two_le_germMesh i)) (boxA r n i)

open Classical in

theorem extSeqCut_hl (i : ℕ) (σ : ((extSeqCut hr n).Sig.C i).X) :
    (facePair hr n n le_rfl).Bd.label i ((extSig hr n i).symm.toEquiv σ) =
      (extSeqCut hr n).W.label i σ.1 := by
  obtain ⟨y, rfl⟩ := (extSig hr n i).toEquiv.surjective σ
  rw [CellIso.symm_apply_apply]
  change cubeLabel r (HSFormal.germMesh i) n n y.1.1 = HSFormal.germCollapse n (BasedComplex.torus.center 16 (HSFormal.germMesh i) n
    ((BasedComplex.torus.boxInj (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i)) (mBox_lt hr (two_le_germMesh i))
      (boxA r n i)).toFun y.1.1))
  rw [center_boxInj hr n (two_le_germMesh i)]
  rfl

open Classical in

theorem extSeqCut_hmatch (i : ℕ) (σ τ : ((extSeqCut hr n).Sig.C i).X) :
    ((facePair hr n n le_rfl).bdHom.f i).f ((extSig hr n i).symm.toEquiv σ)
      ((extSig hr n i).symm.toEquiv τ) = ((extSeqCut hr n).bdB i).f σ τ := by
  obtain ⟨y, rfl⟩ := (extSig hr n i).toEquiv.surjective σ
  obtain ⟨y', rfl⟩ := (extSig hr n i).toEquiv.surjective τ
  rw [CellIso.symm_apply_apply, CellIso.symm_apply_apply, SeqPair.bdHom_f]
  have hB := (BasedComplex.torusCP.isSub_WB (HSFormal.germMesh i) n (boxA r n i) (fun _ ↦ mBox r (HSFormal.germMesh i) + 1)
    fun _ ↦ mBox_lt hr (two_le_germMesh i)).isLocallyClosed
  have h1 := congr_fun (congr_fun (defect_submatrix (BasedComplex.torusCP.boxIso (HSFormal.germMesh i)
    (mBox r (HSFormal.germMesh i)) (mBox_lt hr (two_le_germMesh i)) (boxA r n i) hB)
    (cubeTop_dimLE _ n) ((BasedComplex.torusCP.dimLE (HSFormal.germMesh i) n).restrict _ hB)
    (cutTop (BasedComplex.torusCP.dimLE (HSFormal.germMesh i) n) (BasedComplex.torusCP.duality (HSFormal.germMesh i) n).hom
      (BasedComplex.torusCP.WB (HSFormal.germMesh i) n (boxA r n i) fun _ ↦ mBox r (HSFormal.germMesh i) + 1))) y.1) y'.1
  have h2 : (cutTop (BasedComplex.torusCP.dimLE (HSFormal.germMesh i) n) (BasedComplex.torusCP.duality (HSFormal.germMesh i) n).hom
      (BasedComplex.torusCP.WB (HSFormal.germMesh i) n (boxA r n i) fun _ ↦ mBox r (HSFormal.germMesh i) + 1)).submatrix
      (BasedComplex.torusCP.boxIso (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i)) (mBox_lt hr (two_le_germMesh i))
        (boxA r n i) hB).toEquiv
      (BasedComplex.torusCP.boxIso (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i)) (mBox_lt hr (two_le_germMesh i))
        (boxA r n i) hB).toEquiv = cubeTop (mBox r (HSFormal.germMesh i)) n := by
    ext p q
    exact BasedComplex.torusCP.cutTop_boxIso _ _ _ _ hB p q
  rw [h2, submatrix_apply] at h1
  exact h1

theorem _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Cubical.BasedComplex.ControlledSeq.labelsNear_of_eventually_mem
    {X : Type} [PseudoEMetricSpace X] {A : BasedComplex.ControlledSeq X} {S : Set X}
    (h : ∀ᶠ i in atTop, ∀ σ, A.label i σ ∈ S) : A.LabelsNear S :=
  tendsto_const_nhds.congr' (by
    filter_upwards [h] with i hi
    exact (le_antisymm (iSup_le fun σ ↦ (infEDist_zero_of_mem (hi σ)).le) (zero_le)).symm)

section Supports

variable (hr1 : r ≤ 1)

include hr1

theorem extSeqCut_WA_near :
    (extSeqCut hr n).WA.LabelsNear {z | ∀ v, chartV v = z → r ≤ ‖v‖} :=
  labelsNear_of_eventually_mem (by
    filter_upwards [germCollapse_center_offBox hr hr1 n] with i hi σ
    exact hi σ.1.1 σ.2)

open Classical in
theorem extSeqCut_Bd_near :
    (extSeqCut hr n).Apair.Bd.LabelsNear (chartV '' cubeBdryV r (n - n)) :=
  labelsNear_of_face hr hr1 n (A := (extSeqCut hr n).Apair.Bd) (j := n)
    (fun i x ↦ ((extSig hr n i).symm.toEquiv ⟨x.1.1, x.1.2, x.2⟩).1.1)
    (fun i x ↦ (extSeqCut_hl hr n i ⟨x.1.1, x.1.2, x.2⟩).symm)
    (fun i y ↦ BasedComplex.cube.Bdry (mBox r (HSFormal.germMesh i) + 1) y)
    (fun i x ↦ ((extSig hr n i).symm.toEquiv ⟨x.1.1, x.1.2, x.2⟩).2) _
    (clampV_mem_bdry hr hr1 le_rfl)

open Classical in
theorem extSeqCut_WnA_near :
    (extSeqCut hr n).WnA.LabelsNear (chartV '' cubeFaceV r (n - n)) := by
  refine labelsNear_of_face hr hr1 n (A := (extSeqCut hr n).WnA) (j := n)
    (fun i σ ↦ ((BasedComplex.torusCP.boxIso (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i))
      (mBox_lt hr (two_le_germMesh i)) (boxA r n i)
      ((extSeqCut hr n).hB i).isLocallyClosed).symm.toEquiv
        ⟨σ.1, ((extSeqCut hr n).cover i σ.1).resolve_left σ.2⟩).1) (fun i σ ↦ ?_)
    (fun _ _ ↦ True) (fun _ _ ↦ trivial) _ ?_
  · set w : {σ : (BasedComplex.torusCP (HSFormal.germMesh i) n).X //
        BasedComplex.torusCP.WB (HSFormal.germMesh i) n (boxA r n i) (fun _ ↦ mBox r (HSFormal.germMesh i) + 1) σ} :=
      ⟨σ.1, ((extSeqCut hr n).cover i σ.1).resolve_left σ.2⟩
    have hw := (BasedComplex.torusCP.boxIso (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i))
      (mBox_lt hr (two_le_germMesh i)) (boxA r n i)
      ((extSeqCut hr n).hB i).isLocallyClosed).apply_symm_apply w
    have hσ : σ.1.1 = (BasedComplex.torus.boxInj (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i))
        (mBox_lt hr (two_le_germMesh i)) (boxA r n i)).toFun
        ((BasedComplex.torusCP.boxIso (HSFormal.germMesh i) (mBox r (HSFormal.germMesh i))
          (mBox_lt hr (two_le_germMesh i)) (boxA r n i)
          ((extSeqCut hr n).hB i).isLocallyClosed).symm.toEquiv w).1 := by
      have := congrArg (fun q ↦ q.1.1) hw
      exact this.symm
    change HSFormal.germCollapse n (BasedComplex.torus.center 16 (HSFormal.germMesh i) n σ.1.1) = _
    rw [hσ, center_boxInj hr n (two_le_germMesh i)]
    rfl
  · filter_upwards [clampV_mem_face hr hr1 (le_refl n)] with i hi x _
    exact hi x

end Supports

theorem extStep_cube (hr1 : r ≤ 1) (𝕃 : LTheory.LowerLTheory) {A B Z Y : Set (HSFormal.RoundSphere n)}
    (hA : LTheory.IsClosedInv H A) (hB : LTheory.IsClosedInv H B) (hZ : LTheory.IsClosedInv H Z) (hY : LTheory.IsClosedInv H Y)
    (hcover : A ∪ B = Set.univ) (hZA : Z ⊆ A) (hZB : Disjoint Z B) (htop : A ∩ B ⊆ Y)
    (hAe : {z | ∀ v, chartV v = z → r ≤ ‖v‖} ⊆ A) (hBe : chartV '' cubeFaceV r (n - n) ⊆ B)
    (hABe : chartV '' cubeBdryV r (n - n) ⊆ A ∩ B) (hYe : chartV '' cubeBdryV r (n - n) ⊆ Y) :
    𝕃.map (LTheory.supportIncl htop) ((n + 3 : ℕ) : ℤ) (LTheory.cutBdry 𝕃 hA hB hZ hcover hZA hZB ((n + 3 : ℕ) : ℤ)
      (𝕃.cls _ (((n + 3 : ℕ) : ℤ) + 1) (LTheory.Lconc.cls
        (((germDual n).toAsymptotic π).map (LTheory.supportKaroubiFiltration π Z).proj)))) =
      (-𝕃.bsign ((n + 3 : ℕ) : ℤ)) • 𝕃.cls _ ((n + 3 : ℕ) : ℤ) (LTheory.Lconc.cls
        ((levelAmb hr n π n le_rfl).lift (SeqCut.supp_mapC π hY
          ((labelsNear_bd hr hr1 n n le_rfl).mono hYe)))) :=
  (extSeqCut hr n).extStep π 𝕃 (extSeqCut_hψ hr n π) (extSeqCut_hR hr n π) hA hB hZ hY hcover
    hZA hZB htop ((extSeqCut_WA_near hr n hr1).mono hAe)
    ((extSeqCut_Bd_near hr n hr1).mono hABe) ((extSeqCut_WnA_near hr n hr1).mono hBe)
    (facePair hr n n le_rfl).bdHom_symm (levelPoincare hr n π n le_rfl)
    (fun i ↦ (extSig hr n i).symm) (extSeqCut_hl hr n) (extSeqCut_hmatch hr n)
    ((labelsNear_bd hr hr1 n n le_rfl).mono hYe)

end CubeGeom

end HSFormal.Cubical.BasedComplex
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CubeEnd
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.LTheory

open CategoryTheory HSFormal.Compression

theorem SymPoincare.isometric_proj_of_split {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ}
    (P Q : LTheory.SymPoincare A.inv N) (hP : P.p = 𝟙 _) (hQ : Q.p = 𝟙 _) (t : P.C ⟶ Q.C)
    (i : Q.C ⟶ P.C) (hit : i ≫ t = 𝟙 _) (hc : ∀ r, LTheory.FactorsThrough F.U (𝟙 _ - t.f r ≫ i.f r))
    (hφ : Compression.dualHom A.inv N t ≫ P.φ ≫ t = Q.φ) :
    LTheory.SymPoincare.Isometric (P.map F.proj) (Q.map F.proj) := by
  refine ⟨⟨F.proj.mapH t, F.proj.mapH i, ?_, ?_, Homotopy.ofEq ?_, Homotopy.ofEq ?_,
    Homotopy.ofEq ?_⟩⟩
  · simp [hP, hQ]
  · simp [hP, hQ]
  · ext r
    simp only [LTheory.SymPoincare.map_p, hP, LTheory.InvFunctor.mapH, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f, HomologicalComplex.id_f]
    change F.proj.F.map (t.f r) ≫ F.proj.F.map (i.f r) = F.proj.F.map (𝟙 (P.C.X r))
    rw [← CategoryTheory.Functor.map_comp]
    exact ((F.proj_map_eq_iff _ _).mpr (by
      have := (hc r).neg
      rwa [neg_sub] at this))
  · rw [LTheory.SymPoincare.map_p, hQ, LTheory.InvFunctor.mapH, LTheory.InvFunctor.mapH, ← CategoryTheory.Functor.map_comp,
      hit]
  · ext r
    have h := congrArg (fun g ↦ F.proj.F.map (HomologicalComplex.Hom.f g r)) hφ
    simp only [HomologicalComplex.comp_f, CategoryTheory.Functor.map_comp] at h
    refine Eq.trans ?_ h
    change F.quot.inv.star (F.proj.F.map (t.f (N - r))) ≫ F.proj.F.map (P.φ.f r) ≫
      F.proj.F.map (t.f r) = _
    rw [← F.proj.map_star]
    rfl

theorem SymPoincare.lift_p_eq_id {A : LTheory.InvCat} {U : ObjectProperty A} [LTheory.IsAdditiveSub U] {N : ℤ}
    (P : LTheory.SymPoincare A.inv N) (h : ∀ r, U (P.C.X r)) (hp : P.p = 𝟙 _) : (P.lift h).p = 𝟙 _ := by
  ext r
  change P.p.f r = 𝟙 _
  rw [hp]
  rfl

end HSFormal.LTheory

namespace HSFormal.Cubical.BasedComplex

open Filter Matrix Metric Topology HSFormal.RoundSphere HSFormal.LTheory CategoryTheory HSFormal.Compression
open scoped ENNReal

section Bdry1

variable (m : ℕ)

theorem bdry1_deg (y : (cubeCP.bdry m 1).X) : (cubeCP.bdry m 1).deg y = 2 * (y.1.2 : ℕ) := by
  obtain ⟨⟨⟨x₀, ⟨⟩⟩, c⟩, ⟨t, ht⟩⟩ := y
  obtain rfl : t = 0 := Subsingleton.elim _ _
  rcases ht with h | h <;>
  · change x₀ = _ at h
    subst h
    change 0 + (BasedComplex.cube (m + 1) 0).deg () + 2 * (c : ℕ) = 2 * (c : ℕ)
    rw [show (BasedComplex.cube (m + 1) 0).deg () = 0 from rfl]
    simp

theorem bdry1_d : (cubeCP.bdry m 1).d = 0 := by
  ext y y'
  by_contra h
  have := (cubeCP.bdry m 1).d_deg y y' h
  rw [bdry1_deg, bdry1_deg] at this
  omega

def bdry1Pt (c : BasedComplex.CPcell.X) : (cubeCP.bdry m 1).X :=
  ⟨((.inl (Fin.last (m + 1)), ()), c), ⟨0, Or.inr rfl⟩⟩

theorem bdry1Pt_inj {c c' : BasedComplex.CPcell.X} (h : bdry1Pt m c = bdry1Pt m c') : c = c' :=
  (Prod.mk.inj (congrArg Subtype.val h)).2

def bdry1Incl : BasedComplex.Hom BasedComplex.CPcell (cubeCP.bdry m 1) where
  f := Matrix.of fun y c ↦ if y = bdry1Pt m c then 1 else 0
  deg0 y c h := by
    have hy : y = bdry1Pt m c := by by_contra h'; exact h (by simp [h'])
    subst hy
    rw [bdry1_deg]
    simp [bdry1Pt]
  comm := by rw [bdry1_d]; simp

def bdry1Proj : BasedComplex.Hom (cubeCP.bdry m 1) BasedComplex.CPcell where
  f := Matrix.of fun c y ↦ if y = bdry1Pt m c then 1 else 0
  deg0 c y h := by
    have hy : y = bdry1Pt m c := by by_contra h'; exact h (by simp [h'])
    subst hy
    rw [bdry1_deg]
    simp [bdry1Pt]
  comm := by rw [bdry1_d]; simp

theorem bdry1Proj_mul_incl : (bdry1Proj m).f * (bdry1Incl m).f = 1 := by
  ext c c'
  rw [mul_apply, Finset.sum_eq_single (bdry1Pt m c)]
  · by_cases h : c = c'
    · subst h; simp [bdry1Proj, bdry1Incl]
    · have hne : bdry1Pt m c ≠ bdry1Pt m c' := fun h' ↦ h (bdry1Pt_inj m h')
      simp [bdry1Proj, bdry1Incl, one_apply_ne h, hne]
  · intro y _ hy
    simp [bdry1Proj, hy]
  · simp

theorem one_sub_incl_mul_proj_apply (y y' : (cubeCP.bdry m 1).X) :
    ((1 : Matrix (cubeCP.bdry m 1).X (cubeCP.bdry m 1).X ℚ) - (bdry1Incl m).f * (bdry1Proj m).f) y y' =
      if y = y' ∧ y.1.1.1 ≠ .inl (Fin.last (m + 1)) then 1 else 0 := by
  rw [Matrix.sub_apply, mul_apply]
  by_cases hP : y.1.1.1 = .inl (Fin.last (m + 1))
  · have hy : y = bdry1Pt m y.1.2 := by
      obtain ⟨⟨⟨x₀, ⟨⟩⟩, c⟩, hb⟩ := y
      change x₀ = _ at hP
      subst hP
      rfl
    rw [Finset.sum_eq_single y.1.2]
    · simp only [bdry1Incl, bdry1Proj, of_apply]
      by_cases hyy : y = y'
      · subst hyy
        simp [hP, ← hy]
      · simp [one_apply_ne hyy, hyy, ← hy, Ne.symm hyy]
    · intro c _ hc
      simp only [bdry1Incl, of_apply]
      rw [if_neg (fun h ↦ hc ((bdry1Pt_inj m (hy.symm.trans h)).symm)), zero_mul]
    · simp
  · rw [Finset.sum_eq_zero fun c _ ↦ by
      simp only [bdry1Incl, of_apply]
      rw [if_neg (fun h ↦ hP (by rw [h]; rfl)), zero_mul]]
    by_cases hyy : y = y'
    · subst hyy; simp [hP]
    · simp [one_apply_ne hyy, hyy]

theorem bdry1_bdHom_pt (c c' : BasedComplex.CPcell.X) :
    defect ((BasedComplex.cube (m + 1) 1).tensor BasedComplex.CPcell) (1 + 3 + 1) (cubeTop_dimLE m 1) (cubeTop m 1)
      (bdry1Pt m c).1 (bdry1Pt m c').1 = BasedComplex.CPcell.φ.f c c' :=
  defect_cubeTop_one_last m c c'

theorem bdry1_neg_end {y : (cubeCP.bdry m 1).X} (h : y.1.1.1 ≠ .inl (Fin.last (m + 1))) :
    y.1.1 = (.inl 0, ()) := by
  obtain ⟨⟨⟨x₀, ⟨⟩⟩, c⟩, ⟨t, ht⟩⟩ := y
  obtain rfl : t = 0 := Subsingleton.elim _ _
  rcases ht with h' | h'
  · change x₀ = _ at h'
    subst h'
    rfl
  · exact absurd h' h

theorem bdry1Proj_conj (M : Matrix (cubeCP.bdry m 1).X (cubeCP.bdry m 1).X ℚ) (c c' : BasedComplex.CPcell.X) :
    ((bdry1Proj m).f * M * ((bdry1Proj m).f)ᵀ) c c' = M (bdry1Pt m c) (bdry1Pt m c') := by
  rw [mul_apply, Finset.sum_eq_single (bdry1Pt m c')]
  · rw [transpose_apply, mul_apply, Finset.sum_eq_single (bdry1Pt m c)]
    · simp [bdry1Proj]
    · intro y _ hy; simp [bdry1Proj, hy]
    · simp
  · intro y _ hy; simp [bdry1Proj, hy]
  · simp

end Bdry1

namespace CubeGeom

open ControlledSeq

variable {r : ℝ} (hr : 0 < r) (n : ℕ) (h1 : 1 ≤ n)

variable (r) in

def endLabel (i : ℕ) : HSFormal.RoundSphere n := cubeLabel r (HSFormal.germMesh i) n 1 (.inl (Fin.last _), ())

def endIncl : BasedComplex.ControlledSeq.Hom (cpConst (endLabel r n)) (facePair hr n 1 h1).Bd where
  f i := bdry1Incl (mBox r (HSFormal.germMesh i))
  tendsto := tendsto_zero_of_forall_eq_zero fun i ↦ le_antisymm (prop_le_iff.mpr fun y c h ↦ by
    have hy : y = bdry1Pt _ c := by
      by_contra h'
      exact h (if_neg h')
    subst hy
    change edist (endLabel r n i) (endLabel r n i) ≤ 0
    rw [edist_self]) bot_le

def endProj : BasedComplex.ControlledSeq.Hom (facePair hr n 1 h1).Bd (cpConst (endLabel r n)) where
  f i := bdry1Proj (mBox r (HSFormal.germMesh i))
  tendsto := tendsto_zero_of_forall_eq_zero fun i ↦ le_antisymm (prop_le_iff.mpr fun c y h ↦ by
    have hy : y = bdry1Pt _ c := by
      by_contra h'
      exact h (if_neg h')
    subst hy
    change edist (endLabel r n i) (endLabel r n i) ≤ 0
    rw [edist_self]) bot_le

theorem endProj_comp_incl :
    (endProj hr n h1).comp (endIncl hr n h1) = BasedComplex.ControlledSeq.Hom.id _ :=
  ControlledSeq.Hom.ext_f fun _ ↦ Cubical.BasedComplex.Hom.ext (bdry1Proj_mul_incl _)

variable {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H (HSFormal.RoundSphere n)] [@IsIsometricSMul H (HSFormal.RoundSphere n) _
    (@SemigroupAction.toSMul _ _ _ MulAction.toSemigroupAction)]

theorem end_dual_eq :
    Compression.dualHom (Cubical.asymptoticObjInvolution π (HSFormal.RoundSphere n)) (((facePair hr n 1 h1).N : ℕ) : ℤ)
      ((endProj hr n h1).toComplex π) ≫
      ControlledSeq.dualityMap π (facePair hr n 1 h1).hBd (facePair hr n 1 h1).bdHom ≫
        (endProj hr n h1).toComplex π =
    ControlledSeq.dualityMap π (cpConst_dimLE (endLabel r n)) (cpConstDuality (endLabel r n)).hom := by
  rw [dualityMap_comp_toComplex, dualHom_toComplex_comp_dualityMap π (facePair hr n 1 h1).hBd
    (cpConst_dimLE _)]
  refine dualityMap_congr π _ fun i ↦ ?_
  ext c c'
  change ((bdry1Proj (mBox r (HSFormal.germMesh i))).f *
    (@id (Matrix (cubeCP.bdry (mBox r (HSFormal.germMesh i)) 1).X (cubeCP.bdry (mBox r (HSFormal.germMesh i)) 1).X ℚ)
      ((facePair hr n 1 h1).bdHom.f i).f) *
    ((bdry1Proj (mBox r (HSFormal.germMesh i))).f)ᵀ) c c' = BasedComplex.CPcell.φ.f c c'
  exact (bdry1Proj_conj _ _ c c').trans (bdry1_bdHom_pt _ c c')

section Supports

variable (hr1 : r ≤ 1)

include hr hr1 h1

theorem endLabel_near {P : Set (HSFormal.RoundSphere n)} (hPe : chartV '' cubeEndV r r ⊆ P) :
    (cpConst (endLabel r n)).LabelsNear P :=
  (labelsNear_of_face hr hr1 n (A := cpConst (endLabel r n)) (j := 1)
    (fun _ _ ↦ (.inl (Fin.last _), ())) (fun _ _ ↦ rfl)
    (fun _ x ↦ x = (.inl (Fin.last _), ())) (fun _ _ ↦ rfl) (cubeEndV r r) (by
      filter_upwards [clampV_mem_end hr hr1 h1] with i hi x hx
      subst hx
      exact hi.1)).mono hPe

theorem endQ_tendsto {Q : Set (HSFormal.RoundSphere n)} (hQe : chartV '' cubeEndV r (-r) ⊆ Q) :
    Tendsto (fun i ↦ infEDist (cubeLabel r (HSFormal.germMesh i) n 1 (.inl 0, ())) Q) atTop (𝓝 0) :=
  tendsto_zero_of_le (tendsto_cubeLabel hr hr1 n 1 (fun _ x ↦ x = (.inl 0, ())) (cubeEndV r (-r))
    (by
      filter_upwards [clampV_mem_end hr hr1 h1] with i hi x hx
      subst hx
      exact hi.2)) fun i ↦ (infEDist_anti hQe).trans
    (le_iSup₂_of_le (f := fun x (_ : x = ((.inl 0, ()) : (BasedComplex.cube (mBox r (HSFormal.germMesh i) + 1) 1).X)) ↦
      infEDist (cubeLabel r (HSFormal.germMesh i) n 1 x) (chartV '' cubeEndV r (-r))) (.inl 0, ()) rfl le_rfl)

end Supports

theorem endStep (hr1 : r ≤ 1) (𝕃 : LTheory.LowerLTheory) {P Q Y₀ : Set (HSFormal.RoundSphere n)}
    (hP : LTheory.IsClosedInv H P) (hQ : LTheory.IsClosedInv H Q) (hY₀ : LTheory.IsClosedInv H Y₀) (PY : P ⊆ Y₀)
    (QY : Q ⊆ Y₀) (YPQ : Y₀ ⊆ P ∪ Q) (PQ : Disjoint P Q)
    (hYe : chartV '' cubeBdryV r (n - 1) ⊆ Y₀) (hPe : chartV '' cubeEndV r r ⊆ P)
    (hQe : chartV '' cubeEndV r (-r) ⊆ Q) :
    𝕃.map (LTheory.supportKaroubiFiltration π P).incl 4 (LTheory.projSep 𝕃 hP hQ PY QY YPQ PQ 4
      (𝕃.cls _ 4 (LTheory.Lconc.cls (A := (LTheory.supportKaroubiFiltration π Y₀).sub) (N := 4)
        ((levelAmb hr n π 1 h1).lift (SeqCut.supp_mapC π hY₀
          ((labelsNear_bd hr hr1 n 1 h1).mono hYe)))))) =
      𝕃.cls _ 4 (LTheory.Lconc.cls ((cpConstDuality (endLabel r n)).symPoincare π)) := by
  have hnP := endLabel_near hr n h1 hr1 hPe
  have hCP : ∀ r', (LTheory.supportKaroubiFiltration π Y₀).U
      (((cpConstDuality (endLabel r n)).symPoincare π).C.X r') :=
    SeqCut.supp_mapC π hY₀ (hnP.mono PY)
  have hL0 : ∀ r', (LTheory.supportKaroubiFiltration π Y₀).U ((levelAmb hr n π 1 h1).C.X r') :=
    SeqCut.supp_mapC π hY₀ ((labelsNear_bd hr hr1 n 1 h1).mono hYe)
  set P' : LTheory.SymPoincare (LTheory.supportKaroubiFiltration π Y₀).sub.inv 4 :=
    (levelAmb hr n π 1 h1).lift hL0 with hP'def
  let Q' : LTheory.SymPoincare (LTheory.supportKaroubiFiltration π Y₀).sub.inv 4 :=
    ((cpConstDuality (endLabel r n)).symPoincare π).lift hCP
  let t : P'.C ⟶ Q'.C :=
    LTheory.liftHom ((Cubical.asymptoticQuotInv π (HSFormal.RoundSphere n)).mapH ((endProj hr n h1).toComplex π))
  let i : Q'.C ⟶ P'.C :=
    LTheory.liftHom ((Cubical.asymptoticQuotInv π (HSFormal.RoundSphere n)).mapH ((endIncl hr n h1).toComplex π))
  have hp : P'.p = 𝟙 _ := LTheory.SymPoincare.lift_p_eq_id _ _ (by
    change (Cubical.asymptoticQuotInv π (HSFormal.RoundSphere n)).mapH (𝟙 _) = _
    exact CategoryTheory.Functor.map_id _ _)
  have hq : Q'.p = 𝟙 _ := LTheory.SymPoincare.lift_p_eq_id _ _ (by
    change (Cubical.asymptoticQuotInv π (HSFormal.RoundSphere n)).mapH (𝟙 _) = _
    exact CategoryTheory.Functor.map_id _ _)
  have hit : i ≫ t = 𝟙 _ := by
    ext r'
    apply ObjectProperty.hom_ext
    change HSFormal.AsymptoticCategory.functor.map (((endIncl hr n h1).toComplex π).f r') ≫
      HSFormal.AsymptoticCategory.functor.map (((endProj hr n h1).toComplex π).f r') = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, ← HomologicalComplex.comp_f, ← ControlledSeq.Hom.toComplex_comp,
      endProj_comp_incl, ControlledSeq.Hom.toComplex_id]
    exact CategoryTheory.Functor.map_id _ _
  have hc : ∀ r', LTheory.FactorsThrough (LTheory.supportRestrictFiltration π Q Y₀).U (𝟙 _ - t.f r' ≫ i.f r') := by
    intro r'
    refine (LTheory.KaroubiFiltration.factorsThrough_restrict_iff (LTheory.supportKaroubiFiltration π Q)
      (V := (LTheory.supportKaroubiFiltration π Y₀).U)
      (fun _ h ↦ HSFormal.AsymptoticObject.IsSupported.mono QY h) _).mpr ?_
    haveI := HSFormal.AsymptoticCategory.functor_additive (π := π) (X := HSFormal.RoundSphere n)
    have e : (𝟙 _ - t.f r' ≫ i.f r').hom = HSFormal.AsymptoticCategory.functor.map
        (ControlledSeq.hom (A := (facePair hr n 1 h1).Bd) (B := (facePair hr n 1 h1).Bd) π
          (fun i ↦ 1 - ((endIncl hr n h1).f i).f * ((endProj hr n h1).f i).f)
          (BasedComplex.PropTendsto.one.sub ((endIncl hr n h1).tendsto.mul (endProj hr n h1).tendsto)) r' r') := by
      rw [SeqCut.hom_sub π _ _ BasedComplex.PropTendsto.one
        ((endIncl hr n h1).tendsto.mul (endProj hr n h1).tendsto), CategoryTheory.Functor.map_sub,
        hom_one, CategoryTheory.Functor.map_id]
      change 𝟙 (HSFormal.AsymptoticCategory.functor.obj (((facePair hr n 1 h1).Bd.toComplex π).X r')) -
        HSFormal.AsymptoticCategory.functor.map (((endProj hr n h1).toComplex π).f r') ≫
        HSFormal.AsymptoticCategory.functor.map (((endIncl hr n h1).toComplex π).f r') = _
      rw [← CategoryTheory.Functor.map_comp, ← HomologicalComplex.comp_f, ← ControlledSeq.Hom.toComplex_comp]
      rfl
    rw [e]
    refine inIdeal_hom π _ _ r' r' hQ.2 (tendsto_zero_of_le (endQ_tendsto hr n h1 hr1 hQe)
      fun i' ↦ iSup_le fun κ ↦ iSup_le fun σ ↦ iSup_le fun hne ↦ ?_)
    change ((1 : Matrix (cubeCP.bdry (mBox r (HSFormal.germMesh i')) 1).X
      (cubeCP.bdry (mBox r (HSFormal.germMesh i')) 1).X ℚ) -
      (bdry1Incl (mBox r (HSFormal.germMesh i'))).f * (bdry1Proj (mBox r (HSFormal.germMesh i'))).f) κ σ ≠ 0 at hne
    rw [one_sub_incl_mul_proj_apply _ κ σ] at hne
    split_ifs at hne with hκσ
    · obtain ⟨rfl, hκ⟩ := hκσ
      rw [max_self]
      change infEDist (cubeLabel r (HSFormal.germMesh i') n 1 κ.1.1) Q ≤ _
      rw [bdry1_neg_end _ hκ]
    · exact absurd rfl hne
  have hφ : Compression.dualHom (LTheory.supportKaroubiFiltration π Y₀).sub.inv 4 t ≫ P'.φ ≫ t = Q'.φ := by
    ext r'
    apply ObjectProperty.hom_ext
    have h := congrArg (fun g ↦ (Cubical.asymptoticQuotInv π (HSFormal.RoundSphere n)).F.map
      (HomologicalComplex.Hom.f g r')) (end_dual_eq hr n h1 π)
    simp only [HomologicalComplex.comp_f, CategoryTheory.Functor.map_comp] at h
    refine Eq.trans ?_ h
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom]
    congr 1
  have hcls := LTheory.Lconc.cls_eq_of_isometric (LTheory.SymPoincare.isometric_proj_of_split
    (LTheory.supportRestrictFiltration π Q Y₀) P' Q' hp hq t i hit hc hφ)
  let CPP : LTheory.SymPoincare (LTheory.supportKaroubiFiltration π P).sub.inv 4 :=
    ((cpConstDuality (endLabel r n)).symPoincare π).lift (SeqCut.supp_mapC π hP hnP)
  have key : 𝕃.map (LTheory.supportRestrictFiltration π Q Y₀).proj 4 (𝕃.cls _ 4 (LTheory.Lconc.cls P')) =
      𝕃.map (LTheory.supportRestrictFiltration π Q Y₀).proj 4
        (𝕃.map (LTheory.supportIncl PY) 4 (𝕃.cls _ 4 (LTheory.Lconc.cls CPP))) := by
    rw [← 𝕃.cls_map, ← 𝕃.cls_map, ← 𝕃.cls_map, LTheory.Lconc.map_cls, LTheory.Lconc.map_cls, LTheory.Lconc.map_cls]
    exact congrArg (𝕃.cls _ 4) hcls
  have hsep : LTheory.projSep 𝕃 hP hQ PY QY YPQ PQ 4 (𝕃.cls _ 4 (LTheory.Lconc.cls P')) =
      𝕃.cls _ 4 (LTheory.Lconc.cls CPP) := by
    rw [← projSep_incl 𝕃 hP hQ PY QY YPQ PQ 4 (𝕃.cls _ 4 (LTheory.Lconc.cls CPP))]
    simp only [LTheory.projSep, LTheory.LowerLTheory.projSepOf, AddMonoidHom.comp_apply]
    exact congrArg _ key
  rw [hsep, ← 𝕃.cls_map, LTheory.Lconc.map_cls]
  rfl

end CubeGeom

end HSFormal.Cubical.BasedComplex
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CubeCutSteps
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal

open Filter Matrix Metric Topology HSFormal.RoundSphere HSFormal.LTheory CategoryTheory
  HSFormal.Cubical HSFormal.Cubical.BasedComplex HSFormal.Cubical.BasedComplex.CubeGeom
  HSFormal.AsymptoticCategory
open scoped ENNReal

namespace LTheory.CutFlag

variable {H : Type} [Group H] {X : Type} [MulAction H X] [PseudoEMetricSpace X] [CompactSpace X]
  [IsIsometricSMul H X] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) (𝕃 : LTheory.LowerLTheory) {Z : Set X} {m : ℕ} (F : LTheory.CutFlag H X Z m)

theorem mvCut_castDeg (k : ℕ) {d n₁ n₂ : ℤ} (h : n₁ = n₂) (h₁ : d = n₁ + 1) (h₂ : d = n₂ + 1)
    (y : 𝕃.L (F.C π (k + 1)) d) :
    F.mvCut π 𝕃 k n₂ (𝕃.castDeg _ h₂ y) = 𝕃.castDeg _ h (F.mvCut π 𝕃 k n₁ (𝕃.castDeg _ h₁ y)) := by
  subst h
  rfl

theorem cut_castDeg {d n₁ n₂ : ℤ} (h : n₁ = n₂) (h₁ : d = n₁ + 1) (h₂ : d = n₂ + 1)
    (y : 𝕃.L (LTheory.exteriorInvCat π Z) d) :
    F.cut π 𝕃 n₂ (𝕃.castDeg _ h₂ y) = 𝕃.castDeg _ h (F.cut π 𝕃 n₁ (𝕃.castDeg _ h₁ y)) := by
  subst h
  rfl

end LTheory.CutFlag

theorem LTheory.LowerLTheory.castDeg_self (𝕃 : LTheory.LowerLTheory) (A : LTheory.InvCat) {n : ℤ} (h : n = n)
    (x : 𝕃.L A n) : 𝕃.castDeg A h x = x := rfl

theorem CubeGeom.cast_levelAmb {r : ℝ} (hr : 0 < r) {n : ℕ} {H : Type} [Group H] {G : ℕ → Type}
    [∀ i, Group (G i)] [∀ i, Fintype (G i)] (π : ∀ i, G i →* H) [MulAction H (HSFormal.RoundSphere n)]
    [@IsIsometricSMul H (HSFormal.RoundSphere n) _
    (@SemigroupAction.toSMul _ _ _ MulAction.toSemigroupAction)]
    (𝕃 : LTheory.LowerLTheory) {Y : Set (HSFormal.RoundSphere n)} {d : ℤ}
    (j j' : ℕ) (h : j = j') (hj : j ≤ n) (hj' : j' ≤ n)
    (hS : ∀ r', (LTheory.supportKaroubiFiltration π Y).U ((levelAmb hr n π j hj).C.X r'))
    (hS' : ∀ r', (LTheory.supportKaroubiFiltration π Y).U ((levelAmb hr n π j' hj').C.X r'))
    (e : ((((facePair hr n j hj).N : ℕ)) : ℤ) = d) (e' : ((((facePair hr n j' hj').N : ℕ)) : ℤ) = d) :
    𝕃.castDeg _ e (𝕃.cls (LTheory.supportKaroubiFiltration π Y).sub _
      (LTheory.Lconc.cls ((levelAmb hr n π j hj).lift hS))) =
    𝕃.castDeg _ e' (𝕃.cls (LTheory.supportKaroubiFiltration π Y).sub _
      (LTheory.Lconc.cls ((levelAmb hr n π j' hj').lift hS'))) := by
  subst h
  rfl

namespace ControlData

variable {p : ℕ} (cd : HSFormal.ControlData p) (𝕃 : LTheory.LowerLTheory)

theorem cubeFlag_Y (k : ℕ) :
    cd.cubeFlag.Y k = chartV '' cubeBdryV cd.cubeRadius (cd.n - (k + 1)) := by
  change chartV '' cubeBdryV cd.cubeRadius (cd.n - 1 - k) = _
  rw [show cd.n - 1 - k = cd.n - (k + 1) by omega]

theorem cubeFlag_hY (k : ℕ) : LTheory.IsClosedInv cd.Cp (cd.cubeFlag.Y k) :=
  cd.isClosedInv_of_isClosed (isClosed_image_chartV (isClosed_cubeBdryV _)
    fun _ hv ↦ cubeFaceV_subset _ hv.1)

def levelCls (k : ℕ) (hk : k + 1 ≤ cd.n) :
    𝕃.L (cd.cubeFlag.C (HSFormal.scalarHom cd.Cp) k) ((((facePair cd.cubeRadius_pos cd.n (k + 1) hk).N : ℕ) : ℤ)) :=
  𝕃.cls _ _ (LTheory.Lconc.cls ((levelAmb cd.cubeRadius_pos cd.n (HSFormal.scalarHom cd.Cp) (k + 1) hk).lift
    (SeqCut.supp_mapC (HSFormal.scalarHom cd.Cp) (cd.cubeFlag_hY k)
      ((labelsNear_bd cd.cubeRadius_pos cd.cubeRadius_le_one cd.n (k + 1) hk).mono
        (cd.cubeFlag_Y k).symm.subset))))

theorem levelDeg (k : ℕ) (hk : k + 1 ≤ cd.n) :
    ((((facePair cd.cubeRadius_pos cd.n (k + 1) hk).N : ℕ) : ℤ)) = (k : ℤ) + 4 := by
  change (((k + 1 + 3 : ℕ)) : ℤ) = _
  push_cast
  ring

def cubeX (k : ℕ) : 𝕃.L (cd.cubeFlag.C (HSFormal.scalarHom cd.Cp) k) ((k : ℤ) + 4) :=
  if hk : k + 1 ≤ cd.n then 𝕃.castDeg _ (cd.levelDeg k hk) (cd.levelCls 𝕃 k hk) else 0

theorem cubeX_of_le (k : ℕ) (hk : k + 1 ≤ cd.n) :
    cd.cubeX 𝕃 k = 𝕃.castDeg _ (cd.levelDeg k hk) (cd.levelCls 𝕃 k hk) :=
  dif_pos hk

theorem cubeX_mvCut (k : ℕ) (hk : k < cd.n - 1) :
    cd.cubeFlag.mvCut (HSFormal.scalarHom cd.Cp) 𝕃 k ((k : ℤ) + 4)
      (𝕃.castDeg _ (LTheory.LowerLTheory.natDeg_succ k 4) (cd.cubeX 𝕃 (k + 1))) =
    (-𝕃.bsign ((k + 4 : ℕ) : ℤ)) • cd.cubeX 𝕃 k := by
  have hk2 : k + 2 ≤ cd.n := by omega
  have hstep : cd.cubeFlag.mvCut (HSFormal.scalarHom cd.Cp) 𝕃 k ((k + 4 : ℕ) : ℤ)
      (𝕃.castDeg _ (rfl : ((((facePair cd.cubeRadius_pos cd.n (k + 1 + 1) (by omega)).N : ℕ) : ℤ)) =
        ((k + 4 : ℕ) : ℤ) + 1) (cd.levelCls 𝕃 (k + 1) (by omega))) =
      (-𝕃.bsign ((k + 4 : ℕ) : ℤ)) • cd.levelCls 𝕃 k (by omega) := by
    have ha := cd.cubeFlag.ha k
    have hb := cd.cubeFlag.hb k
    exact mvStep_cube cd.cubeRadius_pos cd.n (HSFormal.scalarHom cd.Cp) cd.cubeRadius_le_one 𝕃 k hk2 ha hb
      (cd.cubeFlag_hY k) (cd.cubeFlag_hY (k + 1)) (cd.cubeFlag.succ k) (cd.cubeFlag.inter k)
      (cd.cubeFlag_Y k).symm.subset (cd.cubeFlag_Y (k + 1)).symm.subset
      (by
        change chartV '' cubeRestV cd.cubeRadius (cd.n - (k + 2)) ⊆
          chartV '' cubeRestV cd.cubeRadius (cd.n - 2 - k)
        rw [show cd.n - 2 - k = cd.n - (k + 2) by omega])
      (by
        change chartV '' cubeFaceV cd.cubeRadius (cd.n - (k + 1)) ⊆
          chartV '' cubeFaceV cd.cubeRadius (cd.n - 1 - k)
        rw [show cd.n - 1 - k = cd.n - (k + 1) by omega])
  rw [cd.cubeX_of_le 𝕃 (k + 1) (by omega), cd.cubeX_of_le 𝕃 k (by omega), 𝕃.castDeg_trans,
    LTheory.CutFlag.mvCut_castDeg (HSFormal.scalarHom cd.Cp) 𝕃 cd.cubeFlag k
      (d := (((facePair cd.cubeRadius_pos cd.n (k + 1 + 1) (by omega)).N : ℕ) : ℤ))
      (show ((k + 4 : ℕ) : ℤ) = (k : ℤ) + 4 by push_cast; ring) rfl]
  refine (congrArg (𝕃.castDeg _ _) hstep).trans ?_
  rw [Units.smul_def]
  exact (map_zsmul _ _ _).trans (Units.smul_def _ _).symm

theorem cubeBdry_zero_subset :
    chartV '' cubeBdryV cd.cubeRadius (cd.n - cd.n) ⊆ cd.cubeFlag.A ∩ cd.cubeFlag.B := by
  rintro _ ⟨v, ⟨hv, i, -, hi⟩, rfl⟩
  rw [Nat.sub_self] at hv
  refine ⟨fun w hw ↦ ?_, ⟨v, hv, rfl⟩⟩
  rw [chartV_injective hw]
  calc cd.cubeRadius = |v i| := hi.symm
    _ = ‖v i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖v‖ := norm_le_pi_norm v i

theorem cubeX_cut :
    cd.cubeFlag.cut (HSFormal.scalarHom cd.Cp) 𝕃 (((cd.n - 1 : ℕ) : ℤ) + 4)
      (𝕃.castDeg _ cd.N_eq (germClass 𝕃 cd)) =
    (-𝕃.bsign ((cd.n + 3 : ℕ) : ℤ)) • cd.cubeX 𝕃 (cd.n - 1) := by
  have hn := cd.n_pos
  have hk : cd.n - 1 + 1 ≤ cd.n := by omega
  have hg : germClass 𝕃 cd = 𝕃.cls _ cd.N (LTheory.Lconc.cls
      (((germDual cd.n).toAsymptotic (HSFormal.scalarHom cd.Cp)).map
        (LTheory.supportKaroubiFiltration (HSFormal.scalarHom cd.Cp) cd.Z₀).proj)) := by
    rw [germClass, manifoldGerm_def, LTheory.Lconc.map_cls]
    rfl
  have hYe : chartV '' cubeBdryV cd.cubeRadius (cd.n - cd.n) ⊆ cd.cubeFlag.Y (cd.n - 1) := by
    rw [cd.cubeFlag_Y, show cd.n - (cd.n - 1 + 1) = cd.n - cd.n by omega]
  have hstep : cd.cubeFlag.cut (HSFormal.scalarHom cd.Cp) 𝕃 ((cd.n + 3 : ℕ) : ℤ)
      (𝕃.castDeg _ (rfl : cd.N = ((cd.n + 3 : ℕ) : ℤ) + 1) (germClass 𝕃 cd)) =
      (-𝕃.bsign ((cd.n + 3 : ℕ) : ℤ)) • 𝕃.cls _ ((cd.n + 3 : ℕ) : ℤ) (LTheory.Lconc.cls
        ((levelAmb cd.cubeRadius_pos cd.n (HSFormal.scalarHom cd.Cp) cd.n le_rfl).lift
          (SeqCut.supp_mapC (HSFormal.scalarHom cd.Cp) (cd.cubeFlag_hY (cd.n - 1))
            ((labelsNear_bd cd.cubeRadius_pos cd.cubeRadius_le_one cd.n cd.n le_rfl).mono
              hYe)))) := by
    rw [hg]
    exact extStep_cube cd.cubeRadius_pos cd.n (HSFormal.scalarHom cd.Cp) cd.cubeRadius_le_one 𝕃
      cd.cubeFlag.hA cd.cubeFlag.hB cd.cubeFlag.hZ (cd.cubeFlag_hY (cd.n - 1)) cd.cubeFlag.cover
      cd.cubeFlag.ZA cd.cubeFlag.ZB cd.cubeFlag.top (fun _ hz ↦ hz)
      (by
        change chartV '' cubeFaceV cd.cubeRadius (cd.n - cd.n) ⊆
          chartV '' cubeFaceV cd.cubeRadius 0
        rw [Nat.sub_self])
      cd.cubeBdry_zero_subset hYe
  rw [LTheory.CutFlag.cut_castDeg (HSFormal.scalarHom cd.Cp) 𝕃 cd.cubeFlag (d := cd.N)
    (show ((cd.n + 3 : ℕ) : ℤ) = ((cd.n - 1 : ℕ) : ℤ) + 4 by omega) rfl]
  refine (congrArg (𝕃.castDeg _ _) hstep).trans ?_
  rw [Units.smul_def, map_zsmul, ← Units.smul_def, cd.cubeX_of_le 𝕃 (cd.n - 1) hk]
  congr 1
  exact CubeGeom.cast_levelAmb cd.cubeRadius_pos (HSFormal.scalarHom cd.Cp) 𝕃 _ _ (by omega) _ _ _ _ _ _

theorem cubeX_last :
    HSFormal.IsSignTail (𝕃.σtail (HSFormal.scalarHom cd.Cp)
      (𝕃.map ((LTheory.supportKaroubiFiltration (HSFormal.scalarHom cd.Cp) cd.cubeFlag.P).incl ≫
        AsymptoticCategory.forgetControl (HSFormal.scalarHom cd.Cp) (HSFormal.RoundSphere cd.n)) 4
        (LTheory.projSep 𝕃 cd.cubeFlag.hP cd.cubeFlag.hQ cd.cubeFlag.PY cd.cubeFlag.QY cd.cubeFlag.YPQ
          cd.cubeFlag.PQ 4 (𝕃.castDeg _ (by simp) (cd.cubeX 𝕃 0))))) := by
  have h1 : 1 ≤ cd.n := cd.n_pos
  have hYe : chartV '' cubeBdryV cd.cubeRadius (cd.n - 1) ⊆ cd.cubeFlag.Y 0 := by
    rw [cd.cubeFlag_Y]
  have hz := endStep cd.cubeRadius_pos cd.n h1 (HSFormal.scalarHom cd.Cp) cd.cubeRadius_le_one 𝕃
    cd.cubeFlag.hP cd.cubeFlag.hQ (cd.cubeFlag_hY 0) cd.cubeFlag.PY cd.cubeFlag.QY
    cd.cubeFlag.YPQ cd.cubeFlag.PQ hYe le_rfl le_rfl
  have hx0 : 𝕃.castDeg _ (by simp) (cd.cubeX 𝕃 0) =
      𝕃.cls _ 4 (LTheory.Lconc.cls (A := (LTheory.supportKaroubiFiltration (HSFormal.scalarHom cd.Cp) (cd.cubeFlag.Y 0)).sub)
        (N := 4) ((levelAmb cd.cubeRadius_pos cd.n (HSFormal.scalarHom cd.Cp) 1 h1).lift
          (SeqCut.supp_mapC (HSFormal.scalarHom cd.Cp) (cd.cubeFlag_hY 0)
            ((labelsNear_bd cd.cubeRadius_pos cd.cubeRadius_le_one cd.n 1 h1).mono hYe)))) := by
    rw [cd.cubeX_of_le 𝕃 0 (by omega), 𝕃.castDeg_trans]
    rfl
  rw [hx0]
  exact 𝕃.isSignTail_σtail_map_forgetControl_cpConst _ _ (endLabel cd.cubeRadius cd.n) 1
    (by rw [one_smul]; exact hz)

def cubeCutSteps : CubeCutSteps' 𝕃 cd where
  x := cd.cubeX 𝕃
  u₀ := -𝕃.bsign ((cd.n + 3 : ℕ) : ℤ)
  u k := -𝕃.bsign ((k + 4 : ℕ) : ℤ)
  cut := cd.cubeX_cut 𝕃
  mvCut k hk := cd.cubeX_mvCut 𝕃 k hk
  last := cd.cubeX_last 𝕃

end ControlData

variable (𝕃 : LTheory.LowerLTheory)

theorem pinchSignature : HSFormal.PinchSignature (HSFormal.fibreSignatureOf 𝕃 cubeFlagChoice) HSFormal.manifoldGerm :=
  pinchSignature_of_cutSteps' 𝕃 fun _ _ cd ↦ ⟨cd.cubeCutSteps 𝕃⟩

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := ⟨OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.cubeFlagChoice, fun 𝕃 ↦ OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.pinchSignature 𝕃⟩
