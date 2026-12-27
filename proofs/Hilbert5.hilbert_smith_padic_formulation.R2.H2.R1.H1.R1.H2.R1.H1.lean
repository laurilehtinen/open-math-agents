import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Module.TensorProduct
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.SupIndep
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.NoncommRing

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


noncomputable section

section -- HSFormal.LTheory.Model.NegK.High.RegPd
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

open CategoryTheory

namespace HSFormal.LTheory.Reg

universe u

section Pd

variable (R : Type u) [Ring R]

abbrev PdLE (M : Type u) [AddCommGroup M] [Module R M] (d : ℕ) : Prop :=
  HasProjectiveDimensionLE (ModuleCat.of R M) d

def GlobalDimLE (d : ℕ) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], PdLE R M d

variable {R}
variable {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

lemma pdLE_zero_iff : PdLE R M 0 ↔ Module.Projective R M := by
  rw [IsProjective.iff_projective, projective_iff_hasProjectiveDimensionLT_one]

lemma pdLE_zero_of_projective [Module.Projective R M] : PdLE R M 0 := pdLE_zero_iff.2 ‹_›

lemma PdLE.projective (h : PdLE R M 0) : Module.Projective R M := pdLE_zero_iff.1 h

lemma PdLE.mono {d d' : ℕ} (h : PdLE R M d) (hd : d ≤ d') : PdLE R M d' :=
  hasProjectiveDimensionLT_of_ge _ (d + 1) (d' + 1) (by omega)

lemma pdLE_of_projective [Module.Projective R M] (d : ℕ) : PdLE R M d :=
  (pdLE_zero_of_projective (M := M)).mono (Nat.zero_le d)

lemma PdLE.of_equiv {d : ℕ} (e : M ≃ₗ[R] N) (h : PdLE R M d) : PdLE R N d :=
  ModuleCat.hasProjectiveDimensionLE_of_linearEquiv (M := ModuleCat.of R M) (N := ModuleCat.of R N) e d

lemma pdLE_ker {d : ℕ} (f : P →ₗ[R] M) (hf : Function.Surjective f) (hP : PdLE R P d)
    (hM : PdLE R M (d + 1)) : PdLE R (LinearMap.ker f) d :=
  (LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₁ (d + 1) hP hM

lemma pdLE_of_ker {d : ℕ} (f : P →ₗ[R] M) (hf : Function.Surjective f)
    (hK : PdLE R (LinearMap.ker f) d) (hP : PdLE R P (d + 1)) : PdLE R M (d + 1) :=
  (LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃ (d + 1) hK hP

end Pd

section Transfer

variable {R R' : Type u} [Ring R] [Ring R']

lemma GlobalDimLE.of_ringEquiv {d : ℕ} (e : R ≃+* R') (h : GlobalDimLE R d) :
    GlobalDimLE R' d := by
  letI := RingHomInvPair.of_ringEquiv e
  letI := RingHomInvPair.of_ringEquiv e.symm
  intro N _ _
  let : Module R N := Module.compHom N e.toRingHom
  let e' : (ModuleCat.of R N) ≃ₛₗ[RingHomClass.toRingHom e] (ModuleCat.of R' N) :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have := h N
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv.{u, u} e e' d

lemma globalDimLE_zero_of_divisionRing (K : Type u) [DivisionRing K] : GlobalDimLE K 0 :=
  fun _ _ _ ↦ pdLE_zero_of_projective

end Transfer

section Maschke

open MonoidAlgebra

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Fintype G]

lemma projective_monoidAlgebra (hG : IsUnit (Nat.card G : k))
    (M : Type u) [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
    [IsScalarTower k (MonoidAlgebra k G) M] [Module.Projective k M] :
    Module.Projective (MonoidAlgebra k G) M := by
  let s : (M →₀ MonoidAlgebra k G) →ₗ[MonoidAlgebra k G] M := Finsupp.linearCombination _ id
  have hs : Function.Surjective s := Finsupp.linearCombination_surjective _ Function.surjective_id
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (s.restrictScalars k) LinearMap.id hs
  refine Module.Projective.of_split (σ.equivariantProjection G) s ?_
  ext m
  have hc : ∀ g : G, s (σ.conjugate g m) = m := by
    intro g
    rw [LinearMap.conjugate_apply, LinearMap.map_smul]
    have := congrArg (fun f ↦ f (MonoidAlgebra.single g (1 : k) • m)) hσ
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
      LinearMap.id_apply] at this
    rw [this, ← mul_smul, single_mul_single, mul_one, inv_mul_cancel, ← one_def, one_smul]
  rw [LinearMap.coe_comp, Function.comp_apply, LinearMap.equivariantProjection_apply,
    LinearMap.map_smul_of_tower, map_sum]
  simp only [hc, Finset.sum_const, Finset.card_univ, LinearMap.id_apply]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, Fintype.card_eq_nat_card,
    Ring.inverse_mul_cancel _ hG, one_smul]

def kerRestrictScalarsEquiv {M N : Type u} [AddCommGroup M] [Module k M]
    [Module (MonoidAlgebra k G) M] [IsScalarTower k (MonoidAlgebra k G) M] [AddCommGroup N]
    [Module k N] [Module (MonoidAlgebra k G) N] [IsScalarTower k (MonoidAlgebra k G) N]
    (f : M →ₗ[MonoidAlgebra k G] N) :
    LinearMap.ker (f.restrictScalars k) ≃ₗ[k] LinearMap.ker f where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma pdLE_monoidAlgebra (hG : IsUnit (Nat.card G : k)) (d : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
      [IsScalarTower k (MonoidAlgebra k G) M], PdLE k M d → PdLE (MonoidAlgebra k G) M d := by
  induction d with
  | zero =>
    intro M _ _ _ _ hM
    have := hM.projective
    exact pdLE_zero_iff.2 (projective_monoidAlgebra hG M)
  | succ d ih =>
    intro M _ _ _ _ hM
    let s : (M →₀ MonoidAlgebra k G) →ₗ[MonoidAlgebra k G] M := Finsupp.linearCombination _ id
    have hs : Function.Surjective s :=
      Finsupp.linearCombination_surjective _ Function.surjective_id
    have hK : PdLE k (LinearMap.ker (s.restrictScalars k)) d :=
      pdLE_ker (s.restrictScalars k) hs (pdLE_of_projective _) hM
    exact pdLE_of_ker s hs (ih _ (hK.of_equiv (kerRestrictScalarsEquiv s)))
      (pdLE_of_projective _)

lemma GlobalDimLE.monoidAlgebra (hG : IsUnit (Nat.card G : k)) {d : ℕ} (h : GlobalDimLE k d) :
    GlobalDimLE (MonoidAlgebra k G) d := by
  intro M _ _
  let : Module k M := Module.compHom M (algebraMap k (MonoidAlgebra k G))
  have : IsScalarTower k (MonoidAlgebra k G) M :=
    ⟨fun r s m ↦ by
      change (r • s) • m = algebraMap k (MonoidAlgebra k G) r • (s • m)
      rw [Algebra.smul_def, mul_smul]⟩
  exact pdLE_monoidAlgebra hG d M (h M)

end Maschke

section BaseChange

open TensorProduct

variable {A : Type u} [CommRing A] (B : Type u) [CommRing B] [Algebra A B] [Module.Flat A B]

lemma pdLE_baseChange_of_ker {d : ℕ} {M P : Type u} [AddCommGroup M] [Module A M] [AddCommGroup P]
    [Module A P] [Module.Projective A P] (f : P →ₗ[A] M) (hf : Function.Surjective f)
    (hK : PdLE B (B ⊗[A] LinearMap.ker f) d) : PdLE B (B ⊗[A] M) (d + 1) := by
  let g : B ⊗[A] P →ₗ[B] B ⊗[A] M := f.baseChange B
  have hg : Function.Surjective g := LinearMap.lTensor_surjective B hf
  let i : B ⊗[A] LinearMap.ker f →ₗ[B] B ⊗[A] P := (LinearMap.ker f).subtype.baseChange B
  have hi : Function.Injective i :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (LinearMap.ker f).injective_subtype
  have hex : Function.Exact i g := lTensor_exact B (LinearMap.exact_subtype_ker_map f) hf
  let e : B ⊗[A] LinearMap.ker f ≃ₗ[B] LinearMap.ker g :=
    (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ hex.linearMap_ker_eq.symm)
  exact pdLE_of_ker g hg (hK.of_equiv e) (pdLE_of_projective _)

lemma pdLE_baseChange (d : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module A M], PdLE A M d → PdLE B (B ⊗[A] M) d := by
  induction d with
  | zero =>
    intro M _ _ hM
    have := hM.projective
    exact pdLE_zero_of_projective
  | succ d ih =>
    intro M _ _ hM
    let f : (M →₀ A) →ₗ[A] M := Finsupp.linearCombination A id
    have hf : Function.Surjective f :=
      Finsupp.linearCombination_surjective _ Function.surjective_id
    exact pdLE_baseChange_of_ker B f hf (ih _ (pdLE_ker f hf (pdLE_of_projective _) hM))

end BaseChange

section Polynomial

open Polynomial TensorProduct PolynomialModule

variable (A : Type u) [CommRing A] (N : Type u) [AddCommGroup N]

omit [CommRing A] in
lemma PolynomialModule.coeff_sub' [CommRing A] [Module A N] (x y : PolynomialModule A N) :
    (x - y).coeff = x.coeff - y.coeff := rfl

lemma X_pow_smul_single [Module A N] (k : ℕ) (n : N) :
    (X : A[X]) ^ k • single A 0 n = single A k n := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, monomial_smul_single, add_zero, one_smul]

lemma X_smul_single [Module A N] (k : ℕ) (n : N) :
    (X : A[X]) • single A k n = single A (k + 1) n := by
  rw [← pow_one (X : A[X]), ← Polynomial.monomial_one_right_eq_X_pow, monomial_smul_single,
    one_smul, add_comm]

lemma coeff_X_smul_succ [Module A N] (x : PolynomialModule A N) (j : ℕ) :
    ((X : A[X]) • x).coeff (j + 1) = x.coeff j := by
  rw [← pow_one (X : A[X]), ← Polynomial.monomial_one_right_eq_X_pow, monomial_smul_apply]
  simp

variable [Module A[X] N] [Module A N] [IsScalarTower A A[X] N]

noncomputable def coeffX : PolynomialModule A N →ₗ[A[X]] PolynomialModule A N where
  toFun := PolynomialModule.map A ((LinearMap.lsmul A[X] N X).restrictScalars A)
  map_add' := map_add _
  map_smul' p q := by
    rw [PolynomialModule.map_smul, Algebra.algebraMap_self, Polynomial.map_id]
    rfl

lemma coeffX_single (k : ℕ) (n : N) :
    coeffX A N (single A k n) = single A k ((X : A[X]) • n) := by
  simp [coeffX]

lemma coeff_coeffX (x : PolynomialModule A N) (j : ℕ) :
    (coeffX A N x).coeff j = (X : A[X]) • x.coeff j :=
  rfl

noncomputable def canD : PolynomialModule A N →ₗ[A[X]] PolynomialModule A N :=
  (X : A[X]) • LinearMap.id - coeffX A N

noncomputable def canE : PolynomialModule A N →ₗ[A[X]] N :=
  (LinearMap.liftBaseChange A[X] (LinearMap.id : N →ₗ[A] N)) ∘ₗ
    (polynomialTensorProductLEquivPolynomialModule A N).symm.toLinearMap

lemma canE_single (k : ℕ) (n : N) : canE A N (single A k n) = (X : A[X]) ^ k • n := by
  have h : (polynomialTensorProductLEquivPolynomialModule A N).symm (single A k n) =
      ((X : A[X]) ^ k) ⊗ₜ[A] n := by
    rw [LinearEquiv.symm_apply_eq]
    symm
    change LinearMap.liftBaseChange A[X] (lsingle A 0 (M := N)) (((X : A[X]) ^ k) ⊗ₜ[A] n) = _
    rw [LinearMap.liftBaseChange_tmul]
    exact X_pow_smul_single A N k n
  simp [canE, h]

lemma canD_single (k : ℕ) (n : N) :
    canD A N (single A k n) = single A (k + 1) n - single A k ((X : A[X]) • n) := by
  simp only [canD, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, coeffX_single,
    X_smul_single]

lemma canD_coeff_succ (x : PolynomialModule A N) (j : ℕ) :
    (canD A N x).coeff (j + 1) = x.coeff j - (X : A[X]) • x.coeff (j + 1) := by
  simp only [canD, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [PolynomialModule.coeff_sub', Finsupp.sub_apply, coeff_X_smul_succ, coeff_coeffX]

lemma canE_canD (x : PolynomialModule A N) : canE A N (canD A N x) = 0 := by
  induction x using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single k n =>
    rw [canD_single, map_sub, canE_single, canE_single, pow_succ, mul_smul, sub_self]

lemma sub_single_canE_mem (x : PolynomialModule A N) :
    x - single A 0 (canE A N x) ∈ LinearMap.range (canD A N) := by
  induction x using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, single_add, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | single k n =>
    induction k generalizing n with
    | zero => simp [canE_single]
    | succ k ih =>
      have h := Submodule.add_mem _ (LinearMap.mem_range_self (canD A N) (single A k n))
        (ih ((X : A[X]) • n))
      rw [canD_single, canE_single, ← mul_smul, ← pow_succ] at h
      rw [canE_single]
      convert h using 1
      abel

lemma canD_injective : Function.Injective (canD A N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hrec : ∀ j, x.coeff j = (X : A[X]) • x.coeff (j + 1) := fun j ↦ by
    have := canD_coeff_succ A N x j
    rw [hx, PolynomialModule.coeff_zero, Finsupp.zero_apply] at this
    exact sub_eq_zero.mp this.symm
  have hpow : ∀ m j, x.coeff j = (X : A[X]) ^ m • x.coeff (j + m) := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      rw [ih j, hrec (j + m), ← mul_smul, ← pow_succ, add_assoc]
  rw [← coeff_eq_zero]
  ext j
  rw [hpow (x.coeff.support.sup id + 1) j, Finsupp.zero_apply]
  have : x.coeff (j + (x.coeff.support.sup id + 1)) = 0 := by
    rw [← Finsupp.notMem_support_iff]
    intro hmem
    have := Finset.le_sup (f := id) hmem
    simp only [id] at this
    omega
  rw [this, smul_zero]

lemma range_canD : LinearMap.range (canD A N) = LinearMap.ker (canE A N) := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨x, rfl⟩
    exact canE_canD A N x
  · have := sub_single_canE_mem A N x
    rwa [LinearMap.mem_ker.mp hx, single_zero, sub_zero] at this

lemma canE_surjective : Function.Surjective (canE A N) := fun n ↦
  ⟨single A 0 n, by rw [canE_single, pow_zero, one_smul]⟩

lemma pdLE_polynomial {d : ℕ} (hN : PdLE A N d) : PdLE A[X] N (d + 1) := by
  have h₂ : PdLE A[X] (PolynomialModule A N) d :=
    (pdLE_baseChange A[X] d N hN).of_equiv (polynomialTensorProductLEquivPolynomialModule A N)
  let e : PolynomialModule A N ≃ₗ[A[X]] LinearMap.ker (canE A N) :=
    (LinearEquiv.ofInjective (canD A N) (canD_injective A N)).trans
      (LinearEquiv.ofEq _ _ (range_canD A N))
  exact pdLE_of_ker (canE A N) (canE_surjective A N) (h₂.of_equiv e) (h₂.mono (Nat.le_succ d))

variable {A} in
omit N in

lemma GlobalDimLE.polynomial {d : ℕ} (h : GlobalDimLE A d) : GlobalDimLE A[X] (d + 1) := by
  intro N _ _
  let : Module A N := Module.compHom N (algebraMap A A[X])
  have : IsScalarTower A A[X] N :=
    ⟨fun r s m ↦ by
      change (r • s) • m = algebraMap A A[X] r • (s • m)
      rw [Algebra.smul_def, mul_smul]⟩
  exact pdLE_polynomial A N (h N)

end Polynomial

section Localization

variable {A : Type u} [CommRing A]

lemma GlobalDimLE.localization {d : ℕ} (h : GlobalDimLE A d) (S : Submonoid A) :
    GlobalDimLE (Localization S) d := by
  intro N _ _
  let : Module A N := Module.compHom N (algebraMap A (Localization S))
  have : IsScalarTower A (Localization S) N :=
    ⟨fun r s m ↦ by
      change (r • s) • m = algebraMap A (Localization S) r • (s • m)
      rw [Algebra.smul_def, mul_smul]⟩
  have := h N
  have h1 := ModuleCat.localizedModule_hasProjectiveDimensionLE d S (ModuleCat.of A N)
  have hl : IsLocalizedModule S (LinearMap.id : N →ₗ[A] N) :=
    isLocalizedModule_id S N (Localization S)
  have := ModuleCat.localizedModule_isLocalizedModule (ModuleCat.of A N) S
  let e : N ≃ₗ[Localization S] ((ModuleCat.of A N).localizedModule S) :=
    LinearEquiv.extendScalarsOfIsLocalization S (Localization S)
      (IsLocalizedModule.linearEquiv S LinearMap.id
        ((ModuleCat.of A N).localizedModuleMkLinearMap S))
  exact PdLE.of_equiv e.symm h1

lemma GlobalDimLE.laurent {d : ℕ} (h : GlobalDimLE A d) :
    GlobalDimLE (LaurentPolynomial A) (d + 1) :=
  (h.polynomial.localization (Submonoid.powers (Polynomial.X : Polynomial A))).of_ringEquiv
    (IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial A))
      (Localization.Away (Polynomial.X : Polynomial A)) (LaurentPolynomial A)).toRingEquiv

end Localization

section Iterate

noncomputable def lpComm : ℕ → CommRingCat.{u} → CommRingCat.{u}
  | 0, A => A
  | n + 1, A => lpComm n (CommRingCat.of (LaurentPolynomial A))

lemma lpComm_zero (A : CommRingCat.{u}) : lpComm 0 A = A := rfl

lemma lpComm_succ (n : ℕ) (A : CommRingCat.{u}) :
    lpComm (n + 1) A = lpComm n (CommRingCat.of (LaurentPolynomial A)) := rfl

noncomputable def lpCommC : ∀ (n : ℕ) (A : CommRingCat.{u}), A →+* lpComm n A
  | 0, _ => RingHom.id _
  | n + 1, A => (lpCommC n (CommRingCat.of (LaurentPolynomial A))).comp LaurentPolynomial.C

lemma GlobalDimLE.lpComm : ∀ (n : ℕ) {A : CommRingCat.{u}} {d : ℕ}, GlobalDimLE A d →
    GlobalDimLE (lpComm n A) (d + n)
  | 0, _, _, h => h
  | n + 1, _, d, h => by
    have := GlobalDimLE.lpComm n (A := CommRingCat.of (LaurentPolynomial _)) h.laurent
    rwa [Nat.add_right_comm, add_assoc] at this

lemma globalDimLE_lpComm_polynomial (K : Type u) [Field K] (n : ℕ) :
    GlobalDimLE (lpComm n (CommRingCat.of (Polynomial K))) (n + 1) := by
  have := GlobalDimLE.lpComm n (A := CommRingCat.of (Polynomial K))
    (globalDimLE_zero_of_divisionRing K).polynomial
  rwa [zero_add, add_comm] at this

lemma globalDimLE_lpComm_polynomial_monoidAlgebra (K : Type u) [Field K] (G : Type u) [Group G]
    [Fintype G] [NeZero (Nat.card G : K)] (n : ℕ) :
    GlobalDimLE (MonoidAlgebra (lpComm n (CommRingCat.of (Polynomial K))) G) (n + 1) := by
  refine (globalDimLE_lpComm_polynomial K n).monoidAlgebra ?_
  have : IsUnit (Nat.card G : K) := (NeZero.ne _).isUnit
  simpa using (this.map (Polynomial.C : K →+* Polynomial K)).map
    (lpCommC n (CommRingCat.of (Polynomial K)))

end Iterate

end HSFormal.LTheory.Reg

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.IntervalDecomp
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory.IntervalDecomp

open Finset

lemma supIndep_union {ι α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α]
    [DecidableEq ι] {s t : Finset ι} {f : ι → α} (hs : s.SupIndep f) (ht : t.SupIndep f)
    (hst : Disjoint (s.sup f) (t.sup f)) : (s ∪ t).SupIndep f := by
  have h : (univ : Finset Bool).biUnion (fun b ↦ if b then s else t) = s ∪ t := by
    ext x; simp
  rw [← h]
  refine SupIndep.biUnion ?_ fun b _ ↦ ?_
  · rw [supIndep_univ_bool]; simpa using hst.symm
  · cases b <;> simpa

section Lattice

variable {α : Type*} [CompleteLattice α] [IsModularLattice α]

def S (P : ℤ → ℤ → α) (u v : ℤ) : α := P u (v - 1) ⊔ P (u + 1) v

def box (u v : ℤ) : Finset (ℤ × ℤ) := (Icc u v ×ˢ Icc u v).filter fun j ↦ j.1 ≤ j.2

lemma mem_box {u v : ℤ} {j : ℤ × ℤ} : j ∈ box u v ↔ u ≤ j.1 ∧ j.1 ≤ j.2 ∧ j.2 ≤ v := by
  simp only [box, mem_filter, mem_product, mem_Icc]; omega

variable {P : ℤ → ℤ → α} (hP₀ : ∀ u v, v < u → P u v = ⊥)
  (hP : ∀ u v u' v', P u v ⊓ P u' v' = P (max u u') (min v v'))

omit [IsModularLattice α] in
include hP in
lemma P_mono {u v u' v' : ℤ} (hu : u' ≤ u) (hv : v ≤ v') : P u v ≤ P u' v' := by
  rw [← inf_eq_left, hP, max_eq_left hu, min_eq_left hv]

omit [IsModularLattice α] in
include hP in
lemma S_le (u v : ℤ) : S P u v ≤ P u v :=
  sup_le (P_mono hP le_rfl (by omega)) (P_mono hP (by omega) le_rfl)

include hP in

lemma exists_compl [ComplementedLattice α] :
    ∃ C : ℤ → ℤ → α, ∀ u v, Disjoint (C u v) (S P u v) ∧ C u v ⊔ S P u v = P u v := by
  choose T hT using fun j : ℤ × ℤ ↦ exists_isCompl (S P j.1 j.2)
  refine ⟨fun u v ↦ P u v ⊓ T (u, v), fun u v ↦ ⟨?_, ?_⟩⟩
  · exact (hT (u, v)).disjoint.symm.mono_left inf_le_right
  · show P u v ⊓ T (u, v) ⊔ S P u v = P u v
    rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le _ (S_le hP u v), (hT (u, v)).sup_eq_top,
      top_inf_eq]

variable {C : ℤ → ℤ → α} (hC₁ : ∀ u v, Disjoint (C u v) (S P u v))
  (hC₂ : ∀ u v, C u v ⊔ S P u v = P u v)

omit [IsModularLattice α] in
include hC₂ in
lemma C_le (u v : ℤ) : C u v ≤ P u v := hC₂ u v ▸ le_sup_left

omit [IsModularLattice α] in
include hC₁ hC₂ in

lemma C_eq_bot {u v : ℤ} (h : P u v ≤ S P u v) : C u v = ⊥ :=
  (hC₁ u v).eq_bot_of_le ((C_le hC₂ u v).trans h)

omit [IsModularLattice α] in
include hP₀ in
lemma box_spec_empty {u v : ℤ} (h : v < u) :
    (box u v).SupIndep (fun j ↦ C j.1 j.2) ∧ (box u v).sup (fun j ↦ C j.1 j.2) = P u v := by
  have : box u v = ∅ := eq_empty_of_forall_notMem fun j hj ↦ by
    have := mem_box.1 hj; omega
  rw [this, hP₀ u v h]
  exact ⟨supIndep_empty _, sup_empty⟩

include hP₀ hP hC₁ hC₂ in

theorem box_spec (n : ℕ) : ∀ u v : ℤ, v + 1 - u ≤ n →
    (box u v).SupIndep (fun j ↦ C j.1 j.2) ∧ (box u v).sup (fun j ↦ C j.1 j.2) = P u v := by
  classical
  induction n with
  | zero => intro u v h; exact box_spec_empty hP₀ (by omega)
  | succ n ih =>
    intro u v h
    rcases lt_trichotomy u v with huv | rfl | huv
    · set f : ℤ × ℤ → α := fun j ↦ C j.1 j.2
      set A := box u (v - 1)
      set A' := box (u + 1) (v - 1)
      set Bv := (Icc (u + 1) v).image fun a ↦ (a, v)
      obtain ⟨hAi, hAs⟩ := ih u (v - 1) (by omega)
      obtain ⟨hA'i, hA's⟩ := ih (u + 1) (v - 1) (by omega)
      obtain ⟨hBi, hBs⟩ := ih (u + 1) v (by omega)
      have h1 : box (u + 1) v = A' ∪ Bv := by
        ext j; simp only [mem_union, mem_box, A', Bv, mem_image, mem_Icc]
        constructor
        · intro hj
          by_cases hjv : j.2 = v
          · exact Or.inr ⟨j.1, ⟨hj.1, by omega⟩, by rw [← hjv]⟩
          · exact Or.inl ⟨hj.1, hj.2.1, by omega⟩
        · rintro (hj | ⟨a, ha, rfl⟩)
          · exact ⟨hj.1, hj.2.1, by omega⟩
          · exact ⟨ha.1, ha.2, le_rfl⟩
      have h2 : box u v = {(u, v)} ∪ (A ∪ Bv) := by
        ext j; simp only [mem_union, mem_singleton, mem_box, A, Bv, mem_image, mem_Icc]
        constructor
        · intro hj
          by_cases hjv : j.2 = v
          · by_cases hju : j.1 = u
            · exact Or.inl (Prod.ext hju hjv)
            · exact Or.inr (Or.inr ⟨j.1, ⟨by omega, by omega⟩, by rw [← hjv]⟩)
          · exact Or.inr (Or.inl ⟨hj.1, hj.2.1, by omega⟩)
        · rintro (rfl | hj | ⟨a, ha, rfl⟩)
          · exact ⟨le_rfl, huv.le, le_rfl⟩
          · exact ⟨hj.1, hj.2.1, by omega⟩
          · exact ⟨by omega, ha.2, le_rfl⟩
      have hd : Disjoint A' Bv := by
        rw [disjoint_left]
        intro j hjA hjB
        obtain ⟨a, -, rfl⟩ := mem_image.1 hjB
        have := mem_box.1 hjA; dsimp only at this; omega
      have hBsub : Bv ⊆ box (u + 1) v := h1 ▸ subset_union_right
      have hA'sub : A' ⊆ box (u + 1) v := h1 ▸ subset_union_left
      have hBind : Bv.SupIndep f := hBi.subset hBsub
      have hdisj1 : Disjoint (A'.sup f) (Bv.sup f) := hBi.disjoint_sup_sup hA'sub hBsub hd
      have hBle : Bv.sup f ≤ P (u + 1) v := hBs ▸ sup_mono hBsub
      have hPsplit : P (u + 1) v = A'.sup f ⊔ Bv.sup f := by rw [← hBs, h1, sup_union]
      have hdisj2 : Disjoint (A.sup f) (Bv.sup f) := by
        rw [hAs, disjoint_iff, ← inf_eq_right.mpr hBle, ← inf_assoc, hP,
          max_eq_right (by omega : u ≤ u + 1), min_eq_left (by omega : v - 1 ≤ v), ← hA's]
        exact disjoint_iff.mp hdisj1
      have hAB : (A ∪ Bv).SupIndep f := supIndep_union hAi hBind hdisj2
      have hABs : (A ∪ Bv).sup f = S P u v := by
        rw [sup_union, hAs, S, hPsplit, ← sup_assoc, hA's,
          sup_eq_left.mpr (P_mono hP (by omega : u ≤ u + 1) le_rfl)]
      rw [h2]
      refine ⟨supIndep_union (supIndep_singleton _ _) hAB ?_, ?_⟩
      · rw [sup_singleton, hABs]; exact hC₁ u v
      · rw [sup_union, sup_singleton, hABs, hC₂]
    · have hb : box u u = {(u, u)} := by
        ext j; simp only [mem_box, mem_singleton]
        constructor
        · intro hj; exact Prod.ext (by omega) (by omega)
        · rintro rfl; exact ⟨le_rfl, le_rfl, le_rfl⟩
      rw [hb, sup_singleton]
      refine ⟨supIndep_singleton _ _, ?_⟩
      have := hC₂ u u
      rwa [S, hP₀ u (u - 1) (by omega), hP₀ (u + 1) u (by omega), sup_bot_eq, sup_bot_eq] at this
    · exact box_spec_empty hP₀ huv

include hP₀ hP hC₁ hC₂ in
theorem supIndep_box (u v : ℤ) : (box u v).SupIndep (fun j ↦ C j.1 j.2) :=
  (box_spec hP₀ hP hC₁ hC₂ (v + 1 - u).toNat u v (by omega)).1

include hP₀ hP hC₁ hC₂ in
theorem sup_box (u v : ℤ) : (box u v).sup (fun j ↦ C j.1 j.2) = P u v :=
  (box_spec hP₀ hP hC₁ hC₂ (v + 1 - u).toNat u v (by omega)).2

def D (C : ℤ → ℤ → α) (L : ℕ) (v : ℤ) : α := (Icc (v - L) v).sup fun u ↦ C u v

omit [IsModularLattice α] in
include hP hC₂ in
lemma D_le (L : ℕ) (v : ℤ) : D C L v ≤ P (v - L) v :=
  Finset.sup_le fun u hu ↦ (C_le hC₂ u v).trans (P_mono hP (mem_Icc.1 hu).1 le_rfl)

variable {L : ℕ} (hloc : ∀ u v, (L : ℤ) < v - u → P u v ≤ S P u v)

include hP₀ hP hC₁ hC₂ hloc in
lemma P_le_sup_D (c a : ℤ) : P c a ≤ (Icc c a).sup (D C L) := by
  rw [← sup_box hP₀ hP hC₁ hC₂]
  refine Finset.sup_le fun j hj ↦ ?_
  obtain ⟨h1, h2, h3⟩ := mem_box.1 hj
  by_cases hj' : (L : ℤ) < j.2 - j.1
  · rw [C_eq_bot hC₁ hC₂ (hloc _ _ hj')]; exact bot_le
  · exact le_trans (Finset.le_sup (f := fun u ↦ C u j.2) (mem_Icc.2 ⟨by omega, h2⟩))
      (Finset.le_sup (f := D C L) (mem_Icc.2 ⟨by omega, h3⟩))

include hP₀ hP hC₁ hC₂ in
lemma supIndep_D (m M : ℤ) : (Icc m M).SupIndep (D C L) := by
  classical
  intro t ht v hv hvt
  set Bl : ℤ → Finset (ℤ × ℤ) := fun v ↦ (Icc (v - L) v).image fun u ↦ (u, v)
  have hD : ∀ v, D C L v = (Bl v).sup fun j ↦ C j.1 j.2 := fun v ↦ by
    simp only [D, Bl, sup_image]; rfl
  have hsub : ∀ v ∈ Icc m M, Bl v ⊆ box (m - L) M := fun v hv j hj ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hj
    rw [mem_Icc] at hu hv
    exact mem_box.2 ⟨by omega, hu.2, hv.2⟩
  rw [hD, show t.sup (D C L) = (t.biUnion Bl).sup fun j ↦ C j.1 j.2 by
    rw [sup_biUnion]; exact sup_congr rfl fun v _ ↦ hD v]
  refine (supIndep_box hP₀ hP hC₁ hC₂ _ _).disjoint_sup_sup (hsub v hv) ?_ ?_
  · intro j hj
    obtain ⟨v', hv', hj⟩ := mem_biUnion.1 hj
    exact hsub v' (ht hv') hj
  · rw [disjoint_left]
    intro j hj hj'
    obtain ⟨v', hv', hj'⟩ := mem_biUnion.1 hj'
    obtain ⟨u, -, rfl⟩ := mem_image.1 hj
    obtain ⟨u', -, h⟩ := mem_image.1 hj'
    rw [Prod.ext_iff] at h
    dsimp only at h
    exact hvt (h.2 ▸ hv')

end Lattice

section Module

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

lemma exists_subset_Icc (s : Finset ℤ) : ∃ N : ℤ, s ⊆ Icc (-N) N := by
  refine ⟨∑ j ∈ s, |j|, fun j hj ↦ ?_⟩
  have := Finset.single_le_sum (f := fun j : ℤ ↦ |j|) (fun j _ ↦ abs_nonneg j) hj
  rw [mem_Icc]
  exact ⟨by linarith [neg_abs_le j], by linarith [le_abs_self j]⟩

lemma iSupIndep_of_supIndep_Icc {D : ℤ → Submodule R M}
    (h : ∀ m M' : ℤ, (Icc m M').SupIndep D) : iSupIndep D := by
  classical
  rw [iSupIndep_iff_finset_sum_eq_zero_imp_eq_zero]
  intro s x hx hsum i hi
  obtain ⟨N, hs⟩ := exists_subset_Icc s
  have hdisj := h (-N) N ((erase_subset i s).trans hs) (hs hi) (notMem_erase i s)
  have hmem : x i ∈ (s.erase i).sup D := by
    have : x i = -∑ j ∈ s.erase i, x j := by
      rw [← add_sum_erase s x hi] at hsum; exact eq_neg_of_add_eq_zero_left hsum
    rw [this, Finset.sup_eq_iSup]
    exact neg_mem (Submodule.sum_mem_biSup fun j hj ↦ hx j (mem_of_mem_erase hj))
  exact (Submodule.disjoint_def.mp hdisj) _ (hx i hi) hmem

variable [IsSemisimpleModule R M] {D : ℤ → Submodule R M} (hD : iSupIndep D)

noncomputable def compl (D : ℤ → Submodule R M) : Submodule R M :=
  (exists_isCompl (⨆ v, D v)).choose

lemma isCompl_compl (D : ℤ → Submodule R M) : IsCompl (⨆ v, D v) (compl D) :=
  (exists_isCompl (⨆ v, D v)).choose_spec

include hD in
lemma isCompl_D (v : ℤ) : IsCompl (D v) ((⨆ (j) (_ : j ≠ v), D j) ⊔ compl D) := by
  refine Disjoint.isCompl_sup_right_of_isCompl_sup_left (hD v) ?_
  rw [← iSup_split_single]
  exact isCompl_compl D

noncomputable def proj (v : ℤ) : M →ₗ[R] M :=
  (D v).subtype ∘ₗ Submodule.projectionOnto _ _ (isCompl_D hD v)

lemma proj_mem (v : ℤ) (x : M) : proj hD v x ∈ D v := by
  simp [proj]

lemma proj_of_mem {v : ℤ} {y : M} (hy : y ∈ D v) (v' : ℤ) :
    proj hD v' y = if v' = v then y else 0 := by
  split_ifs with h
  · subst h
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left (isCompl_D hD v') ⟨y, hy⟩)
  · have : y ∈ (⨆ (j) (_ : j ≠ v'), D j) ⊔ compl D :=
      Submodule.mem_sup_left (Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem (Ne.symm h) hy))
    simp [proj, Submodule.projectionOnto_apply_of_mem_right _ this]

lemma proj_of_mem_iSup {s : Finset ℤ} {x : M} (hx : x ∈ ⨆ v ∈ s, D v) :
    (∀ v ∉ s, proj hD v x = 0) ∧ x = ∑ v ∈ s, proj hD v x := by
  classical
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum D x).1 hx
  have key : ∀ v', proj hD v' (∑ v ∈ s, (μ v : M)) = if v' ∈ s then (μ v' : M) else 0 := by
    intro v'
    rw [map_sum]
    simp_rw [proj_of_mem hD (μ _).2 v']
    rw [Finset.sum_ite_eq]
  refine ⟨fun v hv ↦ by rw [key, if_neg hv], ?_⟩
  exact (Finset.sum_congr rfl fun v hv ↦ by rw [key, if_pos hv]).symm

lemma proj_eq_zero_of_mem_iSup {s : Finset ℤ} {x : M} (hx : x ∈ ⨆ v ∈ s, D v) {v : ℤ}
    (hv : v ∉ s) : proj hD v x = 0 :=
  (proj_of_mem_iSup hD hx).1 v hv

lemma sum_proj_of_mem_iSup {s : Finset ℤ} {x : M} (hx : x ∈ ⨆ v ∈ s, D v) :
    ∑ v ∈ s, proj hD v x = x :=
  (proj_of_mem_iSup hD hx).2.symm

end Module

end HSFormal.LTheory.IntervalDecomp

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.LineModule
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory.LineModule

open Finset

def win (w : ℤ) (b : ℕ) : Finset ℤ := Icc (w - b) (w + b)

lemma mem_win {w w' : ℤ} {b : ℕ} : w' ∈ win w b ↔ w - b ≤ w' ∧ w' ≤ w + b := mem_Icc

lemma sum_congr_of_zero {M : Type*} [AddCommMonoid M] {s t : Finset ℤ} {f : ℤ → M}
    (h : ∀ w, w ∉ s ∨ w ∉ t → f w = 0) : ∑ w ∈ s, f w = ∑ w ∈ t, f w := by
  rw [← sum_subset (inter_subset_left (s₁ := s) (s₂ := t)) fun w hws hw ↦
      h w (Or.inr fun hwt ↦ hw (mem_inter.2 ⟨hws, hwt⟩)),
    ← sum_subset (inter_subset_right (s₁ := s) (s₂ := t)) fun w hwt hw ↦
      h w (Or.inl fun hws ↦ hw (mem_inter.2 ⟨hws, hwt⟩))]

variable {R : Type*} [Ring R] {V : ℤ → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module R (V w)]

variable (R V) in

def suppIcc (u v : ℤ) : Submodule R (∀ w, V w) where
  carrier := {x | ∀ w, w < u ∨ v < w → x w = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy w hw := by simp [hx w hw, hy w hw]
  smul_mem' c x hx w hw := by simp [hx w hw]

lemma mem_suppIcc {u v : ℤ} {x : ∀ w, V w} :
    x ∈ suppIcc R V u v ↔ ∀ w, w < u ∨ v < w → x w = 0 := Iff.rfl

lemma suppIcc_mono {u v u' v' : ℤ} (hu : u' ≤ u) (hv : v ≤ v') :
    suppIcc R V u v ≤ suppIcc R V u' v' := fun _ hx w hw ↦ hx w (by omega)

lemma suppIcc_inf (u v u' v' : ℤ) :
    suppIcc R V u v ⊓ suppIcc R V u' v' = suppIcc R V (max u u') (min v v') := by
  ext x
  simp only [Submodule.mem_inf, mem_suppIcc]
  constructor
  · rintro ⟨h, h'⟩ w hw
    rcases hw with hw | hw
    · rcases lt_max_iff.1 hw with hw | hw
      · exact h w (Or.inl hw)
      · exact h' w (Or.inl hw)
    · rcases min_lt_iff.1 hw with hw | hw
      · exact h w (Or.inr hw)
      · exact h' w (Or.inr hw)
  · intro h
    exact ⟨fun w hw ↦ h w (by omega), fun w hw ↦ h w (by omega)⟩

lemma suppIcc_eq_bot {u v : ℤ} (h : v < u) : suppIcc R V u v = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  exact (Submodule.mem_bot R).2 (funext fun w ↦ hx w (by omega))

lemma single_mem_suppIcc (w : ℤ) (x : V w) : Pi.single w x ∈ suppIcc R V w w := fun w' hw' ↦
  Pi.single_eq_of_ne (by omega) x

lemma sum_single_of_mem {u v : ℤ} {x : ∀ w, V w} (hx : x ∈ suppIcc R V u v) {s : Finset ℤ}
    (hs : Icc u v ⊆ s) : ∑ w ∈ s, Pi.single w (x w) = x := by
  funext w'
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single w' (fun w _ hw ↦ Pi.single_eq_of_ne' hw _) ?_]
  · exact Pi.single_eq_same w' _
  · intro hw'
    rw [Pi.single_eq_same]
    exact hx w' (by
      by_contra h
      exact hw' (hs (mem_Icc.2 ⟨by omega, by omega⟩)))

def IsBounded (p : ∀ w' w, V w →ₗ[R] V w') (b : ℕ) : Prop :=
  ∀ w' w, (b : ℤ) < |w' - w| → p w' w = 0

def IsIdem (p : ∀ w' w, V w →ₗ[R] V w') (b : ℕ) : Prop :=
  ∀ w'' w, ∑ w' ∈ win w b, (p w'' w').comp (p w' w) = p w'' w

variable {p : ∀ w' w, V w →ₗ[R] V w'} {b : ℕ}

lemma IsBounded.eq_zero (hb : IsBounded p b) {w' w : ℤ} (h : w ∉ win w' b) : p w' w = 0 :=
  hb w' w (by rw [mem_win] at h; rw [lt_abs]; omega)

lemma IsBounded.eq_zero' (hb : IsBounded p b) {w' w : ℤ} (h : w' ∉ win w b) : p w' w = 0 :=
  hb w' w (by rw [mem_win] at h; rw [lt_abs]; omega)

variable (p b) in

def act : (∀ w, V w) →ₗ[R] (∀ w, V w) :=
  LinearMap.pi fun w' ↦ ∑ w ∈ win w' b, (p w' w).comp (LinearMap.proj w)

lemma act_apply (x : ∀ w, V w) (w' : ℤ) : act p b x w' = ∑ w ∈ win w' b, p w' w (x w) := by
  simp [act]

lemma act_single (hb : IsBounded p b) (w : ℤ) (x : V w) (w' : ℤ) :
    act p b (Pi.single w x) w' = p w' w x := by
  rw [act_apply, Finset.sum_eq_single w (fun w'' _ h ↦ by rw [Pi.single_eq_of_ne h, map_zero])]
  · rw [Pi.single_eq_same]
  · intro hw; rw [hb.eq_zero hw, LinearMap.zero_apply]

lemma act_mem_suppIcc {u v : ℤ} {x : ∀ w, V w} (hx : x ∈ suppIcc R V u v) :
    act p b x ∈ suppIcc R V (u - b) (v + b) := by
  intro w' hw'
  rw [act_apply]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [mem_win] at hw
  rw [hx w (by omega), map_zero]

lemma act_act (hb : IsBounded p b) (hp : IsIdem p b) (x : ∀ w, V w) :
    act p b (act p b x) = act p b x := by
  funext w''
  simp only [act_apply, map_sum]
  have h1 : ∀ w' ∈ win w'' b, ∑ w ∈ win w' b, p w'' w' (p w' w (x w)) =
      ∑ w ∈ win w'' (2 * b), p w'' w' (p w' w (x w)) := fun w' hw' ↦
    sum_congr_of_zero fun w hw ↦ by
      have : w ∉ win w' b := by
        rcases hw with hw | hw
        · exact hw
        · rw [mem_win] at hw hw' ⊢; push_cast at hw; omega
      rw [hb.eq_zero this, LinearMap.zero_apply, map_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ w ∈ win w'' (2 * b), ∑ w' ∈ win w'' b, p w'' w' (p w' w (x w)) =
      p w'' w (x w) := fun w _ ↦ by
    rw [← hp w'' w, LinearMap.coe_sum, Finset.sum_apply]
    refine sum_congr_of_zero fun w' hw' ↦ ?_
    rcases hw' with hw' | hw'
    · rw [hb.eq_zero hw', LinearMap.zero_apply]
    · rw [hb.eq_zero' hw', LinearMap.zero_apply, map_zero]
  rw [Finset.sum_congr rfl h2]
  refine sum_congr_of_zero fun w hw ↦ ?_
  have : w ∉ win w'' b := by
    rcases hw with hw | hw
    · rw [mem_win] at hw ⊢; push_cast at hw; omega
    · exact hw
  rw [hb.eq_zero this, LinearMap.zero_apply]

end HSFormal.LTheory.LineModule

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.RegNoeth
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

open CategoryTheory

namespace HSFormal.LTheory.Reg

universe u

section Noetherian

lemma isNoetherianRing_monoidAlgebra (k : Type u) [CommRing k] [IsNoetherianRing k] (G : Type u)
    [Group G] [Finite G] : IsNoetherianRing (MonoidAlgebra k G) := by
  have : IsNoetherian k (MonoidAlgebra k G) := isNoetherian_of_isNoetherianRing_of_finite k _
  exact isNoetherian_of_tower k this

instance isNoetherianRing_laurent (A : Type u) [CommRing A] [IsNoetherianRing A] :
    IsNoetherianRing (LaurentPolynomial A) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial A)) _
    inferInstance

lemma isNoetherianRing_lpComm : ∀ (n : ℕ) (A : CommRingCat.{u}) [IsNoetherianRing A],
    IsNoetherianRing (lpComm n A)
  | 0, _, _ => ‹_›
  | n + 1, A, _ => isNoetherianRing_lpComm n (CommRingCat.of (LaurentPolynomial A))

lemma isNoetherianRing_lpComm_polynomial_monoidAlgebra (K : Type u) [Field K] (G : Type u)
    [Group G] [Finite G] (n : ℕ) :
    IsNoetherianRing (MonoidAlgebra (lpComm n (CommRingCat.of (Polynomial K))) G) := by
  have := isNoetherianRing_lpComm n (CommRingCat.of (Polynomial K))
  exact isNoetherianRing_monoidAlgebra _ G

end Noetherian

section Resolution

variable {S : Type u} [Ring S]

lemma exists_resolution_step [IsNoetherianRing S] (M : Type u) [AddCommGroup M] [Module S M]
    [Module.Finite S M] {d : ℕ} (hM : PdLE S M (d + 1)) :
    ∃ (k : ℕ) (f : (Fin k → S) →ₗ[S] M), Function.Surjective f ∧
      Module.Finite S (LinearMap.ker f) ∧ PdLE S (LinearMap.ker f) d := by
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' S M
  exact ⟨k, f, hf, inferInstance, pdLE_ker f hf (pdLE_of_projective _) hM⟩

variable {F M : Type*} [AddCommGroup F] [Module S F] [AddCommGroup M] [Module S M]

lemma exists_prodEquiv_of_surjective [Module.Projective S M] (f : F →ₗ[S] M)
    (hf : Function.Surjective f) : Nonempty ((LinearMap.ker f × M) ≃ₗ[S] F) := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hσ' : ∀ m, f (σ m) = m := fun m ↦ congrArg (fun g : M →ₗ[S] M ↦ g m) hσ
  refine ⟨LinearEquiv.ofBijective ((LinearMap.ker f).subtype.coprod σ) ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, m⟩ h
    simp only [LinearMap.coprod_apply, Submodule.coe_subtype] at h
    have hm : m = 0 := by
      have := congrArg f h
      rwa [map_add, LinearMap.mem_ker.mp x.2, hσ', zero_add, map_zero] at this
    subst hm
    rw [map_zero, add_zero] at h
    ext <;> simp [h]
  · intro y
    refine ⟨(⟨y - σ (f y), ?_⟩, f y), ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hσ', sub_self]
    · simp

end Resolution

end HSFormal.LTheory.Reg

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.TwoFlag
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory.TwoFlag

open Finset LineModule

variable {R : Type*} [Ring R] {V : ℤ → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module R (V w)]
  {p : ∀ w' w, V w →ₗ[R] V w'} {b : ℕ}

variable (p b) in

def fixed : Submodule R (∀ w, V w) := LinearMap.ker (act p b - LinearMap.id)

lemma mem_fixed {x : ∀ w, V w} : x ∈ fixed p b ↔ act p b x = x := by
  simp [fixed, sub_eq_zero]

variable (p b) in

def P (u v : ℤ) : Submodule R (∀ w, V w) := suppIcc R V u v ⊓ fixed p b

lemma P_empty (u v : ℤ) (h : v < u) : P p b u v = ⊥ := by
  rw [P, suppIcc_eq_bot h, bot_inf_eq]

lemma P_inf (u v u' v' : ℤ) : P p b u v ⊓ P p b u' v' = P p b (max u u') (min v v') := by
  rw [P, P, P, ← suppIcc_inf, inf_inf_inf_comm, inf_idem]

lemma act_mem_P (hb : IsBounded p b) (hp : IsIdem p b) {u v : ℤ} {x : ∀ w, V w}
    (hx : x ∈ suppIcc R V u v) : act p b x ∈ P p b (u - b) (v + b) :=
  ⟨act_mem_suppIcc hx, mem_fixed.2 (act_act hb hp x)⟩

lemma P_local (hb : IsBounded p b) (hp : IsIdem p b) (u v : ℤ) (h : ((2 * b : ℕ) : ℤ) < v - u) :
    P p b u v ≤ IntervalDecomp.S (P p b) u v := by
  intro y ⟨hys, hyf⟩
  rw [SetLike.mem_coe, mem_fixed] at hyf
  push_cast at h
  set m : ℤ := u + b
  set y' : ∀ w, V w := fun w ↦ if w ≤ m then y w else 0
  have hy's : y' ∈ suppIcc R V u m := fun w hw ↦ by
    simp only [y']
    split_ifs with h'
    · exact hys w (by omega)
    · rfl
  have hy''s : y - y' ∈ suppIcc R V (m + 1) v := fun w hw ↦ by
    simp only [y', Pi.sub_apply]
    split_ifs with h'
    · exact sub_self _
    · rw [hys w (by omega), sub_zero]
  have hsum : act p b y' + act p b (y - y') = y := by
    rw [← map_add, add_sub_cancel, hyf]
  have h₁s := act_mem_suppIcc (p := p) (b := b) hy's
  have h₂s := act_mem_suppIcc (p := p) (b := b) hy''s
  have h₁ : act p b y' ∈ P p b u (v - 1) := by
    refine ⟨fun w hw ↦ ?_, mem_fixed.2 (act_act hb hp _)⟩
    rcases hw with hw | hw
    · rw [eq_sub_of_add_eq hsum, Pi.sub_apply, hys w (Or.inl hw), h₂s w (Or.inl (by omega)),
        sub_zero]
    · exact h₁s w (Or.inr (by omega))
  have h₂ : act p b (y - y') ∈ P p b (u + 1) v := by
    refine ⟨fun w hw ↦ ?_, mem_fixed.2 (act_act hb hp _)⟩
    rcases hw with hw | hw
    · exact h₂s w (Or.inl (by omega))
    · rw [eq_sub_of_add_eq' hsum, Pi.sub_apply, hys w (Or.inr hw), h₁s w (Or.inr (by omega)),
        sub_zero]
  rw [← hsum]
  exact Submodule.add_mem_sup h₁ h₂

section Semisimple

variable [IsSemisimpleModule R (∀ w, V w)]

variable (p b) in

noncomputable def C : ℤ → ℤ → Submodule R (∀ w, V w) :=
  (IntervalDecomp.exists_compl (P_inf (p := p) (b := b))).choose

lemma C_spec₁ (u v : ℤ) : Disjoint (C p b u v) (IntervalDecomp.S (P p b) u v) :=
  ((IntervalDecomp.exists_compl (P_inf (p := p) (b := b))).choose_spec u v).1

lemma C_spec₂ (u v : ℤ) : C p b u v ⊔ IntervalDecomp.S (P p b) u v = P p b u v :=
  ((IntervalDecomp.exists_compl (P_inf (p := p) (b := b))).choose_spec u v).2

variable (p b) in

noncomputable def Dw (v : ℤ) : Submodule R (∀ w, V w) := IntervalDecomp.D (C p b) (2 * b) v

lemma Dw_le_P (v : ℤ) : Dw p b v ≤ P p b (v - ((2 * b : ℕ) : ℤ)) v :=
  IntervalDecomp.D_le P_inf C_spec₂ (2 * b) v

lemma Dw_le_supp (v : ℤ) : Dw p b v ≤ suppIcc R V (v - 2 * b) v := by
  have := (Dw_le_P (p := p) (b := b) v).trans inf_le_left
  push_cast at this
  exact this

lemma Dw_le_fixed (v : ℤ) : Dw p b v ≤ fixed p b :=
  (Dw_le_P v).trans inf_le_right

lemma iSupIndep_D : iSupIndep (Dw p b) :=
  IntervalDecomp.iSupIndep_of_supIndep_Icc fun m M ↦
    IntervalDecomp.supIndep_D P_empty P_inf C_spec₁ C_spec₂ m M

lemma P_le_iSup_D (hb : IsBounded p b) (hp : IsIdem p b) (c a : ℤ) :
    P p b c a ≤ ⨆ v ∈ Icc c a, Dw p b v := by
  rw [← Finset.sup_eq_iSup]
  exact IntervalDecomp.P_le_sup_D P_empty P_inf C_spec₁ C_spec₂ (P_local hb hp) c a

variable (p b) in

noncomputable def π (v : ℤ) : (∀ w, V w) →ₗ[R] (∀ w, V w) :=
  IntervalDecomp.proj (iSupIndep_D (p := p) (b := b)) v

lemma π_mem (v : ℤ) (x : ∀ w, V w) : π p b v x ∈ Dw p b v := IntervalDecomp.proj_mem _ v x

variable (p b) in

noncomputable def eproj (v : ℤ) : (∀ w, V w) →ₗ[R] (∀ w, V w) :=
  (Dw p b v).subtype ∘ₗ
    Submodule.projectionOnto _ _ (exists_isCompl (Dw p b v)).choose_spec

lemma eproj_mem (v : ℤ) (x : ∀ w, V w) : eproj p b v x ∈ Dw p b v := by
  simp [eproj]

lemma eproj_of_mem {v : ℤ} {y : ∀ w, V w} (hy : y ∈ Dw p b v) : eproj p b v y = y := by
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_left (exists_isCompl (Dw p b v)).choose_spec ⟨y, hy⟩)

variable (p b) in

noncomputable def A (v u w : ℤ) : V w →ₗ[R] V u :=
  LinearMap.proj u ∘ₗ π p b v ∘ₗ act p b ∘ₗ LinearMap.single R V w

variable (p b) in

noncomputable def Bm (w v u : ℤ) : V u →ₗ[R] V w :=
  LinearMap.proj w ∘ₗ eproj p b v ∘ₗ LinearMap.single R V u

lemma A_apply (v u w : ℤ) (x : V w) : A p b v u w x = π p b v (act p b (Pi.single w x)) u := rfl

lemma Bm_apply (w v u : ℤ) (y : V u) : Bm p b w v u y = eproj p b v (Pi.single u y) w := rfl

lemma A_eq_zero (hb : IsBounded p b) (hp : IsIdem p b) {v u w : ℤ} (h : (b : ℤ) < |v - w|) :
    A p b v u w = 0 := by
  ext x
  rw [A_apply, LinearMap.zero_apply]
  have hmem := P_le_iSup_D hb hp (w - b) (w + b) (act_mem_P hb hp (single_mem_suppIcc w x))
  rw [π, IntervalDecomp.proj_eq_zero_of_mem_iSup _ hmem (by rw [mem_Icc]; rw [lt_abs] at h; omega)]
  rfl

lemma Bm_eq_zero {w v u : ℤ} (h : w < v - 2 * b ∨ v < w) : Bm p b w v u = 0 := by
  ext y
  rw [Bm_apply, LinearMap.zero_apply]
  exact Dw_le_supp v (eproj_mem v _) w h

lemma sum_Bm_A (hb : IsBounded p b) (hp : IsIdem p b) (w' w : ℤ) {s : Finset ℤ}
    (hs : win w b ⊆ s) :
    ∑ v ∈ s, ∑ u ∈ Icc (v - 2 * b) v, (Bm p b w' v u).comp (A p b v u w) = p w' w := by
  ext x
  set y := act p b (Pi.single w x) with hy_def
  have hy : y ∈ ⨆ v ∈ Icc (w - b) (w + b), Dw p b v :=
    P_le_iSup_D hb hp (w - b) (w + b) (act_mem_P hb hp (single_mem_suppIcc w x))
  have key : ∀ v : ℤ,
      ∑ u ∈ Icc (v - 2 * b) v, Bm p b w' v u (A p b v u w x) = π p b v y w' := by
    intro v
    simp only [Bm_apply, A_apply, ← hy_def]
    rw [← Finset.sum_apply, ← map_sum,
      sum_single_of_mem (Dw_le_supp v (π_mem v y)) subset_rfl, eproj_of_mem (π_mem v y)]
  have hsum : ∑ v ∈ s, π p b v y = y := by
    rw [sum_congr_of_zero (t := Icc (w - b) (w + b)) fun v hv ↦ ?_]
    · exact IntervalDecomp.sum_proj_of_mem_iSup _ hy
    · refine IntervalDecomp.proj_eq_zero_of_mem_iSup _ hy ?_
      rcases hv with hv | hv
      · exact fun h ↦ hv (hs h)
      · exact hv
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, key]
  rw [← Finset.sum_apply, hsum, hy_def, act_single hb w x w']

lemma sum_A_Bm (v' v u' u : ℤ) {s : Finset ℤ} (hs : Icc (v - 2 * b) v ⊆ s) :
    ∑ w ∈ s, (A p b v' u' w).comp (Bm p b w v u) = if v' = v then Bm p b u' v u else 0 := by
  ext x
  have hzD : eproj p b v (Pi.single u x) ∈ Dw p b v := eproj_mem v _
  have key : ∑ w ∈ s, A p b v' u' w (Bm p b w v u x) = π p b v' (eproj p b v (Pi.single u x)) u' := by
    simp only [A_apply, Bm_apply]
    rw [← Finset.sum_apply, ← map_sum, ← map_sum, sum_single_of_mem (Dw_le_supp v hzD) hs,
      mem_fixed.1 (Dw_le_fixed v hzD)]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
  rw [key, π, IntervalDecomp.proj_of_mem _ hzD v']
  split_ifs <;> rfl

lemma sum_Bm_Bm (v u'' u : ℤ) :
    ∑ u' ∈ Icc (v - 2 * b) v, (Bm p b u'' v u').comp (Bm p b u' v u) = Bm p b u'' v u := by
  ext x
  have hzD : eproj p b v (Pi.single u x) ∈ Dw p b v := eproj_mem v _
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Bm_apply]
  rw [← Finset.sum_apply, ← map_sum, sum_single_of_mem (Dw_le_supp v hzD) subset_rfl,
    eproj_of_mem hzD]

theorem exists_blocks (hb : IsBounded p b) (hp : IsIdem p b) :
    ∃ (A : ℤ → ∀ u w : ℤ, V w →ₗ[R] V u) (B : ∀ w : ℤ, ℤ → ∀ u : ℤ, V u →ₗ[R] V w),
      (∀ v u w : ℤ, (b : ℤ) < |v - w| → A v u w = 0) ∧
      (∀ w v u : ℤ, w < v - 2 * b ∨ v < w → B w v u = 0) ∧
      (∀ (w' w : ℤ) (s : Finset ℤ), win w b ⊆ s →
        ∑ v ∈ s, ∑ u ∈ Icc (v - 2 * b) v, (B w' v u).comp (A v u w) = p w' w) ∧
      (∀ (v' v u' u : ℤ) (s : Finset ℤ), Icc (v - 2 * b) v ⊆ s →
        ∑ w ∈ s, (A v' u' w).comp (B w v u) = if v' = v then B u' v u else 0) ∧
      (∀ v u'' u : ℤ, ∑ u' ∈ Icc (v - 2 * b) v, (B u'' v u').comp (B u' v u) = B u'' v u) :=
  ⟨A p b, Bm p b, fun _ _ _ h ↦ A_eq_zero hb hp h, fun _ _ _ h ↦ Bm_eq_zero h,
    fun w' w _ hs ↦ sum_Bm_A hb hp w' w hs, fun v' v u' u _ hs ↦ sum_A_Bm v' v u' u hs,
    fun v u'' u ↦ sum_Bm_Bm v u'' u⟩

end Semisimple

end HSFormal.LTheory.TwoFlag

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.RegLocal
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

open CategoryTheory

namespace HSFormal.LTheory.Reg

universe u

section CentralLoc

variable {S S' : Type u} [Ring S] [Ring S']

structure IsCentralLoc (ι : S →+* S') (w : S) : Prop where
  comm : ∀ s, w * s = s * w
  isUnit : IsUnit (ι w)
  surj : ∀ s' : S', ∃ (s : S) (n : ℕ), ι w ^ n * s' = ι s
  ker : ∀ s, ι s = 0 → ∃ n : ℕ, w ^ n * s = 0

variable {ι : S →+* S'} {w : S}

namespace IsCentralLoc

variable (hι : IsCentralLoc ι w)
include hι

lemma comm' (s' : S') : ι w * s' = s' * ι w := by
  obtain ⟨s, n, hs⟩ := hι.surj s'
  have h1 : ι w * ι s = ι s * ι w := by rw [← map_mul, ← map_mul, hι.comm]
  have h2 : ι w ^ n * (ι w * s') = ι w ^ n * (s' * ι w) := by
    rw [← mul_assoc, ← pow_succ, pow_succ', mul_assoc, hs, h1, ← hs, mul_assoc]
  exact (hι.isUnit.pow n).mul_left_cancel h2

lemma commute_pow (n : ℕ) (s' : S') : Commute (ι w ^ n) s' :=
  Commute.pow_left (hι.comm' s') n

lemma pow_smul_comm {M : Type*} [AddCommGroup M] [Module S' M] (n : ℕ) (s' : S') (x : M) :
    ι w ^ n • s' • x = s' • ι w ^ n • x := by
  rw [← mul_smul, ← mul_smul, (hι.commute_pow n s').eq]

lemma pow_smul_eq_zero {M : Type*} [AddCommGroup M] [Module S' M] {n : ℕ} {x : M}
    (h : ι w ^ n • x = 0) : x = 0 :=
  ((hι.isUnit.pow n).smul_eq_zero).mp h

end IsCentralLoc

end CentralLoc

section LocMap

variable {S S' : Type u} [Ring S] [Ring S'] {ι : S →+* S'} {w : S}
variable {M M' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S' M']

variable (ι w) in

structure IsLocMap (ℓ : M →ₛₗ[ι] M') : Prop where
  surj : ∀ m' : M', ∃ (m : M) (n : ℕ), ι w ^ n • m' = ℓ m
  ker : ∀ m : M, ℓ m = 0 → ∃ n : ℕ, w ^ n • m = 0

lemma map_pow_smul (ℓ : M →ₛₗ[ι] M') (n : ℕ) (m : M) : ℓ (w ^ n • m) = ι w ^ n • ℓ m := by
  rw [LinearMap.map_smulₛₗ, map_pow]

namespace IsLocMap

lemma comp_equiv {N : Type*} [AddCommGroup N] [Module S N] {ℓ : M →ₛₗ[ι] M'}
    (h : IsLocMap ι w ℓ) (e : N ≃ₗ[S] M) : IsLocMap ι w (ℓ.comp e.toLinearMap) := by
  refine ⟨fun m' ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨m, k, hm⟩ := h.surj m'
    exact ⟨e.symm m, k, by simp [hm]⟩
  · obtain ⟨k, hk⟩ := h.ker (e n) hn
    exact ⟨k, by rw [← map_smul, LinearEquiv.map_eq_zero_iff] at hk; exact hk⟩

lemma equiv_comp {N' : Type*} [AddCommGroup N'] [Module S' N'] {ℓ : M →ₛₗ[ι] M'}
    (h : IsLocMap ι w ℓ) (e : M' ≃ₗ[S'] N') : IsLocMap ι w (e.toLinearMap.comp ℓ) := by
  refine ⟨fun n' ↦ ?_, fun m hm ↦ h.ker m ?_⟩
  · obtain ⟨m, k, hm⟩ := h.surj (e.symm n')
    exact ⟨m, k, by rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hm, map_smul,
      LinearEquiv.apply_symm_apply]⟩
  · simpa using hm

end IsLocMap

variable (ι) in

def piMap (α : Type*) : (α → S) →ₛₗ[ι] (α → S') where
  toFun x i := ι (x i)
  map_add' _ _ := funext fun _ ↦ map_add ι _ _
  map_smul' _ _ := funext fun _ ↦ map_mul ι _ _

@[simp] lemma piMap_apply (α : Type*) (x : α → S) (i : α) : piMap ι α x i = ι (x i) := rfl

def prodMapₛₗ {N N' : Type*} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S' N']
    (ℓ₁ : M →ₛₗ[ι] M') (ℓ₂ : N →ₛₗ[ι] N') : M × N →ₛₗ[ι] M' × N' where
  toFun x := (ℓ₁ x.1, ℓ₂ x.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp] lemma prodMapₛₗ_apply {N N' : Type*} [AddCommGroup N] [Module S N] [AddCommGroup N']
    [Module S' N'] (ℓ₁ : M →ₛₗ[ι] M') (ℓ₂ : N →ₛₗ[ι] N') (x : M × N) :
    prodMapₛₗ ℓ₁ ℓ₂ x = (ℓ₁ x.1, ℓ₂ x.2) := rfl

variable (hι : IsCentralLoc ι w)
include hι

lemma isLocMap_piMap (α : Type*) [Fintype α] : IsLocMap ι w (piMap ι α) := by
  classical
  refine ⟨fun x' ↦ ?_, fun x hx ↦ ?_⟩
  · choose s n hs using fun i ↦ hι.surj (x' i)
    refine ⟨fun i ↦ w ^ (∑ j, n j - n i) * s i, ∑ j, n j, funext fun i ↦ ?_⟩
    have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
    simp only [Pi.smul_apply, smul_eq_mul, piMap_apply, map_mul, map_pow]
    rw [← hs i, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  · choose n hn using fun i ↦ hι.ker (x i) (congrFun hx i)
    refine ⟨∑ j, n j, funext fun i ↦ ?_⟩
    have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hn i, mul_zero]

omit hι in

lemma IsLocMap.prod {N N' : Type*} [AddCommGroup N] [Module S N] [AddCommGroup N']
    [Module S' N'] {ℓ₁ : M →ₛₗ[ι] M'} {ℓ₂ : N →ₛₗ[ι] N'} (h₁ : IsLocMap ι w ℓ₁)
    (h₂ : IsLocMap ι w ℓ₂) : IsLocMap ι w (prodMapₛₗ ℓ₁ ℓ₂) := by
  refine ⟨fun ⟨m', n'⟩ ↦ ?_, fun ⟨m, n⟩ h ↦ ?_⟩
  · obtain ⟨m, a, hm⟩ := h₁.surj m'
    obtain ⟨n, b, hn⟩ := h₂.surj n'
    refine ⟨(w ^ b • m, w ^ a • n), a + b, ?_⟩
    simp only [prodMapₛₗ_apply, Prod.smul_mk, map_pow_smul, ← hm, ← hn, smul_smul, ← pow_add,
      add_comm b a]
  · simp only [prodMapₛₗ_apply, Prod.mk_eq_zero] at h
    obtain ⟨a, ha⟩ := h₁.ker m h.1
    obtain ⟨b, hb⟩ := h₂.ker n h.2
    refine ⟨a + b, ?_⟩
    simp only [Prod.smul_mk, Prod.mk_eq_zero]
    constructor
    · rw [add_comm, pow_add, mul_smul, ha, smul_zero]
    · rw [pow_add, mul_smul, hb, smul_zero]

omit hι in

lemma isLocMap_zero : IsLocMap ι w (0 : PUnit.{u + 1} →ₛₗ[ι] PUnit.{u + 1}) :=
  ⟨fun _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩, fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

section Kernel

variable {F F' : Type*} [AddCommGroup F] [Module S F] [AddCommGroup F'] [Module S' F']
  {ℓF : F →ₛₗ[ι] F'} {ℓM : M →ₛₗ[ι] M'} (f : F →ₗ[S] M) (f' : F' →ₗ[S'] M')
  (hcomm : ∀ x, f' (ℓF x) = ℓM (f x))

omit hι in
include hcomm in
lemma map_ker_mem (x : LinearMap.ker f) : ℓF x ∈ LinearMap.ker f' := by
  rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp x.2, map_zero]

def kerRestrict : LinearMap.ker f →ₛₗ[ι] LinearMap.ker f' :=
  LinearMap.codRestrict _ (ℓF.comp (LinearMap.ker f).subtype) (map_ker_mem f f' hcomm)

omit hι in
@[simp] lemma coe_kerRestrict (x : LinearMap.ker f) :
    (kerRestrict f f' hcomm x : F') = ℓF x := rfl

include hcomm

omit hι in

lemma IsLocMap.kerRestrict (hF : IsLocMap ι w ℓF) (hM : IsLocMap ι w ℓM) :
    IsLocMap ι w (kerRestrict f f' hcomm) := by
  refine ⟨fun k' ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨x, n, hx⟩ := hF.surj k'
    have h0 : ℓM (f x) = 0 := by
      rw [← hcomm, ← hx, map_smul, LinearMap.mem_ker.mp k'.2, smul_zero]
    obtain ⟨m, hm⟩ := hM.ker _ h0
    refine ⟨⟨w ^ m • x, by rw [LinearMap.mem_ker, map_smul, hm]⟩, m + n, ?_⟩
    ext
    simp only [SetLike.val_smul, coe_kerRestrict, map_pow_smul, ← hx, smul_smul, ← pow_add]
  · obtain ⟨n, hn⟩ := hF.ker k (by simpa using congrArg Subtype.val hk)
    exact ⟨n, Subtype.ext hn⟩

lemma surjective_of_isLocMap (hM : IsLocMap ι w ℓM)
    (hf : Function.Surjective f) : Function.Surjective f' := by
  intro m'
  obtain ⟨m, n, hm⟩ := hM.surj m'
  obtain ⟨x, rfl⟩ := hf m
  refine ⟨(((hι.isUnit.pow n).unit⁻¹ : S'ˣ) : S') • ℓF x, ?_⟩
  rw [map_smul, hcomm, ← hm, smul_smul, IsUnit.val_inv_mul, one_smul]

end Kernel

section Unique

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module S' M₁] [AddCommGroup M₂] [Module S' M₂]

omit hι

variable (w) in

def LocRel (ℓ₁ : M →ₛₗ[ι] M₁) (ℓ₂ : M →ₛₗ[ι] M₂) (x : M₁) (y : M₂) : Prop :=
  ∃ (m : M) (n : ℕ), ι w ^ n • x = ℓ₁ m ∧ ι w ^ n • y = ℓ₂ m

variable {ℓ₁ : M →ₛₗ[ι] M₁} {ℓ₂ : M →ₛₗ[ι] M₂}

lemma LocRel.symm {x : M₁} {y : M₂} (h : LocRel w ℓ₁ ℓ₂ x y) : LocRel w ℓ₂ ℓ₁ y x :=
  let ⟨m, n, hx, hy⟩ := h; ⟨m, n, hy, hx⟩

lemma locRel_apply (m : M) : LocRel w ℓ₁ ℓ₂ (ℓ₁ m) (ℓ₂ m) := ⟨m, 0, by simp, by simp⟩

lemma LocRel.add {x x' : M₁} {y y' : M₂} (h : LocRel w ℓ₁ ℓ₂ x y)
    (h' : LocRel w ℓ₁ ℓ₂ x' y') : LocRel w ℓ₁ ℓ₂ (x + x') (y + y') := by
  obtain ⟨m, a, hx, hy⟩ := h
  obtain ⟨m', b, hx', hy'⟩ := h'
  refine ⟨w ^ b • m + w ^ a • m', a + b, ?_, ?_⟩
  · rw [map_add, map_pow_smul, map_pow_smul, ← hx, ← hx', smul_smul, smul_smul, ← pow_add,
      ← pow_add, add_comm b a, smul_add]
  · rw [map_add, map_pow_smul, map_pow_smul, ← hy, ← hy', smul_smul, smul_smul, ← pow_add,
      ← pow_add, add_comm b a, smul_add]

include hι in
lemma LocRel.smul {x : M₁} {y : M₂} (h : LocRel w ℓ₁ ℓ₂ x y) (s' : S') :
    LocRel w ℓ₁ ℓ₂ (s' • x) (s' • y) := by
  obtain ⟨m, n, hx, hy⟩ := h
  obtain ⟨s, a, hs⟩ := hι.surj s'
  refine ⟨s • m, a + n, ?_, ?_⟩
  · rw [pow_add, mul_smul, hι.pow_smul_comm n s' x, hx, ← mul_smul, hs,
      LinearMap.map_smulₛₗ]
  · rw [pow_add, mul_smul, hι.pow_smul_comm n s' y, hy, ← mul_smul, hs,
      LinearMap.map_smulₛₗ]

lemma locRel_total (h₁ : IsLocMap ι w ℓ₁) (hu : IsUnit (ι w)) (x : M₁) :
    ∃ y, LocRel w ℓ₁ ℓ₂ x y := by
  obtain ⟨m, n, hm⟩ := h₁.surj x
  refine ⟨(((hu.pow n).unit⁻¹ : S'ˣ) : S') • ℓ₂ m, m, n, hm, ?_⟩
  rw [smul_smul, IsUnit.mul_val_inv, one_smul]

lemma LocRel.unique (h₁ : IsLocMap ι w ℓ₁) (hu : IsUnit (ι w)) {x : M₁} {y y' : M₂}
    (h : LocRel w ℓ₁ ℓ₂ x y) (h' : LocRel w ℓ₁ ℓ₂ x y') : y = y' := by
  obtain ⟨m, a, hx, hy⟩ := h
  obtain ⟨m', b, hx', hy'⟩ := h'
  have h0 : ℓ₁ (w ^ b • m - w ^ a • m') = 0 := by
    rw [map_sub, map_pow_smul, map_pow_smul, ← hx, ← hx', smul_smul, smul_smul, ← pow_add,
      ← pow_add, add_comm b a, sub_self]
  obtain ⟨j, hj⟩ := h₁.ker _ h0
  have h1 := congrArg ℓ₂ hj
  rw [map_zero, map_pow_smul, map_sub, map_pow_smul, map_pow_smul, ← hy, ← hy', smul_smul,
    smul_smul, ← pow_add, ← pow_add, add_comm b a, ← smul_sub] at h1
  have h2 := ((hu.pow j).smul_eq_zero).mp h1
  exact sub_eq_zero.mp (((hu.pow (a + b)).smul_eq_zero).mp h2)

include hι in

noncomputable def locEquiv (h₁ : IsLocMap ι w ℓ₁) (h₂ : IsLocMap ι w ℓ₂) : M₁ ≃ₗ[S'] M₂ where
  toFun x := (locRel_total (ℓ₂ := ℓ₂) h₁ hι.isUnit x).choose
  invFun y := (locRel_total (ℓ₂ := ℓ₁) h₂ hι.isUnit y).choose
  map_add' x x' := (locRel_total h₁ hι.isUnit (x + x')).choose_spec.unique h₁ hι.isUnit
    ((locRel_total h₁ hι.isUnit x).choose_spec.add (locRel_total h₁ hι.isUnit x').choose_spec)
  map_smul' s' x := (locRel_total h₁ hι.isUnit (s' • x)).choose_spec.unique h₁ hι.isUnit
    ((locRel_total h₁ hι.isUnit x).choose_spec.smul hι s')
  left_inv x := by
    have h := (locRel_total (ℓ₂ := ℓ₁) h₂ hι.isUnit
      (locRel_total (ℓ₂ := ℓ₂) h₁ hι.isUnit x).choose).choose_spec
    exact h.unique h₂ hι.isUnit (locRel_total (ℓ₂ := ℓ₂) h₁ hι.isUnit x).choose_spec.symm
  right_inv y := by
    have h := (locRel_total (ℓ₂ := ℓ₂) h₁ hι.isUnit
      (locRel_total (ℓ₂ := ℓ₁) h₂ hι.isUnit y).choose).choose_spec
    exact h.unique h₁ hι.isUnit (locRel_total (ℓ₂ := ℓ₁) h₂ hι.isUnit y).choose_spec.symm

include hι in
lemma locEquiv_apply (h₁ : IsLocMap ι w ℓ₁) (h₂ : IsLocMap ι w ℓ₂) (m : M) :
    locEquiv hι h₁ h₂ (ℓ₁ m) = ℓ₂ m :=
  (locRel_total h₁ hι.isUnit (ℓ₁ m)).choose_spec.unique h₁ hι.isUnit (locRel_apply m)

end Unique

include hι in

theorem exists_lattice (P : Type*) [AddCommGroup P] [Module S' P] [Module.Finite S' P] :
    ∃ (k : ℕ) (N : Submodule S (Fin k → S)) (ℓ : ((Fin k → S) ⧸ N) →ₛₗ[ι] P),
      IsLocMap ι w ℓ := by
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' S' P
  let φ : (Fin k → S) →ₛₗ[ι] P := π.comp (piMap ι (Fin k))
  refine ⟨k, LinearMap.ker φ, (LinearMap.ker φ).liftQ φ le_rfl, fun p ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨x', rfl⟩ := hπ p
    obtain ⟨x, n, hx⟩ := (isLocMap_piMap hι (Fin k)).surj x'
    exact ⟨Submodule.Quotient.mk x, n, by
      rw [Submodule.liftQ_apply, ← map_smul, hx]; rfl⟩
  · refine ⟨0, ?_⟩
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [Submodule.liftQ_apply] at hq
      rw [pow_zero, one_smul, Submodule.Quotient.mk_eq_zero]
      exact hq

end LocMap

section TheoremR

variable {S S' : Type u} [Ring S] [Ring S'] {ι : S →+* S'} {w : S}

variable (ι w) in

structure LocProj where
  
  Q : Type u
  [instAddCommGroup : AddCommGroup Q]
  [instModule : Module S Q]
  [instFinite : Module.Finite S Q]
  [instProjective : Module.Projective S Q]
  
  Q' : Type u
  [instAddCommGroup' : AddCommGroup Q']
  [instModule' : Module S' Q']
  
  ℓ : Q →ₛₗ[ι] Q'
  isLocMap : IsLocMap ι w ℓ

instance inst_LocProj_instAddCommGroup.{_lu0} : {S S' : Type _lu0} → [Ring.{_lu0} S] → [Ring.{_lu0} S'] → {ι : RingHom.{_lu0, _lu0} S S'} → {w : S} → (self : HSFormal.LTheory.Reg.LocProj.{_lu0} ι w) → AddCommGroup.{_lu0} (HSFormal.LTheory.Reg.LocProj.Q.{_lu0} self) := @HSFormal.LTheory.Reg.LocProj.instAddCommGroup.{_lu0}
instance inst_LocProj_instModule.{_lu0} : {S S' : Type _lu0} → [Ring.{_lu0} S] → [Ring.{_lu0} S'] → {ι : RingHom.{_lu0, _lu0} S S'} → {w : S} → (self : HSFormal.LTheory.Reg.LocProj.{_lu0} ι w) → _root_.Module.{_lu0, _lu0} S (HSFormal.LTheory.Reg.LocProj.Q.{_lu0} self) := @HSFormal.LTheory.Reg.LocProj.instModule.{_lu0}
instance inst_LocProj_instFinite.{_lu0} : ∀ {S S' : Type _lu0} [Ring.{_lu0} S] [Ring.{_lu0} S'] {ι : RingHom.{_lu0, _lu0} S S'} {w : S} (self : HSFormal.LTheory.Reg.LocProj.{_lu0} ι w), Module.Finite.{_lu0, _lu0} S (HSFormal.LTheory.Reg.LocProj.Q.{_lu0} self) := @HSFormal.LTheory.Reg.LocProj.instFinite.{_lu0}
instance inst_LocProj_instProjective.{_lu0} : ∀ {S S' : Type _lu0} [Ring.{_lu0} S] [Ring.{_lu0} S'] {ι : RingHom.{_lu0, _lu0} S S'} {w : S} (self : HSFormal.LTheory.Reg.LocProj.{_lu0} ι w), Module.Projective.{_lu0, _lu0} S (HSFormal.LTheory.Reg.LocProj.Q.{_lu0} self) := @HSFormal.LTheory.Reg.LocProj.instProjective.{_lu0}
instance inst_LocProj_instAddCommGroup'.{_lu0} : {S S' : Type _lu0} → [Ring.{_lu0} S] → [Ring.{_lu0} S'] → {ι : RingHom.{_lu0, _lu0} S S'} → {w : S} → (self : HSFormal.LTheory.Reg.LocProj.{_lu0} ι w) → AddCommGroup.{_lu0} (HSFormal.LTheory.Reg.LocProj.Q'.{_lu0} self) := @HSFormal.LTheory.Reg.LocProj.instAddCommGroup'.{_lu0}
instance inst_LocProj_instModule'.{_lu0} : {S S' : Type _lu0} → [Ring.{_lu0} S] → [Ring.{_lu0} S'] → {ι : RingHom.{_lu0, _lu0} S S'} → {w : S} → (self : HSFormal.LTheory.Reg.LocProj.{_lu0} ι w) → _root_.Module.{_lu0, _lu0} S' (HSFormal.LTheory.Reg.LocProj.Q'.{_lu0} self) := @HSFormal.LTheory.Reg.LocProj.instModule'.{_lu0}

namespace LocProj

def free (hι : IsCentralLoc ι w) (k : ℕ) : LocProj ι w :=
  ⟨Fin k → S, Fin k → S', piMap ι (Fin k), isLocMap_piMap hι (Fin k)⟩

def prod (E₁ E₂ : LocProj ι w) : LocProj ι w :=
  ⟨E₁.Q × E₂.Q, E₁.Q' × E₂.Q', prodMapₛₗ E₁.ℓ E₂.ℓ, E₁.isLocMap.prod E₂.isLocMap⟩

def zero : LocProj ι w :=
  ⟨PUnit.{u + 1}, PUnit.{u + 1}, 0, isLocMap_zero⟩

end LocProj

variable (hι : IsCentralLoc ι w)
include hι

def locLift {M M' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S' M']
    (ℓ : M →ₛₗ[ι] M') {k : ℕ} (f : (Fin k → S) →ₗ[S] M) : (Fin k → S') →ₗ[S'] M' where
  toFun x := ∑ i, x i • ℓ (f (Pi.single i 1))
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, mul_smul]

omit hι in
lemma locLift_piMap {M M' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M']
    [Module S' M'] (ℓ : M →ₛₗ[ι] M') {k : ℕ} (f : (Fin k → S) →ₗ[S] M) (x : Fin k → S) :
    locLift ℓ f (piMap ι (Fin k) x) = ℓ (f x) := by
  conv_rhs => rw [← Finset.univ_sum_single x]
  simp only [locLift, LinearMap.coe_mk, AddHom.coe_mk, piMap_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LinearMap.map_smulₛₗ, ← map_smul]
  congr 2
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem stable_of_isLocMap [IsNoetherianRing S] (d : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module S M] [Module.Finite S M] (M' : Type u)
      [AddCommGroup M'] [Module S' M'] [Module.Projective S' M'] (ℓ : M →ₛₗ[ι] M'),
      IsLocMap ι w ℓ → PdLE S M d →
      ∃ E₀ E₁ : LocProj ι w, Nonempty ((M' × E₁.Q') ≃ₗ[S'] E₀.Q') := by
  induction d with
  | zero =>
    intro M _ _ _ M' _ _ _ ℓ hℓ hM
    have := hM.projective
    exact ⟨⟨M, M', ℓ, hℓ⟩, LocProj.zero,
      ⟨(LinearEquiv.prodUnique : (M' × PUnit.{u + 1}) ≃ₗ[S'] M')⟩⟩
  | succ d ih =>
    intro M _ _ _ M' _ _ _ ℓ hℓ hM
    obtain ⟨k, f, hf, hfin, hK⟩ := exists_resolution_step M hM
    let f' := locLift ℓ f
    have hcomm : ∀ x, f' (piMap ι (Fin k) x) = ℓ (f x) := locLift_piMap ℓ f
    have hf' : Function.Surjective f' := surjective_of_isLocMap hι f f' hcomm hℓ hf
    obtain ⟨e⟩ := exists_prodEquiv_of_surjective f' hf'
    have : Module.Projective S' (LinearMap.ker f' × M') := Module.Projective.of_equiv e.symm
    have : Module.Projective S' (LinearMap.ker f') :=
      Module.Projective.of_split (LinearMap.inl S' _ M') (LinearMap.fst S' _ M')
        (LinearMap.fst_comp_inl S' _ M')
    obtain ⟨E₀', E₁', ⟨e'⟩⟩ := ih (LinearMap.ker f) (LinearMap.ker f')
      (kerRestrict f f' hcomm) ((isLocMap_piMap hι (Fin k)).kerRestrict f f' hcomm hℓ) hK
    refine ⟨(LocProj.free hι k).prod E₁', E₀', ⟨?_⟩⟩
    show (M' × E₀'.Q') ≃ₗ[S'] ((Fin k → S') × E₁'.Q')
    exact ((LinearEquiv.refl S' M').prodCongr e'.symm).trans
      ((LinearEquiv.prodAssoc S' M' (LinearMap.ker f') E₁'.Q').symm.trans
        (((LinearEquiv.prodComm S' M' (LinearMap.ker f')).trans e).prodCongr
          (LinearEquiv.refl S' E₁'.Q')))

theorem theoremR_abstract [IsNoetherianRing S] {d : ℕ} (hgl : GlobalDimLE S d) (P : Type u)
    [AddCommGroup P] [Module S' P] [Module.Finite S' P] [Module.Projective S' P] :
    ∃ E₀ E₁ : LocProj ι w, Nonempty ((P × E₁.Q') ≃ₗ[S'] E₀.Q') := by
  obtain ⟨k, N, ℓ, hℓ⟩ := exists_lattice hι P
  exact stable_of_isLocMap hι d _ P ℓ hℓ (hgl _)

end TheoremR

section Laurent

open LaurentPolynomial

variable {S S' : Type u} [Ring S] [Ring S']

noncomputable abbrev laurentMap (ι : S →+* S') : S[T;T⁻¹] →+* S'[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ ι

lemma laurentMap_C_mul_T (ι : S →+* S') (a : S) (n : ℤ) :
    laurentMap ι (C a * T n) = C (ι a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single]

lemma coeff_laurentMap (ι : S →+* S') (f : S[T;T⁻¹]) (i : ℤ) :
    (laurentMap ι f).coeff i = ι (f.coeff i) :=
  AddMonoidAlgebra.coeff_mapRingHom ι f i

lemma coeff_C_mul (a : S) (f : S[T;T⁻¹]) (i : ℤ) : (C a * f).coeff i = a * f.coeff i := by
  rw [← single_eq_C]
  exact AddMonoidAlgebra.coeff_single_zero_mul f a i

lemma coeff_mul_C (a : S) (f : S[T;T⁻¹]) (i : ℤ) : (f * C a).coeff i = f.coeff i * a := by
  rw [← single_eq_C]
  exact AddMonoidAlgebra.coeff_mul_single_zero f a i

lemma isCentralLoc_toLaurent (R : Type u) [Ring R] :
    IsCentralLoc (Polynomial.toLaurent : Polynomial R →+* R[T;T⁻¹]) Polynomial.X := by
  refine ⟨fun p ↦ (Polynomial.commute_X p).eq, ?_, fun f ↦ ?_, fun p hp ↦ ⟨0, ?_⟩⟩
  · rw [Polynomial.toLaurent_X]
    exact isUnit_T 1
  · obtain ⟨n, f', hf'⟩ := exists_T_pow f
    refine ⟨f', n, ?_⟩
    rw [hf', Polynomial.toLaurent_X, T_pow, mul_one, T_mul]
  · rw [Polynomial.toLaurent_eq_zero.mp hp, mul_zero]

lemma IsCentralLoc.laurent {ι : S →+* S'} {w : S} (hι : IsCentralLoc ι w) :
    IsCentralLoc (laurentMap ι) (C w) := by
  refine ⟨fun f ↦ ?_, ?_, fun f ↦ ?_, fun f hf ↦ ?_⟩
  · ext i
    rw [coeff_C_mul, coeff_mul_C, hι.comm]
  · rw [← single_eq_C, AddMonoidAlgebra.mapRingHom_single, single_eq_C]
    exact hι.isUnit.map C
  · induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨p, a, hp⟩ := hf
      obtain ⟨q, b, hq⟩ := hg
      refine ⟨C w ^ b * p + C w ^ a * q, a + b, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hq, ← mul_assoc, ← mul_assoc,
        ← pow_add, ← pow_add, add_comm b a, mul_add]
    | C_mul_T n c =>
      obtain ⟨s, a, hs⟩ := hι.surj c
      refine ⟨C s * T n, a, ?_⟩
      rw [laurentMap_C_mul_T, ← hs, ← single_eq_C, AddMonoidAlgebra.mapRingHom_single,
        single_eq_C, ← map_pow, ← mul_assoc, ← map_mul]
  · have h0 : ∀ i, ι (f.coeff i) = 0 := fun i ↦ by
      rw [← coeff_laurentMap, hf]; rfl
    choose n hn using fun i ↦ hι.ker _ (h0 i)
    refine ⟨∑ i ∈ f.coeff.support, n i, ?_⟩
    ext i
    rw [← map_pow, coeff_C_mul]
    change w ^ _ * f.coeff i = 0
    by_cases hi : i ∈ f.coeff.support
    · have hle : n i ≤ ∑ j ∈ f.coeff.support, n j := Finset.single_le_sum
        (fun _ _ ↦ Nat.zero_le _) hi
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hn i, mul_zero]
    · rw [Finsupp.notMem_support_iff.mp hi, mul_zero]

end Laurent

section Iterate

noncomputable def lpRing : ℕ → RingCat.{u} → RingCat.{u}
  | 0, R => R
  | n + 1, R => lpRing n (RingCat.of (LaurentPolynomial R))

lemma lpRing_zero (R : RingCat.{u}) : lpRing 0 R = R := rfl

lemma lpRing_succ (n : ℕ) (R : RingCat.{u}) :
    lpRing (n + 1) R = lpRing n (RingCat.of (LaurentPolynomial R)) := rfl

noncomputable def lpRingMap : ∀ (n : ℕ) {R R' : RingCat.{u}}, (R →+* R') →
    (lpRing n R →+* lpRing n R')
  | 0, _, _, f => f
  | n + 1, _, _, f => lpRingMap n (R := RingCat.of (LaurentPolynomial _))
      (R' := RingCat.of (LaurentPolynomial _)) (laurentMap f)

noncomputable def lpRingC : ∀ (n : ℕ) (R : RingCat.{u}), R →+* lpRing n R
  | 0, _ => RingHom.id _
  | n + 1, R => (lpRingC n (RingCat.of (LaurentPolynomial R))).comp LaurentPolynomial.C

lemma IsCentralLoc.lpRing : ∀ (n : ℕ) {R R' : RingCat.{u}} {ι : R →+* R'} {w : R},
    IsCentralLoc ι w → IsCentralLoc (lpRingMap n ι) (lpRingC n R w)
  | 0, _, _, _, _, h => h
  | n + 1, _, _, _, _, h => IsCentralLoc.lpRing n h.laurent

noncomputable def faceMap (n : ℕ) (R : RingCat.{u}) :
    lpRing n (RingCat.of (Polynomial R)) →+* lpRing (n + 1) R :=
  lpRingMap n (R := RingCat.of (Polynomial R)) (R' := RingCat.of (LaurentPolynomial R))
    Polynomial.toLaurent

noncomputable def faceVar (n : ℕ) (R : RingCat.{u}) : lpRing n (RingCat.of (Polynomial R)) :=
  lpRingC n (RingCat.of (Polynomial R)) Polynomial.X

lemma isCentralLoc_faceMap (n : ℕ) (R : RingCat.{u}) :
    IsCentralLoc (faceMap n R) (faceVar n R) :=
  IsCentralLoc.lpRing n (isCentralLoc_toLaurent R)

end Iterate

end HSFormal.LTheory.Reg

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.RegMatrix
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

open CategoryTheory

namespace HSFormal.LTheory.Reg

universe u

section RingIso

open LaurentPolynomial

variable {A : Type u} [CommRing A] {G : Type u} [Group G]

noncomputable def swapEquiv (Γ : Type*) [AddMonoid Γ] :
    AddMonoidAlgebra (MonoidAlgebra A G) Γ ≃+* MonoidAlgebra (AddMonoidAlgebra A Γ) G :=
  (AddMonoidAlgebra.toMultiplicative (MonoidAlgebra A G) Γ).trans <|
    MonoidAlgebra.commRingEquiv.trans <|
      MonoidAlgebra.mapRingEquiv G (AddMonoidAlgebra.toMultiplicative A Γ).symm

variable (A G) in

noncomputable def laurentGroupEquiv :
    LaurentPolynomial (MonoidAlgebra A G) ≃+* MonoidAlgebra (LaurentPolynomial A) G :=
  swapEquiv ℤ

variable (A G) in

noncomputable def polynomialGroupEquiv :
    Polynomial (MonoidAlgebra A G) ≃+* MonoidAlgebra (Polynomial A) G :=
  (Polynomial.toFinsuppIso _).trans <| (swapEquiv ℕ).trans <|
    MonoidAlgebra.mapRingEquiv G (Polynomial.toFinsuppIso A).symm

noncomputable def lpRingEquiv : ∀ (n : ℕ) {R R' : RingCat.{u}}, (R ≃+* R') →
    (lpRing n R ≃+* lpRing n R')
  | 0, _, _, e => e
  | n + 1, _, _, e => lpRingEquiv n (R := RingCat.of (LaurentPolynomial _))
      (R' := RingCat.of (LaurentPolynomial _)) (AddMonoidAlgebra.mapRingEquiv ℤ e)

variable (G) in

noncomputable def lpRingGroupEquiv : ∀ (n : ℕ) (A : CommRingCat.{u}),
    lpRing n (RingCat.of (MonoidAlgebra A G)) ≃+* MonoidAlgebra (lpComm n A) G
  | 0, _ => RingEquiv.refl _
  | n + 1, A => (lpRingEquiv n (R := RingCat.of (LaurentPolynomial (MonoidAlgebra A G)))
      (R' := RingCat.of (MonoidAlgebra (LaurentPolynomial A) G)) (laurentGroupEquiv A G)).trans
      (lpRingGroupEquiv n (CommRingCat.of (LaurentPolynomial A)))

variable (G) in

noncomputable def faceRingEquiv (K : Type u) [Field K] (n : ℕ) :
    lpRing n (RingCat.of (Polynomial (MonoidAlgebra K G))) ≃+*
      MonoidAlgebra (lpComm n (CommRingCat.of (Polynomial K))) G :=
  (lpRingEquiv n (R := RingCat.of (Polynomial (MonoidAlgebra K G)))
    (R' := RingCat.of (MonoidAlgebra (Polynomial K) G)) (polynomialGroupEquiv K G)).trans
    (lpRingGroupEquiv G n (CommRingCat.of (Polynomial K)))

end RingIso

section Faces

variable (K : Type u) [Field K] (G : Type u) [Group G] [Fintype G]

noncomputable abbrev FaceRing (n : ℕ) : RingCat.{u} := lpRing n (RingCat.of (Polynomial (MonoidAlgebra K G)))

noncomputable abbrev FullRing (n : ℕ) : RingCat.{u} := lpRing (n + 1) (RingCat.of (MonoidAlgebra K G))

instance isNoetherianRing_faceRing (n : ℕ) : IsNoetherianRing (FaceRing K G n) := by
  have := isNoetherianRing_lpComm_polynomial_monoidAlgebra K G n
  exact isNoetherianRing_of_ringEquiv _ (faceRingEquiv G K n).symm

lemma globalDimLE_faceRing [NeZero (Nat.card G : K)] (n : ℕ) :
    GlobalDimLE (FaceRing K G n) (n + 1) :=
  (globalDimLE_lpComm_polynomial_monoidAlgebra K G n).of_ringEquiv (faceRingEquiv G K n).symm

theorem theoremR_module [NeZero (Nat.card G : K)] (n : ℕ) (P : Type u) [AddCommGroup P]
    [Module (FullRing K G n) P] [Module.Finite (FullRing K G n) P]
    [Module.Projective (FullRing K G n) P] :
    ∃ E₀ E₁ : LocProj (faceMap n (RingCat.of (MonoidAlgebra K G)))
        (faceVar n (RingCat.of (MonoidAlgebra K G))),
      Nonempty ((P × E₁.Q') ≃ₗ[FullRing K G n] E₀.Q') :=
  theoremR_abstract (isCentralLoc_faceMap n _) (globalDimLE_faceRing K G n) P

end Faces

section Dictionary

open Matrix

variable {R : Type u} [Ring R] {α β : Type*} [Fintype α]

def vecMulLin (A : Matrix α β R) : (α → R) →ₗ[R] (β → R) where
  toFun x := x ᵥ* A
  map_add' x y := add_vecMul A x y
  map_smul' c x := smul_vecMul c x A

@[simp] lemma vecMulLin_apply (A : Matrix α β R) (x : α → R) : vecMulLin A x = x ᵥ* A := rfl

def repMat [DecidableEq α] (L : (α → R) →ₗ[R] (β → R)) : Matrix α β R :=
  fun i j ↦ L (Pi.single i 1) j

lemma linearMap_eq_vecMul [DecidableEq α] (L : (α → R) →ₗ[R] (β → R)) (x : α → R) :
    L x = x ᵥ* repMat L := by
  have hx : x = ∑ i, x i • (Pi.single i (1 : R) : α → R) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  funext k
  simp [map_sum, map_smul, vecMul, dotProduct, Finset.sum_apply, repMat]

lemma eq_of_vecMul_eq [DecidableEq α] {A B : Matrix α β R} (h : ∀ x, x ᵥ* A = x ᵥ* B) :
    A = B := by
  ext i j
  simpa [single_one_vecMul] using congrFun (h (Pi.single i 1)) j

variable [Fintype β]

abbrev imMod (e : Matrix α α R) : Submodule R (α → R) := LinearMap.range (vecMulLin e)

lemma mem_imMod {e : Matrix α α R} {y : α → R} : y ∈ imMod e ↔ ∃ x, x ᵥ* e = y := Iff.rfl

lemma vecMul_eq_self_of_mem {e : Matrix α α R} (he : e * e = e) {y : α → R}
    (hy : y ∈ imMod e) : y ᵥ* e = y := by
  obtain ⟨x, rfl⟩ := hy
  simp [vecMul_vecMul, he]

instance (e : Matrix α α R) : Module.Finite R (imMod e) := Module.Finite.range _

lemma projective_imMod {e : Matrix α α R} (he : e * e = e) : Module.Projective R (imMod e) :=
  Module.Projective.of_split (imMod e).subtype (vecMulLin e).rangeRestrict
    (LinearMap.ext fun y ↦ Subtype.ext (vecMul_eq_self_of_mem he y.2))

def MatKarIso (e : Matrix α α R) (f : Matrix β β R) : Prop :=
  ∃ (u : Matrix α β R) (v : Matrix β α R), e * u * f = u ∧ f * v * e = v ∧ u * v = e ∧ v * u = f

namespace MatKarIso

variable {γ : Type*} [Fintype γ] {e : Matrix α α R} {f : Matrix β β R} {g : Matrix γ γ R}

lemma refl (he : e * e = e) : MatKarIso e e := ⟨e, e, by simp [he], by simp [he], he, he⟩

lemma symm (h : MatKarIso e f) : MatKarIso f e :=
  let ⟨u, v, h1, h2, h3, h4⟩ := h; ⟨v, u, h2, h1, h4, h3⟩

lemma trans (he : e * e = e) (hf : f * f = f) (h : MatKarIso e f) (h' : MatKarIso f g) :
    MatKarIso e g := by
  obtain ⟨u, v, h1, h2, h3, h4⟩ := h
  obtain ⟨u', v', h1', h2', h3', h4'⟩ := h'
  have heu : e * u = u := by
    conv_lhs => rw [← h1]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, h1]
  have hvu' : f * u' = u' := by
    conv_lhs => rw [← h1']
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hf, h1']
  have huf : u * f = u := by
    conv_lhs => rw [← h1]
    rw [Matrix.mul_assoc, hf, h1]
  have hve : v * e = v := by
    conv_lhs => rw [← h2]
    rw [Matrix.mul_assoc, he, h2]
  have hg : g * g = g := by
    rw [← h4', Matrix.mul_assoc, ← Matrix.mul_assoc u' v' u', h3', hvu']
  have hu'g : u' * g = u' := by
    conv_lhs => rw [← h1']
    rw [Matrix.mul_assoc, hg, h1']
  have hgv' : g * v' = v' := by
    conv_lhs => rw [← h2']
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, h2']
  refine ⟨u * u', v' * v, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, heu, Matrix.mul_assoc, hu'g]
  · rw [← Matrix.mul_assoc, hgv', Matrix.mul_assoc, hve]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc u' v' v, h3', ← Matrix.mul_assoc, huf, h3]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc v u u', h4, ← Matrix.mul_assoc, ← h4', Matrix.mul_assoc, hvu']

lemma map {R' : Type*} [Ring R'] (φ : R →+* R') (h : MatKarIso e f) :
    MatKarIso (e.map φ) (f.map φ) := by
  obtain ⟨u, v, h1, h2, h3, h4⟩ := h
  refine ⟨u.map φ, v.map φ, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← Matrix.map_mul, h1, h2, h3, h4]

lemma fromBlocks {δ : Type*} [Fintype δ] {e' : Matrix γ γ R} {f' : Matrix δ δ R}
    (h : MatKarIso e f) (h' : MatKarIso e' f') :
    MatKarIso (Matrix.fromBlocks e 0 0 e') (Matrix.fromBlocks f 0 0 f') := by
  obtain ⟨u, v, h1, h2, h3, h4⟩ := h
  obtain ⟨u', v', h1', h2', h3', h4'⟩ := h'
  refine ⟨Matrix.fromBlocks u 0 0 u', Matrix.fromBlocks v 0 0 v', ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.fromBlocks_multiply, h1, h2, h3, h4, h1', h2', h3', h4']

end MatKarIso

def matOf [DecidableEq α] {e : Matrix α α R} {f : Matrix β β R} (φ : imMod e →ₗ[R] imMod f) :
    Matrix α β R :=
  repMat ((imMod f).subtype ∘ₗ φ ∘ₗ (vecMulLin e).rangeRestrict)

lemma vecMul_matOf [DecidableEq α] {e : Matrix α α R} {f : Matrix β β R}
    (φ : imMod e →ₗ[R] imMod f) (x : α → R) :
    x ᵥ* matOf φ = φ ((vecMulLin e).rangeRestrict x) := by
  rw [matOf, ← linearMap_eq_vecMul]
  rfl

lemma vecMul_matOf_of_mem [DecidableEq α] {e : Matrix α α R} {f : Matrix β β R} (he : e * e = e)
    (φ : imMod e →ₗ[R] imMod f) {y : α → R} (hy : y ∈ imMod e) :
    y ᵥ* matOf φ = φ ⟨y, hy⟩ := by
  have : (vecMulLin e).rangeRestrict y = ⟨y, hy⟩ := Subtype.ext (vecMul_eq_self_of_mem he hy)
  rw [vecMul_matOf, this]

lemma vecMul_mem_imMod (e : Matrix α α R) (x : α → R) : x ᵥ* e ∈ imMod e := ⟨x, rfl⟩

lemma rangeRestrict_vecMulLin (e : Matrix α α R) (x : α → R) :
    (vecMulLin e).rangeRestrict x = ⟨x ᵥ* e, vecMul_mem_imMod e x⟩ := rfl

lemma vecMul_matOf_mem [DecidableEq α] {e : Matrix α α R} {f : Matrix β β R}
    (φ : imMod e →ₗ[R] imMod f) (x : α → R) : x ᵥ* matOf φ ∈ imMod f := by
  rw [vecMul_matOf]
  exact Subtype.prop _

lemma matKarIso_aux [DecidableEq α] [DecidableEq β] {e : Matrix α α R}
    {f : Matrix β β R} (he : e * e = e) (hf : f * f = f) (φ : imMod e ≃ₗ[R] imMod f) :
    e * matOf φ.toLinearMap * f = matOf φ.toLinearMap ∧
      matOf φ.toLinearMap * matOf φ.symm.toLinearMap = e := by
  refine ⟨eq_of_vecMul_eq fun x ↦ ?_, eq_of_vecMul_eq fun x ↦ ?_⟩
  · rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_eq_self_of_mem hf (vecMul_matOf_mem _ _),
      vecMul_matOf_of_mem he _ (vecMul_mem_imMod e x), vecMul_matOf, rangeRestrict_vecMulLin]
  · have h1 : (⟨x ᵥ* matOf φ.toLinearMap, vecMul_matOf_mem _ x⟩ : imMod f) =
        φ ((vecMulLin e).rangeRestrict x) := Subtype.ext (vecMul_matOf _ x)
    rw [← vecMul_vecMul, vecMul_matOf_of_mem hf _ (vecMul_matOf_mem _ x), h1]
    simp [rangeRestrict_vecMulLin]

theorem matKarIso_of_linearEquiv [DecidableEq α] [DecidableEq β] {e : Matrix α α R}
    {f : Matrix β β R} (he : e * e = e) (hf : f * f = f) (φ : imMod e ≃ₗ[R] imMod f) :
    MatKarIso e f := by
  obtain ⟨h1, h3⟩ := matKarIso_aux he hf φ
  obtain ⟨h2, h4⟩ := matKarIso_aux hf he φ.symm
  exact ⟨_, _, h1, h2, h3, h4⟩

def imModFromBlocksEquiv (e : Matrix α α R) (f : Matrix β β R) :
    imMod (fromBlocks e 0 0 f) ≃ₗ[R] imMod e × imMod f where
  toFun y := (⟨y.1 ∘ Sum.inl, by
      obtain ⟨x, hx⟩ := y.2
      exact ⟨x ∘ Sum.inl, by rw [← hx]; simp [vecMul_fromBlocks]⟩⟩,
    ⟨y.1 ∘ Sum.inr, by
      obtain ⟨x, hx⟩ := y.2
      exact ⟨x ∘ Sum.inr, by rw [← hx]; simp [vecMul_fromBlocks]⟩⟩)
  invFun p := ⟨Sum.elim p.1.1 p.2.1, by
      obtain ⟨x₁, hx₁⟩ := p.1.2
      obtain ⟨x₂, hx₂⟩ := p.2.2
      rw [vecMulLin_apply] at hx₁ hx₂
      exact ⟨Sum.elim x₁ x₂, by simp [vecMul_fromBlocks, hx₁, hx₂]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := Subtype.ext (by simp)
  right_inv p := by simp

theorem exists_idempotent_of_projective (Q : Type*) [AddCommGroup Q] [Module R Q]
    [Module.Finite R Q] [Module.Projective R Q] :
    ∃ (r : ℕ) (e : Matrix (Fin r) (Fin r) R), e * e = e ∧ Nonempty (Q ≃ₗ[R] imMod e) := by
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' R Q
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hσ' : ∀ q, π (σ q) = q := fun q ↦ congrArg (fun g : Q →ₗ[R] Q ↦ g q) hσ
  have hσinj : Function.Injective σ := fun a b h ↦ by rw [← hσ' a, ← hσ' b, h]
  have hP : ∀ x, x ᵥ* repMat (σ ∘ₗ π) = σ (π x) := fun x ↦
    (linearMap_eq_vecMul (σ ∘ₗ π) x).symm
  refine ⟨r, repMat (σ ∘ₗ π), eq_of_vecMul_eq fun x ↦ ?_, ⟨?_⟩⟩
  · rw [← vecMul_vecMul, hP, hP, hσ']
  · refine (LinearEquiv.ofInjective σ hσinj).trans (LinearEquiv.ofEq _ _ ?_)
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := hπ q
      exact ⟨x, hP x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨π x, (hP x).symm⟩

end Dictionary

section MatrixForm

open Matrix

variable {S S' : Type u} [Ring S] [Ring S'] {ι : S →+* S'} {w : S}

lemma piMap_vecMul {α β : Type*} [Fintype α] (e : Matrix α β S) (x : α → S) :
    piMap ι β (x ᵥ* e) = piMap ι α x ᵥ* e.map ι :=
  funext fun j ↦ RingHom.map_vecMul ι e x j

variable (ι) in

def imModLoc {α : Type*} [Fintype α] (e : Matrix α α S) : imMod e →ₛₗ[ι] imMod (e.map ι) :=
  LinearMap.codRestrict _ ((piMap ι α).comp (imMod e).subtype) fun y ↦ by
    obtain ⟨x, hx⟩ := y.2
    exact ⟨piMap ι α x, by
      simp only [vecMulLin_apply, LinearMap.coe_comp, Function.comp_apply,
        Submodule.coe_subtype, ← hx, piMap_vecMul]⟩

lemma isLocMap_imModLoc (hι : IsCentralLoc ι w) {α : Type*} [Fintype α] (e : Matrix α α S) :
    IsLocMap ι w (imModLoc ι e) := by
  refine ⟨fun y' ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨x', hx'⟩ := y'.2
    obtain ⟨x, n, hx⟩ := (isLocMap_piMap hι α).surj x'
    refine ⟨⟨x ᵥ* e, vecMul_mem_imMod e x⟩, n, Subtype.ext ?_⟩
    change ι w ^ n • (y' : α → S') = piMap ι α (x ᵥ* e)
    rw [piMap_vecMul, ← hx, ← hx', vecMulLin_apply, smul_vecMul]
  · obtain ⟨n, hn⟩ := (isLocMap_piMap hι α).ker y (congrArg Subtype.val hy)
    exact ⟨n, Subtype.ext hn⟩

lemma map_idempotent {α : Type*} [Fintype α] {e : Matrix α α S} (he : e * e = e) :
    e.map ι * e.map ι = e.map ι := by
  rw [← Matrix.map_mul, he]

lemma fromBlocks_idempotent {α β : Type*} [Fintype α] [Fintype β] {e : Matrix α α S'}
    {f : Matrix β β S'} (he : e * e = e) (hf : f * f = f) :
    fromBlocks e 0 0 f * fromBlocks e 0 0 f = fromBlocks e 0 0 f := by
  rw [fromBlocks_multiply]
  simp [he, hf]

lemma LocProj.exists_idempotent (hι : IsCentralLoc ι w) (E : LocProj ι w) :
    ∃ (r : ℕ) (e : Matrix (Fin r) (Fin r) S), e * e = e ∧
      Nonempty (E.Q' ≃ₗ[S'] imMod (e.map ι)) := by
  obtain ⟨r, e, he, ⟨ψ⟩⟩ := exists_idempotent_of_projective (R := S) E.Q
  exact ⟨r, e, he, ⟨locEquiv hι (E.isLocMap.comp_equiv ψ.symm) (isLocMap_imModLoc hι e)⟩⟩

theorem theoremR_matrix_abstract [IsNoetherianRing S] (hι : IsCentralLoc ι w) {d : ℕ}
    (hgl : GlobalDimLE S d) {α : Type u} [Fintype α] [DecidableEq α] (e : Matrix α α S')
    (he : e * e = e) :
    ∃ (r₀ r₁ : ℕ) (e₀ : Matrix (Fin r₀) (Fin r₀) S) (e₁ : Matrix (Fin r₁) (Fin r₁) S),
      e₀ * e₀ = e₀ ∧ e₁ * e₁ = e₁ ∧
        MatKarIso (fromBlocks e 0 0 (e₁.map ι)) (e₀.map ι) := by
  have := projective_imMod he
  obtain ⟨E₀, E₁, ⟨φ⟩⟩ := theoremR_abstract hι hgl (imMod e)
  obtain ⟨r₀, e₀, he₀, ⟨ψ₀⟩⟩ := E₀.exists_idempotent hι
  obtain ⟨r₁, e₁, he₁, ⟨ψ₁⟩⟩ := E₁.exists_idempotent hι
  refine ⟨r₀, r₁, e₀, e₁, he₀, he₁, matKarIso_of_linearEquiv
    (fromBlocks_idempotent he (map_idempotent he₁)) (map_idempotent he₀) ?_⟩
  exact (imModFromBlocksEquiv e (e₁.map ι)).trans
    ((((LinearEquiv.refl S' _).prodCongr ψ₁.symm).trans φ).trans ψ₀)

end MatrixForm

instance instNeZeroNatCard (K : Type*) [Field K] [CharZero K] (G : Type*) [Finite G]
    [Nonempty G] :
    NeZero (Nat.card G : K) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

section Final

variable (K : Type u) [Field K] (G : Type u) [Group G] [Fintype G] [NeZero (Nat.card G : K)]

open Matrix in

theorem theoremR_matrix (n : ℕ) {α : Type u} [Fintype α] [DecidableEq α]
    (e : Matrix α α (FullRing K G n)) (he : e * e = e) :
    ∃ (r₀ r₁ : ℕ) (e₀ : Matrix (Fin r₀) (Fin r₀) (FaceRing K G n))
      (e₁ : Matrix (Fin r₁) (Fin r₁) (FaceRing K G n)),
      e₀ * e₀ = e₀ ∧ e₁ * e₁ = e₁ ∧
        MatKarIso (fromBlocks e 0 0 (e₁.map (faceMap n (RingCat.of (MonoidAlgebra K G)))))
          (e₀.map (faceMap n (RingCat.of (MonoidAlgebra K G)))) :=
  theoremR_matrix_abstract (isCentralLoc_faceMap n _) (globalDimLE_faceRing K G n) e he

end Final

example (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] (i n m : ℕ)
    (e : Matrix (Fin m) (Fin m) (FullRing ℚ (G i) n)) (he : e * e = e) :
    ∃ (r₀ r₁ : ℕ) (e₀ : Matrix (Fin r₀) (Fin r₀) (FaceRing ℚ (G i) n))
      (e₁ : Matrix (Fin r₁) (Fin r₁) (FaceRing ℚ (G i) n)),
      e₀ * e₀ = e₀ ∧ e₁ * e₁ = e₁ ∧
        MatKarIso (Matrix.fromBlocks e 0 0 (e₁.map (faceMap n (RingCat.of (MonoidAlgebra ℚ (G i))))))
          (e₀.map (faceMap n (RingCat.of (MonoidAlgebra ℚ (G i))))) :=
  theoremR_matrix ℚ (G i) n e he

end HSFormal.LTheory.Reg

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.Laurent
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive

noncomputable section

universe v u v' u' v'' u''

structure AddStr (α : Type u) where
  [cat : Category.{v} α]
  [preadd : Preadditive α]
  [biprod : HasFiniteBiproducts α]

structure AddCat where
  
  carrier : Type u
  
  str : AddStr.{v} carrier

namespace AddCat

instance : CoeSort AddCat.{v, u} (Type u) := ⟨carrier⟩

instance category (D : AddCat.{v, u}) : Category.{v} D.carrier := D.str.cat

instance preadditive (D : AddCat.{v, u}) : Preadditive D.carrier := D.str.preadd

instance hasFiniteBiproducts (D : AddCat.{v, u}) : HasFiniteBiproducts D.carrier := D.str.biprod

instance hasBinaryBiproducts (D : AddCat.{v, u}) : HasBinaryBiproducts D.carrier :=
  hasBinaryBiproducts_of_finite_biproducts _

abbrev Mor (D : AddCat.{v, u}) (X Y : D.carrier) : Type v := X ⟶ Y

abbrev idMor (D : AddCat.{v, u}) (X : D.carrier) : D.Mor X X := 𝟙 X

abbrev of (α : Type u) [Category.{v} α] [Preadditive α] [HasFiniteBiproducts α] :
    AddCat.{v, u} :=
  ⟨α, {}⟩

lemma of_carrier (α : Type u) [Category.{v} α] [Preadditive α] [HasFiniteBiproducts α] :
    (of α).carrier = α := rfl

lemma eta (D : AddCat.{v, u}) : (⟨D.carrier, D.str⟩ : AddCat.{v, u}) = D := rfl

end AddCat

class InstBox {ι : Sort _} (_ : ι) (β : Sort _) where val : β
class InstBox2 {ι₁ : Sort _} {ι₂ : Sort _} (_ : ι₁) (_ : ι₂) (β : Sort _) where val : β
instance toAddCatBox (Y : LTheory.InvCat) : InstBox Y AddCat.{0, 0} := ⟨⟨Y.carrier, {}⟩⟩
abbrev InvCat.toAddCat (Y : LTheory.InvCat) : AddCat.{0, 0} := (toAddCatBox Y).val

instance : Coe LTheory.InvCat AddCat.{0, 0} := ⟨LTheory.InvCat.toAddCat⟩

lemma InvCat.toAddCat_carrier (Y : LTheory.InvCat) : (Y : AddCat.{0, 0}).carrier = Y.carrier := rfl

unif_hint toAddCat_carrier_hint (D : AddCat.{0, 0}) (Y : LTheory.InvCat) where
  D =?= LTheory.InvCat.toAddCat Y
  ⊢ AddCat.carrier D =?= LTheory.InvCat.carrier Y

namespace Laurent

variable {D : AddCat.{v, u}}

def conv {X Y Z : D} : (ℤ →₀ D.Mor X Y) →+ (ℤ →₀ D.Mor Y Z) →+ (ℤ →₀ D.Mor X Z) :=
  Finsupp.liftAddHom fun i ↦
    (Finsupp.liftAddHom fun j ↦
      ((Preadditive.compHom : D.Mor X Y →+ D.Mor Y Z →+ D.Mor X Z).compr₂
        (Finsupp.singleAddHom (i + j))).flip).flip

lemma conv_single_single {X Y Z : D} (i j : ℤ) (a : D.Mor X Y) (b : D.Mor Y Z) :
    conv (Finsupp.single i a) (Finsupp.single j b) = Finsupp.single (i + j) (a ≫ b) := by
  simp [conv]; rfl

lemma conv_assoc {X Y Z T : D} (f : ℤ →₀ D.Mor X Y) (g : ℤ →₀ D.Mor Y Z) (h : ℤ →₀ D.Mor Z T) :
    conv (conv f g) h = conv f (conv g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, AddMonoidHom.add_apply, hf, hf']
  | single i a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, AddMonoidHom.add_apply, hg, hg']
    | single j b =>
      induction h using Finsupp.induction_linear with
      | zero => simp
      | add h h' hh hh' => simp only [map_add, hh, hh']
      | single k c => simp only [conv_single_single, assoc, add_assoc]

lemma conv_single_zero_left {X Y Z : D} (a : D.Mor X Y) (g : ℤ →₀ D.Mor Y Z) :
    conv (Finsupp.single 0 a) g = g.mapRange (fun b ↦ a ≫ b) (comp_zero) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' hg hg' =>
    rw [map_add, hg, hg', Finsupp.mapRange_add (fun _ _ ↦ comp_add _ _ _ _ _ _)]
  | single j b => rw [conv_single_single, zero_add, Finsupp.mapRange_single]

lemma conv_single_zero_right {X Y Z : D} (f : ℤ →₀ D.Mor X Y) (b : D.Mor Y Z) :
    conv f (Finsupp.single 0 b) = f.mapRange (fun a ↦ a ≫ b) (zero_comp) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' =>
    rw [map_add, AddMonoidHom.add_apply, hf, hf',
      Finsupp.mapRange_add (fun _ _ ↦ add_comp _ _ _ _ _ _)]
  | single i a => rw [conv_single_single, add_zero, Finsupp.mapRange_single]

lemma conv_apply_sum {X Y Z : D} (f : ℤ →₀ D.Mor X Y) (g : ℤ →₀ D.Mor Y Z) (n : ℤ) :
    conv f g n = f.sum fun i a ↦ a ≫ g (n - i) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' =>
    rw [map_add, AddMonoidHom.add_apply, Finsupp.add_apply, hf, hf',
      Finsupp.sum_add_index' (fun _ ↦ zero_comp) (fun _ _ _ ↦ add_comp _ _ _ _ _ _)]
  | single i a =>
    rw [Finsupp.sum_single_index zero_comp]
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' => rw [map_add, Finsupp.add_apply, hg, hg', Finsupp.add_apply, comp_add]
    | single j b =>
      rw [conv_single_single, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : i + j = n
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega), comp_zero]

lemma conv_apply {X Y Z : D} (f : ℤ →₀ D.Mor X Y) (g : ℤ →₀ D.Mor Y Z) (n : ℤ) (s : Finset ℤ)
    (hs : f.support ⊆ s) : conv f g n = ∑ i ∈ s, f i ≫ g (n - i) := by
  rw [conv_apply_sum, Finsupp.sum_of_support_subset f hs (fun i a ↦ a ≫ g (n - i))
    fun _ _ ↦ zero_comp]

variable (D) in

def Obj : Type u := D.carrier

local instance categoryObj : Category.{v} (Obj D) where
  Hom (X Y : D) := ℤ →₀ D.Mor X Y
  id (X : D) := Finsupp.single 0 (𝟙 X)
  comp {X Y Z : D} f g := conv f g
  id_comp {X Y : D} f := by
    rw [conv_single_zero_left]
    ext n
    simp
  comp_id {X Y : D} f := by
    rw [conv_single_zero_right]
    ext n
    simp
  assoc {X Y Z T : D} f g h := conv_assoc f g h

local instance preadditiveObj : Preadditive (Obj D) where
  homGroup (X Y : D) := inferInstanceAs (AddCommGroup (ℤ →₀ D.Mor X Y))
  add_comp {X Y Z : D} (f f' : ℤ →₀ D.Mor X Y) (g : ℤ →₀ D.Mor Y Z) :=
    DFunLike.congr_fun (map_add conv f f') g
  comp_add {X Y Z : D} (f : ℤ →₀ D.Mor X Y) (g g' : ℤ →₀ D.Mor Y Z) := map_add (conv f) g g'

abbrev inclObj : D.carrier ⥤ Obj D where
  obj X := X
  map f := Finsupp.single 0 f
  map_id _ := rfl
  map_comp f g := by
    change _ = conv _ _
    rw [conv_single_single, add_zero]

instance : (inclObj (D := D)).Additive where
  map_add := Finsupp.single_add _ _ _

lemma hasBinaryBiproducts_obj : HasBinaryBiproducts (Obj D) :=
  ⟨fun (X Y : D) ↦ HasBinaryBiproduct.mk
    { bicone := inclObj.mapBinaryBicone (BinaryBiproduct.bicone X Y)
      isBilimit := isBinaryBilimitOfTotal _ <| by
        change conv (Finsupp.single 0 (biprod.fst : D.Mor (X ⊞ Y) X))
            (Finsupp.single 0 (biprod.inl : D.Mor X (X ⊞ Y))) +
          conv (Finsupp.single 0 (biprod.snd : D.Mor (X ⊞ Y) Y))
            (Finsupp.single 0 (biprod.inr : D.Mor Y (X ⊞ Y))) = Finsupp.single 0 (𝟙 (X ⊞ Y))
        rw [conv_single_single, conv_single_single, ← Finsupp.single_add, add_zero,
          biprod.total] }⟩

open ZeroObject in
lemma hasFiniteBiproducts_obj : HasFiniteBiproducts (Obj D) := by
  have := hasBinaryBiproducts_obj (D := D)
  have : HasZeroObject (Obj D) :=
    ⟨⟨inclObj.obj (0 : D.carrier), inclObj.map_isZero (isZero_zero _)⟩⟩
  exact hasFiniteBiproducts_of_binary

variable (D) in

def str : AddStr.{v} D.carrier :=
  @AddStr.mk (Obj D) categoryObj preadditiveObj hasFiniteBiproducts_obj

end Laurent

instance laurentBox (D : AddCat.{v, u}) : InstBox D AddCat.{v, u} := ⟨⟨D.carrier, Laurent.str D⟩⟩
abbrev Laurent (D : AddCat.{v, u}) : AddCat.{v, u} := (laurentBox D).val

namespace Laurent

variable {D : AddCat.{v, u}} {D' : AddCat.{v', u'}} {D'' : AddCat.{v'', u''}}
  {X Y Z : Laurent D}

lemma carrier_eq (D : AddCat.{v, u}) : (Laurent D).carrier = D.carrier := rfl

def toFinsupp : (Laurent D).Mor X Y ≃+ (ℤ →₀ D.Mor X Y) := AddEquiv.refl _

lemma toFinsupp_comp (f : (Laurent D).Mor X Y) (g : (Laurent D).Mor Y Z) :
    toFinsupp (f ≫ g) = conv (toFinsupp f) (toFinsupp g) := rfl

lemma toFinsupp_id (X : Laurent D) : toFinsupp (𝟙 X) = Finsupp.single 0 (D.idMor X) := rfl

def coeff (n : ℤ) : (Laurent D).Mor X Y →+ D.Mor X Y :=
  (Finsupp.applyAddHom n).comp toFinsupp.toAddMonoidHom

lemma coeff_apply (n : ℤ) (f : (Laurent D).Mor X Y) : coeff n f = toFinsupp f n := rfl

lemma ext {f g : (Laurent D).Mor X Y} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  toFinsupp.injective (Finsupp.ext h)

lemma ext_iff {f g : (Laurent D).Mor X Y} : f = g ↔ ∀ n, coeff n f = coeff n g := ⟨fun h n => h ▸ rfl, ext⟩
def support (f : (Laurent D).Mor X Y) : Finset ℤ := (toFinsupp f).support

lemma mem_support_iff {f : (Laurent D).Mor X Y} {n : ℤ} : n ∈ support f ↔ coeff n f ≠ 0 :=
  Finsupp.mem_support_iff

lemma coeff_eq_zero_of_notMem_support {f : (Laurent D).Mor X Y} {n : ℤ} (h : n ∉ support f) :
    coeff n f = 0 :=
  Finsupp.notMem_support_iff.mp h

def single (n : ℤ) (a : D.Mor X Y) : (Laurent D).Mor X Y := toFinsupp.symm (Finsupp.single n a)

lemma coeff_single (n m : ℤ) (a : D.Mor X Y) :
    coeff m (single n a) = if n = m then a else 0 :=
  Finsupp.single_apply

@[simp] lemma coeff_single_self (n : ℤ) (a : D.Mor X Y) : coeff n (single n a) = a :=
  Finsupp.single_eq_same

lemma coeff_single_ne {n m : ℤ} (h : n ≠ m) (a : D.Mor X Y) : coeff m (single n a) = 0 :=
  Finsupp.single_eq_of_ne' h

@[simp] lemma single_zero (n : ℤ) : single n (0 : D.Mor X Y) = 0 := by
  simp [single]

lemma single_add (n : ℤ) (a b : D.Mor X Y) : single n (a + b) = single n a + single n b := by
  simp [single, Finsupp.single_add]

lemma single_neg (n : ℤ) (a : D.Mor X Y) : single n (-a) = -single n a := by
  simp [single]

lemma single_sub (n : ℤ) (a b : D.Mor X Y) : single n (a - b) = single n a - single n b := by
  simp [single, Finsupp.single_sub]

lemma induction_linear {motive : (Laurent D).Mor X Y → Prop} (f : (Laurent D).Mor X Y)
    (zero : motive 0) (add : ∀ f g, motive f → motive g → motive (f + g))
    (single : ∀ n a, motive (single n a)) : motive f := by
  obtain ⟨f, rfl⟩ := toFinsupp.symm.surjective f
  induction f using Finsupp.induction_linear with
  | zero => exact zero
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | single n a => exact single n a

lemma single_comp_single (m n : ℤ) (a : D.Mor X Y) (b : D.Mor Y Z) :
    single m a ≫ single n b = single (m + n) (a ≫ b) :=
  conv_single_single m n a b

lemma id_eq_single (X : Laurent D) : 𝟙 X = single 0 (D.idMor X) := rfl

@[simp] lemma coeff_zero (n : ℤ) : coeff n (0 : (Laurent D).Mor X Y) = 0 := rfl

lemma coeff_add (n : ℤ) (f g : (Laurent D).Mor X Y) : coeff n (f + g) = coeff n f + coeff n g :=
  map_add _ _ _

lemma coeff_sub (n : ℤ) (f g : (Laurent D).Mor X Y) : coeff n (f - g) = coeff n f - coeff n g :=
  map_sub _ _ _

lemma coeff_neg (n : ℤ) (f : (Laurent D).Mor X Y) : coeff n (-f) = -coeff n f :=
  map_neg _ _

lemma coeff_sum {ι : Type*} (s : Finset ι) (n : ℤ) (f : ι → (Laurent D).Mor X Y) :
    coeff n (∑ i ∈ s, f i) = ∑ i ∈ s, coeff n (f i) :=
  map_sum _ _ _

lemma coeff_comp (f : (Laurent D).Mor X Y) (g : (Laurent D).Mor Y Z) (n : ℤ) (s : Finset ℤ)
    (hs : support f ⊆ s) : coeff n (f ≫ g) = ∑ i ∈ s, coeff i f ≫ coeff (n - i) g :=
  conv_apply _ _ n s hs

lemma coeff_comp_mem (f : (Laurent D).Mor X Y) (g : (Laurent D).Mor Y Z)
    (S : AddSubmonoid (D.Mor X Z)) (h : ∀ i j, coeff i f ≫ coeff j g ∈ S) (n : ℤ) :
    coeff n (f ≫ g) ∈ S := by
  rw [coeff_comp f g n _ subset_rfl]
  exact S.sum_mem fun i _ ↦ h _ _

lemma coeff_id (n : ℤ) (X : Laurent D) :
    coeff n (𝟙 X) = if (0 : ℤ) = n then D.idMor X else 0 :=
  coeff_single 0 n _

variable (D) in

abbrev incl : D.carrier ⥤ (Laurent D).carrier := inclObj

@[simp] lemma incl_obj (X : D) : (incl D).obj X = X := rfl

lemma incl_map (a : D.Mor X Y) : (incl D).map a = single 0 a := rfl

instance : (incl D).Additive where
  map_add {X Y f g} := single_add (X := X) (Y := Y) 0 f g

lemma coeff_incl (n : ℤ) (a : D.Mor X Y) :
    coeff n ((incl D).map a) = if (0 : ℤ) = n then a else 0 :=
  coeff_single 0 n a

@[simp] lemma coeff_zero_incl (a : D.Mor X Y) : coeff 0 ((incl D).map a) = a :=
  coeff_single_self 0 a

instance : (incl D).Faithful where
  map_injective {X Y} a b h := by
    have := congrArg (coeff (X := X) (Y := Y) 0) h
    rwa [coeff_zero_incl, coeff_zero_incl] at this

lemma incl_comp_single (a : D.Mor X Y) (n : ℤ) (b : D.Mor Y Z) :
    (incl D).map a ≫ single n b = single n (a ≫ b) := by
  rw [incl_map, single_comp_single, zero_add]

lemma single_comp_incl (n : ℤ) (a : D.Mor X Y) (b : D.Mor Y Z) :
    single n a ≫ (incl D).map b = single n (a ≫ b) := by
  rw [incl_map, single_comp_single, add_zero]

lemma coeff_incl_comp (a : D.Mor X Y) (f : (Laurent D).Mor Y Z) (n : ℤ) :
    coeff n ((incl D).map a ≫ f) = a ≫ coeff n f := by
  induction f using induction_linear with
  | zero => rw [comp_zero, coeff_zero, coeff_zero, comp_zero]
  | add f g hf hg => rw [comp_add, coeff_add, coeff_add, hf, hg, comp_add]
  | single m b =>
    rw [incl_comp_single, coeff_single, coeff_single]
    split_ifs <;> simp

lemma coeff_comp_incl (f : (Laurent D).Mor X Y) (b : D.Mor Y Z) (n : ℤ) :
    coeff n (f ≫ (incl D).map b) = coeff n f ≫ b := by
  induction f using induction_linear with
  | zero => rw [zero_comp, coeff_zero, coeff_zero, zero_comp]
  | add f g hf hg => rw [add_comp, coeff_add, coeff_add, hf, hg, add_comp]
  | single m a =>
    rw [single_comp_incl, coeff_single, coeff_single]
    split_ifs <;> simp

def T (n : ℤ) (X : Laurent D) : (Laurent D).Mor X X := single n (D.idMor X)

lemma T_zero (X : Laurent D) : T 0 X = 𝟙 X := rfl

lemma T_comp_T (m n : ℤ) (X : Laurent D) : T m X ≫ T n X = T (m + n) X := by
  rw [T, T, single_comp_single]
  exact congrArg _ (id_comp _)

lemma T_comp_T_neg (n : ℤ) (X : Laurent D) : T n X ≫ T (-n) X = 𝟙 X := by
  rw [T_comp_T, add_neg_cancel, T_zero]

lemma T_neg_comp_T (n : ℤ) (X : Laurent D) : T (-n) X ≫ T n X = 𝟙 X := by
  rw [T_comp_T, neg_add_cancel, T_zero]

lemma T_comm (n : ℤ) (f : (Laurent D).Mor X Y) : T n X ≫ f = f ≫ T n Y := by
  induction f using induction_linear with
  | zero => change conv (T n X) 0 = conv 0 (T n Y); rw [map_zero, map_zero]; rfl
  | add f g hf hg => rw [comp_add, add_comp, hf, hg]
  | single m a =>
    rw [T, T, single_comp_single, single_comp_single, add_comm]
    exact congrArg _ ((id_comp a).trans (comp_id a).symm)

lemma single_eq_incl_comp_T (n : ℤ) (a : D.Mor X Y) : single n a = (incl D).map a ≫ T n Y := by
  rw [T, incl_comp_single]
  exact congrArg _ (comp_id a).symm

lemma coeff_T_comp (m n : ℤ) (f : (Laurent D).Mor X Y) :
    coeff m (T n X ≫ f) = coeff (m - n) f := by
  induction f using induction_linear with
  | zero => change coeff m (conv (T n X) 0) = coeff (m - n) 0; rw [map_zero]; rfl
  | add f g hf hg => rw [comp_add, coeff_add, coeff_add, hf, hg]
  | single k a =>
    rw [T, single_comp_single, coeff_single, coeff_single]
    by_cases h : k = m - n
    · rw [if_pos (by omega), if_pos h]
      exact id_comp a
    · rw [if_neg (by omega), if_neg h]

def TIso (n : ℤ) (X : Laurent D) : X ≅ X where
  hom := T n X
  inv := T (-n) X
  hom_inv_id := T_comp_T_neg n X
  inv_hom_id := T_neg_comp_T n X

@[simp] lemma TIso_hom.{_lu0, _lu1} : ∀ {D : HSFormal.LTheory.AddCat.{_lu0, _lu1}} (n : ℤ) (X : HSFormal.LTheory.AddCat.carrier.{_lu0, _lu1} (HSFormal.LTheory.Laurent.{_lu0, _lu1} D)), Eq.{_lu0 + 1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HSFormal.LTheory.Laurent.TIso.{_lu0, _lu1} n X)) (HSFormal.LTheory.Laurent.T.{_lu0, _lu1} n X) := by intros; rfl
@[simp] lemma TIso_inv.{_lu0, _lu1} : ∀ {D : HSFormal.LTheory.AddCat.{_lu0, _lu1}} (n : ℤ) (X : HSFormal.LTheory.AddCat.carrier.{_lu0, _lu1} (HSFormal.LTheory.Laurent.{_lu0, _lu1} D)), Eq.{_lu0 + 1} (CategoryTheory.Iso.inv.{_lu0, _lu1} (HSFormal.LTheory.Laurent.TIso.{_lu0, _lu1} n X)) (HSFormal.LTheory.Laurent.T.{_lu0, _lu1} (Neg.neg.{0} n) X) := by intros; rfl
abbrev map (F : D.carrier ⥤ D'.carrier) [F.Additive] : (Laurent D).carrier ⥤ (Laurent D').carrier where
  obj X := F.obj X
  map {X Y} f := toFinsupp.symm ((toFinsupp f).mapRange F.map (F.map_zero _ _))
  map_id X := by
    apply toFinsupp.injective
    erw [toFinsupp_id, toFinsupp_id]; simp only [AddEquiv.apply_symm_apply, Finsupp.mapRange_single]
    exact show Finsupp.single 0 (F.map (D.idMor X)) = Finsupp.single 0 (D'.idMor (F.obj X)) from congrArg (Finsupp.single 0) (F.map_id X)
  map_comp {X Y Z} f g := by
    apply ext
    intro n
    rw [coeff_comp _ _ n (support f) (fun i hi ↦ by
      simp only [support, AddEquiv.apply_symm_apply, Finsupp.mem_support_iff,
        Finsupp.mapRange_apply, ne_eq] at hi ⊢
      exact fun h ↦ hi (by rw [h, F.map_zero]))]
    simp only [coeff_apply, toFinsupp_comp, AddEquiv.apply_symm_apply, Finsupp.mapRange_apply]
    change F.map ((conv (toFinsupp f) (toFinsupp g)) n) = _; rw [conv_apply _ _ n (support f) subset_rfl, F.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ F.map_comp _ _

variable (F : D.carrier ⥤ D'.carrier) [F.Additive]

@[simp] lemma map_obj (X : Laurent D) : (map F).obj X = F.obj X := rfl

@[simp] lemma coeff_map (n : ℤ) (f : (Laurent D).Mor X Y) :
    coeff n ((map F).map f) = F.map (coeff n f) := by
  simp [coeff_apply, map]

instance : (map F).Additive where
  map_add {X Y f g} := ext fun n ↦ by
    rw [coeff_map, coeff_add, coeff_add, coeff_map, coeff_map, F.map_add]

lemma map_single (n : ℤ) (a : D.Mor X Y) : (map F).map (single n a) = single n (F.map a) :=
  ext fun m ↦ by rw [coeff_map, coeff_single, coeff_single]; split_ifs <;> simp

lemma map_incl (a : D.Mor X Y) : (map F).map ((incl D).map a) = (incl D').map (F.map a) :=
  map_single F 0 a

lemma map_T (n : ℤ) (X : Laurent D) : (map F).map (T n X) = T n (F.obj X) := by
  rw [T, map_single]
  exact congrArg _ (F.map_id X)

lemma map_id_map (f : (Laurent D).Mor X Y) : (map (𝟭 D.carrier)).map f = f :=
  ext fun n ↦ by rw [coeff_map]; rfl

lemma map_comp_map (G : D'.carrier ⥤ D''.carrier) [G.Additive] (f : (Laurent D).Mor X Y) :
    (map (F ⋙ G)).map f = (map G).map ((map F).map f) :=
  ext fun n ↦ by rw [coeff_map, coeff_map G, coeff_map F]; rfl

def mapNatTrans {F G : D.carrier ⥤ D'.carrier} [F.Additive] [G.Additive] (η : F ⟶ G) :
    map F ⟶ map G where
  app X := (incl D').map (η.app X)
  naturality {X Y} f := ext fun n ↦ by
    change coeff n ((map F).map f ≫ (incl D').map (η.app Y)) =
      coeff n ((incl D').map (η.app X) ≫ (map G).map f)
    rw [coeff_comp_incl, coeff_incl_comp, coeff_map, coeff_map, η.naturality]

@[simp] lemma mapNatTrans_app.{_lu0, _lu1, _lu2, _lu3} : ∀ {D : HSFormal.LTheory.AddCat.{_lu0, _lu1}} {D' : HSFormal.LTheory.AddCat.{_lu2, _lu3}} {F G : CategoryTheory.Functor.{_lu0, _lu2, _lu1, _lu3} (HSFormal.LTheory.AddCat.carrier.{_lu0, _lu1} D) (HSFormal.LTheory.AddCat.carrier.{_lu2, _lu3} D')} [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu2, _lu3} F] [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu2, _lu3} G] (η : Quiver.Hom.{max _lu1 _lu2, max (max (max _lu1 _lu3) _lu0) _lu2} F G) (X : HSFormal.LTheory.AddCat.carrier.{_lu0, _lu1} (HSFormal.LTheory.Laurent.{_lu0, _lu1} D)), Eq.{_lu2 + 1} (CategoryTheory.NatTrans.app.{_lu0, _lu2, _lu1, _lu3} (HSFormal.LTheory.Laurent.mapNatTrans.{_lu0, _lu1, _lu2, _lu3} η) X) (CategoryTheory.Functor.map.{_lu2, _lu2, _lu3, _lu3} (HSFormal.LTheory.Laurent.incl.{_lu2, _lu3} D') (CategoryTheory.NatTrans.app.{_lu0, _lu2, _lu1, _lu3} η X)) := by intros; rfl
def fullyFaithfulMap {F : D.carrier ⥤ D'.carrier} [F.Additive] (hF : F.FullyFaithful) :
    (map F).FullyFaithful where
  preimage {X Y} f := toFinsupp.symm ((toFinsupp f).mapRange hF.preimage
    (hF.map_injective (by rw [hF.map_preimage, F.map_zero])))
  map_preimage {X Y} f := ext fun n ↦ by
    rw [coeff_map]
    simp [coeff_apply]
  preimage_map {X Y} f := ext fun n ↦ by
    simp only [coeff_apply, AddEquiv.apply_symm_apply, Finsupp.mapRange_apply]
    exact hF.preimage_map _

instance [F.Faithful] : (map F).Faithful where
  map_injective {X Y} f g h := ext fun n ↦ F.map_injective <| by
    rw [← coeff_map, ← coeff_map, h]

end Laurent

abbrev LpowStr : ℕ → (D : AddCat.{v, u}) → AddStr.{v} D.carrier
  | 0, D => D.str
  | l + 1, D => LpowStr l (Laurent D)

instance lpowBox (l : ℕ) (D : AddCat.{v, u}) : InstBox2 l D AddCat.{v, u} := ⟨⟨D.carrier, LpowStr l D⟩⟩
abbrev Lpow (l : ℕ) (D : AddCat.{v, u}) : AddCat.{v, u} := (lpowBox l D).val

theorem Lpow_zero (D : AddCat.{v, u}) : Lpow 0 D = D := rfl

theorem Lpow_succ (l : ℕ) (D : AddCat.{v, u}) : Lpow (l + 1) D = Lpow l (Laurent D) := rfl

theorem Lpow_carrier (l : ℕ) (D : AddCat.{v, u}) : (Lpow l D).carrier = D.carrier := rfl

theorem Lpow_one (D : AddCat.{v, u}) : Lpow 1 D = Laurent D := rfl

namespace Lpow

def mapHom : ∀ (l : ℕ) {D : AddCat.{v, u}} {D' : AddCat.{v', u'}} (F : D.carrier ⥤ D'.carrier)
    [F.Additive] {X Y : Lpow l D}, (Lpow l D).Mor X Y → (Lpow l D').Mor (F.obj X) (F.obj Y)
  | 0, _, _, F, _, _, _, f => F.map f
  | l + 1, _, _, F, _, _, _, f => mapHom l (Laurent.map F) f

lemma mapHom_id : ∀ (l : ℕ) {D : AddCat.{v, u}} {D' : AddCat.{v', u'}}
    (F : D.carrier ⥤ D'.carrier) [F.Additive] (X : Lpow l D),
    mapHom l F (𝟙 X) = (Lpow l D').idMor (F.obj X)
  | 0, _, _, F, _, X => F.map_id X
  | l + 1, _, _, F, _, X => mapHom_id l (Laurent.map F) X

lemma mapHom_comp : ∀ (l : ℕ) {D : AddCat.{v, u}} {D' : AddCat.{v', u'}}
    (F : D.carrier ⥤ D'.carrier) [F.Additive] {X Y Z : Lpow l D} (f : (Lpow l D).Mor X Y)
    (g : (Lpow l D).Mor Y Z), mapHom l F (f ≫ g) = mapHom l F f ≫ mapHom l F g
  | 0, _, _, F, _, _, _, _, f, g => F.map_comp f g
  | l + 1, _, _, F, _, _, _, _, f, g => mapHom_comp l (Laurent.map F) f g

lemma mapHom_add : ∀ (l : ℕ) {D : AddCat.{v, u}} {D' : AddCat.{v', u'}}
    (F : D.carrier ⥤ D'.carrier) [F.Additive] {X Y : Lpow l D} (f g : (Lpow l D).Mor X Y),
    mapHom l F (f + g) = mapHom l F f + mapHom l F g
  | 0, _, _, F, _, _, _, _, _ => F.map_add
  | l + 1, _, _, F, _, _, _, f, g => mapHom_add l (Laurent.map F) f g

variable {D : AddCat.{v, u}} {D' : AddCat.{v', u'}} {D'' : AddCat.{v'', u''}}

abbrev map (l : ℕ) (F : D.carrier ⥤ D'.carrier) [F.Additive] :
    (Lpow l D).carrier ⥤ (Lpow l D').carrier where
  obj X := F.obj X
  map f := mapHom l F f
  map_id X := mapHom_id l F X
  map_comp f g := mapHom_comp l F f g

@[simp] lemma map_obj (l : ℕ) (F : D.carrier ⥤ D'.carrier) [F.Additive] (X : Lpow l D) :
    (map l F).obj X = F.obj X := rfl

lemma map_zero_eq (F : D.carrier ⥤ D'.carrier) [F.Additive] : map 0 F = F := rfl

lemma map_succ_eq (l : ℕ) (F : D.carrier ⥤ D'.carrier) [F.Additive] :
    map (l + 1) F = map l (Laurent.map F) := rfl

instance (l : ℕ) (F : D.carrier ⥤ D'.carrier) [F.Additive] : (map l F).Additive where
  map_add {_ _ f g} := mapHom_add l F f g

instance instAdditiveMapSucc (l : ℕ) {D : AddCat.{v, u}} {D' : AddCat.{v', u'}}
    (F : (Laurent D).carrier ⥤ D'.carrier) [F.Additive] :
    Functor.Additive (C := (Lpow (l + 1) D).carrier) (D := (Lpow l D').carrier)
      (map (D := Laurent D) (D' := D') l F) where
  map_add {_ _ f g} := mapHom_add l F f g

lemma map_congr (l : ℕ) {F G : D.carrier ⥤ D'.carrier} [F.Additive] [G.Additive] (h : F = G) :
    map l F = map l G := by
  subst h; rfl

def inclHom : ∀ (l : ℕ) {D : AddCat.{v, u}} {X Y : D}, D.Mor X Y → (Lpow l D).Mor X Y
  | 0, _, _, _, f => f
  | l + 1, D, _, _, f => inclHom l ((Laurent.incl D).map f)

lemma inclHom_id : ∀ (l : ℕ) {D : AddCat.{v, u}} (X : D),
    inclHom l (𝟙 X) = (Lpow l D).idMor X
  | 0, _, _ => rfl
  | l + 1, D, X => by
    change inclHom l ((Laurent.incl D).map (𝟙 X)) = _
    rw [(Laurent.incl D).map_id]
    exact inclHom_id l (D := Laurent D) X

lemma inclHom_comp : ∀ (l : ℕ) {D : AddCat.{v, u}} {X Y Z : D} (f : D.Mor X Y) (g : D.Mor Y Z),
    inclHom l (f ≫ g) = inclHom l f ≫ inclHom l g
  | 0, _, _, _, _, _, _ => rfl
  | l + 1, D, _, _, _, f, g => by
    change inclHom l ((Laurent.incl D).map (f ≫ g)) = _
    rw [(Laurent.incl D).map_comp]
    exact inclHom_comp l (D := Laurent D) _ _

lemma inclHom_add : ∀ (l : ℕ) {D : AddCat.{v, u}} {X Y : D} (f g : D.Mor X Y),
    inclHom l (f + g) = inclHom l f + inclHom l g
  | 0, _, _, _, _, _ => rfl
  | l + 1, D, _, _, f, g => by
    change inclHom l ((Laurent.incl D).map (f + g)) = _
    rw [(Laurent.incl D).map_add]
    exact inclHom_add l (D := Laurent D) _ _

variable (D) in

abbrev incl (l : ℕ) : D.carrier ⥤ (Lpow l D).carrier where
  obj X := X
  map f := inclHom l f
  map_id X := inclHom_id l X
  map_comp f g := inclHom_comp l f g

@[simp] lemma incl_obj (l : ℕ) (X : D) : (incl D l).obj X = X := rfl

lemma incl_zero_eq : incl D 0 = 𝟭 D.carrier := rfl

lemma incl_succ_map (l : ℕ) {X Y : D} (f : D.Mor X Y) :
    (incl D (l + 1)).map f = (incl (Laurent D) l).map ((Laurent.incl D).map f) := rfl

instance (l : ℕ) : (incl D l).Additive where
  map_add {_ _ f g} := inclHom_add l f g

lemma map_inclHom : ∀ (l : ℕ) {D : AddCat.{v, u}} {D' : AddCat.{v', u'}}
    (F : D.carrier ⥤ D'.carrier) [F.Additive] {X Y : D} (a : D.Mor X Y),
    mapHom l F (inclHom l a) = inclHom l (F.map a)
  | 0, _, _, _, _, _, _, _ => rfl
  | l + 1, D, D', F, _, _, _, a => by
    change mapHom l (Laurent.map F) (inclHom l ((Laurent.incl D).map a)) =
      inclHom l ((Laurent.incl D').map (F.map a))
    rw [map_inclHom l (Laurent.map F), Laurent.map_incl]

lemma map_incl (l : ℕ) (F : D.carrier ⥤ D'.carrier) [F.Additive] {X Y : D} (a : D.Mor X Y) :
    (map l F).map ((incl D l).map a) = (incl D' l).map (F.map a) :=
  map_inclHom l F a

lemma naturality_aux : ∀ (l : ℕ) {D : AddCat.{v, u}} {D' : AddCat.{v', u'}}
    {F G : D.carrier ⥤ D'.carrier} [F.Additive] [G.Additive] (η : F ⟶ G) {X Y : Lpow l D}
    (f : (Lpow l D).Mor X Y),
    mapHom l F f ≫ inclHom l (η.app Y) = inclHom l (η.app X) ≫ mapHom l G f
  | 0, _, _, _, _, _, _, η, _, _, f => η.naturality f
  | l + 1, _, _, _, _, _, _, η, _, _, f => naturality_aux l (Laurent.mapNatTrans η) f

def mapNatTrans (l : ℕ) {F G : D.carrier ⥤ D'.carrier} [F.Additive] [G.Additive] (η : F ⟶ G) :
    map l F ⟶ map l G where
  app X := (incl D' l).map (η.app X)
  naturality _ _ f := naturality_aux l η f

@[simp] lemma mapNatTrans_app.{_lu0, _lu1, _lu2, _lu3} : ∀ {D : HSFormal.LTheory.AddCat.{_lu0, _lu1}} {D' : HSFormal.LTheory.AddCat.{_lu2, _lu3}} (l : ℕ) {F G : CategoryTheory.Functor.{_lu0, _lu2, _lu1, _lu3} (HSFormal.LTheory.AddCat.carrier.{_lu0, _lu1} D) (HSFormal.LTheory.AddCat.carrier.{_lu2, _lu3} D')} [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu2, _lu3} F] [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu2, _lu3} G] (η : Quiver.Hom.{max _lu1 _lu2, max (max (max _lu1 _lu3) _lu0) _lu2} F G) (X : HSFormal.LTheory.AddCat.carrier.{_lu0, _lu1} (HSFormal.LTheory.Lpow.{_lu0, _lu1} l D)), Eq.{_lu2 + 1} (CategoryTheory.NatTrans.app.{_lu0, _lu2, _lu1, _lu3} (HSFormal.LTheory.Lpow.mapNatTrans.{_lu0, _lu1, _lu2, _lu3} l η) X) (CategoryTheory.Functor.map.{_lu2, _lu2, _lu3, _lu3} (HSFormal.LTheory.Lpow.incl.{_lu2, _lu3} D' l) (CategoryTheory.NatTrans.app.{_lu0, _lu2, _lu1, _lu3} η X)) := by intros; rfl
def mapNatIso (l : ℕ) {F G : D.carrier ⥤ D'.carrier} [F.Additive] [G.Additive] (η : F ≅ G) :
    map l F ≅ map l G where
  hom := mapNatTrans l η.hom
  inv := mapNatTrans l η.inv
  hom_inv_id := by
    ext X
    change (incl D' l).map (η.hom.app X) ≫ (incl D' l).map (η.inv.app X) = 𝟙 _
    rw [← Functor.map_comp, η.hom_inv_id_app]
    exact (incl D' l).map_id _
  inv_hom_id := by
    ext X
    change (incl D' l).map (η.inv.app X) ≫ (incl D' l).map (η.hom.app X) = 𝟙 _
    rw [← Functor.map_comp, η.inv_hom_id_app]
    exact (incl D' l).map_id _

@[simp] lemma mapNatIso_hom.{_lu0, _lu1, _lu2, _lu3} : ∀ {D : HSFormal.LTheory.AddCat.{_lu0, _lu1}} {D' : HSFormal.LTheory.AddCat.{_lu2, _lu3}} (l : ℕ) {F G : CategoryTheory.Functor.{_lu0, _lu2, _lu1, _lu3} (HSFormal.LTheory.AddCat.carrier.{_lu0, _lu1} D) (HSFormal.LTheory.AddCat.carrier.{_lu2, _lu3} D')} [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu2, _lu3} F] [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu2, _lu3} G] (η : CategoryTheory.Iso.{max _lu1 _lu2, max (max (max _lu1 _lu3) _lu0) _lu2} F G), Eq.{(max _lu1 _lu2) + 1} (CategoryTheory.Iso.hom.{max _lu1 _lu2, max (max (max _lu3 _lu2) _lu1) _lu0} (HSFormal.LTheory.Lpow.mapNatIso.{_lu0, _lu1, _lu2, _lu3} l η)) (HSFormal.LTheory.Lpow.mapNatTrans.{_lu0, _lu1, _lu2, _lu3} l (CategoryTheory.Iso.hom.{max _lu1 _lu2, max (max (max _lu1 _lu3) _lu0) _lu2} η)) := by intros; rfl
@[simp] lemma mapNatIso_inv.{_lu0, _lu1, _lu2, _lu3} : ∀ {D : HSFormal.LTheory.AddCat.{_lu0, _lu1}} {D' : HSFormal.LTheory.AddCat.{_lu2, _lu3}} (l : ℕ) {F G : CategoryTheory.Functor.{_lu0, _lu2, _lu1, _lu3} (HSFormal.LTheory.AddCat.carrier.{_lu0, _lu1} D) (HSFormal.LTheory.AddCat.carrier.{_lu2, _lu3} D')} [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu2, _lu3} F] [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu2, _lu3} G] (η : CategoryTheory.Iso.{max _lu1 _lu2, max (max (max _lu1 _lu3) _lu0) _lu2} F G), Eq.{(max _lu1 _lu2) + 1} (CategoryTheory.Iso.inv.{max _lu1 _lu2, max (max (max _lu3 _lu2) _lu1) _lu0} (HSFormal.LTheory.Lpow.mapNatIso.{_lu0, _lu1, _lu2, _lu3} l η)) (HSFormal.LTheory.Lpow.mapNatTrans.{_lu0, _lu1, _lu2, _lu3} l (CategoryTheory.Iso.inv.{max _lu1 _lu2, max (max (max _lu1 _lu3) _lu0) _lu2} η)) := by intros; rfl
def fullyFaithfulMap : ∀ (l : ℕ) {D : AddCat.{v, u}} {D' : AddCat.{v', u'}}
    {F : D.carrier ⥤ D'.carrier} [F.Additive], F.FullyFaithful → (map l F).FullyFaithful
  | 0, _, _, _, _, hF => hF
  | l + 1, _, _, _, _, hF => fullyFaithfulMap l (Laurent.fullyFaithfulMap hF)

instance (l : ℕ) (F : D.carrier ⥤ D'.carrier) [F.Additive] [F.Full] [F.Faithful] :
    (map l F).Full :=
  (fullyFaithfulMap l (Functor.FullyFaithful.ofFullyFaithful F)).full

instance (l : ℕ) (F : D.carrier ⥤ D'.carrier) [F.Additive] [F.Full] [F.Faithful] :
    (map l F).Faithful :=
  (fullyFaithfulMap l (Functor.FullyFaithful.ofFullyFaithful F)).faithful

def coeff : ∀ {l : ℕ} {D : AddCat.{v, u}} {X Y : Lpow l D} (_γ : Fin l → ℤ),
    (Lpow l D).Mor X Y →+ D.Mor X Y
  | 0, _, _, _, _ => AddMonoidHom.id _
  | _ + 1, _, _, _, γ => (Laurent.coeff (γ 0)).comp (coeff (Fin.tail γ))

lemma coeff_zero_eq {X Y : Lpow 0 D} (γ : Fin 0 → ℤ) (f : (Lpow 0 D).Mor X Y) :
    coeff γ f = f := rfl

lemma coeff_succ_eq {l : ℕ} {X Y : Lpow (l + 1) D} (γ : Fin (l + 1) → ℤ)
    (f : (Lpow (l + 1) D).Mor X Y) :
    coeff γ f = Laurent.coeff (γ 0) (coeff (D := Laurent D) (Fin.tail γ) f) := rfl

lemma coeff_cons {l : ℕ} {X Y : Lpow (l + 1) D} (n : ℤ) (α : Fin l → ℤ)
    (f : (Lpow (l + 1) D).Mor X Y) :
    coeff (Fin.cons n α : Fin (l + 1) → ℤ) f = Laurent.coeff n (coeff (D := Laurent D) α f) := by
  rw [coeff_succ_eq, Fin.tail_cons, Fin.cons_zero]

lemma ext : ∀ {l : ℕ} {D : AddCat.{v, u}} {X Y : Lpow l D} {f g : (Lpow l D).Mor X Y},
    (∀ γ, coeff γ f = coeff γ g) → f = g
  | 0, _, _, _, _, _, h => h Fin.elim0
  | l + 1, D, _, _, f, g, h => ext (D := Laurent D) fun α ↦ Laurent.ext fun n ↦ by
    have := h (Fin.cons n α)
    rwa [coeff_succ_eq, coeff_succ_eq, Fin.tail_cons, Fin.cons_zero] at this

lemma coeff_add {l : ℕ} {X Y : Lpow l D} (γ : Fin l → ℤ) (f g : (Lpow l D).Mor X Y) :
    coeff γ (f + g) = coeff γ f + coeff γ g := map_add _ _ _

lemma coeff_sub {l : ℕ} {X Y : Lpow l D} (γ : Fin l → ℤ) (f g : (Lpow l D).Mor X Y) :
    coeff γ (f - g) = coeff γ f - coeff γ g := map_sub _ _ _

lemma coeff_neg {l : ℕ} {X Y : Lpow l D} (γ : Fin l → ℤ) (f : (Lpow l D).Mor X Y) :
    coeff γ (-f) = -coeff γ f := map_neg _ _

@[simp] lemma coeff_zero {l : ℕ} {X Y : Lpow l D} (γ : Fin l → ℤ) :
    coeff γ (0 : (Lpow l D).Mor X Y) = 0 := map_zero _

lemma coeff_sum {l : ℕ} {X Y : Lpow l D} {ι : Type*} (s : Finset ι) (γ : Fin l → ℤ)
    (f : ι → (Lpow l D).Mor X Y) : coeff γ (∑ i ∈ s, f i) = ∑ i ∈ s, coeff γ (f i) :=
  map_sum _ _ _

lemma coeff_inclHom : ∀ {l : ℕ} {D : AddCat.{v, u}} {X Y : D} (γ : Fin l → ℤ) (a : D.Mor X Y),
    coeff γ (inclHom l a) = if γ = 0 then a else 0
  | 0, _, _, _, γ, a => by rw [if_pos (Subsingleton.elim γ 0)]; rfl
  | l + 1, D, _, _, γ, a => by
    rw [coeff_succ_eq]
    change Laurent.coeff (γ 0) (coeff (Fin.tail γ) (inclHom l ((Laurent.incl D).map a))) = _
    rw [coeff_inclHom (D := Laurent D)]
    by_cases h : γ = 0
    · subst h
      have ht : Fin.tail (0 : Fin (l + 1) → ℤ) = 0 := rfl
      rw [if_pos rfl, if_pos ht]
      exact Laurent.coeff_zero_incl a
    · rw [if_neg h]
      by_cases ht : Fin.tail γ = 0
      · rw [if_pos ht, Laurent.coeff_incl, if_neg]
        intro h0
        apply h
        rw [← Fin.cons_self_tail γ, ht, ← h0]
        exact funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      · rw [if_neg ht, map_zero]

lemma coeff_incl {l : ℕ} {X Y : D} (γ : Fin l → ℤ) (a : D.Mor X Y) :
    coeff γ ((incl D l).map a) = if γ = 0 then a else 0 :=
  coeff_inclHom γ a

@[simp] lemma coeff_incl_zero {l : ℕ} {X Y : D} (a : D.Mor X Y) :
    coeff (0 : Fin l → ℤ) ((incl D l).map a) = a := by
  rw [coeff_incl, if_pos rfl]

instance (l : ℕ) : (incl D l).Faithful where
  map_injective {X Y} a b h := by
    have := congrArg (coeff (D := D) (X := X) (Y := Y) (0 : Fin l → ℤ)) h
    rwa [coeff_incl_zero, coeff_incl_zero] at this

lemma coeff_id {l : ℕ} (γ : Fin l → ℤ) (X : Lpow l D) :
    coeff γ (𝟙 X) = if γ = 0 then D.idMor X else 0 := by
  have h := coeff_incl (D := D) (l := l) γ (D.idMor X)
  rw [(incl D l).map_id] at h
  exact h

lemma coeff_inclHom_comp : ∀ {l : ℕ} {D : AddCat.{v, u}} {X Y : D} {Z : Lpow l D}
    (γ : Fin l → ℤ) (a : D.Mor X Y) (f : (Lpow l D).Mor Y Z),
    coeff γ (inclHom l a ≫ f) = a ≫ coeff γ f
  | 0, _, _, _, _, _, _, _ => rfl
  | l + 1, D, _, _, _, γ, a, f => by
    rw [coeff_succ_eq, coeff_succ_eq]
    change Laurent.coeff (γ 0) (coeff (Fin.tail γ) (inclHom l ((Laurent.incl D).map a) ≫ f)) = _
    rw [coeff_inclHom_comp (D := Laurent D), Laurent.coeff_incl_comp]

lemma coeff_comp_inclHom : ∀ {l : ℕ} {D : AddCat.{v, u}} {X : Lpow l D} {Y Z : D}
    (γ : Fin l → ℤ) (f : (Lpow l D).Mor X Y) (b : D.Mor Y Z),
    coeff γ (f ≫ inclHom l b) = coeff γ f ≫ b
  | 0, _, _, _, _, _, _, _ => rfl
  | l + 1, D, _, _, _, γ, f, b => by
    rw [coeff_succ_eq, coeff_succ_eq]
    change Laurent.coeff (γ 0) (coeff (Fin.tail γ) (f ≫ inclHom l ((Laurent.incl D).map b))) = _
    rw [coeff_comp_inclHom (D := Laurent D), Laurent.coeff_comp_incl]

lemma coeff_incl_comp {l : ℕ} {X Y : D} {Z : Lpow l D} (γ : Fin l → ℤ) (a : D.Mor X Y)
    (f : (Lpow l D).Mor Y Z) : coeff γ ((incl D l).map a ≫ f) = a ≫ coeff γ f :=
  coeff_inclHom_comp γ a f

lemma coeff_comp_incl {l : ℕ} {X : Lpow l D} {Y Z : D} (γ : Fin l → ℤ)
    (f : (Lpow l D).Mor X Y) (b : D.Mor Y Z) : coeff γ (f ≫ (incl D l).map b) = coeff γ f ≫ b :=
  coeff_comp_inclHom γ f b

lemma coeff_mapHom : ∀ {l : ℕ} {D : AddCat.{v, u}} {D' : AddCat.{v', u'}}
    (F : D.carrier ⥤ D'.carrier) [F.Additive] {X Y : Lpow l D} (γ : Fin l → ℤ)
    (f : (Lpow l D).Mor X Y), coeff γ (mapHom l F f) = F.map (coeff γ f)
  | 0, _, _, _, _, _, _, _, _ => rfl
  | l + 1, _, _, F, _, _, _, γ, f => by
    rw [coeff_succ_eq, coeff_succ_eq]
    change Laurent.coeff (γ 0) (coeff (Fin.tail γ) (mapHom l (Laurent.map F) f)) = _
    rw [coeff_mapHom (Laurent.map F), Laurent.coeff_map]

lemma coeff_map {l : ℕ} (F : D.carrier ⥤ D'.carrier) [F.Additive] {X Y : Lpow l D}
    (γ : Fin l → ℤ) (f : (Lpow l D).Mor X Y) : coeff γ ((map l F).map f) = F.map (coeff γ f) :=
  coeff_mapHom F γ f

lemma map_id_map {l : ℕ} {X Y : Lpow l D} (f : (Lpow l D).Mor X Y) :
    (map l (𝟭 D.carrier)).map f = f :=
  ext fun γ ↦ by rw [coeff_map]; rfl

lemma map_comp_map {l : ℕ} (F : D.carrier ⥤ D'.carrier) [F.Additive]
    (G : D'.carrier ⥤ D''.carrier) [G.Additive] {X Y : Lpow l D} (f : (Lpow l D).Mor X Y) :
    (map l (F ⋙ G)).map f = (map l G).map ((map l F).map f) :=
  ext fun γ ↦ by rw [coeff_map, coeff_map G, coeff_map F]; rfl

variable (D) in

def mapIdIso (l : ℕ) : map l (𝟭 D.carrier) ≅ 𝟭 (Lpow l D).carrier :=
  NatIso.ofComponents (fun X ↦ Iso.refl X) fun f ↦
    (comp_id _).trans ((map_id_map f).trans (id_comp f).symm)

def mapCompIso (l : ℕ) (F : D.carrier ⥤ D'.carrier) [F.Additive]
    (G : D'.carrier ⥤ D''.carrier) [G.Additive] :
    map l (F ⋙ G) ≅ map l F ⋙ map l G :=
  NatIso.ofComponents (fun X ↦ Iso.refl ((map l G).obj ((map l F).obj X))) fun f ↦
    (comp_id _).trans ((map_comp_map F G f).trans (id_comp _).symm)

lemma coeff_comp_mem : ∀ {l : ℕ} {D : AddCat.{v, u}} {X Y Z : Lpow l D}
    (f : (Lpow l D).Mor X Y) (g : (Lpow l D).Mor Y Z) (S : AddSubmonoid (D.Mor X Z)),
    (∀ α β, coeff α f ≫ coeff β g ∈ S) → ∀ γ, coeff γ (f ≫ g) ∈ S
  | 0, _, _, _, _, f, g, S, h, γ => h γ γ
  | l + 1, D, X, _, Z, f, g, S, h, γ => by
    let S' : AddSubmonoid ((Laurent D).Mor X Z) := ⨅ n, S.comap (Laurent.coeff n)
    have hS' : coeff (Fin.tail γ) (f ≫ g) ∈ S' :=
      coeff_comp_mem (D := Laurent D) f g S' (fun α β ↦ by
        refine AddSubmonoid.mem_iInf.mpr fun n ↦ AddSubmonoid.mem_comap.mpr ?_
        refine Laurent.coeff_comp_mem _ _ S (fun i j ↦ ?_) n
        have := h (Fin.cons i α) (Fin.cons j β)
        rwa [coeff_succ_eq, coeff_succ_eq, Fin.tail_cons, Fin.tail_cons, Fin.cons_zero,
          Fin.cons_zero] at this) (Fin.tail γ)
    exact AddSubmonoid.mem_comap.mp (AddSubmonoid.mem_iInf.mp hS' (γ 0))

lemma finite_coeff_support : ∀ {l : ℕ} {D : AddCat.{v, u}} {X Y : Lpow l D}
    (f : (Lpow l D).Mor X Y), {γ | coeff γ f ≠ 0}.Finite
  | 0, _, _, _, _ => Set.toFinite _
  | l + 1, D, _, _, f => by
    have hS := finite_coeff_support (D := Laurent D) f
    let φ : (Fin (l + 1) → ℤ) → ℤ × (Fin l → ℤ) := fun γ ↦ (γ 0, Fin.tail γ)
    have hφ : Function.Injective φ := fun γ γ' h ↦ by
      rw [← Fin.cons_self_tail γ, ← Fin.cons_self_tail γ']
      simp only [φ, Prod.mk.injEq] at h
      rw [h.1, h.2]
    refine Set.Finite.of_finite_image ?_ hφ.injOn
    refine ((hS.biUnion fun α _ ↦ (Laurent.support (coeff α f)).finite_toSet).prod hS).subset ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hγ' : Laurent.coeff (γ 0) (coeff (Fin.tail γ) f) ≠ 0 := hγ
    have ht : coeff (Fin.tail γ) f ≠ 0 := fun h0 ↦ hγ' (by rw [h0, map_zero])
    exact ⟨Set.mem_biUnion ht (Laurent.mem_support_iff.mpr hγ'), ht⟩

lemma exists_bound_coeff {l : ℕ} {X Y : Lpow l D} (P : ℕ → D.Mor X Y → Prop)
    (mono : ∀ {b c : ℕ} {g : D.Mor X Y}, b ≤ c → P b g → P c g) (zero : ∀ b, P b 0)
    (exists_bound : ∀ g, ∃ b, P b g) (f : (Lpow l D).Mor X Y) :
    ∃ b, ∀ γ, P b (coeff γ f) := by
  choose B hB using exists_bound
  obtain ⟨s, hs⟩ := (finite_coeff_support f).exists_finset_coe
  refine ⟨s.sup fun γ ↦ B (coeff γ f), fun γ ↦ ?_⟩
  by_cases hγ : γ ∈ s
  · exact mono (Finset.le_sup (f := fun γ ↦ B (coeff γ f)) hγ) (hB _)
  · have : coeff γ f = 0 := by
      by_contra h
      exact hγ (by rw [← Finset.mem_coe, hs]; exact h)
    rw [this]
    exact zero _

def w (l : ℕ) (n : ℤ) (X : Lpow (l + 1) D) : (Lpow (l + 1) D).Mor X X :=
  (incl (Laurent D) l).map (Laurent.T n X)

lemma w_zero (l : ℕ) (X : Lpow (l + 1) D) : w l 0 X = 𝟙 X :=
  (incl (Laurent D) l).map_id X

lemma w_comp_w (l : ℕ) (m n : ℤ) (X : Lpow (l + 1) D) : w l m X ≫ w l n X = w l (m + n) X := by
  rw [w, w, w, ← Functor.map_comp, Laurent.T_comp_T]

lemma w_comm (l : ℕ) (n : ℤ) {X Y : Lpow (l + 1) D} (f : (Lpow (l + 1) D).Mor X Y) :
    w l n X ≫ f = f ≫ w l n Y :=
  ext (D := Laurent D) fun γ ↦ by
    rw [w, w, coeff_incl_comp, coeff_comp_incl, Laurent.T_comm]

lemma map_w (l : ℕ) (F : D.carrier ⥤ D'.carrier) [F.Additive] (n : ℤ) (X : Lpow (l + 1) D) :
    (map (l + 1) F).map (w l n X) = w l n (F.obj X) := by
  change (map l (Laurent.map F)).map ((incl (Laurent D) l).map (Laurent.T n X)) = _
  rw [map_incl, Laurent.map_T]
  rfl

variable (D) in

abbrev extend (l : ℕ) : (Lpow l D).carrier ⥤ (Lpow (l + 1) D).carrier :=
  map l (Laurent.incl D)

lemma extend_incl (l : ℕ) {X Y : D} (a : D.Mor X Y) :
    (extend D l).map ((incl D l).map a) = (incl D (l + 1)).map a :=
  map_incl l (Laurent.incl D) a

lemma coeff_extend {l : ℕ} {X Y : Lpow l D} (n : ℤ) (α : Fin l → ℤ)
    (f : (Lpow l D).Mor X Y) :
    coeff (Fin.cons n α : Fin (l + 1) → ℤ) ((extend D l).map f) =
      if (0 : ℤ) = n then coeff α f else 0 := by
  rw [coeff_cons, coeff_map, Laurent.coeff_incl]

lemma w_comm_extend (l : ℕ) (n : ℤ) {X Y : Lpow l D} (f : (Lpow l D).Mor X Y) :
    w l n X ≫ (extend D l).map f = (extend D l).map f ≫ w l n Y :=
  w_comm l n _

def wIso (l : ℕ) (n : ℤ) (X : Lpow (l + 1) D) : X ≅ X where
  hom := w l n X
  inv := w l (-n) X
  hom_inv_id := by rw [w_comp_w, add_neg_cancel, w_zero]
  inv_hom_id := by rw [w_comp_w, neg_add_cancel, w_zero]

@[simp] lemma wIso_hom.{_lu0, _lu1} : ∀ {D : HSFormal.LTheory.AddCat.{_lu0, _lu1}} (l : ℕ) (n : ℤ) (X : HSFormal.LTheory.AddCat.carrier.{_lu0, _lu1} (HSFormal.LTheory.Lpow.{_lu0, _lu1} (HAdd.hAdd.{0, 0, 0} l 1) D)), Eq.{_lu0 + 1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HSFormal.LTheory.Lpow.wIso.{_lu0, _lu1} l n X)) (HSFormal.LTheory.Lpow.w.{_lu0, _lu1} l n X) := by intros; rfl
@[simp] lemma wIso_inv.{_lu0, _lu1} : ∀ {D : HSFormal.LTheory.AddCat.{_lu0, _lu1}} (l : ℕ) (n : ℤ) (X : HSFormal.LTheory.AddCat.carrier.{_lu0, _lu1} (HSFormal.LTheory.Lpow.{_lu0, _lu1} (HAdd.hAdd.{0, 0, 0} l 1) D)), Eq.{_lu0 + 1} (CategoryTheory.Iso.inv.{_lu0, _lu1} (HSFormal.LTheory.Lpow.wIso.{_lu0, _lu1} l n X)) (HSFormal.LTheory.Lpow.w.{_lu0, _lu1} l (Neg.neg.{0} n) X) := by intros; rfl
end Lpow

namespace LaurentPos

variable {D : AddCat.{v, u}}

def posSubgroup (X Y : Laurent D) : AddSubgroup ((Laurent D).Mor X Y) where
  carrier := {f | ∀ n < 0, Laurent.coeff n f = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' {f g} hf hg n hn := by rw [Laurent.coeff_add, hf n hn, hg n hn, add_zero]
  neg_mem' {f} hf n hn := by rw [Laurent.coeff_neg, hf n hn, neg_zero]

lemma comp_mem {X Y Z : Laurent D} {f : (Laurent D).Mor X Y} {g : (Laurent D).Mor Y Z}
    (hf : f ∈ posSubgroup X Y) (hg : g ∈ posSubgroup Y Z) : f ≫ g ∈ posSubgroup X Z := by
  intro n hn
  rw [Laurent.coeff_comp f g n _ subset_rfl]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i < 0
  · rw [hf i hi, zero_comp]
  · rw [hg (n - i) (by omega), comp_zero]

lemma id_mem (X : Laurent D) : 𝟙 X ∈ posSubgroup X X := fun n hn ↦ by
  rw [Laurent.coeff_id, if_neg (by omega)]

variable (D) in

def Obj : Type u := D.carrier

local instance categoryObj : Category.{v} (Obj D) where
  Hom (X Y : Laurent D) := posSubgroup X Y
  id (X : Laurent D) := ⟨𝟙 X, id_mem X⟩
  comp f g := ⟨f.1 ≫ g.1, comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (id_comp f.1)
  comp_id f := Subtype.ext (comp_id f.1)
  assoc f g h := Subtype.ext (assoc f.1 g.1 h.1)

local instance preadditiveObj : Preadditive (Obj D) where
  homGroup (X Y : Laurent D) := inferInstanceAs (AddCommGroup (posSubgroup X Y))
  add_comp {X Y Z : Laurent D} (f f' : posSubgroup X Y) (g : posSubgroup Y Z) :=
    Subtype.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
  comp_add {X Y Z : Laurent D} (f : posSubgroup X Y) (g g' : posSubgroup Y Z) :=
    Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)

abbrev inclDObj : D.carrier ⥤ Obj D where
  obj X := X
  map {X Y} f := ⟨(Laurent.incl D).map f, fun n hn ↦ by
    rw [Laurent.coeff_incl, if_neg (by omega)]⟩
  map_id X := Subtype.ext ((Laurent.incl D).map_id X)
  map_comp f g := Subtype.ext ((Laurent.incl D).map_comp f g)

instance : (inclDObj (D := D)).Additive where
  map_add := Subtype.ext ((Laurent.incl D).map_add)

lemma hasBinaryBiproducts_obj : HasBinaryBiproducts (Obj D) :=
  ⟨fun (X Y : D) ↦ HasBinaryBiproduct.mk
    { bicone := inclDObj.mapBinaryBicone (BinaryBiproduct.bicone X Y)
      isBilimit := isBinaryBilimitOfTotal _ <| Subtype.ext <| by
        change (Laurent.incl D).map (biprod.fst : D.Mor (X ⊞ Y) X) ≫
            (Laurent.incl D).map (biprod.inl : D.Mor X (X ⊞ Y)) +
          (Laurent.incl D).map (biprod.snd : D.Mor (X ⊞ Y) Y) ≫
            (Laurent.incl D).map (biprod.inr : D.Mor Y (X ⊞ Y)) = 𝟙 _
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, biprod.total]
        exact (Laurent.incl D).map_id _ }⟩

open ZeroObject in
lemma hasFiniteBiproducts_obj : HasFiniteBiproducts (Obj D) := by
  have := hasBinaryBiproducts_obj (D := D)
  have : HasZeroObject (Obj D) :=
    ⟨⟨inclDObj.obj (0 : D.carrier), inclDObj.map_isZero (isZero_zero _)⟩⟩
  exact hasFiniteBiproducts_of_binary

variable (D) in

def str : AddStr.{v} D.carrier :=
  @AddStr.mk (Obj D) categoryObj preadditiveObj hasFiniteBiproducts_obj

end LaurentPos

instance laurentPosBox (D : AddCat.{v, u}) : InstBox D AddCat.{v, u} := ⟨⟨D.carrier, LaurentPos.str D⟩⟩
abbrev LaurentPos (D : AddCat.{v, u}) : AddCat.{v, u} := (laurentPosBox D).val

namespace LaurentPos

variable {D : AddCat.{v, u}} {X Y Z : LaurentPos D}

lemma carrier_eq (D : AddCat.{v, u}) : (LaurentPos D).carrier = D.carrier := rfl

def toLaurent : (LaurentPos D).Mor X Y →+ (Laurent D).Mor X Y :=
  (posSubgroup (D := D) X Y).subtype

lemma toLaurent_mem (f : (LaurentPos D).Mor X Y) :
    ∀ n < 0, Laurent.coeff n (toLaurent f) = 0 :=
  (show f.1 ∈ posSubgroup (D := D) X Y from f.2)

lemma toLaurent_injective : Function.Injective (toLaurent (D := D) (X := X) (Y := Y)) :=
  Subtype.val_injective

lemma toLaurent_comp (f : (LaurentPos D).Mor X Y) (g : (LaurentPos D).Mor Y Z) :
    toLaurent (f ≫ g) = toLaurent f ≫ toLaurent g := rfl

lemma toLaurent_id (X : LaurentPos D) : toLaurent (𝟙 X) = (Laurent D).idMor X := rfl

def ofLaurent (f : (Laurent D).Mor X Y) (hf : ∀ n < 0, Laurent.coeff n f = 0) :
    (LaurentPos D).Mor X Y :=
  ⟨f, hf⟩

@[simp] lemma toLaurent_ofLaurent (f : (Laurent D).Mor X Y)
    (hf : ∀ n < 0, Laurent.coeff n f = 0) : toLaurent (ofLaurent f hf) = f := rfl

variable (D) in

abbrev incl : (LaurentPos D).carrier ⥤ (Laurent D).carrier where
  obj X := X
  map f := toLaurent f
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma incl_obj (X : LaurentPos D) : (incl D).obj X = X := rfl

lemma incl_map (f : (LaurentPos D).Mor X Y) : (incl D).map f = toLaurent f := rfl

instance : (incl D).Additive where
  map_add := rfl

instance : (incl D).Faithful where
  map_injective h := toLaurent_injective h

lemma coeff_incl_map_neg (f : (LaurentPos D).Mor X Y) {n : ℤ} (hn : n < 0) :
    Laurent.coeff n ((incl D).map f) = 0 :=
  toLaurent_mem f n hn

variable (D) in

abbrev inclD : D.carrier ⥤ (LaurentPos D).carrier := inclDObj

instance : (inclD D).Additive where
  map_add := Subtype.ext ((Laurent.incl D).map_add)

lemma inclD_comp_incl : inclD D ⋙ incl D = Laurent.incl D := rfl

def T (n : ℕ) (X : LaurentPos D) : (LaurentPos D).Mor X X :=
  ofLaurent (Laurent.T n X) fun m hm ↦ by
    rw [Laurent.T, Laurent.coeff_single, if_neg (by omega)]

lemma incl_map_T (n : ℕ) (X : LaurentPos D) : (incl D).map (T n X) = Laurent.T n X := rfl

end LaurentPos

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.FreeQGMat
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory.FreeQGMat

open CategoryTheory Matrix

noncomputable section

section Generic

variable {Γ : Type} [Group Γ] [Fintype Γ] {l m n : ℕ}

instance instNeZeroCard : NeZero (Fintype.card Γ : ℚ) :=
  ⟨Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩

def toMat (f : Matrix (Fin n × Γ) (Fin m × Γ) ℚ) : Matrix (Fin m) (Fin n) (MonoidAlgebra ℚ Γ) :=
  fun k k' ↦ MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g ↦ f (k', g) (k, 1))

lemma toMat_apply (f : Matrix (Fin n × Γ) (Fin m × Γ) ℚ) (k : Fin m) (k' : Fin n) (g : Γ) :
    (toMat f k k').coeff g = f (k', g) (k, 1) := rfl

lemma toMat_add (f f' : Matrix (Fin n × Γ) (Fin m × Γ) ℚ) :
    toMat (f + f') = toMat f + toMat f' := by
  ext k k' g
  change (toMat (f + f') k k').coeff g = ((toMat f k k').coeff + (toMat f' k k').coeff) g
  rw [Finsupp.add_apply]
  rfl

lemma toMat_zero : toMat (0 : Matrix (Fin n × Γ) (Fin m × Γ) ℚ) = 0 := by
  ext k k' g
  change (toMat 0 k k').coeff g = (0 : Γ →₀ ℚ) g
  rfl

def ofMat (C : Matrix (Fin m) (Fin n) (MonoidAlgebra ℚ Γ)) : Matrix (Fin n × Γ) (Fin m × Γ) ℚ :=
  fun b' b ↦ (C b.1 b'.1).coeff (b.2⁻¹ * b'.2)

omit [Fintype Γ] in
lemma ofMat_equivariant (C : Matrix (Fin m) (Fin n) (MonoidAlgebra ℚ Γ)) :
    HSFormal.IsEquivariant (ofMat C) := by
  intro g b' b
  simp only [ofMat, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

lemma toMat_ofMat (C : Matrix (Fin m) (Fin n) (MonoidAlgebra ℚ Γ)) : toMat (ofMat C) = C := by
  ext k k' g
  rw [toMat_apply, ofMat]
  simp

def flat (x : Fin m → MonoidAlgebra ℚ Γ) : Fin m × Γ → ℚ := fun b ↦ (x b.1).coeff b.2

omit [Group Γ] [Fintype Γ] in
lemma flat_injective : Function.Injective (flat : (Fin m → MonoidAlgebra ℚ Γ) → Fin m × Γ → ℚ) :=
  fun _ _ h ↦ funext fun k ↦ MonoidAlgebra.ext (Finsupp.ext fun g ↦ congrFun h (k, g))

omit [Group Γ] in
lemma flat_surjective :
    Function.Surjective (flat : (Fin m → MonoidAlgebra ℚ Γ) → Fin m × Γ → ℚ) :=
  fun φ ↦ ⟨fun k ↦ MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g ↦ φ (k, g)), rfl⟩

theorem flat_vecMul {f : Matrix (Fin n × Γ) (Fin m × Γ) ℚ} (hf : HSFormal.IsEquivariant f)
    (x : Fin m → MonoidAlgebra ℚ Γ) : flat (x ᵥ* toMat f) = f *ᵥ flat x := by
  funext ⟨k', h'⟩
  simp only [flat, vecMul, dotProduct, mulVec]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [toMat_apply, mul_comm]
  congr 1
  simpa using (hf a (k', a⁻¹ * h') (k, 1)).symm

variable (Γ) in

def linOf (f : Matrix (Fin n × Γ) (Fin m × Γ) ℚ) :
    (Fin m → MonoidAlgebra ℚ Γ) →ₗ[MonoidAlgebra ℚ Γ] (Fin n → MonoidAlgebra ℚ Γ) where
  toFun x := x ᵥ* toMat f
  map_add' x y := add_vecMul _ x y
  map_smul' c x := smul_vecMul c x _

lemma linOf_apply (f : Matrix (Fin n × Γ) (Fin m × Γ) ℚ) (x : Fin m → MonoidAlgebra ℚ Γ) :
    linOf Γ f x = x ᵥ* toMat f := rfl

lemma flat_linOf {f : Matrix (Fin n × Γ) (Fin m × Γ) ℚ} (hf : HSFormal.IsEquivariant f)
    (x : Fin m → MonoidAlgebra ℚ Γ) : flat (linOf Γ f x) = f *ᵥ flat x :=
  flat_vecMul hf x

lemma linOf_mul {f : Matrix (Fin n × Γ) (Fin m × Γ) ℚ} {g : Matrix (Fin l × Γ) (Fin n × Γ) ℚ}
    (hf : HSFormal.IsEquivariant f) (hg : HSFormal.IsEquivariant g) :
    linOf Γ (g * f) = (linOf Γ g).comp (linOf Γ f) := by
  refine LinearMap.ext fun x ↦ flat_injective ?_
  rw [LinearMap.comp_apply, flat_linOf (hg.mul hf), flat_linOf hg, flat_linOf hf, mulVec_mulVec]

lemma linOf_add (f f' : Matrix (Fin n × Γ) (Fin m × Γ) ℚ) :
    linOf Γ (f + f') = linOf Γ f + linOf Γ f' := by
  refine LinearMap.ext fun x ↦ ?_
  simp [linOf_apply, toMat_add, vecMul_add]

lemma linOf_zero : linOf Γ (0 : Matrix (Fin n × Γ) (Fin m × Γ) ℚ) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp [linOf_apply, toMat_zero]

lemma linOf_ofMat (C : Matrix (Fin m) (Fin n) (MonoidAlgebra ℚ Γ)) (x : Fin m → MonoidAlgebra ℚ Γ) :
    linOf Γ (ofMat C) x = x ᵥ* C := by
  rw [linOf_apply, toMat_ofMat]

def repMat (L : (Fin m → MonoidAlgebra ℚ Γ) →ₗ[MonoidAlgebra ℚ Γ] (Fin n → MonoidAlgebra ℚ Γ)) :
    Matrix (Fin m) (Fin n) (MonoidAlgebra ℚ Γ) :=
  fun k k' ↦ L (Pi.single k 1) k'

omit [Fintype Γ] in
lemma linearMap_eq_vecMul
    (L : (Fin m → MonoidAlgebra ℚ Γ) →ₗ[MonoidAlgebra ℚ Γ] (Fin n → MonoidAlgebra ℚ Γ))
    (x : Fin m → MonoidAlgebra ℚ Γ) : L x = x ᵥ* repMat L := by
  have hx : x = ∑ k, x k • (Pi.single k (1 : MonoidAlgebra ℚ Γ) : Fin m → MonoidAlgebra ℚ Γ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  funext k'
  simp [map_sum, map_smul, vecMul, dotProduct, Finset.sum_apply, repMat]

lemma linOf_ofMat_repMat
    (L : (Fin m → MonoidAlgebra ℚ Γ) →ₗ[MonoidAlgebra ℚ Γ] (Fin n → MonoidAlgebra ℚ Γ)) :
    linOf Γ (ofMat (repMat L)) = L := by
  refine LinearMap.ext fun x ↦ ?_
  rw [linOf_ofMat, linearMap_eq_vecMul L x]

lemma eq_of_linOf_eq {f g : Matrix (Fin n × Γ) (Fin m × Γ) ℚ} (hf : HSFormal.IsEquivariant f)
    (hg : HSFormal.IsEquivariant g) (h : linOf Γ f = linOf Γ g) : f = g := by
  classical
  have h' : ∀ φ : Fin m × Γ → ℚ, f *ᵥ φ = g *ᵥ φ := fun φ ↦ by
    obtain ⟨x, rfl⟩ := flat_surjective φ
    rw [← flat_linOf hf, ← flat_linOf hg, h]
  ext b' b
  have := congrFun (h' (Pi.single b 1)) b'
  simpa [mulVec_single_one] using this

end Generic

section Category

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] {T : Set ℕ}

abbrev Fib (M : LTheory.finSuppFreeQG G T) (i : ℕ) : Type := Fin (M.obj.rank i) → MonoidAlgebra ℚ (G i)

def lin {M N : LTheory.finSuppFreeQG G T} (f : M ⟶ N) (i : ℕ) :
    Fib M i →ₗ[MonoidAlgebra ℚ (G i)] Fib N i :=
  linOf (G i) (f.hom.1 i)

variable {M N P : LTheory.finSuppFreeQG G T}

lemma lin_comp (f : M ⟶ N) (g : N ⟶ P) (i : ℕ) : lin (f ≫ g) i = (lin g i).comp (lin f i) :=
  linOf_mul (HSFormal.AsymptoticObject.equivariant f.hom i) (HSFormal.AsymptoticObject.equivariant g.hom i)

lemma lin_id (M : LTheory.finSuppFreeQG G T) (i : ℕ) : lin (𝟙 M) i = LinearMap.id := by
  classical
  have h : (𝟙 M : M ⟶ M).hom = 𝟙 M.obj := rfl
  refine LinearMap.ext fun x ↦ flat_injective ?_
  erw [lin, h, flat_linOf (HSFormal.AsymptoticObject.equivariant (𝟙 M.obj) i), HSFormal.AsymptoticObject.id_val,
    one_mulVec]
  rfl

lemma lin_add (f g : M ⟶ N) (i : ℕ) : lin (f + g) i = lin f i + lin g i :=
  linOf_add (f.hom.1 i) (g.hom.1 i)

lemma lin_zero (i : ℕ) : lin (0 : M ⟶ N) i = 0 :=
  linOf_zero

lemma lin_sum {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (i : ℕ) :
    lin (∑ j ∈ s, f j) i = ∑ j ∈ s, lin (f j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lin_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, lin_add, ih]

lemma lin_ext {f g : M ⟶ N} (h : ∀ i, lin f i = lin g i) : f = g :=
  ObjectProperty.hom_ext _ <| HSFormal.AsymptoticObject.hom_ext fun i ↦
    eq_of_linOf_eq (HSFormal.AsymptoticObject.equivariant f.hom i) (HSFormal.AsymptoticObject.equivariant g.hom i)
      (h i)

lemma lin_eq_zero {f : M ⟶ N} (h : ∀ i, lin f i = 0) : f = 0 :=
  lin_ext fun i ↦ (h i).trans (lin_zero (M := M) (N := N) i).symm

lemma prop_punit {A B : Type*} (u : Matrix B A ℚ) (s : A → PUnit) (t : B → PUnit) :
    HSFormal.prop u s t = 0 :=
  le_antisymm (prop_le_iff.mpr fun _ _ _ ↦ by simp) bot_le

def ofLin (L : ∀ i, Fib M i →ₗ[MonoidAlgebra ℚ (G i)] Fib N i) : M ⟶ N :=
  ObjectProperty.homMk
    ⟨fun i ↦ ofMat (repMat (L i)),
      ⟨fun _ ↦ ofMat_equivariant _,
        tendsto_zero_of_forall_eq_zero fun _ ↦ prop_punit _ _ _⟩⟩

lemma lin_ofLin (L : ∀ i, Fib M i →ₗ[MonoidAlgebra ℚ (G i)] Fib N i) (i : ℕ) :
    lin (ofLin L) i = L i :=
  linOf_ofMat_repMat (L i)

end Category

end

end HSFormal.LTheory.FreeQGMat

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.KarDiag
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory.KarDiag

open CategoryTheory Category Limits Preadditive Finset FreeQGMat

noncomputable section

lemma kar_of_split {V : Type*} [Category V] {X Q : V} {p : X ⟶ X} {q : Q ⟶ Q}
    (hp : p ≫ p = p) (hq : q ≫ q = q) {α₀ : X ⟶ Q} {β₀ : Q ⟶ X} (h₁ : α₀ ≫ β₀ = p)
    (h₂ : β₀ ≫ α₀ = q) :
    (α₀ ≫ q) ≫ (q ≫ β₀) = p ∧ (q ≫ β₀) ≫ (α₀ ≫ q) = q ∧ p ≫ (α₀ ≫ q) = α₀ ≫ q ∧
      (α₀ ≫ q) ≫ q = α₀ ≫ q ∧ q ≫ (q ≫ β₀) = q ≫ β₀ ∧ (q ≫ β₀) ≫ p = q ≫ β₀ := by
  subst h₁ h₂
  have hp' : ∀ {Z : V} (h : X ⟶ Z), α₀ ≫ β₀ ≫ α₀ ≫ β₀ ≫ h = α₀ ≫ β₀ ≫ h := fun h ↦ by
    simpa only [assoc] using hp =≫ h
  have hq' : ∀ {Z : V} (h : Q ⟶ Z), β₀ ≫ α₀ ≫ β₀ ≫ α₀ ≫ h = β₀ ≫ α₀ ≫ h := fun h ↦ by
    simpa only [assoc] using hq =≫ h
  have hp'' : α₀ ≫ β₀ ≫ α₀ ≫ β₀ = α₀ ≫ β₀ := by simpa only [assoc] using hp
  have hq'' : β₀ ≫ α₀ ≫ β₀ ≫ α₀ = β₀ ≫ α₀ := by simpa only [assoc] using hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [assoc, hp'', hq'']

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] {T : Set ℕ}

section Fibre

variable (X : (LTheory.finSuppFreeQG G T).cz) (p : X ⟶ X) (b : ℕ)

def pf (i : ℕ) (w' w : ℤ) : Fib (X.obj w) i →ₗ[MonoidAlgebra ℚ (G i)] Fib (X.obj w') i :=
  lin (p.1 w' w) i

variable {X p b}

lemma isBounded_pf (hb : CZ.PropLE p.1 b) (i : ℕ) : LineModule.IsBounded (pf X p i) b :=
  fun w' w h ↦ by rw [pf, hb w' w h, lin_zero]

lemma isIdem_pf (hp : p ≫ p = p) (hb : CZ.PropLE p.1 b) (i : ℕ) :
    LineModule.IsIdem (pf X p i) b := fun w'' w ↦ by
  have := congrArg (fun f : X ⟶ X ↦ lin (f.1 w'' w) i) hp
  simp only [CZ.comp_apply_left p hb p, lin_sum, lin_comp] at this
  exact this

variable (X p b)

structure Blocks where
  
  A : ∀ i, ℤ → ∀ u w : ℤ, Fib (X.obj w) i →ₗ[MonoidAlgebra ℚ (G i)] Fib (X.obj u) i
  
  B : ∀ i (w : ℤ), ℤ → ∀ u : ℤ, Fib (X.obj u) i →ₗ[MonoidAlgebra ℚ (G i)] Fib (X.obj w) i
  A_zero : ∀ i (v u w : ℤ), (b : ℤ) < |v - w| → A i v u w = 0
  B_zero : ∀ i (w v u : ℤ), w < v - 2 * b ∨ v < w → B i w v u = 0
  I1 : ∀ i (w' w : ℤ) (s : Finset ℤ), LineModule.win w b ⊆ s →
    ∑ v ∈ s, ∑ u ∈ Icc (v - 2 * b) v, (B i w' v u).comp (A i v u w) = pf X p i w' w
  I2 : ∀ i (v' v u' u : ℤ) (s : Finset ℤ), Icc (v - 2 * b) v ⊆ s →
    ∑ w ∈ s, (A i v' u' w).comp (B i w v u) = if v' = v then B i u' v u else 0
  I3 : ∀ i (v u'' u : ℤ), ∑ u' ∈ Icc (v - 2 * b) v, (B i u'' v u').comp (B i u' v u) = B i u'' v u

variable {X p b}

lemma exists_blocks (hp : p ≫ p = p) (hb : CZ.PropLE p.1 b) : Nonempty (Blocks X p b) := by
  choose A B hA hB h1 h2 h3 using fun i ↦
    TwoFlag.exists_blocks (V := fun w ↦ Fib (X.obj w) i) (isBounded_pf hb i) (isIdem_pf hp hb i)
  exact ⟨⟨A, B, hA, hB, h1, h2, h3⟩⟩

end Fibre

section Tower

variable (X : (LTheory.finSuppFreeQG G T).cz) (b : ℕ)

def Q : (LTheory.finSuppFreeQG G T).cz := ⟨fun v ↦ CZ.Tower.obj X.obj (v - 2 * b) (2 * b + 1)⟩

def I (v : ℤ) : Finset ℤ := Icc (v - 2 * b) v

def ι (v u : ℤ) : X.obj u ⟶ (Q X b).obj v := CZ.Tower.inc X.obj (v - 2 * b) (2 * b + 1) u

def πT (v u : ℤ) : (Q X b).obj v ⟶ X.obj u := (LTheory.finSuppFreeQG G T).inv.star (ι X b v u)

variable {X b}

lemma ι_πT_self {v u : ℤ} (hu : u ∈ I b v) : ι X b v u ≫ πT X b v u = 𝟙 _ := by
  rw [I, mem_Icc] at hu
  exact CZ.Tower.inc_star_self _ _ _ hu.1 (by push_cast; omega)

lemma ι_πT_self_assoc : ∀ {G : ℕ → Type} [(i : ℕ) → Group (G i)] [(i : ℕ) → Fintype (G i)] {T : Set ℕ} {X : (HSFormal.LTheory.finSuppFreeQG G T).cz.carrier} {b : ℕ} {v u : ℤ}, u ∈ HSFormal.LTheory.KarDiag.I b v → ∀ {Z : (HSFormal.LTheory.finSuppFreeQG G T).carrier} (h : X.obj u ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.KarDiag.ι X b v u) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.KarDiag.πT X b v u) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarDiag.ι_πT_self _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ι_πT_ne (v : ℤ) {u u' : ℤ} (h : u ≠ u') : ι X b v u ≫ πT X b v u' = 0 :=
  CZ.Tower.inc_star_ne _ _ _ h

lemma ι_πT_ne_assoc : ∀ {G : ℕ → Type} [(i : ℕ) → Group (G i)] [(i : ℕ) → Fintype (G i)] {T : Set ℕ} {X : (HSFormal.LTheory.finSuppFreeQG G T).cz.carrier} {b : ℕ} (v : ℤ) {u u' : ℤ}, u ≠ u' → ∀ {Z : (HSFormal.LTheory.finSuppFreeQG G T).carrier} (h : X.obj u' ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.KarDiag.ι X b v u) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.KarDiag.πT X b v u') h) = CategoryTheory.CategoryStruct.comp 0 h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarDiag.ι_πT_ne _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
def toT (v : ℤ) {Y : LTheory.finSuppFreeQG G T} (F : ∀ u, Y ⟶ X.obj u) : Y ⟶ (Q X b).obj v :=
  ∑ u ∈ I b v, F u ≫ ι X b v u

def ofT (v : ℤ) {Z : LTheory.finSuppFreeQG G T} (F : ∀ u, X.obj u ⟶ Z) : (Q X b).obj v ⟶ Z :=
  ∑ u ∈ I b v, πT X b v u ≫ F u

def tmap (v v' : ℤ) (M : ∀ u' u, X.obj u ⟶ X.obj u') : (Q X b).obj v ⟶ (Q X b).obj v' :=
  ofT v fun u ↦ toT v' fun u' ↦ M u' u

lemma toT_ofT (v : ℤ) {Y Z : LTheory.finSuppFreeQG G T} (F : ∀ u, Y ⟶ X.obj u) (F' : ∀ u, X.obj u ⟶ Z) :
    toT (b := b) v F ≫ ofT v F' = ∑ u ∈ I b v, F u ≫ F' u := by
  simp only [toT, ofT, Preadditive.sum_comp, Preadditive.comp_sum, assoc]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [sum_eq_single u (fun u' _ h ↦ by rw [ι_πT_ne_assoc v h, zero_comp, comp_zero])
    (fun h ↦ absurd hu h), ι_πT_self_assoc hu]

lemma comp_toT (v : ℤ) {Y Y' : LTheory.finSuppFreeQG G T} (h : Y' ⟶ Y) (F : ∀ u, Y ⟶ X.obj u) :
    h ≫ toT (b := b) v F = toT v fun u ↦ h ≫ F u := by
  simp only [toT, Preadditive.comp_sum, assoc]

lemma ofT_comp (v : ℤ) {Z Z' : LTheory.finSuppFreeQG G T} (F : ∀ u, X.obj u ⟶ Z) (h : Z ⟶ Z') :
    ofT (b := b) v F ≫ h = ofT v fun u ↦ F u ≫ h := by
  simp only [ofT, Preadditive.sum_comp, assoc]

lemma toT_sum (v : ℤ) {ι' : Type*} (s : Finset ι') {Y : LTheory.finSuppFreeQG G T}
    (F : ι' → ∀ u, Y ⟶ X.obj u) :
    ∑ j ∈ s, toT (b := b) v (F j) = toT v fun u ↦ ∑ j ∈ s, F j u := by
  simp only [toT, Preadditive.sum_comp]
  exact sum_comm

lemma ofT_sum (v : ℤ) {ι' : Type*} (s : Finset ι') {Z : LTheory.finSuppFreeQG G T}
    (F : ι' → ∀ u, X.obj u ⟶ Z) :
    ∑ j ∈ s, ofT (b := b) v (F j) = ofT v fun u ↦ ∑ j ∈ s, F j u := by
  simp only [ofT, Preadditive.comp_sum]
  exact sum_comm

lemma ofT_toT (v v' : ℤ) {Y : LTheory.finSuppFreeQG G T} (F : ∀ u, X.obj u ⟶ Y)
    (F' : ∀ u', Y ⟶ X.obj u') :
    ofT (b := b) v F ≫ toT v' F' = tmap v v' fun u' u ↦ F u ≫ F' u' := by
  rw [ofT_comp, tmap]
  simp only [comp_toT]

lemma tmap_comp (v v' v'' : ℤ) (M : ∀ u' u, X.obj u ⟶ X.obj u')
    (N : ∀ u'' u', X.obj u' ⟶ X.obj u'') :
    tmap (b := b) v v' M ≫ tmap v' v'' N =
      tmap v v'' fun u'' u ↦ ∑ u' ∈ I b v', M u' u ≫ N u'' u' := by
  rw [tmap, ofT_comp, tmap]
  simp only [toT_ofT, comp_toT, toT_sum]
  rfl

lemma tmap_sum (v v' : ℤ) {ι' : Type*} (s : Finset ι') (M : ι' → ∀ u' u, X.obj u ⟶ X.obj u') :
    ∑ j ∈ s, tmap (b := b) v v' (M j) = tmap v v' fun u' u ↦ ∑ j ∈ s, M j u' u := by
  simp only [tmap, ofT_sum, toT_sum]

lemma tmap_congr {v v' : ℤ} {M M' : ∀ u' u, X.obj u ⟶ X.obj u'} (h : ∀ u' u, M u' u = M' u' u) :
    tmap (b := b) v v' M = tmap v v' M' := by
  rw [show M = M' from funext fun u' ↦ funext fun u ↦ h u' u]

lemma tmap_zero (v v' : ℤ) : tmap (X := X) (b := b) v v' (fun _ _ ↦ 0) = 0 := by
  simp [tmap, toT, ofT]

end Tower

section Morphisms

variable {X : (LTheory.finSuppFreeQG G T).cz} {p : X ⟶ X} {b : ℕ} (D : Blocks X p b)

def Am (v u w : ℤ) : X.obj w ⟶ X.obj u := ofLin fun i ↦ D.A i v u w

def Bm (w v u : ℤ) : X.obj u ⟶ X.obj w := ofLin fun i ↦ D.B i w v u

lemma Am_eq_zero {v u w : ℤ} (h : (b : ℤ) < |v - w|) : Am D v u w = 0 :=
  lin_eq_zero fun i ↦ by rw [Am, lin_ofLin, D.A_zero i v u w h]

lemma Bm_eq_zero {w v u : ℤ} (h : w < v - 2 * b ∨ v < w) : Bm D w v u = 0 :=
  lin_eq_zero fun i ↦ by rw [Bm, lin_ofLin, D.B_zero i w v u h]

lemma propLE_α : CZ.PropLE (X := X) (Y := Q X b) (fun v w ↦ toT v fun u ↦ Am D v u w) b :=
  fun v w h ↦ by simp [toT, Am_eq_zero D h]

lemma propLE_β : CZ.PropLE (X := Q X b) (Y := X) (fun w v ↦ ofT v fun u ↦ Bm D w v u) (2 * b) :=
  fun w v h ↦ by
    have : w < v - 2 * b ∨ v < w := by rw [lt_abs] at h; push_cast at h; omega
    simp [ofT, Bm_eq_zero D this]

def α₀ : X ⟶ Q X b := CZ.homMk _ b (propLE_α D)

def β₀ : Q X b ⟶ X := CZ.homMk _ (2 * b) (propLE_β D)

def d (v : ℤ) : (Q X b).obj v ⟶ (Q X b).obj v := tmap v v fun u' u ↦ Bm D u' v u

lemma lin_sum_comp {Y Z W : LTheory.finSuppFreeQG G T} {ι' : Type*} (s : Finset ι') (f : ι' → (Y ⟶ Z))
    (g : ι' → (Z ⟶ W)) (i : ℕ) :
    lin (∑ j ∈ s, f j ≫ g j) i = ∑ j ∈ s, (lin (g j) i).comp (lin (f j) i) := by
  simp only [lin_sum, lin_comp]

lemma α₀_β₀ : α₀ D ≫ β₀ D = p := by
  apply CZ.hom_ext; intro w' w
  rw [CZ.comp_apply_left _ (propLE_α D)]
  simp only [α₀, β₀, CZ.homMk_apply, toT_ofT]
  refine lin_ext fun i ↦ ?_
  simp only [lin_sum, lin_comp, Am, Bm, lin_ofLin]
  exact D.I1 i w' w _ subset_rfl

lemma d_idem (v : ℤ) : d D v ≫ d D v = d D v := by
  rw [d, tmap_comp]
  refine tmap_congr fun u'' u ↦ lin_ext fun i ↦ ?_
  simp only [lin_sum, lin_comp, Bm, lin_ofLin]
  exact D.I3 i v u'' u

lemma β₀_α₀ : β₀ D ≫ α₀ D = CZ.diag (d D) := by
  apply CZ.hom_ext; intro v' v
  rw [CZ.comp_apply_left _ (propLE_β D)]
  simp only [α₀, β₀, CZ.homMk_apply, ofT_toT, tmap_sum]
  have key : ∀ u' u, ∑ w ∈ CZ.window v (2 * b), Bm D w v u ≫ Am D v' u' w =
      if v' = v then Bm D u' v u else 0 := fun u' u ↦ by
    refine lin_ext fun i ↦ ?_
    simp only [lin_sum, lin_comp, Am, Bm, lin_ofLin]
    rw [D.I2 i v' v u' u _ fun x hx ↦ by
      rw [mem_Icc] at hx; rw [CZ.window, mem_Icc]; push_cast; omega]
    split_ifs
    · rw [lin_ofLin]
    · rw [lin_zero]
  rw [tmap_congr key]
  by_cases h : v' = v
  · subst h
    simp only [if_true, CZ.diag_apply_self]
    rfl
  · simp only [h, if_false, tmap_zero]
    exact (CZ.diag_apply_ne _ (Ne.symm h)).symm

end Morphisms

theorem karDiag : LTheory.KarDiagStatement := by
  intro G _ _ T X p hp b hb
  obtain ⟨D⟩ := exists_blocks hp hb
  have hq : CZ.diag (d D) ≫ CZ.diag (d D) = CZ.diag (d D) := by
    rw [CZ.diag_comp_diag]; exact CZ.diag_ext (d_idem D)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := kar_of_split hp hq (α₀_β₀ D) (β₀_α₀ D)
  refine ⟨Q X b, d D, α₀ D ≫ CZ.diag (d D), CZ.diag (d D) ≫ β₀ D, d_idem D, h₁, h₂, h₃, h₄, h₅,
    h₆, fun v w h ↦ ?_, fun w v h ↦ ?_⟩
  · rw [CZ.comp_diag_apply]
    change (toT v fun u ↦ Am D v u w) ≫ d D v = 0
    rw [show (toT v fun u ↦ Am D v u w) = 0 from propLE_α D v w h, zero_comp]
  · rw [CZ.diag_comp_apply]
    change d D v ≫ (ofT v fun u ↦ Bm D w v u) = 0
    rw [show (ofT v fun u ↦ Bm D w v u) = 0 from propLE_β D w v h, comp_zero]

end

end HSFormal.LTheory.KarDiag

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.StablyIso
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive Idempotents

noncomputable section

universe v u v' u'

section

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

instance karoubi_hasBinaryBiproducts : HasBinaryBiproducts (Karoubi V) :=
  hasBinaryBiproducts_of_finite_biproducts _

local instance inst_hasBinaryBiproducts_of_finite {C : Type*} [Category C] [HasZeroMorphisms C] [HasFiniteBiproducts C] : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C

open ZeroObject

def StablyIso (P Q : Karoubi V) : Prop :=
  ∃ F F' : V, Nonempty (P ⊞ (toKaroubi V).obj F ≅ Q ⊞ (toKaroubi V).obj F')

def toKaroubiBiprodIso (F G : V) :
    (toKaroubi V).obj (F ⊞ G) ≅ (toKaroubi V).obj F ⊞ (toKaroubi V).obj G :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (toKaroubi V)
  (toKaroubi V).mapBiprod F G

lemma isZero_toKaroubi_zero : IsZero ((toKaroubi V).obj 0) :=
  (toKaroubi V).map_isZero (isZero_zero V)

def biprodSwap {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] (A B E : C) :
    (A ⊞ B) ⊞ E ≅ (A ⊞ E) ⊞ B :=
  biprod.associator A B E ≪≫ biprod.mapIso (Iso.refl A) (biprod.braiding B E) ≪≫
    (biprod.associator A E B).symm

namespace StablyIso

variable {P Q R P' Q' : Karoubi V}

lemma of_iso (e : P ≅ Q) : StablyIso P Q :=
  ⟨0, 0, ⟨biprod.mapIso e (Iso.refl _)⟩⟩

lemma refl (P : Karoubi V) : StablyIso P P := of_iso (Iso.refl P)

lemma symm (h : StablyIso P Q) : StablyIso Q P :=
  let ⟨F, F', ⟨e⟩⟩ := h
  ⟨F', F, ⟨e.symm⟩⟩

lemma trans (h₁ : StablyIso P Q) (h₂ : StablyIso Q R) : StablyIso P R := by
  obtain ⟨F, F', ⟨e₁⟩⟩ := h₁
  obtain ⟨G, G', ⟨e₂⟩⟩ := h₂
  refine ⟨F ⊞ G, G' ⊞ F', ⟨?_⟩⟩
  exact biprod.mapIso (Iso.refl P) (toKaroubiBiprodIso F G) ≪≫
    (biprod.associator _ _ _).symm ≪≫ biprod.mapIso e₁ (Iso.refl _) ≪≫
    biprodSwap _ _ _ ≪≫ biprod.mapIso e₂ (Iso.refl _) ≪≫ biprod.associator _ _ _ ≪≫
    biprod.mapIso (Iso.refl R) (toKaroubiBiprodIso G' F').symm

lemma biprod_right (h : StablyIso P Q) (R : Karoubi V) : StablyIso (P ⊞ R) (Q ⊞ R) := by
  obtain ⟨F, F', ⟨e⟩⟩ := h
  exact ⟨F, F', ⟨biprodSwap _ _ _ ≪≫ biprod.mapIso e (Iso.refl R) ≪≫ biprodSwap _ _ _⟩⟩

lemma biprod_left (R : Karoubi V) (h : StablyIso P Q) : StablyIso (R ⊞ P) (R ⊞ Q) :=
  ((of_iso (biprod.braiding R P)).trans (h.biprod_right R)).trans
    (of_iso (biprod.braiding Q R))

lemma biprod (h₁ : StablyIso P Q) (h₂ : StablyIso P' Q') : StablyIso (P ⊞ P') (Q ⊞ Q') :=
  (h₁.biprod_right P').trans (biprod_left Q h₂)

lemma biprod_comm (P Q : Karoubi V) : StablyIso (P ⊞ Q) (Q ⊞ P) :=
  of_iso (biprod.braiding P Q)

lemma biprod_assoc (P Q R : Karoubi V) : StablyIso ((P ⊞ Q) ⊞ R) (P ⊞ (Q ⊞ R)) :=
  of_iso (biprod.associator P Q R)

lemma biprod_free (P : Karoubi V) (F : V) : StablyIso (P ⊞ (toKaroubi V).obj F) P :=
  ⟨0, F, ⟨(isoBiprodZero isZero_toKaroubi_zero).symm⟩⟩

lemma zero_biprod (P : Karoubi V) : StablyIso (0 ⊞ P) P :=
  of_iso (isoZeroBiprod (isZero_zero _)).symm

lemma biprod_zero (P : Karoubi V) : StablyIso (P ⊞ 0) P :=
  of_iso (isoBiprodZero (isZero_zero _)).symm

lemma stablyIso_biprod_free_iff (F : V) :
    StablyIso (P ⊞ (toKaroubi V).obj F) Q ↔ StablyIso P Q :=
  ⟨fun h ↦ (biprod_free P F).symm.trans h, fun h ↦ (biprod_free P F).trans h⟩

lemma of_isZero {P Q : Karoubi V} (hP : IsZero P) (hQ : IsZero Q) : StablyIso P Q :=
  of_iso (hP.iso hQ)

end StablyIso

lemma toKaroubi_stablyIso_zero (F : V) : StablyIso ((toKaroubi V).obj F) 0 :=
  (StablyIso.zero_biprod _).symm.trans (StablyIso.biprod_free 0 F)

theorem stablyIso_zero_iff (P : Karoubi V) :
    StablyIso P 0 ↔ ∃ F F' : V, LTheory.KarStablyFree P.p F F' := by
  constructor
  · rintro ⟨F, F', ⟨e⟩⟩
    exact ⟨F, F', (karStablyFree_iff P F F').mpr ⟨e ≪≫ (isoZeroBiprod (isZero_zero _)).symm⟩⟩
  · rintro ⟨F, F', h⟩
    obtain ⟨e⟩ := (karStablyFree_iff P F F').mp h
    exact ⟨F, F', ⟨e ≪≫ isoZeroBiprod (isZero_zero _)⟩⟩

lemma StablyIso.of_karAbsorbs {P : Karoubi V} {F : V} (h : LTheory.KarAbsorbs P.p F) : StablyIso P 0 :=
  (stablyIso_zero_iff P).mpr ⟨F, F, h⟩

lemma stablyIso_zero_iff_free (P : Karoubi V) (F : V) :
    StablyIso P 0 ↔ StablyIso P ((toKaroubi V).obj F) :=
  ⟨fun h ↦ h.trans (toKaroubi_stablyIso_zero F).symm,
    fun h ↦ h.trans (toKaroubi_stablyIso_zero F)⟩

def karoubiIsoOfKarIso {X Y : V} {p : X ⟶ X} {q : Y ⟶ Y} (hp : p ≫ p = p) (hq : q ≫ q = q)
    (α : Wall.KarIso p q) : (⟨X, p, hp⟩ : Karoubi V) ≅ ⟨Y, q, hq⟩ where
  hom := ⟨α.hom, by simp⟩
  inv := ⟨α.inv, by simp⟩
  hom_inv_id := by ext; exact α.hom_inv
  inv_hom_id := by ext; exact α.inv_hom

@[simp] lemma karoubiIsoOfKarIso_hom_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {p : Quiver.Hom.{_lu0, _lu1} X X} {q : Quiver.Hom.{_lu0, _lu1} Y Y} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} p p) p) (hq : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} q q) q) (α : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} p q), Eq.{_lu0 + 1} (CategoryTheory.Idempotents.Karoubi.Hom.f.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.karoubiIsoOfKarIso.{_lu0, _lu1} hp hq α))) (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} α) := by intros; rfl
@[simp] lemma karoubiIsoOfKarIso_inv_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {p : Quiver.Hom.{_lu0, _lu1} X X} {q : Quiver.Hom.{_lu0, _lu1} Y Y} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} p p) p) (hq : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} q q) q) (α : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} p q), Eq.{_lu0 + 1} (CategoryTheory.Idempotents.Karoubi.Hom.f.{_lu0, _lu1} (CategoryTheory.Iso.inv.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.karoubiIsoOfKarIso.{_lu0, _lu1} hp hq α))) (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} α) := by intros; rfl
lemma StablyIso.of_karIso {X Y : V} {p : X ⟶ X} {q : Y ⟶ Y} (hp : p ≫ p = p) (hq : q ≫ q = q)
    (α : Wall.KarIso p q) : StablyIso ⟨X, p, hp⟩ ⟨Y, q, hq⟩ :=
  of_iso (karoubiIsoOfKarIso hp hq α)

section Bicone

variable {X Y : V} (b : BinaryBicone X Y) {p : X ⟶ X} {q : Y ⟶ Y} (hp : p ≫ p = p)
  (hq : q ≫ q = q)

omit [HasFiniteBiproducts V] in
include hp hq in
lemma bicone_idem : (b.fst ≫ p ≫ b.inl + b.snd ≫ q ≫ b.inr) ≫
    (b.fst ≫ p ≫ b.inl + b.snd ≫ q ≫ b.inr) = b.fst ≫ p ≫ b.inl + b.snd ≫ q ≫ b.inr := by
  simp [add_comp, comp_add, reassoc_of% hp, reassoc_of% hq]

abbrev biconeKar : Karoubi V := ⟨b.pt, _, bicone_idem b hp hq⟩

@[simp] lemma biconeKar_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : V} (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} X Y) {p : Quiver.Hom.{_lu0, _lu1} X X} {q : Quiver.Hom.{_lu0, _lu1} Y Y} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} p p) p) (hq : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} q q) q), Eq.{_lu1 + 1} (CategoryTheory.Idempotents.Karoubi.X.{_lu0, _lu1} (HSFormal.LTheory.biconeKar.{_lu0, _lu1} b hp hq)) (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} b) := by intros; rfl
@[simp] lemma biconeKar_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : V} (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} X Y) {p : Quiver.Hom.{_lu0, _lu1} X X} {q : Quiver.Hom.{_lu0, _lu1} Y Y} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} p p) p) (hq : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} q q) q), Eq.{_lu0 + 1} (CategoryTheory.Idempotents.Karoubi.p.{_lu0, _lu1} (HSFormal.LTheory.biconeKar.{_lu0, _lu1} b hp hq)) (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} p (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} b))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} q (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, _lu1} b)))) := by intros; rfl
def biconeKarBicone : BinaryBicone (⟨X, p, hp⟩ : Karoubi V) ⟨Y, q, hq⟩ where
  pt := biconeKar b hp hq
  fst := ⟨b.fst ≫ p, by rw [biconeKar_p]; simp [add_comp, hp]⟩
  snd := ⟨b.snd ≫ q, by rw [biconeKar_p]; simp [add_comp, hq]⟩
  inl := ⟨p ≫ b.inl, by rw [biconeKar_p]; simp [comp_add, reassoc_of% hp]⟩
  inr := ⟨q ≫ b.inr, by rw [biconeKar_p]; simp [comp_add, reassoc_of% hq]⟩
  inl_fst := by ext; simp [hp]
  inl_snd := by ext; simp
  inr_fst := by ext; simp
  inr_snd := by ext; simp [hq]

@[simp] lemma biconeKarBicone_fst_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : V} (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} X Y) {p : Quiver.Hom.{_lu0, _lu1} X X} {q : Quiver.Hom.{_lu0, _lu1} Y Y} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} p p) p) (hq : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} q q) q), Eq.{_lu0 + 1} (CategoryTheory.Idempotents.Karoubi.Hom.f.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.biconeKarBicone.{_lu0, _lu1} b hp hq))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} b) p) := by intros; rfl
@[simp] lemma biconeKarBicone_inl_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : V} (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} X Y) {p : Quiver.Hom.{_lu0, _lu1} X X} {q : Quiver.Hom.{_lu0, _lu1} Y Y} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} p p) p) (hq : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} q q) q), Eq.{_lu0 + 1} (CategoryTheory.Idempotents.Karoubi.Hom.f.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.biconeKarBicone.{_lu0, _lu1} b hp hq))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} p (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} b)) := by intros; rfl
@[simp] lemma biconeKarBicone_inr_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : V} (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} X Y) {p : Quiver.Hom.{_lu0, _lu1} X X} {q : Quiver.Hom.{_lu0, _lu1} Y Y} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} p p) p) (hq : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} q q) q), Eq.{_lu0 + 1} (CategoryTheory.Idempotents.Karoubi.Hom.f.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.biconeKarBicone.{_lu0, _lu1} b hp hq))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} q (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, _lu1} b)) := by intros; rfl
@[simp] lemma biconeKarBicone_pt.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : V} (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} X Y) {p : Quiver.Hom.{_lu0, _lu1} X X} {q : Quiver.Hom.{_lu0, _lu1} Y Y} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} p p) p) (hq : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} q q) q), Eq.{max (_lu1 + 1) (_lu0 + 1)} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.biconeKarBicone.{_lu0, _lu1} b hp hq)) (HSFormal.LTheory.biconeKar.{_lu0, _lu1} b hp hq) := by intros; rfl
@[simp] lemma biconeKarBicone_snd_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : V} (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} X Y) {p : Quiver.Hom.{_lu0, _lu1} X X} {q : Quiver.Hom.{_lu0, _lu1} Y Y} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} p p) p) (hq : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} q q) q), Eq.{_lu0 + 1} (CategoryTheory.Idempotents.Karoubi.Hom.f.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.biconeKarBicone.{_lu0, _lu1} b hp hq))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, _lu1} b) q) := by intros; rfl
omit [HasFiniteBiproducts V] in
lemma biconeKarBicone_total :
    (biconeKarBicone b hp hq).fst ≫ (biconeKarBicone b hp hq).inl +
      (biconeKarBicone b hp hq).snd ≫ (biconeKarBicone b hp hq).inr = 𝟙 _ := by
  ext
  change (b.fst ≫ p) ≫ (p ≫ b.inl) + (b.snd ≫ q) ≫ (q ≫ b.inr) = b.fst ≫ p ≫ b.inl + b.snd ≫ q ≫ b.inr
  simp [reassoc_of% hp, reassoc_of% hq]

def karoubiBiconeIso : biconeKar b hp hq ≅ (⟨X, p, hp⟩ : Karoubi V) ⊞ ⟨Y, q, hq⟩ :=
  biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal _ (biconeKarBicone_total b hp hq))

lemma StablyIso.biconeKar_iff {P : Karoubi V} :
    StablyIso (biconeKar b hp hq) P ↔ StablyIso ((⟨X, p, hp⟩ : Karoubi V) ⊞ ⟨Y, q, hq⟩) P :=
  ⟨(of_iso (karoubiBiconeIso b hp hq)).symm.trans, (of_iso (karoubiBiconeIso b hp hq)).trans⟩

end Bicone

def _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.bicone {Q : V} (σ : HSFormal.Splitting Q) : BinaryBicone σ.E σ.U where
  pt := Q
  fst := σ.πE
  snd := σ.πU
  inl := σ.ιE
  inr := σ.ιU
  inl_fst := σ.ιE_πE
  inl_snd := σ.ιE_πU
  inr_fst := σ.ιU_πE
  inr_snd := σ.ιU_πU

@[simp] lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.bicone_fst.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {Q : V} (σ : HSFormal.Splitting.{_lu1, _lu0} Q), Eq.{_lu0 + 1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} (HSFormal.Splitting.bicone.{_lu0, _lu1} σ)) (HSFormal.Splitting.πE.{_lu1, _lu0} σ) := by intros; rfl
@[simp] lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.bicone_inl.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {Q : V} (σ : HSFormal.Splitting.{_lu1, _lu0} Q), Eq.{_lu0 + 1} (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} (HSFormal.Splitting.bicone.{_lu0, _lu1} σ)) (HSFormal.Splitting.ιE.{_lu1, _lu0} σ) := by intros; rfl
@[simp] lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.bicone_inr.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {Q : V} (σ : HSFormal.Splitting.{_lu1, _lu0} Q), Eq.{_lu0 + 1} (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, _lu1} (HSFormal.Splitting.bicone.{_lu0, _lu1} σ)) (HSFormal.Splitting.ιU.{_lu1, _lu0} σ) := by intros; rfl
@[simp] lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.bicone_pt.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {Q : V} (σ : HSFormal.Splitting.{_lu1, _lu0} Q), Eq.{_lu1 + 1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.Splitting.bicone.{_lu0, _lu1} σ)) Q := by intros; rfl
@[simp] lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.bicone_snd.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {Q : V} (σ : HSFormal.Splitting.{_lu1, _lu0} Q), Eq.{_lu0 + 1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, _lu1} (HSFormal.Splitting.bicone.{_lu0, _lu1} σ)) (HSFormal.Splitting.πU.{_lu1, _lu0} σ) := by intros; rfl
lemma StablyIso.biprod_complement (P : Karoubi V) :
    StablyIso (P ⊞ P.complement) ((toKaroubi V).obj P.X) :=
  of_iso P.decomposition

lemma StablyIso.of_biprod_complement {P Q : Karoubi V} (h : StablyIso (P ⊞ Q.complement) 0) :
    StablyIso P Q :=
  ((((((biprod_free P Q.X).symm.trans (biprod_left P (biprod_complement Q).symm)).trans
    (biprod_left P (biprod_comm Q Q.complement))).trans
      (biprod_assoc P Q.complement Q).symm).trans (h.biprod_right Q)).trans (zero_biprod Q))

section Map

variable {W : Type u'} [Category.{v'} W] [Preadditive W] [HasFiniteBiproducts W]

def karoubiMap (Φ : V ⥤ W) : Karoubi V ⥤ Karoubi W where
  obj P := ⟨Φ.obj P.X, Φ.map P.p, by rw [← Φ.map_comp, P.idem]⟩
  map {P Q} f := ⟨Φ.map f.f, by
    change Φ.map P.p ≫ Φ.map f.f ≫ Φ.map Q.p = _
    rw [← Φ.map_comp, ← Φ.map_comp, f.comm]⟩
  map_id P := by ext; simp
  map_comp f g := by ext; simp

@[simp] lemma karoubiMap_map_f.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {W : Type _lu3} [CategoryTheory.Category.{_lu2, _lu3} W] (Φ : CategoryTheory.Functor.{_lu0, _lu2, _lu1, _lu3} V W) {P Q : CategoryTheory.Idempotents.Karoubi.{_lu0, _lu1} V} (f : Quiver.Hom.{_lu0, max _lu1 _lu0} P Q), Eq.{_lu2 + 1} (CategoryTheory.Idempotents.Karoubi.Hom.f.{_lu2, _lu3} (CategoryTheory.Functor.map.{_lu0, _lu2, max _lu1 _lu0, max _lu3 _lu2} (HSFormal.LTheory.karoubiMap.{_lu0, _lu1, _lu2, _lu3} Φ) f)) (CategoryTheory.Functor.map.{_lu0, _lu2, _lu1, _lu3} Φ (CategoryTheory.Idempotents.Karoubi.Hom.f.{_lu0, _lu1} f)) := by intros; rfl
@[simp] lemma karoubiMap_obj_X.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {W : Type _lu3} [CategoryTheory.Category.{_lu2, _lu3} W] (Φ : CategoryTheory.Functor.{_lu0, _lu2, _lu1, _lu3} V W) (P : CategoryTheory.Idempotents.Karoubi.{_lu0, _lu1} V), Eq.{_lu3 + 1} (CategoryTheory.Idempotents.Karoubi.X.{_lu2, _lu3} (CategoryTheory.Functor.obj.{_lu0, _lu2, max _lu1 _lu0, max _lu3 _lu2} (HSFormal.LTheory.karoubiMap.{_lu0, _lu1, _lu2, _lu3} Φ) P)) (CategoryTheory.Functor.obj.{_lu0, _lu2, _lu1, _lu3} Φ (CategoryTheory.Idempotents.Karoubi.X.{_lu0, _lu1} P)) := by intros; rfl
@[simp] lemma karoubiMap_obj_p.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {W : Type _lu3} [CategoryTheory.Category.{_lu2, _lu3} W] (Φ : CategoryTheory.Functor.{_lu0, _lu2, _lu1, _lu3} V W) (P : CategoryTheory.Idempotents.Karoubi.{_lu0, _lu1} V), Eq.{_lu2 + 1} (CategoryTheory.Idempotents.Karoubi.p.{_lu2, _lu3} (CategoryTheory.Functor.obj.{_lu0, _lu2, max _lu1 _lu0, max _lu3 _lu2} (HSFormal.LTheory.karoubiMap.{_lu0, _lu1, _lu2, _lu3} Φ) P)) (CategoryTheory.Functor.map.{_lu0, _lu2, _lu1, _lu3} Φ (CategoryTheory.Idempotents.Karoubi.p.{_lu0, _lu1} P)) := by intros; rfl
instance (Φ : V ⥤ W) [Φ.Additive] : (karoubiMap Φ).Additive where
  map_add {_ _ f g} := by ext; exact Φ.map_add

def karoubiMapToKaroubiIso (Φ : V ⥤ W) (F : V) :
    (karoubiMap Φ).obj ((toKaroubi V).obj F) ≅ (toKaroubi W).obj (Φ.obj F) where
  hom := ⟨𝟙 _, by change Φ.map (𝟙 F) ≫ 𝟙 _ ≫ 𝟙 _ = _; simp; rfl⟩
  inv := ⟨𝟙 _, by change 𝟙 _ ≫ 𝟙 _ ≫ Φ.map (𝟙 F) = _; simp⟩
  hom_inv_id := by ext; change 𝟙 _ ≫ 𝟙 _ = Φ.map (𝟙 F); simp
  inv_hom_id := by ext; change 𝟙 (Φ.obj F) ≫ 𝟙 (Φ.obj F) = 𝟙 (Φ.obj F); exact comp_id _

lemma StablyIso.map (Φ : V ⥤ W) [Φ.Additive] {P Q : Karoubi V} (h : StablyIso P Q) :
    StablyIso ((karoubiMap Φ).obj P) ((karoubiMap Φ).obj Q) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (karoubiMap Φ)
  obtain ⟨F, F', ⟨e⟩⟩ := h
  exact ⟨Φ.obj F, Φ.obj F', ⟨biprod.mapIso (Iso.refl _) (karoubiMapToKaroubiIso Φ F).symm ≪≫
    ((karoubiMap Φ).mapBiprod _ _).symm ≪≫ (karoubiMap Φ).mapIso e ≪≫ (karoubiMap Φ).mapBiprod _ _ ≪≫
    biprod.mapIso (Iso.refl _) (karoubiMapToKaroubiIso Φ F')⟩⟩

lemma StablyIso.karoubiMap_of_iso {Φ : V ⥤ V} (η : Φ ≅ 𝟭 V) (P : Karoubi V) :
    StablyIso ((karoubiMap Φ).obj P) P := by
  have hΦ : Φ.map P.p ≫ Φ.map P.p = Φ.map P.p := by rw [← Φ.map_comp, P.idem]
  have nat : Φ.map P.p ≫ η.hom.app P.X = η.hom.app P.X ≫ P.p := η.hom.naturality P.p
  refine StablyIso.of_karIso (X := Φ.obj P.X) hΦ P.idem (CZ.karIsoOfFactor hΦ P.idem
    (η.hom.app P.X ≫ P.p) (P.p ≫ η.inv.app P.X) ?_ ?_)
  · rw [assoc, P.idem_assoc, ← reassoc_of% nat, Iso.hom_inv_id_app, comp_id]
  · rw [assoc, Iso.inv_hom_id_app_assoc, P.idem]

lemma StablyIso.map' (Φ : V ⥤ W) [Φ.Additive] {X Y : V} {p : X ⟶ X} {q : Y ⟶ Y}
    (hp : p ≫ p = p) (hq : q ≫ q = q) (h : StablyIso ⟨X, p, hp⟩ ⟨Y, q, hq⟩) :
    StablyIso (⟨Φ.obj X, Φ.map p, by rw [← Φ.map_comp, hp]⟩ : Karoubi W)
      ⟨Φ.obj Y, Φ.map q, by rw [← Φ.map_comp, hq]⟩ :=
  h.map Φ

end Map

end

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.LaurentCZ
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive Idempotents

noncomputable section

namespace InvCat.Swindle

variable {A : LTheory.InvCat}

theorem karAbsorbs_lpow (s : A.Swindle) (l : ℕ) {M : Lpow l (A : AddCat)}
    {e : (Lpow l (A : AddCat)).Mor M M} (he : e ≫ e = e) :
    LTheory.KarAbsorbs e ((Lpow.map l s.sum.F).obj M) := by
  let φ₀ : LTheory.InvCat.UnitaryIso (s.summand false) (𝟙 A) := s.summandIsoId
  let φ₁ : LTheory.InvCat.UnitaryIso (s.summand true) s.sum := s.summandIsoShift.trans s.sumShiftIso
  let η₀ : 𝟭 A.carrier ⟶ s.sum.F := φ₀.iso.inv ≫ s.isFinSum.inc false
  let η₁ : s.sum.F ⟶ s.sum.F := φ₁.iso.inv ≫ s.isFinSum.inc true
  
  have hs₀ : A.inv.star (η₀.app M) = A.inv.star ((s.isFinSum.inc false).app M) ≫
      φ₀.iso.hom.app M := by
    erw [A.inv.star_comp, φ₀.star_inv]
    try rfl
  have hs₁ : A.inv.star (η₁.app M) = A.inv.star ((s.isFinSum.inc true).app M) ≫
      φ₁.iso.hom.app M := by
    erw [A.inv.star_comp, φ₁.star_inv]
    try rfl
  have h₀₀ : η₀.app M ≫ A.inv.star (η₀.app M) = 𝟙 _ := by
    erw [hs₀, assoc, ← assoc ((s.isFinSum.inc false).app M), s.isFinSum.inc_star_self false M,
      id_comp]
    exact φ₀.iso.inv_hom_id_app M
  have h₁₁ : η₁.app M ≫ A.inv.star (η₁.app M) = 𝟙 _ := by
    erw [hs₁, assoc, ← assoc ((s.isFinSum.inc true).app M), s.isFinSum.inc_star_self true M,
      id_comp]
    exact φ₁.iso.inv_hom_id_app M
  have h₀₁ : η₀.app M ≫ A.inv.star (η₁.app M) = 0 := by
    erw [hs₁, assoc, ← assoc ((s.isFinSum.inc false).app M),
      s.isFinSum.inc_star_ne false true (by simp) M, zero_comp, comp_zero]
  have h₁₀ : η₁.app M ≫ A.inv.star (η₀.app M) = 0 := by
    erw [hs₀, assoc, ← assoc ((s.isFinSum.inc true).app M),
      s.isFinSum.inc_star_ne true false (by simp) M, zero_comp, comp_zero]
  have htot : A.inv.star (η₀.app M) ≫ η₀.app M + A.inv.star (η₁.app M) ≫ η₁.app M = 𝟙 _ := by
    erw [hs₀, hs₁, assoc, assoc, φ₀.iso.hom_inv_id_app_assoc, φ₁.iso.hom_inv_id_app_assoc,
      ← s.isFinSum.total M, Fintype.sum_bool, add_comm]
  
  have hn₀ := (Lpow.mapNatTrans l η₀).naturality e
  rw [Lpow.map_id_map] at hn₀
  have hn₁ := (Lpow.mapNatTrans l η₁).naturality e
  simp only [Lpow.mapNatTrans_app] at hn₀ hn₁
  refine karAbsorbs_of_swindle he (by erw [← (Lpow.map l s.sum.F).map_comp, he])
    ((Lpow.incl (A : AddCat) l).map (η₀.app M))
    ((Lpow.incl (A : AddCat) l).map (A.inv.star (η₀.app M)))
    ((Lpow.incl (A : AddCat) l).map (η₁.app M))
    ((Lpow.incl (A : AddCat) l).map (A.inv.star (η₁.app M))) ?_ ?_ ?_ ?_ ?_ hn₀.symm hn₁.symm
  · rw [← Functor.map_comp, h₀₀]; exact (Lpow.incl (A : AddCat) l).map_id _
  · rw [← Functor.map_comp, h₁₁]; exact (Lpow.incl (A : AddCat) l).map_id _
  · rw [← Functor.map_comp, h₀₁, Functor.map_zero]
  · rw [← Functor.map_comp, h₁₀, Functor.map_zero]
  · rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, htot]
    exact (Lpow.incl (A : AddCat) l).map_id _

end InvCat.Swindle

namespace CZ.Lpow

variable {Y : LTheory.InvCat} {l : ℕ}

def PropLE' {X Z : Lpow l (Y.cz : AddCat)} (f : (Lpow l (Y.cz : AddCat)).Mor X Z) (b : ℕ) :
    Prop :=
  ∀ γ, CZ.PropLE (Lpow.coeff γ f).1 b

variable {X Z T : Lpow l (Y.cz : AddCat)}

def propLESubmonoid (X Z : Y.cz) (b : ℕ) : AddSubmonoid (X ⟶ Z) where
  carrier := {f | CZ.PropLE f.1 b}
  zero_mem' := CZ.PropLE.zero b
  add_mem' {_ _} hf hg := (max_self b) ▸ CZ.PropLE.add hf hg

lemma PropLE'.mono {f : (Lpow l (Y.cz : AddCat)).Mor X Z} {b c : ℕ} (hf : PropLE' f b)
    (h : b ≤ c) : PropLE' f c := fun γ ↦ (hf γ).mono h

lemma exists_propLE' (f : (Lpow l (Y.cz : AddCat)).Mor X Z) : ∃ b, PropLE' f b :=
  Lpow.exists_bound_coeff (D := (Y.cz : AddCat))
    (fun b (g : (Y.cz : AddCat).Mor X Z) ↦ CZ.PropLE (Subtype.val g) b) (fun h hg ↦ hg.mono h)
    (fun b ↦ CZ.PropLE.zero b) (fun g ↦ g.2) f

lemma PropLE'.add {f g : (Lpow l (Y.cz : AddCat)).Mor X Z} {b c : ℕ} (hf : PropLE' f b)
    (hg : PropLE' g c) : PropLE' (f + g) (max b c) := fun γ ↦ by
  rw [Lpow.coeff_add]
  exact (hf γ).add (hg γ)

lemma PropLE'.neg {f : (Lpow l (Y.cz : AddCat)).Mor X Z} {b : ℕ} (hf : PropLE' f b) :
    PropLE' (-f) b := fun γ ↦ by
  rw [Lpow.coeff_neg]
  exact fun w v h ↦ by rw [CZ.neg_apply, hf γ w v h, neg_zero]

lemma PropLE'.sub {f g : (Lpow l (Y.cz : AddCat)).Mor X Z} {b c : ℕ} (hf : PropLE' f b)
    (hg : PropLE' g c) : PropLE' (f - g) (max b c) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma PropLE'.comp {f : (Lpow l (Y.cz : AddCat)).Mor X Z} {g : (Lpow l (Y.cz : AddCat)).Mor Z T}
    {b c : ℕ} (hf : PropLE' f b) (hg : PropLE' g c) : PropLE' (f ≫ g) (b + c) :=
  Lpow.coeff_comp_mem f g (propLESubmonoid X T (b + c)) fun α β ↦ (hf α).matComp (hg β)

lemma propLE'_incl {X Z : Y.cz} (a : X ⟶ Z) {b : ℕ} (ha : CZ.PropLE a.1 b) :
    PropLE' ((Lpow.incl (Y.cz : AddCat) l).map a) b := fun γ ↦ by
  rw [Lpow.coeff_incl]
  split_ifs
  · exact ha
  · exact CZ.PropLE.zero b

def chi (X : Lpow l (Y.cz : AddCat)) (p : ℤ → Prop) [DecidablePred p] :
    (Lpow l (Y.cz : AddCat)).Mor X X :=
  (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut X p).idem

variable (p p' : ℤ → Prop) [DecidablePred p] [DecidablePred p']

lemma cut_idem_idem (X : Y.cz) : (CZ.cut X p).idem ≫ (CZ.cut X p).idem = (CZ.cut X p).idem :=
  SplitKar.idem_idem _

lemma chi_idem (X : Lpow l (Y.cz : AddCat)) : chi X p ≫ chi X p = chi X p := by
  rw [chi, ← Functor.map_comp, cut_idem_idem]

variable {p p'}

lemma chi_comp_chi_of_le (X : Lpow l (Y.cz : AddCat)) (h : ∀ v, p v → p' v) :
    chi X p ≫ chi X p' = chi X p := by
  rw [chi, chi, ← Functor.map_comp, (CZ.idemLE_cut X h).1]

lemma chi_comp_chi_of_le' (X : Lpow l (Y.cz : AddCat)) (h : ∀ v, p v → p' v) :
    chi X p' ≫ chi X p = chi X p := by
  rw [chi, chi, ← Functor.map_comp, (CZ.idemLE_cut X h).2]

lemma cut_comp_eq_base {X Z : Y.cz} (g : X ⟶ Z) {b : ℕ} (hg : CZ.PropLE g.1 b)
    (h : ∀ v w, p v → |w - v| ≤ b → p' w) :
    (CZ.cut X p).idem ≫ g ≫ (CZ.cut Z p').idem = (CZ.cut X p).idem ≫ g := by
  rw [← assoc]
  refine CZ.comp_cut_idem _ p' fun w v hw ↦ ?_
  rw [CZ.cut_idem, CZ.diag_comp_apply]
  by_cases hv : p v
  · rw [if_pos hv, id_comp]
    exact hg w v (lt_of_not_ge fun hle ↦ hw (h v w hv hle))
  · rw [if_neg hv, zero_comp]

lemma comp_cut_eq_base {X Z : Y.cz} (g : X ⟶ Z) {b : ℕ} (hg : CZ.PropLE g.1 b)
    (h : ∀ v w, p v → |w - v| ≤ b → p' w) :
    (CZ.cut X p').idem ≫ g ≫ (CZ.cut Z p).idem = g ≫ (CZ.cut Z p).idem := by
  refine CZ.cut_idem_comp _ p' fun w v hv ↦ ?_
  rw [CZ.cut_idem, CZ.comp_diag_apply]
  by_cases hw : p w
  · rw [if_pos hw, comp_id]
    refine hg w v (lt_of_not_ge fun hle ↦ hv (h w v hw ?_))
    rwa [abs_sub_comm]
  · rw [if_neg hw, comp_zero]

lemma chi_comp_eq {g : (Lpow l (Y.cz : AddCat)).Mor X Z} {b : ℕ} (hg : PropLE' g b)
    (h : ∀ v w, p v → |w - v| ≤ b → p' w) : chi X p ≫ g ≫ chi Z p' = chi X p ≫ g :=
  Lpow.ext fun γ ↦ by
    rw [chi, chi, Lpow.coeff_incl_comp, Lpow.coeff_comp_incl, Lpow.coeff_incl_comp,
      cut_comp_eq_base _ (hg γ) h]

lemma comp_chi_eq {g : (Lpow l (Y.cz : AddCat)).Mor X Z} {b : ℕ} (hg : PropLE' g b)
    (h : ∀ v w, p v → |w - v| ≤ b → p' w) : chi X p' ≫ g ≫ chi Z p = g ≫ chi Z p :=
  Lpow.ext fun γ ↦ by
    rw [chi, chi, Lpow.coeff_incl_comp, Lpow.coeff_comp_incl, comp_cut_eq_base _ (hg γ) h]

variable (p) in

def SuppIn (f : (Lpow l (Y.cz : AddCat)).Mor X Z) : Prop := chi X p ≫ f ≫ chi Z p = f

lemma SuppIn.comp_chi {f : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : SuppIn p f) :
    f ≫ chi Z p = f := by
  rw [← hf]; simp only [assoc, chi_idem]

lemma SuppIn.chi_comp {f : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : SuppIn p f) :
    chi X p ≫ f = f := by
  rw [← hf, ← assoc, chi_idem]

lemma SuppIn.mono {f : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : SuppIn p f)
    (h : ∀ v, p v → p' v) : SuppIn p' f := by
  have h₁ : chi X p' ≫ f = f := by
    rw [← hf.chi_comp, ← assoc, chi_comp_chi_of_le' X h]
  have h₂ : f ≫ chi Z p' = f := by
    rw [← hf.comp_chi, assoc, chi_comp_chi_of_le Z h]
  rw [SuppIn, h₂, h₁]

lemma SuppIn.zero : SuppIn p (0 : (Lpow l (Y.cz : AddCat)).Mor X Z) := by
  simp [SuppIn]

lemma SuppIn.add {f g : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : SuppIn p f) (hg : SuppIn p g) :
    SuppIn p (f + g) := by
  rw [SuppIn, add_comp, comp_add, hf, hg]

lemma SuppIn.neg {f : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : SuppIn p f) : SuppIn p (-f) := by
  rw [SuppIn, neg_comp, comp_neg, hf]

lemma SuppIn.sub {f g : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : SuppIn p f) (hg : SuppIn p g) :
    SuppIn p (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma SuppIn.comp_right {f : (Lpow l (Y.cz : AddCat)).Mor X Z}
    {g : (Lpow l (Y.cz : AddCat)).Mor Z T} (hf : SuppIn p f) {b : ℕ} (hg : PropLE' g b)
    (hpp' : ∀ v, p v → p' v) (h : ∀ v w, p v → |w - v| ≤ b → p' w) : SuppIn p' (f ≫ g) := by
  have h₁ : chi X p' ≫ f = f := by
    rw [← hf.chi_comp, ← assoc, chi_comp_chi_of_le' X hpp']
  have h₂ : f ≫ g ≫ chi T p' = f ≫ g := by
    conv_lhs => rw [← hf.comp_chi]
    rw [assoc, chi_comp_eq hg h, ← assoc, hf.comp_chi]
  rw [SuppIn, assoc, ← assoc (chi X p'), h₁, h₂]

lemma SuppIn.comp_left {f : (Lpow l (Y.cz : AddCat)).Mor Z T}
    {g : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : SuppIn p f) {b : ℕ} (hg : PropLE' g b)
    (hpp' : ∀ v, p v → p' v) (h : ∀ v w, p v → |w - v| ≤ b → p' w) : SuppIn p' (g ≫ f) := by
  have h₁ : f ≫ chi T p' = f := by
    rw [← hf.comp_chi, assoc, chi_comp_chi_of_le T hpp']
  have h₂ : chi X p' ≫ g ≫ f = g ≫ f := by
    conv_lhs => rw [← hf.chi_comp]
    rw [← assoc g, ← assoc, comp_chi_eq hg h, assoc, hf.chi_comp]
  rw [SuppIn, assoc, h₁, h₂]

def LeftSupp (f : (Lpow l (Y.cz : AddCat)).Mor X Z) : Prop := ∃ c : ℤ, SuppIn (· ≤ c) f

def RightSupp (f : (Lpow l (Y.cz : AddCat)).Mor X Z) : Prop := ∃ c : ℤ, SuppIn (c ≤ ·) f

namespace LeftSupp

lemma zero : LeftSupp (0 : (Lpow l (Y.cz : AddCat)).Mor X Z) := ⟨0, SuppIn.zero⟩

lemma add {f g : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : LeftSupp f) (hg : LeftSupp g) :
    LeftSupp (f + g) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨max c d, (hc.mono fun v hv ↦ le_max_of_le_left hv).add
    (hd.mono fun v hv ↦ le_max_of_le_right hv)⟩

lemma neg {f : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : LeftSupp f) : LeftSupp (-f) :=
  let ⟨c, hc⟩ := hf; ⟨c, hc.neg⟩

lemma sub {f g : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : LeftSupp f) (hg : LeftSupp g) :
    LeftSupp (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma comp_right {f : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : LeftSupp f)
    (g : (Lpow l (Y.cz : AddCat)).Mor Z T) : LeftSupp (f ≫ g) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨b, hb⟩ := exists_propLE' g
  exact ⟨c + b, hc.comp_right hb (fun v hv ↦ by omega) fun v w hv hw ↦ by
    have := (abs_le.mp hw).2; omega⟩

lemma comp_left {f : (Lpow l (Y.cz : AddCat)).Mor Z T} (hf : LeftSupp f)
    (g : (Lpow l (Y.cz : AddCat)).Mor X Z) : LeftSupp (g ≫ f) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨b, hb⟩ := exists_propLE' g
  exact ⟨c + b, hc.comp_left hb (fun v hv ↦ by omega) fun v w hv hw ↦ by
    have := (abs_le.mp hw).2; omega⟩

end LeftSupp

namespace RightSupp

lemma zero : RightSupp (0 : (Lpow l (Y.cz : AddCat)).Mor X Z) := ⟨0, SuppIn.zero⟩

lemma add {f g : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : RightSupp f) (hg : RightSupp g) :
    RightSupp (f + g) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨min c d, (hc.mono fun v hv ↦ min_le_of_left_le hv).add
    (hd.mono fun v hv ↦ min_le_of_right_le hv)⟩

lemma neg {f : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : RightSupp f) : RightSupp (-f) :=
  let ⟨c, hc⟩ := hf; ⟨c, hc.neg⟩

lemma sub {f g : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : RightSupp f) (hg : RightSupp g) :
    RightSupp (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma comp_right {f : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : RightSupp f)
    (g : (Lpow l (Y.cz : AddCat)).Mor Z T) : RightSupp (f ≫ g) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨b, hb⟩ := exists_propLE' g
  exact ⟨c - b, hc.comp_right hb (fun v hv ↦ by omega) fun v w hv hw ↦ by
    have := (abs_le.mp hw).1; omega⟩

lemma comp_left {f : (Lpow l (Y.cz : AddCat)).Mor Z T} (hf : RightSupp f)
    (g : (Lpow l (Y.cz : AddCat)).Mor X Z) : RightSupp (g ≫ f) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨b, hb⟩ := exists_propLE' g
  exact ⟨c - b, hc.comp_left hb (fun v hv ↦ by omega) fun v w hv hw ↦ by
    have := (abs_le.mp hw).1; omega⟩

end RightSupp

lemma extend_chi (X : Lpow l (Y.cz : AddCat)) (p : ℤ → Prop) [DecidablePred p] :
    (Lpow.extend (Y.cz : AddCat) l).map (chi X p) = chi (l := l + 1) X p :=
  Lpow.extend_incl l _

lemma PropLE'.extend {f : (Lpow l (Y.cz : AddCat)).Mor X Z} {b : ℕ} (hf : PropLE' f b) :
    PropLE' (l := l + 1) ((Lpow.extend (Y.cz : AddCat) l).map f) b := fun γ ↦ by
  rw [← Fin.cons_self_tail γ, Lpow.coeff_extend]
  split_ifs
  · exact hf _
  · exact CZ.PropLE.zero b

lemma SuppIn.extend {p : ℤ → Prop} [DecidablePred p] {f : (Lpow l (Y.cz : AddCat)).Mor X Z}
    (hf : SuppIn p f) : SuppIn (l := l + 1) p ((Lpow.extend (Y.cz : AddCat) l).map f) := by
  change chi (l := l + 1) X p ≫ (Lpow.extend _ l).map f ≫ chi (l := l + 1) Z p = _
  rw [← extend_chi X p, ← extend_chi Z p, ← Functor.map_comp, ← Functor.map_comp, hf]

lemma LeftSupp.extend {f : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : LeftSupp f) :
    LeftSupp (l := l + 1) ((Lpow.extend (Y.cz : AddCat) l).map f) :=
  let ⟨c, hc⟩ := hf; ⟨c, hc.extend⟩

lemma RightSupp.extend {f : (Lpow l (Y.cz : AddCat)).Mor X Z} (hf : RightSupp f) :
    RightSupp (l := l + 1) ((Lpow.extend (Y.cz : AddCat) l).map f) :=
  let ⟨c, hc⟩ := hf; ⟨c, hc.extend⟩

lemma PropLE'.w (n : ℤ) (X : Lpow (l + 1) (Y.cz : AddCat)) :
    PropLE' (Lpow.w l n X) 0 := fun γ ↦ by
  rw [← Fin.cons_self_tail γ, Lpow.coeff_cons, Lpow.w, Lpow.coeff_incl]
  split_ifs
  · rw [Laurent.T, Laurent.coeff_single]
    split_ifs
    · exact CZ.propLE_diagMat _
    · exact CZ.PropLE.zero 0
  · rw [Laurent.coeff_zero]; exact CZ.PropLE.zero 0

variable (l) in

theorem karAbsorbs_lpow_of_negHalf {M : Lpow l (Y.cz : AddCat)} (hM : CZ.negHalf Y M)
    {e : (Lpow l (Y.cz : AddCat)).Mor M M} (he : e ≫ e = e) :
    ∃ F : Lpow l (Y.cz : AddCat), LTheory.KarAbsorbs e F := by
  let ι : (Y.cz.sub (CZ.negHalf Y) : AddCat).carrier ⥤ (Y.cz : AddCat).carrier :=
    (Y.cz.subIncl (CZ.negHalf Y)).F
  let hFF : (Lpow.map l ι).FullyFaithful :=
    Lpow.fullyFaithfulMap l (F := ι) (ObjectProperty.fullyFaithfulι (CZ.negHalf Y))
  let M' : Lpow l (Y.czNeg : AddCat) := (⟨M, hM⟩ : (CZ.negHalf Y).FullSubcategory)
  let e' : (Lpow l (Y.czNeg : AddCat)).Mor M' M' := hFF.preimage e
  have he' : e' ≫ e' = e' := hFF.map_injective (by erw [(Lpow.map l ι).map_comp, hFF.map_preimage, he])
  have h := ((CZ.negSwindle Y).karAbsorbs_lpow l he').map (Lpow.map l ι)
  erw [hFF.map_preimage] at h
  exact ⟨_, h⟩

variable (l) in

theorem karAbsorbs_lpow_of_posHalf {M : Lpow l (Y.cz : AddCat)} (hM : CZ.posHalf Y M)
    {e : (Lpow l (Y.cz : AddCat)).Mor M M} (he : e ≫ e = e) :
    ∃ F : Lpow l (Y.cz : AddCat), LTheory.KarAbsorbs e F := by
  let ι : (Y.cz.sub (CZ.posHalf Y) : AddCat).carrier ⥤ (Y.cz : AddCat).carrier :=
    (Y.cz.subIncl (CZ.posHalf Y)).F
  let hFF : (Lpow.map l ι).FullyFaithful :=
    Lpow.fullyFaithfulMap l (F := ι) (ObjectProperty.fullyFaithfulι (CZ.posHalf Y))
  let M' : Lpow l (Y.czPos : AddCat) := (⟨M, hM⟩ : (CZ.posHalf Y).FullSubcategory)
  let e' : (Lpow l (Y.czPos : AddCat)).Mor M' M' := hFF.preimage e
  have he' : e' ≫ e' = e' := hFF.map_injective (by erw [(Lpow.map l ι).map_comp, hFF.map_preimage, he])
  have h := ((CZ.posSwindle Y).karAbsorbs_lpow l he').map (Lpow.map l ι)
  erw [hFF.map_preimage] at h
  exact ⟨_, h⟩

theorem karAbsorbs_lpow_id (X : Lpow l (Y.cz : AddCat)) :
    ∃ G : Lpow l (Y.cz : AddCat), LTheory.KarAbsorbs (𝟙 X) G := by
  obtain ⟨G, hG⟩ := CZ.karAbsorbs_id (B := Y) X
  have h := hG.map (Lpow.incl (Y.cz : AddCat) l)
  rw [CategoryTheory.Functor.map_id] at h
  exact ⟨_, h⟩

lemma cut_restrict_idem {M : Lpow l (Y.cz : AddCat)} {e : (Lpow l (Y.cz : AddCat)).Mor M M}
    (he : e ≫ e = e) (hs : SuppIn p e) :
    ((Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).ιE ≫ e ≫
      (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).πE) ≫
    ((Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).ιE ≫ e ≫
      (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).πE) =
    (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).ιE ≫ e ≫
      (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).πE := by
  have hχ : (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).πE ≫
      (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).ιE = chi M p := by
    rw [← Functor.map_comp]; rfl
  simp only [assoc]
  rw [reassoc_of% hχ, ← assoc (chi M p), hs.chi_comp, reassoc_of% he]

def karIsoCut {M : Lpow l (Y.cz : AddCat)} {e : (Lpow l (Y.cz : AddCat)).Mor M M}
    (he : e ≫ e = e) (hs : SuppIn p e) :
    Wall.KarIso e ((Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).ιE ≫ e ≫
      (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).πE) := by
  have hχ : (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).πE ≫
      (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).ιE = chi M p := by
    rw [← Functor.map_comp]; rfl
  refine CZ.karIsoOfFactor he (cut_restrict_idem he hs)
    (e ≫ (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).πE)
    ((Lpow.incl (Y.cz : AddCat) l).map (CZ.cut M p).ιE ≫ e) ?_ ?_
  · simp only [assoc]
    rw [reassoc_of% hχ, hs.chi_comp, he]
  · simp only [assoc]
    rw [reassoc_of% he]

theorem karAbsorbs_of_leftSupp {M : Lpow l (Y.cz : AddCat)} {e : (Lpow l (Y.cz : AddCat)).Mor M M}
    (he : e ≫ e = e) (hs : LeftSupp e) : ∃ F : Lpow l (Y.cz : AddCat), LTheory.KarAbsorbs e F := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨F, hF⟩ := karAbsorbs_lpow_of_negHalf l (M := (CZ.cut M (· ≤ c)).E)
    ⟨c, fun v hv ↦ CZ.isZero_cut_E M _ (by omega)⟩ (cut_restrict_idem he hc)
  exact ⟨F, hF.of_karIso (karIsoCut he hc)⟩

theorem karAbsorbs_of_rightSupp {M : Lpow l (Y.cz : AddCat)}
    {e : (Lpow l (Y.cz : AddCat)).Mor M M} (he : e ≫ e = e) (hs : RightSupp e) :
    ∃ F : Lpow l (Y.cz : AddCat), LTheory.KarAbsorbs e F := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨F, hF⟩ := karAbsorbs_lpow_of_posHalf l (M := (CZ.cut M (c ≤ ·)).E)
    ⟨c, fun v hv ↦ CZ.isZero_cut_E M _ (by omega)⟩ (cut_restrict_idem he hc)
  exact ⟨F, hF.of_karIso (karIsoCut he hc)⟩

open ZeroObject

theorem stablyIso_zero_of_leftSupp {M : Lpow l (Y.cz : AddCat)}
    {e : (Lpow l (Y.cz : AddCat)).Mor M M} (he : e ≫ e = e) (hs : LeftSupp e) :
    StablyIso (⟨M, e, he⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) 0 :=
  let ⟨_, hF⟩ := karAbsorbs_of_leftSupp he hs
  StablyIso.of_karAbsorbs (P := ⟨M, e, he⟩) hF

theorem stablyIso_zero_of_rightSupp {M : Lpow l (Y.cz : AddCat)}
    {e : (Lpow l (Y.cz : AddCat)).Mor M M} (he : e ≫ e = e) (hs : RightSupp e) :
    StablyIso (⟨M, e, he⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) 0 :=
  let ⟨_, hF⟩ := karAbsorbs_of_rightSupp he hs
  StablyIso.of_karAbsorbs (P := ⟨M, e, he⟩) hF

end CZ.Lpow

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.RegKarFib
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory.Reg

open CategoryTheory Limits Preadditive

noncomputable section

universe w v u

structure FibMat (D : AddCat.{v, u}) (rank : D.carrier → ℕ → ℕ) (R : ℕ → RingCat.{w}) where
  
  mat : ∀ {X Y : D.carrier}, D.Mor X Y → ∀ i, Matrix (Fin (rank X i)) (Fin (rank Y i)) (R i)
  mat_add : ∀ {X Y : D.carrier} (f g : D.Mor X Y) (i : ℕ), mat (f + g) i = mat f i + mat g i
  mat_comp : ∀ {X Y Z : D.carrier} (f : D.Mor X Y) (g : D.Mor Y Z) (i : ℕ),
    mat (f ≫ g) i = mat f i * mat g i
  mat_id : ∀ (X : D.carrier) (i : ℕ), mat (D.idMor X) i = 1
  ext : ∀ {X Y : D.carrier} {f g : D.Mor X Y}, (∀ i, mat f i = mat g i) → f = g
  full : ∀ {X Y : D.carrier} (A : ∀ i, Matrix (Fin (rank X i)) (Fin (rank Y i)) (R i)),
    ∃ f : D.Mor X Y, ∀ i, mat f i = A i
  finite : ∀ X : D.carrier, {i | rank X i ≠ 0}.Finite

namespace FibMat

variable {D : AddCat.{v, u}} {rank : D.carrier → ℕ → ℕ} {R : ℕ → RingCat.{w}}
  (M : FibMat D rank R)

lemma mat_zero {X Y : D.carrier} (i : ℕ) : M.mat (0 : D.Mor X Y) i = 0 := by
  have h := M.mat_add (0 : D.Mor X Y) 0 i
  rw [add_zero] at h
  exact (left_eq_add.mp h)

def matHom {X Y : D.carrier} (i : ℕ) :
    D.Mor X Y →+ Matrix (Fin (rank X i)) (Fin (rank Y i)) (R i) where
  toFun f := M.mat f i
  map_zero' := M.mat_zero i
  map_add' f g := M.mat_add f g i

lemma mat_sum {X Y : D.carrier} {ι : Type*} (s : Finset ι) (f : ι → D.Mor X Y) (i : ℕ) :
    M.mat (∑ j ∈ s, f j) i = ∑ j ∈ s, M.mat (f j) i :=
  map_sum (M.matHom (X := X) (Y := Y) i) f s

lemma mat_neg {X Y : D.carrier} (f : D.Mor X Y) (i : ℕ) : M.mat (-f) i = -M.mat f i :=
  map_neg (M.matHom (X := X) (Y := Y) i) f

lemma mat_sub {X Y : D.carrier} (f g : D.Mor X Y) (i : ℕ) :
    M.mat (f - g) i = M.mat f i - M.mat g i :=
  map_sub (M.matHom (X := X) (Y := Y) i) f g

lemma eq_zero_of_mat {X Y : D.carrier} {f : D.Mor X Y} (h : ∀ i, M.mat f i = 0) : f = 0 :=
  M.ext fun i ↦ by rw [h, M.mat_zero]

end FibMat

namespace FibMat

open LaurentPolynomial

variable {D : AddCat.{v, u}} {rank : D.carrier → ℕ → ℕ} {R : ℕ → RingCat.{w}}
  (M : FibMat D rank R)

abbrev lRing (R : ℕ → RingCat.{w}) (i : ℕ) : RingCat.{w} := RingCat.of (LaurentPolynomial (R i))

def lmat {X Y : D.carrier} (f : (Laurent D).Mor X Y) (i : ℕ) :
    Matrix (Fin (rank X i)) (Fin (rank Y i)) (lRing R i) :=
  (Laurent.toFinsupp f).sum fun n a ↦ (M.mat a i).map (fun r ↦ (AddMonoidAlgebra.single n r :
    LaurentPolynomial (R i)))

lemma lmat_add {X Y : D.carrier} (f g : (Laurent D).Mor X Y) (i : ℕ) :
    M.lmat (f + g) i = M.lmat f i + M.lmat g i := by
  unfold lmat
  rw [map_add]
  refine Finsupp.sum_add_index' (fun n ↦ ?_) (fun n a b ↦ ?_)
  · ext; simp [M.mat_zero]
  · ext
    simp only [M.mat_add, Matrix.map_apply, Matrix.add_apply, AddMonoidAlgebra.single_add]

lemma lmat_single {X Y : D.carrier} (n : ℤ) (a : D.Mor X Y) (i : ℕ) :
    M.lmat (Laurent.single n a) i =
      (M.mat a i).map (fun r ↦ (AddMonoidAlgebra.single n r : LaurentPolynomial (R i))) := by
  unfold lmat Laurent.single
  rw [AddEquiv.apply_symm_apply, Finsupp.sum_single_index]
  ext; simp [M.mat_zero]

lemma lmat_zero {X Y : D.carrier} (i : ℕ) : M.lmat (0 : (Laurent D).Mor X Y) i = 0 := by
  unfold lmat
  simp

lemma coeff_lmat {X Y : D.carrier} (f : (Laurent D).Mor X Y) (i : ℕ) (a : Fin (rank X i))
    (b : Fin (rank Y i)) (n : ℤ) :
    (M.lmat f i a b).coeff n = M.mat (Laurent.coeff n f) i a b := by
  induction f using Laurent.induction_linear with
  | zero => simp [lmat_zero, M.mat_zero]
  | add f g hf hg =>
    rw [lmat_add, Matrix.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg,
      Laurent.coeff_add, M.mat_add, Matrix.add_apply]
  | single m c =>
    rw [lmat_single, Matrix.map_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Laurent.coeff_single]
    split_ifs <;> simp [M.mat_zero]

lemma map_single_mul_map_single {S : Type w} [Ring S] {α β γ : Type*} [Fintype β]
    (A : Matrix α β S) (B : Matrix β γ S) (m n : ℤ) :
    A.map (fun r ↦ (AddMonoidAlgebra.single m r : LaurentPolynomial S)) *
      B.map (fun r ↦ (AddMonoidAlgebra.single n r : LaurentPolynomial S)) =
      (A * B).map (fun r ↦ (AddMonoidAlgebra.single (m + n) r : LaurentPolynomial S)) := by
  refine Matrix.ext fun x y ↦ ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, AddMonoidAlgebra.single_mul_single]
  exact (map_sum (AddMonoidAlgebra.singleAddHom (R := S) (m + n)) _ _).symm

lemma lmat_comp {X Y Z : D.carrier} (f : (Laurent D).Mor X Y) (g : (Laurent D).Mor Y Z)
    (i : ℕ) : M.lmat (f ≫ g) i = M.lmat f i * M.lmat g i := by
  induction f using Laurent.induction_linear with
  | zero => rw [zero_comp, lmat_zero, lmat_zero, Matrix.zero_mul]
  | add f f' hf hf' => rw [add_comp, lmat_add, lmat_add, hf, hf', Matrix.add_mul]
  | single m a =>
    induction g using Laurent.induction_linear with
    | zero => rw [comp_zero, lmat_zero, lmat_zero, Matrix.mul_zero]
    | add g g' hg hg' => rw [comp_add, lmat_add, lmat_add, hg, hg', Matrix.mul_add]
    | single n b =>
      rw [Laurent.single_comp_single, lmat_single, lmat_single, lmat_single, M.mat_comp,
        map_single_mul_map_single]

lemma lmat_id (X : D.carrier) (i : ℕ) : M.lmat ((Laurent D).idMor X) i = 1 := by
  change M.lmat (Laurent.single 0 (D.idMor X)) i = 1
  rw [lmat_single, M.mat_id]
  exact Matrix.map_one _ (by simp) rfl

lemma lmat_ext {X Y : D.carrier} {f g : (Laurent D).Mor X Y} (h : ∀ i, M.lmat f i = M.lmat g i) :
    f = g :=
  Laurent.ext fun n ↦ M.ext fun i ↦ by
    ext a b
    rw [← coeff_lmat, ← coeff_lmat, h]

lemma lmat_full {X Y : D.carrier} (A : ∀ i, Matrix (Fin (rank X i)) (Fin (rank Y i)) (lRing R i)) :
    ∃ f : (Laurent D).Mor X Y, ∀ i, M.lmat f i = A i := by
  classical
  choose a ha using fun n : ℤ ↦ M.full (X := X) (Y := Y) fun i ↦ (A i).map fun p ↦ p.coeff n
  let I := (M.finite X).toFinset
  let N : Finset ℤ := I.biUnion fun i ↦ Finset.univ.biUnion fun x ↦ Finset.univ.biUnion
    fun y ↦ (A i x y).coeff.support
  refine ⟨∑ n ∈ N, Laurent.single n (a n), fun i ↦ ?_⟩
  ext x y m
  rw [coeff_lmat, Laurent.coeff_sum]
  simp only [Laurent.coeff_single]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rw [ha, Matrix.map_apply]
  · rw [M.mat_zero, Matrix.zero_apply]
    have hi : i ∈ I := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      intro h0
      exact absurd x.2 (by omega)
    symm
    by_contra hne
    exact hm (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩⟩⟩)

def laurent : FibMat (Laurent D) rank (lRing R) where
  mat f i := M.lmat f i
  mat_add f g i := M.lmat_add f g i
  mat_comp f g i := M.lmat_comp f g i
  mat_id X i := M.lmat_id X i
  ext h := M.lmat_ext h
  full A := M.lmat_full A
  finite := M.finite

lemma laurent_mat {X Y : D.carrier} (f : (Laurent D).Mor X Y) (i : ℕ) :
    M.laurent.mat f i = M.lmat f i := rfl

def lpow : ∀ (l : ℕ) {D : AddCat.{v, u}} {rank : D.carrier → ℕ → ℕ} {R : ℕ → RingCat.{w}},
    FibMat D rank R → FibMat (Lpow l D) rank (fun i ↦ lpRing l (R i))
  | 0, _, _, _, M => M
  | l + 1, _, _, _, M => lpow l M.laurent

end FibMat

def laurentCoeffHom {S : Type w} [Ring S] (n : ℤ) : LaurentPolynomial S →+ S where
  toFun p := p.coeff n
  map_zero' := rfl
  map_add' _ _ := rfl

def lpCoeff : ∀ (l : ℕ) {R : RingCat.{w}}, (Fin l → ℤ) → (lpRing l R →+ R)
  | 0, _, _ => AddMonoidHom.id _
  | l + 1, R, γ => (laurentCoeffHom (S := R) (γ 0)).comp
      (lpCoeff l (R := RingCat.of (LaurentPolynomial R)) (Fin.tail γ))

lemma lpRing_ext : ∀ (l : ℕ) {R : RingCat.{w}} {x y : lpRing l R},
    (∀ γ, lpCoeff l γ x = lpCoeff l γ y) → x = y
  | 0, _, _, _, h => h Fin.elim0
  | l + 1, R, x, y, h => lpRing_ext l (R := RingCat.of (LaurentPolynomial R)) fun α ↦
      LaurentPolynomial.ext fun n ↦ by
        have := h (Fin.cons n α)
        exact this

lemma lpCoeff_lpRingMap : ∀ (l : ℕ) {R R' : RingCat.{w}} (φ : R →+* R') (γ : Fin l → ℤ)
    (x : lpRing l R), lpCoeff l γ (lpRingMap l φ x) = φ (lpCoeff l γ x)
  | 0, _, _, _, _, _ => rfl
  | l + 1, R, R', φ, γ, x => by
    have h := lpCoeff_lpRingMap l (R := RingCat.of (LaurentPolynomial R))
      (R' := RingCat.of (LaurentPolynomial R')) (laurentMap φ) (Fin.tail γ) x
    change (lpCoeff l (R := RingCat.of (LaurentPolynomial R')) (Fin.tail γ)
      (lpRingMap l (R := RingCat.of (LaurentPolynomial R))
        (R' := RingCat.of (LaurentPolynomial R')) (laurentMap φ) x) : LaurentPolynomial R').coeff
        (γ 0) = φ ((lpCoeff l (R := RingCat.of (LaurentPolynomial R)) (Fin.tail γ) x :
          LaurentPolynomial R).coeff (γ 0))
    rw [h]
    exact coeff_laurentMap φ _ _

namespace FibMat

lemma lpCoeff_lpow_mat : ∀ (l : ℕ) {D : AddCat.{v, u}} {rank : D.carrier → ℕ → ℕ}
    {R : ℕ → RingCat.{w}} (M : FibMat D rank R) {X Y : D.carrier} (f : (Lpow l D).Mor X Y)
    (i : ℕ) (a : Fin (rank X i)) (b : Fin (rank Y i)) (γ : Fin l → ℤ),
    lpCoeff l γ ((M.lpow l).mat f i a b) = M.mat (Lpow.coeff γ f) i a b
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | l + 1, D, _, R, M, _, _, f, i, a, b, γ => by
    change ((lpCoeff l (Fin.tail γ)) ((M.laurent.lpow l).mat f i a b)).coeff (γ 0) = _
    rw [lpCoeff_lpow_mat l M.laurent f i a b (Fin.tail γ), laurent_mat, coeff_lmat,
      Lpow.coeff_succ_eq]

end FibMat

section Pos

open LaurentPolynomial

variable {S : Type w} [Ring S]

lemma coeff_C_mul_T' (a : S) (m n : ℤ) :
    (C a * T m : LaurentPolynomial S).coeff n = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma coeff_toLaurent_trunc (p : LaurentPolynomial S) (n : ℤ) :
    (Polynomial.toLaurent (trunc p)).coeff n = if 0 ≤ n then p.coeff n else 0 := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split_ifs <;> simp
  | C_mul_T m a =>
    rw [trunc_C_mul_T, coeff_C_mul_T']
    by_cases hm : 0 ≤ m
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [if_pos (show 0 ≤ (k : ℤ) from hm), Int.toNat_natCast, Polynomial.toLaurent_C_mul_T,
        coeff_C_mul_T']
      by_cases hn : 0 ≤ n
      · rw [if_pos hn]
      · rw [if_neg hn, if_neg (by omega)]
    · rw [if_neg hm, map_zero]
      by_cases hn : 0 ≤ n
      · rw [if_pos hn, if_neg (by omega)]
        rfl
      · rw [if_neg hn]
        rfl

lemma toLaurent_trunc_of_nonneg {p : LaurentPolynomial S} (hp : ∀ n < 0, p.coeff n = 0) :
    Polynomial.toLaurent (trunc p) = p :=
  LaurentPolynomial.ext fun n ↦ by
    rw [coeff_toLaurent_trunc]
    split_ifs with h
    · rfl
    · exact (hp n (by omega)).symm

lemma coeff_toLaurent_neg (q : Polynomial S) {n : ℤ} (hn : n < 0) :
    (Polynomial.toLaurent q).coeff n = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial k r =>
    rw [Polynomial.toLaurent_C_mul_T, coeff_C_mul_T', if_neg (by omega)]

end Pos

namespace FibMat

open LaurentPolynomial

variable {D : AddCat.{v, u}} {rank : D.carrier → ℕ → ℕ} {R : ℕ → RingCat.{w}}
  (M : FibMat D rank R)

abbrev pRing (R : ℕ → RingCat.{w}) (i : ℕ) : RingCat.{w} := RingCat.of (Polynomial (R i))

def pmat {X Y : D.carrier} (f : (LaurentPos D).Mor X Y) (i : ℕ) :
    Matrix (Fin (rank X i)) (Fin (rank Y i)) (pRing R i) :=
  (M.lmat (LaurentPos.toLaurent f) i).map trunc

lemma pmat_map_toLaurent {X Y : D.carrier} (f : (LaurentPos D).Mor X Y) (i : ℕ) :
    (M.pmat f i).map Polynomial.toLaurent = M.lmat (LaurentPos.toLaurent f) i := by
  ext a b : 1
  rw [pmat, Matrix.map_apply, Matrix.map_apply]
  refine toLaurent_trunc_of_nonneg fun n hn ↦ ?_
  rw [coeff_lmat, LaurentPos.toLaurent_mem f n hn, M.mat_zero, Matrix.zero_apply]

lemma pmat_injective {X Y : D.carrier} (i : ℕ) :
    Function.Injective fun A : Matrix (Fin (rank X i)) (Fin (rank Y i)) (pRing R i) ↦
      A.map (Polynomial.toLaurent : Polynomial (R i) →+* LaurentPolynomial (R i)) :=
  Matrix.map_injective Polynomial.toLaurent_injective

def pos : FibMat (LaurentPos D) rank (pRing R) where
  mat f i := M.pmat f i
  mat_add f g i := by
    simp only [pmat, map_add, M.lmat_add]
    exact Matrix.map_add _ (map_add _) _ _
  mat_comp f g i := pmat_injective i <| by
    change (M.pmat (f ≫ g) i).map Polynomial.toLaurent =
      (M.pmat f i * M.pmat g i).map Polynomial.toLaurent
    rw [Matrix.map_mul, pmat_map_toLaurent, pmat_map_toLaurent, pmat_map_toLaurent,
      LaurentPos.toLaurent_comp, M.lmat_comp]
  mat_id X i := pmat_injective i <| by
    change (M.pmat ((LaurentPos D).idMor X) i).map Polynomial.toLaurent =
      (1 : Matrix (Fin (rank X i)) (Fin (rank X i)) (pRing R i)).map Polynomial.toLaurent
    rw [pmat_map_toLaurent, LaurentPos.toLaurent_id, M.lmat_id]
    exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  ext {X Y f g} h := LaurentPos.toLaurent_injective <| M.lmat_ext fun i ↦ by
    rw [← pmat_map_toLaurent, ← pmat_map_toLaurent, h i]
  full {X Y} A := by
    obtain ⟨F, hF⟩ := M.lmat_full (X := X) (Y := Y) fun i ↦ (A i).map Polynomial.toLaurent
    have hneg : ∀ n < 0, Laurent.coeff n F = 0 := fun n hn ↦ M.eq_zero_of_mat fun i ↦ by
      ext a b
      rw [← coeff_lmat, hF, Matrix.map_apply, coeff_toLaurent_neg _ hn, Matrix.zero_apply]
    refine ⟨LaurentPos.ofLaurent F hneg, fun i ↦ pmat_injective i ?_⟩
    change (M.pmat (LaurentPos.ofLaurent F hneg) i).map Polynomial.toLaurent = _
    rw [pmat_map_toLaurent, LaurentPos.toLaurent_ofLaurent, hF]
  finite := M.finite

lemma pos_mat {X Y : D.carrier} (f : (LaurentPos D).Mor X Y) (i : ℕ) :
    M.pos.mat f i = M.pmat f i := rfl

lemma lpow_mat_incl (l : ℕ) {X Y : D.carrier} (f : (Lpow l (LaurentPos D)).Mor X Y) (i : ℕ) :
    (M.laurent.lpow l).mat ((Lpow.map l (LaurentPos.incl D)).map f) i =
      ((M.pos.lpow l).mat f i).map
        (lpRingMap l (R := pRing R i) (R' := lRing R i) Polynomial.toLaurent) := by
  ext a b : 1
  refine lpRing_ext l fun γ ↦ ?_
  rw [Matrix.map_apply, lpCoeff_lpRingMap, lpCoeff_lpow_mat, lpCoeff_lpow_mat, Lpow.coeff_map,
    laurent_mat, pos_mat, LaurentPos.incl_map]
  exact (congrArg (fun A ↦ A a b) (M.pmat_map_toLaurent _ i)).symm

end FibMat

section Split

open Matrix

variable {S : Type w} [Ring S] {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma MatKarIso.split {e : Matrix α α S} {f : Matrix β β S} {g : Matrix γ γ S}
    (h : MatKarIso (Matrix.fromBlocks e 0 0 f) g) :
    ∃ (U₁ : Matrix α γ S) (U₂ : Matrix β γ S) (V₁ : Matrix γ α S) (V₂ : Matrix γ β S),
      e * U₁ * g = U₁ ∧ f * U₂ * g = U₂ ∧ g * V₁ * e = V₁ ∧ g * V₂ * f = V₂ ∧
      U₁ * V₁ = e ∧ U₁ * V₂ = 0 ∧ U₂ * V₁ = 0 ∧ U₂ * V₂ = f ∧ V₁ * U₁ + V₂ * U₂ = g := by
  obtain ⟨U, V, h1, h2, h3, h4⟩ := h
  have hU := Matrix.fromRows_toRows U
  have hV := Matrix.fromCols_toCols V
  rw [← hU] at h1 h3 h4
  rw [← hV] at h2 h3 h4
  refine ⟨U.toRows₁, U.toRows₂, V.toCols₁, V.toCols₂, ?_⟩
  rw [Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul, Matrix.fromRows_ext_iff] at h1
  rw [Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_ext_iff] at h2
  rw [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_inj] at h3
  rw [Matrix.fromCols_mul_fromRows] at h4
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h1 h2
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, h4⟩

end Split

namespace FibMat

open Matrix Idempotents

variable {D : AddCat.{v, u}} {rank : D.carrier → ℕ → ℕ} {R : ℕ → RingCat.{w}}
  (M : FibMat D rank R)

abbrev fibFace (l : ℕ) (R : ℕ → RingCat.{w}) (i : ℕ) :
    lpRing l (pRing R i) →+* lpRing (l + 1) (R i) :=
  lpRingMap l (R := pRing R i) (R' := lRing R i) Polynomial.toLaurent

include M in

theorem exists_karoubi_iso (l : ℕ)
    (hR : ∀ (i : ℕ) {n : ℕ} (e : Matrix (Fin n) (Fin n) (lpRing (l + 1) (R i))), e * e = e →
      ∃ (r₀ r₁ : ℕ) (e₀ : Matrix (Fin r₀) (Fin r₀) (lpRing l (pRing R i)))
        (e₁ : Matrix (Fin r₁) (Fin r₁) (lpRing l (pRing R i))),
        e₀ * e₀ = e₀ ∧ e₁ * e₁ = e₁ ∧
          MatKarIso (fromBlocks e 0 0 (e₁.map (fibFace l R i))) (e₀.map (fibFace l R i)))
    (hmk : ∀ (X : D.carrier) (r : ℕ → ℕ), (∀ i, rank X i = 0 → r i = 0) →
      ∃ Q : D.carrier, rank Q = r)
    (E : Karoubi (Lpow (l + 1) D).carrier) :
    ∃ Q₀ Q₁ : Karoubi (Lpow l (LaurentPos D)).carrier,
      Nonempty (E ⊞ (karoubiMap (Lpow.map l (LaurentPos.incl D))).obj Q₁ ≅
        (karoubiMap (Lpow.map l (LaurentPos.incl D))).obj Q₀) := by
  classical
  obtain ⟨X, e, he⟩ := E
  let MF := M.laurent.lpow l
  let MP := M.pos.lpow l
  let F := Lpow.map l (LaurentPos.incl D)
  have hei : ∀ i, MF.mat e i * MF.mat e i = MF.mat e i := fun i ↦ by
    rw [← MF.mat_comp, he]
  have key : ∀ i, ∃ (r₀ r₁ : ℕ) (e₀ : Matrix (Fin r₀) (Fin r₀) (lpRing l (pRing R i)))
      (e₁ : Matrix (Fin r₁) (Fin r₁) (lpRing l (pRing R i))),
      e₀ * e₀ = e₀ ∧ e₁ * e₁ = e₁ ∧
        MatKarIso (fromBlocks (MF.mat e i) 0 0 (e₁.map (fibFace l R i))) (e₀.map (fibFace l R i))
        ∧ (rank X i = 0 → r₀ = 0 ∧ r₁ = 0) := by
    intro i
    by_cases h0 : rank X i = 0
    · refine ⟨0, 0, 0, 0, by simp, by simp, ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
      have : IsEmpty (Fin (rank X i) ⊕ Fin 0) :=
        ⟨fun a ↦ by rcases a with a | a; exact absurd a.2 (by omega); exact a.elim0⟩
      exact ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩
    · obtain ⟨r₀, r₁, e₀, e₁, h₀, h₁, hiso⟩ := hR i (MF.mat e i) (hei i)
      exact ⟨r₀, r₁, e₀, e₁, h₀, h₁, hiso, fun h ↦ absurd h h0⟩
  choose r₀ r₁ e₀ e₁ he₀ he₁ hiso hz using key
  obtain ⟨Q₀, hQ₀⟩ := hmk X r₀ fun i h ↦ (hz i h).1
  obtain ⟨Q₁, hQ₁⟩ := hmk X r₁ fun i h ↦ (hz i h).2
  subst hQ₀ hQ₁
  obtain ⟨q₀, hq₀⟩ := MP.full (X := Q₀) (Y := Q₀) e₀
  obtain ⟨q₁, hq₁⟩ := MP.full (X := Q₁) (Y := Q₁) e₁
  have hq₀i : q₀ ≫ q₀ = q₀ := MP.ext fun i ↦ by rw [MP.mat_comp, hq₀, he₀]
  have hq₁i : q₁ ≫ q₁ = q₁ := MP.ext fun i ↦ by rw [MP.mat_comp, hq₁, he₁]
  have hp₀ : ∀ i, MF.mat (F.map q₀) i = (e₀ i).map (fibFace l R i) := fun i ↦ by
    rw [M.lpow_mat_incl l q₀ i]
    exact congrArg (fun A ↦ A.map (fibFace l R i)) (hq₀ i)
  have hp₁ : ∀ i, MF.mat (F.map q₁) i = (e₁ i).map (fibFace l R i) := fun i ↦ by
    rw [M.lpow_mat_incl l q₁ i]
    exact congrArg (fun A ↦ A.map (fibFace l R i)) (hq₁ i)
  choose U₁ U₂ V₁ V₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 using fun i ↦ (hiso i).split
  obtain ⟨u₁, hu₁⟩ := MF.full (X := X) (Y := Q₀) U₁
  obtain ⟨u₂, hu₂⟩ := MF.full (X := Q₁) (Y := Q₀) U₂
  obtain ⟨v₁, hv₁⟩ := MF.full (X := Q₀) (Y := X) V₁
  obtain ⟨v₂, hv₂⟩ := MF.full (X := Q₀) (Y := Q₁) V₂
  have c1 : e ≫ u₁ ≫ F.map q₀ = u₁ := MF.ext fun i ↦ by
    rw [MF.mat_comp, MF.mat_comp, hu₁, hp₀]
    exact (Matrix.mul_assoc _ _ _).symm.trans (h1 i)
  have c2 : F.map q₁ ≫ u₂ ≫ F.map q₀ = u₂ := MF.ext fun i ↦ by
    rw [MF.mat_comp, MF.mat_comp, hu₂, hp₀, hp₁]
    exact (Matrix.mul_assoc _ _ _).symm.trans (h2 i)
  have c3 : F.map q₀ ≫ v₁ ≫ e = v₁ := MF.ext fun i ↦ by
    rw [MF.mat_comp, MF.mat_comp, hv₁, hp₀]
    exact (Matrix.mul_assoc _ _ _).symm.trans (h3 i)
  have c4 : F.map q₀ ≫ v₂ ≫ F.map q₁ = v₂ := MF.ext fun i ↦ by
    rw [MF.mat_comp, MF.mat_comp, hv₂, hp₀, hp₁]
    exact (Matrix.mul_assoc _ _ _).symm.trans (h4 i)
  have c5 : u₁ ≫ v₁ = e := MF.ext fun i ↦ by rw [MF.mat_comp, hu₁, hv₁, h5]
  have c6 : u₁ ≫ v₂ = 0 := MF.ext fun i ↦ by rw [MF.mat_comp, hu₁, hv₂, h6, MF.mat_zero]
  have c7 : u₂ ≫ v₁ = 0 := MF.ext fun i ↦ by rw [MF.mat_comp, hu₂, hv₁, h7, MF.mat_zero]
  have c8 : u₂ ≫ v₂ = F.map q₁ := MF.ext fun i ↦ by
    rw [MF.mat_comp, hu₂, hv₂, h8]
    exact (hp₁ i).symm
  have c9 : v₁ ≫ u₁ + v₂ ≫ u₂ = F.map q₀ := MF.ext fun i ↦ by
    rw [MF.mat_add, MF.mat_comp, MF.mat_comp, hu₁, hu₂, hv₁, hv₂, h9]
    exact (hp₀ i).symm
  let E' : Karoubi (Lpow (l + 1) D).carrier := ⟨X, e, he⟩
  let P₀ := (karoubiMap F).obj ⟨Q₀, q₀, hq₀i⟩
  let P₁ := (karoubiMap F).obj ⟨Q₁, q₁, hq₁i⟩
  let a₁ : E' ⟶ P₀ := ⟨u₁, c1⟩
  let a₂ : P₁ ⟶ P₀ := ⟨u₂, c2⟩
  let b₁ : P₀ ⟶ E' := ⟨v₁, c3⟩
  let b₂ : P₀ ⟶ P₁ := ⟨v₂, c4⟩
  have k11 : a₁ ≫ b₁ = 𝟙 E' := Karoubi.hom_ext _ _ c5
  have k12 : a₁ ≫ b₂ = 0 := Karoubi.hom_ext _ _ c6
  have k21 : a₂ ≫ b₁ = 0 := Karoubi.hom_ext _ _ c7
  have k22 : a₂ ≫ b₂ = 𝟙 P₁ := Karoubi.hom_ext _ _ c8
  have k0 : b₁ ≫ a₁ + b₂ ≫ a₂ = 𝟙 P₀ := Karoubi.hom_ext _ _ c9
  refine ⟨⟨Q₀, q₀, hq₀i⟩, ⟨Q₁, q₁, hq₁i⟩, ⟨
    { hom := biprod.desc a₁ a₂
      inv := biprod.lift b₁ b₂
      hom_inv_id := ?_
      inv_hom_id := by rw [biprod.lift_desc, k0] }⟩⟩
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.inl_desc_assoc,
      biprod.inr_desc_assoc, Category.comp_id, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
      biprod.inr_snd, k11, k12, k21, k22] <;> rfl

end FibMat

end

end HSFormal.LTheory.Reg

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.RegKarStatement
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Limits Idempotents

def RegKarStatement : Prop :=
  ∀ (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] (T : Set ℕ) (l : ℕ)
    (E : Karoubi (Lpow (l + 1) (LTheory.finSuppFreeQG G T : AddCat)).carrier),
    ∃ Q₀ Q₁ : Karoubi (Lpow l (LaurentPos (LTheory.finSuppFreeQG G T : AddCat))).carrier,
      StablyIso (E ⊞ (karoubiMap (Lpow.map l (LaurentPos.incl (LTheory.finSuppFreeQG G T : AddCat)))).obj Q₁)
        ((karoubiMap (Lpow.map l (LaurentPos.incl (LTheory.finSuppFreeQG G T : AddCat)))).obj Q₀)

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.Final
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]

theorem negKOne_finSuppFreeQG (T : Set ℕ) : LTheory.NegKOne (LTheory.finSuppFreeQG G T) :=
  negK_levelOne KarDiag.karDiag T

theorem negKAll_of_negKHighAll (hH : LTheory.NegKHighAll) : LTheory.NegKAll :=
  negKAll_of_high KarDiag.karDiag hH

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.Germ
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive Idempotents

noncomputable section

universe v u

section Splitting

variable {V : Type u} [Category.{v} V] [Preadditive V]

abbrev _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.partE {Q : V} (σ : HSFormal.Splitting Q) (q : Q ⟶ Q) : σ.E ⟶ σ.E := σ.ιE ≫ q ≫ σ.πE

abbrev _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.partU {Q : V} (σ : HSFormal.Splitting Q) (q : Q ⟶ Q) : σ.U ⟶ σ.U := σ.ιU ≫ q ≫ σ.πU

def karIso_sum_of_comm {Q : V} (σ : HSFormal.Splitting Q) {q : Q ⟶ Q} (hq : q ≫ q = q)
    (hc : q ≫ σ.idem = σ.idem ≫ q) :
    Wall.KarIso q (σ.bicone.fst ≫ σ.partE q ≫ σ.bicone.inl +
      σ.bicone.snd ≫ σ.partU q ≫ σ.bicone.inr) :=
  (Wall.KarIso.refl hq).congr rfl (by
    show q = σ.πE ≫ (σ.ιE ≫ q ≫ σ.πE) ≫ σ.ιE + σ.πU ≫ (σ.ιU ≫ q ≫ σ.πU) ≫ σ.ιU
    simp only [assoc]
    exact SplitKar.eq_add_of_comm σ hc)

variable [HasFiniteBiproducts V]

def karoubiIsoSumOfComm {Q : V} (σ : HSFormal.Splitting Q) {q : Q ⟶ Q} (hq : q ≫ q = q)
    (hc : q ≫ σ.idem = σ.idem ≫ q) :
    (⟨Q, q, hq⟩ : Karoubi V) ≅ (⟨σ.E, σ.partE q, SplitKar.idem_E σ hq hc⟩ : Karoubi V) ⊞
      ⟨σ.U, σ.partU q, SplitKar.idem_U σ hq hc⟩ :=
  karoubiIsoOfKarIso hq _ (karIso_sum_of_comm σ hq hc) ≪≫
    karoubiBiconeIso σ.bicone (SplitKar.idem_E σ hq hc) (SplitKar.idem_U σ hq hc)

open ZeroObject in

theorem stablyIso_of_eq_U {Q : V} (σ : HSFormal.Splitting Q) {q q' : Q ⟶ Q} (hq : q ≫ q = q)
    (hq' : q' ≫ q' = q') (hc : q ≫ σ.idem = σ.idem ≫ q) (hc' : q' ≫ σ.idem = σ.idem ≫ q')
    (hU : σ.partU q = σ.partU q')
    (hE : StablyIso (⟨σ.E, σ.partE q, SplitKar.idem_E σ hq hc⟩ : Karoubi V) 0)
    (hE' : StablyIso (⟨σ.E, σ.partE q', SplitKar.idem_E σ hq' hc'⟩ : Karoubi V) 0) :
    StablyIso (⟨Q, q, hq⟩ : Karoubi V) ⟨Q, q', hq'⟩ := by
  have h₁ := (StablyIso.of_iso (karoubiIsoSumOfComm σ hq hc)).trans
    ((hE.biprod_right _).trans (StablyIso.zero_biprod _))
  have h₂ := (StablyIso.of_iso (karoubiIsoSumOfComm σ hq' hc')).trans
    ((hE'.biprod_right _).trans (StablyIso.zero_biprod _))
  have hUU : (⟨σ.U, σ.partU q, SplitKar.idem_U σ hq hc⟩ : Karoubi V) =
      ⟨σ.U, σ.partU q', SplitKar.idem_U σ hq' hc'⟩ := by
    simp only [hU]
  rw [hUU] at h₁
  exact h₁.trans h₂.symm

def _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.map {W : Type*} [Category W] [Preadditive W] (F : V ⥤ W) [F.Additive] {Q : V}
    (σ : HSFormal.Splitting Q) : HSFormal.Splitting (F.obj Q) where
  E := F.obj σ.E
  U := F.obj σ.U
  ιE := F.map σ.ιE
  πE := F.map σ.πE
  ιU := F.map σ.ιU
  πU := F.map σ.πU
  ιE_πE := by rw [← F.map_comp, σ.ιE_πE, F.map_id]
  ιU_πU := by rw [← F.map_comp, σ.ιU_πU, F.map_id]
  ιE_πU := by rw [← F.map_comp, σ.ιE_πU, F.map_zero]
  ιU_πE := by rw [← F.map_comp, σ.ιU_πE, F.map_zero]
  total := by rw [← F.map_comp, ← F.map_comp, ← F.map_add, σ.total, F.map_id]

@[simp] lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.map_E.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {W : Type _lu2} [CategoryTheory.Category.{_lu3, _lu2} W] [CategoryTheory.Preadditive.{_lu3, _lu2} W] (F : CategoryTheory.Functor.{_lu0, _lu3, _lu1, _lu2} V W) [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu3, _lu2} F] {Q : V} (σ : HSFormal.Splitting.{_lu1, _lu0} Q), Eq.{_lu2 + 1} (HSFormal.Splitting.E.{_lu2, _lu3} (HSFormal.Splitting.map.{_lu0, _lu1, _lu2, _lu3} F σ)) (CategoryTheory.Functor.obj.{_lu0, _lu3, _lu1, _lu2} F (HSFormal.Splitting.E.{_lu1, _lu0} σ)) := by intros; rfl
@[simp] lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.map_U.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {W : Type _lu2} [CategoryTheory.Category.{_lu3, _lu2} W] [CategoryTheory.Preadditive.{_lu3, _lu2} W] (F : CategoryTheory.Functor.{_lu0, _lu3, _lu1, _lu2} V W) [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu3, _lu2} F] {Q : V} (σ : HSFormal.Splitting.{_lu1, _lu0} Q), Eq.{_lu2 + 1} (HSFormal.Splitting.U.{_lu2, _lu3} (HSFormal.Splitting.map.{_lu0, _lu1, _lu2, _lu3} F σ)) (CategoryTheory.Functor.obj.{_lu0, _lu3, _lu1, _lu2} F (HSFormal.Splitting.U.{_lu1, _lu0} σ)) := by intros; rfl
@[simp] lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.map_ιE.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {W : Type _lu2} [CategoryTheory.Category.{_lu3, _lu2} W] [CategoryTheory.Preadditive.{_lu3, _lu2} W] (F : CategoryTheory.Functor.{_lu0, _lu3, _lu1, _lu2} V W) [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu3, _lu2} F] {Q : V} (σ : HSFormal.Splitting.{_lu1, _lu0} Q), Eq.{_lu3 + 1} (HSFormal.Splitting.ιE.{_lu2, _lu3} (HSFormal.Splitting.map.{_lu0, _lu1, _lu2, _lu3} F σ)) (CategoryTheory.Functor.map.{_lu0, _lu3, _lu1, _lu2} F (HSFormal.Splitting.ιE.{_lu1, _lu0} σ)) := by intros; rfl
@[simp] lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.map_ιU.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {W : Type _lu2} [CategoryTheory.Category.{_lu3, _lu2} W] [CategoryTheory.Preadditive.{_lu3, _lu2} W] (F : CategoryTheory.Functor.{_lu0, _lu3, _lu1, _lu2} V W) [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu3, _lu2} F] {Q : V} (σ : HSFormal.Splitting.{_lu1, _lu0} Q), Eq.{_lu3 + 1} (HSFormal.Splitting.ιU.{_lu2, _lu3} (HSFormal.Splitting.map.{_lu0, _lu1, _lu2, _lu3} F σ)) (CategoryTheory.Functor.map.{_lu0, _lu3, _lu1, _lu2} F (HSFormal.Splitting.ιU.{_lu1, _lu0} σ)) := by intros; rfl
@[simp] lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.map_πE.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {W : Type _lu2} [CategoryTheory.Category.{_lu3, _lu2} W] [CategoryTheory.Preadditive.{_lu3, _lu2} W] (F : CategoryTheory.Functor.{_lu0, _lu3, _lu1, _lu2} V W) [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu3, _lu2} F] {Q : V} (σ : HSFormal.Splitting.{_lu1, _lu0} Q), Eq.{_lu3 + 1} (HSFormal.Splitting.πE.{_lu2, _lu3} (HSFormal.Splitting.map.{_lu0, _lu1, _lu2, _lu3} F σ)) (CategoryTheory.Functor.map.{_lu0, _lu3, _lu1, _lu2} F (HSFormal.Splitting.πE.{_lu1, _lu0} σ)) := by intros; rfl
@[simp] lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.map_πU.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {W : Type _lu2} [CategoryTheory.Category.{_lu3, _lu2} W] [CategoryTheory.Preadditive.{_lu3, _lu2} W] (F : CategoryTheory.Functor.{_lu0, _lu3, _lu1, _lu2} V W) [CategoryTheory.Functor.Additive.{_lu0, _lu1, _lu3, _lu2} F] {Q : V} (σ : HSFormal.Splitting.{_lu1, _lu0} Q), Eq.{_lu3 + 1} (HSFormal.Splitting.πU.{_lu2, _lu3} (HSFormal.Splitting.map.{_lu0, _lu1, _lu2, _lu3} F σ)) (CategoryTheory.Functor.map.{_lu0, _lu3, _lu1, _lu2} F (HSFormal.Splitting.πU.{_lu1, _lu0} σ)) := by intros; rfl
omit [HasFiniteBiproducts V] in
lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Splitting.map_idem {W : Type*} [Category W] [Preadditive W] (F : V ⥤ W) [F.Additive]
    {Q : V} (σ : HSFormal.Splitting Q) : (σ.map F).idem = F.map σ.idem := by
  rw [HSFormal.Splitting.idem, HSFormal.Splitting.idem, F.map_comp]; rfl

end Splitting

section Matrix

variable {V : Type u} [Category.{v} V] [Preadditive V] {T : V} (b : BinaryBicone T T)

def bproj : Fin 2 → (b.pt ⟶ T) := ![b.fst, b.snd]

def binc : Fin 2 → (T ⟶ b.pt) := ![b.inl, b.inr]

lemma binc_bproj (i j : Fin 2) :
    binc b i ≫ bproj b j = if i = j then 𝟙 T else 0 := by
  fin_cases i <;> fin_cases j <;> simp [binc, bproj]

def mat (m : Matrix (Fin 2) (Fin 2) (End T)) : End b.pt :=
  ∑ i, ∑ j, bproj b j ≫ m i j ≫ binc b i

omit [Preadditive V] in
lemma end_mul_eq {X : V} (x y : End X) : x * y = y ≫ x := rfl

lemma end_add_comp {X Z : V} (x y : End X) (g : X ⟶ Z) : (x + y) ≫ g = x ≫ g + y ≫ g :=
  Preadditive.add_comp _ _ _ _ _ _

lemma comp_end_add {X Z : V} (g : Z ⟶ X) (x y : End X) : g ≫ (x + y) = g ≫ x + g ≫ y :=
  Preadditive.comp_add _ _ _ _ _ _

lemma end_neg_comp {X Z : V} (x : End X) (g : X ⟶ Z) : (-x) ≫ g = -(x ≫ g) :=
  Preadditive.neg_comp _ _

lemma comp_end_neg {X Z : V} (g : Z ⟶ X) (x : End X) : g ≫ (-x) = -(g ≫ x) :=
  Preadditive.comp_neg _ _

lemma end_sub_comp {X Z : V} (x y : End X) (g : X ⟶ Z) : (x - y) ≫ g = x ≫ g - y ≫ g :=
  Preadditive.sub_comp _ _ _

lemma comp_end_sub {X Z : V} (g : Z ⟶ X) (x y : End X) : g ≫ (x - y) = g ≫ x - g ≫ y :=
  Preadditive.comp_sub _ _ _

lemma end_zero_comp {X Z : V} (g : X ⟶ Z) : (0 : End X) ≫ g = 0 := zero_comp

lemma comp_end_zero {X Z : V} (g : Z ⟶ X) : g ≫ (0 : End X) = 0 := comp_zero

lemma mat_add (m n : Matrix (Fin 2) (Fin 2) (End T)) : mat b (m + n) = mat b m + mat b n := by
  simp only [mat, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [end_add_comp, comp_add]

lemma mat_zero : mat b 0 = 0 := by
  simp only [mat, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [end_zero_comp, comp_zero]

lemma mat_mul (m n : Matrix (Fin 2) (Fin 2) (End T)) : mat b (m * n) = mat b m * mat b n := by
  rw [end_mul_eq]
  simp only [mat, Fin.sum_univ_two, Matrix.mul_apply, end_mul_eq, end_add_comp, comp_end_add,
    comp_add, assoc, bproj, binc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, BinaryBicone.inl_fst_assoc, BinaryBicone.inl_snd_assoc,
    BinaryBicone.inr_fst_assoc, BinaryBicone.inr_snd_assoc, zero_comp, comp_zero, add_zero,
    zero_add]
  abel

lemma mat_one (hb : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt) : mat b 1 = 1 := by
  rw [Matrix.one_fin_two]
  simp only [mat, Fin.sum_univ_two, bproj, binc, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    end_zero_comp, comp_zero, add_zero, zero_add, End.one_def, id_comp]
  exact hb

def matHom (hb : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt) :
    Matrix (Fin 2) (Fin 2) (End T) →+* End b.pt where
  toFun := mat b
  map_one' := mat_one b hb
  map_mul' := mat_mul b
  map_zero' := mat_zero b
  map_add' := mat_add b

lemma mat_fin_two (a₁₁ a₁₂ a₂₁ a₂₂ : End T) :
    mat b !![a₁₁, a₁₂; a₂₁, a₂₂] = b.fst ≫ a₁₁ ≫ b.inl + b.snd ≫ a₁₂ ≫ b.inl +
      (b.fst ≫ a₂₁ ≫ b.inr + b.snd ≫ a₂₂ ≫ b.inr) := by
  simp only [mat, Fin.sum_univ_two, bproj, binc, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]

lemma mat_diag (p q : End T) :
    mat b !![p, 0; 0, q] = b.fst ≫ p ≫ b.inl + b.snd ≫ q ≫ b.inr := by
  rw [mat_fin_two, end_zero_comp, end_zero_comp, comp_zero, comp_zero, add_zero, zero_add]

end Matrix

section Whitehead

variable {R : Type*} [Ring R]

def whitehead (u v : R) : Matrix (Fin 2) (Fin 2) R := !![2 * u - u * v * u, u * v - 1; 1 - v * u, v]

def whiteheadInv (u v : R) : Matrix (Fin 2) (Fin 2) R :=
  !![v, 1 - v * u; u * v - 1, 2 * u - u * v * u]

lemma whitehead_mul_inv (u v : R) : whitehead u v * whiteheadInv u v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [whitehead, whiteheadInv, Matrix.mul_apply, Fin.sum_univ_two] <;> noncomm_ring

lemma whitehead_inv_mul (u v : R) : whiteheadInv u v * whitehead u v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [whitehead, whiteheadInv, Matrix.mul_apply, Fin.sum_univ_two] <;> noncomm_ring

omit [Ring R] in
lemma fin_two_congr {S : Type*} {a b c d a' b' c' d' : S} (h₁ : a = a') (h₂ : b = b')
    (h₃ : c = c') (h₄ : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [h₁, h₂, h₃, h₄]

lemma fin_two_sub (a b c d a' b' c' d' : R) :
    !![a, b; c, d] - !![a', b'; c', d'] = !![a - a', b - b'; c - c', d - d'] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

variable {p₁ p₂ : R} (hp₁ : p₁ * p₁ = p₁) (hp₂ : p₂ * p₂ = p₂)

include hp₁ hp₂ in

lemma whitehead_mul_diag_sub :
    whitehead (p₁ * p₂) (p₂ * p₁) * !![p₂, 0; 0, 1 - p₁] -
      !![1, 0; 0, 0] * whitehead (p₁ * p₂) (p₂ * p₁) =
      !![0, p₁ * (p₁ - p₂) * p₁; -(p₂ * (p₁ - p₂) * p₂), 0] := by
  have h₁ : ∀ x, p₁ * (p₁ * x) = p₁ * x := fun x ↦ by rw [← mul_assoc, hp₁]
  have h₂ : ∀ x, p₂ * (p₂ * x) = p₂ * x := fun x ↦ by rw [← mul_assoc, hp₂]
  rw [whitehead, Matrix.mul_fin_two, Matrix.mul_fin_two, fin_two_sub]
  refine fin_two_congr ?_ ?_ ?_ ?_ <;>
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
      mul_assoc, two_mul, add_mul, mul_add, hp₁, hp₂, h₁, h₂, neg_sub, sub_self, sub_zero]
  all_goals abel

end Whitehead

lemma karoubi_congr {V : Type u} [Category.{v} V] {X : V} {p p' : X ⟶ X} (h : p = p')
    (hp : p ≫ p = p) (hp' : p' ≫ p' = p') : (⟨X, p, hp⟩ : Karoubi V) = ⟨X, p', hp'⟩ := by
  subst h; rfl

namespace CZ.Lpow

variable {Y : LTheory.InvCat} {l : ℕ}

abbrev baseBicone (T : Y.cz) : BinaryBicone T T :=
  CZ.biconeOf fun v ↦ BinaryBiproduct.bicone (T.obj v) (T.obj v)

lemma baseBicone_total (T : Y.cz) :
    (baseBicone T).fst ≫ (baseBicone T).inl + (baseBicone T).snd ≫ (baseBicone T).inr = 𝟙 _ :=
  IsBilimit.binary_total (CZ.biconeOfIsBilimit fun _ ↦ BinaryBiproduct.isBilimit _ _)

lemma cut_baseBicone (T : Y.cz) (p : ℤ → Prop) [DecidablePred p] :
    (CZ.cut (baseBicone T).pt p).idem = (baseBicone T).fst ≫ (CZ.cut T p).idem ≫
      (baseBicone T).inl + (baseBicone T).snd ≫ (CZ.cut T p).idem ≫ (baseBicone T).inr := by
  rw [CZ.cut_idem, CZ.cut_idem, CZ.biconeOf_fst, CZ.biconeOf_inl, CZ.biconeOf_snd,
    CZ.biconeOf_inr]
  erw [CZ.diag_comp_diag, CZ.diag_comp_diag, CZ.diag_comp_diag, CZ.diag_comp_diag,
    ← CZ.diag_add]
  refine CZ.diag_ext fun v ↦ ?_
  by_cases hv : p v
  · rw [if_pos hv, if_pos hv]
    change 𝟙 (T.obj v ⊞ T.obj v) = biprod.fst ≫ 𝟙 _ ≫ biprod.inl + biprod.snd ≫ 𝟙 _ ≫ biprod.inr
    rw [id_comp, id_comp]
    exact biprod.total.symm
  · rw [if_neg hv, if_neg hv]
    change (0 : T.obj v ⊞ T.obj v ⟶ _) = biprod.fst ≫ 0 ≫ biprod.inl + biprod.snd ≫ 0 ≫ biprod.inr
    rw [zero_comp, comp_zero, zero_comp, comp_zero]
    exact (add_zero _).symm

abbrev lBicone (T : Lpow l (Y.cz : AddCat)) : BinaryBicone T T where
  pt := (baseBicone T).pt
  fst := (Lpow.incl (Y.cz : AddCat) l).map (baseBicone T).fst
  snd := (Lpow.incl (Y.cz : AddCat) l).map (baseBicone T).snd
  inl := (Lpow.incl (Y.cz : AddCat) l).map (baseBicone T).inl
  inr := (Lpow.incl (Y.cz : AddCat) l).map (baseBicone T).inr
  inl_fst := by rw [← Functor.map_comp, BinaryBicone.inl_fst]; exact CategoryTheory.Functor.map_id _ _
  inl_snd := by rw [← Functor.map_comp, BinaryBicone.inl_snd]; exact CategoryTheory.Functor.map_zero _ _ _
  inr_fst := by rw [← Functor.map_comp, BinaryBicone.inr_fst]; exact CategoryTheory.Functor.map_zero _ _ _
  inr_snd := by rw [← Functor.map_comp, BinaryBicone.inr_snd]; exact CategoryTheory.Functor.map_id _ _

lemma lBicone_total (T : Lpow l (Y.cz : AddCat)) :
    (lBicone T).fst ≫ (lBicone T).inl + (lBicone T).snd ≫ (lBicone T).inr = 𝟙 _ := by
  erw [← (Lpow.incl (Y.cz : AddCat) l).map_comp, ← (Lpow.incl (Y.cz : AddCat) l).map_comp, ← (Lpow.incl (Y.cz : AddCat) l).map_add, baseBicone_total]
  exact CategoryTheory.Functor.map_id _ _

lemma chi_lBicone (T : Lpow l (Y.cz : AddCat)) (p : ℤ → Prop) [DecidablePred p] :
    chi (lBicone T).pt p = mat (lBicone T) !![chi T p, 0; 0, chi T p] := by
  erw [mat_diag, chi, chi, ← (Lpow.incl (Y.cz : AddCat) l).map_comp, ← (Lpow.incl (Y.cz : AddCat) l).map_comp, ← (Lpow.incl (Y.cz : AddCat) l).map_comp,
    ← (Lpow.incl (Y.cz : AddCat) l).map_comp, ← (Lpow.incl (Y.cz : AddCat) l).map_add, ← cut_baseBicone]

lemma suppIn_mat {T : Lpow l (Y.cz : AddCat)} {p : ℤ → Prop} [DecidablePred p]
    {m : Matrix (Fin 2) (Fin 2) (End T)} (hm : ∀ i j, SuppIn p (m i j)) :
    SuppIn p (mat (lBicone T) m) := by
  let χ : End T := chi T p
  have hχ : ∀ i j, χ * m i j * χ = m i j := fun i j ↦ hm i j
  have hm' : !![χ, 0; 0, χ] * m * !![χ, 0; 0, χ] = m := by
    rw [Matrix.eta_fin_two m, Matrix.mul_fin_two, Matrix.mul_fin_two]
    refine fin_two_congr ?_ ?_ ?_ ?_ <;> simpa using hχ _ _
  change chi _ p ≫ mat (lBicone T) m ≫ chi _ p = _
  rw [chi_lBicone]
  have h := congrArg (mat (lBicone T)) hm'
  rw [mat_mul, mat_mul] at h
  exact h

variable {T : Lpow l (Y.cz : AddCat)} {P₁ P₂ : End T} (h₁ : P₁ ≫ P₁ = P₁) (h₂ : P₂ ≫ P₂ = P₂)

def deltaMat (P₁ P₂ : End T) : Matrix (Fin 2) (Fin 2) (End T) :=
  !![0, P₁ * (P₁ - P₂) * P₁; -(P₂ * (P₁ - P₂) * P₂), 0]

open ZeroObject in
include h₁ h₂ in

theorem germ_core (p : ℤ → Prop) [DecidablePred p]
    (hsupp : ∀ i j, SuppIn p ((deltaMat P₁ P₂ * whiteheadInv (P₁ * P₂) (P₂ * P₁)) i j))
    (habs : ∀ (e : (Lpow l (Y.cz : AddCat)).Mor (CZ.cut (baseBicone T).pt p).E
      (CZ.cut (baseBicone T).pt p).E) (he : e ≫ e = e),
      StablyIso (⟨_, e, he⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) 0) :
    StablyIso (⟨T, P₁, h₁⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) ⟨T, P₂, h₂⟩ := by
  
  have hp₁ : P₁ * P₁ = P₁ := h₁
  have hp₂ : P₂ * P₂ = P₂ := h₂
  set W := whitehead (P₁ * P₂) (P₂ * P₁) with hW
  set Wi := whiteheadInv (P₁ * P₂) (P₂ * P₁) with hWi
  set D₂ : Matrix (Fin 2) (Fin 2) (End T) := !![P₂, 0; 0, 1 - P₁] with hD₂
  set E₀ : Matrix (Fin 2) (Fin 2) (End T) := !![1, 0; 0, 0] with hE₀
  have hWWi : W * Wi = 1 := whitehead_mul_inv _ _
  have hWiW : Wi * W = 1 := whitehead_inv_mul _ _
  have hD₂D₂ : D₂ * D₂ = D₂ := by
    rw [hD₂, Matrix.mul_fin_two]
    refine fin_two_congr ?_ ?_ ?_ ?_ <;> simp [hp₂, mul_sub, sub_mul, hp₁]
  have hE₀E₀ : E₀ * E₀ = E₀ := by
    rw [hE₀, Matrix.mul_fin_two]
    refine fin_two_congr ?_ ?_ ?_ ?_ <;> simp
  have hEE : (W * D₂ * Wi) * (W * D₂ * Wi) = W * D₂ * Wi := by
    calc (W * D₂ * Wi) * (W * D₂ * Wi) = W * D₂ * (Wi * W) * D₂ * Wi := by noncomm_ring
      _ = W * D₂ * Wi := by rw [hWiW, mul_one, mul_assoc W D₂ D₂, hD₂D₂]
  have hsub : W * D₂ * Wi - E₀ = deltaMat P₁ P₂ * Wi := by
    have := whitehead_mul_diag_sub hp₁ hp₂
    rw [← hW, ← hD₂, ← hE₀] at this
    rw [deltaMat, ← this, sub_mul, mul_assoc E₀, hWWi, mul_one]
  
  set b := lBicone T with hb
  let φ := matHom b (lBicone_total T)
  have hφ : ∀ m, φ m = mat b m := fun _ ↦ rfl
  set e := φ (W * D₂ * Wi) with he_def
  set e₀ := φ E₀ with he₀_def
  set g := φ (deltaMat P₁ P₂ * Wi) with hg_def
  have he : e ≫ e = e := by
    change e * e = e; rw [he_def, ← map_mul, hEE]
  have he₀ : e₀ ≫ e₀ = e₀ := by
    change e₀ * e₀ = e₀; rw [he₀_def, ← map_mul, hE₀E₀]
  have heg : e = e₀ + g := by
    rw [he_def, he₀_def, hg_def, ← map_add, ← hsub, add_sub_cancel]
  have hg : SuppIn p g := suppIn_mat hsupp
  
  let σ := (CZ.cut (baseBicone T).pt p).map (Lpow.incl (Y.cz : AddCat) l)
  have hσ : σ.idem = chi b.pt p := by
    rw [HSFormal.Splitting.map_idem]; rfl
  have hχE₀ : e₀ ≫ chi b.pt p = chi b.pt p ≫ e₀ := by
    rw [chi_lBicone, he₀_def, hφ, ← end_mul_eq, ← end_mul_eq, ← mat_mul, ← mat_mul, hE₀,
      Matrix.mul_fin_two, Matrix.mul_fin_two]
    congr 1
    refine fin_two_congr ?_ ?_ ?_ ?_ <;> simp
  have hcomm : e ≫ σ.idem = σ.idem ≫ e := by
    rw [hσ, heg, add_comp, comp_add, hχE₀, hg.comp_chi, hg.chi_comp]
  have hcomm₀ : e₀ ≫ σ.idem = σ.idem ≫ e₀ := by rw [hσ, hχE₀]
  have hU : σ.partU e = σ.partU e₀ := by
    have h0 : σ.ιU ≫ g = 0 := by
      rw [← hg.chi_comp, ← hσ, HSFormal.Splitting.idem]
      simp only [← assoc, σ.ιU_πE, zero_comp]
    simp only [HSFormal.Splitting.partU]
    rw [heg, add_comp, comp_add, reassoc_of% h0, zero_comp, add_zero]
  have hEU := stablyIso_of_eq_U σ he he₀ hcomm hcomm₀ hU (habs _ _) (habs _ _)
  
  have hq : ((1 : End T) - P₁) ≫ ((1 : End T) - P₁) = (1 : End T) - P₁ := by
    change (1 - P₁) * (1 - P₁) = 1 - P₁
    rw [mul_sub, sub_mul, sub_mul, hp₁, one_mul, mul_one, one_mul, sub_self, sub_zero]
  have hD₂mat : φ D₂ = b.fst ≫ P₂ ≫ b.inl + b.snd ≫ (1 - P₁) ≫ b.inr := mat_diag b P₂ (1 - P₁)
  have hD₂idem : φ D₂ ≫ φ D₂ = φ D₂ := by
    change φ D₂ * φ D₂ = φ D₂; rw [← map_mul, hD₂D₂]
  have hiso₁ : StablyIso (⟨b.pt, e, he⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier)
      ⟨b.pt, φ D₂, hD₂idem⟩ := by
    refine StablyIso.of_karIso he hD₂idem (CZ.karIsoOfFactor he hD₂idem (φ (D₂ * Wi))
      (φ (W * D₂)) ?_ ?_)
    · change φ (W * D₂) * φ (D₂ * Wi) = e
      rw [← map_mul, he_def]; congr 1
      calc W * D₂ * (D₂ * Wi) = W * (D₂ * D₂) * Wi := by noncomm_ring
        _ = W * D₂ * Wi := by rw [hD₂D₂]
    · change φ (D₂ * Wi) * φ (W * D₂) = φ D₂
      rw [← map_mul]; congr 1
      calc D₂ * Wi * (W * D₂) = D₂ * (Wi * W) * D₂ := by noncomm_ring
        _ = D₂ := by rw [hWiW, mul_one, hD₂D₂]
  have hiso₂ : StablyIso (⟨b.pt, φ D₂, hD₂idem⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier)
      ((⟨T, P₂, h₂⟩ : Karoubi _) ⊞ (⟨T, P₁, h₁⟩ : Karoubi _).complement) := by
    rw [karoubi_congr hD₂mat hD₂idem (bicone_idem b h₂ hq)]
    exact StablyIso.of_iso (karoubiBiconeIso b h₂ hq)
  
  have h1 : (1 : End T) ≫ (1 : End T) = (1 : End T) := by
    change (1 : End T) * 1 = 1; rw [mul_one]
  have h0 : (0 : End T) ≫ (0 : End T) = (0 : End T) := by
    change (0 : End T) * 0 = 0; rw [mul_zero]
  have hE₀mat : e₀ = b.fst ≫ (1 : End T) ≫ b.inl + b.snd ≫ (0 : End T) ≫ b.inr :=
    mat_diag b 1 0
  have hzero : StablyIso (⟨b.pt, e₀, he₀⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) 0 := by
    rw [karoubi_congr hE₀mat he₀ (bicone_idem b h1 h0)]
    refine (StablyIso.of_iso (karoubiBiconeIso b h1 h0)).trans ?_
    have hfree : StablyIso (⟨T, (1 : End T), h1⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) 0 :=
      toKaroubi_stablyIso_zero T
    have hz : StablyIso (⟨T, (0 : End T), h0⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) 0 :=
      StablyIso.of_isZero (by
        rw [IsZero.iff_id_eq_zero]; ext; exact rfl) (isZero_zero _)
    exact (hfree.biprod hz).trans (StablyIso.zero_biprod 0)
  
  have key : StablyIso ((⟨T, P₂, h₂⟩ : Karoubi _) ⊞ (⟨T, P₁, h₁⟩ : Karoubi _).complement) 0 :=
    (hiso₂.symm.trans hiso₁.symm).trans (hEU.trans hzero)
  exact (StablyIso.of_biprod_complement key).symm

omit h₁ h₂ in
lemma LeftSupp.mul_right {x : End T} (hx : LeftSupp x) (y : End T) : LeftSupp (x * y) :=
  hx.comp_left y

omit h₁ h₂ in
lemma LeftSupp.mul_left (y : End T) {x : End T} (hx : LeftSupp x) : LeftSupp (y * x) :=
  hx.comp_right y

omit h₁ h₂ in
lemma RightSupp.mul_right {x : End T} (hx : RightSupp x) (y : End T) : RightSupp (x * y) :=
  hx.comp_left y

omit h₁ h₂ in
lemma RightSupp.mul_left (y : End T) {x : End T} (hx : RightSupp x) : RightSupp (y * x) :=
  hx.comp_right y

omit h₁ h₂ in
lemma leftSupp_deltaMat_mul (hD : LeftSupp (P₁ - P₂)) (M : Matrix (Fin 2) (Fin 2) (End T))
    (i j : Fin 2) : LeftSupp ((deltaMat P₁ P₂ * M) i j) := by
  have hΔ : ∀ i k, LeftSupp (deltaMat P₁ P₂ i k) := by
    intro i k
    fin_cases i <;> fin_cases k
    · exact LeftSupp.zero
    · exact (LeftSupp.mul_left P₁ hD).mul_right P₁
    · exact ((LeftSupp.mul_left P₂ hD).mul_right P₂).neg
    · exact LeftSupp.zero
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hΔ i 0).mul_right _).add ((hΔ i 1).mul_right _)

omit h₁ h₂ in
lemma rightSupp_deltaMat_mul (hD : RightSupp (P₁ - P₂)) (M : Matrix (Fin 2) (Fin 2) (End T))
    (i j : Fin 2) : RightSupp ((deltaMat P₁ P₂ * M) i j) := by
  have hΔ : ∀ i k, RightSupp (deltaMat P₁ P₂ i k) := by
    intro i k
    fin_cases i <;> fin_cases k
    · exact RightSupp.zero
    · exact (RightSupp.mul_left P₁ hD).mul_right P₁
    · exact ((RightSupp.mul_left P₂ hD).mul_right P₂).neg
    · exact RightSupp.zero
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hΔ i 0).mul_right _).add ((hΔ i 1).mul_right _)

end CZ.Lpow

namespace CZ.Lpow

variable {Y : LTheory.InvCat} {l : ℕ}

theorem germ_left {T : Lpow l (Y.cz : AddCat)} {P₁ P₂ : (Lpow l (Y.cz : AddCat)).Mor T T}
    (h₁ : P₁ ≫ P₁ = P₁) (h₂ : P₂ ≫ P₂ = P₂) (hD : LeftSupp (P₁ - P₂)) :
    StablyIso (⟨T, P₁, h₁⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) ⟨T, P₂, h₂⟩ := by
  let Q₁ : End T := P₁
  let Q₂ : End T := P₂
  have hent := leftSupp_deltaMat_mul (P₁ := Q₁) (P₂ := Q₂) hD (whiteheadInv (Q₁ * Q₂) (Q₂ * Q₁))
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ i j, SuppIn (· ≤ c)
      ((deltaMat Q₁ Q₂ * whiteheadInv (Q₁ * Q₂) (Q₂ * Q₁)) i j) := by
    obtain ⟨c₀₀, h₀₀⟩ := hent 0 0
    obtain ⟨c₀₁, h₀₁⟩ := hent 0 1
    obtain ⟨c₁₀, h₁₀⟩ := hent 1 0
    obtain ⟨c₁₁, h₁₁⟩ := hent 1 1
    refine ⟨max (max c₀₀ c₀₁) (max c₁₀ c₁₁), fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact h₀₀.mono fun v hv ↦ hv.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact h₀₁.mono fun v hv ↦ hv.trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact h₁₀.mono fun v hv ↦ hv.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact h₁₁.mono fun v hv ↦ hv.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine germ_core (P₁ := Q₁) (P₂ := Q₂) h₁ h₂ (· ≤ c) hc fun e he ↦ ?_
  obtain ⟨F, hF⟩ := karAbsorbs_lpow_of_negHalf l (M := (CZ.cut (baseBicone T).pt (· ≤ c)).E)
    ⟨c, fun v hv ↦ CZ.isZero_cut_E _ _ (by omega)⟩ he
  exact StablyIso.of_karAbsorbs (P := ⟨_, e, he⟩) hF

theorem germ_right {T : Lpow l (Y.cz : AddCat)} {P₁ P₂ : (Lpow l (Y.cz : AddCat)).Mor T T}
    (h₁ : P₁ ≫ P₁ = P₁) (h₂ : P₂ ≫ P₂ = P₂) (hD : RightSupp (P₁ - P₂)) :
    StablyIso (⟨T, P₁, h₁⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) ⟨T, P₂, h₂⟩ := by
  let Q₁ : End T := P₁
  let Q₂ : End T := P₂
  have hent := rightSupp_deltaMat_mul (P₁ := Q₁) (P₂ := Q₂) hD (whiteheadInv (Q₁ * Q₂) (Q₂ * Q₁))
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ i j, SuppIn (c ≤ ·)
      ((deltaMat Q₁ Q₂ * whiteheadInv (Q₁ * Q₂) (Q₂ * Q₁)) i j) := by
    obtain ⟨c₀₀, h₀₀⟩ := hent 0 0
    obtain ⟨c₀₁, h₀₁⟩ := hent 0 1
    obtain ⟨c₁₀, h₁₀⟩ := hent 1 0
    obtain ⟨c₁₁, h₁₁⟩ := hent 1 1
    refine ⟨min (min c₀₀ c₀₁) (min c₁₀ c₁₁), fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact h₀₀.mono fun v hv ↦ ((min_le_left _ _).trans (min_le_left _ _)).trans hv
    · exact h₀₁.mono fun v hv ↦ ((min_le_left _ _).trans (min_le_right _ _)).trans hv
    · exact h₁₀.mono fun v hv ↦ ((min_le_right _ _).trans (min_le_left _ _)).trans hv
    · exact h₁₁.mono fun v hv ↦ ((min_le_right _ _).trans (min_le_right _ _)).trans hv
  refine germ_core (P₁ := Q₁) (P₂ := Q₂) h₁ h₂ (c ≤ ·) hc fun e he ↦ ?_
  obtain ⟨F, hF⟩ := karAbsorbs_lpow_of_posHalf l (M := (CZ.cut (baseBicone T).pt (c ≤ ·)).E)
    ⟨c, fun v hv ↦ CZ.isZero_cut_E _ _ (by omega)⟩ he
  exact StablyIso.of_karAbsorbs (P := ⟨_, e, he⟩) hF

lemma stablyIso_retract {Z T : Lpow l (Y.cz : AddCat)} (i : (Lpow l (Y.cz : AddCat)).Mor Z T)
    (r : (Lpow l (Y.cz : AddCat)).Mor T Z) (hir : i ≫ r = 𝟙 Z)
    {P : (Lpow l (Y.cz : AddCat)).Mor Z Z} (hP : P ≫ P = P) (hQ : (r ≫ P ≫ i) ≫ (r ≫ P ≫ i) =
      r ≫ P ≫ i) :
    StablyIso (⟨T, r ≫ P ≫ i, hQ⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) ⟨Z, P, hP⟩ :=
  StablyIso.of_karIso hQ hP (CZ.karIsoOfFactor hQ hP (r ≫ P) (P ≫ i)
    (by simp only [assoc]; rw [reassoc_of% hP])
    (by simp only [assoc]; rw [reassoc_of% hir, hP]))

lemma retract_idem {Z T : Lpow l (Y.cz : AddCat)} (i : (Lpow l (Y.cz : AddCat)).Mor Z T)
    (r : (Lpow l (Y.cz : AddCat)).Mor T Z) (hir : i ≫ r = 𝟙 Z)
    {P : (Lpow l (Y.cz : AddCat)).Mor Z Z} (hP : P ≫ P = P) :
    (r ≫ P ≫ i) ≫ (r ≫ P ≫ i) = r ≫ P ≫ i := by
  simp only [assoc]; rw [reassoc_of% hir, reassoc_of% hP]

theorem germ_left' {Z Z' T : Lpow l (Y.cz : AddCat)} (i : (Lpow l (Y.cz : AddCat)).Mor Z T)
    (r : (Lpow l (Y.cz : AddCat)).Mor T Z) (hir : i ≫ r = 𝟙 Z)
    (i' : (Lpow l (Y.cz : AddCat)).Mor Z' T) (r' : (Lpow l (Y.cz : AddCat)).Mor T Z')
    (hir' : i' ≫ r' = 𝟙 Z') {P : (Lpow l (Y.cz : AddCat)).Mor Z Z}
    {P' : (Lpow l (Y.cz : AddCat)).Mor Z' Z'} (hP : P ≫ P = P) (hP' : P' ≫ P' = P')
    (hD : LeftSupp (r ≫ P ≫ i - r' ≫ P' ≫ i')) :
    StablyIso (⟨Z, P, hP⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) ⟨Z', P', hP'⟩ :=
  ((stablyIso_retract i r hir hP (retract_idem i r hir hP)).symm.trans
    (germ_left (retract_idem i r hir hP) (retract_idem i' r' hir' hP') hD)).trans
    (stablyIso_retract i' r' hir' hP' (retract_idem i' r' hir' hP'))

theorem germ_right' {Z Z' T : Lpow l (Y.cz : AddCat)} (i : (Lpow l (Y.cz : AddCat)).Mor Z T)
    (r : (Lpow l (Y.cz : AddCat)).Mor T Z) (hir : i ≫ r = 𝟙 Z)
    (i' : (Lpow l (Y.cz : AddCat)).Mor Z' T) (r' : (Lpow l (Y.cz : AddCat)).Mor T Z')
    (hir' : i' ≫ r' = 𝟙 Z') {P : (Lpow l (Y.cz : AddCat)).Mor Z Z}
    {P' : (Lpow l (Y.cz : AddCat)).Mor Z' Z'} (hP : P ≫ P = P) (hP' : P' ≫ P' = P')
    (hD : RightSupp (r ≫ P ≫ i - r' ≫ P' ≫ i')) :
    StablyIso (⟨Z, P, hP⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) ⟨Z', P', hP'⟩ :=
  ((stablyIso_retract i r hir hP (retract_idem i r hir hP)).symm.trans
    (germ_right (retract_idem i r hir hP) (retract_idem i' r' hir' hP') hD)).trans
    (stablyIso_retract i' r' hir' hP' (retract_idem i' r' hir' hP'))

end CZ.Lpow

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.RegKar
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory.Reg

open CategoryTheory Limits Matrix Idempotents

noncomputable section

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] (T : Set ℕ)

variable (G) in

abbrev qgRing (i : ℕ) : RingCat.{0} := RingCat.of (MonoidAlgebra ℚ (G i))

abbrev qgRank : (LTheory.finSuppFreeQG G T : AddCat).carrier → ℕ → ℕ := fun X i ↦ X.obj.rank i

lemma repMat_comp {Γ : Type} [Group Γ] {m n k : ℕ}
    (L : (Fin m → MonoidAlgebra ℚ Γ) →ₗ[MonoidAlgebra ℚ Γ] (Fin n → MonoidAlgebra ℚ Γ))
    (L' : (Fin n → MonoidAlgebra ℚ Γ) →ₗ[MonoidAlgebra ℚ Γ] (Fin k → MonoidAlgebra ℚ Γ)) :
    FreeQGMat.repMat (L'.comp L) = FreeQGMat.repMat L * FreeQGMat.repMat L' :=
  eq_of_vecMul_eq fun x ↦ by
    rw [← FreeQGMat.linearMap_eq_vecMul, ← vecMul_vecMul, ← FreeQGMat.linearMap_eq_vecMul,
      ← FreeQGMat.linearMap_eq_vecMul]
    rfl

lemma repMat_id {Γ : Type} [Group Γ] {m : ℕ} :
    FreeQGMat.repMat (LinearMap.id : (Fin m → MonoidAlgebra ℚ Γ) →ₗ[MonoidAlgebra ℚ Γ] _) = 1 :=
  eq_of_vecMul_eq fun x ↦ by rw [← FreeQGMat.linearMap_eq_vecMul, vecMul_one]; rfl

lemma repMat_vecMulLin {Γ : Type} [Group Γ] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℚ Γ)) : FreeQGMat.repMat (vecMulLin A) = A :=
  eq_of_vecMul_eq fun x ↦ by rw [← FreeQGMat.linearMap_eq_vecMul, vecMulLin_apply]

def qgFibMat : FibMat (LTheory.finSuppFreeQG G T : AddCat) (qgRank T) (qgRing G) where
  mat f i := FreeQGMat.repMat (FreeQGMat.lin f i)
  mat_add f g i := by
    rw [FreeQGMat.lin_add]
    rfl
  mat_comp f g i := by
    rw [FreeQGMat.lin_comp]
    exact repMat_comp _ _
  mat_id X i := by
    rw [AddCat.idMor, FreeQGMat.lin_id]
    exact repMat_id
  ext {X Y f g} h := FreeQGMat.lin_ext fun i ↦ LinearMap.ext fun x ↦ by
    rw [FreeQGMat.linearMap_eq_vecMul, FreeQGMat.linearMap_eq_vecMul (FreeQGMat.lin g i)]
    exact congrArg (x ᵥ* ·) (h i)
  full {X Y} A := ⟨FreeQGMat.ofLin fun i ↦ vecMulLin (A i), fun i ↦ by
    rw [FreeQGMat.lin_ofLin]
    exact repMat_vecMulLin (A i)⟩
  finite X := X.property.1

lemma qg_exists_obj (X : (LTheory.finSuppFreeQG G T : AddCat).carrier) (r : ℕ → ℕ)
    (hr : ∀ i, qgRank T X i = 0 → r i = 0) :
    ∃ Q : (LTheory.finSuppFreeQG G T : AddCat).carrier, qgRank T Q = r :=
  ⟨⟨⟨r, fun _ _ ↦ PUnit.unit⟩, X.property.1.subset fun i hi h0 ↦ hi (hr i h0),
    fun i hi ↦ hr i (X.property.2 i hi)⟩, rfl⟩

theorem regKar_iso (l : ℕ) (E : Karoubi (Lpow (l + 1) (LTheory.finSuppFreeQG G T : AddCat)).carrier) :
    ∃ Q₀ Q₁ : Karoubi (Lpow l (LaurentPos (LTheory.finSuppFreeQG G T : AddCat))).carrier,
      Nonempty (E ⊞ (karoubiMap (Lpow.map l (LaurentPos.incl (LTheory.finSuppFreeQG G T : AddCat)))).obj Q₁ ≅
        (karoubiMap (Lpow.map l (LaurentPos.incl (LTheory.finSuppFreeQG G T : AddCat)))).obj Q₀) :=
  (qgFibMat T).exists_karoubi_iso l (fun i _ e he ↦ theoremR_matrix ℚ (G i) l e he)
    (qg_exists_obj T) E

end

theorem regKarStatement : RegKarStatement := fun _ _ _ T l E ↦
  let ⟨Q₀, Q₁, ⟨φ⟩⟩ := regKar_iso T l E
  ⟨Q₀, Q₁, StablyIso.of_iso φ⟩

end HSFormal.LTheory.Reg

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.Periodize
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive Idempotents

noncomputable section

namespace CZ

variable (Y : LTheory.InvCat)

abbrev periodObj (M : Y) : Y.cz := ⟨fun _ ↦ M⟩

variable {Y}

def degBound {M N : Laurent (Y : AddCat)} (f : (Laurent (Y : AddCat)).Mor M N) : ℕ :=
  (Laurent.support f).sup Int.natAbs

lemma coeff_eq_zero_of_degBound_lt {M N : Laurent (Y : AddCat)}
    {f : (Laurent (Y : AddCat)).Mor M N} {n : ℤ} (h : (degBound f : ℤ) < |n|) :
    Laurent.coeff n f = 0 := by
  by_contra hne
  have h₁ := Finset.le_sup (f := Int.natAbs) (Laurent.mem_support_iff.mpr hne)
  have h₂ : ((n.natAbs : ℕ) : ℤ) = |n| := Int.natCast_natAbs n
  have h₃ : ((n.natAbs : ℕ) : ℤ) ≤ (degBound f : ℤ) := by exact_mod_cast h₁
  omega

lemma support_subset_Icc {M N : Laurent (Y : AddCat)} (f : (Laurent (Y : AddCat)).Mor M N) :
    Laurent.support f ⊆ Finset.Icc (-(degBound f : ℤ)) (degBound f) := fun n hn ↦ by
  have h₁ := Finset.le_sup (f := Int.natAbs) hn
  have h₂ : ((n.natAbs : ℕ) : ℤ) = |n| := Int.natCast_natAbs n
  have h₃ : ((n.natAbs : ℕ) : ℤ) ≤ (degBound f : ℤ) := by exact_mod_cast h₁
  rw [Finset.mem_Icc]
  constructor <;> [have := neg_abs_le n; have := le_abs_self n] <;> omega

def periodizeMat {M N : Laurent (Y : AddCat)} (f : (Laurent (Y : AddCat)).Mor M N) :
    CZ.Mat (periodObj Y M) (periodObj Y N) :=
  fun r' r ↦ Laurent.coeff (r' - r) f

lemma propLE_periodizeMat {M N : Laurent (Y : AddCat)} (f : (Laurent (Y : AddCat)).Mor M N) :
    CZ.PropLE (periodizeMat f) (degBound f) := fun _ _ h ↦ coeff_eq_zero_of_degBound_lt h

def periodizeHom {M N : Laurent (Y : AddCat)} (f : (Laurent (Y : AddCat)).Mor M N) :
    periodObj Y M ⟶ periodObj Y N :=
  ⟨periodizeMat f, degBound f, propLE_periodizeMat f⟩

variable (Y) in

abbrev periodize : (Laurent (Y : AddCat)).carrier ⥤ (Y.cz : AddCat).carrier where
  obj M := periodObj Y M
  map f := periodizeHom f
  map_id M := hom_ext fun w v ↦ by
    change Laurent.coeff (w - v) (𝟙 M) = _
    rw [Laurent.coeff_id]
    by_cases h : v = w
    · subst h; rw [if_pos (by ring), id_apply_self]
    · rw [if_neg (by omega), id_apply_ne _ h]
  map_comp {L M N} f g := hom_ext fun u v ↦ by
    change Laurent.coeff (u - v) (f ≫ g) = (periodizeHom f ≫ periodizeHom g).1 u v
    rw [Laurent.coeff_comp f g _ _ (support_subset_Icc f),
      comp_apply_left (periodizeHom f) (propLE_periodizeMat f)]
    refine Finset.sum_nbij' (fun i ↦ i + v) (fun w ↦ w - v) (fun i hi ↦ ?_) (fun w hw ↦ ?_)
      (fun i _ ↦ by ring) (fun w _ ↦ by ring) (fun i _ ↦ ?_)
    · simp only [Finset.mem_Icc, CZ.window] at hi ⊢; omega
    · simp only [Finset.mem_Icc, CZ.window] at hw ⊢; omega
    · change Laurent.coeff i f ≫ Laurent.coeff (u - v - i) g =
        Laurent.coeff (i + v - v) f ≫ Laurent.coeff (u - (i + v)) g
      rw [show i + v - v = i by ring, show u - (i + v) = u - v - i by ring]

@[simp] lemma periodize_obj (M : Laurent (Y : AddCat)) : (periodize Y).obj M = periodObj Y M := rfl

lemma periodize_map_apply {M N : Laurent (Y : AddCat)} (f : (Laurent (Y : AddCat)).Mor M N)
    (r' r : ℤ) : ((periodize Y).map f).1 r' r = Laurent.coeff (r' - r) f := rfl

lemma propLE_periodize {M N : Laurent (Y : AddCat)} (f : (Laurent (Y : AddCat)).Mor M N) :
    CZ.PropLE ((periodize Y).map f).1 (degBound f) :=
  propLE_periodizeMat f

instance : (periodize Y).Additive where
  map_add {_ _ f g} := hom_ext fun _ _ ↦ Laurent.coeff_add _ f g

instance : (periodize Y).Faithful where
  map_injective {M N f g} h := Laurent.ext fun n ↦ by
    have := congrArg (fun φ : periodObj Y M ⟶ periodObj Y N ↦ φ.1 n 0) h
    change Laurent.coeff (n - 0) f = Laurent.coeff (n - 0) g at this; simpa using this

lemma cut_comp_periodize_comp_cut {M N : Laurent (Y : AddCat)}
    (g : (Laurent (Y : AddCat)).Mor M N) (hg : ∀ n < 0, Laurent.coeff n g = 0) :
    (CZ.cut (periodObj Y M) (0 ≤ ·)).idem ≫ (periodize Y).map g ≫
      (CZ.cut (periodObj Y N) (· < 0)).idem = 0 := by
  rw [← assoc]
  refine hom_ext fun w v ↦ ?_
  rw [cut_idem, cut_idem, comp_diag_apply, diag_comp_apply, zero_apply]
  by_cases hv : 0 ≤ v
  · by_cases hw : w < 0
    · rw [periodize_map_apply, hg _ (by omega), comp_zero, zero_comp]
    · rw [if_neg hw, comp_zero]
  · rw [if_neg hv, zero_comp, zero_comp]

lemma cut_add_cut (X : Y.cz) :
    (CZ.cut X (0 ≤ ·)).idem + (CZ.cut X (· < 0)).idem = 𝟙 X := by
  rw [cut_idem, cut_idem, ← diag_add, ← diag_id]
  exact diag_ext fun v ↦ by by_cases h : 0 ≤ v <;> simp [h, not_lt.mpr, lt_of_not_ge]

lemma cut_comp_cut (X : Y.cz) :
    (CZ.cut X (0 ≤ ·)).idem ≫ (CZ.cut X (· < 0)).idem = 0 := by
  rw [cut_idem, cut_idem, diag_comp_diag, ← diag_zero]
  exact diag_ext fun v ↦ by by_cases h : 0 ≤ v <;> simp [h, not_lt.mpr, lt_of_not_ge]

end CZ

namespace CZ.Lpow

variable {Y : LTheory.InvCat} {l : ℕ}

abbrev periodizePos {M N : Lpow l (LaurentPos (Y : AddCat))}
    (e : (Lpow l (LaurentPos (Y : AddCat))).Mor M N) : (Lpow l (Y.cz : AddCat)).Mor
      ((CZ.periodize Y).obj M) ((CZ.periodize Y).obj N) :=
  (Lpow.map l (CZ.periodize Y)).map ((Lpow.map l (LaurentPos.incl (Y : AddCat))).map e)

lemma chi_comp_periodizePos_comp_chi {M N : Lpow l (LaurentPos (Y : AddCat))}
    (e : (Lpow l (LaurentPos (Y : AddCat))).Mor M N) :
    chi ((CZ.periodize Y).obj M) (0 ≤ ·) ≫ periodizePos e ≫
      chi ((CZ.periodize Y).obj N) (· < 0) = 0 :=
  Lpow.ext fun γ ↦ by
    unfold periodizePos
    rw [chi, chi, Lpow.coeff_incl_comp, Lpow.coeff_comp_incl, Lpow.coeff_map (CZ.periodize Y),
      Lpow.coeff_map (LaurentPos.incl (Y : AddCat)), Lpow.coeff_zero]
    exact CZ.cut_comp_periodize_comp_cut _ fun n hn ↦ LaurentPos.coeff_incl_map_neg _ hn

open ZeroObject in

theorem stablyIso_zero_periodize_pos {M : Lpow l (LaurentPos (Y : AddCat))}
    {e : (Lpow l (LaurentPos (Y : AddCat))).Mor M M} (he : e ≫ e = e) :
    StablyIso (⟨_, periodizePos e, by rw [← Functor.map_comp, ← Functor.map_comp, he]⟩ :
      Karoubi (Lpow l (Y.cz : AddCat)).carrier) 0 := by
  set X : Lpow l (Y.cz : AddCat) := (CZ.periodize Y).obj M with hX
  set P : End X := periodizePos e with hP_def
  have hP : P ≫ P = P := by rw [hP_def, ← Functor.map_comp, ← Functor.map_comp, he]
  let ι := Lpow.incl (Y.cz : AddCat) l
  
  set x : End X := chi X (0 ≤ ·) with hx_def
  set y : End X := chi X (· < 0) with hy_def
  have hy : y = 1 - x := by
    rw [eq_sub_iff_add_eq, add_comm, hx_def, hy_def, chi, chi, ← Functor.map_add, CZ.cut_add_cut]
    exact ι.map_id _
  have hxx : x * x = x := chi_idem _ X
  have htri : (1 - x) * P * x = 0 := by
    rw [← hy]
    exact chi_comp_periodizePos_comp_chi e
  have hPP : P * P = P := hP
  
  set P' : End X := x * P * x + (1 - x) * P * (1 - x) with hP'_def
  have hA : x * P * x * (x * P * x) = x * P * x := by
    calc x * P * x * (x * P * x) = x * P * (x * x) * P * x := by noncomm_ring
      _ = x * P * x * P * x := by rw [hxx]
      _ = x * (P * P) * x - x * P * ((1 - x) * P * x) := by noncomm_ring
      _ = x * P * x := by rw [htri, hPP, mul_zero, sub_zero]
  have hDd : (1 - x) * P * (1 - x) * ((1 - x) * P * (1 - x)) = (1 - x) * P * (1 - x) := by
    calc (1 - x) * P * (1 - x) * ((1 - x) * P * (1 - x))
        = (1 - x) * (P * P) * (1 - x) - (1 - x) * P * ((x - x * x) * P) * (1 - x) -
            ((1 - x) * P * x) * P * (1 - x) := by noncomm_ring
      _ = (1 - x) * P * (1 - x) := by
          simp only [htri, hPP, hxx, sub_self, zero_mul, mul_zero, sub_zero]
  have hAD : x * P * x * ((1 - x) * P * (1 - x)) = 0 := by
    calc x * P * x * ((1 - x) * P * (1 - x)) = x * P * (x - x * x) * P * (1 - x) := by
          noncomm_ring
      _ = 0 := by rw [hxx, sub_self, mul_zero, zero_mul, zero_mul]
  have hDA : (1 - x) * P * (1 - x) * (x * P * x) = 0 := by
    calc (1 - x) * P * (1 - x) * (x * P * x) = (1 - x) * P * (x - x * x) * P * x := by
          noncomm_ring
      _ = 0 := by rw [hxx, sub_self, mul_zero, zero_mul, zero_mul]
  have hP'P' : P' * P' = P' := by
    rw [hP'_def, mul_add, add_mul, add_mul, hA, hDd, hAD, hDA, add_zero, zero_add]
  have hP'i : P' ≫ P' = P' := hP'P'
  
  have hdiff : P - P' = x * P * (1 - x) := by
    have h : P = (x + (1 - x)) * P * (x + (1 - x)) := by noncomm_ring
    conv_lhs => rw [h]
    rw [hP'_def]
    calc (x + (1 - x)) * P * (x + (1 - x)) - (x * P * x + (1 - x) * P * (1 - x))
        = x * P * (1 - x) + (1 - x) * P * x := by noncomm_ring
      _ = x * P * (1 - x) := by rw [htri, add_zero]
  have hleft : LeftSupp (P - P') := by
    rw [hdiff]
    have h1 : LeftSupp ((1 : End X) - x) := by
      rw [← hy]
      exact ⟨-1, (by rw [SuppIn, chi_idem, chi_idem] :
        SuppIn (· < 0) (chi X (· < 0))).mono fun v hv ↦ by omega⟩
    exact h1.comp_right (P ≫ x)
  have hstep := germ_left hP hP'i hleft
  
  let σ := (CZ.cut X (0 ≤ ·)).map ι
  have hσ : σ.idem = x := by rw [HSFormal.Splitting.map_idem]; rfl
  have hxP' : x * P' = x * P * x := by
    rw [hP'_def]
    calc x * (x * P * x + (1 - x) * P * (1 - x))
        = (x * x) * P * x + (x - x * x) * P * (1 - x) := by noncomm_ring
      _ = x * P * x := by rw [hxx, sub_self, zero_mul, zero_mul, add_zero]
  have hP'x : P' * x = x * P * x := by
    rw [hP'_def]
    calc (x * P * x + (1 - x) * P * (1 - x)) * x
        = x * P * (x * x) + (1 - x) * P * (x - x * x) := by noncomm_ring
      _ = x * P * x := by rw [hxx, sub_self, mul_zero, add_zero]
  have hc : P' ≫ σ.idem = σ.idem ≫ P' := by
    rw [hσ]
    change x * P' = P' * x
    rw [hxP', hP'x]
  obtain ⟨F₁, hF₁⟩ := karAbsorbs_lpow_of_posHalf l (M := (CZ.cut X (0 ≤ ·)).E)
    ⟨0, fun v hv ↦ CZ.isZero_cut_E _ _ (by omega)⟩ (SplitKar.idem_E σ hP'i hc)
  obtain ⟨F₂, hF₂⟩ := karAbsorbs_lpow_of_negHalf l (M := (CZ.cut X (0 ≤ ·)).U)
    ⟨-1, fun v hv ↦ CZ.isZero_cut_U _ _ (by omega)⟩ (SplitKar.idem_U σ hP'i hc)
  exact hstep.trans (StablyIso.of_karAbsorbs (P := ⟨X, P', hP'i⟩)
    (karAbsorbs_of_splitting σ hc hF₁ hF₂))

theorem karAbsorbs_periodize_pos {M : Lpow l (LaurentPos (Y : AddCat))}
    {e : (Lpow l (LaurentPos (Y : AddCat))).Mor M M} (he : e ≫ e = e) :
    ∃ F : Lpow l (Y.cz : AddCat), LTheory.KarAbsorbs (periodizePos e) F := by
  have hP : periodizePos e ≫ periodizePos e = periodizePos e := by
    rw [← Functor.map_comp, ← Functor.map_comp, he]
  obtain ⟨F, F', h⟩ := (stablyIso_zero_iff _).mp (stablyIso_zero_periodize_pos he)
  obtain ⟨G, hG⟩ := karAbsorbs_lpow_id F
  obtain ⟨G', hG'⟩ := karAbsorbs_lpow_id F'
  exact ⟨_, karAbsorbs_of_karStablyFree hP h hG hG'⟩

end CZ.Lpow

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.BassStatement
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive Idempotents

noncomputable section

def TheoremBStatement : Prop :=
  ∀ (Y : LTheory.InvCat) (l : ℕ) (X : Lpow l (Y.cz : AddCat)) (p : (Lpow l (Y.cz : AddCat)).Mor X X)
    (hp : p ≫ p = p), ∃ E : Karoubi (Lpow (l + 1) (Y : AddCat)).carrier,
      StablyIso (⟨X, p, hp⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier)
        ((karoubiMap (Lpow.map l (CZ.periodize Y))).obj E)

open ZeroObject in

lemma stablyIso_zero_periodize {Y : LTheory.InvCat} {l : ℕ}
    {E : Karoubi (Lpow (l + 1) (Y : AddCat)).carrier} (hE : StablyIso E 0) :
    StablyIso ((karoubiMap (Lpow.map l (CZ.periodize Y))).obj E) 0 :=
  haveI := Lpow.instAdditiveMapSucc l (CZ.periodize Y)
  (hE.map (Lpow.map l (CZ.periodize Y))).trans
    (StablyIso.of_isZero (Functor.map_isZero _ (isZero_zero _)) (isZero_zero _))

open ZeroObject in

lemma stablyIso_zero_of_theoremB (hB : TheoremBStatement) {Y : LTheory.InvCat} {l : ℕ}
    (hV : ∀ E : Karoubi (Lpow (l + 1) (Y : AddCat)).carrier, StablyIso E 0)
    {X : Lpow l (Y.cz : AddCat)} (p : (Lpow l (Y.cz : AddCat)).Mor X X) (hp : p ≫ p = p) :
    StablyIso (⟨X, p, hp⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier) 0 :=
  let ⟨E, hE⟩ := hB Y l X p hp
  hE.trans (stablyIso_zero_periodize (hV E))

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.CornerPZ
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive Idempotents

noncomputable section

universe v u

namespace Lpow

variable {D : AddCat.{v, u}}

lemma coeff_extend_comp_w {l : ℕ} {X Z : Lpow l D} (n m : ℤ) (α : Fin l → ℤ)
    (f : (Lpow l D).Mor X Z) :
    coeff (Fin.cons n α : Fin (l + 1) → ℤ) ((extend D l).map f ≫ w l m Z) =
      if m = n then coeff α f else 0 := by
  rw [coeff_cons, w, coeff_comp_incl (D := Laurent D), coeff_map,
    ← Laurent.single_eq_incl_comp_T, Laurent.coeff_single]

end Lpow

namespace CZ.Corner

open CZ.Window

variable {Y : LTheory.InvCat} (Z : Y.czBdd)

def ubound (j : ℤ) : ℕ := (Window.hi Z - j).toNat + (j - Window.lo Z).toNat

lemma abs_le_ubound {j w : ℤ} (hw : Window.lo Z ≤ w ∧ w ≤ Window.hi Z) : |w - j| ≤ (ubound Z j : ℤ) := by
  rw [abs_le]; unfold ubound; constructor <;> omega

def Umat (j : ℤ) : CZ.Mat (periodObj Y (Window.pt Z)) Z.obj := fun w v ↦ if v = j then Window.π Z w else 0

lemma propLE_Umat (j : ℤ) : CZ.PropLE (Umat Z j) (ubound Z j) := fun w v h ↦ by
  unfold Umat
  split_ifs with hv
  · subst hv
    by_cases hw : Window.lo Z ≤ w ∧ w ≤ Window.hi Z
    · exact absurd h (not_lt.mpr (abs_le_ubound Z hw))
    · exact (isZero_of_not_mem Z hw).eq_of_tgt _ _
  · rfl

def U (j : ℤ) : periodObj Y (Window.pt Z) ⟶ Z.obj := CZ.homMk (Umat Z j) _ (propLE_Umat Z j)

lemma U_apply (j w v : ℤ) : (U Z j).1 w v = if v = j then Window.π Z w else 0 := rfl

def Usmat (j : ℤ) : CZ.Mat Z.obj (periodObj Y (Window.pt Z)) := fun w v ↦ if w = j then Window.ι Z v else 0

lemma propLE_Usmat (j : ℤ) : CZ.PropLE (Usmat Z j) (ubound Z j) := fun w v h ↦ by
  unfold Usmat
  split_ifs with hw
  · subst hw
    by_cases hv : Window.lo Z ≤ v ∧ v ≤ Window.hi Z
    · exact absurd h (not_lt.mpr (by rw [abs_sub_comm]; exact abs_le_ubound Z hv))
    · exact (isZero_of_not_mem Z hv).eq_of_src _ _
  · rfl

def Us (j : ℤ) : Z.obj ⟶ periodObj Y (Window.pt Z) := CZ.homMk (Usmat Z j) _ (propLE_Usmat Z j)

lemma Us_apply (j w v : ℤ) : (Us Z j).1 w v = if w = j then Window.ι Z v else 0 := rfl

lemma comp_U_apply {T : Y.cz} (f : T ⟶ periodObj Y (Window.pt Z)) (j w v : ℤ) :
    (f ≫ U Z j).1 w v = f.1 j v ≫ Window.π Z w := by
  rw [CZ.comp_apply, finsum_eq_single _ j fun x hx ↦ by rw [U_apply, if_neg hx, comp_zero],
    U_apply, if_pos rfl]

lemma Us_comp_apply {T : Y.cz} (f : periodObj Y (Window.pt Z) ⟶ T) (j w v : ℤ) :
    (Us Z j ≫ f).1 w v = Window.ι Z v ≫ f.1 w j := by
  rw [CZ.comp_apply, finsum_eq_single _ j fun x hx ↦ by rw [Us_apply, if_neg hx, zero_comp],
    Us_apply, if_pos rfl]

lemma U_comp_apply {T : Y.cz} (φ : Z.obj ⟶ T) (j w v : ℤ) :
    (U Z j ≫ φ).1 w v = if v = j then ∑ x ∈ Window.supp Z, Window.π Z x ≫ φ.1 w x else 0 := by
  rw [CZ.comp_apply]
  split_ifs with hv
  · rw [finsum_eq_sum_of_support_subset _ (s := Window.supp Z) fun x hx ↦ Finset.mem_coe.2
      (by_contra fun hx' ↦ (Function.mem_support.1 hx) (by
        rw [U_apply, if_pos hv, (isZero_of_not_mem_supp Z hx').eq_of_tgt (Window.π Z x) 0,
          zero_comp]))]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [U_apply, if_pos hv]
  · exact finsum_eq_zero_of_forall_eq_zero fun x ↦ by rw [U_apply, if_neg hv, zero_comp]

lemma comp_Us_apply {T : Y.cz} (φ : T ⟶ Z.obj) (j w v : ℤ) :
    (φ ≫ Us Z j).1 w v = if w = j then ∑ y ∈ Window.supp Z, φ.1 y v ≫ Window.ι Z y else 0 := by
  rw [CZ.comp_apply]
  split_ifs with hw
  · rw [finsum_eq_sum_of_support_subset _ (s := Window.supp Z) fun y hy ↦ Finset.mem_coe.2
      (by_contra fun hy' ↦ (Function.mem_support.1 hy) (by
        rw [Us_apply, if_pos hw, (isZero_of_not_mem_supp Z hy').eq_of_src (Window.ι Z y) 0,
          comp_zero]))]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [Us_apply, if_pos hw]
  · exact finsum_eq_zero_of_forall_eq_zero fun y ↦ by rw [Us_apply, if_neg hw, comp_zero]

lemma U_comp_comp_Us_apply {g : Z ⟶ Z} {φ : Z.obj ⟶ Z.obj} (hgφ : g.hom = φ) (j k w v : ℤ) :
    (U Z j ≫ φ ≫ Us Z k).1 w v = if v = j ∧ w = k then Window.sumHom g else 0 := by
  rw [U_comp_apply]
  by_cases hv : v = j
  · rw [if_pos hv]
    by_cases hw : w = k
    · rw [if_pos (show v = j ∧ w = k from ⟨hv, hw⟩), Window.sumHom, hgφ]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [comp_Us_apply, if_pos hw, comp_sum]
    · rw [if_neg (show ¬(v = j ∧ w = k) from fun h ↦ hw h.2)]
      exact Finset.sum_eq_zero fun x _ ↦ by rw [comp_Us_apply, if_neg hw, comp_zero]
  · rw [if_neg hv, if_neg (show ¬(v = j ∧ w = k) from fun h ↦ hv h.1)]

lemma Us_comp_U (j k : ℤ) : Us Z j ≫ U Z k = if j = k then 𝟙 Z.obj else 0 := by
  refine CZ.hom_ext fun w v ↦ ?_
  rw [Us_comp_apply, U_apply]
  by_cases hjk : j = k
  · rw [if_pos hjk, if_pos hjk]
    by_cases hvw : v = w
    · subst hvw; rw [ι_π_self, id_apply_self]
    · rw [ι_π_ne Z hvw, id_apply_ne _ hvw]
  · rw [if_neg hjk, if_neg hjk, comp_zero]; rfl

lemma Us_comp_U_self (j : ℤ) : Us Z j ≫ U Z j = 𝟙 Z.obj := by
  rw [Us_comp_U, if_pos rfl]

lemma cut_comp_U (P : ℤ → Prop) [DecidablePred P] (k : ℤ) :
    (CZ.cut (periodObj Y (Window.pt Z)) P).idem ≫ U Z k = if P k then U Z k else 0 := by
  refine CZ.hom_ext fun w v ↦ ?_
  rw [cut_idem, diag_comp_apply, U_apply]
  by_cases hv : v = k
  · subst hv
    by_cases hP : P v
    · rw [if_pos hP, if_pos hP, if_pos rfl, id_comp, U_apply, if_pos rfl]
    · rw [if_neg hP, if_neg hP, zero_comp]; rfl
  · rw [if_neg hv, comp_zero]
    split_ifs
    · rw [U_apply, if_neg hv]
    · rfl

lemma Us_comp_cut (P : ℤ → Prop) [DecidablePred P] (k : ℤ) :
    Us Z k ≫ (CZ.cut (periodObj Y (Window.pt Z)) P).idem = if P k then Us Z k else 0 := by
  refine CZ.hom_ext fun w v ↦ ?_
  rw [cut_idem, comp_diag_apply, Us_apply]
  by_cases hw : w = k
  · subst hw
    by_cases hP : P w
    · rw [if_pos hP, if_pos hP, if_pos rfl, comp_id, Us_apply, if_pos rfl]
    · rw [if_neg hP, if_neg hP, comp_zero]; rfl
  · rw [if_neg hw, zero_comp]
    split_ifs
    · rw [Us_apply, if_neg hw]
    · rfl

lemma sumHom_zero' : Window.sumHom (0 : Z ⟶ Z) = 0 := by have := (Window.sumF Y).additive; exact (Window.sumF Y).F.map_zero Z Z

section Periodic

variable {Z} {M : periodObj Y (Window.pt Z) ⟶ periodObj Y (Window.pt Z)} {g : ℤ → (Z ⟶ Z)}
  {φ : ℤ → (Z.obj ⟶ Z.obj)} (hM : ∀ w v, M.1 w v = Window.sumHom (g (w - v)))
  (hgφ : ∀ n, (g n).hom = φ n)
include hM hgφ

lemma comp_U_eq (S : Finset ℤ) (hS : ∀ n ∉ S, g n = 0) (j : ℤ) :
    M ≫ U Z j = ∑ n ∈ S, U Z (j - n) ≫ φ n := by
  refine CZ.hom_ext fun w v ↦ ?_
  rw [comp_U_apply, hM, CZ.sum_apply]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun n _ ↦ (U_comp_apply Z (φ n) (j - n) w v).symm)
  by_cases hn : j - v ∈ S
  · rw [Finset.sum_eq_single (j - v) (fun n _ hne ↦ if_neg (by omega))
      (fun h ↦ absurd hn h), if_pos (show v = j - (j - v) by ring), sumHom_π, hgφ]
  · rw [hS _ hn, sumHom_zero', zero_comp]
    refine (Finset.sum_eq_zero fun n hnS ↦ if_neg fun h ↦ hn ?_).symm
    rwa [h, sub_sub_cancel]

lemma Us_comp_eq (S : Finset ℤ) (hS : ∀ n ∉ S, g n = 0) (j : ℤ) :
    Us Z j ≫ M = ∑ n ∈ S, φ n ≫ Us Z (j + n) := by
  refine CZ.hom_ext fun w v ↦ ?_
  rw [Us_comp_apply, hM, CZ.sum_apply]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun n _ ↦ (comp_Us_apply Z (φ n) (j + n) w v).symm)
  by_cases hn : w - j ∈ S
  · rw [Finset.sum_eq_single (w - j) (fun n _ hne ↦ if_neg (by omega))
      (fun h ↦ absurd hn h), if_pos (show w = j + (w - j) by ring), ι_sumHom, hgφ]
  · rw [hS _ hn, sumHom_zero', comp_zero]
    refine (Finset.sum_eq_zero fun n hnS ↦ if_neg fun h ↦ hn ?_).symm
    rwa [h, add_sub_cancel_left]

variable (hg : ∀ n, n < -1 ∨ 1 < n → g n = 0)
include hg

lemma cut_comp_comp_cut_pos_neg :
    (CZ.cut (periodObj Y (Window.pt Z)) (1 ≤ ·)).idem ≫ M ≫ (CZ.cut (periodObj Y (Window.pt Z)) (· ≤ 0)).idem =
      U Z 1 ≫ φ (-1) ≫ Us Z 0 := by
  refine CZ.hom_ext fun w v ↦ ?_
  rw [U_comp_comp_Us_apply Z (hgφ (-1)), cut_idem, cut_idem, diag_comp_apply, comp_diag_apply,
    hM]
  by_cases h : v = 1 ∧ w = 0
  · rw [if_pos h, h.1, h.2, if_pos (show (1 : ℤ) ≤ 1 by omega),
      if_pos (show (0 : ℤ) ≤ 0 by omega), id_comp, comp_id]
    rfl
  · rw [if_neg h]
    by_cases hv : 1 ≤ v
    · by_cases hw : w ≤ 0
      · rw [if_pos hv, if_pos hw, id_comp, comp_id, hg (w - v) (by omega),
          sumHom_zero']
      · rw [if_neg hw, comp_zero, comp_zero]
    · rw [if_neg hv, zero_comp]

lemma cut_comp_comp_cut_neg_pos :
    (CZ.cut (periodObj Y (Window.pt Z)) (· ≤ 0)).idem ≫ M ≫ (CZ.cut (periodObj Y (Window.pt Z)) (1 ≤ ·)).idem =
      U Z 0 ≫ φ 1 ≫ Us Z 1 := by
  refine CZ.hom_ext fun w v ↦ ?_
  rw [U_comp_comp_Us_apply Z (hgφ 1), cut_idem, cut_idem, diag_comp_apply, comp_diag_apply, hM]
  by_cases h : v = 0 ∧ w = 1
  · rw [if_pos h, h.1, h.2, if_pos (show (1 : ℤ) ≤ 1 by omega),
      if_pos (show (0 : ℤ) ≤ 0 by omega), id_comp, comp_id]
    rfl
  · rw [if_neg h]
    by_cases hv : v ≤ 0
    · by_cases hw : 1 ≤ w
      · rw [if_pos hv, if_pos hw, id_comp, comp_id, hg (w - v) (by omega),
          sumHom_zero']
      · rw [if_neg hw, comp_zero, comp_zero]
    · rw [if_neg hv, zero_comp]

end Periodic

abbrev bddIncl (Y : LTheory.InvCat) : (Y.czBdd : AddCat).carrier ⥤ (Y.cz : AddCat).carrier :=
  (Y.cz.subIncl (CZ.bdd Y)).F

instance (Y : LTheory.InvCat) : (bddIncl Y).Additive := (Y.cz.subIncl (CZ.bdd Y)).additive

abbrev sumFun (Y : LTheory.InvCat) : (Y.czBdd : AddCat).carrier ⥤ (Y : AddCat).carrier :=
  (Window.sumF Y).F

instance (Y : LTheory.InvCat) : (sumFun Y).Additive := (Window.sumF Y).additive

instance (Y : LTheory.InvCat) : (Laurent.map (sumFun Y)).Additive where
  map_add {_ _ f g} := Laurent.ext fun n => by
    simp only [Laurent.coeff_map, Laurent.coeff_add]
    exact (Window.sumF Y).additive.map_add

instance (Y : LTheory.InvCat) (l : ℕ) : (Lpow.extend (Y.cz : AddCat) l).Additive where
  map_add {_ _ f g} := Lpow.mapHom_add l (Laurent.incl (Y.cz : AddCat)) f g

variable {l : ℕ}

abbrev perSum {Z : Y.czBdd} (P : (Lpow (l + 1) (Y.czBdd : AddCat)).Mor Z Z) :
    (Lpow l (Y.cz : AddCat)).Mor (periodObj Y (Window.pt Z)) (periodObj Y (Window.pt Z)) :=
  (Lpow.map l (CZ.periodize Y)).map ((Lpow.map (l + 1) (sumFun Y)).map P)

lemma perSum_coeff_apply {Z : Y.czBdd} (P : (Lpow (l + 1) (Y.czBdd : AddCat)).Mor Z Z)
    (α : Fin l → ℤ) (w v : ℤ) :
    (Lpow.coeff α (perSum P)).1 w v = Window.sumHom (Lpow.coeff (Fin.cons (w - v) α) P) := by
  rw [Lpow.coeff_cons, Lpow.coeff_map (CZ.periodize Y), periodize_map_apply]
  change Laurent.coeff (w - v)
    (Lpow.coeff α ((Lpow.map l (Laurent.map (sumFun Y))).map P)) = _
  rw [Lpow.coeff_map]
  exact Laurent.coeff_map (sumFun Y) (w - v) _

lemma coeff_hom {k : ℕ} {Z Z' : Y.czBdd} (P : (Lpow k (Y.czBdd : AddCat)).Mor Z Z')
    (γ : Fin k → ℤ) :
    (Lpow.coeff γ P).hom = Lpow.coeff γ ((Lpow.map k (bddIncl Y)).map P) := by
  rw [Lpow.coeff_map]; rfl

section Lift

variable {Z : Y.czBdd} {P : (Lpow (l + 1) (Y.czBdd : AddCat)).Mor Z Z}
  {F : ℤ → (Lpow l (Y.cz : AddCat)).Mor Z.obj Z.obj}
  (hF : ∀ n α, Lpow.coeff (Fin.cons n α : Fin (l + 1) → ℤ)
    ((Lpow.map (l + 1) (bddIncl Y)).map P) = Lpow.coeff α (F n))
include hF

lemma coeff_hom_eq (n : ℤ) (α : Fin l → ℤ) :
    (Lpow.coeff (Fin.cons n α : Fin (l + 1) → ℤ) P).hom = Lpow.coeff α (F n) := by
  rw [coeff_hom, hF]

lemma coeff_eq_zero {n : ℤ} (hn : F n = 0) (α : Fin l → ℤ) :
    Lpow.coeff (Fin.cons n α : Fin (l + 1) → ℤ) P = 0 :=
  ObjectProperty.hom_ext _ (by rw [coeff_hom_eq hF, hn, Lpow.coeff_zero]; rfl)

lemma perSum_comp_U (S : Finset ℤ) (hS : ∀ n ∉ S, F n = 0) (j : ℤ) :
    perSum P ≫ (Lpow.incl (Y.cz : AddCat) l).map (U Z j) =
      ∑ n ∈ S, (Lpow.incl (Y.cz : AddCat) l).map (U Z (j - n)) ≫ F n :=
  Lpow.ext fun α ↦ by
    rw [Lpow.coeff_comp_incl, Lpow.coeff_sum]
    refine (comp_U_eq (M := Lpow.coeff α (perSum P))
      (g := fun n ↦ Lpow.coeff (Fin.cons n α : Fin (l + 1) → ℤ) P)
      (φ := fun n ↦ Lpow.coeff α (F n)) (perSum_coeff_apply P α) (fun n ↦ coeff_hom_eq hF n α)
      S (fun n hn ↦ coeff_eq_zero hF (hS n hn) α) j).trans ?_
    exact Finset.sum_congr rfl fun n _ ↦
      (Lpow.coeff_incl_comp (D := (Y.cz : AddCat)) α (U Z (j - n)) (F n)).symm

omit hF in
lemma perSum_comp_U_assoc : ∀ {Y : HSFormal.LTheory.InvCat} {l : ℕ} {Z : Y.czBdd.carrier} {P : (HSFormal.LTheory.Lpow (l + 1) ↑Y.czBdd).Mor Z Z} {F : ℤ → (HSFormal.LTheory.Lpow l ↑Y.cz).Mor Z.obj Z.obj}, (∀ (n : ℤ) (α : Fin l → ℤ), (HSFormal.LTheory.Lpow.coeff (Fin.cons n α)) ((HSFormal.LTheory.Lpow.map (l + 1) (HSFormal.LTheory.CZ.Corner.bddIncl Y)).map P) = (HSFormal.LTheory.Lpow.coeff α) (F n)) → ∀ (S : Finset ℤ), (∀ n ∉ S, F n = 0) → ∀ (j : ℤ) {Z_1 : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} (h : (HSFormal.LTheory.Lpow.incl (↑Y.cz) l).obj Z.obj ⟶ Z_1), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Corner.perSum P) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.Lpow.incl (↑Y.cz) l).map (HSFormal.LTheory.CZ.Corner.U Z j)) h) = CategoryTheory.CategoryStruct.comp (∑ x ∈ S, CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.Lpow.incl (↑Y.cz) l).map (HSFormal.LTheory.CZ.Corner.U Z (j - x))) (F x)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.Corner.perSum_comp_U _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma Us_comp_perSum (S : Finset ℤ) (hS : ∀ n ∉ S, F n = 0) (j : ℤ) :
    (Lpow.incl (Y.cz : AddCat) l).map (Us Z j) ≫ perSum P =
      ∑ n ∈ S, F n ≫ (Lpow.incl (Y.cz : AddCat) l).map (Us Z (j + n)) :=
  Lpow.ext fun α ↦ by
    rw [Lpow.coeff_incl_comp, Lpow.coeff_sum]
    refine (Us_comp_eq (M := Lpow.coeff α (perSum P))
      (g := fun n ↦ Lpow.coeff (Fin.cons n α : Fin (l + 1) → ℤ) P)
      (φ := fun n ↦ Lpow.coeff α (F n)) (perSum_coeff_apply P α) (fun n ↦ coeff_hom_eq hF n α)
      S (fun n hn ↦ coeff_eq_zero hF (hS n hn) α) j).trans ?_
    exact Finset.sum_congr rfl fun n _ ↦
      (Lpow.coeff_comp_incl (D := (Y.cz : AddCat)) α (F n) (Us Z (j + n))).symm

variable (hF3 : ∀ n, n < -1 ∨ 1 < n → F n = 0)
include hF3

lemma chi_comp_perSum_comp_chi_pos_neg :
    Lpow.chi (periodObj Y (Window.pt Z)) (1 ≤ ·) ≫ perSum P ≫ Lpow.chi (periodObj Y (Window.pt Z)) (· ≤ 0) =
      (Lpow.incl (Y.cz : AddCat) l).map (U Z 1) ≫ F (-1) ≫
        (Lpow.incl (Y.cz : AddCat) l).map (Us Z 0) :=
  Lpow.ext fun α ↦ by
    rw [Lpow.chi, Lpow.chi, Lpow.coeff_incl_comp, Lpow.coeff_comp_incl, Lpow.coeff_incl_comp,
      Lpow.coeff_comp_incl]
    exact cut_comp_comp_cut_pos_neg (M := Lpow.coeff α (perSum P))
      (g := fun n ↦ Lpow.coeff (Fin.cons n α : Fin (l + 1) → ℤ) P)
      (φ := fun n ↦ Lpow.coeff α (F n)) (perSum_coeff_apply P α) (fun n ↦ coeff_hom_eq hF n α)
      (fun n hn ↦ coeff_eq_zero hF (hF3 n hn) α)

lemma chi_comp_perSum_comp_chi_neg_pos :
    Lpow.chi (periodObj Y (Window.pt Z)) (· ≤ 0) ≫ perSum P ≫ Lpow.chi (periodObj Y (Window.pt Z)) (1 ≤ ·) =
      (Lpow.incl (Y.cz : AddCat) l).map (U Z 0) ≫ F 1 ≫
        (Lpow.incl (Y.cz : AddCat) l).map (Us Z 1) :=
  Lpow.ext fun α ↦ by
    rw [Lpow.chi, Lpow.chi, Lpow.coeff_incl_comp, Lpow.coeff_comp_incl, Lpow.coeff_incl_comp,
      Lpow.coeff_comp_incl]
    exact cut_comp_comp_cut_neg_pos (M := Lpow.coeff α (perSum P))
      (g := fun n ↦ Lpow.coeff (Fin.cons n α : Fin (l + 1) → ℤ) P)
      (φ := fun n ↦ Lpow.coeff α (F n)) (perSum_coeff_apply P α) (fun n ↦ coeff_hom_eq hF n α)
      (fun n hn ↦ coeff_eq_zero hF (hF3 n hn) α)

end Lift

section Symbol

variable {X : Lpow l (Y.cz : AddCat)}

def ext (f : (Lpow l (Y.cz : AddCat)).Mor X X) : (Lpow (l + 1) (Y.cz : AddCat)).Mor X X :=
  (Lpow.extend _ l).map f

lemma ext_comp (f g : (Lpow l (Y.cz : AddCat)).Mor X X) : ext (f ≫ g) = ext f ≫ ext g :=
  (Lpow.extend _ l).map_comp f g

lemma ext_add (f g : (Lpow l (Y.cz : AddCat)).Mor X X) : ext (f + g) = ext f + ext g :=
  (Lpow.extend _ l).map_add

lemma ext_zero : ext (0 : (Lpow l (Y.cz : AddCat)).Mor X X) = 0 :=
  (Lpow.extend _ l).map_zero _ _

lemma ext_chi (P : ℤ → Prop) [DecidablePred P] :
    ext (Lpow.chi X P) = Lpow.chi (l := l + 1) X P :=
  Lpow.extend_chi X P

lemma w_comp_ext (n : ℤ) (f : (Lpow l (Y.cz : AddCat)).Mor X X) :
    Lpow.w l n X ≫ ext f = ext f ≫ Lpow.w l n X :=
  Lpow.w_comm_extend l n f

lemma w_comp_ext_assoc (n : ℤ) (f : (Lpow l (Y.cz : AddCat)).Mor X X)
    (k : (Lpow (l + 1) (Y.cz : AddCat)).Mor X X) :
    Lpow.w l n X ≫ ext f ≫ k = ext f ≫ Lpow.w l n X ≫ k := by
  rw [← assoc, w_comp_ext, assoc]

def symb (f₀ f₁ f₂ : (Lpow l (Y.cz : AddCat)).Mor X X) : (Lpow (l + 1) (Y.cz : AddCat)).Mor X X :=
  ext f₀ + ext f₁ ≫ Lpow.w l 1 X + ext f₂ ≫ Lpow.w l (-1) X

def symbCoeff (f₀ f₁ f₂ : (Lpow l (Y.cz : AddCat)).Mor X X) (n : ℤ) :
    (Lpow l (Y.cz : AddCat)).Mor X X :=
  if n = 0 then f₀ else if n = 1 then f₁ else if n = -1 then f₂ else 0

lemma coeff_symb (f₀ f₁ f₂ : (Lpow l (Y.cz : AddCat)).Mor X X) (n : ℤ) (α : Fin l → ℤ) :
    Lpow.coeff (Fin.cons n α : Fin (l + 1) → ℤ) (symb f₀ f₁ f₂) =
      Lpow.coeff α (symbCoeff f₀ f₁ f₂ n) := by
  rw [symb, Lpow.coeff_add, Lpow.coeff_add, ext, ext, ext, Lpow.coeff_extend,
    Lpow.coeff_extend_comp_w, Lpow.coeff_extend_comp_w, symbCoeff]
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases h1 : n = 1
    · subst h1; simp
    · by_cases h2 : n = -1
      · subst h2; simp
      · simp [h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]

@[simp] lemma symbCoeff_zero (f₀ f₁ f₂ : (Lpow l (Y.cz : AddCat)).Mor X X) :
    symbCoeff f₀ f₁ f₂ 0 = f₀ := by simp [symbCoeff]

@[simp] lemma symbCoeff_one (f₀ f₁ f₂ : (Lpow l (Y.cz : AddCat)).Mor X X) :
    symbCoeff f₀ f₁ f₂ 1 = f₁ := by simp [symbCoeff]

@[simp] lemma symbCoeff_neg_one (f₀ f₁ f₂ : (Lpow l (Y.cz : AddCat)).Mor X X) :
    symbCoeff f₀ f₁ f₂ (-1) = f₂ := by simp [symbCoeff]

lemma symbCoeff_eq_zero (f₀ f₁ f₂ : (Lpow l (Y.cz : AddCat)).Mor X X) {n : ℤ}
    (hn : n < -1 ∨ 1 < n) : symbCoeff f₀ f₁ f₂ n = 0 := by
  rw [symbCoeff, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma symb_comp_symb (f₀ f₁ f₂ g₀ g₁ g₂ : (Lpow l (Y.cz : AddCat)).Mor X X) :
    symb f₀ f₁ f₂ ≫ symb g₀ g₁ g₂ =
      symb (f₀ ≫ g₀ + f₁ ≫ g₂ + f₂ ≫ g₁) (f₀ ≫ g₁ + f₁ ≫ g₀) (f₀ ≫ g₂ + f₂ ≫ g₀) +
        ext (f₁ ≫ g₁) ≫ Lpow.w l 2 X + ext (f₂ ≫ g₂) ≫ Lpow.w l (-2) X := by
  simp only [symb, add_comp, comp_add, assoc, ext_add, ext_comp, w_comp_ext_assoc, w_comp_ext,
    Lpow.w_comp_w]
  rw [show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) + -1 = 0 by norm_num,
    show (-1 : ℤ) + 1 = 0 by norm_num, show (-1 : ℤ) + -1 = -2 by norm_num, Lpow.w_zero,
    comp_id, comp_id]
  abel

lemma symb_comp_ext (f₀ f₁ f₂ g : (Lpow l (Y.cz : AddCat)).Mor X X) :
    symb f₀ f₁ f₂ ≫ ext g = symb (f₀ ≫ g) (f₁ ≫ g) (f₂ ≫ g) := by
  simp only [symb, add_comp, assoc, ext_comp, w_comp_ext]

lemma ext_comp_symb (f₀ f₁ f₂ g : (Lpow l (Y.cz : AddCat)).Mor X X) :
    ext g ≫ symb f₀ f₁ f₂ = symb (g ≫ f₀) (g ≫ f₁) (g ≫ f₂) := by
  simp only [symb, comp_add, ext_comp, assoc]

end Symbol

def win (a : ℕ) (v : ℤ) : Prop := -(a : ℤ) ≤ v ∧ v ≤ a

instance (a : ℕ) : DecidablePred (win a) := fun v ↦
  inferInstanceAs (Decidable (-(a : ℤ) ≤ v ∧ v ≤ a))

abbrev winObj (X : Y.cz) (a : ℕ) : Y.czBdd :=
  ⟨(CZ.cut X (win a)).E, bdd_iff.2 ⟨-a, a, fun v hv ↦ isZero_cut_E X _ (by unfold win; omega)⟩⟩

section Window

variable {k : ℕ} {X : Lpow k (Y.cz : AddCat)} (a : ℕ)

abbrev winRes (s : (Lpow k (Y.cz : AddCat)).Mor X X) :
    (Lpow k (Y.cz : AddCat)).Mor (CZ.cut X (win a)).E (CZ.cut X (win a)).E :=
  (Lpow.incl (Y.cz : AddCat) k).map (CZ.cut X (win a)).ιE ≫ s ≫
    (Lpow.incl (Y.cz : AddCat) k).map (CZ.cut X (win a)).πE

variable (k) in

def bddFF : (Lpow.map k (bddIncl Y)).FullyFaithful :=
  Lpow.fullyFaithfulMap k (F := bddIncl Y) (ObjectProperty.fullyFaithfulι (CZ.bdd Y))

def bddRes (s : (Lpow k (Y.cz : AddCat)).Mor X X) :
    (Lpow k (Y.czBdd : AddCat)).Mor (winObj X a) (winObj X a) :=
  (bddFF (Y := Y) k).preimage (winRes a s)

lemma map_bddRes (s : (Lpow k (Y.cz : AddCat)).Mor X X) :
    (Lpow.map k (bddIncl Y)).map (bddRes a s) = winRes a s :=
  (bddFF k).map_preimage _

lemma bddRes_idem {s : (Lpow k (Y.cz : AddCat)).Mor X X}
    (hs : winRes a s ≫ winRes a s = winRes a s) : bddRes a s ≫ bddRes a s = bddRes a s :=
  (bddFF k).map_injective (by rw [Functor.map_comp, map_bddRes]; exact hs)

end Window

lemma coeff_bddRes_symb {X : Lpow l (Y.cz : AddCat)} (a : ℕ)
    (f₀ f₁ f₂ : (Lpow l (Y.cz : AddCat)).Mor X X) (n : ℤ) (α : Fin l → ℤ) :
    Lpow.coeff (Fin.cons n α : Fin (l + 1) → ℤ)
      ((Lpow.map (l + 1) (bddIncl Y)).map (bddRes a (symb f₀ f₁ f₂))) =
      Lpow.coeff α (winRes a (symbCoeff f₀ f₁ f₂ n)) := by
  rw [map_bddRes]
  change Lpow.coeff (l := l + 1) (D := (Y.cz : AddCat)) (X := (CZ.cut X (win a)).E)
    (Y := (CZ.cut X (win a)).E) _ (winRes a (symb f₀ f₁ f₂)) = _
  rw [Lpow.coeff_incl_comp, Lpow.coeff_comp_incl, coeff_symb, Lpow.coeff_incl_comp,
    Lpow.coeff_comp_incl]

end CZ.Corner

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.Induction
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive Idempotents ZeroObject

noncomputable section

universe v u

def VStab (D : AddCat.{v, u}) : Prop :=
  ∀ (M : D.carrier) (e : D.Mor M M), e ≫ e = e → ∃ F F' : D.carrier, LTheory.KarStablyFree e F F'

lemma vStab_iff (D : AddCat.{v, u}) : VStab D ↔ ∀ P : Karoubi D.carrier, StablyIso P 0 :=
  ⟨fun h P ↦ (stablyIso_zero_iff P).mpr (h P.X P.p P.idem),
    fun h M e he ↦ (stablyIso_zero_iff ⟨M, e, he⟩).mp (h _)⟩

def VInd (B : LTheory.InvCat) (m l : ℕ) : Prop :=
  VStab (Lpow l (B.czIter m : AddCat))

lemma vInd_iff (B : LTheory.InvCat) (m l : ℕ) :
    VInd B m l ↔ ∀ P : Karoubi (Lpow l (B.czIter m : AddCat)).carrier, StablyIso P 0 :=
  vStab_iff _

lemma negKHighStablyFree_iff_vInd (B : LTheory.InvCat) :
    LTheory.NegKHighStablyFree B ↔ ∀ k, 2 ≤ k → VInd B k 0 :=
  Iff.rfl

theorem vInd_succ (hB : TheoremBStatement) (B : LTheory.InvCat) (m l : ℕ) (h : VInd B m (l + 1)) :
    VInd B (m + 1) l :=
  (vInd_iff B (m + 1) l).mpr fun P ↦
    stablyIso_zero_of_theoremB hB (Y := B.czIter m) ((vInd_iff B m (l + 1)).mp h) P.p P.idem

lemma stablyIso_zero_periodize_incl {Y : LTheory.InvCat} {l : ℕ}
    (Q : Karoubi (Lpow l (LaurentPos (Y : AddCat))).carrier) :
    StablyIso ((karoubiMap (Lpow.map l (CZ.periodize Y))).obj
      ((karoubiMap (Lpow.map l (LaurentPos.incl (Y : AddCat)))).obj Q)) 0 :=
  CZ.Lpow.stablyIso_zero_periodize_pos Q.idem

section Base

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]

theorem vInd_one (hB : TheoremBStatement) (hR : RegKarStatement) (T : Set ℕ) (l : ℕ) :
    VInd (LTheory.finSuppFreeQG G T) 1 l := by
  refine (vInd_iff _ 1 l).mpr fun P ↦ ?_
  obtain ⟨E, hE⟩ := hB (LTheory.finSuppFreeQG G T) l P.X P.p P.idem
  obtain ⟨Q₀, Q₁, hQ⟩ := hR G T l E
  let F : (Lpow (l + 1) (LTheory.finSuppFreeQG G T : AddCat)).carrier ⥤ (Lpow l ((LTheory.finSuppFreeQG G T).cz : AddCat)).carrier :=
    Lpow.map l (CZ.periodize (LTheory.finSuppFreeQG G T))
  have : F.Additive := Lpow.instAdditiveMapSucc l (CZ.periodize (LTheory.finSuppFreeQG G T))
  let Per := karoubiMap F
  let ιp := karoubiMap (Lpow.map l (LaurentPos.incl (LTheory.finSuppFreeQG G T : AddCat)))
  have : Per.Additive := ⟨fun {_ _ f g} => by ext; exact F.map_add⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts Per
  have h₁ : StablyIso (Per.obj (E ⊞ ιp.obj Q₁)) (Per.obj (ιp.obj Q₀)) := hQ.map F
  have h₂ : StablyIso (Per.obj E) 0 :=
    (StablyIso.biprod_zero _).symm.trans <|
      (StablyIso.biprod_left _ (stablyIso_zero_periodize_incl Q₁).symm).trans <|
        (StablyIso.of_iso (Per.mapBiprod E (ιp.obj Q₁)).symm).trans <|
          h₁.trans (stablyIso_zero_periodize_incl Q₀)
  exact hE.trans h₂

theorem vInd_of_one_le (hB : TheoremBStatement) (hR : RegKarStatement) (T : Set ℕ) {m : ℕ}
    (hm : 1 ≤ m) (l : ℕ) : VInd (LTheory.finSuppFreeQG G T) m l := by
  induction m, hm using Nat.le_induction generalizing l with
  | base => exact vInd_one hB hR T l
  | succ m _ ih => exact vInd_succ hB _ m l (ih (l + 1))

theorem negKHighStablyFree_of (hB : TheoremBStatement) (hR : RegKarStatement) (T : Set ℕ) :
    LTheory.NegKHighStablyFree (LTheory.finSuppFreeQG G T) :=
  (negKHighStablyFree_iff_vInd _).mpr fun _ hk ↦ vInd_of_one_le hB hR T (by omega) 0

end Base

theorem negKHighAll_of (hB : TheoremBStatement) (hR : RegKarStatement) : LTheory.NegKHighAll :=
  negKHighAll_iff_stablyFree.mpr fun _ _ _ T ↦ negKHighStablyFree_of hB hR T

theorem negKAll_of (hB : TheoremBStatement) (hR : RegKarStatement) : LTheory.NegKAll :=
  negKAll_of_negKHighAll (negKHighAll_of hB hR)

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.High.BassSplitting
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive Idempotents

noncomputable section

namespace BassPZ

section Ring

variable {R : Type*} [Ring R] {p h : R} (hp : p * p = p) (hh : h * h = h)
include hp hh

lemma ring_KK : (p + (1 - p) * h * (1 - p)) * (p + (1 - p) * h * (1 - p)) +
    (1 - p) * h * p * (p * h * (1 - p)) = p + (1 - p) * h * (1 - p) := by
  have hp' : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hp]
  have hh' : ∀ x, h * (h * x) = h * x := fun x ↦ by rw [← mul_assoc, hh]
  noncomm_ring [hp, hp', hh, hh']

lemma ring_KPm : (p + (1 - p) * h * (1 - p)) * ((1 - p) * h * p) +
    (1 - p) * h * p * (p * h * p + (1 - p) * h * (1 - p)) = (1 - p) * h * p := by
  have hp' : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hp]
  have hh' : ∀ x, h * (h * x) = h * x := fun x ↦ by rw [← mul_assoc, hh]
  noncomm_ring [hp, hp', hh, hh']

lemma ring_P1K : p * h * (1 - p) * (p + (1 - p) * h * (1 - p)) +
    (p * h * p + (1 - p) * h * (1 - p)) * (p * h * (1 - p)) = p * h * (1 - p) := by
  have hp' : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hp]
  have hh' : ∀ x, h * (h * x) = h * x := fun x ↦ by rw [← mul_assoc, hh]
  noncomm_ring [hp, hp', hh, hh']

lemma ring_P0P0 : (p * h * p + (1 - p) * h * (1 - p)) * (p * h * p + (1 - p) * h * (1 - p)) +
    (1 - p) * h * p * (p * h * (1 - p)) + p * h * (1 - p) * ((1 - p) * h * p) =
      p * h * p + (1 - p) * h * (1 - p) := by
  have hp' : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hp]
  have hh' : ∀ x, h * (h * x) = h * x := fun x ↦ by rw [← mul_assoc, hh]
  noncomm_ring [hp, hp', hh, hh']

lemma ring_P0P1 : p * h * (1 - p) * (p * h * p + (1 - p) * h * (1 - p)) +
    (p * h * p + (1 - p) * h * (1 - p)) * (p * h * (1 - p)) = p * h * (1 - p) := by
  have hp' : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hp]
  have hh' : ∀ x, h * (h * x) = h * x := fun x ↦ by rw [← mul_assoc, hh]
  noncomm_ring [hp, hp', hh, hh']

lemma ring_P0Pm : (1 - p) * h * p * (p * h * p + (1 - p) * h * (1 - p)) +
    (p * h * p + (1 - p) * h * (1 - p)) * ((1 - p) * h * p) = (1 - p) * h * p := by
  have hp' : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hp]
  have hh' : ∀ x, h * (h * x) = h * x := fun x ↦ by rw [← mul_assoc, hh]
  noncomm_ring [hp, hp', hh, hh']

lemma ring_PmPm : (1 - p) * h * p * ((1 - p) * h * p) = 0 := by
  have hp' : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hp]
  have hh' : ∀ x, h * (h * x) = h * x := fun x ↦ by rw [← mul_assoc, hh]
  noncomm_ring [hp, hp', hh, hh']

lemma ring_P1P1 : p * h * (1 - p) * (p * h * (1 - p)) = 0 := by
  have hp' : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hp]
  have hh' : ∀ x, h * (h * x) = h * x := fun x ↦ by rw [← mul_assoc, hh]
  noncomm_ring [hp, hp', hh, hh']

omit hh in
lemma ring_Pm_eq : (1 - p) * h * p = (h * p - p * h) * p := by
  have hp' : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hp]
  noncomm_ring [hp, hp']

omit hh in
lemma ring_P1_eq : p * h * (1 - p) = -(p * (h * p - p * h)) := by
  have hp' : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hp]
  noncomm_ring [hp, hp']

omit hp hh in
lemma ring_P0_eq : p * h * p + (1 - p) * h * (1 - p) =
    h - p * h * (1 - p) - (1 - p) * h * p := by
  noncomm_ring

omit hh in

lemma ring_K_tail {t h' : R} (hh' : h + h' = 1) (h1 : h' * t = 0) (h2 : h' * (p * t) = 0) :
    (p + (1 - p) * h * (1 - p)) * t = t := by
  have hp' : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hp]
  have e : h = 1 - h' := eq_sub_of_add_eq hh'
  subst e
  have e2 : (p + (1 - p) * (1 - h') * (1 - p)) * t =
      t - (1 - p) * (h' * t) + (1 - p) * (h' * (p * t)) := by
    noncomm_ring [hp, hp']
  rw [e2, h1, h2, mul_zero, sub_zero, add_zero]

omit hh in

lemma ring_tail_K {t h' : R} (hh' : h + h' = 1) (h1 : t * h' = 0) (h2 : t * (p * h') = 0) :
    t * (p + (1 - p) * h * (1 - p)) = t := by
  have hp' : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hp]
  have e : h = 1 - h' := eq_sub_of_add_eq hh'
  subst e
  have e2 : t * (p + (1 - p) * (1 - h') * (1 - p)) =
      t - (t * h') * (1 - p) + (t * (p * h')) * (1 - p) := by
    noncomm_ring [hp, hp']
  rw [e2, h1, h2, zero_mul, sub_zero, add_zero]

end Ring

section Chi

variable {Y : LTheory.InvCat} {l : ℕ} (X : Lpow l (Y.cz : AddCat))

open CZ.Lpow

lemma chi_comp_chi (P P' : ℤ → Prop) [DecidablePred P] [DecidablePred P'] :
    chi X P ≫ chi X P' = chi X (fun v ↦ P v ∧ P' v) := by
  rw [chi, chi, chi, ← Functor.map_comp, CZ.cut_idem, CZ.cut_idem, CZ.cut_idem,
    CZ.diag_comp_diag]
  congr 1
  exact CZ.diag_ext fun v ↦ by by_cases h : P v <;> by_cases h' : P' v <;> simp [h, h']

lemma chi_comm (P P' : ℤ → Prop) [DecidablePred P] [DecidablePred P'] :
    chi X P ≫ chi X P' = chi X P' ≫ chi X P := by
  rw [chi_comp_chi, chi_comp_chi]
  congr 1
  funext v
  exact propext and_comm

lemma chi_comp_chi_eq_zero {P P' : ℤ → Prop} [DecidablePred P] [DecidablePred P']
    (h : ∀ v, P v → P' v → False) : chi X P ≫ chi X P' = 0 := by
  rw [chi, chi, ← Functor.map_comp, CZ.cut_idem, CZ.cut_idem, CZ.diag_comp_diag,
    ← Functor.map_zero (Lpow.incl (Y.cz : AddCat) l) X X]
  congr 1
  rw [← CZ.diag_zero]
  exact CZ.diag_ext fun v ↦ by
    by_cases hP : P v
    · by_cases hP' : P' v
      · exact absurd (h v hP hP') id
      · simp [hP, hP']
    · simp [hP]

lemma chi_add_chi {P P' : ℤ → Prop} [DecidablePred P] [DecidablePred P']
    (h : ∀ v, P' v ↔ ¬ P v) : chi X P + chi X P' = 𝟙 X := by
  rw [chi, chi, ← Functor.map_add, CZ.cut_idem, CZ.cut_idem, ← CZ.diag_add]
  refine Eq.trans (congrArg _ (CZ.diag_ext (d' := fun v ↦ 𝟙 _) fun v ↦ ?_))
    ((Lpow.incl (Y.cz : AddCat) l).map_id X)
  by_cases hP : P v <;> simp [hP, h v]

lemma suppIn_chi (P : ℤ → Prop) [DecidablePred P] : SuppIn P (chi X P) := by
  rw [SuppIn, chi_idem, chi_idem]

variable {X}

lemma suppIn_of_coeff {Z : Lpow l (Y.cz : AddCat)} {f : (Lpow l (Y.cz : AddCat)).Mor X Z}
    {P : ℤ → Prop} [DecidablePred P]
    (hf : ∀ γ w v, ¬(P w ∧ P v) → (Lpow.coeff γ f).1 w v = 0) : SuppIn P f :=
  Lpow.ext fun γ ↦ by
    rw [chi, chi, Lpow.coeff_incl_comp, Lpow.coeff_comp_incl]
    refine CZ.hom_ext fun w v ↦ ?_
    rw [CZ.cut_idem, CZ.cut_idem, CZ.diag_comp_apply, CZ.comp_diag_apply]
    by_cases hv : P v
    · by_cases hw : P w
      · rw [if_pos hv, if_pos hw, id_comp, comp_id]
      · rw [if_neg hw, comp_zero, comp_zero, hf γ w v (fun h ↦ hw h.1)]
    · rw [if_neg hv, zero_comp, hf γ w v (fun h ↦ hv h.2)]

lemma suppIn_comm {p : (Lpow l (Y.cz : AddCat)).Mor X X} {b : ℕ} (hb : PropLE' p b) :
    SuppIn (CZ.Corner.win b) (p ≫ chi X (0 ≤ ·) - chi X (0 ≤ ·) ≫ p) :=
  suppIn_of_coeff fun γ w v hwv ↦ by
    unfold CZ.Corner.win at hwv
    rw [Lpow.coeff_sub, CZ.sub_apply, chi, Lpow.coeff_comp_incl, Lpow.coeff_incl_comp,
      CZ.cut_idem, CZ.comp_diag_apply, CZ.diag_comp_apply]
    have hz : ((0 : ℤ) ≤ w ↔ (0 : ℤ) ≤ v) ∨ (Lpow.coeff γ p).1 w v = 0 := by
      by_cases hw : (0 : ℤ) ≤ w <;> by_cases hv : (0 : ℤ) ≤ v
      · exact Or.inl (iff_of_true hw hv)
      · exact Or.inr (hb γ w v (by rw [lt_abs]; omega))
      · exact Or.inr (hb γ w v (by rw [lt_abs]; omega))
      · exact Or.inl (iff_of_false hw hv)
    rcases hz with hz | hz
    · by_cases hw : (0 : ℤ) ≤ w
      · rw [if_pos hw, if_pos (hz.mp hw), comp_id, id_comp, sub_self]
      · rw [if_neg hw, if_neg (fun h ↦ hw (hz.mpr h)), comp_zero, zero_comp,
          sub_self]
    · rw [hz, zero_comp, comp_zero, sub_self]

end Chi

section Data

variable {Y : LTheory.InvCat} {l : ℕ} (X : Lpow l (Y.cz : AddCat))

open CZ.Lpow CZ.Corner CZ.Window

abbrev hE : End X := chi X (0 ≤ ·)

abbrev hE' : End X := chi X (· < 0)

abbrev tl (b : ℕ) : End X := chi X ((((2 * b : ℕ) : ℤ) + 1) ≤ ·)

abbrev hd (b : ℕ) : End X := chi X (· ≤ ((2 * b : ℕ) : ℤ))

abbrev χW (b : ℕ) : End X := chi X (win (2 * b))

abbrev ZW (b : ℕ) : Y.czBdd := winObj X (2 * b)

abbrev CC (b : ℕ) : Lpow l (Y.cz : AddCat) := CZ.periodObj Y (HSFormal.LTheory.CZ.Window.pt (ZW X b))

def uu (b : ℕ) (k : ℤ) : (Lpow l (Y.cz : AddCat)).Mor (CC X b) X :=
  (Lpow.incl (Y.cz : AddCat) l).map (U (ZW X b) k) ≫
    (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut X (win (2 * b))).ιE

def us (b : ℕ) (k : ℤ) : (Lpow l (Y.cz : AddCat)).Mor X (CC X b) :=
  (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut X (win (2 * b))).πE ≫
    (Lpow.incl (Y.cz : AddCat) l).map (Us (ZW X b) k)

abbrev zp (b : ℕ) : End (CC X b) := chi (CC X b) (1 ≤ ·)

abbrev zm (b : ℕ) : End (CC X b) := chi (CC X b) (· ≤ 0)

variable {X}

def P0 (p : End X) : End X := p * hE X * p + (1 - p) * hE X * (1 - p)

def P1 (p : End X) : End X := p * hE X * (1 - p)

def Pm (p : End X) : End X := (1 - p) * hE X * p

def KK (p : End X) : End X := p + (1 - p) * hE X * (1 - p)

def AA (p : End X) (b : ℕ) : End X := KK p - tl X b

def sy (p : End X) : (Lpow (l + 1) (Y.cz : AddCat)).Mor X X := symb (P0 p) (P1 p) (Pm p)

def Pt (p : End X) (b : ℕ) : (Lpow (l + 1) (Y.czBdd : AddCat)).Mor (ZW X b) (ZW X b) :=
  bddRes (2 * b) (sy p)

def Pi (p : End X) (b : ℕ) : End (CC X b) := perSum (Pt p b)

def SS (p : End X) (b : ℕ) : End (CC X b) := zp X b ≫ Pi p b ≫ zp X b

def BB (p : End X) (b : ℕ) : (Lpow l (Y.cz : AddCat)).Mor (CC X b) X := uu X b 1 ≫ Pm p

def GG (p : End X) (b : ℕ) : (Lpow l (Y.cz : AddCat)).Mor X (CC X b) := P1 p ≫ us X b 1

end Data

section FactsX

variable {Y : LTheory.InvCat} {l : ℕ} {X : Lpow l (Y.cz : AddCat)} {p : End X} {b : ℕ}

open CZ.Lpow CZ.Corner

lemma hE_idem : hE X * hE X = hE X := chi_idem _ X

lemma hE_add : hE X + hE' X = 1 := chi_add_chi X fun _ ↦ not_le.symm

lemma hd_add : hd X b + tl X b = 1 := chi_add_chi X fun v ↦ by
  constructor <;> intro h <;> omega

variable (hp : p ≫ p = p)
include hp

lemma P0_P0 : P0 p ≫ P0 p + P1 p ≫ Pm p + Pm p ≫ P1 p = P0 p := ring_P0P0 hp hE_idem
lemma P0_P1 : P0 p ≫ P1 p + P1 p ≫ P0 p = P1 p := ring_P0P1 hp hE_idem
lemma P0_Pm : P0 p ≫ Pm p + Pm p ≫ P0 p = Pm p := ring_P0Pm hp hE_idem

lemma P1_P1 : P1 p ≫ P1 p = 0 := ring_P1P1 hp hE_idem

omit hp in
lemma P1_P1_assoc : ∀ {Y : HSFormal.LTheory.InvCat} {l : ℕ} {X : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} {p : CategoryTheory.End X}, CategoryTheory.CategoryStruct.comp p p = p → ∀ {Z : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} (h : X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.P1 p) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.P1 p) h) = CategoryTheory.CategoryStruct.comp 0 h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BassPZ.P1_P1 _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma Pm_Pm : Pm p ≫ Pm p = 0 := ring_PmPm hp hE_idem

variable (hb : PropLE' p b)
include hb

lemma suppIn_Pm : SuppIn (win (2 * b)) (Pm p) := by
  have e : Pm p = p ≫ (p ≫ hE X - hE X ≫ p) := ring_Pm_eq (h := hE X) hp
  rw [e]
  exact (suppIn_comm hb).comp_left hb (fun v hv ↦ by unfold win at *; omega)
    (fun v w hv hw ↦ by unfold win at *; rw [abs_le] at hw; omega)

lemma suppIn_P1 : SuppIn (win (2 * b)) (P1 p) := by
  have e : P1 p = -((p ≫ hE X - hE X ≫ p) ≫ p) := ring_P1_eq (h := hE X) hp
  rw [e]
  exact ((suppIn_comm hb).comp_right hb (fun v hv ↦ by unfold win at *; omega)
    (fun v w hv hw ↦ by unfold win at *; rw [abs_le] at hw; omega)).neg

lemma Pm_χW : Pm p ≫ χW X b = Pm p := (suppIn_Pm hp hb).comp_chi

lemma χW_Pm : χW X b ≫ Pm p = Pm p := (suppIn_Pm hp hb).chi_comp

lemma P1_χW : P1 p ≫ χW X b = P1 p := (suppIn_P1 hp hb).comp_chi

omit hp hb in
lemma P1_χW_assoc : ∀ {Y : HSFormal.LTheory.InvCat} {l : ℕ} {X : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} {p : CategoryTheory.End X} {b : ℕ}, CategoryTheory.CategoryStruct.comp p p = p → HSFormal.LTheory.CZ.Lpow.PropLE' p b → ∀ {Z : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} (h : X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.P1 p) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.χW X b) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.P1 p) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BassPZ.P1_χW _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma χW_P1 : χW X b ≫ P1 p = P1 p := (suppIn_P1 hp hb).chi_comp

omit hp hb in
lemma χW_P1_assoc : ∀ {Y : HSFormal.LTheory.InvCat} {l : ℕ} {X : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} {p : CategoryTheory.End X} {b : ℕ}, CategoryTheory.CategoryStruct.comp p p = p → HSFormal.LTheory.CZ.Lpow.PropLE' p b → ∀ {Z : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} (h : X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.χW X b) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.P1 p) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.P1 p) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BassPZ.χW_P1 _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
omit hp hb in
lemma χW_tl : χW X b ≫ tl X b = 0 :=
  chi_comp_chi_eq_zero X fun v h1 h2 ↦ by unfold win at h1; omega

omit hp hb in
lemma tl_χW : tl X b ≫ χW X b = 0 :=
  chi_comp_chi_eq_zero X fun v h1 h2 ↦ by unfold win at h2; omega

lemma Pm_tl : Pm p ≫ tl X b = 0 := by
  rw [← Pm_χW hp hb, assoc, χW_tl, comp_zero]

lemma tl_P1 : tl X b ≫ P1 p = 0 := by
  rw [← χW_P1 hp hb, ← assoc, tl_χW, zero_comp]

omit hp in
lemma tl_p_hE' : tl X b ≫ p ≫ hE' X = 0 := by
  have h1 : tl X b ≫ p ≫ chi X ((b : ℤ) < ·) = tl X b ≫ p :=
    chi_comp_eq hb fun v w hv hw ↦ by rw [abs_le] at hw; omega
  calc tl X b ≫ p ≫ hE' X = (tl X b ≫ p ≫ chi X ((b : ℤ) < ·)) ≫ hE' X := by
        rw [h1, assoc]
    _ = tl X b ≫ p ≫ (chi X ((b : ℤ) < ·) ≫ hE' X) := by simp only [assoc]
    _ = 0 := by
        rw [chi_comp_chi_eq_zero X (P := ((b : ℤ) < ·)) (P' := (· < 0)) fun v h1 h2 ↦ by omega,
          comp_zero, comp_zero]

omit hp in
lemma hE'_p_tl : hE' X ≫ p ≫ tl X b = 0 := by
  have h1 : chi X ((b : ℤ) < ·) ≫ p ≫ tl X b = p ≫ tl X b :=
    comp_chi_eq hb fun v w hv hw ↦ by rw [abs_le] at hw; omega
  calc hE' X ≫ p ≫ tl X b = hE' X ≫ chi X ((b : ℤ) < ·) ≫ p ≫ tl X b := by rw [h1]
    _ = (hE' X ≫ chi X ((b : ℤ) < ·)) ≫ p ≫ tl X b := by rw [assoc]
    _ = 0 := by
        rw [chi_comp_chi_eq_zero X (P := (· < 0)) (P' := ((b : ℤ) < ·)) fun v h1 h2 ↦ by omega,
          zero_comp]

lemma tl_KK : tl X b ≫ KK p = tl X b :=
  ring_K_tail (h := hE X) hp hE_add
    (chi_comp_chi_eq_zero X fun v h1 h2 ↦ by omega)
    ((assoc (tl X b) p (hE' X)).trans (tl_p_hE' hb))

lemma KK_tl : KK p ≫ tl X b = tl X b :=
  ring_tail_K (h := hE X) hp hE_add
    (chi_comp_chi_eq_zero X fun v h1 h2 ↦ by omega)
    ((assoc (hE' X) p (tl X b)).trans (hE'_p_tl hb))

omit hp hb in
lemma tl_tl : tl X b ≫ tl X b = tl X b := chi_idem _ X

lemma AA_eq : AA p b = KK p ≫ hd X b := by
  have e : hd X b = 1 - tl X b := eq_sub_of_add_eq hd_add
  have htK : tl X b * KK p = tl X b := KK_tl hp hb
  change KK p - tl X b = hd X b * KK p
  rw [e, sub_mul, one_mul, htK]

lemma AA_AA : AA p b ≫ AA p b + P1 p ≫ Pm p = AA p b := by
  have hKK : KK p * KK p = KK p - Pm p * P1 p := eq_sub_of_add_eq (ring_KK hp hE_idem)
  have hKt : KK p * tl X b = tl X b := tl_KK hp hb
  have htK : tl X b * KK p = tl X b := KK_tl hp hb
  have htt : tl X b * tl X b = tl X b := tl_tl
  change AA p b * AA p b + Pm p * P1 p = AA p b
  rw [AA]
  noncomm_ring [hKK, hKt, htK, htt]

lemma Pm_AA : Pm p ≫ AA p b + P0 p ≫ Pm p = Pm p := by
  have hKPm : KK p * Pm p = Pm p - Pm p * P0 p := eq_sub_of_add_eq (ring_KPm hp hE_idem)
  have htPm : tl X b * Pm p = 0 := Pm_tl hp hb
  change AA p b * Pm p + Pm p * P0 p = Pm p
  rw [AA]
  noncomm_ring [hKPm, htPm]

lemma AA_P1 : AA p b ≫ P1 p + P1 p ≫ P0 p = P1 p := by
  have hP1K : P1 p * KK p = P1 p - P0 p * P1 p := eq_sub_of_add_eq (ring_P1K hp hE_idem)
  have hP1t : P1 p * tl X b = 0 := tl_P1 hp hb
  change P1 p * AA p b + P0 p * P1 p = P1 p
  rw [AA]
  noncomm_ring [hP1K, hP1t]

lemma P0_χW : P0 p ≫ χW X b = χW X b ≫ P0 p := by
  have e : P0 p = hE X - P1 p - Pm p := ring_P0_eq
  rw [e, sub_comp, sub_comp, comp_sub, comp_sub, P1_χW hp hb, Pm_χW hp hb, χW_P1 hp hb,
    χW_Pm hp hb, chi_comm]

end FactsX

section FactsC

variable {Y : LTheory.InvCat} {l : ℕ} {X : Lpow l (Y.cz : AddCat)} {p : End X} {b : ℕ}

open CZ.Lpow CZ.Corner CZ.Window

lemma πE_ιE : (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut X (win (2 * b))).πE ≫
    (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut X (win (2 * b))).ιE = χW X b := by
  rw [← Functor.map_comp]; rfl

lemma πE_ιE_assoc : ∀ {Y : HSFormal.LTheory.InvCat} {l : ℕ} {X : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} {b : ℕ} {Z : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} (h : (HSFormal.LTheory.Lpow.incl (↑Y.cz) l).obj X ⟶ Z), CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.Lpow.incl (↑Y.cz) l).map (HSFormal.LTheory.CZ.cut X (HSFormal.LTheory.CZ.Corner.win (2 * b))).πE) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.Lpow.incl (↑Y.cz) l).map (HSFormal.LTheory.CZ.cut X (HSFormal.LTheory.CZ.Corner.win (2 * b))).ιE) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.χW X b) h := by
  intro _p0 _p1 _p2 _p3 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BassPZ.πE_ιE _p0 _p1 _p2 _p3) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ιE_χW : (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut X (win (2 * b))).ιE ≫ χW X b =
    (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut X (win (2 * b))).ιE := by
  rw [χW, chi, ← Functor.map_comp, HSFormal.Splitting.idem, ← assoc, HSFormal.Splitting.ιE_πE, id_comp]

lemma χW_πE : χW X b ≫ (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut X (win (2 * b))).πE =
    (Lpow.incl (Y.cz : AddCat) l).map (CZ.cut X (win (2 * b))).πE := by
  rw [χW, chi, ← Functor.map_comp, HSFormal.Splitting.idem, assoc, HSFormal.Splitting.ιE_πE, comp_id]

lemma uu_χW (k : ℤ) : uu X b k ≫ χW X b = uu X b k := by
  rw [uu, assoc, ιE_χW]

lemma χW_us (k : ℤ) : χW X b ≫ us X b k = us X b k := by
  rw [us, ← assoc, χW_πE]

lemma us_uu_self (k : ℤ) : us X b k ≫ uu X b k = χW X b := by
  have e : (Lpow.incl (Y.cz : AddCat) l).map (Us (ZW X b) k) ≫
      (Lpow.incl (Y.cz : AddCat) l).map (U (ZW X b) k) = 𝟙 _ := by
    rw [← Functor.map_comp, Us_comp_U_self, CategoryTheory.Functor.map_id]
  rw [us, uu, assoc, reassoc_of% e, πE_ιE]

lemma us_uu_self_assoc : ∀ {Y : HSFormal.LTheory.InvCat} {l : ℕ} {X : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} {b : ℕ} (k : ℤ) {Z : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} (h : X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.us X b k) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.uu X b k) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.χW X b) h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BassPZ.us_uu_self _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma us_uu_ne {j k : ℤ} (h : j ≠ k) : us X b j ≫ uu X b k = 0 := by
  have e : (Lpow.incl (Y.cz : AddCat) l).map (Us (ZW X b) j) ≫
      (Lpow.incl (Y.cz : AddCat) l).map (U (ZW X b) k) = 0 := by
    rw [← Functor.map_comp, Us_comp_U, if_neg h, Functor.map_zero]
  rw [us, uu, assoc, reassoc_of% e, zero_comp, comp_zero]

lemma chi_uu {P : ℤ → Prop} [DecidablePred P] {k : ℤ} (h : P k) :
    chi (CC X b) P ≫ uu X b k = uu X b k := by
  have e : chi (CC X b) P ≫ (Lpow.incl (Y.cz : AddCat) l).map (U (ZW X b) k) =
      (Lpow.incl (Y.cz : AddCat) l).map (U (ZW X b) k) := by
    rw [chi, ← Functor.map_comp, cut_comp_U, if_pos h]
  rw [uu, reassoc_of% e]

lemma chi_uu_assoc : ∀ {Y : HSFormal.LTheory.InvCat} {l : ℕ} {X : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} {b : ℕ} {P : ℤ → Prop} [DecidablePred P] {k : ℤ}, P k → ∀ {Z : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} (h : X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Lpow.chi (HSFormal.LTheory.BassPZ.CC X b) P) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.uu X b k) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.uu X b k) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BassPZ.chi_uu _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma chi_uu_zero {P : ℤ → Prop} [DecidablePred P] {k : ℤ} (h : ¬P k) :
    chi (CC X b) P ≫ uu X b k = 0 := by
  have e : chi (CC X b) P ≫ (Lpow.incl (Y.cz : AddCat) l).map (U (ZW X b) k) = 0 := by
    rw [chi, ← Functor.map_comp, cut_comp_U, if_neg h, Functor.map_zero]
  rw [uu, reassoc_of% e, zero_comp]

lemma chi_uu_zero_assoc : ∀ {Y : HSFormal.LTheory.InvCat} {l : ℕ} {X : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} {b : ℕ} {P : ℤ → Prop} [DecidablePred P] {k : ℤ}, ¬P k → ∀ {Z : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} (h : X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Lpow.chi (HSFormal.LTheory.BassPZ.CC X b) P) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.uu X b k) h) = CategoryTheory.CategoryStruct.comp 0 h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BassPZ.chi_uu_zero _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma us_chi {P : ℤ → Prop} [DecidablePred P] {k : ℤ} (h : P k) :
    us X b k ≫ chi (CC X b) P = us X b k := by
  have e : (Lpow.incl (Y.cz : AddCat) l).map (Us (ZW X b) k) ≫ chi (CC X b) P =
      (Lpow.incl (Y.cz : AddCat) l).map (Us (ZW X b) k) := by
    rw [chi, ← Functor.map_comp, Us_comp_cut, if_pos h]
  rw [us, assoc, e]

lemma us_chi_assoc : ∀ {Y : HSFormal.LTheory.InvCat} {l : ℕ} {X : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} {b : ℕ} {P : ℤ → Prop} [DecidablePred P] {k : ℤ}, P k → ∀ {Z : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} (h : HSFormal.LTheory.BassPZ.CC X b ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.us X b k) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Lpow.chi (HSFormal.LTheory.BassPZ.CC X b) P) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.us X b k) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BassPZ.us_chi _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma us_chi_zero {P : ℤ → Prop} [DecidablePred P] {k : ℤ} (h : ¬P k) :
    us X b k ≫ chi (CC X b) P = 0 := by
  have e : (Lpow.incl (Y.cz : AddCat) l).map (Us (ZW X b) k) ≫ chi (CC X b) P = 0 := by
    rw [chi, ← Functor.map_comp, Us_comp_cut, if_neg h, Functor.map_zero]
  rw [us, assoc, e, comp_zero]

abbrev FF (p : End X) (b : ℕ) (n : ℤ) :
    (Lpow l (Y.cz : AddCat)).Mor (ZW X b).obj (ZW X b).obj :=
  winRes (2 * b) (symbCoeff (P0 p) (P1 p) (Pm p) n)

lemma FF_eq_zero {n : ℤ} (hn : n < -1 ∨ 1 < n) : FF p b n = 0 := by
  simp only [FF, winRes, symbCoeff_eq_zero _ _ _ hn, zero_comp, comp_zero]

lemma FF_eq_zero' (n : ℤ) (hn : n ∉ ({-1, 0, 1} : Finset ℤ)) : FF p b n = 0 :=
  FF_eq_zero (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; omega)

lemma coeff_Pt (n : ℤ) (α : Fin l → ℤ) :
    Lpow.coeff (Fin.cons n α : Fin (l + 1) → ℤ) ((Lpow.map (l + 1) (bddIncl Y)).map (Pt p b)) =
      Lpow.coeff α (FF p b n) :=
  coeff_bddRes_symb (2 * b) (P0 p) (P1 p) (Pm p) n α

lemma Pi_uu1 : Pi p b ≫ uu X b 1 =
    uu X b 2 ≫ Pm p ≫ χW X b + uu X b 1 ≫ P0 p ≫ χW X b + uu X b 0 ≫ P1 p ≫ χW X b := by
  have h := perSum_comp_U_assoc (P := Pt p b) (F := FF p b) coeff_Pt {-1, 0, 1} FF_eq_zero' 1
    ((Lpow.incl (Y.cz : AddCat) l).map (CZ.cut X (win (2 * b))).ιE)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show (1 : ℤ) - -1 = 2 by norm_num, sub_zero, sub_self] at h
  simp only [FF, symbCoeff_neg_one, symbCoeff_zero, symbCoeff_one, add_comp, assoc,
    πE_ιE] at h
  rw [Pi, uu, h]
  simp only [uu, assoc]
  erw [πE_ιE]
  abel

lemma Pi_uu1_assoc : ∀ {Y : HSFormal.LTheory.InvCat} {l : ℕ} {X : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} {p : CategoryTheory.End X} {b : ℕ} {Z : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} (h : X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.Pi p b) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.uu X b 1) h) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.uu X b 2) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.Pm p) (HSFormal.LTheory.BassPZ.χW X b)) + CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.uu X b 1) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.P0 p) (HSFormal.LTheory.BassPZ.χW X b)) + CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.uu X b 0) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.P1 p) (HSFormal.LTheory.BassPZ.χW X b))) h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BassPZ.Pi_uu1 _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma us1_Pi : us X b 1 ≫ Pi p b =
    χW X b ≫ Pm p ≫ us X b 0 + χW X b ≫ P0 p ≫ us X b 1 + χW X b ≫ P1 p ≫ us X b 2 := by
  have h := Us_comp_perSum (P := Pt p b) (F := FF p b) coeff_Pt {-1, 0, 1} FF_eq_zero' 1
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show (1 : ℤ) + -1 = 0 by norm_num, add_zero, show (1 : ℤ) + 1 = 2 by norm_num] at h
  simp only [FF, symbCoeff_neg_one, symbCoeff_zero, symbCoeff_one, assoc] at h
  rw [Pi, us, assoc, h]
  simp only [us, comp_add]
  erw [πE_ιE_assoc, πE_ιE_assoc, πE_ιE_assoc]
  abel

lemma us1_Pi_assoc : ∀ {Y : HSFormal.LTheory.InvCat} {l : ℕ} {X : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} {p : CategoryTheory.End X} {b : ℕ} {Z : (HSFormal.LTheory.Lpow l ↑Y.cz).carrier} (h : HSFormal.LTheory.BassPZ.CC X b ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.us X b 1) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.Pi p b) h) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.χW X b) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.Pm p) (HSFormal.LTheory.BassPZ.us X b 0)) + CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.χW X b) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.P0 p) (HSFormal.LTheory.BassPZ.us X b 1)) + CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.χW X b) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.BassPZ.P1 p) (HSFormal.LTheory.BassPZ.us X b 2))) h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BassPZ.us1_Pi _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma zp_Pi_zm : zp X b ≫ Pi p b ≫ zm X b = uu X b 1 ≫ Pm p ≫ us X b 0 := by
  have h := chi_comp_perSum_comp_chi_pos_neg (P := Pt p b) (F := FF p b) coeff_Pt
    fun n hn ↦ FF_eq_zero hn
  simp only [FF, symbCoeff_neg_one, assoc] at h
  rw [Pi, h]
  simp only [uu, us, assoc]

lemma zm_Pi_zp : zm X b ≫ Pi p b ≫ zp X b = uu X b 0 ≫ P1 p ≫ us X b 1 := by
  have h := chi_comp_perSum_comp_chi_neg_pos (P := Pt p b) (F := FF p b) coeff_Pt
    fun n hn ↦ FF_eq_zero hn
  simp only [FF, symbCoeff_one, assoc] at h
  rw [Pi, h]
  simp only [uu, us, assoc]

end FactsC

section Idem

variable {Y : LTheory.InvCat} {l : ℕ} {X : Lpow l (Y.cz : AddCat)} {p : End X} {b : ℕ}
  (hp : p ≫ p = p)
include hp

open CZ.Lpow CZ.Corner

lemma sy_idem : sy p ≫ sy p = sy p := by
  rw [sy, symb_comp_symb, P0_P0 hp, P0_P1 hp, P0_Pm hp, P1_P1 hp, Pm_Pm hp, ext_zero, zero_comp,
    zero_comp, add_zero, add_zero]

variable (hb : PropLE' p b)
include hb

lemma sy_χW : sy p ≫ ext (χW X b) = ext (χW X b) ≫ sy p := by
  rw [sy, symb_comp_ext, ext_comp_symb, P0_χW hp hb, P1_χW hp hb, χW_P1 hp hb, Pm_χW hp hb,
    χW_Pm hp hb]

lemma winRes_sy_idem :
    winRes (2 * b) (sy p) ≫ winRes (2 * b) (sy p) = winRes (2 * b) (sy p) := by
  have e : (Lpow.incl (Y.cz : AddCat) (l + 1)).map (CZ.cut X (win (2 * b))).πE ≫
      (Lpow.incl (Y.cz : AddCat) (l + 1)).map (CZ.cut X (win (2 * b))).ιE = ext (χW X b) := by
    rw [← Functor.map_comp, ext_chi]; rfl
  have e2 : (Lpow.incl (Y.cz : AddCat) (l + 1)).map (CZ.cut X (win (2 * b))).ιE ≫
      ext (χW X b) = (Lpow.incl (Y.cz : AddCat) (l + 1)).map (CZ.cut X (win (2 * b))).ιE := by
    rw [← e, ← assoc, ← Functor.map_comp, HSFormal.Splitting.ιE_πE, CategoryTheory.Functor.map_id,
      id_comp]
  simp only [winRes, assoc]
  rw [reassoc_of% e, reassoc_of% (sy_χW hp hb), reassoc_of% e2, reassoc_of% (sy_idem hp)]

lemma Pt_idem : Pt p b ≫ Pt p b = Pt p b := bddRes_idem (2 * b) (winRes_sy_idem hp hb)

lemma Pi_idem : Pi p b ≫ Pi p b = Pi p b := by
  simp only [Pi, perSum]; rw [← Lpow.mapHom_comp, ← Lpow.mapHom_comp, Pt_idem hp hb]

end Idem

section Blocks

variable {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V] {X C : V}

lemma blocks_comp (A A' : X ⟶ X) (B B' : C ⟶ X) (G G' : X ⟶ C) (S S' : C ⟶ C) :
    (biprod.fst ≫ A ≫ biprod.inl + biprod.snd ≫ B ≫ biprod.inl + biprod.fst ≫ G ≫ biprod.inr +
      biprod.snd ≫ S ≫ biprod.inr) ≫
    (biprod.fst ≫ A' ≫ biprod.inl + biprod.snd ≫ B' ≫ biprod.inl + biprod.fst ≫ G' ≫ biprod.inr +
      biprod.snd ≫ S' ≫ biprod.inr) =
    biprod.fst ≫ (A ≫ A' + G ≫ B') ≫ biprod.inl + biprod.snd ≫ (B ≫ A' + S ≫ B') ≫ biprod.inl +
      biprod.fst ≫ (A ≫ G' + G ≫ S') ≫ biprod.inr +
      biprod.snd ≫ (B ≫ G' + S ≫ S') ≫ biprod.inr := by
  simp only [add_comp, comp_add, assoc, biprod.inl_fst_assoc, biprod.inl_snd_assoc,
    biprod.inr_fst_assoc, biprod.inr_snd_assoc, zero_comp, comp_zero, add_zero, zero_add]
  abel

end Blocks

section Q

variable {Y : LTheory.InvCat} {l : ℕ} {X : Lpow l (Y.cz : AddCat)} {p : End X} {b : ℕ}

open CZ.Lpow CZ.Corner

variable (p b) in

def QQ : End (X ⊞ CC X b) :=
  biprod.fst ≫ AA p b ≫ biprod.inl + biprod.snd ≫ BB p b ≫ biprod.inl +
    biprod.fst ≫ GG p b ≫ biprod.inr + biprod.snd ≫ SS p b ≫ biprod.inr

variable (hp : p ≫ p = p) (hb : PropLE' p b)
include hp hb

lemma block1 : AA p b ≫ AA p b + GG p b ≫ BB p b = AA p b := by
  rw [GG, BB, assoc, us_uu_self_assoc, χW_Pm hp hb, AA_AA hp hb]

lemma block2 : BB p b ≫ AA p b + SS p b ≫ BB p b = BB p b := by
  have e : SS p b ≫ BB p b = uu X b 1 ≫ P0 p ≫ Pm p := by
    rw [SS, BB, assoc, assoc, chi_uu_assoc (P := ((1 : ℤ) ≤ ·)) (k := 1) le_rfl, Pi_uu1_assoc]
    simp only [add_comp, comp_add, assoc,
      chi_uu_assoc (P := ((1 : ℤ) ≤ ·)) (k := 1) le_rfl,
      chi_uu_zero_assoc (P := ((1 : ℤ) ≤ ·)) (k := 0) (by norm_num), χW_Pm hp hb,
      Pm_Pm hp, comp_zero, zero_comp, zero_add, add_zero]
  rw [e, BB, assoc, ← comp_add, Pm_AA hp hb]

lemma block3 : AA p b ≫ GG p b + GG p b ≫ SS p b = GG p b := by
  have e : GG p b ≫ SS p b = P1 p ≫ P0 p ≫ us X b 1 := by
    rw [GG, SS, assoc, us_chi_assoc (P := ((1 : ℤ) ≤ ·)) (k := 1) le_rfl, us1_Pi_assoc]
    simp only [add_comp, comp_add, assoc,
      us_chi (P := ((1 : ℤ) ≤ ·)) (k := 2) (by norm_num),
      us_chi (P := ((1 : ℤ) ≤ ·)) (k := 1) le_rfl,
      us_chi_zero (P := ((1 : ℤ) ≤ ·)) (k := 0) (by norm_num), P1_χW_assoc hp hb,
      P1_P1_assoc hp, comp_zero, zero_comp, add_zero, zero_add]
  rw [e, GG, ← assoc, ← assoc, ← add_comp, AA_P1 hp hb]

lemma block4 : BB p b ≫ GG p b + SS p b ≫ SS p b = SS p b := by
  have hzz : zp X b ≫ zp X b = zp X b := chi_idem _ _
  have hmm : zm X b ≫ zm X b = zm X b := chi_idem _ _
  have hsum : chi (CC X b) ((1 : ℤ) ≤ ·) + chi (CC X b) (· ≤ (0 : ℤ)) = 𝟙 _ :=
    chi_add_chi (CC X b) fun v ↦ by constructor <;> intro h <;> omega
  have hBG : BB p b ≫ GG p b = (zp X b ≫ Pi p b ≫ zm X b) ≫ (zm X b ≫ Pi p b ≫ zp X b) := by
    rw [zp_Pi_zm, zm_Pi_zp, BB, GG]
    simp only [assoc, us_uu_self_assoc, χW_P1_assoc hp hb]
  have key : SS p b ≫ SS p b + (zp X b ≫ Pi p b ≫ zm X b) ≫ (zm X b ≫ Pi p b ≫ zp X b) =
      zp X b ≫ Pi p b ≫ zp X b := by
    calc SS p b ≫ SS p b + (zp X b ≫ Pi p b ≫ zm X b) ≫ (zm X b ≫ Pi p b ≫ zp X b)
        = zp X b ≫ Pi p b ≫ zp X b ≫ Pi p b ≫ zp X b +
            zp X b ≫ Pi p b ≫ zm X b ≫ Pi p b ≫ zp X b := by
          simp only [SS, assoc, reassoc_of% hzz, reassoc_of% hmm]
      _ = zp X b ≫ Pi p b ≫ (chi (CC X b) ((1 : ℤ) ≤ ·) + chi (CC X b) (· ≤ (0 : ℤ))) ≫
            Pi p b ≫ zp X b := by
          simp only [add_comp, comp_add]
      _ = zp X b ≫ Pi p b ≫ zp X b := by
          rw [hsum, id_comp, reassoc_of% (Pi_idem hp hb)]
  rw [hBG, add_comm, key]
  rfl

lemma QQ_idem : QQ p b ≫ QQ p b = QQ p b := by
  rw [QQ, blocks_comp, block1 hp hb, block2 hp hb, block3 hp hb, block4 hp hb]

end Q

section Supports

variable {Y : LTheory.InvCat} {l : ℕ} {X : Lpow l (Y.cz : AddCat)} {p : End X} {b : ℕ}

open CZ.Lpow CZ.Corner

lemma rightSupp_hE : RightSupp (hE X) := ⟨0, suppIn_chi X _⟩

lemma rightSupp_tl : RightSupp (tl X b) := ⟨_, suppIn_chi X _⟩

lemma leftSupp_hd : LeftSupp (hd X b) := ⟨_, suppIn_chi X _⟩

lemma rightSupp_zp : RightSupp (zp X b) := ⟨1, suppIn_chi _ _⟩

lemma leftSupp_zm : LeftSupp (zm X b) := ⟨0, suppIn_chi _ _⟩

lemma rightSupp_Pm : RightSupp (Pm p) := by
  change RightSupp (p ≫ hE X ≫ (1 - p))
  exact (rightSupp_hE.comp_right _).comp_left _

lemma rightSupp_P1 : RightSupp (P1 p) := by
  change RightSupp ((1 - p) ≫ hE X ≫ p)
  exact (rightSupp_hE.comp_right _).comp_left _

variable (hp : p ≫ p = p) (hb : PropLE' p b)
include hp hb

lemma leftSupp_Pm : LeftSupp (Pm p) :=
  ⟨_, (suppIn_Pm hp hb).mono fun _ hv ↦ hv.2⟩

lemma leftSupp_P1 : LeftSupp (P1 p) :=
  ⟨_, (suppIn_P1 hp hb).mono fun _ hv ↦ hv.2⟩

lemma leftSupp_AA : LeftSupp (AA p b) := by
  rw [AA_eq hp hb]
  exact leftSupp_hd.comp_left _

omit hp hb in
lemma rightSupp_p_sub_AA : RightSupp (p - AA p b) := by
  have e : p - AA p b = tl X b - (1 - p) * hE X * (1 - p) := by
    rw [AA, KK]; abel
  rw [e]
  exact rightSupp_tl.sub ((rightSupp_hE.comp_right _).comp_left _)

omit hp hb in
lemma rightSupp_BB : RightSupp (BB p b) := by
  rw [BB]; exact rightSupp_Pm.comp_left _

omit hp hb in
lemma rightSupp_GG : RightSupp (GG p b) := by
  rw [GG]; exact rightSupp_P1.comp_right _

omit hp hb in
lemma rightSupp_SS : RightSupp (SS p b) := by
  change RightSupp (zp X b ≫ Pi p b ≫ zp X b)
  exact (rightSupp_zp.comp_left _).comp_left _

lemma leftSupp_BB : LeftSupp (BB p b) := by
  rw [BB]; exact (leftSupp_Pm hp hb).comp_left _

lemma leftSupp_GG : LeftSupp (GG p b) := by
  rw [GG]; exact (leftSupp_P1 hp hb).comp_right _

omit hp hb in

lemma rightSupp_diff₁ :
    RightSupp (biprod.fst ≫ p ≫ biprod.inl - 𝟙 _ ≫ QQ p b ≫ 𝟙 (X ⊞ CC X b)) := by
  rw [id_comp, comp_id, QQ]
  have h1 : RightSupp (biprod.fst (X := X) (Y := CC X b) ≫ p ≫ biprod.inl (X := X) (Y := CC X b) -
      biprod.fst ≫ AA p b ≫ biprod.inl) := by
    rw [← comp_sub, ← sub_comp]
    exact ((rightSupp_p_sub_AA (p := p) (b := b)).comp_right _).comp_left _
  have e : biprod.fst ≫ p ≫ biprod.inl - (biprod.fst ≫ AA p b ≫ biprod.inl +
      biprod.snd ≫ BB p b ≫ biprod.inl + biprod.fst ≫ GG p b ≫ biprod.inr +
      biprod.snd ≫ SS p b ≫ biprod.inr) =
      (biprod.fst ≫ p ≫ biprod.inl - biprod.fst ≫ AA p b ≫ biprod.inl) -
        biprod.snd ≫ BB p b ≫ biprod.inl - biprod.fst ≫ GG p b ≫ biprod.inr -
        biprod.snd ≫ SS p b ≫ biprod.inr := by abel
  rw [e]
  exact ((h1.sub (((rightSupp_BB (p := p) (b := b)).comp_right _).comp_left _)).sub
    (((rightSupp_GG (p := p) (b := b)).comp_right _).comp_left _)).sub
    ((rightSupp_SS.comp_right _).comp_left _)

lemma leftSupp_diff₂ :
    LeftSupp (𝟙 (X ⊞ CC X b) ≫ QQ p b ≫ 𝟙 _ - biprod.snd ≫ Pi p b ≫ biprod.inr) := by
  rw [id_comp, comp_id, QQ]
  have hsum : chi (CC X b) ((1 : ℤ) ≤ ·) + chi (CC X b) (· ≤ (0 : ℤ)) = 𝟙 _ :=
    chi_add_chi (CC X b) fun v ↦ by constructor <;> intro h <;> omega
  have e1 : Pi p b = (chi (CC X b) ((1 : ℤ) ≤ ·) + chi (CC X b) (· ≤ (0 : ℤ))) ≫ Pi p b ≫
      (chi (CC X b) ((1 : ℤ) ≤ ·) + chi (CC X b) (· ≤ (0 : ℤ))) := by
    rw [hsum, id_comp, comp_id]
  have h4 : LeftSupp (biprod.snd (X := X) (Y := CC X b) ≫ SS p b ≫ biprod.inr -
      biprod.snd ≫ Pi p b ≫ biprod.inr (X := X) (Y := CC X b)) := by
    have e : biprod.snd (X := X) (Y := CC X b) ≫ SS p b ≫ biprod.inr -
        biprod.snd ≫ Pi p b ≫ biprod.inr (X := X) (Y := CC X b) =
        -(biprod.snd ≫ chi (CC X b) ((1 : ℤ) ≤ ·) ≫ Pi p b ≫ chi (CC X b) (· ≤ (0 : ℤ)) ≫
          biprod.inr) -
        (biprod.snd ≫ chi (CC X b) (· ≤ (0 : ℤ)) ≫ Pi p b ≫ chi (CC X b) ((1 : ℤ) ≤ ·) ≫
          biprod.inr +
         biprod.snd ≫ chi (CC X b) (· ≤ (0 : ℤ)) ≫ Pi p b ≫ chi (CC X b) (· ≤ (0 : ℤ)) ≫
          biprod.inr) := by
      conv_lhs => rw [e1]
      simp only [SS, zp, add_comp, comp_add, assoc]
      abel
    rw [e]
    exact ((((leftSupp_zm.comp_right _).comp_left _).comp_left _).comp_left _).neg.sub
      (((leftSupp_zm.comp_right _).comp_left _).add ((leftSupp_zm.comp_right _).comp_left _))
  have e : biprod.fst ≫ AA p b ≫ biprod.inl + biprod.snd ≫ BB p b ≫ biprod.inl +
      biprod.fst ≫ GG p b ≫ biprod.inr + biprod.snd ≫ SS p b ≫ biprod.inr -
      biprod.snd ≫ Pi p b ≫ biprod.inr =
      biprod.fst ≫ AA p b ≫ biprod.inl + biprod.snd ≫ BB p b ≫ biprod.inl +
        biprod.fst ≫ GG p b ≫ biprod.inr +
        (biprod.snd ≫ SS p b ≫ biprod.inr - biprod.snd ≫ Pi p b ≫ biprod.inr) := by abel
  rw [e]
  exact (((((leftSupp_AA hp hb).comp_right _).comp_left _).add
    (((leftSupp_BB hp hb).comp_right _).comp_left _)).add
    (((leftSupp_GG hp hb).comp_right _).comp_left _)).add h4

theorem stablyIso_Pi :
    StablyIso (⟨X, p, hp⟩ : Karoubi (Lpow l (Y.cz : AddCat)).carrier)
      ⟨CC X b, Pi p b, Pi_idem hp hb⟩ :=
  (germ_right' (Z := X) (Z' := X ⊞ CC X b) (T := X ⊞ CC X b) biprod.inl biprod.fst
    biprod.inl_fst (𝟙 _) (𝟙 _) (id_comp _) hp (QQ_idem hp hb) rightSupp_diff₁).trans
  (germ_left' (Z := X ⊞ CC X b) (Z' := CC X b) (T := X ⊞ CC X b) (𝟙 _) (𝟙 _) (id_comp _)
    biprod.inr biprod.snd biprod.inr_snd (QQ_idem hp hb) (Pi_idem hp hb) (leftSupp_diff₂ hp hb))

end Supports

end BassPZ

open BassPZ CZ.Corner in

theorem theoremB : TheoremBStatement := by
  intro Y l X p hp
  obtain ⟨b, hb⟩ := CZ.Lpow.exists_propLE' p
  refine ⟨⟨CZ.Window.pt (ZW X b), (Lpow.map (l + 1) (sumFun Y)).map (Pt p b), ?_⟩, ?_⟩
  · rw [← Functor.map_comp, Pt_idem hp hb]
  · exact stablyIso_Pi hp hb

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1.H1 := OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.negKAll_of OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.theoremB OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.Reg.regKarStatement
