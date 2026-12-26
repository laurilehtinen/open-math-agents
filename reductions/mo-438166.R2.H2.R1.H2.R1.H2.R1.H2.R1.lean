import OMAReductions.R_mo_438166_R2_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/Algebra/Finitistic, license Apache-2.0).
This closed atomic reduction tree partitions the 546-module (~2.08 MB cleaned)
proof of `OAI.LittleFinitistic.Main.exists_counterexample` into 9 reductions
and 10 leaf proofs (0 open siblings), each <= 400 KB and <= 250 local
definitions per reduction, bridging `K = ℂ` to `OMA.S_mo_438166.main`.
Modifications: Lean 4.33.1 compatibility adjustments (including
`_oai_tp_inductionOn`, `dif_pos`/`dif_neg`, `abbrev` for reducible/instance-
reducible defs, explicit `*_assoc` lemmas, and `erw`/`eqToHom` proofs), and
replacement of all `set_option`, `attribute`, `notation`, and disallowed
`@[...]` directives with plain Lean 4.33.1 declarations.
-/

-- === MOD: OAI.Algebra.Finitistic.Encoding.AuxiliaryQuadraticPresentation ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.QuadraticPresentation

open GroupAlgebraPresentation in
/-- The Section 3 conversion applied to the exact Section 2 complex group algebra. -/
theorem auxiliaryGroupAlgebra_hasFiniteQuadraticPresentation :
    HasFiniteQuadraticPresentation ℂ (MonoidAlgebra ℂ Presentation.AuxiliaryGroup) :=
  finite_presentation_to_quadratic ℂ auxiliaryGroupAlgebra_hasFinitePresentation

public abbrev AuxiliaryOldLetter := GroupAlgebraPresentation.Letter FinitePresentation.SeedGenerator
public abbrev AuxiliaryOldEquation := GroupAlgebraPresentation.EquationIndex
  FinitePresentation.SeedGenerator FinitePresentation.finiteRelators

public def auxiliaryOriginalRelation (i : AuxiliaryOldEquation) : FreeAlgebra ℂ AuxiliaryOldLetter :=
  GroupAlgebraPresentation.equation ℂ FinitePresentation.SeedGenerator
    FinitePresentation.finiteRelators i - 1

public def auxiliaryWordBound : ℕ :=
  Classical.choose (exists_word_bound ℂ AuxiliaryOldLetter auxiliaryOriginalRelation)

theorem auxiliaryWordBound_spec (i : AuxiliaryOldEquation) (w : FreeMonoid AuxiliaryOldLetter)
    (hw : w ∈ (coefficients ℂ AuxiliaryOldLetter (auxiliaryOriginalRelation i)).support) :
    w.toList.length ≤ auxiliaryWordBound :=
  Classical.choose_spec (exists_word_bound ℂ AuxiliaryOldLetter auxiliaryOriginalRelation) i w hw

public abbrev AuxiliaryLetter := Letter AuxiliaryOldLetter auxiliaryWordBound
public abbrev AuxiliaryEquation := EquationIndex AuxiliaryOldLetter auxiliaryWordBound (κ := AuxiliaryOldEquation)

public def auxiliaryRelation : AuxiliaryEquation → FreeAlgebra ℂ AuxiliaryLetter :=
  relation ℂ AuxiliaryOldLetter auxiliaryOriginalRelation auxiliaryWordBound

public instance : Finite AuxiliaryLetter := inferInstanceAs (Finite (Letter AuxiliaryOldLetter auxiliaryWordBound))
public instance : Finite AuxiliaryEquation := inferInstanceAs
  (Finite (EquationIndex AuxiliaryOldLetter auxiliaryWordBound (κ := AuxiliaryOldEquation)))

theorem auxiliaryRelation_degree (i : AuxiliaryEquation) :
    auxiliaryRelation i ∈ degreeLE ℂ AuxiliaryLetter 2 :=
  relation_degree ℂ AuxiliaryOldLetter auxiliaryOriginalRelation auxiliaryWordBound i

/-- Concrete quadratic quotient and actual algebra equivalence, retaining the
proved stable group's generators and relators and eliminating its word auxiliaries. -/
public def auxiliaryQuadraticEquiv : Original ℂ AuxiliaryLetter auxiliaryRelation ≃ₐ[ℂ]
    MonoidAlgebra ℂ Presentation.AuxiliaryGroup :=
  (quadraticEquiv ℂ AuxiliaryOldLetter auxiliaryOriginalRelation auxiliaryWordBound
    auxiliaryWordBound_spec).trans GroupAlgebraPresentation.auxiliaryGroupAlgebraZeroEquiv

end LittleFinitistic.QuadraticPresentation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.PresentationReindex ===
section
namespace OAI

namespace LittleFinitistic.PresentationReindex
open QuadraticPresentation

variable {k : Type*} [Field k] {α β κ ι : Type*}

public noncomputable def renameHom (e : α ≃ β) : FreeAlgebra k α →ₐ[k] FreeAlgebra k β :=
  FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (e a))

@[simp] theorem rename_ι (e : α ≃ β) (a : α) :
    renameHom (k := k) e (FreeAlgebra.ι k a) = FreeAlgebra.ι k (e a) := by
  simp [renameHom]

public noncomputable def rename (e : α ≃ β) : FreeAlgebra k α ≃ₐ[k] FreeAlgebra k β :=
  AlgEquiv.ofAlgHom (renameHom e) (renameHom e.symm)
    (by apply FreeAlgebra.hom_ext; funext a; simp)
    (by apply FreeAlgebra.hom_ext; funext a; simp)

@[simp] theorem rename_apply (e : α ≃ β) (p : FreeAlgebra k α) : rename e p = renameHom e p := rfl

@[simp] theorem rename_word (e : α ≃ β) (w : List α) :
    renameHom (k := k) e (word k α w) = word k β (w.map e) := by
  unfold word
  rw [map_list_prod]
  simp only [List.map_map,Function.comp_def,rename_ι]

lemma rename_degree (e : α ≃ β) {p : FreeAlgebra k α} {n : ℕ}
    (hp : p ∈ degreeLE k α n) : rename e p ∈ degreeLE k β n := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨w,hw,rfl⟩
    simpa using word_mem_degreeLE (R := k) (w.map e) n (by simpa using hw)
  | zero => simp
  | add x y hx hy ihx ihy => simpa using (degreeLE k β n).add_mem ihx ihy
  | smul r x hx ih => simpa using (degreeLE k β n).smul_mem r ih

variable (e : α ≃ β) (j : κ ≃ ι) (p : κ → FreeAlgebra k α)

public noncomputable def renamedRelation (i : ι) : FreeAlgebra k β := rename e (p (j.symm i))

public noncomputable def forward : Original k α p →ₐ[k] Original k β (renamedRelation e j p) :=
  (original k α p).liftₐ ((originalMap k β (renamedRelation e j p)).comp (rename e).toAlgHom)
    (RingCon.ringConGen_le.mpr (by
      rintro x y ⟨i,rfl,rfl⟩
      change originalMap k β (renamedRelation e j p) (rename e (p i)) = _
      have h := original_relation k β (renamedRelation e j p) (j i)
      simpa [renamedRelation] using h))

public noncomputable def backward : Original k β (renamedRelation e j p) →ₐ[k] Original k α p :=
  (original k β (renamedRelation e j p)).liftₐ
    ((originalMap k α p).comp (rename e).symm.toAlgHom)
    (RingCon.ringConGen_le.mpr (by
      rintro x y ⟨i,rfl,rfl⟩
      change originalMap k α p ((rename e).symm (rename e (p (j.symm i)))) = _
      simpa only [AlgEquiv.symm_apply_apply,map_zero,AlgHom.comp_apply] using original_relation k α p (j.symm i)))

@[simp] theorem forward_mk (f : FreeAlgebra k α) :
    forward e j p (originalMap k α p f) =
      originalMap k β (renamedRelation e j p) (rename e f) := rfl

@[simp] theorem backward_mk (f : FreeAlgebra k β) :
    backward e j p (originalMap k β (renamedRelation e j p) f) =
      originalMap k α p ((rename e).symm f) := rfl

/-- Relabeling finite generators and relations preserves the actual presented algebra. -/
public noncomputable def presentationEquiv : Original k α p ≃ₐ[k] Original k β (renamedRelation e j p) :=
  AlgEquiv.ofAlgHom (forward e j p) (backward e j p)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨f,rfl⟩ := (original k β (renamedRelation e j p)).mkₐ_surjective (α := k) x
      change forward e j p (backward e j p
        (originalMap k β (renamedRelation e j p) f)) = originalMap k β (renamedRelation e j p) f
      rw [backward_mk,forward_mk,AlgEquiv.apply_symm_apply])
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨f,rfl⟩ := (original k α p).mkₐ_surjective (α := k) x
      change backward e j p (forward e j p (originalMap k α p f)) = originalMap k α p f
      rw [forward_mk,backward_mk,AlgEquiv.symm_apply_apply])

/-- Every finite list of quadratic polynomials has the concrete coefficient interface
used by the three-vertex algebra. -/
theorem exists_relations {d t : ℕ} (p : Fin t → FreeAlgebra k (Fin d))
    (hp : ∀ i, p i ∈ degreeLE k (Fin d) 2) :
    ∃ P : QuadraticEncoding.Relations k d t, ∀ i, QuotientAction.polynomial P i = p i := by
  classical
  choose c l q h using fun i => exists_coefficients k (Fin d) (p i) (hp i)
  refine ⟨⟨c,l,q⟩,?_⟩
  intro i
  rw [← h i]
  simp only [QuotientAction.polynomial,coefficientPolynomial,Algebra.algebraMap_eq_smul_one]
  abel

/-- Finite generator and equation types may both be replaced by Fin, and all
coefficient choices preserve the exact quotient algebra. -/
theorem finite_quadratic_encoding [Finite α] [Finite κ]
    (p : κ → FreeAlgebra k α) (hp : ∀ i, p i ∈ degreeLE k α 2) :
    ∃ (d t : ℕ) (P : QuadraticEncoding.Relations k d t),
      Nonempty (Original k (Fin d) (QuotientAction.polynomial P) ≃ₐ[k] Original k α p) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite κ
  let e := Fintype.equivFin α
  let j := Fintype.equivFin κ
  let p' := renamedRelation e j p
  have hp' (i) : p' i ∈ degreeLE k (Fin (Fintype.card α)) 2 := rename_degree e (hp (j.symm i))
  obtain ⟨P,hP⟩ := exists_relations p' hp'
  refine ⟨Fintype.card α,Fintype.card κ,P,?_⟩
  have heq : QuotientAction.polynomial P = p' := funext hP
  rw [heq]
  exact ⟨(presentationEquiv e j p).symm⟩

/-- The entire actual complex group algebra feeds the finite directed encoding. -/
theorem auxiliaryGroupAlgebra_has_encoding :
    ∃ (d t : ℕ) (P : QuadraticEncoding.Relations ℂ d t),
      Nonempty (Original ℂ (Fin d) (QuotientAction.polynomial P) ≃ₐ[ℂ]
        MonoidAlgebra ℂ Presentation.AuxiliaryGroup) := by
  obtain ⟨d,t,P,⟨E⟩⟩ := finite_quadratic_encoding auxiliaryRelation auxiliaryRelation_degree
  exact ⟨d,t,P,⟨E.trans auxiliaryQuadraticEquiv⟩⟩

end LittleFinitistic.PresentationReindex

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selection.SelectionAlgebra ===
section
namespace OAI
namespace LittleFinitistic

open MonoidAlgebra

public abbrev SelectionRing := MonoidAlgebra ℂ Presentation.AuxiliaryGroup

public noncomputable def algebraZ (q : ℤ) : SelectionRing := single (Presentation.z q) 1

@[simp] theorem algebraZ_square (q : ℤ) : algebraZ q * algebraZ q = 1 := by
  simp [algebraZ,single_mul_single,Presentation.z_involution]
  rfl

theorem algebraZ_central (q : ℤ) (a : SelectionRing) : Commute (algebraZ q) a :=
  MonoidAlgebra.single_commute (Presentation.z_central q) Commute.one_left a

public noncomputable def selectionIdempotent (q : ℤ) : SelectionRing :=
  (1/2 : ℂ) • (1 + algebraZ q)

theorem selectionIdempotent_square (q : ℤ) :
    selectionIdempotent q * selectionIdempotent q = selectionIdempotent q := by
  have hz : (1 + algebraZ q)*(1 + algebraZ q) = (1+algebraZ q)+(1+algebraZ q) := by
    simp only [mul_add,add_mul,one_mul,mul_one,algebraZ_square]
    abel
  unfold selectionIdempotent
  rw [smul_mul_smul,hz,smul_add,← add_smul]
  norm_num

theorem selectionIdempotent_central (q : ℤ) (a : SelectionRing) :
    Commute (selectionIdempotent q) a := by
  show selectionIdempotent q * a = a * selectionIdempotent q
  unfold selectionIdempotent
  rw [smul_mul_assoc,mul_smul_comm]
  congr 1
  simp only [add_mul,mul_add,one_mul,mul_one,(algebraZ_central q a).eq]

public noncomputable def selectionAutomorphism (k : ℤ) : SelectionRing ≃ₐ[ℂ] SelectionRing :=
  MonoidAlgebra.domCongr ℂ ℂ (Presentation.shiftAut k)

@[simp] theorem selectionAutomorphism_z (k q : ℤ) :
    selectionAutomorphism k (algebraZ q) = algebraZ (q+k) := by
  simp [selectionAutomorphism,algebraZ,Presentation.shiftAut_z]

@[simp] theorem selectionAutomorphism_idempotent (k q : ℤ) :
    selectionAutomorphism k (selectionIdempotent q) = selectionIdempotent (q+k) := by
  simp [selectionIdempotent]

end LittleFinitistic

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selection.SelectionEncoding ===
section
namespace OAI

namespace LittleFinitistic.SelectionEncoding
open QuadraticPresentation QuadraticEncoding

/-- Concrete finite coefficient data, with an exact presentation equivalence. -/
public structure Encoding (k R : Type*) [Field k] [Ring R] [Algebra k R] where
  generators : ℕ
  equations : ℕ
  relations : Relations k generators equations
  equiv : Original k (Fin generators) (QuotientAction.polynomial relations) ≃ₐ[k] R

universe u v w
variable {k : Type u} {R : Type v} [Field k] [Ring R] [Algebra k R] (E : Encoding k R)

public noncomputable def generator (h : Fin E.generators) : R :=
  E.equiv (originalMap k (Fin E.generators) (QuotientAction.polynomial E.relations)
    (FreeAlgebra.ι k h))

/-- These concrete elements of R satisfy every coefficient equation. -/
theorem generator_relations (j : Fin E.equations) :
    (∑ h, ∑ l, E.relations.quadratic j h l • (generator E h * generator E l)) +
    (∑ h, E.relations.linear j h • generator E h) + E.relations.constant j • (1 : R) = 0 := by
  have h := congrArg E.equiv (original_relation k (Fin E.generators)
    (QuotientAction.polynomial E.relations) j)
  simpa only [QuotientAction.polynomial,map_add,map_sum,map_smul,map_mul,map_one,map_zero,generator]
    using h

public abbrev directedAlgebra := B E.relations

public noncomputable instance : Ring (directedAlgebra E) :=
  ThreeVertexAlgebra.instRing (composition E.relations)

theorem directedAlgebra_finiteDimensional : FiniteDimensional k (directedAlgebra E) :=
  QuadraticEncoding.finiteDimensional E.relations

open CategoryTheory in
theorem directedAlgebra_globalDimension_le_two :
    (⨆ N : ModuleCat.{max u w} (directedAlgebra E), projectiveDimension N) ≤ (2 : ℕ) ∧
    (⨆ N : ModuleCat.{max u w} (directedAlgebra E)ᵐᵒᵖ, projectiveDimension N) ≤ (2 : ℕ) :=
  QuadraticEncoding.globalDimension_le_two E.relations

/-- The actual Section 2 selecting algebra has one fixed concrete finite encoding. -/
public noncomputable def auxiliaryEncoding : Encoding ℂ SelectionRing :=
  Classical.choice (by
    obtain ⟨d,t,P,⟨E⟩⟩ := PresentationReindex.auxiliaryGroupAlgebra_has_encoding
    exact ⟨⟨d,t,P,E⟩⟩)
end LittleFinitistic.SelectionEncoding

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SourceQuotientAction ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.SourceQuotientAction
open QuadraticEncoding
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

/-- The two concrete presentations of the same right ideal e_i B. -/
public def vertexIso (i : Fin 3) : (SourceVerdier.E P i).obj ≅ vertexModule P i :=
  (ConcreteTensorEvaluation.idealEquiv (SourceVerdier.vertex P i)
    (SourceVerdier.vertex_idem P i)).toModuleIso

public def nativeHom (i j : Fin 3) :
    (vertexModule P i ⟶ vertexModule P j) →ₗ[k]
      (SourceVerdier.E P i ⟶ SourceVerdier.E P j) where
  toFun f := ObjectProperty.homMk ((vertexIso P i).hom ≫ f ≫ (vertexIso P j).inv)
  map_add' f g := by
    apply ObjectProperty.hom_ext
    change (vertexIso P i).hom ≫ (f+g) ≫ (vertexIso P j).inv =
      (vertexIso P i).hom ≫ f ≫ (vertexIso P j).inv +
      (vertexIso P i).hom ≫ g ≫ (vertexIso P j).inv
    simp [Preadditive.comp_add,Preadditive.add_comp]
  map_smul' a f := by
    apply ObjectProperty.hom_ext
    change (vertexIso P i).hom ≫ (a • f) ≫ (vertexIso P j).inv =
      a • ((vertexIso P i).hom ≫ f ≫ (vertexIso P j).inv)
    simp

lemma nativeHom_comp {i j l : Fin 3}
    (f : vertexModule P i ⟶ vertexModule P j) (g : vertexModule P j ⟶ vertexModule P l) :
    nativeHom P i l (f ≫ g) = nativeHom P i j f ≫ nativeHom P j l g := by
  apply ObjectProperty.hom_ext
  change _ = ((vertexIso P i).hom ≫ f ≫ (vertexIso P j).inv) ≫
    ((vertexIso P j).hom ≫ g ≫ (vertexIso P l).inv)
  simp [nativeHom]

lemma nativeHom_arrow01 (a : Fin (d+1)) :
    nativeHom P 0 1 (arrowModule01 P a) = SourceVerdier.arrow01 P a := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  ext x
  rfl
lemma nativeHom_arrow12 (a : Fin (d+1)) :
    nativeHom P 1 2 (arrowModule12 P a) = SourceVerdier.arrow12 P a := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  ext x
  rfl

public instance singleAdditive : (HomologicalComplex.single (SourceVerdier.Proj P) (.up ℤ) (0 : ℤ)).Additive :=
  inferInstanceAs ((CochainComplex.singleFunctor (SourceVerdier.Proj P) 0).Additive)
public instance singleLinear : (HomologicalComplex.single (SourceVerdier.Proj P) (.up ℤ) (0 : ℤ)).Linear k :=
  inferInstanceAs ((CochainComplex.singleFunctor (SourceVerdier.Proj P) 0).Linear k)
public instance stalkAdditive : (SourceVerdier.stalk P).Additive := by
  unfold SourceVerdier.stalk
  infer_instance
public instance stalkLinear : (SourceVerdier.stalk P).Linear k where
  map_smul := by
    intro X Y f a
    apply ObjectProperty.hom_ext
    exact (HomologicalComplex.single (SourceVerdier.Proj P) (.up ℤ) (0 : ℤ) ⋙
      HomotopyCategory.quotient _ _).map_smul a f

public abbrev vertex (i : Fin 3) : SourceVerdier.Q P :=
  (SourceVerdier.q P).obj ((SourceVerdier.stalk P).obj (SourceVerdier.E P i))
public abbrev a01 (a : Fin (d+1)) : vertex P 0 ⟶ vertex P 1 :=
  (SourceVerdier.stalk P ⋙ SourceVerdier.q P).map (SourceVerdier.arrow01 P a)
public abbrev a12 (a : Fin (d+1)) : vertex P 1 ⟶ vertex P 2 :=
  (SourceVerdier.stalk P ⋙ SourceVerdier.q P).map (SourceVerdier.arrow12 P a)
public instance : IsIso (a01 P 0) := SourceVerdier.s_inverted P
public instance : IsIso (a12 P 0) := SourceVerdier.s'_inverted P

public def path : Paths k d →ₗ[k] (vertex P 0 ⟶ vertex P 2) :=
  ((SourceVerdier.stalk P ⋙ SourceVerdier.q P).mapLinearMap k).comp
    ((nativeHom P 0 2).comp (pathModuleMap P))

lemma path_basis (h l : Fin (d+1)) :
    path P (basis h ⊗ₜ[k] basis l) = a01 P l ≫ a12 P h := by
  change (SourceVerdier.stalk P ⋙ SourceVerdier.q P).map
    (nativeHom P 0 2 (pathModuleMap P (basis h ⊗ₜ[k] basis l))) = _
  rw [pathModuleMap_basis,nativeHom_comp,nativeHom_arrow01,nativeHom_arrow12,Functor.map_comp]

lemma path_kills (z : Paths k d) (hz : z ∈ relationSpace P) : path P z = 0 := by
  change (SourceVerdier.stalk P ⋙ SourceVerdier.q P).map
    (nativeHom P 0 2 (pathModuleMap P z)) = 0
  rw [pathModuleMap_kills P z hz,map_zero,Functor.map_zero]

lemma commutation (h : Fin d) : a01 P 0 ≫ a12 P h.succ = a01 P h.succ ≫ a12 P 0 := by
  have hz := path_kills P (QuadraticEncoding.commutation h)
    (Submodule.subset_span (Or.inl ⟨h,rfl⟩))
  simpa only [QuadraticEncoding.commutation,map_sub,path_basis,sub_eq_zero] using hz

lemma homogenized (j : Fin t) :
    (∑ h, ∑ l, P.quadratic j h l • (a01 P l.succ ≫ a12 P h.succ)) +
    (∑ h, P.linear j h • (a01 P h.succ ≫ a12 P 0)) +
    P.constant j • (a01 P 0 ≫ a12 P 0) = 0 := by
  have hz := path_kills P (QuadraticEncoding.homogenized P j)
    (Submodule.subset_span (Or.inr ⟨j,rfl⟩))
  simpa only [QuadraticEncoding.homogenized,map_add,map_sum,map_smul,path_basis] using hz

/-- The actual theta on E0 in the primary's source Verdier quotient. -/
public def theta {R : Type*} [Ring R] [Algebra k R] (E : SelectionEncoding.Encoding k R) :
    R →ₐ[k] End (vertex E.relations 0) :=
  QuotientAction.presentedAction E.relations (a01 E.relations 0) (a12 E.relations 0)
    (fun h => a01 E.relations h.succ) (fun h => a12 E.relations h.succ)
    (commutation E.relations) (homogenized E.relations) E.equiv
end LittleFinitistic.SourceQuotientAction

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.OddDouble ===
section
namespace OAI

namespace LittleFinitistic.OddDouble
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.Preadditive CategoryTheory.Pretriangulated
open CategoryTheory.Idempotents

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]

public noncomputable def sourceProjector (T : Triangle C) (u : T.obj₂ ⟶ T.obj₁) :=
  𝟙 T.obj₁ - T.mor₁ ≫ u

public noncomputable def targetProjector (T : Triangle C) (u : T.obj₂ ⟶ T.obj₁) :=
  𝟙 T.obj₂ - u ≫ T.mor₁

variable (T : Triangle C) (u : T.obj₂ ⟶ T.obj₁)
variable (hu : T.mor₁ ≫ u ≫ T.mor₁ = T.mor₁)
include hu

theorem sourceProjector_idem : sourceProjector T u ≫ sourceProjector T u = sourceProjector T u := by
  unfold sourceProjector
  simp only [comp_sub,sub_comp,id_comp,comp_id,assoc,reassoc_of% hu]
  abel

theorem targetProjector_idem : targetProjector T u ≫ targetProjector T u = targetProjector T u := by
  unfold targetProjector
  simp only [comp_sub,sub_comp,id_comp,comp_id,assoc,hu]
  abel

theorem sourceProjector_comp : sourceProjector T u ≫ T.mor₁ = 0 := by
  simp only [sourceProjector,sub_comp,id_comp,assoc,hu,sub_self]

theorem comp_targetProjector : T.mor₁ ≫ targetProjector T u = 0 := by
  simp only [targetProjector,comp_sub,comp_id,hu,sub_self]

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

local instance : HasFiniteBiproducts (Karoubi C) := Karoubi.karoubi_hasFiniteBiproducts
local instance : HasBinaryBiproducts (Karoubi C) := hasBinaryBiproducts_of_finite_biproducts (Karoubi C)

variable (hT : T ∈ distTriang C)
include hT

omit hu in
theorem targetProjector_comp_second : targetProjector T u ≫ T.mor₂ = T.mor₂ := by
  simp only [targetProjector,sub_comp,id_comp,assoc,comp_distTriang_mor_zero₁₂ T hT,
    comp_zero,sub_zero]

omit hu in
theorem third_comp_sourceProjector :
    T.mor₃ ≫ (sourceProjector T u)⟦(1 : ℤ)⟧' = T.mor₃ := by
  simp only [sourceProjector,Functor.map_sub,Functor.map_comp,comp_sub,
    ← assoc,comp_distTriang_mor_zero₃₁ T hT,zero_comp,sub_zero]
  rw [(shiftFunctor C (1 : ℤ)).map_id,comp_id]

/-- Splitting data for the cone of a morphism admitting a generalized inverse.
These are the five biproduct equations in the idempotent completion. -/
theorem cone_splitting :
    ∃ (s : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₃) (t : T.obj₃ ⟶ T.obj₂),
      (sourceProjector T u)⟦(1 : ℤ)⟧' ≫ s = s ∧
      s ≫ T.mor₃ = (sourceProjector T u)⟦(1 : ℤ)⟧' ∧
      t ≫ targetProjector T u = t ∧
      T.mor₂ ≫ t = targetProjector T u ∧
      s ≫ t = 0 ∧
      t ≫ T.mor₂ + T.mor₃ ≫ s = 𝟙 T.obj₃ := by
  let p := sourceProjector T u
  let q := targetProjector T u
  have hp : p ≫ p = p := sourceProjector_idem T u hu
  have hq : q ≫ q = q := targetProjector_idem T u hu
  have hpf : p ≫ T.mor₁ = 0 := sourceProjector_comp T u hu
  have hfq : T.mor₁ ≫ q = 0 := comp_targetProjector T u hu
  have hqg : q ≫ T.mor₂ = T.mor₂ := targetProjector_comp_second T u hT
  have hhp : T.mor₃ ≫ p⟦(1 : ℤ)⟧' = T.mor₃ := third_comp_sourceProjector T u hT
  have hp1 : p⟦(1 : ℤ)⟧' ≫ p⟦(1 : ℤ)⟧' = p⟦(1 : ℤ)⟧' := by
    rw [← Functor.map_comp,hp]
  obtain ⟨s₀,hs₀⟩ := T.coyoneda_exact₁ hT (p⟦(1 : ℤ)⟧') (by
    rw [← Functor.map_comp,hpf,Functor.map_zero])
  let s := p⟦(1 : ℤ)⟧' ≫ s₀
  have hps : p⟦(1 : ℤ)⟧' ≫ s = s := by
    dsimp [s]; rw [← assoc,hp1]
  have hsh : s ≫ T.mor₃ = p⟦(1 : ℤ)⟧' := by
    dsimp [s]; rw [assoc,← hs₀,hp1]
  have hdelta : (𝟙 T.obj₃ - T.mor₃ ≫ s) ≫ T.mor₃ = 0 := by
    rw [sub_comp,id_comp,assoc,hsh,hhp,sub_self]
  obtain ⟨t₀,ht₀⟩ := T.coyoneda_exact₃ hT _ hdelta
  let t := t₀ ≫ q
  have htq : t ≫ q = t := by dsimp [t]; rw [assoc,hq]
  have htg : t ≫ T.mor₂ = 𝟙 T.obj₃ - T.mor₃ ≫ s := by
    dsimp [t]; rw [assoc,hqg,← ht₀]
  have hgt : T.mor₂ ≫ t = q := by
    have hz : (T.mor₂ ≫ t - q) ≫ T.mor₂ = 0 := by
      rw [sub_comp,assoc,htg,comp_sub,comp_id,← assoc,
        comp_distTriang_mor_zero₂₃ T hT,zero_comp,hqg,sub_zero,sub_self]
    obtain ⟨v,hv⟩ := T.coyoneda_exact₂ hT _ hz
    have he := congrArg (fun z => z ≫ q) hv
    simp only [sub_comp,assoc,htq,hq,hfq,comp_zero] at he
    exact sub_eq_zero.mp he
  have hst : s ≫ t = 0 := by
    have hz : (s ≫ t) ≫ T.mor₂ = 0 := by
      rw [assoc,htg,comp_sub,comp_id,← assoc,hsh,hps,sub_self]
    obtain ⟨v,hv⟩ := T.coyoneda_exact₂ hT _ hz
    have he := congrArg (fun z => z ≫ q) hv
    simpa only [assoc,htq,hfq,comp_zero] using he
  exact ⟨s,t,hps,hsh,htq,hgt,hst,by rw [htg,sub_add_cancel]⟩

public noncomputable def formalKernel : Karoubi C where
  X := T.obj₁⟦(1 : ℤ)⟧
  p := (sourceProjector T u)⟦(1 : ℤ)⟧'
  idem := by rw [← Functor.map_comp,sourceProjector_idem T u hu]

public noncomputable def formalCokernel : Karoubi C where
  X := T.obj₂
  p := targetProjector T u
  idem := targetProjector_idem T u hu

/-- The cone of a regular morphism is the direct sum of its formal cokernel
and the shifted formal kernel in the idempotent completion. -/
theorem regular_cone_iso :
    Nonempty ((toKaroubi C).obj T.obj₃ ≅ formalCokernel T u hu ⊞ formalKernel T u hu) := by
  obtain ⟨s,t,hps,hsh,htq,hgt,hst,htotal⟩ := cone_splitting T u hu hT
  let Q := formalCokernel T u hu
  let P := formalKernel T u hu
  let S := (toKaroubi C).obj T.obj₃
  let gi : Q ⟶ S := ⟨T.mor₂,by
    change targetProjector T u ≫ T.mor₂ ≫ 𝟙 _ = T.mor₂
    rw [comp_id,targetProjector_comp_second T u hT]⟩
  let tr : S ⟶ Q := ⟨t,by
    change 𝟙 _ ≫ t ≫ targetProjector T u = t
    rw [id_comp,htq]⟩
  let hr : S ⟶ P := ⟨T.mor₃,by
    change 𝟙 _ ≫ T.mor₃ ≫ (sourceProjector T u)⟦(1 : ℤ)⟧' = T.mor₃
    rw [id_comp,third_comp_sourceProjector T u hT]⟩
  let si : P ⟶ S := ⟨s,by
    change (sourceProjector T u)⟦(1 : ℤ)⟧' ≫ s ≫ 𝟙 _ = s
    rw [comp_id,hps]⟩
  let bc : BinaryBicone Q P :=
    { pt := S
      fst := tr
      snd := hr
      inl := gi
      inr := si
      inl_fst := by apply Karoubi.hom_ext; exact hgt
      inl_snd := by apply Karoubi.hom_ext; exact comp_distTriang_mor_zero₂₃ T hT
      inr_fst := by apply Karoubi.hom_ext; exact hst
      inr_snd := by apply Karoubi.hom_ext; exact hsh }
  have hb : bc.IsBilimit := isBinaryBilimitOfTotal bc (by
    apply Karoubi.hom_ext
    exact htotal)
  exact ⟨biprod.uniqueUpToIso Q P hb⟩

omit hu hT

public noncomputable def formalShift (P : Karoubi C) (n : ℤ) : Karoubi C where
  X := P.X⟦n⟧
  p := P.p⟦n⟧'
  idem := by rw [← Functor.map_comp,P.idem]

/-- The first odd double is the cone of the complementary idempotent. -/
theorem odd_double_one (U : Karoubi C) :
    ∃ S : C, Nonempty ((toKaroubi C).obj S ≅ U ⊞ formalShift U 1) := by
  let f := 𝟙 U.X - U.p
  have hf : f ≫ f = f := by
    dsimp [f]
    simp only [comp_sub,sub_comp,id_comp,comp_id,U.idem]
    abel
  obtain ⟨S,g,h,hT⟩ := distinguished_cocone_triangle f
  let T := Triangle.mk f g h
  have hu : T.mor₁ ≫ f ≫ T.mor₁ = T.mor₁ := by change f ≫ f ≫ f = f; rw [hf,hf]
  have hq : formalCokernel T f hu = U := by
    refine Karoubi.ext (P := formalCokernel T f hu) (Q := U) rfl ?_
    change (𝟙 U.X - f ≫ f) ≫ 𝟙 U.X = 𝟙 U.X ≫ U.p
    rw [hf,comp_id,id_comp]
    dsimp [f]
    abel
  have hp : formalKernel T f hu = formalShift U 1 := by
    refine Karoubi.ext (P := formalKernel T f hu) (Q := formalShift U 1) rfl ?_
    change (𝟙 U.X - f ≫ f)⟦(1 : ℤ)⟧' ≫ 𝟙 _ = 𝟙 _ ≫ U.p⟦(1 : ℤ)⟧'
    rw [comp_id,id_comp,hf]
    congr 1
    dsimp [f]
    abel
  refine ⟨S,?_⟩
  have hc := regular_cone_iso T f hu hT
  rw [hq,hp] at hc
  exact hc

public noncomputable def formalShiftFunctor (n : ℤ) : Karoubi C ⥤ Karoubi C where
  obj P := formalShift P n
  map {P Q} f := ⟨f.f⟦n⟧',by
    change P.p⟦n⟧' ≫ f.f⟦n⟧' ≫ Q.p⟦n⟧' = f.f⟦n⟧'
    simp only [← Functor.map_comp,f.comm]⟩
  map_id _ := by apply Karoubi.hom_ext; rfl
  map_comp _ _ := by apply Karoubi.hom_ext; exact Functor.map_comp _ _ _

public instance (n : ℤ) : (formalShiftFunctor (C := C) n).Additive where
  map_add := by intros; apply Karoubi.hom_ext; exact Functor.map_add _

public noncomputable def retractProjector {A P : Karoubi C} (i : P ⟶ A) (r : A ⟶ P)
    (hi : i ≫ r = 𝟙 P) : Karoubi C where
  X := A.X
  p := r.f ≫ i.f
  idem := by
    have h : i.f ≫ r.f = P.p := congrArg Karoubi.Hom.f hi
    calc
      (r.f ≫ i.f) ≫ (r.f ≫ i.f) = (r.f ≫ (i.f ≫ r.f)) ≫ i.f := by simp only [assoc]
      _ = (r.f ≫ P.p) ≫ i.f := by rw [h]
      _ = r.f ≫ i.f := by rw [Karoubi.comp_p]

public noncomputable def retractProjectorIso {A P : Karoubi C} (i : P ⟶ A) (r : A ⟶ P)
    (hi : i ≫ r = 𝟙 P) : retractProjector i r hi ≅ P := by
  have h : i.f ≫ r.f = P.p := congrArg Karoubi.Hom.f hi
  exact
    { hom := ⟨r.f,by
        change (r.f ≫ i.f) ≫ r.f ≫ P.p = r.f
        simp only [assoc,h,Karoubi.comp_p]⟩
      inv := ⟨i.f,by
        change P.p ≫ i.f ≫ (r.f ≫ i.f) = i.f
        rw [← assoc,Karoubi.p_comp,← assoc,h,Karoubi.p_comp]⟩
      hom_inv_id := by apply Karoubi.hom_ext; rfl
      inv_hom_id := by apply Karoubi.hom_ext; exact h }

/-- The second cone realizes the third odd double, with three successive shifts. -/
theorem odd_double_three_nested (U : Karoubi C) :
    ∃ Z : C, Nonempty ((toKaroubi C).obj Z ≅
      U ⊞ formalShift (formalShift (formalShift U 1) 1) 1) := by
  classical
  obtain ⟨S,⟨e⟩⟩ := odd_double_one U
  let A := (toKaroubi C).obj S
  let F := formalShiftFunctor (C := C) 1
  let P := F.obj U
  let i₀ : U ⟶ A := biprod.inl ≫ e.inv
  let r₀ : A ⟶ U := e.hom ≫ biprod.fst
  let i₁ : P ⟶ A := biprod.inr ≫ e.inv
  let r₁ : A ⟶ P := e.hom ≫ biprod.snd
  have h₀ : i₀ ≫ r₀ = 𝟙 U := by simp only [i₀,r₀,assoc,Iso.inv_hom_id_assoc,biprod.inl_fst]
  have h₁ : i₁ ≫ r₁ = 𝟙 P := by
    change (biprod.inr ≫ e.inv) ≫ e.hom ≫ biprod.snd = 𝟙 (formalShift U 1)
    rw [assoc, e.inv_hom_id_assoc]
    exact biprod.inr_snd (X := U) (Y := formalShift U 1)
  have htotal : r₀ ≫ i₀ + r₁ ≫ i₁ = 𝟙 A := by
    change (e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv) +
      (e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv) = 𝟙 A
    calc
      _ = e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
        simp only [comp_add,add_comp,assoc]
      _ = 𝟙 A := by rw [biprod.total,id_comp,e.hom_inv_id]
  let δ : F.obj A ⟶ A := F.map r₀ ≫ i₁
  let γ : A ⟶ F.obj A := r₁ ≫ F.map i₀
  have hδγ : δ ≫ γ = F.map (r₀ ≫ i₀) := by
    dsimp only [δ,γ]
    rw [assoc,← assoc i₁ r₁,h₁,id_comp,← F.map_comp]
  have hγδ : γ ≫ δ = r₁ ≫ i₁ := by
    dsimp only [δ,γ]
    rw [assoc,← assoc (F.map i₀) (F.map r₀),← F.map_comp,h₀,F.map_id,id_comp]
  have hreg : δ ≫ γ ≫ δ = δ := by
    rw [← assoc,hδγ]
    dsimp only [δ]
    rw [F.map_comp,assoc,← assoc (F.map i₀) (F.map r₀),← F.map_comp,h₀,F.map_id,id_comp]
  obtain ⟨Z,g,h,hT⟩ := distinguished_cocone_triangle δ.f
  let T := Triangle.mk δ.f g h
  have hu : T.mor₁ ≫ γ.f ≫ T.mor₁ = T.mor₁ := congrArg Karoubi.Hom.f hreg
  have hq : formalCokernel T γ.f hu = retractProjector i₀ r₀ h₀ := by
    refine Karoubi.ext (P := formalCokernel T γ.f hu)
      (Q := retractProjector i₀ r₀ h₀) rfl ?_
    change (𝟙 A.X - γ.f ≫ δ.f) ≫ 𝟙 A.X = 𝟙 A.X ≫ (r₀.f ≫ i₀.f)
    rw [comp_id,id_comp]
    have he : 𝟙 A - γ ≫ δ = r₀ ≫ i₀ := by rw [hγδ,← htotal]; abel
    have he' := congrArg (Karoubi.inclusionHom A A) he
    rw [map_sub] at he'
    exact he'
  have h₁' : F.map (F.map i₁) ≫ F.map (F.map r₁) = 𝟙 (F.obj (F.obj P)) := by
    rw [← F.map_comp,← F.map_comp,h₁,F.map_id,F.map_id]
  have hp : formalKernel T γ.f hu =
      retractProjector (F.map (F.map i₁)) (F.map (F.map r₁)) h₁' := by
    refine Karoubi.ext (P := formalKernel T γ.f hu)
      (Q := retractProjector (F.map (F.map i₁)) (F.map (F.map r₁)) h₁') rfl ?_
    change (𝟙 (F.obj A).X - δ.f ≫ γ.f)⟦(1 : ℤ)⟧' ≫ 𝟙 _ =
      𝟙 _ ≫ ((F.map (F.map r₁)).f ≫ (F.map (F.map i₁)).f)
    rw [comp_id,id_comp]
    have he : 𝟙 (F.obj A) - δ ≫ γ = F.map (r₁ ≫ i₁) := by
      rw [hδγ,← F.map_id,← F.map_sub]
      congr 1
      rw [← htotal]
      abel
    have hA : (F.obj A).p = 𝟙 (F.obj A).X := (shiftFunctor C (1 : ℤ)).map_id S
    have he' := congrArg (Karoubi.inclusionHom (F.obj A) (F.obj A)) he
    rw [map_sub] at he'
    change (F.obj A).p - δ.f ≫ γ.f = (F.map (r₁ ≫ i₁)).f at he'
    rw [hA] at he'
    rw [he']
    change (shiftFunctor C (1 : ℤ)).map ((shiftFunctor C (1 : ℤ)).map (r₁.f ≫ i₁.f)) = _
    simp only [Functor.map_comp]
    rfl
  obtain ⟨econe⟩ := regular_cone_iso T γ.f hu hT
  rw [hq,hp] at econe
  refine ⟨Z,⟨econe ≪≫ biprod.mapIso (retractProjectorIso i₀ r₀ h₀)
    (retractProjectorIso (F.map (F.map i₁)) (F.map (F.map r₁)) h₁')⟩⟩

public noncomputable def formalIso {P Q : Karoubi C} (e : P.X ≅ Q.X)
    (he : P.p ≫ e.hom = e.hom ≫ Q.p) : P ≅ Q := by
  have hi : Q.p ≫ e.inv = e.inv ≫ P.p := by
    apply (cancel_epi e.hom).mp
    rw [← assoc,← he,assoc,e.hom_inv_id,comp_id,e.hom_inv_id_assoc]
  exact
    { hom := ⟨P.p ≫ e.hom,by
        simp only [assoc,reassoc_of% he,he,Q.idem]⟩
      inv := ⟨Q.p ≫ e.inv,by
        simp only [assoc,reassoc_of% hi,hi,P.idem]⟩
      hom_inv_id := by
        apply Karoubi.hom_ext
        change (P.p ≫ e.hom) ≫ (Q.p ≫ e.inv) = P.p
        rw [assoc,hi,← assoc e.hom e.inv,e.hom_inv_id,id_comp,P.idem]
      inv_hom_id := by
        apply Karoubi.hom_ext
        change (Q.p ≫ e.inv) ≫ (P.p ≫ e.hom) = Q.p
        rw [assoc,he,← assoc e.inv e.hom,e.inv_hom_id,id_comp,Q.idem] }

public noncomputable def formalShiftAdd (P : Karoubi C) (n m : ℤ) :
    formalShift (formalShift P n) m ≅ formalShift P (n+m) :=
  formalIso ((shiftFunctorAdd C n m).app P.X).symm
    ((shiftFunctorAdd C n m).inv.naturality P.p)

/-- Both odd doubles in the manuscript are represented by actual objects. -/
theorem odd_double_three (U : Karoubi C) :
    ∃ Z : C, Nonempty ((toKaroubi C).obj Z ≅ U ⊞ formalShift U 3) := by
  obtain ⟨Z,⟨e⟩⟩ := odd_double_three_nested U
  exact ⟨Z,⟨e ≪≫ biprod.mapIso (Iso.refl U)
    (formalShiftAdd (formalShift U 1) 1 1 ≪≫ formalShiftAdd U 1 2)⟩⟩
end LittleFinitistic.OddDouble

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.FormalSummandAction ===
section
namespace OAI

open CategoryTheory CategoryTheory.Category CategoryTheory.Preadditive
open CategoryTheory.Idempotents CategoryTheory.Limits

namespace LittleFinitistic.FormalSummandAction

universe u v w
variable {k : Type w} [CommRing k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

public instance karoubiHomSMul (P Q : Karoubi C) : SMul k (P ⟶ Q) where
  smul r f := ⟨r • f.f, by rw [Linear.smul_comp,Linear.comp_smul,f.comm]⟩

@[simp] theorem smul_f (P Q : Karoubi C) (r : k) (f : P ⟶ Q) :
    (r • f).f = r • f.f := rfl

public instance karoubiHomModule (P Q : Karoubi C) : Module k (P ⟶ Q) :=
  Function.Injective.module k (Karoubi.inclusionHom P Q)
    (fun _ _ h => Karoubi.hom_ext _ _ h) (fun _ _ => rfl)

public instance karoubiLinear : Linear k (Karoubi C) where
  smul_comp _ _ _ _ _ _ := by apply Karoubi.hom_ext; exact Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := by apply Karoubi.hom_ext; exact Linear.comp_smul _ _ _ _ _ _

public instance toKaroubiLinear : (toKaroubi C).Linear k where
  map_smul := by intros; rfl

variable {R : Type*} [Ring R] [Algebra k R]
variable {L : C} (θ : R →ₐ[k] End L) (e : R) (he : e * e = e)

/-- The formal image of the central selecting idempotent. -/
public def summand : Karoubi C :=
  ⟨L,θ e,by change θ e * θ e = θ e; rw [← map_mul,he]⟩

variable (hc : ∀ r : R, e * r = r * e)

include he hc in
lemma sandwich (r : R) : e * r * e = e * r := by
  calc
    e * r * e = e * e * r := by rw [mul_assoc,← hc r,← mul_assoc]
    _ = e * r := by rw [he]

include he hc in
lemma compressed_mul (r s : R) : (e*r)*(e*s) = e*(r*s) := by
  rw [← mul_assoc,sandwich e he hc,mul_assoc]

/-- The action on the formal summand, with restriction along alpha. -/
public def action (α : R →ₐ[k] R) : R →ₐ[k] End (summand θ e he) where
  toFun r := ⟨θ (e * α r),by
    change θ e ≫ θ (e * α r) ≫ θ e = θ (e * α r)
    change (θ e * θ (e * α r)) * θ e = θ (e * α r)
    rw [← map_mul,← map_mul]
    congr 1
    rw [← mul_assoc e e,he,sandwich e he hc]⟩
  map_one' := by apply Karoubi.hom_ext; change θ (e * α 1) = θ e; rw [map_one,mul_one]
  map_mul' r s := by
    apply Karoubi.hom_ext
    change θ (e * α (r*s)) = θ (e * α r) * θ (e * α s)
    rw [← map_mul θ,map_mul α,compressed_mul e he hc]
  map_zero' := by apply Karoubi.hom_ext; change θ (e * α 0) = 0; simp
  map_add' r s := by apply Karoubi.hom_ext; change θ (e * α (r+s)) = θ (e * α r) + θ (e * α s); simp [mul_add]
  commutes' r := by
    apply Karoubi.hom_ext
    change θ (e * α (algebraMap k R r)) = (algebraMap k (End (summand θ e he)) r).f
    rw [α.commutes]
    change θ (e * algebraMap k R r) = (r • (𝟙 (summand θ e he))).f
    rw [smul_f]
    change θ (e * algebraMap k R r) = r • θ e
    rw [hc,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul]

@[simp] theorem action_f (α : R →ₐ[k] R) (r : R) :
    ((action θ e he hc α r) : End (summand θ e he)).f = θ (e * α r * e) := by
  rw [sandwich e he hc]
  rfl

variable {D : Type*} [Category D] [Preadditive D] [Linear k D]

/-- A linear functor transports an algebra action on endomorphisms. -/
public def mapAction (F : C ⥤ D) [F.Additive] [F.Linear k] {X : C}
    (ρ : R →ₐ[k] End X) : R →ₐ[k] End (F.obj X) where
  toFun r := F.map (ρ r)
  map_one' := by simp
  map_mul' r s := by simp [End.mul_def]
  map_zero' := by simp
  map_add' r s := by rw [map_add]; exact F.map_add
  commutes' r := by
    rw [ρ.commutes]
    change F.map (r • (𝟙 X)) = r • (𝟙 (F.obj X))
    rw [Functor.map_smul,F.map_id]

/-- Direct sum of two actions of the same algebra. -/
public noncomputable def biprodAction [HasBinaryBiproducts C] {X Y : C}
    (ρ : R →ₐ[k] End X) (σ : R →ₐ[k] End Y) : R →ₐ[k] End (X ⊞ Y) where
  toFun r := biprod.map (ρ r) (σ r)
  map_one' := by apply biprod.hom_ext <;> simp
  map_mul' r s := by apply biprod.hom_ext <;> simp [End.mul_def]
  map_zero' := by apply biprod.hom_ext <;> simp
  map_add' r s := by
    rw [map_add,map_add]
    change biprod.map ((ρ r : X ⟶ X) + (ρ s : X ⟶ X))
      ((σ r : Y ⟶ Y) + (σ s : Y ⟶ Y)) =
      (biprod.map (ρ r) (σ r) : X ⊞ Y ⟶ X ⊞ Y) + biprod.map (ρ s) (σ s)
    apply biprod.hom_ext <;> simp only [biprod.map_fst,biprod.map_snd,
      Preadditive.add_comp]
    all_goals exact Preadditive.comp_add _ _ _ _ _ _
  commutes' r := by
    rw [ρ.commutes,σ.commutes]
    change biprod.map (r • (𝟙 X)) (r • (𝟙 Y)) = r • (𝟙 (X ⊞ Y))
    apply biprod.hom_ext <;> simp

/-- Conjugating an action along an isomorphism. -/
public def transportAction {X Y : C} (i : X ≅ Y) (ρ : R →ₐ[k] End Y) :
    R →ₐ[k] End X where
  toFun r := i.hom ≫ ρ r ≫ i.inv
  map_one' := by simp
  map_mul' r s := by simp [End.mul_def]
  map_zero' := by simp
  map_add' r s := by
    rw [map_add]
    change i.hom ≫ ((ρ r : Y ⟶ Y) + (ρ s : Y ⟶ Y)) ≫ i.inv = _
    rw [add_comp,comp_add]
  commutes' r := by
    rw [ρ.commutes]
    change i.hom ≫ (r • (𝟙 Y)) ≫ i.inv = r • (𝟙 X)
    simp

/-- An action on an old object in the completion is an actual old action. -/
public def oldAction {X : C} (ρ : R →ₐ[k] End ((toKaroubi C).obj X)) :
    R →ₐ[k] End X where
  toFun r := (ρ r).f
  map_one' := by rw [map_one]; rfl
  map_mul' r s := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' r s := by rw [map_add]; rfl
  commutes' r := by rw [ρ.commutes]; rfl

@[simp] theorem oldAction_lift {X : C} (ρ : R →ₐ[k] End ((toKaroubi C).obj X))
    (r : R) : (toKaroubi C).map (oldAction ρ r) = ρ r := by
  apply Karoubi.hom_ext
  rfl

variable [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor C n).Linear k]

public instance formalShiftLinear (n : ℤ) :
    (OddDouble.formalShiftFunctor (C := C) n).Linear k where
  map_smul := by
    intro X Y f r
    apply Karoubi.hom_ext
    exact Functor.map_smul (shiftFunctor C n) r f.f

local instance : HasFiniteBiproducts (Karoubi C) := Karoubi.karoubi_hasFiniteBiproducts
local instance : HasBinaryBiproducts (Karoubi C) :=
  hasBinaryBiproducts_of_finite_biproducts (Karoubi C)

/-- The selecting action on the odd double. -/
public noncomputable def oddDoubleAction (α : R →ₐ[k] R) :
    R →ₐ[k] End (summand θ e he ⊞ OddDouble.formalShift (summand θ e he) 3) :=
  biprodAction (action θ e he hc α)
    (mapAction (OddDouble.formalShiftFunctor 3) (action θ e he hc α))

/-- The object and its unital action are both chosen before any evaluation module. -/
theorem fixed_old_object_with_action (α : R →ₐ[k] R) :
    ∃ (V₀ : C) (ρ₀ : R →ₐ[k] End V₀)
      (i : (toKaroubi C).obj V₀ ≅
        summand θ e he ⊞ OddDouble.formalShift (summand θ e he) 3),
      ∀ r : R, (toKaroubi C).map (ρ₀ r) ≫ i.hom =
        i.hom ≫ oddDoubleAction θ e he hc α r := by
  obtain ⟨V₀,⟨i⟩⟩ := OddDouble.odd_double_three (summand θ e he)
  let σ := oddDoubleAction θ e he hc α
  let τ := transportAction i σ
  refine ⟨V₀,oldAction τ,i,?_⟩
  intro r
  rw [oldAction_lift]
  change (i.hom ≫ σ r ≫ i.inv) ≫ i.hom = i.hom ≫ σ r
  simp

end LittleFinitistic.FormalSummandAction

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.DiagramLifting ===
section
namespace OAI
namespace LittleFinitistic.DiagramLifting
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

variable {C D : Type*} [Category C] [Category D]
variable (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
variable [W.HasRightCalculusOfFractions]

/-- Finitely many localized arrows admit one common source denominator. -/
theorem finite_roof (n : ℕ) (X : C) (Y : Fin n → C)
    (f : ∀ i, L.obj X ⟶ L.obj (Y i)) :
    ∃ (Z : C) (u : Z ⟶ X), W u ∧
      ∃ (g : ∀ i, Z ⟶ Y i), ∀ i, L.map u ≫ f i = L.map (g i) := by
  induction n generalizing X with
  | zero => exact ⟨X,𝟙 X,W.id_mem X,(fun i => Fin.elim0 i),fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨φ,hφ⟩ := Localization.exists_rightFraction L W (f 0)
    obtain ⟨Z,u,hu,g,hg⟩ := ih φ.X' (fun i => Y i.succ)
      (fun i => L.map φ.s ≫ f i.succ)
    refine ⟨Z,u ≫ φ.s,W.comp_mem _ _ hu φ.hs,Fin.cases (u ≫ φ.f) g,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero,Functor.map_comp,assoc,hφ,φ.map_s_comp_map]
    · simpa only [Fin.cases_succ,Functor.map_comp,assoc] using hg j

section Zero
variable [HasZeroMorphisms C] [HasZeroMorphisms D] [L.PreservesZeroMorphisms]

/-- A finite family vanishing after localization is annihilated by one source denominator. -/
theorem finite_zero_refinement (n : ℕ) (X : C) (Y : Fin n → C)
    (f : ∀ i, X ⟶ Y i) (hf : ∀ i, L.map (f i) = 0) :
    ∃ (Z : C) (u : Z ⟶ X), W u ∧ ∀ i, u ≫ f i = 0 := by
  induction n generalizing X with
  | zero => exact ⟨X,𝟙 X,W.id_mem X,fun i => Fin.elim0 i⟩
  | succ n ih =>
    have h0 : L.map (f 0) = L.map (0 : X ⟶ Y 0) := by simpa using hf 0
    obtain ⟨X',u,hu,he⟩ := (MorphismProperty.map_eq_iff_precomp L W (f 0) 0).mp h0
    have he0 : u ≫ f 0 = 0 := by simpa using he
    obtain ⟨Z,v,hv,hg⟩ := ih X' (fun i => Y i.succ) (fun i => u ≫ f i.succ)
      (fun i => by simp [hf])
    refine ⟨Z,v ≫ u,W.comp_mem _ _ hv hu,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [assoc,he0]
    · simpa only [assoc] using hg j

end Zero

open scoped BigOperators
variable {k : Type*} [CommRing k] [Preadditive C] [Preadditive D]
variable [Linear k C] [Linear k D] [L.Additive] [L.Linear k]

/-- A finite three-vertex diagram with arbitrary homogeneous quadratic relations
lifts along a right-fraction localization. The displayed denominator maps give
an isomorphism from the localized lift to the original entire diagram. -/
theorem quadratic_diagram_lift (na nb nr : ℕ) (X₀ X₁ X₂ : C)
    (a : Fin na → (L.obj X₀ ⟶ L.obj X₁))
    (b : Fin nb → (L.obj X₁ ⟶ L.obj X₂))
    (r : Fin nr → Fin na → Fin nb → k)
    (hr : ∀ ρ, ∑ i, ∑ j, r ρ i j • (a i ≫ b j) = 0) :
    ∃ (D₀ D₁ : C) (u₀ : D₀ ⟶ X₀) (u₁ : D₁ ⟶ X₁), W u₀ ∧ W u₁ ∧
    ∃ (f : Fin na → (D₀ ⟶ D₁)) (g : Fin nb → (D₁ ⟶ X₂)),
      (∀ i, L.map u₀ ≫ a i = L.map (f i) ≫ L.map u₁) ∧
      (∀ j, L.map u₁ ≫ b j = L.map (g j)) ∧
      (∀ ρ, ∑ i, ∑ j, r ρ i j • (f i ≫ g j) = 0) := by
  classical
  obtain ⟨D₁,u₁,hu₁,g,hg⟩ := finite_roof L W nb X₁ (fun _ => X₂) b
  have : IsIso (L.map u₁) := Localization.inverts L W _ hu₁
  obtain ⟨D₀,u₀,hu₀,f,hf⟩ := finite_roof L W na X₀ (fun _ => D₁)
    (fun i => a i ≫ inv (L.map u₁))
  have hpath (i : Fin na) (j : Fin nb) :
      L.map (f i ≫ g j) = L.map u₀ ≫ (a i ≫ b j) := by
    rw [Functor.map_comp,← hf i,← hg j]
    simp only [assoc,IsIso.inv_hom_id_assoc]
  let relations : Fin nr → (D₀ ⟶ X₂) := fun ρ => ∑ i, ∑ j, r ρ i j • (f i ≫ g j)
  have hrel (ρ : Fin nr) : L.map (relations ρ) = 0 := by
    dsimp [relations]
    simp only [Functor.map_sum,Functor.map_smul,hpath]
    have h := congrArg (fun t => L.map u₀ ≫ t) (hr ρ)
    simpa only [Preadditive.comp_sum,Linear.comp_smul,comp_zero] using h
  obtain ⟨D₀',v,hv,hvrel⟩ := finite_zero_refinement L W nr D₀ (fun _ => X₂) relations hrel
  refine ⟨D₀',D₁,v ≫ u₀,u₁,W.comp_mem _ _ hv hu₀,hu₁,
    (fun i => v ≫ f i),g,?_,hg,?_⟩
  · intro i
    have hi := congrArg (fun t => t ≫ L.map u₁) (hf i)
    simp only [assoc,IsIso.inv_hom_id,comp_id] at hi
    simp only [Functor.map_comp,assoc]
    rw [← hi]
  · intro ρ
    have h := hvrel ρ
    dsimp [relations] at h
    simpa only [Preadditive.comp_sum,Linear.comp_smul,assoc] using h

include W in
/-- Every finite three-level quadratic diagram in the localized category,
including objects not literally presented as functor images, has an isomorphic lift. -/
theorem finite_quadratic_diagram_lifting (na nb nr : ℕ) (Y₀ Y₁ Y₂ : D)
    (a : Fin na → (Y₀ ⟶ Y₁)) (b : Fin nb → (Y₁ ⟶ Y₂))
    (r : Fin nr → Fin na → Fin nb → k)
    (hr : ∀ ρ, ∑ i, ∑ j, r ρ i j • (a i ≫ b j) = 0) :
    ∃ (X₀ X₁ X₂ : C) (e₀ : L.obj X₀ ≅ Y₀) (e₁ : L.obj X₁ ≅ Y₁)
      (e₂ : L.obj X₂ ≅ Y₂) (f : Fin na → (X₀ ⟶ X₁)) (g : Fin nb → (X₁ ⟶ X₂)),
      (∀ i, L.map (f i) ≫ e₁.hom = e₀.hom ≫ a i) ∧
      (∀ j, L.map (g j) ≫ e₂.hom = e₁.hom ≫ b j) ∧
      (∀ ρ, ∑ i, ∑ j, r ρ i j • (f i ≫ g j) = 0) := by
  classical
  have := Localization.essSurj L W
  let X₀ := L.objPreimage Y₀
  let X₁ := L.objPreimage Y₁
  let X₂ := L.objPreimage Y₂
  let e₀ : L.obj X₀ ≅ Y₀ := L.objObjPreimageIso Y₀
  let e₁ : L.obj X₁ ≅ Y₁ := L.objObjPreimageIso Y₁
  let e₂ : L.obj X₂ ≅ Y₂ := L.objObjPreimageIso Y₂
  let a' := fun i => e₀.hom ≫ a i ≫ e₁.inv
  let b' := fun j => e₁.hom ≫ b j ≫ e₂.inv
  have hr' (ρ : Fin nr) : ∑ i, ∑ j, r ρ i j • (a' i ≫ b' j) = 0 := by
    dsimp [a',b']
    simp only [assoc,Iso.inv_hom_id_assoc]
    have h := congrArg (fun t => e₀.hom ≫ t ≫ e₂.inv) (hr ρ)
    simpa only [Preadditive.comp_sum,Preadditive.sum_comp,Linear.comp_smul,
      Linear.smul_comp,assoc,comp_zero,zero_comp] using h
  obtain ⟨D₀,D₁,u₀,u₁,hu₀,hu₁,f,g,hf,hg,hrel⟩ :=
    quadratic_diagram_lift L W na nb nr X₀ X₁ X₂ a' b' r hr'
  refine ⟨D₀,D₁,X₂,(Localization.isoOfHom L W u₀ hu₀) ≪≫ e₀,
    (Localization.isoOfHom L W u₁ hu₁) ≪≫ e₁,e₂,f,g,?_,?_,hrel⟩
  · intro i
    have h := congrArg (fun t => t ≫ e₁.hom) (hf i)
    simpa only [a',Iso.trans_hom,Localization.isoOfHom_hom,assoc,
      Iso.inv_hom_id,comp_id] using h.symm
  · intro j
    have h := congrArg (fun t => t ≫ e₂.hom) (hg j)
    simpa only [b',Iso.trans_hom,Localization.isoOfHom_hom,assoc,
      Iso.inv_hom_id,comp_id] using h.symm
end LittleFinitistic.DiagramLifting

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.FixedDiagram ===
section
namespace OAI

namespace LittleFinitistic.FixedDiagram
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Idempotents
open FormalSummandAction

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
variable {C Q : Type*} [Category C] [Category Q] [Preadditive C] [Preadditive Q]
  [Linear k C] [Linear k Q]

/-- Algebra relations are the homogeneous quadratic diagram relations under any action. -/
theorem action_relations {X : Q} (ρ : R →ₐ[k] End X) (na nb nr : ℕ)
    (x : Fin na → R) (y : Fin nb → R) (c : Fin nr → Fin na → Fin nb → k)
    (hc : ∀ t, ∑ a, ∑ b, c t a b • (y b * x a) = 0) :
    ∀ t, ∑ a, ∑ b, c t a b • ((ρ (x a) : X ⟶ X) ≫ ρ (y b)) = 0 := by
  intro t
  have h := congrArg ρ (hc t)
  simpa only [map_sum,map_smul,map_mul,map_zero,End.mul_def] using h

variable (q : C ⥤ Q) (W : MorphismProperty C) [q.IsLocalization W]
  [W.HasRightCalculusOfFractions] [q.Additive] [q.Linear k]
variable [HasShift Q ℤ] [HasZeroObject Q]
  [∀ n : ℤ, (shiftFunctor Q n).Additive] [Pretriangulated Q]
  [∀ n : ℤ, (shiftFunctor Q n).Linear k]
local instance : HasFiniteBiproducts (Karoubi Q) := Karoubi.karoubi_hasFiniteBiproducts
local instance : HasBinaryBiproducts (Karoubi Q) :=
  hasBinaryBiproducts_of_finite_biproducts (Karoubi Q)

include W in
/-- Fixed source-category objects and arrows, with every quadratic relation exact,
represent the odd double of the selecting action in the localization. -/
theorem fixed_diagram {L : Q} (θ : R →ₐ[k] End L)
    (e : R) (he : e*e=e) (hec : ∀ r : R, e*r=r*e) (α : R →ₐ[k] R)
    (na nb nr : ℕ) (x : Fin na → R) (y : Fin nb → R)
    (c : Fin nr → Fin na → Fin nb → k)
    (hc : ∀ t, ∑ a, ∑ b, c t a b • (y b * x a) = 0) :
    ∃ (V₀ : Q) (ρ₀ : R →ₐ[k] End V₀)
      (i : (toKaroubi Q).obj V₀ ≅
        summand θ e he ⊞ OddDouble.formalShift (summand θ e he) 3)
      (D₀ D₁ D₂ : C) (φ₀ : q.obj D₀ ≅ V₀) (φ₁ : q.obj D₁ ≅ V₀)
      (φ₂ : q.obj D₂ ≅ V₀) (f : Fin na → (D₀ ⟶ D₁)) (g : Fin nb → (D₁ ⟶ D₂)),
      (∀ r : R, (toKaroubi Q).map (ρ₀ r) ≫ i.hom =
        i.hom ≫ oddDoubleAction θ e he hec α r) ∧
      (∀ a, q.map (f a) ≫ φ₁.hom = φ₀.hom ≫ ρ₀ (x a)) ∧
      (∀ b, q.map (g b) ≫ φ₂.hom = φ₁.hom ≫ ρ₀ (y b)) ∧
      (∀ t, ∑ a, ∑ b, c t a b • (f a ≫ g b) = 0) := by
  obtain ⟨V₀,ρ₀,i,hi⟩ := fixed_old_object_with_action θ e he hec α
  obtain ⟨D₀,D₁,D₂,φ₀,φ₁,φ₂,f,g,hf,hg,hrel⟩ :=
    DiagramLifting.finite_quadratic_diagram_lifting q W na nb nr V₀ V₀ V₀
      (fun a => ρ₀ (x a)) (fun b => ρ₀ (y b)) c (action_relations ρ₀ na nb nr x y c hc)
  exact ⟨V₀,ρ₀,i,D₀,D₁,D₂,φ₀,φ₁,φ₂,f,g,hi,hf,hg,hrel⟩
end LittleFinitistic.FixedDiagram

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.RelationBasisAction ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.RelationBasisAction
open QuadraticEncoding RelationBasisCoefficients
universe u v
variable {k : Type u} [Field k] {R : Type v} [Ring R] [Algebra k R]
variable {d t : ℕ} (P : Relations k d t) (x : Fin d → R)

/-- The distinguished arrow acts by one, followed by the original generators. -/
public def arrow : Fin (d+1) → R := Fin.cases 1 x

/-- Evaluate a length-two path b a in the original algebra. -/
public def pathValue : Paths k d →ₗ[k] R :=
  (pathBasis (k := k) (d := d)).constr k (fun ba => arrow x ba.1 * arrow x ba.2)

@[simp] theorem pathValue_basis (b a : Fin (d+1)) :
    pathValue x (basis b ⊗ₜ[k] basis a) = arrow x b * arrow x a := by
  have hb : (pathBasis (k := k) (d := d)) (b,a) = basis b ⊗ₜ[k] basis a := by
    simp [pathBasis,basis]
  rw [← hb]
  exact (pathBasis (k := k) (d := d)).constr_basis k _ (b,a)

variable (hx : ∀ j, (∑ h, ∑ l, P.quadratic j h l • (x h * x l)) +
  (∑ h, P.linear j h • x h) + P.constant j • (1 : R) = 0)

include hx in
/-- The entire relation space vanishes, including every chosen independent basis vector. -/
theorem relationSpace_le_kernel : relationSpace P ≤ (pathValue x).ker := by
  apply Submodule.span_le.2
  rintro z (⟨h,rfl⟩ | ⟨j,rfl⟩)
  · change pathValue x (commutation h) = 0
    simp [commutation,arrow]
  · change pathValue x (homogenized P j) = 0
    simpa only [homogenized,map_add,map_sum,map_smul,pathValue_basis,arrow,
      Fin.cases_zero,Fin.cases_succ,one_mul,mul_one] using hx j

include hx in
/-- Exact homogeneous coefficient equations for the fixed-diagram lifting theorem. -/
theorem basis_action_relation (r : RelationIndex P) :
    (∑ a, ∑ b, basisCoefficient P r a b • (arrow x b * arrow x a)) = 0 := by
  have hz := relationSpace_le_kernel P x hx (RelationSequence.relationBasis P r).property
  change pathValue x (RelationSequence.relationBasis P r).val = 0 at hz
  rw [← expansion P (RelationSequence.relationBasis P r)] at hz
  simpa only [map_sum,map_smul,pathValue_basis,basisCoefficient] using hz

/-- The concrete selected algebra satisfies all equations of the independent relation basis. -/
theorem encoding_basis_action (E : SelectionEncoding.Encoding k R) (r : RelationIndex E.relations) :
    (∑ a, ∑ b, basisCoefficient E.relations r a b •
      (arrow (SelectionEncoding.generator E) b * arrow (SelectionEncoding.generator E) a)) = 0 :=
  basis_action_relation E.relations (SelectionEncoding.generator E)
    (SelectionEncoding.generator_relations E) r
end LittleFinitistic.RelationBasisAction

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.ConcreteFixedDiagram ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
namespace LittleFinitistic.ConcreteFixedDiagram
open SelectionEncoding RelationBasisCoefficients RelationBasisAction FormalSummandAction
universe u v
variable {k : Type u} [Field k] {R : Type v} [Ring R] [Algebra k R]
variable (E : Encoding k R)
local instance : HasFiniteBiproducts (Karoubi (SourceVerdier.Q E.relations)) :=
  Karoubi.karoubi_hasFiniteBiproducts
local instance : HasBinaryBiproducts (Karoubi (SourceVerdier.Q E.relations)) :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- The fixed odd-double diagram in the actual Kᵇ(proj-B) and its actual Verdier
quotient. Every independent relation of the constructed path algebra is included. -/
theorem fixed_diagram {L : SourceVerdier.Q E.relations} (θ : R →ₐ[k] End L)
    (e : R) (he : e*e=e) (hec : ∀ r : R, e*r=r*e) (α : R →ₐ[k] R) :
    ∃ (V₀ : SourceVerdier.Q E.relations) (ρ₀ : R →ₐ[k] End V₀)
      (i : (toKaroubi (SourceVerdier.Q E.relations)).obj V₀ ≅
        summand θ e he ⊞ OddDouble.formalShift (summand θ e he) 3)
      (D₀ D₁ D₂ : SourceVerdier.K E.relations)
      (φ₀ : (SourceVerdier.q E.relations).obj D₀ ≅ V₀)
      (φ₁ : (SourceVerdier.q E.relations).obj D₁ ≅ V₀)
      (φ₂ : (SourceVerdier.q E.relations).obj D₂ ≅ V₀)
      (f : Fin (E.generators+1) → (D₀ ⟶ D₁))
      (g : Fin (E.generators+1) → (D₁ ⟶ D₂)),
      (∀ r : R, (toKaroubi (SourceVerdier.Q E.relations)).map (ρ₀ r) ≫ i.hom =
        i.hom ≫ oddDoubleAction θ e he hec α r) ∧
      (∀ a, (SourceVerdier.q E.relations).map (f a) ≫ φ₁.hom =
        φ₀.hom ≫ ρ₀ (arrow (generator E) a)) ∧
      (∀ b, (SourceVerdier.q E.relations).map (g b) ≫ φ₂.hom =
        φ₁.hom ≫ ρ₀ (arrow (generator E) b)) ∧
      (∀ r : RelationIndex E.relations,
        ∑ a, ∑ b, basisCoefficient E.relations r a b • (f a ≫ g b) = 0) :=
  FixedDiagram.fixed_diagram (SourceVerdier.q E.relations) (SourceVerdier.Sigma E.relations)
    θ e he hec α (E.generators+1) (E.generators+1)
    (Module.finrank k (QuadraticEncoding.relationSpace E.relations))
    (arrow (generator E)) (arrow (generator E)) (basisCoefficient E.relations)
    (encoding_basis_action E)
end LittleFinitistic.ConcreteFixedDiagram

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedFixedDiagram ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
namespace LittleFinitistic.SelectedFixedDiagram
open SelectionEncoding RelationBasisCoefficients RelationBasisAction FormalSummandAction

public abbrev encoding := auxiliaryEncoding
public abbrev P := encoding.relations
public abbrev theta := SourceQuotientAction.theta encoding
public abbrev e := selectionIdempotent 0
public abbrev alpha := (selectionAutomorphism 1).toAlgHom
lemma idem : e*e=e := selectionIdempotent_square 0
lemma central (r : SelectionRing) : e*r=r*e := (selectionIdempotent_central 0 r).eq

local instance : HasFiniteBiproducts (Karoubi (SourceVerdier.Q P)) :=
  Karoubi.karoubi_hasFiniteBiproducts
local instance : HasBinaryBiproducts (Karoubi (SourceVerdier.Q P)) :=
  hasBinaryBiproducts_of_finite_biproducts _

public abbrev U := summand theta e idem
public abbrev oddDouble := U ⊞ OddDouble.formalShift U 3
public abbrev selectedAction := oddDoubleAction theta e idem central alpha

/-- All choices, arrows, relation-basis equations and equivariant identifications
for the actual selecting algebra. No evaluation module is a parameter. -/
public structure Data where
  V0 : SourceVerdier.Q P
  rho : SelectionRing →ₐ[ℂ] End V0
  iso : (toKaroubi (SourceVerdier.Q P)).obj V0 ≅ oddDouble
  D0 : SourceVerdier.K P
  D1 : SourceVerdier.K P
  D2 : SourceVerdier.K P
  phi0 : (SourceVerdier.q P).obj D0 ≅ V0
  phi1 : (SourceVerdier.q P).obj D1 ≅ V0
  phi2 : (SourceVerdier.q P).obj D2 ≅ V0
  f : Fin (encoding.generators+1) → (D0 ⟶ D1)
  g : Fin (encoding.generators+1) → (D1 ⟶ D2)
  equivariant : ∀ r : SelectionRing,
    (toKaroubi (SourceVerdier.Q P)).map (rho r) ≫ iso.hom = iso.hom ≫ selectedAction r
  arrow01 : ∀ a, (SourceVerdier.q P).map (f a) ≫ phi1.hom =
    phi0.hom ≫ rho (arrow (generator encoding) a)
  arrow12 : ∀ b, (SourceVerdier.q P).map (g b) ≫ phi2.hom =
    phi1.hom ≫ rho (arrow (generator encoding) b)
  relations : ∀ r : RelationIndex P,
    ∑ a, ∑ b, basisCoefficient P r a b • (f a ≫ g b) = 0

/-- Choose once, using the proved native finite-diagram theorem and actual theta. -/
public def fixed : Data := Classical.choice (by
  obtain ⟨V,rho,i,D0,D1,D2,p0,p1,p2,f,g,he,hf,hg,hr⟩ :=
    ConcreteFixedDiagram.fixed_diagram encoding theta e idem central alpha
  exact ⟨⟨V,rho,i,D0,D1,D2,p0,p1,p2,f,g,he,hf,hg,hr⟩⟩)

theorem fixed_relations (r : RelationIndex P) :
    ∑ a, ∑ b, basisCoefficient P r a b • (fixed.f a ≫ fixed.g b) = 0 := fixed.relations r

theorem fixed_equivariant (r : SelectionRing) :
    (toKaroubi (SourceVerdier.Q P)).map (fixed.rho r) ≫ fixed.iso.hom =
      fixed.iso.hom ≫ selectedAction r := fixed.equivariant r
end LittleFinitistic.SelectedFixedDiagram

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.BoundedDerivedEmbedding ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.FiniteProjectiveHomotopy
universe u v
variable (R : Type u) [Ring R]

public instance underlyingKProjective (T : K.{u,v} R) : CochainComplex.IsKProjective T.obj.as := by
  obtain ⟨⟨a,b,hb⟩,hp⟩ := T.property
  have : ∀ n, Projective (T.obj.as.X n) := fun n => (hp n).2
  have : CochainComplex.IsStrictlyLE T.obj.as b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact hb i (Or.inr hi)
  exact CochainComplex.isKProjective_of_projective T.obj.as b

/-- The canonical derived-category functor on the actual bounded projective source. -/
public def derivedEmbedding : K.{u,v} R ⥤ DerivedCategory (ModuleCat.{v} R) :=
  inclusion R ⋙ DerivedCategory.Qh

public instance derivedEmbeddingFaithful : (derivedEmbedding.{u,v} R).Faithful where
  map_injective {M N} {f g} h := by
    apply (inclusion R).map_injective
    exact (CochainComplex.IsKProjective.Qh_map_bijective M.obj.as N.obj).injective h

public instance derivedEmbeddingFull : (derivedEmbedding.{u,v} R).Full where
  map_surjective {M N} f := by
    obtain ⟨g,hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective M.obj.as N.obj).surjective f
    refine ⟨(inclusion R).preimage g,?_⟩
    change DerivedCategory.Qh.map ((inclusion R).map ((inclusion R).preimage g)) = f
    erw [Functor.map_preimage]
    exact hg

public instance derivedEmbeddingShift : (derivedEmbedding.{u,v} R).CommShift ℤ :=
  inferInstanceAs ((inclusion R ⋙ DerivedCategory.Qh).CommShift ℤ)
public instance derivedEmbeddingTriangulated : (derivedEmbedding.{u,v} R).IsTriangulated :=
  inferInstanceAs (inclusion R ⋙ DerivedCategory.Qh).IsTriangulated

/-- Bounded complexes of f.g. projectives form a full subcategory of the actual derived category. -/
public def boundedDerivedEquivalence : K.{u,v} R ≌ (derivedEmbedding.{u,v} R).EssImageSubcategory :=
  (derivedEmbedding R).toEssImage.asEquivalence
end LittleFinitistic.FiniteProjectiveHomotopy

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.VectorComplexFormality ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.VectorComplexFormality
open FiniteProjectiveHomotopy
universe u v
variable {k : Type u} [Field k]

/-- A graded vector space regarded as a complex with zero differential. -/
public def zeroComplex (V : ℤ → ModuleCat.{v} k) : CochainComplex (ModuleCat.{v} k) ℤ where
  X := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

public def homologySection (C : CochainComplex (ModuleCat.{v} k) ℤ) (i : ℤ) :
    C.homology i ⟶ C.cycles i := by
  haveI : Projective (C.homology i) := ModuleCat.projective_of_categoryTheory_projective _
  exact Projective.factorThru (𝟙 _) (C.homologyπ i)

lemma homologySection_comp (C : CochainComplex (ModuleCat.{v} k) ℤ) (i : ℤ) :
    homologySection C i ≫ C.homologyπ i = 𝟙 _ := by
  have : Projective (C.homology i) := ModuleCat.projective_of_categoryTheory_projective _
  exact Projective.factorThru_comp (𝟙 _) (C.homologyπ i)

/-- Choose cycle representatives for each homology vector space. -/
public def formalityMap (C : CochainComplex (ModuleCat.{v} k) ℤ) :
    zeroComplex (fun i => C.homology i) ⟶ C where
  f i := homologySection C i ≫ C.iCycles i
  comm' i j _ := by
    change (homologySection C i ≫ C.iCycles i) ≫ C.d i j = 0 ≫ _
    rw [Category.assoc, C.iCycles_d, Limits.comp_zero, Limits.zero_comp]

lemma formality_cycles (C : CochainComplex (ModuleCat.{v} k) ℤ) (i : ℤ) :
    cyclesMap (formalityMap C) i = (zeroComplex (fun i => C.homology i)).iCycles i ≫ homologySection C i := by
  apply (cancel_mono (C.iCycles i)).mp
  erw [cyclesMap_i, Category.assoc]
  rfl

lemma formality_homology (C : CochainComplex (ModuleCat.{v} k) ℤ) (i : ℤ) :
    (zeroComplex (fun i => C.homology i)).homologyπ i ≫ homologyMap (formalityMap C) i =
      (zeroComplex (fun i => C.homology i)).iCycles i := by
  erw [homologyπ_naturality, formality_cycles, Category.assoc, homologySection_comp]
  exact Category.comp_id _

public instance formalityMapQuasiIso (C : CochainComplex (ModuleCat.{v} k) ℤ) :
    QuasiIso (formalityMap C) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := (zeroComplex (fun i => C.homology i)).isIso_homologyπ (i-1) i (by simp) rfl
  apply (isIso_comp_left_iff ((zeroComplex (fun i => C.homology i)).homologyπ i)
    (homologyMap (formalityMap C) i)).mp
  erw [formality_homology C i]
  exact (zeroComplex (fun i => C.homology i)).isIso_iCycles i (i+1) (by simp) rfl

lemma homology_finite (C : CochainComplex (ModuleCat.{v} k) ℤ) (i : ℤ)
    [Module.Finite k (C.X i)] : Module.Finite k (C.homology i) := by
  have : Module.Finite k (C.cycles i) := Module.Finite.of_injective (C.iCycles i).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact Module.Finite.of_surjective (C.homologyπ i).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

lemma zeroHomology_property (C : CochainComplex (ModuleCat.{v} k) ℤ) (hC : ComplexProperty k C) :
    ComplexProperty k (zeroComplex (fun i => C.homology i)) := by
  obtain ⟨⟨a,b,hb⟩,hf⟩ := hC
  constructor
  · exact ⟨a,b,fun i hi => (HomologicalComplex.ExactAt.of_isZero (hb i hi)).isZero_homology⟩
  · intro i
    have := (hf i).1
    exact ⟨homology_finite C i, ModuleCat.projective_of_categoryTheory_projective _⟩

/-- The bounded homology representative has the same finite support and finite terms. -/
public def zeroHomologyK (T : K.{u,v} k) : K.{u,v} k :=
  ⟨(HomotopyCategory.quotient _ _).obj (zeroComplex (fun i => T.obj.as.homology i)),
    zeroHomology_property T.obj.as T.property⟩

/-- Every bounded complex of vector spaces is isomorphic to its homology with zero differential. -/
public def formalityIso (T : K.{u,v} k) : zeroHomologyK T ≅ T := by
  let C := T.obj.as
  let H := zeroComplex (fun i => C.homology i)
  let e : (derivedEmbedding k).obj (zeroHomologyK T) ≅ (derivedEmbedding k).obj T :=
    (DerivedCategory.quotientCompQhIso _).app H ≪≫
      asIso (DerivedCategory.Q.map (formalityMap C)) ≪≫
      ((DerivedCategory.quotientCompQhIso _).app C).symm
  exact (derivedEmbedding k).preimageIso e
end LittleFinitistic.VectorComplexFormality

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.HomotopyVertexEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.QuadraticEncoding
open BalancedTensor FiniteProjectiveHomotopy
universe u v
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

public abbrev liftedY := ULift.{u} Y

public def liftedVertexEquiv (i : Fin 3) :
    (tensorFunctor k (B P) X.Evaluation).obj (vertexModule P i) ≃ₗ[k] ULift.{u} Y :=
  (evaluationVertexEquiv X i).trans ULift.moduleEquiv.symm

public def actionArrow (h : Fin (d+1)) : ModuleCat.of k (ULift.{u} Y) ⟶ ModuleCat.of k (ULift.{u} Y) :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    ((Fin.cases (motive := fun _ => Module.End k Y) 1 X.generator h).comp
      ULift.moduleEquiv.toLinearMap))

lemma tensor_arrow01_square (h : Fin (d+1)) :
    (tensorFunctor k (B P) X.Evaluation).map (arrowModule01 P h) ≫
      (liftedVertexEquiv X 1).toModuleIso.hom =
    (liftedVertexEquiv X 0).toModuleIso.hom ≫ actionArrow X h := by
  ext z
  have h := evaluation_arrow01 X h (evaluationVertexEquiv X 0 z)
  simpa [liftedVertexEquiv, actionArrow] using h

lemma tensor_arrow12_square (h : Fin (d+1)) :
    (tensorFunctor k (B P) X.Evaluation).map (arrowModule12 P h) ≫
      (liftedVertexEquiv X 2).toModuleIso.hom =
    (liftedVertexEquiv X 1).toModuleIso.hom ≫ actionArrow X h := by
  ext z
  have h := evaluation_arrow12 X h (evaluationVertexEquiv X 1 z)
  simpa [liftedVertexEquiv, actionArrow] using h

public abbrev vectorStalk := HomotopyCategory.singleFunctor (ModuleCat.{max u v} k) 0

/-- Evaluation of each concrete degree-zero vertex object is the stalk complex Y. -/
public def homotopyVertexIso (i : Fin 3) :
    (boundedEvaluation X).obj (vertexK P i) ≅ (vectorStalk (k := k)).obj (ModuleCat.of k (ULift.{u} Y)) :=
  (HomotopyCategory.quotient _ _).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex
      (tensorFunctor k (B P) X.Evaluation) (.up ℤ) (0 : ℤ)).app (vertexModule P i)) ≪≫
  (vectorStalk (k := k)).mapIso (liftedVertexEquiv X i).toModuleIso

lemma homotopy_arrow01_square (h : Fin (d+1)) :
    (boundedEvaluation X).map (arrowK01 P h) ≫ (homotopyVertexIso X 1).hom =
    (homotopyVertexIso X 0).hom ≫ (vectorStalk (k := k)).map (actionArrow X h) := by
  change (homotopyEvaluation k (B P) X.Evaluation).map
    ((inclusion (B P)ᵐᵒᵖ).map (arrowK01 P h)) ≫ _ = _
  unfold arrowK01
  erw [Functor.map_preimage]
  change ((tensorFunctor k (B P) X.Evaluation).mapHomotopyCategory (.up ℤ)).map
    ((HomotopyCategory.quotient _ _).map ((degreeZero P).map (arrowModule01 P h))) ≫
    ((HomotopyCategory.quotient _ _).map
      ((HomologicalComplex.singleMapHomologicalComplex
        (tensorFunctor k (B P) X.Evaluation) (.up ℤ) (0 : ℤ)).hom.app (vertexModule P 1)) ≫
      (HomotopyCategory.quotient _ _).map
        ((HomologicalComplex.single (ModuleCat.{max u v} k) (.up ℤ) (0 : ℤ)).map (liftedVertexEquiv X 1).toModuleIso.hom)) =
    ((HomotopyCategory.quotient _ _).map
      ((HomologicalComplex.singleMapHomologicalComplex
        (tensorFunctor k (B P) X.Evaluation) (.up ℤ) (0 : ℤ)).hom.app (vertexModule P 0)) ≫
      (HomotopyCategory.quotient _ _).map
        ((HomologicalComplex.single (ModuleCat.{max u v} k) (.up ℤ) (0 : ℤ)).map (liftedVertexEquiv X 0).toModuleIso.hom)) ≫
    (HomotopyCategory.quotient _ _).map
      ((HomologicalComplex.single (ModuleCat.{max u v} k) (.up ℤ) (0 : ℤ)).map (actionArrow X h))
  simp only [Functor.mapHomotopyCategory_map]
  have hn := (HomologicalComplex.singleMapHomologicalComplex
    (tensorFunctor k (B P) X.Evaluation) (.up ℤ) (0 : ℤ)).hom.naturality (arrowModule01 P h)
  have hm := congrArg (fun f => (HomologicalComplex.single (ModuleCat.{max u v} k) (.up ℤ) (0 : ℤ)).map f)
    (tensor_arrow01_square X h)
  simp only [Functor.map_comp] at hm
  have hc := (congrArg (fun f => f ≫
    (HomologicalComplex.single (ModuleCat.{max u v} k) (.up ℤ) (0 : ℤ)).map
      (liftedVertexEquiv X 1).toModuleIso.hom) hn).trans (by
        simpa only [Category.assoc, Functor.comp_map, degreeZero] using congrArg (fun f =>
          (HomologicalComplex.singleMapHomologicalComplex
            (tensorFunctor k (B P) X.Evaluation) (.up ℤ) (0 : ℤ)).hom.app (vertexModule P 0) ≫ f) hm)
  have hq := congrArg (fun f => (HomotopyCategory.quotient (ModuleCat.{max u v} k) (.up ℤ)).map f) hc
  simp only [Functor.map_comp, Category.assoc, Functor.comp_map, degreeZero] at hq
  exact hq

lemma homotopy_arrow12_square (h : Fin (d+1)) :
    (boundedEvaluation X).map (arrowK12 P h) ≫ (homotopyVertexIso X 2).hom =
    (homotopyVertexIso X 1).hom ≫ (vectorStalk (k := k)).map (actionArrow X h) := by
  change (homotopyEvaluation k (B P) X.Evaluation).map
    ((inclusion (B P)ᵐᵒᵖ).map (arrowK12 P h)) ≫ _ = _
  unfold arrowK12
  erw [Functor.map_preimage]
  change ((tensorFunctor k (B P) X.Evaluation).mapHomotopyCategory (.up ℤ)).map
    ((HomotopyCategory.quotient _ _).map ((degreeZero P).map (arrowModule12 P h))) ≫
    ((HomotopyCategory.quotient _ _).map
      ((HomologicalComplex.singleMapHomologicalComplex
        (tensorFunctor k (B P) X.Evaluation) (.up ℤ) (0 : ℤ)).hom.app (vertexModule P 2)) ≫
      (HomotopyCategory.quotient _ _).map
        ((HomologicalComplex.single (ModuleCat.{max u v} k) (.up ℤ) (0 : ℤ)).map (liftedVertexEquiv X 2).toModuleIso.hom)) =
    ((HomotopyCategory.quotient _ _).map
      ((HomologicalComplex.singleMapHomologicalComplex
        (tensorFunctor k (B P) X.Evaluation) (.up ℤ) (0 : ℤ)).hom.app (vertexModule P 1)) ≫
      (HomotopyCategory.quotient _ _).map
        ((HomologicalComplex.single (ModuleCat.{max u v} k) (.up ℤ) (0 : ℤ)).map (liftedVertexEquiv X 1).toModuleIso.hom)) ≫
    (HomotopyCategory.quotient _ _).map
      ((HomologicalComplex.single (ModuleCat.{max u v} k) (.up ℤ) (0 : ℤ)).map (actionArrow X h))
  simp only [Functor.mapHomotopyCategory_map]
  have hn := (HomologicalComplex.singleMapHomologicalComplex
    (tensorFunctor k (B P) X.Evaluation) (.up ℤ) (0 : ℤ)).hom.naturality (arrowModule12 P h)
  have hm := congrArg (fun f => (HomologicalComplex.single (ModuleCat.{max u v} k) (.up ℤ) (0 : ℤ)).map f)
    (tensor_arrow12_square X h)
  simp only [Functor.map_comp] at hm
  have hc := (congrArg (fun f => f ≫
    (HomologicalComplex.single (ModuleCat.{max u v} k) (.up ℤ) (0 : ℤ)).map
      (liftedVertexEquiv X 2).toModuleIso.hom) hn).trans (by
        simpa only [Category.assoc, Functor.comp_map, degreeZero] using congrArg (fun f =>
          (HomologicalComplex.singleMapHomologicalComplex
            (tensorFunctor k (B P) X.Evaluation) (.up ℤ) (0 : ℤ)).hom.app (vertexModule P 1) ≫ f) hm)
  have hq := congrArg (fun f => (HomotopyCategory.quotient (ModuleCat.{max u v} k) (.up ℤ)).map f) hc
  simp only [Functor.map_comp, Category.assoc, Functor.comp_map, degreeZero] at hq
  exact hq
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.NormalizedQuotientAction ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.QuadraticEncoding
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

lemma quotient_arrow12 (h : Fin d) :
    arrowQ12 P h.succ = inv (arrowQ01 P 0) ≫ arrowQ01 P h.succ ≫ arrowQ12 P 0 := by
  have h := congrArg (fun f => inv (arrowQ01 P 0) ≫ f) (quotient_commutation P h)
  simpa using h

/-- Divide each homogenized path by s's on the target side. -/
public def normalizePath : (vertexQ P 0 ⟶ vertexQ P 2) →ₗ[k] End (vertexQ P 0) where
  toFun f := f ≫ inv (arrowQ12 P 0) ≫ inv (arrowQ01 P 0)
  map_add' f g := by simp [Preadditive.add_comp]
  map_smul' c f := by simp [Linear.smul_comp]

lemma normalizePath_quadratic (h l : Fin d) :
    normalizePath P (arrowQ01 P l.succ ≫ arrowQ12 P h.succ) =
      normalizedGenerator P h * normalizedGenerator P l := by
  change (arrowQ01 P l.succ ≫ arrowQ12 P h.succ) ≫ inv (arrowQ12 P 0) ≫ inv (arrowQ01 P 0) =
    (arrowQ01 P l.succ ≫ inv (arrowQ01 P 0)) ≫ (arrowQ01 P h.succ ≫ inv (arrowQ01 P 0))
  rw [quotient_arrow12]
  simp [Category.assoc]

lemma normalizePath_linear (h : Fin d) :
    normalizePath P (arrowQ01 P h.succ ≫ arrowQ12 P 0) = normalizedGenerator P h := by
  change (arrowQ01 P h.succ ≫ arrowQ12 P 0) ≫ inv (arrowQ12 P 0) ≫ inv (arrowQ01 P 0) = _
  simp [Category.assoc,normalizedGenerator]

lemma normalizePath_constant :
    normalizePath P (arrowQ01 P 0 ≫ arrowQ12 P 0) = (1 : End (vertexQ P 0)) := by
  change (arrowQ01 P 0 ≫ arrowQ12 P 0) ≫ inv (arrowQ12 P 0) ≫ inv (arrowQ01 P 0) = 𝟙 _
  simp [Category.assoc]

/-- The original, inhomogeneous relations hold on L in the actual quotient. -/
theorem normalizedGenerator_satisfies : P.Satisfies (normalizedGenerator P) := by
  intro j
  have h := congrArg (normalizePath P) (quotient_homogenized P j)
  simpa only [map_add,map_sum,map_smul,map_zero,normalizePath_quadratic,
    normalizePath_linear,normalizePath_constant] using h
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.PresentedQuotientAction ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.QuadraticEncoding
universe u v
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

/-- The literal inhomogeneous relation polynomial. -/
public def relationPolynomial (j : Fin t) : FreeAlgebra k (Fin d) :=
  (∑ h, ∑ l, P.quadratic j h l • (FreeAlgebra.ι k h * FreeAlgebra.ι k l)) +
  (∑ h, P.linear j h • FreeAlgebra.ι k h) + P.constant j • 1

public def presentationRelation (a b : FreeAlgebra k (Fin d)) : Prop :=
  ∃ j, a = relationPolynomial P j ∧ b = 0

/-- The algebra with exactly the displayed finite quadratic presentation. -/
public abbrev PresentedAlgebra := RingQuot (presentationRelation P)
public def presentedGenerator (h : Fin d) : PresentedAlgebra P :=
  RingQuot.mkAlgHom k (presentationRelation P) (FreeAlgebra.ι k h)

theorem presentedGenerator_satisfies : P.Satisfies (presentedGenerator P) := by
  intro j
  have h := RingQuot.mkAlgHom_rel k (s := presentationRelation P) ⟨j,rfl,rfl⟩
  simpa only [relationPolynomial,map_add,map_sum,map_smul,map_mul,map_one,map_zero,
    presentedGenerator] using h

variable {A : Type v} [Ring A] [Algebra k A]

/-- Descent through the actual presentation, with every relation checked. -/
public def presentationLift (x : Fin d → A) (hx : P.Satisfies x) : PresentedAlgebra P →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k x, by
    rintro a b ⟨j,rfl,rfl⟩
    simpa only [relationPolynomial,map_add,map_sum,map_smul,map_mul,map_one,map_zero,
      FreeAlgebra.lift_ι_apply] using hx j⟩

@[simp] theorem presentationLift_generator (x : Fin d → A) (hx : P.Satisfies x) (h : Fin d) :
    presentationLift P x hx (presentedGenerator P h) = x h := by
  simp [presentationLift,presentedGenerator,RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The manuscript's quotient action for its displayed presentation. -/
public def quotientAction : PresentedAlgebra P →ₐ[k] End (vertexQ P 0) :=
  presentationLift P (normalizedGenerator P) (normalizedGenerator_satisfies P)

@[simp] theorem quotientAction_generator (h : Fin d) :
    quotientAction P (presentedGenerator P h) = normalizedGenerator P h :=
  presentationLift_generator _ _ _ _

/-- Transport the action along a genuine presentation isomorphism for R. -/
public def quotientActionOfPresentation (e : PresentedAlgebra P ≃ₐ[k] A) :
    A →ₐ[k] End (vertexQ P 0) := (quotientAction P).comp e.symm.toAlgHom

@[simp] theorem quotientActionOfPresentation_generator (e : PresentedAlgebra P ≃ₐ[k] A)
    (h : Fin d) : quotientActionOfPresentation P e (e (presentedGenerator P h)) =
      normalizedGenerator P h := by simp [quotientActionOfPresentation]
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.QuotientActionEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.QuadraticEncoding
universe u v
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

/-- The canonical evaluation identification on each vertex of the fixed quotient. -/
public def quotientVertexIso (i : Fin 3) :
    (boundedQuotientEvaluation X).obj (vertexQ P i) ≅
      (vectorStalk (k := k)).obj (ModuleCat.of k (ULift.{u} Y)) :=
  (boundedQuotientEvaluationFactors X).app (vertexK P i) ≪≫ homotopyVertexIso X i

lemma quotient_arrow01_square (h : Fin (d+1)) :
    (boundedQuotientEvaluation X).map (arrowQ01 P h) ≫ (quotientVertexIso X 1).hom =
    (quotientVertexIso X 0).hom ≫ (vectorStalk (k := k)).map (actionArrow X h) := by
  have hn := (boundedQuotientEvaluationFactors X).hom.naturality (arrowK01 P h)
  change ((boundedDenominators P).Q ⋙ boundedQuotientEvaluation X).map (arrowK01 P h) ≫
    ((boundedQuotientEvaluationFactors X).hom.app (vertexK P 1) ≫ (homotopyVertexIso X 1).hom) =
    ((boundedQuotientEvaluationFactors X).hom.app (vertexK P 0) ≫ (homotopyVertexIso X 0).hom) ≫ _
  rw [← Category.assoc, hn, Category.assoc, homotopy_arrow01_square, ← Category.assoc]

lemma quotient_arrow12_square (h : Fin (d+1)) :
    (boundedQuotientEvaluation X).map (arrowQ12 P h) ≫ (quotientVertexIso X 2).hom =
    (quotientVertexIso X 1).hom ≫ (vectorStalk (k := k)).map (actionArrow X h) := by
  have hn := (boundedQuotientEvaluationFactors X).hom.naturality (arrowK12 P h)
  change ((boundedDenominators P).Q ⋙ boundedQuotientEvaluation X).map (arrowK12 P h) ≫
    ((boundedQuotientEvaluationFactors X).hom.app (vertexK P 2) ≫ (homotopyVertexIso X 2).hom) =
    ((boundedQuotientEvaluationFactors X).hom.app (vertexK P 1) ≫ (homotopyVertexIso X 1).hom) ≫ _
  rw [← Category.assoc, hn, Category.assoc, homotopy_arrow12_square, ← Category.assoc]

@[simp] lemma actionArrow_zero : actionArrow X 0 = 𝟙 _ := by ext y; rfl

lemma quotient_inverse_s_square :
    (boundedQuotientEvaluation X).map (inv (arrowQ01 P 0)) ≫ (quotientVertexIso X 0).hom =
      (quotientVertexIso X 1).hom := by
  apply (cancel_epi ((boundedQuotientEvaluation X).map (arrowQ01 P 0))).mp
  simp only [← Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id]
  symm
  simpa using quotient_arrow01_square X 0

/-- The normalized quotient generator evaluates to the given generator on Y. -/
theorem normalizedGenerator_evaluates (h : Fin d) :
    (boundedQuotientEvaluation X).map (normalizedGenerator P h) ≫ (quotientVertexIso X 0).hom =
      (quotientVertexIso X 0).hom ≫ (vectorStalk (k := k)).map (actionArrow X h.succ) := by
  simp only [normalizedGenerator, Functor.map_comp, Category.assoc]
  rw [quotient_inverse_s_square, quotient_arrow01_square]
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.EvaluationLinear ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic
open BalancedTensor FiniteProjectiveHomotopy
universe u v w z
namespace BalancedTensor
variable (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A]
variable (N : Type z) [AddCommGroup N] [Module k N] [Module A N]

public instance tensorFunctorLinear : (tensorFunctor.{u,v,w,z} k A N).Linear k where
  map_smul {M M'} f c := by
    apply ModuleCat.hom_ext
    apply BalancedTensor.ext
    intro m n
    exact LinearMap.congr_fun ((mk k A (ScalarModule k A M') N).map_smul c (f.hom m)) n

public instance homotopyEvaluationLinear : (homotopyEvaluation.{u,v,w,z} k A N).Linear k :=
  inferInstanceAs (((tensorFunctor.{u,v,w,z} k A N).mapHomotopyCategory (.up ℤ)).Linear k)
end BalancedTensor
namespace QuadraticEncoding
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

public instance boundedEvaluationLinear : (boundedEvaluation X).Linear k :=
  inferInstanceAs ((inclusion (B P)ᵐᵒᵖ ⋙ homotopyEvaluation k (B P) X.Evaluation).Linear k)

public instance boundedQuotientEvaluationLinear : (boundedQuotientEvaluation X).Linear k :=
  (Localization.functor_linear_iff (boundedDenominators P).Q (boundedDenominators P) k
    (boundedEvaluation X) (boundedQuotientEvaluation X)).mp inferInstance
end QuadraticEncoding
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.PresentedActionCompatibility ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.QuadraticEncoding
universe u v w z

section LinearFunctor
variable {k : Type u} [Field k]
variable {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
variable {D : Type z} [Category D] [Preadditive D] [Linear k D]
variable (F : C ⥤ D) [F.Additive] [F.Linear k] (L : C) {T : D} (e : F.obj L ≅ T)

/-- Evaluation of endomorphisms, expressed in a specified identification of the target. -/
public def identifiedEndHom : End L →ₐ[k] End T where
  toFun a := e.inv ≫ F.map a ≫ e.hom
  map_zero' := by simp
  map_add' a b := by
    change e.inv ≫ F.map ((a : L ⟶ L) + b) ≫ e.hom =
      (e.inv ≫ F.map a ≫ e.hom) + (e.inv ≫ F.map b ≫ e.hom)
    rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add]
  map_one' := by simp
  map_mul' a b := by simp [End.mul_def, Functor.map_comp, Category.assoc]
  commutes' c := by
    change e.inv ≫ F.map (c • 𝟙 L) ≫ e.hom = c • 𝟙 T
    simp [Linear.comp_smul, Linear.smul_comp]
end LinearFunctor

variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

/-- Canonical transport of every endomorphism of Y to its universe lift. -/
public def liftedEndHom : Module.End k Y →ₐ[k] End (ModuleCat.of k (ULift.{u} Y)) where
  toFun a := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    (a.comp ULift.moduleEquiv.toLinearMap))
  map_zero' := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; rfl
  map_add' a b := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; rfl
  map_one' := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; rfl
  map_mul' a b := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; rfl
  commutes' c := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; rfl

/-- The presented algebra acts on Y by precisely its specified generator endomorphisms. -/
public def givenAction : PresentedAlgebra P →ₐ[k] Module.End k Y :=
  presentationLift P X.generator X.relation

public def givenStalkAction : PresentedAlgebra P →ₐ[k]
    End ((vectorStalk (k := k)).obj (ModuleCat.of k (ULift.{u} Y))) :=
  (identifiedEndHom (vectorStalk (k := k)) _ (Iso.refl _)).comp
    ((liftedEndHom (k := k) (Y := Y)).comp (givenAction X))

/-- The quotient action, evaluated and identified with the stalk of Y. -/
public def evaluatedAction : PresentedAlgebra P →ₐ[k]
    End ((vectorStalk (k := k)).obj (ModuleCat.of k (ULift.{u} Y))) :=
  (identifiedEndHom (boundedQuotientEvaluation X) (vertexQ P 0) (quotientVertexIso X 0)).comp
    (quotientAction P)

lemma evaluatedAction_generator (h : Fin d) :
    evaluatedAction X (presentedGenerator P h) =
      givenStalkAction X (presentedGenerator P h) := by
  change (quotientVertexIso X 0).inv ≫
    (boundedQuotientEvaluation X).map (quotientAction P (presentedGenerator P h)) ≫
      (quotientVertexIso X 0).hom = _
  rw [quotientAction_generator, normalizedGenerator_evaluates]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  change (vectorStalk (k := k)).map ((liftedEndHom (k := k) (Y := Y)) (X.generator h)) =
    𝟙 _ ≫ (vectorStalk (k := k)).map ((liftedEndHom (k := k) (Y := Y))
      (givenAction X (presentedGenerator P h))) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  rw [show givenAction X (presentedGenerator P h) = X.generator h from
    presentationLift_generator P X.generator X.relation h]

/-- Section 3, lines 167–168: the entire quotient action evaluates to the given action. -/
theorem quotientAction_evaluates : evaluatedAction X = givenStalkAction X := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext h
  exact evaluatedAction_generator X h
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.ModuleActionCompatibility ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.QuadraticEncoding
universe u v w
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

theorem quotientAction_square (r : PresentedAlgebra P) :
    (boundedQuotientEvaluation X).map (quotientAction P r) ≫ (quotientVertexIso X 0).hom =
      (quotientVertexIso X 0).hom ≫ (vectorStalk (k := k)).map
        (liftedEndHom (givenAction X r)) := by
  have h := congrArg (fun f => (quotientVertexIso X 0).hom ≫ f)
    (AlgHom.congr_fun (quotientAction_evaluates X) r)
  change (quotientVertexIso X 0).hom ≫ ((quotientVertexIso X 0).inv ≫
    (boundedQuotientEvaluation X).map (quotientAction P r) ≫ (quotientVertexIso X 0).hom) =
    (quotientVertexIso X 0).hom ≫ (𝟙 _ ≫ (vectorStalk (k := k)).map
      (liftedEndHom (givenAction X r)) ≫ 𝟙 _) at h
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id] using h

variable {R : Type w} [Ring R] [Algebra k R]
variable (e : PresentedAlgebra P ≃ₐ[k] R)

public def presentationRepresentation [Module R Y] [IsScalarTower k R Y] : Representation P Y :=
  Representation.ofAction (presentedGenerator P) (presentedGenerator_satisfies P)
    ((Algebra.lsmul k k Y).comp e.toAlgHom)

lemma presentationRepresentation_givenAction [Module R Y] [IsScalarTower k R Y] :
    givenAction (presentationRepresentation (Y := Y) e) =
      (Algebra.lsmul k k Y).comp e.toAlgHom := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext h
  exact presentationLift_generator P _ _ h

/-- For a genuinely presented algebra R, every element of theta evaluates to its R-module action. -/
theorem module_quotientAction_square [Module R Y] [IsScalarTower k R Y] (r : R) :
    (boundedQuotientEvaluation (presentationRepresentation (Y := Y) e)).map
      (quotientActionOfPresentation P e r) ≫
        (quotientVertexIso (presentationRepresentation (Y := Y) e) 0).hom =
    (quotientVertexIso (presentationRepresentation (Y := Y) e) 0).hom ≫
      (vectorStalk (k := k)).map (liftedEndHom ((Algebra.lsmul k k Y) r)) := by
  have h := quotientAction_square (presentationRepresentation (Y := Y) e) (e.symm r)
  rw [presentationRepresentation_givenAction] at h
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
    quotientActionOfPresentation] using h
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.KaroubiEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Idempotents
namespace LittleFinitistic.QuadraticEncoding
universe u v w
section General
variable {C : Type u} [Category.{v} C]

/-- An actual splitting realizes the corresponding formal Karoubi object. -/
public def splitKaroubiIso {A I : C} (p : A ⟶ A) (hp : p ≫ p = p)
    (π : A ⟶ I) (ι : I ⟶ A) (hπι : π ≫ ι = p) (hιπ : ι ≫ π = 𝟙 I) :
    (⟨A,p,hp⟩ : Karoubi C) ≅ (toKaroubi C).obj I where
  hom := ⟨π, by simp only [toKaroubi_obj_p]; rw [← hπι]; simp [Category.assoc,hιπ]⟩
  inv := ⟨ι, by simp only [toKaroubi_obj_p]; rw [← hπι]; simp [← Category.assoc,hιπ]⟩
  hom_inv_id := by ext; exact hπι
  inv_hom_id := by ext; exact hιπ

/-- An isomorphism commuting with idempotents identifies their formal summands. -/
public def transportKaroubiIso (A B : Karoubi C) (e : A.X ≅ B.X)
    (h : A.p ≫ e.hom = e.hom ≫ B.p) : A ≅ B where
  hom := ⟨A.p ≫ e.hom, by
    simp only [← Category.assoc, A.idem]
    rw [h, Category.assoc, B.idem]⟩
  inv := ⟨e.inv ≫ A.p, by
    have hi : B.p ≫ e.inv = e.inv ≫ A.p := by
      apply (cancel_mono e.hom).mp
      simpa [Category.assoc] using congrArg (fun f => e.inv ≫ f) h.symm
    simp [← hi, Category.assoc]⟩
  hom_inv_id := by ext; simp [Category.assoc]
  inv_hom_id := by
    ext
    simp only [Karoubi.comp_f, Karoubi.id_f, Category.assoc]
    rw [← Category.assoc A.p A.p, A.idem, h]
    simp
end General

variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

public def karoubiEvaluation : Karoubi (BoundedQ P) ⥤
    Karoubi (HomotopyCategory (ModuleCat.{max u v} k) (.up ℤ)) :=
  (functorExtension₂ _ _).obj (boundedQuotientEvaluation X)

public def quotientSummand (r : PresentedAlgebra P) (hr : r*r=r) : Karoubi (BoundedQ P) :=
  ⟨vertexQ P 0, quotientAction P r, by
    change (quotientAction P r) * (quotientAction P r) = quotientAction P r
    rw [← map_mul, hr]⟩

public def stalkSummand (r : PresentedAlgebra P) (hr : r*r=r) :
    Karoubi (HomotopyCategory (ModuleCat.{max u v} k) (.up ℤ)) :=
  ⟨(vectorStalk (k := k)).obj (ModuleCat.of k (ULift.{u} Y)),
    givenStalkAction X r, by
      change (givenStalkAction X r) * (givenStalkAction X r) = givenStalkAction X r
      rw [← map_mul, hr]⟩

/-- The evaluated formal summand has precisely the idempotent induced by r on Y. -/
public def evaluatedSummandIso (r : PresentedAlgebra P) (hr : r*r=r) :
    (karoubiEvaluation X).obj (quotientSummand r hr) ≅ stalkSummand X r hr :=
  transportKaroubiIso _ _ (quotientVertexIso X 0) (by
    change (boundedQuotientEvaluation X).map (quotientAction P r) ≫
      (quotientVertexIso X 0).hom = (quotientVertexIso X 0).hom ≫
        (𝟙 _ ≫ (vectorStalk (k := k)).map (liftedEndHom (givenAction X r)) ≫ 𝟙 _)
    simpa using quotientAction_square X r)
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.FiniteEvaluationTarget ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.QuadraticEncoding
open FiniteProjectiveHomotopy ThickEvaluation
universe u v
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
variable (X : Representation P Y)

/-- The concrete bounded homotopy category of finite-dimensional vector spaces. -/
public abbrev FiniteVectorHomotopy := K.{u,max u v} k

theorem finiteEvaluation_property (T : BoundedK P) :
    objects k ((boundedEvaluation X).obj T) := by
  obtain ⟨hb,hf⟩ := boundedEvaluation_finite X T
  refine ⟨hb,fun i => ⟨hf i,?_⟩⟩
  exact ModuleCat.projective_of_categoryTheory_projective _

/-- Evaluation with bounded finite-dimensional vector-space complexes as its actual target. -/
public def finiteEvaluation : BoundedK P ⥤ FiniteVectorHomotopy.{u,v} (k := k) :=
  (objects k).lift (boundedEvaluation X) (finiteEvaluation_property X)

public instance finiteEvaluationAdditive : (finiteEvaluation X).Additive := by
  dsimp [finiteEvaluation]
  infer_instance
public instance finiteEvaluationShift : (finiteEvaluation X).CommShift ℤ := by
  dsimp [finiteEvaluation]
  infer_instance
public instance finiteEvaluationTriangulated : (finiteEvaluation X).IsTriangulated := by
  dsimp [finiteEvaluation]
  infer_instance

lemma finiteEvaluation_kills_generators : ∀ T, boundedConeGenerators P T →
    IsZero ((finiteEvaluation X).obj T) := by
  intro T hT
  apply IsZero.of_full_of_faithful_of_isZero (inclusion k)
  exact boundedEvaluation_kills_generators X T hT

/-- The fixed quotient Q evaluates directly into bounded finite-dimensional complexes. -/
public def finiteQuotientEvaluation : BoundedQ P ⥤ FiniteVectorHomotopy.{u,v} (k := k) :=
  quotientEvaluation (boundedConeGenerators P) (finiteEvaluation X)
    (finiteEvaluation_kills_generators X)

public def finiteQuotientEvaluationFactors :
    (boundedDenominators P).Q ⋙ finiteQuotientEvaluation X ≅ finiteEvaluation X :=
  quotientEvaluationFactors (boundedConeGenerators P) (finiteEvaluation X)
    (finiteEvaluation_kills_generators X)
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.FiniteDerivedEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.QuadraticEncoding
open FiniteProjectiveHomotopy
universe u v
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
variable (X : Representation P Y)

public instance finiteQuotientEvaluationAdditive : (finiteQuotientEvaluation X).Additive := by
  rw [Localization.functor_additive_iff (boundedDenominators P).Q (boundedDenominators P)]
  exact Functor.additive_of_iso (finiteQuotientEvaluationFactors X).symm

public instance finiteQuotientEvaluationLifting : Localization.Lifting
    (boundedDenominators P).Q (boundedDenominators P)
    (finiteEvaluation X) (finiteQuotientEvaluation X) :=
  ⟨finiteQuotientEvaluationFactors X⟩

public instance finiteQuotientEvaluationShift : (finiteQuotientEvaluation X).CommShift ℤ :=
  Functor.commShiftOfLocalization (boundedDenominators P).Q (boundedDenominators P) ℤ
    (finiteEvaluation X) (finiteQuotientEvaluation X)

public instance finiteQuotientEvaluationFactorsShift :
    NatTrans.CommShift (finiteQuotientEvaluationFactors X).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (Localization.Lifting.iso (boundedDenominators P).Q (boundedDenominators P)
      (finiteEvaluation X) (finiteQuotientEvaluation X)).hom ℤ)

public instance finiteQuotientEvaluationTriangulated : (finiteQuotientEvaluation X).IsTriangulated := by
  have : (boundedDenominators P).Q.mapArrow.EssSurj :=
    Localization.essSurj_mapArrow (boundedDenominators P).Q (boundedDenominators P)
  exact Functor.isTriangulated_of_precomp_iso (finiteQuotientEvaluationFactors X)

/-- The full subcategory of the canonical derived category represented by bounded
finite-dimensional complexes. Over a field all its terms are projective. -/
public abbrev FiniteVectorDerived := (derivedEmbedding.{u,max u v} k).EssImageSubcategory

public instance derivedToEssImageShift : ((derivedEmbedding.{u,max u v} k).toEssImage).CommShift ℤ := by
  dsimp [Functor.toEssImage]
  infer_instance
public instance derivedToEssImageTriangulated : ((derivedEmbedding.{u,max u v} k).toEssImage).IsTriangulated := by
  dsimp [Functor.toEssImage]
  infer_instance

public def derivedEvaluation : BoundedK P ⥤ FiniteVectorDerived.{u,v} (k := k) :=
  finiteEvaluation X ⋙ (derivedEmbedding k).toEssImage

public def derivedQuotientEvaluation : BoundedQ P ⥤ FiniteVectorDerived.{u,v} (k := k) :=
  finiteQuotientEvaluation X ⋙ (derivedEmbedding k).toEssImage

public def derivedQuotientEvaluationFactors :
    (boundedDenominators P).Q ⋙ derivedQuotientEvaluation X ≅ derivedEvaluation X :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (finiteQuotientEvaluationFactors X) (derivedEmbedding k).toEssImage

public instance derivedEvaluationShift : (derivedEvaluation X).CommShift ℤ := by
  dsimp [derivedEvaluation]
  infer_instance
public instance derivedEvaluationTriangulated : (derivedEvaluation X).IsTriangulated := by
  dsimp [derivedEvaluation]
  infer_instance
public instance derivedQuotientEvaluationShift : (derivedQuotientEvaluation X).CommShift ℤ := by
  dsimp [derivedQuotientEvaluation]
  infer_instance
public instance derivedQuotientEvaluationTriangulated :
    (derivedQuotientEvaluation X).IsTriangulated := by
  dsimp [derivedQuotientEvaluation]
  infer_instance
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.DerivedActionCompatibility ===
section
namespace OAI
noncomputable section
open CategoryTheory
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.QuadraticEncoding
open FiniteProjectiveHomotopy
universe u v
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
variable (X : Representation P Y)

public instance finiteUnderlyingLifting : Localization.Lifting
    (boundedDenominators P).Q (boundedDenominators P) (boundedEvaluation X)
    (finiteQuotientEvaluation X ⋙ inclusion k) where
  iso := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (finiteQuotientEvaluationFactors X) (inclusion k)

/-- Both constructions of evaluation through Q agree by uniqueness of localization. -/
public def finiteUnderlyingComparison : finiteQuotientEvaluation X ⋙ inclusion k ≅
    boundedQuotientEvaluation X :=
  Localization.liftNatIso (boundedDenominators P).Q (boundedDenominators P)
    (boundedEvaluation X) (boundedEvaluation X) _ _ (Iso.refl _)

/-- The existing finite derived evaluation agrees with canonical derived localization
of the explicitly computed homotopy evaluation. -/
public def derivedUnderlyingComparison :
    derivedQuotientEvaluation X ⋙ (derivedEmbedding k).essImage.ι ≅
      boundedQuotientEvaluation X ⋙ DerivedCategory.Qh :=
  Functor.isoWhiskerRight (finiteUnderlyingComparison X) DerivedCategory.Qh

public def derivedVertexIso (i : Fin 3) :
    ((derivedQuotientEvaluation X ⋙ (derivedEmbedding k).essImage.ι).obj (vertexQ P i)) ≅
      DerivedCategory.Qh.obj ((vectorStalk (k := k)).obj (ModuleCat.of k (ULift.{u} Y))) :=
  (derivedUnderlyingComparison X).app (vertexQ P i) ≪≫
    DerivedCategory.Qh.mapIso (quotientVertexIso X i)

/-- The full action square in the actual derived category, for the previously
constructed bounded finite-dimensional evaluation functor. -/
theorem derived_quotientAction_square (r : PresentedAlgebra P) :
    (derivedQuotientEvaluation X ⋙ (derivedEmbedding k).essImage.ι).map (quotientAction P r) ≫
      (derivedVertexIso X 0).hom =
    (derivedVertexIso X 0).hom ≫ DerivedCategory.Qh.map
      ((vectorStalk (k := k)).map (liftedEndHom (givenAction X r))) := by
  have hn := (derivedUnderlyingComparison X).hom.naturality (quotientAction P r)
  have hm := congrArg DerivedCategory.Qh.map (quotientAction_square X r)
  simp only [Functor.map_comp] at hm
  change _ ≫ ((derivedUnderlyingComparison X).hom.app (vertexQ P 0) ≫
    DerivedCategory.Qh.map (quotientVertexIso X 0).hom) =
    ((derivedUnderlyingComparison X).hom.app (vertexQ P 0) ≫
    DerivedCategory.Qh.map (quotientVertexIso X 0).hom) ≫ _
  rw [← Category.assoc, hn, Category.assoc]
  change (derivedUnderlyingComparison X).hom.app (vertexQ P 0) ≫
    (DerivedCategory.Qh.map ((boundedQuotientEvaluation X).map (quotientAction P r)) ≫ _) = _
  rw [hm, ← Category.assoc]
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.IdempotentImageEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Idempotents
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.QuadraticEncoding
universe u v w z
section Image
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
variable (p : Module.End k V) (hp : p*p=p)

public def imageProjection : ModuleCat.of k V ⟶ ModuleCat.of k (LinearMap.range p) :=
  ModuleCat.ofHom p.rangeRestrict

public def imageInclusion : ModuleCat.of k (LinearMap.range p) ⟶ ModuleCat.of k V :=
  ModuleCat.ofHom (LinearMap.range p).subtype

lemma image_projection_inclusion : imageProjection p ≫ imageInclusion p = ModuleCat.ofHom p := rfl
include hp in
lemma image_inclusion_projection : imageInclusion p ≫ imageProjection p = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  obtain ⟨y,hy⟩ := x.property
  change p x.val = x.val
  rw [← hy]
  exact LinearMap.congr_fun hp y

variable {D : Type w} [Category.{z} D] (F : ModuleCat.{v} k ⥤ D)

/-- A functor takes a concrete linear idempotent's formal image to the actual image module. -/
public def linearImageKaroubiIso :
    (⟨F.obj (ModuleCat.of k V), F.map (ModuleCat.ofHom p), by
      rw [← F.map_comp]
      congr 1
      exact congrArg ModuleCat.ofHom hp⟩ : Karoubi D) ≅
    (toKaroubi D).obj (F.obj (ModuleCat.of k (LinearMap.range p))) :=
  splitKaroubiIso _ _ (F.map (imageProjection p)) (F.map (imageInclusion p))
    (by rw [← F.map_comp, image_projection_inclusion])
    (by rw [← F.map_comp, image_inclusion_projection p hp, F.map_id])
end Image

variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)
variable (r : PresentedAlgebra P) (hr : r*r=r)

/-- The actual image eY, represented in the same universe as tensor evaluation. -/
public def evaluatedImage := LinearMap.range ((liftedEndHom (givenAction X r)).hom)

include hr in
lemma lifted_action_idempotent :
    (liftedEndHom (givenAction X r)).hom * (liftedEndHom (givenAction X r)).hom =
      (liftedEndHom (givenAction X r)).hom := by
  have h := congrArg (fun a => (liftedEndHom (givenAction X a)).hom) hr
  simp only [map_mul] at h
  exact h

/-- The formal evaluated summand is the stalk of the concrete image of the action. -/
public def stalkSummandImageIso : stalkSummand X r hr ≅
    (toKaroubi _).obj ((vectorStalk (k := k)).obj (ModuleCat.of k (evaluatedImage X r))) := by
  let e := linearImageKaroubiIso ((liftedEndHom (givenAction X r)).hom)
    (lifted_action_idempotent X r hr) (vectorStalk (k := k))
  dsimp [stalkSummand, givenStalkAction, identifiedEndHom, evaluatedImage] at e ⊢
  exact e

/-- Section 3: evaluation sends the formal quotient summand U to eY. -/
public def quotientSummandImageIso : (karoubiEvaluation X).obj (quotientSummand r hr) ≅
    (toKaroubi _).obj ((vectorStalk (k := k)).obj (ModuleCat.of k (evaluatedImage X r))) :=
  evaluatedSummandIso X r hr ≪≫ stalkSummandImageIso X r hr

public instance evaluatedImageFinite [FiniteDimensional k Y] : FiniteDimensional k (evaluatedImage X r) := by
  have : FiniteDimensional k (ULift.{u} Y) :=
    Module.Finite.of_injective (ULift.moduleEquiv : ULift.{u} Y ≃ₗ[k] Y).toLinearMap
      ULift.moduleEquiv.injective
  let p : Module.End k (ULift.{u} Y) := (liftedEndHom (givenAction X r)).hom
  have hp : FiniteDimensional k p.range := inferInstance
  exact hp
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.VectorIdempotentCompleteness ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents HomologicalComplex
namespace LittleFinitistic.VectorComplexFormality
open FiniteProjectiveHomotopy QuadraticEncoding
universe u v
variable {k : Type u} [Field k]

lemma zeroDifferential_homotopy_eq {C D : CochainComplex (ModuleCat.{v} k) ℤ}
    (hC : ∀ i j, C.d i j = 0) (hD : ∀ i j, D.d i j = 0) (f g : C ⟶ D)
    (h : (HomotopyCategory.quotient _ _).map f = (HomotopyCategory.quotient _ _).map g) : f=g := by
  ext i : 1
  have h' := (HomotopyCategory.homotopyOfEq f g h).comm i
  simpa [dNext, prevD, hC, hD] using h'

lemma zeroDifferential_idempotents_split (T : K.{u,v} k)
    (hT : ∀ i j, T.obj.as.d i j = 0) (p : T ⟶ T) (hp : p ≫ p=p) :
    ∃ (I : K.{u,v} k) (ι : I ⟶ T) (π : T ⟶ I), ι ≫ π = 𝟙 I ∧ π ≫ ι = p := by
  let C := T.obj.as
  let q := HomotopyCategory.quotient (ModuleCat.{v} k) (.up ℤ)
  let J := inclusion k
  obtain ⟨f,hf⟩ := q.map_surjective (J.map p)
  have hff : f ≫ f=f := zeroDifferential_homotopy_eq hT hT _ _ (by
    erw [q.map_comp, hf, ← J.map_comp, hp])
  have hi (i : ℤ) : (f.f i).hom * (f.f i).hom = (f.f i).hom := by
    exact congrArg (fun g => (g.f i).hom) hff
  let V (i : ℤ) : ModuleCat.{v} k := ModuleCat.of k (LinearMap.range (f.f i).hom)
  let D := zeroComplex V
  let inc : D ⟶ C := {
    f := fun i => imageInclusion (f.f i).hom
    comm' := fun i j _ => by simp [D, zeroComplex, hT, C] }
  let pr : C ⟶ D := {
    f := fun i => imageProjection (f.f i).hom
    comm' := fun i j _ => by simp [D, zeroComplex, hT, C] }
  have hip : inc ≫ pr = 𝟙 D := by
    ext i : 1
    exact image_inclusion_projection (f.f i).hom (hi i)
  have hpi : pr ≫ inc = f := by
    ext i : 1
    exact image_projection_inclusion (f.f i).hom
  have hD : ComplexProperty k D := by
    obtain ⟨⟨a,b,hb⟩,hfin⟩ := T.property
    constructor
    · refine ⟨a,b,fun i hi => ?_⟩
      have hm : Mono (imageInclusion (f.f i).hom) := by
        rw [ModuleCat.mono_iff_injective]
        exact Submodule.subtype_injective _
      exact @IsZero.of_mono (ModuleCat k) _ _ _ _
        (imageInclusion (f.f i).hom) hm (hb i hi)
    · intro i
      have := (hfin i).1
      refine ⟨?_,ModuleCat.projective_of_categoryTheory_projective _⟩
      exact Module.Finite.of_injective (LinearMap.range (f.f i).hom).subtype
        (Submodule.subtype_injective _)
  let I : K.{u,v} k := ⟨q.obj D,hD⟩
  refine ⟨I,J.preimage (q.map inc),J.preimage (q.map pr),?_,?_⟩
  · apply J.map_injective
    rw [J.map_comp, J.map_id]
    erw [Functor.map_preimage, Functor.map_preimage]
    exact (q.map_comp inc pr).symm.trans ((congrArg q.map hip).trans (q.map_id D))
  · apply J.map_injective
    rw [J.map_comp]
    erw [Functor.map_preimage, Functor.map_preimage]
    exact (q.map_comp pr inc).symm.trans ((congrArg q.map hpi).trans hf)

/-- Bounded finite-dimensional homotopy complexes split every idempotent. -/
public instance finiteVectorHomotopyIdempotentComplete : IsIdempotentComplete (K.{u,v} k) where
  idempotents_split T p hp := by
    let e := formalityIso T
    let p' := e.hom ≫ p ≫ e.inv
    have hp' : p' ≫ p'=p' := by
      dsimp [p']
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc p p, hp]
    have hz : ∀ i j, (zeroHomologyK T).obj.as.d i j = 0 := fun _ _ => rfl
    exact split_imp_of_iso e p' p (by simp [p',Category.assoc])
      (zeroDifferential_idempotents_split (zeroHomologyK T) hz p' hp')

/-- The actual bounded finite-dimensional derived target is idempotent complete. -/
public instance finiteVectorDerivedIdempotentComplete :
    IsIdempotentComplete (FiniteVectorDerived.{u,v} (k := k)) :=
  CategoryTheory.Idempotents.Equivalence.isIdempotentComplete (boundedDerivedEquivalence k) inferInstance
end LittleFinitistic.VectorComplexFormality

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.CompletedDerivedEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Idempotents
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.QuadraticEncoding
open FiniteProjectiveHomotopy VectorComplexFormality
universe u v w z
section General
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type w} [Category.{z} D] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]

public instance karoubiExtensionAdditive : ((functorExtension₂ C D).obj F).Additive where
  map_add := by
    intro A B f g
    apply Karoubi.Hom.ext
    exact F.map_add

variable [IsIdempotentComplete D]

public instance completedExtensionAdditive : ((functorExtension C D).obj F).Additive :=
  inferInstanceAs (((functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).Additive)

/-- The extension restricts to the original functor under the canonical embedding. -/
public def completedExtensionFactors :
    toKaroubi C ⋙ (functorExtension C D).obj F ≅ F :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F)
      (toKaroubiEquivalence D).inverse ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F (toKaroubiEquivalence D).unitIso.symm ≪≫
    Functor.rightUnitor F
/-- An explicitly split evaluated idempotent identifies the value of the completion. -/
public def completedExtensionImageIso (U : Karoubi C) (I : D)
    (π : F.obj U.X ⟶ I) (ι : I ⟶ F.obj U.X)
    (hπι : π ≫ ι = F.map U.p) (hιπ : ι ≫ π = 𝟙 I) :
    ((functorExtension C D).obj F).obj U ≅ I :=
  (toKaroubiEquivalence D).inverse.mapIso
    (splitKaroubiIso (F.map U.p) (by rw [← F.map_comp, U.idem]) π ι hπι hιπ) ≪≫
    (toKaroubiEquivalence D).unitIso.symm.app I

end General

variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
variable (X : Representation P Y)

public instance derivedEmbeddingAdditive : (derivedEmbedding.{u,max u v} k).Additive :=
  inferInstanceAs ((inclusion k ⋙ DerivedCategory.Qh).Additive)

public instance derivedToEssImageAdditive : ((derivedEmbedding.{u,max u v} k).toEssImage).Additive := by
  dsimp [Functor.toEssImage]
  infer_instance

public instance derivedQuotientEvaluationAdditive : (derivedQuotientEvaluation X).Additive := by
  dsimp [derivedQuotientEvaluation]
  infer_instance

/-- The manuscript's additive extension of evaluation to all of Kar(Q), with
values in the actual bounded finite-dimensional derived category. -/
public def completedDerivedEvaluation : Karoubi (BoundedQ P) ⥤ FiniteVectorDerived.{u,v} (k := k) :=
  (functorExtension _ _).obj (derivedQuotientEvaluation X)

public instance completedDerivedEvaluationAdditive : (completedDerivedEvaluation X).Additive :=
  completedExtensionAdditive (derivedQuotientEvaluation X)

public def completedDerivedEvaluationFactors :
    toKaroubi (BoundedQ P) ⋙ completedDerivedEvaluation X ≅ derivedQuotientEvaluation X :=
  completedExtensionFactors (derivedQuotientEvaluation X)
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.CompletedImageEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Idempotents
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.QuadraticEncoding
open FiniteProjectiveHomotopy
universe u v
private theorem sandwich_cancel {C : Type*} [Category C] {A B I : C}
    (e : A ≅ B) (p : B ⟶ I) (i : I ⟶ B) :
    ((e.hom ≫ p) ≫ (i ≫ e.inv)) ≫ e.hom = e.hom ≫ (p ≫ i) := by
  simp only [Category.assoc, e.inv_hom_id, Category.comp_id]

variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
variable (X : Representation P Y) (r : PresentedAlgebra P) (hr : r*r=r)

/-- The image vector space, as an actual bounded finite-dimensional stalk complex. -/
public def evaluatedImageK : K.{u,max u v} k :=
  ⟨(vectorStalk (k := k)).obj (ModuleCat.of k (evaluatedImage X r)),
    single_property (ModuleCat.of k (evaluatedImage X r)) 0⟩

public def evaluatedImageDerived : FiniteVectorDerived.{u,v} (k := k) :=
  (derivedEmbedding k).toEssImage.obj (evaluatedImageK X r)

public abbrev derivedTargetInclusion := (derivedEmbedding.{u,max u v} k).essImage.ι

public def derivedImageProjection :
    (derivedTargetInclusion (k := k)).obj ((derivedQuotientEvaluation X).obj (vertexQ P 0)) ⟶
    (derivedTargetInclusion (k := k)).obj (evaluatedImageDerived X r) :=
  (derivedVertexIso X 0).hom ≫ DerivedCategory.Qh.map
    ((vectorStalk (k := k)).map (imageProjection (liftedEndHom (givenAction X r)).hom))

public def derivedImageInclusion :
    (derivedTargetInclusion (k := k)).obj (evaluatedImageDerived X r) ⟶
    (derivedTargetInclusion (k := k)).obj ((derivedQuotientEvaluation X).obj (vertexQ P 0)) :=
  DerivedCategory.Qh.map
    ((vectorStalk (k := k)).map (imageInclusion (liftedEndHom (givenAction X r)).hom)) ≫
      (derivedVertexIso X 0).inv

include hr in
lemma derived_image_inclusion_projection :
    derivedImageInclusion X r ≫ derivedImageProjection X r = 𝟙 _ := by
  dsimp [derivedImageInclusion, derivedImageProjection]
  erw [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← Functor.map_comp, ← Functor.map_comp,
    image_inclusion_projection _ (lifted_action_idempotent X r hr)]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

lemma derived_image_projection_inclusion :
    derivedImageProjection X r ≫ derivedImageInclusion X r =
      (derivedQuotientEvaluation X ⋙ derivedTargetInclusion (k := k)).map (quotientAction P r) := by
  apply (cancel_mono (derivedVertexIso X 0).hom).mp
  dsimp [derivedImageProjection, derivedImageInclusion]
  erw [sandwich_cancel (derivedVertexIso X 0)
    (DerivedCategory.Qh.map ((vectorStalk (k := k)).map
      (imageProjection (liftedEndHom (givenAction X r)).hom)))
    (DerivedCategory.Qh.map ((vectorStalk (k := k)).map
      (imageInclusion (liftedEndHom (givenAction X r)).hom)))]
  erw [← Functor.map_comp, ← Functor.map_comp, image_projection_inclusion]
  exact (derived_quotientAction_square X r).symm

/-- The full completed derived evaluation takes U to the actual finite-dimensional eY stalk. -/
public def completedSummandImageIso :
    (completedDerivedEvaluation X).obj (quotientSummand r hr) ≅ evaluatedImageDerived X r :=
  completedExtensionImageIso (derivedQuotientEvaluation X) (quotientSummand r hr)
    (evaluatedImageDerived X r)
    ((derivedTargetInclusion (k := k)).preimage (derivedImageProjection X r))
    ((derivedTargetInclusion (k := k)).preimage (derivedImageInclusion X r))
    (by
      apply (derivedTargetInclusion (k := k)).map_injective
      rw [Functor.map_comp]
      erw [Functor.map_preimage, Functor.map_preimage]
      exact derived_image_projection_inclusion X r)
    (by
      apply (derivedTargetInclusion (k := k)).map_injective
      erw [Functor.map_comp, CategoryTheory.Functor.map_id]
      erw [Functor.map_preimage, Functor.map_preimage]
      exact derived_image_inclusion_projection X r hr)
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.CompletedCornerEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Idempotents
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.QuadraticEncoding
universe u v w z
section General
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type w} [Category.{z} D] [Preadditive D] [IsIdempotentComplete D]
variable (F : C ⥤ D) [F.Additive] (U : Karoubi C) (I : D)
variable (π : F.obj U.X ⟶ I) (ι : I ⟶ F.obj U.X)
variable (hπι : π ≫ ι = F.map U.p) (hιπ : ι ≫ π = 𝟙 I)

omit [Preadditive C] [Preadditive D] [F.Additive] in
theorem completedExtensionImageSquare (a : U ⟶ U) (b : I ⟶ I)
    (h : F.map a.f ≫ π = π ≫ b) :
    ((functorExtension C D).obj F).map a ≫
      (completedExtensionImageIso F U I π ι hπι hιπ).hom =
    (completedExtensionImageIso F U I π ι hπι hιπ).hom ≫ b := by
  let e := splitKaroubiIso (F.map U.p) (by rw [← F.map_comp, U.idem]) π ι hπι hιπ
  have he : ((functorExtension₂ C D).obj F).map a ≫ e.hom =
      e.hom ≫ (toKaroubi D).map b := by
    apply Karoubi.Hom.ext
    exact h
  change (toKaroubiEquivalence D).inverse.map (((functorExtension₂ C D).obj F).map a) ≫
    ((toKaroubiEquivalence D).inverse.map e.hom ≫ (toKaroubiEquivalence D).unitIso.inv.app I) =
    ((toKaroubiEquivalence D).inverse.map e.hom ≫ (toKaroubiEquivalence D).unitIso.inv.app I) ≫ b
  erw [← Category.assoc, ← Functor.map_comp, he, Functor.map_comp, Category.assoc]
  erw [(toKaroubiEquivalence D).unitIso.inv.naturality b]
  exact (Category.assoc _ _ _).symm
end General

section Image
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
variable (p a : Module.End k V) (hp : p*p=p)

public def imageCornerEnd : ModuleCat.of k (LinearMap.range p) ⟶ ModuleCat.of k (LinearMap.range p) :=
  imageInclusion p ≫ ModuleCat.ofHom a ≫ imageProjection p

include hp in
lemma image_corner_square :
    ModuleCat.ofHom (p*a*p) ≫ imageProjection p = imageProjection p ≫ imageCornerEnd p a := by
  change ((ModuleCat.ofHom p ≫ ModuleCat.ofHom a) ≫ ModuleCat.ofHom p) ≫ imageProjection p = _
  rw [← image_projection_inclusion p]
  simp only [imageCornerEnd, Category.assoc, image_inclusion_projection p hp, Category.comp_id]

include hp in
/-- When a commutes with p, the corner operator is the restriction of a to the image. -/
lemma imageCornerEnd_apply (ha : p*a=a*p) (x : LinearMap.range p) :
    ((imageCornerEnd p a) x).val = a x.val := by
  change p (a x.val) = a x.val
  have h := LinearMap.congr_fun ha x.val
  change p (a x.val) = a (p x.val) at h
  rw [h]
  obtain ⟨y,hy⟩ := x.property
  have hp' : p x.val = x.val := by rw [← hy]; exact LinearMap.congr_fun hp y
  rw [hp']
end Image

variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
variable (X : Representation P Y) (e a : PresentedAlgebra P) (he : e*e=e)

public def quotientCornerEnd : quotientSummand e he ⟶ quotientSummand e he :=
  ⟨quotientAction P (e*a*e), by
    change (quotientAction P e * quotientAction P (e*a*e)) * quotientAction P e = _
    simp only [← map_mul]
    congr 1
    simp only [← mul_assoc, he]
    rw [mul_assoc (e*a) e e, he]⟩

public def evaluatedCornerEnd : evaluatedImageDerived X e ⟶ evaluatedImageDerived X e :=
  (derivedTargetInclusion (k := k)).preimage (DerivedCategory.Qh.map
    ((vectorStalk (k := k)).map (imageCornerEnd
      (liftedEndHom (givenAction X e)).hom (liftedEndHom (givenAction X a)).hom)))

include he in
lemma derived_corner_projection_square :
    (derivedQuotientEvaluation X ⋙ derivedTargetInclusion (k := k)).map
      (quotientAction P (e*a*e)) ≫ derivedImageProjection X e =
    derivedImageProjection X e ≫ (derivedTargetInclusion (k := k)).map (evaluatedCornerEnd X e a) := by
  unfold evaluatedCornerEnd
  erw [Functor.map_preimage]
  unfold derivedImageProjection
  erw [← Category.assoc, derived_quotientAction_square, Category.assoc]
  erw [← Functor.map_comp, ← Functor.map_comp]
  have h := image_corner_square (liftedEndHom (givenAction X e)).hom
    (liftedEndHom (givenAction X a)).hom (lifted_action_idempotent X e he)
  have hc : liftedEndHom (givenAction X (e*a*e)) = ModuleCat.ofHom
      ((liftedEndHom (givenAction X e)).hom * (liftedEndHom (givenAction X a)).hom *
        (liftedEndHom (givenAction X e)).hom) := by
    simp only [map_mul]
    rfl
  erw [hc, h, Functor.map_comp, Functor.map_comp, ← Category.assoc]
  rfl

/-- The complete derived evaluation intertwines every corner endomorphism with
its concrete action on eY; this includes e alpha(r) e from Section 3. -/
theorem completed_corner_square :
    (completedDerivedEvaluation X).map (quotientCornerEnd e a he) ≫
      (completedSummandImageIso X e he).hom =
    (completedSummandImageIso X e he).hom ≫ evaluatedCornerEnd X e a := by
  apply completedExtensionImageSquare
  apply (derivedTargetInclusion (k := k)).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  erw [Functor.map_preimage]
  exact derived_corner_projection_square X e a he

omit [FiniteDimensional k Y] in
include he in
/-- For a central e and any algebra endomorphism alpha, the concrete map on eY
is the restriction of alpha(r), exactly as in the manuscript. -/
theorem central_alpha_restriction (hec : ∀ b : PresentedAlgebra P, e*b=b*e)
    (α : PresentedAlgebra P →ₐ[k] PresentedAlgebra P) (b : PresentedAlgebra P)
    (y : evaluatedImage X e) :
    ((imageCornerEnd (liftedEndHom (givenAction X e)).hom
      (liftedEndHom (givenAction X (α b))).hom) y).val =
      (liftedEndHom (givenAction X (α b))).hom y.val := by
  apply imageCornerEnd_apply _ _ (lifted_action_idempotent X e he)
  have h := congrArg (fun c => (liftedEndHom (givenAction X c)).hom) (hec (α b))
  simp only [map_mul] at h
  exact h
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.CompletedShiftEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Idempotents
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.QuadraticEncoding
universe u v w z
section General
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type w} [Category.{z} D] [Preadditive D] [IsIdempotentComplete D]
variable (F : C ⥤ D) [F.Additive]

/-- Commutation with any endofunctor extends uniquely across idempotent completion. -/
public def completedCommutationIso (S : C ⥤ C) (T : D ⥤ D) (e : S ⋙ F ≅ F ⋙ T) :
    (functorExtension₂ C C).obj S ⋙ (functorExtension C D).obj F ≅
      (functorExtension C D).obj F ⋙ T := by
  let G := (functorExtension C D).obj F
  let S' := (functorExtension₂ C C).obj S
  let h : toKaroubi C ⋙ (S' ⋙ G) ≅ toKaroubi C ⋙ (G ⋙ T) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((functorExtension₂CompWhiskeringLeftToKaroubiIso C C).app S) G ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft S (completedExtensionFactors F) ≪≫ e ≪≫
      Functor.isoWhiskerRight (completedExtensionFactors F).symm T ≪≫
      Functor.associator _ _ _
  exact (whiskeringLeftObjToKaroubiFullyFaithful (C := C) (D := D)).preimageIso h
end General

variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
variable (X : Representation P Y)

/-- This is the formal shift used by the native odd-double construction: shift
the underlying object and its idempotent. No shift coherence is assumed. -/
public def completedDerivedShiftIso (n : ℤ) :
    (functorExtension₂ (BoundedQ P) (BoundedQ P)).obj (shiftFunctor (BoundedQ P) n) ⋙
      completedDerivedEvaluation X ≅
    completedDerivedEvaluation X ⋙ shiftFunctor (FiniteVectorDerived.{u,v} (k := k)) n :=
  completedCommutationIso (derivedQuotientEvaluation X) _ _
    ((derivedQuotientEvaluation X).commShiftIso n)

/-- In particular, every formal shift of U evaluates to the same shift of eY. -/
public def completedShiftedSummandImageIso (r : PresentedAlgebra P) (hr : r*r=r) (n : ℤ) :
    (completedDerivedEvaluation X).obj
      (((functorExtension₂ (BoundedQ P) (BoundedQ P)).obj (shiftFunctor (BoundedQ P) n)).obj
        (quotientSummand r hr)) ≅ (evaluatedImageDerived X r)⟦n⟧ :=
  (completedDerivedShiftIso X n).app (quotientSummand r hr) ≪≫
    (shiftFunctor _ n).mapIso (completedSummandImageIso X r hr)
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.CompletedShiftedCornerEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Idempotents
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.QuadraticEncoding
universe u v
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
variable (X : Representation P Y) (e a : PresentedAlgebra P) (he : e*e=e)

/-- The same corner action evaluates correctly on every formal shift, including shift 3. -/
theorem completed_shifted_corner_square (n : ℤ) :
    (completedDerivedEvaluation X).map
      (((functorExtension₂ (BoundedQ P) (BoundedQ P)).obj (shiftFunctor (BoundedQ P) n)).map
        (quotientCornerEnd e a he)) ≫ (completedShiftedSummandImageIso X e he n).hom =
    (completedShiftedSummandImageIso X e he n).hom ≫ (evaluatedCornerEnd X e a)⟦n⟧' := by
  have hn := (completedDerivedShiftIso X n).hom.naturality (quotientCornerEnd e a he)
  have hm := congrArg (shiftFunctor (FiniteVectorDerived.{u,v} (k := k)) n).map
    (completed_corner_square X e a he)
  simp only [Functor.map_comp] at hm
  change _ ≫ ((completedDerivedShiftIso X n).hom.app (quotientSummand e he) ≫
    (shiftFunctor _ n).map (completedSummandImageIso X e he).hom) =
    ((completedDerivedShiftIso X n).hom.app (quotientSummand e he) ≫
    (shiftFunctor _ n).map (completedSummandImageIso X e he).hom) ≫ _
  rw [← Category.assoc]
  change (((functorExtension₂ (BoundedQ P) (BoundedQ P)).obj (shiftFunctor (BoundedQ P) n) ⋙
    completedDerivedEvaluation X).map (quotientCornerEnd e a he) ≫ _) ≫ _ = _
  rw [hn, Category.assoc]
  change _ ≫ ((shiftFunctor _ n).map ((completedDerivedEvaluation X).map (quotientCornerEnd e a he)) ≫ _) = _
  rw [hm, ← Category.assoc]
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.CompletedOddDoubleEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.QuadraticEncoding
private theorem mapBiprod_square {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Additive] [PreservesBinaryBiproducts F]
    {A B : C} {X Y : D} (a : A ⟶ A) (b : B ⟶ B) (x : X ⟶ X) (y : Y ⟶ Y)
    (e : F.obj A ≅ X) (f : F.obj B ≅ Y)
    (ha : F.map a ≫ e.hom = e.hom ≫ x) (hb : F.map b ≫ f.hom = f.hom ≫ y) :
    F.map (biprod.map a b) ≫ (F.mapBiprod A B ≪≫ biprod.mapIso e f).hom =
      (F.mapBiprod A B ≪≫ biprod.mapIso e f).hom ≫ biprod.map x y := by
  apply biprod.hom_ext
  · simp only [Iso.trans_hom, Functor.mapBiprod_hom, biprod.mapIso_hom,
      Category.assoc, biprod.map_fst, biprod.map_fst_assoc, biprod.lift_fst_assoc]
    rw [← Category.assoc, ← Functor.map_comp, biprod.map_fst, Functor.map_comp,
      Category.assoc, ha]
  · simp only [Iso.trans_hom, Functor.mapBiprod_hom, biprod.mapIso_hom,
      Category.assoc, biprod.map_snd, biprod.map_snd_assoc, biprod.lift_snd_assoc]
    rw [← Category.assoc, ← Functor.map_comp, biprod.map_snd, Functor.map_comp,
      Category.assoc, hb]

universe u v
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
variable (X : Representation P Y)
local instance : HasFiniteBiproducts (Karoubi (BoundedQ P)) := Karoubi.karoubi_hasFiniteBiproducts
local instance : HasBinaryBiproducts (Karoubi (BoundedQ P)) := hasBinaryBiproducts_of_finite_biproducts _

local instance : PreservesBinaryBiproducts (completedDerivedEvaluation X) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

/-- Evaluation of the formal odd double used in Section 3. -/
public def completedOddDoubleImageIso (r : PresentedAlgebra P) (hr : r*r=r) (n : ℤ) :
    (completedDerivedEvaluation X).obj
      (quotientSummand r hr ⊞
        ((functorExtension₂ (BoundedQ P) (BoundedQ P)).obj (shiftFunctor (BoundedQ P) n)).obj
          (quotientSummand r hr)) ≅
    evaluatedImageDerived X r ⊞ (evaluatedImageDerived X r)⟦n⟧ :=
  (completedDerivedEvaluation X).mapBiprod _ _ ≪≫
    biprod.mapIso (completedSummandImageIso X r hr) (completedShiftedSummandImageIso X r hr n)

/-- The two summands of the evaluated odd double carry exactly the original
corner action and its shift. This is the action used at each diagram vertex. -/
theorem completed_oddDouble_corner_square (e a : PresentedAlgebra P) (he : e*e=e) (n : ℤ) :
    (completedDerivedEvaluation X).map
      (biprod.map (quotientCornerEnd e a he)
        (((functorExtension₂ (BoundedQ P) (BoundedQ P)).obj (shiftFunctor (BoundedQ P) n)).map
          (quotientCornerEnd e a he))) ≫ (completedOddDoubleImageIso X e he n).hom =
    (completedOddDoubleImageIso X e he n).hom ≫
      biprod.map (evaluatedCornerEnd X e a) ((evaluatedCornerEnd X e a)⟦n⟧') := by
  exact mapBiprod_square (completedDerivedEvaluation X) _ _ _ _
    (completedSummandImageIso X e he) (completedShiftedSummandImageIso X e he n)
    (completed_corner_square X e a he) (completed_shifted_corner_square X e a he n)
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SourceModelBridge ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SourceModelBridge
open QuadraticEncoding FiniteProjectiveHomotopy
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

public abbrev forgetProj := (ProjectiveComplexes.finiteProjective (B P)).ι
public abbrev ambient : SourceVerdier.K P ⥤ HomotopyCategory (ModuleCat.{u} (B P)ᵐᵒᵖ) (.up ℤ) :=
  (BoundedHomotopy.bounded (SourceVerdier.Proj P)).ι ⋙ (forgetProj P).mapHomotopyCategory (.up ℤ)

lemma ambient_property (T : SourceVerdier.K P) : objects (B P)ᵐᵒᵖ ((ambient P).obj T) := by
  obtain ⟨a,b,ha,hb⟩ := (BoundedHomotopy.bounded_quotient_obj_iff _ _).mp T.property
  change ComplexProperty (B P)ᵐᵒᵖ (((forgetProj P).mapHomologicalComplex (.up ℤ)).obj T.obj.as)
  constructor
  · refine ⟨a,b,fun i hi => ?_⟩
    apply (forgetProj P).map_isZero
    rcases hi with hi | hi
    · exact CochainComplex.isZero_of_isStrictlyGE T.obj.as a i hi
    · exact CochainComplex.isZero_of_isStrictlyLE T.obj.as b i hi
  · intro i
    change Module.Finite (B P)ᵐᵒᵖ (T.obj.as.X i).obj ∧ Projective (T.obj.as.X i).obj
    have := (T.obj.as.X i).property.2
    exact ⟨(T.obj.as.X i).property.1,ModuleCat.projective_of_categoryTheory_projective _⟩

/-- Forgetting the projective subcategory gives actual bounded projective module complexes. -/
public def toBounded : SourceVerdier.K P ⥤ BoundedK P :=
  (objects (B P)ᵐᵒᵖ).lift (ambient P) (ambient_property P)
public instance : (toBounded P).Additive := by unfold toBounded; infer_instance
public instance : (toBounded P).Linear k where
  map_smul := by
    intro X Y f a
    apply ObjectProperty.hom_ext
    exact (ambient P).map_smul a f
public instance : (toBounded P).CommShift ℤ := by unfold toBounded; infer_instance
public instance : (toBounded P).IsTriangulated := by unfold toBounded; infer_instance

public abbrev rightStalk := HomotopyCategory.singleFunctor (ModuleCat.{u} (B P)ᵐᵒᵖ) 0

public def stalkUnderlyingIso (M : SourceVerdier.Proj P) :
    (ambient P).obj ((SourceVerdier.stalk P).obj M) ≅ (rightStalk P).obj M.obj :=
  (HomotopyCategory.quotient _ _).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex (forgetProj P) (.up ℤ) (0 : ℤ)).app M)

lemma stalkUnderlying_square {M N : SourceVerdier.Proj P} (f : M ⟶ N) :
    (ambient P).map ((SourceVerdier.stalk P).map f) ≫ (stalkUnderlyingIso P N).hom =
      (stalkUnderlyingIso P M).hom ≫ (rightStalk P).map f.hom := by
  have h := (HomologicalComplex.singleMapHomologicalComplex
    (forgetProj P) (.up ℤ) (0 : ℤ)).hom.naturality f
  have h' := congrArg (fun g => (HomotopyCategory.quotient _ _).map g) h
  change ((forgetProj P).mapHomotopyCategory (.up ℤ)).map
    ((HomotopyCategory.quotient _ _).map
      ((HomologicalComplex.single (SourceVerdier.Proj P) (.up ℤ) (0 : ℤ)).map f)) ≫ _ = _
  rw [Functor.mapHomotopyCategory_map]
  simp only [Functor.map_comp, Functor.comp_map] at h'
  exact h'


public def vertexIso (i : Fin 3) :
    (toBounded P).obj ((SourceVerdier.stalk P).obj (SourceVerdier.E P i)) ≅ vertexK P i :=
  (inclusion (B P)ᵐᵒᵖ).preimageIso
    (stalkUnderlyingIso P (SourceVerdier.E P i) ≪≫
      (rightStalk P).mapIso (SourceQuotientAction.vertexIso P i))

lemma vertex_arrow01 (a : Fin (d+1)) :
    (toBounded P).map ((SourceVerdier.stalk P).map (SourceVerdier.arrow01 P a)) ≫
      (vertexIso P 1).hom = (vertexIso P 0).hom ≫ arrowK01 P a := by
  apply (inclusion (B P)ᵐᵒᵖ).map_injective
  simp only [Functor.map_comp,vertexIso,Functor.preimageIso,Functor.map_preimage]
  change (ambient P).map ((SourceVerdier.stalk P).map (SourceVerdier.arrow01 P a)) ≫
    ((stalkUnderlyingIso P (SourceVerdier.E P 1)).hom ≫
      (rightStalk P).map (SourceQuotientAction.vertexIso P 1).hom) = _
  rw [← Category.assoc,stalkUnderlying_square,Category.assoc,← Functor.map_comp]
  have h := congrArg (fun f => f.hom ≫ (SourceQuotientAction.vertexIso P 1).hom)
    (SourceQuotientAction.nativeHom_arrow01 P a)
  dsimp [SourceQuotientAction.nativeHom] at h
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id] at h
  rw [← h,Functor.map_comp]
  unfold arrowK01
  erw [Functor.map_preimage]
  exact (Category.assoc _ _ _).symm

lemma vertex_arrow12 (a : Fin (d+1)) :
    (toBounded P).map ((SourceVerdier.stalk P).map (SourceVerdier.arrow12 P a)) ≫
      (vertexIso P 2).hom = (vertexIso P 1).hom ≫ arrowK12 P a := by
  apply (inclusion (B P)ᵐᵒᵖ).map_injective
  simp only [Functor.map_comp,vertexIso,Functor.preimageIso,Functor.map_preimage]
  change (ambient P).map ((SourceVerdier.stalk P).map (SourceVerdier.arrow12 P a)) ≫
    ((stalkUnderlyingIso P (SourceVerdier.E P 2)).hom ≫
      (rightStalk P).map (SourceQuotientAction.vertexIso P 2).hom) = _
  rw [← Category.assoc,stalkUnderlying_square,Category.assoc,← Functor.map_comp]
  have h := congrArg (fun f => f.hom ≫ (SourceQuotientAction.vertexIso P 2).hom)
    (SourceQuotientAction.nativeHom_arrow12 P a)
  dsimp [SourceQuotientAction.nativeHom] at h
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id] at h
  rw [← h,Functor.map_comp]
  unfold arrowK12
  erw [Functor.map_preimage]
  exact (Category.assoc _ _ _).symm
end LittleFinitistic.SourceModelBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.VerdierEvaluationExact ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
namespace LittleFinitistic.TwoConeVerdier.ConePair
variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C]
variable (T : ConePair C)
variable {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  [IsIso (F.map T.first.mor₁)] [IsIso (F.map T.second.mor₁)]

public instance evaluationLift : Localization.Lifting T.q T.Sigma F (T.evaluation F) := by
  unfold evaluation
  infer_instance

public instance evaluationShift : (T.evaluation F).CommShift ℤ :=
  Functor.commShiftOfLocalization T.q T.Sigma ℤ F (T.evaluation F)

public instance evaluationFacShift : NatTrans.CommShift (T.evaluation_fac F).hom ℤ :=
  NatTrans.commShift_iso_hom_of_localization T.q T.Sigma ℤ F (T.evaluation F)

/-- The actual factor through the Verdier quotient is exact. -/
public instance evaluationExact : (T.evaluation F).IsTriangulated := by
  let := Localization.essSurj_mapArrow_of_hasRightCalculusOfFractions T.q T.Sigma
  exact Functor.isTriangulated_of_precomp_iso (T.evaluation_fac F)

end LittleFinitistic.TwoConeVerdier.ConePair

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SourceEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SourceEvaluation
open QuadraticEncoding FiniteProjectiveHomotopy
universe u v
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

public def evaluation : SourceVerdier.K P ⥤ HomotopyCategory (ModuleCat.{max u v} k) (.up ℤ) :=
  SourceModelBridge.toBounded P ⋙ boundedEvaluation X
public instance : (evaluation X).Additive := by unfold evaluation; infer_instance
public instance : (evaluation X).Linear k := by unfold evaluation; infer_instance
public instance : (evaluation X).CommShift ℤ := by unfold evaluation; infer_instance
public instance : (evaluation X).IsTriangulated := by unfold evaluation; infer_instance

public def vertexIso (i : Fin 3) :
    (evaluation X).obj ((SourceVerdier.stalk P).obj (SourceVerdier.E P i)) ≅
      (vectorStalk (k := k)).obj (ModuleCat.of k (ULift.{u} Y)) :=
  (boundedEvaluation X).mapIso (SourceModelBridge.vertexIso P i) ≪≫ homotopyVertexIso X i

lemma arrow01_square (a : Fin (d+1)) :
    (evaluation X).map ((SourceVerdier.stalk P).map (SourceVerdier.arrow01 P a)) ≫
      (vertexIso X 1).hom = (vertexIso X 0).hom ≫ (vectorStalk (k := k)).map (actionArrow X a) := by
  have h := congrArg (fun f => (boundedEvaluation X).map f) (SourceModelBridge.vertex_arrow01 P a)
  simp only [Functor.map_comp] at h
  dsimp only [vertexIso,Iso.trans_hom,Functor.mapIso_hom,evaluation,Functor.comp_map]
  rw [← Category.assoc,h,Category.assoc,homotopy_arrow01_square,← Category.assoc]

lemma arrow12_square (a : Fin (d+1)) :
    (evaluation X).map ((SourceVerdier.stalk P).map (SourceVerdier.arrow12 P a)) ≫
      (vertexIso X 2).hom = (vertexIso X 1).hom ≫ (vectorStalk (k := k)).map (actionArrow X a) := by
  have h := congrArg (fun f => (boundedEvaluation X).map f) (SourceModelBridge.vertex_arrow12 P a)
  simp only [Functor.map_comp] at h
  dsimp only [vertexIso,Iso.trans_hom,Functor.mapIso_hom,evaluation,Functor.comp_map]
  rw [← Category.assoc,h,Category.assoc,homotopy_arrow12_square,← Category.assoc]

lemma actionArrow_zero : actionArrow X 0 = 𝟙 _ := by
  apply ModuleCat.hom_ext
  ext y
  rfl

public instance first_inverted : IsIso ((evaluation X).map (SourceVerdier.cones P).first.mor₁) := by
  change IsIso ((evaluation X).map (SourceVerdier.s P))
  have : IsIso ((evaluation X).map (SourceVerdier.s P) ≫ (vertexIso X 1).hom) := by
    change IsIso ((evaluation X).map ((SourceVerdier.stalk P).map (SourceVerdier.arrow01 P 0)) ≫ _)
    rw [arrow01_square,actionArrow_zero,CategoryTheory.Functor.map_id,Category.comp_id]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (vertexIso X 1).hom
public instance second_inverted : IsIso ((evaluation X).map (SourceVerdier.cones P).second.mor₁) := by
  change IsIso ((evaluation X).map (SourceVerdier.s' P))
  have : IsIso ((evaluation X).map (SourceVerdier.s' P) ≫ (vertexIso X 2).hom) := by
    change IsIso ((evaluation X).map ((SourceVerdier.stalk P).map (SourceVerdier.arrow12 P 0)) ≫ _)
    rw [arrow12_square,actionArrow_zero,CategoryTheory.Functor.map_id,Category.comp_id]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (vertexIso X 2).hom

variable [FiniteDimensional k Y]
public def finite : SourceVerdier.K P ⥤ FiniteVectorHomotopy.{u,v} (k := k) :=
  SourceModelBridge.toBounded P ⋙ finiteEvaluation X
public instance : (finite X).Additive := by unfold finite; infer_instance
public instance : (finite X).CommShift ℤ := by unfold finite; infer_instance
public instance : (finite X).IsTriangulated := by unfold finite; infer_instance
public instance finite_first : IsIso ((finite X).map (SourceVerdier.cones P).first.mor₁) := by
  have : IsIso ((inclusion k).map ((finite X).map (SourceVerdier.cones P).first.mor₁)) :=
    inferInstanceAs (IsIso ((evaluation X).map (SourceVerdier.cones P).first.mor₁))
  exact isIso_of_reflects_iso _ (inclusion k)
public instance finite_second : IsIso ((finite X).map (SourceVerdier.cones P).second.mor₁) := by
  have : IsIso ((inclusion k).map ((finite X).map (SourceVerdier.cones P).second.mor₁)) :=
    inferInstanceAs (IsIso ((evaluation X).map (SourceVerdier.cones P).second.mor₁))
  exact isIso_of_reflects_iso _ (inclusion k)

public def quotientFinite : SourceVerdier.Q P ⥤ FiniteVectorHomotopy.{u,v} (k := k) :=
  (SourceVerdier.cones P).evaluation (finite X)
public def finiteFactors : SourceVerdier.q P ⋙ quotientFinite X ≅ finite X :=
  (SourceVerdier.cones P).evaluation_fac (finite X)
public instance : (quotientFinite X).Additive := by
  rw [Localization.functor_additive_iff (SourceVerdier.q P) (SourceVerdier.Sigma P)]
  exact Functor.additive_of_iso (finiteFactors X).symm
public instance : (quotientFinite X).CommShift ℤ := by unfold quotientFinite; infer_instance
public instance : (quotientFinite X).IsTriangulated := by unfold quotientFinite; infer_instance

public def quotientHomotopy : SourceVerdier.Q P ⥤ HomotopyCategory (ModuleCat.{max u v} k) (.up ℤ) :=
  quotientFinite X ⋙ inclusion k
public instance : (quotientHomotopy X).Additive := by unfold quotientHomotopy; infer_instance

public def homotopyFactors : SourceVerdier.q P ⋙ quotientHomotopy X ≅ evaluation X :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (finiteFactors X) (inclusion k)
public instance : Localization.Lifting (SourceVerdier.q P) (SourceVerdier.Sigma P)
    (evaluation X) (quotientHomotopy X) := ⟨homotopyFactors X⟩
public instance : (quotientHomotopy X).Linear k :=
  (Localization.functor_linear_iff (SourceVerdier.q P) (SourceVerdier.Sigma P) k
    (evaluation X) (quotientHomotopy X)).mp inferInstance

public def quotientVertexIso (i : Fin 3) :
    (quotientHomotopy X).obj (SourceQuotientAction.vertex P i) ≅
      (vectorStalk (k := k)).obj (ModuleCat.of k (ULift.{u} Y)) :=
  (homotopyFactors X).app ((SourceVerdier.stalk P).obj (SourceVerdier.E P i)) ≪≫ vertexIso X i

lemma quotient_arrow01_square (a : Fin (d+1)) :
    (quotientHomotopy X).map (SourceQuotientAction.a01 P a) ≫ (quotientVertexIso X 1).hom =
      (quotientVertexIso X 0).hom ≫ (vectorStalk (k := k)).map (actionArrow X a) := by
  have h := (homotopyFactors X).hom.naturality ((SourceVerdier.stalk P).map (SourceVerdier.arrow01 P a))
  have h' : (quotientHomotopy X).map (SourceQuotientAction.a01 P a) ≫
      ((homotopyFactors X).app ((SourceVerdier.stalk P).obj (SourceVerdier.E P 1))).hom =
    ((homotopyFactors X).app ((SourceVerdier.stalk P).obj (SourceVerdier.E P 0))).hom ≫
      (evaluation X).map ((SourceVerdier.stalk P).map (SourceVerdier.arrow01 P a)) := h
  dsimp only [quotientVertexIso,Iso.trans_hom]
  rw [← Category.assoc,h',Category.assoc,arrow01_square,← Category.assoc]

public def derived : SourceVerdier.Q P ⥤ FiniteVectorDerived.{u,v} (k := k) :=
  quotientFinite X ⋙ (derivedEmbedding k).toEssImage
public instance : (derived X).Additive := by unfold derived; infer_instance
public instance : (derived X).CommShift ℤ := by unfold derived; infer_instance
public instance : (derived X).IsTriangulated := by unfold derived; infer_instance

public def derivedVertexIso (i : Fin 3) :
    (derived X ⋙ derivedTargetInclusion (k := k)).obj (SourceQuotientAction.vertex P i) ≅
      DerivedCategory.Qh.obj ((vectorStalk (k := k)).obj (ModuleCat.of k (ULift.{u} Y))) :=
  DerivedCategory.Qh.mapIso (quotientVertexIso X i)
end LittleFinitistic.SourceEvaluation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SourceActionEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SourceActionEvaluation
open QuadraticEncoding SelectionEncoding QuadraticPresentation
universe u v w
variable {k : Type u} [Field k] {R : Type w} [Ring R] [Algebra k R]
variable (E : Encoding k R)
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
  [Module R Y] [IsScalarTower k R Y]

public def representation : Representation E.relations Y :=
  LittleFinitistic.QuadraticEncoding.Representation.ofModule (generator E) (generator_relations E)

public abbrev evaluation := SourceEvaluation.quotientHomotopy (representation (Y := Y) E)
public abbrev vertexIso := SourceEvaluation.quotientVertexIso (representation (Y := Y) E)

public def given (_E : Encoding k R) : R →ₐ[k] End ((vectorStalk (k := k)).obj (ModuleCat.of k (ULift.{u} Y))) :=
  (identifiedEndHom (vectorStalk (k := k)) _ (Iso.refl _)).comp
    ((liftedEndHom (k := k) (Y := Y)).comp (Algebra.lsmul k k Y))

public def evaluated : R →ₐ[k] End ((vectorStalk (k := k)).obj (ModuleCat.of k (ULift.{u} Y))) :=
  (identifiedEndHom (evaluation (Y := Y) E) _ (vertexIso (Y := Y) E 0)).comp
    (SourceQuotientAction.theta E)

lemma theta_generator (h : Fin E.generators) :
    SourceQuotientAction.theta E (generator E h) =
      SourceQuotientAction.a01 E.relations h.succ ≫ inv (SourceQuotientAction.a01 E.relations 0) := by
  simp only [SourceQuotientAction.theta,QuotientAction.presentedAction,AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom,generator,AlgEquiv.symm_apply_apply,QuotientAction.quotientAction_generator,
    QuotientAction.normalized]

lemma generator_square (h : Fin E.generators) :
    (evaluation (Y := Y) E).map (SourceQuotientAction.theta E (generator E h)) ≫
      (vertexIso (Y := Y) E 0).hom = (vertexIso (Y := Y) E 0).hom ≫
        (vectorStalk (k := k)).map (liftedEndHom ((Algebra.lsmul k k Y) (generator E h))) := by
  rw [theta_generator]
  apply QuotientAction.normalized_evaluation (SourceQuotientAction.a01 E.relations 0)
    (fun h => SourceQuotientAction.a01 E.relations h.succ) (evaluation (Y := Y) E)
    (vertexIso (Y := Y) E 0) (vertexIso (Y := Y) E 1)
    (fun h => (vectorStalk (k := k)).map (liftedEndHom ((Algebra.lsmul k k Y) (generator E h))))
  · simpa only [SourceEvaluation.actionArrow_zero,CategoryTheory.Functor.map_id,Category.comp_id] using
      SourceEvaluation.quotient_arrow01_square (representation (Y := Y) E) 0
  · intro h
    exact SourceEvaluation.quotient_arrow01_square (representation (Y := Y) E) h.succ

lemma evaluated_generator (h : Fin E.generators) :
    evaluated (Y := Y) E (generator E h) = given (Y := Y) E (generator E h) := by
  have hh := congrArg (fun f => (vertexIso (Y := Y) E 0).inv ≫ f) (generator_square (Y := Y) E h)
  change (vertexIso (Y := Y) E 0).inv ≫
    ((evaluation (Y := Y) E).map (SourceQuotientAction.theta E (generator E h)) ≫
      (vertexIso (Y := Y) E 0).hom) = _ at hh
  dsimp [evaluated,given,identifiedEndHom]
  simpa only [Category.assoc,Iso.inv_hom_id_assoc,Category.id_comp,Category.comp_id] using hh

/-- The native theta evaluates to the entire R-action, not just its generators. -/
theorem action_evaluates : evaluated (Y := Y) E = given (Y := Y) E := by
  let q := originalMap k (Fin E.generators) (QuotientAction.polynomial E.relations)
  have h : ((evaluated (Y := Y) E).comp E.equiv.toAlgHom).comp q =
      ((given (Y := Y) E).comp E.equiv.toAlgHom).comp q := by
    apply FreeAlgebra.hom_ext
    funext a
    exact evaluated_generator E a
  apply AlgHom.ext
  intro r
  obtain ⟨f,hf⟩ := (original k (Fin E.generators) (QuotientAction.polynomial E.relations)).mkₐ_surjective
    (α := k) (E.equiv.symm r)
  have hr : E.equiv (q f) = r := by rw [show q f = E.equiv.symm r from hf]; exact E.equiv.apply_symm_apply r
  have hh := AlgHom.congr_fun h f
  simpa only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,hr] using hh

theorem action_square (r : R) :
    (evaluation (Y := Y) E).map (SourceQuotientAction.theta E r) ≫ (vertexIso (Y := Y) E 0).hom =
      (vertexIso (Y := Y) E 0).hom ≫
        (vectorStalk (k := k)).map (liftedEndHom ((Algebra.lsmul k k Y) r)) := by
  have h := congrArg (fun f => (vertexIso (Y := Y) E 0).hom ≫ f)
    (AlgHom.congr_fun (action_evaluates (Y := Y) E) r)
  dsimp [evaluated,given,identifiedEndHom] at h
  simpa only [← Category.assoc,Iso.hom_inv_id,Category.id_comp,Category.comp_id] using h


/-- Whole-action compatibility in the bounded finite-dimensional derived target. -/
theorem derived_action_square (r : R) :
    (SourceEvaluation.derived (representation (Y := Y) E) ⋙ derivedTargetInclusion (k := k)).map
      (SourceQuotientAction.theta E r) ≫
        (SourceEvaluation.derivedVertexIso (representation (Y := Y) E) 0).hom =
    (SourceEvaluation.derivedVertexIso (representation (Y := Y) E) 0).hom ≫
      DerivedCategory.Qh.map ((vectorStalk (k := k)).map (liftedEndHom ((Algebra.lsmul k k Y) r))) := by
  have h := congrArg DerivedCategory.Qh.map (action_square (Y := Y) E r)
  simp only [Functor.map_comp] at h
  exact h

end LittleFinitistic.SourceActionEvaluation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SourceImageEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Idempotents
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SourceImageEvaluation
private theorem sandwich_map_eq {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A : D} {B I : C} (e : A ≅ F.obj B)
    (p : B ⟶ I) (i : I ⟶ B) (b : B ⟶ B) (a : A ⟶ A)
    (h : p ≫ i = b) (sq : a ≫ e.hom = e.hom ≫ F.map b) :
    (e.hom ≫ F.map p) ≫ (F.map i ≫ e.inv) = a := by
  apply (cancel_mono e.hom).mp
  simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
  rw [← F.map_comp, h, sq]

open QuadraticEncoding FiniteProjectiveHomotopy
universe u v w
variable {k : Type u} [Field k] {R : Type w} [Ring R] [Algebra k R]
variable (E : SelectionEncoding.Encoding k R)
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
  [Module R Y] [IsScalarTower k R Y]

public abbrev representation := SourceActionEvaluation.representation (Y := Y) E
public abbrev evaluation := SourceEvaluation.derived (representation (Y := Y) E)
public abbrev action (r : R) : End (ModuleCat.of k (ULift.{u} Y)) :=
  liftedEndHom ((Algebra.lsmul k k Y) r)
public abbrev vertexIso := SourceEvaluation.derivedVertexIso (representation (Y := Y) E) 0

public def completed : Karoubi (SourceVerdier.Q E.relations) ⥤ FiniteVectorDerived.{u,v} (k := k) :=
  (functorExtension _ _).obj (evaluation (Y := Y) E)
public instance : (completed (Y := Y) E).Additive := completedExtensionAdditive _
public def factors : toKaroubi (SourceVerdier.Q E.relations) ⋙ completed (Y := Y) E ≅ evaluation (Y := Y) E :=
  completedExtensionFactors _

/-- Literal range of the selecting operator on the canonical universe lift of Y. -/
public abbrev imageSpace (e : R) := LinearMap.range (action (k := k) (Y := Y) e).hom

public def imageK (e : R) : K.{u,max u v} k :=
  ⟨(vectorStalk (k := k)).obj (ModuleCat.of k (imageSpace (k := k) (Y := Y) e)),
    single_property _ 0⟩
public def imageDerived (e : R) : FiniteVectorDerived.{u,v} (k := k) :=
  (derivedEmbedding k).toEssImage.obj (imageK (k := k) (Y := Y) e)

omit [FiniteDimensional k Y] in
lemma action_idem (e : R) (he : e*e=e) :
    (action (k := k) (Y := Y) e).hom * (action (k := k) (Y := Y) e).hom = (action (k := k) (Y := Y) e).hom := by
  have h := congrArg (fun r => (action (k := k) (Y := Y) r).hom) he
  simp only [action,map_mul] at h
  exact h

public abbrev U (e : R) (he : e*e=e) := FormalSummandAction.summand (SourceQuotientAction.theta E) e he

public def projection (e : R) :
    (derivedTargetInclusion (k := k)).obj ((evaluation (Y := Y) E).obj (SourceQuotientAction.vertex E.relations 0)) ⟶
      (derivedTargetInclusion (k := k)).obj (imageDerived (k := k) (Y := Y) e) :=
  (vertexIso (Y := Y) E).hom ≫ DerivedCategory.Qh.map
    ((vectorStalk (k := k)).map (imageProjection (action (k := k) (Y := Y) e).hom))
public def inclusion (e : R) :
    (derivedTargetInclusion (k := k)).obj (imageDerived (k := k) (Y := Y) e) ⟶
      (derivedTargetInclusion (k := k)).obj ((evaluation (Y := Y) E).obj (SourceQuotientAction.vertex E.relations 0)) :=
  DerivedCategory.Qh.map ((vectorStalk (k := k)).map (imageInclusion (action (k := k) (Y := Y) e).hom)) ≫
    (vertexIso (Y := Y) E).inv

lemma inclusion_projection (e : R) (he : e*e=e) :
    inclusion (Y := Y) E e ≫ projection (Y := Y) E e = 𝟙 _ := by
  dsimp only [inclusion,projection]
  erw [Category.assoc,Iso.inv_hom_id_assoc]
  erw [← Functor.map_comp,← Functor.map_comp,image_inclusion_projection _ (action_idem (k := k) (Y := Y) e he)]
  erw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rfl
lemma projection_inclusion (e : R) :
    projection (Y := Y) E e ≫ inclusion (Y := Y) E e =
      (evaluation (Y := Y) E ⋙ derivedTargetInclusion (k := k)).map (SourceQuotientAction.theta E e) := by
  exact sandwich_map_eq ((vectorStalk (k := k)) ⋙ DerivedCategory.Qh)
    (vertexIso (Y := Y) E) (imageProjection (action (k := k) (Y := Y) e).hom)
    (imageInclusion (action (k := k) (Y := Y) e).hom) (action (k := k) (Y := Y) e)
    ((evaluation (Y := Y) E ⋙ derivedTargetInclusion (k := k)).map (SourceQuotientAction.theta E e))
    (image_projection_inclusion _) (SourceActionEvaluation.derived_action_square (Y := Y) E e)

public def summandImageIso (e : R) (he : e*e=e) :
    (completed (Y := Y) E).obj (U E e he) ≅ imageDerived (k := k) (Y := Y) e :=
  completedExtensionImageIso (evaluation (Y := Y) E) (U E e he) (imageDerived (k := k) (Y := Y) e)
    ((derivedTargetInclusion (k := k)).preimage (projection (Y := Y) E e))
    ((derivedTargetInclusion (k := k)).preimage (inclusion (Y := Y) E e))
    (by
      apply (derivedTargetInclusion (k := k)).map_injective
      rw [Functor.map_comp]
      erw [Functor.map_preimage,Functor.map_preimage]
      exact projection_inclusion E e)
    (by
      apply (derivedTargetInclusion (k := k)).map_injective
      erw [Functor.map_comp,CategoryTheory.Functor.map_id]
      erw [Functor.map_preimage,Functor.map_preimage]
      exact inclusion_projection E e he)
end LittleFinitistic.SourceImageEvaluation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SourceCornerEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Idempotents
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SourceImageEvaluation
private theorem map_projection_square {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A : D} {B I : C} (e : A ≅ F.obj B)
    (p : B ⟶ I) (b : B ⟶ B) (c : I ⟶ I) (a : A ⟶ A)
    (sq : a ≫ e.hom = e.hom ≫ F.map b) (h : b ≫ p = p ≫ c) :
    a ≫ (e.hom ≫ F.map p) = (e.hom ≫ F.map p) ≫ F.map c := by
  rw [← Category.assoc, sq, Category.assoc, ← F.map_comp, h, F.map_comp, ← Category.assoc]

open QuadraticEncoding
universe u v w
variable {k : Type u} [Field k] {R : Type w} [Ring R] [Algebra k R]
variable (E : SelectionEncoding.Encoding k R)
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
  [Module R Y] [IsScalarTower k R Y]

public def corner (e a : R) (he : e*e=e) : U E e he ⟶ U E e he :=
  ⟨SourceQuotientAction.theta E (e*a*e), by
    change ((SourceQuotientAction.theta E) e * (SourceQuotientAction.theta E) (e*a*e)) *
      (SourceQuotientAction.theta E) e = _
    simp only [← map_mul]
    congr 1
    simp only [← mul_assoc,he]
    rw [mul_assoc (e*a) e e,he]⟩

public def imageCorner (e a : R) : imageDerived (k := k) (Y := Y) e ⟶ imageDerived (k := k) (Y := Y) e :=
  (derivedTargetInclusion (k := k)).preimage (DerivedCategory.Qh.map
    ((vectorStalk (k := k)).map (imageCornerEnd (action (k := k) (Y := Y) e).hom (action (k := k) (Y := Y) a).hom)))

lemma corner_projection_square (e a : R) (he : e*e=e) :
    (evaluation (Y := Y) E ⋙ derivedTargetInclusion (k := k)).map (SourceQuotientAction.theta E (e*a*e)) ≫
      projection (Y := Y) E e = projection (Y := Y) E e ≫
        (derivedTargetInclusion (k := k)).map (imageCorner (k := k) (Y := Y) e a) := by
  unfold imageCorner
  erw [Functor.map_preimage]
  have h := image_corner_square (action (k := k) (Y := Y) e).hom (action (k := k) (Y := Y) a).hom (action_idem (k := k) (Y := Y) e he)
  have hc : action (k := k) (Y := Y) (e*a*e) = ModuleCat.ofHom
      ((action (k := k) (Y := Y) e).hom * (action (k := k) (Y := Y) a).hom * (action (k := k) (Y := Y) e).hom) := by
    simp only [action,map_mul]
    rfl
  rw [← hc] at h
  exact map_projection_square ((vectorStalk (k := k)) ⋙ DerivedCategory.Qh)
    (vertexIso (Y := Y) E) (imageProjection (action (k := k) (Y := Y) e).hom)
    (action (k := k) (Y := Y) (e*a*e))
    (imageCornerEnd (action (k := k) (Y := Y) e).hom (action (k := k) (Y := Y) a).hom)
    ((evaluation (Y := Y) E ⋙ derivedTargetInclusion (k := k)).map
      (SourceQuotientAction.theta E (e*a*e)))
    (SourceActionEvaluation.derived_action_square (Y := Y) E (e*a*e)) h

theorem completed_corner_square (e a : R) (he : e*e=e) :
    (completed (Y := Y) E).map (corner E e a he) ≫ (summandImageIso (Y := Y) E e he).hom =
      (summandImageIso (Y := Y) E e he).hom ≫ imageCorner (k := k) (Y := Y) e a := by
  apply completedExtensionImageSquare
  apply (derivedTargetInclusion (k := k)).map_injective
  rw [Functor.map_comp,Functor.map_comp]
  erw [Functor.map_preimage]
  exact corner_projection_square E e a he

omit [FiniteDimensional k Y] in
/-- The central corner is exactly restriction of a, on actual vectors in eY. -/
theorem imageCorner_restriction (e a : R) (he : e*e=e) (hc : e*a=a*e)
    (x : imageSpace (k := k) (Y := Y) e) :
    ((imageCornerEnd (action (k := k) (Y := Y) e).hom (action (k := k) (Y := Y) a).hom) x).val =
      (action (k := k) (Y := Y) a).hom x.val := by
  apply imageCornerEnd_apply _ _ (action_idem (k := k) (Y := Y) e he)
  have h := congrArg (fun r => (action (k := k) (Y := Y) r).hom) hc
  simp only [action,map_mul] at h
  exact h

lemma selecting_action_eq_corner (e : R) (he : e*e=e) (hc : ∀ r : R,e*r=r*e)
    (alpha : R →ₐ[k] R) (r : R) :
    FormalSummandAction.action (SourceQuotientAction.theta E) e he hc alpha r =
      corner E e (alpha r) he := by
  apply Karoubi.Hom.ext
  exact FormalSummandAction.action_f _ _ _ _ _ _
end LittleFinitistic.SourceImageEvaluation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.BiprodEvaluationSquare ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
namespace LittleFinitistic.BiprodEvaluationSquare
universe u v w z
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {D : Type w} [Category.{z} D] [Preadditive D] [HasBinaryBiproducts D]
variable (F : C ⥤ D) [F.Additive] [PreservesBinaryBiproducts F]

/-- Transport both diagonal actions through additive evaluation and given summand isomorphisms. -/
theorem square {A B : C} {A' B' : D} (f : A ⟶ A) (g : B ⟶ B)
    (i : F.obj A ≅ A') (j : F.obj B ≅ B') (f' : A' ⟶ A') (g' : B' ⟶ B')
    (hf : F.map f ≫ i.hom = i.hom ≫ f') (hg : F.map g ≫ j.hom = j.hom ≫ g') :
    F.map (biprod.map f g) ≫ (F.mapBiprod A B ≪≫ biprod.mapIso i j).hom =
      (F.mapBiprod A B ≪≫ biprod.mapIso i j).hom ≫ biprod.map f' g' := by
  apply biprod.hom_ext
  · simp only [Iso.trans_hom,Functor.mapBiprod_hom,biprod.mapIso_hom,
      Category.assoc,biprod.map_fst,biprod.map_fst_assoc,biprod.lift_fst_assoc]
    rw [← Category.assoc,← Functor.map_comp,biprod.map_fst,Functor.map_comp,Category.assoc,hf]
  · simp only [Iso.trans_hom,Functor.mapBiprod_hom,biprod.mapIso_hom,
      Category.assoc,biprod.map_snd,biprod.map_snd_assoc,biprod.lift_snd_assoc]
    rw [← Category.assoc,← Functor.map_comp,biprod.map_snd,Functor.map_comp,Category.assoc,hg]

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
variable [Linear k C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ,(shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ,(shiftFunctor C n).Linear k]
variable {L : C} (theta : R →ₐ[k] End L) (e : R) (he : e*e=e)
  (hc : ∀ r : R,e*r=r*e) (alpha : R →ₐ[k] R)
local instance : HasFiniteBiproducts (Karoubi C) := Karoubi.karoubi_hasFiniteBiproducts
local instance : HasBinaryBiproducts (Karoubi C) := hasBinaryBiproducts_of_finite_biproducts _

omit [HasBinaryBiproducts C] in
theorem action_formula (r : R) :
    FormalSummandAction.oddDoubleAction theta e he hc alpha r =
      biprod.map (FormalSummandAction.action theta e he hc alpha r)
        ((OddDouble.formalShiftFunctor 3).map (FormalSummandAction.action theta e he hc alpha r)) := rfl
end LittleFinitistic.BiprodEvaluationSquare

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SourceOddDoubleEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SourceImageEvaluation
private theorem compose_square {C : Type*} [Category C] {A B D : C}
    (f : A ⟶ A) (g : B ⟶ B) (h : D ⟶ D) (e : A ⟶ B) (p : B ⟶ D)
    (he : f ≫ e = e ≫ g) (hp : g ≫ p = p ≫ h) :
    f ≫ (e ≫ p) = (e ≫ p) ≫ h := by
  rw [← Category.assoc, he, Category.assoc, hp, ← Category.assoc]

open QuadraticEncoding
universe u v w
variable {k : Type u} [Field k] {R : Type w} [Ring R] [Algebra k R]
variable (E : SelectionEncoding.Encoding k R)
variable {Y : Type v} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
  [Module R Y] [IsScalarTower k R Y]

/-- The additive extension respects the native formal shift. -/
public def shiftIso (n : ℤ) :
    OddDouble.formalShiftFunctor (C := SourceVerdier.Q E.relations) n ⋙ completed (Y := Y) E ≅
      completed (Y := Y) E ⋙ shiftFunctor (FiniteVectorDerived.{u,v} (k := k)) n :=
  completedCommutationIso (evaluation (Y := Y) E) _ _ ((evaluation (Y := Y) E).commShiftIso n)

public def shiftedImageIso (e : R) (he : e*e=e) (n : ℤ) :
    (completed (Y := Y) E).obj (OddDouble.formalShift (U E e he) n) ≅
      (imageDerived (k := k) (Y := Y) e)⟦n⟧ :=
  (shiftIso (Y := Y) E n).app (U E e he) ≪≫
    (shiftFunctor _ n).mapIso (summandImageIso (Y := Y) E e he)

theorem shifted_corner_square (e a : R) (he : e*e=e) (n : ℤ) :
    (completed (Y := Y) E).map ((OddDouble.formalShiftFunctor n).map (corner E e a he)) ≫
      (shiftedImageIso (Y := Y) E e he n).hom =
    (shiftedImageIso (Y := Y) E e he n).hom ≫ (imageCorner (k := k) (Y := Y) e a)⟦n⟧' := by
  have hn := (shiftIso (Y := Y) E n).hom.naturality (corner E e a he)
  have hm := congrArg (shiftFunctor (FiniteVectorDerived.{u,v} (k := k)) n).map
    (completed_corner_square (Y := Y) E e a he)
  simp only [Functor.map_comp] at hm
  exact compose_square _ _ _ _ _ hn hm

local instance : HasFiniteBiproducts (Karoubi (SourceVerdier.Q E.relations)) :=
  Karoubi.karoubi_hasFiniteBiproducts
local instance : HasBinaryBiproducts (Karoubi (SourceVerdier.Q E.relations)) :=
  hasBinaryBiproducts_of_finite_biproducts _
local instance : PreservesBinaryBiproducts (completed (Y := Y) E) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

public def oddDoubleImageIso (e : R) (he : e*e=e) :
    (completed (Y := Y) E).obj (U E e he ⊞ OddDouble.formalShift (U E e he) 3) ≅
      imageDerived (k := k) (Y := Y) e ⊞ (imageDerived (k := k) (Y := Y) e)⟦(3 : ℤ)⟧ :=
  (completed (Y := Y) E).mapBiprod _ _ ≪≫
    biprod.mapIso (summandImageIso (Y := Y) E e he) (shiftedImageIso (Y := Y) E e he 3)

theorem oddDouble_corner_square (e a : R) (he : e*e=e) :
    (completed (Y := Y) E).map
      (biprod.map (corner E e a he) ((OddDouble.formalShiftFunctor 3).map (corner E e a he))) ≫
      (oddDoubleImageIso (Y := Y) E e he).hom =
    (oddDoubleImageIso (Y := Y) E e he).hom ≫
      biprod.map (imageCorner (k := k) (Y := Y) e a) ((imageCorner (k := k) (Y := Y) e a)⟦(3 : ℤ)⟧') := by
  exact BiprodEvaluationSquare.square (completed (Y := Y) E)
    (corner E e a he) ((OddDouble.formalShiftFunctor 3).map (corner E e a he))
    (summandImageIso (Y := Y) E e he) (shiftedImageIso (Y := Y) E e he 3)
    (imageCorner (k := k) (Y := Y) e a) ((imageCorner (k := k) (Y := Y) e a)⟦(3 : ℤ)⟧')
    (completed_corner_square E e a he) (shifted_corner_square E e a he 3)

theorem oddDouble_selecting_square (e : R) (he : e*e=e) (hc : ∀ r : R,e*r=r*e)
    (alpha : R →ₐ[k] R) (r : R) :
    (completed (Y := Y) E).map
      (FormalSummandAction.oddDoubleAction (SourceQuotientAction.theta E) e he hc alpha r) ≫
      (oddDoubleImageIso (Y := Y) E e he).hom =
    (oddDoubleImageIso (Y := Y) E e he).hom ≫
      biprod.map (imageCorner (k := k) (Y := Y) e (alpha r)) ((imageCorner (k := k) (Y := Y) e (alpha r))⟦(3 : ℤ)⟧') := by
  have hc' := selecting_action_eq_corner E e he hc alpha r
  have hd := (BiprodEvaluationSquare.action_formula
    (SourceQuotientAction.theta E) e he hc alpha r).trans
      (congrArg₂ (fun f g => biprod.map f g) hc'
        (congrArg (OddDouble.formalShiftFunctor 3).map hc'))
  exact (congrArg (fun f => (completed (Y := Y) E).map f ≫
    (oddDoubleImageIso (Y := Y) E e he).hom) hd).trans
      (oddDouble_corner_square E e (alpha r) he)
end LittleFinitistic.SourceImageEvaluation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.DiagramEvaluationSquares ===
section
namespace OAI
open CategoryTheory
namespace LittleFinitistic.DiagramEvaluationSquares
universe u v
variable {C : Type u} [Category.{v} C]

/-- Compose two isomorphisms of arrow diagrams, retaining the displayed arrow. -/
theorem compose {A₀ A₁ B₀ B₁ C₀ C₁ : C}
    (f : A₀ ⟶ A₁) (g : B₀ ⟶ B₁) (h : C₀ ⟶ C₁)
    (i₀ : A₀ ≅ B₀) (i₁ : A₁ ≅ B₁) (j₀ : B₀ ≅ C₀) (j₁ : B₁ ≅ C₁)
    (hi : f ≫ i₁.hom = i₀.hom ≫ g) (hj : g ≫ j₁.hom = j₀.hom ≫ h) :
    f ≫ (i₁ ≪≫ j₁).hom = (i₀ ≪≫ j₀).hom ≫ h := by
  simp only [Iso.trans_hom]
  rw [← Category.assoc,hi,Category.assoc,hj,← Category.assoc]
end LittleFinitistic.DiagramEvaluationSquares

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedDiagramEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SelectedDiagramEvaluation
open QuadraticEncoding SelectedFixedDiagram SourceImageEvaluation
universe v
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  [Module SelectionRing Y] [IsScalarTower ℂ SelectionRing Y]

public abbrev F := SourceImageEvaluation.evaluation (Y := Y) encoding
public abbrev G := completed (Y := Y) encoding
public abbrev target := imageDerived (k := ℂ) (Y := Y) e ⊞ (imageDerived (k := ℂ) (Y := Y) e)⟦(3 : ℤ)⟧
public def targetAction (r : SelectionRing) : target (Y := Y) ⟶ target (Y := Y) :=
  biprod.map (imageCorner (k := ℂ) (Y := Y) e (alpha r)) ((imageCorner (k := ℂ) (Y := Y) e (alpha r))⟦(3 : ℤ)⟧')

/-- Evaluation of the one fixed actual V0 is precisely eY direct-sum eY[3]. -/
public def V0Iso : (F (Y := Y)).obj fixed.V0 ≅ target (Y := Y) :=
  (factors (Y := Y) encoding).symm.app fixed.V0 ≪≫
    ((G (Y := Y)).mapIso fixed.iso ≪≫ oddDoubleImageIso (Y := Y) encoding e idem)

/-- The V0 identification intertwines every selected algebra element on both summands. -/
theorem V0_action (r : SelectionRing) :
    (F (Y := Y)).map (fixed.rho r) ≫ (V0Iso (Y := Y)).hom =
      (V0Iso (Y := Y)).hom ≫ targetAction (Y := Y) r := by
  have hf := (factors (Y := Y) encoding).inv.naturality (fixed.rho r)
  have hi := congrArg (fun f => (G (Y := Y)).map f) (fixed.equivariant r)
  simp only [Functor.map_comp] at hi
  have ho := oddDouble_selecting_square (Y := Y) encoding e idem central alpha r
  exact DiagramEvaluationSquares.compose _ _ _
    ((factors (Y := Y) encoding).symm.app fixed.V0)
    ((factors (Y := Y) encoding).symm.app fixed.V0)
    ((G (Y := Y)).mapIso fixed.iso ≪≫ oddDoubleImageIso (Y := Y) encoding e idem)
    ((G (Y := Y)).mapIso fixed.iso ≪≫ oddDoubleImageIso (Y := Y) encoding e idem)
    hf (DiagramEvaluationSquares.compose _ _ _
      ((G (Y := Y)).mapIso fixed.iso) ((G (Y := Y)).mapIso fixed.iso)
      (oddDoubleImageIso (Y := Y) encoding e idem) (oddDoubleImageIso (Y := Y) encoding e idem)
      hi ho)

public abbrev sourceEvaluation := SourceEvaluation.finite
  (SourceActionEvaluation.representation (Y := Y) encoding) ⋙ (FiniteProjectiveHomotopy.derivedEmbedding ℂ).toEssImage

public def sourceFactors : SourceVerdier.q P ⋙ F (Y := Y) ≅ sourceEvaluation (Y := Y) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (SourceEvaluation.finiteFactors (SourceActionEvaluation.representation (Y := Y) encoding))
    (FiniteProjectiveHomotopy.derivedEmbedding ℂ).toEssImage

public def D0Iso : (sourceEvaluation (Y := Y)).obj fixed.D0 ≅ target (Y := Y) :=
  (sourceFactors (Y := Y)).symm.app fixed.D0 ≪≫ ((F (Y := Y)).mapIso fixed.phi0 ≪≫ V0Iso (Y := Y))
public def D1Iso : (sourceEvaluation (Y := Y)).obj fixed.D1 ≅ target (Y := Y) :=
  (sourceFactors (Y := Y)).symm.app fixed.D1 ≪≫ ((F (Y := Y)).mapIso fixed.phi1 ≪≫ V0Iso (Y := Y))
public def D2Iso : (sourceEvaluation (Y := Y)).obj fixed.D2 ≅ target (Y := Y) :=
  (sourceFactors (Y := Y)).symm.app fixed.D2 ≪≫ ((F (Y := Y)).mapIso fixed.phi2 ≪≫ V0Iso (Y := Y))

/-- Every first-family arrow of the same fixed K diagram has its selected action. -/
theorem D_arrow01 (a : Fin (encoding.generators+1)) :
    (sourceEvaluation (Y := Y)).map (fixed.f a) ≫ (D1Iso (Y := Y)).hom =
      (D0Iso (Y := Y)).hom ≫ targetAction (Y := Y)
        (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) := by
  have hn := (sourceFactors (Y := Y)).inv.naturality (fixed.f a)
  have hp := congrArg (fun f => (F (Y := Y)).map f) (fixed.arrow01 a)
  simp only [Functor.map_comp] at hp
  exact DiagramEvaluationSquares.compose _ _ _
    ((sourceFactors (Y := Y)).symm.app fixed.D0) ((sourceFactors (Y := Y)).symm.app fixed.D1)
    ((F (Y := Y)).mapIso fixed.phi0 ≪≫ V0Iso (Y := Y))
    ((F (Y := Y)).mapIso fixed.phi1 ≪≫ V0Iso (Y := Y)) hn
    (DiagramEvaluationSquares.compose _ _ _
      ((F (Y := Y)).mapIso fixed.phi0) ((F (Y := Y)).mapIso fixed.phi1)
      (V0Iso (Y := Y)) (V0Iso (Y := Y)) hp (V0_action _))

theorem D_arrow12 (a : Fin (encoding.generators+1)) :
    (sourceEvaluation (Y := Y)).map (fixed.g a) ≫ (D2Iso (Y := Y)).hom =
      (D1Iso (Y := Y)).hom ≫ targetAction (Y := Y)
        (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) := by
  have hn := (sourceFactors (Y := Y)).inv.naturality (fixed.g a)
  have hp := congrArg (fun f => (F (Y := Y)).map f) (fixed.arrow12 a)
  simp only [Functor.map_comp] at hp
  exact DiagramEvaluationSquares.compose _ _ _
    ((sourceFactors (Y := Y)).symm.app fixed.D1) ((sourceFactors (Y := Y)).symm.app fixed.D2)
    ((F (Y := Y)).mapIso fixed.phi1 ≪≫ V0Iso (Y := Y))
    ((F (Y := Y)).mapIso fixed.phi2 ≪≫ V0Iso (Y := Y)) hn
    (DiagramEvaluationSquares.compose _ _ _
      ((F (Y := Y)).mapIso fixed.phi1) ((F (Y := Y)).mapIso fixed.phi2)
      (V0Iso (Y := Y)) (V0Iso (Y := Y)) hp (V0_action _))

theorem targetAction_one : targetAction (Y := Y) (1 : SelectionRing) = 𝟙 _ := by
  apply (cancel_epi (V0Iso (Y := Y)).hom).mp
  rw [← V0_action,map_one]
  change (F (Y := Y)).map (𝟙 fixed.V0) ≫ _ = _
  rw [CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]

theorem distinguished_arrow01 :
    (sourceEvaluation (Y := Y)).map (fixed.f 0) ≫ (D1Iso (Y := Y)).hom = (D0Iso (Y := Y)).hom := by
  have h := D_arrow01 (Y := Y) 0
  simpa only [RelationBasisAction.arrow,Fin.cases_zero,targetAction_one,Category.comp_id] using h

theorem distinguished_arrow12 :
    (sourceEvaluation (Y := Y)).map (fixed.g 0) ≫ (D2Iso (Y := Y)).hom = (D1Iso (Y := Y)).hom := by
  have h := D_arrow12 (Y := Y) 0
  simpa only [RelationBasisAction.arrow,Fin.cases_zero,targetAction_one,Category.comp_id] using h

/-- The same globally chosen K diagram evaluates correctly for every finite module. -/
theorem fixed_diagram_evaluates :
    ∃ (i0 : (sourceEvaluation (Y := Y)).obj fixed.D0 ≅ target (Y := Y))
      (i1 : (sourceEvaluation (Y := Y)).obj fixed.D1 ≅ target (Y := Y))
      (i2 : (sourceEvaluation (Y := Y)).obj fixed.D2 ≅ target (Y := Y)),
      (∀ a, (sourceEvaluation (Y := Y)).map (fixed.f a) ≫ i1.hom =
        i0.hom ≫ targetAction (Y := Y) (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a)) ∧
      (∀ b, (sourceEvaluation (Y := Y)).map (fixed.g b) ≫ i2.hom =
        i1.hom ≫ targetAction (Y := Y) (RelationBasisAction.arrow (SelectionEncoding.generator encoding) b)) :=
  ⟨D0Iso,D1Iso,D2Iso,D_arrow01,D_arrow12⟩

omit [FiniteDimensional ℂ Y] in
/-- Exact vector formula for the selected action, including the alpha restriction. -/
theorem targetAction_on_image (r : SelectionRing) (y : imageSpace (k := ℂ) (Y := Y) e) :
    ((imageCornerEnd (action (k := ℂ) (Y := Y) e).hom (action (k := ℂ) (Y := Y) (alpha r)).hom) y).val =
      (action (k := ℂ) (Y := Y) (alpha r)).hom y.val :=
  imageCorner_restriction e (alpha r) idem (central (alpha r)) y
end LittleFinitistic.SelectedDiagramEvaluation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selection.FiniteQuotient ===
section
namespace OAI

open Matrix Polynomial

namespace LittleFinitistic

section ElementaryMatrices

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def transvection (i j : ι) (a : R) : Matrix ι ι R := 1 + Matrix.single i j a

theorem single_square_zero (i j : ι) (hij : i ≠ j) (a : R) :
    (Matrix.single i j a : Matrix ι ι R) * Matrix.single i j a = 0 := by
  exact Matrix.single_mul_single_of_ne a i j i (Ne.symm hij) a

theorem transvection_mul_neg (i j : ι) (hij : i ≠ j) (a : R) :
    transvection i j a * transvection i j (-a) = 1 := by
  simp only [transvection, ← Matrix.single_neg, mul_add, add_mul, mul_one, one_mul,
    mul_neg, single_square_zero i j hij]
  abel

public def transvectionUnit (i j : ι) (hij : i ≠ j) (a : R) : (Matrix ι ι R)ˣ where
  val := transvection i j a
  inv := transvection i j (-a)
  val_inv := transvection_mul_neg i j hij a
  inv_val := by simpa using transvection_mul_neg i j hij (-a)

theorem transvection_same (i j : ι) (hij : i ≠ j) (a b : R) :
    transvection i j a * transvection i j b = transvection i j (a + b) := by
  simp only [transvection, mul_add, add_mul, mul_one, one_mul,
    Matrix.single_mul_single_of_ne a i j i (Ne.symm hij) b, Matrix.single_add]
  abel

theorem nilpotent_commutator {A : Type*} [Ring A] (a b : A)
    (haa : a * a = 0) (hbb : b * b = 0) (hba : b * a = 0) :
    (1+a)*(1+b)*(1-a)*(1-b) = 1+a*b := by
  calc
    (1+a)*(1+b)*(1-a)*(1-b) =
        1 + a*b - a*a - b*a - a*b*a - b*b - a*b*b + a*a*b + b*a*b + a*b*a*b := by
          noncomm_ring
    _ = 1 + a*b := by
      simp [haa, hbb, hba, mul_assoc]

theorem transvection_commutator (i j k : ι)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    transvection i j a * transvection j k b *
      transvection i j (-a) * transvection j k (-b) =
      transvection i k (a*b) := by
  have haa := single_square_zero i j hij a
  have hbb := single_square_zero j k hjk b
  have hba : (Matrix.single j k b : Matrix ι ι R) * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne b j k i (Ne.symm hik) a
  simpa [transvection, ← Matrix.single_neg, sub_eq_add_neg] using
    nilpotent_commutator (Matrix.single i j a) (Matrix.single j k b) haa hbb hba

theorem transvection_commute (i j k l : ι)
    (hjk : j ≠ k) (hli : l ≠ i) (a b : R) :
    Commute (transvection i j a) (transvection k l b) := by
  show transvection i j a * transvection k l b =
    transvection k l b * transvection i j a
  simp only [transvection, mul_add, add_mul, mul_one, one_mul,
    Matrix.single_mul_single_of_ne a i j k hjk b,
    Matrix.single_mul_single_of_ne b k l i hli a]
  abel

omit [Fintype ι] in
theorem transvection_injective (i j : ι) (hij : i ≠ j) :
    Function.Injective (transvection (R := R) i j) := by
  intro a b h
  have := congrArg (fun M : Matrix ι ι R => M i j) h
  simpa [transvection, Matrix.single, Matrix.one_apply, hij] using this

public def diagonalUnit (d : ι → Rˣ) : (Matrix ι ι R)ˣ where
  val := Matrix.diagonal (fun i => (d i : R))
  inv := Matrix.diagonal (fun i => ((d i)⁻¹ : Rˣ))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp

theorem diagonal_single_conjugation (d : ι → Rˣ) (i j : ι) (a : R) :
    (diagonalUnit d : Matrix ι ι R) * Matrix.single i j a *
      ((diagonalUnit d)⁻¹ : (Matrix ι ι R)ˣ) =
      Matrix.single i j ((d i : R) * a * ((d j)⁻¹ : Rˣ)) := by
  ext k l
  change (Matrix.diagonal (fun s => (d s : R)) * Matrix.single i j a *
      Matrix.diagonal (fun s => (((d s)⁻¹ : Rˣ) : R))) k l = _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : i=k <;> by_cases hj : j=l <;>
    simp [hi, hj]

theorem diagonal_transvection_conjugation (d : ι → Rˣ) (i j : ι) (a : R) :
    (diagonalUnit d : Matrix ι ι R) * transvection i j a *
      ((diagonalUnit d)⁻¹ : (Matrix ι ι R)ˣ) =
      transvection i j ((d i : R) * a * ((d j)⁻¹ : Rˣ)) := by
  simp only [transvection,mul_add,add_mul,mul_one,Units.mul_inv,diagonal_single_conjugation]

theorem diagonalUnit_commute (d e : ι → Rˣ) : Commute (diagonalUnit d) (diagonalUnit e) := by
  apply Units.ext
  exact (Matrix.commute_diagonal (d₁ := fun i => (d i : R))
    (d₂ := fun i => (e i : R))).eq

theorem transvectionUnit_commute (i j k l : ι) (hij : i≠j) (hkl : k≠l)
    (hjk : j≠k) (hli : l≠i) (a b : R) :
    Commute (transvectionUnit i j hij a) (transvectionUnit k l hkl b) := by
  apply Units.ext
  exact (transvection_commute i j k l hjk hli a b).eq

open scoped commutatorElement in
theorem transvectionUnit_commutator (i j k : ι)
    (hij : i≠j) (hjk : j≠k) (hik : i≠k) (a b : R) :
    ⁅transvectionUnit i j hij a,transvectionUnit j k hjk b⁆ =
      transvectionUnit i k hik (a*b) := by
  apply Units.ext
  exact transvection_commutator i j k hij hjk hik a b

theorem transvectionUnit_conjugation (d : ι → Rˣ) (i j : ι) (hij : i≠j) (a : R) :
    diagonalUnit d * transvectionUnit i j hij a * (diagonalUnit d)⁻¹ =
      transvectionUnit i j hij ((d i : R) * a * ((d j)⁻¹ : Rˣ)) := by
  apply Units.ext
  exact diagonal_transvection_conjugation d i j a

end ElementaryMatrices

public noncomputable def cyclicPolynomial (m : ℕ) : Polynomial (ZMod 2) := X^m - C 1
public abbrev CyclicRing (m : ℕ) := AdjoinRoot (cyclicPolynomial m)

theorem cyclicPolynomial_monic (m : ℕ) (hm : m ≠ 0) :
    (cyclicPolynomial m).Monic := Polynomial.monic_X_pow_sub_C 1 hm

theorem cyclicPolynomial_degree (m : ℕ) :
    (cyclicPolynomial m).natDegree = m := Polynomial.natDegree_X_pow_sub_C

public noncomputable def cyclicBasis (m : ℕ) (hm : m ≠ 0) :
    Module.Basis (Fin m) (ZMod 2) (CyclicRing m) :=
  ((AdjoinRoot.powerBasis' (cyclicPolynomial_monic m hm)).basis).reindex
    (finCongr (cyclicPolynomial_degree m))

theorem cyclicRing_finite (m : ℕ) (hm : m ≠ 0) : Finite (CyclicRing m) := by
  exact Finite.of_injective (cyclicBasis m hm).repr (cyclicBasis m hm).repr.injective

theorem cyclic_root_pow (m : ℕ) :
    AdjoinRoot.root (cyclicPolynomial m) ^ m = (1 : CyclicRing m) := by
  have h : AdjoinRoot.mk (cyclicPolynomial m) (X^m - C 1) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  rw [map_sub, map_pow, AdjoinRoot.mk_X, Polynomial.C_1, map_one] at h
  exact sub_eq_zero.mp h

theorem cyclic_root_isUnit (m : ℕ) (hm : 0 < m) :
    IsUnit (AdjoinRoot.root (cyclicPolynomial m)) := by
  exact IsUnit.of_pow_eq_one (cyclic_root_pow m) (Nat.ne_of_gt hm)

theorem cyclicBasis_apply (m : ℕ) (hm : m ≠ 0) (i : Fin m) :
    cyclicBasis m hm i = AdjoinRoot.root (cyclicPolynomial m) ^ (i : ℕ) := by
  simp only [cyclicBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis'_gen]
  rfl

theorem cyclic_powers_independent (m : ℕ) (hm : m ≠ 0) :
    LinearIndependent (ZMod 2)
      (fun i : Fin m => AdjoinRoot.root (cyclicPolynomial m) ^ (i : ℕ)) := by
  have h : (fun i : Fin m => cyclicBasis m hm i) =
      (fun i : Fin m => AdjoinRoot.root (cyclicPolynomial m) ^ (i : ℕ)) :=
    funext (cyclicBasis_apply m hm)
  rw [← h]
  exact (cyclicBasis m hm).linearIndependent

/-- The central coefficient embedding in the displayed 5-by-5 matrix model. -/
public noncomputable def centralMatrix (m : ℕ) (c : Fin m → ZMod 2) :
    Matrix (Fin 5) (Fin 5) (CyclicRing m) :=
  transvection 0 4 (∑ i, c i • AdjoinRoot.root (cyclicPolynomial m) ^ (i : ℕ))

theorem centralMatrix_zero (m : ℕ) : centralMatrix m 0 = 1 := by
  simp [centralMatrix, transvection]

theorem centralMatrix_add (m : ℕ) (c d : Fin m → ZMod 2) :
    centralMatrix m (c + d) = centralMatrix m c * centralMatrix m d := by
  rw [centralMatrix, centralMatrix, centralMatrix,
    transvection_same 0 4 (by decide)]
  congr 1
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem centralMatrix_injective (m : ℕ) (hm : m ≠ 0) :
    Function.Injective (centralMatrix m) := by
  intro c d h
  have hs := transvection_injective (R := CyclicRing m) (0 : Fin 5) 4 (by decide) h
  have hz : ∑ i : Fin m, (c i - d i) •
      AdjoinRoot.root (cyclicPolynomial m) ^ (i : ℕ) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hs, sub_self]
  have hc := (linearIndependent_iff'.mp (cyclic_powers_independent m hm))
    Finset.univ (fun i => c i - d i) (by simpa using hz)
  funext i
  exact sub_eq_zero.mp (hc i (Finset.mem_univ i))

theorem centralMatrix_involution (m : ℕ) (c : Fin m → ZMod 2) :
    centralMatrix m c * centralMatrix m c = 1 := by
  rw [← centralMatrix_add]
  have h : c + c = 0 := by
    funext i
    exact CharTwo.add_self_eq_zero (c i)
  rw [h, centralMatrix_zero]

/-- This is the concrete copy of the elementary abelian 2-group used by the
paper's finite matrix quotient. Its realization as a quotient of the presented
group remains separate from the verified embedding below. -/
public noncomputable def centralEmbedding (m : ℕ) :
    Multiplicative (Fin m → ZMod 2) →* (Matrix (Fin 5) (Fin 5) (CyclicRing m))ˣ where
  toFun c :=
    { val := centralMatrix m c.toAdd
      inv := centralMatrix m c.toAdd
      val_inv := centralMatrix_involution m c.toAdd
      inv_val := centralMatrix_involution m c.toAdd }
  map_one' := by
    apply Units.ext
    exact centralMatrix_zero m
  map_mul' c d := by
    apply Units.ext
    exact centralMatrix_add m c.toAdd d.toAdd

theorem centralEmbedding_injective (m : ℕ) (hm : m ≠ 0) :
    Function.Injective (centralEmbedding m) := by
  intro c d h
  exact (centralMatrix_injective m hm) (congrArg Units.val h)

end LittleFinitistic

end OAI
end

namespace OAI.Finitistic
noncomputable section
open scoped TensorProduct
open CategoryTheory
public def _milestoneProp_5 : Prop := ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] [Module OAI.LittleFinitistic.SelectionRing Y] [IsScalarTower ℂ OAI.LittleFinitistic.SelectionRing Y] (r : OAI.LittleFinitistic.SelectionRing) (y : OAI.LittleFinitistic.SourceImageEvaluation.imageSpace (k := ℂ) (Y := Y) OAI.LittleFinitistic.SelectedFixedDiagram.e), ((OAI.LittleFinitistic.QuadraticEncoding.imageCornerEnd (OAI.LittleFinitistic.SourceImageEvaluation.action (k := ℂ) (Y := Y) OAI.LittleFinitistic.SelectedFixedDiagram.e).hom (OAI.LittleFinitistic.SourceImageEvaluation.action (k := ℂ) (Y := Y) (OAI.LittleFinitistic.SelectedFixedDiagram.alpha r)).hom) y).val = (OAI.LittleFinitistic.SourceImageEvaluation.action (k := ℂ) (Y := Y) (OAI.LittleFinitistic.SelectedFixedDiagram.alpha r)).hom y.val
end
end OAI.Finitistic

namespace OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.Finitistic._milestoneProp_5
def H2 : Prop := OAI.Finitistic._milestoneProp_1 → OAI.Finitistic._milestoneProp_2 → OAI.Finitistic._milestoneProp_3 → OAI.Finitistic._milestoneProp_4 → OAI.Finitistic._milestoneProp_5 → ∃ (K : Type) (_ : CommRing K) (A : Type) (_ : Ring A) (_ : Algebra K A), IsNoetherianRing K ∧ ringKrullDim K < ⊤ ∧ Module.Finite K A ∧ OMA.S_mo_438166.littleFinitisticDimension A = ⊤
theorem main : H1 → H2 → OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h hm1 hm2 hm3 hm4 => h hm1 hm2 hm3 hm4 hk
end OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1
