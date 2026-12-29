import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
import Mathlib.Algebra.Exact
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.LTheory.Isometry
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

universe v v' v'' u u' u''

variable {V : Type u} [Category.{v} V] [Preadditive V] (J : Compression.StrictInvolution V) (N : ℤ)

section InvFunctor

variable {W : Type u'} [Category.{v'} W] [Preadditive W] {W' : Type u''} [Category.{v''} W']
  [Preadditive W']

protected structure InvFunctor (J' : Compression.StrictInvolution W) where
  F : V ⥤ W
  [additive : F.Additive]
  map_star : ∀ {X Y : V} (f : X ⟶ Y), F.map (J.star f) = J'.star (F.map f)

protected instance inst_InvFunctor_additive.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (self : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J'), CategoryTheory.Functor.Additive.{_lu0, _lu2, _lu1, _lu3} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu1, _lu2, _lu3} self) := @HSFormal.LTheory.InvFunctor.additive.{_lu0, _lu1, _lu2, _lu3}

namespace InvFunctor

variable {J N} {J' : Compression.StrictInvolution W} {J'' : Compression.StrictInvolution W'}

variable (J) in

protected def id : LTheory.InvFunctor J J where
  F := 𝟭 V
  map_star _ := rfl

@[simp] lemma id_F.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu0, _lu1, _lu1} (HSFormal.LTheory.InvFunctor.id.{_lu0, _lu1} J)) (CategoryTheory.Functor.id.{_lu0, _lu1} V) := by intros; rfl
protected def comp (Φ : LTheory.InvFunctor J J') (Ψ : LTheory.InvFunctor J' J'') : LTheory.InvFunctor J J'' where
  F := Φ.F ⋙ Ψ.F
  map_star f := by simp [Φ.map_star, Ψ.map_star]

@[simp] lemma comp_F.{_lu0, _lu1, _lu2, _lu3, _lu4, _lu5} : ∀ {V : Type _lu3} [CategoryTheory.Category.{_lu0, _lu3} V] [CategoryTheory.Preadditive.{_lu0, _lu3} V] {J : HSFormal.Compression.StrictInvolution.{_lu3, _lu0} V} {W : Type _lu4} [CategoryTheory.Category.{_lu1, _lu4} W] [CategoryTheory.Preadditive.{_lu1, _lu4} W] {W' : Type _lu5} [CategoryTheory.Category.{_lu2, _lu5} W'] [CategoryTheory.Preadditive.{_lu2, _lu5} W'] {J' : HSFormal.Compression.StrictInvolution.{_lu4, _lu1} W} {J'' : HSFormal.Compression.StrictInvolution.{_lu5, _lu2} W'} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu3, _lu4} J J') (Ψ : HSFormal.LTheory.InvFunctor.{_lu1, _lu2, _lu4, _lu5} J' J''), Eq.{(max _lu0 _lu2 _lu3 _lu5) + 1} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu2, _lu3, _lu5} (HSFormal.LTheory.InvFunctor.comp.{_lu0, _lu1, _lu2, _lu3, _lu4, _lu5} Φ Ψ)) (CategoryTheory.Functor.comp.{_lu0, _lu1, _lu2, _lu3, _lu4, _lu5} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu1, _lu3, _lu4} Φ) (HSFormal.LTheory.InvFunctor.F.{_lu1, _lu2, _lu4, _lu5} Ψ)) := by intros; rfl
variable (Φ : LTheory.InvFunctor J J')

protected abbrev mapC (C : ChainComplex V ℤ) : ChainComplex W ℤ :=
  (Φ.F.mapHomologicalComplex _).obj C

protected abbrev mapH {C D : ChainComplex V ℤ} (f : C ⟶ D) : Φ.mapC C ⟶ Φ.mapC D :=
  (Φ.F.mapHomologicalComplex _).map f

variable (N)

protected def mapDualIso (C : ChainComplex V ℤ) : Φ.mapC (Compression.dualComplex J N C) ≅ Compression.dualComplex J' N (Φ.mapC C) :=
  Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun r r' _ ↦ by
    change (CategoryTheory.CategoryStruct.comp (𝟙 (Φ.F.obj (C.X (N - r)))) (r.negOnePow • J'.star (Φ.F.map (C.d (N - r') (N - r))))) =
      (CategoryTheory.CategoryStruct.comp (Φ.F.map (r.negOnePow • J.star (C.d (N - r') (N - r)))) (𝟙 (Φ.F.obj (C.X (N - r')))))
    rw [Category.id_comp, Category.comp_id, Units.smul_def, Units.smul_def, Functor.map_zsmul, Φ.map_star])

@[simp]
lemma mapDualIso_hom_f (C : ChainComplex V ℤ) (r : ℤ) : (Φ.mapDualIso N C).hom.f r = 𝟙 _ := rfl

@[simp]
lemma mapDualIso_inv_f (C : ChainComplex V ℤ) (r : ℤ) : (Φ.mapDualIso N C).inv.f r = 𝟙 _ := rfl

variable {N}

protected def mapDual {C D : ChainComplex V ℤ} (φ : Compression.dualComplex J N C ⟶ D) :
    Compression.dualComplex J' N (Φ.mapC C) ⟶ Φ.mapC D where
  f r := Φ.F.map (φ.f r)
  comm' r r' _ := by
    change (CategoryTheory.CategoryStruct.comp (Φ.F.map (φ.f r)) (Φ.F.map (D.d r r'))) =
      (CategoryTheory.CategoryStruct.comp (r.negOnePow • J'.star (Φ.F.map (C.d (N - r') (N - r)))) (Φ.F.map (φ.f r')))
    rw [← Φ.F.map_comp, ← Φ.map_star, Units.smul_def, ← Φ.F.map_zsmul, ← Units.smul_def, ← Φ.F.map_comp]
    exact congrArg Φ.F.map (φ.comm r r')

@[simp] lemma mapDual_f.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') {C D : ChainComplex.{_lu0, _lu2, 0} V ℤ} (φ : Quiver.Hom.{_lu0, max _lu0 _lu2} (HSFormal.Compression.dualComplex.{_lu2, _lu0} J N C) D) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu3, 0} (HSFormal.LTheory.InvFunctor.mapDual.{_lu0, _lu1, _lu2, _lu3} Φ φ) r) (CategoryTheory.Functor.map.{_lu0, _lu1, _lu2, _lu3} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu1, _lu2, _lu3} Φ) (HomologicalComplex.Hom.f.{_lu0, _lu2, 0} φ r)) := by intros; rfl
private def mapToDual {C D : ChainComplex V ℤ} (ψ : C ⟶ Compression.dualComplex J N D) :
    Φ.mapC C ⟶ Compression.dualComplex J' N (Φ.mapC D) where
  f r := Φ.F.map (ψ.f r)
  comm' r r' _ := by
    change (CategoryTheory.CategoryStruct.comp (Φ.F.map (ψ.f r)) (r.negOnePow • J'.star (Φ.F.map (D.d (N - r') (N - r))))) =
      (CategoryTheory.CategoryStruct.comp (Φ.F.map (C.d r r')) (Φ.F.map (ψ.f r')))
    rw [← Φ.map_star, Units.smul_def, ← Φ.F.map_zsmul, ← Units.smul_def, ← Φ.F.map_comp, ← Φ.F.map_comp]
    exact congrArg Φ.F.map (ψ.comm r r')

@[simp] lemma mapToDual_f.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') {C D : ChainComplex.{_lu0, _lu2, 0} V ℤ} (ψ : Quiver.Hom.{_lu0, max _lu2 _lu0} C (HSFormal.Compression.dualComplex.{_lu2, _lu0} J N D)) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu3, 0} (HSFormal.LTheory.InvFunctor.mapToDual.{_lu0, _lu1, _lu2, _lu3} Φ ψ) r) (CategoryTheory.Functor.map.{_lu0, _lu1, _lu2, _lu3} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu1, _lu2, _lu3} Φ) (HomologicalComplex.Hom.f.{_lu0, _lu2, 0} ψ r)) := by intros; rfl
variable {C D : ChainComplex V ℤ}

lemma mapDual_eq (φ : Compression.dualComplex J N C ⟶ D) :
    Φ.mapDual φ = (CategoryTheory.CategoryStruct.comp ((Φ.mapDualIso N C).inv) (Φ.mapH φ)) := by
  ext r
  change Φ.F.map (φ.f r) = (CategoryTheory.CategoryStruct.comp (𝟙 (Φ.F.obj (C.X (N - r)))) (Φ.F.map (φ.f r)))
  rw [Category.id_comp]

lemma mapToDual_eq (ψ : C ⟶ Compression.dualComplex J N D) :
    Φ.mapToDual ψ = (CategoryTheory.CategoryStruct.comp (Φ.mapH ψ) ((Φ.mapDualIso N D).hom)) := by
  ext r
  change Φ.F.map (ψ.f r) = (CategoryTheory.CategoryStruct.comp (Φ.F.map (ψ.f r)) (𝟙 (Φ.F.obj (D.X (N - r)))))
  rw [Category.comp_id]

lemma dualHom_mapH (f : C ⟶ D) :
    Compression.dualHom J' N (Φ.mapH f) = (CategoryTheory.CategoryStruct.comp ((Φ.mapDualIso N D).inv) (CategoryTheory.CategoryStruct.comp (Φ.mapH (Compression.dualHom J N f)) ((Φ.mapDualIso N C).hom))) := by
  ext r
  change J'.star (Φ.F.map (f.f (N - r))) =
    (CategoryTheory.CategoryStruct.comp (𝟙 (Φ.F.obj (D.X (N - r)))) (CategoryTheory.CategoryStruct.comp (Φ.F.map (J.star (f.f (N - r)))) (𝟙 (Φ.F.obj (C.X (N - r))))))
  rw [Category.id_comp, Category.comp_id, Φ.map_star]

lemma transposeHom_mapDual (φ : Compression.dualComplex J N C ⟶ D) :
    LTheory.transposeHom J' N (Φ.mapDual φ) = Φ.mapDual (LTheory.transposeHom J N φ) := by
  ext r
  simp only [transposeHom_f, mapDual_f, Units.smul_def, Functor.map_zsmul, Functor.map_comp,
    Φ.map_star, eqToHom_map]
  rfl

end InvFunctor

namespace SymPoincare

variable {J N} {J' : Compression.StrictInvolution W} (Φ : LTheory.InvFunctor J J')

protected abbrev map (P : LTheory.SymPoincare J N) : LTheory.SymPoincare J' N where
  C := Φ.mapC P.C
  p := Φ.mapH P.p
  p_idem := by rw [← Functor.map_comp, P.p_idem]
  support r hr := by
    change Φ.F.map (P.p.f r) = 0
    rw [P.support r hr, Functor.map_zero]
  φ := Φ.mapDual P.φ
  φ_kar := by
    rw [Φ.mapDual_eq, Φ.dualHom_mapH]
    simp only [assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, P.φ_kar]
  symm := by rw [LTheory.IsStrictSymm, Φ.transposeHom_mapDual, P.symm]
  poincare := by
    obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := P.poincare
    refine ⟨Φ.mapToDual ψ, ?_, ⟨LTheory.homotopyCongr (Φ.F.mapHomotopy H₁) ?_ rfl⟩,
      ⟨LTheory.homotopyCongr (((Φ.F.mapHomotopy H₂).compLeft (Φ.mapDualIso N P.C).inv).compRight
        (Φ.mapDualIso N P.C).hom) ?_ ?_⟩⟩
    · rw [Φ.mapToDual_eq, Φ.dualHom_mapH]
      simp only [assoc, Iso.hom_inv_id_assoc]
      rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, assoc, hψ]
    · rw [Φ.mapToDual_eq, Φ.mapDual_eq]
      simp only [assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
    · rw [Φ.mapToDual_eq, Φ.mapDual_eq]
      simp only [assoc, ← Functor.map_comp_assoc]
    · rw [Φ.dualHom_mapH, assoc]

@[simp] lemma map_C.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu2} J N), Eq.{(max _lu3 _lu1) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu3} (HSFormal.LTheory.SymPoincare.map.{_lu0, _lu1, _lu2, _lu3} Φ P)) (HSFormal.LTheory.InvFunctor.mapC.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu2} P)) := by intros; rfl
@[simp] lemma map_p.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu2} J N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu3} (HSFormal.LTheory.SymPoincare.map.{_lu0, _lu1, _lu2, _lu3} Φ P)) (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu2} P)) := by intros; rfl
@[simp] lemma map_φ.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu2} J N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu3} (HSFormal.LTheory.SymPoincare.map.{_lu0, _lu1, _lu2, _lu3} Φ P)) (HSFormal.LTheory.InvFunctor.mapDual.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu2} P)) := by intros; rfl
@[simp]
lemma map_id (P : LTheory.SymPoincare J N) : P.map (LTheory.InvFunctor.id J) = P := rfl

lemma map_comp {J'' : Compression.StrictInvolution W'}
    (Ψ : LTheory.InvFunctor J' J'') (P : LTheory.SymPoincare J N) : P.map (Φ.comp Ψ) = (P.map Φ).map Ψ := rfl

@[simp]
lemma map_neg (P : LTheory.SymPoincare J N) : P.neg.map Φ = (P.map Φ).neg := by
  cases P
  simp only [SymPoincare.map, SymPoincare.neg]
  congr 1
  ext r
  change Φ.F.map (-_) = -Φ.F.map _
  rw [Functor.map_neg]
end SymPoincare

end InvFunctor

section Isometry

variable {J N} {W : Type u'} [Category.{v'} W] [Preadditive W] {J' : Compression.StrictInvolution W}

protected def conjHomotopy {C C' : ChainComplex V ℤ} {f f' : C ⟶ C'} {φ φ' : Compression.dualComplex J N C ⟶ C}
    (Hf : Homotopy f f') (Hφ : Homotopy φ φ') :
    Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N f) (CategoryTheory.CategoryStruct.comp φ f))) ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N f') (CategoryTheory.CategoryStruct.comp φ' f'))) :=
  (Compression.dualHomotopy J N Hf).comp (Hφ.comp Hf)

namespace SymPoincare

protected structure HomotopyIsometry (P Q : LTheory.SymPoincare J N) where
  f : P.C ⟶ Q.C
  g : Q.C ⟶ P.C
  f_kar : (CategoryTheory.CategoryStruct.comp P.p (CategoryTheory.CategoryStruct.comp f Q.p)) = f
  g_kar : (CategoryTheory.CategoryStruct.comp Q.p (CategoryTheory.CategoryStruct.comp g P.p)) = g
  fg : Homotopy ((CategoryTheory.CategoryStruct.comp f g)) P.p
  gf : Homotopy ((CategoryTheory.CategoryStruct.comp g f)) Q.p
  conj : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N f) (CategoryTheory.CategoryStruct.comp P.φ f))) Q.φ

namespace HomotopyIsometry

variable {P Q R : LTheory.SymPoincare J N} (e : SymPoincare.HomotopyIsometry P Q)

@[simp]
lemma p_comp_f : (CategoryTheory.CategoryStruct.comp P.p e.f) = e.f := by rw [← e.f_kar]; simp

@[simp] lemma p_comp_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} e) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} e) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPoincare.HomotopyIsometry.p_comp_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma f_comp_p : (CategoryTheory.CategoryStruct.comp e.f Q.p) = e.f := by rw [← e.f_kar]; simp

@[simp] lemma f_comp_p_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} e) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} Q) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} e) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPoincare.HomotopyIsometry.f_comp_p.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma p_comp_g : (CategoryTheory.CategoryStruct.comp Q.p e.g) = e.g := by rw [← e.g_kar]; simp

@[simp] lemma p_comp_g_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} Q) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} e) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} e) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPoincare.HomotopyIsometry.p_comp_g.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma g_comp_p : (CategoryTheory.CategoryStruct.comp e.g P.p) = e.g := by rw [← e.g_kar]; simp

@[simp] lemma g_comp_p_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} e) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} e) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPoincare.HomotopyIsometry.g_comp_p.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
protected def refl (P : LTheory.SymPoincare J N) : SymPoincare.HomotopyIsometry P P where
  f := P.p
  g := P.p
  f_kar := by simp
  g_kar := by simp
  fg := Homotopy.ofEq P.p_idem
  gf := Homotopy.ofEq P.p_idem
  conj := Homotopy.ofEq P.φ_kar

@[simp] lemma refl_conj.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.refl.{_lu0, _lu1} P)) (Homotopy.ofEq.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.φ_kar.{_lu0, _lu1} P)) := by intros; rfl
@[simp] lemma refl_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.refl.{_lu0, _lu1} P)) (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) := by intros; rfl
@[simp] lemma refl_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.refl.{_lu0, _lu1} P)) (Homotopy.ofEq.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p_idem.{_lu0, _lu1} P)) := by intros; rfl
@[simp] lemma refl_g.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.refl.{_lu0, _lu1} P)) (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) := by intros; rfl
@[simp] lemma refl_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.refl.{_lu0, _lu1} P)) (Homotopy.ofEq.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p_idem.{_lu0, _lu1} P)) := by intros; rfl
protected def symm : SymPoincare.HomotopyIsometry Q P where
  f := e.g
  g := e.f
  f_kar := e.g_kar
  g_kar := e.f_kar
  fg := e.gf
  gf := e.fg
  conj := (LTheory.conjHomotopy (Homotopy.refl e.g) e.conj.symm).trans
    (LTheory.homotopyCongr (LTheory.conjHomotopy e.fg (Homotopy.refl P.φ)) (by simp) P.φ_kar)

@[simp] lemma symm_conj.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.symm.{_lu0, _lu1} e)) (Homotopy.trans.{_lu0, _lu1, 0} (HSFormal.LTheory.conjHomotopy.{_lu0, _lu1} (Homotopy.refl.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} e)) (Homotopy.symm.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu0, _lu1} e))) (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (HSFormal.LTheory.conjHomotopy.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu0, _lu1} e) (Homotopy.refl.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P))) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.symm._proof_1.{_lu0, _lu1} e) (HSFormal.LTheory.SymPoincare.φ_kar.{_lu0, _lu1} P))) := by intros; rfl
@[simp] lemma symm_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.symm.{_lu0, _lu1} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma symm_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.symm.{_lu0, _lu1} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma symm_g.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.symm.{_lu0, _lu1} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma symm_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.symm.{_lu0, _lu1} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu0, _lu1} e) := by intros; rfl
protected def trans (e' : SymPoincare.HomotopyIsometry Q R) : SymPoincare.HomotopyIsometry P R where
  f := (CategoryTheory.CategoryStruct.comp e.f e'.f)
  g := (CategoryTheory.CategoryStruct.comp e'.g e.g)
  f_kar := by simp
  g_kar := by simp
  fg := (LTheory.homotopyCongr ((Homotopy.refl e.f).comp (e'.fg.comp (Homotopy.refl e.g))) (by simp)
    (by simp)).trans e.fg
  gf := (LTheory.homotopyCongr ((Homotopy.refl e'.g).comp (e.gf.comp (Homotopy.refl e'.f))) (by simp)
    (by simp)).trans e'.gf
  conj := (LTheory.homotopyCongr (LTheory.conjHomotopy (Homotopy.refl e'.f) e.conj) (by simp) rfl).trans e'.conj

@[simp] lemma trans_conj.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (e' : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} Q R), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.trans.{_lu0, _lu1} e e')) (Homotopy.trans.{_lu0, _lu1, 0} (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (HSFormal.LTheory.conjHomotopy.{_lu0, _lu1} (Homotopy.refl.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} e')) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu0, _lu1} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.trans._proof_7.{_lu0, _lu1} e e') (HSFormal.LTheory.SymPoincare.HomotopyIsometry.trans._proof_8.{_lu0, _lu1} e')) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu0, _lu1} e')) := by intros; rfl
@[simp] lemma trans_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (e' : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} Q R), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.trans.{_lu0, _lu1} e e')) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} e) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} e')) := by intros; rfl
@[simp] lemma trans_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (e' : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} Q R), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.trans.{_lu0, _lu1} e e')) (Homotopy.trans.{_lu0, _lu1, 0} (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (Homotopy.comp.{_lu0, _lu1, 0} (Homotopy.refl.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} e)) (Homotopy.comp.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu0, _lu1} e') (Homotopy.refl.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} e)))) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.trans._proof_3.{_lu0, _lu1} e e') (HSFormal.LTheory.SymPoincare.HomotopyIsometry.trans._proof_4.{_lu0, _lu1} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu0, _lu1} e)) := by intros; rfl
@[simp] lemma trans_g.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (e' : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} Q R), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.trans.{_lu0, _lu1} e e')) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} e') (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} e)) := by intros; rfl
@[simp] lemma trans_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (e' : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} Q R), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.trans.{_lu0, _lu1} e e')) (Homotopy.trans.{_lu0, _lu1, 0} (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (Homotopy.comp.{_lu0, _lu1, 0} (Homotopy.refl.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} e')) (Homotopy.comp.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu0, _lu1} e) (Homotopy.refl.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} e')))) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.trans._proof_5.{_lu0, _lu1} e e') (HSFormal.LTheory.SymPoincare.HomotopyIsometry.trans._proof_6.{_lu0, _lu1} e')) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu0, _lu1} e')) := by intros; rfl
protected def ofIso (e : P.C ≅ Q.C) (hp : (CategoryTheory.CategoryStruct.comp e.hom Q.p) = (CategoryTheory.CategoryStruct.comp P.p e.hom))
    (hφ : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N e.hom) (CategoryTheory.CategoryStruct.comp P.φ e.hom)) = Q.φ) : SymPoincare.HomotopyIsometry P Q :=
  have hinv : (CategoryTheory.CategoryStruct.comp e.inv P.p) = (CategoryTheory.CategoryStruct.comp Q.p e.inv) := by
    rw [← cancel_epi e.hom, e.hom_inv_id_assoc, reassoc_of% hp, e.hom_inv_id, comp_id]
  { f := (CategoryTheory.CategoryStruct.comp P.p e.hom)
    g := (CategoryTheory.CategoryStruct.comp Q.p e.inv)
    f_kar := by simp [hp]
    g_kar := by simp [hinv]
    fg := Homotopy.ofEq (by simp [reassoc_of% hp])
    gf := Homotopy.ofEq (by simp [reassoc_of% hinv])
    conj := Homotopy.ofEq (by simp [hφ]) }

protected def neg : SymPoincare.HomotopyIsometry P.neg Q.neg where
  f := e.f
  g := e.g
  f_kar := e.f_kar
  g_kar := e.g_kar
  fg := e.fg
  gf := e.gf
  conj := LTheory.homotopyCongr (e.conj.smul (-1 : ℤ)) (by simp) (by simp)

@[simp] lemma neg_conj.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.neg.{_lu0, _lu1} e)) (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (Homotopy.smul.{_lu0, _lu1, 0, 0} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu0, _lu1} e) (-1)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.neg._proof_1.{_lu0, _lu1} e) HSFormal.LTheory.SymPoincare.HomotopyIsometry.neg._proof_2.{_lu0, _lu1}) := by intros; rfl
@[simp] lemma neg_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.neg.{_lu0, _lu1} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma neg_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.neg.{_lu0, _lu1} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu0, _lu1} e) := by intros; rfl
protected def map (Φ : LTheory.InvFunctor J J') : SymPoincare.HomotopyIsometry (P.map Φ) (Q.map Φ) where
  f := Φ.mapH e.f
  g := Φ.mapH e.g
  f_kar := by simp only [map_p, ← Functor.map_comp, e.f_kar]
  g_kar := by simp only [map_p, ← Functor.map_comp, e.g_kar]
  fg := LTheory.homotopyCongr (Φ.F.mapHomotopy e.fg) (Functor.map_comp _ _ _) rfl
  gf := LTheory.homotopyCongr (Φ.F.mapHomotopy e.gf) (Functor.map_comp _ _ _) rfl
  conj := LTheory.homotopyCongr ((Φ.F.mapHomotopy e.conj).compLeft (Φ.mapDualIso N Q.C).inv)
    (by rw [Φ.dualHom_mapH, map_φ, Φ.mapDual_eq]; simp) (by rw [map_φ, Φ.mapDual_eq])

@[simp] lemma map_conj.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu2} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu2} P Q) (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J'), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu1, _lu3} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.map.{_lu0, _lu1, _lu2, _lu3} e Φ)) (HSFormal.LTheory.homotopyCongr.{_lu1, _lu3, 0} (Homotopy.compLeft.{_lu1, _lu3, 0} (CategoryTheory.Functor.mapHomotopy.{_lu0, _lu2, 0, _lu1, _lu3} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu1, _lu2, _lu3} Φ) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu0, _lu2} e)) (CategoryTheory.Iso.inv.{_lu1, max _lu3 _lu1} (HSFormal.LTheory.InvFunctor.mapDualIso.{_lu0, _lu1, _lu2, _lu3} N Φ (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu2} Q)))) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.map._proof_6.{_lu1, _lu3, _lu0, _lu2} e Φ) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.map._proof_7.{_lu1, _lu3, _lu0, _lu2} Φ)) := by intros; rfl
@[simp] lemma map_f.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu2} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu2} P Q) (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J'), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu1, _lu3} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.map.{_lu0, _lu1, _lu2, _lu3} e Φ)) (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu2} e)) := by intros; rfl
@[simp] lemma map_fg.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu2} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu2} P Q) (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J'), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu1, _lu3} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.map.{_lu0, _lu1, _lu2, _lu3} e Φ)) (HSFormal.LTheory.homotopyCongr.{_lu1, _lu3, 0} (CategoryTheory.Functor.mapHomotopy.{_lu0, _lu2, 0, _lu1, _lu3} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu1, _lu2, _lu3} Φ) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu0, _lu2} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.map._proof_3.{_lu1, _lu3, _lu0, _lu2} e Φ) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.map._proof_4.{_lu1, _lu3, _lu0, _lu2} Φ)) := by intros; rfl
@[simp] lemma map_g.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu2} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu2} P Q) (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J'), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu1, _lu3} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.map.{_lu0, _lu1, _lu2, _lu3} e Φ)) (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu2} e)) := by intros; rfl
@[simp] lemma map_gf.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu2} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu2} P Q) (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J'), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu1, _lu3} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.map.{_lu0, _lu1, _lu2, _lu3} e Φ)) (HSFormal.LTheory.homotopyCongr.{_lu1, _lu3, 0} (CategoryTheory.Functor.mapHomotopy.{_lu0, _lu2, 0, _lu1, _lu3} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu1, _lu2, _lu3} Φ) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu0, _lu2} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.map._proof_5.{_lu1, _lu3, _lu0, _lu2} e Φ) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.map._proof_4.{_lu1, _lu3, _lu0, _lu2} Φ)) := by intros; rfl
end HomotopyIsometry

protected def Isometric (P Q : LTheory.SymPoincare J N) : Prop :=
  Nonempty (SymPoincare.HomotopyIsometry P Q)

theorem isometric_equivalence : Equivalence (SymPoincare.Isometric (J := J) (N := N)) :=
  ⟨fun P ↦ ⟨.refl P⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩

protected def mapSum (Φ : LTheory.InvFunctor J J') (P Q : LTheory.SymPoincare J N)
    (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r)) :
    SymPoincare.HomotopyIsometry ((P.sum Q b).map Φ)
      ((P.map Φ).sum (Q.map Φ) fun r ↦ Φ.F.mapBinaryBicone (b r)) :=
  .ofIso (Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun r r' _ ↦ by
      simp [SymPoincare.sum]; erw [Category.id_comp, Category.comp_id]; rfl))
    (by ext; simp [SymPoincare.sum]; repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        rfl)
    (by ext; simp [SymPoincare.sum, Φ.map_star]; erw [J'.star_id]; repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        rfl)

end SymPoincare

protected def UnitaryBicone.map (Φ : LTheory.InvFunctor J J') {X Y : V} (b : LTheory.UnitaryBicone J X Y) :
    LTheory.UnitaryBicone J' (Φ.F.obj X) (Φ.F.obj Y) where
  toBinaryBicone := Φ.F.mapBinaryBicone b.toBinaryBicone
  isBilimit := isBinaryBilimitOfTotal _ (by
    have : (CategoryTheory.CategoryStruct.comp (Φ.F.map b.fst) (Φ.F.map b.inl)) + (CategoryTheory.CategoryStruct.comp (Φ.F.map b.snd) (Φ.F.map b.inr)) = 𝟙 (Φ.F.obj b.pt) := by
      rw [← Φ.F.map_comp, ← Φ.F.map_comp, ← Φ.F.map_add, IsBilimit.binary_total b.isBilimit,
        Φ.F.map_id]
    exact this)
  star_inl := (Φ.map_star b.inl).symm.trans (congrArg Φ.F.map b.star_inl)
  star_inr := (Φ.map_star b.inr).symm.trans (congrArg Φ.F.map b.star_inr)

@[simp] lemma UnitaryBicone.map_toBinaryBicone.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') {X Y : V} (b : HSFormal.LTheory.UnitaryBicone.{_lu0, _lu2} J X Y), Eq.{max (_lu3 + 1) (_lu1 + 1)} (HSFormal.LTheory.UnitaryBicone.toBinaryBicone.{_lu1, _lu3} (HSFormal.LTheory.UnitaryBicone.map.{_lu0, _lu1, _lu2, _lu3} Φ b)) (CategoryTheory.Functor.mapBinaryBicone.{_lu0, _lu1, _lu2, _lu3} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu1, _lu2, _lu3} Φ) (HSFormal.LTheory.UnitaryBicone.toBinaryBicone.{_lu0, _lu2} b)) := by intros; rfl
end Isometry

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.LTheory.KaroubiFiltration
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HSFormal.Compression

noncomputable section

universe v u

section Ideal

variable {V : Type u} [Category.{v} V] [Preadditive V] (U : ObjectProperty V)

lemma hasFiniteBiproducts_of_binary [HasBinaryBiproducts V] [HasZeroObject V] :
    HasFiniteBiproducts V := by
  haveI : HasFiniteProducts V := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

protected def FactorsThrough {X Y : V} (f : X ⟶ Y) : Prop :=
  ∃ (W : V) (_ : U W) (u : X ⟶ W) (v : W ⟶ Y), f = (CategoryTheory.CategoryStruct.comp u v)

protected class IsAdditiveSub : Prop extends U.IsClosedUnderIsomorphisms, U.ContainsZero where
  biprod_mem : ∀ {X Y : V} (b : BinaryBicone X Y), b.IsBilimit → U X → U Y → U b.pt

variable {U}

namespace FactorsThrough

variable {X Y Z : V} {f g : X ⟶ Y}

omit [Preadditive V] in
lemma comp_left (h : X ⟶ Y) {g : Y ⟶ Z} (hg : LTheory.FactorsThrough U g) : LTheory.FactorsThrough U ((CategoryTheory.CategoryStruct.comp h g)) := by
  obtain ⟨W, hW, u, v, rfl⟩ := hg
  exact ⟨W, hW, (CategoryTheory.CategoryStruct.comp h u), v, by simp⟩

omit [Preadditive V] in
lemma comp_right (hf : LTheory.FactorsThrough U f) (h : Y ⟶ Z) : LTheory.FactorsThrough U ((CategoryTheory.CategoryStruct.comp f h)) := by
  obtain ⟨W, hW, u, v, rfl⟩ := hf
  exact ⟨W, hW, u, (CategoryTheory.CategoryStruct.comp v h), by simp⟩

omit [Preadditive V] in
lemma of_mem {W : V} (hW : U W) (u : X ⟶ W) (v : W ⟶ Y) : LTheory.FactorsThrough U ((CategoryTheory.CategoryStruct.comp u v)) :=
  ⟨W, hW, u, v, rfl⟩

lemma zero [U.ContainsZero] : LTheory.FactorsThrough U (0 : X ⟶ Y) := by
  obtain ⟨W, -, hW⟩ := U.exists_prop_of_containsZero
  exact ⟨W, hW, 0, 0, by simp⟩

lemma neg (hf : LTheory.FactorsThrough U f) : LTheory.FactorsThrough U (-f) := by
  obtain ⟨W, hW, u, v, rfl⟩ := hf
  exact ⟨W, hW, u, -v, by simp⟩

lemma smul {R : Type*} [Semiring R] [Linear R V] (r : R) (hf : LTheory.FactorsThrough U f) :
    LTheory.FactorsThrough U (r • f) := by
  obtain ⟨W, hW, u, v, rfl⟩ := hf
  exact ⟨W, hW, u, r • v, by simp⟩

lemma add [LTheory.IsAdditiveSub U] [HasBinaryBiproducts V] (hf : LTheory.FactorsThrough U f)
    (hg : LTheory.FactorsThrough U g) : LTheory.FactorsThrough U (f + g) := by
  obtain ⟨W, hW, u, v, rfl⟩ := hf
  obtain ⟨W', hW', u', v', rfl⟩ := hg
  exact ⟨_, LTheory.IsAdditiveSub.biprod_mem _ (BinaryBiproduct.isBilimit W W') hW hW',
    (CategoryTheory.CategoryStruct.comp u biprod.inl) + (CategoryTheory.CategoryStruct.comp u' biprod.inr), (CategoryTheory.CategoryStruct.comp biprod.fst v) + (CategoryTheory.CategoryStruct.comp biprod.snd v'), by simp⟩

lemma sub [LTheory.IsAdditiveSub U] [HasBinaryBiproducts V] (hf : LTheory.FactorsThrough U f)
    (hg : LTheory.FactorsThrough U g) : LTheory.FactorsThrough U (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma star (J : Compression.StrictInvolution V) (hf : LTheory.FactorsThrough U f) : LTheory.FactorsThrough U (J.star f) := by
  obtain ⟨W, hW, u, v, rfl⟩ := hf
  exact ⟨W, hW, J.star v, J.star u, J.star_comp u v⟩

omit [Preadditive V] in
lemma map {W : Type*} [Category W] [Preadditive W] {U' : ObjectProperty W} (Φ : V ⥤ W)
    (hΦ : ∀ X, U X → U' (Φ.obj X)) (hf : LTheory.FactorsThrough U f) :
    LTheory.FactorsThrough U' (Φ.map f) := by
  obtain ⟨W, hW, u, v, rfl⟩ := hf
  exact ⟨_, hΦ W hW, Φ.map u, Φ.map v, Φ.map_comp u v⟩

end FactorsThrough

variable (U)

protected def factorRel : HomRel V :=
  fun _ _ f g ↦ LTheory.FactorsThrough U (f - g)

variable [LTheory.IsAdditiveSub U] [HasBinaryBiproducts V]

protected instance factorRel_congruence : Congruence (LTheory.factorRel U) where
  equivalence := ⟨fun _ ↦ by simpa [LTheory.factorRel] using LTheory.FactorsThrough.zero,
    fun h ↦ by simpa [LTheory.factorRel] using h.neg, fun h h' ↦ by simpa [LTheory.factorRel] using h.add h'⟩
  comp_left f _ _ h := by simpa [LTheory.factorRel, comp_sub] using h.comp_left f
  comp_right g h := by simpa [LTheory.factorRel, sub_comp] using h.comp_right g

protected abbrev QuotCat := CategoryTheory.Quotient (LTheory.factorRel U)

protected instance : Preadditive (LTheory.QuotCat U) :=
  Quotient.preadditive _ fun _ _ _ _ _ _ h h' ↦ by
    simpa [LTheory.factorRel, add_sub_add_comm] using h.add h'

protected instance : (Quotient.functor (LTheory.factorRel U)).Additive :=
  Quotient.functor_additive _ _

protected instance [Linear ℚ V] : Linear ℚ (LTheory.QuotCat U) :=
  Quotient.linear ℚ _ fun c _ _ _ _ h ↦ by simpa [LTheory.factorRel, ← smul_sub] using h.smul c

protected instance [Linear ℚ V] : (Quotient.functor (LTheory.factorRel U)).Linear ℚ :=
  Quotient.linear_functor ℚ _ fun c _ _ _ _ h ↦ by simpa [LTheory.factorRel, ← smul_sub] using h.smul c

variable {U} in
theorem quot_map_eq_iff {X Y : V} (f g : X ⟶ Y) :
    (Quotient.functor (LTheory.factorRel U)).map f = (Quotient.functor (LTheory.factorRel U)).map g ↔
      LTheory.FactorsThrough U (f - g) :=
  Quotient.functor_map_eq_iff _ f g

protected def isBilimitMap {W : Type*} [Category W] [Preadditive W] (Φ : V ⥤ W) [Φ.Additive] {X Y : V}
    {b : BinaryBicone X Y} (hb : b.IsBilimit) : (Φ.mapBinaryBicone b).IsBilimit :=
  isBinaryBilimitOfTotal _ <| by
    have := congrArg Φ.map (IsBilimit.binary_total hb)
    rw [Φ.map_add, Φ.map_comp, Φ.map_comp, Φ.map_id] at this
    exact this

protected instance : HasZeroObject (LTheory.QuotCat U) := by
  obtain ⟨Z, hZ, -⟩ := U.exists_prop_of_containsZero
  exact ⟨⟨_, (Quotient.functor (LTheory.factorRel U)).map_isZero hZ⟩⟩

protected instance : HasBinaryBiproducts (LTheory.QuotCat U) :=
  ⟨fun X Y ↦ HasBinaryBiproduct.mk ⟨(Quotient.functor (LTheory.factorRel U)).mapBinaryBicone
    (BinaryBiproduct.bicone X.as Y.as), LTheory.isBilimitMap _ (BinaryBiproduct.isBilimit _ _)⟩⟩

protected instance : HasFiniteBiproducts (LTheory.QuotCat U) := hasFiniteBiproducts_of_binary

protected instance : HasZeroObject U.FullSubcategory := by
  obtain ⟨Z, hZ, hU⟩ := U.exists_prop_of_containsZero
  refine ⟨⟨⟨Z, hU⟩, (IsZero.iff_id_eq_zero _).mpr (ObjectProperty.hom_ext _ ?_)⟩⟩
  exact hZ.eq_of_src _ _

protected def subBicone {X Y : U.FullSubcategory} (b : BinaryBicone X.obj Y.obj) (h : U b.pt) :
    BinaryBicone X Y where
  pt := ⟨b.pt, h⟩
  fst := ObjectProperty.homMk b.fst
  snd := ObjectProperty.homMk b.snd
  inl := ObjectProperty.homMk b.inl
  inr := ObjectProperty.homMk b.inr
  inl_fst := ObjectProperty.hom_ext _ b.inl_fst
  inl_snd := ObjectProperty.hom_ext _ b.inl_snd
  inr_fst := ObjectProperty.hom_ext _ b.inr_fst
  inr_snd := ObjectProperty.hom_ext _ b.inr_snd

@[simp] lemma subBicone_fst.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (U : CategoryTheory.ObjectProperty.{_lu0, _lu1} V) {X Y : CategoryTheory.ObjectProperty.FullSubcategory.{_lu0, _lu1} U} (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (CategoryTheory.ObjectProperty.FullSubcategory.obj.{_lu0, _lu1} X) (CategoryTheory.ObjectProperty.FullSubcategory.obj.{_lu0, _lu1} Y)) (h : U (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} b)), Eq.{_lu0 + 1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} (HSFormal.LTheory.subBicone.{_lu0, _lu1} U b h)) (CategoryTheory.ObjectProperty.homMk.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} b)) := by intros; rfl
@[simp] lemma subBicone_inl.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (U : CategoryTheory.ObjectProperty.{_lu0, _lu1} V) {X Y : CategoryTheory.ObjectProperty.FullSubcategory.{_lu0, _lu1} U} (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (CategoryTheory.ObjectProperty.FullSubcategory.obj.{_lu0, _lu1} X) (CategoryTheory.ObjectProperty.FullSubcategory.obj.{_lu0, _lu1} Y)) (h : U (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} b)), Eq.{_lu0 + 1} (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} (HSFormal.LTheory.subBicone.{_lu0, _lu1} U b h)) (CategoryTheory.ObjectProperty.homMk.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} b)) := by intros; rfl
@[simp] lemma subBicone_inr.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (U : CategoryTheory.ObjectProperty.{_lu0, _lu1} V) {X Y : CategoryTheory.ObjectProperty.FullSubcategory.{_lu0, _lu1} U} (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (CategoryTheory.ObjectProperty.FullSubcategory.obj.{_lu0, _lu1} X) (CategoryTheory.ObjectProperty.FullSubcategory.obj.{_lu0, _lu1} Y)) (h : U (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} b)), Eq.{_lu0 + 1} (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, _lu1} (HSFormal.LTheory.subBicone.{_lu0, _lu1} U b h)) (CategoryTheory.ObjectProperty.homMk.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, _lu1} b)) := by intros; rfl
@[simp] lemma subBicone_pt_obj.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (U : CategoryTheory.ObjectProperty.{_lu0, _lu1} V) {X Y : CategoryTheory.ObjectProperty.FullSubcategory.{_lu0, _lu1} U} (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (CategoryTheory.ObjectProperty.FullSubcategory.obj.{_lu0, _lu1} X) (CategoryTheory.ObjectProperty.FullSubcategory.obj.{_lu0, _lu1} Y)) (h : U (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} b)), Eq.{_lu1 + 1} (CategoryTheory.ObjectProperty.FullSubcategory.obj.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.subBicone.{_lu0, _lu1} U b h))) (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} b) := by intros; rfl
@[simp] lemma subBicone_snd.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (U : CategoryTheory.ObjectProperty.{_lu0, _lu1} V) {X Y : CategoryTheory.ObjectProperty.FullSubcategory.{_lu0, _lu1} U} (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (CategoryTheory.ObjectProperty.FullSubcategory.obj.{_lu0, _lu1} X) (CategoryTheory.ObjectProperty.FullSubcategory.obj.{_lu0, _lu1} Y)) (h : U (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} b)), Eq.{_lu0 + 1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, _lu1} (HSFormal.LTheory.subBicone.{_lu0, _lu1} U b h)) (CategoryTheory.ObjectProperty.homMk.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, _lu1} b)) := by intros; rfl
private def subBicone_isBilimit {X Y : U.FullSubcategory} {b : BinaryBicone X.obj Y.obj} (hb : b.IsBilimit)
    (h : U b.pt) : (LTheory.subBicone U b h).IsBilimit :=
  isBinaryBilimitOfTotal _ (ObjectProperty.hom_ext _ (IsBilimit.binary_total hb))

protected instance : HasBinaryBiproducts U.FullSubcategory :=
  ⟨fun X Y ↦ HasBinaryBiproduct.mk ⟨_, subBicone_isBilimit U (BinaryBiproduct.isBilimit X.obj Y.obj)
    (LTheory.IsAdditiveSub.biprod_mem _ (BinaryBiproduct.isBilimit _ _) X.2 Y.2)⟩⟩

protected instance : HasFiniteBiproducts U.FullSubcategory := hasFiniteBiproducts_of_binary

end Ideal

section Involution

variable {V : Type u} [Category.{v} V] [Preadditive V] (J : Compression.StrictInvolution V)
  (U : ObjectProperty V)

private def subInvolution : Compression.StrictInvolution U.FullSubcategory where
  star f := ObjectProperty.homMk (J.star f.hom)
  star_comp f g := ObjectProperty.hom_ext _ (J.star_comp f.hom g.hom)
  star_id X := ObjectProperty.hom_ext _ (J.star_id X.obj)
  star_add f g := ObjectProperty.hom_ext _ (J.star_add f.hom g.hom)
  star_star f := ObjectProperty.hom_ext _ (J.star_star f.hom)

@[simp] lemma subInvolution_star.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (U : CategoryTheory.ObjectProperty.{_lu0, _lu1} V) {X Y : CategoryTheory.ObjectProperty.FullSubcategory.{_lu0, _lu1} U} (f : Quiver.Hom.{_lu0, _lu1} X Y), Eq.{_lu0 + 1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} (HSFormal.LTheory.subInvolution.{_lu0, _lu1} J U) f) (CategoryTheory.ObjectProperty.homMk.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (CategoryTheory.InducedCategory.Hom.hom.{_lu0, _lu1, _lu1} f))) := by intros; rfl
variable [LTheory.IsAdditiveSub U] [HasBinaryBiproducts V]

protected def quotInvolution : Compression.StrictInvolution (LTheory.QuotCat U) where
  star f := Quot.liftOn f (fun f ↦ (Quotient.functor (LTheory.factorRel U)).map (J.star f))
    fun f g h ↦ by
      rw [HomRel.compClosure_eq_self] at h
      exact CategoryTheory.Quotient.sound _ (by simpa [LTheory.factorRel] using h.star J)
  star_comp := by
    rintro _ _ _ ⟨f⟩ ⟨g⟩
    exact congrArg (Quotient.functor _).map (J.star_comp f g)
  star_id X := congrArg (Quotient.functor _).map (J.star_id X.as)
  star_add := by
    rintro _ _ ⟨f⟩ ⟨g⟩
    exact congrArg (Quotient.functor _).map (J.star_add f g)
  star_star := by
    rintro _ _ ⟨f⟩
    exact congrArg (Quotient.functor _).map (J.star_star f)

@[simp]
lemma quotInvolution_star_map {X Y : V} (f : X ⟶ Y) :
    (LTheory.quotInvolution J U).star ((Quotient.functor (LTheory.factorRel U)).map f) =
      (Quotient.functor (LTheory.factorRel U)).map (J.star f) := rfl

end Involution

lemma InvFunctor.ext {V : Type u} [Category.{v} V] [Preadditive V] {W : Type*} [Category W]
    [Preadditive W] {J : Compression.StrictInvolution V} {J' : Compression.StrictInvolution W} {Φ Ψ : LTheory.InvFunctor J J'}
    (h : Φ.F = Ψ.F) : Φ = Ψ := by
  cases Φ; cases Ψ; subst h; rfl

protected structure InvCat : Type 1 where
  carrier : Type
  [cat : SmallCategory carrier]
  [preadd : Preadditive carrier]
  [lin : Linear ℚ carrier]
  [biprod : HasFiniteBiproducts carrier]
  inv : Compression.StrictInvolution carrier
  unitary : ∀ X Y : carrier, Nonempty (LTheory.UnitaryBicone inv X Y)

namespace InvCat

protected instance inst_cat : (self : HSFormal.LTheory.InvCat) → CategoryTheory.SmallCategory self.carrier := @HSFormal.LTheory.InvCat.cat
protected instance inst_preadd : (self : HSFormal.LTheory.InvCat) → CategoryTheory.Preadditive self.carrier := @HSFormal.LTheory.InvCat.preadd
protected instance inst_lin : (self : HSFormal.LTheory.InvCat) → CategoryTheory.Linear ℚ self.carrier := @HSFormal.LTheory.InvCat.lin
protected instance inst_biprod : ∀ (self : HSFormal.LTheory.InvCat), CategoryTheory.Limits.HasFiniteBiproducts self.carrier := @HSFormal.LTheory.InvCat.biprod

protected instance : CoeSort LTheory.InvCat Type := ⟨carrier⟩

protected instance (A : LTheory.InvCat) : HasBinaryBiproducts A := hasBinaryBiproducts_of_finite_biproducts _

protected instance : LargeCategory LTheory.InvCat where
  Hom A B := LTheory.InvFunctor A.inv B.inv
  id A := LTheory.InvFunctor.id A.inv
  comp Φ Ψ := Φ.comp Ψ
  id_comp _ := LTheory.InvFunctor.ext (Functor.id_comp _)
  comp_id _ := LTheory.InvFunctor.ext (Functor.comp_id _)
  assoc _ _ _ := LTheory.InvFunctor.ext (Functor.assoc _ _ _)

variable {A B C : LTheory.InvCat}

@[simp] lemma id_F (A : LTheory.InvCat) : (𝟙 A : LTheory.InvFunctor A.inv A.inv).F = 𝟭 A := rfl

@[simp] lemma comp_F (Φ : A ⟶ B) (Ψ : B ⟶ C) :
    ((CategoryTheory.CategoryStruct.comp Φ Ψ) : LTheory.InvFunctor A.inv C.inv).F = (Φ : LTheory.InvFunctor A.inv B.inv).F ⋙ Ψ.F := rfl

lemma hom_ext {Φ Ψ : A ⟶ B} (h : Φ.F = Ψ.F) : Φ = Ψ := LTheory.InvFunctor.ext h

protected structure UnitaryIso (Φ Ψ : A ⟶ B) where
  iso : Φ.F ≅ Ψ.F
  star_hom : ∀ X, B.inv.star (iso.hom.app X) = iso.inv.app X

namespace UnitaryIso

variable {Φ Ψ Θ : A ⟶ B}

lemma star_inv (e : InvCat.UnitaryIso Φ Ψ) (X : A) : B.inv.star (e.iso.inv.app X) = e.iso.hom.app X := by
  rw [← e.star_hom, B.inv.star_star]

protected def refl (Φ : A ⟶ B) : InvCat.UnitaryIso Φ Φ := ⟨Iso.refl _, fun _ ↦ B.inv.star_id _⟩

@[simp] lemma refl_iso : ∀ {A B : HSFormal.LTheory.InvCat} (Φ : A ⟶ B), (HSFormal.LTheory.InvCat.UnitaryIso.refl Φ).iso = CategoryTheory.Iso.refl Φ.F := by intros; rfl
protected def symm (e : InvCat.UnitaryIso Φ Ψ) : InvCat.UnitaryIso Ψ Φ := ⟨e.iso.symm, e.star_inv⟩

@[simp] lemma symm_iso : ∀ {A B : HSFormal.LTheory.InvCat} {Φ Ψ : A ⟶ B} (e : HSFormal.LTheory.InvCat.UnitaryIso Φ Ψ), e.symm.iso = e.iso.symm := by intros; rfl
protected def trans (e : InvCat.UnitaryIso Φ Ψ) (e' : InvCat.UnitaryIso Ψ Θ) : InvCat.UnitaryIso Φ Θ :=
  ⟨e.iso ≪≫ e'.iso, fun X ↦ by simp [B.inv.star_comp, e.star_hom, e'.star_hom]⟩

@[simp] lemma trans_iso : ∀ {A B : HSFormal.LTheory.InvCat} {Φ Ψ Θ : A ⟶ B} (e : HSFormal.LTheory.InvCat.UnitaryIso Φ Ψ) (e' : HSFormal.LTheory.InvCat.UnitaryIso Ψ Θ), (e.trans e').iso = e.iso ≪≫ e'.iso := by intros; rfl
end UnitaryIso

protected structure IsFinSum {ι : Type*} [Fintype ι] (Φ : ι → (A ⟶ B)) (S : A ⟶ B) where
  inc : ∀ i, (Φ i).F ⟶ S.F
  inc_star_self : ∀ i X, (CategoryTheory.CategoryStruct.comp ((inc i).app X) (B.inv.star ((inc i).app X))) = 𝟙 _
  inc_star_ne : ∀ i j, i ≠ j → ∀ X, (CategoryTheory.CategoryStruct.comp ((inc i).app X) (B.inv.star ((inc j).app X))) = 0
  total : ∀ X, ∑ i, (CategoryTheory.CategoryStruct.comp (B.inv.star ((inc i).app X)) ((inc i).app X)) = 𝟙 _

namespace IsFinSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : ι → (A ⟶ B)} {S : A ⟶ B}

protected def bicone (h : InvCat.IsFinSum Φ S) (X : A) : Bicone fun i ↦ ((Φ i).F).obj X where
  pt := (S.F).obj X
  π i := B.inv.star ((h.inc i).app X)
  ι i := (h.inc i).app X
  ι_π i j := by
    split_ifs with hij
    · subst hij; simpa using h.inc_star_self i X
    · exact h.inc_star_ne i j hij X

@[simp] lemma bicone_pt.{_lu0} : ∀ {A B : HSFormal.LTheory.InvCat} {ι : Type _lu0} [Fintype.{_lu0} ι] [DecidableEq.{_lu0 + 1} ι] {Φ : ι → Quiver.Hom.{0, 1} A B} {S : Quiver.Hom.{0, 1} A B} (h : HSFormal.LTheory.InvCat.IsFinSum.{_lu0} Φ S) (X : A.carrier), Eq.{1} (CategoryTheory.Limits.Bicone.pt.{_lu0, 0, 0} (HSFormal.LTheory.InvCat.IsFinSum.bicone.{_lu0} h X)) (CategoryTheory.Functor.obj.{0, 0, 0, 0} (HSFormal.LTheory.InvFunctor.F.{0, 0, 0, 0} S) X) := by intros; rfl
@[simp] lemma bicone_ι.{_lu0} : ∀ {A B : HSFormal.LTheory.InvCat} {ι : Type _lu0} [Fintype.{_lu0} ι] [DecidableEq.{_lu0 + 1} ι] {Φ : ι → Quiver.Hom.{0, 1} A B} {S : Quiver.Hom.{0, 1} A B} (h : HSFormal.LTheory.InvCat.IsFinSum.{_lu0} Φ S) (X : A.carrier) (i : ι), Eq.{1} (CategoryTheory.Limits.Bicone.ι.{_lu0, 0, 0} (HSFormal.LTheory.InvCat.IsFinSum.bicone.{_lu0} h X) i) (CategoryTheory.NatTrans.app.{0, 0, 0, 0} (HSFormal.LTheory.InvCat.IsFinSum.inc.{_lu0} h i) X) := by intros; rfl
@[simp] lemma bicone_π.{_lu0} : ∀ {A B : HSFormal.LTheory.InvCat} {ι : Type _lu0} [Fintype.{_lu0} ι] [DecidableEq.{_lu0 + 1} ι] {Φ : ι → Quiver.Hom.{0, 1} A B} {S : Quiver.Hom.{0, 1} A B} (h : HSFormal.LTheory.InvCat.IsFinSum.{_lu0} Φ S) (X : A.carrier) (i : ι), Eq.{1} (CategoryTheory.Limits.Bicone.π.{_lu0, 0, 0} (HSFormal.LTheory.InvCat.IsFinSum.bicone.{_lu0} h X) i) (HSFormal.Compression.StrictInvolution.star.{0, 0} B.inv (CategoryTheory.NatTrans.app.{0, 0, 0, 0} (HSFormal.LTheory.InvCat.IsFinSum.inc.{_lu0} h i) X)) := by intros; rfl
protected def isBilimit (h : InvCat.IsFinSum Φ S) (X : A) : (h.bicone X).IsBilimit :=
  isBilimitOfTotal _ (h.total X)

end IsFinSum

section SubQuot

variable (A) (U : ObjectProperty A) [LTheory.IsAdditiveSub U]

protected def sub : LTheory.InvCat where
  carrier := U.FullSubcategory
  inv := subInvolution A.inv U
  unitary X Y := by
    obtain ⟨b⟩ := A.unitary X.obj Y.obj
    have h := LTheory.IsAdditiveSub.biprod_mem _ b.isBilimit X.2 Y.2
    exact ⟨{ toBinaryBicone := LTheory.subBicone U b.toBinaryBicone h
             isBilimit := subBicone_isBilimit U b.isBilimit h
             star_inl := ObjectProperty.hom_ext _ b.star_inl
             star_inr := ObjectProperty.hom_ext _ b.star_inr }⟩

protected def quotient : LTheory.InvCat where
  carrier := LTheory.QuotCat U
  inv := LTheory.quotInvolution A.inv U
  unitary X Y := by
    obtain ⟨b⟩ := A.unitary X.as Y.as
    exact ⟨{ toBinaryBicone := (Quotient.functor _).mapBinaryBicone b.toBinaryBicone
             isBilimit := LTheory.isBilimitMap _ b.isBilimit
             star_inl := congrArg (Quotient.functor _).map b.star_inl
             star_inr := congrArg (Quotient.functor _).map b.star_inr }⟩

protected def subIncl : A.sub U ⟶ A where
  F := U.ι
  additive := inferInstanceAs U.ι.Additive
  map_star _ := rfl

@[simp] lemma subIncl_F_map : ∀ (A : HSFormal.LTheory.InvCat) (U : CategoryTheory.ObjectProperty A.carrier) [HSFormal.LTheory.IsAdditiveSub U] {X Y : CategoryTheory.InducedCategory A.carrier CategoryTheory.ObjectProperty.FullSubcategory.obj} (f : X ⟶ Y), (A.subIncl U).F.map f = f.hom := by intros; rfl
@[simp] lemma subIncl_F_obj : ∀ (A : HSFormal.LTheory.InvCat) (U : CategoryTheory.ObjectProperty A.carrier) [HSFormal.LTheory.IsAdditiveSub U] (self : U.FullSubcategory), (A.subIncl U).F.obj self = self.obj := by intros; rfl
private def quotProj : A ⟶ A.quotient U where
  F := Quotient.functor (LTheory.factorRel U)
  additive := inferInstanceAs (Quotient.functor (LTheory.factorRel U)).Additive
  map_star _ := rfl

@[simp] lemma quotProj_F_obj_as : ∀ (A : HSFormal.LTheory.InvCat) (U : CategoryTheory.ObjectProperty A.carrier) [HSFormal.LTheory.IsAdditiveSub U] (a : A.carrier), ((A.quotProj U).F.obj a).as = a := by intros; rfl
end SubQuot

end InvCat

protected structure KaroubiFiltration (A : LTheory.InvCat) where
  U : ObjectProperty A
  [additive : LTheory.IsAdditiveSub U]
  filt : HSFormal.KaroubiFiltration U
  star_ιE : ∀ X, ∀ σ ∈ filt.splittings X, A.inv.star σ.ιE = σ.πE
  star_ιU : ∀ X, ∀ σ ∈ filt.splittings X, A.inv.star σ.ιU = σ.πU

namespace KaroubiFiltration

protected instance inst_additive : ∀ {A : HSFormal.LTheory.InvCat} (self : HSFormal.LTheory.KaroubiFiltration A), HSFormal.LTheory.IsAdditiveSub self.U := @HSFormal.LTheory.KaroubiFiltration.additive

variable {A B C : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

protected abbrev sub : LTheory.InvCat := A.sub F.U

protected abbrev quot : LTheory.InvCat := A.quotient F.U

protected abbrev incl : F.sub ⟶ A := A.subIncl F.U

protected abbrev proj : A ⟶ F.quot := A.quotProj F.U

variable {F} {X Y : A} {σ : HSFormal.Splitting X}

lemma star_πE (hσ : σ ∈ F.filt.splittings X) : A.inv.star σ.πE = σ.ιE := by
  rw [← F.star_ιE X σ hσ, A.inv.star_star]

lemma star_πU (hσ : σ ∈ F.filt.splittings X) : A.inv.star σ.πU = σ.ιU := by
  rw [← F.star_ιU X σ hσ, A.inv.star_star]

lemma star_idem (hσ : σ ∈ F.filt.splittings X) : A.inv.star σ.idem = σ.idem := by
  rw [HSFormal.Splitting.idem, A.inv.star_comp, F.star_ιE X σ hσ, star_πE hσ]

variable (F)

theorem factorsThrough_iff_source (f : X ⟶ Y) :
    LTheory.FactorsThrough F.U f ↔ ∃ σ ∈ F.filt.splittings X, ∃ g : σ.E ⟶ Y, f = (CategoryTheory.CategoryStruct.comp σ.πE g) := by
  constructor
  · rintro ⟨W, hW, u, v, rfl⟩
    obtain ⟨σ, hσ, g, rfl⟩ := F.filt.factor_from hW u
    exact ⟨σ, hσ, (CategoryTheory.CategoryStruct.comp g v), by simp⟩
  · rintro ⟨σ, hσ, g, rfl⟩
    exact LTheory.FactorsThrough.of_mem (F.filt.mem X σ hσ) _ _

theorem factorsThrough_iff_target (f : X ⟶ Y) :
    LTheory.FactorsThrough F.U f ↔ ∃ σ ∈ F.filt.splittings Y, ∃ g : X ⟶ σ.E, f = (CategoryTheory.CategoryStruct.comp g σ.ιE) := by
  constructor
  · rintro ⟨W, hW, u, v, rfl⟩
    obtain ⟨σ, hσ, g, rfl⟩ := F.filt.factor_to hW v
    exact ⟨σ, hσ, (CategoryTheory.CategoryStruct.comp u g), by simp⟩
  · rintro ⟨σ, hσ, g, rfl⟩
    exact LTheory.FactorsThrough.of_mem (F.filt.mem Y σ hσ) _ _

theorem proj_map_eq_iff (f g : X ⟶ Y) :
    F.proj.F.map f = F.proj.F.map g ↔ LTheory.FactorsThrough F.U (f - g) :=
  quot_map_eq_iff f g

end KaroubiFiltration

protected structure FiltrationHom {A B : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) (F' : LTheory.KaroubiFiltration B) where
  toHom : A ⟶ B
  map_mem : ∀ X, F.U X → F'.U (toHom.F.obj X)

namespace FiltrationHom

variable {A B C : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B}
  {F'' : LTheory.KaroubiFiltration C} (Φ : LTheory.FiltrationHom F F')

protected def sub : F.sub ⟶ F'.sub where
  F := F'.U.lift (F.U.ι ⋙ Φ.toHom.F) fun X ↦ Φ.map_mem _ X.2
  additive := { map_add := ObjectProperty.hom_ext _ (Φ.toHom.F).map_add }
  map_star f := ObjectProperty.hom_ext _ (Φ.toHom.map_star f.hom)

protected def quot : F.quot ⟶ F'.quot where
  F := CategoryTheory.Quotient.lift (LTheory.factorRel F.U) (Φ.toHom.F ⋙ Quotient.functor _)
    fun _ _ f g (h : LTheory.FactorsThrough F.U (f - g)) ↦
      (quot_map_eq_iff _ _).mpr (by simpa using h.map (Φ.toHom.F) Φ.map_mem)
  additive := ⟨by
    rintro _ _ ⟨f⟩ ⟨g⟩
    exact congrArg (Quotient.functor _).map (Φ.toHom.F).map_add⟩
  map_star := by
    rintro _ _ ⟨f⟩
    exact congrArg (Quotient.functor _).map (Φ.toHom.map_star f)

theorem incl_comp : (CategoryTheory.CategoryStruct.comp F.incl Φ.toHom) = (CategoryTheory.CategoryStruct.comp Φ.sub F'.incl) := rfl

theorem comp_proj : (CategoryTheory.CategoryStruct.comp Φ.toHom F'.proj) = (CategoryTheory.CategoryStruct.comp F.proj Φ.quot) := rfl

variable (F) in

protected def id : LTheory.FiltrationHom F F := ⟨𝟙 A, fun _ h ↦ h⟩

@[simp] lemma id_toHom : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A), (HSFormal.LTheory.FiltrationHom.id F).toHom = CategoryTheory.CategoryStruct.id A := by intros; rfl
protected def comp (Ψ : LTheory.FiltrationHom F' F'') : LTheory.FiltrationHom F F'' :=
  ⟨(CategoryTheory.CategoryStruct.comp Φ.toHom Ψ.toHom), fun X h ↦ Ψ.map_mem _ (Φ.map_mem X h)⟩

@[simp] lemma comp_toHom : ∀ {A B C : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {F' : HSFormal.LTheory.KaroubiFiltration B} {F'' : HSFormal.LTheory.KaroubiFiltration C} (Φ : HSFormal.LTheory.FiltrationHom F F') (Ψ : HSFormal.LTheory.FiltrationHom F' F''), (Φ.comp Ψ).toHom = CategoryTheory.CategoryStruct.comp Φ.toHom Ψ.toHom := by intros; rfl
@[simp] theorem id_sub : (FiltrationHom.id F).sub = 𝟙 F.sub := rfl

@[simp] theorem comp_sub (Ψ : LTheory.FiltrationHom F' F'') : (Φ.comp Ψ).sub = (CategoryTheory.CategoryStruct.comp Φ.sub Ψ.sub) := rfl

@[simp] theorem id_quot : (FiltrationHom.id F).quot = 𝟙 F.quot :=
  LTheory.InvCat.hom_ext (CategoryTheory.Quotient.lift_unique' _ _ _ rfl)

@[simp] theorem comp_quot (Ψ : LTheory.FiltrationHom F' F'') : (Φ.comp Ψ).quot = (CategoryTheory.CategoryStruct.comp Φ.quot Ψ.quot) :=
  LTheory.InvCat.hom_ext (CategoryTheory.Quotient.lift_unique' _ _ _ rfl)

end FiltrationHom

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) (V : ObjectProperty A) [LTheory.IsAdditiveSub V]
  [V.IsStableUnderRetracts]

private def liftSplitting {X : V.FullSubcategory} (σ : HSFormal.Splitting X.obj) : HSFormal.Splitting X where
  E := ⟨σ.E, V.prop_of_retract ⟨σ.ιE, σ.πE, σ.ιE_πE⟩ X.2⟩
  U := ⟨σ.U, V.prop_of_retract ⟨σ.ιU, σ.πU, σ.ιU_πU⟩ X.2⟩
  ιE := ObjectProperty.homMk σ.ιE
  πE := ObjectProperty.homMk σ.πE
  ιU := ObjectProperty.homMk σ.ιU
  πU := ObjectProperty.homMk σ.πU
  ιE_πE := ObjectProperty.hom_ext _ σ.ιE_πE
  ιU_πU := ObjectProperty.hom_ext _ σ.ιU_πU
  ιE_πU := ObjectProperty.hom_ext _ σ.ιE_πU
  ιU_πE := ObjectProperty.hom_ext _ σ.ιU_πE
  total := ObjectProperty.hom_ext _ σ.total

@[simp] lemma liftSplitting_E_obj : ∀ {A : HSFormal.LTheory.InvCat} (V : CategoryTheory.ObjectProperty A.carrier) [V.IsStableUnderRetracts] {X : V.FullSubcategory} (σ : HSFormal.Splitting X.obj), (HSFormal.LTheory.KaroubiFiltration.liftSplitting V σ).E.obj = σ.E := by intros; rfl
@[simp] lemma liftSplitting_U_obj : ∀ {A : HSFormal.LTheory.InvCat} (V : CategoryTheory.ObjectProperty A.carrier) [V.IsStableUnderRetracts] {X : V.FullSubcategory} (σ : HSFormal.Splitting X.obj), (HSFormal.LTheory.KaroubiFiltration.liftSplitting V σ).U.obj = σ.U := by intros; rfl
@[simp] lemma liftSplitting_ιE : ∀ {A : HSFormal.LTheory.InvCat} (V : CategoryTheory.ObjectProperty A.carrier) [V.IsStableUnderRetracts] {X : V.FullSubcategory} (σ : HSFormal.Splitting X.obj), (HSFormal.LTheory.KaroubiFiltration.liftSplitting V σ).ιE = CategoryTheory.ObjectProperty.homMk σ.ιE := by intros; rfl
@[simp] lemma liftSplitting_ιU : ∀ {A : HSFormal.LTheory.InvCat} (V : CategoryTheory.ObjectProperty A.carrier) [V.IsStableUnderRetracts] {X : V.FullSubcategory} (σ : HSFormal.Splitting X.obj), (HSFormal.LTheory.KaroubiFiltration.liftSplitting V σ).ιU = CategoryTheory.ObjectProperty.homMk σ.ιU := by intros; rfl
@[simp] lemma liftSplitting_πE : ∀ {A : HSFormal.LTheory.InvCat} (V : CategoryTheory.ObjectProperty A.carrier) [V.IsStableUnderRetracts] {X : V.FullSubcategory} (σ : HSFormal.Splitting X.obj), (HSFormal.LTheory.KaroubiFiltration.liftSplitting V σ).πE = CategoryTheory.ObjectProperty.homMk σ.πE := by intros; rfl
@[simp] lemma liftSplitting_πU : ∀ {A : HSFormal.LTheory.InvCat} (V : CategoryTheory.ObjectProperty A.carrier) [V.IsStableUnderRetracts] {X : V.FullSubcategory} (σ : HSFormal.Splitting X.obj), (HSFormal.LTheory.KaroubiFiltration.liftSplitting V σ).πU = CategoryTheory.ObjectProperty.homMk σ.πU := by intros; rfl
omit [LTheory.IsAdditiveSub V] [V.IsStableUnderRetracts] in
lemma idemLE_iff {X : V.FullSubcategory} {e e' : X ⟶ X} : HSFormal.IdemLE e e' ↔ HSFormal.IdemLE e.hom e'.hom :=
  ⟨fun h ↦ ⟨congrArg (·.hom) h.1, congrArg (·.hom) h.2⟩,
    fun h ↦ ⟨ObjectProperty.hom_ext _ h.1, ObjectProperty.hom_ext _ h.2⟩⟩

protected def restrict : LTheory.KaroubiFiltration (A.sub V) where
  U X := F.U X.obj
  additive :=
    { of_iso := fun e h ↦ F.U.prop_of_iso (V.ι.mapIso e) h
      exists_zero := by
        obtain ⟨Z, hZ, hU⟩ := F.U.exists_prop_of_containsZero
        refine ⟨⟨Z, V.prop_of_isZero hZ⟩, (IsZero.iff_id_eq_zero _).mpr
          (ObjectProperty.hom_ext _ (hZ.eq_of_src _ _)), hU⟩
      biprod_mem := fun b hb hX hY ↦ LTheory.IsAdditiveSub.biprod_mem _ (LTheory.isBilimitMap V.ι hb) hX hY }
  filt :=
    { splittings X := liftSplitting V '' F.filt.splittings X.obj
      mem := by
        rintro X _ ⟨σ, hσ, rfl⟩
        exact F.filt.mem _ σ hσ
      nonempty X := (F.filt.nonempty X.obj).image _
      directed := by
        rintro X _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
        obtain ⟨ρ, hρ, h₁, h₂⟩ := F.filt.directed _ σ hσ τ hτ
        exact ⟨_, ⟨ρ, hρ, rfl⟩, (idemLE_iff V).mpr h₁, (idemLE_iff V).mpr h₂⟩
      factor_to := by
        intro W X hW f
        obtain ⟨σ, hσ, g, hg⟩ := F.filt.factor_to hW f.hom
        exact ⟨_, ⟨σ, hσ, rfl⟩, ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩
      factor_from := by
        intro X W hW f
        obtain ⟨σ, hσ, g, hg⟩ := F.filt.factor_from hW f.hom
        exact ⟨_, ⟨σ, hσ, rfl⟩, ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩
      sum := by
        intro X Y b hb
        obtain ⟨h₁, h₂⟩ := F.filt.sum _ (LTheory.isBilimitMap V.ι hb)
        constructor
        · rintro _ ⟨σ, hσ, rfl⟩
          obtain ⟨α, hα, β, hβ, h⟩ := h₁ σ hσ
          exact ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, (idemLE_iff V).mpr h⟩
        · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
          obtain ⟨σ, hσ, h⟩ := h₂ α hα β hβ
          exact ⟨_, ⟨σ, hσ, rfl⟩, (idemLE_iff V).mpr h⟩ }
  star_ιE := by
    rintro X _ ⟨σ, hσ, rfl⟩
    exact ObjectProperty.hom_ext _ (F.star_ιE _ σ hσ)
  star_ιU := by
    rintro X _ ⟨σ, hσ, rfl⟩
    exact ObjectProperty.hom_ext _ (F.star_ιU _ σ hσ)

protected def restrictHom : LTheory.FiltrationHom (F.restrict V) F := ⟨A.subIncl V, fun _ h ↦ h⟩

@[simp] lemma restrictHom_toHom : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (V : CategoryTheory.ObjectProperty A.carrier) [HSFormal.LTheory.IsAdditiveSub V] [V.IsStableUnderRetracts], (F.restrictHom V).toHom = A.subIncl V := by intros; rfl
protected def restrictSubIso (h : ∀ X, F.U X → V X) : (F.restrict V).sub ≅ F.sub where
  hom :=
    { F := F.U.lift ((F.restrict V).U.ι ⋙ V.ι) fun Z ↦ Z.2
      additive := ⟨ObjectProperty.hom_ext _ rfl⟩
      map_star _ := ObjectProperty.hom_ext _ rfl }
  inv :=
    { F := (F.restrict V).U.lift (V.lift F.U.ι fun Z ↦ h _ Z.2) fun Z ↦ Z.2
      additive := ⟨ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ rfl)⟩
      map_star _ := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ rfl) }
  hom_inv_id := rfl
  inv_hom_id := rfl

end KaroubiFiltration

section Asymptotic

open Filter Topology AsymptoticCategory AsymptoticObject

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X]

variable (π X) in

protected def asymptoticInvolution : Compression.StrictInvolution (HSFormal.AsymptoticCategory π X) where
  star := HSFormal.AsymptoticCategory.transpose
  star_comp := transpose_comp
  star_id := transpose_id
  star_add := transpose_add
  star_star := transpose_transpose

@[simp] lemma asymptoticInvolution_star.{_lu0} : ∀ {H : Type _lu0} [Group.{_lu0} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] (π : (i : ℕ) → MonoidHom.{0, _lu0} (G i) H) (X : Type) [MulAction.{_lu0, 0} H X] [PseudoEMetricSpace.{0} X] {X_1 Y : HSFormal.AsymptoticCategory.{0, _lu0} π X} (φ : Quiver.Hom.{0, 0} X_1 Y), Eq.{1} (HSFormal.Compression.StrictInvolution.star.{0, 0} (HSFormal.LTheory.asymptoticInvolution.{_lu0} π X) φ) (HSFormal.AsymptoticCategory.transpose.{0, _lu0} φ) := by intros; rfl
variable (π X) in

protected def asymptoticInvCat : LTheory.InvCat where
  carrier := HSFormal.AsymptoticCategory π X
  inv := LTheory.asymptoticInvolution π X
  unitary A B := ⟨{ toBinaryBicone := HSFormal.AsymptoticCategory.biprodBicone A B
                    isBilimit := isBinaryBilimitOfTotal _ (HSFormal.AsymptoticCategory.biprodBicone_total A B)
                    star_inl := rfl
                    star_inr := rfl }⟩

variable {S : Set X}

open scoped Classical in

theorem supportProperty_iff_inIdeal_id {A : HSFormal.AsymptoticCategory π X} :
    AsymptoticCategory.supportProperty S A ↔ AsymptoticCategory.InIdeal S (𝟙 A) := by
  refine ⟨fun h ↦ ⟨A, h, 𝟙 A, 𝟙 A, by simp⟩, fun h ↦ ?_⟩
  have h₁ : AsymptoticCategory.InIdeal S (AsymptoticCategory.functor.map (𝟙 A.as)) := by
    rw [CategoryTheory.Functor.map_id]
    exact h
  have h' := (inIdeal_map_iff (𝟙 A.as)).mp h₁
  refine tendsto_zero_of_le h' fun i ↦ iSup_le fun b ↦ ?_
  have hb : (𝟙 A.as : A.as ⟶ A.as).1 i b b ≠ 0 := by
    change (1 : Matrix (Fin (A.as.rank i) × G i) (Fin (A.as.rank i) × G i) ℚ) b b ≠ 0
    simp
  exact ((endpointDist_le_iff.mp le_rfl) b b hb).1

protected instance (S : Set X) : LTheory.IsAdditiveSub (AsymptoticCategory.supportProperty (π := π) S) where
  of_iso e hA := supportProperty_iff_inIdeal_id.mpr ⟨_, hA, e.inv, e.hom, e.inv_hom_id.symm⟩
  exists_zero := ⟨AsymptoticCategory.functor.obj AsymptoticObject.zeroObj, AsymptoticCategory.functor.map_isZero isZero_zeroObj, isSupported_zeroObj⟩
  biprod_mem b hb hA hB := supportProperty_iff_inIdeal_id.mpr <| by
    rw [← IsBilimit.binary_total hb]
    exact AsymptoticCategory.InIdeal.add ⟨_, hA, _, _, rfl⟩ ⟨_, hB, _, _, rfl⟩

variable (π) in

protected def supportKaroubiFiltration (S : Set X) : LTheory.KaroubiFiltration (LTheory.asymptoticInvCat π X) where
  U := AsymptoticCategory.supportProperty S
  additive := inferInstanceAs (LTheory.IsAdditiveSub (AsymptoticCategory.supportProperty (π := π) S))
  filt := AsymptoticCategory.supportFiltration S
  star_ιE A σ hσ := (supportFiltration_transpose A σ hσ).1
  star_ιU A σ hσ := (supportFiltration_transpose A σ hσ).2

theorem supportKaroubiFiltration_sub_carrier :
    (LTheory.supportKaroubiFiltration π S).sub.carrier = AsymptoticCategory.SupportCategory π S := rfl

protected def supportFiltrationHom {S T : Set X} (h : S ⊆ T) :
    LTheory.FiltrationHom (LTheory.supportKaroubiFiltration π S) (LTheory.supportKaroubiFiltration π T) :=
  ⟨𝟙 _, fun _ hA ↦ AsymptoticObject.IsSupported.mono h hA⟩

protected instance (S : Set X) : (LTheory.supportKaroubiFiltration π S).U.IsStableUnderRetracts :=
  ⟨fun e h ↦ supportProperty_iff_inIdeal_id.mpr ⟨_, h, e.i, e.r, e.retract.symm⟩⟩

variable (π) in

protected def supportRestrictFiltration (Y A : Set X) :
    LTheory.KaroubiFiltration (LTheory.supportKaroubiFiltration π A).sub :=
  (LTheory.supportKaroubiFiltration π Y).restrict (LTheory.supportKaroubiFiltration π A).U

private def supportRestrictHom {Y A B : Set X} (h : Y ⊆ B) :
    LTheory.FiltrationHom (LTheory.supportRestrictFiltration π Y A) (LTheory.supportKaroubiFiltration π B) :=
  (LTheory.KaroubiFiltration.restrictHom _ _).comp (LTheory.supportFiltrationHom h)

protected def supportRestrictSubIso {Y A : Set X} (h : Y ⊆ A) :
    (LTheory.supportRestrictFiltration π Y A).sub ≅ (LTheory.supportKaroubiFiltration π Y).sub :=
  LTheory.KaroubiFiltration.restrictSubIso _ _ fun _ hZ ↦ AsymptoticObject.IsSupported.mono h hZ

variable (π) in

protected abbrev exteriorInvCat (Z : Set X) : LTheory.InvCat := (LTheory.supportKaroubiFiltration π Z).quot

theorem exteriorInvCat_carrier (Z : Set X) : (LTheory.exteriorInvCat π Z).carrier = HSFormal.ExteriorCategory π Z :=
  rfl

theorem exteriorInvCat_proj (Z : Set X) :
    (LTheory.supportKaroubiFiltration π Z).proj.F = HSFormal.ExteriorCategory.functor := rfl

theorem exteriorInvCat_star {Z : Set X} {A B : HSFormal.AsymptoticCategory π X} (φ : A ⟶ B) :
    (LTheory.exteriorInvCat π Z).inv.star (HSFormal.ExteriorCategory.functor.map φ) =
      HSFormal.ExteriorCategory.functor.map (HSFormal.AsymptoticCategory.transpose φ) := rfl

end Asymptotic

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.LTheory.Pairs
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

universe v v' u u'

variable {V : Type u} [Category.{v} V] [Preadditive V] (J : Compression.StrictInvolution V) (N : ℤ)

section KarEquiv

variable {X Y Z : ChainComplex V ℤ}

protected def IsKarEquiv (e : X ⟶ X) (e' : Y ⟶ Y) (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, (CategoryTheory.CategoryStruct.comp e' (CategoryTheory.CategoryStruct.comp g e)) = g ∧ Nonempty (Homotopy ((CategoryTheory.CategoryStruct.comp g f)) e') ∧
    Nonempty (Homotopy ((CategoryTheory.CategoryStruct.comp f g)) e)

variable {J N} in
lemma isPoincare_iff {C : ChainComplex V ℤ} {p : C ⟶ C} {φ : Compression.dualComplex J N C ⟶ C} :
    LTheory.IsPoincare J N p φ ↔ LTheory.IsKarEquiv (Compression.dualHom J N p) p φ := Iff.rfl

namespace IsKarEquiv

variable {e : X ⟶ X} {e' : Y ⟶ Y} {e'' : Z ⟶ Z} {f f' : X ⟶ Y}

lemma of_homotopy (h : LTheory.IsKarEquiv e e' f) (H : Homotopy f f') : LTheory.IsKarEquiv e e' f' := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  exact ⟨g, hg, ⟨((Homotopy.refl g).comp H).symm.trans H₁⟩,
    ⟨(H.comp (Homotopy.refl g)).symm.trans H₂⟩⟩

lemma of_eq (h : LTheory.IsKarEquiv e e' f) (hf : f = f') : LTheory.IsKarEquiv e e' f' := hf ▸ h

lemma neg (h : LTheory.IsKarEquiv e e' f) : LTheory.IsKarEquiv e e' (-f) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  exact ⟨-g, by simp [hg], ⟨LTheory.homotopyCongr H₁ (by simp) rfl⟩,
    ⟨LTheory.homotopyCongr H₂ (by simp) rfl⟩⟩

lemma comp {g : Y ⟶ Z} (hf : LTheory.IsKarEquiv e e' f) (hg : LTheory.IsKarEquiv e' e'' g) (he : (CategoryTheory.CategoryStruct.comp e e) = e)
    (he' : (CategoryTheory.CategoryStruct.comp e' e') = e') (he'' : (CategoryTheory.CategoryStruct.comp e'' e'') = e'') : LTheory.IsKarEquiv e e'' ((CategoryTheory.CategoryStruct.comp f g)) := by
  obtain ⟨f', hf', ⟨F₁⟩, ⟨F₂⟩⟩ := hf
  obtain ⟨g', hg', ⟨G₁⟩, ⟨G₂⟩⟩ := hg
  have h₁ : (CategoryTheory.CategoryStruct.comp f' e) = f' := by rw [← hf']; simp [he]
  have h₂ : (CategoryTheory.CategoryStruct.comp e' f') = f' := by rw [← hf', ← assoc, he']
  have h₃ : (CategoryTheory.CategoryStruct.comp g' e') = g' := by rw [← hg']; simp [he']
  have h₄ : (CategoryTheory.CategoryStruct.comp e'' g') = g' := by rw [← hg', ← assoc, he'']
  refine ⟨(CategoryTheory.CategoryStruct.comp g' f'), by simp [reassoc_of% h₄, h₁], ⟨?_⟩, ⟨?_⟩⟩
  · exact (LTheory.homotopyCongr ((Homotopy.refl g').comp (F₁.comp (Homotopy.refl g))) (by simp)
      (by simp [reassoc_of% h₃])).trans G₁
  · exact (LTheory.homotopyCongr ((Homotopy.refl f).comp (G₂.comp (Homotopy.refl f'))) (by simp)
      (by simp [h₂])).trans F₂

lemma conjIso (h : LTheory.IsKarEquiv e e' f) {X' : ChainComplex V ℤ} (α : X ≅ X') :
    LTheory.IsKarEquiv ((CategoryTheory.CategoryStruct.comp α.inv (CategoryTheory.CategoryStruct.comp e α.hom))) e' ((CategoryTheory.CategoryStruct.comp α.inv f)) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  refine ⟨(CategoryTheory.CategoryStruct.comp g α.hom), by simp [reassoc_of% hg], ⟨LTheory.homotopyCongr H₁ (by simp) rfl⟩,
    ⟨LTheory.homotopyCongr ((H₂.compLeft α.inv).compRight α.hom) (by simp) (by simp)⟩⟩

lemma map {W : Type u'} [Category.{v'} W] [Preadditive W] (F : V ⥤ W) [F.Additive]
    (h : LTheory.IsKarEquiv e e' f) :
    LTheory.IsKarEquiv ((F.mapHomologicalComplex _).map e) ((F.mapHomologicalComplex _).map e')
      ((F.mapHomologicalComplex _).map f) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  exact ⟨(F.mapHomologicalComplex _).map g, by simp only [← Functor.map_comp, hg],
    ⟨LTheory.homotopyCongr (F.mapHomotopy H₁) (Functor.map_comp _ _ _) rfl⟩,
    ⟨LTheory.homotopyCongr (F.mapHomotopy H₂) (Functor.map_comp _ _ _) rfl⟩⟩

end IsKarEquiv

end KarEquiv

section ConeLemmas

variable {J}

lemma star_injective {X Y : V} : Function.Injective (J.star : (X ⟶ Y) → (Y ⟶ X)) :=
  fun f g h ↦ by rw [← J.star_star f, h, J.star_star]

lemma star_f_XIsoOfEq {K L : ChainComplex V ℤ} (f : K ⟶ L) {a a' : ℤ} (h : a = a') :
    (CategoryTheory.CategoryStruct.comp (J.star (f.f a)) ((K.XIsoOfEq h).hom)) = (CategoryTheory.CategoryStruct.comp ((L.XIsoOfEq h).hom) (J.star (f.f a'))) := by
  subst h; simp

lemma star_f_XIsoOfEq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {K L : ChainComplex.{_lu0, _lu1, 0} V ℤ} (f : Quiver.Hom.{_lu0, max _lu1 _lu0} K L) {a a' : ℤ} (h : Eq.{1} a a') {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} K a') Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f a)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} K h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} L h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f a')) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_f_XIsoOfEq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_d_XIsoOfEq (K : ChainComplex V ℤ) {a a' : ℤ} (b : ℤ) (h : a = a') :
    (CategoryTheory.CategoryStruct.comp (J.star (K.d a b)) ((K.XIsoOfEq h).hom)) = J.star (K.d a' b) := by
  subst h; simp

lemma star_d_XIsoOfEq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} (K : ChainComplex.{_lu0, _lu1, 0} V ℤ) {a a' : ℤ} (b : ℤ) (h : Eq.{1} a a') {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} K a') Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} K a b)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} K h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} K a' b)) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_d_XIsoOfEq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma XIsoOfEq_star_d (K : ChainComplex V ℤ) {a a' b b' : ℤ} (ha : a = a') (hb : b = b') :
    (CategoryTheory.CategoryStruct.comp ((K.XIsoOfEq hb).hom) (J.star (K.d a' b'))) = (CategoryTheory.CategoryStruct.comp (J.star (K.d a b)) ((K.XIsoOfEq ha).hom)) := by
  subst ha hb; simp

lemma XIsoOfEq_star_d_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} (K : ChainComplex.{_lu0, _lu1, 0} V ℤ) {a a' b b' : ℤ} (ha : Eq.{1} a a') (hb : Eq.{1} b b') {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} K a') Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} K hb)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} K a' b')) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} K a b)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} K ha)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.XIsoOfEq_star_d.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
variable (J) in

protected def dualIso {C D : ChainComplex V ℤ} (e : C ≅ D) : Compression.dualComplex J N D ≅ Compression.dualComplex J N C where
  hom := Compression.dualHom J N e.hom
  inv := Compression.dualHom J N e.inv
  hom_inv_id := by rw [← dualHom_comp, e.inv_hom_id, dualHom_id]
  inv_hom_id := by rw [← dualHom_comp, e.hom_inv_id, dualHom_id]

@[simp] lemma dualIso_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : CategoryTheory.Iso.{_lu0, max _lu1 _lu0} C D), Eq.{_lu0 + 1} (CategoryTheory.Iso.hom.{_lu0, max _lu0 _lu1} (HSFormal.LTheory.dualIso.{_lu0, _lu1} J N e)) (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (CategoryTheory.Iso.hom.{_lu0, max _lu1 _lu0} e)) := by intros; rfl
@[simp] lemma dualIso_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : CategoryTheory.Iso.{_lu0, max _lu1 _lu0} C D), Eq.{_lu0 + 1} (CategoryTheory.Iso.inv.{_lu0, max _lu0 _lu1} (HSFormal.LTheory.dualIso.{_lu0, _lu1} J N e)) (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (CategoryTheory.Iso.inv.{_lu0, max _lu1 _lu0} e)) := by intros; rfl
lemma down_rel_sub (r : ℤ) : (ComplexShape.down ℤ).Rel (N + 1 - r) (N - r) := by
  simp only [ComplexShape.down_Rel]; omega

lemma down_exists_rel (k : ℤ) : ∃ i, (ComplexShape.down ℤ).Rel i k := ⟨k + 1, rfl⟩

end ConeLemmas

section RelTop

variable {J N} {B D : ChainComplex V ℤ} {j : B ⟶ D} {φ : Compression.dualComplex J N B ⟶ B}

protected def relTop (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) (r : ℤ) : D.X (N + 1 - r) ⟶ D.X r :=
  (CategoryTheory.CategoryStruct.comp ((D.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom) (H.hom (r - 1) r))

lemma relTop_eq (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) (s r : ℤ) (h : s + 1 = r) :
    LTheory.relTop H r = (CategoryTheory.CategoryStruct.comp ((D.XIsoOfEq (by omega : N + 1 - r = N - s)).hom) (H.hom s r)) := by
  obtain rfl : s = r - 1 := by omega
  rfl

lemma relTop_comm (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) (r r' : ℤ)
    (h : (ComplexShape.down ℤ).Rel r r') :
    (CategoryTheory.CategoryStruct.comp (LTheory.relTop H r) (D.d r r')) = ((CategoryTheory.CategoryStruct.comp ((Compression.dualComplex J (N + 1) D).d r r') (LTheory.relTop H r')) :
      D.X (N + 1 - r) ⟶ D.X r') +
      (CategoryTheory.CategoryStruct.comp ((D.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h; omega : N + 1 - r = N - r')).hom) (((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))).f r')) := by
  obtain rfl : r = r' + 1 := by simp only [ComplexShape.down_Rel] at h; omega
  have hc : (CategoryTheory.CategoryStruct.comp (H.hom r' (r' + 1)) (D.d (r' + 1) r')) = ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))).f r' -
      (CategoryTheory.CategoryStruct.comp ((Compression.dualComplex J N D).d r' (r' - 1)) (H.hom (r' - 1) r')) := by
    rw [H.comm r', dNext_eq _ (show (ComplexShape.down ℤ).Rel r' (r' - 1) by simp),
      prevD_eq _ h, zero_f, add_zero]
    abel
  rw [relTop_eq H r' _ rfl, relTop_eq H (r' - 1) r' (by omega), assoc, hc]
  simp only [dualComplex_d, comp_sub, Linear.units_smul_comp, Linear.comp_units_smul,
    XIsoOfEq_star_d_assoc D (show N + 1 - r' = N - (r' - 1) by omega)
      (show N + 1 - (r' + 1) = N - r' by omega)]
  rw [Int.negOnePow_succ, Units.neg_smul]
  abel

lemma star_comp_relTop (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) {pD : D ⟶ D}
    (hH : ∀ r r', (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N pD).f r) (H.hom r r')) = H.hom r r') (r : ℤ) :
    (CategoryTheory.CategoryStruct.comp (J.star (pD.f (N + 1 - r))) (LTheory.relTop H r)) = LTheory.relTop H r := by
  rw [LTheory.relTop, star_f_XIsoOfEq_assoc, ← dualHom_f, hH]

end RelTop

section Cone

variable [HasBinaryBiproducts V] {B D B' D' B'' D'' : ChainComplex V ℤ} (j : B ⟶ D)

protected abbrev cone : ChainComplex V ℤ := homotopyCofiber j

namespace cone

open homotopyCofiber

variable {J}

lemma fstX_eq {i k k' : ℤ} (h : (ComplexShape.down ℤ).Rel i k)
    (h' : (ComplexShape.down ℤ).Rel i k') :
    fstX j i k' h' = (CategoryTheory.CategoryStruct.comp (fstX j i k h) ((B.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h h'; omega)).hom)) := by
  obtain rfl : k' = k := by simp only [ComplexShape.down_Rel] at h h'; omega
  simp

lemma inlX_eq {i k k' : ℤ} (h : (ComplexShape.down ℤ).Rel i k)
    (h' : (ComplexShape.down ℤ).Rel i k') :
    inlX j k' i h' = (CategoryTheory.CategoryStruct.comp ((B.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h h'; omega)).hom) (inlX j k i h)) := by
  obtain rfl : k' = k := by simp only [ComplexShape.down_Rel] at h h'; omega
  simp

lemma id_X (i k : ℤ) (h : (ComplexShape.down ℤ).Rel i k) :
    𝟙 ((LTheory.cone j).X i) = (CategoryTheory.CategoryStruct.comp (fstX j i k h) (inlX j k i h)) + (CategoryTheory.CategoryStruct.comp (sndX j i) (inrX j i)) := by
  apply ext_to_X j i k h <;> simp

@[simp]
lemma star_fstX_inlX (i k : ℤ) (h : (ComplexShape.down ℤ).Rel i k) :
    (CategoryTheory.CategoryStruct.comp (J.star (fstX j i k h)) (J.star (inlX j k i h))) = 𝟙 _ := by
  rw [← J.star_comp, inlX_fstX, J.star_id]

@[simp] lemma star_fstX_inlX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D) (i k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} B k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j i k h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} j k i h)) h_1)) h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.cone.star_fstX_inlX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_fstX_inrX (i k : ℤ) (h : (ComplexShape.down ℤ).Rel i k) :
    (CategoryTheory.CategoryStruct.comp (J.star (fstX j i k h)) (J.star (inrX j i))) = 0 := by
  rw [← J.star_comp, inrX_fstX, J.star_zero]

@[simp] lemma star_fstX_inrX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D) (i k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} D i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j i k h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} j i)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.cone.star_fstX_inrX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_sndX_inlX (i k : ℤ) (h : (ComplexShape.down ℤ).Rel i k) :
    (CategoryTheory.CategoryStruct.comp (J.star (sndX j i)) (J.star (inlX j k i h))) = 0 := by
  rw [← J.star_comp, inlX_sndX, J.star_zero]

@[simp] lemma star_sndX_inlX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D) (i k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} B k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j i)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} j k i h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.cone.star_sndX_inlX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_sndX_inrX (i : ℤ) : (CategoryTheory.CategoryStruct.comp (J.star (sndX j i)) (J.star (inrX j i))) = 𝟙 _ := by
  rw [← J.star_comp, inrX_sndX, J.star_id]

@[simp] lemma star_sndX_inrX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D) (i : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} D i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j i)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} j i)) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.cone.star_sndX_inrX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_fstX_inlX' {i k k' : ℤ} (h : (ComplexShape.down ℤ).Rel i k)
    (h' : (ComplexShape.down ℤ).Rel i k') :
    (CategoryTheory.CategoryStruct.comp (J.star (fstX j i k h)) (J.star (inlX j k' i h'))) =
      (B.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h h'; omega)).hom := by
  obtain rfl : k' = k := by simp only [ComplexShape.down_Rel] at h h'; omega
  simp

lemma star_fstX_inlX'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D) {i k k' : ℤ} (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) (h' : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k') {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} B k') Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j i k h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} j k' i h')) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} B (Decidable.byContradiction fun (a : ¬Eq.{1} k k') => HSFormal.LTheory.cone.fstX_eq._proof_1 (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ i k) h) (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ i k') h') a))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.cone.star_fstX_inlX'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ext_star {A : V} (i k : ℤ) (h : (ComplexShape.down ℤ).Rel i k) {f g : (LTheory.cone j).X i ⟶ A}
    (h₁ : (CategoryTheory.CategoryStruct.comp (J.star (fstX j i k h)) f) = (CategoryTheory.CategoryStruct.comp (J.star (fstX j i k h)) g))
    (h₂ : (CategoryTheory.CategoryStruct.comp (J.star (sndX j i)) f) = (CategoryTheory.CategoryStruct.comp (J.star (sndX j i)) g)) : f = g := by
  have e (x : (LTheory.cone j).X i ⟶ A) : x = (CategoryTheory.CategoryStruct.comp (J.star (inlX j k i h)) (CategoryTheory.CategoryStruct.comp (J.star (fstX j i k h)) x)) +
      (CategoryTheory.CategoryStruct.comp (J.star (inrX j i)) (CategoryTheory.CategoryStruct.comp (J.star (sndX j i)) x)) := by
    rw [← assoc, ← assoc, ← J.star_comp, ← J.star_comp, ← add_comp, ← J.star_add,
      ← id_X]
    simp
  rw [e f, e g, h₁, h₂]

lemma star_fstX_d (i i' k : ℤ) (hi : (ComplexShape.down ℤ).Rel i i')
    (hk : (ComplexShape.down ℤ).Rel i' k) :
    (CategoryTheory.CategoryStruct.comp (J.star (fstX j i' k hk)) (J.star ((LTheory.cone j).d i i'))) =
      -(CategoryTheory.CategoryStruct.comp (J.star (B.d i' k)) (J.star (fstX j i i' hi))) := by
  rw [← J.star_comp, homotopyCofiber_d, d_fstX j i i' k hi hk, J.star_neg, J.star_comp]

lemma star_fstX_d_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D) (i i' k : ℤ) (hi : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i i') (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i' k) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j i' k hk)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) i i')) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Neg.neg.{_lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} B i' k)) (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j i i' hi)))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.cone.star_fstX_d.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_sndX_d (i i' : ℤ) (hi : (ComplexShape.down ℤ).Rel i i') :
    (CategoryTheory.CategoryStruct.comp (J.star (sndX j i')) (J.star ((LTheory.cone j).d i i'))) =
      (CategoryTheory.CategoryStruct.comp (J.star (j.f i')) (J.star (fstX j i i' hi))) + (CategoryTheory.CategoryStruct.comp (J.star (D.d i i')) (J.star (sndX j i))) := by
  rw [← J.star_comp, homotopyCofiber_d, d_sndX j i i' hi, J.star_add, J.star_comp, J.star_comp]

lemma star_sndX_d_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D) (i i' : ℤ) (hi : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i i') {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j i')) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) i i')) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} j i')) (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j i i' hi))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} D i i')) (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j i)))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.cone.star_sndX_d.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end cone

open homotopyCofiber

variable {J} {j} {j' : B' ⟶ D'} {j'' : B'' ⟶ D''}

protected def coneMap (m : B ⟶ B') (n : D ⟶ D') (h : (CategoryTheory.CategoryStruct.comp m j') = (CategoryTheory.CategoryStruct.comp j n)) : LTheory.cone j ⟶ LTheory.cone j' :=
  desc j ((CategoryTheory.CategoryStruct.comp n (inr j')))
    (LTheory.homotopyCongr ((inrCompHomotopy j' down_exists_rel).compLeft m) (by rw [reassoc_of% h])
      (by simp))

section coneMap

variable {m m' : B ⟶ B'} {n n' : D ⟶ D'} (h : (CategoryTheory.CategoryStruct.comp m j') = (CategoryTheory.CategoryStruct.comp j n)) (h' : (CategoryTheory.CategoryStruct.comp m' j') = (CategoryTheory.CategoryStruct.comp j n'))

@[simp]
lemma inlX_coneMap_f (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    (CategoryTheory.CategoryStruct.comp (inlX j k i hk) ((LTheory.coneMap m n h).f i)) = (CategoryTheory.CategoryStruct.comp (m.f k) (inlX j' k i hk)) := by
  simp [LTheory.coneMap, inlX_desc_f _ _ _ _ _ hk, inrCompHomotopy_hom _ _ _ _ hk]

@[simp] lemma inlX_coneMap_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D B' D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D} {j' : Quiver.Hom.{_lu0, max _lu1 _lu0} B' D'} {m : Quiver.Hom.{_lu0, max _lu1 _lu0} B B'} {n : Quiver.Hom.{_lu0, max _lu1 _lu0} D D'} (h : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} m j') (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} j n)) (i k : ℤ) (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j') i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} j k i hk) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.coneMap.{_lu0, _lu1} m n h) i) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} m k) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} j' k i hk) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.inlX_coneMap_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inrX_coneMap_f (i : ℤ) : (CategoryTheory.CategoryStruct.comp (inrX j i) ((LTheory.coneMap m n h).f i)) = (CategoryTheory.CategoryStruct.comp (n.f i) (inrX j' i)) := by
  simp [LTheory.coneMap, inrX_desc_f]

@[simp] lemma inrX_coneMap_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D B' D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D} {j' : Quiver.Hom.{_lu0, max _lu1 _lu0} B' D'} {m : Quiver.Hom.{_lu0, max _lu1 _lu0} B B'} {n : Quiver.Hom.{_lu0, max _lu1 _lu0} D D'} (h : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} m j') (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} j n)) (i : ℤ) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j') i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} j i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.coneMap.{_lu0, _lu1} m n h) i) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} n i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} j' i) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.inrX_coneMap_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma coneMap_f_fstX (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    (CategoryTheory.CategoryStruct.comp ((LTheory.coneMap m n h).f i) (fstX j' i k hk)) = (CategoryTheory.CategoryStruct.comp (fstX j i k hk) (m.f k)) := by
  apply ext_from_X j k i hk <;> simp

@[simp] lemma coneMap_f_fstX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D B' D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D} {j' : Quiver.Hom.{_lu0, max _lu1 _lu0} B' D'} {m : Quiver.Hom.{_lu0, max _lu1 _lu0} B B'} {n : Quiver.Hom.{_lu0, max _lu1 _lu0} D D'} (h : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} m j') (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} j n)) (i k : ℤ) (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} B' k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.coneMap.{_lu0, _lu1} m n h) i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j' i k hk) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j i k hk) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} m k) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.coneMap_f_fstX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma coneMap_f_sndX (i : ℤ) : (CategoryTheory.CategoryStruct.comp ((LTheory.coneMap m n h).f i) (sndX j' i)) = (CategoryTheory.CategoryStruct.comp (sndX j i) (n.f i)) := by
  apply ext_from_X j (i - 1) i (by simp) <;> simp

@[simp] lemma coneMap_f_sndX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D B' D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D} {j' : Quiver.Hom.{_lu0, max _lu1 _lu0} B' D'} {m : Quiver.Hom.{_lu0, max _lu1 _lu0} B B'} {n : Quiver.Hom.{_lu0, max _lu1 _lu0} D D'} (h : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} m j') (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} j n)) (i : ℤ) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} D' i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.coneMap.{_lu0, _lu1} m n h) i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j' i) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} n i) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.coneMap_f_sndX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma coneMap_f (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    (LTheory.coneMap m n h).f i =
      (CategoryTheory.CategoryStruct.comp (fstX j i k hk) (CategoryTheory.CategoryStruct.comp (m.f k) (inlX j' k i hk))) + (CategoryTheory.CategoryStruct.comp (sndX j i) (CategoryTheory.CategoryStruct.comp (n.f i) (inrX j' i))) := by
  conv_lhs => rw [← id_comp ((LTheory.coneMap m n h).f i), LTheory.cone.id_X j i k hk]
  simp

lemma star_coneMap_f (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    J.star ((LTheory.coneMap m n h).f i) = (CategoryTheory.CategoryStruct.comp (J.star (inlX j' k i hk)) (CategoryTheory.CategoryStruct.comp (J.star (m.f k)) (J.star (fstX j i k hk)))) + (CategoryTheory.CategoryStruct.comp (J.star (inrX j' i)) (CategoryTheory.CategoryStruct.comp (J.star (n.f i)) (J.star (sndX j i)))) := by
  rw [coneMap_f h i k hk]
  simp only [J.star_add, J.star_comp, assoc]

lemma coneMap_comp {m₂ : B' ⟶ B''} {n₂ : D' ⟶ D''} (h₂ : (CategoryTheory.CategoryStruct.comp m₂ j'') = (CategoryTheory.CategoryStruct.comp j' n₂)) :
    (CategoryTheory.CategoryStruct.comp (LTheory.coneMap m n h) (LTheory.coneMap m₂ n₂ h₂)) =
      LTheory.coneMap ((CategoryTheory.CategoryStruct.comp m m₂)) ((CategoryTheory.CategoryStruct.comp n n₂)) (by rw [assoc, h₂, reassoc_of% h]) := by
  ext i
  apply ext_from_X j (i - 1) i (by simp) <;> simp

lemma coneMap_idem {m : B ⟶ B} {n : D ⟶ D} (h : (CategoryTheory.CategoryStruct.comp m j) = (CategoryTheory.CategoryStruct.comp j n)) (hm : (CategoryTheory.CategoryStruct.comp m m) = m)
    (hn : (CategoryTheory.CategoryStruct.comp n n) = n) : (CategoryTheory.CategoryStruct.comp (LTheory.coneMap m n h) (LTheory.coneMap m n h)) = LTheory.coneMap m n h := by
  simp [coneMap_comp, hm, hn]

lemma coneMap_add :
    LTheory.coneMap (m + m') (n + n') (by simp [h, h']) = LTheory.coneMap m n h + LTheory.coneMap m' n' h' := by
  ext i
  apply ext_from_X j (i - 1) i (by simp) <;> simp

lemma coneMap_zero :
    LTheory.coneMap (0 : B ⟶ B') (0 : D ⟶ D') (by simp) = (0 : LTheory.cone j ⟶ LTheory.cone j') := by
  ext i
  apply ext_from_X j (i - 1) i (by simp) <;> simp

end coneMap

variable (j j') in

protected def coneNullHomotopy (t : D ⟶ B') :
    Homotopy (LTheory.coneMap (j := j) (j' := j') ((CategoryTheory.CategoryStruct.comp j t)) ((CategoryTheory.CategoryStruct.comp t j')) (by simp)) 0 where
  hom i i' :=
    if hi : (ComplexShape.down ℤ).Rel i' i then (CategoryTheory.CategoryStruct.comp (sndX j i) (CategoryTheory.CategoryStruct.comp (t.f i) (inlX j' i i' hi))) else 0
  zero i i' hi := dif_neg hi
  comm i := by
    have h₁ : (ComplexShape.down ℤ).Rel i (i - 1) := by simp
    have h₂ : (ComplexShape.down ℤ).Rel (i - 1) (i - 1 - 1) := by simp
    rw [dNext_eq _ h₁, prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp),
      dif_pos h₁, dif_pos (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    apply ext_from_X j (i - 1) i h₁
    · simp [homotopyCofiber_d, inlX_d_assoc j i (i - 1) (i - 1 - 1) h₁ h₂]
    · simp only [homotopyCofiber_d, inrX_d_assoc, assoc, inrX_coneMap_f, comp_f, zero_f,
        add_zero, comp_add, inrX_sndX_assoc]
      rw [inlX_d j' (i + 1) i (i - 1) (by simp) h₁, comp_add, comp_neg, t.comm_assoc]
      abel

protected def coneHomotopy (t : D ⟶ B') {m m' : B ⟶ B'} {n n' : D ⟶ D'} (h : (CategoryTheory.CategoryStruct.comp m j') = (CategoryTheory.CategoryStruct.comp j n))
    (h' : (CategoryTheory.CategoryStruct.comp m' j') = (CategoryTheory.CategoryStruct.comp j n')) (hm : m = (CategoryTheory.CategoryStruct.comp j t) + m') (hn : n = (CategoryTheory.CategoryStruct.comp t j') + n') :
    Homotopy (LTheory.coneMap m n h) (LTheory.coneMap m' n' h') :=
  LTheory.homotopyCongr ((LTheory.coneNullHomotopy j j' t).add (Homotopy.refl (LTheory.coneMap m' n' h')))
    (by subst hm hn; rw [coneMap_add]) (zero_add _)

end Cone

section Dual

variable [HasBinaryBiproducts V] {B D K B' D' : ChainComplex V ℤ} (j : B ⟶ D)

open homotopyCofiber

variable {J N}

protected def bdInc : Compression.dualComplex J N B ⟶ Compression.dualComplex J (N + 1) (LTheory.cone j) where
  f r := r.negOnePow • J.star (fstX j (N + 1 - r) (N - r) (down_rel_sub N r))
  comm' r r' h := by
    obtain rfl : r = r' + 1 := by simp only [ComplexShape.down_Rel] at h; omega
    apply star_injective (J := J)
    simp only [dualComplex_d, J.star_comp, J.star_units_smul, J.star_star, Linear.units_smul_comp,
      Linear.comp_units_smul, smul_smul, homotopyCofiber_d]
    rw [d_fstX j _ _ _ (by simp only [ComplexShape.down_Rel]; omega),
      LTheory.cone.fstX_eq j (down_rel_sub N r') (by simp only [ComplexShape.down_Rel]; omega), assoc,
      XIsoOfEq_hom_comp_d, Int.negOnePow_succ]
    simp

@[simp]
lemma bdInc_f (r : ℤ) :
    (LTheory.bdInc (J := J) (N := N) j).f r =
      r.negOnePow • J.star (fstX j (N + 1 - r) (N - r) (down_rel_sub N r)) :=
  rfl

variable {j} in
lemma bdInc_comp_dualHom_coneMap {j' : B' ⟶ D'} {m : B ⟶ B'} {n : D ⟶ D'}
    (h : (CategoryTheory.CategoryStruct.comp m j') = (CategoryTheory.CategoryStruct.comp j n)) :
    (CategoryTheory.CategoryStruct.comp (LTheory.bdInc (J := J) (N := N) j') (Compression.dualHom J (N + 1) (LTheory.coneMap m n h))) =
      (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N m) (LTheory.bdInc j)) := by
  ext r
  simp only [comp_f, bdInc_f, dualHom_f, Linear.units_smul_comp, Linear.comp_units_smul,
    ← J.star_comp, coneMap_f_fstX]

protected def coneDualFst (k : K ⟶ B) (hk : (CategoryTheory.CategoryStruct.comp k j) = 0) :
    Compression.dualComplex J (N + 1) (LTheory.cone j) ⟶ Compression.dualComplex J N K where
  f r := r.negOnePow • (CategoryTheory.CategoryStruct.comp (J.star (inlX j (N - r) (N + 1 - r) (down_rel_sub N r))) (J.star (k.f (N - r))))
  comm' r r' h := by
    obtain rfl : r = r' + 1 := by simp only [ComplexShape.down_Rel] at h; omega
    have hk' (i : ℤ) {Z : V} (g : D.X i ⟶ Z) : (CategoryTheory.CategoryStruct.comp (k.f i) (CategoryTheory.CategoryStruct.comp (j.f i) g)) = 0 := by
      rw [← comp_f_assoc, hk, zero_f, zero_comp]
    have hij : (ComplexShape.down ℤ).Rel (N + 1 - r') (N + 1 - (r' + 1)) := by
      simp only [ComplexShape.down_Rel]; omega
    apply star_injective (J := J)
    simp only [dualComplex_d, J.star_comp, J.star_units_smul, J.star_star, Linear.units_smul_comp,
      Linear.comp_units_smul, smul_smul, homotopyCofiber_d, assoc]
    rw [LTheory.cone.inlX_eq j hij (down_rel_sub N r')]
    simp only [assoc]
    rw [XIsoOfEq_hom_naturality_assoc, inlX_d j _ _ _ hij (down_rel_sub N (r' + 1))]
    simp only [comp_add, comp_neg, hk', add_zero, k.comm_assoc, XIsoOfEq_hom_comp_d_assoc,
      Int.negOnePow_succ]
    simp

@[simp]
lemma coneDualFst_f (k : K ⟶ B) (hk : (CategoryTheory.CategoryStruct.comp k j) = 0) (r : ℤ) :
    (LTheory.coneDualFst (J := J) (N := N) j k hk).f r =
      r.negOnePow • (CategoryTheory.CategoryStruct.comp (J.star (inlX j (N - r) (N + 1 - r) (down_rel_sub N r))) (J.star (k.f (N - r)))) :=
  rfl

@[simp]
lemma bdInc_comp_coneDualFst (k : K ⟶ B) (hk : (CategoryTheory.CategoryStruct.comp k j) = 0) :
    (CategoryTheory.CategoryStruct.comp (LTheory.bdInc (J := J) (N := N) j) (LTheory.coneDualFst j k hk)) = Compression.dualHom J N k := by
  ext r
  simp [smul_smul]

lemma coneDualFst_comp_bdInc (k : K ⟶ B) (hk : (CategoryTheory.CategoryStruct.comp k j) = 0) (m : B ⟶ K) :
    (CategoryTheory.CategoryStruct.comp (LTheory.coneDualFst (J := J) (N := N) j k hk) (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N m) (LTheory.bdInc j))) =
      Compression.dualHom J (N + 1) (LTheory.coneMap (j := j) (j' := j) ((CategoryTheory.CategoryStruct.comp m k)) 0 (by simp [hk])) := by
  ext r
  simp [star_coneMap_f _ (N + 1 - r) (N - r) (down_rel_sub N r), smul_smul, J.star_comp]

variable {j} {φ : Compression.dualComplex J N B ⟶ B}

protected def relDuality (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) :
    Compression.dualComplex J (N + 1) (LTheory.cone j) ⟶ D where
  f r := (CategoryTheory.CategoryStruct.comp (J.star (inrX j (N + 1 - r))) (LTheory.relTop H r)) +
    (r + 1).negOnePow • (CategoryTheory.CategoryStruct.comp (J.star (inlX j (N - r) (N + 1 - r) (down_rel_sub N r))) (CategoryTheory.CategoryStruct.comp (φ.f r) (j.f r)))
  comm' r r' h := by
    have hr : r = r' + 1 := by simp only [ComplexShape.down_Rel] at h; omega
    apply LTheory.cone.ext_star (J := J) j _ _ (down_rel_sub N r)
    · simp only [dualComplex_d, comp_add, add_comp, assoc, Linear.comp_units_smul,
        Linear.units_smul_comp, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inlX_assoc, zero_comp,
        zero_add, LTheory.cone.star_fstX_d_assoc j _ _ _ (show (ComplexShape.down ℤ).Rel (N + 1 - r')
          (N + 1 - r) by simp only [ComplexShape.down_Rel]; omega), neg_comp,
        LTheory.cone.star_fstX_inlX'_assoc j _ (down_rel_sub N r'), Hom.comm, φ.comm_assoc, comp_zero,
        neg_zero, star_d_XIsoOfEq_assoc]
      subst hr
      simp [Int.negOnePow_succ]
    · simp only [dualComplex_d, comp_add, add_comp, assoc, Linear.comp_units_smul,
        Linear.units_smul_comp, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inlX_assoc, zero_comp,
        add_zero, LTheory.cone.star_sndX_d_assoc j _ _ (show (ComplexShape.down ℤ).Rel (N + 1 - r')
          (N + 1 - r) by simp only [ComplexShape.down_Rel]; omega),
        LTheory.cone.star_fstX_inlX'_assoc j _ (down_rel_sub N r'), LTheory.cone.star_fstX_inrX_assoc,
        relTop_comm H r r' h, comp_zero, smul_zero, add_zero, zero_add, comp_f, dualHom_f,
        star_f_XIsoOfEq_assoc]
      subst hr
      simp [Int.negOnePow_succ, smul_smul]

@[simp]
lemma relDuality_f (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) (r : ℤ) :
    (LTheory.relDuality H).f r = (CategoryTheory.CategoryStruct.comp (J.star (inrX j (N + 1 - r))) (LTheory.relTop H r)) +
      (r + 1).negOnePow • (CategoryTheory.CategoryStruct.comp (J.star (inlX j (N - r) (N + 1 - r) (down_rel_sub N r))) (CategoryTheory.CategoryStruct.comp (φ.f r) (j.f r))) :=
  rfl

@[simp]
lemma bdInc_comp_relDuality (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) :
    (CategoryTheory.CategoryStruct.comp (LTheory.bdInc j) (LTheory.relDuality H)) = -((CategoryTheory.CategoryStruct.comp φ j)) := by
  ext r
  simp [smul_smul, Int.negOnePow_succ]

lemma dualHom_coneMap_comp_relDuality {pB : B ⟶ B} {pD : D ⟶ D} (h : (CategoryTheory.CategoryStruct.comp pB j) = (CategoryTheory.CategoryStruct.comp j pD))
    (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) (hφ : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N pB) φ) = φ)
    (hH : ∀ r r', (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N pD).f r) (H.hom r r')) = H.hom r r') :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J (N + 1) (LTheory.coneMap pB pD h)) (LTheory.relDuality H)) = LTheory.relDuality H := by
  have hφ' (r : ℤ) {Z : V} (g : B.X r ⟶ Z) :
      (CategoryTheory.CategoryStruct.comp (J.star (pB.f (N - r))) (CategoryTheory.CategoryStruct.comp (φ.f r) g)) = (CategoryTheory.CategoryStruct.comp (φ.f r) g) := by
    rw [← dualHom_f, ← comp_f_assoc, hφ]
  ext r
  simp [star_coneMap_f h _ _ (down_rel_sub N r), star_comp_relTop H hH, hφ']

end Dual

lemma comm_of_kar {B D : ChainComplex V ℤ} {pB : B ⟶ B} {pD : D ⟶ D} {j : B ⟶ D}
    (hB : (CategoryTheory.CategoryStruct.comp pB pB) = pB) (hD : (CategoryTheory.CategoryStruct.comp pD pD) = pD) (hj : (CategoryTheory.CategoryStruct.comp pB (CategoryTheory.CategoryStruct.comp j pD)) = j) :
    (CategoryTheory.CategoryStruct.comp pB j) = (CategoryTheory.CategoryStruct.comp j pD) := by
  have h₁ : (CategoryTheory.CategoryStruct.comp pB j) = j := by
    conv_lhs => rw [← hj]
    rw [reassoc_of% hB, hj]
  have h₂ : (CategoryTheory.CategoryStruct.comp j pD) = j := by
    conv_lhs => rw [← hj]
    rw [assoc, assoc, hD, hj]
  rw [h₁, h₂]

variable [HasBinaryBiproducts V]

protected structure SymPair where
  bd : LTheory.SymPoincare J N
  D : ChainComplex V ℤ
  pD : D ⟶ D
  pD_idem : (CategoryTheory.CategoryStruct.comp pD pD) = pD
  support : LTheory.SupportedIn pD 0 (N + 1)
  j : bd.C ⟶ D
  j_kar : (CategoryTheory.CategoryStruct.comp bd.p (CategoryTheory.CategoryStruct.comp j pD)) = j
  δφ : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp bd.φ j))) 0
  δφ_kar : ∀ r r', (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N pD).f r) (CategoryTheory.CategoryStruct.comp (δφ.hom r r') (pD.f r'))) = δφ.hom r r'
  symm : LTheory.IsSymmHomotopy J N δφ
  poincare : LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (LTheory.coneMap bd.p pD (comm_of_kar bd.p_idem pD_idem j_kar)))
    pD (LTheory.relDuality δφ)

namespace SymPair

variable {J N} (X : LTheory.SymPair J N)

@[simp] lemma pD_idem_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (self : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} self) (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} self)) (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} self) := @HSFormal.LTheory.SymPair.pD_idem.{_lu0, _lu1}
@[simp] lemma pD_idem_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (self : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} self) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPair.pD_idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e

protected abbrev coneIdem : LTheory.cone X.j ⟶ LTheory.cone X.j :=
  LTheory.coneMap X.bd.p X.pD (comm_of_kar X.bd.p_idem X.pD_idem X.j_kar)

protected abbrev Ψ : Compression.dualComplex J (N + 1) (LTheory.cone X.j) ⟶ X.D := LTheory.relDuality X.δφ

@[simp]
lemma p_comp_j : (CategoryTheory.CategoryStruct.comp X.bd.p X.j) = X.j := by
  conv_lhs => rw [← X.j_kar]
  rw [X.bd.p_idem_assoc, X.j_kar]

@[simp] lemma p_comp_j_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} X) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} X) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} X) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPair.p_comp_j.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma j_comp_pD : (CategoryTheory.CategoryStruct.comp X.j X.pD) = X.j := by
  conv_lhs => rw [← X.j_kar]
  rw [assoc, assoc, X.pD_idem, X.j_kar]

lemma coneIdem_idem : (CategoryTheory.CategoryStruct.comp X.coneIdem X.coneIdem) = X.coneIdem :=
  coneMap_idem _ X.bd.p_idem X.pD_idem

lemma dualHom_coneIdem_idem :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J (N + 1) X.coneIdem) (Compression.dualHom J (N + 1) X.coneIdem)) =
      Compression.dualHom J (N + 1) X.coneIdem := by
  rw [← dualHom_comp, X.coneIdem_idem]

lemma dualHom_pD_comp_δφ_hom (r r' : ℤ) :
    (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N X.pD).f r) (X.δφ.hom r r')) = X.δφ.hom r r' := by
  conv_lhs => rw [← X.δφ_kar]
  rw [← assoc, ← comp_f, ← dualHom_comp, X.pD_idem, X.δφ_kar]

@[simp]
lemma dualHom_coneIdem_comp_Ψ : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J (N + 1) X.coneIdem) X.Ψ) = X.Ψ :=
  dualHom_coneMap_comp_relDuality _ _ X.bd.dualHom_p_comp_φ X.dualHom_pD_comp_δφ_hom

@[simp]
lemma bdInc_comp_Ψ : (CategoryTheory.CategoryStruct.comp (LTheory.bdInc X.j) X.Ψ) = -((CategoryTheory.CategoryStruct.comp X.bd.φ X.j)) := bdInc_comp_relDuality _

lemma δφ_hom_comp_pD (r r' : ℤ) : (CategoryTheory.CategoryStruct.comp (X.δφ.hom r r') (X.pD.f r')) = X.δφ.hom r r' := by
  conv_lhs => rw [← X.δφ_kar]
  rw [assoc, assoc, ← comp_f, X.pD_idem, X.δφ_kar]

@[simp]
lemma Ψ_comp_pD : (CategoryTheory.CategoryStruct.comp X.Ψ X.pD) = X.Ψ := by
  have hj (i : ℤ) : (CategoryTheory.CategoryStruct.comp (X.j.f i) (X.pD.f i)) = X.j.f i := by rw [← comp_f, X.j_comp_pD]
  ext r
  simp [LTheory.relTop, X.δφ_hom_comp_pD, hj]

protected abbrev top (r : ℤ) : X.D.X (N + 1 - r) ⟶ X.D.X r := LTheory.relTop X.δφ r

lemma top_comm (r r' : ℤ) (h : (ComplexShape.down ℤ).Rel r r') :
    (CategoryTheory.CategoryStruct.comp (X.top r) (X.D.d r r')) = ((CategoryTheory.CategoryStruct.comp ((Compression.dualComplex J (N + 1) X.D).d r r') (X.top r')) :
      X.D.X (N + 1 - r) ⟶ X.D.X r') +
      (CategoryTheory.CategoryStruct.comp ((X.D.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h; omega : N + 1 - r = N - r')).hom) (((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N X.j) (CategoryTheory.CategoryStruct.comp X.bd.φ X.j))).f r')) :=
  relTop_comm X.δφ r r' h

protected abbrev neg : LTheory.SymPair J N where
  bd := X.bd.neg
  D := X.D
  pD := X.pD
  pD_idem := X.pD_idem
  support := X.support
  j := X.j
  j_kar := X.j_kar
  δφ := LTheory.homotopyCongr (X.δφ.smul (-1 : ℤ)) (by simp) (by simp)
  δφ_kar r r' := by
    change (CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp ((-1 : ℤ) • X.δφ.hom r r') _)) = (-1 : ℤ) • X.δφ.hom r r'
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, X.δφ_kar]
  symm := by
    have := X.symm
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at this ⊢
    funext r r'
    simpa [LTheory.transposeHomFamily] using congrFun (congrFun this r) r'
  poincare := X.poincare.neg.of_eq (by ext r; simp [LTheory.relTop]; abel)

@[simp] lemma neg_D.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} (HSFormal.LTheory.SymPair.neg.{_lu0, _lu1} X)) (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma neg_bd_C.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymPair.neg.{_lu0, _lu1} X))) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) := by intros; rfl
@[simp] lemma neg_bd_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymPair.neg.{_lu0, _lu1} X))) (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) := by intros; rfl
@[simp] lemma neg_bd_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymPair.neg.{_lu0, _lu1} X))) (Neg.neg.{_lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X))) := by intros; rfl
@[simp] lemma neg_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} (HSFormal.LTheory.SymPair.neg.{_lu0, _lu1} X)) (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma neg_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} (HSFormal.LTheory.SymPair.neg.{_lu0, _lu1} X)) (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma neg_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.δφ.{_lu0, _lu1} (HSFormal.LTheory.SymPair.neg.{_lu0, _lu1} X)) (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (Homotopy.smul.{_lu0, _lu1, 0, 0} (HSFormal.LTheory.SymPair.δφ.{_lu0, _lu1} X) (-1)) (HSFormal.LTheory.SymPair.neg._proof_1.{_lu0, _lu1} X) (HSFormal.LTheory.SymPair.neg._proof_2.{_lu0, _lu1} X)) := by intros; rfl
end SymPair

variable {J N}

protected def NullCobordant (P : LTheory.SymPoincare J N) : Prop :=
  ∃ X : LTheory.SymPair J N, X.bd = P

protected def Cobordant (P Q : LTheory.SymPoincare J N) : Prop :=
  ∃ b : ∀ r, LTheory.UnitaryBicone J (P.C.X r) (Q.C.X r),
    LTheory.NullCobordant (P.sum Q.neg fun r ↦ (b r).toBinaryBicone)

lemma NullCobordant.neg {P : LTheory.SymPoincare J N} (h : LTheory.NullCobordant P) : LTheory.NullCobordant P.neg := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨X.neg, rfl⟩

section Map

open homotopyCofiber

variable {W : Type u'} [Category.{v'} W] [Preadditive W] [HasBinaryBiproducts W]
  {J' : Compression.StrictInvolution W} (Φ : LTheory.InvFunctor J J') {B D : ChainComplex V ℤ}

namespace InvFunctor

protected def coneComparison (j : B ⟶ D) : LTheory.cone (Φ.mapH j) ⟶ Φ.mapC (LTheory.cone j) :=
  desc (Φ.mapH j) (Φ.mapH (inr j))
    (LTheory.homotopyCongr (Φ.F.mapHomotopy (inrCompHomotopy j down_exists_rel)) (Functor.map_comp _ _ _)
      (Functor.map_zero _ _ _))

variable (j : B ⟶ D)

@[simp]
lemma inlX_coneComparison_f (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    (CategoryTheory.CategoryStruct.comp (inlX (Φ.mapH j) k i hk) ((Φ.coneComparison j).f i)) = Φ.F.map (inlX j k i hk) := by
  simp only [InvFunctor.coneComparison, inlX_desc_f _ _ _ _ _ hk, inrCompHomotopy_hom _ _ _ _ hk,
    homotopyCongr_hom, Functor.mapHomotopy_hom]
  rfl

@[simp] lemma inlX_coneComparison_f_assoc.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu2} V] {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') {B D : ChainComplex.{_lu0, _lu2, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu2 _lu0} B D) (i k : ℤ) (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) {Z : W} (h : Quiver.Hom.{_lu1, _lu3} (HomologicalComplex.X.{_lu1, _lu3, 0} (HSFormal.LTheory.InvFunctor.mapC.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.cone.{_lu0, _lu2} j)) i) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu3} (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu3, 0} (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ j) k i hk) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu3} (HomologicalComplex.Hom.f.{_lu1, _lu3, 0} (HSFormal.LTheory.InvFunctor.coneComparison.{_lu0, _lu1, _lu2, _lu3} Φ j) i) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu3} (CategoryTheory.Functor.map.{_lu0, _lu1, _lu2, _lu3} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu1, _lu2, _lu3} Φ) (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu2, 0} j k i hk)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _p16 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.InvFunctor.inlX_coneComparison_f.{_lu0, _lu1, _lu2, _lu3} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _p16) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inrX_coneComparison_f (i : ℤ) :
    (CategoryTheory.CategoryStruct.comp (inrX (Φ.mapH j) i) ((Φ.coneComparison j).f i)) = Φ.F.map (inrX j i) := by
  simp only [InvFunctor.coneComparison, inrX_desc_f]
  rfl

@[simp] lemma inrX_coneComparison_f_assoc.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu2} V] {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') {B D : ChainComplex.{_lu0, _lu2, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu2 _lu0} B D) (i : ℤ) {Z : W} (h : Quiver.Hom.{_lu1, _lu3} (HomologicalComplex.X.{_lu1, _lu3, 0} (HSFormal.LTheory.InvFunctor.mapC.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.cone.{_lu0, _lu2} j)) i) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu3} (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu3, 0} (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ j) i) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu3} (HomologicalComplex.Hom.f.{_lu1, _lu3, 0} (HSFormal.LTheory.InvFunctor.coneComparison.{_lu0, _lu1, _lu2, _lu3} Φ j) i) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu3} (CategoryTheory.Functor.map.{_lu0, _lu1, _lu2, _lu3} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu1, _lu2, _lu3} Φ) (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu2, 0} j i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.InvFunctor.inrX_coneComparison_f.{_lu0, _lu1, _lu2, _lu3} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
protected instance (i : ℤ) : IsIso ((Φ.coneComparison j).f i) := by
  have hi : (ComplexShape.down ℤ).Rel i (i - 1) := by simp
  let f1 : (Φ.mapC (LTheory.cone j)).X i ⟶ (Φ.mapC B).X (i - 1) := Φ.F.map (fstX j i (i - 1) hi)
  let f2 : (Φ.mapC (LTheory.cone j)).X i ⟶ (Φ.mapC D).X i := Φ.F.map (sndX j i)
  refine ⟨(CategoryTheory.CategoryStruct.comp f1 (inlX (Φ.mapH j) (i - 1) i hi)) + (CategoryTheory.CategoryStruct.comp f2 (inrX (Φ.mapH j) i)), ?_, ?_⟩
  · apply ext_from_X (Φ.mapH j) (i - 1) i hi
    · rw [inlX_coneComparison_f_assoc]
      let i1 : (Φ.mapC B).X (i - 1) ⟶ (Φ.mapC (LTheory.cone j)).X i := Φ.F.map (inlX j (i - 1) i hi)
      change (CategoryTheory.CategoryStruct.comp i1 ((CategoryTheory.CategoryStruct.comp f1 (inlX (Φ.mapH j) (i - 1) i hi)) + (CategoryTheory.CategoryStruct.comp f2 (inrX (Φ.mapH j) i)))) =
        (CategoryTheory.CategoryStruct.comp (inlX (Φ.mapH j) (i - 1) i hi) (𝟙 _))
      rw [comp_add, ← assoc, ← assoc]
      have h1 : (CategoryTheory.CategoryStruct.comp i1 f1) = 𝟙 ((Φ.mapC B).X (i - 1)) := by
        change (CategoryTheory.CategoryStruct.comp (Φ.F.map (inlX j (i - 1) i hi)) (Φ.F.map (fstX j i (i - 1) hi))) = 𝟙 _
        rw [← Φ.F.map_comp, inlX_fstX, Φ.F.map_id]
      have h2 : (CategoryTheory.CategoryStruct.comp i1 f2) = 0 := by
        change (CategoryTheory.CategoryStruct.comp (Φ.F.map (inlX j (i - 1) i hi)) (Φ.F.map (sndX j i))) = 0
        rw [← Φ.F.map_comp, inlX_sndX, Φ.F.map_zero]
      rw [h1, h2]
      simp
    · rw [inrX_coneComparison_f_assoc]
      let i2 : (Φ.mapC D).X i ⟶ (Φ.mapC (LTheory.cone j)).X i := Φ.F.map (inrX j i)
      change (CategoryTheory.CategoryStruct.comp i2 ((CategoryTheory.CategoryStruct.comp f1 (inlX (Φ.mapH j) (i - 1) i hi)) + (CategoryTheory.CategoryStruct.comp f2 (inrX (Φ.mapH j) i)))) =
        (CategoryTheory.CategoryStruct.comp (inrX (Φ.mapH j) i) (𝟙 _))
      rw [comp_add, ← assoc, ← assoc]
      have h1 : (CategoryTheory.CategoryStruct.comp i2 f1) = 0 := by
        change (CategoryTheory.CategoryStruct.comp (Φ.F.map (inrX j i)) (Φ.F.map (fstX j i (i - 1) hi))) = 0
        rw [← Φ.F.map_comp, inrX_fstX, Φ.F.map_zero]
      have h2 : (CategoryTheory.CategoryStruct.comp i2 f2) = 𝟙 ((Φ.mapC D).X i) := by
        change (CategoryTheory.CategoryStruct.comp (Φ.F.map (inrX j i)) (Φ.F.map (sndX j i))) = 𝟙 _
        rw [← Φ.F.map_comp, inrX_sndX, Φ.F.map_id]
      rw [h1, h2]
      simp
  · simp only [add_comp, assoc, inlX_coneComparison_f, inrX_coneComparison_f]
    change (CategoryTheory.CategoryStruct.comp (Φ.F.map (fstX j i (i - 1) hi)) (Φ.F.map (inlX j (i - 1) i hi))) +
      (CategoryTheory.CategoryStruct.comp (Φ.F.map (sndX j i)) (Φ.F.map (inrX j i))) = 𝟙 _
    rw [← Φ.F.map_comp, ← Φ.F.map_comp, ← Φ.F.map_add, ← LTheory.cone.id_X j i (i - 1) hi]
    exact Φ.F.map_id _

protected instance : IsIso (Φ.coneComparison j) := HomologicalComplex.Hom.isIso_of_components _

lemma coneComparison_comp_map_coneMap {pB : B ⟶ B} {pD : D ⟶ D} (h : (CategoryTheory.CategoryStruct.comp pB j) = (CategoryTheory.CategoryStruct.comp j pD)) :
    (CategoryTheory.CategoryStruct.comp (Φ.coneComparison j) (Φ.mapH (LTheory.coneMap pB pD h))) =
      (CategoryTheory.CategoryStruct.comp (LTheory.coneMap (Φ.mapH pB) (Φ.mapH pD) (by simp only [← Functor.map_comp, h])) (Φ.coneComparison j)) := by
  ext i
  apply ext_from_X (Φ.mapH j) (i - 1) i (by simp)
  · simp only [comp_f, inlX_coneComparison_f_assoc, inlX_coneMap_f_assoc, inlX_coneComparison_f]
    change (CategoryTheory.CategoryStruct.comp (Φ.F.map (inlX j (i - 1) i _)) (Φ.F.map ((LTheory.coneMap pB pD h).f i))) =
      (CategoryTheory.CategoryStruct.comp (Φ.F.map (pB.f (i - 1))) (Φ.F.map (inlX j (i - 1) i _)))
    rw [← Φ.F.map_comp, ← Φ.F.map_comp, inlX_coneMap_f]
  · simp only [comp_f, inrX_coneComparison_f_assoc, inrX_coneMap_f_assoc, inrX_coneComparison_f]
    change (CategoryTheory.CategoryStruct.comp (Φ.F.map (inrX j i)) (Φ.F.map ((LTheory.coneMap pB pD h).f i))) =
      (CategoryTheory.CategoryStruct.comp (Φ.F.map (pD.f i)) (Φ.F.map (inrX j i)))
    rw [← Φ.F.map_comp, ← Φ.F.map_comp, inrX_coneMap_f]

lemma coneComparison_comp_map_coneMap_assoc.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu2} V] {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') {B D : ChainComplex.{_lu0, _lu2, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu2 _lu0} B D) {pB : Quiver.Hom.{_lu0, max _lu2 _lu0} B B} {pD : Quiver.Hom.{_lu0, max _lu2 _lu0} D D} (h : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu2 _lu0} pB j) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu2 _lu0} j pD)) {Z : ChainComplex.{_lu1, _lu3, 0} W ℤ} (h_1 : Quiver.Hom.{_lu1, max _lu3 _lu1} (HSFormal.LTheory.InvFunctor.mapC.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.cone.{_lu0, _lu2} j)) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu3 _lu1} (HSFormal.LTheory.InvFunctor.coneComparison.{_lu0, _lu1, _lu2, _lu3} Φ j) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu3 _lu1} (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.coneMap.{_lu0, _lu2} pB pD h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu3 _lu1} (HSFormal.LTheory.coneMap.{_lu1, _lu3} (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ pB) (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ pD) (by simp only [← CategoryTheory.Functor.map_comp, h])) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu3 _lu1} (HSFormal.LTheory.InvFunctor.coneComparison.{_lu0, _lu1, _lu2, _lu3} Φ j) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _p16 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.InvFunctor.coneComparison_comp_map_coneMap.{_lu0, _lu1, _lu2, _lu3} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _p16) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
variable {φ : Compression.dualComplex J N B ⟶ B} {j}

protected def mapRel (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) :
    Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J' N (Φ.mapH j)) (CategoryTheory.CategoryStruct.comp (Φ.mapDual φ) (Φ.mapH j)))) 0 :=
  LTheory.homotopyCongr ((Φ.F.mapHomotopy H).compLeft (Φ.mapDualIso N D).inv)
    (by
      ext r
      change (CategoryTheory.CategoryStruct.comp (𝟙 (Φ.F.obj (D.X (N - r)))) (Φ.F.map ((CategoryTheory.CategoryStruct.comp (J.star (j.f (N - r))) (CategoryTheory.CategoryStruct.comp (φ.f r) (j.f r)))))) =
        (CategoryTheory.CategoryStruct.comp (J'.star (Φ.F.map (j.f (N - r)))) (CategoryTheory.CategoryStruct.comp (Φ.F.map (φ.f r)) (Φ.F.map (j.f r))))
      rw [Category.id_comp, Φ.F.map_comp, Φ.F.map_comp, Φ.map_star])
    (by ext r; change (CategoryTheory.CategoryStruct.comp (𝟙 _) (Φ.F.map 0)) = 0; rw [Φ.F.map_zero, comp_zero])

omit [HasBinaryBiproducts V] [HasBinaryBiproducts W] in
@[simp]
lemma mapRel_hom (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) (r r' : ℤ) :
    (Φ.mapRel H).hom r r' = Φ.F.map (H.hom r r') := by
  change (CategoryTheory.CategoryStruct.comp (𝟙 (Φ.F.obj (D.X (N - r)))) (Φ.F.map (H.hom r r'))) = Φ.F.map (H.hom r r')
  rw [Category.id_comp]

omit [HasBinaryBiproducts V] [HasBinaryBiproducts W] in
lemma relTop_mapRel (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) (r : ℤ) :
    LTheory.relTop (Φ.mapRel H) r = Φ.F.map (LTheory.relTop H r) := by
  simp only [LTheory.relTop, XIsoOfEq, eqToIso.hom, Functor.map_comp, eqToHom_map, mapRel_hom]
  rfl

lemma dualHom_coneComparison_comp_relDuality (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J' (N + 1) (Φ.coneComparison j)) (LTheory.relDuality (Φ.mapRel H))) =
      Φ.mapDual (LTheory.relDuality H) := by
  ext r
  have h₁ : (CategoryTheory.CategoryStruct.comp (J'.star ((Φ.coneComparison j).f (N + 1 - r))) (J'.star (inrX (Φ.mapH j) (N + 1 - r)))) =
      (Φ.F.map (J.star (inrX j (N + 1 - r))) :
        (Φ.mapC (LTheory.cone j)).X (N + 1 - r) ⟶ (Φ.mapC D).X (N + 1 - r)) := by
    rw [← J'.star_comp, Φ.inrX_coneComparison_f, Φ.map_star]
    rfl
  have h₂ : (CategoryTheory.CategoryStruct.comp (J'.star ((Φ.coneComparison j).f (N + 1 - r))) (J'.star (inlX (Φ.mapH j) (N - r) (N + 1 - r) (down_rel_sub N r)))) =
      (Φ.F.map (J.star (inlX j (N - r) (N + 1 - r) (down_rel_sub N r))) :
        (Φ.mapC (LTheory.cone j)).X (N + 1 - r) ⟶ (Φ.mapC B).X (N - r)) := by
    rw [← J'.star_comp, Φ.inlX_coneComparison_f, Φ.map_star]
    rfl
  simp only [comp_f, dualHom_f, LTheory.InvFunctor.mapDual_f, relDuality_f, comp_add,
    Linear.comp_units_smul, assoc]
  rw [← assoc, h₁, ← assoc, h₂, relTop_mapRel]
  change (CategoryTheory.CategoryStruct.comp (Φ.F.map (J.star (inrX j (N + 1 - r)))) (Φ.F.map (LTheory.relTop H r))) +
      (r + 1).negOnePow •
        (CategoryTheory.CategoryStruct.comp (Φ.F.map (J.star (inlX j (N - r) (N + 1 - r) (down_rel_sub N r)))) (CategoryTheory.CategoryStruct.comp (Φ.F.map (φ.f r)) (Φ.F.map (j.f r)))) =
    Φ.F.map ((CategoryTheory.CategoryStruct.comp (J.star (inrX j (N + 1 - r))) (LTheory.relTop H r)) +
      (r + 1).negOnePow •
        (CategoryTheory.CategoryStruct.comp (J.star (inlX j (N - r) (N + 1 - r) (down_rel_sub N r))) (CategoryTheory.CategoryStruct.comp (φ.f r) (j.f r))))
  simp only [← Φ.F.map_comp, Units.smul_def, ← Φ.F.map_zsmul, ← Φ.F.map_add]

omit [HasBinaryBiproducts V] [HasBinaryBiproducts W] in
lemma transposeHomFamily_map {C : ChainComplex V ℤ}
    (h : ∀ i k, (Compression.dualComplex J N C).X i ⟶ C.X k) :
    LTheory.transposeHomFamily J' N (C := Φ.mapC C) (D := Φ.mapC C) (fun r r' ↦ Φ.F.map (h r r')) =
      fun r r' ↦ Φ.F.map (LTheory.transposeHomFamily J N h r r') := by
  funext r r'
  simp only [LTheory.transposeHomFamily, LTheory.bidual, Hom.isoOfComponents_hom_f, Linear.comp_units_smul,
    Units.smul_def, Functor.map_zsmul, Functor.map_comp, Φ.map_star, eqToHom_map]
  rfl

end InvFunctor

namespace SymPair

protected def map (X : LTheory.SymPair J N) : LTheory.SymPair J' N where
  bd := X.bd.map Φ
  D := Φ.mapC X.D
  pD := Φ.mapH X.pD
  pD_idem := by rw [← Functor.map_comp, X.pD_idem]
  support r hr := by change Φ.F.map (X.pD.f r) = 0; rw [X.support r hr, Φ.F.map_zero]
  j := Φ.mapH X.j
  j_kar := by simp only [LTheory.SymPoincare.map_p, ← Functor.map_comp, X.j_kar]
  δφ := Φ.mapRel X.δφ
  δφ_kar r r' := by
    rw [LTheory.InvFunctor.mapRel_hom]
    change (CategoryTheory.CategoryStruct.comp (J'.star (Φ.F.map (X.pD.f (N - r)))) (CategoryTheory.CategoryStruct.comp (Φ.F.map (X.δφ.hom r r')) (Φ.F.map (X.pD.f r')))) =
      Φ.F.map (X.δφ.hom r r')
    rw [← Φ.map_star, ← Φ.F.map_comp, ← Φ.F.map_comp]
    exact congrArg Φ.F.map (X.δφ_kar r r')
  symm := by
    have e : (Φ.mapRel X.δφ).hom = fun r r' ↦ Φ.F.map (X.δφ.hom r r') :=
      funext₂ fun _ _ ↦ LTheory.InvFunctor.mapRel_hom _ _ _ _
    have hs := X.symm
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at hs ⊢
    rw [e, Φ.transposeHomFamily_map, hs]
  poincare := by
    have h := (X.poincare.map Φ.F).conjIso (Φ.mapDualIso (N + 1) (LTheory.cone X.j))
    rw [← Φ.dualHom_mapH, ← Φ.mapDual_eq,
      ← Φ.dualHom_coneComparison_comp_relDuality] at h
    have h' := h.conjIso (LTheory.dualIso J' (N + 1) (asIso (Φ.coneComparison X.j)))
    simp only [dualIso_hom, dualIso_inv, asIso_hom, asIso_inv, ← assoc, ← dualHom_comp,
      IsIso.hom_inv_id, dualHom_id, id_comp] at h'
    convert h' using 2
    rw [assoc, Φ.coneComparison_comp_map_coneMap_assoc, IsIso.hom_inv_id, comp_id]

@[simp] lemma map_D.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu2} V] {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') (X : HSFormal.LTheory.SymPair.{_lu0, _lu2} J N), Eq.{(max _lu3 _lu1) + 1} (HSFormal.LTheory.SymPair.D.{_lu1, _lu3} (HSFormal.LTheory.SymPair.map.{_lu0, _lu1, _lu2, _lu3} Φ X)) (HSFormal.LTheory.InvFunctor.mapC.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymPair.D.{_lu0, _lu2} X)) := by intros; rfl
@[simp] lemma map_bd_C.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu2} V] {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') (X : HSFormal.LTheory.SymPair.{_lu0, _lu2} J N), Eq.{(max _lu3 _lu1) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu3} (HSFormal.LTheory.SymPair.bd.{_lu1, _lu3} (HSFormal.LTheory.SymPair.map.{_lu0, _lu1, _lu2, _lu3} Φ X))) (HSFormal.LTheory.InvFunctor.mapC.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu2} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu2} X))) := by intros; rfl
@[simp] lemma map_bd_p.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu2} V] {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') (X : HSFormal.LTheory.SymPair.{_lu0, _lu2} J N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu3} (HSFormal.LTheory.SymPair.bd.{_lu1, _lu3} (HSFormal.LTheory.SymPair.map.{_lu0, _lu1, _lu2, _lu3} Φ X))) (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu2} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu2} X))) := by intros; rfl
@[simp] lemma map_bd_φ.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu2} V] {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') (X : HSFormal.LTheory.SymPair.{_lu0, _lu2} J N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu3} (HSFormal.LTheory.SymPair.bd.{_lu1, _lu3} (HSFormal.LTheory.SymPair.map.{_lu0, _lu1, _lu2, _lu3} Φ X))) (HSFormal.LTheory.InvFunctor.mapDual.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu2} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu2} X))) := by intros; rfl
@[simp] lemma map_j.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu2} V] {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') (X : HSFormal.LTheory.SymPair.{_lu0, _lu2} J N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPair.j.{_lu1, _lu3} (HSFormal.LTheory.SymPair.map.{_lu0, _lu1, _lu2, _lu3} Φ X)) (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymPair.j.{_lu0, _lu2} X)) := by intros; rfl
@[simp] lemma map_pD.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu2} V] {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') (X : HSFormal.LTheory.SymPair.{_lu0, _lu2} J N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPair.pD.{_lu1, _lu3} (HSFormal.LTheory.SymPair.map.{_lu0, _lu1, _lu2, _lu3} Φ X)) (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymPair.pD.{_lu0, _lu2} X)) := by intros; rfl
@[simp] lemma map_δφ.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu2} V] {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') (X : HSFormal.LTheory.SymPair.{_lu0, _lu2} J N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPair.δφ.{_lu1, _lu3} (HSFormal.LTheory.SymPair.map.{_lu0, _lu1, _lu2, _lu3} Φ X)) (HSFormal.LTheory.InvFunctor.mapRel.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymPair.δφ.{_lu0, _lu2} X)) := by intros; rfl
end SymPair

lemma NullCobordant.map {P : LTheory.SymPoincare J N} (h : LTheory.NullCobordant P) : LTheory.NullCobordant (P.map Φ) := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨X.map Φ, rfl⟩

end Map

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.LTheory.ConeEquiv
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]

lemma down_rel_succ (i : ℤ) : (ComplexShape.down ℤ).Rel (i + 1) i := by simp

lemma down_rel_pred (i : ℤ) : (ComplexShape.down ℤ).Rel i (i - 1) := by simp

section ConeContraction

variable {X Y : ChainComplex V ℤ} {f : X ⟶ Y} (H : Homotopy (𝟙 (LTheory.cone f)) 0)

omit [HasBinaryBiproducts V] in

lemma contraction_comm {K : ChainComplex V ℤ} (H : Homotopy (𝟙 K) 0) (i k l : ℤ)
    (hk : (ComplexShape.down ℤ).Rel i k) (hl : (ComplexShape.down ℤ).Rel l i) :
    𝟙 (K.X i) = (CategoryTheory.CategoryStruct.comp (K.d i k) (H.hom k i)) + (CategoryTheory.CategoryStruct.comp (H.hom i l) (K.d l i)) := by
  have h := H.comm i
  rw [dNext_eq _ hk, prevD_eq _ hl] at h
  simpa using h

private def coneInv : Y ⟶ X where
  f i := (CategoryTheory.CategoryStruct.comp (inrX f i) (CategoryTheory.CategoryStruct.comp (H.hom i (i + 1)) (fstX f (i + 1) i (down_rel_succ i))))
  comm' i i' h := by
    obtain rfl : i = i' + 1 := by simp at h; omega
    have e := congrArg (fun φ ↦ (CategoryTheory.CategoryStruct.comp (inrX f (i' + 1)) (CategoryTheory.CategoryStruct.comp φ (fstX f (i' + 1) i' (down_rel_succ i')))))
      (contraction_comm H (i' + 1) i' (i' + 1 + 1) (down_rel_succ i') (down_rel_succ (i' + 1)))
    simp [d_fstX f _ _ _ (down_rel_succ (i' + 1)) (down_rel_succ i')] at e
    simp only [assoc]
    exact (add_neg_eq_zero.mp e.symm).symm

@[simp] lemma coneInv_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} {f : Quiver.Hom.{_lu0, max _lu1 _lu0} X Y} (H : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.cone.{_lu0, _lu1} f)) 0) (i : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.coneInv.{_lu0, _lu1} H) i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} f i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i (HAdd.hAdd.{0, 0, 0} i 1)) (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} f (HAdd.hAdd.{0, 0, 0} i 1) i (HSFormal.LTheory.down_rel_succ i)))) := by intros; rfl
private def coneInvHomotopyX : Homotopy ((CategoryTheory.CategoryStruct.comp f (coneInv H))) (𝟙 X) :=
  LTheory.homotopyCongr ((Homotopy.nullHomotopy' fun i j h ↦ (CategoryTheory.CategoryStruct.comp (inlX f i j h) (CategoryTheory.CategoryStruct.comp (H.hom j (j + 1)) (fstX f (j + 1) j (down_rel_succ j))))).add (Homotopy.refl (𝟙 X))) (by
      ext i
      have e := congrArg (fun φ ↦ (CategoryTheory.CategoryStruct.comp (inlX f i (i + 1) (down_rel_succ i)) (CategoryTheory.CategoryStruct.comp φ (fstX f (i + 1) i (down_rel_succ i)))))
        (contraction_comm H (i + 1) i (i + 1 + 1) (down_rel_succ i) (down_rel_succ (i + 1)))
      simp [inlX_d_assoc f (i + 1) i (i - 1) (down_rel_succ i) (down_rel_pred i),
        d_fstX f _ _ _ (down_rel_succ (i + 1)) (down_rel_succ i)] at e
      rw [add_f_apply, Homotopy.nullHomotopicMap'_f (down_rel_succ i) (down_rel_pred i)]
      simp only [comp_f, coneInv_f, id_f, e, assoc]
      abel) (zero_add _)

private def coneInvHomotopyY : Homotopy ((CategoryTheory.CategoryStruct.comp (coneInv H) f)) (𝟙 Y) :=
  LTheory.homotopyCongr ((Homotopy.nullHomotopy' fun i j _ ↦ -((CategoryTheory.CategoryStruct.comp (inrX f i) (CategoryTheory.CategoryStruct.comp (H.hom i j) (sndX f j))))).add (Homotopy.refl (𝟙 Y))) (by
      ext i
      have e := congrArg (fun φ ↦ (CategoryTheory.CategoryStruct.comp (inrX f i) (CategoryTheory.CategoryStruct.comp φ (sndX f i))))
        (contraction_comm H i (i - 1) (i + 1) (down_rel_pred i) (down_rel_succ i))
      simp [d_sndX f (i + 1) i (down_rel_succ i)] at e
      rw [add_f_apply, Homotopy.nullHomotopicMap'_f (down_rel_succ i) (down_rel_pred i)]
      simp only [comp_f, coneInv_f, id_f, e, assoc, comp_neg, neg_comp]
      abel) (zero_add _)

protected def homotopyEquivOfCone : HomotopyEquiv X Y where
  hom := f
  inv := coneInv H
  homotopyHomInvId := coneInvHomotopyX H
  homotopyInvHomId := coneInvHomotopyY H

@[simp] lemma homotopyEquivOfCone_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} {f : Quiver.Hom.{_lu0, max _lu1 _lu0} X Y} (H : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.cone.{_lu0, _lu1} f)) 0), Eq.{_lu0 + 1} (HomotopyEquiv.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.homotopyEquivOfCone.{_lu0, _lu1} H)) f := by intros; rfl
@[simp] lemma homotopyEquivOfCone_homotopyHomInvId.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} {f : Quiver.Hom.{_lu0, max _lu1 _lu0} X Y} (H : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.cone.{_lu0, _lu1} f)) 0), Eq.{_lu0 + 1} (HomotopyEquiv.homotopyHomInvId.{_lu0, _lu1, 0} (HSFormal.LTheory.homotopyEquivOfCone.{_lu0, _lu1} H)) (HSFormal.LTheory.coneInvHomotopyX.{_lu0, _lu1} H) := by intros; rfl
@[simp] lemma homotopyEquivOfCone_homotopyInvHomId.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} {f : Quiver.Hom.{_lu0, max _lu1 _lu0} X Y} (H : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.cone.{_lu0, _lu1} f)) 0), Eq.{_lu0 + 1} (HomotopyEquiv.homotopyInvHomId.{_lu0, _lu1, 0} (HSFormal.LTheory.homotopyEquivOfCone.{_lu0, _lu1} H)) (HSFormal.LTheory.coneInvHomotopyY.{_lu0, _lu1} H) := by intros; rfl
@[simp] lemma homotopyEquivOfCone_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} {f : Quiver.Hom.{_lu0, max _lu1 _lu0} X Y} (H : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.cone.{_lu0, _lu1} f)) 0), Eq.{_lu0 + 1} (HomotopyEquiv.inv.{_lu0, _lu1, 0} (HSFormal.LTheory.homotopyEquivOfCone.{_lu0, _lu1} H)) (HSFormal.LTheory.coneInv.{_lu0, _lu1} H) := by intros; rfl
end ConeContraction

omit [HasBinaryBiproducts V] in

lemma homotopy_comm {K L : ChainComplex V ℤ} {φ ψ : K ⟶ L} (H : Homotopy φ ψ) (i k l : ℤ)
    (hk : (ComplexShape.down ℤ).Rel i k) (hl : (ComplexShape.down ℤ).Rel l i) :
    φ.f i = (CategoryTheory.CategoryStruct.comp (K.d i k) (H.hom k i)) + (CategoryTheory.CategoryStruct.comp (H.hom i l) (L.d l i)) + ψ.f i := by
  rw [H.comm i, dNext_eq _ hk, prevD_eq _ hl]

section ConeOfEquiv

variable {X Y : ChainComplex V ℤ} (e : HomotopyEquiv X Y)

omit [HasBinaryBiproducts V] in

protected def adjHomotopy : Homotopy ((CategoryTheory.CategoryStruct.comp e.hom e.inv)) (𝟙 X) :=
  let T₃ : Homotopy ((CategoryTheory.CategoryStruct.comp e.hom (CategoryTheory.CategoryStruct.comp e.inv (CategoryTheory.CategoryStruct.comp e.hom e.inv)))) ((CategoryTheory.CategoryStruct.comp e.hom e.inv)) :=
    LTheory.homotopyCongr (e.homotopyHomInvId.compRight ((CategoryTheory.CategoryStruct.comp e.hom e.inv))) (by simp) (by simp)
  let T₂ : Homotopy ((CategoryTheory.CategoryStruct.comp e.hom (CategoryTheory.CategoryStruct.comp e.inv (CategoryTheory.CategoryStruct.comp e.hom e.inv)))) ((CategoryTheory.CategoryStruct.comp e.hom e.inv)) :=
    LTheory.homotopyCongr ((e.homotopyInvHomId.compLeft e.hom).compRight e.inv) (by simp) (by simp)
  (T₃.symm.trans T₂).trans e.homotopyHomInvId

omit [HasBinaryBiproducts V] in
lemma adjHomotopy_hom (i j : ℤ) :
    (LTheory.adjHomotopy e).hom i j = -((CategoryTheory.CategoryStruct.comp (e.homotopyHomInvId.hom i j) (CategoryTheory.CategoryStruct.comp (e.hom.f j) (e.inv.f j)))) +
      (CategoryTheory.CategoryStruct.comp (e.hom.f i) (CategoryTheory.CategoryStruct.comp (e.homotopyInvHomId.hom i j) (e.inv.f j))) + e.homotopyHomInvId.hom i j := by
  simp [LTheory.adjHomotopy]

omit [HasBinaryBiproducts V] in

protected def defect (a b : ℤ) : X.X a ⟶ Y.X b :=
  (CategoryTheory.CategoryStruct.comp (e.hom.f a) (e.homotopyInvHomId.hom a b)) - (CategoryTheory.CategoryStruct.comp (e.homotopyHomInvId.hom a b) (e.hom.f b))

omit [HasBinaryBiproducts V] in
lemma defect_anticomm (a b c : ℤ) (hab : (ComplexShape.down ℤ).Rel b a)
    (hca : (ComplexShape.down ℤ).Rel a c) :
    (CategoryTheory.CategoryStruct.comp (X.d a c) (LTheory.defect e c a)) + (CategoryTheory.CategoryStruct.comp (LTheory.defect e a b) (Y.d b a)) = 0 := by
  have h₁ := homotopy_comm e.homotopyInvHomId a c b hca hab
  have h₂ := homotopy_comm e.homotopyHomInvId a c b hca hab
  simp only [LTheory.defect, comp_sub, sub_comp, assoc, ← e.hom.comm_assoc, e.hom.comm]
  simp only [comp_f, id_f] at h₁ h₂
  have : (CategoryTheory.CategoryStruct.comp (e.hom.f a) ((CategoryTheory.CategoryStruct.comp (Y.d a c) (e.homotopyInvHomId.hom c a)) +
      (CategoryTheory.CategoryStruct.comp (e.homotopyInvHomId.hom a b) (Y.d b a)))) - (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (X.d a c) (e.homotopyHomInvId.hom c a)) +
      (CategoryTheory.CategoryStruct.comp (e.homotopyHomInvId.hom a b) (X.d b a))) (e.hom.f a)) = 0 := by
    rw [← sub_eq_iff_eq_add.mpr h₁, ← sub_eq_iff_eq_add.mpr h₂]
    simp
  rw [← this]
  simp only [comp_add, add_comp, assoc]
  abel

private def coneContractionHom (i j : ℤ) (h : (ComplexShape.down ℤ).Rel j i) :
    (LTheory.cone e.hom).X i ⟶ (LTheory.cone e.hom).X j :=
  (CategoryTheory.CategoryStruct.comp (fstX e.hom i (i - 1) (down_rel_pred i)) ((CategoryTheory.CategoryStruct.comp ((LTheory.adjHomotopy e).hom (i - 1) i) (inlX e.hom i j h)) -
      (CategoryTheory.CategoryStruct.comp (LTheory.defect e (i - 1) i) (CategoryTheory.CategoryStruct.comp (e.homotopyInvHomId.hom i j) (inrX e.hom j))))) +
    (CategoryTheory.CategoryStruct.comp (sndX e.hom i) ((CategoryTheory.CategoryStruct.comp (e.inv.f i) (inlX e.hom i j h)) - (CategoryTheory.CategoryStruct.comp (e.homotopyInvHomId.hom i j) (inrX e.hom j))))

lemma nullHomotopicMap'_coneContractionHom :
    Homotopy.nullHomotopicMap' (coneContractionHom e) = 𝟙 (LTheory.cone e.hom) := by
  ext i
  rw [Homotopy.nullHomotopicMap'_f (down_rel_succ i) (down_rel_pred i)]
  apply ext_from_X e.hom (i - 1) i (down_rel_pred i)
  · apply ext_to_X e.hom i (i - 1) (down_rel_pred i)
    · simp [coneContractionHom, inlX_d_assoc e.hom i (i - 1) (i - 1 - 1) (down_rel_pred i)
        (down_rel_pred (i - 1)), d_fstX e.hom _ _ _ (down_rel_succ i) (down_rel_pred i)]
      have h := homotopy_comm (LTheory.adjHomotopy e) (i - 1) (i - 1 - 1) i (down_rel_pred _)
        (down_rel_pred i)
      simp only [comp_f, id_f] at h
      rw [h]
      abel
    · simp [coneContractionHom, inlX_d_assoc e.hom i (i - 1) (i - 1 - 1) (down_rel_pred i)
        (down_rel_pred (i - 1)), d_sndX e.hom _ _ (down_rel_succ i)]
      have α := defect_anticomm e (i - 1) i (i - 1 - 1) (down_rel_pred i) (down_rel_pred (i - 1))
      have β := homotopy_comm e.homotopyInvHomId i (i - 1) (i + 1) (down_rel_pred i)
        (down_rel_succ i)
      simp only [comp_f, id_f] at β
      have β' : (CategoryTheory.CategoryStruct.comp (Y.d i (i - 1)) (e.homotopyInvHomId.hom (i - 1) i)) = (CategoryTheory.CategoryStruct.comp (e.inv.f i) (e.hom.f i)) -
          (CategoryTheory.CategoryStruct.comp (e.homotopyInvHomId.hom i (i + 1)) (Y.d (i + 1) i)) - 𝟙 _ := by
        rw [β]; abel
      rw [← assoc, eq_neg_of_add_eq_zero_left α]
      simp only [neg_comp, assoc, β']
      simp only [LTheory.defect, adjHomotopy_hom, comp_sub, sub_comp, add_comp, assoc, neg_comp, comp_id]
      abel
  · apply ext_to_X e.hom i (i - 1) (down_rel_pred i)
    · simp [coneContractionHom, d_fstX e.hom _ _ _ (down_rel_succ i) (down_rel_pred i)]
    · simp [coneContractionHom, d_sndX e.hom _ _ (down_rel_succ i)]
      have β := homotopy_comm e.homotopyInvHomId i (i - 1) (i + 1) (down_rel_pred i)
        (down_rel_succ i)
      simp only [comp_f, id_f] at β
      rw [β]
      abel

protected def coneContraction : Homotopy (𝟙 (LTheory.cone e.hom)) 0 :=
  LTheory.homotopyCongr (Homotopy.nullHomotopy' (coneContractionHom e))
    (nullHomotopicMap'_coneContractionHom e) rfl

end ConeOfEquiv

section DegreewiseSplit

protected structure DegreewiseSplit {K M Q : ChainComplex V ℤ} (i : K ⟶ M) (q : M ⟶ Q) where
  t : ∀ n, M.X n ⟶ K.X n
  s : ∀ n, Q.X n ⟶ M.X n
  it : ∀ n, (CategoryTheory.CategoryStruct.comp (i.f n) (t n)) = 𝟙 _
  sq : ∀ n, (CategoryTheory.CategoryStruct.comp (s n) (q.f n)) = 𝟙 _
  total : ∀ n, (CategoryTheory.CategoryStruct.comp (t n) (i.f n)) + (CategoryTheory.CategoryStruct.comp (q.f n) (s n)) = 𝟙 _

namespace DegreewiseSplit

@[simp] lemma it_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (self : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} i q) (n : ℤ), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} i n) (HSFormal.LTheory.DegreewiseSplit.t.{_lu0, _lu1} self n)) (CategoryTheory.CategoryStruct.id.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} K n)) := @HSFormal.LTheory.DegreewiseSplit.it.{_lu0, _lu1}
@[simp] lemma it_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (self : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} i q) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} K n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} i n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.t.{_lu0, _lu1} self n) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.DegreewiseSplit.it.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma sq_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (self : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} i q) (n : ℤ), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.s.{_lu0, _lu1} self n) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} q n)) (CategoryTheory.CategoryStruct.id.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} Q n)) := @HSFormal.LTheory.DegreewiseSplit.sq.{_lu0, _lu1}
@[simp] lemma sq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (self : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} i q) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} Q n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.s.{_lu0, _lu1} self n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} q n) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.DegreewiseSplit.sq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e

variable {K M Q : ChainComplex V ℤ} {i : K ⟶ M} {q : M ⟶ Q} (S : LTheory.DegreewiseSplit i q)

omit [HasBinaryBiproducts V] in
@[simp]
lemma total_assoc (n : ℤ) {Z : V} (h : M.X n ⟶ Z) :
    (CategoryTheory.CategoryStruct.comp (S.t n) (CategoryTheory.CategoryStruct.comp (i.f n) h)) + (CategoryTheory.CategoryStruct.comp (q.f n) (CategoryTheory.CategoryStruct.comp (S.s n) h)) = h := by
  rw [← assoc, ← assoc, ← add_comp, S.total, id_comp]

include S in
omit [HasBinaryBiproducts V] in
@[simp]
lemma i_q (n : ℤ) : (CategoryTheory.CategoryStruct.comp (i.f n) (q.f n)) = 0 := by
  have h : (CategoryTheory.CategoryStruct.comp (i.f n) (q.f n)) = (CategoryTheory.CategoryStruct.comp (i.f n) (q.f n)) + (CategoryTheory.CategoryStruct.comp (i.f n) (q.f n)) := by
    conv_lhs => rw [← id_comp (q.f n), ← S.total n]
    simp [add_comp]
  simpa using h

omit [HasBinaryBiproducts V] in
@[simp]
lemma s_t (n : ℤ) : (CategoryTheory.CategoryStruct.comp (S.s n) (S.t n)) = 0 := by
  have h : (CategoryTheory.CategoryStruct.comp (S.s n) (S.t n)) = (CategoryTheory.CategoryStruct.comp (S.s n) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (S.t n) (i.f n)) + (CategoryTheory.CategoryStruct.comp (q.f n) (S.s n))) (S.t n))) := by
    rw [S.total, id_comp]
  simpa [comp_add, add_comp] using h

omit [HasBinaryBiproducts V] in

lemma d_t (a b : ℤ) : (CategoryTheory.CategoryStruct.comp (M.d a b) (S.t b)) = (CategoryTheory.CategoryStruct.comp (S.t a) (K.d a b)) + (CategoryTheory.CategoryStruct.comp (q.f a) (CategoryTheory.CategoryStruct.comp (S.s a) (CategoryTheory.CategoryStruct.comp (M.d a b) (S.t b)))) := by
  conv_lhs => rw [← id_comp (M.d a b), ← S.total a]
  simp [add_comp]

omit [HasBinaryBiproducts V] in

lemma s_d (a b : ℤ) : (CategoryTheory.CategoryStruct.comp (S.s a) (M.d a b)) = (CategoryTheory.CategoryStruct.comp (Q.d a b) (S.s b)) + (CategoryTheory.CategoryStruct.comp (S.s a) (CategoryTheory.CategoryStruct.comp (M.d a b) (CategoryTheory.CategoryStruct.comp (S.t b) (i.f b)))) := by
  conv_lhs => rw [← comp_id (M.d a b), ← S.total b, comp_add, comp_add, ← q.comm_assoc,
    S.sq_assoc]
  rw [add_comm]

omit [HasBinaryBiproducts V] in
include S in

lemma d_i_h_q (hM : Homotopy (𝟙 M) 0) (a b c : ℤ) (hab : (ComplexShape.down ℤ).Rel a b)
    (hca : (ComplexShape.down ℤ).Rel c a) :
    (CategoryTheory.CategoryStruct.comp (K.d a b) (CategoryTheory.CategoryStruct.comp (i.f b) (CategoryTheory.CategoryStruct.comp (hM.hom b a) (q.f a)))) = -((CategoryTheory.CategoryStruct.comp (i.f a) (CategoryTheory.CategoryStruct.comp (hM.hom a c) (CategoryTheory.CategoryStruct.comp (q.f c) (Q.d c a))))) := by
  have c₁ := contraction_comm hM a b c hab hca
  rw [← i.comm_assoc, ← assoc (M.d a b), eq_sub_of_add_eq c₁.symm]
  simp [sub_comp, q.comm, S.i_q]

lemma d_i_h_q_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} i q) (hM : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} M) 0) (a b c : ℤ), ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) a b → ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) c a → ∀ {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} Q a) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} K a b) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} i b) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} hM b a) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} q a) h)))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Neg.neg.{_lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} i a) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} hM a c) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} q c) (HomologicalComplex.d.{_lu0, _lu1, 0} Q c a))))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.DegreewiseSplit.d_i_h_q.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
omit [HasBinaryBiproducts V] in

lemma s_d_t_d (a b c : ℤ) :
    (CategoryTheory.CategoryStruct.comp (S.s a) (CategoryTheory.CategoryStruct.comp (M.d a b) (CategoryTheory.CategoryStruct.comp (S.t b) (K.d b c)))) = -((CategoryTheory.CategoryStruct.comp (Q.d a b) (CategoryTheory.CategoryStruct.comp (S.s b) (CategoryTheory.CategoryStruct.comp (M.d b c) (S.t c))))) := by
  have e : (CategoryTheory.CategoryStruct.comp (S.t b) (K.d b c)) = (CategoryTheory.CategoryStruct.comp (M.d b c) (S.t c)) - (CategoryTheory.CategoryStruct.comp (q.f b) (CategoryTheory.CategoryStruct.comp (S.s b) (CategoryTheory.CategoryStruct.comp (M.d b c) (S.t c)))) :=
    eq_sub_of_add_eq (S.d_t b c).symm
  rw [e, comp_sub, comp_sub, M.d_comp_d_assoc, ← q.comm_assoc, S.sq_assoc]
  simp

private def contractionLeft (hM : Homotopy (𝟙 M) 0) (hQ : Homotopy (𝟙 Q) 0) : Homotopy (𝟙 K) 0 :=
  LTheory.homotopyCongr (Homotopy.nullHomotopy' fun a b _ ↦ (CategoryTheory.CategoryStruct.comp (i.f a) (CategoryTheory.CategoryStruct.comp (hM.hom a b) (S.t b))) -
    (CategoryTheory.CategoryStruct.comp (i.f a) (CategoryTheory.CategoryStruct.comp (hM.hom a b) (CategoryTheory.CategoryStruct.comp (q.f b) (CategoryTheory.CategoryStruct.comp (hQ.hom b (b + 1)) (CategoryTheory.CategoryStruct.comp (S.s (b + 1)) (CategoryTheory.CategoryStruct.comp (M.d (b + 1) b) (S.t b)))))))) (by
      ext n
      rw [Homotopy.nullHomotopicMap'_f (down_rel_succ n) (down_rel_pred n)]
      have c₁ := contraction_comm hM n (n - 1) (n + 1) (down_rel_pred n) (down_rel_succ n)
      have c₂ := contraction_comm hQ (n + 1) n (n + 1 + 1) (down_rel_succ n)
        (down_rel_succ (n + 1))
      have e₁ : (CategoryTheory.CategoryStruct.comp (S.t (n + 1)) (K.d (n + 1) n)) = (CategoryTheory.CategoryStruct.comp (M.d (n + 1) n) (S.t n)) -
          (CategoryTheory.CategoryStruct.comp (q.f (n + 1)) (CategoryTheory.CategoryStruct.comp (S.s (n + 1)) (CategoryTheory.CategoryStruct.comp (M.d (n + 1) n) (S.t n)))) :=
        eq_sub_of_add_eq (S.d_t (n + 1) n).symm
      have I : (CategoryTheory.CategoryStruct.comp (K.d n (n - 1)) (CategoryTheory.CategoryStruct.comp (i.f (n - 1)) (CategoryTheory.CategoryStruct.comp (hM.hom (n - 1) n) (S.t n)))) +
          (CategoryTheory.CategoryStruct.comp (i.f n) (CategoryTheory.CategoryStruct.comp (hM.hom n (n + 1)) (CategoryTheory.CategoryStruct.comp (S.t (n + 1)) (K.d (n + 1) n)))) = 𝟙 _ -
          (CategoryTheory.CategoryStruct.comp (i.f n) (CategoryTheory.CategoryStruct.comp (hM.hom n (n + 1)) (CategoryTheory.CategoryStruct.comp (q.f (n + 1)) (CategoryTheory.CategoryStruct.comp (S.s (n + 1)) (CategoryTheory.CategoryStruct.comp (M.d (n + 1) n) (S.t n)))))) := by
        rw [← i.comm_assoc, e₁, ← assoc (M.d n (n - 1)), eq_sub_of_add_eq c₁.symm]
        simp only [sub_comp, comp_sub, assoc, id_comp, S.it]
        abel
      have II : (CategoryTheory.CategoryStruct.comp (K.d n (n - 1)) (CategoryTheory.CategoryStruct.comp (i.f (n - 1)) (CategoryTheory.CategoryStruct.comp (hM.hom (n - 1) n) (CategoryTheory.CategoryStruct.comp (q.f n) (CategoryTheory.CategoryStruct.comp (hQ.hom n (n + 1)) (CategoryTheory.CategoryStruct.comp (S.s (n + 1)) (CategoryTheory.CategoryStruct.comp (M.d (n + 1) n) (S.t n)))))))) + (CategoryTheory.CategoryStruct.comp (i.f n) (CategoryTheory.CategoryStruct.comp (hM.hom n (n + 1)) (CategoryTheory.CategoryStruct.comp (q.f (n + 1)) (CategoryTheory.CategoryStruct.comp (hQ.hom (n + 1) (n + 1 + 1)) (CategoryTheory.CategoryStruct.comp (S.s (n + 1 + 1)) (CategoryTheory.CategoryStruct.comp (M.d (n + 1 + 1) (n + 1)) (CategoryTheory.CategoryStruct.comp (S.t (n + 1)) (K.d (n + 1) n)))))))) = -((CategoryTheory.CategoryStruct.comp (i.f n) (CategoryTheory.CategoryStruct.comp (hM.hom n (n + 1)) (CategoryTheory.CategoryStruct.comp (q.f (n + 1)) (CategoryTheory.CategoryStruct.comp (S.s (n + 1)) (CategoryTheory.CategoryStruct.comp (M.d (n + 1) n) (S.t n))))))) := by
        rw [S.d_i_h_q_assoc hM n (n - 1) (n + 1) (down_rel_pred n) (down_rel_succ n),
          S.s_d_t_d]
        conv_rhs => rw [← id_comp (S.s (n + 1)), c₂]
        simp only [add_comp, comp_add, assoc, neg_comp, comp_neg]
        abel
      simp only [comp_sub, sub_comp, assoc, id_f]
      rw [sub_add_sub_comm, I, II]
      abel) (by simp)

private def contractionRight (hK : Homotopy (𝟙 K) 0) (hM : Homotopy (𝟙 M) 0) : Homotopy (𝟙 Q) 0 :=
  LTheory.homotopyCongr (Homotopy.nullHomotopy' fun a b _ ↦ (CategoryTheory.CategoryStruct.comp (S.s a) (CategoryTheory.CategoryStruct.comp (hM.hom a b) (q.f b))) -
    (CategoryTheory.CategoryStruct.comp (S.s a) (CategoryTheory.CategoryStruct.comp (M.d a (a - 1)) (CategoryTheory.CategoryStruct.comp (S.t (a - 1)) (CategoryTheory.CategoryStruct.comp (hK.hom (a - 1) a) (CategoryTheory.CategoryStruct.comp (i.f a) (CategoryTheory.CategoryStruct.comp (hM.hom a b) (q.f b)))))))) (by
      ext n
      rw [Homotopy.nullHomotopicMap'_f (down_rel_succ n) (down_rel_pred n)]
      have c₁ := contraction_comm hM n (n - 1) (n + 1) (down_rel_pred n) (down_rel_succ n)
      have c₃ := contraction_comm hK (n - 1) (n - 1 - 1) n (down_rel_pred (n - 1))
        (down_rel_pred n)
      have e₁ : (CategoryTheory.CategoryStruct.comp (Q.d n (n - 1)) (S.s (n - 1))) = (CategoryTheory.CategoryStruct.comp (S.s n) (M.d n (n - 1))) -
          (CategoryTheory.CategoryStruct.comp (S.s n) (CategoryTheory.CategoryStruct.comp (M.d n (n - 1)) (CategoryTheory.CategoryStruct.comp (S.t (n - 1)) (i.f (n - 1))))) :=
        eq_sub_of_add_eq (S.s_d n (n - 1)).symm
      have I : (CategoryTheory.CategoryStruct.comp (Q.d n (n - 1)) (CategoryTheory.CategoryStruct.comp (S.s (n - 1)) (CategoryTheory.CategoryStruct.comp (hM.hom (n - 1) n) (q.f n)))) +
          (CategoryTheory.CategoryStruct.comp (S.s n) (CategoryTheory.CategoryStruct.comp (hM.hom n (n + 1)) (CategoryTheory.CategoryStruct.comp (q.f (n + 1)) (Q.d (n + 1) n)))) = 𝟙 _ -
          (CategoryTheory.CategoryStruct.comp (S.s n) (CategoryTheory.CategoryStruct.comp (M.d n (n - 1)) (CategoryTheory.CategoryStruct.comp (S.t (n - 1)) (CategoryTheory.CategoryStruct.comp (i.f (n - 1)) (CategoryTheory.CategoryStruct.comp (hM.hom (n - 1) n) (q.f n)))))) := by
        rw [← assoc, e₁, q.comm, ← assoc (hM.hom n (n + 1)), ← assoc (S.s n),
          eq_sub_of_add_eq' c₁.symm]
        simp only [sub_comp, comp_sub, assoc, id_comp, S.sq]
        abel
      have e₂ : (CategoryTheory.CategoryStruct.comp (Q.d n (n - 1)) (CategoryTheory.CategoryStruct.comp (S.s (n - 1)) (CategoryTheory.CategoryStruct.comp (M.d (n - 1) (n - 1 - 1)) (S.t (n - 1 - 1))))) =
          -((CategoryTheory.CategoryStruct.comp (S.s n) (CategoryTheory.CategoryStruct.comp (M.d n (n - 1)) (CategoryTheory.CategoryStruct.comp (S.t (n - 1)) (K.d (n - 1) (n - 1 - 1)))))) := by
        rw [S.s_d_t_d, neg_neg]
      have e₃ : (CategoryTheory.CategoryStruct.comp (i.f n) (CategoryTheory.CategoryStruct.comp (hM.hom n (n + 1)) (CategoryTheory.CategoryStruct.comp (q.f (n + 1)) (Q.d (n + 1) n)))) =
          -((CategoryTheory.CategoryStruct.comp (K.d n (n - 1)) (CategoryTheory.CategoryStruct.comp (i.f (n - 1)) (CategoryTheory.CategoryStruct.comp (hM.hom (n - 1) n) (q.f n))))) := by
        rw [S.d_i_h_q hM n (n - 1) (n + 1) (down_rel_pred n) (down_rel_succ n), neg_neg]
      have II : (CategoryTheory.CategoryStruct.comp (Q.d n (n - 1)) (CategoryTheory.CategoryStruct.comp (S.s (n - 1)) (CategoryTheory.CategoryStruct.comp (M.d (n - 1) (n - 1 - 1)) (CategoryTheory.CategoryStruct.comp (S.t (n - 1 - 1)) (CategoryTheory.CategoryStruct.comp (hK.hom (n - 1 - 1) (n - 1)) (CategoryTheory.CategoryStruct.comp (i.f (n - 1)) (CategoryTheory.CategoryStruct.comp (hM.hom (n - 1) n) (q.f n)))))))) +
          (CategoryTheory.CategoryStruct.comp (S.s n) (CategoryTheory.CategoryStruct.comp (M.d n (n - 1)) (CategoryTheory.CategoryStruct.comp (S.t (n - 1)) (CategoryTheory.CategoryStruct.comp (hK.hom (n - 1) n) (CategoryTheory.CategoryStruct.comp (i.f n) (CategoryTheory.CategoryStruct.comp (hM.hom n (n + 1)) (CategoryTheory.CategoryStruct.comp (q.f (n + 1)) (Q.d (n + 1) n)))))))) = -((CategoryTheory.CategoryStruct.comp (S.s n) (CategoryTheory.CategoryStruct.comp (M.d n (n - 1)) (CategoryTheory.CategoryStruct.comp (S.t (n - 1)) (CategoryTheory.CategoryStruct.comp (i.f (n - 1)) (CategoryTheory.CategoryStruct.comp (hM.hom (n - 1) n) (q.f n))))))) := by
        rw [e₃, reassoc_of% e₂]
        conv_rhs => rw [← id_comp (i.f (n - 1)), c₃]
        simp only [add_comp, comp_add, assoc, neg_comp, comp_neg]
        abel
      simp only [comp_sub, sub_comp, assoc, id_f]
      rw [sub_add_sub_comm, I, II]
      abel) (by simp)

end DegreewiseSplit

end DegreewiseSplit

section Ladder

variable {K M Q K' M' Q' : ChainComplex V ℤ} {i : K ⟶ M} {q : M ⟶ Q} {i' : K' ⟶ M'}
  {q' : M' ⟶ Q'} (S : LTheory.DegreewiseSplit i q) (S' : LTheory.DegreewiseSplit i' q')

protected def DegreewiseSplit.cone {l : K ⟶ K'} {m : M ⟶ M'} {r : Q ⟶ Q'} (h₁ : (CategoryTheory.CategoryStruct.comp i m) = (CategoryTheory.CategoryStruct.comp l i'))
    (h₂ : (CategoryTheory.CategoryStruct.comp q r) = (CategoryTheory.CategoryStruct.comp m q')) :
    LTheory.DegreewiseSplit (LTheory.coneMap (j := l) (j' := m) i i' h₁) (LTheory.coneMap (j := m) (j' := r) q q' h₂) where
  t n := (CategoryTheory.CategoryStruct.comp (fstX m n (n - 1) (down_rel_pred n)) (CategoryTheory.CategoryStruct.comp (S.t (n - 1)) (inlX l (n - 1) n (down_rel_pred n)))) +
    (CategoryTheory.CategoryStruct.comp (sndX m n) (CategoryTheory.CategoryStruct.comp (S'.t n) (inrX l n)))
  s n := (CategoryTheory.CategoryStruct.comp (fstX r n (n - 1) (down_rel_pred n)) (CategoryTheory.CategoryStruct.comp (S.s (n - 1)) (inlX m (n - 1) n (down_rel_pred n)))) +
    (CategoryTheory.CategoryStruct.comp (sndX r n) (CategoryTheory.CategoryStruct.comp (S'.s n) (inrX m n)))
  it n := by apply ext_from_X l (n - 1) n (down_rel_pred n) <;> simp
  sq n := by apply ext_from_X r (n - 1) n (down_rel_pred n) <;> simp
  total n := by
    apply ext_from_X m (n - 1) n (down_rel_pred n)
    · simp [add_comp]
    · simp [add_comp]

@[simp] lemma DegreewiseSplit.cone_s.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {K M Q K' M' Q' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} {i' : Quiver.Hom.{_lu0, max _lu1 _lu0} K' M'} {q' : Quiver.Hom.{_lu0, max _lu1 _lu0} M' Q'} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} i q) (S' : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} i' q') {l : Quiver.Hom.{_lu0, max _lu1 _lu0} K K'} {m : Quiver.Hom.{_lu0, max _lu1 _lu0} M M'} {r : Quiver.Hom.{_lu0, max _lu1 _lu0} Q Q'} (h₁ : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} i m) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} l i')) (h₂ : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} q r) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} m q')) (n : ℤ), Eq.{_lu0 + 1} (HSFormal.LTheory.DegreewiseSplit.s.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.cone.{_lu0, _lu1} S S' h₁ h₂) n) (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} r n (HSub.hSub.{0, 0, 0} n 1) (HSFormal.LTheory.down_rel_pred n)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.s.{_lu0, _lu1} S (HSub.hSub.{0, 0, 0} n 1)) (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} m (HSub.hSub.{0, 0, 0} n 1) n (HSFormal.LTheory.down_rel_pred n)))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} r n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.s.{_lu0, _lu1} S' n) (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} m n)))) := by intros; rfl
@[simp] lemma DegreewiseSplit.cone_t.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {K M Q K' M' Q' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} {i' : Quiver.Hom.{_lu0, max _lu1 _lu0} K' M'} {q' : Quiver.Hom.{_lu0, max _lu1 _lu0} M' Q'} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} i q) (S' : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} i' q') {l : Quiver.Hom.{_lu0, max _lu1 _lu0} K K'} {m : Quiver.Hom.{_lu0, max _lu1 _lu0} M M'} {r : Quiver.Hom.{_lu0, max _lu1 _lu0} Q Q'} (h₁ : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} i m) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} l i')) (h₂ : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} q r) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} m q')) (n : ℤ), Eq.{_lu0 + 1} (HSFormal.LTheory.DegreewiseSplit.t.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.cone.{_lu0, _lu1} S S' h₁ h₂) n) (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} m n (HSub.hSub.{0, 0, 0} n 1) (HSFormal.LTheory.down_rel_pred n)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.t.{_lu0, _lu1} S (HSub.hSub.{0, 0, 0} n 1)) (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} l (HSub.hSub.{0, 0, 0} n 1) n (HSFormal.LTheory.down_rel_pred n)))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} m n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.t.{_lu0, _lu1} S' n) (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} l n)))) := by intros; rfl
private def homotopyEquivLeft (em : HomotopyEquiv M M') (er : HomotopyEquiv Q Q') (l : K ⟶ K')
    (h₁ : (CategoryTheory.CategoryStruct.comp i em.hom) = (CategoryTheory.CategoryStruct.comp l i')) (h₂ : (CategoryTheory.CategoryStruct.comp q er.hom) = (CategoryTheory.CategoryStruct.comp em.hom q')) : HomotopyEquiv K K' :=
  LTheory.homotopyEquivOfCone ((S.cone S' h₁ h₂).contractionLeft (LTheory.coneContraction em)
    (LTheory.coneContraction er))

@[simp]
lemma homotopyEquivLeft_hom (em : HomotopyEquiv M M') (er : HomotopyEquiv Q Q') (l : K ⟶ K')
    (h₁ : (CategoryTheory.CategoryStruct.comp i em.hom) = (CategoryTheory.CategoryStruct.comp l i')) (h₂ : (CategoryTheory.CategoryStruct.comp q er.hom) = (CategoryTheory.CategoryStruct.comp em.hom q')) :
    (homotopyEquivLeft S S' em er l h₁ h₂).hom = l := rfl

private def homotopyEquivRight (el : HomotopyEquiv K K') (em : HomotopyEquiv M M') (r : Q ⟶ Q')
    (h₁ : (CategoryTheory.CategoryStruct.comp i em.hom) = (CategoryTheory.CategoryStruct.comp el.hom i')) (h₂ : (CategoryTheory.CategoryStruct.comp q r) = (CategoryTheory.CategoryStruct.comp em.hom q')) : HomotopyEquiv Q Q' :=
  LTheory.homotopyEquivOfCone ((S.cone S' h₁ h₂).contractionRight (LTheory.coneContraction el)
    (LTheory.coneContraction em))

@[simp]
lemma homotopyEquivRight_hom (el : HomotopyEquiv K K') (em : HomotopyEquiv M M') (r : Q ⟶ Q')
    (h₁ : (CategoryTheory.CategoryStruct.comp i em.hom) = (CategoryTheory.CategoryStruct.comp el.hom i')) (h₂ : (CategoryTheory.CategoryStruct.comp q r) = (CategoryTheory.CategoryStruct.comp em.hom q')) :
    (homotopyEquivRight S S' el em r h₁ h₂).hom = r := rfl

end Ladder

section SplitMono

variable {C D R : ChainComplex V ℤ} {j : C ⟶ D} {q : D ⟶ R} (S : LTheory.DegreewiseSplit j q)

protected def coneToCoker : LTheory.cone j ⟶ R where
  f n := (CategoryTheory.CategoryStruct.comp (sndX j n) (q.f n))
  comm' n n' h := by simp [d_sndX_assoc j n n' h, S.i_q]

@[simp] lemma coneToCoker_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {C D R : ChainComplex.{_lu0, _lu1, 0} V ℤ} {j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} D R} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} j q) (n : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.coneToCoker.{_lu0, _lu1} S) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j n) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} q n)) := by intros; rfl
protected def cokerToCone : R ⟶ LTheory.cone j where
  f n := (CategoryTheory.CategoryStruct.comp (S.s n) (inrX j n)) - (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (S.s n) (CategoryTheory.CategoryStruct.comp (D.d n (n - 1)) (S.t (n - 1))))) (inlX j (n - 1) n
    (down_rel_pred n)))
  comm' n n' h := by
    obtain rfl : n' = n - 1 := by simp at h; omega
    apply ext_to_X j (n - 1) (n - 1 - 1) (down_rel_pred _)
    · simp [d_fstX j n (n - 1) (n - 1 - 1) h (down_rel_pred _), S.s_d_t_d]
    · simp [d_sndX j n (n - 1) h, S.s_d n (n - 1)]

@[simp] lemma cokerToCone_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {C D R : ChainComplex.{_lu0, _lu1, 0} V ℤ} {j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} D R} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} j q) (n : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.cokerToCone.{_lu0, _lu1} S) n) (HSub.hSub.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.s.{_lu0, _lu1} S n) (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} j n)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.s.{_lu0, _lu1} S n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} D n (HSub.hSub.{0, 0, 0} n 1)) (HSFormal.LTheory.DegreewiseSplit.t.{_lu0, _lu1} S (HSub.hSub.{0, 0, 0} n 1)))) (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} j (HSub.hSub.{0, 0, 0} n 1) n (HSFormal.LTheory.down_rel_pred n)))) := by intros; rfl
lemma cokerToCone_coneToCoker : (CategoryTheory.CategoryStruct.comp (LTheory.cokerToCone S) (LTheory.coneToCoker S)) = 𝟙 R := by
  ext n; simp

protected def coneToCokerEquiv : HomotopyEquiv (LTheory.cone j) R where
  hom := LTheory.coneToCoker S
  inv := LTheory.cokerToCone S
  homotopyHomInvId := LTheory.homotopyCongr ((Homotopy.nullHomotopy' fun a b h ↦
    -((CategoryTheory.CategoryStruct.comp (sndX j a) (CategoryTheory.CategoryStruct.comp (S.t a) (inlX j a b h))))).add (Homotopy.refl (𝟙 (LTheory.cone j)))) (by
      ext n
      rw [add_f_apply, Homotopy.nullHomotopicMap'_f (down_rel_succ n) (down_rel_pred n)]
      apply ext_from_X j (n - 1) n (down_rel_pred n)
      · apply ext_to_X j n (n - 1) (down_rel_pred n)
        · simp [inlX_d_assoc j n (n - 1) (n - 1 - 1) (down_rel_pred n) (down_rel_pred _)]
        · simp [inlX_d_assoc j n (n - 1) (n - 1 - 1) (down_rel_pred n) (down_rel_pred _)]
      · apply ext_to_X j n (n - 1) (down_rel_pred n)
        · simp [d_fstX j _ _ _ (down_rel_succ n) (down_rel_pred n)]
          nth_rewrite 1 [S.d_t n (n - 1)]
          abel
        · simp [d_sndX j _ _ (down_rel_succ n)]
          rw [← S.total n]
          abel) (zero_add _)
  homotopyInvHomId := Homotopy.ofEq (cokerToCone_coneToCoker S)

end SplitMono

section Dual

open HSFormal.Compression

variable (J : Compression.StrictInvolution V) (N : ℤ)

omit [HasBinaryBiproducts V] in

protected def DegreewiseSplit.dual {K M Q : ChainComplex V ℤ} {i : K ⟶ M} {q : M ⟶ Q}
    (S : LTheory.DegreewiseSplit i q) : LTheory.DegreewiseSplit (Compression.dualHom J N q) (Compression.dualHom J N i) where
  t n := J.star (S.s (N - n))
  s n := J.star (S.t (N - n))
  it n := by simp [← J.star_comp]
  sq n := by simp [← J.star_comp]
  total n := by
    simp only [dualHom_f, ← J.star_comp, ← J.star_add]
    rw [add_comm, S.total]
    exact J.star_id _

@[simp] lemma DegreewiseSplit.dual_s.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} i q) (n : ℤ), Eq.{_lu0 + 1} (HSFormal.LTheory.DegreewiseSplit.s.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.dual.{_lu0, _lu1} J N S) n) (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HSFormal.LTheory.DegreewiseSplit.t.{_lu0, _lu1} S (HSub.hSub.{0, 0, 0} N n))) := by intros; rfl
@[simp] lemma DegreewiseSplit.dual_t.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} i q) (n : ℤ), Eq.{_lu0 + 1} (HSFormal.LTheory.DegreewiseSplit.t.{_lu0, _lu1} (HSFormal.LTheory.DegreewiseSplit.dual.{_lu0, _lu1} J N S) n) (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HSFormal.LTheory.DegreewiseSplit.s.{_lu0, _lu1} S (HSub.hSub.{0, 0, 0} N n))) := by intros; rfl
omit [HasBinaryBiproducts V] in

private def dualHomotopyEquiv {X Y : ChainComplex V ℤ} (e : HomotopyEquiv X Y) :
    HomotopyEquiv (Compression.dualComplex J N Y) (Compression.dualComplex J N X) where
  hom := Compression.dualHom J N e.hom
  inv := Compression.dualHom J N e.inv
  homotopyHomInvId := LTheory.homotopyCongr (Compression.dualHomotopy J N e.homotopyInvHomId) (by simp) (by simp)
  homotopyInvHomId := LTheory.homotopyCongr (Compression.dualHomotopy J N e.homotopyHomInvId) (by simp) (by simp)

@[simp] lemma dualHomotopyEquiv_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} X Y), Eq.{_lu0 + 1} (HomotopyEquiv.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.dualHomotopyEquiv.{_lu0, _lu1} J N e)) (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HomotopyEquiv.hom.{_lu0, _lu1, 0} e)) := by intros; rfl
@[simp] lemma dualHomotopyEquiv_homotopyHomInvId.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} X Y), Eq.{_lu0 + 1} (HomotopyEquiv.homotopyHomInvId.{_lu0, _lu1, 0} (HSFormal.LTheory.dualHomotopyEquiv.{_lu0, _lu1} J N e)) (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (HSFormal.Compression.dualHomotopy.{_lu1, _lu0} J N (HomotopyEquiv.homotopyInvHomId.{_lu0, _lu1, 0} e)) (HSFormal.LTheory.dualHomotopyEquiv._proof_1.{_lu0, _lu1} J N e) (HSFormal.LTheory.dualHomotopyEquiv._proof_2.{_lu0, _lu1} J N)) := by intros; rfl
@[simp] lemma dualHomotopyEquiv_homotopyInvHomId.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} X Y), Eq.{_lu0 + 1} (HomotopyEquiv.homotopyInvHomId.{_lu0, _lu1, 0} (HSFormal.LTheory.dualHomotopyEquiv.{_lu0, _lu1} J N e)) (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (HSFormal.Compression.dualHomotopy.{_lu1, _lu0} J N (HomotopyEquiv.homotopyHomInvId.{_lu0, _lu1, 0} e)) (HSFormal.LTheory.dualHomotopyEquiv._proof_3.{_lu0, _lu1} J N e) (HSFormal.LTheory.dualHomotopyEquiv._proof_2.{_lu0, _lu1} J N)) := by intros; rfl
@[simp] lemma dualHomotopyEquiv_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} X Y), Eq.{_lu0 + 1} (HomotopyEquiv.inv.{_lu0, _lu1, 0} (HSFormal.LTheory.dualHomotopyEquiv.{_lu0, _lu1} J N e)) (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HomotopyEquiv.inv.{_lu0, _lu1, 0} e)) := by intros; rfl
end Dual

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.LTheory.Cylinder
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

section KarSymm

variable {C : ChainComplex V ℤ}

lemma transposeHomFamily_conj (q : C ⟶ C) (h : ∀ i k, (Compression.dualComplex J N C).X i ⟶ C.X k) :
    LTheory.transposeHomFamily J N (fun i k ↦ (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N q).f i) (CategoryTheory.CategoryStruct.comp (h i k) (q.f k)))) =
      fun i k ↦ (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N q).f i) (CategoryTheory.CategoryStruct.comp (LTheory.transposeHomFamily J N h i k) (q.f k))) := by
  funext r r'
  simp only [LTheory.transposeHomFamily, dualHom_f, J.star_comp, J.star_star, bidual_hom_f,
    Linear.units_smul_comp, Linear.comp_units_smul, assoc, f_comp_eqToHom q (sub_sub_cancel N r')]

variable [Linear ℚ V]

lemma kar_symmHomotopy_hom {q : C ⟶ C} (hq : (CategoryTheory.CategoryStruct.comp q q) = q) {φ φ' : Compression.dualComplex J N C ⟶ C}
    (hφ : LTheory.IsStrictSymm J N φ) (hφ' : LTheory.IsStrictSymm J N φ') (H : Homotopy φ φ')
    (hH : ∀ r r', (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N q).f r) (CategoryTheory.CategoryStruct.comp (H.hom r r') (q.f r'))) = H.hom r r') (r r' : ℤ) :
    (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N q).f r) (CategoryTheory.CategoryStruct.comp ((LTheory.symmHomotopy hφ hφ' H).hom r r') (q.f r'))) =
      (LTheory.symmHomotopy hφ hφ' H).hom r r' := by
  have e : H.hom = fun i k ↦ (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N q).f i) (CategoryTheory.CategoryStruct.comp (H.hom i k) (q.f k))) :=
    funext₂ fun i k ↦ (hH i k).symm
  have hq' (i : ℤ) : (CategoryTheory.CategoryStruct.comp (q.f i) (q.f i)) = q.f i := by rw [← comp_f, hq]
  have hq'' (i : ℤ) : (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N q).f i) ((Compression.dualHom J N q).f i)) = (Compression.dualHom J N q).f i := by
    rw [← comp_f, ← dualHom_comp, hq]
  rw [symmHomotopy_hom, e, transposeHomFamily_conj]
  simp only [Pi.smul_apply, Pi.add_apply, Linear.comp_smul, Linear.smul_comp, comp_add, add_comp,
    assoc, hq', reassoc_of% (hq'' r)]

end KarSymm

namespace SymPoincare.HomotopyIsometry

variable {P Q : LTheory.SymPoincare J N} (e : SymPoincare.HomotopyIsometry P Q)
  (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r))

private def cylJ : (P.sum Q.neg b).C ⟶ Q.C := (CategoryTheory.CategoryStruct.comp (LTheory.sumFst b) e.f) + (CategoryTheory.CategoryStruct.comp (LTheory.sumSnd b) Q.p)

@[simp]
lemma sumInl_cylJ : (CategoryTheory.CategoryStruct.comp (LTheory.sumInl b) (e.cylJ b)) = e.f := by simp [cylJ]

@[simp]
lemma sumInr_cylJ : (CategoryTheory.CategoryStruct.comp (LTheory.sumInr b) (e.cylJ b)) = Q.p := by simp [cylJ]

lemma cylJ_kar : (CategoryTheory.CategoryStruct.comp ((P.sum Q.neg b).p) (CategoryTheory.CategoryStruct.comp (e.cylJ b) Q.p)) = e.cylJ b := by
  simp [cylJ, add_comp]

@[simp]
lemma dualHom_cylJ_dualHom_sumInl :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (e.cylJ b)) (Compression.dualHom J N (LTheory.sumInl b))) = Compression.dualHom J N e.f := by
  rw [← dualHom_comp, sumInl_cylJ]

@[simp] lemma dualHom_cylJ_dualHom_sumInl_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.SymPoincare.HomotopyIsometry.cylJ.{_lu0, _lu1} e b)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumInl.{_lu0, _lu1} b)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} e)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPoincare.HomotopyIsometry.dualHom_cylJ_dualHom_sumInl.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma dualHom_cylJ_dualHom_sumInr :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (e.cylJ b)) (Compression.dualHom J N (LTheory.sumInr b))) = Compression.dualHom J N Q.p := by
  rw [← dualHom_comp, sumInr_cylJ]

@[simp] lemma dualHom_cylJ_dualHom_sumInr_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.SymPoincare.HomotopyIsometry.cylJ.{_lu0, _lu1} e b)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumInr.{_lu0, _lu1} b)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} Q)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPoincare.HomotopyIsometry.dualHom_cylJ_dualHom_sumInr.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualHom_cylJ_conj : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (e.cylJ b)) (CategoryTheory.CategoryStruct.comp ((P.sum Q.neg b).φ) (e.cylJ b))) =
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N e.f) (CategoryTheory.CategoryStruct.comp P.φ e.f)) + -Q.φ := by
  simp [comp_add, add_comp]

private def cylKer : P.C ⟶ (P.sum Q.neg b).C := (CategoryTheory.CategoryStruct.comp P.p (LTheory.sumInl b)) - (CategoryTheory.CategoryStruct.comp e.f (LTheory.sumInr b))

@[simp]
lemma cylKer_cylJ : (CategoryTheory.CategoryStruct.comp (e.cylKer b) (e.cylJ b)) = 0 := by simp [cylKer, sub_comp]

@[simp]
lemma dualHom_sumFst_p_dualHom_sumInl :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N ((CategoryTheory.CategoryStruct.comp (LTheory.sumFst b) P.p))) (Compression.dualHom J N (LTheory.sumInl b))) = Compression.dualHom J N P.p := by
  rw [← dualHom_comp, sumInl_sumFst_assoc]

@[simp]
lemma dualHom_sumFst_p_dualHom_sumInr :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N ((CategoryTheory.CategoryStruct.comp (LTheory.sumFst b) P.p))) (Compression.dualHom J N (LTheory.sumInr b))) = 0 := by
  rw [← dualHom_comp, sumInr_sumFst_assoc, zero_comp, dualHom_zero]

variable [Linear ℚ V]

protected def cylHomotopy : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N e.f) (CategoryTheory.CategoryStruct.comp P.φ e.f))) Q.φ :=
  LTheory.symmHomotopy (P.symm.conj e.f) Q.symm (LTheory.karHomotopy (p := Compression.dualHom J N Q.p) (q := Q.p) e.conj
    (by simp only [assoc, e.f_comp_p]; rw [← assoc, ← dualHom_comp, e.f_comp_p]) Q.φ_kar)

lemma cylHomotopy_kar (r r' : ℤ) :
    (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N Q.p).f r) (CategoryTheory.CategoryStruct.comp (e.cylHomotopy.hom r r') (Q.p.f r'))) = e.cylHomotopy.hom r r' := by
  refine kar_symmHomotopy_hom Q.p_idem _ _ _ (fun r r' ↦ ?_) r r'
  have h₁ (i : ℤ) : (CategoryTheory.CategoryStruct.comp (Q.p.f i) (Q.p.f i)) = Q.p.f i := by rw [← comp_f, Q.p_idem]
  have h₂ : (CategoryTheory.CategoryStruct.comp (J.star (Q.p.f (N - r))) (J.star (Q.p.f (N - r)))) = J.star (Q.p.f (N - r)) := by
    rw [← J.star_comp, h₁]
  simp [h₁, reassoc_of% h₂]

protected def cylδφ : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (e.cylJ b)) (CategoryTheory.CategoryStruct.comp ((P.sum Q.neg b).φ) (e.cylJ b)))) 0 :=
  LTheory.homotopyCongr (e.cylHomotopy.add (Homotopy.refl (-Q.φ))) (e.dualHom_cylJ_conj b).symm (by simp)

@[simp]
lemma cylδφ_hom (r r' : ℤ) : (e.cylδφ b).hom r r' = e.cylHomotopy.hom r r' := by
  simp [HomotopyIsometry.cylδφ]

lemma dualHom_pD_comp_cylδφ_hom (r r' : ℤ) :
    (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N Q.p).f r) ((e.cylδφ b).hom r r')) = (e.cylδφ b).hom r r' := by
  rw [cylδφ_hom]
  conv_lhs => rw [← e.cylHomotopy_kar r r']
  rw [← assoc, ← comp_f, ← dualHom_comp, Q.p_idem, e.cylHomotopy_kar]

variable [HasBinaryBiproducts V]

lemma cyl_poincare (h : (CategoryTheory.CategoryStruct.comp ((P.sum Q.neg b).p) (e.cylJ b)) = (CategoryTheory.CategoryStruct.comp (e.cylJ b) Q.p)) :
    LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (LTheory.coneMap _ _ h)) Q.p (LTheory.relDuality (e.cylδφ b)) := by
  have hpP : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N P.p) (Compression.dualHom J N P.p)) = Compression.dualHom J N P.p := by
    rw [← dualHom_comp, P.p_idem]
  have hpJ : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J (N + 1) (LTheory.coneMap _ _ h)) (Compression.dualHom J (N + 1) (LTheory.coneMap _ _ h))) =
      Compression.dualHom J (N + 1) (LTheory.coneMap _ _ h) := by
    rw [← dualHom_comp, coneMap_idem h (P.sum Q.neg b).p_idem Q.p_idem]
  have hH := LTheory.coneHomotopy ((CategoryTheory.CategoryStruct.comp Q.p (LTheory.sumInr b))) h
    (by simp [cylKer] : (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (LTheory.sumFst b) P.p)) (e.cylKer b))) (e.cylJ b)) = (CategoryTheory.CategoryStruct.comp (e.cylJ b) (0)))
    (by simp [cylKer, cylJ, comp_sub]; abel) (by simp)
  have hs : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N P.p) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N ((CategoryTheory.CategoryStruct.comp (LTheory.sumFst b) P.p))) (LTheory.bdInc (J := J) (N := N) (e.cylJ b)))) (Compression.dualHom J (N + 1) (LTheory.coneMap _ _ h)))) = (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N ((CategoryTheory.CategoryStruct.comp (LTheory.sumFst b) P.p))) (LTheory.bdInc (e.cylJ b))) := by
    simp only [assoc]
    rw [bdInc_comp_dualHom_coneMap]
    simp only [← assoc, ← dualHom_comp]
    congr 2
    simp [add_comp]
  have hπ : LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (LTheory.coneMap _ _ h)) (Compression.dualHom J N P.p)
      (LTheory.coneDualFst (e.cylJ b) (e.cylKer b) (e.cylKer_cylJ b)) := by
    refine ⟨_, hs, ⟨Homotopy.ofEq ?_⟩, ⟨LTheory.homotopyCongr (Compression.dualHomotopy J (N + 1) hH).symm
      (coneDualFst_comp_bdInc _ _ _ _).symm rfl⟩⟩
    rw [assoc, bdInc_comp_coneDualFst, ← dualHom_comp]
    simp [cylKer]
  have hP : LTheory.IsKarEquiv (Compression.dualHom J N P.p) P.p P.φ := P.poincare
  have hφf : LTheory.IsKarEquiv (Compression.dualHom J N P.p) Q.p ((CategoryTheory.CategoryStruct.comp P.φ e.f)) :=
    hP.comp ⟨e.g, e.g_kar, ⟨e.gf⟩, ⟨e.fg⟩⟩ hpP P.p_idem Q.p_idem
  refine (hπ.comp hφf.neg hpJ hpP Q.p_idem).of_homotopy ?_
  have hsΨ : (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N ((CategoryTheory.CategoryStruct.comp (LTheory.sumFst b) P.p))) (LTheory.bdInc (e.cylJ b)))) (LTheory.relDuality (e.cylδφ b))) =
      -((CategoryTheory.CategoryStruct.comp P.φ e.f)) := by
    simp [comp_add]
  rw [← hsΨ]
  exact LTheory.homotopyCongr (((LTheory.homotopyCongr (Compression.dualHomotopy J (N + 1) hH) rfl
    (coneDualFst_comp_bdInc _ _ (e.cylKer_cylJ b) _).symm).symm.compRight
      (LTheory.relDuality (e.cylδφ b))))
    (by simp only [assoc]) (dualHom_coneMap_comp_relDuality h _ (P.sum Q.neg b).dualHom_p_comp_φ
      (e.dualHom_pD_comp_cylδφ_hom b))

omit [HasBinaryBiproducts V] in
lemma isSymmHomotopy_cylδφ : LTheory.IsSymmHomotopy J N (e.cylδφ b) := by
  have hs : LTheory.IsSymmHomotopy J N e.cylHomotopy := isSymmHomotopy_symmHomotopy _ _ _
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at hs ⊢
  rwa [show (e.cylδφ b).hom = e.cylHomotopy.hom from funext₂ (e.cylδφ_hom b)]

protected def cylinder : LTheory.SymPair J N where
  bd := P.sum Q.neg b
  D := Q.C
  pD := Q.p
  pD_idem := Q.p_idem
  support := Q.support.mono le_rfl (by omega)
  j := e.cylJ b
  j_kar := e.cylJ_kar b
  δφ := e.cylδφ b
  δφ_kar r r' := by rw [cylδφ_hom, e.cylHomotopy_kar]
  symm := e.isSymmHomotopy_cylδφ b
  poincare := e.cyl_poincare b _

@[simp] lemma cylinder_D.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V], Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.cylinder.{_lu0, _lu1} e b)) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) := by intros; rfl
@[simp] lemma cylinder_bd_C_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.cylinder.{_lu0, _lu1} e b))) r) (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (b r)) := by intros; rfl
@[simp] lemma cylinder_bd_C_d.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (r r' : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.cylinder.{_lu0, _lu1} e b))) r r') (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} (b r)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r r') (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} (b r')))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, _lu1} (b r)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} Q)) r r') (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, _lu1} (b r'))))) := by intros; rfl
@[simp] lemma cylinder_bd_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V], Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.cylinder.{_lu0, _lu1} e b))) (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) (HSFormal.LTheory.sumInl.{_lu0, _lu1} b))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} Q)) (HSFormal.LTheory.sumInr.{_lu0, _lu1} b)))) := by intros; rfl
@[simp] lemma cylinder_bd_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V], Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.cylinder.{_lu0, _lu1} e b))) (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumInl.{_lu0, _lu1} b)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) (HSFormal.LTheory.sumInl.{_lu0, _lu1} b))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumInr.{_lu0, _lu1} b)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} Q)) (HSFormal.LTheory.sumInr.{_lu0, _lu1} b)))) := by intros; rfl
@[simp] lemma cylinder_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V], Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.cylinder.{_lu0, _lu1} e b)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.cylJ.{_lu0, _lu1} e b) := by intros; rfl
@[simp] lemma cylinder_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V], Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.cylinder.{_lu0, _lu1} e b)) (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} Q) := by intros; rfl
@[simp] lemma cylinder_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V], Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.δφ.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.cylinder.{_lu0, _lu1} e b)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.cylδφ.{_lu0, _lu1} e b) := by intros; rfl
include e in

theorem nullCobordant_sum_neg : LTheory.NullCobordant (P.sum Q.neg b) :=
  ⟨e.cylinder b, rfl⟩

include e in
theorem cobordant (b : ∀ r, LTheory.UnitaryBicone J (P.C.X r) (Q.C.X r)) : LTheory.Cobordant P Q :=
  ⟨b, e.nullCobordant_sum_neg _⟩

end SymPoincare.HomotopyIsometry

namespace SymPoincare

variable [Linear ℚ V] [HasBinaryBiproducts V]

theorem nullCobordant_sum_neg_self (P : LTheory.SymPoincare J N)
    (b : ∀ r, BinaryBicone (P.C.X r) (P.C.X r)) :
    LTheory.NullCobordant (P.sum P.neg b) :=
  (SymPoincare.HomotopyIsometry.refl P).nullCobordant_sum_neg b

theorem cobordant_refl (P : LTheory.SymPoincare J N) (b : ∀ r, LTheory.UnitaryBicone J (P.C.X r) (P.C.X r)) :
    LTheory.Cobordant P P :=
  (SymPoincare.HomotopyIsometry.refl P).cobordant b

theorem Isometric.cobordant {P Q : LTheory.SymPoincare J N} (h : SymPoincare.Isometric P Q)
    (b : ∀ r, LTheory.UnitaryBicone J (P.C.X r) (Q.C.X r)) : LTheory.Cobordant P Q :=
  h.some.cobordant b

end SymPoincare

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.LTheory.ConcreteL
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

universe v u

section Cut

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

namespace SymPoincare

protected def HomotopyIsometry.ofEq {P Q : LTheory.SymPoincare J N} (f : P.C ⟶ Q.C) (g : Q.C ⟶ P.C)
    (f_kar : (CategoryTheory.CategoryStruct.comp P.p (CategoryTheory.CategoryStruct.comp f Q.p)) = f) (g_kar : (CategoryTheory.CategoryStruct.comp Q.p (CategoryTheory.CategoryStruct.comp g P.p)) = g) (fg : (CategoryTheory.CategoryStruct.comp f g) = P.p)
    (gf : (CategoryTheory.CategoryStruct.comp g f) = Q.p) (conj : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N f) (CategoryTheory.CategoryStruct.comp P.φ f)) = Q.φ) : SymPoincare.HomotopyIsometry P Q :=
  ⟨f, g, f_kar, g_kar, .ofEq fg, .ofEq gf, .ofEq conj⟩

protected def sumIsometry (P Q : LTheory.SymPoincare J N) (b b' : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r)) :
    SymPoincare.HomotopyIsometry (P.sum Q b) (P.sum Q b') := by
  refine .ofEq ((CategoryTheory.CategoryStruct.comp (LTheory.sumFst b) (CategoryTheory.CategoryStruct.comp P.p (LTheory.sumInl b'))) + (CategoryTheory.CategoryStruct.comp (LTheory.sumSnd b) (CategoryTheory.CategoryStruct.comp Q.p (LTheory.sumInr b'))))
    ((CategoryTheory.CategoryStruct.comp (LTheory.sumFst b') (CategoryTheory.CategoryStruct.comp P.p (LTheory.sumInl b))) + (CategoryTheory.CategoryStruct.comp (LTheory.sumSnd b') (CategoryTheory.CategoryStruct.comp Q.p (LTheory.sumInr b)))) ?_ ?_ ?_ ?_ ?_ <;>
    simp [add_comp, comp_add]

variable (P : LTheory.SymPoincare J N)

protected structure IsReducing (e : P.C ⟶ P.C) : Prop where
  idem : (CategoryTheory.CategoryStruct.comp e e) = e
  comm : (CategoryTheory.CategoryStruct.comp e P.p) = (CategoryTheory.CategoryStruct.comp P.p e)
  adj : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N e) P.φ) = (CategoryTheory.CategoryStruct.comp P.φ e)

namespace IsReducing

lemma idem_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {e : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P)}, HSFormal.LTheory.SymPoincare.IsReducing.{_lu0, _lu1} P e → ∀ {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} e (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} e h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} e h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPoincare.IsReducing.idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma comm_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {e : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P)}, HSFormal.LTheory.SymPoincare.IsReducing.{_lu0, _lu1} P e → ∀ {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} e (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} e h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPoincare.IsReducing.comm.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma adj_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {e : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P)}, HSFormal.LTheory.SymPoincare.IsReducing.{_lu0, _lu1} P e → ∀ {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N e) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} e h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPoincare.IsReducing.adj.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e

variable {P} {e e' : P.C ⟶ P.C}

lemma kar (he : P.IsReducing e) : (CategoryTheory.CategoryStruct.comp P.p (CategoryTheory.CategoryStruct.comp e (CategoryTheory.CategoryStruct.comp P.p e))) = (CategoryTheory.CategoryStruct.comp P.p e) := by
  rw [he.comm_assoc, P.p_idem_assoc, he.idem]

lemma zero : P.IsReducing 0 := ⟨by simp, by simp, by simp⟩

lemma add (he : P.IsReducing e) (he' : P.IsReducing e') (h : (CategoryTheory.CategoryStruct.comp e e') = 0) (h' : (CategoryTheory.CategoryStruct.comp e' e) = 0) :
    P.IsReducing (e + e') :=
  ⟨by simp [add_comp, comp_add, he.idem, he'.idem, h, h'],
    by simp [add_comp, comp_add, he.comm, he'.comm],
    by simp [add_comp, comp_add, he.adj, he'.adj]⟩

lemma sum {ι : Type*} (s : Finset ι) {e : ι → (P.C ⟶ P.C)} (he : ∀ i, P.IsReducing (e i))
    (horth : ∀ i j, i ≠ j → (CategoryTheory.CategoryStruct.comp (e i) (e j)) = 0) : P.IsReducing (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (he a).add ih ?_ ?_
    · rw [comp_sum]; exact Finset.sum_eq_zero fun i hi ↦ horth a i (by rintro rfl; exact ha hi)
    · rw [sum_comp]; exact Finset.sum_eq_zero fun i hi ↦ horth i a (by rintro rfl; exact ha hi)

end IsReducing

protected abbrev cut {e : P.C ⟶ P.C} (he : P.IsReducing e) : LTheory.SymPoincare J N where
  C := P.C
  p := (CategoryTheory.CategoryStruct.comp P.p e)
  p_idem := by rw [assoc, he.kar]
  support r hr := by simp [P.support r hr]
  φ := (CategoryTheory.CategoryStruct.comp P.φ e)
  φ_kar := by
    simp only [dualHom_comp, assoc, P.dualHom_p_comp_φ_assoc, he.adj_assoc, he.idem_assoc]
    rw [he.comm_assoc, he.idem, P.φ_comp_p_assoc]
  symm := by
    have h : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N e) (CategoryTheory.CategoryStruct.comp P.φ e)) = (CategoryTheory.CategoryStruct.comp P.φ e) := by rw [he.adj_assoc, he.idem]
    exact h ▸ P.symm.conj e
  poincare := by
    obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := P.poincare
    have hψ' : (CategoryTheory.CategoryStruct.comp P.p ψ) = ψ := by rw [← hψ]; simp
    have hd : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N e) (Compression.dualHom J N e)) = Compression.dualHom J N e := by rw [← dualHom_comp, he.idem]
    have hdc : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N e) (Compression.dualHom J N P.p)) = (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N P.p) (Compression.dualHom J N e)) := by
      rw [← dualHom_comp, ← dualHom_comp, he.comm]
    refine ⟨(CategoryTheory.CategoryStruct.comp e (CategoryTheory.CategoryStruct.comp ψ (Compression.dualHom J N e))), ?_, ⟨LTheory.homotopyCongr ((H₁.compRight e).compLeft e) ?_ ?_⟩,
      ⟨LTheory.homotopyCongr ((H₂.compRight (Compression.dualHom J N e)).compLeft (Compression.dualHom J N e)) ?_ ?_⟩⟩
    · simp only [assoc, dualHom_comp]
      rw [he.idem_assoc, reassoc_of% hd, hdc, ← he.comm_assoc, reassoc_of% hψ]
    · simp [he.adj_assoc, he.idem]
    · rw [he.comm_assoc, he.idem]
    · simp [he.adj_assoc, he.idem_assoc]
    · rw [dualHom_comp, reassoc_of% hdc, hd, hdc]

@[simp] lemma cut_C.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {e : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P)} (he : HSFormal.LTheory.SymPoincare.IsReducing.{_lu0, _lu1} P e), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.cut.{_lu0, _lu1} P he)) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) := by intros; rfl
@[simp] lemma cut_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {e : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P)} (he : HSFormal.LTheory.SymPoincare.IsReducing.{_lu0, _lu1} P e), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.cut.{_lu0, _lu1} P he)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) e) := by intros; rfl
@[simp] lemma cut_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {e : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P)} (he : HSFormal.LTheory.SymPoincare.IsReducing.{_lu0, _lu1} P e), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.cut.{_lu0, _lu1} P he)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) e) := by intros; rfl
protected def cutIsometry {e : P.C ⟶ P.C} (he : P.IsReducing e) (h : (CategoryTheory.CategoryStruct.comp P.p e) = P.p) :
    SymPoincare.HomotopyIsometry P (P.cut he) :=
  have h' : (CategoryTheory.CategoryStruct.comp P.φ e) = P.φ := by rw [← P.φ_comp_p, assoc, h]
  .ofIso (Iso.refl _) (by simp [h]) (by simp [h'])

private def cutCongr {e e' : P.C ⟶ P.C} (he : P.IsReducing e) (he' : P.IsReducing e') (h : e = e') :
    SymPoincare.HomotopyIsometry (P.cut he) (P.cut he') :=
  .ofIso (Iso.refl _) (by simp [h]) (by simp [h])

private def cutAddIsometry {e₁ e₂ : P.C ⟶ P.C} (h₁ : P.IsReducing e₁) (h₂ : P.IsReducing e₂)
    (h₁₂ : (CategoryTheory.CategoryStruct.comp e₁ e₂) = 0) (h₂₁ : (CategoryTheory.CategoryStruct.comp e₂ e₁) = 0) (b : ∀ r, BinaryBicone (P.C.X r) (P.C.X r)) :
    SymPoincare.HomotopyIsometry (P.cut (h₁.add h₂ h₁₂ h₂₁)) ((P.cut h₁).sum (P.cut h₂) b) := by
  have h₁₂' {Z} (h : P.C ⟶ Z) : (CategoryTheory.CategoryStruct.comp e₁ (CategoryTheory.CategoryStruct.comp e₂ h)) = 0 := by rw [← assoc, h₁₂, zero_comp]
  have h₂₁' {Z} (h : P.C ⟶ Z) : (CategoryTheory.CategoryStruct.comp e₂ (CategoryTheory.CategoryStruct.comp e₁ h)) = 0 := by rw [← assoc, h₂₁, zero_comp]
  refine .ofEq ((CategoryTheory.CategoryStruct.comp P.p (CategoryTheory.CategoryStruct.comp e₁ (LTheory.sumInl b))) + (CategoryTheory.CategoryStruct.comp P.p (CategoryTheory.CategoryStruct.comp e₂ (LTheory.sumInr b))))
    ((CategoryTheory.CategoryStruct.comp (LTheory.sumFst b) (CategoryTheory.CategoryStruct.comp P.p e₁)) + (CategoryTheory.CategoryStruct.comp (LTheory.sumSnd b) (CategoryTheory.CategoryStruct.comp P.p e₂))) ?_ ?_ ?_ ?_ ?_ <;>
    simp [add_comp, comp_add, h₁.comm_assoc, h₂.comm_assoc, h₁.idem_assoc, h₂.idem_assoc,
      h₁.idem, h₂.idem, h₁₂, h₂₁, h₁₂', h₂₁', h₁.adj_assoc, h₂.adj_assoc]

protected abbrev zero (C : ChainComplex V ℤ) : LTheory.SymPoincare J N where
  C := C
  p := 0
  p_idem := by simp
  support _ _ := rfl
  φ := 0
  φ_kar := by simp
  symm := by simp [LTheory.IsStrictSymm]
  poincare := ⟨0, by simp, ⟨.ofEq (by simp)⟩, ⟨.ofEq (by simp)⟩⟩

@[simp] lemma zero_C.{_lu0, _lu1} {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (C : ChainComplex.{_lu0, _lu1, 0} V ℤ) : (HSFormal.LTheory.SymPoincare.zero (J := J) (N := N) C).C = C := rfl
@[simp] lemma zero_p.{_lu0, _lu1} {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (C : ChainComplex.{_lu0, _lu1, 0} V ℤ) : (HSFormal.LTheory.SymPoincare.zero (J := J) (N := N) C).p = 0 := rfl
@[simp] lemma zero_φ.{_lu0, _lu1} {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (C : ChainComplex.{_lu0, _lu1, 0} V ℤ) : (HSFormal.LTheory.SymPoincare.zero (J := J) (N := N) C).φ = 0 := rfl
private def isometryOfPEqZero {P Q : LTheory.SymPoincare J N} (hP : P.p = 0) (hQ : Q.p = 0) :
    SymPoincare.HomotopyIsometry P Q :=
  have hφ : Q.φ = 0 := by rw [← Q.φ_comp_p, hQ, comp_zero]
  .ofEq 0 0 (by simp) (by simp) (by simp [hP]) (by simp [hQ]) (by simp [hφ])

end SymPoincare

end Cut

namespace Lconc

variable (A : LTheory.InvCat) (N : ℤ)

private inductive Rel : FreeAbelianGroup (LTheory.SymPoincare A.inv N) → Prop
  | sum (P Q : LTheory.SymPoincare A.inv N) (b : ∀ r, LTheory.UnitaryBicone A.inv (P.C.X r) (Q.C.X r)) :
      Rel (.of (P.sum Q fun r ↦ (b r).toBinaryBicone) - .of P - .of Q)
  | null (P : LTheory.SymPoincare A.inv N) : LTheory.NullCobordant P → Rel (.of P)

end Lconc

protected def Lconc (A : LTheory.InvCat) (N : ℤ) : Type :=
  FreeAbelianGroup (LTheory.SymPoincare A.inv N) ⧸ AddSubgroup.closure {x | LTheory.Lconc.Rel A N x}

namespace Lconc

variable {A B C : LTheory.InvCat} {N : ℤ}

protected instance : AddCommGroup (LTheory.Lconc A N) :=
  inferInstanceAs (AddCommGroup (_ ⧸ AddSubgroup.closure _))

protected def cls (P : LTheory.SymPoincare A.inv N) : LTheory.Lconc A N :=
  QuotientAddGroup.mk (s := AddSubgroup.closure {x | Rel A N x}) (.of P)

lemma cls_sum_unitary (P Q : LTheory.SymPoincare A.inv N)
    (b : ∀ r, LTheory.UnitaryBicone A.inv (P.C.X r) (Q.C.X r)) :
    Lconc.cls (P.sum Q fun r ↦ (b r).toBinaryBicone) = Lconc.cls P + Lconc.cls Q := by
  have h : (QuotientAddGroup.mk (FreeAbelianGroup.of (P.sum Q fun r ↦ (b r).toBinaryBicone) -
      .of P - .of Q) : LTheory.Lconc A N) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Rel.sum P Q b))
  rwa [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h

lemma cls_eq_zero {P : LTheory.SymPoincare A.inv N} (h : LTheory.NullCobordant P) : Lconc.cls P = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Rel.null P h))

protected def lift {M : Type*} [AddCommGroup M] (f : LTheory.SymPoincare A.inv N → M)
    (hsum : ∀ P Q (b : ∀ r, LTheory.UnitaryBicone A.inv (P.C.X r) (Q.C.X r)),
      f (P.sum Q fun r ↦ (b r).toBinaryBicone) = f P + f Q)
    (hnull : ∀ P, LTheory.NullCobordant P → f P = 0) : LTheory.Lconc A N →+ M :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) <| (AddSubgroup.closure_le _).mpr <| by
    rintro x (⟨P, Q, b⟩ | ⟨P, hP⟩)
    · simp [hsum]
    · simp [hnull P hP]

@[simp]
lemma lift_cls {M : Type*} [AddCommGroup M] (f : LTheory.SymPoincare A.inv N → M) (hsum hnull)
    (P : LTheory.SymPoincare A.inv N) : Lconc.lift f hsum hnull (Lconc.cls P) = f P :=
  FreeAbelianGroup.lift_apply_of f P

lemma hom_ext {M : Type*} [AddCommGroup M] {f g : LTheory.Lconc A N →+ M}
    (h : ∀ P, f (Lconc.cls P) = g (Lconc.cls P)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

protected def ub (P Q : LTheory.SymPoincare A.inv N) (r : ℤ) : LTheory.UnitaryBicone A.inv (P.C.X r) (Q.C.X r) :=
  (A.unitary _ _).some

lemma cls_neg (P : LTheory.SymPoincare A.inv N) : Lconc.cls P.neg = -Lconc.cls P := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← cls_sum_unitary P P.neg (Lconc.ub P P.neg)]
  exact cls_eq_zero (P.nullCobordant_sum_neg_self _)

lemma cls_eq_of_isometry {P Q : LTheory.SymPoincare A.inv N} (e : P.HomotopyIsometry Q) :
    Lconc.cls P = Lconc.cls Q := by
  have h := cls_eq_zero (e.nullCobordant_sum_neg fun r ↦ (Lconc.ub P Q.neg r).toBinaryBicone)
  rwa [cls_sum_unitary, cls_neg, add_neg_eq_zero] at h

lemma cls_eq_of_isometric {P Q : LTheory.SymPoincare A.inv N} (h : P.Isometric Q) : Lconc.cls P = Lconc.cls Q :=
  cls_eq_of_isometry h.some

lemma cls_sum (P Q : LTheory.SymPoincare A.inv N) (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r)) :
    Lconc.cls (P.sum Q b) = Lconc.cls P + Lconc.cls Q := by
  rw [cls_eq_of_isometry (P.sumIsometry Q b fun r ↦ (Lconc.ub P Q r).toBinaryBicone), cls_sum_unitary]

lemma cls_eq_of_cobordant {P Q : LTheory.SymPoincare A.inv N} (h : LTheory.Cobordant P Q) : Lconc.cls P = Lconc.cls Q := by
  obtain ⟨b, h⟩ := h
  rwa [← sub_eq_zero, sub_eq_add_neg, ← cls_neg, ← cls_sum, cls_eq_zero]

lemma cls_cut_add (P : LTheory.SymPoincare A.inv N) {e₁ e₂ : P.C ⟶ P.C} (h₁ : P.IsReducing e₁)
    (h₂ : P.IsReducing e₂) (h₁₂ : (CategoryTheory.CategoryStruct.comp e₁ e₂) = 0) (h₂₁ : (CategoryTheory.CategoryStruct.comp e₂ e₁) = 0) :
    Lconc.cls (P.cut (h₁.add h₂ h₁₂ h₂₁)) = Lconc.cls (P.cut h₁) + Lconc.cls (P.cut h₂) := by
  rw [cls_eq_of_isometry (P.cutAddIsometry h₁ h₂ h₁₂ h₂₁ fun r ↦ (Lconc.ub P P r).toBinaryBicone),
    cls_sum]

lemma cls_cut_eq {P : LTheory.SymPoincare A.inv N} {e e' : P.C ⟶ P.C} (he : P.IsReducing e)
    (he' : P.IsReducing e') (h : e = e') : Lconc.cls (P.cut he) = Lconc.cls (P.cut he') :=
  cls_eq_of_isometry (P.cutCongr he he' h)

lemma cls_cut_zero (P : LTheory.SymPoincare A.inv N) : Lconc.cls (P.cut .zero) = 0 := by
  have h := cls_cut_add P .zero .zero (by simp) (by simp)
  rwa [cls_cut_eq _ .zero (by simp), left_eq_add] at h

lemma cls_eq_zero_of_p_eq_zero {P : LTheory.SymPoincare A.inv N} (h : P.p = 0) : Lconc.cls P = 0 := by
  rw [cls_eq_of_isometry (LTheory.SymPoincare.isometryOfPEqZero h (by simp : (P.cut .zero).p = 0)),
    cls_cut_zero]

lemma cls_cut_of_eq (P : LTheory.SymPoincare A.inv N) {e : P.C ⟶ P.C} (he : P.IsReducing e)
    (h : (CategoryTheory.CategoryStruct.comp P.p e) = P.p) : Lconc.cls (P.cut he) = Lconc.cls P :=
  (cls_eq_of_isometry (P.cutIsometry he h)).symm

lemma cls_cut_sum (P : LTheory.SymPoincare A.inv N) {ι : Type*} (s : Finset ι) (e : ι → (P.C ⟶ P.C))
    (he : ∀ i, P.IsReducing (e i)) (horth : ∀ i j, i ≠ j → (CategoryTheory.CategoryStruct.comp (e i) (e j)) = 0)
    (hs : P.IsReducing (∑ i ∈ s, e i)) :
    Lconc.cls (P.cut hs) = ∑ i ∈ s, Lconc.cls (P.cut (he i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cls_cut_eq hs .zero (by simp) |>.trans (cls_cut_zero P)
  | insert a s ha ih =>
    have hs' := LTheory.SymPoincare.IsReducing.sum s he horth
    have h₁ : (CategoryTheory.CategoryStruct.comp (e a) (∑ i ∈ s, e i ))= 0 := by
      rw [comp_sum]; exact Finset.sum_eq_zero fun i hi ↦ horth a i (by rintro rfl; exact ha hi)
    have h₂ : (CategoryTheory.CategoryStruct.comp (∑ i ∈ s, e i) (e a)) = 0 := by
      rw [sum_comp]; exact Finset.sum_eq_zero fun i hi ↦ horth i a (by rintro rfl; exact ha hi)
    calc Lconc.cls (P.cut hs) = Lconc.cls (P.cut ((he a).add hs' h₁ h₂)) :=
          cls_cut_eq _ _ (Finset.sum_insert ha)
      _ = _ := by rw [cls_cut_add P (he a) hs' h₁ h₂, ih hs', Finset.sum_insert ha]

lemma cls_eq_zero_of_neg (hN : N < 0) (P : LTheory.SymPoincare A.inv N) : Lconc.cls P = 0 :=
  cls_eq_zero_of_p_eq_zero (by ext r; exact P.support r (by omega))

open ZeroObject in

lemma cls_surjective : Function.Surjective (Lconc.cls : LTheory.SymPoincare A.inv N → LTheory.Lconc A N) := by
  intro x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction x using FreeAbelianGroup.induction_on with
  | zero => exact ⟨.zero 0, cls_eq_zero_of_p_eq_zero rfl⟩
  | of P => exact ⟨P, rfl⟩
  | neg P _ => exact ⟨P.neg, cls_neg P⟩
  | add x y hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P.sum Q fun r ↦ (Lconc.ub P Q r).toBinaryBicone, by
      rw [cls_sum, hP, hQ]; rfl⟩

end Lconc

section Retract

variable {A B : LTheory.InvCat} {N : ℤ} {Φ Ψ : A ⟶ B} (ι : Ψ.F ⟶ Φ.F)

private def adjNatTrans : Φ.F ⟶ Ψ.F where
  app X := B.inv.star (ι.app X)
  naturality X Y f := by
    have := congrArg B.inv.star (ι.naturality (A.inv.star f))
    simpa [B.inv.star_comp, Φ.map_star, Ψ.map_star, B.inv.star_star] using this.symm

@[simp] lemma adjNatTrans_app : ∀ {A B : HSFormal.LTheory.InvCat} {Φ Ψ : A ⟶ B} (ι : Ψ.F ⟶ Φ.F) (X : A.carrier), (HSFormal.LTheory.adjNatTrans ι).app X = B.inv.star (ι.app X) := by intros; rfl
@[simp]
lemma map_comp_star_app {X Y : A} (f : X ⟶ Y) :
    (CategoryTheory.CategoryStruct.comp (Φ.F.map f) (B.inv.star (ι.app Y))) = (CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app X)) (Ψ.F.map f)) :=
  (adjNatTrans ι).naturality f

@[simp] lemma map_comp_star_app_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {Φ Ψ : A ⟶ B} (ι : Ψ.F ⟶ Φ.F) {X Y : A.carrier} (f : X ⟶ Y) {Z : B.carrier} (h : Ψ.F.obj Y ⟶ Z), CategoryTheory.CategoryStruct.comp (Φ.F.map f) (CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app Y)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app X)) (CategoryTheory.CategoryStruct.comp (Ψ.F.map f) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.map_comp_star_app _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private abbrev natChain {Φ Ψ : A ⟶ B} (ι : Ψ.F ⟶ Φ.F) (C : ChainComplex A ℤ) :
    (Ψ : LTheory.InvFunctor A.inv B.inv).mapC C ⟶ (Φ : LTheory.InvFunctor A.inv B.inv).mapC C :=
  (NatTrans.mapHomologicalComplex ι _).app C

variable (P : LTheory.SymPoincare A.inv N)

protected abbrev retractIdem : (P.map Φ).C ⟶ (P.map Φ).C := natChain ((CategoryTheory.CategoryStruct.comp (adjNatTrans ι) ι)) P.C

omit ι in
@[simp]
lemma map_p_f_idem (F : A ⥤ B) (r : ℤ) :
    (CategoryTheory.CategoryStruct.comp (F.map (P.p.f r)) (F.map (P.p.f r))) = F.map (P.p.f r) := by
  rw [← F.map_comp, ← comp_f, P.p_idem]

variable {ι} (hι : ∀ X, (CategoryTheory.CategoryStruct.comp (ι.app X) (B.inv.star (ι.app X))) = 𝟙 _)
include hι

lemma isReducing_retractIdem : (P.map Φ).IsReducing (LTheory.retractIdem ι P) where
  idem := by
    ext r
    change (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app (P.C.X r))) (ι.app (P.C.X r)))) (CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app (P.C.X r))) (ι.app (P.C.X r)))) =
      (CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app (P.C.X r))) (ι.app (P.C.X r)))
    simp [reassoc_of% (hι _)]
  comm := by
    ext r
    change (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app (P.C.X r))) (ι.app (P.C.X r)))) (Φ.F.map (P.p.f r))) =
      (CategoryTheory.CategoryStruct.comp (Φ.F.map (P.p.f r)) (CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app (P.C.X r))) (ι.app (P.C.X r))))
    simp
  adj := by
    ext r
    change (CategoryTheory.CategoryStruct.comp (B.inv.star ((CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app (P.C.X (N - r)))) (ι.app (P.C.X (N - r)))))) (Φ.F.map (P.φ.f r))) =
      (CategoryTheory.CategoryStruct.comp (Φ.F.map (P.φ.f r)) (CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app (P.C.X r))) (ι.app (P.C.X r))))
    simp [B.inv.star_comp, B.inv.star_star]

protected def retractIsometry :
    ((P.map Φ).cut (isReducing_retractIdem P hι)).HomotopyIsometry (P.map Ψ) := by
  have hk (r : ℤ) : (CategoryTheory.CategoryStruct.comp (Ψ.F.map (A.inv.star (P.p.f (N - r)))) (CategoryTheory.CategoryStruct.comp (Ψ.F.map (P.φ.f r)) (Ψ.F.map (P.p.f r)))) = Ψ.F.map (P.φ.f r) := by
    have := congrArg (fun φ ↦ Ψ.F.map (φ.f r)) P.φ_kar
    simpa only [comp_f, dualHom_f, Functor.map_comp] using this
  have hι₂ (X : A) {Z : B} (h : Ψ.F.obj X ⟶ Z) : (CategoryTheory.CategoryStruct.comp (ι.app X) (CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app X)) h)) = h := by
    rw [← assoc, hι, id_comp]
  refine .ofEq ((CategoryTheory.CategoryStruct.comp ((P.map Φ).p) (natChain (adjNatTrans ι) P.C))) ((CategoryTheory.CategoryStruct.comp ((P.map Ψ).p) (natChain ι P.C)))
    ?_ ?_ ?_ ?_ ?_
  · ext r
    change (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (Φ.F.map (P.p.f r)) (CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app (P.C.X r))) (ι.app (P.C.X r))))) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (Φ.F.map (P.p.f r)) (B.inv.star (ι.app (P.C.X r))))) (Ψ.F.map (P.p.f r)))) =
      (CategoryTheory.CategoryStruct.comp (Φ.F.map (P.p.f r)) (B.inv.star (ι.app (P.C.X r))))
    simp [hι₂]
  · ext r
    change (CategoryTheory.CategoryStruct.comp (Ψ.F.map (P.p.f r)) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (Ψ.F.map (P.p.f r)) (ι.app (P.C.X r)))) (CategoryTheory.CategoryStruct.comp (Φ.F.map (P.p.f r)) (CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app (P.C.X r))) (ι.app (P.C.X r)))))) =
      (CategoryTheory.CategoryStruct.comp (Ψ.F.map (P.p.f r)) (ι.app (P.C.X r)))
    simp [hι₂]
  · ext r
    change (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (Φ.F.map (P.p.f r)) (B.inv.star (ι.app (P.C.X r))))) (CategoryTheory.CategoryStruct.comp (Ψ.F.map (P.p.f r)) (ι.app (P.C.X r)))) =
      (CategoryTheory.CategoryStruct.comp (Φ.F.map (P.p.f r)) (CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app (P.C.X r))) (ι.app (P.C.X r))))
    simp [hι₂]
  · ext r
    change (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (Ψ.F.map (P.p.f r)) (ι.app (P.C.X r)))) (CategoryTheory.CategoryStruct.comp (Φ.F.map (P.p.f r)) (B.inv.star (ι.app (P.C.X r))))) = Ψ.F.map (P.p.f r)
    simp [hι₂]
  · ext r
    change (CategoryTheory.CategoryStruct.comp (B.inv.star ((CategoryTheory.CategoryStruct.comp (Φ.F.map (P.p.f (N - r))) (B.inv.star (ι.app (P.C.X (N - r))))))) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (Φ.F.map (P.φ.f r)) (CategoryTheory.CategoryStruct.comp (B.inv.star (ι.app (P.C.X r))) (ι.app (P.C.X r))))) (CategoryTheory.CategoryStruct.comp (Φ.F.map (P.p.f r)) (B.inv.star (ι.app (P.C.X r)))))) = Ψ.F.map (P.φ.f r)
    simp [B.inv.star_comp, B.inv.star_star, ← Ψ.map_star, hk, hι₂]

end Retract

namespace Lconc

variable {A B C : LTheory.InvCat} {N : ℤ}

protected def map (Φ : A ⟶ B) : LTheory.Lconc A N →+ LTheory.Lconc B N :=
  Lconc.lift (fun P ↦ Lconc.cls (P.map Φ))
    (fun P Q b ↦ (cls_eq_of_isometry (LTheory.SymPoincare.mapSum Φ P Q _)).trans
      (cls_sum (P.map Φ) (Q.map Φ) _))
    (fun _ hP ↦ cls_eq_zero (hP.map Φ))

@[simp]
lemma map_cls (Φ : A ⟶ B) (P : LTheory.SymPoincare A.inv N) : Lconc.map Φ (Lconc.cls P) = Lconc.cls (P.map Φ) :=
  lift_cls _ _ _ P

@[simp]
lemma map_id : Lconc.map (𝟙 A) = AddMonoidHom.id (LTheory.Lconc A N) := by
  apply hom_ext; intro P; simp; rfl

lemma map_comp (Φ : A ⟶ B) (Ψ : B ⟶ C) :
    Lconc.map ((CategoryTheory.CategoryStruct.comp Φ Ψ)) = (Lconc.map Ψ).comp (Lconc.map Φ : LTheory.Lconc A N →+ _) := by
  apply hom_ext; intro P; simp; rfl

lemma map_retract {Φ Ψ : A ⟶ B} (ι : Ψ.F ⟶ Φ.F)
    (hι : ∀ X, (CategoryTheory.CategoryStruct.comp (ι.app X) (B.inv.star (ι.app X))) = 𝟙 _) (P : LTheory.SymPoincare A.inv N) :
    Lconc.cls (P.map Ψ) = Lconc.cls ((P.map Φ).cut (isReducing_retractIdem P hι)) :=
  (cls_eq_of_isometry (LTheory.retractIsometry P hι)).symm

theorem map_eq_of_unitaryIso {Φ Ψ : A ⟶ B} (e : LTheory.InvCat.UnitaryIso Φ Ψ) :
    (Lconc.map Φ : LTheory.Lconc A N →+ _) = Lconc.map Ψ := by
  apply hom_ext; intro P
  rw [map_cls, map_cls, map_retract e.iso.inv (fun X ↦ by simp [e.star_inv]), cls_cut_of_eq]
  ext r
  change (CategoryTheory.CategoryStruct.comp (Φ.F.map (P.p.f r)) (CategoryTheory.CategoryStruct.comp (B.inv.star (e.iso.inv.app (P.C.X r))) (e.iso.inv.app (P.C.X r)))) =
    Φ.F.map (P.p.f r)
  simp [e.star_inv]

lemma hom_sum_f {ι : Type*} {X Y : ChainComplex B ℤ} (s : Finset ι) (f : ι → (X ⟶ Y)) (r : ℤ) :
    (∑ i ∈ s, f i).f r = ∑ i ∈ s, (f i).f r :=
  map_sum (HomologicalComplex.eval B _ r).mapAddHom f s

theorem map_finSum {ι : Type*} [Fintype ι] {Φ : ι → (A ⟶ B)} {S : A ⟶ B}
    (h : LTheory.InvCat.IsFinSum Φ S) : (Lconc.map S : LTheory.Lconc A N →+ _) = ∑ i, Lconc.map (Φ i) := by
  classical
  apply hom_ext; intro P
  simp only [map_cls, AddMonoidHom.finsetSum_apply]
  have he i := isReducing_retractIdem P (h.inc_star_self i)
  have horth : ∀ i j, i ≠ j → (CategoryTheory.CategoryStruct.comp (LTheory.retractIdem (h.inc i) P) (LTheory.retractIdem (h.inc j) P)) = 0 :=
    fun i j hij ↦ by
      ext r
      change (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (B.inv.star ((h.inc i).app (P.C.X r))) ((h.inc i).app (P.C.X r)))) (CategoryTheory.CategoryStruct.comp (B.inv.star ((h.inc j).app (P.C.X r))) ((h.inc j).app (P.C.X r)))) = 0
      simp [reassoc_of% (h.inc_star_ne i j hij)]
  have htot : ∑ i, LTheory.retractIdem (h.inc i) P = 𝟙 _ := by
    ext r
    rw [hom_sum_f]
    change ∑ i, (CategoryTheory.CategoryStruct.comp (B.inv.star ((h.inc i).app (P.C.X r))) ((h.inc i).app (P.C.X r))) =
      𝟙 (S.F.obj (P.C.X r))
    exact h.total (P.C.X r)
  rw [← cls_cut_of_eq (P.map S) (LTheory.SymPoincare.IsReducing.sum Finset.univ he horth)
    (by rw [htot, comp_id]), cls_cut_sum _ _ _ he horth]
  exact Finset.sum_congr rfl fun i _ ↦ (map_retract _ (h.inc_star_self i) P).symm

lemma map_eq_zero_of_isZero {Φ : A ⟶ B} (h : ∀ X, IsZero (Φ.F.obj X)) :
    (Lconc.map Φ : LTheory.Lconc A N →+ _) = 0 := by
  apply hom_ext; intro P
  exact cls_eq_zero_of_p_eq_zero (by ext r; exact (h _).eq_of_src _ _)

end Lconc

namespace InvCat

variable {ι : Type} (A : ι → LTheory.InvCat)

protected instance : Preadditive (∀ i, A i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ _ _ _ := funext fun _ ↦ add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := funext fun _ ↦ comp_add _ _ _ _ _ _

protected instance : Linear ℚ (∀ i, A i) where
  homModule X Y := inferInstanceAs (Module ℚ (∀ i, X i ⟶ Y i))
  smul_comp _ _ _ _ _ _ := funext fun _ ↦ Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := funext fun _ ↦ Linear.comp_smul _ _ _ _ _ _

lemma pi_isZero {X : ∀ i, A i} (h : ∀ i, IsZero (X i)) : IsZero X :=
  (IsZero.iff_id_eq_zero _).mpr (funext fun i ↦ (h i).eq_of_src _ _)

open ZeroObject in
protected instance : HasZeroObject (∀ i, A i) := ⟨⟨fun _ ↦ 0, pi_isZero A fun _ ↦ isZero_zero _⟩⟩

variable {A} in

private def piBicone {X Y : ∀ i, A i} (b : ∀ i, BinaryBicone (X i) (Y i)) : BinaryBicone X Y where
  pt i := (b i).pt
  fst i := (b i).fst
  snd i := (b i).snd
  inl i := (b i).inl
  inr i := (b i).inr
  inl_fst := funext fun i ↦ (b i).inl_fst
  inl_snd := funext fun i ↦ (b i).inl_snd
  inr_fst := funext fun i ↦ (b i).inr_fst
  inr_snd := funext fun i ↦ (b i).inr_snd

@[simp] lemma piBicone_fst : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} {X Y : (i : ι) → (A i).carrier} (b : (i : ι) → CategoryTheory.Limits.BinaryBicone (X i) (Y i)) (i : ι), (HSFormal.LTheory.InvCat.piBicone b).fst i = (b i).fst := by intros; rfl
@[simp] lemma piBicone_inl : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} {X Y : (i : ι) → (A i).carrier} (b : (i : ι) → CategoryTheory.Limits.BinaryBicone (X i) (Y i)) (i : ι), (HSFormal.LTheory.InvCat.piBicone b).inl i = (b i).inl := by intros; rfl
@[simp] lemma piBicone_inr : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} {X Y : (i : ι) → (A i).carrier} (b : (i : ι) → CategoryTheory.Limits.BinaryBicone (X i) (Y i)) (i : ι), (HSFormal.LTheory.InvCat.piBicone b).inr i = (b i).inr := by intros; rfl
@[simp] lemma piBicone_pt : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} {X Y : (i : ι) → (A i).carrier} (b : (i : ι) → CategoryTheory.Limits.BinaryBicone (X i) (Y i)) (i : ι), (HSFormal.LTheory.InvCat.piBicone b).pt i = (b i).pt := by intros; rfl
@[simp] lemma piBicone_snd : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} {X Y : (i : ι) → (A i).carrier} (b : (i : ι) → CategoryTheory.Limits.BinaryBicone (X i) (Y i)) (i : ι), (HSFormal.LTheory.InvCat.piBicone b).snd i = (b i).snd := by intros; rfl
variable {A} in

private def piBiconeIsBilimit {X Y : ∀ i, A i} (b : ∀ i, LTheory.UnitaryBicone (A i).inv (X i) (Y i)) :
    (piBicone fun i ↦ (b i).toBinaryBicone).IsBilimit :=
  isBinaryBilimitOfTotal _ (funext fun i ↦ IsBilimit.binary_total (b i).isBilimit)

protected instance : HasBinaryBiproducts (∀ i, A i) :=
  ⟨fun X Y ↦ HasBinaryBiproduct.mk ⟨_, piBiconeIsBilimit fun i ↦ ((A i).unitary (X i) (Y i)).some⟩⟩

protected instance : HasFiniteBiproducts (∀ i, A i) := hasFiniteBiproducts_of_binary

private def piInvolution : Compression.StrictInvolution (∀ i, A i) where
  star f i := (A i).inv.star (f i)
  star_comp f g := funext fun i ↦ (A i).inv.star_comp (f i) (g i)
  star_id X := funext fun i ↦ (A i).inv.star_id (X i)
  star_add f g := funext fun i ↦ (A i).inv.star_add (f i) (g i)
  star_star f := funext fun i ↦ (A i).inv.star_star (f i)

@[simp] lemma piInvolution_star : ∀ {ι : Type} (A : ι → HSFormal.LTheory.InvCat) {X Y : (i : ι) → (A i).carrier} (f : X ⟶ Y) (i : ι), (HSFormal.LTheory.InvCat.piInvolution A).star f i = (A i).inv.star (f i) := by intros; rfl
protected def pi : LTheory.InvCat where
  carrier := ∀ i, A i
  inv := piInvolution A
  unitary X Y :=
    ⟨{ toBinaryBicone := piBicone fun i ↦ ((A i).unitary (X i) (Y i)).some.toBinaryBicone
       isBilimit := piBiconeIsBilimit fun i ↦ ((A i).unitary (X i) (Y i)).some
       star_inl := funext fun i ↦ ((A i).unitary (X i) (Y i)).some.star_inl
       star_inr := funext fun i ↦ ((A i).unitary (X i) (Y i)).some.star_inr }⟩

protected def eval (i : ι) : InvCat.pi A ⟶ A i where
  F := Pi.eval (fun i ↦ (A i).carrier) i
  additive := ⟨rfl⟩
  map_star _ := rfl

@[simp] lemma eval_F : ∀ {ι : Type} (A : ι → HSFormal.LTheory.InvCat) (i : ι), (HSFormal.LTheory.InvCat.eval A i).F = CategoryTheory.Pi.eval (fun (i : ι) => (A i).carrier) i := by intros; rfl
variable {A}

@[simp] lemma pi_add_apply {X Y : InvCat.pi A} (f g : X ⟶ Y) (i : ι) : (f + g) i = f i + g i := rfl

@[simp] lemma pi_zero_apply {X Y : InvCat.pi A} (i : ι) : (0 : X ⟶ Y) i = 0 := rfl

@[simp] lemma pi_sum_apply {X Y : InvCat.pi A} {κ : Type*} (s : Finset κ) (f : κ → (X ⟶ Y)) (i : ι) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i :=
  map_sum (⟨⟨fun g : X ⟶ Y ↦ g i, rfl⟩, fun _ _ ↦ rfl⟩ : (X ⟶ Y) →+ (X i ⟶ Y i)) f s

@[simp] lemma pi_units_smul_apply {X Y : InvCat.pi A} (u : ℤˣ) (f : X ⟶ Y) (i : ι) :
    (u • f) i = u • f i := rfl

@[simp] lemma pi_comp_apply {X Y Z : InvCat.pi A} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ι) :
    ((CategoryTheory.CategoryStruct.comp f g)) i = (CategoryTheory.CategoryStruct.comp (f i) (g i)) := rfl

@[simp] lemma pi_id_apply (X : InvCat.pi A) (i : ι) : (𝟙 X : X ⟶ X) i = 𝟙 (X i) := rfl

@[simp] lemma pi_star_apply {X Y : InvCat.pi A} (f : X ⟶ Y) (i : ι) :
    (LTheory.InvCat.pi A).inv.star f i = (A i).inv.star (f i) := rfl

@[simp] lemma pi_eqToHom_apply {X Y : InvCat.pi A} (h : X = Y) (i : ι) :
    (eqToHom h : X ⟶ Y) i = eqToHom (congrFun h i) := by
  subst h; rfl

private def piComplex (C : ∀ i, ChainComplex (A i) ℤ) : ChainComplex (LTheory.InvCat.pi A) ℤ where
  X r i := (C i).X r
  d r r' i := (C i).d r r'
  shape r r' h := funext fun i ↦ (C i).shape r r' h
  d_comp_d' r r' r'' _ _ := funext fun i ↦ (C i).d_comp_d r r' r''

@[simp] lemma piComplex_X : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} (C : (i : ι) → ChainComplex (A i).carrier ℤ) (r : ℤ) (i : ι), (HSFormal.LTheory.InvCat.piComplex C).X r i = (C i).X r := by intros; rfl
@[simp] lemma piComplex_d : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} (C : (i : ι) → ChainComplex (A i).carrier ℤ) (r r' : ℤ) (i : ι), (HSFormal.LTheory.InvCat.piComplex C).d r r' i = (C i).d r r' := by intros; rfl
variable {N : ℤ} {C D : ∀ i, ChainComplex (A i) ℤ}

private def piHom (f : ∀ i, C i ⟶ D i) : piComplex C ⟶ piComplex D where
  f r i := (f i).f r
  comm' r r' _ := funext fun i ↦ (f i).comm r r'

@[simp] lemma piHom_f : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} {C D : (i : ι) → ChainComplex (A i).carrier ℤ} (f : (i : ι) → C i ⟶ D i) (r : ℤ) (i : ι), (HSFormal.LTheory.InvCat.piHom f).f r i = (f i).f r := by intros; rfl
private def piDualHom (f : ∀ i, Compression.dualComplex (A i).inv N (C i) ⟶ D i) :
    Compression.dualComplex (LTheory.InvCat.pi A).inv N (piComplex C) ⟶ piComplex D where
  f r i := (f i).f r
  comm' r r' _ := funext fun i ↦ (f i).comm r r'

@[simp] lemma piDualHom_f : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} {N : ℤ} {C D : (i : ι) → ChainComplex (A i).carrier ℤ} (f : (i : ι) → HSFormal.Compression.dualComplex (A i).inv N (C i) ⟶ D i) (r : ℤ) (i : ι), (HSFormal.LTheory.InvCat.piDualHom f).f r i = (f i).f r := by intros; rfl
private def piToDual (f : ∀ i, C i ⟶ Compression.dualComplex (A i).inv N (D i)) :
    piComplex C ⟶ Compression.dualComplex (LTheory.InvCat.pi A).inv N (piComplex D) where
  f r i := (f i).f r
  comm' r r' _ := funext fun i ↦ (f i).comm r r'

@[simp] lemma piToDual_f : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} {N : ℤ} {C D : (i : ι) → ChainComplex (A i).carrier ℤ} (f : (i : ι) → C i ⟶ HSFormal.Compression.dualComplex (A i).inv N (D i)) (r : ℤ) (i : ι), (HSFormal.LTheory.InvCat.piToDual f).f r i = (f i).f r := by intros; rfl
private def piHomotopy {X Y : ChainComplex (LTheory.InvCat.pi A) ℤ} {f g : X ⟶ Y}
    (H : ∀ i, Homotopy ((InvCat.eval A i).mapH f) ((InvCat.eval A i).mapH g)) : Homotopy f g where
  hom r r' i := (H i).hom r r'
  zero r r' h := funext fun i ↦ (H i).zero r r' h
  comm r := funext fun i ↦ (H i).comm r

end InvCat

namespace SymPoincare

open InvCat

variable {ι : Type} {A : ι → LTheory.InvCat} {N : ℤ}

protected def pi (P : ∀ i, LTheory.SymPoincare (A i).inv N) : LTheory.SymPoincare (LTheory.InvCat.pi A).inv N where
  C := piComplex fun i ↦ (P i).C
  p := piHom fun i ↦ (P i).p
  p_idem := Hom.ext (funext fun r ↦ funext fun i ↦ congr_hom (P i).p_idem r)
  support r hr := funext fun i ↦ (P i).support r hr
  φ := piDualHom fun i ↦ (P i).φ
  φ_kar := Hom.ext (funext fun r ↦ funext fun i ↦ congr_hom (P i).φ_kar r)
  symm := Hom.ext (funext fun r ↦ funext fun i ↦ by
    have := congr_hom (P i).symm r
    rw [transposeHom_f] at this ⊢
    simp
    exact this)
  poincare := by
    choose ψ hψ H₁ H₂ using fun i ↦ (P i).poincare
    exact ⟨piToDual ψ, Hom.ext (funext fun r ↦ funext fun i ↦ congr_hom (hψ i) r),
      ⟨piHomotopy fun i ↦ (H₁ i).some⟩, ⟨piHomotopy fun i ↦ (H₂ i).some⟩⟩

@[simp] lemma pi_C : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} {N : ℤ} (P : (i : ι) → HSFormal.LTheory.SymPoincare (A i).inv N), (HSFormal.LTheory.SymPoincare.pi P).C = HSFormal.LTheory.InvCat.piComplex fun (i : ι) => (P i).C := by intros; rfl
@[simp] lemma pi_p : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} {N : ℤ} (P : (i : ι) → HSFormal.LTheory.SymPoincare (A i).inv N), (HSFormal.LTheory.SymPoincare.pi P).p = HSFormal.LTheory.InvCat.piHom fun (i : ι) => (P i).p := by intros; rfl
@[simp] lemma pi_φ : ∀ {ι : Type} {A : ι → HSFormal.LTheory.InvCat} {N : ℤ} (P : (i : ι) → HSFormal.LTheory.SymPoincare (A i).inv N), (HSFormal.LTheory.SymPoincare.pi P).φ = HSFormal.LTheory.InvCat.piDualHom fun (i : ι) => (P i).φ := by intros; rfl
lemma pi_map_eval (P : ∀ i, LTheory.SymPoincare (A i).inv N) (i : ι) :
    (LTheory.SymPoincare.pi P).map (InvCat.eval A i) = P i := rfl

end SymPoincare

namespace InvCat

variable {ι : Type} [DecidableEq ι] (A : ι → LTheory.InvCat)

open ZeroObject

private def singleObj (i : ι) (X : A i) : InvCat.pi A := Function.update (fun j ↦ (0 : A j)) i X

lemma singleObj_isZero {i j : ι} (h : j ≠ i) (X : A i) : IsZero (singleObj A i X j) := by
  rw [singleObj, Function.update_of_ne h]; exact isZero_zero _

lemma singleObj_self (i : ι) (X : A i) : singleObj A i X i = X := Function.update_self ..

private def singleMap (i : ι) {X Y : A i} (f : X ⟶ Y) : singleObj A i X ⟶ singleObj A i Y :=
  Function.update (β := fun j ↦ singleObj A i X j ⟶ singleObj A i Y j) (fun _ ↦ 0) i
    ((CategoryTheory.CategoryStruct.comp (eqToHom (singleObj_self A i X)) (CategoryTheory.CategoryStruct.comp f (eqToHom (singleObj_self A i Y).symm))))

lemma singleMap_self (i : ι) {X Y : A i} (f : X ⟶ Y) : singleMap A i f i =
    (CategoryTheory.CategoryStruct.comp (eqToHom (singleObj_self A i X)) (CategoryTheory.CategoryStruct.comp f (eqToHom (singleObj_self A i Y).symm))) :=
  Function.update_self ..

lemma singleMap_ne {i j : ι} (h : j ≠ i) {X Y : A i} (f : X ⟶ Y) : singleMap A i f j = 0 :=
  Function.update_of_ne h ..

protected def single (i : ι) : A i ⟶ InvCat.pi A where
  F :=
    { obj := singleObj A i
      map := singleMap A i
      map_id X := funext fun j ↦ by
        by_cases h : j = i
        · subst h; simp [singleMap_self]
        · exact (singleObj_isZero A h X).eq_of_src _ _
      map_comp f g := funext fun j ↦ by
        by_cases h : j = i
        · subst h; simp [singleMap_self]
        · simp [singleMap_ne A h] }
  additive := ⟨fun {X Y f g} ↦ funext fun j ↦ by
    by_cases h : j = i
    · subst h; simp [singleMap_self]
    · simp [singleMap_ne A h]⟩
  map_star f := funext fun j ↦ by
    by_cases h : j = i
    · subst h; simp [singleMap_self, (A j).inv.star_comp, star_eqToHom]
    · simp [singleMap_ne A h]

@[simp] lemma single_obj (i : ι) (X : A i) : (InvCat.single A i).F.obj X = singleObj A i X := rfl

@[simp] lemma single_map (i : ι) {X Y : A i} (f : X ⟶ Y) :
    (InvCat.single A i).F.map f = singleMap A i f := rfl

private def singleInc (i : ι) : ((CategoryTheory.CategoryStruct.comp (InvCat.eval A i) (InvCat.single A i))).F ⟶ (𝟙 (LTheory.InvCat.pi A) : InvCat.pi A ⟶ InvCat.pi A).F where
  app X := Function.update (β := fun j ↦ singleObj A i (X i) j ⟶ X j) (fun _ ↦ 0) i
    (eqToHom (singleObj_self A i (X i)))
  naturality X Y f := funext fun j ↦ by
    erw [pi_comp_apply, pi_comp_apply]
    by_cases h : j = i
    · subst h; simp [singleMap_self]
      erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      try rfl
    · simp [Function.update_of_ne h]
      erw [comp_zero, zero_comp]

lemma singleInc_self (i : ι) (X : InvCat.pi A) :
    (singleInc A i).app X i = eqToHom (singleObj_self A i (X i)) := by
  dsimp only [singleInc]
  exact Function.update_self ..

lemma singleInc_ne {i j : ι} (h : j ≠ i) (X : InvCat.pi A) : (singleInc A i).app X j = 0 := by
  dsimp only [singleInc]
  exact Function.update_of_ne h ..

lemma singleInc_star_self (i : ι) (X : InvCat.pi A) :
    (CategoryTheory.CategoryStruct.comp ((singleInc A i).app X) ((LTheory.InvCat.pi A).inv.star ((singleInc A i).app X))) = 𝟙 _ := funext fun j ↦ by
  erw [pi_comp_apply, pi_star_apply]
  by_cases h : j = i
  · subst h; simp [singleInc_self, star_eqToHom]
    erw [star_eqToHom, eqToHom_trans, eqToHom_refl]
  · exact (singleObj_isZero A h _).eq_of_src _ _

lemma singleInc_star_ne {i j : ι} (hij : i ≠ j) (X : InvCat.pi A) :
    (CategoryTheory.CategoryStruct.comp ((singleInc A i).app X) ((LTheory.InvCat.pi A).inv.star ((singleInc A j).app X))) = 0 := funext fun k ↦ by
  erw [pi_comp_apply, pi_star_apply]
  by_cases h : k = i
  · subst h; simp [singleInc_ne A hij]
    erw [Compression.StrictInvolution.star_zero, comp_zero]; rfl
  · simp [singleInc_ne A h]
    erw [zero_comp]; rfl

lemma sum_singleInc_apply (S : Finset ι) (X : InvCat.pi A) (k : ι) :
    (∑ i ∈ S, (CategoryTheory.CategoryStruct.comp ((LTheory.InvCat.pi A).inv.star ((singleInc A i).app X)) ((singleInc A i).app X))) k =
      if k ∈ S then 𝟙 _ else 0 := by
  rw [pi_sum_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun i _ hi ↦ by
      erw [pi_comp_apply, pi_star_apply]; simp [singleInc_ne A (Ne.symm hi)]
      erw [comp_zero]; rfl) (by simp [hk])]
    erw [pi_comp_apply, pi_star_apply]
    simp [singleInc_self, star_eqToHom]
    erw [star_eqToHom, eqToHom_trans, eqToHom_refl]
  · exact Finset.sum_eq_zero fun i hi ↦ by
      erw [pi_comp_apply, pi_star_apply]
      simp [singleInc_ne A (show k ≠ i by rintro rfl; exact hk hi)]
      erw [comp_zero]; rfl

private def isFinSum_single [Fintype ι] : InvCat.IsFinSum (fun i ↦ (CategoryTheory.CategoryStruct.comp (InvCat.eval A i) (InvCat.single A i))) (𝟙 (LTheory.InvCat.pi A)) where
  inc := singleInc A
  inc_star_self := singleInc_star_self A
  inc_star_ne _ _ := singleInc_star_ne A
  total X := funext fun j ↦ by rw [sum_singleInc_apply, if_pos (Finset.mem_univ j)]; rfl

end InvCat

namespace Lconc

open InvCat

variable {ι : Type} {A : ι → LTheory.InvCat} {N : ℤ}

private def piComparison : LTheory.Lconc (LTheory.InvCat.pi A) N →+ ∀ i, LTheory.Lconc (A i) N :=
  AddMonoidHom.pi fun i ↦ Lconc.map (InvCat.eval A i)

@[simp]
lemma piComparison_apply (x : LTheory.Lconc (LTheory.InvCat.pi A) N) (i : ι) : piComparison x i = Lconc.map (InvCat.eval A i) x := rfl

theorem piComparison_surjective : Function.Surjective (piComparison (A := A) (N := N)) := by
  intro x
  choose P hP using fun i ↦ cls_surjective (x i)
  exact ⟨Lconc.cls (LTheory.SymPoincare.pi P), funext fun i ↦ by
    rw [piComparison_apply, map_cls, LTheory.SymPoincare.pi_map_eval, hP]⟩

theorem piComparison_injective [Finite ι] :
    Function.Injective (piComparison (A := A) (N := N)) := by
  classical
  have := Fintype.ofFinite ι
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have h := congrArg (· x) (map_finSum (N := N) (isFinSum_single A))
  simp only [map_id, AddMonoidHom.id_apply, AddMonoidHom.finsetSum_apply, map_comp,
    AddMonoidHom.comp_apply] at h
  rw [h]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [← piComparison_apply, hx, Pi.zero_apply, AddMonoidHom.map_zero]

private def piComparisonEquiv [Finite ι] : LTheory.Lconc (LTheory.InvCat.pi A) N ≃+ ∀ i, LTheory.Lconc (A i) N :=
  AddEquiv.ofBijective piComparison ⟨piComparison_injective, piComparison_surjective⟩

end Lconc

namespace InvCat

variable {ι : Type} (A : ι → LTheory.InvCat)

open ZeroObject

private def finSuppProp : ObjectProperty (LTheory.InvCat.pi A) := fun X ↦ {i | ¬IsZero (X i)}.Finite

protected instance : LTheory.IsAdditiveSub (finSuppProp A) where
  of_iso e h := h.subset fun i hi hz ↦
    hi (hz.of_iso ⟨e.inv i, e.hom i, congrFun e.inv_hom_id i, congrFun e.hom_inv_id i⟩)
  exists_zero := ⟨fun _ ↦ 0, pi_isZero A fun _ ↦ isZero_zero _,
    Set.finite_empty.subset fun _ hi ↦ hi (isZero_zero _)⟩
  biprod_mem b hb hX hY := (hX.union hY).subset fun i hi ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    refine hi ((IsZero.iff_id_eq_zero _).mpr ?_)
    have := congrFun (IsBilimit.binary_total hb) i
    rw [← pi_id_apply, ← this, pi_add_apply, pi_comp_apply, pi_comp_apply,
      h.1.eq_of_src (b.inl i) 0, h.2.eq_of_src (b.inr i) 0, comp_zero, comp_zero, add_zero]

private abbrev finSupp : LTheory.InvCat := (LTheory.InvCat.pi A).sub (finSuppProp A)

private abbrev evalFS (i : ι) : finSupp A ⟶ A i := (CategoryTheory.CategoryStruct.comp ((LTheory.InvCat.pi A).subIncl _) (InvCat.eval A i))

variable [DecidableEq ι]

private def singleFS (i : ι) : A i ⟶ finSupp A where
  F := (finSuppProp A).lift (InvCat.single A i).F fun X ↦ (Set.finite_singleton i).subset
    fun _ hj ↦ by_contra fun h ↦ hj (singleObj_isZero A h X)
  additive := { map_add := ObjectProperty.hom_ext _ (InvCat.single A i).F.map_add }
  map_star f := ObjectProperty.hom_ext _ ((InvCat.single A i).map_star f)

private def singleIncFS (i : ι) :
    ((CategoryTheory.CategoryStruct.comp (evalFS A i) (singleFS A i))).F ⟶ (𝟙 (finSupp A) : finSupp A ⟶ _).F where
  app X := ObjectProperty.homMk ((singleInc A i).app X.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ ((singleInc A i).naturality f.hom)

end InvCat

namespace Lconc

open InvCat

variable {ι : Type} {A : ι → LTheory.InvCat} {N : ℤ}

private def finSuppComparison : LTheory.Lconc (finSupp A) N →+ ∀ i, LTheory.Lconc (A i) N :=
  AddMonoidHom.pi fun i ↦ Lconc.map (evalFS A i)

@[simp]
lemma finSuppComparison_apply (x : LTheory.Lconc (finSupp A) N) (i : ι) :
    finSuppComparison x i = Lconc.map (evalFS A i) x := rfl

lemma exists_support (P : LTheory.SymPoincare (finSupp A).inv N) :
    ∃ S : Finset ι, ∀ r j, j ∉ S → (P.p.f r).hom j = 0 := by
  classical
  refine ⟨(Finset.Icc 0 N).biUnion fun r ↦ (P.C.X r).property.toFinset, fun r j hj ↦ ?_⟩
  by_cases hr : r ∈ Finset.Icc 0 N
  · refine IsZero.eq_of_src (by_contra fun h ↦ hj (Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩)) _ _
    exact (Set.Finite.mem_toFinset _).mpr h
  · rw [P.support r (by simp at hr; omega)]; rfl

lemma finSuppComparison_cls_eq_zero (P : LTheory.SymPoincare (finSupp A).inv N) {S : Finset ι}
    (hS : ∀ r j, j ∉ S → (P.p.f r).hom j = 0) {j : ι} (hj : j ∉ S) :
    finSuppComparison (Lconc.cls P) j = 0 := by
  rw [finSuppComparison_apply, map_cls]
  exact cls_eq_zero_of_p_eq_zero (by ext r; exact hS r j hj)

theorem finite_support_finSuppComparison (x : LTheory.Lconc (finSupp A) N) :
    {i | finSuppComparison x i ≠ 0}.Finite := by
  obtain ⟨P, rfl⟩ := cls_surjective x
  obtain ⟨S, hS⟩ := exists_support P
  exact S.finite_toSet.subset fun j hj ↦
    by_contra fun h ↦ hj (finSuppComparison_cls_eq_zero P hS h)

lemma cls_eq_sum_single [DecidableEq ι] (P : LTheory.SymPoincare (finSupp A).inv N) {S : Finset ι}
    (hS : ∀ r j, j ∉ S → (P.p.f r).hom j = 0) :
    Lconc.cls P = ∑ i ∈ S, Lconc.map (singleFS A i) (finSuppComparison (Lconc.cls P) i) := by
  have hι i X :
      (CategoryTheory.CategoryStruct.comp ((singleIncFS A i).app X) ((finSupp A).inv.star ((singleIncFS A i).app X))) = 𝟙 _ :=
    ObjectProperty.hom_ext _ (singleInc_star_self A i X.obj)
  have hne i j (hij : i ≠ j) X :
      (CategoryTheory.CategoryStruct.comp ((singleIncFS A i).app X) ((finSupp A).inv.star ((singleIncFS A j).app X))) = 0 :=
    ObjectProperty.hom_ext _ (singleInc_star_ne A hij X.obj)
  have he i := isReducing_retractIdem P (hι i)
  have horth : ∀ i j, i ≠ j → (CategoryTheory.CategoryStruct.comp (LTheory.retractIdem (singleIncFS A i) P) (LTheory.retractIdem (singleIncFS A j) P)) = 0 :=
    fun i j hij ↦ by
      ext r : 1
      change (CategoryTheory.CategoryStruct.comp (((CategoryTheory.CategoryStruct.comp (adjNatTrans (singleIncFS A i)) (singleIncFS A i))).app (P.C.X r)) (((CategoryTheory.CategoryStruct.comp (adjNatTrans (singleIncFS A j)) (singleIncFS A j))).app (P.C.X r))) = 0
      erw [NatTrans.comp_app, NatTrans.comp_app]
      simp only [Category.assoc]
      erw [reassoc_of% (hne i j hij), zero_comp, comp_zero]
  have hsum : (CategoryTheory.CategoryStruct.comp ((P.map (𝟙 (finSupp A) : finSupp A ⟶ _)).p) (∑ i ∈ S, LTheory.retractIdem (singleIncFS A i) P ))= (P.map (𝟙 (finSupp A) : finSupp A ⟶ _)).p := by
    ext r : 1
    refine ObjectProperty.hom_ext _ (funext fun k ↦ ?_)
    have key : (∑ i ∈ S, (LTheory.retractIdem (singleIncFS A i) P).f r).hom =
        ∑ i ∈ S, (CategoryTheory.CategoryStruct.comp ((LTheory.InvCat.pi A).inv.star ((singleInc A i).app (P.C.X r).obj)) ((singleInc A i).app (P.C.X r).obj)) := by
      exact Functor.map_sum (ObjectProperty.ι _) _ S
    rw [comp_f, hom_sum_f]
    change ((CategoryTheory.CategoryStruct.comp ((P.p.f r).hom) ((∑ i ∈ S, (LTheory.retractIdem (singleIncFS A i) P).f r).hom))) k =
      (P.p.f r).hom k
    rw [key]
    erw [pi_comp_apply, sum_singleInc_apply]
    split_ifs with hk
    · exact comp_id _
    · erw [comp_zero, hS r k hk]
      rfl
  change Lconc.cls (P.map (𝟙 (finSupp A) : finSupp A ⟶ _)) = _
  rw [← cls_cut_of_eq _ (LTheory.SymPoincare.IsReducing.sum S he horth) hsum,
    cls_cut_sum _ _ _ he horth]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finSuppComparison_apply, map_cls, map_cls, ← map_retract _ (hι i) P]
  rfl

theorem finSuppComparison_injective :
    Function.Injective (finSuppComparison (A := A) (N := N)) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨P, rfl⟩ := cls_surjective x
  obtain ⟨S, hS⟩ := exists_support P
  rw [cls_eq_sum_single P hS, hx]
  simp

end Lconc

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.LTheory.Union
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

universe v v' u u'

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

section RelTopSymm

variable {B D : ChainComplex V ℤ} {j : B ⟶ D} {φ : Compression.dualComplex J N B ⟶ B}

lemma eqToHom_comp_star_homotopy_hom {X Y : ChainComplex V ℤ} {f g : X ⟶ Y} (H : Homotopy f g)
    (a b b' : ℤ) (h : b = b') :
    (CategoryTheory.CategoryStruct.comp (eqToHom (congrArg Y.X h)) (J.star (H.hom a b'))) = J.star (H.hom a b) := by
  subst h; simp

lemma eqToHom_comp_star_homotopy_hom_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} {f g : Quiver.Hom.{_lu0, max _lu1 _lu0} X Y} (H : Homotopy.{_lu0, _lu1, 0} f g) (a b b' : ℤ) (h : Eq.{1} b b') {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} X a) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.eqToHom.{_lu0, _lu1} (congrArg.{1, _lu1 + 1} (HomologicalComplex.X.{_lu0, _lu1, 0} Y) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (Homotopy.hom.{_lu0, _lu1, 0} H a b')) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (Homotopy.hom.{_lu0, _lu1, 0} H a b)) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.eqToHom_comp_star_homotopy_hom.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma relTop_transpose (H : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) (hH : LTheory.IsSymmHomotopy J N H)
    (r : ℤ) : (r * (N + 1 - r)).negOnePow •
      ((CategoryTheory.CategoryStruct.comp (J.star (LTheory.relTop H (N + 1 - r))) (eqToHom (congrArg D.X (sub_sub_cancel (N + 1) r))))) =
      LTheory.relTop H r := by
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at hH
  have h := congrFun (congrFun hH (r - 1)) r
  rw [relTop_eq H (N - r) (N + 1 - r) (by omega), LTheory.relTop, ← h]
  simp only [LTheory.transposeHomFamily, bidual_hom_f, J.star_comp, XIsoOfEq, eqToIso.hom, star_eqToHom,
    Linear.comp_units_smul, smul_smul, assoc, eqToHom_trans]
  rw [eqToHom_comp_star_homotopy_hom_assoc H _ _ _ (by omega : N + 1 - r = N - (r - 1)),
    ← Int.negOnePow_add]
  congr 1
  exact negOnePow_eq_of_eq 0 (by ring)

end RelTopSymm

namespace SymPair

open homotopyCofiber

variable [HasBinaryBiproducts V] (X : LTheory.SymPair J N)

section IsZero

variable (hZ : ∀ r, IsZero (X.bd.C.X r))
include hZ

lemma j_f_eq_zero (r : ℤ) : X.j.f r = 0 := (hZ r).eq_of_src _ _

protected def topHom : Compression.dualComplex J (N + 1) X.D ⟶ X.D where
  f r := X.top r
  comm' r r' h := by simp [X.top_comm r r' h, X.j_f_eq_zero hZ]

omit hZ in
@[simp] lemma topHom_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) r)) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPair.topHom.{_lu0, _lu1} X hZ) r) (HSFormal.LTheory.SymPair.top.{_lu0, _lu1} X r) := by intros; rfl
protected def coneSnd : LTheory.cone X.j ⟶ X.D where
  f i := sndX X.j i
  comm' i i' h := by simp [d_sndX X.j i i' h, X.j_f_eq_zero hZ]

omit hZ in
@[simp] lemma coneSnd_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) r)) (i : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPair.coneSnd.{_lu0, _lu1} X hZ) i) (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} X) i) := by intros; rfl
protected def coneIso : LTheory.cone X.j ≅ X.D where
  hom := X.coneSnd hZ
  inv := inr X.j
  hom_inv_id := by
    ext i
    have h : fstX X.j i (i - 1) (by simp) = 0 := (hZ _).eq_of_tgt _ _
    rw [comp_f, id_f, LTheory.cone.id_X X.j i (i - 1) (by simp), h]
    simp
  inv_hom_id := by ext; simp

omit hZ in
@[simp] lemma coneIso_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) r)), Eq.{_lu0 + 1} (CategoryTheory.Iso.hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPair.coneIso.{_lu0, _lu1} X hZ)) (HSFormal.LTheory.SymPair.coneSnd.{_lu0, _lu1} X hZ) := by intros; rfl
omit hZ in
@[simp] lemma coneIso_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) r)), Eq.{_lu0 + 1} (CategoryTheory.Iso.inv.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPair.coneIso.{_lu0, _lu1} X hZ)) (HomologicalComplex.homotopyCofiber.inr.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} X)) := by intros; rfl
lemma relDuality_eq_of_isZero : LTheory.relDuality X.δφ = (CategoryTheory.CategoryStruct.comp (Compression.dualHom J (N + 1) (inr X.j)) (X.topHom hZ)) := by
  ext r
  simp [X.j_f_eq_zero hZ]

lemma inr_comp_coneIdem_comp_coneSnd :
    (CategoryTheory.CategoryStruct.comp (inr X.j) (CategoryTheory.CategoryStruct.comp X.coneIdem (X.coneSnd hZ))) = X.pD := by
  ext; simp

protected def closedOfIsZero : LTheory.SymPoincare J (N + 1) where
  C := X.D
  p := X.pD
  p_idem := X.pD_idem
  support := X.support
  φ := X.topHom hZ
  φ_kar := by
    ext r
    simp only [comp_f, dualHom_f, topHom_f, SymPair.top]
    rw [← assoc, star_comp_relTop X.δφ X.dualHom_pD_comp_δφ_hom, LTheory.relTop, assoc,
      X.δφ_hom_comp_pD]
  symm := by
    ext r
    rw [transposeHom_f]
    exact relTop_transpose X.δφ X.symm r
  poincare := by
    have h := X.poincare.conjIso (LTheory.dualIso J (N + 1) (X.coneIso hZ)).symm
    simp only [Iso.symm_inv, Iso.symm_hom, dualIso_hom, dualIso_inv, coneIso_hom, coneIso_inv,
      ← dualHom_comp, assoc, X.inr_comp_coneIdem_comp_coneSnd hZ] at h
    rw [isPoincare_iff]
    convert h using 1
    rw [relDuality_eq_of_isZero X hZ, ← assoc, ← dualHom_comp, ← X.coneIso_inv hZ,
      ← X.coneIso_hom hZ, Iso.inv_hom_id, dualHom_id, id_comp]

omit hZ in
@[simp] lemma closedOfIsZero_C.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) r)), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.closedOfIsZero.{_lu0, _lu1} X hZ)) (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} X) := by intros; rfl
omit hZ in
@[simp] lemma closedOfIsZero_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) r)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPair.closedOfIsZero.{_lu0, _lu1} X hZ)) (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} X) := by intros; rfl
omit hZ in
@[simp] lemma closedOfIsZero_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) r)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.SymPair.closedOfIsZero.{_lu0, _lu1} X hZ)) (HSFormal.LTheory.SymPair.topHom.{_lu0, _lu1} X hZ) := by intros; rfl
end IsZero

end SymPair

lemma SymPoincare.ext_of_φ {P Q : LTheory.SymPoincare J N} (hC : P.C = Q.C) (hp : HEq P.p Q.p)
    (hφ : HEq P.φ Q.φ) : P = Q := by
  cases P; cases Q; cases hC; cases hp; cases hφ; rfl

lemma IsKarEquiv.of_isIso {X Y : ChainComplex V ℤ} (f : X ⟶ Y) [IsIso f] :
    LTheory.IsKarEquiv (𝟙 X) (𝟙 Y) f :=
  ⟨inv f, by simp, ⟨Homotopy.ofEq (by simp)⟩, ⟨Homotopy.ofEq (by simp)⟩⟩

section ToClosed

variable [HasBinaryBiproducts V] {W : Type u'} [Category.{v'} W] [Preadditive W]
  [HasBinaryBiproducts W] {J' : Compression.StrictInvolution W}

namespace SymPair

variable (X : LTheory.SymPair J N) (Φ : LTheory.InvFunctor J J') (hZ : ∀ r, IsZero (Φ.F.obj (X.bd.C.X r)))

protected abbrev toClosed : LTheory.SymPoincare J' (N + 1) := (X.map Φ).closedOfIsZero hZ

@[simp]
lemma map_top (r : ℤ) : (X.map Φ).top r = Φ.F.map (X.top r) :=
  LTheory.InvFunctor.relTop_mapRel Φ X.δφ r

include hZ in
lemma toClosed_φ_f (r : ℤ) : (X.toClosed Φ hZ).φ.f r = Φ.F.map (X.top r) :=
  X.map_top Φ r

theorem toClosed_map {W' : Type*} [Category W'] [Preadditive W'] [HasBinaryBiproducts W']
    {J'' : Compression.StrictInvolution W'} (Ψ : LTheory.InvFunctor J' J'')
    (hZ' : ∀ r, IsZero ((Φ.comp Ψ).F.obj (X.bd.C.X r))) :
    (X.toClosed Φ hZ).map Ψ = X.toClosed (Φ.comp Ψ) hZ' := by
  refine LTheory.SymPoincare.ext_of_φ rfl HEq.rfl (heq_of_eq ?_)
  ext r
  simp only [LTheory.SymPoincare.map_φ, LTheory.InvFunctor.mapDual_f, toClosed_φ_f]
  rfl

theorem toClosed_comp {W' : Type*} [Category W'] [Preadditive W'] [HasBinaryBiproducts W']
    {J'' : Compression.StrictInvolution W'} (Ψ : LTheory.InvFunctor J' J'')
    (hZ' : ∀ r, IsZero ((Φ.comp Ψ).F.obj (X.bd.C.X r))) :
    X.toClosed (Φ.comp Ψ) hZ' = (X.map Φ).toClosed Ψ hZ' := by
  refine LTheory.SymPoincare.ext_of_φ rfl HEq.rfl (heq_of_eq ?_)
  ext r
  erw [toClosed_φ_f, toClosed_φ_f, map_top]
  rfl

theorem isometric_toClosed (P : LTheory.SymPoincare J (N + 1)) (i : X.D ⟶ P.C)
    (hi : (CategoryTheory.CategoryStruct.comp X.pD (CategoryTheory.CategoryStruct.comp i P.p)) = i) (hiso : LTheory.IsKarEquiv (Φ.mapH X.pD) (Φ.mapH P.p) (Φ.mapH i))
    (hcap : ∀ r, Φ.F.map ((CategoryTheory.CategoryStruct.comp ((Compression.dualHom J (N + 1) i).f r) (CategoryTheory.CategoryStruct.comp (X.top r) (i.f r)))) = Φ.F.map (P.φ.f r)) :
    LTheory.SymPoincare.Isometric (X.toClosed Φ hZ) (P.map Φ) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := hiso
  refine ⟨⟨Φ.mapH i, g, ?_, hg, H₂, H₁, Homotopy.ofEq ?_⟩⟩
  · change (CategoryTheory.CategoryStruct.comp (Φ.mapH X.pD) (CategoryTheory.CategoryStruct.comp (Φ.mapH i) (Φ.mapH P.p))) = Φ.mapH i
    simp only [← Functor.map_comp, hi]
  · ext r
    simp [map_top, ← hcap, Φ.map_star]
    erw [HomologicalComplex.comp_f, toClosed_φ_f]
    rfl

end SymPair

end ToClosed

section Lift

variable (U : ObjectProperty V)

protected def liftComplex (C : ChainComplex V ℤ) (h : ∀ r, U (C.X r)) :
    ChainComplex U.FullSubcategory ℤ where
  X r := ⟨C.X r, h r⟩
  d r r' := ObjectProperty.homMk (C.d r r')
  shape r r' hr := ObjectProperty.hom_ext _ (C.shape r r' hr)
  d_comp_d' r r' r'' _ _ := ObjectProperty.hom_ext _ (C.d_comp_d r r' r'')

@[simp] lemma liftComplex_X_obj.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (U : CategoryTheory.ObjectProperty.{_lu0, _lu1} V) (C : ChainComplex.{_lu0, _lu1, 0} V ℤ) (h : ∀ (r : ℤ), U (HomologicalComplex.X.{_lu0, _lu1, 0} C r)) (r : ℤ), Eq.{_lu1 + 1} (CategoryTheory.ObjectProperty.FullSubcategory.obj.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.liftComplex.{_lu0, _lu1} U C h) r)) (HomologicalComplex.X.{_lu0, _lu1, 0} C r) := by intros; rfl
@[simp] lemma liftComplex_d.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (U : CategoryTheory.ObjectProperty.{_lu0, _lu1} V) (C : ChainComplex.{_lu0, _lu1, 0} V ℤ) (h : ∀ (r : ℤ), U (HomologicalComplex.X.{_lu0, _lu1, 0} C r)) (r r' : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.liftComplex.{_lu0, _lu1} U C h) r r') (CategoryTheory.ObjectProperty.homMk.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} C r r')) := by intros; rfl
variable {U}

@[simp]
lemma ObjectProperty.units_smul_hom {X Y : U.FullSubcategory} (u : ℤˣ) (f : X ⟶ Y) :
    (u • f).hom = u • f.hom := rfl

omit [Preadditive V] in
lemma ObjectProperty.eqToHom_hom {X Y : U.FullSubcategory} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
  subst h; rfl

protected def liftHom {K L : ChainComplex U.FullSubcategory ℤ}
    (f : (U.ι.mapHomologicalComplex _).obj K ⟶ (U.ι.mapHomologicalComplex _).obj L) : K ⟶ L where
  f r := ObjectProperty.homMk (f.f r)
  comm' r r' _ := ObjectProperty.hom_ext _ (f.comm r r')

@[simp] lemma liftHom_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {U : CategoryTheory.ObjectProperty.{_lu0, _lu1} V} {K L : ChainComplex.{_lu0, _lu1, 0} (CategoryTheory.ObjectProperty.FullSubcategory.{_lu0, _lu1} U) ℤ} (f : Quiver.Hom.{_lu0, max _lu1 _lu0} (CategoryTheory.Functor.obj.{_lu0, _lu0, max _lu1 _lu0, max _lu1 _lu0} (CategoryTheory.Functor.mapHomologicalComplex.{0, _lu0, _lu1, _lu0, _lu1} (CategoryTheory.ObjectProperty.ι.{_lu0, _lu1} U) (ComplexShape.down.{0} ℤ)) K) (CategoryTheory.Functor.obj.{_lu0, _lu0, max _lu1 _lu0, max _lu1 _lu0} (CategoryTheory.Functor.mapHomologicalComplex.{0, _lu0, _lu1, _lu0, _lu1} (CategoryTheory.ObjectProperty.ι.{_lu0, _lu1} U) (ComplexShape.down.{0} ℤ)) L)) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.liftHom.{_lu0, _lu1} f) r) (CategoryTheory.ObjectProperty.homMk.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f r)) := by intros; rfl
protected def liftHomotopy {K L : ChainComplex U.FullSubcategory ℤ} {f g : K ⟶ L}
    (H : Homotopy ((U.ι.mapHomologicalComplex _).map f) ((U.ι.mapHomologicalComplex _).map g)) :
    Homotopy f g where
  hom i j := ObjectProperty.homMk (H.hom i j)
  zero i j h := ObjectProperty.hom_ext _ (H.zero i j h)
  comm i := ObjectProperty.hom_ext _ (by
    have h := H.comm i
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)] at h ⊢
    exact h)

variable (J U) in

protected abbrev subInv : Compression.StrictInvolution U.FullSubcategory := subInvolution J U

protected def SymPoincare.lift (P : LTheory.SymPoincare J N) (h : ∀ r, U (P.C.X r)) : LTheory.SymPoincare (LTheory.subInv J U) N where
  C := LTheory.liftComplex U P.C h
  p := LTheory.liftHom P.p
  p_idem := by ext r; exact congrArg (fun f ↦ f.f r) P.p_idem
  support r hr := ObjectProperty.hom_ext _ (P.support r hr)
  φ := LTheory.liftHom (L := LTheory.liftComplex U P.C h) P.φ
  φ_kar := by ext r; exact congrArg (fun f ↦ f.f r) P.φ_kar
  symm := by
    ext r
    have h' := congrArg (fun f ↦ f.f r) P.symm
    simp only [transposeHom_f] at h' ⊢
    simp [ObjectProperty.eqToHom_hom]
    exact h'
  poincare := by
    obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := P.poincare
    exact ⟨LTheory.liftHom (K := LTheory.liftComplex U P.C h) ψ, by ext r; exact congrArg (fun f ↦ f.f r) hψ,
      ⟨LTheory.liftHomotopy H₁⟩, ⟨LTheory.liftHomotopy H₂⟩⟩

@[simp]
lemma SymPoincare.map_lift (P : LTheory.SymPoincare J N) (h : ∀ r, U (P.C.X r)) :
    (P.lift h).map ⟨U.ι, fun _ ↦ rfl⟩ = P := rfl

end Lift

section Quot

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

lemma KaroubiFiltration.isZero_proj_obj {Y : A} (hY : F.U Y) : IsZero (F.proj.F.obj Y) := by
  rw [IsZero.iff_id_eq_zero, ← F.proj.F.map_id, ← F.proj.F.map_zero]
  exact (F.proj_map_eq_iff _ _).mpr (by simpa using LTheory.FactorsThrough.of_mem hY (𝟙 Y) (𝟙 Y))

lemma KaroubiFiltration.isIso_proj_map {Y Z : A} (f : Y ⟶ Z) (t : Z ⟶ Y) (h₁ : (CategoryTheory.CategoryStruct.comp f t) = 𝟙 Y)
    (h₂ : LTheory.FactorsThrough F.U (𝟙 Z - (CategoryTheory.CategoryStruct.comp t f))) : IsIso (F.proj.F.map f) :=
  ⟨F.proj.F.map t, by rw [← F.proj.F.map_comp, h₁, F.proj.F.map_id],
    by rw [← F.proj.F.map_comp, ← F.proj.F.map_id]; exact ((F.proj_map_eq_iff _ _).mpr h₂).symm⟩

namespace SymPair

variable (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r))

protected abbrev toQuot : LTheory.SymPoincare F.quot.inv (N + 1) :=
  X.toClosed F.proj fun r ↦ F.isZero_proj_obj (hU r)

protected abbrev bdLift : LTheory.SymPoincare F.sub.inv N := X.bd.lift hU

@[simp]
lemma map_incl_bdLift : (X.bdLift F hU).map F.incl = X.bd := rfl

theorem isometric_toQuot (P : LTheory.SymPoincare A.inv (N + 1)) (i : X.D ⟶ P.C)
    (hi : (CategoryTheory.CategoryStruct.comp X.pD (CategoryTheory.CategoryStruct.comp i P.p)) = i)
    (hiso : LTheory.IsKarEquiv (F.proj.mapH X.pD) (F.proj.mapH P.p) (F.proj.mapH i))
    (hcap : ∀ r, LTheory.FactorsThrough F.U ((CategoryTheory.CategoryStruct.comp ((Compression.dualHom A.inv (N + 1) i).f r) (CategoryTheory.CategoryStruct.comp (X.top r) (i.f r))) - P.φ.f r)) :
    LTheory.SymPoincare.Isometric (X.toQuot F hU) (P.map F.proj) :=
  X.isometric_toClosed _ _ P i hi hiso fun r ↦ (F.proj_map_eq_iff _ _).mpr (hcap r)

theorem isometric_toQuot_of_split (P : LTheory.SymPoincare A.inv (N + 1)) (i : X.D ⟶ P.C)
    (hpD : X.pD = 𝟙 _) (hp : P.p = 𝟙 _) (t : ∀ r, P.C.X r ⟶ X.D.X r)
    (ht : ∀ r, (CategoryTheory.CategoryStruct.comp (i.f r) (t r)) = 𝟙 _) (hc : ∀ r, LTheory.FactorsThrough F.U (𝟙 _ - (CategoryTheory.CategoryStruct.comp (t r) (i.f r))))
    (hcap : ∀ r, LTheory.FactorsThrough F.U ((CategoryTheory.CategoryStruct.comp ((Compression.dualHom A.inv (N + 1) i).f r) (CategoryTheory.CategoryStruct.comp (X.top r) (i.f r))) - P.φ.f r)) :
    LTheory.SymPoincare.Isometric (X.toQuot F hU) (P.map F.proj) := by
  refine X.isometric_toQuot F hU P i (by simp [hpD, hp]) ?_ hcap
  haveI : ∀ r, IsIso ((F.proj.mapH i).f r) := fun r ↦ F.isIso_proj_map _ (t r) (ht r) (hc r)
  haveI := Hom.isIso_of_components (F.proj.mapH i)
  rw [hpD, hp, LTheory.InvFunctor.mapH, CategoryTheory.Functor.map_id, LTheory.InvFunctor.mapH,
    CategoryTheory.Functor.map_id]
  exact LTheory.IsKarEquiv.of_isIso _

variable {B : LTheory.InvCat} {F' : LTheory.KaroubiFiltration B} (Φ : LTheory.FiltrationHom F F')

theorem toQuot_map (hU' : ∀ r, F'.U ((X.map Φ.toHom).bd.C.X r)) :
    (X.toQuot F hU).map Φ.quot = (X.map Φ.toHom).toQuot F' hU' :=
  (toClosed_map X F.proj _ Φ.quot fun r ↦ F'.isZero_proj_obj (hU' r)).trans
    (toClosed_comp X Φ.toHom F'.proj fun r ↦ F'.isZero_proj_obj (hU' r))

theorem bdLift_map (hU' : ∀ r, F'.U ((X.map Φ.toHom).bd.C.X r)) :
    (X.bdLift F hU).map Φ.sub = (X.map Φ.toHom).bdLift F' hU' := rfl

end SymPair

end Quot

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.LTheory.BoundaryPoincare
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V]

section Desusp

variable {K L : ChainComplex V ℤ}

protected abbrev desusp (K : ChainComplex V ℤ) : ChainComplex V ℤ where
  X n := K.X (n + 1)
  d n n' := -K.d (n + 1) (n' + 1)
  shape n n' h := by
    rw [K.shape, neg_zero]
    simp only [ComplexShape.down_Rel] at h ⊢
    omega
  d_comp_d' n n' n'' _ _ := by simp

@[simp] lemma desusp_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (K : ChainComplex.{_lu0, _lu1, 0} V ℤ) (n : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.desusp.{_lu0, _lu1} K) n) (HomologicalComplex.X.{_lu0, _lu1, 0} K (HAdd.hAdd.{0, 0, 0} n 1)) := by intros; rfl
@[simp] lemma desusp_d.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (K : ChainComplex.{_lu0, _lu1, 0} V ℤ) (n n' : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.desusp.{_lu0, _lu1} K) n n') (Neg.neg.{_lu0} (HomologicalComplex.d.{_lu0, _lu1, 0} K (HAdd.hAdd.{0, 0, 0} n 1) (HAdd.hAdd.{0, 0, 0} n' 1))) := by intros; rfl
protected def desuspMap (f : K ⟶ L) : LTheory.desusp K ⟶ LTheory.desusp L where
  f n := f.f (n + 1)

@[simp] lemma desuspMap_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K L : ChainComplex.{_lu0, _lu1, 0} V ℤ} (f : Quiver.Hom.{_lu0, max _lu1 _lu0} K L) (n : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.desuspMap.{_lu0, _lu1} f) n) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f (HAdd.hAdd.{0, 0, 0} n 1)) := by intros; rfl
@[simp]
lemma desuspMap_comp {M : ChainComplex V ℤ} (f : K ⟶ L) (g : L ⟶ M) :
    LTheory.desuspMap ((CategoryTheory.CategoryStruct.comp f g)) = (CategoryTheory.CategoryStruct.comp (LTheory.desuspMap f) (LTheory.desuspMap g)) := rfl

@[simp]
lemma desuspMap_id (K : ChainComplex V ℤ) : LTheory.desuspMap (𝟙 K) = 𝟙 _ := rfl

protected def desuspHomotopy {f g : K ⟶ L} (H : Homotopy f g) : Homotopy (LTheory.desuspMap f) (LTheory.desuspMap g) where
  hom n m := -H.hom (n + 1) (m + 1)
  zero n m h := by
    rw [H.zero, neg_zero]
    simp only [ComplexShape.down_Rel] at h ⊢
    omega
  comm n := by
    rw [dNext_eq _ (down_rel_pred n), prevD_eq _ (down_rel_succ n)]
    have h := homotopy_comm H (n + 1) (n - 1 + 1) (n + 1 + 1) (by simp) (by simp)
    simp only [desusp_d, desuspMap_f, neg_comp, comp_neg, neg_neg, h]

private def desuspHomotopyEquiv (e : HomotopyEquiv K L) : HomotopyEquiv (LTheory.desusp K) (LTheory.desusp L) where
  hom := LTheory.desuspMap e.hom
  inv := LTheory.desuspMap e.inv
  homotopyHomInvId := LTheory.homotopyCongr (LTheory.desuspHomotopy e.homotopyHomInvId) rfl rfl
  homotopyInvHomId := LTheory.homotopyCongr (LTheory.desuspHomotopy e.homotopyInvHomId) rfl rfl

@[simp] lemma desuspHomotopyEquiv_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K L : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} K L), Eq.{_lu0 + 1} (HomotopyEquiv.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.desuspHomotopyEquiv.{_lu0, _lu1} e)) (HSFormal.LTheory.desuspMap.{_lu0, _lu1} (HomotopyEquiv.hom.{_lu0, _lu1, 0} e)) := by intros; rfl
@[simp] lemma desuspHomotopyEquiv_homotopyHomInvId.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K L : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} K L), Eq.{_lu0 + 1} (HomotopyEquiv.homotopyHomInvId.{_lu0, _lu1, 0} (HSFormal.LTheory.desuspHomotopyEquiv.{_lu0, _lu1} e)) (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (HSFormal.LTheory.desuspHomotopy.{_lu0, _lu1} (HomotopyEquiv.homotopyHomInvId.{_lu0, _lu1, 0} e)) (HSFormal.LTheory.desuspHomotopyEquiv._proof_1.{_lu0, _lu1} e) HSFormal.LTheory.desuspHomotopyEquiv._proof_2.{_lu0, _lu1}) := by intros; rfl
@[simp] lemma desuspHomotopyEquiv_homotopyInvHomId.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K L : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} K L), Eq.{_lu0 + 1} (HomotopyEquiv.homotopyInvHomId.{_lu0, _lu1, 0} (HSFormal.LTheory.desuspHomotopyEquiv.{_lu0, _lu1} e)) (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (HSFormal.LTheory.desuspHomotopy.{_lu0, _lu1} (HomotopyEquiv.homotopyInvHomId.{_lu0, _lu1, 0} e)) (HSFormal.LTheory.desuspHomotopyEquiv._proof_3.{_lu0, _lu1} e) HSFormal.LTheory.desuspHomotopyEquiv._proof_2.{_lu0, _lu1}) := by intros; rfl
@[simp] lemma desuspHomotopyEquiv_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K L : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} K L), Eq.{_lu0 + 1} (HomotopyEquiv.inv.{_lu0, _lu1, 0} (HSFormal.LTheory.desuspHomotopyEquiv.{_lu0, _lu1} e)) (HSFormal.LTheory.desuspMap.{_lu0, _lu1} (HomotopyEquiv.inv.{_lu0, _lu1, 0} e)) := by intros; rfl
protected def HomotopyEquiv.negHom {X Y : ChainComplex V ℤ} (e : HomotopyEquiv X Y) : HomotopyEquiv X Y where
  hom := -e.hom
  inv := -e.inv
  homotopyHomInvId := LTheory.homotopyCongr e.homotopyHomInvId (by simp) rfl
  homotopyInvHomId := LTheory.homotopyCongr e.homotopyInvHomId (by simp) rfl

@[simp] lemma HomotopyEquiv.negHom_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} X Y), Eq.{_lu0 + 1} (HomotopyEquiv.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.HomotopyEquiv.negHom.{_lu0, _lu1} e)) (Neg.neg.{_lu0} (HomotopyEquiv.hom.{_lu0, _lu1, 0} e)) := by intros; rfl
@[simp] lemma HomotopyEquiv.negHom_homotopyHomInvId.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} X Y), Eq.{_lu0 + 1} (HomotopyEquiv.homotopyHomInvId.{_lu0, _lu1, 0} (HSFormal.LTheory.HomotopyEquiv.negHom.{_lu0, _lu1} e)) (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (HomotopyEquiv.homotopyHomInvId.{_lu0, _lu1, 0} e) (HSFormal.LTheory.HomotopyEquiv.negHom._proof_1.{_lu0, _lu1} e) HSFormal.LTheory.HomotopyEquiv.negHom._proof_2.{_lu0, _lu1}) := by intros; rfl
@[simp] lemma HomotopyEquiv.negHom_homotopyInvHomId.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} X Y), Eq.{_lu0 + 1} (HomotopyEquiv.homotopyInvHomId.{_lu0, _lu1, 0} (HSFormal.LTheory.HomotopyEquiv.negHom.{_lu0, _lu1} e)) (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (HomotopyEquiv.homotopyInvHomId.{_lu0, _lu1, 0} e) (HSFormal.LTheory.HomotopyEquiv.negHom._proof_3.{_lu0, _lu1} e) HSFormal.LTheory.HomotopyEquiv.negHom._proof_2.{_lu0, _lu1}) := by intros; rfl
@[simp] lemma HomotopyEquiv.negHom_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} X Y), Eq.{_lu0 + 1} (HomotopyEquiv.inv.{_lu0, _lu1, 0} (HSFormal.LTheory.HomotopyEquiv.negHom.{_lu0, _lu1} e)) (Neg.neg.{_lu0} (HomotopyEquiv.inv.{_lu0, _lu1, 0} e)) := by intros; rfl
private def HomotopyEquiv.ofHomotopy {X Y : ChainComplex V ℤ} (e : HomotopyEquiv X Y) {f : X ⟶ Y}
    (H : Homotopy e.hom f) : HomotopyEquiv X Y where
  hom := f
  inv := e.inv
  homotopyHomInvId := (H.symm.compRight e.inv).trans e.homotopyHomInvId
  homotopyInvHomId := (H.symm.compLeft e.inv).trans e.homotopyInvHomId

@[simp] lemma HomotopyEquiv.ofHomotopy_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} X Y) {f : Quiver.Hom.{_lu0, max _lu1 _lu0} X Y} (H : Homotopy.{_lu0, _lu1, 0} (HomotopyEquiv.hom.{_lu0, _lu1, 0} e) f), Eq.{_lu0 + 1} (HomotopyEquiv.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.HomotopyEquiv.ofHomotopy.{_lu0, _lu1} e H)) f := by intros; rfl
@[simp] lemma HomotopyEquiv.ofHomotopy_homotopyHomInvId.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} X Y) {f : Quiver.Hom.{_lu0, max _lu1 _lu0} X Y} (H : Homotopy.{_lu0, _lu1, 0} (HomotopyEquiv.hom.{_lu0, _lu1, 0} e) f), Eq.{_lu0 + 1} (HomotopyEquiv.homotopyHomInvId.{_lu0, _lu1, 0} (HSFormal.LTheory.HomotopyEquiv.ofHomotopy.{_lu0, _lu1} e H)) (Homotopy.trans.{_lu0, _lu1, 0} (Homotopy.compRight.{_lu0, _lu1, 0} (Homotopy.symm.{_lu0, _lu1, 0} H) (HomotopyEquiv.inv.{_lu0, _lu1, 0} e)) (HomotopyEquiv.homotopyHomInvId.{_lu0, _lu1, 0} e)) := by intros; rfl
@[simp] lemma HomotopyEquiv.ofHomotopy_homotopyInvHomId.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} X Y) {f : Quiver.Hom.{_lu0, max _lu1 _lu0} X Y} (H : Homotopy.{_lu0, _lu1, 0} (HomotopyEquiv.hom.{_lu0, _lu1, 0} e) f), Eq.{_lu0 + 1} (HomotopyEquiv.homotopyInvHomId.{_lu0, _lu1, 0} (HSFormal.LTheory.HomotopyEquiv.ofHomotopy.{_lu0, _lu1} e H)) (Homotopy.trans.{_lu0, _lu1, 0} (Homotopy.compLeft.{_lu0, _lu1, 0} (Homotopy.symm.{_lu0, _lu1, 0} H) (HomotopyEquiv.inv.{_lu0, _lu1, 0} e)) (HomotopyEquiv.homotopyInvHomId.{_lu0, _lu1, 0} e)) := by intros; rfl
@[simp] lemma HomotopyEquiv.ofHomotopy_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} (e : HomotopyEquiv.{_lu0, _lu1, 0} X Y) {f : Quiver.Hom.{_lu0, max _lu1 _lu0} X Y} (H : Homotopy.{_lu0, _lu1, 0} (HomotopyEquiv.hom.{_lu0, _lu1, 0} e) f), Eq.{_lu0 + 1} (HomotopyEquiv.inv.{_lu0, _lu1, 0} (HSFormal.LTheory.HomotopyEquiv.ofHomotopy.{_lu0, _lu1} e H)) (HomotopyEquiv.inv.{_lu0, _lu1, 0} e) := by intros; rfl
variable (J : Compression.StrictInvolution V) (N : ℤ)

protected def dualDesuspIso (K : ChainComplex V ℤ) : Compression.dualComplex J N K ≅ LTheory.desusp (Compression.dualComplex J (N + 1) K) :=
  Hom.isoOfComponents (fun n ↦ K.XIsoOfEq (by omega : N - n = N + 1 - (n + 1))) (fun n n' h ↦ by
    simp only [ComplexShape.down_Rel] at h
    simp only [dualComplex_d, desusp_d, Linear.units_smul_comp, Linear.comp_units_smul,
      Int.negOnePow_succ, Units.neg_smul, neg_neg]
    congr 1
    exact XIsoOfEq_star_d K (by omega) (by omega))

@[simp]
lemma dualDesuspIso_hom_f (K : ChainComplex V ℤ) (n : ℤ) :
    (LTheory.dualDesuspIso J N K).hom.f n = (K.XIsoOfEq (by omega : N - n = N + 1 - (n + 1))).hom := rfl

lemma dualHom_comp_dualDesuspIso_hom (f : K ⟶ L) :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N f) ((LTheory.dualDesuspIso J N K).hom)) =
      (CategoryTheory.CategoryStruct.comp ((LTheory.dualDesuspIso J N L).hom) (LTheory.desuspMap (Compression.dualHom J (N + 1) f))) := by
  ext n
  simp only [comp_f, dualHom_f, dualDesuspIso_hom_f, desuspMap_f]
  exact star_f_XIsoOfEq f (by omega)

lemma dualHom_comp_dualDesuspIso_hom_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K L : ChainComplex.{_lu0, _lu1, 0} V ℤ} (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) (f : Quiver.Hom.{_lu0, max _lu1 _lu0} K L) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.desusp.{_lu0, _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) K)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N f) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (CategoryTheory.Iso.hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.dualDesuspIso.{_lu0, _lu1} J N K)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (CategoryTheory.Iso.hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.dualDesuspIso.{_lu0, _lu1} J N L)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.desuspMap.{_lu0, _lu1} (HSFormal.Compression.dualHom.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) f)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.dualHom_comp_dualDesuspIso_hom.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end Desusp

section BottomRow

variable [HasBinaryBiproducts V] {C D : ChainComplex V ℤ} (j : C ⟶ D)

protected def coneFst : LTheory.desusp (LTheory.cone j) ⟶ C where
  f n := fstX j (n + 1) n (down_rel_succ n)
  comm' n n' h := by
    obtain rfl : n = n' + 1 := by simp at h; omega
    simp [d_fstX j (n' + 1 + 1) (n' + 1) n' (down_rel_succ _) (down_rel_succ _)]

@[simp] lemma coneFst_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D) (n : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.coneFst.{_lu0, _lu1} j) n) (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j (HAdd.hAdd.{0, 0, 0} n 1) n (HSFormal.LTheory.down_rel_succ n)) := by intros; rfl
protected def coneSplit : LTheory.DegreewiseSplit (LTheory.desuspMap (inr j)) (LTheory.coneFst j) where
  t n := sndX j (n + 1)
  s n := inlX j n (n + 1) (down_rel_succ n)
  it n := by simp
  sq n := by simp
  total n := by
    dsimp
    exact (add_comm _ _).trans (LTheory.cone.id_X j (n + 1) n (down_rel_succ n)).symm

@[simp] lemma coneSplit_s.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D) (n : ℤ), Eq.{_lu0 + 1} (HSFormal.LTheory.DegreewiseSplit.s.{_lu0, _lu1} (HSFormal.LTheory.coneSplit.{_lu0, _lu1} j) n) (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} j n (HAdd.hAdd.{0, 0, 0} n 1) (HSFormal.LTheory.down_rel_succ n)) := by intros; rfl
@[simp] lemma coneSplit_t.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D) (n : ℤ), Eq.{_lu0 + 1} (HSFormal.LTheory.DegreewiseSplit.t.{_lu0, _lu1} (HSFormal.LTheory.coneSplit.{_lu0, _lu1} j) n) (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j (HAdd.hAdd.{0, 0, 0} n 1)) := by intros; rfl
variable {j}

lemma inrX_eqToHom_fstX {a b k : ℤ} (h : a = b) (h' : (LTheory.cone j).X a = (LTheory.cone j).X b)
    (hb : (ComplexShape.down ℤ).Rel b k) :
    (CategoryTheory.CategoryStruct.comp (inrX j a) (CategoryTheory.CategoryStruct.comp (eqToHom h') (fstX j b k hb))) = 0 := by
  subst h; simp

lemma inlX_eqToHom_fstX {c a b k : ℤ} (hc : (ComplexShape.down ℤ).Rel a c) (h : a = b)
    (h' : (LTheory.cone j).X a = (LTheory.cone j).X b) (hb : (ComplexShape.down ℤ).Rel b k) :
    (CategoryTheory.CategoryStruct.comp (inlX j c a hc) (CategoryTheory.CategoryStruct.comp (eqToHom h') (fstX j b k hb))) =
      eqToHom (congrArg C.X (by simp at hc hb; omega : c = k)) := by
  subst h
  obtain rfl : c = k := by simp at hc hb; omega
  simp

end BottomRow

section R1

variable [HasBinaryBiproducts V] {J : Compression.StrictInvolution V} {N : ℤ} {C D R : ChainComplex V ℤ}
  {j : C ⟶ D} {q : D ⟶ R} (S : LTheory.DegreewiseSplit j q) {φ : Compression.dualComplex J N C ⟶ C}
  (δφ : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0)

omit [HasBinaryBiproducts V] in
include S in
@[simp]
lemma star_q_star_j (n : ℤ) : (CategoryTheory.CategoryStruct.comp (J.star (q.f n)) (J.star (j.f n))) = 0 := by
  rw [← J.star_comp, S.i_q, J.star_zero]

@[simp] lemma star_q_star_j_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {C D R : ChainComplex.{_lu0, _lu1, 0} V ℤ} {j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} D R} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} j q) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} q n)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} j n)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_q_star_j.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualHom_comp_transposeHom_relDuality (hδφ : LTheory.IsSymmHomotopy J N δφ) :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J (N + 1) q) (LTheory.transposeHom J (N + 1) (LTheory.relDuality δφ))) =
      (CategoryTheory.CategoryStruct.comp (Compression.dualHom J (N + 1) (LTheory.coneToCoker S)) (CategoryTheory.CategoryStruct.comp (LTheory.relDuality δφ) (inr j))) := by
  ext n
  simp [transposeHom_f, J.star_comp, J.star_add, comp_add, add_comp, star_q_star_j_assoc S]
  rw [← relTop_transpose δφ hδφ n]
  simp

omit [HasBinaryBiproducts V] in
lemma XIsoOfEq_star_star_eqToHom {a b n : ℤ} (h : a = b) (h₁ : C.X (N - b) = C.X n)
    (h₂ : C.X (N - a) = C.X n) :
    (CategoryTheory.CategoryStruct.comp ((D.XIsoOfEq h).hom) (CategoryTheory.CategoryStruct.comp (J.star (j.f b)) (CategoryTheory.CategoryStruct.comp (J.star (φ.f b)) (eqToHom h₁)))) =
      (CategoryTheory.CategoryStruct.comp (J.star (j.f a)) (CategoryTheory.CategoryStruct.comp (J.star (φ.f a)) (eqToHom h₂))) := by
  subst h; simp

lemma dualDesuspIso_comp_transposeHom_relDuality (hφ : LTheory.IsStrictSymm J N φ) :
    (CategoryTheory.CategoryStruct.comp ((LTheory.dualDesuspIso J N D).hom) (CategoryTheory.CategoryStruct.comp (LTheory.desuspMap (LTheory.transposeHom J (N + 1) (LTheory.relDuality δφ))) (LTheory.coneFst j))) =
      (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (-φ)) := by
  ext n
  have hφn := congrArg (fun f ↦ f.f n) hφ
  simp only [transposeHom_f] at hφn
  simp [transposeHom_f, J.star_comp, J.star_add, comp_add, add_comp]
  rw [inrX_eqToHom_fstX (by omega), inlX_eqToHom_fstX _ (by omega), ← hφn, comp_zero, comp_zero,
    smul_zero, zero_add, XIsoOfEq_star_star_eqToHom (h₂ := congrArg C.X (by omega)), smul_smul,
    ← Int.negOnePow_add,
    negOnePow_eq_of_eq (N - n)
      (show (n + 1) * (N - n) + (N - n + 1) = n * (N - n) + 1 + 2 * (N - n) by ring),
    Int.negOnePow_succ]
  simp

private def boundaryHomotopyEquiv (hφ : LTheory.IsStrictSymm J N φ) (hδφ : LTheory.IsSymmHomotopy J N δφ)
    (eΨ : HomotopyEquiv (Compression.dualComplex J (N + 1) (LTheory.cone j)) D) (heΨ : eΨ.hom = LTheory.relDuality δφ) :
    HomotopyEquiv (Compression.dualComplex J N C) C :=
  HomotopyEquiv.negHom <| homotopyEquivRight (S.dual J N) (LTheory.coneSplit j)
    ((HomotopyEquiv.ofIso (LTheory.dualDesuspIso J N R)).trans (desuspHomotopyEquiv
      ((dualHomotopyEquiv J (N + 1) (LTheory.coneToCokerEquiv S)).trans eΨ)))
    ((HomotopyEquiv.ofIso (LTheory.dualDesuspIso J N D)).trans (desuspHomotopyEquiv
      ((dualHomotopyEquiv J (N + 1) eΨ).trans (HomotopyEquiv.ofIso (LTheory.bidual J (N + 1) (LTheory.cone j))))))
    (-φ) (by
      dsimp only [HomotopyEquiv.trans, HomotopyEquiv.ofIso]
      simp only [desuspHomotopyEquiv_hom, dualHomotopyEquiv_hom]
      simp only [heΨ, dualHom_comp_dualDesuspIso_hom_assoc, assoc, ← desuspMap_comp]
      congr 2
      exact dualHom_comp_transposeHom_relDuality S δφ hδφ) (by
      dsimp only [HomotopyEquiv.trans, HomotopyEquiv.ofIso]
      simp only [desuspHomotopyEquiv_hom, dualHomotopyEquiv_hom]
      simp only [heΨ, assoc]
      exact (dualDesuspIso_comp_transposeHom_relDuality δφ hφ).symm)

@[simp]
lemma boundaryHomotopyEquiv_hom (hφ : LTheory.IsStrictSymm J N φ) (hδφ : LTheory.IsSymmHomotopy J N δφ)
    (eΨ : HomotopyEquiv (Compression.dualComplex J (N + 1) (LTheory.cone j)) D) (heΨ : eΨ.hom = LTheory.relDuality δφ) :
    (boundaryHomotopyEquiv S δφ hφ hδφ eΨ heΨ).hom = φ := by
  simp [boundaryHomotopyEquiv]

omit [HasBinaryBiproducts V] in

lemma isKarEquiv_id_iff {X Y : ChainComplex V ℤ} (f : X ⟶ Y) :
    LTheory.IsKarEquiv (𝟙 X) (𝟙 Y) f ↔ ∃ e : HomotopyEquiv X Y, e.hom = f :=
  ⟨fun ⟨g, _, ⟨H₁⟩, ⟨H₂⟩⟩ ↦ ⟨⟨f, g, H₂, H₁⟩, rfl⟩,
    fun ⟨e, he⟩ ↦ he ▸ ⟨e.inv, by simp, ⟨e.homotopyInvHomId⟩, ⟨e.homotopyHomInvId⟩⟩⟩

include S in

theorem isPoincare_of_degreewiseSplit (hφ : LTheory.IsStrictSymm J N φ) (hδφ : LTheory.IsSymmHomotopy J N δφ)
    (hΨ : LTheory.IsKarEquiv (𝟙 _) (𝟙 D) (LTheory.relDuality δφ)) : LTheory.IsPoincare J N (𝟙 C) φ := by
  obtain ⟨eΨ, he⟩ := (isKarEquiv_id_iff _).mp hΨ
  rw [isPoincare_iff, dualHom_id]
  exact (isKarEquiv_id_iff _).mpr ⟨_, boundaryHomotopyEquiv_hom S δφ hφ hδφ eΨ he⟩

include S in

theorem isKarEquiv_relDuality_of_split
    (h : LTheory.IsKarEquiv (𝟙 _) (𝟙 D) ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J (N + 1) (LTheory.coneToCoker S)) (LTheory.relDuality δφ)))) :
    LTheory.IsKarEquiv (𝟙 _) (𝟙 D) (LTheory.relDuality δφ) := by
  obtain ⟨e, he⟩ := (isKarEquiv_id_iff _).mp h
  let e' := (dualHomotopyEquiv J (N + 1) (LTheory.coneToCokerEquiv S)).symm.trans e
  have H : Homotopy e'.hom (LTheory.relDuality δφ) := by
    refine LTheory.homotopyCongr (((Compression.dualHomotopy J (N + 1)
      (LTheory.coneToCokerEquiv S).homotopyHomInvId).compRight (LTheory.relDuality δφ))) ?_ (by simp)
    simp [e', HomotopyEquiv.trans, HomotopyEquiv.symm, he, LTheory.coneToCokerEquiv]
  exact (isKarEquiv_id_iff _).mpr ⟨HomotopyEquiv.ofHomotopy e' H, rfl⟩

end R1

section TwoOutOfThree

variable [HasBinaryBiproducts V] {K M Q K' M' Q' : ChainComplex V ℤ} {i : K ⟶ M} {q : M ⟶ Q}
  {i' : K' ⟶ M'} {q' : M' ⟶ Q'} (S : LTheory.DegreewiseSplit i q) (S' : LTheory.DegreewiseSplit i' q')
  {l : K ⟶ K'} {m : M ⟶ M'} {r : Q ⟶ Q'}

include S S' in

theorem isKarEquiv_left (h₁ : (CategoryTheory.CategoryStruct.comp i m) = (CategoryTheory.CategoryStruct.comp l i')) (h₂ : (CategoryTheory.CategoryStruct.comp q r) = (CategoryTheory.CategoryStruct.comp m q'))
    (hm : LTheory.IsKarEquiv (𝟙 M) (𝟙 M') m) (hr : LTheory.IsKarEquiv (𝟙 Q) (𝟙 Q') r) :
    LTheory.IsKarEquiv (𝟙 K) (𝟙 K') l := by
  obtain ⟨em, rfl⟩ := (isKarEquiv_id_iff _).mp hm
  obtain ⟨er, rfl⟩ := (isKarEquiv_id_iff _).mp hr
  exact (isKarEquiv_id_iff _).mpr ⟨homotopyEquivLeft S S' em er l h₁ h₂, rfl⟩

include S S' in

theorem isKarEquiv_right (h₁ : (CategoryTheory.CategoryStruct.comp i m) = (CategoryTheory.CategoryStruct.comp l i')) (h₂ : (CategoryTheory.CategoryStruct.comp q r) = (CategoryTheory.CategoryStruct.comp m q'))
    (hl : LTheory.IsKarEquiv (𝟙 K) (𝟙 K') l) (hm : LTheory.IsKarEquiv (𝟙 M) (𝟙 M') m) :
    LTheory.IsKarEquiv (𝟙 Q) (𝟙 Q') r := by
  obtain ⟨el, rfl⟩ := (isKarEquiv_id_iff _).mp hl
  obtain ⟨em, rfl⟩ := (isKarEquiv_id_iff _).mp hm
  exact (isKarEquiv_id_iff _).mpr ⟨homotopyEquivRight S S' el em r h₁ h₂, rfl⟩

end TwoOutOfThree

section OfSplit

variable [HasBinaryBiproducts V] {J : Compression.StrictInvolution V} {N : ℤ}

lemma coneMap_id {B D : ChainComplex V ℤ} (j : B ⟶ D) :
    LTheory.coneMap (j := j) (j' := j) (𝟙 B) (𝟙 D) (by simp) = 𝟙 _ := by
  ext i
  apply ext_from_X j (i - 1) i (down_rel_pred i) <;> simp

protected def SymPair.ofSplit {C D R : ChainComplex V ℤ} (hC : LTheory.SupportedIn (𝟙 C) 0 N)
    (hD : LTheory.SupportedIn (𝟙 D) 0 (N + 1)) (φ : Compression.dualComplex J N C ⟶ C) (hφ : LTheory.IsStrictSymm J N φ)
    {j : C ⟶ D} {q : D ⟶ R} (S : LTheory.DegreewiseSplit j q)
    (δφ : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N j) (CategoryTheory.CategoryStruct.comp φ j))) 0) (hδφ : LTheory.IsSymmHomotopy J N δφ)
    (hΨ : LTheory.IsKarEquiv (𝟙 _) (𝟙 D) (LTheory.relDuality δφ)) : LTheory.SymPair J N where
  bd :=
    { C := C
      p := 𝟙 C
      p_idem := by simp
      support := hC
      φ := φ
      φ_kar := by simp
      symm := hφ
      poincare := isPoincare_of_degreewiseSplit S δφ hφ hδφ hΨ }
  D := D
  pD := 𝟙 D
  pD_idem := by simp
  support := hD
  j := j
  j_kar := by simp
  δφ := δφ
  δφ_kar r r' := by simp
  symm := hδφ
  poincare := by
    rw [coneMap_id, dualHom_id J (N + 1) (LTheory.cone j)]
    exact hΨ

@[simp] lemma SymPair.ofSplit_D.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {C D R : ChainComplex.{_lu0, _lu1, 0} V ℤ} (hC : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} C) 0 N) (hD : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (φ : Quiver.Hom.{_lu0, max _lu0 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) C) (hφ : HSFormal.LTheory.IsStrictSymm.{_lu0, _lu1} J N φ) {j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} D R} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} j q) (δφ : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N j) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy.{_lu0, _lu1} J N δφ) (hΨ : HSFormal.LTheory.IsKarEquiv.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.cone.{_lu0, _lu1} j))) (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) (HSFormal.LTheory.relDuality.{_lu0, _lu1} δφ)), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} (HSFormal.LTheory.SymPair.ofSplit.{_lu0, _lu1} hC hD φ hφ S δφ hδφ hΨ)) D := by intros; rfl
@[simp] lemma SymPair.ofSplit_bd_C.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {C D R : ChainComplex.{_lu0, _lu1, 0} V ℤ} (hC : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} C) 0 N) (hD : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (φ : Quiver.Hom.{_lu0, max _lu0 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) C) (hφ : HSFormal.LTheory.IsStrictSymm.{_lu0, _lu1} J N φ) {j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} D R} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} j q) (δφ : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N j) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy.{_lu0, _lu1} J N δφ) (hΨ : HSFormal.LTheory.IsKarEquiv.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.cone.{_lu0, _lu1} j))) (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) (HSFormal.LTheory.relDuality.{_lu0, _lu1} δφ)), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymPair.ofSplit.{_lu0, _lu1} hC hD φ hφ S δφ hδφ hΨ))) C := by intros; rfl
@[simp] lemma SymPair.ofSplit_bd_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {C D R : ChainComplex.{_lu0, _lu1, 0} V ℤ} (hC : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} C) 0 N) (hD : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (φ : Quiver.Hom.{_lu0, max _lu0 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) C) (hφ : HSFormal.LTheory.IsStrictSymm.{_lu0, _lu1} J N φ) {j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} D R} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} j q) (δφ : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N j) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy.{_lu0, _lu1} J N δφ) (hΨ : HSFormal.LTheory.IsKarEquiv.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.cone.{_lu0, _lu1} j))) (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) (HSFormal.LTheory.relDuality.{_lu0, _lu1} δφ)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymPair.ofSplit.{_lu0, _lu1} hC hD φ hφ S δφ hδφ hΨ))) (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} C) := by intros; rfl
@[simp] lemma SymPair.ofSplit_bd_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {C D R : ChainComplex.{_lu0, _lu1, 0} V ℤ} (hC : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} C) 0 N) (hD : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (φ : Quiver.Hom.{_lu0, max _lu0 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) C) (hφ : HSFormal.LTheory.IsStrictSymm.{_lu0, _lu1} J N φ) {j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} D R} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} j q) (δφ : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N j) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy.{_lu0, _lu1} J N δφ) (hΨ : HSFormal.LTheory.IsKarEquiv.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.cone.{_lu0, _lu1} j))) (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) (HSFormal.LTheory.relDuality.{_lu0, _lu1} δφ)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymPair.ofSplit.{_lu0, _lu1} hC hD φ hφ S δφ hδφ hΨ))) φ := by intros; rfl
@[simp] lemma SymPair.ofSplit_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {C D R : ChainComplex.{_lu0, _lu1, 0} V ℤ} (hC : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} C) 0 N) (hD : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (φ : Quiver.Hom.{_lu0, max _lu0 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) C) (hφ : HSFormal.LTheory.IsStrictSymm.{_lu0, _lu1} J N φ) {j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} D R} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} j q) (δφ : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N j) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy.{_lu0, _lu1} J N δφ) (hΨ : HSFormal.LTheory.IsKarEquiv.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.cone.{_lu0, _lu1} j))) (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) (HSFormal.LTheory.relDuality.{_lu0, _lu1} δφ)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} (HSFormal.LTheory.SymPair.ofSplit.{_lu0, _lu1} hC hD φ hφ S δφ hδφ hΨ)) j := by intros; rfl
@[simp] lemma SymPair.ofSplit_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {C D R : ChainComplex.{_lu0, _lu1, 0} V ℤ} (hC : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} C) 0 N) (hD : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (φ : Quiver.Hom.{_lu0, max _lu0 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) C) (hφ : HSFormal.LTheory.IsStrictSymm.{_lu0, _lu1} J N φ) {j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} D R} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} j q) (δφ : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N j) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy.{_lu0, _lu1} J N δφ) (hΨ : HSFormal.LTheory.IsKarEquiv.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.cone.{_lu0, _lu1} j))) (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) (HSFormal.LTheory.relDuality.{_lu0, _lu1} δφ)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} (HSFormal.LTheory.SymPair.ofSplit.{_lu0, _lu1} hC hD φ hφ S δφ hδφ hΨ)) (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) := by intros; rfl
@[simp] lemma SymPair.ofSplit_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {C D R : ChainComplex.{_lu0, _lu1, 0} V ℤ} (hC : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} C) 0 N) (hD : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (φ : Quiver.Hom.{_lu0, max _lu0 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) C) (hφ : HSFormal.LTheory.IsStrictSymm.{_lu0, _lu1} J N φ) {j : Quiver.Hom.{_lu0, max _lu1 _lu0} C D} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} D R} (S : HSFormal.LTheory.DegreewiseSplit.{_lu0, _lu1} j q) (δφ : Homotopy.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N j) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy.{_lu0, _lu1} J N δφ) (hΨ : HSFormal.LTheory.IsKarEquiv.{_lu0, _lu1} (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.cone.{_lu0, _lu1} j))) (CategoryTheory.CategoryStruct.id.{_lu0, max _lu1 _lu0} D) (HSFormal.LTheory.relDuality.{_lu0, _lu1} δφ)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.δφ.{_lu0, _lu1} (HSFormal.LTheory.SymPair.ofSplit.{_lu0, _lu1} hC hD φ hφ S δφ hδφ hΨ)) δφ := by intros; rfl
end OfSplit

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.LTheory.Interface
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.LTheory

open CategoryTheory Category Limits HSFormal.Compression

noncomputable section

section FreeQG

open AsymptoticObject

variable {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]

variable (π : ∀ i, G i →* H) (X : Type) [MulAction H X] [PseudoEMetricSpace X] in

private def preAsymptoticInvCat : LTheory.InvCat where
  carrier := HSFormal.AsymptoticObject π X
  inv :=
    { star := AsymptoticObject.transpose
      star_comp := transpose_comp
      star_id _ := transpose_id
      star_add := transpose_add
      star_star := transpose_transpose }
  unitary M N := ⟨{ toBinaryBicone := AsymptoticObject.biprodBicone M N
                    isBilimit := isBinaryBilimitOfTotal _ (biprodBicone_total M N)
                    star_inl := AsymptoticObject.OrbitEmbedding.transpose_incl _
                    star_inr := AsymptoticObject.OrbitEmbedding.transpose_incl _ }⟩

variable (G) in

protected abbrev prodFreeQG : LTheory.InvCat := preAsymptoticInvCat (fun i ↦ (1 : G i →* Unit)) PUnit

open scoped Classical in
lemma rank_eq_zero_of_id {M : LTheory.prodFreeQG G} {i : ℕ} (h : (𝟙 M : M ⟶ M).1 i = 0) :
    M.rank i = 0 := by
  by_contra hM
  have : Nonempty (Fin (M.rank i)) := ⟨⟨0, by omega⟩⟩
  exact one_ne_zero (show (1 : Matrix (Fin (M.rank i) × G i) _ ℚ) = 0 from h)

lemma mul_eq_zero_of_rank {α β : Type*} {M : LTheory.prodFreeQG G} {i : ℕ} (hM : M.rank i = 0)
    (a : Matrix α (Fin (M.rank i) × G i) ℚ) (b : Matrix (Fin (M.rank i) × G i) β ℚ) :
    a * b = 0 := by
  have : IsEmpty (Fin (M.rank i) × G i) := ⟨fun x ↦ by have := x.1.2; omega⟩
  ext; simp [Matrix.mul_apply]

variable (G) in

protected def finSuppIn (T : Set ℕ) : ObjectProperty (LTheory.prodFreeQG G) :=
  fun M ↦ {i | M.rank i ≠ 0}.Finite ∧ ∀ i ∉ T, M.rank i = 0

lemma rank_eq_zero_of_iso {M N : LTheory.prodFreeQG G} (e : M ≅ N) {i : ℕ} (h : M.rank i = 0) :
    N.rank i = 0 :=
  rank_eq_zero_of_id <| by
    rw [← e.inv_hom_id]
    erw [HSFormal.AsymptoticObject.comp_val]
    rw [mul_eq_zero_of_rank h]

protected instance (T : Set ℕ) : LTheory.IsAdditiveSub (LTheory.finSuppIn G T) where
  of_iso e h := ⟨h.1.subset fun i hi h' ↦ hi (rank_eq_zero_of_iso e h'),
    fun i hi ↦ rank_eq_zero_of_iso e (h.2 i hi)⟩
  exists_zero := ⟨AsymptoticObject.zeroObj, isZero_zeroObj, by simp [LTheory.finSuppIn, AsymptoticObject.zeroObj]⟩
  biprod_mem {M N} b hb hM hN := by
    have key (i : ℕ) (h₁ : M.rank i = 0) (h₂ : N.rank i = 0) : b.pt.rank i = 0 :=
      rank_eq_zero_of_id <| by
        rw [← IsBilimit.binary_total hb]
        erw [HSFormal.AsymptoticObject.add_val, HSFormal.AsymptoticObject.comp_val, HSFormal.AsymptoticObject.comp_val]
        rw [mul_eq_zero_of_rank h₁, mul_eq_zero_of_rank h₂, add_zero]
    refine ⟨(hM.1.union hN.1).subset fun i hi ↦ ?_, fun i hi ↦ key i (hM.2 i hi) (hN.2 i hi)⟩
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (key i h.1 h.2)

variable (G) in

protected abbrev finSuppFreeQG (T : Set ℕ) : LTheory.InvCat := (LTheory.prodFreeQG G).sub (LTheory.finSuppIn G T)

end FreeQG

private def BoundedIn {V : Type*} [Category V] [Preadditive V] (C : ChainComplex V ℤ) (lo hi : ℤ) :
    Prop :=
  ∀ r, r < lo ∨ hi < r → IsZero (C.X r)

private def BS01 : Prop :=
  ∀ (A : LTheory.InvCat) (C : ChainComplex A ℤ) (lo hi : ℤ), BoundedIn C lo hi →
    ∀ e : C ⟶ C, Homotopy ((CategoryTheory.CategoryStruct.comp e e)) e →
      ∃ (D : ChainComplex A ℤ) (q : D ⟶ D) (lo' hi' : ℤ) (ι : D ⟶ C) (r : C ⟶ D),
        (CategoryTheory.CategoryStruct.comp q q) = q ∧ LTheory.SupportedIn q lo' hi' ∧ (CategoryTheory.CategoryStruct.comp q ι) = ι ∧ (CategoryTheory.CategoryStruct.comp r q) = r ∧
          Nonempty (Homotopy ((CategoryTheory.CategoryStruct.comp r ι)) e) ∧ Nonempty (Homotopy ((CategoryTheory.CategoryStruct.comp ι r)) q)

protected structure LowerLTheory where
  

  L : LTheory.InvCat → ℤ → Type
  [grp : ∀ A n, AddCommGroup (L A n)]
  

  map : ∀ {A B : LTheory.InvCat}, (A ⟶ B) → ∀ n, L A n →+ L B n
  map_id : ∀ (A : LTheory.InvCat) n, map (𝟙 A) n = AddMonoidHom.id _
  map_comp : ∀ {A B C : LTheory.InvCat} (Φ : A ⟶ B) (Ψ : B ⟶ C) n,
    map ((CategoryTheory.CategoryStruct.comp Φ Ψ)) n = (map Ψ n).comp (map Φ n)
  

  map_unitaryIso : ∀ {A B : LTheory.InvCat} {Φ Ψ : A ⟶ B}, LTheory.InvCat.UnitaryIso Φ Ψ → ∀ n, map Φ n = map Ψ n
  

  map_finSum : ∀ {A B : LTheory.InvCat} {ι : Type} [Fintype ι] {Φ : ι → (A ⟶ B)} {S : A ⟶ B},
    LTheory.InvCat.IsFinSum Φ S → ∀ n, map S n = ∑ i, map (Φ i) n
  

  cls : ∀ (A : LTheory.InvCat) N, LTheory.Lconc A N →+ L A N
  
  cls_map : ∀ {A B : LTheory.InvCat} (Φ : A ⟶ B) N x, cls B N (LTheory.Lconc.map Φ x) = map Φ N (cls A N x)
  

  bdry : ∀ {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) n, L F.quot (n + 1) →+ L F.sub n
  

  exact_A : ∀ {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) n,
    Function.Exact (map F.incl n) (map F.proj n)
  
  exact_Q : ∀ {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) n,
    Function.Exact (map F.proj (n + 1)) (bdry F n)
  
  exact_U : ∀ {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) n,
    Function.Exact (bdry F n) (map F.incl n)
  

  bdry_natural : ∀ {A B : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B}
    (Φ : LTheory.FiltrationHom F F') n,
    (bdry F' n).comp (map Φ.quot (n + 1)) = (map Φ.sub n).comp (bdry F n)
  

  bsign : ℤ → ℤˣ
  

  bdry_pair : ∀ {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ} (X : LTheory.SymPair A.inv N)
    (hU : ∀ r, F.U (X.bd.C.X r)),
    bdry F N (cls F.quot (N + 1) (LTheory.Lconc.cls (X.toQuot F hU))) =
      bsign N • cls F.sub N (LTheory.Lconc.cls (X.bdLift F hU))
  

  dec_bij : ∀ (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] (T : Set ℕ) (n : ℤ),
    0 ≤ n → Function.Bijective (cls (LTheory.finSuppFreeQG G T) n)

protected instance inst_LowerLTheory_grp : (self : HSFormal.LTheory.LowerLTheory) → (A : HSFormal.LTheory.InvCat) → (n : ℤ) → AddCommGroup (self.L A n) := @HSFormal.LTheory.LowerLTheory.grp

namespace LowerLTheory

variable (𝕃 : LTheory.LowerLTheory) {A B : LTheory.InvCat}

protected def mapAddEquiv (Φ : A ⟶ B) (Ψ : B ⟶ A) (h₁ : LTheory.InvCat.UnitaryIso ((CategoryTheory.CategoryStruct.comp Φ Ψ)) (𝟙 A))
    (h₂ : LTheory.InvCat.UnitaryIso ((CategoryTheory.CategoryStruct.comp Ψ Φ)) (𝟙 B)) (n : ℤ) : 𝕃.L A n ≃+ 𝕃.L B n :=
  AddEquiv.ofBijective (𝕃.map Φ n) <| Function.bijective_iff_has_inverse.mpr
    ⟨𝕃.map Ψ n,
      fun x ↦ by rw [← AddMonoidHom.comp_apply, ← 𝕃.map_comp, 𝕃.map_unitaryIso h₁, 𝕃.map_id]; rfl,
      fun x ↦ by rw [← AddMonoidHom.comp_apply, ← 𝕃.map_comp, 𝕃.map_unitaryIso h₂, 𝕃.map_id]; rfl⟩

lemma proj_comp_incl (F : LTheory.KaroubiFiltration A) (n : ℤ) (x : 𝕃.L F.sub n) :
    𝕃.map F.proj n (𝕃.map F.incl n x) = 0 :=
  (𝕃.exact_A F n _).mpr ⟨x, rfl⟩

lemma bdry_proj (F : LTheory.KaroubiFiltration A) (n : ℤ) (x : 𝕃.L A (n + 1)) :
    𝕃.bdry F n (𝕃.map F.proj (n + 1) x) = 0 :=
  (𝕃.exact_Q F n _).mpr ⟨x, rfl⟩

lemma incl_bdry (F : LTheory.KaroubiFiltration A) (n : ℤ) (x : 𝕃.L F.quot (n + 1)) :
    𝕃.map F.incl n (𝕃.bdry F n x) = 0 :=
  (𝕃.exact_U F n _).mpr ⟨x, rfl⟩

end LowerLTheory

namespace Lconc

variable {A B : LTheory.InvCat} {N : ℤ}

protected def mapAddEquiv (Φ : A ⟶ B) (Ψ : B ⟶ A) (h₁ : LTheory.InvCat.UnitaryIso ((CategoryTheory.CategoryStruct.comp Φ Ψ)) (𝟙 A))
    (h₂ : LTheory.InvCat.UnitaryIso ((CategoryTheory.CategoryStruct.comp Ψ Φ)) (𝟙 B)) : LTheory.Lconc A N ≃+ LTheory.Lconc B N :=
  AddEquiv.ofBijective (Lconc.map Φ) <| Function.bijective_iff_has_inverse.mpr
    ⟨Lconc.map Ψ,
      fun x ↦ by rw [← AddMonoidHom.comp_apply, ← map_comp, map_eq_of_unitaryIso h₁, map_id]; rfl,
      fun x ↦ by rw [← AddMonoidHom.comp_apply, ← map_comp, map_eq_of_unitaryIso h₂, map_id]; rfl⟩

end Lconc

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.CornerClass
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive Opposite HomologicalComplex HSFormal.Compression

noncomputable section

namespace CornerAlgebra

open GraphCorner

variable {𝒦 : Type*} [Category 𝒦] {𝔻 : 𝒦ᵒᵖ ⥤ 𝒦}
  {C D X : 𝒦} {Φ : 𝔻.obj (op C) ⟶ C} {E : C ⟶ C} {e : D ⟶ D} {ι : D ⟶ C} {r : C ⟶ D}

theorem inv_comp_form {Ψ : C ⟶ 𝔻.obj (op C)} {π : C ⟶ C} (hΨ : (CategoryTheory.CategoryStruct.comp Ψ Φ) = π)
    (hΦ : (CategoryTheory.CategoryStruct.comp Φ E) = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 E) Φ)) (hιπ : (CategoryTheory.CategoryStruct.comp ι π) = ι) (hrι : (CategoryTheory.CategoryStruct.comp r ι) = E) (hιr : (CategoryTheory.CategoryStruct.comp ι r) = e)
    (he : (CategoryTheory.CategoryStruct.comp e e) = e) :
    (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp ι (CategoryTheory.CategoryStruct.comp Ψ (GraphCorner.dualMap 𝔻 ι)))) ((CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 r) (CategoryTheory.CategoryStruct.comp Φ r)))) = e := by
  calc (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp ι (CategoryTheory.CategoryStruct.comp Ψ (GraphCorner.dualMap 𝔻 ι)))) (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 r) (CategoryTheory.CategoryStruct.comp Φ r)))
      = (CategoryTheory.CategoryStruct.comp ι (CategoryTheory.CategoryStruct.comp Ψ (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 ((CategoryTheory.CategoryStruct.comp r ι))) Φ)) r))) := by simp
    _ = (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp ι ((CategoryTheory.CategoryStruct.comp Ψ Φ)))) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp r ι)) r)) := by rw [hrι, ← hΦ]; simp
    _ = e := by
      rw [hΨ, hιπ]
      simp only [assoc]
      rw [reassoc_of% hιr, hιr, he]

theorem form_comp_inv {Ψ : C ⟶ 𝔻.obj (op C)} {π : C ⟶ C} (hΨ : (CategoryTheory.CategoryStruct.comp Φ Ψ) = GraphCorner.dualMap 𝔻 π)
    (hΦ : (CategoryTheory.CategoryStruct.comp Φ E) = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 E) Φ)) (hιπ : (CategoryTheory.CategoryStruct.comp ι π) = ι) (hrι : (CategoryTheory.CategoryStruct.comp r ι) = E) (hιr : (CategoryTheory.CategoryStruct.comp ι r) = e)
    (he : (CategoryTheory.CategoryStruct.comp e e) = e) :
    (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 r) (CategoryTheory.CategoryStruct.comp Φ r))) ((CategoryTheory.CategoryStruct.comp ι (CategoryTheory.CategoryStruct.comp Ψ (GraphCorner.dualMap 𝔻 ι))))) = GraphCorner.dualMap 𝔻 e := by
  calc (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 r) (CategoryTheory.CategoryStruct.comp Φ r))) (CategoryTheory.CategoryStruct.comp ι (CategoryTheory.CategoryStruct.comp Ψ (GraphCorner.dualMap 𝔻 ι))))
      = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 r) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp Φ ((CategoryTheory.CategoryStruct.comp r ι)))) (CategoryTheory.CategoryStruct.comp Ψ (GraphCorner.dualMap 𝔻 ι)))) := by simp
    _ = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 r) (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 E) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp Φ Ψ)) (GraphCorner.dualMap 𝔻 ι)))) := by rw [hrι, hΦ]; simp
    _ = GraphCorner.dualMap 𝔻 ((CategoryTheory.CategoryStruct.comp ι (CategoryTheory.CategoryStruct.comp π (CategoryTheory.CategoryStruct.comp E r)))) := by rw [hΨ]; simp
    _ = GraphCorner.dualMap 𝔻 e := by
      rw [← assoc, hιπ, ← hrι]
      simp only [assoc]
      rw [reassoc_of% hιr, hιr, he]

theorem form_conj_splitting {D' : 𝒦} {ι' : D' ⟶ C} {r' : C ⟶ D'} {e' : D' ⟶ D'}
    (hrι : (CategoryTheory.CategoryStruct.comp r ι) = E) (hrι' : (CategoryTheory.CategoryStruct.comp r' ι') = E) (hιr' : (CategoryTheory.CategoryStruct.comp ι' r') = e') (hr' : (CategoryTheory.CategoryStruct.comp r' e') = r') :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 ((CategoryTheory.CategoryStruct.comp ι r'))) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 r) (CategoryTheory.CategoryStruct.comp Φ r))) ((CategoryTheory.CategoryStruct.comp ι r')))) = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 r') (CategoryTheory.CategoryStruct.comp Φ r')) := by
  have h : (CategoryTheory.CategoryStruct.comp r (CategoryTheory.CategoryStruct.comp ι r')) = r' := by rw [← assoc, hrι, ← hrι', assoc, hιr', hr']
  have h' : (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 r') (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 ι) (GraphCorner.dualMap 𝔻 r))) = GraphCorner.dualMap 𝔻 r' := by
    rw [← dualMap_comp, ← dualMap_comp, assoc, h]
  simp only [dualMap_comp, assoc, h, reassoc_of% h']

theorem form_conj_row {u : C ⟶ X} {φ : 𝔻.obj (op X) ⟶ X} (hrι : (CategoryTheory.CategoryStruct.comp r ι) = E) (hu : (CategoryTheory.CategoryStruct.comp E u) = u)
    (hΦu : (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 u) (CategoryTheory.CategoryStruct.comp Φ u)) = φ) :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 ((CategoryTheory.CategoryStruct.comp ι u))) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 r) (CategoryTheory.CategoryStruct.comp Φ r))) ((CategoryTheory.CategoryStruct.comp ι u)))) = φ := by
  have h : (CategoryTheory.CategoryStruct.comp r (CategoryTheory.CategoryStruct.comp ι u)) = u := by rw [← assoc, hrι, hu]
  have h' : (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 u) (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 ι) (GraphCorner.dualMap 𝔻 r))) = GraphCorner.dualMap 𝔻 u := by
    rw [← dualMap_comp, ← dualMap_comp, assoc, h]
  simp only [dualMap_comp, assoc, h, reassoc_of% h', hΦu]

end CornerAlgebra

variable {V : Type*} [Category V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

lemma kmap_dualHom {C D : ChainComplex V ℤ} (f : C ⟶ D) :
    (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (Compression.dualHom J N f) = GraphCorner.dualMap (GraphCorner.homotopyDual J N) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map f) := rfl

lemma dualHom_comp_dualHom {C D E : ChainComplex V ℤ} (f : C ⟶ D) (g : D ⟶ E) :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N g) (Compression.dualHom J N f)) = Compression.dualHom J N ((CategoryTheory.CategoryStruct.comp f g)) :=
  (dualHom_comp J N f g).symm

lemma dualHom_comp_dualHom_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {C D E : ChainComplex.{_lu1, _lu0, 0} V ℤ} (f : Quiver.Hom.{_lu1, max _lu0 _lu1} C D) (g : Quiver.Hom.{_lu1, max _lu0 _lu1} D E) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualComplex.{_lu0, _lu1} J N C) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N g) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N f) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} f g)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.dualHom_comp_dualHom.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualHom_sum {C D : ChainComplex V ℤ} {ι : Type*} (s : Finset ι) (f : ι → (C ⟶ D)) :
    Compression.dualHom J N (∑ i ∈ s, f i) = ∑ i ∈ s, Compression.dualHom J N (f i) :=
  map_sum (AddMonoidHom.mk' (Compression.dualHom J N) (dualHom_add J N)) f s

lemma transposeHom_sum {C D : ChainComplex V ℤ} {ι : Type*} (s : Finset ι)
    (φ : ι → (Compression.dualComplex J N C ⟶ D)) :
    LTheory.transposeHom J N (∑ i ∈ s, φ i) = ∑ i ∈ s, LTheory.transposeHom J N (φ i) :=
  map_sum (AddMonoidHom.mk' (LTheory.transposeHom J N) transposeHom_add) φ s

lemma IsStrictSymm.sum {C : ChainComplex V ℤ} {ι : Type*} (s : Finset ι)
    {φ : ι → (Compression.dualComplex J N C ⟶ C)} (h : ∀ i ∈ s, LTheory.IsStrictSymm J N (φ i)) :
    LTheory.IsStrictSymm J N (∑ i ∈ s, φ i) := by
  rw [LTheory.IsStrictSymm, transposeHom_sum]
  exact Finset.sum_congr rfl h

lemma SupportedIn.map {C : ChainComplex V ℤ} {p : C ⟶ C} {lo hi : ℤ} (h : LTheory.SupportedIn p lo hi)
    {V' : Type*} [Category V'] [Preadditive V'] {J' : Compression.StrictInvolution V'}
    (Φ : LTheory.InvFunctor J J') : LTheory.SupportedIn (Φ.mapH p) lo hi :=
  fun r hr ↦ by change Φ.F.map (p.f r) = 0; rw [h r hr, Φ.F.map_zero]

variable (J) in

protected structure CentralUnit where
  hom : ∀ X : V, X ⟶ X
  inv : ∀ X : V, X ⟶ X
  hom_inv : ∀ X, (CategoryTheory.CategoryStruct.comp (hom X) (inv X)) = 𝟙 X
  inv_hom : ∀ X, (CategoryTheory.CategoryStruct.comp (inv X) (hom X)) = 𝟙 X
  comm : ∀ {X Y : V} (f : X ⟶ Y), (CategoryTheory.CategoryStruct.comp (hom X) f) = (CategoryTheory.CategoryStruct.comp f (hom Y))
  star_hom : ∀ X, J.star (hom X) = hom X

namespace CentralUnit

variable (q : LTheory.CentralUnit J)

@[simp] lemma hom_inv_simp.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} (self : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J) (X : V), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.CentralUnit.hom.{_lu0, _lu1} self X) (HSFormal.LTheory.CentralUnit.inv.{_lu0, _lu1} self X)) (CategoryTheory.CategoryStruct.id.{_lu1, _lu0} X) := @HSFormal.LTheory.CentralUnit.hom_inv.{_lu0, _lu1}
@[simp] lemma hom_inv_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} (self : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J) (X : V) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} X Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.CentralUnit.hom.{_lu0, _lu1} self X) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.CentralUnit.inv.{_lu0, _lu1} self X) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CentralUnit.hom_inv.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma inv_hom_simp.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} (self : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J) (X : V), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.CentralUnit.inv.{_lu0, _lu1} self X) (HSFormal.LTheory.CentralUnit.hom.{_lu0, _lu1} self X)) (CategoryTheory.CategoryStruct.id.{_lu1, _lu0} X) := @HSFormal.LTheory.CentralUnit.inv_hom.{_lu0, _lu1}
@[simp] lemma inv_hom_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} (self : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J) (X : V) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} X Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.CentralUnit.inv.{_lu0, _lu1} self X) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.CentralUnit.hom.{_lu0, _lu1} self X) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CentralUnit.inv_hom.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e

lemma inv_comm {X Y : V} (f : X ⟶ Y) : (CategoryTheory.CategoryStruct.comp (q.inv X) f) = (CategoryTheory.CategoryStruct.comp f (q.inv Y)) :=
  calc (CategoryTheory.CategoryStruct.comp (q.inv X) f) = (CategoryTheory.CategoryStruct.comp (q.inv X) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp f (q.hom Y))) (q.inv Y))) := by simp
    _ = (CategoryTheory.CategoryStruct.comp f (q.inv Y)) := by rw [← q.comm, assoc, q.inv_hom_assoc]

lemma star_inv (X : V) : J.star (q.inv X) = q.inv X :=
  calc J.star (q.inv X) = (CategoryTheory.CategoryStruct.comp (J.star (q.inv X)) (CategoryTheory.CategoryStruct.comp (q.hom X) (q.inv X))) := by simp
    _ = q.inv X := by rw [← q.star_hom X, ← assoc, ← J.star_comp, q.hom_inv, J.star_id,
        id_comp]

protected def symm : LTheory.CentralUnit J where
  hom := q.inv
  inv := q.hom
  hom_inv := q.inv_hom
  inv_hom := q.hom_inv
  comm := q.inv_comm
  star_hom := q.star_inv

@[simp] lemma symm_hom.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} (q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J) (X : V), Eq.{_lu1 + 1} (HSFormal.LTheory.CentralUnit.hom.{_lu0, _lu1} (HSFormal.LTheory.CentralUnit.symm.{_lu0, _lu1} q) X) (HSFormal.LTheory.CentralUnit.inv.{_lu0, _lu1} q X) := by intros; rfl
@[simp] lemma symm_inv.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} (q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J) (X : V), Eq.{_lu1 + 1} (HSFormal.LTheory.CentralUnit.inv.{_lu0, _lu1} (HSFormal.LTheory.CentralUnit.symm.{_lu0, _lu1} q) X) (HSFormal.LTheory.CentralUnit.hom.{_lu0, _lu1} q X) := by intros; rfl
private def ofRat [Linear ℚ V] (c : ℚ) (hc : c ≠ 0) : LTheory.CentralUnit J where
  hom X := c • 𝟙 X
  inv X := c⁻¹ • 𝟙 X
  hom_inv X := by rw [Linear.smul_comp, id_comp, smul_smul, mul_inv_cancel₀ hc, one_smul]
  inv_hom X := by rw [Linear.smul_comp, id_comp, smul_smul, inv_mul_cancel₀ hc, one_smul]
  comm f := by simp
  star_hom X := by rw [star_rat_smul, J.star_id]

@[simp] lemma ofRat_hom.{_lu0, _lu1} {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] (c : ℚ) (hc : c ≠ 0) (X : V) : (HSFormal.LTheory.CentralUnit.ofRat (J := J) c hc).hom X = c • CategoryTheory.CategoryStruct.id X := rfl
@[simp] lemma ofRat_inv.{_lu0, _lu1} {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] (c : ℚ) (hc : c ≠ 0) (X : V) : (HSFormal.LTheory.CentralUnit.ofRat (J := J) c hc).inv X = c⁻¹ • CategoryTheory.CategoryStruct.id X := rfl
protected def chain (C : ChainComplex V ℤ) : C ⟶ C where
  f r := q.hom (C.X r)
  comm' _ _ _ := q.comm _

@[simp] lemma chain_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} (q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J) (C : ChainComplex.{_lu1, _lu0, 0} V ℤ) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.CentralUnit.chain.{_lu0, _lu1} q C) r) (HSFormal.LTheory.CentralUnit.hom.{_lu0, _lu1} q (HomologicalComplex.X.{_lu1, _lu0, 0} C r)) := by intros; rfl
lemma chain_comp {C D : ChainComplex V ℤ} (f : C ⟶ D) : (CategoryTheory.CategoryStruct.comp (q.chain C) f) = (CategoryTheory.CategoryStruct.comp f (q.chain D)) := by
  ext; simp [q.comm]

lemma chain_comp_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} (q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J) {C D : ChainComplex.{_lu1, _lu0, 0} V ℤ} (f : Quiver.Hom.{_lu1, max _lu0 _lu1} C D) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} D Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.CentralUnit.chain.{_lu0, _lu1} q C) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} f h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} f (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.CentralUnit.chain.{_lu0, _lu1} q D) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CentralUnit.chain_comp.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma chain_symm_chain (C : ChainComplex V ℤ) : (CategoryTheory.CategoryStruct.comp (q.chain C) (q.symm.chain C)) = 𝟙 C := by
  ext; simp

@[simp] lemma chain_symm_chain_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} (q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J) (C : ChainComplex.{_lu1, _lu0, 0} V ℤ) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} C Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.CentralUnit.chain.{_lu0, _lu1} q C) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.CentralUnit.chain.{_lu0, _lu1} (HSFormal.LTheory.CentralUnit.symm.{_lu0, _lu1} q) C) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CentralUnit.chain_symm_chain.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma symm_chain_chain (C : ChainComplex V ℤ) : (CategoryTheory.CategoryStruct.comp (q.symm.chain C) (q.chain C)) = 𝟙 C := by
  ext; simp

@[simp]
lemma dualHom_chain (C : ChainComplex V ℤ) : Compression.dualHom J N (q.chain C) = q.chain _ := by
  ext; simp [q.star_hom]

lemma ofRat_chain [Linear ℚ V] (c : ℚ) (hc : c ≠ 0) (C : ChainComplex V ℤ) :
    (ofRat (J := J) c hc).chain C = c • 𝟙 C := by
  ext; simp

end CentralUnit

private abbrev SymPoincare.scale (W : LTheory.SymPoincare J N) (q : LTheory.CentralUnit J) : LTheory.SymPoincare J N where
  C := W.C
  p := W.p
  p_idem := W.p_idem
  support := W.support
  φ := (CategoryTheory.CategoryStruct.comp W.φ (q.chain W.C))
  φ_kar := by rw [assoc, q.chain_comp]; simp
  symm := by
    have h := transposeHom_comp (𝟙 W.C) W.φ (q.chain W.C)
    rw [dualHom_id, id_comp, comp_id] at h
    rw [LTheory.IsStrictSymm, h, W.transposeHom_φ, q.dualHom_chain, q.chain_comp]
  poincare := by
    obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := W.poincare
    refine ⟨(CategoryTheory.CategoryStruct.comp (q.symm.chain W.C) ψ), ?_, ⟨LTheory.homotopyCongr ((H₁.compLeft (q.symm.chain W.C)).compRight
      (q.chain W.C)) (by simp) (by rw [q.symm.chain_comp]; simp)⟩,
      ⟨LTheory.homotopyCongr H₂ (by simp) rfl⟩⟩
    rw [assoc, ← q.symm.chain_comp_assoc, hψ]

@[simp] lemma SymPoincare.scale_C.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N) (q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} (HSFormal.LTheory.SymPoincare.scale.{_lu0, _lu1} W q)) (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} W) := by intros; rfl
@[simp] lemma SymPoincare.scale_p.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N) (q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} (HSFormal.LTheory.SymPoincare.scale.{_lu0, _lu1} W q)) (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} W) := by intros; rfl
@[simp] lemma SymPoincare.scale_φ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N) (q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} (HSFormal.LTheory.SymPoincare.scale.{_lu0, _lu1} W q)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} W) (HSFormal.LTheory.CentralUnit.chain.{_lu0, _lu1} q (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} W))) := by intros; rfl
protected structure KarSplitting {C : ChainComplex V ℤ} (p E : C ⟶ C) where
  D : ChainComplex V ℤ
  e : D ⟶ D
  e_idem : (CategoryTheory.CategoryStruct.comp e e) = e
  ι : D ⟶ C
  r : C ⟶ D
  e_ι : (CategoryTheory.CategoryStruct.comp e ι) = ι
  ι_p : (CategoryTheory.CategoryStruct.comp ι p) = ι
  p_r : (CategoryTheory.CategoryStruct.comp p r) = r
  r_e : (CategoryTheory.CategoryStruct.comp r e) = r
  
  ιr : Homotopy ((CategoryTheory.CategoryStruct.comp ι r)) e
  
  rι : Homotopy ((CategoryTheory.CategoryStruct.comp r ι)) E

namespace KarSplitting

@[simp] lemma e_idem_simp.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (self : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} self) (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} self)) (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} self) := @HSFormal.LTheory.KarSplitting.e_idem.{_lu0, _lu1}
@[simp] lemma e_ι_simp.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (self : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} self) (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} self)) (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} self) := @HSFormal.LTheory.KarSplitting.e_ι.{_lu0, _lu1}
@[simp] lemma e_ι_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (self : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} C Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarSplitting.e_ι.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma ι_p_simp.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (self : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} self) p) (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} self) := @HSFormal.LTheory.KarSplitting.ι_p.{_lu0, _lu1}
@[simp] lemma ι_p_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (self : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} C Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarSplitting.ι_p.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma p_r_simp.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (self : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} self)) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} self) := @HSFormal.LTheory.KarSplitting.p_r.{_lu0, _lu1}
@[simp] lemma p_r_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (self : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} self) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarSplitting.p_r.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma r_e_simp.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (self : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} self) (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} self)) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} self) := @HSFormal.LTheory.KarSplitting.r_e.{_lu0, _lu1}

variable {C : ChainComplex V ℤ} {p E : C ⟶ C} (S : LTheory.KarSplitting p E)

lemma kmap_rι : (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map S.r) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map S.ι)) = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map E := by
  rw [← Functor.map_comp]; exact HomotopyCategory.eq_of_homotopy _ _ S.rι

lemma kmap_ιr : (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map S.ι) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map S.r)) = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map S.e := by
  rw [← Functor.map_comp]; exact HomotopyCategory.eq_of_homotopy _ _ S.ιr

lemma kmap_e_idem : (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map S.e) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map S.e)) = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map S.e := by
  rw [← Functor.map_comp, S.e_idem]

protected def restrict (e' : S.D ⟶ S.D) (h₁ : (CategoryTheory.CategoryStruct.comp e' e') = e') (h₃ : (CategoryTheory.CategoryStruct.comp e' S.e) = e')
    (T : Homotopy S.e e') : LTheory.KarSplitting p E where
  D := S.D
  e := e'
  e_idem := h₁
  ι := (CategoryTheory.CategoryStruct.comp e' S.ι)
  r := (CategoryTheory.CategoryStruct.comp S.r e')
  e_ι := by rw [reassoc_of% h₁]
  ι_p := by simp
  p_r := by simp
  r_e := by rw [assoc, h₁]
  ιr := LTheory.homotopyCongr ((S.ιr.compRight e').compLeft e') (by simp) (by rw [reassoc_of% h₃, h₁])
  rι := (LTheory.homotopyCongr ((T.symm.compRight S.ι).compLeft S.r) (by simp [reassoc_of% h₁])
    (by simp)).trans S.rι

@[simp] lemma restrict_D.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) (e' : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S) (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S)) (h₁ : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' e') e') (h₃ : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S)) e') (T : Homotopy.{_lu1, _lu0, 0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) e'), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} (HSFormal.LTheory.KarSplitting.restrict.{_lu0, _lu1} S e' h₁ h₃ T)) (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S) := by intros; rfl
@[simp] lemma restrict_e.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) (e' : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S) (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S)) (h₁ : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' e') e') (h₃ : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S)) e') (T : Homotopy.{_lu1, _lu0, 0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) e'), Eq.{_lu1 + 1} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} (HSFormal.LTheory.KarSplitting.restrict.{_lu0, _lu1} S e' h₁ h₃ T)) e' := by intros; rfl
@[simp] lemma restrict_r.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) (e' : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S) (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S)) (h₁ : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' e') e') (h₃ : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S)) e') (T : Homotopy.{_lu1, _lu0, 0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) e'), Eq.{_lu1 + 1} (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} (HSFormal.LTheory.KarSplitting.restrict.{_lu0, _lu1} S e' h₁ h₃ T)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S) e') := by intros; rfl
@[simp] lemma restrict_rι.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) (e' : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S) (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S)) (h₁ : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' e') e') (h₃ : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S)) e') (T : Homotopy.{_lu1, _lu0, 0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) e'), Eq.{_lu1 + 1} (HSFormal.LTheory.KarSplitting.rι.{_lu0, _lu1} (HSFormal.LTheory.KarSplitting.restrict.{_lu0, _lu1} S e' h₁ h₃ T)) (Homotopy.trans.{_lu1, _lu0, 0} (HSFormal.LTheory.homotopyCongr.{_lu1, _lu0, 0} (Homotopy.compLeft.{_lu1, _lu0, 0} (Homotopy.compRight.{_lu1, _lu0, 0} (Homotopy.symm.{_lu1, _lu0, 0} T) (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S)) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S)) (HSFormal.LTheory.KarSplitting.restrict._proof_7.{_lu1, _lu0} S e' h₁) (HSFormal.LTheory.KarSplitting.restrict._proof_8.{_lu1, _lu0} S)) (HSFormal.LTheory.KarSplitting.rι.{_lu0, _lu1} S)) := by intros; rfl
@[simp] lemma restrict_ι.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) (e' : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S) (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S)) (h₁ : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' e') e') (h₃ : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S)) e') (T : Homotopy.{_lu1, _lu0, 0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) e'), Eq.{_lu1 + 1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} (HSFormal.LTheory.KarSplitting.restrict.{_lu0, _lu1} S e' h₁ h₃ T)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S)) := by intros; rfl
@[simp] lemma restrict_ιr.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) (e' : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S) (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S)) (h₁ : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' e') e') (h₃ : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} e' (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S)) e') (T : Homotopy.{_lu1, _lu0, 0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) e'), Eq.{_lu1 + 1} (HSFormal.LTheory.KarSplitting.ιr.{_lu0, _lu1} (HSFormal.LTheory.KarSplitting.restrict.{_lu0, _lu1} S e' h₁ h₃ T)) (HSFormal.LTheory.homotopyCongr.{_lu1, _lu0, 0} (Homotopy.compLeft.{_lu1, _lu0, 0} (Homotopy.compRight.{_lu1, _lu0, 0} (HSFormal.LTheory.KarSplitting.ιr.{_lu0, _lu1} S) e') e') (HSFormal.LTheory.KarSplitting.restrict._proof_5.{_lu1, _lu0} S e') (HSFormal.LTheory.KarSplitting.restrict._proof_6.{_lu1, _lu0} S e' h₁ h₃)) := by intros; rfl
protected def map {V' : Type*} [Category V'] [Preadditive V'] {J' : Compression.StrictInvolution V'}
    (Φ : LTheory.InvFunctor J J') : LTheory.KarSplitting (Φ.mapH p) (Φ.mapH E) where
  D := Φ.mapC S.D
  e := Φ.mapH S.e
  e_idem := by rw [← Functor.map_comp, S.e_idem]
  ι := Φ.mapH S.ι
  r := Φ.mapH S.r
  e_ι := by rw [← Functor.map_comp, S.e_ι]
  ι_p := by rw [← Functor.map_comp, S.ι_p]
  p_r := by rw [← Functor.map_comp, S.p_r]
  r_e := by rw [← Functor.map_comp, S.r_e]
  ιr := LTheory.homotopyCongr (Φ.F.mapHomotopy S.ιr) (Functor.map_comp _ _ _) rfl
  rι := LTheory.homotopyCongr (Φ.F.mapHomotopy S.rι) (Functor.map_comp _ _ _) rfl

@[simp] lemma map_D.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu2} V} {C : ChainComplex.{_lu2, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu2, max _lu0 _lu2} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu2} p E) {V' : Type _lu1} [CategoryTheory.Category.{_lu3, _lu1} V'] [CategoryTheory.Preadditive.{_lu3, _lu1} V'] {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu3} V'} (Φ : HSFormal.LTheory.InvFunctor.{_lu2, _lu3, _lu0, _lu1} J J'), Eq.{(max _lu1 _lu3) + 1} (HSFormal.LTheory.KarSplitting.D.{_lu1, _lu3} (HSFormal.LTheory.KarSplitting.map.{_lu0, _lu1, _lu2, _lu3} S Φ)) (HSFormal.LTheory.InvFunctor.mapC.{_lu2, _lu3, _lu0, _lu1} Φ (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu2} S)) := by intros; rfl
@[simp] lemma map_e.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu2} V} {C : ChainComplex.{_lu2, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu2, max _lu0 _lu2} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu2} p E) {V' : Type _lu1} [CategoryTheory.Category.{_lu3, _lu1} V'] [CategoryTheory.Preadditive.{_lu3, _lu1} V'] {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu3} V'} (Φ : HSFormal.LTheory.InvFunctor.{_lu2, _lu3, _lu0, _lu1} J J'), Eq.{_lu3 + 1} (HSFormal.LTheory.KarSplitting.e.{_lu1, _lu3} (HSFormal.LTheory.KarSplitting.map.{_lu0, _lu1, _lu2, _lu3} S Φ)) (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Φ (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu2} S)) := by intros; rfl
@[simp] lemma map_r.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu2} V} {C : ChainComplex.{_lu2, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu2, max _lu0 _lu2} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu2} p E) {V' : Type _lu1} [CategoryTheory.Category.{_lu3, _lu1} V'] [CategoryTheory.Preadditive.{_lu3, _lu1} V'] {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu3} V'} (Φ : HSFormal.LTheory.InvFunctor.{_lu2, _lu3, _lu0, _lu1} J J'), Eq.{_lu3 + 1} (HSFormal.LTheory.KarSplitting.r.{_lu1, _lu3} (HSFormal.LTheory.KarSplitting.map.{_lu0, _lu1, _lu2, _lu3} S Φ)) (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Φ (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu2} S)) := by intros; rfl
@[simp] lemma map_rι.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu2} V} {C : ChainComplex.{_lu2, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu2, max _lu0 _lu2} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu2} p E) {V' : Type _lu1} [CategoryTheory.Category.{_lu3, _lu1} V'] [CategoryTheory.Preadditive.{_lu3, _lu1} V'] {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu3} V'} (Φ : HSFormal.LTheory.InvFunctor.{_lu2, _lu3, _lu0, _lu1} J J'), Eq.{_lu3 + 1} (HSFormal.LTheory.KarSplitting.rι.{_lu1, _lu3} (HSFormal.LTheory.KarSplitting.map.{_lu0, _lu1, _lu2, _lu3} S Φ)) (HSFormal.LTheory.homotopyCongr.{_lu3, _lu1, 0} (CategoryTheory.Functor.mapHomotopy.{_lu2, _lu0, 0, _lu3, _lu1} (HSFormal.LTheory.InvFunctor.F.{_lu2, _lu3, _lu0, _lu1} Φ) (HSFormal.LTheory.KarSplitting.rι.{_lu0, _lu2} S)) (CategoryTheory.Functor.map_comp _ _ _) rfl) := by intros; rfl
@[simp] lemma map_ι.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu2} V} {C : ChainComplex.{_lu2, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu2, max _lu0 _lu2} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu2} p E) {V' : Type _lu1} [CategoryTheory.Category.{_lu3, _lu1} V'] [CategoryTheory.Preadditive.{_lu3, _lu1} V'] {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu3} V'} (Φ : HSFormal.LTheory.InvFunctor.{_lu2, _lu3, _lu0, _lu1} J J'), Eq.{_lu3 + 1} (HSFormal.LTheory.KarSplitting.ι.{_lu1, _lu3} (HSFormal.LTheory.KarSplitting.map.{_lu0, _lu1, _lu2, _lu3} S Φ)) (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Φ (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu2} S)) := by intros; rfl
@[simp] lemma map_ιr.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu2} V} {C : ChainComplex.{_lu2, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu2, max _lu0 _lu2} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu2} p E) {V' : Type _lu1} [CategoryTheory.Category.{_lu3, _lu1} V'] [CategoryTheory.Preadditive.{_lu3, _lu1} V'] {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu3} V'} (Φ : HSFormal.LTheory.InvFunctor.{_lu2, _lu3, _lu0, _lu1} J J'), Eq.{_lu3 + 1} (HSFormal.LTheory.KarSplitting.ιr.{_lu1, _lu3} (HSFormal.LTheory.KarSplitting.map.{_lu0, _lu1, _lu2, _lu3} S Φ)) (HSFormal.LTheory.homotopyCongr.{_lu3, _lu1, 0} (CategoryTheory.Functor.mapHomotopy.{_lu2, _lu0, 0, _lu3, _lu1} (HSFormal.LTheory.InvFunctor.F.{_lu2, _lu3, _lu0, _lu1} Φ) (HSFormal.LTheory.KarSplitting.ιr.{_lu0, _lu2} S)) (CategoryTheory.Functor.map_comp _ _ _) rfl) := by intros; rfl
protected def transport {C' : ChainComplex V ℤ} {p' E' : C' ⟶ C'} (θ : C ≅ C')
    (hp : (CategoryTheory.CategoryStruct.comp θ.hom p') = (CategoryTheory.CategoryStruct.comp p θ.hom)) (hE : E' = (CategoryTheory.CategoryStruct.comp θ.inv (CategoryTheory.CategoryStruct.comp E θ.hom))) : LTheory.KarSplitting p' E' where
  D := S.D
  e := S.e
  e_idem := S.e_idem
  ι := (CategoryTheory.CategoryStruct.comp S.ι θ.hom)
  r := (CategoryTheory.CategoryStruct.comp θ.inv S.r)
  e_ι := by simp
  ι_p := by rw [assoc, hp, S.ι_p_assoc]
  p_r := by
    have : (CategoryTheory.CategoryStruct.comp p' θ.inv) = (CategoryTheory.CategoryStruct.comp θ.inv p) := by
      rw [← cancel_epi θ.hom, θ.hom_inv_id_assoc, reassoc_of% hp, θ.hom_inv_id, comp_id]
    rw [reassoc_of% this, S.p_r]
  r_e := by simp
  ιr := LTheory.homotopyCongr S.ιr (by simp) rfl
  rι := LTheory.homotopyCongr ((S.rι.compLeft θ.inv).compRight θ.hom) (by simp) (by rw [hE, assoc])

@[simp] lemma transport_D.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' E' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (θ : CategoryTheory.Iso.{_lu1, max _lu0 _lu1} C C') (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ) p') (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ))) (hE : Eq.{_lu1 + 1} E' (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.inv.{_lu1, max _lu0 _lu1} θ) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} E (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ)))), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} (HSFormal.LTheory.KarSplitting.transport.{_lu0, _lu1} S θ hp hE)) (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S) := by intros; rfl
@[simp] lemma transport_e.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' E' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (θ : CategoryTheory.Iso.{_lu1, max _lu0 _lu1} C C') (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ) p') (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ))) (hE : Eq.{_lu1 + 1} E' (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.inv.{_lu1, max _lu0 _lu1} θ) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} E (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ)))), Eq.{_lu1 + 1} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} (HSFormal.LTheory.KarSplitting.transport.{_lu0, _lu1} S θ hp hE)) (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) := by intros; rfl
@[simp] lemma transport_r.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' E' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (θ : CategoryTheory.Iso.{_lu1, max _lu0 _lu1} C C') (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ) p') (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ))) (hE : Eq.{_lu1 + 1} E' (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.inv.{_lu1, max _lu0 _lu1} θ) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} E (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ)))), Eq.{_lu1 + 1} (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} (HSFormal.LTheory.KarSplitting.transport.{_lu0, _lu1} S θ hp hE)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.inv.{_lu1, max _lu0 _lu1} θ) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S)) := by intros; rfl
@[simp] lemma transport_rι.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' E' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (θ : CategoryTheory.Iso.{_lu1, max _lu0 _lu1} C C') (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ) p') (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ))) (hE : Eq.{_lu1 + 1} E' (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.inv.{_lu1, max _lu0 _lu1} θ) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} E (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ)))), Eq.{_lu1 + 1} (HSFormal.LTheory.KarSplitting.rι.{_lu0, _lu1} (HSFormal.LTheory.KarSplitting.transport.{_lu0, _lu1} S θ hp hE)) (HSFormal.LTheory.homotopyCongr.{_lu1, _lu0, 0} (Homotopy.compRight.{_lu1, _lu0, 0} (Homotopy.compLeft.{_lu1, _lu0, 0} (HSFormal.LTheory.KarSplitting.rι.{_lu0, _lu1} S) (CategoryTheory.Iso.inv.{_lu1, max _lu0 _lu1} θ)) (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ)) (HSFormal.LTheory.KarSplitting.transport._proof_7.{_lu1, _lu0} S θ) (HSFormal.LTheory.KarSplitting.transport._proof_8.{_lu1, _lu0} θ hE)) := by intros; rfl
@[simp] lemma transport_ι.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' E' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (θ : CategoryTheory.Iso.{_lu1, max _lu0 _lu1} C C') (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ) p') (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ))) (hE : Eq.{_lu1 + 1} E' (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.inv.{_lu1, max _lu0 _lu1} θ) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} E (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ)))), Eq.{_lu1 + 1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} (HSFormal.LTheory.KarSplitting.transport.{_lu0, _lu1} S θ hp hE)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S) (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ)) := by intros; rfl
@[simp] lemma transport_ιr.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p E : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (S : HSFormal.LTheory.KarSplitting.{_lu0, _lu1} p E) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' E' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (θ : CategoryTheory.Iso.{_lu1, max _lu0 _lu1} C C') (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ) p') (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ))) (hE : Eq.{_lu1 + 1} E' (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Iso.inv.{_lu1, max _lu0 _lu1} θ) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} E (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} θ)))), Eq.{_lu1 + 1} (HSFormal.LTheory.KarSplitting.ιr.{_lu0, _lu1} (HSFormal.LTheory.KarSplitting.transport.{_lu0, _lu1} S θ hp hE)) (HSFormal.LTheory.homotopyCongr.{_lu1, _lu0, 0} (HSFormal.LTheory.KarSplitting.ιr.{_lu0, _lu1} S) (HSFormal.LTheory.KarSplitting.transport._proof_5.{_lu1, _lu0} S θ) (HSFormal.LTheory.KarSplitting.transport._proof_6.{_lu1, _lu0} S)) := by intros; rfl
end KarSplitting

section Truncation

open HomotopyIdempotent

variable {D : ChainComplex V ℤ} {e g : D ⟶ D} (H : Homotopy e g) (s : ℤ → Prop) [DecidablePred s]

private def truncHom (i j : ℤ) : D.X i ⟶ D.X j := if s i then H.hom i j else 0

protected def truncIdem : D ⟶ D := e - Homotopy.nullHomotopicMap (truncHom H s)

private def truncHomotopy : Homotopy e (LTheory.truncIdem H s) :=
  Homotopy.equivSubZero.symm (LTheory.homotopyCongr (Homotopy.nullHomotopy (truncHom H s)
    fun i j hij ↦ by rw [truncHom, H.zero i j hij, ite_self]) (sub_sub_cancel _ _).symm rfl)

lemma truncNull_f_succ (m : ℤ) :
    (Homotopy.nullHomotopicMap (truncHom H s)).f (m + 1) =
      (if s m then (CategoryTheory.CategoryStruct.comp (D.d (m + 1) m) (H.hom m (m + 1))) else 0) +
        (if s (m + 1) then (CategoryTheory.CategoryStruct.comp (H.hom (m + 1) (m + 1 + 1)) (D.d (m + 1 + 1) (m + 1))) else 0) := by
  rw [nullHomotopicMap_f_succ]
  simp only [truncHom]
  split_ifs <;> simp

variable {H s}

lemma truncNull_f_succ_of_both {m : ℤ} (h₁ : s m) (h₂ : s (m + 1)) (hg : g.f (m + 1) = 0) :
    (Homotopy.nullHomotopicMap (truncHom H s)).f (m + 1) = e.f (m + 1) := by
  rw [truncNull_f_succ, if_pos h₁, if_pos h₂, comm_succ H m, hg, add_zero]

lemma truncNull_f_succ_of_neither {m : ℤ} (h₁ : ¬s m) (h₂ : ¬s (m + 1)) :
    (Homotopy.nullHomotopicMap (truncHom H s)).f (m + 1) = 0 := by
  rw [truncNull_f_succ, if_neg h₁, if_neg h₂, add_zero]

variable (he : (CategoryTheory.CategoryStruct.comp e e) = e) (hl : ∀ i j, (CategoryTheory.CategoryStruct.comp (e.f i) (H.hom i j)) = H.hom i j)
  (hr : ∀ i j, (CategoryTheory.CategoryStruct.comp (H.hom i j) (e.f j)) = H.hom i j)
include he

lemma truncIdem_comp (hr : ∀ i j, (CategoryTheory.CategoryStruct.comp (H.hom i j) (e.f j)) = H.hom i j) :
    (CategoryTheory.CategoryStruct.comp (LTheory.truncIdem H s) e) = LTheory.truncIdem H s := by
  rw [LTheory.truncIdem, sub_comp, he, Homotopy.nullHomotopicMap_comp]
  congr 3
  funext i j
  simp only [truncHom]
  split_ifs <;> simp [hr]

include hl hr

lemma truncIdem_lower_idem {lo : ℤ} (hg : ∀ k < lo, g.f k = 0) :
    (CategoryTheory.CategoryStruct.comp (LTheory.truncIdem H (· < lo)) (LTheory.truncIdem H (· < lo))) = LTheory.truncIdem H (· < lo) := by
  have he' : ∀ k, (CategoryTheory.CategoryStruct.comp (e.f k) (e.f k)) = e.f k := fun k ↦ by rw [← comp_f, he]
  ext k
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by ring⟩
  simp only [LTheory.truncIdem, comp_f, sub_f_apply]
  rcases lt_trichotomy (m + 1) lo with h | rfl | h
  · rw [truncNull_f_succ_of_both (by omega) h (hg _ h)]
    simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by ring⟩
    rw [truncNull_f_succ, if_pos (by omega), if_neg (lt_irrefl _), add_zero]
    have h₁ := comm_succ H n
    rw [hg _ (by omega), add_zero] at h₁
    have h₂ : (CategoryTheory.CategoryStruct.comp (H.hom (n + 1) (n + 1 + 1)) (D.d (n + 1 + 1) (n + 1))) =
        e.f (n + 1) - (CategoryTheory.CategoryStruct.comp (D.d (n + 1) n) (H.hom n (n + 1))) := by rw [h₁]; abel
    have hc : (CategoryTheory.CategoryStruct.comp (e.f (n + 1 + 1)) (D.d (n + 1 + 1) (n + 1))) = (CategoryTheory.CategoryStruct.comp (D.d (n + 1 + 1) (n + 1)) (e.f (n + 1))) :=
      e.comm _ _
    simp only [sub_comp, comp_sub, assoc, he', reassoc_of% hc, hl, hr, reassoc_of% h₂,
      d_comp_d_assoc, zero_comp, sub_zero]
    abel
  · rw [truncNull_f_succ_of_neither (by omega) (by omega)]
    simp [he']

lemma truncIdem_upper_idem {hi : ℤ} (hg : ∀ k, hi < k → g.f k = 0) :
    (CategoryTheory.CategoryStruct.comp (LTheory.truncIdem H (hi ≤ ·)) (LTheory.truncIdem H (hi ≤ ·))) = LTheory.truncIdem H (hi ≤ ·) := by
  have he' : ∀ k, (CategoryTheory.CategoryStruct.comp (e.f k) (e.f k)) = e.f k := fun k ↦ by rw [← comp_f, he]
  ext k
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by ring⟩
  simp only [LTheory.truncIdem, comp_f, sub_f_apply]
  rcases lt_trichotomy hi (m + 1) with h | rfl | h
  · rw [truncNull_f_succ_of_both (by omega) (by omega) (hg _ h)]
    simp
  · rw [truncNull_f_succ, if_neg (by omega), if_pos le_rfl, zero_add]
    have h₁ := comm_succ H (m + 1)
    rw [hg _ (by omega), add_zero] at h₁
    have h₂ : (CategoryTheory.CategoryStruct.comp (D.d (m + 1 + 1) (m + 1)) (H.hom (m + 1) (m + 1 + 1))) =
        e.f (m + 1 + 1) - (CategoryTheory.CategoryStruct.comp (H.hom (m + 1 + 1) (m + 1 + 1 + 1)) (D.d (m + 1 + 1 + 1) (m + 1 + 1))) := by
      rw [h₁]; abel
    have hc : (CategoryTheory.CategoryStruct.comp (D.d (m + 1 + 1) (m + 1)) (e.f (m + 1))) = (CategoryTheory.CategoryStruct.comp (e.f (m + 1 + 1)) (D.d (m + 1 + 1) (m + 1))) :=
      (e.comm _ _).symm
    simp only [sub_comp, comp_sub, assoc, he', hc, reassoc_of% hl, reassoc_of% hr,
      reassoc_of% h₂, d_comp_d, comp_zero, sub_zero]
    abel
  · rw [truncNull_f_succ_of_neither (by omega) (by omega)]
    simp [he']

omit hl hr he in
lemma truncIdem_lower_f_eq_zero {lo : ℤ} (hg : ∀ k < lo, g.f k = 0) {k : ℤ} (hk : k < lo) :
    (LTheory.truncIdem H (· < lo)).f k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by ring⟩
  rw [LTheory.truncIdem, sub_f_apply, truncNull_f_succ_of_both (by omega) hk (hg _ hk), sub_self]

omit hl hr he in
lemma truncIdem_upper_f_eq_zero {hi : ℤ} (hg : ∀ k, hi < k → g.f k = 0) {k : ℤ} (hk : hi < k) :
    (LTheory.truncIdem H (hi ≤ ·)).f k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by ring⟩
  rw [LTheory.truncIdem, sub_f_apply, truncNull_f_succ_of_both (by omega) (by omega) (hg _ hk), sub_self]

end Truncation

namespace KarSplitting

variable {C : ChainComplex V ℤ} {p E : C ⟶ C} (S : LTheory.KarSplitting p E)

private def karHtpy : Homotopy S.e ((CategoryTheory.CategoryStruct.comp S.ι S.r)) :=
  LTheory.karHomotopy S.ιr.symm (p := S.e) (q := S.e) (by simp) (by simp)

lemma karHtpy_left (i j : ℤ) : (CategoryTheory.CategoryStruct.comp (S.e.f i) (S.karHtpy.hom i j)) = S.karHtpy.hom i j := by
  simp [karHtpy, ← comp_f_assoc]

lemma karHtpy_right (i j : ℤ) : (CategoryTheory.CategoryStruct.comp (S.karHtpy.hom i j) (S.e.f j)) = S.karHtpy.hom i j := by
  simp [karHtpy, ← comp_f]

lemma ιr_f_eq_zero {k : ℤ} (hk : p.f k = 0) : ((CategoryTheory.CategoryStruct.comp S.ι S.r)).f k = 0 := by
  rw [comp_f, ← S.ι_p, comp_f, hk, comp_zero, zero_comp]

private def truncBelow (lo : ℤ) (hp : ∀ k < lo, p.f k = 0) : LTheory.KarSplitting p E :=
  S.restrict (LTheory.truncIdem S.karHtpy (· < lo))
    (truncIdem_lower_idem S.e_idem S.karHtpy_left S.karHtpy_right
      fun k hk ↦ S.ιr_f_eq_zero (hp k hk))
    (truncIdem_comp S.e_idem S.karHtpy_right)
    (truncHomotopy _ _)

private def truncAbove (hi : ℤ) (hp : ∀ k, hi < k → p.f k = 0) : LTheory.KarSplitting p E :=
  S.restrict (LTheory.truncIdem S.karHtpy (hi ≤ ·))
    (truncIdem_upper_idem S.e_idem S.karHtpy_left S.karHtpy_right
      fun k hk ↦ S.ιr_f_eq_zero (hp k hk))
    (truncIdem_comp S.e_idem S.karHtpy_right)
    (truncHomotopy _ _)

lemma truncBelow_e_f_eq_zero {lo : ℤ} (hp : ∀ k < lo, p.f k = 0) {k : ℤ} (hk : k < lo) :
    (S.truncBelow lo hp).e.f k = 0 :=
  truncIdem_lower_f_eq_zero (fun k hk ↦ S.ιr_f_eq_zero (hp k hk)) hk

lemma truncAbove_e_f_eq_zero {hi : ℤ} (hp : ∀ k, hi < k → p.f k = 0) {k : ℤ} (hk : hi < k) :
    (S.truncAbove hi hp).e.f k = 0 :=
  truncIdem_upper_f_eq_zero (fun k hk ↦ S.ιr_f_eq_zero (hp k hk)) hk

lemma truncAbove_e_f_eq_zero_of {hi : ℤ} (hp : ∀ k, hi < k → p.f k = 0) {k : ℤ}
    (hk : S.e.f k = 0) : (S.truncAbove hi hp).e.f k = 0 := by
  change (LTheory.truncIdem S.karHtpy (hi ≤ ·)).f k = 0
  rw [← truncIdem_comp S.e_idem S.karHtpy_right, comp_f, hk, comp_zero]

private def truncate {lo hi : ℤ} (hp : LTheory.SupportedIn p lo hi) : LTheory.KarSplitting p E :=
  (S.truncBelow lo fun k hk ↦ hp k (.inl hk)).truncAbove hi fun k hk ↦ hp k (.inr hk)

lemma supportedIn_truncate {lo hi : ℤ} (hp : LTheory.SupportedIn p lo hi) :
    LTheory.SupportedIn (S.truncate hp).e lo hi := by
  intro k hk
  rcases hk with hk | hk
  · exact truncAbove_e_f_eq_zero_of _ _ (truncBelow_e_f_eq_zero _ _ hk)
  · exact truncAbove_e_f_eq_zero _ _ hk

theorem exists_splitting [HasBinaryBiproducts V] (hp : (CategoryTheory.CategoryStruct.comp p p) = p) (hE : (CategoryTheory.CategoryStruct.comp p (CategoryTheory.CategoryStruct.comp E p)) = E)
    (idem : Homotopy ((CategoryTheory.CategoryStruct.comp E E)) E) {lo hi : ℤ} (hsupp : LTheory.SupportedIn p lo hi) :
    ∃ S : LTheory.KarSplitting p E, LTheory.SupportedIn S.e lo hi := by
  have hpE : (CategoryTheory.CategoryStruct.comp p E) = E := by rw [← hE, reassoc_of% hp]
  have hEp : (CategoryTheory.CategoryStruct.comp E p) = E := by rw [← hE]; simp [hp]
  let H := LTheory.karHomotopy idem (p := p) (q := p) (by simp [reassoc_of% hpE, hEp]) hE
  have hH : ∀ i j, (i < lo ∨ lo + ((hi - lo + 1).toNat : ℕ) ≤ i) → H.hom i j = 0 := by
    intro i j hij
    have h := Int.self_le_toNat (hi - lo + 1)
    have : p.f i = 0 := hsupp i (by omega)
    simp [H, this]
  obtain ⟨X', ε, hε, -, φ, hφ⟩ := HomotopyIdempotent.strictifiable_of_support _ C E H lo hH
  obtain ⟨f, hf⟩ := (HomotopyCategory.quotient V (ComplexShape.down ℤ)).map_surjective φ.hom
  obtain ⟨g, hg⟩ := (HomotopyCategory.quotient V (ComplexShape.down ℤ)).map_surjective φ.inv
  have hεε : (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ε) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ε)) = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ε := by rw [← Functor.map_comp, hε]
  have hεf : (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ε) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map f)) = (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map f) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map E)) := by rw [hf, hφ]
  have hgε : (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map g) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ε)) = (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map E) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map g)) := by
    rw [hg, ← cancel_epi φ.hom, φ.hom_inv_id_assoc, ← reassoc_of% hφ, φ.hom_inv_id, comp_id]
  have hfg : (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map f) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map g)) = 𝟙 _ := by rw [hf, hg, φ.hom_inv_id]
  have hgf : (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map g) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map f)) = 𝟙 _ := by rw [hf, hg, φ.inv_hom_id]
  have hEp' : (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map E) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map p)) = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map E := by rw [← Functor.map_comp, hEp]
  have hpE' : (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map p) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map E)) = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map E := by rw [← Functor.map_comp, hpE]
  have hι : (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp ε (CategoryTheory.CategoryStruct.comp f p))) = (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ε) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map f)) := by
    rw [Functor.map_comp, Functor.map_comp, reassoc_of% hεf, hEp', hεf]
  have hr : (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp p (CategoryTheory.CategoryStruct.comp g ε))) = (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map g) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ε)) := by
    rw [Functor.map_comp, Functor.map_comp, hgε, reassoc_of% hpE']
  let S₀ : LTheory.KarSplitting p E :=
    { D := X'
      e := ε
      e_idem := hε
      ι := (CategoryTheory.CategoryStruct.comp ε (CategoryTheory.CategoryStruct.comp f p))
      r := (CategoryTheory.CategoryStruct.comp p (CategoryTheory.CategoryStruct.comp g ε))
      e_ι := by rw [reassoc_of% hε]
      ι_p := by simp [hp]
      p_r := by rw [reassoc_of% hp]
      r_e := by simp [hε]
      ιr := HomotopyCategory.homotopyOfEq _ _ (by
        rw [Functor.map_comp, hι, hr, assoc, reassoc_of% hfg, hεε])
      rι := HomotopyCategory.homotopyOfEq _ _ (by
        rw [Functor.map_comp, hι, hr, assoc, reassoc_of% hεε, hεf, reassoc_of% hgf]) }
  exact ⟨S₀.truncate hsupp, S₀.supportedIn_truncate hsupp⟩

end KarSplitting

theorem bs01 : BS01 := by
  intro A C lo hi hC e he
  obtain ⟨S, hS⟩ := LTheory.KarSplitting.exists_splitting (p := 𝟙 C) (by simp) (by simp) he
    (lo := lo) (hi := hi) fun r hr ↦ (hC r hr).eq_of_src _ _
  exact ⟨S.D, S.e, lo, hi, S.ι, S.r, S.e_idem, hS, S.e_ι, S.r_e, ⟨S.rι⟩, ⟨S.ιr⟩⟩

variable (J N) in

protected structure HomotopyProjector (W : LTheory.SymPoincare J N) where
  
  E : W.C ⟶ W.C
  E_kar : (CategoryTheory.CategoryStruct.comp W.p (CategoryTheory.CategoryStruct.comp E W.p)) = E
  
  idem : Homotopy ((CategoryTheory.CategoryStruct.comp E E)) E
  
  adj : Homotopy ((CategoryTheory.CategoryStruct.comp W.φ E)) ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N E) W.φ))

namespace HomotopyProjector

variable {W : LTheory.SymPoincare J N} (π : LTheory.HomotopyProjector J N W)

private def scale (q : LTheory.CentralUnit J) : LTheory.HomotopyProjector J N (W.scale q) where
  E := π.E
  E_kar := π.E_kar
  idem := π.idem
  adj := LTheory.homotopyCongr (π.adj.compRight (q.chain W.C)) (by simp [q.chain_comp]) (by simp)

@[simp] lemma scale_adj.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W) (q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J), Eq.{_lu1 + 1} (HSFormal.LTheory.HomotopyProjector.adj.{_lu0, _lu1} (HSFormal.LTheory.HomotopyProjector.scale.{_lu0, _lu1} π q)) (HSFormal.LTheory.homotopyCongr.{_lu1, _lu0, 0} (Homotopy.compRight.{_lu1, _lu0, 0} (HSFormal.LTheory.HomotopyProjector.adj.{_lu0, _lu1} π) (HSFormal.LTheory.CentralUnit.chain.{_lu0, _lu1} q (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} W))) (HSFormal.LTheory.HomotopyProjector.scale._proof_1.{_lu1, _lu0} π q) (HSFormal.LTheory.HomotopyProjector.scale._proof_2.{_lu1, _lu0} π q)) := by intros; rfl
@[simp] lemma scale_idem.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W) (q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J), Eq.{_lu1 + 1} (HSFormal.LTheory.HomotopyProjector.idem.{_lu0, _lu1} (HSFormal.LTheory.HomotopyProjector.scale.{_lu0, _lu1} π q)) (HSFormal.LTheory.HomotopyProjector.idem.{_lu0, _lu1} π) := by intros; rfl
protected def map {V' : Type*} [Category V'] [Preadditive V'] {J' : Compression.StrictInvolution V'}
    (Φ : LTheory.InvFunctor J J') : LTheory.HomotopyProjector J' N (W.map Φ) where
  E := Φ.mapH π.E
  E_kar := by simp only [LTheory.SymPoincare.map_p, ← Functor.map_comp, π.E_kar]
  idem := LTheory.homotopyCongr (Φ.F.mapHomotopy π.idem) (Functor.map_comp _ _ _) rfl
  adj := LTheory.homotopyCongr ((Φ.F.mapHomotopy π.adj).compLeft (Φ.mapDualIso N W.C).inv)
    (by rw [LTheory.SymPoincare.map_φ, Φ.mapDual_eq, Functor.map_comp]; simp)
    (by rw [LTheory.SymPoincare.map_φ, Φ.mapDual_eq, Φ.dualHom_mapH, Functor.map_comp]; simp)

@[simp] lemma map_E.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu2} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu2, _lu0} J N} (π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu2} J N W) {V' : Type _lu1} [CategoryTheory.Category.{_lu3, _lu1} V'] [CategoryTheory.Preadditive.{_lu3, _lu1} V'] {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu3} V'} (Φ : HSFormal.LTheory.InvFunctor.{_lu2, _lu3, _lu0, _lu1} J J'), Eq.{_lu3 + 1} (HSFormal.LTheory.HomotopyProjector.E.{_lu1, _lu3} (HSFormal.LTheory.HomotopyProjector.map.{_lu0, _lu1, _lu2, _lu3} π Φ)) (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Φ (HSFormal.LTheory.HomotopyProjector.E.{_lu0, _lu2} π)) := by intros; rfl
@[simp] lemma map_adj.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu2} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu2, _lu0} J N} (π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu2} J N W) {V' : Type _lu1} [CategoryTheory.Category.{_lu3, _lu1} V'] [CategoryTheory.Preadditive.{_lu3, _lu1} V'] {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu3} V'} (Φ : HSFormal.LTheory.InvFunctor.{_lu2, _lu3, _lu0, _lu1} J J'), Eq.{_lu3 + 1} (HSFormal.LTheory.HomotopyProjector.adj.{_lu1, _lu3} (HSFormal.LTheory.HomotopyProjector.map.{_lu0, _lu1, _lu2, _lu3} π Φ)) (HSFormal.LTheory.homotopyCongr.{_lu3, _lu1, 0} (Homotopy.compLeft.{_lu3, _lu1, 0} (CategoryTheory.Functor.mapHomotopy.{_lu2, _lu0, 0, _lu3, _lu1} (HSFormal.LTheory.InvFunctor.F.{_lu2, _lu3, _lu0, _lu1} Φ) (HSFormal.LTheory.HomotopyProjector.adj.{_lu0, _lu2} π)) (CategoryTheory.Iso.inv.{_lu3, max _lu1 _lu3} (HSFormal.LTheory.InvFunctor.mapDualIso.{_lu2, _lu3, _lu0, _lu1} N Φ (HSFormal.LTheory.SymPoincare.C.{_lu2, _lu0} W)))) (HSFormal.LTheory.HomotopyProjector.map._proof_4.{_lu3, _lu1, _lu2, _lu0} π Φ) (HSFormal.LTheory.HomotopyProjector.map._proof_5.{_lu3, _lu1, _lu2, _lu0} π Φ)) := by intros; rfl
@[simp] lemma map_idem.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu2} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu2, _lu0} J N} (π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu2} J N W) {V' : Type _lu1} [CategoryTheory.Category.{_lu3, _lu1} V'] [CategoryTheory.Preadditive.{_lu3, _lu1} V'] {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu3} V'} (Φ : HSFormal.LTheory.InvFunctor.{_lu2, _lu3, _lu0, _lu1} J J'), Eq.{_lu3 + 1} (HSFormal.LTheory.HomotopyProjector.idem.{_lu1, _lu3} (HSFormal.LTheory.HomotopyProjector.map.{_lu0, _lu1, _lu2, _lu3} π Φ)) (HSFormal.LTheory.homotopyCongr.{_lu3, _lu1, 0} (CategoryTheory.Functor.mapHomotopy.{_lu2, _lu0, 0, _lu3, _lu1} (HSFormal.LTheory.InvFunctor.F.{_lu2, _lu3, _lu0, _lu1} Φ) (HSFormal.LTheory.HomotopyProjector.idem.{_lu0, _lu2} π)) (HSFormal.LTheory.HomotopyProjector.map._proof_2.{_lu3, _lu1, _lu2, _lu0} π Φ) (HSFormal.LTheory.HomotopyProjector.map._proof_3.{_lu3, _lu1, _lu2, _lu0} π Φ)) := by intros; rfl
theorem exists_splitting [HasBinaryBiproducts V] :
    ∃ S : LTheory.KarSplitting W.p π.E, LTheory.SupportedIn S.e 0 N :=
  LTheory.KarSplitting.exists_splitting W.p_idem π.E_kar π.idem W.support

end HomotopyProjector

protected abbrev HomotopySplitting {W : LTheory.SymPoincare J N} (π : LTheory.HomotopyProjector J N W) :=
  LTheory.KarSplitting W.p π.E

namespace HomotopySplitting

variable {W : LTheory.SymPoincare J N} {π : LTheory.HomotopyProjector J N W} (S : LTheory.HomotopySplitting π)

private abbrev rawCorner (hS : LTheory.SupportedIn S.e 0 N) : LTheory.SymPoincare J N where
  C := S.D
  p := S.e
  p_idem := S.e_idem
  support := hS
  φ := (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N S.r) (CategoryTheory.CategoryStruct.comp W.φ S.r))
  φ_kar := by simp only [assoc, S.r_e, dualHom_comp_dualHom_assoc]
  symm := W.symm.conj S.r
  poincare := by
    obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := W.poincare
    have hΦ := HomotopyCategory.eq_of_homotopy _ _ π.adj
    have h₁ := HomotopyCategory.eq_of_homotopy _ _ H₁
    have h₂ := HomotopyCategory.eq_of_homotopy _ _ H₂
    simp only [Functor.map_comp, kmap_dualHom] at hΦ h₁ h₂
    have hιp : (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map S.ι) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map W.p)) = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map S.ι := by rw [← Functor.map_comp, S.ι_p]
    refine ⟨(CategoryTheory.CategoryStruct.comp S.ι (CategoryTheory.CategoryStruct.comp ψ (Compression.dualHom J N S.ι))), ?_, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩,
      ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
    · simp only [assoc, S.e_ι_assoc, dualHom_comp_dualHom, S.e_ι]
    · simp only [Functor.map_comp, kmap_dualHom]
      exact CornerAlgebra.inv_comp_form (𝔻 := GraphCorner.homotopyDual J N) h₁ hΦ hιp
        S.kmap_rι S.kmap_ιr S.kmap_e_idem
    · simp only [Functor.map_comp, kmap_dualHom]
      exact CornerAlgebra.form_comp_inv (𝔻 := GraphCorner.homotopyDual J N) h₂ hΦ hιp
        S.kmap_rι S.kmap_ιr S.kmap_e_idem

@[simp] lemma rawCorner_C.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} (S : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.rawCorner.{_lu0, _lu1} S hS)) (HSFormal.LTheory.KarSplitting.D.{_lu0, _lu1} S) := by intros; rfl
@[simp] lemma rawCorner_p.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} (S : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.rawCorner.{_lu0, _lu1} S hS)) (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) := by intros; rfl
@[simp] lemma rawCorner_φ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} (S : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.rawCorner.{_lu0, _lu1} S hS)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} W) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S))) := by intros; rfl
protected abbrev corner (q : LTheory.CentralUnit J) (hS : LTheory.SupportedIn S.e 0 N) : LTheory.SymPoincare J N :=
  rawCorner (π := π.scale q.symm) S hS

lemma corner_φ (q : LTheory.CentralUnit J) (hS : LTheory.SupportedIn S.e 0 N) :
    (S.corner q hS).φ = (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N S.r) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp W.φ (q.symm.chain W.C))) S.r)) := rfl

private def rawCornerIsometry (S' : LTheory.HomotopySplitting π) (hS : LTheory.SupportedIn S.e 0 N)
    (hS' : LTheory.SupportedIn S'.e 0 N) :
    LTheory.SymPoincare.HomotopyIsometry (S.rawCorner hS) (S'.rawCorner hS') where
  f := (CategoryTheory.CategoryStruct.comp S.ι S'.r)
  g := (CategoryTheory.CategoryStruct.comp S'.ι S.r)
  f_kar := by simp
  g_kar := by simp
  fg := HomotopyCategory.homotopyOfEq _ _ (by
    simp only [rawCorner_p, Functor.map_comp, assoc]
    erw [reassoc_of% S'.kmap_rι, ← reassoc_of% S.kmap_rι, reassoc_of% S.kmap_ιr, S.kmap_ιr,
      S.kmap_e_idem])
  gf := HomotopyCategory.homotopyOfEq _ _ (by
    simp only [rawCorner_p, Functor.map_comp, assoc]
    erw [reassoc_of% S.kmap_rι, ← reassoc_of% S'.kmap_rι, reassoc_of% S'.kmap_ιr, S'.kmap_ιr,
      S'.kmap_e_idem])
  conj := HomotopyCategory.homotopyOfEq _ _ (by
    simp only [rawCorner_φ, Functor.map_comp, kmap_dualHom]
    exact CornerAlgebra.form_conj_splitting (𝔻 := GraphCorner.homotopyDual J N) S.kmap_rι
      S'.kmap_rι S'.kmap_ιr (by rw [← Functor.map_comp, S'.r_e]))

@[simp] lemma rawCornerIsometry_conj.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} (S S' : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N) (hS' : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S') 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.rawCornerIsometry.{_lu0, _lu1} S S' hS hS')) (HomotopyCategory.homotopyOfEq.{_lu1, _lu0, 0} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S'))) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.rawCorner.{_lu0, _lu1} S hS)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S')))) (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.rawCorner.{_lu0, _lu1} S' hS')) (HSFormal.LTheory.HomotopySplitting.rawCornerIsometry._proof_5.{_lu1, _lu0} S S' hS hS')) := by intros; rfl
@[simp] lemma rawCornerIsometry_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} (S S' : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N) (hS' : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S') 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.rawCornerIsometry.{_lu0, _lu1} S S' hS hS')) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S')) := by intros; rfl
@[simp] lemma rawCornerIsometry_fg.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} (S S' : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N) (hS' : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S') 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.rawCornerIsometry.{_lu0, _lu1} S S' hS hS')) (HomotopyCategory.homotopyOfEq.{_lu1, _lu0, 0} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S')) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S') (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S))) (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.rawCorner.{_lu0, _lu1} S hS)) (HSFormal.LTheory.HomotopySplitting.rawCornerIsometry._proof_3.{_lu1, _lu0} S S' hS hS')) := by intros; rfl
@[simp] lemma rawCornerIsometry_g.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} (S S' : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N) (hS' : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S') 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.rawCornerIsometry.{_lu0, _lu1} S S' hS hS')) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S') (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S)) := by intros; rfl
@[simp] lemma rawCornerIsometry_gf.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} (S S' : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N) (hS' : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S') 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.rawCornerIsometry.{_lu0, _lu1} S S' hS hS')) (HomotopyCategory.homotopyOfEq.{_lu1, _lu0, 0} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S') (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S'))) (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.rawCorner.{_lu0, _lu1} S' hS')) (HSFormal.LTheory.HomotopySplitting.rawCornerIsometry._proof_4.{_lu1, _lu0} S S' hS hS')) := by intros; rfl
private def cornerIsometry (S' : LTheory.HomotopySplitting π) (q : LTheory.CentralUnit J) (hS : LTheory.SupportedIn S.e 0 N)
    (hS' : LTheory.SupportedIn S'.e 0 N) :
    LTheory.SymPoincare.HomotopyIsometry (S.corner q hS) (S'.corner q hS') :=
  rawCornerIsometry (π := π.scale q.symm) S S' hS hS'

theorem corner_map {V' : Type*} [Category V'] [Preadditive V'] {J' : Compression.StrictInvolution V'}
    (Φ : LTheory.InvFunctor J J') (q : LTheory.CentralUnit J) (q' : LTheory.CentralUnit J')
    (hq : ∀ X, Φ.F.map (q.inv X) = q'.inv (Φ.F.obj X)) (hS : LTheory.SupportedIn S.e 0 N) :
    (S.corner q hS).map Φ =
      LTheory.HomotopySplitting.corner (π := π.map Φ) (S.map Φ) q' (hS.map Φ) := by
  simp only [LTheory.SymPoincare.map, rawCorner, LTheory.KarSplitting.map]
  congr 1
  ext r
  change Φ.F.map ((CategoryTheory.CategoryStruct.comp (J.star (S.r.f (N - r))) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (W.φ.f r) (q.inv (W.C.X r)))) (S.r.f r)))) =
    (CategoryTheory.CategoryStruct.comp (J'.star (Φ.F.map (S.r.f (N - r)))) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (Φ.F.map (W.φ.f r)) (q'.inv (Φ.F.obj (W.C.X r))))) (Φ.F.map (S.r.f r))))
  simp only [Functor.map_comp, Φ.map_star, hq]

theorem corner_transport {W' : LTheory.SymPoincare J N} {π' : LTheory.HomotopyProjector J N W'} (θ : W.C ≅ W'.C)
    (hp : (CategoryTheory.CategoryStruct.comp θ.hom W'.p) = (CategoryTheory.CategoryStruct.comp W.p θ.hom)) (hE : π'.E = (CategoryTheory.CategoryStruct.comp θ.inv (CategoryTheory.CategoryStruct.comp π.E θ.hom)))
    (hφ : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N θ.hom) (CategoryTheory.CategoryStruct.comp W.φ θ.hom)) = W'.φ) (q : LTheory.CentralUnit J)
    (hS : LTheory.SupportedIn S.e 0 N) :
    LTheory.HomotopySplitting.corner (π := π') (S.transport θ hp hE) q hS = S.corner q hS := by
  simp only [rawCorner, LTheory.KarSplitting.transport, LTheory.SymPoincare.mk.injEq, heq_eq_eq, true_and,
    LTheory.SymPoincare.scale_φ, ← hφ]
  erw [dualHom_comp]
  simp only [assoc]
  rw [q.symm.chain_comp_assoc θ.inv, θ.hom_inv_id_assoc, dualHom_comp_dualHom_assoc θ.hom θ.inv,
    θ.hom_inv_id, dualHom_id, id_comp]

end HomotopySplitting

variable (J N) in

protected structure RowColumn {W : LTheory.SymPoincare J N} (π : LTheory.HomotopyProjector J N W) (P : LTheory.SymPoincare J N)
    (q : LTheory.CentralUnit J) where
  u : W.C ⟶ P.C
  v : P.C ⟶ W.C
  u_kar : (CategoryTheory.CategoryStruct.comp W.p (CategoryTheory.CategoryStruct.comp u P.p)) = u
  v_kar : (CategoryTheory.CategoryStruct.comp P.p (CategoryTheory.CategoryStruct.comp v W.p)) = v
  
  uv : Homotopy ((CategoryTheory.CategoryStruct.comp v u)) P.p
  
  vu : Homotopy ((CategoryTheory.CategoryStruct.comp u v)) π.E
  
  uE : Homotopy ((CategoryTheory.CategoryStruct.comp π.E u)) u
  
  conj : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N u) (CategoryTheory.CategoryStruct.comp W.φ u))) ((CategoryTheory.CategoryStruct.comp P.φ (q.chain P.C)))

namespace RowColumn

variable {W P : LTheory.SymPoincare J N} {π : LTheory.HomotopyProjector J N W} {q : LTheory.CentralUnit J}
  (R : LTheory.RowColumn J N π P q)

@[simp]
lemma u_comp_p : (CategoryTheory.CategoryStruct.comp R.u P.p) = R.u := by rw [← R.u_kar]; simp

@[simp]
lemma p_comp_v : (CategoryTheory.CategoryStruct.comp P.p R.v) = R.v := by rw [← R.v_kar]; simp

@[simp] lemma p_comp_v_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} {q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J} (R : HSFormal.LTheory.RowColumn.{_lu0, _lu1} J N π P q) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} W) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} P) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RowColumn.v.{_lu0, _lu1} R) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RowColumn.v.{_lu0, _lu1} R) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.RowColumn.p_comp_v.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
protected def lemma_5_2 (S : LTheory.HomotopySplitting π) (hS : LTheory.SupportedIn S.e 0 N) :
    LTheory.SymPoincare.HomotopyIsometry (S.corner q hS) P where
  f := (CategoryTheory.CategoryStruct.comp S.ι R.u)
  g := (CategoryTheory.CategoryStruct.comp R.v S.r)
  f_kar := by simp
  g_kar := by simp
  fg := HomotopyCategory.homotopyOfEq _ _ (by
    have h := HomotopyCategory.eq_of_homotopy _ _ R.vu
    rw [Functor.map_comp] at h
    simp only [LTheory.HomotopySplitting.rawCorner_p, Functor.map_comp, assoc]
    erw [reassoc_of% h, ← reassoc_of% S.kmap_rι, reassoc_of% S.kmap_ιr, S.kmap_ιr, S.kmap_e_idem])
  gf := HomotopyCategory.homotopyOfEq _ _ (by
    have h₁ := HomotopyCategory.eq_of_homotopy _ _ R.uE
    have h₂ := HomotopyCategory.eq_of_homotopy _ _ R.uv
    rw [Functor.map_comp] at h₁ h₂
    simp only [Functor.map_comp, assoc]
    erw [reassoc_of% S.kmap_rι, h₁, h₂])
  conj := HomotopyCategory.homotopyOfEq _ _ (by
    have h₁ := HomotopyCategory.eq_of_homotopy _ _ R.uE
    have h₂ := HomotopyCategory.eq_of_homotopy _ _ R.conj
    rw [Functor.map_comp] at h₁
    have h₃ : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N R.u) (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp W.φ (q.symm.chain W.C))) R.u)) =
        (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N R.u) (CategoryTheory.CategoryStruct.comp W.φ R.u))) (q.symm.chain P.C)) := by
      simp [q.symm.chain_comp]
    replace h₂ := congrArg ((fun _x => CategoryTheory.CategoryStruct.comp _x ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (q.symm.chain P.C)))) h₂
    simp only [← Functor.map_comp, ← h₃, assoc, LTheory.CentralUnit.chain_symm_chain, comp_id] at h₂
    simp only [LTheory.HomotopySplitting.corner_φ, Functor.map_comp, kmap_dualHom] at h₂ ⊢
    exact CornerAlgebra.form_conj_row (𝔻 := GraphCorner.homotopyDual J N) S.kmap_rι h₁
      (by erw [assoc]; exact h₂))

@[simp] lemma lemma_5_2_conj.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} {q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J} (R : HSFormal.LTheory.RowColumn.{_lu0, _lu1} J N π P q) (S : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu1, _lu0} (HSFormal.LTheory.RowColumn.lemma_5_2.{_lu0, _lu1} R S hS)) (HomotopyCategory.homotopyOfEq.{_lu1, _lu0, 0} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S) (HSFormal.LTheory.RowColumn.u.{_lu0, _lu1} R))) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.corner.{_lu0, _lu1} S q hS)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S) (HSFormal.LTheory.RowColumn.u.{_lu0, _lu1} R)))) (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} P) (HSFormal.LTheory.RowColumn.lemma_5_2._proof_5.{_lu1, _lu0} R S hS)) := by intros; rfl
@[simp] lemma lemma_5_2_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} {q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J} (R : HSFormal.LTheory.RowColumn.{_lu0, _lu1} J N π P q) (S : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu1, _lu0} (HSFormal.LTheory.RowColumn.lemma_5_2.{_lu0, _lu1} R S hS)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S) (HSFormal.LTheory.RowColumn.u.{_lu0, _lu1} R)) := by intros; rfl
@[simp] lemma lemma_5_2_fg.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} {q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J} (R : HSFormal.LTheory.RowColumn.{_lu0, _lu1} J N π P q) (S : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu1, _lu0} (HSFormal.LTheory.RowColumn.lemma_5_2.{_lu0, _lu1} R S hS)) (HomotopyCategory.homotopyOfEq.{_lu1, _lu0, 0} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S) (HSFormal.LTheory.RowColumn.u.{_lu0, _lu1} R)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RowColumn.v.{_lu0, _lu1} R) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S))) (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} (HSFormal.LTheory.HomotopySplitting.corner.{_lu0, _lu1} S q hS)) (HSFormal.LTheory.RowColumn.lemma_5_2._proof_3.{_lu1, _lu0} R S hS)) := by intros; rfl
@[simp] lemma lemma_5_2_g.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} {q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J} (R : HSFormal.LTheory.RowColumn.{_lu0, _lu1} J N π P q) (S : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu1, _lu0} (HSFormal.LTheory.RowColumn.lemma_5_2.{_lu0, _lu1} R S hS)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RowColumn.v.{_lu0, _lu1} R) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S)) := by intros; rfl
@[simp] lemma lemma_5_2_gf.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {W P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {π : HSFormal.LTheory.HomotopyProjector.{_lu0, _lu1} J N W} {q : HSFormal.LTheory.CentralUnit.{_lu0, _lu1} J} (R : HSFormal.LTheory.RowColumn.{_lu0, _lu1} J N π P q) (S : HSFormal.LTheory.HomotopySplitting.{_lu0, _lu1} π) (hS : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.KarSplitting.e.{_lu0, _lu1} S) 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu1, _lu0} (HSFormal.LTheory.RowColumn.lemma_5_2.{_lu0, _lu1} R S hS)) (HomotopyCategory.homotopyOfEq.{_lu1, _lu0, 0} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RowColumn.v.{_lu0, _lu1} R) (HSFormal.LTheory.KarSplitting.r.{_lu0, _lu1} S)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarSplitting.ι.{_lu0, _lu1} S) (HSFormal.LTheory.RowColumn.u.{_lu0, _lu1} R))) (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} P) (HSFormal.LTheory.RowColumn.lemma_5_2._proof_4.{_lu1, _lu0} R S hS)) := by intros; rfl
include R in
theorem isometric (S : LTheory.HomotopySplitting π) (hS : LTheory.SupportedIn S.e 0 N) :
    LTheory.SymPoincare.Isometric (S.corner q hS) P :=
  ⟨R.lemma_5_2 S hS⟩

end RowColumn

section Graph

open GraphCorner (sheetwise graphIdem graphRow graphCol graphForm chainDual order order_ne_zero)

variable {G : Type}

section Fintype

variable [Fintype G] {X : ChainComplex V ℤ} [HasBiproduct fun _ : G ↦ X]

lemma kmap_ext_to_graph {Y : ChainComplex V ℤ} {f f' : Y ⟶ ⨁ fun _ : G ↦ X}
    (h : ∀ a, (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp f (biproduct.π (fun _ : G ↦ X) a))) =
      (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp f' (biproduct.π (fun _ : G ↦ X) a)))) :
    (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map f = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map f' := by
  have e (f : Y ⟶ ⨁ fun _ : G ↦ X) :
      f = ∑ a, (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp f (biproduct.π (fun _ : G ↦ X) a))) (biproduct.ι (fun _ : G ↦ X) a)) := by
    simp only [assoc, ← comp_sum, biproduct.total, comp_id]
  have h' a := by simpa only [Functor.map_comp] using h a
  rw [e f, e f']
  simp only [Functor.map_sum, Functor.map_comp, h']

lemma kmap_ext_from_graph {Y : ChainComplex V ℤ} {f f' : (⨁ fun _ : G ↦ X) ⟶ Y}
    (h : ∀ b, (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp (biproduct.ι (fun _ : G ↦ X) b) f)) =
      (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp (biproduct.ι (fun _ : G ↦ X) b) f'))) :
    (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map f = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map f' := by
  have e (f : (⨁ fun _ : G ↦ X) ⟶ Y) :
      f = ∑ b, (CategoryTheory.CategoryStruct.comp (biproduct.π (fun _ : G ↦ X) b) (CategoryTheory.CategoryStruct.comp (biproduct.ι (fun _ : G ↦ X) b) f)) := by
    simp only [← assoc, ← sum_comp, biproduct.total, id_comp]
  have h' b := by simpa only [Functor.map_comp] using h b
  rw [e f, e f']
  simp only [Functor.map_sum, Functor.map_comp, h']

lemma kmap_ext_from_dualGraph {Y : ChainComplex V ℤ}
    {f f' : Compression.dualComplex J N (⨁ fun _ : G ↦ X) ⟶ Y}
    (h : ∀ b, (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (biproduct.π (fun _ : G ↦ X) b)) f)) =
      (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (biproduct.π (fun _ : G ↦ X) b)) f'))) :
    (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map f = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map f' := by
  have e (f : Compression.dualComplex J N (⨁ fun _ : G ↦ X) ⟶ Y) :
      f = ∑ b, (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (biproduct.ι (fun _ : G ↦ X) b)) (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (biproduct.π (fun _ : G ↦ X) b)) f)) := by
    simp only [← assoc, ← sum_comp, dualHom_comp_dualHom, ← dualHom_sum, biproduct.total,
      dualHom_id, id_comp]
  have h' b := by simpa only [Functor.map_comp] using h b
  rw [e f, e f']
  simp only [Functor.map_sum, Functor.map_comp, h']

lemma graphForm_eq (φ : Compression.dualComplex J N X ⟶ X) :
    GraphCorner.graphForm (G := G) (GraphCorner.chainDual J N) φ =
      ∑ g, (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (biproduct.ι (fun _ : G ↦ X) g)) (CategoryTheory.CategoryStruct.comp φ (biproduct.ι (fun _ : G ↦ X) g))) := rfl

lemma dualHom_π_graphForm (φ : Compression.dualComplex J N X ⟶ X) (b : G) :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (biproduct.π (fun _ : G ↦ X) b)) (GraphCorner.graphForm (GraphCorner.chainDual J N) φ)) =
      (CategoryTheory.CategoryStruct.comp φ (biproduct.ι (fun _ : G ↦ X) b)) :=
  GraphCorner.dualMap_π_graphForm (GraphCorner.chainDual J N) φ b

lemma dualHom_π_graphForm_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Fintype.{0} G] {X : ChainComplex.{_lu1, _lu0, 0} V ℤ} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => X] (φ : Quiver.Hom.{_lu1, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu0, _lu1} J N X) X) (b : G) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.GraphCorner.graph.{max _lu1 _lu0, _lu1} G X) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (CategoryTheory.Limits.biproduct.π.{0, _lu1, max _lu0 _lu1} (fun (x : G) => X) b)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.GraphCorner.graphForm.{max _lu1 _lu0, _lu1} (HSFormal.GraphCorner.chainDual.{_lu0, _lu1} J N) φ) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} φ (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Limits.biproduct.ι.{0, _lu1, max _lu0 _lu1} (fun (x : G) => X) b) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.dualHom_π_graphForm.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma graphForm_π_eq (φ : Compression.dualComplex J N X ⟶ X) (a : G) :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.graphForm (GraphCorner.chainDual J N) φ) (biproduct.π (fun _ : G ↦ X) a)) =
      (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (biproduct.ι (fun _ : G ↦ X) a)) φ) :=
  GraphCorner.graphForm_π (GraphCorner.chainDual J N) φ a

lemma graphForm_π_eq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Fintype.{0} G] {X : ChainComplex.{_lu1, _lu0, 0} V ℤ} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => X] (φ : Quiver.Hom.{_lu1, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu0, _lu1} J N X) X) (a : G) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} X Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.GraphCorner.graphForm.{max _lu1 _lu0, _lu1} (HSFormal.GraphCorner.chainDual.{_lu0, _lu1} J N) φ) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Limits.biproduct.π.{0, _lu1, max _lu0 _lu1} (fun (x : G) => X) a) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (CategoryTheory.Limits.biproduct.ι.{0, _lu1, max _lu0 _lu1} (fun (x : G) => X) a)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} φ h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.graphForm_π_eq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sheetwise_eq_sum (f : X ⟶ X) :
    GraphCorner.sheetwise (G := G) f =
      ∑ b, (CategoryTheory.CategoryStruct.comp (biproduct.π (fun _ : G ↦ X) b) (CategoryTheory.CategoryStruct.comp f (biproduct.ι (fun _ : G ↦ X) b))) := by
  rw [← id_comp (GraphCorner.sheetwise f), ← biproduct.total, sum_comp]
  simp [GraphCorner.sheetwise]

variable (G) in

private abbrev graphPoincare (P : LTheory.SymPoincare J N) [HasBiproduct fun _ : G ↦ P.C] : LTheory.SymPoincare J N where
  C := ⨁ fun _ : G ↦ P.C
  p := GraphCorner.sheetwise P.p
  p_idem := biproduct.hom_ext' _ _ fun b ↦ biproduct.hom_ext _ _ fun a ↦ by simp [GraphCorner.sheetwise]
  support r hr := by
    rw [sheetwise_eq_sum]
    change Hom.fAddMonoidHom r _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Hom.fAddMonoidHom_apply, comp_f, comp_f, P.support r hr, zero_comp, comp_zero]
  φ := GraphCorner.graphForm (GraphCorner.chainDual J N) P.φ
  φ_kar := by
    rw [graphForm_eq]
    simp only [comp_sum, sum_comp, assoc, GraphCorner.sheetwise, biproduct.ι_map, dualHom_comp_dualHom_assoc]
    simp only [dualHom_comp, assoc, P.dualHom_p_comp_φ_assoc, P.φ_comp_p_assoc]
  symm := by
    rw [graphForm_eq]
    exact LTheory.IsStrictSymm.sum _ fun g _ ↦ P.symm.conj _
  poincare := by
    obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := P.poincare
    have h₁ := HomotopyCategory.eq_of_homotopy _ _ H₁
    have h₂ := HomotopyCategory.eq_of_homotopy _ _ H₂
    rw [Functor.map_comp] at h₁ h₂
    refine ⟨∑ g, (CategoryTheory.CategoryStruct.comp (biproduct.π (fun _ : G ↦ P.C) g) (CategoryTheory.CategoryStruct.comp ψ (Compression.dualHom J N (biproduct.π (fun _ : G ↦ P.C) g)))), ?_,
      ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
    · simp only [GraphCorner.sheetwise, comp_sum, sum_comp, assoc, biproduct.map_π_assoc,
        dualHom_comp_dualHom, biproduct.map_π]
      simp only [dualHom_comp, reassoc_of% hψ]
    · rw [sum_comp, sheetwise_eq_sum]
      simp only [assoc, dualHom_π_graphForm, Functor.map_sum, Functor.map_comp, reassoc_of% h₁]
    · rw [comp_sum, sheetwise_eq_sum, dualHom_sum]
      simp only [graphForm_π_eq_assoc, dualHom_comp, assoc, Functor.map_sum, Functor.map_comp,
        reassoc_of% h₂]

@[simp] lemma graphPoincare_C.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (G : Type) [Fintype.{0} G] (P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P], Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} (HSFormal.LTheory.graphPoincare.{_lu0, _lu1} G P)) (CategoryTheory.Limits.biproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) := by intros; rfl
@[simp] lemma graphPoincare_p.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (G : Type) [Fintype.{0} G] (P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P], Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} (HSFormal.LTheory.graphPoincare.{_lu0, _lu1} G P)) (HSFormal.GraphCorner.sheetwise.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} P)) := by intros; rfl
@[simp] lemma graphPoincare_φ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (G : Type) [Fintype.{0} G] (P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P], Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} (HSFormal.LTheory.graphPoincare.{_lu0, _lu1} G P)) (HSFormal.GraphCorner.graphForm.{max _lu1 _lu0, _lu1} (HSFormal.GraphCorner.chainDual.{_lu0, _lu1} J N) (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} P)) := by intros; rfl
end Fintype

variable (G) in

private structure KarAction [Group G] (P : LTheory.SymPoincare J N) where
  act : G → (P.C ⟶ P.C)
  act_kar : ∀ g, (CategoryTheory.CategoryStruct.comp P.p (CategoryTheory.CategoryStruct.comp (act g) P.p)) = act g
  act_one : act 1 = P.p
  mul : ∀ g h, Homotopy ((CategoryTheory.CategoryStruct.comp (act h) (act g))) (act (g * h))
  isometry : ∀ g, Homotopy ((CategoryTheory.CategoryStruct.comp P.φ (act g))) ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (act g⁻¹)) P.φ))

namespace KarAction

variable [Group G] {P : LTheory.SymPoincare J N} (A : KarAction G P)

private def ofHomotopyIsometryAction (a : GraphCorner.HomotopyIsometryAction J N G P.C P.φ)
    (hp : P.p = 𝟙 _) : KarAction G P where
  act := a.act
  act_kar g := by rw [hp, id_comp, comp_id]
  act_one := a.act_one.trans hp.symm
  mul := a.mul
  isometry := a.isometry

@[simp] lemma ofHomotopyIsometryAction_act.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (a : HSFormal.GraphCorner.HomotopyIsometryAction.{_lu0, _lu1} J N G (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} P)) (hp : Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} P) (CategoryTheory.CategoryStruct.id.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P))) (a_1 : G), Eq.{_lu1 + 1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} (HSFormal.LTheory.KarAction.ofHomotopyIsometryAction.{_lu0, _lu1} a hp) a_1) (HSFormal.GraphCorner.HomotopyIsometryAction.act.{_lu0, _lu1} a a_1) := by intros; rfl
@[simp] lemma ofHomotopyIsometryAction_isometry.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (a : HSFormal.GraphCorner.HomotopyIsometryAction.{_lu0, _lu1} J N G (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} P)) (hp : Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} P) (CategoryTheory.CategoryStruct.id.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P))) (g : G), Eq.{_lu1 + 1} (HSFormal.LTheory.KarAction.isometry.{_lu0, _lu1} (HSFormal.LTheory.KarAction.ofHomotopyIsometryAction.{_lu0, _lu1} a hp) g) (HSFormal.GraphCorner.HomotopyIsometryAction.isometry.{_lu0, _lu1} a g) := by intros; rfl
@[simp] lemma ofHomotopyIsometryAction_mul.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (a : HSFormal.GraphCorner.HomotopyIsometryAction.{_lu0, _lu1} J N G (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} P)) (hp : Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} P) (CategoryTheory.CategoryStruct.id.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P))) (g h : G), Eq.{_lu1 + 1} (HSFormal.LTheory.KarAction.mul.{_lu0, _lu1} (HSFormal.LTheory.KarAction.ofHomotopyIsometryAction.{_lu0, _lu1} a hp) g h) (HSFormal.GraphCorner.HomotopyIsometryAction.mul.{_lu0, _lu1} a g h) := by intros; rfl
@[simp]
lemma p_comp_act (g : G) : (CategoryTheory.CategoryStruct.comp P.p (A.act g)) = A.act g := by rw [← A.act_kar]; simp

@[simp] lemma p_comp_act_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) (g : G) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} P) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A g) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A g) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarAction.p_comp_act.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma act_comp_p (g : G) : (CategoryTheory.CategoryStruct.comp (A.act g) P.p) = A.act g := by rw [← A.act_kar]; simp

variable [HasBiproduct fun _ : G ↦ P.C]

@[simp]
lemma graphRow_comp_p : (CategoryTheory.CategoryStruct.comp (GraphCorner.graphRow A.act) P.p) = GraphCorner.graphRow A.act :=
  biproduct.hom_ext' _ _ fun b ↦ by simp

variable [Fintype G] [Linear ℚ V]

@[simp]
lemma graphCol_π (a : G) :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.graphCol A.act) (biproduct.π (fun _ : G ↦ P.C) a)) = (GraphCorner.order G)⁻¹ • A.act a⁻¹ :=
  GraphCorner.graphCol_π A.act a

@[simp] lemma graphCol_π_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P] [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] (a : G) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.GraphCorner.graphCol.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Limits.biproduct.π.{0, _lu1, max _lu0 _lu1} (fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) a) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSMul.hSMul.{0, _lu1, _lu1} (Inv.inv.{0} (HSFormal.GraphCorner.order G)) (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A (Inv.inv.{0} a))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarAction.graphCol_π.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ι_graphIdem_π (a b : G) :
    (CategoryTheory.CategoryStruct.comp (biproduct.ι (fun _ : G ↦ P.C) b) (CategoryTheory.CategoryStruct.comp (GraphCorner.graphIdem A.act) (biproduct.π (fun _ : G ↦ P.C) a))) =
      (GraphCorner.order G)⁻¹ • A.act (a⁻¹ * b) :=
  GraphCorner.ι_graphIdem_π A.act a b

@[simp]
lemma p_comp_graphCol : (CategoryTheory.CategoryStruct.comp P.p (GraphCorner.graphCol A.act)) = GraphCorner.graphCol A.act :=
  biproduct.hom_ext _ _ fun a ↦ by rw [assoc, A.graphCol_π, Linear.comp_smul, A.p_comp_act]

@[simp] lemma p_comp_graphCol_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P] [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.GraphCorner.graph.{max _lu0 _lu1, _lu1} G (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P)) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} P) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.GraphCorner.graphCol.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A)) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.GraphCorner.graphCol.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarAction.p_comp_graphCol.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma kmap_graphRow_comp_graphCol :
    (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.graphRow A.act)) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.graphCol A.act))) = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.graphIdem A.act) := by
  rw [← Functor.map_comp]
  refine kmap_ext_from_graph fun b ↦ kmap_ext_to_graph fun a ↦ ?_
  simp only [assoc, GraphCorner.ι_graphRow_assoc, A.graphCol_π, Linear.comp_smul,
    Functor.map_smul]
  rw [A.ι_graphIdem_π, Functor.map_smul,
    HomotopyCategory.eq_of_homotopy _ _ (A.mul a⁻¹ b)]

lemma kmap_graphCol_comp_graphRow :
    (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.graphCol A.act)) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.graphRow A.act))) = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map P.p := by
  rw [← Functor.map_comp, GraphCorner.graphCol, GraphCorner.graphRow, Linear.smul_comp,
    biproduct.lift_desc, Functor.map_smul, Functor.map_sum,
    Finset.sum_congr rfl fun g _ ↦ HomotopyCategory.eq_of_homotopy _ _ (A.mul g g⁻¹)]
  simp only [mul_inv_cancel, A.act_one, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ order_ne_zero, one_smul]

lemma kmap_graphCol_comp_graphRow_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P] [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] {Z : HomotopyCategory.{_lu1, _lu0, 0} V (ComplexShape.down.{0} ℤ)} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (CategoryTheory.Functor.obj.{_lu1, _lu1, max _lu0 _lu1, max _lu0 _lu1} (HomotopyCategory.quotient.{_lu1, _lu0, 0} V (ComplexShape.down.{0} ℤ)) (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P)) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Functor.map.{_lu1, _lu1, max _lu0 _lu1, max _lu0 _lu1} (HomotopyCategory.quotient.{_lu1, _lu0, 0} V (ComplexShape.down.{0} ℤ)) (HSFormal.GraphCorner.graphCol.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A))) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Functor.map.{_lu1, _lu1, max _lu0 _lu1, max _lu0 _lu1} (HomotopyCategory.quotient.{_lu1, _lu0, 0} V (ComplexShape.down.{0} ℤ)) (HSFormal.GraphCorner.graphRow.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A))) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (CategoryTheory.Functor.map.{_lu1, _lu1, max _lu0 _lu1, max _lu0 _lu1} (HomotopyCategory.quotient.{_lu1, _lu0, 0} V (ComplexShape.down.{0} ℤ)) (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} P)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarAction.kmap_graphCol_comp_graphRow.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma kmap_graphForm_comp_graphRow :
    (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp (GraphCorner.graphForm (GraphCorner.chainDual J N) P.φ) (GraphCorner.graphRow A.act))) =
      (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.order G • ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (GraphCorner.graphCol A.act)) P.φ))) := by
  refine kmap_ext_from_dualGraph fun b ↦ ?_
  rw [dualHom_π_graphForm_assoc, GraphCorner.ι_graphRow, Linear.comp_smul,
    dualHom_comp_dualHom_assoc, A.graphCol_π, dualHom_smul, Linear.smul_comp, smul_smul,
    mul_inv_cancel₀ order_ne_zero, one_smul]
  exact HomotopyCategory.eq_of_homotopy _ _ (A.isometry b)

lemma kmap_dualHom_graphRow_comp_graphForm :
    (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (GraphCorner.graphRow A.act)) (GraphCorner.graphForm (GraphCorner.chainDual J N) P.φ))) =
      (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.order G • ((CategoryTheory.CategoryStruct.comp P.φ (GraphCorner.graphCol A.act)))) := by
  refine kmap_ext_to_graph fun a ↦ ?_
  rw [assoc, graphForm_π_eq, dualHom_comp_dualHom_assoc, GraphCorner.ι_graphRow,
    Linear.smul_comp, assoc, A.graphCol_π, Linear.comp_smul, smul_smul,
    mul_inv_cancel₀ order_ne_zero, one_smul]
  have h := HomotopyCategory.eq_of_homotopy _ _ (A.isometry a⁻¹)
  rw [inv_inv] at h
  exact h.symm

lemma kmap_graphIdem_idem :
    (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.graphIdem A.act)) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.graphIdem A.act))) = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.graphIdem A.act) := by
  rw [← A.kmap_graphRow_comp_graphCol, assoc, A.kmap_graphCol_comp_graphRow_assoc,
    ← Functor.map_comp_assoc, A.graphRow_comp_p]

lemma kmap_graphIdem_comp_graphRow :
    (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.graphIdem A.act)) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.graphRow A.act))) = (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (GraphCorner.graphRow A.act) := by
  rw [← A.kmap_graphRow_comp_graphCol, assoc, A.kmap_graphCol_comp_graphRow,
    ← Functor.map_comp, A.graphRow_comp_p]

lemma kmap_graphForm_comp_graphIdem :
    (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp (GraphCorner.graphForm (GraphCorner.chainDual J N) P.φ) (GraphCorner.graphIdem A.act))) =
      (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (GraphCorner.graphIdem A.act)) (GraphCorner.graphForm (GraphCorner.chainDual J N) P.φ))) := by
  have h : (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (Compression.dualHom J N (GraphCorner.graphIdem A.act)) =
      (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (Compression.dualHom J N (GraphCorner.graphCol A.act))) ((HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map (Compression.dualHom J N (GraphCorner.graphRow A.act)))) := by
    rw [kmap_dualHom, kmap_dualHom, kmap_dualHom, ← A.kmap_graphRow_comp_graphCol,
      GraphCorner.dualMap_comp]
    rfl
  rw [Functor.map_comp, ← A.kmap_graphRow_comp_graphCol, ← assoc, ← Functor.map_comp,
    A.kmap_graphForm_comp_graphRow, Functor.map_comp, h, assoc,
    ← Functor.map_comp (f := Compression.dualHom J N _), A.kmap_dualHom_graphRow_comp_graphForm]
  simp only [Functor.map_smul, Functor.map_comp, Linear.smul_comp, Linear.comp_smul, assoc]

lemma kmap_graphRow_isometry :
    (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (GraphCorner.graphRow A.act)) (CategoryTheory.CategoryStruct.comp (GraphCorner.graphForm (GraphCorner.chainDual J N) P.φ) (GraphCorner.graphRow A.act)))) =
      (HomotopyCategory.quotient _ (ComplexShape.down ℤ)).map ((CategoryTheory.CategoryStruct.comp P.φ ((LTheory.CentralUnit.ofRat (J := J) (GraphCorner.order G) order_ne_zero).chain P.C))) := by
  rw [← assoc, Functor.map_comp, A.kmap_dualHom_graphRow_comp_graphForm,
    LTheory.CentralUnit.ofRat_chain, Linear.comp_smul, comp_id, Functor.map_smul, Functor.map_smul,
    Functor.map_comp, Linear.smul_comp, assoc, A.kmap_graphCol_comp_graphRow,
    ← Functor.map_comp, P.φ_comp_p]

private def projector : LTheory.HomotopyProjector J N (graphPoincare G P) where
  E := GraphCorner.graphIdem A.act
  E_kar := biproduct.hom_ext' _ _ fun b ↦ biproduct.hom_ext _ _ fun a ↦ by
    have h := A.ι_graphIdem_π a b
    simp only [graphPoincare_p, GraphCorner.sheetwise, assoc, biproduct.ι_map_assoc, biproduct.map_π,
      reassoc_of% h, h, Linear.smul_comp, Linear.comp_smul, p_comp_act, act_comp_p]
  idem := HomotopyCategory.homotopyOfEq _ _ (by erw [Functor.map_comp, A.kmap_graphIdem_idem])
  adj := HomotopyCategory.homotopyOfEq _ _ A.kmap_graphForm_comp_graphIdem

@[simp] lemma projector_E.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P] [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V], Eq.{_lu1 + 1} (HSFormal.LTheory.HomotopyProjector.E.{_lu0, _lu1} (HSFormal.LTheory.KarAction.projector.{_lu0, _lu1} A)) (HSFormal.GraphCorner.graphIdem.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A)) := by intros; rfl
@[simp] lemma projector_adj.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P] [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V], Eq.{_lu1 + 1} (HSFormal.LTheory.HomotopyProjector.adj.{_lu0, _lu1} (HSFormal.LTheory.KarAction.projector.{_lu0, _lu1} A)) (HomotopyCategory.homotopyOfEq.{_lu1, _lu0, 0} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} (HSFormal.LTheory.graphPoincare.{_lu0, _lu1} G P)) (HSFormal.GraphCorner.graphIdem.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A))) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (HSFormal.GraphCorner.graphIdem.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A))) (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} (HSFormal.LTheory.graphPoincare.{_lu0, _lu1} G P))) (HSFormal.LTheory.KarAction.kmap_graphForm_comp_graphIdem.{_lu0, _lu1} A)) := by intros; rfl
@[simp] lemma projector_idem.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P] [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V], Eq.{_lu1 + 1} (HSFormal.LTheory.HomotopyProjector.idem.{_lu0, _lu1} (HSFormal.LTheory.KarAction.projector.{_lu0, _lu1} A)) (HomotopyCategory.homotopyOfEq.{_lu1, _lu0, 0} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.GraphCorner.graphIdem.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A)) (HSFormal.GraphCorner.graphIdem.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A))) (HSFormal.GraphCorner.graphIdem.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A)) (HSFormal.LTheory.KarAction.projector._proof_2.{_lu1, _lu0} A)) := by intros; rfl
protected def rowColumn :
    LTheory.RowColumn J N A.projector P (LTheory.CentralUnit.ofRat (J := J) (GraphCorner.order G) order_ne_zero) where
  u := GraphCorner.graphRow A.act
  v := GraphCorner.graphCol A.act
  u_kar := biproduct.hom_ext' _ _ fun b ↦ by simp [GraphCorner.sheetwise]
  v_kar := biproduct.hom_ext _ _ fun a ↦ by
    simp only [graphPoincare_p, GraphCorner.sheetwise, assoc, biproduct.map_π, A.graphCol_π_assoc,
      A.p_comp_graphCol_assoc, A.graphCol_π]
    erw [Linear.smul_comp, A.act_comp_p]
  uv := HomotopyCategory.homotopyOfEq _ _ (by erw [Functor.map_comp, A.kmap_graphCol_comp_graphRow])
  vu := HomotopyCategory.homotopyOfEq _ _ (by
    erw [Functor.map_comp, A.kmap_graphRow_comp_graphCol]; rfl)
  uE := HomotopyCategory.homotopyOfEq _ _ (by
    erw [Functor.map_comp]; exact A.kmap_graphIdem_comp_graphRow)
  conj := HomotopyCategory.homotopyOfEq _ _ A.kmap_graphRow_isometry

@[simp] lemma rowColumn_conj.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P] [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V], Eq.{_lu1 + 1} (HSFormal.LTheory.RowColumn.conj.{_lu0, _lu1} (HSFormal.LTheory.KarAction.rowColumn.{_lu0, _lu1} A)) (HomotopyCategory.homotopyOfEq.{_lu1, _lu0, 0} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (HSFormal.GraphCorner.graphRow.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A))) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} (HSFormal.LTheory.graphPoincare.{_lu0, _lu1} G P)) (HSFormal.GraphCorner.graphRow.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A)))) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} P) (HSFormal.LTheory.CentralUnit.chain.{_lu0, _lu1} (HSFormal.LTheory.CentralUnit.ofRat.{_lu0, _lu1} (HSFormal.GraphCorner.order G) HSFormal.LTheory.KarAction.rowColumn._proof_1) (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P))) (HSFormal.LTheory.KarAction.kmap_graphRow_isometry.{_lu0, _lu1} A)) := by intros; rfl
@[simp] lemma rowColumn_u.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P] [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V], Eq.{_lu1 + 1} (HSFormal.LTheory.RowColumn.u.{_lu0, _lu1} (HSFormal.LTheory.KarAction.rowColumn.{_lu0, _lu1} A)) (HSFormal.GraphCorner.graphRow.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A)) := by intros; rfl
@[simp] lemma rowColumn_uE.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P] [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V], Eq.{_lu1 + 1} (HSFormal.LTheory.RowColumn.uE.{_lu0, _lu1} (HSFormal.LTheory.KarAction.rowColumn.{_lu0, _lu1} A)) (HomotopyCategory.homotopyOfEq.{_lu1, _lu0, 0} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.HomotopyProjector.E.{_lu0, _lu1} (HSFormal.LTheory.KarAction.projector.{_lu0, _lu1} A)) (HSFormal.GraphCorner.graphRow.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A))) (HSFormal.GraphCorner.graphRow.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A)) (HSFormal.LTheory.KarAction.rowColumn._proof_6.{_lu1, _lu0} A)) := by intros; rfl
@[simp] lemma rowColumn_uv.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P] [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V], Eq.{_lu1 + 1} (HSFormal.LTheory.RowColumn.uv.{_lu0, _lu1} (HSFormal.LTheory.KarAction.rowColumn.{_lu0, _lu1} A)) (HomotopyCategory.homotopyOfEq.{_lu1, _lu0, 0} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.GraphCorner.graphCol.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A)) (HSFormal.GraphCorner.graphRow.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A))) (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} P) (HSFormal.LTheory.KarAction.rowColumn._proof_4.{_lu1, _lu0} A)) := by intros; rfl
@[simp] lemma rowColumn_v.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P] [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V], Eq.{_lu1 + 1} (HSFormal.LTheory.RowColumn.v.{_lu0, _lu1} (HSFormal.LTheory.KarAction.rowColumn.{_lu0, _lu1} A)) (HSFormal.GraphCorner.graphCol.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A)) := by intros; rfl
@[simp] lemma rowColumn_vu.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {G : Type} [Group.{0} G] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (A : HSFormal.LTheory.KarAction.{_lu0, _lu1} G P) [CategoryTheory.Limits.HasBiproduct.{0, _lu1, max _lu0 _lu1} fun (x : G) => HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P] [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V], Eq.{_lu1 + 1} (HSFormal.LTheory.RowColumn.vu.{_lu0, _lu1} (HSFormal.LTheory.KarAction.rowColumn.{_lu0, _lu1} A)) (HomotopyCategory.homotopyOfEq.{_lu1, _lu0, 0} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.GraphCorner.graphRow.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A)) (HSFormal.GraphCorner.graphCol.{max _lu0 _lu1, _lu1} (HSFormal.LTheory.KarAction.act.{_lu0, _lu1} A))) (HSFormal.LTheory.HomotopyProjector.E.{_lu0, _lu1} (HSFormal.LTheory.KarAction.projector.{_lu0, _lu1} A)) (HSFormal.LTheory.KarAction.rowColumn._proof_5.{_lu1, _lu0} A)) := by intros; rfl
variable [HasBinaryBiproducts V]

private def cornerClass : LTheory.SymPoincare J N :=
  LTheory.HomotopySplitting.corner (π := A.projector) A.projector.exists_splitting.choose
    (LTheory.CentralUnit.ofRat (GraphCorner.order G) order_ne_zero) A.projector.exists_splitting.choose_spec

theorem cornerClass_isometric : LTheory.SymPoincare.Isometric A.cornerClass P :=
  A.rowColumn.isometric _ _

end KarAction

end Graph

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3_H2_R1

def H1 : Prop := Nonempty OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3.HSFormal.LTheory.LowerLTheory

def H2 : Prop := Nonempty OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3.HSFormal.LTheory.LowerLTheory → OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3.HSFormal.NewmanPrimeOrder → OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3.HSFormal.PadicExclusion

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3.H2 := fun h1 h2 ↦ h2 h1

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3_H2_R1
