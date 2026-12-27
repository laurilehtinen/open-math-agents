import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1
import Mathlib.Algebra.Colimit.Module

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.LTheory.Model.LinePairs
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

namespace LineData

variable {A B : LTheory.InvCat} (L : LTheory.LineData A B)

section DeltaCone

variable {C D : ChainComplex A ℤ} (j : C ⟶ D)

lemma ext_from_map_cone {i k : ℤ} (h : (ComplexShape.down ℤ).Rel i k) {Z : B}
    {f g : L.Δ.F.obj ((LTheory.cone j).X i) ⟶ Z}
    (h₁ : L.Δ.F.map (inlX j k i h) ≫ f = L.Δ.F.map (inlX j k i h) ≫ g)
    (h₂ : L.Δ.F.map (inrX j i) ≫ f = L.Δ.F.map (inrX j i) ≫ g) : f = g := by
  have e (x : L.Δ.F.obj ((LTheory.cone j).X i) ⟶ Z) : x = L.Δ.F.map (fstX j i k h) ≫
      L.Δ.F.map (inlX j k i h) ≫ x + L.Δ.F.map (sndX j i) ≫ L.Δ.F.map (inrX j i) ≫ x := by
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← add_comp, ← Functor.map_add,
      ← LTheory.cone.id_X]
    simp
  rw [e f, e g, h₁, h₂]

lemma ext_to_map_cone {i k : ℤ} (h : (ComplexShape.down ℤ).Rel i k) {Z : B}
    {f g : Z ⟶ L.Δ.F.obj ((LTheory.cone j).X i)}
    (h₁ : f ≫ L.Δ.F.map (fstX j i k h) = g ≫ L.Δ.F.map (fstX j i k h))
    (h₂ : f ≫ L.Δ.F.map (sndX j i) = g ≫ L.Δ.F.map (sndX j i)) : f = g := by
  have e (x : Z ⟶ L.Δ.F.obj ((LTheory.cone j).X i)) : x = x ≫ L.Δ.F.map (fstX j i k h) ≫
      L.Δ.F.map (inlX j k i h) + x ≫ L.Δ.F.map (sndX j i) ≫ L.Δ.F.map (inrX j i) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← comp_add, ← Functor.map_add, ← LTheory.cone.id_X]
    simp
  rw [e f, e g, reassoc_of% h₁, reassoc_of% h₂]

lemma ext_from_map_cone' (i : ℤ) {Z : B} {f g : L.Δ.F.obj ((LTheory.cone j).X i) ⟶ Z}
    (h₁ : L.Δ.F.map (inlX j (i - 1) i (by simp)) ≫ f = L.Δ.F.map (inlX j (i - 1) i (by simp)) ≫ g)
    (h₂ : L.Δ.F.map (inrX j i) ≫ f = L.Δ.F.map (inrX j i) ≫ g) : f = g :=
  L.ext_from_map_cone j _ h₁ h₂

lemma ext_to_map_cone' (i : ℤ) {Z : B} {f g : Z ⟶ L.Δ.F.obj ((LTheory.cone j).X i)}
    (h₁ : f ≫ L.Δ.F.map (fstX j i (i - 1) (by simp)) = g ≫ L.Δ.F.map (fstX j i (i - 1) (by simp)))
    (h₂ : f ≫ L.Δ.F.map (sndX j i) = g ≫ L.Δ.F.map (sndX j i)) : f = g :=
  L.ext_to_map_cone j _ h₁ h₂

private def mapInlX (k i : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    (L.Δ.mapC C).X k ⟶ (L.Δ.mapC (LTheory.cone j)).X i := L.Δ.F.map (inlX j k i hk)

private def mapInrX (i : ℤ) :
    (L.Δ.mapC D).X i ⟶ (L.Δ.mapC (LTheory.cone j)).X i := L.Δ.F.map (inrX j i)

private def mapFstX (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    (L.Δ.mapC (LTheory.cone j)).X i ⟶ (L.Δ.mapC C).X k := L.Δ.F.map (fstX j i k hk)

private def mapSndX (i : ℤ) :
    (L.Δ.mapC (LTheory.cone j)).X i ⟶ (L.Δ.mapC D).X i := L.Δ.F.map (sndX j i)

lemma ext_from_map_coneC (i : ℤ) {Z : B} {f g : (L.Δ.mapC (LTheory.cone j)).X i ⟶ Z}
    (h₁ : L.mapInlX j (i - 1) i (by simp) ≫ f = L.mapInlX j (i - 1) i (by simp) ≫ g)
    (h₂ : L.mapInrX j i ≫ f = L.mapInrX j i ≫ g) : f = g :=
  L.ext_from_map_cone' j i h₁ h₂

lemma ext_to_map_coneC (i : ℤ) {Z : B} {f g : Z ⟶ (L.Δ.mapC (LTheory.cone j)).X i}
    (h₁ : f ≫ L.mapFstX j i (i - 1) (by simp) = g ≫ L.mapFstX j i (i - 1) (by simp))
    (h₂ : f ≫ L.mapSndX j i = g ≫ L.mapSndX j i) : f = g :=
  L.ext_to_map_cone' j i h₁ h₂

lemma mapInlX_mapFstX (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    L.mapInlX j k i hk ≫ L.mapFstX j i k hk = 𝟙 _ := by
  change L.Δ.F.map (inlX j k i hk) ≫ L.Δ.F.map (fstX j i k hk) = 𝟙 _
  rw [← Functor.map_comp, inlX_fstX, CategoryTheory.Functor.map_id]

lemma mapInlX_mapFstX_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X k ⟶ Z), CategoryTheory.CategoryStruct.comp (L.mapInlX j k i hk) (CategoryTheory.CategoryStruct.comp (L.mapFstX j i k hk) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapInlX_mapFstX _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapInlX_mapFstX' (i k k' : ℤ) (hk : (ComplexShape.down ℤ).Rel i k)
    (hk' : (ComplexShape.down ℤ).Rel i k') :
    L.mapInlX j k i hk ≫ L.mapFstX j i k' hk' = ((L.Δ.mapC C).XIsoOfEq (by
      simp only [ComplexShape.down_Rel] at hk hk'; omega)).hom := by
  have heq : k = k' := by simp only [ComplexShape.down_Rel] at hk hk'; omega
  subst heq
  simpa using L.mapInlX_mapFstX j i k hk

lemma mapInlX_mapFstX'_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i k k' : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) (hk' : (ComplexShape.down ℤ).Rel i k') {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X k' ⟶ Z), CategoryTheory.CategoryStruct.comp (L.mapInlX j k i hk) (CategoryTheory.CategoryStruct.comp (L.mapFstX j i k' hk') h) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) (Decidable.byContradiction fun (a : ¬k = k') => HSFormal.LTheory.LineData.mapInlX_mapFstX'._proof_1 i k k' (Eq.mp (ComplexShape.down_Rel ℤ i k) hk) (Eq.mp (ComplexShape.down_Rel ℤ i k') hk') a)).hom h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapInlX_mapFstX' _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapInlX_mapSndX (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    L.mapInlX j k i hk ≫ L.mapSndX j i = 0 := by
  change L.Δ.F.map (inlX j k i hk) ≫ L.Δ.F.map (sndX j i) = 0
  rw [← Functor.map_comp, inlX_sndX, Functor.map_zero]

lemma mapInlX_mapSndX_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ D).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (L.mapInlX j k i hk) (CategoryTheory.CategoryStruct.comp (L.mapSndX j i) h) = CategoryTheory.CategoryStruct.comp 0 h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapInlX_mapSndX _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapInrX_mapFstX (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    L.mapInrX j i ≫ L.mapFstX j i k hk = 0 := by
  change L.Δ.F.map (inrX j i) ≫ L.Δ.F.map (fstX j i k hk) = 0
  rw [← Functor.map_comp, inrX_fstX, Functor.map_zero]

lemma mapInrX_mapFstX_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X k ⟶ Z), CategoryTheory.CategoryStruct.comp (L.mapInrX j i) (CategoryTheory.CategoryStruct.comp (L.mapFstX j i k hk) h) = CategoryTheory.CategoryStruct.comp 0 h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapInrX_mapFstX _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapInrX_mapSndX (i : ℤ) :
    L.mapInrX j i ≫ L.mapSndX j i = 𝟙 _ := by
  change L.Δ.F.map (inrX j i) ≫ L.Δ.F.map (sndX j i) = 𝟙 _
  rw [← Functor.map_comp, inrX_sndX, CategoryTheory.Functor.map_id]

lemma mapInrX_mapSndX_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ D).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (L.mapInrX j i) (CategoryTheory.CategoryStruct.comp (L.mapSndX j i) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapInrX_mapSndX _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapInlX_d (i i' k k' : ℤ) (h : (ComplexShape.down ℤ).Rel i i')
    (h' : (ComplexShape.down ℤ).Rel i' k') (hk : (ComplexShape.down ℤ).Rel i k) :
    L.mapInlX j k i hk ≫ (L.Δ.mapC (LTheory.cone j)).d i i' =
      -(L.Δ.mapC C).d k k' ≫ L.mapInlX j k' i' h' +
        ((L.Δ.mapC C).XIsoOfEq (by simp only [ComplexShape.down_Rel] at h hk; omega)).hom ≫
        (L.Δ.mapH j).f i' ≫ L.mapInrX j i' := by
  have heq : k = i' := by simp only [ComplexShape.down_Rel] at h hk; omega
  subst heq
  have hd : inlX j k i hk ≫ (LTheory.cone j).d i k =
      -C.d k k' ≫ inlX j k' k h' + j.f k ≫ inrX j k := inlX_d j i k k' h h'
  change L.Δ.F.map (inlX j k i hk) ≫ L.Δ.F.map ((LTheory.cone j).d i k) =
    -L.Δ.F.map (C.d k k') ≫ L.Δ.F.map (inlX j k' k h') +
      𝟙 _ ≫ L.Δ.F.map (j.f k) ≫ L.Δ.F.map (inrX j k)
  rw [id_comp, ← Functor.map_comp, hd, Functor.map_add, Functor.map_neg, Functor.map_comp,
    Functor.map_comp]

lemma mapInlX_d' (i i' k : ℤ) (h : (ComplexShape.down ℤ).Rel i i')
    (hk : (ComplexShape.down ℤ).Rel i k) :
    L.mapInlX j k i hk ≫ (L.Δ.mapC (LTheory.cone j)).d i i' =
      -(L.Δ.mapC C).d k (i' - 1) ≫ L.mapInlX j (i' - 1) i' (by simp) +
        ((L.Δ.mapC C).XIsoOfEq (by simp only [ComplexShape.down_Rel] at h hk; omega)).hom ≫
        (L.Δ.mapH j).f i' ≫ L.mapInrX j i' :=
  L.mapInlX_d j i i' k (i' - 1) h (by simp) hk

lemma mapInlX_d'_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i i' k : ℤ) (h : (ComplexShape.down ℤ).Rel i i') (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)).X i' ⟶ Z), CategoryTheory.CategoryStruct.comp (L.mapInlX j k i hk) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)).d i i') h_1) = CategoryTheory.CategoryStruct.comp (-CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapC L.Δ C).d k (i' - 1)) (L.mapInlX j (i' - 1) i' (of_eq_true (Eq.trans (ComplexShape.down_Rel ℤ i' (i' - 1)) (Eq.trans (congrFun' (congrArg Eq (sub_add_cancel i' 1)) i') (eq_self i'))))) + CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) (Decidable.byContradiction fun (a : ¬k = i') => HSFormal.LTheory.LineData.mapInlX_d._proof_1 i i' k (Eq.mp (ComplexShape.down_Rel ℤ i i') h) (Eq.mp (ComplexShape.down_Rel ℤ i k) hk) a)).hom (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ j).f i') (L.mapInrX j i'))) h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapInlX_d' _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapInrX_d (i i' : ℤ) :
    L.mapInrX j i ≫ (L.Δ.mapC (LTheory.cone j)).d i i' = (L.Δ.mapC D).d i i' ≫ L.mapInrX j i' := by
  have hd : inrX j i ≫ (LTheory.cone j).d i i' = D.d i i' ≫ inrX j i' := inrX_d j i i'
  change L.Δ.F.map (inrX j i) ≫ L.Δ.F.map ((LTheory.cone j).d i i') =
    L.Δ.F.map (D.d i i') ≫ L.Δ.F.map (inrX j i')
  rw [← Functor.map_comp, ← Functor.map_comp, hd]

lemma mapInrX_d_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i i' : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)).X i' ⟶ Z), CategoryTheory.CategoryStruct.comp (L.mapInrX j i) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)).d i i') h) = CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapC L.Δ D).d i i') (CategoryTheory.CategoryStruct.comp (L.mapInrX j i') h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapInrX_d _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapInlX_sHomC (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    L.mapInlX j k i hk ≫ L.sHomC (LTheory.cone j) i = L.sHomC C k ≫ L.mapInlX j k i hk :=
  (L.s_hom_map (inlX j k i hk)).symm

lemma mapInlX_sHomC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (L.mapInlX j k i hk) (CategoryTheory.CategoryStruct.comp (L.sHomC (HSFormal.LTheory.cone j) i) h) = CategoryTheory.CategoryStruct.comp (L.sHomC C k) (CategoryTheory.CategoryStruct.comp (L.mapInlX j k i hk) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapInlX_sHomC _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapInrX_sHomC (i : ℤ) :
    L.mapInrX j i ≫ L.sHomC (LTheory.cone j) i = L.sHomC D i ≫ L.mapInrX j i :=
  (L.s_hom_map (inrX j i)).symm

lemma mapInrX_sHomC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (L.mapInrX j i) (CategoryTheory.CategoryStruct.comp (L.sHomC (HSFormal.LTheory.cone j) i) h) = CategoryTheory.CategoryStruct.comp (L.sHomC D i) (CategoryTheory.CategoryStruct.comp (L.mapInrX j i) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapInrX_sHomC _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapFstX_sHomC (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    L.sHomC (LTheory.cone j) i ≫ L.mapFstX j i k hk = L.mapFstX j i k hk ≫ L.sHomC C k :=
  L.s_hom_map (fstX j i k hk)

lemma mapFstX_sHomC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X k ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sHomC (HSFormal.LTheory.cone j) i) (CategoryTheory.CategoryStruct.comp (L.mapFstX j i k hk) h) = CategoryTheory.CategoryStruct.comp (L.mapFstX j i k hk) (CategoryTheory.CategoryStruct.comp (L.sHomC C k) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapFstX_sHomC _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapSndX_sHomC (i : ℤ) :
    L.sHomC (LTheory.cone j) i ≫ L.mapSndX j i = L.mapSndX j i ≫ L.sHomC D i :=
  L.s_hom_map (sndX j i)

lemma mapSndX_sHomC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ D).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sHomC (HSFormal.LTheory.cone j) i) (CategoryTheory.CategoryStruct.comp (L.mapSndX j i) h) = CategoryTheory.CategoryStruct.comp (L.mapSndX j i) (CategoryTheory.CategoryStruct.comp (L.sHomC D i) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapSndX_sHomC _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sHomC_mapH {C' D' : ChainComplex A ℤ} (f : C' ⟶ D') (i : ℤ) :
    L.sHomC C' i ≫ (L.Δ.mapH f).f i = (L.Δ.mapH f).f i ≫ L.sHomC D' i :=
  L.s_hom_map (f.f i)

lemma sHomC_mapH_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C' D' : ChainComplex A.carrier ℤ} (f : C' ⟶ D') (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ D').X i ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sHomC C' i) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f i) h) = CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f i) (CategoryTheory.CategoryStruct.comp (L.sHomC D' i) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sHomC_mapH _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma inlX_mapC {C' D' : ChainComplex A ℤ} (f : C' ⟶ D') (k i : ℤ)
    (hk : (ComplexShape.down ℤ).Rel i k) :
    inlX (L.g C') k i hk ≫ (L.map f).f i = (L.Δ.mapH f).f k ≫ inlX (L.g D') k i hk :=
  L.inlX_map f i k hk

lemma inlX_mapC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C' D' : ChainComplex A.carrier ℤ} (f : C' ⟶ D') (k i : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (L.cx D').X i ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inlX (L.g C') k i hk) (CategoryTheory.CategoryStruct.comp ((L.map f).f i) h) = CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f k) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inlX (L.g D') k i hk) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.inlX_mapC _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma inrX_mapC {C' D' : ChainComplex A ℤ} (f : C' ⟶ D') (i : ℤ) :
    inrX (L.g C') i ≫ (L.map f).f i = (L.Δ.mapH f).f i ≫ inrX (L.g D') i :=
  L.inrX_map f i

lemma inrX_mapC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C' D' : ChainComplex A.carrier ℤ} (f : C' ⟶ D') (i : ℤ) {Z : B.carrier} (h : (L.cx D').X i ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inrX (L.g C') i) (CategoryTheory.CategoryStruct.comp ((L.map f).f i) h) = CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f i) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inrX (L.g D') i) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.inrX_mapC _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapInlX_mapH_coneMap {C' D' : ChainComplex A ℤ} {j' : C' ⟶ D'}
    {m : C ⟶ C'} {n : D ⟶ D'} (h : m ≫ j' = j ≫ n) (k i : ℤ)
    (hk : (ComplexShape.down ℤ).Rel i k) :
    L.mapInlX j k i hk ≫ (L.Δ.mapH (LTheory.coneMap m n h)).f i =
      (L.Δ.mapH m).f k ≫ L.mapInlX j' k i hk := by
  change L.Δ.F.map (inlX j k i hk) ≫ L.Δ.F.map ((LTheory.coneMap m n h).f i) =
    L.Δ.F.map (m.f k) ≫ L.Δ.F.map (inlX j' k i hk)
  rw [← Functor.map_comp, ← Functor.map_comp, inlX_coneMap_f]

lemma mapInlX_mapH_coneMap_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) {C' D' : ChainComplex A.carrier ℤ} {j' : C' ⟶ D'} {m : C ⟶ C'} {n : D ⟶ D'} (h : CategoryTheory.CategoryStruct.comp m j' = CategoryTheory.CategoryStruct.comp j n) (k i : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j')).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (L.mapInlX j k i hk) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ (HSFormal.LTheory.coneMap m n h)).f i) h_1) = CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ m).f k) (CategoryTheory.CategoryStruct.comp (L.mapInlX j' k i hk) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapInlX_mapH_coneMap _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapInrX_mapH_coneMap {C' D' : ChainComplex A ℤ} {j' : C' ⟶ D'}
    {m : C ⟶ C'} {n : D ⟶ D'} (h : m ≫ j' = j ≫ n) (i : ℤ) :
    L.mapInrX j i ≫ (L.Δ.mapH (LTheory.coneMap m n h)).f i =
      (L.Δ.mapH n).f i ≫ L.mapInrX j' i := by
  change L.Δ.F.map (inrX j i) ≫ L.Δ.F.map ((LTheory.coneMap m n h).f i) =
    L.Δ.F.map (n.f i) ≫ L.Δ.F.map (inrX j' i)
  rw [← Functor.map_comp, ← Functor.map_comp, inrX_coneMap_f]

lemma mapInrX_mapH_coneMap_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) {C' D' : ChainComplex A.carrier ℤ} {j' : C' ⟶ D'} {m : C ⟶ C'} {n : D ⟶ D'} (h : CategoryTheory.CategoryStruct.comp m j' = CategoryTheory.CategoryStruct.comp j n) (i : ℤ) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j')).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (L.mapInrX j i) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ (HSFormal.LTheory.coneMap m n h)).f i) h_1) = CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ n).f i) (CategoryTheory.CategoryStruct.comp (L.mapInrX j' i) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapInrX_mapH_coneMap _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapFstX_star_mapInlX (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    B.inv.star (L.mapFstX j i k hk) ≫ B.inv.star (L.mapInlX j k i hk) = 𝟙 _ := by
  rw [← B.inv.star_comp, mapInlX_mapFstX, B.inv.star_id]

lemma star_mapFstX_star_mapInlX_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X k ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFstX j i k hk)) (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapInlX j k i hk)) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapFstX_star_mapInlX _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapFstX_star_mapInlX' (i k k' : ℤ) (hk : (ComplexShape.down ℤ).Rel i k)
    (hk' : (ComplexShape.down ℤ).Rel i k') :
    B.inv.star (L.mapFstX j i k hk) ≫ B.inv.star (L.mapInlX j k' i hk') =
      ((L.Δ.mapC C).XIsoOfEq (by simp only [ComplexShape.down_Rel] at hk hk'; omega)).hom := by
  have heq : k = k' := by simp only [ComplexShape.down_Rel] at hk hk'; omega
  subst heq
  simpa using L.star_mapFstX_star_mapInlX j i k hk

lemma star_mapFstX_star_mapInlX'_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i k k' : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) (hk' : (ComplexShape.down ℤ).Rel i k') {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X k' ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFstX j i k hk)) (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapInlX j k' i hk')) h) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) (Decidable.byContradiction fun (a : ¬k = k') => HSFormal.LTheory.LineData.mapInlX_mapFstX'._proof_1 i k k' (Eq.mp (ComplexShape.down_Rel ℤ i k) hk) (Eq.mp (ComplexShape.down_Rel ℤ i k') hk') a)).hom h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapFstX_star_mapInlX' _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapFstX_star_mapInrX (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    B.inv.star (L.mapFstX j i k hk) ≫ B.inv.star (L.mapInrX j i) = 0 := by
  rw [← B.inv.star_comp, mapInrX_mapFstX, B.inv.star_zero]

lemma star_mapFstX_star_mapInrX_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ D).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFstX j i k hk)) (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapInrX j i)) h) = CategoryTheory.CategoryStruct.comp 0 h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapFstX_star_mapInrX _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapSndX_star_mapInlX (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    B.inv.star (L.mapSndX j i) ≫ B.inv.star (L.mapInlX j k i hk) = 0 := by
  rw [← B.inv.star_comp, mapInlX_mapSndX, B.inv.star_zero]

lemma star_mapSndX_star_mapInlX_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X k ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapSndX j i)) (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapInlX j k i hk)) h) = CategoryTheory.CategoryStruct.comp 0 h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapSndX_star_mapInlX _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapSndX_star_mapInrX (i : ℤ) :
    B.inv.star (L.mapSndX j i) ≫ B.inv.star (L.mapInrX j i) = 𝟙 _ := by
  rw [← B.inv.star_comp, mapInrX_mapSndX, B.inv.star_id]

lemma star_mapSndX_star_mapInrX_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ D).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapSndX j i)) (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapInrX j i)) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapSndX_star_mapInrX _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapFstX_sHomC (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    B.inv.star (L.mapFstX j i k hk) ≫ L.sHomC (LTheory.cone j) i =
      L.sHomC C k ≫ B.inv.star (L.mapFstX j i k hk) := by
  have := congrArg B.inv.star (L.mapFstX_sHomC j i k hk)
  rw [B.inv.star_comp, B.inv.star_comp, star_sHomC, star_sHomC] at this
  
  change B.inv.star (L.Δ.F.map (fstX j i k hk)) ≫ L.s.iso.hom.app ((LTheory.cone j).X i) =
    L.s.iso.hom.app (C.X k) ≫ B.inv.star (L.Δ.F.map (fstX j i k hk))
  exact (L.s_hom_star_map (fstX j i k hk)).symm

lemma star_mapFstX_sHomC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFstX j i k hk)) (CategoryTheory.CategoryStruct.comp (L.sHomC (HSFormal.LTheory.cone j) i) h) = CategoryTheory.CategoryStruct.comp (L.sHomC C k) (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFstX j i k hk)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapFstX_sHomC _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapFstX_sInvC (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    B.inv.star (L.mapFstX j i k hk) ≫ L.sInvC (LTheory.cone j) i =
      L.sInvC C k ≫ B.inv.star (L.mapFstX j i k hk) :=
  (L.s_inv_star_map (fstX j i k hk)).symm

lemma star_mapFstX_sInvC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFstX j i k hk)) (CategoryTheory.CategoryStruct.comp (L.sInvC (HSFormal.LTheory.cone j) i) h) = CategoryTheory.CategoryStruct.comp (L.sInvC C k) (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFstX j i k hk)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapFstX_sInvC _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapSndX_sHomC (i : ℤ) :
    B.inv.star (L.mapSndX j i) ≫ L.sHomC (LTheory.cone j) i =
      L.sHomC D i ≫ B.inv.star (L.mapSndX j i) :=
  (L.s_hom_star_map (sndX j i)).symm

lemma star_mapSndX_sHomC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapSndX j i)) (CategoryTheory.CategoryStruct.comp (L.sHomC (HSFormal.LTheory.cone j) i) h) = CategoryTheory.CategoryStruct.comp (L.sHomC D i) (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapSndX j i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapSndX_sHomC _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapSndX_sInvC (i : ℤ) :
    B.inv.star (L.mapSndX j i) ≫ L.sInvC (LTheory.cone j) i =
      L.sInvC D i ≫ B.inv.star (L.mapSndX j i) :=
  (L.s_inv_star_map (sndX j i)).symm

lemma star_mapSndX_sInvC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapSndX j i)) (CategoryTheory.CategoryStruct.comp (L.sInvC (HSFormal.LTheory.cone j) i) h) = CategoryTheory.CategoryStruct.comp (L.sInvC D i) (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapSndX j i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapSndX_sInvC _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapFstX_XIsoOfEq {i i' k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k)
    (h : i = i') :
    B.inv.star (L.mapFstX j i k hk) ≫ ((L.Δ.mapC (LTheory.cone j)).XIsoOfEq h).hom =
      ((L.Δ.mapC C).XIsoOfEq (show k = i' - 1 by simp only [ComplexShape.down_Rel] at hk; omega)).hom ≫
        B.inv.star (L.mapFstX j i' (i' - 1) (by simp)) := by
  subst h
  obtain rfl : k = i - 1 := by simp only [ComplexShape.down_Rel] at hk; omega
  simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id]

lemma star_mapFstX_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) {i i' k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) (h : i = i') {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)).X i' ⟶ Z),
  CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFstX j i k hk)) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)) h).hom h_1) =
    CategoryTheory.CategoryStruct.comp
      (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C)
          (have this := Decidable.byContradiction fun (a : ¬k = i' - 1) => HSFormal.LTheory.LineData.star_mapFstX_XIsoOfEq._proof_1 h (Eq.mp (ComplexShape.down_Rel ℤ i k) hk) a;
          this)).hom
      (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFstX j i' (i' - 1) (of_eq_true (Eq.trans (ComplexShape.down_Rel ℤ i' (i' - 1)) (Eq.trans (congrFun' (congrArg Eq (sub_add_cancel i' 1)) i') (eq_self i')))))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapFstX_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapSndX_XIsoOfEq {i i' : ℤ} (h : i = i') :
    B.inv.star (L.mapSndX j i) ≫ ((L.Δ.mapC (LTheory.cone j)).XIsoOfEq h).hom =
      ((L.Δ.mapC D).XIsoOfEq h).hom ≫ B.inv.star (L.mapSndX j i') := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id]

lemma star_mapSndX_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (j : C ⟶ D) {i i' : ℤ} (h : i = i') {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)).X i' ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapSndX j i)) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.LTheory.cone j)) h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ D) h).hom (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapSndX j i')) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapSndX_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end DeltaCone

end LineData

section ConeCast

variable {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
  {K L' : ChainComplex V ℤ} (φ : K ⟶ L') (J : Compression.StrictInvolution V)

lemma XIsoOfEq_star_inrX {i i' : ℤ} (h : i = i') :
    ((homotopyCofiber φ).XIsoOfEq h).hom ≫ J.star (inrX φ i') =
      J.star (inrX φ i) ≫ (L'.XIsoOfEq h).hom := by
  subst h; simp

lemma XIsoOfEq_star_inrX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K L' : ChainComplex.{_lu1, _lu0, 0} V ℤ} (φ : Quiver.Hom.{_lu1, max _lu0 _lu1} K L') (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) {i i' : ℤ} (h : Eq.{1} i i') {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} L' i') Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} (HomologicalComplex.homotopyCofiber.{_lu1, _lu0, 0} φ) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} φ i')) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} φ i)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} L' h)) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.XIsoOfEq_star_inrX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma XIsoOfEq_star_inlX {i i' k' : ℤ} (h : i = i') (hk' : (ComplexShape.down ℤ).Rel i' k') :
    ((homotopyCofiber φ).XIsoOfEq h).hom ≫ J.star (inlX φ k' i' hk') =
      J.star (inlX φ (i - 1) i (by simp)) ≫
        (K.XIsoOfEq (by simp only [ComplexShape.down_Rel] at hk'; omega)).hom := by
  subst h
  obtain rfl : k' = i - 1 := by simp only [ComplexShape.down_Rel] at hk'; omega
  simp

lemma XIsoOfEq_star_inlX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K L' : ChainComplex.{_lu1, _lu0, 0} V ℤ} (φ : Quiver.Hom.{_lu1, max _lu0 _lu1} K L') (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) {i i' k' : ℤ} (h : Eq.{1} i i') (hk' : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i' k') {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} K k') Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} (HomologicalComplex.homotopyCofiber.{_lu1, _lu0, 0} φ) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} φ k' i' hk')) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} φ (HSub.hSub.{0, 0, 0} i 1) i (of_eq_true (Eq.trans.{1} (ComplexShape.down_Rel.{0} ℤ i (HSub.hSub.{0, 0, 0} i 1)) (Eq.trans.{1} (congrFun'.{1, 1} (congrArg.{1, 1} Eq.{1} (sub_add_cancel.{0} i 1)) i) (eq_self.{1} i)))))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} K (Decidable.byContradiction fun (a : ¬Eq.{1} (HSub.hSub.{0, 0, 0} i 1) k') => HSFormal.LTheory.XIsoOfEq_star_inlX._proof_1 h (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ i' k') hk') a))) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.XIsoOfEq_star_inlX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_sndX_XIsoOfEq {i i' : ℤ} (h : i = i') :
    J.star (sndX φ i) ≫ ((homotopyCofiber φ).XIsoOfEq h).hom =
      (L'.XIsoOfEq h).hom ≫ J.star (sndX φ i') := by
  subst h; simp

lemma star_sndX_XIsoOfEq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K L' : ChainComplex.{_lu1, _lu0, 0} V ℤ} (φ : Quiver.Hom.{_lu1, max _lu0 _lu1} K L') (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) {i i' : ℤ} (h : Eq.{1} i i') {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HomologicalComplex.homotopyCofiber.{_lu1, _lu0, 0} φ) i') Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.sndX.{_lu1, _lu0, 0} φ i)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} (HomologicalComplex.homotopyCofiber.{_lu1, _lu0, 0} φ) h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} L' h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.sndX.{_lu1, _lu0, 0} φ i')) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_sndX_XIsoOfEq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_fstX_XIsoOfEq {i i' k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) (h : i = i') :
    J.star (fstX φ i k hk) ≫ ((homotopyCofiber φ).XIsoOfEq h).hom =
      (K.XIsoOfEq (show k = i' - 1 by simp only [ComplexShape.down_Rel] at hk; omega)).hom ≫
        J.star (fstX φ i' (i' - 1) (by simp)) := by
  subst h
  obtain rfl : k = i - 1 := by simp only [ComplexShape.down_Rel] at hk; omega
  simp

lemma star_fstX_XIsoOfEq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K L' : ChainComplex.{_lu1, _lu0, 0} V ℤ} (φ : Quiver.Hom.{_lu1, max _lu0 _lu1} K L') (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) {i i' k : ℤ} (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) (h : Eq.{1} i i') {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HomologicalComplex.homotopyCofiber.{_lu1, _lu0, 0} φ) i') Z),
  Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} φ i k hk)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} (HomologicalComplex.homotopyCofiber.{_lu1, _lu0, 0} φ) h)) h_1))
    (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0}
      (CategoryTheory.Iso.hom.{_lu1, _lu0}
        (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} K
          (have this := Decidable.byContradiction fun (a : ¬Eq.{1} k (HSub.hSub.{0, 0, 0} i' 1)) => HSFormal.LTheory.LineData.star_mapFstX_XIsoOfEq._proof_1 h (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ i k) hk) a;
          this)))
      (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} φ i' (HSub.hSub.{0, 0, 0} i' 1) (of_eq_true (Eq.trans.{1} (ComplexShape.down_Rel.{0} ℤ i' (HSub.hSub.{0, 0, 0} i' 1)) (Eq.trans.{1} (congrFun'.{1, 1} (congrArg.{1, 1} Eq.{1} (sub_add_cancel.{0} i' 1)) i') (eq_self.{1} i')))))) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_fstX_XIsoOfEq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end ConeCast

namespace LineData

variable {A B : LTheory.InvCat} (L : LTheory.LineData A B)

section Kappa

variable {C D : ChainComplex A ℤ} (j : C ⟶ D)

private def κf (r : ℤ) : (L.cx (LTheory.cone j)).X r ⟶ (LTheory.cone (L.map j)).X r :=
  -(fstX (L.g (LTheory.cone j)) r (r - 1) (by simp) ≫ L.mapFstX j (r - 1) (r - 1 - 1) (by simp) ≫
      inlX (L.g C) (r - 1 - 1) (r - 1) (by simp) ≫ inlX (L.map j) (r - 1) r (by simp)) +
    sndX (L.g (LTheory.cone j)) r ≫ L.mapFstX j r (r - 1) (by simp) ≫ inrX (L.g C) (r - 1) ≫
      inlX (L.map j) (r - 1) r (by simp) +
    fstX (L.g (LTheory.cone j)) r (r - 1) (by simp) ≫ L.mapSndX j (r - 1) ≫
      inlX (L.g D) (r - 1) r (by simp) ≫ inrX (L.map j) r +
    sndX (L.g (LTheory.cone j)) r ≫ L.mapSndX j r ≫ inrX (L.g D) r ≫ inrX (L.map j) r

private def κinvf (r : ℤ) : (LTheory.cone (L.map j)).X r ⟶ (L.cx (LTheory.cone j)).X r :=
  -(fstX (L.map j) r (r - 1) (by simp) ≫ fstX (L.g C) (r - 1) (r - 1 - 1) (by simp) ≫
      L.mapInlX j (r - 1 - 1) (r - 1) (by simp) ≫ inlX (L.g (LTheory.cone j)) (r - 1) r (by simp)) +
    fstX (L.map j) r (r - 1) (by simp) ≫ sndX (L.g C) (r - 1) ≫
      L.mapInlX j (r - 1) r (by simp) ≫ inrX (L.g (LTheory.cone j)) r +
    sndX (L.map j) r ≫ fstX (L.g D) r (r - 1) (by simp) ≫ L.mapInrX j (r - 1) ≫
      inlX (L.g (LTheory.cone j)) (r - 1) r (by simp) +
    sndX (L.map j) r ≫ sndX (L.g D) r ≫ L.mapInrX j r ≫ inrX (L.g (LTheory.cone j)) r

lemma inlX_κf_κinvf (r : ℤ) :
    inlX (L.g (LTheory.cone j)) (r - 1) r (by simp) ≫ L.κf j r ≫ L.κinvf j r =
      inlX (L.g (LTheory.cone j)) (r - 1) r (by simp) := by
  apply L.ext_from_map_coneC j (r - 1) <;> apply ext_to_X (L.g (LTheory.cone j)) r (r - 1) (by simp)
  · apply L.ext_to_map_coneC j (r - 1) <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply L.ext_to_map_coneC j r <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply L.ext_to_map_coneC j (r - 1) <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply L.ext_to_map_coneC j r <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))

lemma inrX_κf_κinvf (r : ℤ) :
    inrX (L.g (LTheory.cone j)) r ≫ L.κf j r ≫ L.κinvf j r = inrX (L.g (LTheory.cone j)) r := by
  apply L.ext_from_map_coneC j r <;> apply ext_to_X (L.g (LTheory.cone j)) r (r - 1) (by simp)
  · apply L.ext_to_map_coneC j (r - 1) <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply L.ext_to_map_coneC j r <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply L.ext_to_map_coneC j (r - 1) <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply L.ext_to_map_coneC j r <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))

lemma κf_κinvf (r : ℤ) : L.κf j r ≫ L.κinvf j r = 𝟙 _ := by
  apply ext_from_X (L.g (LTheory.cone j)) (r - 1) r (by simp)
  · rw [inlX_κf_κinvf]; erw [comp_id]
  · rw [inrX_κf_κinvf]; erw [comp_id]

lemma inlX_κinvf_κf (r : ℤ) :
    inlX (L.map j) (r - 1) r (by simp) ≫ L.κinvf j r ≫ L.κf j r =
      inlX (L.map j) (r - 1) r (by simp) := by
  apply ext_from_X (L.g C) (r - 1 - 1) (r - 1) (by simp) <;>
    apply ext_to_X (L.map j) r (r - 1) (by simp)
  · apply ext_to_X (L.g C) (r - 1) (r - 1 - 1) (by simp) <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g D) r (r - 1) (by simp) <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g C) (r - 1) (r - 1 - 1) (by simp) <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g D) r (r - 1) (by simp) <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))

lemma inrX_κinvf_κf (r : ℤ) :
    inrX (L.map j) r ≫ L.κinvf j r ≫ L.κf j r = inrX (L.map j) r := by
  apply ext_from_X (L.g D) (r - 1) r (by simp) <;>
    apply ext_to_X (L.map j) r (r - 1) (by simp)
  · apply ext_to_X (L.g C) (r - 1) (r - 1 - 1) (by simp) <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g D) r (r - 1) (by simp) <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g C) (r - 1) (r - 1 - 1) (by simp) <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g D) r (r - 1) (by simp) <;> (simp only [κf, κinvf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))

lemma κinvf_κf (r : ℤ) : L.κinvf j r ≫ L.κf j r = 𝟙 _ := by
  apply ext_from_X (L.map j) (r - 1) r (by simp)
  · rw [inlX_κinvf_κf]; erw [comp_id]
  · rw [inrX_κinvf_κf]; erw [comp_id]

lemma inlX_κf_comm (r : ℤ) :
    inlX (L.g (LTheory.cone j)) (r - 1) r (by simp) ≫ L.κf j r ≫ (LTheory.cone (L.map j)).d r (r - 1) =
      inlX (L.g (LTheory.cone j)) (r - 1) r (by simp) ≫ (L.cx (LTheory.cone j)).d r (r - 1) ≫
        L.κf j (r - 1) := by
  apply L.ext_from_map_coneC j (r - 1) <;>
    apply ext_to_X (L.map j) (r - 1) (r - 1 - 1) (by simp)
  · apply ext_to_X (L.g C) (r - 1 - 1) (r - 1 - 1 - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g D) (r - 1) (r - 1 - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g C) (r - 1 - 1) (r - 1 - 1 - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g D) (r - 1) (r - 1 - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))

lemma inrX_κf_comm (r : ℤ) :
    inrX (L.g (LTheory.cone j)) r ≫ L.κf j r ≫ (LTheory.cone (L.map j)).d r (r - 1) =
      inrX (L.g (LTheory.cone j)) r ≫ (L.cx (LTheory.cone j)).d r (r - 1) ≫ L.κf j (r - 1) := by
  apply L.ext_from_map_coneC j r <;>
    apply ext_to_X (L.map j) (r - 1) (r - 1 - 1) (by simp)
  · apply ext_to_X (L.g C) (r - 1 - 1) (r - 1 - 1 - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g D) (r - 1) (r - 1 - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g C) (r - 1 - 1) (r - 1 - 1 - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g D) (r - 1) (r - 1 - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))

protected def κ : L.cx (LTheory.cone j) ≅ LTheory.cone (L.map j) :=
  Hom.isoOfComponents (fun r ↦ ⟨L.κf j r, L.κinvf j r, L.κf_κinvf j r, L.κinvf_κf j r⟩)
    fun r r' h ↦ by
      obtain rfl : r' = r - 1 := by simp only [ComplexShape.down_Rel] at h; omega
      exact ext_from_X (L.g (LTheory.cone j)) (r - 1) r (by simp) (by simpa using L.inlX_κf_comm j r)
        (by simpa using L.inrX_κf_comm j r)

@[simp] lemma κ_hom_f (r : ℤ) : (L.κ j).hom.f r = L.κf j r := rfl

@[simp] lemma κ_inv_f (r : ℤ) : (L.κ j).inv.f r = L.κinvf j r := rfl

section Natural

variable {C' D' : ChainComplex A ℤ} {j' : C' ⟶ D'} {m : C ⟶ C'} {n : D ⟶ D'}
  (h : m ≫ j' = j ≫ n)

include h in
lemma map_comp_map_eq : L.map m ≫ L.map j' = L.map j ≫ L.map n := by
  rw [← map_comp, h, map_comp]

lemma inlX_map_coneMap_κf (r : ℤ) :
    inlX (L.g (LTheory.cone j)) (r - 1) r (by simp) ≫ (L.map (LTheory.coneMap m n h)).f r ≫ L.κf j' r =
      inlX (L.g (LTheory.cone j)) (r - 1) r (by simp) ≫ L.κf j r ≫
        (LTheory.coneMap (L.map m) (L.map n) (L.map_comp_map_eq j h)).f r := by
  apply L.ext_from_map_coneC j (r - 1) <;> apply ext_to_X (L.map j') r (r - 1) (by simp)
  · apply ext_to_X (L.g C') (r - 1) (r - 1 - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g D') r (r - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g C') (r - 1) (r - 1 - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g D') r (r - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))

lemma inrX_map_coneMap_κf (r : ℤ) :
    inrX (L.g (LTheory.cone j)) r ≫ (L.map (LTheory.coneMap m n h)).f r ≫ L.κf j' r =
      inrX (L.g (LTheory.cone j)) r ≫ L.κf j r ≫
        (LTheory.coneMap (L.map m) (L.map n) (L.map_comp_map_eq j h)).f r := by
  apply L.ext_from_map_coneC j r <;> apply ext_to_X (L.map j') r (r - 1) (by simp)
  · apply ext_to_X (L.g C') (r - 1) (r - 1 - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g D') r (r - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g C') (r - 1) (r - 1 - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))
  · apply ext_to_X (L.g D') r (r - 1) (by simp) <;> (simp only [κf]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX])) <;> (try (erw [Category.id_comp]; (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [homotopyCofiber_d, comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, LTheory.LineData.mapInlX_mapFstX_assoc, LTheory.LineData.mapInlX_mapFstX, LTheory.LineData.mapInlX_mapFstX'_assoc, LTheory.LineData.mapInlX_mapFstX', LTheory.LineData.mapInlX_mapSndX_assoc, LTheory.LineData.mapInlX_mapSndX, LTheory.LineData.mapInrX_mapFstX_assoc, LTheory.LineData.mapInrX_mapFstX, LTheory.LineData.mapInrX_mapSndX_assoc, LTheory.LineData.mapInrX_mapSndX, LTheory.LineData.mapInlX_d'_assoc, LTheory.LineData.mapInlX_d', LTheory.LineData.mapInrX_d_assoc, LTheory.LineData.mapInrX_d, LTheory.LineData.mapInlX_sHomC_assoc, LTheory.LineData.mapInlX_sHomC, LTheory.LineData.mapInrX_sHomC_assoc, LTheory.LineData.mapInrX_sHomC, LTheory.LineData.mapFstX_sHomC_assoc, LTheory.LineData.mapFstX_sHomC, LTheory.LineData.mapSndX_sHomC_assoc, LTheory.LineData.mapSndX_sHomC, LTheory.LineData.sHomC_mapH_assoc, LTheory.LineData.sHomC_mapH, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.mapInlX_mapH_coneMap_assoc, LTheory.LineData.mapInlX_mapH_coneMap, LTheory.LineData.mapInrX_mapH_coneMap_assoc, LTheory.LineData.mapInrX_mapH_coneMap, LTheory.LineData.g_fC, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, sub_self, sub_zero, zero_sub, inlX_coneMap_f_assoc, inlX_coneMap_f, inrX_coneMap_f_assoc, inrX_coneMap_f, coneMap_f_fstX_assoc, coneMap_f_fstX, coneMap_f_sndX_assoc, coneMap_f_sndX]))) <;> (try rfl)))

lemma κ_natural : L.map (LTheory.coneMap m n h) ≫ (L.κ j').hom =
    (L.κ j).hom ≫ LTheory.coneMap (L.map m) (L.map n) (L.map_comp_map_eq j h) := by
  ext r
  apply ext_from_X (L.g (LTheory.cone j)) (r - 1) r (by simp)
  · simpa using L.inlX_map_coneMap_κf j h r
  · simpa using L.inrX_map_coneMap_κf j h r

end Natural

end Kappa

section Htpy

variable (a b : ℚ) (M : ℤ)

lemma htpy_hom {C D : ChainComplex A ℤ} {f f' : C ⟶ D} (H : Homotopy f f') (i i' : ℤ) :
    (L.htpy H).hom i i' = if hi : (ComplexShape.down ℤ).Rel i' i then
      -(fstX (L.g C) i (i - 1) (by simp) ≫ L.Δ.F.map (H.hom (i - 1) i) ≫ inlX (L.g D) i i' hi) +
        sndX (L.g C) i ≫ L.Δ.F.map (H.hom i i') ≫ inrX (L.g D) i'
    else 0 := rfl

lemma htpy_hom_succ {C D : ChainComplex A ℤ} {f f' : C ⟶ D} (H : Homotopy f f') (i : ℤ) :
    (L.htpy H).hom i (i + 1) =
      -(fstX (L.g C) i (i - 1) (by simp) ≫ L.Δ.F.map (H.hom (i - 1) i) ≫
        inlX (L.g D) i (i + 1) (by simp)) +
        sndX (L.g C) i ≫ L.Δ.F.map (H.hom i (i + 1)) ≫ inrX (L.g D) (i + 1) := by
  rw [htpy_hom, dif_pos (by simp)]

lemma htpy_hom_eq_zero {C D : ChainComplex A ℤ} {f f' : C ⟶ D} (H : Homotopy f f') {i i' : ℤ}
    (h : ¬ (ComplexShape.down ℤ).Rel i' i) : (L.htpy H).hom i i' = 0 := by
  rw [htpy_hom, dif_neg h]

lemma htpy_hom_congr {C D : ChainComplex A ℤ} {f f' g g' : C ⟶ D} {H : Homotopy f f'}
    {H' : Homotopy g g'} (h : H.hom = H'.hom) : (L.htpy H).hom = (L.htpy H').hom := by
  funext i i'; simp only [htpy_hom, h]

private def mapFam {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) (i j : ℤ) :
    (L.Δ.mapC C).X i ⟶ (L.Δ.mapC D).X j := L.Δ.F.map (F i j)

lemma htpy_hom_succC {C D : ChainComplex A ℤ} {f f' : C ⟶ D} (H : Homotopy f f') (i : ℤ) :
    (L.htpy H).hom i (i + 1) =
      -(fstX (L.g C) i (i - 1) (by simp) ≫ L.mapFam H.hom (i - 1) i ≫
        inlX (L.g D) i (i + 1) (by simp)) +
        sndX (L.g C) i ≫ L.mapFam H.hom i (i + 1) ≫ inrX (L.g D) (i + 1) :=
  L.htpy_hom_succ H i

lemma htpy_hom_of_relC {C D : ChainComplex A ℤ} {f f' : C ⟶ D} (H : Homotopy f f') {i i' : ℤ}
    (hi : (ComplexShape.down ℤ).Rel i' i) :
    (L.htpy H).hom i i' =
      -(fstX (L.g C) i (i - 1) (by simp) ≫ L.mapFam H.hom (i - 1) i ≫ inlX (L.g D) i i' hi) +
        sndX (L.g C) i ≫ L.mapFam H.hom i i' ≫ inrX (L.g D) i' := by
  rw [htpy_hom, dif_pos hi]; rfl

lemma sHomC_mapFam {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) (i j : ℤ) :
    L.sHomC C i ≫ L.mapFam F i j = L.mapFam F i j ≫ L.sHomC D j :=
  L.s_hom_map (F i j)

lemma sInvC_mapFam {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) (i j : ℤ) :
    L.sInvC C i ≫ L.mapFam F i j = L.mapFam F i j ≫ L.sInvC D j :=
  L.s_inv_map (F i j)

lemma sHomC_star_mapFam {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) (i j : ℤ) :
    B.inv.star (L.mapFam F i j) ≫ L.sHomC C i = L.sHomC D j ≫ B.inv.star (L.mapFam F i j) :=
  (L.s_hom_star_map (F i j)).symm

lemma sHomC_star_mapFam_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (F : (i j : ℤ) → C.X i ⟶ D.X j) (i j : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFam F i j)) (CategoryTheory.CategoryStruct.comp (L.sHomC C i) h) = CategoryTheory.CategoryStruct.comp (L.sHomC D j) (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFam F i j)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sHomC_star_mapFam _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sInvC_star_mapFam {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) (i j : ℤ) :
    B.inv.star (L.mapFam F i j) ≫ L.sInvC C i = L.sInvC D j ≫ B.inv.star (L.mapFam F i j) :=
  (L.s_inv_star_map (F i j)).symm

lemma sInvC_star_mapFam_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (F : (i j : ℤ) → C.X i ⟶ D.X j) (i j : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFam F i j)) (CategoryTheory.CategoryStruct.comp (L.sInvC C i) h) = CategoryTheory.CategoryStruct.comp (L.sInvC D j) (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFam F i j)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sInvC_star_mapFam _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma XIsoOfEq_mapFam {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) {a a' : ℤ}
    (h : a = a') (b : ℤ) :
    ((L.Δ.mapC C).XIsoOfEq h).hom ≫ L.mapFam F a' b = L.mapFam F a b := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp]

lemma mapFam_XIsoOfEq {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) (a : ℤ)
    {b b' : ℤ} (h : b = b') :
    L.mapFam F a b ≫ ((L.Δ.mapC D).XIsoOfEq h).hom = L.mapFam F a b' := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, comp_id]

lemma XIsoOfEq_star_mapFam {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j)
    {b b' : ℤ} (h : b = b') (a : ℤ) :
    ((L.Δ.mapC D).XIsoOfEq h).hom ≫ B.inv.star (L.mapFam F a b') = B.inv.star (L.mapFam F a b) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp]

lemma XIsoOfEq_star_mapFam_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (F : (i j : ℤ) → C.X i ⟶ D.X j) {b b' : ℤ} (h : b = b') (a : ℤ) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X a ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ D) h).hom (CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFam F a b')) h_1) = CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFam F a b)) h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.XIsoOfEq_star_mapFam _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapFam_XIsoOfEq {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) (b : ℤ)
    {a a' : ℤ} (h : a = a') :
    B.inv.star (L.mapFam F a b) ≫ ((L.Δ.mapC C).XIsoOfEq h).hom = B.inv.star (L.mapFam F a' b) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, comp_id]

lemma star_mapFam_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (F : (i j : ℤ) → C.X i ⟶ D.X j) (b : ℤ) {a a' : ℤ} (h : a = a') {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X a' ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFam F a b)) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) h).hom h_1) = CategoryTheory.CategoryStruct.comp (B.inv.star (L.mapFam F a' b)) h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapFam_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualXIso_hom_XIsoOfEq (M : ℤ) (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    (L.dualXIso M C a).hom ≫ ((L.Δ.mapC (Compression.dualComplex A.inv M C)).XIsoOfEq h).hom =
      ((L.Δ.mapC C).XIsoOfEq (show M - a = M - b by omega)).hom ≫ (L.dualXIso M C b).hom := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id]

lemma dualXIso_hom_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.Compression.dualComplex A.inv M C)).X b ⟶ Z),
  CategoryTheory.CategoryStruct.comp (L.dualXIso M C a).hom (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.Compression.dualComplex A.inv M C)) h).hom h_1) =
    CategoryTheory.CategoryStruct.comp
      (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C)
          (have this := Decidable.byContradiction fun (a_1 : ¬M - a = M - b) => HSFormal.LTheory.LineData.dualXIso_hom_XIsoOfEq._proof_1 M h a_1;
          this)).hom
      (CategoryTheory.CategoryStruct.comp (L.dualXIso M C b).hom h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.dualXIso_hom_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualXIso_hom_mapFam_dual {C D : ChainComplex A ℤ} {f f' : C ⟶ D}
    (H : Homotopy f f') (r r' : ℤ) :
    (L.dualXIso M D r).hom ≫ L.mapFam (Compression.dualHomotopy A.inv M H).hom r r' =
      ((r + 1).negOnePow • B.inv.star (L.mapFam H.hom (M - r') (M - r))) ≫ (L.dualXIso M C r').hom := by
  change 𝟙 _ ≫ L.Δ.F.map ((Compression.dualHomotopy A.inv M H).hom r r') =
    ((r + 1).negOnePow • B.inv.star (L.Δ.F.map (H.hom (M - r') (M - r)))) ≫ 𝟙 _
  rw [dualHomotopy_hom, id_comp, comp_id, Units.smul_def, Functor.map_zsmul, ← Units.smul_def,
    L.Δ.map_star]

lemma dualXIso_hom_mapFam_dual_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (M : ℤ) {C D : ChainComplex A.carrier ℤ} {f f' : C ⟶ D} (H : Homotopy f f') (r r' : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.Compression.dualComplex A.inv M C)).X r' ⟶ Z), CategoryTheory.CategoryStruct.comp (L.dualXIso M D r).hom (CategoryTheory.CategoryStruct.comp (L.mapFam (HSFormal.Compression.dualHomotopy A.inv M H).hom r r') h) = CategoryTheory.CategoryStruct.comp ((r + 1).negOnePow • B.inv.star (L.mapFam H.hom (M - r') (M - r))) (CategoryTheory.CategoryStruct.comp (L.dualXIso M C r').hom h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.dualXIso_hom_mapFam_dual _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapH_mapFam_mapH {C D C' D' : ChainComplex A ℤ} {f f' : C ⟶ D} (H : Homotopy f f')
    (e : C' ⟶ C) (e' : D ⟶ D') (i j : ℤ) :
    (L.Δ.mapH e).f i ≫ L.mapFam H.hom i j ≫ (L.Δ.mapH e').f j =
      L.mapFam ((H.compRight e').compLeft e).hom i j := by
  change L.Δ.F.map (e.f i) ≫ L.Δ.F.map (H.hom i j) ≫ L.Δ.F.map (e'.f j) =
    L.Δ.F.map (e.f i ≫ H.hom i j ≫ e'.f j)
  rw [← Functor.map_comp, ← Functor.map_comp]

set_option maxHeartbeats 400000 in

lemma θ_natural_htpy {C D : ChainComplex A ℤ} {f f' : C ⟶ D} (H : Homotopy f f') (r r' : ℤ) :
    (Compression.dualHomotopy B.inv (M + 1) (L.htpy H)).hom r r' ≫ (L.θ a b M C).f r' =
      (L.θ a b M D).f r ≫ (L.htpy (Compression.dualHomotopy A.inv M H)).hom r r' := by
  by_cases hr : (ComplexShape.down ℤ).Rel r' r
  · obtain rfl : r' = r + 1 := by simp only [ComplexShape.down_Rel] at hr; omega
    rw [dualHomotopy_hom, L.htpy_hom_of_relC (i := M + 1 - (r + 1)) (i' := M + 1 - r) H (by (first | omega | (simp only [ComplexShape.down_Rel]; omega))),
      htpy_hom_succC]
    apply LTheory.cone.ext_star (J := B.inv) (L.g D) _ _ (down_rel_sub M r)
    all_goals apply ext_to_X (L.g (Compression.dualComplex A.inv M C)) (r + 1) r (by simp)
    all_goals simp only [θ_f, B.inv.star_add, B.inv.star_neg, B.inv.star_comp,
      B.inv.star_units_smul, B.inv.star_star, dualXIso_hom_mapFam_dual,
      dualXIso_hom_mapFam_dual_assoc, dualXIso_hom_XIsoOfEq, dualXIso_hom_XIsoOfEq_assoc,
      sHomC_star_mapFam, sHomC_star_mapFam_assoc, sInvC_star_mapFam, sInvC_star_mapFam_assoc,
      XIsoOfEq_star_mapFam, XIsoOfEq_star_mapFam_assoc,
      star_mapFam_XIsoOfEq, star_mapFam_XIsoOfEq_assoc]
    all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    all_goals try simp only [dualXIso_hom_mapFam_dual, dualXIso_hom_mapFam_dual_assoc,
      dualXIso_hom_XIsoOfEq, dualXIso_hom_XIsoOfEq_assoc,
      sHomC_star_mapFam, sHomC_star_mapFam_assoc, sInvC_star_mapFam, sInvC_star_mapFam_assoc,
      ← sHomC_XIsoOfEq_assoc, ← sInvC_XIsoOfEq_assoc,
      XIsoOfEq_star_mapFam, XIsoOfEq_star_mapFam_assoc,
      star_mapFam_XIsoOfEq, star_mapFam_XIsoOfEq_assoc,
      Linear.smul_comp, Linear.comp_smul, Linear.units_smul_comp, Linear.comp_units_smul,
      smul_neg, units_smul_units_smul_self, neg_neg, neg_comp, comp_neg,
      Int.negOnePow_succ, negOnePow_sub_one', Units.neg_smul, units_smul_rat_smul, assoc]
    all_goals abel
  · rw [(Compression.dualHomotopy B.inv (M + 1) (L.htpy H)).zero r r' hr,
      (L.htpy (Compression.dualHomotopy A.inv M H)).zero r r' hr, zero_comp, comp_zero]

lemma htpy_comp_hom {C D C' D' : ChainComplex A ℤ} {f f' : C ⟶ D} (H : Homotopy f f')
    (e : C' ⟶ C) (e' : D ⟶ D') (i i' : ℤ) :
    (L.map e).f i ≫ (L.htpy H).hom i i' ≫ (L.map e').f i' =
      (L.htpy ((H.compRight e').compLeft e)).hom i i' := by
  by_cases hi : (ComplexShape.down ℤ).Rel i' i
  · obtain rfl : i' = i + 1 := by simp only [ComplexShape.down_Rel] at hi; omega
    rw [htpy_hom_succC, htpy_hom_succC]
    apply ext_from_X (L.g C') (i - 1) i (by simp)
    all_goals apply ext_to_X (L.g D') (i + 1) i (by simp)
    all_goals simp only [comp_add, add_comp, assoc, comp_neg, neg_comp,
      inlX_mapC_assoc, inrX_mapC_assoc, mapC_fstX, mapC_sndX,
      inlX_fstX_assoc, inlX_sndX_assoc, inrX_fstX_assoc, inrX_sndX_assoc, inlX_fstX, inlX_sndX,
      inrX_fstX, inrX_sndX, zero_comp, comp_zero, add_zero, zero_add, neg_zero, comp_id,
      mapH_mapFam_mapH]
  · rw [htpy_hom_eq_zero _ _ hi, htpy_hom_eq_zero _ _ hi, zero_comp, comp_zero]

end Htpy

lemma htpy_hom_of_rel {C D : ChainComplex A ℤ} {f f' : C ⟶ D} (H : Homotopy f f') {i i' : ℤ}
    (hi : (ComplexShape.down ℤ).Rel i' i) :
    (L.htpy H).hom i i' =
      -(fstX (L.g C) i (i - 1) (by simp) ≫ L.Δ.F.map (H.hom (i - 1) i) ≫ inlX (L.g D) i i' hi) +
        sndX (L.g C) i ≫ L.Δ.F.map (H.hom i i') ≫ inrX (L.g D) i' := by
  rw [htpy_hom, dif_pos hi]

lemma htpy_compRight_hom {C D D' : ChainComplex A ℤ} {f f' : C ⟶ D} (H : Homotopy f f')
    (e : D ⟶ D') (i i' : ℤ) :
    (L.htpy H).hom i i' ≫ (L.map e).f i' = (L.htpy (H.compRight e)).hom i i' := by
  have := L.htpy_comp_hom H (𝟙 C) e i i'
  rw [map_id, id_f] at this
  erw [id_comp] at this
  rw [this]
  exact congrFun (congrFun (L.htpy_hom_congr (by ext; simp)) i) i'

variable {N : ℤ}

private def pairδφ (X : LTheory.SymPair A.inv N) :
    Homotopy (Compression.dualHom B.inv (N + 1) (L.map X.j) ≫ (L.sym X.bd).φ ≫ L.map X.j) 0 :=
  LTheory.homotopyCongr ((L.htpy X.δφ).compLeft (L.θs N X.D))
    (by simp only [sym_φ, map_comp, assoc]; rw [θ_natural_assoc])
    (by rw [map_zero, comp_zero])

lemma pairδφ_hom (X : LTheory.SymPair A.inv N) (r r' : ℤ) :
    (L.pairδφ X).hom r r' = (L.θs N X.D).f r ≫ (L.htpy X.δφ).hom r r' := rfl

lemma pairδφ_kar (X : LTheory.SymPair A.inv N) (r r' : ℤ) :
    (Compression.dualHom B.inv (N + 1) (L.map X.pD)).f r ≫ (L.pairδφ X).hom r r' ≫ (L.map X.pD).f r' =
      (L.pairδφ X).hom r r' := by
  have e := congrArg (fun φ ↦ φ.f r) (L.θ_natural (1 / 2) (1 / 2) N X.pD)
  simp only [comp_f] at e
  rw [pairδφ_hom]
  dsimp only [LineData.θs] at e ⊢
  simp only [assoc]
  rw [reassoc_of% e, L.htpy_comp_hom]
  congr 1
  refine congrFun (congrFun (L.htpy_hom_congr ?_) r) r'
  funext i k
  simp only [Homotopy.compLeft_hom, Homotopy.compRight_hom, assoc]
  exact X.δφ_kar i k

lemma mapC_XIsoOfEq_hom (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    ((L.Δ.mapC C).XIsoOfEq h).hom = L.Δ.F.map (C.XIsoOfEq h).hom := by
  subst h; simp; rfl

lemma dualXIso_hom_mapH_relDuality (X : LTheory.SymPair A.inv N) (r : ℤ) :
    (L.dualXIso (N + 1) (LTheory.cone X.j) r).hom ≫ (L.Δ.mapH (LTheory.relDuality X.δφ)).f r =
      B.inv.star (L.mapInrX X.j (N + 1 - r)) ≫
        ((L.Δ.mapC X.D).XIsoOfEq (show N + 1 - r = N - (r - 1) by omega)).hom ≫
        (L.dualXIso N X.D (r - 1)).hom ≫ L.mapFam X.δφ.hom (r - 1) r +
      (r + 1).negOnePow • (B.inv.star (L.mapInlX X.j (N - r) (N + 1 - r) (down_rel_sub N r)) ≫
        (L.dualXIso N X.bd.C r).hom ≫ (L.Δ.mapH X.bd.φ).f r ≫ (L.Δ.mapH X.j).f r) := by
  change 𝟙 _ ≫ L.Δ.F.map (A.inv.star (inrX X.j (N + 1 - r)) ≫
      (X.D.XIsoOfEq _).hom ≫ X.δφ.hom (r - 1) r +
      (r + 1).negOnePow • A.inv.star (inlX X.j (N - r) (N + 1 - r) (down_rel_sub N r)) ≫
        X.bd.φ.f r ≫ X.j.f r) = _
  rw [id_comp, Functor.map_add, Functor.map_comp, Functor.map_comp, Units.smul_def,
    Functor.map_zsmul, ← Units.smul_def, Functor.map_comp, Functor.map_comp,
    L.Δ.map_star, L.Δ.map_star]
  change B.inv.star (L.Δ.F.map (inrX X.j (N + 1 - r))) ≫
      L.Δ.F.map (X.D.XIsoOfEq _).hom ≫ L.Δ.F.map (X.δφ.hom (r - 1) r) +
    (r + 1).negOnePow • (B.inv.star (L.Δ.F.map (inlX X.j (N - r) (N + 1 - r) (down_rel_sub N r))) ≫
      L.Δ.F.map (X.bd.φ.f r) ≫ L.Δ.F.map (X.j.f r)) =
    B.inv.star (L.Δ.F.map (inrX X.j (N + 1 - r))) ≫
      ((L.Δ.mapC X.D).XIsoOfEq _).hom ≫ 𝟙 _ ≫ L.Δ.F.map (X.δφ.hom (r - 1) r) +
    (r + 1).negOnePow • (B.inv.star (L.Δ.F.map (inlX X.j (N - r) (N + 1 - r) (down_rel_sub N r))) ≫
      𝟙 _ ≫ L.Δ.F.map (X.bd.φ.f r) ≫ L.Δ.F.map (X.j.f r))
  simp only [mapC_XIsoOfEq_hom]
  erw [id_comp, id_comp]
  rfl

set_option maxHeartbeats 400000 in
lemma relDuality_pair_fst (X : LTheory.SymPair A.inv N) (r : ℤ) :
    B.inv.star (fstX (L.map X.j) (N + 1 + 1 - r) (N + 1 - r) (down_rel_sub (N + 1) r)) ≫
        (LTheory.relDuality (L.pairδφ X)).f r =
      B.inv.star (fstX (L.map X.j) (N + 1 + 1 - r) (N + 1 - r) (down_rel_sub (N + 1) r)) ≫
        (-(Compression.dualHom B.inv (N + 1 + 1) (L.κ X.j).hom ≫ L.θs (N + 1) (LTheory.cone X.j) ≫
          L.map (LTheory.relDuality X.δφ))).f r := by
  apply LTheory.cone.ext_star (J := B.inv) (L.g X.bd.C) _ _ (down_rel_sub N r) <;>
    apply ext_to_X (L.g X.D) r (r - 1) (by simp)
  all_goals simp only [relDuality_f, LTheory.relTop, pairδφ_hom, sym_φ, θ_f, κ_hom_f, κf,
    neg_f_apply, comp_f, dualHom_f]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, smul_add, smul_neg, smul_zero, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, one_smul, zero_smul, add_smul, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_comp, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, star_rat_smul, Compression.StrictInvolution.star_zero, Compression.StrictInvolution.star_id, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.star_mapFstX_star_mapInlX_assoc, LTheory.LineData.star_mapFstX_star_mapInlX, LTheory.LineData.star_mapFstX_star_mapInlX'_assoc, LTheory.LineData.star_mapFstX_star_mapInlX', LTheory.LineData.star_mapFstX_star_mapInrX_assoc, LTheory.LineData.star_mapFstX_star_mapInrX, LTheory.LineData.star_mapSndX_star_mapInlX_assoc, LTheory.LineData.star_mapSndX_star_mapInlX, LTheory.LineData.star_mapSndX_star_mapInrX_assoc, LTheory.LineData.star_mapSndX_star_mapInrX, LTheory.LineData.star_mapFstX_sHomC_assoc, LTheory.LineData.star_mapFstX_sHomC, LTheory.LineData.star_mapFstX_sInvC_assoc, LTheory.LineData.star_mapFstX_sInvC, LTheory.LineData.star_mapSndX_sHomC_assoc, LTheory.LineData.star_mapSndX_sHomC, LTheory.LineData.star_mapSndX_sInvC_assoc, LTheory.LineData.star_mapSndX_sInvC, LTheory.LineData.star_mapFstX_XIsoOfEq_assoc, LTheory.LineData.star_mapFstX_XIsoOfEq, LTheory.LineData.star_mapSndX_XIsoOfEq_assoc, LTheory.LineData.star_mapSndX_XIsoOfEq, LTheory.LineData.dualXIso_hom_mapH_relDuality, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.dualXIso_hom_XIsoOfEq_assoc, LTheory.LineData.dualXIso_hom_XIsoOfEq, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, Int.negOnePow_succ, negOnePow_sub_one', Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, dualHom_f, comp_f, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, LTheory.LineData.htpy_hom_of_relC, relDuality_f, LTheory.relTop])) <;> (try rfl))
  all_goals abel

set_option maxHeartbeats 400000 in
lemma relDuality_pair_snd (X : LTheory.SymPair A.inv N) (r : ℤ) :
    B.inv.star (sndX (L.map X.j) (N + 1 + 1 - r)) ≫ (LTheory.relDuality (L.pairδφ X)).f r =
      B.inv.star (sndX (L.map X.j) (N + 1 + 1 - r)) ≫
        (-(Compression.dualHom B.inv (N + 1 + 1) (L.κ X.j).hom ≫ L.θs (N + 1) (LTheory.cone X.j) ≫
          L.map (LTheory.relDuality X.δφ))).f r := by
  apply LTheory.cone.ext_star (J := B.inv) (L.g X.D) _ _ (down_rel_sub (N + 1) r) <;>
    apply ext_to_X (L.g X.D) r (r - 1) (by simp)
  all_goals simp only [relDuality_f, LTheory.relTop, pairδφ_hom, sym_φ, θ_f, κ_hom_f, κf,
    neg_f_apply, comp_f, dualHom_f]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, smul_add, smul_neg, smul_zero, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, one_smul, zero_smul, add_smul, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_comp, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, star_rat_smul, Compression.StrictInvolution.star_zero, Compression.StrictInvolution.star_id, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.star_mapFstX_star_mapInlX_assoc, LTheory.LineData.star_mapFstX_star_mapInlX, LTheory.LineData.star_mapFstX_star_mapInlX'_assoc, LTheory.LineData.star_mapFstX_star_mapInlX', LTheory.LineData.star_mapFstX_star_mapInrX_assoc, LTheory.LineData.star_mapFstX_star_mapInrX, LTheory.LineData.star_mapSndX_star_mapInlX_assoc, LTheory.LineData.star_mapSndX_star_mapInlX, LTheory.LineData.star_mapSndX_star_mapInrX_assoc, LTheory.LineData.star_mapSndX_star_mapInrX, LTheory.LineData.star_mapFstX_sHomC_assoc, LTheory.LineData.star_mapFstX_sHomC, LTheory.LineData.star_mapFstX_sInvC_assoc, LTheory.LineData.star_mapFstX_sInvC, LTheory.LineData.star_mapSndX_sHomC_assoc, LTheory.LineData.star_mapSndX_sHomC, LTheory.LineData.star_mapSndX_sInvC_assoc, LTheory.LineData.star_mapSndX_sInvC, LTheory.LineData.star_mapFstX_XIsoOfEq_assoc, LTheory.LineData.star_mapFstX_XIsoOfEq, LTheory.LineData.star_mapSndX_XIsoOfEq_assoc, LTheory.LineData.star_mapSndX_XIsoOfEq, LTheory.LineData.dualXIso_hom_mapH_relDuality, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.dualXIso_hom_XIsoOfEq_assoc, LTheory.LineData.dualXIso_hom_XIsoOfEq, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, Int.negOnePow_succ, negOnePow_sub_one', Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, dualHom_f, comp_f, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, LTheory.LineData.htpy_hom_of_relC, relDuality_f, LTheory.relTop])) <;> (try rfl))
  all_goals abel

lemma relDuality_pair (X : LTheory.SymPair A.inv N) :
    LTheory.relDuality (L.pairδφ X) = -(Compression.dualHom B.inv (N + 1 + 1) (L.κ X.j).hom ≫
      L.θs (N + 1) (LTheory.cone X.j) ≫ L.map (LTheory.relDuality X.δφ)) := by
  ext r
  exact LTheory.cone.ext_star (J := B.inv) (L.map X.j) _ _ (down_rel_sub (N + 1) r)
    (L.relDuality_pair_fst X r) (L.relDuality_pair_snd X r)

lemma pairδφ_symm (X : LTheory.SymPair A.inv N) : LTheory.IsSymmHomotopy B.inv (N + 1) (L.pairδφ X) := by
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
  funext r r'
  have e₁ := congrArg (fun φ ↦ φ.f r') (L.θs_transpose N X.D)
  simp only [comp_f, dualHom_f] at e₁
  have e₂ := L.θ_natural_htpy (1 / 2) (1 / 2) N X.δφ r r'
  rw [dualHomotopy_hom] at e₂
  have e₃ := L.htpy_compRight_hom (Compression.dualHomotopy A.inv N X.δφ) (LTheory.bidual A.inv N X.D).hom r r'
  have e₄ := congrFun (congrFun (L.htpy_hom_congr (H := (Compression.dualHomotopy A.inv N X.δφ).compRight
    (LTheory.bidual A.inv N X.D).hom) (H' := X.δφ) (by rw [← X.symm, LTheory.transposeHomotopy])) r) r'
  simp only [LTheory.transposeHomFamily, pairδφ_hom, B.inv.star_comp, assoc, Linear.units_smul_comp]
  rw [e₁, ← Linear.units_smul_comp]
  dsimp only [LineData.θs] at e₂ ⊢
  rw [reassoc_of% e₂, e₃, e₄]

lemma θ_conj {M : ℤ} {C : ChainComplex A ℤ} (f : C ⟶ C) :
    L.θ 1 0 M C ≫ L.map (Compression.dualHom A.inv M f) ≫ (L.θIso M C).inv =
      Compression.dualHom B.inv (M + 1) (L.map f) := by
  rw [← θIso_inv_natural, ← θIso_hom, Iso.hom_inv_id_assoc]

protected abbrev pair (X : LTheory.SymPair A.inv N) : LTheory.SymPair B.inv (N + 1) where
  bd := L.sym X.bd
  D := L.cx X.D
  pD := L.map X.pD
  pD_idem := by rw [← map_comp, X.pD_idem]
  support := L.map_supportedIn X.support
  j := L.map X.j
  j_kar := by rw [sym_p, ← map_comp, ← map_comp, X.j_kar]
  δφ := L.pairδφ X
  δφ_kar := L.pairδφ_kar X
  symm := L.pairδφ_symm X
  poincare := by
    have h := ((((L.isKarEquiv_θ_map X.poincare).conjIso (L.θIso (N + 1) (LTheory.cone X.j)).symm).of_homotopy
      (((L.θsHtpy (N + 1) (LTheory.cone X.j)).symm).compRight
        (L.map (LTheory.relDuality X.δφ)))).conjIso (LTheory.dualIso B.inv (N + 1 + 1) (L.κ X.j)).symm).neg
    rw [Iso.symm_inv, dualIso_hom, ← relDuality_pair] at h
    convert h using 1; any_goals rfl
    simp only [Iso.symm_inv, Iso.symm_hom, dualIso_hom, dualIso_inv, θIso_hom, assoc, θ_conj,
      ← dualHom_comp]
    congr 1
    rw [L.κ_natural X.j (comm_of_kar X.bd.p_idem X.pD_idem X.j_kar), Iso.inv_hom_id_assoc]

@[simp] lemma pair_bd (X : LTheory.SymPair A.inv N) : (L.pair X).bd = L.sym X.bd := rfl

lemma NullCobordant.sym {P : LTheory.SymPoincare A.inv N} (h : LTheory.NullCobordant P) :
    LTheory.NullCobordant (L.sym P) := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨L.pair X, rfl⟩

end LineData

namespace LineData

variable {A B : LTheory.InvCat} (L : LTheory.LineData A B)

private def transfer (N : ℤ) : LTheory.Lconc A N →+ LTheory.Lconc B (N + 1) :=
  LTheory.Lconc.lift (fun P ↦ LTheory.Lconc.cls (L.sym P))
    (fun P Q b ↦ by
      rw [LTheory.Lconc.cls_eq_of_isometry (L.symSumIsometry P Q _
        fun r ↦ (LTheory.Lconc.ub (L.sym P) (L.sym Q) r).toBinaryBicone), LTheory.Lconc.cls_sum])
    (fun _ hP ↦ LTheory.Lconc.cls_eq_zero (LineData.NullCobordant.sym L hP))

@[simp]
lemma transfer_cls {N : ℤ} (P : LTheory.SymPoincare A.inv N) :
    L.transfer N (LTheory.Lconc.cls P) = LTheory.Lconc.cls (L.sym P) :=
  LTheory.Lconc.lift_cls _ _ _ P

end LineData

protected def Lconc.tensorLine (A : LTheory.InvCat) (N : ℤ) : LTheory.Lconc A N →+ LTheory.Lconc A.cz (N + 1) :=
  (CZ.lineData A).transfer N

@[simp]
lemma Lconc.tensorLine_cls {A : LTheory.InvCat} {N : ℤ} (P : LTheory.SymPoincare A.inv N) :
    LTheory.Lconc.tensorLine A N (LTheory.Lconc.cls P) = LTheory.Lconc.cls ((CZ.lineData A).sym P) :=
  LTheory.LineData.transfer_cls _ P

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.LineNatural
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

section FunctorCone

variable {V W : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V] [Category W]
  [Preadditive W] [HasBinaryBiproducts W] (F : V ⥤ W) [F.Additive]
  {K L' : ChainComplex V ℤ} (φ : K ⟶ L')

lemma ext_from_functor_cone {i k : ℤ} (h : (ComplexShape.down ℤ).Rel i k) {Z : W}
    {f g : F.obj ((homotopyCofiber φ).X i) ⟶ Z}
    (h₁ : F.map (inlX φ k i h) ≫ f = F.map (inlX φ k i h) ≫ g)
    (h₂ : F.map (inrX φ i) ≫ f = F.map (inrX φ i) ≫ g) : f = g := by
  have e (x : F.obj ((homotopyCofiber φ).X i) ⟶ Z) : x = F.map (fstX φ i k h) ≫
      F.map (inlX φ k i h) ≫ x + F.map (sndX φ i) ≫ F.map (inrX φ i) ≫ x := by
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← add_comp, ← Functor.map_add,
      ← LTheory.cone.id_X]
    simp
  rw [e f, e g, h₁, h₂]

lemma ext_to_functor_cone {i k : ℤ} (h : (ComplexShape.down ℤ).Rel i k) {Z : W}
    {f g : Z ⟶ F.obj ((homotopyCofiber φ).X i)}
    (h₁ : f ≫ F.map (fstX φ i k h) = g ≫ F.map (fstX φ i k h))
    (h₂ : f ≫ F.map (sndX φ i) = g ≫ F.map (sndX φ i)) : f = g := by
  have e (x : Z ⟶ F.obj ((homotopyCofiber φ).X i)) : x = x ≫ F.map (fstX φ i k h) ≫
      F.map (inlX φ k i h) + x ≫ F.map (sndX φ i) ≫ F.map (inrX φ i) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← comp_add, ← Functor.map_add, ← LTheory.cone.id_X]
    simp
  rw [e f, e g, reassoc_of% h₁, reassoc_of% h₂]

variable (J : Compression.StrictInvolution V)

lemma ext_from_functor_cone_star {i k : ℤ} (h : (ComplexShape.down ℤ).Rel i k) {Z : W}
    {f g : F.obj ((homotopyCofiber φ).X i) ⟶ Z}
    (h₁ : F.map (J.star (fstX φ i k h)) ≫ f = F.map (J.star (fstX φ i k h)) ≫ g)
    (h₂ : F.map (J.star (sndX φ i)) ≫ f = F.map (J.star (sndX φ i)) ≫ g) : f = g := by
  have e (x : F.obj ((homotopyCofiber φ).X i) ⟶ Z) : x = F.map (J.star (inlX φ k i h)) ≫
      F.map (J.star (fstX φ i k h)) ≫ x + F.map (J.star (inrX φ i)) ≫
        F.map (J.star (sndX φ i)) ≫ x := by
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← add_comp, ← Functor.map_add,
      ← J.star_comp, ← J.star_comp, ← J.star_add, ← LTheory.cone.id_X]
    simp
  rw [e f, e g, h₁, h₂]

end FunctorCone

section ConeComparison

variable {V W : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V] [Category W]
  [Preadditive W] [HasBinaryBiproducts W] {J : Compression.StrictInvolution V} {J' : Compression.StrictInvolution W}
  (Ψ : LTheory.InvFunctor J J') {K L' : ChainComplex V ℤ} (φ : K ⟶ L')

@[simp]
lemma coneComparison_f_map_fstX {i k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) :
    (Ψ.coneComparison φ).f i ≫ Ψ.F.map (fstX φ i k hk) = fstX (Ψ.mapH φ) i k hk := by
  let g : (Ψ.mapC (LTheory.cone φ)).X i ⟶ (Ψ.mapC K).X k := Ψ.F.map (fstX φ i k hk)
  change (Ψ.coneComparison φ).f i ≫ g = fstX (Ψ.mapH φ) i k hk
  apply ext_from_X (Ψ.mapH φ) k i hk
  · rw [← assoc, Ψ.inlX_coneComparison_f, inlX_fstX]
    change Ψ.F.map (inlX φ k i hk) ≫ Ψ.F.map (fstX φ i k hk) = 𝟙 _
    rw [← Functor.map_comp, inlX_fstX, CategoryTheory.Functor.map_id]
  · rw [← assoc, Ψ.inrX_coneComparison_f, inrX_fstX]
    change Ψ.F.map (inrX φ i) ≫ Ψ.F.map (fstX φ i k hk) = 0
    rw [← Functor.map_comp, inrX_fstX, Functor.map_zero]

@[simp]
lemma coneComparison_f_map_sndX (i : ℤ) :
    (Ψ.coneComparison φ).f i ≫ Ψ.F.map (sndX φ i) = sndX (Ψ.mapH φ) i := by
  let g : (Ψ.mapC (LTheory.cone φ)).X i ⟶ (Ψ.mapC L').X i := Ψ.F.map (sndX φ i)
  change (Ψ.coneComparison φ).f i ≫ g = sndX (Ψ.mapH φ) i
  apply ext_from_X (Ψ.mapH φ) (i - 1) i (by simp)
  · rw [← assoc, Ψ.inlX_coneComparison_f, inlX_sndX]
    change Ψ.F.map (inlX φ (i - 1) i (by simp)) ≫ Ψ.F.map (sndX φ i) = 0
    rw [← Functor.map_comp, inlX_sndX, Functor.map_zero]
  · rw [← assoc, Ψ.inrX_coneComparison_f, inrX_sndX]
    change Ψ.F.map (inrX φ i) ≫ Ψ.F.map (sndX φ i) = 𝟙 _
    rw [← Functor.map_comp, inrX_sndX, CategoryTheory.Functor.map_id]

end ConeComparison

namespace LineData

variable {A B A' B' : LTheory.InvCat}

protected structure Hom (L : LTheory.LineData A B) (L' : LTheory.LineData A' B') where
  
  Φ : A ⟶ A'
  
  Ψ : B ⟶ B'
  
  η : LTheory.InvCat.UnitaryIso (L.Δ ≫ Ψ) (Φ ≫ L'.Δ)
  s_comm : ∀ X, Ψ.F.map (L.s.iso.hom.app X) ≫ η.iso.hom.app X =
    η.iso.hom.app X ≫ L'.s.iso.hom.app (Φ.F.obj X)

namespace Hom

variable {L : LTheory.LineData A B} {L' : LTheory.LineData A' B'} (h : LineData.Hom L L')

private abbrev ηh (X : A) : h.Ψ.F.obj (L.Δ.F.obj X) ⟶ L'.Δ.F.obj (h.Φ.F.obj X) := h.η.iso.hom.app X

private abbrev ηi (X : A) : L'.Δ.F.obj (h.Φ.F.obj X) ⟶ h.Ψ.F.obj (L.Δ.F.obj X) := h.η.iso.inv.app X

@[simp]
lemma ηh_ηi (X : A) : h.ηh X ≫ h.ηi X = 𝟙 _ := h.η.iso.hom_inv_id_app X

@[simp]
lemma ηi_ηh (X : A) : h.ηi X ≫ h.ηh X = 𝟙 _ := h.η.iso.inv_hom_id_app X

@[simp] lemma ηi_ηh_assoc : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') (X : A.carrier) {Z : B'.carrier} (h_1 : L'.Δ.F.obj (h.Φ.F.obj X) ⟶ Z), CategoryTheory.CategoryStruct.comp (h.ηi X) (CategoryTheory.CategoryStruct.comp (h.ηh X) h_1) = h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.Hom.ηi_ηh _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma s_comm' (X : A) : h.Ψ.F.map (L.s.iso.hom.app X) ≫ h.ηh X =
    h.ηh X ≫ L'.s.iso.hom.app (h.Φ.F.obj X) := h.s_comm X

protected instance (X : A) : IsIso (h.ηh X) := ⟨⟨h.ηi X, h.ηh_ηi X, h.ηi_ηh X⟩⟩

protected instance (X : A) : IsIso (h.ηi X) := ⟨⟨h.ηh X, h.ηi_ηh X, h.ηh_ηi X⟩⟩

@[simp]
lemma star_ηh (X : A) : B'.inv.star (h.ηh X) = h.ηi X := h.η.star_hom X

@[simp]
lemma star_ηi (X : A) : B'.inv.star (h.ηi X) = h.ηh X := h.η.star_inv X

lemma ηi_map {X Y : A} (f : X ⟶ Y) :
    h.ηi X ≫ h.Ψ.F.map (L.Δ.F.map f) = L'.Δ.F.map (h.Φ.F.map f) ≫ h.ηi Y :=
  (h.η.iso.inv.naturality f).symm

lemma map_ηh {X Y : A} (f : X ⟶ Y) :
    h.Ψ.F.map (L.Δ.F.map f) ≫ h.ηh Y = h.ηh X ≫ L'.Δ.F.map (h.Φ.F.map f) :=
  h.η.iso.hom.naturality f

lemma ηi_s_hom (X : A) :
    h.ηi X ≫ h.Ψ.F.map (L.s.iso.hom.app X) = L'.s.iso.hom.app (h.Φ.F.obj X) ≫ h.ηi X := by
  rw [← cancel_mono (h.ηh X), assoc, h.s_comm', ηi_ηh_assoc, assoc, ηi_ηh, comp_id]

lemma ηi_s_hom_assoc : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') (X : A.carrier) {Z : B'.carrier} (h_1 : h.Ψ.F.obj (L.Δ.F.obj X) ⟶ Z), CategoryTheory.CategoryStruct.comp (h.ηi X) (CategoryTheory.CategoryStruct.comp (h.Ψ.F.map (L.s.iso.hom.app X)) h_1) = CategoryTheory.CategoryStruct.comp (L'.s.iso.hom.app (h.Φ.F.obj X)) (CategoryTheory.CategoryStruct.comp (h.ηi X) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.Hom.ηi_s_hom _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ηi_s_inv (X : A) :
    h.ηi X ≫ h.Ψ.F.map (L.s.iso.inv.app X) = L'.s.iso.inv.app (h.Φ.F.obj X) ≫ h.ηi X := by
  rw [← cancel_epi (L'.s.iso.hom.app (h.Φ.F.obj X)), ← ηi_s_hom_assoc, ← Functor.map_comp,
    s_hom_inv, CategoryTheory.Functor.map_id, comp_id, s_hom_inv_assoc]

variable (C : ChainComplex A ℤ)

private def ηC : L'.Δ.mapC (h.Φ.mapC C) ⟶ h.Ψ.mapC (L.Δ.mapC C) where
  f i := h.ηi (C.X i)
  comm' i j _ := by
    simp only [LTheory.InvFunctor.mapC, Functor.mapHomologicalComplex_obj_d]
    exact h.ηi_map (C.d i j)

@[simp] lemma ηC_f : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') (C : ChainComplex A.carrier ℤ) (i : ℤ), (h.ηC C).f i = h.ηi (C.X i) := by intros; rfl
private def ηC' : h.Ψ.mapC (L.Δ.mapC C) ⟶ L'.Δ.mapC (h.Φ.mapC C) where
  f i := h.ηh (C.X i)
  comm' i j _ := by
    simp only [LTheory.InvFunctor.mapC, Functor.mapHomologicalComplex_obj_d]
    exact (h.map_ηh (C.d i j)).symm

@[simp] lemma ηC'_f : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') (C : ChainComplex A.carrier ℤ) (i : ℤ), (h.ηC' C).f i = h.ηh (C.X i) := by intros; rfl
lemma ηC_comp_g : h.ηC C ≫ h.Ψ.mapH (L.g C) = L'.g (h.Φ.mapC C) ≫ h.ηC C := by
  ext i
  change h.ηi (C.X i) ≫ h.Ψ.F.map (L.s.iso.hom.app (C.X i) - 𝟙 (L.Δ.F.obj (C.X i))) =
    (L'.s.iso.hom.app (h.Φ.F.obj (C.X i)) - 𝟙 (L'.Δ.F.obj (h.Φ.F.obj (C.X i)))) ≫ h.ηi (C.X i)
  rw [Functor.map_sub, CategoryTheory.Functor.map_id, comp_sub, sub_comp, comp_id, id_comp,
    ηi_s_hom]

lemma ηC'_comp_g : h.ηC' C ≫ L'.g (h.Φ.mapC C) = h.Ψ.mapH (L.g C) ≫ h.ηC' C := by
  ext i
  change h.ηh (C.X i) ≫ (L'.s.iso.hom.app (h.Φ.F.obj (C.X i)) - 𝟙 (L'.Δ.F.obj (h.Φ.F.obj (C.X i)))) =
    h.Ψ.F.map (L.s.iso.hom.app (C.X i) - 𝟙 (L.Δ.F.obj (C.X i))) ≫ h.ηh (C.X i)
  rw [Functor.map_sub, CategoryTheory.Functor.map_id, comp_sub, sub_comp, comp_id, id_comp,
    h.s_comm']

private def cmp : L'.cx (h.Φ.mapC C) ⟶ h.Ψ.mapC (L.cx C) :=
  LTheory.coneMap (h.ηC C) (h.ηC C) (h.ηC_comp_g C) ≫ h.Ψ.coneComparison (L.g C)

protected instance : IsIso (h.cmp C) := by
  have : IsIso (LTheory.coneMap (h.ηC C) (h.ηC C) (h.ηC_comp_g C)) :=
    ⟨LTheory.coneMap (h.ηC' C) (h.ηC' C) (h.ηC'_comp_g C), by
      rw [coneMap_comp, ← coneMap_id]; congr 1 <;> ext r <;> exact h.ηi_ηh (C.X r), by
      rw [coneMap_comp, ← coneMap_id]; congr 1 <;> ext r <;> exact h.ηh_ηi (C.X r)⟩
  rw [cmp]; infer_instance

variable {C}

@[simp]
lemma inlX_cmp {i k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) :
    inlX (L'.g (h.Φ.mapC C)) k i hk ≫ (h.cmp C).f i =
      h.ηi (C.X k) ≫ h.Ψ.F.map (inlX (L.g C) k i hk) := by
  simp [cmp]; rfl

@[simp] lemma inlX_cmp_assoc : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') {C : ChainComplex A.carrier ℤ} {i k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) {Z : B'.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC h.Ψ (L.cx C)).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inlX (L'.g (HSFormal.LTheory.InvFunctor.mapC h.Φ C)) k i hk) (CategoryTheory.CategoryStruct.comp ((h.cmp C).f i) h_1) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (h.ηi (C.X k)) (h.Ψ.F.map (HomologicalComplex.homotopyCofiber.inlX (L.g C) k i hk))) h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.Hom.inlX_cmp _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inrX_cmp (i : ℤ) :
    inrX (L'.g (h.Φ.mapC C)) i ≫ (h.cmp C).f i = h.ηi (C.X i) ≫ h.Ψ.F.map (inrX (L.g C) i) := by
  simp [cmp]; rfl

@[simp] lemma inrX_cmp_assoc : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') {C : ChainComplex A.carrier ℤ} (i : ℤ) {Z : B'.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC h.Ψ (L.cx C)).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inrX (L'.g (HSFormal.LTheory.InvFunctor.mapC h.Φ C)) i) (CategoryTheory.CategoryStruct.comp ((h.cmp C).f i) h_1) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (h.ηi (C.X i)) (h.Ψ.F.map (HomologicalComplex.homotopyCofiber.inrX (L.g C) i))) h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.Hom.inrX_cmp _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma cmp_map_fstX {i k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) :
    (h.cmp C).f i ≫ h.Ψ.F.map (fstX (L.g C) i k hk) =
      fstX (L'.g (h.Φ.mapC C)) i k hk ≫ h.ηi (C.X k) := by
  rw [cmp, comp_f]; erw [assoc, coneComparison_f_map_fstX, coneMap_f_fstX]; rfl

@[simp]
lemma cmp_map_sndX (i : ℤ) :
    (h.cmp C).f i ≫ h.Ψ.F.map (sndX (L.g C) i) = sndX (L'.g (h.Φ.mapC C)) i ≫ h.ηi (C.X i) := by
  rw [cmp, comp_f]; erw [assoc, coneComparison_f_map_sndX, coneMap_f_sndX]; rfl

private def mapFstX (C : ChainComplex A ℤ) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    (h.Ψ.mapC (L.cx C)).X i ⟶ h.Ψ.F.obj ((L.Δ.mapC C).X k) := h.Ψ.F.map (fstX (L.g C) i k hk)

private def mapSndX (C : ChainComplex A ℤ) (i : ℤ) :
    (h.Ψ.mapC (L.cx C)).X i ⟶ h.Ψ.F.obj ((L.Δ.mapC C).X i) := h.Ψ.F.map (sndX (L.g C) i)

private lemma cmp_mapFstX (C : ChainComplex A ℤ) {i k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) :
    (h.cmp C).f i ≫ h.mapFstX C i k hk = fstX (L'.g (h.Φ.mapC C)) i k hk ≫ h.ηi (C.X k) :=
  h.cmp_map_fstX hk

private lemma cmp_mapSndX (C : ChainComplex A ℤ) (i : ℤ) :
    (h.cmp C).f i ≫ h.mapSndX C i = sndX (L'.g (h.Φ.mapC C)) i ≫ h.ηi (C.X i) :=
  h.cmp_map_sndX i

private lemma mapH_mapFstX {C D : ChainComplex A ℤ} (f : C ⟶ D) {i k : ℤ}
    (hk : (ComplexShape.down ℤ).Rel i k) :
    (h.Ψ.mapH (L.map f)).f i ≫ h.mapFstX D i k hk =
      h.Ψ.F.map ((L.map f).f i ≫ fstX (L.g D) i k hk) :=
  (Functor.map_comp _ _ _).symm

private lemma mapH_mapSndX {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    (h.Ψ.mapH (L.map f)).f i ≫ h.mapSndX D i =
      h.Ψ.F.map ((L.map f).f i ≫ sndX (L.g D) i) :=
  (Functor.map_comp _ _ _).symm

lemma cmp_natural {D : ChainComplex A ℤ} (f : C ⟶ D) :
    h.cmp C ≫ h.Ψ.mapH (L.map f) = L'.map (h.Φ.mapH f) ≫ h.cmp D := by
  ext i
  have h11 : inlX (L.g C) (i - 1) i (by simp) ≫ (L.map f).f i ≫ fstX (L.g D) i (i - 1) (by simp) =
      (L.Δ.mapH f).f (i - 1) := by rw [inlX_mapC_assoc, inlX_fstX, comp_id]
  have h12 : inlX (L.g C) (i - 1) i (by simp) ≫ (L.map f).f i ≫ sndX (L.g D) i = 0 := by
    rw [inlX_mapC_assoc, inlX_sndX, comp_zero]
  have h21 : inrX (L.g C) i ≫ (L.map f).f i ≫ fstX (L.g D) i (i - 1) (by simp) = 0 := by
    rw [inrX_mapC_assoc, inrX_fstX, comp_zero]
  have h22 : inrX (L.g C) i ≫ (L.map f).f i ≫ sndX (L.g D) i = (L.Δ.mapH f).f i := by
    rw [inrX_mapC_assoc, inrX_sndX, comp_id]
  have r11 : inlX (L'.g (h.Φ.mapC C)) (i - 1) i (by simp) ≫ (L'.map (h.Φ.mapH f)).f i ≫
      fstX (L'.g (h.Φ.mapC D)) i (i - 1) (by simp) = (L'.Δ.mapH (h.Φ.mapH f)).f (i - 1) := by
    rw [inlX_mapC_assoc, inlX_fstX, comp_id]
  have r12 : inlX (L'.g (h.Φ.mapC C)) (i - 1) i (by simp) ≫ (L'.map (h.Φ.mapH f)).f i ≫
      sndX (L'.g (h.Φ.mapC D)) i = 0 := by rw [inlX_mapC_assoc, inlX_sndX, comp_zero]
  have r21 : inrX (L'.g (h.Φ.mapC C)) i ≫ (L'.map (h.Φ.mapH f)).f i ≫
      fstX (L'.g (h.Φ.mapC D)) i (i - 1) (by simp) = 0 := by rw [inrX_mapC_assoc, inrX_fstX, comp_zero]
  have r22 : inrX (L'.g (h.Φ.mapC C)) i ≫ (L'.map (h.Φ.mapH f)).f i ≫
      sndX (L'.g (h.Φ.mapC D)) i = (L'.Δ.mapH (h.Φ.mapH f)).f i := by
    rw [inrX_mapC_assoc, inrX_sndX, comp_id]
  apply ext_from_X (L'.g (h.Φ.mapC C)) (i - 1) i (by simp)
  all_goals apply ext_to_functor_cone h.Ψ.F (L.g D) (k := i - 1) (by simp)
  · change (_ ≫ _) ≫ h.mapFstX D i (i - 1) (by simp) = (_ ≫ _) ≫ h.mapFstX D i (i - 1) (by simp)
    simp only [comp_f, assoc]
    rw [inlX_cmp_assoc, mapH_mapFstX]
    erw [assoc, ← Functor.map_comp, h11]
    rw [cmp_mapFstX]
    erw [reassoc_of% r11]
    exact h.ηi_map (f.f (i - 1))
  · change (_ ≫ _) ≫ h.mapSndX D i = (_ ≫ _) ≫ h.mapSndX D i
    simp only [comp_f, assoc]
    rw [inlX_cmp_assoc, mapH_mapSndX]
    erw [assoc, ← Functor.map_comp, h12, Functor.map_zero, comp_zero]
    rw [cmp_mapSndX]
    erw [reassoc_of% r12, zero_comp]; rfl
  · change (_ ≫ _) ≫ h.mapFstX D i (i - 1) (by simp) = (_ ≫ _) ≫ h.mapFstX D i (i - 1) (by simp)
    simp only [comp_f, assoc]
    rw [inrX_cmp_assoc, mapH_mapFstX]
    erw [assoc, ← Functor.map_comp, h21, Functor.map_zero, comp_zero]
    rw [cmp_mapFstX]
    erw [reassoc_of% r21, zero_comp]; rfl
  · change (_ ≫ _) ≫ h.mapSndX D i = (_ ≫ _) ≫ h.mapSndX D i
    simp only [comp_f, assoc]
    rw [inrX_cmp_assoc, mapH_mapSndX]
    erw [assoc, ← Functor.map_comp, h22]
    rw [cmp_mapSndX]
    erw [reassoc_of% r22]
    exact h.ηi_map (f.f i)

section Theta

lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.InvFunctor.map_rat_smul' {X Y : B} (q : ℚ) (f : X ⟶ Y) :
    h.Ψ.F.map (q • f) = q • h.Ψ.F.map f :=
  map_rat_smul (h.Ψ.F.mapAddHom : (X ⟶ Y) →+ _) q f

lemma map_rat_smul {X Y : B} (q : ℚ) (f : X ⟶ Y) : h.Ψ.F.map (q • f) = q • h.Ψ.F.map f :=
  _root_.map_rat_smul (h.Ψ.F.mapAddHom : (X ⟶ Y) →+ _) q f

lemma ηh_s_hom (X : A) :
    h.ηh X ≫ L'.s.iso.hom.app (h.Φ.F.obj X) = h.Ψ.F.map (L.s.iso.hom.app X) ≫ h.ηh X :=
  (h.s_comm X).symm

lemma ηh_s_hom_assoc : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') (X : A.carrier) {Z : B'.carrier} (h_1 : L'.Δ.F.obj (h.Φ.F.obj X) ⟶ Z), CategoryTheory.CategoryStruct.comp (h.ηh X) (CategoryTheory.CategoryStruct.comp (L'.s.iso.hom.app (h.Φ.F.obj X)) h_1) = CategoryTheory.CategoryStruct.comp (h.Ψ.F.map (L.s.iso.hom.app X)) (CategoryTheory.CategoryStruct.comp (h.ηh X) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.Hom.ηh_s_hom _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ηh_s_inv (X : A) :
    h.ηh X ≫ L'.s.iso.inv.app (h.Φ.F.obj X) = h.Ψ.F.map (L.s.iso.inv.app X) ≫ h.ηh X := by
  have := h.ηi_s_inv X
  rw [← cancel_epi (h.ηi X), ηi_ηh_assoc, reassoc_of% this, ηi_ηh, comp_id]

lemma ηh_s_inv_assoc : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') (X : A.carrier) {Z : B'.carrier} (h_1 : L'.Δ.F.obj (h.Φ.F.obj X) ⟶ Z), CategoryTheory.CategoryStruct.comp (h.ηh X) (CategoryTheory.CategoryStruct.comp (L'.s.iso.inv.app (h.Φ.F.obj X)) h_1) = CategoryTheory.CategoryStruct.comp (h.Ψ.F.map (L.s.iso.inv.app X)) (CategoryTheory.CategoryStruct.comp (h.ηh X) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.Hom.ηh_s_inv _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ηh_map {X Y : A} (f : X ⟶ Y) :
    h.ηh X ≫ L'.Δ.F.map (h.Φ.F.map f) = h.Ψ.F.map (L.Δ.F.map f) ≫ h.ηh Y :=
  (h.map_ηh f).symm

lemma ηh_map_assoc : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') {X Y : A.carrier} (f : X ⟶ Y) {Z : B'.carrier} (h_1 : L'.Δ.F.obj (h.Φ.F.obj Y) ⟶ Z), CategoryTheory.CategoryStruct.comp (h.ηh X) (CategoryTheory.CategoryStruct.comp (L'.Δ.F.map (h.Φ.F.map f)) h_1) = CategoryTheory.CategoryStruct.comp (h.Ψ.F.map (L.Δ.F.map f)) (CategoryTheory.CategoryStruct.comp (h.ηh Y) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.Hom.ηh_map _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapC_XIsoOfEq_hom' {V W : Type*} [Category V] [Preadditive V] [Category W]
    [Preadditive W] (F : V ⥤ W) [F.Additive] (C : ChainComplex V ℤ) {a b : ℤ} (hab : a = b) :
    (((F.mapHomologicalComplex _).obj C).XIsoOfEq hab).hom = F.map (C.XIsoOfEq hab).hom := by
  subst hab; simp; rfl

lemma star_map_fstX_star_cmp (C : ChainComplex A ℤ) {i k : ℤ}
    (hk : (ComplexShape.down ℤ).Rel i k) :
    h.Ψ.F.map (B.inv.star (fstX (L.g C) i k hk)) ≫ B'.inv.star ((h.cmp C).f i) =
      h.ηh (C.X k) ≫ B'.inv.star (fstX (L'.g (h.Φ.mapC C)) i k hk) := by
  rw [h.Ψ.map_star]; erw [← B'.inv.star_comp, cmp_map_fstX, B'.inv.star_comp, star_ηi]; rfl

lemma star_map_sndX_star_cmp (C : ChainComplex A ℤ) (i : ℤ) :
    h.Ψ.F.map (B.inv.star (sndX (L.g C) i)) ≫ B'.inv.star ((h.cmp C).f i) =
      h.ηh (C.X i) ≫ B'.inv.star (sndX (L'.g (h.Φ.mapC C)) i) := by
  rw [h.Ψ.map_star]; erw [← B'.inv.star_comp, cmp_map_sndX, B'.inv.star_comp, star_ηi]; rfl

private def mapStarFstX (C : ChainComplex A ℤ) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    h.Ψ.F.obj ((L.Δ.mapC C).X k) ⟶ (h.Ψ.mapC (L.cx C)).X i :=
  h.Ψ.F.map (B.inv.star (fstX (L.g C) i k hk))

private def mapStarSndX (C : ChainComplex A ℤ) (i : ℤ) :
    h.Ψ.F.obj ((L.Δ.mapC C).X i) ⟶ (h.Ψ.mapC (L.cx C)).X i :=
  h.Ψ.F.map (B.inv.star (sndX (L.g C) i))

private lemma mapStarFstX_star_cmp (C : ChainComplex A ℤ) {i k : ℤ}
    (hk : (ComplexShape.down ℤ).Rel i k) :
    h.mapStarFstX C i k hk ≫ B'.inv.star ((h.cmp C).f i) =
      h.ηh (C.X k) ≫ B'.inv.star (fstX (L'.g (h.Φ.mapC C)) i k hk) :=
  h.star_map_fstX_star_cmp C hk

private lemma mapStarFstX_star_cmp_assoc : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') (C : ChainComplex A.carrier ℤ) {i k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) {Z : B'.carrier} (h_1 : (L'.cx (HSFormal.LTheory.InvFunctor.mapC h.Φ C)).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.LineData.Hom.mapStarFstX h C i k hk) (CategoryTheory.CategoryStruct.comp (B'.inv.star ((h.cmp C).f i)) h_1) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (h.ηh (C.X k)) (B'.inv.star (HomologicalComplex.homotopyCofiber.fstX (L'.g (HSFormal.LTheory.InvFunctor.mapC h.Φ C)) i k hk))) h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.Hom.mapStarFstX_star_cmp _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  try erw [CategoryTheory.Category.assoc] at _e
  exact _e
private lemma mapStarSndX_star_cmp (C : ChainComplex A ℤ) (i : ℤ) :
    h.mapStarSndX C i ≫ B'.inv.star ((h.cmp C).f i) =
      h.ηh (C.X i) ≫ B'.inv.star (sndX (L'.g (h.Φ.mapC C)) i) :=
  h.star_map_sndX_star_cmp C i

private lemma mapStarSndX_star_cmp_assoc : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') (C : ChainComplex A.carrier ℤ) (i : ℤ) {Z : B'.carrier} (h_1 : (L'.cx (HSFormal.LTheory.InvFunctor.mapC h.Φ C)).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.LineData.Hom.mapStarSndX h C i) (CategoryTheory.CategoryStruct.comp (B'.inv.star ((h.cmp C).f i)) h_1) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (h.ηh (C.X i)) (B'.inv.star (HomologicalComplex.homotopyCofiber.sndX (L'.g (HSFormal.LTheory.InvFunctor.mapC h.Φ C)) i))) h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.Hom.mapStarSndX_star_cmp _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  try erw [CategoryTheory.Category.assoc] at _e
  exact _e
lemma map_θ (a b : ℚ) (M : ℤ) (C : ChainComplex A ℤ) :
    h.Ψ.mapDual (L.θ a b M C) = Compression.dualHom B'.inv (M + 1) (h.cmp C) ≫ L'.θ a b M (h.Φ.mapC C) ≫
      L'.map (h.Φ.mapDualIso M C).inv ≫ h.cmp (Compression.dualComplex A.inv M C) := by
  ext r
  have h1 : B.inv.star (fstX (L.g C) (M + 1 - r) (M - r) (down_rel_sub M r)) ≫
      (L.θ a b M C).f r ≫ fstX (L.g (Compression.dualComplex A.inv M C)) r (r - 1) (by simp) = 0 := by
    simp only [θ_f]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
  have h2 : B.inv.star (fstX (L.g C) (M + 1 - r) (M - r) (down_rel_sub M r)) ≫
      (L.θ a b M C).f r ≫ sndX (L.g (Compression.dualComplex A.inv M C)) r =
      r.negOnePow • (a • 𝟙 _ + b • L.sHomC C (M - r)) ≫ (L.dualXIso M C r).hom := by
    simp only [θ_f]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
  have h3 : B.inv.star (sndX (L.g C) (M + 1 - r)) ≫
      (L.θ a b M C).f r ≫ fstX (L.g (Compression.dualComplex A.inv M C)) r (r - 1) (by simp) =
      ((L.Δ.mapC C).XIsoOfEq (show M + 1 - r = M - (r - 1) by omega)).hom ≫
        (a • L.sInvC C (M - (r - 1)) + b • 𝟙 _) ≫ (L.dualXIso M C (r - 1)).hom := by
    simp only [θ_f]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
  have h4 : B.inv.star (sndX (L.g C) (M + 1 - r)) ≫
      (L.θ a b M C).f r ≫ sndX (L.g (Compression.dualComplex A.inv M C)) r = 0 := by
    simp only [θ_f]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
  apply ext_from_functor_cone_star h.Ψ.F (L.g C) B.inv (down_rel_sub M r) <;>
    apply ext_to_functor_cone h.Ψ.F (L.g (Compression.dualComplex A.inv M C)) (k := r - 1) (by simp)
  all_goals
    change (h.Ψ.F.map _ ≫ h.Ψ.F.map ((L.θ a b M C).f r)) ≫ h.Ψ.F.map _ = _
    rw [assoc, ← Functor.map_comp, ← Functor.map_comp]
    try rw [h1]
    try rw [h2]
    try rw [h3]
    try rw [h4]
  · rw [Functor.map_zero]
    symm
    change (h.mapStarFstX C (M + 1 - r) (M - r) (down_rel_sub M r) ≫ _) ≫
      h.mapFstX (Compression.dualComplex A.inv M C) r (r - 1) (by simp) = _
    simp only [comp_f, dualHom_f, assoc]
    rw [mapStarFstX_star_cmp_assoc, cmp_mapFstX]
    erw [assoc, LTheory.LineData.mapC_fstX_assoc]
    have hr : B'.inv.star (fstX (L'.g (h.Φ.mapC C)) (M + 1 - r) (M - r) (down_rel_sub M r)) ≫
        (L'.θ a b M (h.Φ.mapC C)).f r ≫ fstX (L'.g (Compression.dualComplex A'.inv M (h.Φ.mapC C))) r (r - 1) (by simp) = 0 := by
      simp only [θ_f]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    erw [reassoc_of% hr, zero_comp, comp_zero]; rfl
  · symm
    change (h.mapStarFstX C (M + 1 - r) (M - r) (down_rel_sub M r) ≫ _) ≫
      h.mapSndX (Compression.dualComplex A.inv M C) r = _
    simp only [comp_f, dualHom_f, assoc]
    rw [mapStarFstX_star_cmp_assoc, cmp_mapSndX]
    erw [assoc, LTheory.LineData.mapC_sndX_assoc]
    have hr : B'.inv.star (fstX (L'.g (h.Φ.mapC C)) (M + 1 - r) (M - r) (down_rel_sub M r)) ≫
        (L'.θ a b M (h.Φ.mapC C)).f r ≫ sndX (L'.g (Compression.dualComplex A'.inv M (h.Φ.mapC C))) r =
        r.negOnePow • (a • 𝟙 _ + b • L'.sHomC (h.Φ.mapC C) (M - r)) ≫ (L'.dualXIso M (h.Φ.mapC C) r).hom := by
      simp only [θ_f]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    erw [reassoc_of% hr]
    change h.ηh (C.X (M - r)) ≫ (r.negOnePow • (a • 𝟙 (L'.Δ.F.obj (h.Φ.F.obj (C.X (M - r)))) +
          b • L'.s.iso.hom.app (h.Φ.F.obj (C.X (M - r)))) ≫ 𝟙 (L'.Δ.F.obj (h.Φ.F.obj (C.X (M - r))))) ≫
        L'.Δ.F.map (𝟙 _) ≫ h.ηi (C.X (M - r)) =
      h.Ψ.F.map (r.negOnePow • (a • 𝟙 (L.Δ.F.obj (C.X (M - r))) + b • L.s.iso.hom.app (C.X (M - r))) ≫
        𝟙 (L.Δ.F.obj (C.X (M - r))))
    simp only [Functor.map_units_smul, Functor.map_comp, Functor.map_add, map_rat_smul,
      CategoryTheory.Functor.map_id, comp_id, id_comp, Linear.comp_units_smul,
      Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, comp_add, add_comp, assoc,
      ηh_s_hom_assoc, ηh_ηi]
  · symm
    change (h.mapStarSndX C (M + 1 - r) ≫ _) ≫
      h.mapFstX (Compression.dualComplex A.inv M C) r (r - 1) (by simp) = _
    simp only [comp_f, dualHom_f, assoc]
    rw [mapStarSndX_star_cmp_assoc, cmp_mapFstX]
    erw [assoc, LTheory.LineData.mapC_fstX_assoc]
    have hr : B'.inv.star (sndX (L'.g (h.Φ.mapC C)) (M + 1 - r)) ≫
        (L'.θ a b M (h.Φ.mapC C)).f r ≫ fstX (L'.g (Compression.dualComplex A'.inv M (h.Φ.mapC C))) r (r - 1) (by simp) =
        ((L'.Δ.mapC (h.Φ.mapC C)).XIsoOfEq (show M + 1 - r = M - (r - 1) by omega)).hom ≫
          (a • L'.sInvC (h.Φ.mapC C) (M - (r - 1)) + b • 𝟙 _) ≫ (L'.dualXIso M (h.Φ.mapC C) (r - 1)).hom := by
      simp only [θ_f]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    erw [reassoc_of% hr]
    change h.ηh (C.X (M + 1 - r)) ≫
        ((L'.Δ.mapC (h.Φ.mapC C)).XIsoOfEq (show M + 1 - r = M - (r - 1) by omega)).hom ≫
          (a • L'.s.iso.inv.app (h.Φ.F.obj (C.X (M - (r - 1)))) +
            b • 𝟙 (L'.Δ.F.obj (h.Φ.F.obj (C.X (M - (r - 1)))))) ≫
          𝟙 (L'.Δ.F.obj (h.Φ.F.obj (C.X (M - (r - 1))))) ≫
          L'.Δ.F.map (𝟙 _) ≫ h.ηi (C.X (M - (r - 1))) =
      h.Ψ.F.map (((L.Δ.mapC C).XIsoOfEq (show M + 1 - r = M - (r - 1) by omega)).hom ≫
        (a • L.s.iso.inv.app (C.X (M - (r - 1))) + b • 𝟙 (L.Δ.F.obj (C.X (M - (r - 1))))) ≫
        𝟙 (L.Δ.F.obj (C.X (M - (r - 1)))))
    rw [mapC_XIsoOfEq_hom, mapC_XIsoOfEq_hom', mapC_XIsoOfEq_hom]
    change h.ηh (C.X (M + 1 - r)) ≫
        L'.Δ.F.map (h.Φ.F.map (C.XIsoOfEq (show M + 1 - r = M - (r - 1) by omega)).hom) ≫
          (a • L'.s.iso.inv.app (h.Φ.F.obj (C.X (M - (r - 1)))) +
            b • 𝟙 (L'.Δ.F.obj (h.Φ.F.obj (C.X (M - (r - 1)))))) ≫
          𝟙 (L'.Δ.F.obj (h.Φ.F.obj (C.X (M - (r - 1))))) ≫
          L'.Δ.F.map (𝟙 _) ≫ h.ηi (C.X (M - (r - 1))) =
      h.Ψ.F.map (L.Δ.F.map (C.XIsoOfEq (show M + 1 - r = M - (r - 1) by omega)).hom ≫
        (a • L.s.iso.inv.app (C.X (M - (r - 1))) + b • 𝟙 (L.Δ.F.obj (C.X (M - (r - 1))))) ≫
        𝟙 (L.Δ.F.obj (C.X (M - (r - 1)))))
    simp only [Functor.map_comp, Functor.map_add, map_rat_smul, CategoryTheory.Functor.map_id,
      comp_id, id_comp, Linear.comp_smul, Linear.smul_comp, comp_add, add_comp, assoc,
      ηh_map_assoc, ηh_s_inv_assoc, ηh_ηi]
  · rw [Functor.map_zero]
    symm
    change (h.mapStarSndX C (M + 1 - r) ≫ _) ≫ h.mapSndX (Compression.dualComplex A.inv M C) r = _
    simp only [comp_f, dualHom_f, assoc]
    rw [mapStarSndX_star_cmp_assoc, cmp_mapSndX]
    erw [assoc, LTheory.LineData.mapC_sndX_assoc]
    have hr : B'.inv.star (sndX (L'.g (h.Φ.mapC C)) (M + 1 - r)) ≫
        (L'.θ a b M (h.Φ.mapC C)).f r ≫ sndX (L'.g (Compression.dualComplex A'.inv M (h.Φ.mapC C))) r = 0 := by
      simp only [θ_f]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    erw [reassoc_of% hr, zero_comp, comp_zero]; rfl

end Theta

end Hom

lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.InvFunctor.mapDual_comp_mapH {V W : Type*} [Category V] [Preadditive V]
    [Category W] [Preadditive W] {J : Compression.StrictInvolution V} {J' : Compression.StrictInvolution W}
    (Φ : LTheory.InvFunctor J J') {N : ℤ} {C D E : ChainComplex V ℤ} (φ : Compression.dualComplex J N C ⟶ D)
    (g : D ⟶ E) : Φ.mapDual (φ ≫ g) = Φ.mapDual φ ≫ Φ.mapH g := by
  ext; simp; rfl

namespace Hom

variable {L : LTheory.LineData A B} {L' : LTheory.LineData A' B'} (h : LineData.Hom L L') {N : ℤ}

protected def symMapIsometry (P : LTheory.SymPoincare A.inv N) :
    (L'.sym (P.map h.Φ)).HomotopyIsometry ((L.sym P).map h.Ψ) :=
  .ofIso (asIso (h.cmp P.C)) (by simpa using h.cmp_natural P.p) (by
    simp only [asIso_hom, sym_φ, LTheory.SymPoincare.map_φ, LTheory.InvFunctor.mapDual_comp_mapH, map_θ, assoc]
    rw [h.cmp_natural, ← map_comp_assoc, ← LTheory.InvFunctor.mapDual_eq])

lemma cls_sym_map (P : LTheory.SymPoincare A.inv N) :
    LTheory.Lconc.cls (L'.sym (P.map h.Φ)) = LTheory.Lconc.cls ((L.sym P).map h.Ψ) :=
  LTheory.Lconc.cls_eq_of_isometry (h.symMapIsometry P)

lemma transfer_map (x : LTheory.Lconc A N) :
    L'.transfer N (LTheory.Lconc.map h.Φ x) = LTheory.Lconc.map h.Ψ (L.transfer N x) := by
  obtain ⟨P, rfl⟩ := LTheory.Lconc.cls_surjective x
  simp [h.cls_sym_map]

end Hom

end LineData

namespace LineData

variable {A B : LTheory.InvCat} (L : LTheory.LineData A B)

lemma htpy_relTop {N : ℤ} {D : ChainComplex A ℤ} {f g : Compression.dualComplex A.inv N D ⟶ D}
    (H : Homotopy f g) (T : Compression.dualComplex A.inv (N + 1) D ⟶ D)
    (hT : ∀ r, T.f r = (D.XIsoOfEq (show N + 1 - r = N - (r - 1) by omega)).hom ≫ H.hom (r - 1) r)
    (r : ℤ) :
    ((L.cx D).XIsoOfEq (show N + 1 + 1 - r = N + 1 - (r - 1) by omega)).hom ≫
        (L.θs N D).f (r - 1) ≫ (L.htpy H).hom (r - 1) r =
      -((L.θs (N + 1) D).f r ≫ (L.map T).f r) := by
  have hTC : ∀ k, (L.dualXIso (N + 1) D k).hom ≫ (L.Δ.mapH T).f k =
      ((L.Δ.mapC D).XIsoOfEq (show N + 1 - k = N - (k - 1) by omega)).hom ≫
        (L.dualXIso N D (k - 1)).hom ≫ L.mapFam H.hom (k - 1) k := fun k ↦ by
    change 𝟙 _ ≫ L.Δ.F.map (T.f k) = ((L.Δ.mapC D).XIsoOfEq _).hom ≫ 𝟙 _ ≫ L.Δ.F.map (H.hom (k - 1) k)
    rw [id_comp, hT k, Functor.map_comp, mapC_XIsoOfEq_hom]; erw [id_comp]; rfl
  apply LTheory.cone.ext_star (J := B.inv) (L.g D) _ _ (down_rel_sub (N + 1) r) <;>
    apply ext_to_X (L.g D) r (r - 1) (by simp)
  all_goals simp only [θ_f]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [comp_add, add_comp, assoc, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add, neg_zero, neg_neg, sub_comp, comp_sub, id_comp, comp_id, neg_add_rev, smul_add, smul_neg, smul_zero, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, one_smul, zero_smul, add_smul, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_comp, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, star_rat_smul, Compression.StrictInvolution.star_zero, Compression.StrictInvolution.star_id, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, LTheory.LineData.inlX_mapC_assoc, LTheory.LineData.inlX_mapC, LTheory.LineData.inrX_mapC_assoc, LTheory.LineData.inrX_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.star_mapFstX_star_mapInlX_assoc, LTheory.LineData.star_mapFstX_star_mapInlX, LTheory.LineData.star_mapFstX_star_mapInlX'_assoc, LTheory.LineData.star_mapFstX_star_mapInlX', LTheory.LineData.star_mapFstX_star_mapInrX_assoc, LTheory.LineData.star_mapFstX_star_mapInrX, LTheory.LineData.star_mapSndX_star_mapInlX_assoc, LTheory.LineData.star_mapSndX_star_mapInlX, LTheory.LineData.star_mapSndX_star_mapInrX_assoc, LTheory.LineData.star_mapSndX_star_mapInrX, LTheory.LineData.star_mapFstX_sHomC_assoc, LTheory.LineData.star_mapFstX_sHomC, LTheory.LineData.star_mapFstX_sInvC_assoc, LTheory.LineData.star_mapFstX_sInvC, LTheory.LineData.star_mapSndX_sHomC_assoc, LTheory.LineData.star_mapSndX_sHomC, LTheory.LineData.star_mapSndX_sInvC_assoc, LTheory.LineData.star_mapSndX_sInvC, LTheory.LineData.star_mapFstX_XIsoOfEq_assoc, LTheory.LineData.star_mapFstX_XIsoOfEq, LTheory.LineData.star_mapSndX_XIsoOfEq_assoc, LTheory.LineData.star_mapSndX_XIsoOfEq, LTheory.LineData.dualXIso_hom_mapH_relDuality, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.dualXIso_hom_XIsoOfEq_assoc, LTheory.LineData.dualXIso_hom_XIsoOfEq, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, Int.negOnePow_succ, negOnePow_sub_one', Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, dualHom_f, comp_f, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, LTheory.LineData.htpy_hom_of_relC, relDuality_f, LTheory.relTop])) <;> (try rfl))
  all_goals simp only [hTC, assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc,
    sHomC_XIsoOfEq_assoc, sInvC_XIsoOfEq_assoc, sHomC_XIsoOfEq, sInvC_XIsoOfEq,
    Linear.comp_smul, Linear.smul_comp, Linear.comp_units_smul, Linear.units_smul_comp,
    comp_add, add_comp, neg_comp, comp_neg]
  all_goals abel

end LineData

lemma isZero_cone_X {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
    {K L' : ChainComplex V ℤ} (φ : K ⟶ L') {i : ℤ} (hK : IsZero (K.X (i - 1)))
    (hL : IsZero (L'.X i)) : IsZero ((homotopyCofiber φ).X i) := by
  rw [IsZero.iff_id_eq_zero, LTheory.cone.id_X φ i (i - 1) (by simp), hK.eq_of_tgt (fstX φ i (i - 1) _) 0,
    hL.eq_of_tgt (sndX φ i) 0, zero_comp, zero_comp, add_zero]

namespace LineData.Hom

variable {A B A' B' : LTheory.InvCat} {L : LTheory.LineData A B} {L' : LTheory.LineData A' B'} (h : LineData.Hom L L')

lemma cmp_htpy {C D : ChainComplex A ℤ} {f g : C ⟶ D} (H : Homotopy f g) (i i' : ℤ) :
    (h.cmp C).f i ≫ h.Ψ.F.map ((L.htpy H).hom i i') =
      (L'.htpy (h.Φ.F.mapHomotopy H)).hom i i' ≫ (h.cmp D).f i' := by
  by_cases hi : (ComplexShape.down ℤ).Rel i' i
  · obtain rfl : i' = i + 1 := by simp only [ComplexShape.down_Rel] at hi; omega
    have h11 : inlX (L.g C) (i - 1) i (by simp) ≫ (L.htpy H).hom i (i + 1) ≫
        fstX (L.g D) (i + 1) (i + 1 - 1) (by simp) =
        -L.mapFam H.hom (i - 1) i ≫ ((L.Δ.mapC D).XIsoOfEq (by omega)).hom := by
      rw [htpy_hom_succC]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    have h12 : inlX (L.g C) (i - 1) i (by simp) ≫ (L.htpy H).hom i (i + 1) ≫
        sndX (L.g D) (i + 1) = 0 := by rw [htpy_hom_succC]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    have h21 : inrX (L.g C) i ≫ (L.htpy H).hom i (i + 1) ≫
        fstX (L.g D) (i + 1) (i + 1 - 1) (by simp) = 0 := by rw [htpy_hom_succC]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    have h22 : inrX (L.g C) i ≫ (L.htpy H).hom i (i + 1) ≫ sndX (L.g D) (i + 1) =
        L.mapFam H.hom i (i + 1) := by rw [htpy_hom_succC]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    have r11 : inlX (L'.g (h.Φ.mapC C)) (i - 1) i (by simp) ≫
        (L'.htpy (h.Φ.F.mapHomotopy H)).hom i (i + 1) ≫
        fstX (L'.g (h.Φ.mapC D)) (i + 1) (i + 1 - 1) (by simp) =
        -L'.mapFam (h.Φ.F.mapHomotopy H).hom (i - 1) i ≫
          ((L'.Δ.mapC (h.Φ.mapC D)).XIsoOfEq (by omega)).hom := by
      rw [htpy_hom_succC]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    have r12 : inlX (L'.g (h.Φ.mapC C)) (i - 1) i (by simp) ≫
        (L'.htpy (h.Φ.F.mapHomotopy H)).hom i (i + 1) ≫ sndX (L'.g (h.Φ.mapC D)) (i + 1) = 0 := by
      rw [htpy_hom_succC]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    have r21 : inrX (L'.g (h.Φ.mapC C)) i ≫
        (L'.htpy (h.Φ.F.mapHomotopy H)).hom i (i + 1) ≫
        fstX (L'.g (h.Φ.mapC D)) (i + 1) (i + 1 - 1) (by simp) = 0 := by
      rw [htpy_hom_succC]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    have r22 : inrX (L'.g (h.Φ.mapC C)) i ≫
        (L'.htpy (h.Φ.F.mapHomotopy H)).hom i (i + 1) ≫ sndX (L'.g (h.Φ.mapC D)) (i + 1) =
        L'.mapFam (h.Φ.F.mapHomotopy H).hom i (i + 1) := by
      rw [htpy_hom_succC]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
    let ht : (h.Ψ.mapC (L.cx C)).X i ⟶ (h.Ψ.mapC (L.cx D)).X (i + 1) :=
      h.Ψ.F.map ((L.htpy H).hom i (i + 1))
    have ht_fst : ht ≫ h.mapFstX D (i + 1) (i + 1 - 1) (by simp) =
        h.Ψ.F.map ((L.htpy H).hom i (i + 1) ≫ fstX (L.g D) (i + 1) (i + 1 - 1) (by simp)) :=
      (Functor.map_comp _ _ _).symm
    have ht_snd : ht ≫ h.mapSndX D (i + 1) =
        h.Ψ.F.map ((L.htpy H).hom i (i + 1) ≫ sndX (L.g D) (i + 1)) :=
      (Functor.map_comp _ _ _).symm
    apply ext_from_X (L'.g (h.Φ.mapC C)) (i - 1) i (by simp)
    all_goals apply ext_to_functor_cone h.Ψ.F (L.g D) (k := i + 1 - 1) (by simp)
    · change (_ ≫ ((h.cmp C).f i ≫ ht)) ≫ h.mapFstX D (i + 1) (i + 1 - 1) (by simp) =
        (_ ≫ _) ≫ h.mapFstX D (i + 1) (i + 1 - 1) (by simp)
      simp only [assoc]
      rw [inlX_cmp_assoc, ht_fst]
      erw [assoc, ← Functor.map_comp, h11]
      rw [cmp_mapFstX]
      erw [reassoc_of% r11]
      change h.ηi (C.X (i - 1)) ≫ h.Ψ.F.map (-L.Δ.F.map (H.hom (i - 1) i) ≫
          ((L.Δ.mapC D).XIsoOfEq (by omega)).hom) =
        (-L'.Δ.F.map (h.Φ.F.map (H.hom (i - 1) i)) ≫
          ((L'.Δ.mapC (h.Φ.mapC D)).XIsoOfEq (by omega)).hom) ≫ h.ηi (D.X (i + 1 - 1))
      rw [mapC_XIsoOfEq_hom, mapC_XIsoOfEq_hom, mapC_XIsoOfEq_hom',
        Functor.map_neg, comp_neg]
      erw [neg_comp]
      congr 1
      change h.ηi (C.X (i - 1)) ≫
          h.Ψ.F.map (L.Δ.F.map (H.hom (i - 1) i) ≫ L.Δ.F.map (D.XIsoOfEq (by omega)).hom) =
        (L'.Δ.F.map (h.Φ.F.map (H.hom (i - 1) i)) ≫
          L'.Δ.F.map (h.Φ.F.map (D.XIsoOfEq (by omega)).hom)) ≫ h.ηi (D.X (i + 1 - 1))
      rw [Functor.map_comp, ← assoc, h.ηi_map, assoc, h.ηi_map, ← assoc]
    · change (_ ≫ ((h.cmp C).f i ≫ ht)) ≫ h.mapSndX D (i + 1) =
        (_ ≫ _) ≫ h.mapSndX D (i + 1)
      simp only [assoc]
      rw [inlX_cmp_assoc, ht_snd]
      erw [assoc, ← Functor.map_comp, h12, Functor.map_zero, comp_zero]
      rw [cmp_mapSndX]
      erw [reassoc_of% r12, zero_comp]; rfl
    · change (_ ≫ ((h.cmp C).f i ≫ ht)) ≫ h.mapFstX D (i + 1) (i + 1 - 1) (by simp) =
        (_ ≫ _) ≫ h.mapFstX D (i + 1) (i + 1 - 1) (by simp)
      simp only [assoc]
      rw [inrX_cmp_assoc, ht_fst]
      erw [assoc, ← Functor.map_comp, h21, Functor.map_zero, comp_zero]
      rw [cmp_mapFstX]
      erw [reassoc_of% r21, zero_comp]; rfl
    · change (_ ≫ ((h.cmp C).f i ≫ ht)) ≫ h.mapSndX D (i + 1) =
        (_ ≫ _) ≫ h.mapSndX D (i + 1)
      simp only [assoc]
      rw [inrX_cmp_assoc, ht_snd]
      erw [assoc, ← Functor.map_comp, h22]
      rw [cmp_mapSndX]
      erw [reassoc_of% r22]
      exact h.ηi_map (H.hom i (i + 1))
  · rw [htpy_hom_eq_zero _ _ hi, htpy_hom_eq_zero _ _ hi, Functor.map_zero]
    erw [comp_zero, zero_comp]; rfl

lemma map_XIsoOfEq_star_cmp (D : ChainComplex A ℤ) {a a' : ℤ} (hh : a = a') :
    h.Ψ.F.map ((L.cx D).XIsoOfEq hh).hom ≫ B'.inv.star ((h.cmp D).f a') =
      B'.inv.star ((h.cmp D).f a) ≫ ((L'.cx (h.Φ.mapC D)).XIsoOfEq hh).hom := by
  subst hh; simp; rfl

lemma map_XIsoOfEq_star_cmp_assoc : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') (D : ChainComplex A.carrier ℤ) {a a' : ℤ} (hh : a = a') {Z : B'.carrier} (h_1 : (L'.cx (HSFormal.LTheory.InvFunctor.mapC h.Φ D)).X a' ⟶ Z), CategoryTheory.CategoryStruct.comp (h.Ψ.F.map (HomologicalComplex.XIsoOfEq (L.cx D) hh).hom) (CategoryTheory.CategoryStruct.comp (B'.inv.star ((h.cmp D).f a')) h_1) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (B'.inv.star ((h.cmp D).f a)) (HomologicalComplex.XIsoOfEq (L'.cx (HSFormal.LTheory.InvFunctor.mapC h.Φ D)) hh).hom) h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.Hom.map_XIsoOfEq_star_cmp _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  try erw [CategoryTheory.Category.assoc] at _e
  exact _e
lemma map_mapDualIso_inv_htpy {N : ℤ} {D : ChainComplex A ℤ} {f g : Compression.dualComplex A.inv N D ⟶ D}
    (H : Homotopy f g) (i i' : ℤ) :
    (L'.map (h.Φ.mapDualIso N D).inv).f i ≫ (L'.htpy (h.Φ.F.mapHomotopy H)).hom i i' =
      (L'.htpy (LTheory.homotopyCongr ((h.Φ.F.mapHomotopy H).compLeft (h.Φ.mapDualIso N D).inv)
        (h.Φ.mapDual_eq f).symm (h.Φ.mapDual_eq g).symm)).hom i i' := by
  have := L'.htpy_comp_hom (h.Φ.F.mapHomotopy H) (h.Φ.mapDualIso N D).inv (𝟙 _) i i'
  rw [map_id, id_f] at this
  erw [comp_id] at this
  rw [this]
  exact congrFun (congrFun (L'.htpy_hom_congr (by ext; simp; erw [comp_id])) i) i'

lemma map_mapDualIso_inv_htpy_assoc : ∀ {A B A' B' : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {L' : HSFormal.LTheory.LineData A' B'} (h : L.Hom L') {N : ℤ} {D : ChainComplex A.carrier ℤ} {f g : HSFormal.Compression.dualComplex A.inv N D ⟶ D} (H : Homotopy f g) (i i' : ℤ) {Z : B'.carrier} (h_1 : (L'.cx ((h.Φ.F.mapHomologicalComplex (ComplexShape.down ℤ)).obj D)).X i' ⟶ Z), CategoryTheory.CategoryStruct.comp ((L'.map (HSFormal.LTheory.InvFunctor.mapDualIso N h.Φ D).inv).f i) (CategoryTheory.CategoryStruct.comp ((L'.htpy (h.Φ.F.mapHomotopy H)).hom i i') h_1) = CategoryTheory.CategoryStruct.comp ((L'.htpy (HSFormal.LTheory.homotopyCongr ((h.Φ.F.mapHomotopy H).compLeft (HSFormal.LTheory.InvFunctor.mapDualIso N h.Φ D).inv) (Eq.symm (HSFormal.LTheory.InvFunctor.mapDual_eq h.Φ f)) (Eq.symm (HSFormal.LTheory.InvFunctor.mapDual_eq h.Φ g)))).hom i i') h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.Hom.map_mapDualIso_inv_htpy _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma isZero_pair_bd {N : ℤ} (X : LTheory.SymPair A.inv N)
    (hZ : ∀ r, IsZero (h.Φ.F.obj (X.bd.C.X r))) (r : ℤ) :
    IsZero (h.Ψ.F.obj ((L.pair X).bd.C.X r)) :=
  (isZero_cone_X (L'.g (h.Φ.mapC X.bd.C)) (L'.Δ.F.map_isZero (hZ (r - 1)))
    (L'.Δ.F.map_isZero (hZ r))).of_iso
      ((HomologicalComplex.eval _ _ r).mapIso (asIso (h.cmp X.bd.C))).symm

private def pairClosedIsometry {N : ℤ} (X : LTheory.SymPair A.inv N)
    (hZ : ∀ r, IsZero (h.Φ.F.obj (X.bd.C.X r))) :
    ((L'.sym (X.toClosed h.Φ hZ)).neg).HomotopyIsometry
      ((L.pair X).toClosed h.Ψ (h.isZero_pair_bd X hZ)) :=
  .ofIso (show L'.cx (h.Φ.mapC X.D) ≅ h.Ψ.mapC (L.cx X.D) from asIso (h.cmp X.D))
    (h.cmp_natural X.pD) (by
    ext r
    have e₁ := congrArg (fun φ ↦ φ.f (r - 1)) (h.map_θ (1 / 2) (1 / 2) N X.D)
    simp only [LTheory.InvFunctor.mapDual_f, comp_f, dualHom_f] at e₁
    have e₂ := L'.htpy_relTop (X.map h.Φ).δφ (X.toClosed h.Φ hZ).φ (fun _ ↦ rfl) r
    simp only [comp_f, asIso_hom, LTheory.SymPoincare.neg_φ, sym_φ, neg_comp, comp_neg, neg_f_apply,
      dualHom_f, LTheory.SymPair.toClosed_φ_f]
    change _ = h.Ψ.F.map (((L.cx X.D).XIsoOfEq _).hom ≫ (L.θs N X.D).f (r - 1) ≫
      (L.htpy X.δφ).hom (r - 1) r)
    dsimp only [LineData.θs] at e₁ e₂ ⊢
    rw [Functor.map_comp, Functor.map_comp, e₁]
    erw [assoc, assoc, assoc, h.cmp_htpy, map_XIsoOfEq_star_cmp_assoc,
      map_mapDualIso_inv_htpy_assoc]
    erw [congrFun (congrFun (L'.htpy_hom_congr (H' := (X.map h.Φ).δφ)
        (by ext; simp <;> exact Category.id_comp _)) _) _]
    erw [assoc, reassoc_of% e₂, neg_comp, comp_neg, assoc]
    change -(B'.inv.star ((h.cmp X.D).f (N + 1 + 1 - r)) ≫ (L'.θ (1 / 2) (1 / 2) (N + 1) (LTheory.SymPair.map h.Φ X).D).f r ≫ (L'.map (X.toClosed h.Φ hZ).φ).f r ≫ (h.cmp X.D).f r) = _
    erw [neg_comp, comp_neg, assoc]; rfl)

end LineData.Hom

namespace CZ

variable {A A' : LTheory.InvCat} (Φ : A ⟶ A')

protected def lineHom : LTheory.LineData.Hom (CZ.lineData A) (CZ.lineData A') where
  Φ := Φ
  Ψ := CZ.map Φ
  η :=
    { iso := NatIso.ofComponents (fun X ↦ Iso.refl ((CZ.map Φ).F.obj ((CZ.const A).F.obj X)))
        fun {X Y} f ↦ by
          erw [comp_id, id_comp]
          exact map_diag Φ _
      star_hom := fun X ↦ CZ.involution.star_id _ }
  s_comm X := by
    dsimp only [NatIso.ofComponents_hom_app, Iso.refl_hom]
    erw [comp_id, id_comp]
    apply CZ.hom_ext; intro w v
    rw [map_map_apply, lineData_s_hom, shift_apply, lineData_s_hom, shift_apply]
    split_ifs <;> simp

@[simp] lemma lineHom_Φ : (CZ.lineHom Φ).Φ = Φ := rfl

@[simp] lemma lineHom_Ψ : (CZ.lineHom Φ).Ψ = CZ.map Φ := rfl

end CZ

lemma Lconc.tensorLine_map {A A' : LTheory.InvCat} (Φ : A ⟶ A') {N : ℤ} (x : LTheory.Lconc A N) :
    LTheory.Lconc.tensorLine A' N (LTheory.Lconc.map Φ x) = LTheory.Lconc.map (CZ.map Φ) (LTheory.Lconc.tensorLine A N x) :=
  (CZ.lineHom Φ).transfer_map x

lemma cone_X_mem {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
    (U : ObjectProperty V) [LTheory.IsAdditiveSub U] {K L' : ChainComplex V ℤ} (φ : K ⟶ L') {i : ℤ}
    (hK : U (K.X (i - 1))) (hL : U (L'.X i)) : U ((homotopyCofiber φ).X i) := by
  have hi : (ComplexShape.down ℤ).Rel i (i - 1) := by simp
  let b : BinaryBicone (K.X (i - 1)) (L'.X i) :=
    { pt := (homotopyCofiber φ).X i
      fst := fstX φ i (i - 1) hi
      snd := sndX φ i
      inl := inlX φ (i - 1) i hi
      inr := inrX φ i
      inl_fst := by simp
      inl_snd := by simp
      inr_fst := by simp
      inr_snd := by simp }
  exact LTheory.IsAdditiveSub.biprod_mem b (isBinaryBilimitOfTotal _ (LTheory.cone.id_X φ i (i - 1) hi).symm)
    hK hL

namespace CZ

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ}

lemma pair_bd_mem (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) (r : ℤ) :
    F.cz.U (((CZ.lineData A).pair X).bd.C.X r) :=
  cone_X_mem F.cz.U _ (fun _ ↦ hU (r - 1)) (fun _ ↦ hU r)

theorem pair_toQuot (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    LTheory.SymPoincare.Isometric ((((CZ.lineData A).pair X).toQuot F.cz (pair_bd_mem F X hU)).map
      F.czQuotIso.hom) (((CZ.lineData F.quot).sym (X.toQuot F hU)).neg) := by
  rw [LTheory.SymPair.toQuot, LTheory.SymPair.toClosed_map ((CZ.lineData A).pair X) F.cz.proj _ F.czQuotIso.hom
    ((CZ.lineHom F.proj).isZero_pair_bd X fun r ↦ F.isZero_proj_obj (hU r) :)]
  exact ⟨((CZ.lineHom F.proj).pairClosedIsometry X fun r ↦ F.isZero_proj_obj (hU r)).symm⟩

theorem cls_pair_toQuot (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    LTheory.Lconc.cls ((((CZ.lineData A).pair X).toQuot F.cz (pair_bd_mem F X hU)).map F.czQuotIso.hom) =
      -LTheory.Lconc.tensorLine F.quot (N + 1) (LTheory.Lconc.cls (X.toQuot F hU)) := by
  rw [LTheory.Lconc.cls_eq_of_isometric (pair_toQuot F X hU), LTheory.Lconc.cls_neg, LTheory.Lconc.tensorLine_cls]

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CutComplex
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

namespace SplitCx

variable {V : Type*} [Category V] [Preadditive V] (C : ChainComplex V ℤ)
  (σ : ∀ r, HSFormal.Splitting (C.X r))

private def IsSubU : Prop := ∀ r r', (σ r).ιU ≫ C.d r r' ≫ (σ r').πE = 0

variable {C σ}

lemma πE_ιE (r : ℤ) : (σ r).πE ≫ (σ r).ιE = 𝟙 _ - (σ r).πU ≫ (σ r).ιU := by
  rw [← (σ r).total]; abel

protected abbrev quot (h : IsSubU C σ) : ChainComplex V ℤ where
  X r := (σ r).E
  d r r' := (σ r).ιE ≫ C.d r r' ≫ (σ r').πE
  shape r r' hr := by rw [C.shape r r' hr]; simp
  d_comp_d' r r' r'' _ _ := by
    simp only [assoc]
    rw [← assoc (σ r').πE, πE_ιE, sub_comp, id_comp, comp_sub, comp_sub, C.d_comp_d_assoc,
      assoc, h r' r'']
    simp

@[simp] lemma quot_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {σ : (r : ℤ) → HSFormal.Splitting.{_lu0, _lu1} (HomologicalComplex.X.{_lu1, _lu0, 0} C r)} (h : HSFormal.LTheory.SplitCx.IsSubU.{_lu0, _lu1} C σ) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.SplitCx.quot.{_lu0, _lu1} h) r) (HSFormal.Splitting.E.{_lu0, _lu1} (σ r)) := by intros; rfl
@[simp] lemma quot_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {σ : (r : ℤ) → HSFormal.Splitting.{_lu0, _lu1} (HomologicalComplex.X.{_lu1, _lu0, 0} C r)} (h : HSFormal.LTheory.SplitCx.IsSubU.{_lu0, _lu1} C σ) (r r' : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.SplitCx.quot.{_lu0, _lu1} h) r r') (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Splitting.ιE.{_lu0, _lu1} (σ r)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.d.{_lu1, _lu0, 0} C r r') (HSFormal.Splitting.πE.{_lu0, _lu1} (σ r')))) := by intros; rfl
protected def toQuot (h : IsSubU C σ) : C ⟶ SplitCx.quot h where
  f r := (σ r).πE
  comm' r r' _ := by
    change (σ r).πE ≫ (σ r).ιE ≫ C.d r r' ≫ (σ r').πE = C.d r r' ≫ (σ r').πE
    rw [← assoc, πE_ιE, sub_comp, id_comp, assoc, h r r', comp_zero, sub_zero]

@[simp] lemma toQuot_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {σ : (r : ℤ) → HSFormal.Splitting.{_lu0, _lu1} (HomologicalComplex.X.{_lu1, _lu0, 0} C r)} (h : HSFormal.LTheory.SplitCx.IsSubU.{_lu0, _lu1} C σ) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.SplitCx.toQuot.{_lu0, _lu1} h) r) (HSFormal.Splitting.πE.{_lu0, _lu1} (σ r)) := by intros; rfl
protected abbrev sub (h : IsSubU C σ) : ChainComplex V ℤ where
  X r := (σ r).U
  d r r' := (σ r).ιU ≫ C.d r r' ≫ (σ r').πU
  shape r r' hr := by rw [C.shape r r' hr]; simp
  d_comp_d' r r' r'' _ _ := by
    have e : (σ r').πU ≫ (σ r').ιU = 𝟙 _ - (σ r').πE ≫ (σ r').ιE := by
      rw [← (σ r').total]; abel
    simp only [assoc]
    rw [← assoc (σ r').πU, e, sub_comp, id_comp, comp_sub, comp_sub, C.d_comp_d_assoc]
    simp only [assoc, reassoc_of% (h r r'), zero_comp, comp_zero, sub_zero]

@[simp] lemma sub_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {σ : (r : ℤ) → HSFormal.Splitting.{_lu0, _lu1} (HomologicalComplex.X.{_lu1, _lu0, 0} C r)} (h : HSFormal.LTheory.SplitCx.IsSubU.{_lu0, _lu1} C σ) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.SplitCx.sub.{_lu0, _lu1} h) r) (HSFormal.Splitting.U.{_lu0, _lu1} (σ r)) := by intros; rfl
@[simp] lemma sub_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {σ : (r : ℤ) → HSFormal.Splitting.{_lu0, _lu1} (HomologicalComplex.X.{_lu1, _lu0, 0} C r)} (h : HSFormal.LTheory.SplitCx.IsSubU.{_lu0, _lu1} C σ) (r r' : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.SplitCx.sub.{_lu0, _lu1} h) r r') (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Splitting.ιU.{_lu0, _lu1} (σ r)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.d.{_lu1, _lu0, 0} C r r') (HSFormal.Splitting.πU.{_lu0, _lu1} (σ r')))) := by intros; rfl
private def fromSub (h : IsSubU C σ) : SplitCx.sub h ⟶ C where
  f r := (σ r).ιU
  comm' r r' _ := by
    change (σ r).ιU ≫ C.d r r' = ((σ r).ιU ≫ C.d r r' ≫ (σ r').πU) ≫ (σ r').ιU
    have e : (σ r').πU ≫ (σ r').ιU = 𝟙 _ - (σ r').πE ≫ (σ r').ιE := by
      rw [← (σ r').total]; abel
    rw [assoc, assoc, e, comp_sub, comp_sub, comp_id]
    simp only [reassoc_of% (h r r'), zero_comp, sub_zero]

@[simp] lemma fromSub_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {σ : (r : ℤ) → HSFormal.Splitting.{_lu0, _lu1} (HomologicalComplex.X.{_lu1, _lu0, 0} C r)} (h : HSFormal.LTheory.SplitCx.IsSubU.{_lu0, _lu1} C σ) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.SplitCx.fromSub.{_lu0, _lu1} h) r) (HSFormal.Splitting.ιU.{_lu0, _lu1} (σ r)) := by intros; rfl
private def cross (r r' : ℤ) : (σ r).E ⟶ (σ r').U := (σ r).ιE ≫ C.d r r' ≫ (σ r').πU

end SplitCx

namespace CZ

variable {A : LTheory.InvCat}

private abbrev lowCut (C : ChainComplex A.cz ℤ) (t : ℤ → ℤ) (r : ℤ) : HSFormal.Splitting (C.X r) :=
  CZ.cut (C.X r) (fun v ↦ v < t r)

lemma isSubU_lowCut (C : ChainComplex A.cz ℤ) (b : ℕ) (hd : ∀ r, CZ.PropLE (C.d r (r - 1)).1 b)
    (t : ℤ → ℤ) (ht : ∀ r, t (r - 1) + b ≤ t r) : SplitCx.IsSubU C (lowCut C t) := by
  intro r r'
  by_cases hr : r' = r - 1
  · subst hr
    apply CZ.hom_ext; intro w v
    rw [zero_apply]
    by_cases hv : v < t r
    · exact (isZero_cut_U (C.X r) (fun x ↦ x < t r) hv).eq_of_src _ _
    · by_cases hw : w < t (r - 1)
      · erw [cut_ιU_eq_diag, diag_comp_apply, cut_πE_eq_diag, comp_diag_apply,
          hd r w v (by rw [lt_abs]; have := ht r; omega), zero_comp, comp_zero]
      · exact (isZero_cut_E (C.X (r - 1)) (fun x ↦ x < t (r - 1)) hw).eq_of_tgt _ _
  · rw [C.shape r r' (by simp only [ComplexShape.down_Rel]; omega), zero_comp, comp_zero]

lemma proj_map_eq_of_rows {X Y : A.cz} (f g : X ⟶ Y) (lo hi : ℤ)
    (h : ∀ w v, w < lo ∨ hi < w → f.1 w v = g.1 w v) :
    (CZ.bddFiltration A).proj.F.map f = (CZ.bddFiltration A).proj.F.map g :=
  ((CZ.bddFiltration A).proj_map_eq_iff f g).2 (factorsThrough_bdd_of_rows (f - g) lo hi
    fun w v hw ↦ by rw [sub_apply, h w v hw, sub_self])

variable (A) in

private abbrev projB : A.cz ⟶ (CZ.bddFiltration A).quot := (CZ.bddFiltration A).proj

variable {n : ℤ}

private structure CutData (P : LTheory.SymPoincare A.cz.inv n) where
  
  b : ℕ
  
  t : ℤ → ℤ
  hd : ∀ r, CZ.PropLE (P.C.d r (r - 1)).1 b
  hφ : ∀ r, CZ.PropLE (P.φ.f r).1 b
  ht : ∀ r, t (r - 1) + b ≤ t r
  hp : ∀ r, P.p.f r = 𝟙 _ ∨ P.p.f r = 0

namespace CutData

variable {P : LTheory.SymPoincare A.cz.inv n} (D : CutData P)

protected abbrev σ (r : ℤ) : HSFormal.Splitting (P.C.X r) := lowCut P.C D.t r

lemma isSubU : SplitCx.IsSubU P.C D.σ := isSubU_lowCut P.C D.b D.hd D.t D.ht

private abbrev thomC : ChainComplex A.cz ℤ := SplitCx.quot D.isSubU

protected abbrev q : P.C ⟶ D.thomC := SplitCx.toQuot D.isSubU

protected abbrev e (r : ℤ) : P.C.X r ⟶ P.C.X r := (D.σ r).idem

lemma e_eq (r : ℤ) : D.e r = CZ.diag fun v ↦ if v < D.t r then 𝟙 ((P.C.X r).obj v) else 0 :=
  cut_idem _ _

include D in
lemma p_comm (r : ℤ) (x : P.C.X r ⟶ P.C.X r) : P.p.f r ≫ x = x ≫ P.p.f r := by
  rcases D.hp r with h | h <;> rw [h] <;> simp

include D in
lemma star_p (r : ℤ) : A.cz.inv.star (P.p.f r) = P.p.f r := by
  rcases D.hp r with h | h <;> rw [h]
  · exact A.cz.inv.star_id _
  · exact A.cz.inv.star_zero

lemma ιE_p_πE_ιE (r : ℤ) :
    (D.σ r).ιE ≫ P.p.f r ≫ (D.σ r).πE ≫ (D.σ r).ιE = (D.σ r).ιE ≫ P.p.f r := by
  rw [← HSFormal.Splitting.idem, D.p_comm, Casc.ιE_idem_assoc]

lemma ιE_p_πE_ιE_assoc : ∀ {A : HSFormal.LTheory.InvCat} {n : ℤ} {P : HSFormal.LTheory.SymPoincare A.cz.inv n} (D : HSFormal.LTheory.CZ.CutData P) (r : ℤ) {Z : HSFormal.LTheory.CZ.Obj A} (h : P.C.X r ⟶ Z), CategoryTheory.CategoryStruct.comp (D.σ r).ιE (CategoryTheory.CategoryStruct.comp (P.p.f r) (CategoryTheory.CategoryStruct.comp (D.σ r).πE (CategoryTheory.CategoryStruct.comp (D.σ r).ιE h))) = CategoryTheory.CategoryStruct.comp (D.σ r).ιE (CategoryTheory.CategoryStruct.comp (P.p.f r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.CutData.ιE_p_πE_ιE _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma πE_ιE_p_πE (r : ℤ) :
    (D.σ r).πE ≫ (D.σ r).ιE ≫ P.p.f r ≫ (D.σ r).πE = P.p.f r ≫ (D.σ r).πE := by
  rw [← assoc, ← HSFormal.Splitting.idem, ← reassoc_of% D.p_comm, Casc.idem_πE]

private def pT : D.thomC ⟶ D.thomC where
  f r := (D.σ r).ιE ≫ P.p.f r ≫ (D.σ r).πE
  comm' r r' _ := by
    change ((D.σ r).ιE ≫ P.p.f r ≫ (D.σ r).πE) ≫ ((D.σ r).ιE ≫ P.C.d r r' ≫ (D.σ r').πE) =
      ((D.σ r).ιE ≫ P.C.d r r' ≫ (D.σ r').πE) ≫ ((D.σ r').ιE ≫ P.p.f r' ≫ (D.σ r').πE)
    simp only [assoc]
    rw [D.ιE_p_πE_ιE_assoc, D.πE_ιE_p_πE, P.p.comm_assoc]

@[simp]
lemma pT_f (r : ℤ) : D.pT.f r = (D.σ r).ιE ≫ P.p.f r ≫ (D.σ r).πE := rfl

lemma pT_idem : D.pT ≫ D.pT = D.pT := by
  ext r : 1
  simp only [comp_f, pT_f, assoc]
  rw [D.ιE_p_πE_ιE_assoc, ← assoc (P.p.f r), idem_f P.p_idem]

lemma pT_support : LTheory.SupportedIn D.pT 0 n := fun r hr ↦ by
  rw [pT_f, P.support r hr, zero_comp, comp_zero]

lemma q_pT : D.q ≫ D.pT = P.p ≫ D.q := by
  ext r : 1
  simp only [comp_f, pT_f, SplitCx.toQuot_f]
  exact D.πE_ιE_p_πE r

protected abbrev θ : Compression.dualComplex A.cz.inv n D.thomC ⟶ D.thomC := Compression.dualHom A.cz.inv n D.q ≫ P.φ ≫ D.q

lemma θ_kar : Compression.dualHom A.cz.inv n D.pT ≫ D.θ ≫ D.pT = D.θ := by
  rw [CutData.θ, assoc, assoc, D.q_pT, ← assoc (Compression.dualHom _ _ D.pT), ← dualHom_comp, D.q_pT, dualHom_comp,
    assoc, ← assoc P.φ, ← assoc (Compression.dualHom _ _ P.p), P.φ_kar]

private abbrev thom : LTheory.SymComplex A.cz.inv n where
  C := D.thomC
  p := D.pT
  p_idem := D.pT_idem
  φ := D.θ
  φ_kar := D.θ_kar
  symm := P.symm.conj D.q

@[simp] lemma thom_C : D.thom.C = D.thomC := rfl

@[simp] lemma thom_p : D.thom.p = D.pT := rfl

@[simp] lemma thom_φ : D.thom.φ = D.θ := rfl

lemma thomC_negHalf (r : ℤ) : CZ.negHalf A (D.thomC.X r) :=
  ⟨D.t r - 1, fun v hv ↦ isZero_cut_E (P.C.X r) (fun x ↦ x < D.t r) (by omega)⟩

lemma proj_e_d (r r' : ℤ) :
    (projB A).F.map (D.e r ≫ P.C.d r r') = (projB A).F.map (P.C.d r r' ≫ D.e r') := by
  by_cases hr : r' = r - 1
  · subst hr
    refine proj_map_eq_of_rows _ _ (D.t (r - 1)) (D.t r + D.b) fun w v hw ↦ ?_
    rw [D.e_eq, D.e_eq, diag_comp_apply, comp_diag_apply]
    have ht := D.ht r
    rcases hw with hw | hw
    · rw [if_pos hw, comp_id]
      split_ifs with hv
      · rw [id_comp]
      · rw [zero_comp, D.hd r w v (by rw [lt_abs]; omega)]
    · rw [if_neg (show ¬ w < D.t (r - 1) by omega), comp_zero]
      split_ifs with hv
      · rw [id_comp, D.hd r w v (by rw [lt_abs]; omega)]
      · rw [zero_comp]
  · rw [P.C.shape r r' (by simp only [ComplexShape.down_Rel]; omega), comp_zero, zero_comp]

private def eBar : (projB A).mapC P.C ⟶ (projB A).mapC P.C where
  f r := (projB A).F.map (D.e r)
  comm' r r' _ := by
    simp only [Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp]
    exact D.proj_e_d r r'

@[simp] lemma eBar_f (r : ℤ) : D.eBar.f r = (projB A).F.map (D.e r) := rfl

lemma proj_e_φ (r : ℤ) :
    (projB A).F.map (D.e (n - r) ≫ P.φ.f r) = (projB A).F.map (P.φ.f r ≫ D.e r) := by
  refine proj_map_eq_of_rows _ _ (min (D.t r) (D.t (n - r) - D.b))
    (max (D.t r) (D.t (n - r) + D.b)) fun w v hw ↦ ?_
  rw [D.e_eq, D.e_eq, diag_comp_apply, comp_diag_apply]
  rcases hw with hw | hw
  · rw [if_pos (show w < D.t r by omega), comp_id]
    split_ifs with hv
    · rw [id_comp]
    · rw [zero_comp, D.hφ r w v (by rw [lt_abs]; omega)]
  · rw [if_neg (show ¬ w < D.t r by omega), comp_zero]
    split_ifs with hv
    · rw [id_comp, D.hφ r w v (by rw [lt_abs]; omega)]
    · rw [zero_comp]

lemma isReducing : (P.map (projB A)).IsReducing D.eBar where
  idem := by
    ext r : 1
    change (projB A).F.map (D.e r) ≫ (projB A).F.map (D.e r) = (projB A).F.map (D.e r)
    rw [← Functor.map_comp, Casc.idem_idem]
  comm := by
    ext r : 1
    change (projB A).F.map (D.e r) ≫ (projB A).F.map (P.p.f r) =
      (projB A).F.map (P.p.f r) ≫ (projB A).F.map (D.e r)
    rw [← Functor.map_comp, ← Functor.map_comp, D.p_comm]
  adj := by
    ext r : 1
    change (CZ.bddFiltration A).quot.inv.star ((projB A).F.map (D.e (n - r))) ≫
        (projB A).F.map (P.φ.f r) = (projB A).F.map (P.φ.f r) ≫ (projB A).F.map (D.e r)
    rw [← (projB A).map_star, star_cut_idem, ← Functor.map_comp, ← Functor.map_comp]
    exact D.proj_e_φ r

lemma proj_ιE_p_d (r r' : ℤ) :
    (projB A).F.map (((D.σ r).ιE ≫ P.p.f r) ≫ P.C.d r r') =
      (projB A).F.map (D.thomC.d r r' ≫ (D.σ r').ιE ≫ P.p.f r') := by
  by_cases hr : r' = r - 1
  · subst hr
    have e₁ : ((D.σ r).ιE ≫ P.p.f r) ≫ P.C.d r (r - 1) =
        (D.σ r).ιE ≫ P.C.d r (r - 1) ≫ P.p.f (r - 1) := by
      rw [assoc, P.p.comm]
    have e₂ : D.thomC.d r (r - 1) ≫ (D.σ (r - 1)).ιE ≫ P.p.f (r - 1) =
        ((D.σ r).ιE ≫ P.C.d r (r - 1) ≫ P.p.f (r - 1)) ≫ D.e (r - 1) := by
      rw [SplitCx.quot_d]
      simp only [assoc]
      rw [← assoc (D.σ (r - 1)).πE, ← HSFormal.Splitting.idem, ← D.p_comm (r - 1) (D.σ (r - 1)).idem]
    rw [e₁, e₂]
    refine proj_map_eq_of_rows _ _ (D.t (r - 1)) (D.t r + D.b) fun w v hw ↦ ?_
    rw [D.e_eq, comp_diag_apply]
    have ht := D.ht r
    rcases hw with hw | hw
    · rw [if_pos hw, comp_id]
    · rw [if_neg (show ¬ w < D.t (r - 1) by omega), comp_zero]
      by_cases hv : v < D.t r
      · erw [cut_ιE_eq_diag, diag_comp_apply]
        rcases D.hp (r - 1) with h | h <;> rw [h]
        · erw [comp_id, D.hd r w v (by rw [lt_abs]; omega), comp_zero]
        · erw [comp_zero, zero_apply, comp_zero]
      · exact (isZero_cut_E (P.C.X r) (fun x ↦ x < D.t r) hv).eq_of_src _ _
  · rw [P.C.shape r r' (by simp only [ComplexShape.down_Rel]; omega), comp_zero,
      D.thomC.shape r r' (by simp only [ComplexShape.down_Rel]; omega), zero_comp]

protected def incl : (projB A).mapC D.thomC ⟶ (projB A).mapC P.C where
  f r := (projB A).F.map ((D.σ r).ιE ≫ P.p.f r)
  comm' r r' _ := by
    simp only [Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp]
    exact D.proj_ιE_p_d r r'

@[simp] lemma incl_f (r : ℤ) : D.incl.f r = (projB A).F.map ((D.σ r).ιE ≫ P.p.f r) := rfl

private def thomEquiv : LTheory.KarHtpyEquiv ((P.map (projB A)).cut D.isReducing).p ((projB A).mapH D.pT) where
  f := (projB A).mapH (P.p ≫ D.q)
  g := D.incl
  pf := by
    ext r : 1
    change ((projB A).F.map (P.p.f r) ≫ (projB A).F.map (D.e r)) ≫
        (projB A).F.map (P.p.f r ≫ (D.σ r).πE) = (projB A).F.map (P.p.f r ≫ (D.σ r).πE)
    simp only [← Functor.map_comp, assoc]
    rw [← assoc (D.e r) (P.p.f r), ← D.p_comm r (D.e r), assoc (P.p.f r) (D.e r),
      Casc.idem_πE, ← assoc (P.p.f r) (P.p.f r), idem_f P.p_idem]
  fp := by
    ext r : 1
    change (projB A).F.map (P.p.f r ≫ (D.σ r).πE) ≫
        (projB A).F.map ((D.σ r).ιE ≫ P.p.f r ≫ (D.σ r).πE) =
      (projB A).F.map (P.p.f r ≫ (D.σ r).πE)
    simp only [← Functor.map_comp, assoc, D.πE_ιE_p_πE]
    rw [← assoc (P.p.f r), idem_f P.p_idem]
  pg := by
    ext r : 1
    change (projB A).F.map ((D.σ r).ιE ≫ P.p.f r ≫ (D.σ r).πE) ≫
        (projB A).F.map ((D.σ r).ιE ≫ P.p.f r) = (projB A).F.map ((D.σ r).ιE ≫ P.p.f r)
    simp only [← Functor.map_comp, assoc, D.ιE_p_πE_ιE_assoc]
    rw [idem_f P.p_idem]
  gp := by
    ext r : 1
    change (projB A).F.map ((D.σ r).ιE ≫ P.p.f r) ≫
        ((projB A).F.map (P.p.f r) ≫ (projB A).F.map (D.e r)) =
      (projB A).F.map ((D.σ r).ιE ≫ P.p.f r)
    simp only [← Functor.map_comp, assoc]
    rw [← assoc (P.p.f r) (P.p.f r), idem_f P.p_idem, D.p_comm r (D.e r), ← assoc,
      Casc.ιE_idem]
  fg := Homotopy.ofEq (by
    ext r : 1
    change (projB A).F.map (P.p.f r ≫ (D.σ r).πE) ≫ (projB A).F.map ((D.σ r).ιE ≫ P.p.f r) =
      (projB A).F.map (P.p.f r) ≫ (projB A).F.map (D.e r)
    simp only [← Functor.map_comp, assoc]
    rw [← assoc (D.σ r).πE, ← HSFormal.Splitting.idem, ← D.p_comm, idem_f_assoc P.p_idem])
  gf := Homotopy.ofEq (by
    ext r : 1
    change (projB A).F.map ((D.σ r).ιE ≫ P.p.f r) ≫ (projB A).F.map (P.p.f r ≫ (D.σ r).πE) =
      (projB A).F.map ((D.σ r).ιE ≫ P.p.f r ≫ (D.σ r).πE)
    simp only [← Functor.map_comp, assoc]
    rw [idem_f_assoc P.p_idem])

lemma thomEquiv_conj :
    Compression.dualHom (CZ.bddFiltration A).quot.inv n D.thomEquiv.f ≫ ((P.map (projB A)).cut D.isReducing).φ ≫
      D.thomEquiv.f = (projB A).mapDual D.θ := by
  ext r : 1
  have hk : P.p.f (n - r) ≫ P.φ.f r ≫ P.p.f r = P.φ.f r := by
    have := congrArg (fun g ↦ g.f r) P.φ_kar
    simp only [comp_f, dualHom_f] at this
    rwa [D.star_p] at this
  change (CZ.bddFiltration A).quot.inv.star ((projB A).F.map (P.p.f (n - r) ≫ (D.σ (n - r)).πE)) ≫
      ((projB A).F.map (P.φ.f r) ≫ (projB A).F.map (D.e r)) ≫
      (projB A).F.map (P.p.f r ≫ (D.σ r).πE) =
    (projB A).F.map (A.cz.inv.star (D.σ (n - r)).πE ≫ P.φ.f r ≫ (D.σ r).πE)
  rw [← (projB A).map_star, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [A.cz.inv.star_comp, star_cut_πE, D.star_p]
  simp only [assoc]
  rw [← assoc (D.e r) (P.p.f r), ← D.p_comm r (D.e r), assoc (P.p.f r) (D.e r), Casc.idem_πE,
    reassoc_of% hk]

theorem thom_isPoincare_mod :
    LTheory.IsPoincare (CZ.bddFiltration A).quot.inv n ((projB A).mapH D.pT) ((projB A).mapDual D.θ) := by
  have hp' : (projB A).mapH D.pT ≫ (projB A).mapH D.pT = (projB A).mapH D.pT := by
    rw [← Functor.map_comp, D.pT_idem]
  have hs : LTheory.SupportedIn ((projB A).mapH D.pT) 0 n := fun r hr ↦ by
    change (projB A).F.map (D.pT.f r) = 0
    rw [D.pT_support r hr, Functor.map_zero]
  have h := (((P.map (projB A)).cut D.isReducing).transport hp' hs D.thomEquiv).poincare
  simp only [LTheory.SymPoincare.transport_p, LTheory.SymPoincare.transport_φ, D.thomEquiv_conj] at h
  exact h

end CutData

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.FreeLine
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber FreeLine

noncomputable section

namespace LineData

variable {A B : LTheory.InvCat} (L : LTheory.LineData A B)

section Chain

variable {C C' : ChainComplex A ℤ}

private def mapKarEquiv {p : C ⟶ C} {p' : C' ⟶ C'} (e : LTheory.KarHtpyEquiv p p') :
    LTheory.KarHtpyEquiv (L.map p) (L.map p') where
  f := L.map e.f
  g := L.map e.g
  pf := by rw [← map_comp, e.pf]
  fp := by rw [← map_comp, e.fp]
  pg := by rw [← map_comp, e.pg]
  gp := by rw [← map_comp, e.gp]
  fg := LTheory.homotopyCongr (L.htpy e.fg) (L.map_comp _ _) rfl
  gf := LTheory.homotopyCongr (L.htpy e.gf) (L.map_comp _ _) rfl

@[simp] lemma mapKarEquiv_f : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C C' : ChainComplex A.carrier ℤ} {p : C ⟶ C} {p' : C' ⟶ C'} (e : HSFormal.LTheory.KarHtpyEquiv p p'), (L.mapKarEquiv e).f = L.map e.f := by intros; rfl
@[simp] lemma mapKarEquiv_fg : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C C' : ChainComplex A.carrier ℤ} {p : C ⟶ C} {p' : C' ⟶ C'} (e : HSFormal.LTheory.KarHtpyEquiv p p'), (L.mapKarEquiv e).fg = HSFormal.LTheory.homotopyCongr (L.htpy e.fg) (L.map_comp _ _) rfl := by intros; rfl
@[simp] lemma mapKarEquiv_g : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C C' : ChainComplex A.carrier ℤ} {p : C ⟶ C} {p' : C' ⟶ C'} (e : HSFormal.LTheory.KarHtpyEquiv p p'), (L.mapKarEquiv e).g = L.map e.g := by intros; rfl
@[simp] lemma mapKarEquiv_gf : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C C' : ChainComplex A.carrier ℤ} {p : C ⟶ C} {p' : C' ⟶ C'} (e : HSFormal.LTheory.KarHtpyEquiv p p'), (L.mapKarEquiv e).gf = HSFormal.LTheory.homotopyCongr (L.htpy e.gf) (L.map_comp _ _) rfl := by intros; rfl
lemma mapH_idem {p : C ⟶ C} (hp : p ≫ p = p) : L.Δ.mapH p ≫ L.Δ.mapH p = L.Δ.mapH p := by
  rw [← Functor.map_comp, hp]

private abbrev eg (C : ChainComplex A ℤ) (p : C ⟶ C) : L.Δ.mapC C ⟶ L.Δ.mapC C :=
  FreeLine.eDiff (L.g C) (L.Δ.mapH p)

lemma eg_f (p : C ⟶ C) (i : ℤ) :
    (L.eg C p).f i = L.Δ.F.map (p.f i) ≫ L.s.iso.hom.app (C.X i) - 𝟙 _ := by
  rw [eDiff_f, g_f]
  change L.Δ.F.map (p.f i) ≫ (L.s.iso.hom.app (C.X i) - 𝟙 (L.Δ.F.obj (C.X i))) +
    L.Δ.F.map (p.f i) - 𝟙 (L.Δ.F.obj (C.X i)) = _
  rw [comp_sub, comp_id, sub_add_cancel]
  rfl

private def eTrick {p : C ⟶ C} (hp : p ≫ p = p) : LTheory.KarHtpyEquiv (L.map p) (𝟙 (LTheory.cone (L.eg C p))) :=
  FreeLine.eTrick (L.mapH_idem hp) (L.mapH_comp_g p)

lemma eTrick_f {p : C ⟶ C} (hp : p ≫ p = p) :
    (L.eTrick hp).f = FreeLine.eTo (L.mapH_idem hp) (L.mapH_comp_g p) := rfl

lemma eTrick_g {p : C ⟶ C} (hp : p ≫ p = p) :
    (L.eTrick hp).g = FreeLine.eFrom (L.mapH_idem hp) (L.mapH_comp_g p) := rfl

end Chain

section Free

variable {C : ChainComplex A ℤ} {lo hi : ℤ}

variable (C) in

private def freeCx (p : C ⟶ C) (hs : LTheory.SupportedIn p lo hi) : ChainComplex B ℤ :=
  LTheory.cone (L.eg (FreeLine.cutCx C lo hi) (FreeLine.cutP hs))

private def freeEquiv {p : C ⟶ C} (hp : p ≫ p = p) (hs : LTheory.SupportedIn p lo hi) :
    LTheory.KarHtpyEquiv (L.map p) (𝟙 (L.freeCx C p hs)) :=
  (L.mapKarEquiv (FreeLine.cutEquiv hs hp)).trans (L.eTrick (cutP_idem hs hp))

lemma freeEquiv_f {p : C ⟶ C} (hp : p ≫ p = p) (hs : LTheory.SupportedIn p lo hi) :
    (L.freeEquiv hp hs).f = L.map (FreeLine.cutTo hs) ≫
      LTheory.coneMap (L.Δ.mapH (FreeLine.cutP hs)) (L.Δ.mapH (FreeLine.cutP hs))
        (eDiff_sq_to (L.mapH_idem (cutP_idem hs hp)) (L.mapH_comp_g _)) := rfl

lemma freeEquiv_g {p : C ⟶ C} (hp : p ≫ p = p) (hs : LTheory.SupportedIn p lo hi) :
    (L.freeEquiv hp hs).g =
      LTheory.coneMap (L.Δ.mapH (FreeLine.cutP hs)) (L.Δ.mapH (FreeLine.cutP hs))
        (eDiff_sq_from (L.mapH_idem (cutP_idem hs hp)) (L.mapH_comp_g _)) ≫
      L.map (FreeLine.cutFrom hs) := rfl

private def freeCxXIso (p : C ⟶ C) (hs : LTheory.SupportedIn p lo hi) (r : ℤ) :
    (L.freeCx C p hs).X r ≅ L.Δ.F.obj (FreeLine.cutX C lo hi (r - 1)) ⊞ L.Δ.F.obj (FreeLine.cutX C lo hi r) :=
  XIsoBiprod (L.eg (FreeLine.cutCx C lo hi) (FreeLine.cutP hs)) r (r - 1) (by simp)

lemma isZero_freeCx_X (p : C ⟶ C) (hs : LTheory.SupportedIn p lo hi) {r : ℤ}
    (hr : r < lo ∨ hi + 1 < r) : IsZero ((L.freeCx C p hs).X r) :=
  FreeLine.isZero_cone_X _ r (L.Δ.F.map_isZero (isZero_cutCx_X C lo hi (by omega)))
    (L.Δ.F.map_isZero (isZero_cutCx_X C lo hi (by omega)))

lemma supportedIn_freeCx (p : C ⟶ C) (hs : LTheory.SupportedIn p lo hi) :
    LTheory.SupportedIn (𝟙 (L.freeCx C p hs)) lo (hi + 1) := fun r hr ↦ by
  rw [id_f]; exact (L.isZero_freeCx_X p hs hr).eq_of_src _ _

end Free

section FreeMap

variable {C D : ChainComplex A ℤ} {pC : C ⟶ C} {pD : D ⟶ D} {loC hiC loD hiD : ℤ}
  (hpC : pC ≫ pC = pC) (hpD : pD ≫ pD = pD) (hsC : LTheory.SupportedIn pC loC hiC)
  (hsD : LTheory.SupportedIn pD loD hiD) (j : C ⟶ D)

private def cutMap : FreeLine.cutCx C loC hiC ⟶ FreeLine.cutCx D loD hiD := FreeLine.cutFrom hsC ≫ j ≫ FreeLine.cutTo hsD

include hpC hpD in
lemma cutMap_sq : L.Δ.mapH (cutMap hsC hsD j) ≫ L.eg _ (FreeLine.cutP hsD) =
    L.eg _ (FreeLine.cutP hsC) ≫ L.Δ.mapH (cutMap hsC hsD j) := by
  have h₁ : L.Δ.mapH (cutMap hsC hsD j) ≫ L.Δ.mapH (FreeLine.cutP hsD) =
      L.Δ.mapH (cutMap hsC hsD j) := by
    rw [← Functor.map_comp]; simp only [cutMap, assoc, cutTo_cutP hsD hpD]
  have h₂ : L.Δ.mapH (FreeLine.cutP hsC) ≫ L.Δ.mapH (cutMap hsC hsD j) =
      L.Δ.mapH (cutMap hsC hsD j) := by
    rw [← Functor.map_comp]; simp only [cutMap, cutP_cutFrom_assoc hsC hpC]
  simp only [FreeLine.eDiff, comp_sub, sub_comp, comp_add, add_comp, comp_id, id_comp, reassoc_of% h₁,
    h₁, assoc]
  rw [← L.mapH_comp_g, reassoc_of% h₂, h₂]

private abbrev freeMap : L.freeCx C pC hsC ⟶ L.freeCx D pD hsD :=
  LTheory.coneMap (L.Δ.mapH (cutMap hsC hsD j)) (L.Δ.mapH (cutMap hsC hsD j))
    (L.cutMap_sq hpC hpD hsC hsD j)

lemma freeEquiv_g_map_f :
    (L.freeEquiv hpC hsC).g ≫ L.map j ≫ (L.freeEquiv hpD hsD).f =
      L.freeMap hpC hpD hsC hsD j := by
  rw [freeEquiv_g, freeEquiv_f, LTheory.LineData.map, LTheory.LineData.map, LTheory.LineData.map, freeMap]
  repeat erw [coneMap_comp]
  congr 1 <;> simp only [LTheory.InvFunctor.mapH, cutMap, ← Functor.map_comp, assoc, cutTo_cutP hsD hpD,
    cutP_cutFrom_assoc hsC hpC]

variable {j} in

lemma freeEquiv_f_freeMap (hj : pC ≫ j ≫ pD = j) :
    (L.freeEquiv hpC hsC).f ≫ L.freeMap hpC hpD hsC hsD j =
      L.map j ≫ (L.freeEquiv hpD hsD).f := by
  have hjC : pC ≫ j = j := by rw [← hj, reassoc_of% hpC]
  rw [freeEquiv_f, freeEquiv_f, LTheory.LineData.map, LTheory.LineData.map, LTheory.LineData.map, freeMap]
  repeat erw [coneMap_comp]
  congr 1 <;> simp only [LTheory.InvFunctor.mapH, ← Functor.map_comp, assoc, cutMap, cutP_cutFrom_assoc hsC hpC,
    cutTo_cutFrom_assoc hsC hpC, cutTo_cutP hsD hpD, reassoc_of% hjC]

end FreeMap

section Sym

variable {N : ℤ} (P : LTheory.SymPoincare A.inv N)

protected def freeSym : LTheory.SymPoincare B.inv (N + 1) :=
  (L.sym P).transport (id_comp _) (L.supportedIn_freeCx P.p P.support)
    (L.freeEquiv P.p_idem P.support)

@[simp]
lemma freeSym_C : (L.freeSym P).C = L.freeCx P.C P.p P.support := rfl

@[simp]
lemma freeSym_p : (L.freeSym P).p = 𝟙 _ := rfl

lemma freeSym_p_f (r : ℤ) : (L.freeSym P).p.f r = 𝟙 _ := rfl

lemma freeSym_φ : (L.freeSym P).φ = Compression.dualHom B.inv (N + 1) (L.freeEquiv P.p_idem P.support).f ≫
    (L.sym P).φ ≫ (L.freeEquiv P.p_idem P.support).f := rfl

lemma isZero_freeSym_X {r : ℤ} (hr : r < 0 ∨ N + 1 < r) : IsZero ((L.freeSym P).C.X r) :=
  L.isZero_freeCx_X P.p P.support hr

protected def freeSymIsometry : (L.sym P).HomotopyIsometry (L.freeSym P) :=
  (L.sym P).transportIsometry _ _ _

lemma isometric_freeSym : (L.sym P).Isometric (L.freeSym P) :=
  ⟨L.freeSymIsometry P⟩

end Sym

end LineData

theorem Lconc.cls_freeSym {A B : LTheory.InvCat} (L : LTheory.LineData A B) {N : ℤ} (P : LTheory.SymPoincare A.inv N) :
    LTheory.Lconc.cls (L.freeSym P) = LTheory.Lconc.cls (L.sym P) :=
  LTheory.Lconc.cls_transport _ _ _ _

lemma NullCobordant.freeSym {A B : LTheory.InvCat} (L : LTheory.LineData A B) {N : ℤ} {P : LTheory.SymPoincare A.inv N}
    (h : LTheory.NullCobordant (L.sym P)) : LTheory.NullCobordant (L.freeSym P) :=
  h.transport _ _ _

namespace SymPair

section ToFree

variable {B : LTheory.InvCat} {M : ℤ} (Y : LTheory.SymPair B.inv M) {Fb FD : ChainComplex B ℤ}
  (hsb : LTheory.SupportedIn (𝟙 Fb) 0 M) (hsD : LTheory.SupportedIn (𝟙 FD) 0 (M + 1))

private abbrev toFree (fb : LTheory.KarHtpyEquiv Y.bd.p (𝟙 Fb)) (fD : LTheory.KarHtpyEquiv Y.pD (𝟙 FD)) :
    LTheory.SymPair B.inv M :=
  Y.transport fb fD (id_comp _) hsb (id_comp _) hsD

lemma toFree_bd (fb : LTheory.KarHtpyEquiv Y.bd.p (𝟙 Fb)) (fD : LTheory.KarHtpyEquiv Y.pD (𝟙 FD)) :
    (Y.toFree hsb hsD fb fD).bd = Y.bd.transport (id_comp _) hsb fb := rfl

lemma toFree_j (fb : LTheory.KarHtpyEquiv Y.bd.p (𝟙 Fb)) (fD : LTheory.KarHtpyEquiv Y.pD (𝟙 FD)) :
    (Y.toFree hsb hsD fb fD).j = (fb.g ≫ Y.j) ≫ fD.f := rfl

private abbrev toFreeD (fD : LTheory.KarHtpyEquiv Y.pD (𝟙 FD)) : LTheory.SymPair B.inv M :=
  Y.transportD fD (id_comp _) hsD

lemma toFreeD_bd (fD : LTheory.KarHtpyEquiv Y.pD (𝟙 FD)) : (Y.toFreeD hsD fD).bd = Y.bd := rfl

lemma toFreeD_j (fD : LTheory.KarHtpyEquiv Y.pD (𝟙 FD)) : (Y.toFreeD hsD fD).j = Y.j ≫ fD.f := rfl

end ToFree

variable {A B : LTheory.InvCat} (L : LTheory.LineData A B) {N : ℤ} (Y : LTheory.SymPair B.inv (N + 1))
  {Cb CD : ChainComplex A ℤ} {pb : Cb ⟶ Cb} {pD : CD ⟶ CD}
  (hpb : pb ≫ pb = pb) (hpD : pD ≫ pD = pD) (hsb : LTheory.SupportedIn pb 0 N)
  (hsD : LTheory.SupportedIn pD 0 (N + 1))

section Interior

variable (eD : LTheory.KarHtpyEquiv Y.pD (L.map pD))

protected def freeLineD : LTheory.SymPair B.inv (N + 1) :=
  Y.toFreeD (L.supportedIn_freeCx pD hsD) (eD.trans (L.freeEquiv hpD hsD))

@[simp]
lemma freeLineD_bd : (Y.freeLineD L hpD hsD eD).bd = Y.bd := rfl

@[simp]
lemma freeLineD_D : (Y.freeLineD L hpD hsD eD).D = L.freeCx CD pD hsD := rfl

@[simp]
lemma freeLineD_pD : (Y.freeLineD L hpD hsD eD).pD = 𝟙 _ := rfl

lemma freeLineD_j : (Y.freeLineD L hpD hsD eD).j = Y.j ≫ (eD.trans (L.freeEquiv hpD hsD)).f :=
  rfl

end Interior

variable (eb : LTheory.KarHtpyEquiv Y.bd.p (L.map pb)) (eD : LTheory.KarHtpyEquiv Y.pD (L.map pD))

private def freeLine : LTheory.SymPair B.inv (N + 1) :=
  Y.toFree (L.supportedIn_freeCx pb hsb) (L.supportedIn_freeCx pD hsD)
    (eb.trans (L.freeEquiv hpb hsb)) (eD.trans (L.freeEquiv hpD hsD))

lemma freeLine_bd : (Y.freeLine L hpb hpD hsb hsD eb eD).bd =
    Y.bd.transport (id_comp _) (L.supportedIn_freeCx pb hsb) (eb.trans (L.freeEquiv hpb hsb)) :=
  rfl

@[simp]
lemma freeLine_bd_C : (Y.freeLine L hpb hpD hsb hsD eb eD).bd.C = L.freeCx Cb pb hsb := rfl

@[simp]
lemma freeLine_bd_p : (Y.freeLine L hpb hpD hsb hsD eb eD).bd.p = 𝟙 _ := rfl

@[simp]
lemma freeLine_D : (Y.freeLine L hpb hpD hsb hsD eb eD).D = L.freeCx CD pD hsD := rfl

@[simp]
lemma freeLine_pD : (Y.freeLine L hpb hpD hsb hsD eb eD).pD = 𝟙 _ := rfl

lemma freeLine_j : (Y.freeLine L hpb hpD hsb hsD eb eD).j =
    ((eb.trans (L.freeEquiv hpb hsb)).g ≫ Y.j) ≫ (eD.trans (L.freeEquiv hpD hsD)).f := rfl

lemma cls_freeLine_bd : LTheory.Lconc.cls (Y.freeLine L hpb hpD hsb hsD eb eD).bd = LTheory.Lconc.cls Y.bd :=
  LTheory.Lconc.cls_transport _ _ _ _

end SymPair

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.Colim
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory

noncomputable section

namespace SeqColim

variable {G : ℕ → Type*} [∀ k, AddCommGroup (G k)] (s : ∀ k, G k →+ G (k + 1))

private def stepLE (i j : ℕ) (h : i ≤ j) : G i →+ G j :=
  @Nat.leRecOn (fun j ↦ G i →+ G j) i j h (fun {k} g ↦ (s k).comp g) (AddMonoidHom.id (G i))

@[simp]
lemma stepLE_self (i : ℕ) (h : i ≤ i) : stepLE s i i h = AddMonoidHom.id (G i) :=
  Nat.leRecOn_self _

lemma stepLE_succ {i j : ℕ} (h : i ≤ j) (h' : i ≤ j + 1) :
    stepLE s i (j + 1) h' = (s j).comp (stepLE s i j h) :=
  Nat.leRecOn_succ h _

@[simp]
lemma stepLE_succ_self (i : ℕ) (h : i ≤ i + 1) : stepLE s i (i + 1) h = s i := by
  rw [stepLE_succ s le_rfl, stepLE_self]; rfl

lemma stepLE_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (stepLE s j k hjk).comp (stepLE s i j hij) = stepLE s i k (hij.trans hjk) := by
  induction k, hjk using Nat.le_induction with
  | base => rw [stepLE_self]; rfl
  | succ k hjk ih =>
    rw [stepLE_succ s hjk, AddMonoidHom.comp_assoc, ih, ← stepLE_succ]

protected instance directedSystem : DirectedSystem G fun i j h ↦ stepLE s i j h where
  map_self i x := by rw [stepLE_self]; rfl
  map_map _ _ _ hij hjk x := DFunLike.congr_fun (stepLE_comp s hij hjk) x

lemma comp_stepLE {G' : ℕ → Type*} [∀ k, AddCommGroup (G' k)]
    {s' : ∀ k, G' k →+ G' (k + 1)} (g : ∀ k, G k →+ G' k)
    (hg : ∀ k x, g (k + 1) (s k x) = s' k (g k x)) {i j : ℕ}
    (h : i ≤ j) : (g j).comp (stepLE s i j h) = (stepLE s' i j h).comp (g i) := by
  induction j, h using Nat.le_induction with
  | base => rw [stepLE_self, stepLE_self]; rfl
  | succ j hij ih =>
    rw [stepLE_succ s hij, stepLE_succ s' hij, AddMonoidHom.comp_assoc, ← ih,
      ← AddMonoidHom.comp_assoc, ← AddMonoidHom.comp_assoc]
    congr 1
    ext x
    exact hg j x

lemma apply_stepLE {P : Type*} [AddCommMonoid P] (g : ∀ k, G k →+ P)
    (hg : ∀ k x, g (k + 1) (s k x) = g k x) {i j : ℕ} (h : i ≤ j) (x : G i) :
    g j (stepLE s i j h x) = g i x := by
  induction j, h using Nat.le_induction with
  | base => rw [stepLE_self]; rfl
  | succ j hij ih => rw [stepLE_succ s hij, AddMonoidHom.comp_apply, hg, ih]

lemma stepLE_injective {i : ℕ} (hs : ∀ k, i ≤ k → Function.Injective (s k)) {j : ℕ}
    (h : i ≤ j) : Function.Injective (stepLE s i j h) := by
  induction j, h using Nat.le_induction with
  | base => rw [stepLE_self]; exact Function.injective_id
  | succ j hij ih => rw [stepLE_succ s hij, AddMonoidHom.coe_comp]; exact (hs j hij).comp ih

lemma stepLE_surjective {i : ℕ} (hs : ∀ k, i ≤ k → Function.Surjective (s k)) {j : ℕ}
    (h : i ≤ j) : Function.Surjective (stepLE s i j h) := by
  induction j, h using Nat.le_induction with
  | base => rw [stepLE_self]; exact Function.surjective_id
  | succ j hij ih => rw [stepLE_succ s hij, AddMonoidHom.coe_comp]; exact (hs j hij).comp ih

end SeqColim

namespace Lconc

variable {A B : LTheory.InvCat} {N M K : ℤ}

protected def castDeg (h : N = M) : LTheory.Lconc A N ≃+ LTheory.Lconc A M :=
  h ▸ AddEquiv.refl _

@[simp]
lemma castDeg_rfl : Lconc.castDeg (A := A) (rfl : N = N) = AddEquiv.refl _ := rfl

lemma castDeg_self (h : N = N) (x : LTheory.Lconc A N) : Lconc.castDeg h x = x := rfl

@[simp]
lemma castDeg_castDeg (h : N = M) (h' : M = K) (x : LTheory.Lconc A N) :
    Lconc.castDeg h' (Lconc.castDeg h x) = Lconc.castDeg (h.trans h') x := by
  subst h h'; rfl

@[simp]
lemma castDeg_symm (h : N = M) : (Lconc.castDeg h).symm = Lconc.castDeg (A := A) h.symm := by
  subst h; rfl

lemma castDeg_cls (h : N = M) (P : LTheory.SymPoincare A.inv N) : Lconc.castDeg h (Lconc.cls P) = Lconc.cls (h ▸ P) := by
  subst h; rfl

lemma map_castDeg (Φ : A ⟶ B) (h : N = M) (x : LTheory.Lconc A N) :
    Lconc.map Φ (Lconc.castDeg h x) = Lconc.castDeg h (Lconc.map Φ x) := by
  subst h; rfl

lemma tensorLine_castDeg (h : N = M) (x : LTheory.Lconc A N) :
    Lconc.tensorLine A M (Lconc.castDeg h x) = Lconc.castDeg (congrArg (· + 1) h) (Lconc.tensorLine A N x) := by
  subst h; rfl

end Lconc

namespace Lmodel

protected abbrev deg (n : ℤ) : ℕ → ℤ
  | 0 => n
  | k + 1 => Lmodel.deg n k + 1

@[simp] lemma deg_zero (n : ℤ) : Lmodel.deg n 0 = n := rfl

@[simp] lemma deg_succ (n : ℤ) (k : ℕ) : Lmodel.deg n (k + 1) = Lmodel.deg n k + 1 := rfl

lemma deg_eq (n : ℤ) (k : ℕ) : Lmodel.deg n k = n + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [deg_succ, ih]; push_cast; ring

lemma deg_add (n m : ℤ) (k : ℕ) : Lmodel.deg (n + m) k = Lmodel.deg n k + m := by
  rw [deg_eq, deg_eq]; ring

lemma deg_nonneg {n : ℤ} (hn : 0 ≤ n) (k : ℕ) : 0 ≤ Lmodel.deg n k := by
  rw [deg_eq]; omega

variable (A : LTheory.InvCat) (n : ℤ)

private def step (k : ℕ) : LTheory.Lconc (A.czIter k) (Lmodel.deg n k) →+ LTheory.Lconc (A.czIter (k + 1)) (Lmodel.deg n (k + 1)) :=
  LTheory.Lconc.tensorLine (A.czIter k) (Lmodel.deg n k)

end Lmodel

protected def Lmodel (A : LTheory.InvCat) (n : ℤ) : Type :=
  AddCommGroup.DirectLimit (fun k ↦ LTheory.Lconc (A.czIter k) (LTheory.Lmodel.deg n k))
    (SeqColim.stepLE (LTheory.Lmodel.step A n))

namespace Lmodel

protected instance (A : LTheory.InvCat) (n : ℤ) : AddCommGroup (LTheory.Lmodel A n) :=
  AddCommGroup.DirectLimit.addCommGroup _ _

variable (A : LTheory.InvCat) (n : ℤ)

protected def of (k : ℕ) : LTheory.Lconc (A.czIter k) (Lmodel.deg n k) →+ LTheory.Lmodel A n :=
  AddCommGroup.DirectLimit.of (fun k ↦ LTheory.Lconc (A.czIter k) (Lmodel.deg n k))
    (SeqColim.stepLE (step A n)) k

protected def transit {i j : ℕ} (h : i ≤ j) :
    LTheory.Lconc (A.czIter i) (Lmodel.deg n i) →+ LTheory.Lconc (A.czIter j) (Lmodel.deg n j) :=
  SeqColim.stepLE (step A n) i j h

protected def cls (N : ℤ) : LTheory.Lconc A N →+ LTheory.Lmodel A N := Lmodel.of A N 0

variable {A n}

@[simp]
lemma transit_self (k : ℕ) (h : k ≤ k) : Lmodel.transit A n h = AddMonoidHom.id _ :=
  SeqColim.stepLE_self (step A n) k h

@[simp]
lemma transit_succ_self (k : ℕ) (h : k ≤ k + 1) :
    Lmodel.transit A n h = LTheory.Lconc.tensorLine (A.czIter k) (Lmodel.deg n k) :=
  SeqColim.stepLE_succ_self (step A n) k h

lemma transit_succ {i j : ℕ} (h : i ≤ j) (h' : i ≤ j + 1) (x : LTheory.Lconc (A.czIter i) (Lmodel.deg n i)) :
    Lmodel.transit A n h' x = LTheory.Lconc.tensorLine (A.czIter j) (Lmodel.deg n j) (Lmodel.transit A n h x) :=
  DFunLike.congr_fun (SeqColim.stepLE_succ (step A n) h h') x

lemma transit_transit {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (x : LTheory.Lconc (A.czIter i) (Lmodel.deg n i)) :
    Lmodel.transit A n hjk (Lmodel.transit A n hij x) = Lmodel.transit A n (hij.trans hjk) x :=
  DFunLike.congr_fun (SeqColim.stepLE_comp (step A n) hij hjk) x

@[simp]
lemma of_transit {i j : ℕ} (h : i ≤ j) (x : LTheory.Lconc (A.czIter i) (Lmodel.deg n i)) :
    Lmodel.of A n j (Lmodel.transit A n h x) = Lmodel.of A n i x :=
  AddCommGroup.DirectLimit.of_f (G := fun k ↦ LTheory.Lconc (A.czIter k) (Lmodel.deg n k)) h x

@[simp]
lemma of_tensorLine (k : ℕ) (x : LTheory.Lconc (A.czIter k) (Lmodel.deg n k)) :
    Lmodel.of A n (k + 1) (LTheory.Lconc.tensorLine (A.czIter k) (Lmodel.deg n k) x) = Lmodel.of A n k x := by
  have h := of_transit (A := A) (n := n) (Nat.le_succ k) x
  rw [transit_succ_self] at h
  exact h

theorem exists_of (z : LTheory.Lmodel A n) : ∃ k x, Lmodel.of A n k x = z :=
  AddCommGroup.DirectLimit.induction_on (G := fun k ↦ LTheory.Lconc (A.czIter k) (Lmodel.deg n k))
    (C := fun z ↦ ∃ k x, Lmodel.of A n k x = z) z fun k x ↦ ⟨k, x, rfl⟩

theorem exists_of₂ (z w : LTheory.Lmodel A n) : ∃ k x y, Lmodel.of A n k x = z ∧ Lmodel.of A n k y = w := by
  obtain ⟨i, x, rfl⟩ := exists_of z
  obtain ⟨j, y, rfl⟩ := exists_of w
  exact ⟨max i j, Lmodel.transit A n (le_max_left i j) x, Lmodel.transit A n (le_max_right i j) y,
    of_transit _ _, of_transit _ _⟩

theorem of_eq_zero_iff {k : ℕ} (x : LTheory.Lconc (A.czIter k) (Lmodel.deg n k)) :
    Lmodel.of A n k x = 0 ↔ ∃ l, ∃ h : k ≤ l, Lmodel.transit A n h x = 0 := by
  refine ⟨fun hx ↦ AddCommGroup.DirectLimit.of.zero_exact
    (G := fun k ↦ LTheory.Lconc (A.czIter k) (Lmodel.deg n k)) (f := SeqColim.stepLE (step A n)) k x hx, ?_⟩
  rintro ⟨l, h, hx⟩
  rw [← of_transit h, hx, map_zero]

theorem of_eq_of_iff {i j : ℕ} (x : LTheory.Lconc (A.czIter i) (Lmodel.deg n i))
    (y : LTheory.Lconc (A.czIter j) (Lmodel.deg n j)) :
    Lmodel.of A n i x = Lmodel.of A n j y ↔
      ∃ l, ∃ (hi : i ≤ l) (hj : j ≤ l), Lmodel.transit A n hi x = Lmodel.transit A n hj y := by
  constructor
  · intro hxy
    have h0 : Lmodel.of A n (max i j) (Lmodel.transit A n (le_max_left i j) x -
        Lmodel.transit A n (le_max_right i j) y) = 0 := by
      rw [map_sub, of_transit, of_transit, hxy, sub_self]
    obtain ⟨l, hl, h⟩ := (of_eq_zero_iff _).mp h0
    refine ⟨l, (le_max_left i j).trans hl, (le_max_right i j).trans hl, ?_⟩
    rwa [map_sub, transit_transit, transit_transit, sub_eq_zero] at h
  · rintro ⟨l, hi, hj, h⟩
    rw [← of_transit hi, h, of_transit]

theorem of_eq_of_iff_same {k : ℕ} (x y : LTheory.Lconc (A.czIter k) (Lmodel.deg n k)) :
    Lmodel.of A n k x = Lmodel.of A n k y ↔ ∃ l, ∃ h : k ≤ l, Lmodel.transit A n h x = Lmodel.transit A n h y := by
  rw [of_eq_of_iff]
  exact ⟨fun ⟨l, hi, _, h⟩ ↦ ⟨l, hi, h⟩, fun ⟨l, h, h'⟩ ↦ ⟨l, h, h, h'⟩⟩

theorem hom_ext {P : Type*} [AddCommMonoid P] {g₁ g₂ : LTheory.Lmodel A n →+ P}
    (h : ∀ k x, g₁ (Lmodel.of A n k x) = g₂ (Lmodel.of A n k x)) : g₁ = g₂ :=
  AddCommGroup.DirectLimit.hom_ext (G := fun k ↦ LTheory.Lconc (A.czIter k) (Lmodel.deg n k))
    (f := SeqColim.stepLE (step A n)) P fun k ↦ AddMonoidHom.ext (h k)

variable (A n) in

protected def lift {P : Type*} [AddCommMonoid P] (g : ∀ k, LTheory.Lconc (A.czIter k) (Lmodel.deg n k) →+ P)
    (hg : ∀ k x, g (k + 1) (LTheory.Lconc.tensorLine (A.czIter k) (Lmodel.deg n k) x) = g k x) :
    LTheory.Lmodel A n →+ P :=
  AddCommGroup.DirectLimit.lift (fun k ↦ LTheory.Lconc (A.czIter k) (Lmodel.deg n k))
    (SeqColim.stepLE (step A n)) P g fun _ _ h x ↦ SeqColim.apply_stepLE _ g hg h x

@[simp]
lemma lift_of {P : Type*} [AddCommMonoid P] (g : ∀ k, LTheory.Lconc (A.czIter k) (Lmodel.deg n k) →+ P)
    (hg : ∀ k x, g (k + 1) (LTheory.Lconc.tensorLine (A.czIter k) (Lmodel.deg n k) x) = g k x) (k : ℕ)
    (x : LTheory.Lconc (A.czIter k) (Lmodel.deg n k)) : Lmodel.lift A n g hg (Lmodel.of A n k x) = g k x :=
  AddCommGroup.DirectLimit.lift_of (G := fun k ↦ LTheory.Lconc (A.czIter k) (Lmodel.deg n k)) P g _ k x

@[simp]
lemma lift_cls {P : Type*} [AddCommMonoid P] (g : ∀ k, LTheory.Lconc (A.czIter k) (Lmodel.deg n k) →+ P)
    (hg : ∀ k x, g (k + 1) (LTheory.Lconc.tensorLine (A.czIter k) (Lmodel.deg n k) x) = g k x)
    (x : LTheory.Lconc A n) : Lmodel.lift A n g hg (Lmodel.cls A n x) = g 0 x :=
  lift_of g hg 0 x

lemma map_mapIter_tensorLine {B : LTheory.InvCat} (Φ : A ⟶ B) (k : ℕ)
    (x : LTheory.Lconc (A.czIter k) (Lmodel.deg n k)) :
    LTheory.Lconc.map (CZ.mapIter (k + 1) Φ) (LTheory.Lconc.tensorLine (A.czIter k) (Lmodel.deg n k) x) =
      LTheory.Lconc.tensorLine (B.czIter k) (Lmodel.deg n k) (LTheory.Lconc.map (CZ.mapIter k Φ) x) :=
  (LTheory.Lconc.tensorLine_map (CZ.mapIter k Φ) x).symm

lemma map_mapIter_transit {B : LTheory.InvCat} (Φ : A ⟶ B) {i j : ℕ} (h : i ≤ j)
    (x : LTheory.Lconc (A.czIter i) (Lmodel.deg n i)) :
    LTheory.Lconc.map (CZ.mapIter j Φ) (Lmodel.transit A n h x) =
      Lmodel.transit B n h (LTheory.Lconc.map (CZ.mapIter i Φ) x) :=
  DFunLike.congr_fun (SeqColim.comp_stepLE (step A n) (s' := step B n)
    (fun k ↦ LTheory.Lconc.map (CZ.mapIter k Φ)) (map_mapIter_tensorLine Φ) h) x

lemma map_compat {B : LTheory.InvCat} (Φ : A ⟶ B) (i j : ℕ) (h : i ≤ j) :
    (LTheory.Lconc.map (CZ.mapIter j Φ)).comp (SeqColim.stepLE (step A n) i j h) =
      (SeqColim.stepLE (step B n) i j h).comp (LTheory.Lconc.map (CZ.mapIter i Φ)) :=
  SeqColim.comp_stepLE (step A n) (s' := step B n) (fun k ↦ LTheory.Lconc.map (CZ.mapIter k Φ))
    (map_mapIter_tensorLine Φ) h

protected def map {A B : LTheory.InvCat} (Φ : A ⟶ B) (n : ℤ) : LTheory.Lmodel A n →+ LTheory.Lmodel B n :=
  AddCommGroup.DirectLimit.map (G := fun k ↦ LTheory.Lconc (A.czIter k) (Lmodel.deg n k))
    (G' := fun k ↦ LTheory.Lconc (B.czIter k) (Lmodel.deg n k)) (f := SeqColim.stepLE (step A n))
    (f' := SeqColim.stepLE (step B n)) (fun k ↦ LTheory.Lconc.map (CZ.mapIter k Φ)) (map_compat Φ)

@[simp]
lemma map_of {B : LTheory.InvCat} (Φ : A ⟶ B) (k : ℕ) (x : LTheory.Lconc (A.czIter k) (Lmodel.deg n k)) :
    Lmodel.map Φ n (Lmodel.of A n k x) = Lmodel.of B n k (LTheory.Lconc.map (CZ.mapIter k Φ) x) :=
  AddCommGroup.DirectLimit.map_apply_of (G := fun k ↦ LTheory.Lconc (A.czIter k) (Lmodel.deg n k))
    (G' := fun k ↦ LTheory.Lconc (B.czIter k) (Lmodel.deg n k)) (fun k ↦ LTheory.Lconc.map (CZ.mapIter k Φ))
    (map_compat Φ) x

variable (A n) in

theorem map_id : Lmodel.map (𝟙 A) n = AddMonoidHom.id (LTheory.Lmodel A n) :=
  hom_ext fun k x ↦ by rw [map_of, CZ.mapIter_id, LTheory.Lconc.map_id]; rfl

theorem map_comp {B C : LTheory.InvCat} (Φ : A ⟶ B) (Ψ : B ⟶ C) (n : ℤ) :
    Lmodel.map (Φ ≫ Ψ) n = (Lmodel.map Ψ n).comp (Lmodel.map Φ n) :=
  hom_ext fun k x ↦ by
    rw [AddMonoidHom.comp_apply, map_of, map_of, map_of, CZ.mapIter_comp, LTheory.Lconc.map_comp]; rfl

theorem map_unitaryIso {B : LTheory.InvCat} {Φ Ψ : A ⟶ B} (e : LTheory.InvCat.UnitaryIso Φ Ψ) (n : ℤ) :
    Lmodel.map Φ n = Lmodel.map Ψ n :=
  hom_ext fun k x ↦ by
    rw [map_of, map_of, LTheory.Lconc.map_eq_of_unitaryIso (CZ.mapIterUnitaryIso k e)]

theorem map_finSum {B : LTheory.InvCat} {ι : Type*} [Fintype ι] {Φ : ι → (A ⟶ B)} {S : A ⟶ B}
    (h : LTheory.InvCat.IsFinSum Φ S) (n : ℤ) : Lmodel.map S n = ∑ i, Lmodel.map (Φ i) n :=
  hom_ext fun k x ↦ by
    rw [map_of, LTheory.Lconc.map_finSum (CZ.mapIterIsFinSum k h), AddMonoidHom.finset_sum_apply,
      AddMonoidHom.finset_sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_of (Φ i) k x).symm

theorem cls_map {B : LTheory.InvCat} (Φ : A ⟶ B) (N : ℤ) (x : LTheory.Lconc A N) :
    Lmodel.cls B N (LTheory.Lconc.map Φ x) = Lmodel.map Φ N (Lmodel.cls A N x) :=
  (map_of Φ 0 x).symm

lemma cls_eq_of (x : LTheory.Lconc A n) : Lmodel.cls A n x = Lmodel.of A n 0 x := rfl

variable (A n) in

protected def ofDeg (k : ℕ) {N : ℤ} (h : N = n + k) : LTheory.Lconc (A.czIter k) N →+ LTheory.Lmodel A n :=
  (Lmodel.of A n k).comp (LTheory.Lconc.castDeg (h.trans (deg_eq n k).symm)).toAddMonoidHom

lemma ofDeg_apply (k : ℕ) {N : ℤ} (h : N = n + k) (x : LTheory.Lconc (A.czIter k) N) :
    Lmodel.ofDeg A n k h x = Lmodel.of A n k (LTheory.Lconc.castDeg (h.trans (deg_eq n k).symm) x) := rfl

lemma of_eq_ofDeg (k : ℕ) (x : LTheory.Lconc (A.czIter k) (Lmodel.deg n k)) :
    Lmodel.of A n k x = Lmodel.ofDeg A n k (deg_eq n k) x := rfl

lemma of_eq_ofDeg_castDeg (k : ℕ) (x : LTheory.Lconc (A.czIter k) (Lmodel.deg n k)) :
    Lmodel.of A n k x = Lmodel.ofDeg A n k rfl (LTheory.Lconc.castDeg (deg_eq n k) x) := by
  rw [ofDeg_apply, LTheory.Lconc.castDeg_castDeg]; rfl

lemma ofDeg_zero {N : ℤ} (h : N = n + ((0 : ℕ) : ℤ)) (x : LTheory.Lconc A N) :
    Lmodel.ofDeg A n 0 h x = Lmodel.cls A n (LTheory.Lconc.castDeg (by simpa using h) x) := rfl

lemma ofDeg_tensorLine (k : ℕ) {N : ℤ} (h : N = n + k) (h' : N + 1 = n + ((k + 1 : ℕ) : ℤ))
    (x : LTheory.Lconc (A.czIter k) N) :
    Lmodel.ofDeg A n (k + 1) h' (LTheory.Lconc.tensorLine (A.czIter k) N x) = Lmodel.ofDeg A n k h x := by
  obtain rfl : N = Lmodel.deg n k := h.trans (deg_eq n k).symm
  exact of_tensorLine k x

theorem exists_ofDeg (z : LTheory.Lmodel A n) :
    ∃ (k : ℕ) (x : LTheory.Lconc (A.czIter k) (n + k)), Lmodel.ofDeg A n k rfl x = z := by
  obtain ⟨k, x, rfl⟩ := exists_of z
  exact ⟨k, LTheory.Lconc.castDeg (deg_eq n k) x, (of_eq_ofDeg_castDeg k x).symm⟩

@[simp]
lemma ofDeg_castDeg (k : ℕ) {N M : ℤ} (h : M = n + k) (h' : N = M) (x : LTheory.Lconc (A.czIter k) N) :
    Lmodel.ofDeg A n k h (LTheory.Lconc.castDeg h' x) = Lmodel.ofDeg A n k (h'.trans h) x := by
  rw [ofDeg_apply, ofDeg_apply, LTheory.Lconc.castDeg_castDeg]

lemma map_ofDeg {B : LTheory.InvCat} (Φ : A ⟶ B) (k : ℕ) {N : ℤ} (h : N = n + k)
    (x : LTheory.Lconc (A.czIter k) N) :
    Lmodel.map Φ n (Lmodel.ofDeg A n k h x) = Lmodel.ofDeg B n k h (LTheory.Lconc.map (CZ.mapIter k Φ) x) := by
  rw [ofDeg_apply, ofDeg_apply, map_of, LTheory.Lconc.map_castDeg]

theorem of_injective (i : ℕ)
    (h : ∀ k, i ≤ k → Function.Injective (LTheory.Lconc.tensorLine (A.czIter k) (Lmodel.deg n k))) :
    Function.Injective (Lmodel.of A n i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨l, hl, hx⟩ := (of_eq_zero_iff x).mp hx
  exact SeqColim.stepLE_injective (step A n) h hl (hx.trans (map_zero _).symm)

theorem of_surjective (i : ℕ)
    (h : ∀ k, i ≤ k → Function.Surjective (LTheory.Lconc.tensorLine (A.czIter k) (Lmodel.deg n k))) :
    Function.Surjective (Lmodel.of A n i) := by
  intro z
  obtain ⟨k, y, rfl⟩ := exists_of z
  rcases le_total k i with hki | hik
  · exact ⟨Lmodel.transit A n hki y, of_transit hki y⟩
  · obtain ⟨x, rfl⟩ := SeqColim.stepLE_surjective (step A n) h hik y
    exact ⟨x, (of_transit hik x).symm⟩

theorem cls_bijective
    (h : ∀ k, Function.Bijective (LTheory.Lconc.tensorLine (A.czIter k) (Lmodel.deg n k))) :
    Function.Bijective (Lmodel.cls A n) :=
  ⟨of_injective 0 fun k _ ↦ (h k).1, of_surjective 0 fun k _ ↦ (h k).2⟩

theorem cls_bijective_of_nonneg (hn : 0 ≤ n)
    (h : ∀ (k : ℕ) (N : ℤ), 0 ≤ N → Function.Bijective (LTheory.Lconc.tensorLine (A.czIter k) N)) :
    Function.Bijective (Lmodel.cls A n) :=
  cls_bijective fun k ↦ h k _ (deg_nonneg hn k)

theorem eq_zero_of_swindle (s : A.Swindle) (x : LTheory.Lmodel A n) : x = 0 :=
  s.eq_zero_of_map (fun Φ ↦ Lmodel.map Φ n) (map_id A n) (fun Φ Ψ ↦ map_comp Φ Ψ n)
    (fun e ↦ map_unitaryIso e n) (fun h ↦ map_finSum h n) x

theorem czPos_eq_zero (B : LTheory.InvCat) (x : LTheory.Lmodel B.czPos n) : x = 0 :=
  eq_zero_of_swindle (CZ.posSwindle B) x

theorem czNeg_eq_zero (B : LTheory.InvCat) (x : LTheory.Lmodel B.czNeg n) : x = 0 :=
  eq_zero_of_swindle (CZ.negSwindle B) x

protected instance (B : LTheory.InvCat) (n : ℤ) : Subsingleton (LTheory.Lmodel B.czPos n) :=
  ⟨fun x y ↦ by rw [czPos_eq_zero B x, czPos_eq_zero B y]⟩

protected instance (B : LTheory.InvCat) (n : ℤ) : Subsingleton (LTheory.Lmodel B.czNeg n) :=
  ⟨fun x y ↦ by rw [czNeg_eq_zero B x, czNeg_eq_zero B y]⟩

end Lmodel

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CutBoundary
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

namespace SymComplex

variable {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
  {J : Compression.StrictInvolution V} {N : ℤ} (X : LTheory.SymComplex J (N + 1))

private def bdSec (σ₁ : X.C.X 0 ⟶ (Compression.dualComplex J (N + 1) X.C).X 0) (σ₂ : X.C.X 0 ⟶ X.C.X 1) :
    X.bdC.X (-1) ⟶ X.bdC.X 0 :=
  -(sndX X.φ 0 ≫ (σ₁ ≫ inlX X.φ 0 1 (by simp) + σ₂ ≫ inrX X.φ 1))

lemma bdSec_d {σ₁ : X.C.X 0 ⟶ (Compression.dualComplex J (N + 1) X.C).X 0} {σ₂ : X.C.X 0 ⟶ X.C.X 1}
    (hσ : σ₁ ≫ X.φ.f 0 + σ₂ ≫ X.C.d 1 0 = 𝟙 _)
    (hz : IsZero ((Compression.dualComplex J (N + 1) X.C).X (-1))) :
    X.bdSec σ₁ σ₂ ≫ X.bdC.d 0 (-1) = 𝟙 _ := by
  change (-(sndX X.φ 0 ≫ (σ₁ ≫ inlX X.φ 0 1 (by simp) + σ₂ ≫ inrX X.φ 1))) ≫
    (-(LTheory.cone X.φ).d 1 0) = 𝟙 ((LTheory.cone X.φ).X 0)
  have hl : inlX X.φ (-1) 0 (by simp) = 0 := hz.eq_of_src _ _
  rw [Preadditive.neg_comp_neg, LTheory.cone.id_X X.φ 0 (-1) (by simp), hl, comp_zero]
  simp only [homotopyCofiber_d, assoc, add_comp, comp_add,
    inlX_d X.φ 1 0 (-1) (by simp) (by simp), inrX_d, hl, comp_zero, neg_zero, zero_add]
  rw [← comp_add, ← assoc σ₁, ← assoc σ₂, ← add_comp, hσ, id_comp]

private def bdRet (ρ : X.bdC.X (-1) ⟶ X.bdC.X 0) : X.bdC.X N ⟶ X.bdC.X (N + 1) :=
  (inv X.bdSwap).f N ≫ ((N + 1).negOnePow • J.star
    ((X.bdC.XIsoOfEq (by omega : N - (N + 1) = -1)).hom ≫ ρ ≫
      (X.bdC.XIsoOfEq (by omega : 0 = N - N)).hom)) ≫ X.bdSwap.f (N + 1)

lemma d_bdRet {ρ : X.bdC.X (-1) ⟶ X.bdC.X 0} (hρ : ρ ≫ X.bdC.d 0 (-1) = 𝟙 _) :
    X.bdC.d (N + 1) N ≫ X.bdRet ρ = 𝟙 _ := by
  have hρ' : ((X.bdC.XIsoOfEq (by omega : N - (N + 1) = -1)).hom ≫ ρ ≫
      (X.bdC.XIsoOfEq (by omega : 0 = N - N)).hom) ≫ X.bdC.d (N - N) (N - (N + 1)) = 𝟙 _ := by
    rw [assoc, assoc, HomologicalComplex.XIsoOfEq_hom_comp_d,
      ← HomologicalComplex.d_comp_XIsoOfEq_hom X.bdC (show (-1 : ℤ) = N - (N + 1) by omega),
      reassoc_of% hρ]
    simp
  have h₁ : X.bdC.d (N + 1) N ≫ (inv X.bdSwap).f N =
      (inv X.bdSwap).f (N + 1) ≫ (Compression.dualComplex J N X.bdC).d (N + 1) N :=
    ((inv X.bdSwap).comm (N + 1) N).symm
  rw [bdRet, ← assoc, h₁, assoc, ← assoc ((Compression.dualComplex J N X.bdC).d (N + 1) N), dualComplex_d,
    Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
    ← J.star_comp, hρ', J.star_id]
  erw [id_comp]
  rw [← comp_f, IsIso.inv_hom_id, id_f]

end SymComplex

lemma KaroubiFiltration.contractibleMod_of_le {A' : LTheory.InvCat} {F : LTheory.KaroubiFiltration A'}
    {D : ChainComplex A' ℤ} {p q : D ⟶ D} (h : F.ContractibleMod p) (hq : q ≫ q = q)
    (hqp : q ≫ p = q) : F.ContractibleMod q := by
  obtain ⟨e, -, heU, ⟨H⟩⟩ := h
  refine ⟨q ≫ e ≫ q, by simp only [assoc, hq, reassoc_of% hq], fun r ↦ ?_,
    ⟨LTheory.homotopyCongr ((H.compRight q).compLeft q) rfl (by rw [reassoc_of% hqp, hq])⟩⟩
  rw [comp_f, comp_f, ← assoc]
  exact ((heU r).comp_left _).comp_right _

namespace CZ

variable {A : LTheory.InvCat} {N : ℤ}

lemma isZero_obj_of_isZero {X : A.cz} (h : IsZero X) (v : ℤ) : IsZero (X.obj v) := by
  rw [IsZero.iff_id_eq_zero, ← id_apply_self, h.eq_of_src (𝟙 X) 0, zero_apply]

lemma isZero_cut_E_of_isZero {X : A.cz} (h : IsZero X) (p : ℤ → Prop) [DecidablePred p] :
    IsZero (CZ.cut X p).E :=
  isZero_of_forall fun v ↦ by
    change IsZero (if p v then CZ.splitE (X.obj v) else CZ.splitU (X.obj v)).E
    split_ifs
    · exact isZero_obj_of_isZero h v
    · exact isZero_zero A

lemma isZero_X_of_p_eq_id {P : LTheory.SymPoincare A.cz.inv (N + 1)} (hp : P.p = 𝟙 _) {r : ℤ}
    (hr : r < 0 ∨ N + 1 < r) : IsZero (P.C.X r) := by
  rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.id_f, ← hp]
  exact P.support r hr

lemma exists_bound_family {X Y : ℤ → A.cz} (f : ∀ r, X r ⟶ Y r) (S : Finset ℤ)
    (h : ∀ r ∉ S, f r = 0) : ∃ b : ℕ, ∀ r, CZ.PropLE (f r).1 b := by
  refine ⟨S.sup fun r ↦ Classical.choose (exists_propLE (f r)), fun r ↦ ?_⟩
  by_cases hr : r ∈ S
  · exact (Classical.choose_spec (exists_propLE (f r))).mono
      (Finset.le_sup (f := fun r ↦ Classical.choose (exists_propLE (f r))) hr)
  · rw [h r hr]
    exact CZ.PropLE.zero _

namespace CutData

variable {P : LTheory.SymPoincare A.cz.inv (N + 1)} (D : CutData P)

lemma isZero_thomC (hp : P.p = 𝟙 _) {r : ℤ} (hr : r < 0 ∨ N + 1 < r) : IsZero (D.thomC.X r) :=
  isZero_cut_E_of_isZero (isZero_X_of_p_eq_id hp hr) _

lemma pT_eq_id (hp : P.p = 𝟙 _) : D.pT = 𝟙 _ := by
  ext r : 1
  rw [pT_f, hp, id_f, id_comp, HSFormal.Splitting.ιE_πE]
  rfl

lemma bdP_eq_id (hp : P.p = 𝟙 _) : D.thom.bdP = 𝟙 _ := by
  ext r : 1
  change (LTheory.coneMap (Compression.dualHom A.cz.inv (N + 1) D.pT) D.pT D.thom.comm).f (r + 1) = 𝟙 _
  apply ext_from_X D.thom.φ r (r + 1) (by simp)
  · rw [inlX_coneMap_f, dualHom_f, D.pT_eq_id hp, id_f]
    erw [A.cz.inv.star_id, id_comp, comp_id]
  · rw [inrX_coneMap_f, D.pT_eq_id hp, id_f]
    erw [id_comp, comp_id]

lemma ιE_comp_idem {r : ℤ} {Y : A.cz} (g : P.C.X r ⟶ Y) (hg : CZ.PropLE g.1 D.b) (s : ℤ)
    (hs : D.t r + D.b ≤ s) :
    (D.σ r).ιE ≫ g ≫ (CZ.cut Y (fun v ↦ v < s)).idem = (D.σ r).ιE ≫ g := by
  rw [← assoc]
  refine comp_cut_idem _ _ fun w v hw ↦ ?_
  erw [cut_ιE_eq_diag, diag_comp_apply]
  by_cases hv : v < D.t r
  · erw [hg w v (by rw [lt_abs]; omega), comp_zero]
  · exact (isZero_cut_E (P.C.X r) (fun x ↦ x < D.t r) hv).eq_of_src _ _

private structure Sec where
  ψ : P.C ⟶ Compression.dualComplex A.cz.inv (N + 1) P.C
  H : Homotopy (ψ ≫ P.φ) P.p
  hψ : CZ.PropLE (ψ.f 0).1 D.b
  hH : CZ.PropLE (H.hom 0 1).1 D.b
  ht : D.t 0 + D.b ≤ D.t (N + 1 - 0)

variable {D}

namespace Sec

variable (S : D.Sec)

private def σ₁ : D.thomC.X 0 ⟶ (Compression.dualComplex A.cz.inv (N + 1) D.thomC).X 0 :=
  (D.σ 0).ιE ≫ S.ψ.f 0 ≫ (D.σ (N + 1 - 0)).πE

private def σ₂ : D.thomC.X 0 ⟶ D.thomC.X 1 := -((D.σ 0).ιE ≫ S.H.hom 0 1 ≫ (D.σ 1).πE)

lemma sec_eq (hp : P.p = 𝟙 _) : S.σ₁ ≫ D.θ.f 0 + S.σ₂ ≫ D.thomC.d 1 0 = 𝟙 _ := by
  have hc := S.H.comm 0
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by simp)] at hc
  have h0 : P.C.d 0 (-1) = 0 := (isZero_X_of_p_eq_id hp (by omega)).eq_of_tgt _ _
  have hp0 : P.p.f 0 = 𝟙 _ := by rw [hp, id_f]
  rw [h0, zero_comp, zero_add, hp0, comp_f] at hc
  have ht1 : D.t 0 + D.b ≤ D.t 1 := by simpa using D.ht 1
  have e₁ : S.σ₁ ≫ D.θ.f 0 = (D.σ 0).ιE ≫ (S.ψ.f 0 ≫ P.φ.f 0) ≫ (D.σ 0).πE := by
    simp only [σ₁, CutData.θ, comp_f, dualHom_f, SplitCx.toQuot_f, assoc]
    erw [star_cut_πE]
    change (D.σ 0).ιE ≫ S.ψ.f 0 ≫ (D.σ (N + 1 - 0)).πE ≫ (D.σ (N + 1 - 0)).ιE ≫ P.φ.f 0 ≫
      (D.σ 0).πE = _
    rw [← assoc (D.σ (N + 1 - 0)).πE, ← HSFormal.Splitting.idem]
    rw [← assoc (S.ψ.f 0), ← assoc (D.σ 0).ιE,
      D.ιE_comp_idem (Y := P.C.X (N + 1 - 0)) (S.ψ.f 0) S.hψ _ S.ht]
    simp only [assoc]
  have e₂ : S.σ₂ ≫ D.thomC.d 1 0 = -((D.σ 0).ιE ≫ (S.H.hom 0 1 ≫ P.C.d 1 0) ≫ (D.σ 0).πE) := by
    simp only [σ₂, SplitCx.quot_d, Preadditive.neg_comp, assoc]
    rw [← assoc (D.σ 1).πE, ← HSFormal.Splitting.idem, ← assoc (S.H.hom 0 1), ← assoc (D.σ 0).ιE,
      D.ιE_comp_idem (S.H.hom 0 1) S.hH _ ht1]
    simp only [assoc]
  rw [e₁, e₂, hc, add_comp, comp_add, id_comp, HSFormal.Splitting.ιE_πE]
  abel

end Sec

variable (S : D.Sec) (hp : P.p = 𝟙 _)

private def ρ : D.thom.bdC.X (-1) ⟶ D.thom.bdC.X 0 := D.thom.bdSec S.σ₁ S.σ₂

include hp in
lemma ρ_d : ρ S ≫ D.thom.bdC.d 0 (-1) = 𝟙 _ :=
  D.thom.bdSec_d (S.sec_eq hp) (D.isZero_thomC hp (by omega))

include hp in
lemma ρ_h₁ : ρ S ≫ D.thom.bdC.d 0 (-1) ≫ ρ S = ρ S := by
  rw [reassoc_of% (ρ_d S hp)]

lemma ρ_h₂ : HomologicalComplex.Hom.f (𝟙 D.thom.bdC) (-1) ≫ ρ S = ρ S := by
  rw [id_f, id_comp]

lemma ρ_h₃ : ρ S ≫ HomologicalComplex.Hom.f (𝟙 D.thom.bdC) 0 = ρ S := by rw [id_f, comp_id]

private def p₁ : D.thom.bdC ⟶ D.thom.bdC :=
  KarCancel.cancel (𝟙 _) (show (-1 : ℤ) + 1 = 0 by norm_num) (ρ S)

include hp in
lemma p₁_idem : p₁ S ≫ p₁ S = p₁ S :=
  KarCancel.cancel_idem (ρ_h₁ S hp) (ρ_h₂ S) (ρ_h₃ S) (id_comp _)

lemma p₁_f_of_ne {r : ℤ} (h : r ≠ -1) (h' : r ≠ 0) : (p₁ S).f r = 𝟙 _ := by
  rw [p₁, KarCancel.cancel_f_of_ne h h', id_f]

protected def τ : D.thom.bdC.X N ⟶ D.thom.bdC.X (N + 1) := D.thom.bdRet (ρ S)

private def ρ₂ : D.thom.bdC.X N ⟶ D.thom.bdC.X (N + 1) := (p₁ S).f N ≫ CutData.τ S

variable (hN : 0 ≤ N)

include hp hN in
lemma d_ρ₂ : D.thom.bdC.d (N + 1) N ≫ ρ₂ S = 𝟙 _ := by
  rw [ρ₂, ← assoc, ← (p₁ S).comm (N + 1) N, p₁_f_of_ne S (by omega) (by omega), id_comp]
  exact D.thom.d_bdRet (ρ_d S hp)

include hp hN in
lemma ρ₂_h₁ : ρ₂ S ≫ D.thom.bdC.d (N + 1) N ≫ ρ₂ S = ρ₂ S := by
  rw [d_ρ₂ S hp hN, comp_id]

include hp in
lemma ρ₂_h₂ : (p₁ S).f N ≫ ρ₂ S = ρ₂ S := by
  rw [ρ₂, ← assoc, idem_f (p₁_idem S hp)]

include hN in
lemma ρ₂_h₃ : ρ₂ S ≫ (p₁ S).f (N + 1) = ρ₂ S := by
  rw [p₁_f_of_ne S (by omega) (by omega), comp_id]

protected def truncIdem : D.thom.bdC ⟶ D.thom.bdC :=
  KarCancel.cancel (p₁ S) (show N + 1 = N + 1 from rfl) (ρ₂ S)

include hp hN in
lemma truncIdem_idem : CutData.truncIdem S ≫ CutData.truncIdem S = CutData.truncIdem S :=
  KarCancel.cancel_idem (ρ₂_h₁ S hp hN) (ρ₂_h₂ S hp) (ρ₂_h₃ S hN) (p₁_idem S hp)

include hp hN in

private def truncEquivId : LTheory.KarHtpyEquiv (𝟙 D.thom.bdC) (CutData.truncIdem S) :=
  (KarCancel.cancelEquiv (ρ_h₁ S hp) (ρ_h₂ S) (ρ_h₃ S) (id_comp _)).trans
    (KarCancel.cancelEquiv (ρ₂_h₁ S hp hN) (ρ₂_h₂ S hp) (ρ₂_h₃ S hN) (p₁_idem S hp))

include hp hN in

private def truncEquiv : LTheory.KarHtpyEquiv D.thom.bdP (CutData.truncIdem S) :=
  (D.bdP_eq_id hp).symm ▸ truncEquivId S hp hN

include hp in
lemma isZero_bdC {r : ℤ} (hr : r < -1 ∨ N + 1 < r) : IsZero (D.thom.bdC.X r) :=
  FreeLine.isZero_cone_X D.thom.φ (r + 1) (D.isZero_thomC hp (by omega))
    (D.isZero_thomC hp (by omega))

include hp hN in

lemma truncIdem_support : LTheory.SupportedIn (CutData.truncIdem S) 0 N := by
  intro r hr
  by_cases h₁ : r = -1
  · subst h₁
    rw [CutData.truncIdem, KarCancel.cancel_f_of_ne (by omega) (by omega), p₁, KarCancel.cancel_f_self,
      id_f, ρ_d S hp, sub_self]
  · by_cases h₂ : r = N + 1
    · subst h₂
      rw [CutData.truncIdem, KarCancel.cancel_f_succ, d_ρ₂ S hp hN, p₁_f_of_ne S (by omega) (by omega),
        sub_self]
    · exact (isZero_bdC (D := D) hp (by omega)).eq_of_src _ _

private abbrev lowerPair : LTheory.SymPair A.cz.inv N :=
  D.thom.boundaryPairOf D.pT_support (truncEquiv S hp hN) (truncIdem_idem S hp hN)
    (truncIdem_support S hp hN)

@[simp]
lemma lowerPair_D : (lowerPair S hp hN).D = Compression.dualComplex A.cz.inv (N + 1) D.thomC := rfl

@[simp]
lemma lowerPair_bd_C : (lowerPair S hp hN).bd.C = D.thom.bdC := rfl

@[simp]
lemma lowerPair_bd_p : (lowerPair S hp hN).bd.p = CutData.truncIdem S := rfl

lemma lowerPair_D_negHalf (r : ℤ) : CZ.negHalf A ((lowerPair S hp hN).D.X r) :=
  D.thomC_negHalf (N + 1 - r)

lemma lowerPair_bd_negHalf (r : ℤ) : CZ.negHalf A ((lowerPair S hp hN).bd.C.X r) :=
  (CZ.negHalf A).prop_of_iso (homotopyCofiber.XIsoBiprod D.thom.φ (r + 1) r (by simp)).symm
    (LTheory.IsAdditiveSub.biprod_mem (BinaryBiproduct.bicone _ _) (BinaryBiproduct.isBilimit _ _)
      (D.thomC_negHalf (N + 1 - r)) (D.thomC_negHalf (r + 1)))

theorem exists_lowerPair_window :
    ∃ Q : LTheory.SymPoincare A.czBdd.inv N,
      Nonempty ((lowerPair S hp hN).bd.HomotopyIsometry (Q.map (A.cz.subIncl (CZ.bdd A)))) := by
  have h0 : (CZ.bddFiltration A).ContractibleMod D.thom.bdP :=
    LTheory.KaroubiFiltration.contractibleMod_bd D.thom.p_idem D.thom.φ_kar D.thom.comm
      D.thom_isPoincare_mod
  have h1 : (CZ.bddFiltration A).ContractibleMod (lowerPair S hp hN).bd.p :=
    LTheory.KaroubiFiltration.contractibleMod_of_le h0 (truncIdem_idem S hp hN)
      (by rw [lowerPair_bd_p, D.bdP_eq_id hp]; exact comp_id _)
  exact LTheory.SymPoincare.exists_sub _ h1

end CutData

theorem exists_lowerPair (hN : 0 ≤ N) (P : LTheory.SymPoincare A.cz.inv (N + 1)) (hp : P.p = 𝟙 _) :
    ∃ (X : LTheory.SymPair A.cz.inv N) (Q : LTheory.SymPoincare A.czBdd.inv N),
      (∀ r, CZ.negHalf A (X.D.X r)) ∧ (∀ r, CZ.negHalf A (X.bd.C.X r)) ∧
      Nonempty (X.bd.HomotopyIsometry (Q.map (A.cz.subIncl (CZ.bdd A)))) := by
  obtain ⟨ψ, -, ⟨H⟩, -⟩ := P.poincare
  obtain ⟨b₁, hb₁⟩ := exists_bound_family (X := fun r ↦ P.C.X r) (Y := fun r ↦ P.C.X (r - 1))
    (fun r ↦ P.C.d r (r - 1)) (Finset.Icc 1 (N + 1)) fun r hr ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr
      rcases hr with hr | hr
      · exact (isZero_X_of_p_eq_id hp (by omega)).eq_of_tgt _ _
      · exact (isZero_X_of_p_eq_id hp (by omega)).eq_of_src _ _
  obtain ⟨b₂, hb₂⟩ := exists_bound_family
    (X := fun r ↦ (Compression.dualComplex A.cz.inv (N + 1) P.C).X r) (Y := fun r ↦ P.C.X r)
    (fun r ↦ P.φ.f r) (Finset.Icc 0 (N + 1)) fun r hr ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr
      exact (isZero_X_of_p_eq_id hp (by omega)).eq_of_tgt _ _
  obtain ⟨b₃, hb₃⟩ := exists_propLE (ψ.f 0)
  obtain ⟨b₄, hb₄⟩ := exists_propLE (H.hom 0 1)
  set b := b₁ + b₂ + b₃ + b₄ with hb
  let D : CutData P :=
    { b := b
      t := fun r ↦ r * b
      hd := fun r ↦ (hb₁ r).mono (by omega)
      hφ := fun r ↦ (hb₂ r).mono (by omega)
      ht := fun r ↦ le_of_eq (by ring)
      hp := fun r ↦ Or.inl (by rw [hp, id_f]) }
  let S : D.Sec :=
    { ψ := ψ
      H := H
      hψ := hb₃.mono (show b₃ ≤ b by omega)
      hH := hb₄.mono (show b₄ ≤ b by omega)
      ht := by
        change 0 * (b : ℤ) + b ≤ (N + 1 - 0) * b
        nlinarith [(Nat.cast_nonneg b : (0 : ℤ) ≤ b)] }
  obtain ⟨Q, hQ⟩ := CutData.exists_lowerPair_window S hp hN
  exact ⟨_, Q, CutData.lowerPair_D_negHalf S hp hN, CutData.lowerPair_bd_negHalf S hp hN, hQ⟩

theorem exists_lowerPair_cls (hN : 0 ≤ N) (P : LTheory.SymPoincare A.cz.inv (N + 1)) (hp : P.p = 𝟙 _) :
    ∃ (X : LTheory.SymPair A.cz.inv N) (Q : LTheory.SymPoincare A.inv N),
      (∀ r, CZ.negHalf A (X.D.X r)) ∧ (∀ r, CZ.negHalf A (X.bd.C.X r)) ∧
      LTheory.Lconc.cls X.bd = LTheory.Lconc.cls (Q.map (CZ.atZero A)) := by
  obtain ⟨X, Q, h₁, h₂, ⟨e⟩⟩ := exists_lowerPair hN P hp
  refine ⟨X, Q.map (Window.sumF A), h₁, h₂, ?_⟩
  have key : LTheory.Lconc.map (Window.sumF A ≫ CZ.atZero A) (LTheory.Lconc.cls Q) =
      LTheory.Lconc.cls (Q.map (A.cz.subIncl (CZ.bdd A))) := by
    rw [CZ.atZero, ← Category.assoc, LTheory.Lconc.map_comp, AddMonoidHom.comp_apply,
      LTheory.Lconc.map_eq_of_unitaryIso (Window.sumOfBaseIso A), LTheory.Lconc.map_id, AddMonoidHom.id_apply,
      LTheory.Lconc.map_cls]
  rw [LTheory.Lconc.cls_eq_of_isometry e, ← key, LTheory.Lconc.map_comp, AddMonoidHom.comp_apply, LTheory.Lconc.map_cls,
    LTheory.Lconc.map_cls]

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CutIsoGen
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

section SecondOrder

variable {B Z : ChainComplex V ℤ} {b₁ b₂ : B ⟶ Z} (Hd : Homotopy (b₁ + b₂) 0)
  {φ₁ φ₂ : Compression.dualComplex J N B ⟶ B} (W : Homotopy φ₁ φ₂)

private def soL (i k : ℤ) : (Compression.dualComplex J N Z).X i ⟶ Z.X k :=
  -((Compression.dualHomotopy J N Hd).hom i (i + 1) ≫ W.hom (i + 1) k ≫ b₁.f k +
    (Compression.dualHom J N b₂).f i ≫ W.hom i (i + 1) ≫ Hd.hom (i + 1) k)

lemma soL_spec (i i₀ i₁ i₂ : ℤ) (h₀ : i₀ + 1 = i) (h₁ : i + 1 = i₁) (h₂ : i₁ + 1 = i₂) :
    (Compression.dualHom J N b₁).f i ≫ W.hom i i₁ ≫ b₁.f i₁ - (Compression.dualHom J N b₂).f i ≫ W.hom i i₁ ≫ b₂.f i₁ -
        (Compression.dualHomotopy J N Hd).hom i i₁ ≫ (φ₁ - φ₂).f i₁ ≫ b₁.f i₁ +
        (Compression.dualHom J N b₂).f i ≫ (φ₁ - φ₂).f i ≫ Hd.hom i i₁ =
      soL Hd W i i₂ ≫ Z.d i₂ i₁ - (Compression.dualComplex J N Z).d i i₀ ≫ soL Hd W i₀ i₁ := by
  subst h₀ h₁ h₂
  have hW₀ := homotopy_comm W (i₀ + 1) i₀ (i₀ + 1 + 1) (by simp) (by simp)
  have hW₁ := homotopy_comm W (i₀ + 1 + 1) (i₀ + 1) (i₀ + 1 + 1 + 1) (by simp) (by simp)
  have hH := homotopy_comm Hd (i₀ + 1 + 1) (i₀ + 1) (i₀ + 1 + 1 + 1) (by simp) (by simp)
  have hD := homotopy_comm (Compression.dualHomotopy J N Hd) (i₀ + 1) i₀ (i₀ + 1 + 1) (by simp) (by simp)
  have c₁ : b₁.f (i₀ + 1 + 1 + 1) ≫ Z.d (i₀ + 1 + 1 + 1) (i₀ + 1 + 1) =
      B.d (i₀ + 1 + 1 + 1) (i₀ + 1 + 1) ≫ b₁.f (i₀ + 1 + 1) := b₁.comm _ _
  have c₂ : (Compression.dualComplex J N Z).d (i₀ + 1) i₀ ≫ (Compression.dualHom J N b₂).f i₀ =
      (Compression.dualHom J N b₂).f (i₀ + 1) ≫ (Compression.dualComplex J N B).d (i₀ + 1) i₀ :=
    ((Compression.dualHom J N b₂).comm _ _).symm
  simp only [add_f_apply, zero_f, add_zero, dualHom_add, dualHom_zero] at hW₀ hW₁ hH hD
  have eW₁ : W.hom (i₀ + 1 + 1) (i₀ + 1 + 1 + 1) ≫ B.d (i₀ + 1 + 1 + 1) (i₀ + 1 + 1) =
      φ₁.f (i₀ + 1 + 1) - φ₂.f (i₀ + 1 + 1) -
        (Compression.dualComplex J N B).d (i₀ + 1 + 1) (i₀ + 1) ≫ W.hom (i₀ + 1) (i₀ + 1 + 1) := by
    rw [hW₁]; abel
  have eW₀ : (Compression.dualComplex J N B).d (i₀ + 1) i₀ ≫ W.hom i₀ (i₀ + 1) =
      φ₁.f (i₀ + 1) - φ₂.f (i₀ + 1) - W.hom (i₀ + 1) (i₀ + 1 + 1) ≫ B.d (i₀ + 1 + 1) (i₀ + 1) := by
    rw [hW₀]; abel
  have eH : Hd.hom (i₀ + 1 + 1) (i₀ + 1 + 1 + 1) ≫ Z.d (i₀ + 1 + 1 + 1) (i₀ + 1 + 1) =
      b₁.f (i₀ + 1 + 1) + b₂.f (i₀ + 1 + 1) -
        B.d (i₀ + 1 + 1) (i₀ + 1) ≫ Hd.hom (i₀ + 1) (i₀ + 1 + 1) := by
    rw [hH]; abel
  have eD : (Compression.dualComplex J N Z).d (i₀ + 1) i₀ ≫ (Compression.dualHomotopy J N Hd).hom i₀ (i₀ + 1) =
      (Compression.dualHom J N b₁).f (i₀ + 1) + (Compression.dualHom J N b₂).f (i₀ + 1) -
        (Compression.dualHomotopy J N Hd).hom (i₀ + 1) (i₀ + 1 + 1) ≫
          (Compression.dualComplex J N B).d (i₀ + 1 + 1) (i₀ + 1) := by
    rw [hD]; simp
  simp only [soL, Preadditive.neg_comp, Preadditive.comp_neg, add_comp, comp_add, assoc]
  rw [c₁, ← assoc (W.hom (i₀ + 1 + 1) (i₀ + 1 + 1 + 1)), eW₁, eH,
    ← assoc ((Compression.dualComplex J N Z).d (i₀ + 1) i₀), eD, reassoc_of% c₂,
    ← assoc ((Compression.dualComplex J N B).d (i₀ + 1) i₀), eW₀]
  simp only [sub_f_apply, sub_comp, comp_sub, add_comp, comp_add, assoc]
  abel

end SecondOrder

section TopDiff

variable {Z : ChainComplex V ℤ}

private def homotopyOfTopDiff (M₁ M₂ : Compression.dualComplex J (N + 1) Z ⟶ Z)
    (h₁ h₂ L : ∀ i k, (Compression.dualComplex J N Z).X i ⟶ Z.X k)
    (hM₁ : ∀ r, M₁.f r = (Z.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫ h₁ (r - 1) r)
    (hM₂ : ∀ r, M₂.f r = (Z.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫ h₂ (r - 1) r)
    (hL : ∀ i i₀ i₁ i₂, i₀ + 1 = i → i + 1 = i₁ → i₁ + 1 = i₂ →
      h₁ i i₁ - h₂ i i₁ = L i i₂ ≫ Z.d i₂ i₁ - (Compression.dualComplex J N Z).d i i₀ ≫ L i₀ i₁) :
    Homotopy M₁ M₂ :=
  Homotopy.equivSubZero.symm <| LTheory.homotopyCongr (Homotopy.nullHomotopy' fun r r' _ ↦
    (Z.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫ L (r - 1) r') (by
      ext r
      rw [Homotopy.nullHomotopicMap'_f (down_rel_succ r) (down_rel_pred r)]
      have h := hL (r - 1) (r - 1 - 1) r (r + 1) (by omega) (by omega) (by omega)
      have e := XIsoOfEq_star_d (J := J) Z (by omega : N + 1 - (r - 1) = N - (r - 1 - 1))
        (by omega : N + 1 - r = N - (r - 1))
      rw [sub_f_apply, hM₁, hM₂, ← comp_sub, h]
      simp only [comp_sub, dualComplex_d, Linear.units_smul_comp, Linear.comp_units_smul,
        reassoc_of% e]
      rw [show (r - 1).negOnePow = -r.negOnePow by rw [Int.negOnePow_sub, Int.negOnePow_one]; simp]
      simp only [Units.neg_smul, sub_neg_eq_add, assoc]
      abel) rfl

end TopDiff

section Push

variable [HasBinaryBiproducts V] [HasFiniteBiproducts V] [Linear ℚ V]

variable {B : LTheory.SymPoincare J N} (X : LTheory.PairOn B) (Y : LTheory.PairOn B.neg)

protected abbrev σU (B : LTheory.SymPoincare J N) : LTheory.BdSplit B LTheory.zeroP B := LTheory.BdSplit.ofRight B LTheory.zeroP rfl

lemma union_φ_f (r : ℤ) : (X.union Y).φ.f r = LTheory.relTop (Glue.δφZ (LTheory.σU B) X Y) r := rfl

lemma union_p : (X.union Y).p = Glue.pU (LTheory.σU B) X Y := rfl

protected abbrev unionφ : Compression.dualComplex J (N + 1) (Glue.U (LTheory.σU B) X Y) ⟶ Glue.U (LTheory.σU B) X Y := (X.union Y).φ

private def unionHns : Compression.dualComplex J (N + 1) (Glue.U (LTheory.σU B) X Y) ⟶ Glue.U (LTheory.σU B) X Y :=
  LTheory.unionφ X Y - LTheory.relTopDiff (Glue.δφZ (LTheory.σU B) X Y) (Glue.Hns (LTheory.σU B) X Y)

lemma unionHns_f (r : ℤ) : (unionHns X Y).f r = LTheory.relTop (Glue.Hns (LTheory.σU B) X Y) r := by
  rw [unionHns, sub_f_apply, relTopDiff_f, LTheory.unionφ, union_φ_f]
  abel

private def unionφHomotopy : Homotopy (LTheory.unionφ X Y) (unionHns X Y) :=
  Homotopy.equivSubZero.symm <| LTheory.homotopyCongr (LTheory.relTopDiffHomotopy (Glue.δφZ (LTheory.σU B) X Y)
    (Glue.Hns (LTheory.σU B) X Y) (fun i k ↦ (-(1 / 2 : ℚ)) • LTheory.conjL (-B.φ) (Glue.K' (LTheory.σU B) X Y) i k) (by
      intro i i₀ i₁ i₂ h₀ h₁ h₂
      have h := conjHomotopy_sub_transpose (-B.φ) (Glue.K' (LTheory.σU B) X Y) B.symm.neg i i₀ i₁ i₂ h₀ h₁
        h₂
      rw [Glue.δφZ, symmHomotopy_hom, ← transposeHomotopy_hom]
      simp only [Pi.smul_apply, Pi.add_apply, Glue.transposeHomotopy_Hns_hom, Glue.Hns_hom]
      change (Glue.G (LTheory.σU B) X Y).hom i i₁ - (LTheory.transposeHomotopy J N (Glue.G (LTheory.σU B) X Y)).hom i i₁ =
        _ at h
      rw [Linear.smul_comp, Linear.comp_smul, ← smul_sub, ← h]
      module)) (by simp [unionHns]) rfl

section RawFam

variable {Z Bc D₁ D₂ : ChainComplex V ℤ} (φc : Compression.dualComplex J N Bc ⟶ Bc)
  (j₁ : Bc ⟶ D₁) (j₂ : Bc ⟶ D₂) (a₁ : D₁ ⟶ Z) (a₂ : D₂ ⟶ Z)
  (δ₁ : ∀ i k, (Compression.dualComplex J N D₁).X i ⟶ D₁.X k) (δ₂ : ∀ i k, (Compression.dualComplex J N D₂).X i ⟶ D₂.X k)
  (Hd : Homotopy (j₁ ≫ a₁ + j₂ ≫ a₂) 0)

protected def rawFam (i k : ℤ) : (Compression.dualComplex J N Z).X i ⟶ Z.X k :=
  -((Compression.dualHomotopy J N Hd).hom i k ≫ φc.f k ≫ (j₁ ≫ a₁).f k) +
    (Compression.dualHom J N (j₂ ≫ a₂)).f i ≫ φc.f i ≫ Hd.hom i k +
    (Compression.dualHom J N a₁).f i ≫ δ₁ i k ≫ a₁.f k + (Compression.dualHom J N a₂).f i ≫ δ₂ i k ≫ a₂.f k

end RawFam

variable {X Y} {Z Bc : ChainComplex V ℤ} (F : Glue.U (LTheory.σU B) X Y ⟶ Z)
  {φc : Compression.dualComplex J N Bc ⟶ Bc} (g : B.C ⟶ Bc) (W : Homotopy (Compression.dualHom J N g ≫ B.φ ≫ g) φc)
  (j₁ : Bc ⟶ X.D) (j₂ : Bc ⟶ Y.D) (a₁ : X.D ⟶ Z) (a₂ : Y.D ⟶ Z)
  (δ₁ : ∀ i k, (Compression.dualComplex J N X.D).X i ⟶ X.D.X k)
  (δ₂ : ∀ i k, (Compression.dualComplex J N Y.D).X i ⟶ Y.D.X k)
  (Hd : Homotopy (j₁ ≫ a₁ + j₂ ≫ a₂) 0)

omit [Linear ℚ V] in
lemma push_Hns_hom (hg : B.p ≫ g = g) (hj₁ : X.j = g ≫ j₁) (hj₂ : Y.j = g ≫ j₂)
    (hδ₁ : ∀ i k, X.δφ.hom i k = (Compression.dualHom J N j₁).f i ≫ W.hom i k ≫ j₁.f k + δ₁ i k)
    (hδ₂ : ∀ i k, Y.δφ.hom i k = -((Compression.dualHom J N j₂).f i ≫ W.hom i k ≫ j₂.f k) + δ₂ i k)
    (ha₁ : Glue.ιW (LTheory.σU B) X Y ≫ F = a₁) (ha₂ : Glue.ιY (LTheory.σU B) X Y ≫ F = a₂)
    (hK : ∀ i k, (Glue.K' (LTheory.σU B) X Y).hom i k ≫ F.f k = g.f i ≫ Hd.hom i k) (i k : ℤ) :
    (Compression.dualHom J N F).f i ≫ (Glue.Hns (LTheory.σU B) X Y).hom i k ≫ F.f k =
      (Compression.dualHom J N (j₁ ≫ a₁)).f i ≫ W.hom i k ≫ (j₁ ≫ a₁).f k -
        (Compression.dualHom J N (j₂ ≫ a₂)).f i ≫ W.hom i k ≫ (j₂ ≫ a₂).f k -
        (Compression.dualHomotopy J N Hd).hom i k ≫ (Compression.dualHom J N g ≫ B.φ ≫ g).f k ≫ (j₁ ≫ a₁).f k +
        (Compression.dualHom J N (j₂ ≫ a₂)).f i ≫ (Compression.dualHom J N g ≫ B.φ ≫ g).f i ≫ Hd.hom i k +
        (Compression.dualHom J N a₁).f i ≫ δ₁ i k ≫ a₁.f k + (Compression.dualHom J N a₂).f i ≫ δ₂ i k ≫ a₂.f k := by
  have eW (r : ℤ) : (Compression.dualHom J N F).f r ≫ (Compression.dualHom J N (Glue.ιW (LTheory.σU B) X Y)).f r =
      (Compression.dualHom J N a₁).f r := by rw [← comp_f, ← dualHom_comp, ha₁]
  have eY (r : ℤ) : (Compression.dualHom J N F).f r ≫ (Compression.dualHom J N (Glue.ιY (LTheory.σU B) X Y)).f r =
      (Compression.dualHom J N a₂).f r := by rw [← comp_f, ← dualHom_comp, ha₂]
  have eW' (r : ℤ) : (Glue.ιW (LTheory.σU B) X Y).f r ≫ F.f r = a₁.f r := by rw [← comp_f, ha₁]
  have eY' (r : ℤ) : (Glue.ιY (LTheory.σU B) X Y).f r ≫ F.f r = a₂.f r := by rw [← comp_f, ha₂]
  have eβ : Glue.β' (LTheory.σU B) X Y ≫ F = g ≫ j₁ ≫ a₁ := by
    change ((B.p ≫ X.j) ≫ Glue.ιW (LTheory.σU B) X Y) ≫ F = _
    rw [assoc, assoc, ha₁, hj₁, assoc, reassoc_of% hg]
  have ec : Glue.c' (LTheory.σU B) X Y ≫ F = g ≫ j₂ ≫ a₂ := by
    simp only [Glue.c', Glue.jY, assoc, ha₂, hj₂]
  have eβ' (r : ℤ) : (Glue.β' (LTheory.σU B) X Y).f r ≫ F.f r = g.f r ≫ j₁.f r ≫ a₁.f r := by
    rw [← comp_f, eβ]; simp
  have ec' (r : ℤ) : (Compression.dualHom J N F).f r ≫ (Compression.dualHom J N (Glue.c' (LTheory.σU B) X Y)).f r =
      (Compression.dualHom J N (g ≫ j₂ ≫ a₂)).f r := by rw [← comp_f, ← dualHom_comp, ec]
  have eK : (Compression.dualHom J N F).f i ≫ (Compression.dualHomotopy J N (Glue.K' (LTheory.σU B) X Y)).hom i k =
      (Compression.dualHomotopy J N Hd).hom i k ≫ (Compression.dualHom J N g).f k := by
    simp only [dualHomotopy_hom, dualHom_f, Linear.comp_units_smul, Linear.units_smul_comp,
      ← J.star_comp, hK]
  rw [Glue.Hns_hom]
  simp only [Glue.HW, Glue.HY, Glue.G, conjHomotopy_refl_hom, Homotopy.compLeft_hom,
    Homotopy.compRight_hom, comp_add, add_comp, assoc, hδ₁, hδ₂, reassoc_of% eW, reassoc_of% eY,
    eW', eY', reassoc_of% eK, eβ', dualHom_neg, neg_f_apply, Preadditive.neg_comp,
    Preadditive.comp_neg, reassoc_of% ec', hK]
  simp only [comp_f, dualHom_comp, dualHom_f, assoc]
  abel

protected def pushHomotopy (hg : B.p ≫ g = g) (hj₁ : X.j = g ≫ j₁) (hj₂ : Y.j = g ≫ j₂)
    (hδ₁ : ∀ i k, X.δφ.hom i k = (Compression.dualHom J N j₁).f i ≫ W.hom i k ≫ j₁.f k + δ₁ i k)
    (hδ₂ : ∀ i k, Y.δφ.hom i k = -((Compression.dualHom J N j₂).f i ≫ W.hom i k ≫ j₂.f k) + δ₂ i k)
    (ha₁ : Glue.ιW (LTheory.σU B) X Y ≫ F = a₁) (ha₂ : Glue.ιY (LTheory.σU B) X Y ≫ F = a₂)
    (hK : ∀ i k, (Glue.K' (LTheory.σU B) X Y).hom i k ≫ F.f k = g.f i ≫ Hd.hom i k)
    (R : Compression.dualComplex J (N + 1) Z ⟶ Z)
    (hR : ∀ r, R.f r = (Z.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫
      LTheory.rawFam φc j₁ j₂ a₁ a₂ δ₁ δ₂ Hd (r - 1) r) :
    Homotopy (Compression.dualHom J (N + 1) F ≫ LTheory.unionφ X Y ≫ F) R :=
  (((unionφHomotopy X Y).compRight F).compLeft (Compression.dualHom J (N + 1) F)).trans <|
    homotopyOfTopDiff _ R (fun i k ↦ (Compression.dualHom J N F).f i ≫ (Glue.Hns (LTheory.σU B) X Y).hom i k ≫ F.f k)
      _ (soL Hd W) (fun r ↦ by
        simp only [comp_f, dualHom_f, unionHns_f, LTheory.relTop, assoc, ← star_f_XIsoOfEq_assoc]) hR
      (fun i i₀ i₁ i₂ h₀ h₁ h₂ ↦ by
        rw [← soL_spec Hd W i i₀ i₁ i₂ h₀ h₁ h₂]
        dsimp only
        rw [push_Hns_hom F g W j₁ j₂ a₁ a₂ δ₁ δ₂ Hd hg hj₁ hj₂ hδ₁ hδ₂ ha₁ ha₂ hK, LTheory.rawFam]
        simp only [sub_f_apply, sub_comp, comp_sub]
        abel)

end Push

section Retarget

variable [HasBinaryBiproducts V] [HasFiniteBiproducts V] [Linear ℚ V]
  {B B' : LTheory.SymPoincare J N} (X : LTheory.PairOn B) (g : B'.C ⟶ B.C) (W : Homotopy (Compression.dualHom J N g ≫ B'.φ ≫ g) B.φ)

namespace PairOn

private def retargetδφ₀ : Homotopy (Compression.dualHom J N X.j ≫ (Compression.dualHom J N g ≫ B'.φ ≫ g) ≫ X.j) 0 :=
  ((W.compRight X.j).compLeft (Compression.dualHom J N X.j)).trans X.δφ

private def retargetδφ : Homotopy (Compression.dualHom J N (g ≫ X.j) ≫ B'.φ ≫ g ≫ X.j) 0 :=
  LTheory.homotopyCongr (X.retargetδφ₀ g W) (by simp) rfl

lemma retargetδφ_hom : (X.retargetδφ g W).hom =
    (fun r r' ↦ (Compression.dualHom J N X.j).f r ≫ W.hom r r' ≫ X.j.f r') + X.δφ.hom := rfl

lemma retargetδφ_kar (r r' : ℤ) : (Compression.dualHom J N X.pD).f r ≫ (X.retargetδφ g W).hom r r' ≫
    X.pD.f r' = (X.retargetδφ g W).hom r r' := by
  have hjp : X.j ≫ X.pD = X.j := X.toPair.j_comp_pD
  have h₁ : (Compression.dualHom J N X.pD).f r ≫ (Compression.dualHom J N X.j).f r = (Compression.dualHom J N X.j).f r := by
    rw [← comp_f, ← dualHom_comp, hjp]
  have h₂ : X.j.f r' ≫ X.pD.f r' = X.j.f r' := by rw [← comp_f, hjp]
  simp only [retargetδφ_hom, Pi.add_apply, comp_add, add_comp, assoc, h₂, reassoc_of% h₁,
    X.δφ_kar]

variable {X g W}

lemma isSymmHomotopy_retargetδφ (hW : LTheory.IsSymmHomotopy J N W) :
    LTheory.IsSymmHomotopy J N (X.retargetδφ g W) := by
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom, retargetδφ_hom, transposeHomFamily_add,
    transposeHomFamily_conj', transposeHomFamily_eq hW, transposeHomFamily_eq X.symm]

lemma isKarEquiv_retarget (hgk : B'.p ≫ g ≫ B.p = g) (hg : LTheory.IsKarEquiv B'.p B.p g)
    (hj : B'.p ≫ (g ≫ X.j) ≫ X.pD = g ≫ X.j) :
    LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (LTheory.coneMap B'.p X.pD (comm_of_kar B'.p_idem X.pD_idem hj))) X.pD
      (LTheory.relDuality (X.retargetδφ g W)) := by
  have hc : g ≫ X.j = (g ≫ X.j) ≫ X.pD := by simp
  have hC := isKarEquiv_coneMap B'.p_idem X.pD_idem B.p_idem X.pD_idem hj X.j_kar hgk
    (by simp) hc hg (LTheory.KarHtpyEquiv.refl X.pD_idem).isKarEquiv
  have hl (r r' : ℤ) : (Compression.dualHom J N X.pD).f r ≫ (X.retargetδφ g W).hom r r' =
      (X.retargetδφ g W).hom r r' := by
    conv_lhs => rw [← X.retargetδφ_kar g W]
    rw [← assoc, ← comp_f, ← dualHom_comp, X.pD_idem, X.retargetδφ_kar]
  have hr (r r' : ℤ) : (X.retargetδφ g W).hom r r' ≫ X.pD.f r' = (X.retargetδφ g W).hom r r' := by
    conv_lhs => rw [← X.retargetδφ_kar g W]
    rw [assoc, assoc, ← comp_f, X.pD_idem, X.retargetδφ_kar]
  have hid : Compression.dualHom J (N + 1) (LTheory.coneMap _ _ hc) ≫ LTheory.relDuality (X.retargetδφ g W) =
      LTheory.relDuality (X.retargetδφ₀ g W) := by
    ext r
    simp [star_coneMap_f hc _ _ (down_rel_sub N r), star_comp_relTop _ hl]
    rfl
  have hΨ := X.poincare.of_homotopy (LTheory.homotopyCongr (LTheory.transportRelDualityHomotopy W
    (X.retargetδφ₀ g W) X.δφ fun _ _ ↦ rfl).symm rfl hid.symm)
  refine LTheory.IsKarEquiv.of_comp_left hC.dualHom (dualHom_kar ?_) hΨ ?_
    (dualHom_idem (Glue.coneIdem_idem X)) (dualHom_idem (coneMap_idem _ B'.p_idem X.pD_idem))
    X.pD_idem
  · rw [coneMap_comp, coneMap_comp]; congr 1; simp
  · rw [← assoc, dualHom_coneMap_comp_relDuality _ _ B'.dualHom_p_comp_φ hl,
      relDuality_comp_pD (by simp) _ hr]

variable (X g W)

lemma retarget_j_kar (hgk : B'.p ≫ g ≫ B.p = g) : B'.p ≫ (g ≫ X.j) ≫ X.pD = g ≫ X.j := by
  have hjp : X.j ≫ X.pD = X.j := X.toPair.j_comp_pD
  rw [assoc, hjp, ← assoc, kar_left B'.p_idem hgk]

private abbrev retarget (hgk : B'.p ≫ g ≫ B.p = g) (hg : LTheory.IsKarEquiv B'.p B.p g)
    (hW : LTheory.IsSymmHomotopy J N W) : LTheory.PairOn B' where
  D := X.D
  pD := X.pD
  pD_idem := X.pD_idem
  support := X.support
  j := g ≫ X.j
  j_kar := X.retarget_j_kar g hgk
  δφ := X.retargetδφ g W
  δφ_kar := X.retargetδφ_kar g W
  symm := isSymmHomotopy_retargetδφ hW
  poincare := isKarEquiv_retarget hgk hg (X.retarget_j_kar g hgk)

end PairOn

section RetargetUnion

variable {X} {Y : LTheory.PairOn B.neg} {g W} (W' : Homotopy (Compression.dualHom J N g ≫ B'.neg.φ ≫ g) B.neg.φ)
  (hgk : B'.p ≫ g ≫ B.p = g) (hg : LTheory.IsKarEquiv B'.p B.p g) (hW : LTheory.IsSymmHomotopy J N W)
  (hW' : LTheory.IsSymmHomotopy J N W') (hWW : ∀ i k, W'.hom i k = -W.hom i k)

private abbrev rX : LTheory.PairOn B' := X.retarget g W hgk hg hW

private abbrev rY : LTheory.PairOn B'.neg := Y.retarget g W' hgk hg hW'

lemma retarget_u : g ≫ Glue.u (LTheory.σU B) X Y =
    Glue.u (LTheory.σU B') (rX (X := X) (W := W) hgk hg hW) (rY (Y := Y) W' hgk hg hW') ≫ 𝟙 _ := by
  rw [comp_id]
  have h₁ : g ≫ B.p = g := kar_right B.p_idem hgk
  have h₂ : B'.p ≫ g = g := kar_left B'.p_idem hgk
  have h₃ : B.p ≫ X.j = X.j := X.toPair.p_comp_j
  simp only [Glue.u, Glue.β, Glue.jY, comp_add]
  change g ≫ (B.p ≫ X.j) ≫ _ + _ = (B'.p ≫ g ≫ X.j) ≫ _ + (g ≫ Y.j) ≫ _
  rw [reassoc_of% h₂, h₃]
  simp only [assoc]

private abbrev retargetCmp₀ : Glue.U (LTheory.σU B') (rX (X := X) (W := W) hgk hg hW) (rY (Y := Y) W' hgk hg hW') ⟶
    Glue.U (LTheory.σU B) X Y :=
  LTheory.coneMap g (𝟙 _) (retarget_u W' hgk hg hW hW')

private def unionK : Homotopy (X.j ≫ Glue.ιW (LTheory.σU B) X Y + Glue.jY Y ≫ Glue.ιY (LTheory.σU B) X Y) 0 :=
  LTheory.homotopyCongr (Homotopy.equivSubZero (Glue.K' (LTheory.σU B) X Y))
    (by
      have h₃ : B.p ≫ X.j = X.j := X.toPair.p_comp_j
      simp only [Glue.β', Glue.β, Glue.c', Glue.jY, sub_neg_eq_add]
      change (B.p ≫ X.j) ≫ _ + _ = _
      rw [h₃]) rfl

lemma unionK_hom (i k : ℤ) : (unionK (X := X) (Y := Y)).hom i k = (Glue.K' (LTheory.σU B) X Y).hom i k :=
  rfl

private def retargetConj : Homotopy (Compression.dualHom J (N + 1) (retargetCmp₀ W' hgk hg hW hW') ≫
    LTheory.unionφ (rX (X := X) (W := W) hgk hg hW) (rY (Y := Y) W' hgk hg hW') ≫
      retargetCmp₀ W' hgk hg hW hW') (LTheory.unionφ X Y) :=
  (LTheory.pushHomotopy (retargetCmp₀ W' hgk hg hW hW') g W X.j (Glue.jY Y) (Glue.ιW (LTheory.σU B) X Y)
    (Glue.ιY (LTheory.σU B) X Y) X.δφ.hom Y.δφ.hom (unionK (X := X) (Y := Y)) (kar_left B'.p_idem hgk)
    rfl rfl
    (fun _ _ ↦ rfl)
    (fun i k ↦ by
      change (Compression.dualHom J N Y.j).f i ≫ W'.hom i k ≫ Y.j.f k + Y.δφ.hom i k = _
      rw [hWW]
      simp
      rfl)
    (by simp only [Glue.ιW, assoc, Glue.inr_coneMap, id_comp])
    (by simp only [Glue.ιY, assoc, Glue.inr_coneMap, id_comp])
    (fun i k ↦ by
      by_cases h : (ComplexShape.down ℤ).Rel k i
      · rw [Glue.K'_hom, inrCompHomotopy_hom _ _ _ _ h, unionK_hom, Glue.K'_hom,
          inrCompHomotopy_hom _ _ _ _ h, inlX_coneMap_f]
      · rw [Homotopy.zero _ _ _ h, Homotopy.zero _ _ _ h, zero_comp, comp_zero])
    (unionHns X Y) (fun r ↦ by
      rw [unionHns_f, LTheory.relTop, LTheory.rawFam, Glue.Hns_hom]
      simp only [Glue.HW, Glue.HY, Glue.G, conjHomotopy_refl_hom, Homotopy.compLeft_hom,
        Homotopy.compRight_hom, dualHomotopy_hom, unionK_hom]
      have h₃ : B.p ≫ X.j = X.j := X.toPair.p_comp_j
      have hβ : Glue.β' (LTheory.σU B) X Y = X.j ≫ Glue.ιW (LTheory.σU B) X Y := by
        change (B.p ≫ X.j) ≫ _ = _; rw [h₃]
      have hβf : (Glue.β' (LTheory.σU B) X Y).f r = (X.j ≫ Glue.ιW (LTheory.σU B) X Y).f r := by rw [hβ]
      have hcf : (Compression.dualHom J N (-Glue.c' (LTheory.σU B) X Y)).f (r - 1) =
          -(Compression.dualHom J N (Glue.jY Y ≫ Glue.ιY (LTheory.σU B) X Y)).f (r - 1) := by
        rw [dualHom_neg]; rfl
      simp only [hβf, hcf]
      simp only [dualHom_neg, neg_f_apply, LTheory.SymPoincare.neg, comp_add, add_comp, comp_neg,
        neg_comp, Preadditive.neg_comp_neg, Preadditive.comp_neg, Preadditive.neg_comp]
      abel)).trans (unionφHomotopy X Y).symm

lemma glue_u_kar {C : LTheory.SymPoincare J N} (X₀ : LTheory.PairOn C) (Y₀ : LTheory.PairOn C.neg) :
    Glue.u (LTheory.σU C) X₀ Y₀ ≫ Glue.pS X₀ Y₀ = Glue.u (LTheory.σU C) X₀ Y₀ := by
  have h₁ := Glue.β_pD (LTheory.σU C) X₀
  have h₂ := Glue.Y_j_comp_pD Y₀
  simp only [Glue.u, Glue.pS, add_comp, comp_add, assoc, sumInl_sumFst_assoc,
    sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero,
    zero_add, reassoc_of% h₁, reassoc_of% h₂]

lemma glue_p_u {C : LTheory.SymPoincare J N} (X₀ : LTheory.PairOn C) (Y₀ : LTheory.PairOn C.neg) :
    C.p ≫ Glue.u (LTheory.σU C) X₀ Y₀ = Glue.u (LTheory.σU C) X₀ Y₀ := by
  rw [Glue.u_pS (LTheory.σU C) X₀ Y₀, glue_u_kar]

lemma retarget_u_pS : g ≫ Glue.u (LTheory.σU B) X Y =
    Glue.u (LTheory.σU B') (rX (X := X) (W := W) hgk hg hW) (rY (Y := Y) W' hgk hg hW') ≫ Glue.pS X Y :=
  (retarget_u W' hgk hg hW hW').trans ((comp_id _).trans
    (glue_u_kar (rX (X := X) (W := W) hgk hg hW) (rY (Y := Y) W' hgk hg hW')).symm)

lemma retargetCmp₀_pU : retargetCmp₀ W' hgk hg hW hW' ≫ (X.union Y).p =
    LTheory.coneMap g (Glue.pS X Y) (retarget_u_pS W' hgk hg hW hW') := by
  have h₁ (n : ℤ) : g.f n ≫ B.p.f n = g.f n := by rw [← comp_f, kar_right B.p_idem hgk]
  rw [union_p]
  ext n : 1
  apply ext_from_X (Glue.u (LTheory.σU B') (rX (X := X) (W := W) hgk hg hW) (rY (Y := Y) W' hgk hg hW'))
    (n - 1) n (by simp)
  · erw [comp_f, inlX_coneMap_f_assoc, inlX_coneMap_f, inlX_coneMap_f, reassoc_of% h₁]; rfl
  · erw [comp_f, inrX_coneMap_f_assoc, inrX_coneMap_f, inrX_coneMap_f, id_f, id_comp]

lemma retarget_f_kar :
    ((rX (X := X) (W := W) hgk hg hW).union (rY (Y := Y) W' hgk hg hW')).p ≫
      (retargetCmp₀ W' hgk hg hW hW' ≫ (X.union Y).p) ≫ (X.union Y).p =
      retargetCmp₀ W' hgk hg hW hW' ≫ (X.union Y).p := by
  have h₁ (n : ℤ) : g.f n ≫ B.p.f n = g.f n := by rw [← comp_f, kar_right B.p_idem hgk]
  have h₂ (n : ℤ) : B'.p.f n ≫ g.f n = g.f n := by rw [← comp_f, kar_left B'.p_idem hgk]
  have h₃ (n : ℤ) : (Glue.pS X Y).f n ≫ (Glue.pS X Y).f n = (Glue.pS X Y).f n := by
    rw [← comp_f, Glue.pS_idem]
  erw [retargetCmp₀_pU]; rw [union_p, union_p]
  ext n : 1
  apply ext_from_X (Glue.u (LTheory.σU B') (rX (X := X) (W := W) hgk hg hW) (rY (Y := Y) W' hgk hg hW'))
    (n - 1) n (by simp)
  · erw [comp_f, comp_f, inlX_coneMap_f_assoc, inlX_coneMap_f_assoc, inlX_coneMap_f, inlX_coneMap_f, reassoc_of% h₁, reassoc_of% h₂]; try rfl
  · erw [comp_f, comp_f, inrX_coneMap_f_assoc, inrX_coneMap_f_assoc, inrX_coneMap_f, inrX_coneMap_f]
    erw [reassoc_of% h₃]
    erw [reassoc_of% (h₃ n)]; try rfl

lemma isKarEquiv_retargetCmp :
    LTheory.IsKarEquiv ((rX (X := X) (W := W) hgk hg hW).union (rY (Y := Y) W' hgk hg hW')).p
      (X.union Y).p (retargetCmp₀ W' hgk hg hW hW' ≫ (X.union Y).p) := by
  have hpS := Glue.pS_idem X Y
  have hj' : B'.p ≫ Glue.u (LTheory.σU B') (rX (X := X) (W := W) hgk hg hW) (rY (Y := Y) W' hgk hg hW') ≫
      Glue.pS X Y = Glue.u (LTheory.σU B') (rX (X := X) (W := W) hgk hg hW) (rY (Y := Y) W' hgk hg hW') :=
    (congrArg (B'.p ≫ ·) (glue_u_kar (rX (X := X) (W := W) hgk hg hW)
      (rY (Y := Y) W' hgk hg hW'))).trans (glue_p_u _ _)
  have hj : B.p ≫ Glue.u (LTheory.σU B) X Y ≫ Glue.pS X Y = Glue.u (LTheory.σU B) X Y := by
    rw [glue_u_kar, glue_p_u]
  erw [retargetCmp₀_pU]
  exact isKarEquiv_coneMap B'.p_idem hpS B.p_idem hpS hj' hj hgk (by simp [hpS])
    (retarget_u_pS W' hgk hg hW hW') hg (LTheory.KarHtpyEquiv.refl hpS).isKarEquiv

include hWW in

theorem nonempty_retarget_union_isometry :
    Nonempty (((rX (X := X) (W := W) hgk hg hW).union (rY (Y := Y) W' hgk hg hW')).HomotopyIsometry
      (X.union Y)) := by
  obtain ⟨g', hg', ⟨H₁⟩, ⟨H₂⟩⟩ := isKarEquiv_retargetCmp W' hgk hg hW hW'
  exact ⟨⟨_, g', retarget_f_kar W' hgk hg hW hW', hg', H₂, H₁,
    LTheory.homotopyCongr (((retargetConj W' hgk hg hW hW' hWW).compRight
      (X.union Y).p).compLeft (Compression.dualHom J (N + 1) (X.union Y).p)) (by erw [dualHom_comp, assoc, assoc, assoc]; rfl) (X.union Y).φ_kar⟩⟩

end RetargetUnion

section IsoRetarget

variable {B B' : LTheory.SymPoincare J N} (e : B.HomotopyIsometry B')

private def isoW : Homotopy (Compression.dualHom J N e.g ≫ B'.φ ≫ e.g) B.φ :=
  LTheory.symmHomotopy (B'.symm.conj e.g) B.symm e.symm.conj

lemma isoW_symm : LTheory.IsSymmHomotopy J N (isoW e) := isSymmHomotopy_symmHomotopy _ _ _

private def isoWneg : Homotopy (Compression.dualHom J N e.g ≫ B'.neg.φ ≫ e.g) B.neg.φ :=
  LTheory.homotopyCongr ((isoW e).smul (-1 : ℤ)) (by simp [LTheory.SymPoincare.neg]) (by simp [LTheory.SymPoincare.neg])

lemma isoWneg_hom (i k : ℤ) : (isoWneg e).hom i k = -(isoW e).hom i k := by
  simp [isoWneg]

lemma isoWneg_symm : LTheory.IsSymmHomotopy J N (isoWneg e) := by
  have h := isoW_symm e
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at h ⊢
  funext r r'
  have h' := congrFun (congrFun h r) r'
  simp only [LTheory.transposeHomFamily] at h' ⊢
  rw [isoWneg_hom, isoWneg_hom, ← h']
  simp [Compression.StrictInvolution.star_neg]

lemma iso_g_isKarEquiv : LTheory.IsKarEquiv B'.p B.p e.g := e.symm.toKarHtpyEquiv.isKarEquiv

protected abbrev PairOn.retargetIso (X : LTheory.PairOn B) : LTheory.PairOn B' :=
  X.retarget e.g (isoW e) e.g_kar (iso_g_isKarEquiv e) (isoW_symm e)

private abbrev PairOn.retargetIsoNeg (Y : LTheory.PairOn B.neg) : LTheory.PairOn B'.neg :=
  Y.retarget e.g (isoWneg e) e.g_kar (iso_g_isKarEquiv e) (isoWneg_symm e)

theorem nonempty_union_retargetIso (X : LTheory.PairOn B) (Y : LTheory.PairOn B.neg) :
    Nonempty (((X.retargetIso e).union (Y.retargetIsoNeg e)).HomotopyIsometry (X.union Y)) :=
  nonempty_retarget_union_isometry (X := X) (Y := Y) (isoWneg e) e.g_kar (iso_g_isKarEquiv e)
    (isoW_symm e) (isoWneg_symm e) (isoWneg_hom e)

end IsoRetarget

end Retarget

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CutComplement
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

namespace CZ

namespace CutData

variable {A : LTheory.InvCat} {N : ℤ} {P : LTheory.SymPoincare A.cz.inv (N + 1)} (D : CutData P)

private abbrev subC : ChainComplex A.cz ℤ := SplitCx.sub D.isSubU

private abbrev inclS : D.subC ⟶ P.C := SplitCx.fromSub D.isSubU

private abbrev cross (r r' : ℤ) : D.thomC.X r ⟶ D.subC.X r' := SplitCx.cross (C := P.C) (σ := D.σ) r r'

lemma subC_posHalf (r : ℤ) : CZ.posHalf A (D.subC.X r) :=
  ⟨D.t r, fun _ hv ↦ isZero_cut_U (P.C.X r) (fun x ↦ x < D.t r) hv⟩

private def compA (r : ℤ) : (Compression.dualComplex A.cz.inv (N + 1) D.thomC).X r ⟶ D.subC.X r :=
  (D.σ (N + 1 - r)).ιE ≫ P.φ.f r ≫ (D.σ r).πU

lemma πU_ιU (r : ℤ) : (D.σ r).πU ≫ (D.σ r).ιU = 𝟙 _ - (D.σ r).πE ≫ (D.σ r).ιE := by
  rw [← (D.σ r).total]; abel

lemma cross_d (r r' r'' : ℤ) :
    D.cross r r' ≫ D.subC.d r' r'' = -(D.thomC.d r r' ≫ D.cross r' r'') := by
  simp only [cross, SplitCx.cross, SplitCx.sub_d, SplitCx.quot_d, assoc]
  rw [← assoc (D.σ r').πU, πU_ιU, sub_comp, id_comp, comp_sub, comp_sub, P.C.d_comp_d_assoc,
    zero_comp, comp_zero, zero_sub]
  simp only [assoc]

lemma compA_d (r : ℤ) :
    D.compA (r + 1) ≫ D.subC.d (r + 1) r =
      (Compression.dualComplex A.cz.inv (N + 1) D.thomC).d (r + 1) r ≫ D.compA r -
        D.θ.f (r + 1) ≫ D.cross (r + 1) r := by
  have hq : (Compression.dualComplex A.cz.inv (N + 1) D.thomC).d (r + 1) r ≫ (D.σ (N + 1 - r)).ιE =
      (D.σ (N + 1 - (r + 1))).ιE ≫ (Compression.dualComplex A.cz.inv (N + 1) P.C).d (r + 1) r := by
    have := (Compression.dualHom A.cz.inv (N + 1) D.q).comm (r + 1) r
    simp only [dualHom_f, SplitCx.toQuot_f] at this
    erw [star_cut_πE, star_cut_πE] at this
    exact this.symm
  have hφ := P.φ.comm (r + 1) r
  simp only [compA, cross, SplitCx.cross, SplitCx.sub_d, CutData.θ, comp_f, dualHom_f,
    SplitCx.toQuot_f, assoc]
  erw [star_cut_πE]
  rw [← assoc (D.σ (r + 1)).πU, πU_ιU, sub_comp, id_comp, comp_sub, comp_sub,
    reassoc_of% hq, ← reassoc_of% hφ]
  simp only [assoc]

private def jPlusF (r : ℤ) : D.thom.bdC.X r ⟶ D.subC.X r :=
  fstX D.thom.φ (r + 1) r (by simp) ≫ D.compA r + sndX D.thom.φ (r + 1) ≫ D.cross (r + 1) r

private def jPlus : D.thom.bdC ⟶ D.subC where
  f := D.jPlusF
  comm' r r' h := by
    obtain rfl : r = r' + 1 := by simp only [ComplexShape.down_Rel] at h; omega
    apply ext_from_X D.thom.φ (r' + 1) (r' + 1 + 1) (by simp)
    · change inlX D.thom.φ (r' + 1) (r' + 1 + 1) _ ≫ D.jPlusF (r' + 1) ≫ D.subC.d (r' + 1) r' =
        inlX D.thom.φ (r' + 1) (r' + 1 + 1) _ ≫ (-(LTheory.cone D.thom.φ).d (r' + 1 + 1) (r' + 1)) ≫
          D.jPlusF r'
      rw [Preadditive.neg_comp, Preadditive.comp_neg, homotopyCofiber_d,
        inlX_d_assoc D.thom.φ (r' + 1 + 1) (r' + 1) r' (by simp) (by simp)]
      simp only [jPlusF, comp_add, add_comp, assoc, inlX_fstX_assoc, inlX_sndX_assoc,
        inrX_fstX_assoc, inrX_sndX_assoc, zero_comp, add_zero, comp_zero,
        Preadditive.neg_comp, neg_add_rev, neg_neg]
      rw [D.compA_d]
      change _ = -(D.θ.f (r' + 1) ≫ D.cross (r' + 1) r') +
        (Compression.dualComplex A.cz.inv (N + 1) D.thomC).d (r' + 1) r' ≫ D.compA r'
      abel
    · change inrX D.thom.φ (r' + 1 + 1) ≫ D.jPlusF (r' + 1) ≫ D.subC.d (r' + 1) r' =
        inrX D.thom.φ (r' + 1 + 1) ≫ (-(LTheory.cone D.thom.φ).d (r' + 1 + 1) (r' + 1)) ≫ D.jPlusF r'
      rw [Preadditive.neg_comp, Preadditive.comp_neg, homotopyCofiber_d, inrX_d_assoc]
      simp only [jPlusF, comp_add, add_comp, assoc, inrX_fstX_assoc, inrX_sndX_assoc,
        zero_comp, zero_add]
      rw [D.cross_d]; simp only [SplitCx.quot_d, assoc]

@[simp] lemma jPlus_f (r : ℤ) : D.jPlus.f r = D.jPlusF r := rfl

private def glueHom (a b : ℤ) (hab : (ComplexShape.down ℤ).Rel b a) : D.thom.bdC.X a ⟶ P.C.X b :=
  sndX D.thom.φ (a + 1) ≫ (D.σ (a + 1)).ιE ≫
    (P.C.XIsoOfEq (by simp only [ComplexShape.down_Rel] at hab; omega : a + 1 = b)).hom

lemma glueHom_succ (a : ℤ) (h : (ComplexShape.down ℤ).Rel (a + 1) a) :
    D.glueHom a (a + 1) h = sndX D.thom.φ (a + 1) ≫ (D.σ (a + 1)).ιE := by
  simp [glueHom]

lemma d_glueHom_aux (i m : ℤ) (hm : m = i) :
    homotopyCofiber.d D.thom.φ (i + 1) m ≫ sndX D.thom.φ m ≫ (D.σ m).ιE ≫
      (P.C.XIsoOfEq hm).hom =
    homotopyCofiber.d D.thom.φ (i + 1) i ≫ sndX D.thom.φ i ≫ (D.σ i).ιE := by
  subst hm; simp

private def glueHomotopy :
    Homotopy (D.jPlus ≫ D.inclS) (LTheory.coneFst D.thom.φ ≫ Compression.dualHom A.cz.inv (N + 1) D.q ≫ P.φ) :=
  LTheory.homotopyCongr ((Homotopy.nullHomotopy' D.glueHom).add
    (Homotopy.refl (LTheory.coneFst D.thom.φ ≫ Compression.dualHom A.cz.inv (N + 1) D.q ≫ P.φ))) (by
      ext i : 1
      rw [add_f_apply, Homotopy.nullHomotopicMap'_f (k₂ := i + 1) (k₁ := i) (k₀ := i - 1)
        (by simp) (by simp), glueHom_succ]
      have e₁ : D.thom.bdC.d i (i - 1) ≫ D.glueHom (i - 1) i (by simp) =
          -(homotopyCofiber.d D.thom.φ (i + 1) i ≫ sndX D.thom.φ i ≫ (D.σ i).ιE) := by
        rw [← D.d_glueHom_aux i (i - 1 + 1) (by omega)]
        simp [glueHom]
      rw [e₁]
      apply ext_from_X D.thom.φ i (i + 1) (by simp)
      · simp only [comp_f, jPlus_f, jPlusF, SplitCx.fromSub_f, comp_add, add_comp, assoc,
          inlX_fstX_assoc, inlX_sndX_assoc, zero_comp, add_zero, Preadditive.comp_neg]
        rw [inlX_d_assoc D.thom.φ (i + 1) i (i - 1) (by simp) (by simp)]
        simp only [Preadditive.neg_comp, add_comp, assoc, inlX_sndX_assoc, inrX_sndX_assoc,
          zero_comp, comp_zero, neg_zero, zero_add, coneFst_f, dualHom_f, SplitCx.toQuot_f,
          inlX_fstX_assoc]
        change -(D.θ.f i ≫ (D.σ i).ιE) + _ = _
        simp only [compA, CutData.θ, comp_f, dualHom_f, SplitCx.toQuot_f, assoc]
        erw [star_cut_πE]
        rw [D.πU_ιU, comp_sub, comp_sub, comp_id, neg_add_eq_sub]
      · simp only [comp_f, jPlus_f, jPlusF, SplitCx.fromSub_f, coneFst_f, comp_add, add_comp,
          assoc, Preadditive.comp_neg, inrX_fstX_assoc, inrX_sndX_assoc, zero_comp, add_zero,
          zero_add]
        rw [inrX_d_assoc]
        simp only [inrX_sndX_assoc, cross, SplitCx.cross, assoc]
        rw [D.πU_ιU, comp_sub, comp_sub, comp_id, neg_add_eq_sub]) (zero_add _)

end CutData

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CutUpper
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

namespace CZ

lemma star_cut_πU {B : LTheory.InvCat} (X : B.cz) (p : ℤ → Prop) [DecidablePred p] :
    B.cz.inv.star (CZ.cut X p).πU = (CZ.cut X p).ιU := by
  rw [← star_cut_ιU, B.cz.inv.star_star]

variable {A : LTheory.InvCat} {N : ℤ}

private abbrev φN (P : LTheory.SymPoincare A.cz.inv (N + 1)) : Compression.dualComplex A.cz.inv N P.C ⟶ LTheory.desusp P.C :=
  (LTheory.dualDesuspIso A.cz.inv N P.C).hom ≫ LTheory.desuspMap P.φ

lemma φN_f (P : LTheory.SymPoincare A.cz.inv (N + 1)) (i : ℤ) : (φN P).f i =
    (P.C.XIsoOfEq (by omega : N - i = N + 1 - (i + 1))).hom ≫ P.φ.f (i + 1) := rfl

lemma star_φ_cast (P : LTheory.SymPoincare A.cz.inv (N + 1)) (a s : ℤ) (h : N + 1 - a = s) :
    A.cz.inv.star (P.φ.f a) ≫ (P.C.XIsoOfEq h).hom = (s * (N + 1 - s)).negOnePow •
      ((P.C.XIsoOfEq (by omega : a = N + 1 - s)).hom ≫ P.φ.f s) :=
  P.toSymComplex.star_φ_f_XIsoOfEq a s h

lemma star_φ_cast_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} (P : HSFormal.LTheory.SymPoincare A.cz.inv (N + 1)) (a s : ℤ) (h : N + 1 - a = s) {Z : HSFormal.LTheory.CZ.Obj A} (h_1 : P.C.X s ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.involution.star (P.φ.f a)) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq P.C h).hom h_1) = CategoryTheory.CategoryStruct.comp ((s * (N + 1 - s)).negOnePow • CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq P.C (Decidable.byContradiction fun (a_1 : ¬a = N + 1 - s) => HSFormal.LTheory.CZ.star_φ_cast._proof_1 a s h a_1)).hom (P.φ.f s)) h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.star_φ_cast _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma φ_d_comm (P : LTheory.SymPoincare A.cz.inv (N + 1)) (i : ℤ) :
    (P.C.XIsoOfEq (by omega : N - i = N + 1 - (i + 1))).hom ≫ P.φ.f (i + 1) ≫ P.C.d (i + 1) i =
      -(i.negOnePow • A.cz.inv.star (P.C.d (N - (i - 1)) (N - i)) ≫
        (P.C.XIsoOfEq (by omega : N - (i - 1) = N + 1 - (i - 1 + 1))).hom ≫
          P.φ.f (i - 1 + 1) ≫ (P.C.XIsoOfEq (by omega : i - 1 + 1 = i)).hom) := by
  have h := (φN P).comm i (i - 1)
  simp only [comp_f, dualDesuspIso_hom_f, desuspMap_f, desusp_d, dualComplex_d,
    Preadditive.comp_neg, Linear.units_smul_comp, assoc] at h
  have h' := congrArg (· ≫ (P.C.XIsoOfEq (by omega : i - 1 + 1 = i)).hom) h
  simp only [Preadditive.neg_comp, assoc, d_comp_XIsoOfEq_hom, Linear.units_smul_comp] at h'
  rw [← h', neg_neg]

lemma φ_d_comm_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} (P : HSFormal.LTheory.SymPoincare A.cz.inv (N + 1)) (i : ℤ) {Z : HSFormal.LTheory.CZ.Obj A} (h : P.C.X i ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq P.C (by omega : N - i = N + 1 - (i + 1))).hom (CategoryTheory.CategoryStruct.comp (P.φ.f (i + 1)) (CategoryTheory.CategoryStruct.comp (P.C.d (i + 1) i) h)) = CategoryTheory.CategoryStruct.comp (-(i.negOnePow • CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.involution.star (P.C.d (N - (i - 1)) (N - i))) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq P.C (by omega : N - (i - 1) = N + 1 - (i - 1 + 1))).hom (CategoryTheory.CategoryStruct.comp (P.φ.f (i - 1 + 1)) (HomologicalComplex.XIsoOfEq P.C (by omega : i - 1 + 1 = i)).hom)))) h := by
  intro _p0 _p1 _p2 _p3 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.φ_d_comm _p0 _p1 _p2 _p3) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
namespace CutData

variable {P : LTheory.SymPoincare A.cz.inv (N + 1)} (D : CutData P)

@[simp] lemma star_σ_πU (r : ℤ) : (CZ.involution (A := A)).star (D.σ r).πU = (D.σ r).ιU :=
  star_cut_πU _ _

@[simp] lemma star_σ_ιU (r : ℤ) : (CZ.involution (A := A)).star (D.σ r).ιU = (D.σ r).πU :=
  star_cut_ιU _ _

@[simp] lemma star_σ_πE (r : ℤ) : (CZ.involution (A := A)).star (D.σ r).πE = (D.σ r).ιE :=
  star_cut_πE _ _

@[simp] lemma star_σ_ιE (r : ℤ) : (CZ.involution (A := A)).star (D.σ r).ιE = (D.σ r).πE :=
  star_cut_ιE _ _

lemma πU_ιU' (r : ℤ) {Z : A.cz} (Y : P.C.X r ⟶ Z) :
    (D.σ r).πU ≫ (D.σ r).ιU ≫ Y = Y - (D.σ r).πE ≫ (D.σ r).ιE ≫ Y := by
  rw [← assoc, D.πU_ιU, sub_comp, id_comp, assoc]

lemma πU_ιU'_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.cz.inv (N + 1)} (D : HSFormal.LTheory.CZ.CutData P) (r : ℤ) {Z : A.cz.carrier} (Y : P.C.X r ⟶ Z) {Z_1 : HSFormal.LTheory.CZ.Obj A} (h : Z ⟶ Z_1), CategoryTheory.CategoryStruct.comp (D.σ r).πU (CategoryTheory.CategoryStruct.comp (D.σ r).ιU (CategoryTheory.CategoryStruct.comp Y h)) = CategoryTheory.CategoryStruct.comp (Y - CategoryTheory.CategoryStruct.comp (D.σ r).πE (CategoryTheory.CategoryStruct.comp (D.σ r).ιE Y)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.CutData.πU_ιU' _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma πE_thomIso_ιE {a b : ℤ} (h : a = b) {Z : A.cz} (Y : P.C.X b ⟶ Z) :
    (D.σ a).πE ≫ (D.thom.C.XIsoOfEq h).hom ≫ (D.σ b).ιE ≫ Y =
      (D.σ a).πE ≫ (D.σ a).ιE ≫ (P.C.XIsoOfEq h).hom ≫ Y := by
  subst h; simp

lemma πE_thomIso_ιE' {a b : ℤ} (h : a = b) {Z : A.cz} (Y : P.C.X b ⟶ Z) :
    (D.σ a).πE ≫ (D.thom.C.XIsoOfEq h).hom ≫ (D.σ b).ιE ≫ Y =
      (P.C.XIsoOfEq h).hom ≫ (D.σ b).πE ≫ (D.σ b).ιE ≫ Y := by
  subst h; simp

lemma star_d_E_cast {i a a' m : ℤ} (b : ℤ) (h : a' = a) (hm : m = i) (h₁ : a' = N + 1 - m)
    (h₂ : m = i) (h₃ : a = N + 1 - i) {Z : A.cz} (Y : P.C.X i ⟶ Z) :
    A.cz.inv.star (P.C.d a' b) ≫ (D.σ a').πE ≫ (D.σ a').ιE ≫ (P.C.XIsoOfEq h₁).hom ≫
      P.φ.f m ≫ (P.C.XIsoOfEq h₂).hom ≫ Y =
    A.cz.inv.star (P.C.d a b) ≫ (D.σ a).πE ≫ (D.σ a).ιE ≫ (P.C.XIsoOfEq h₃).hom ≫
      P.φ.f i ≫ Y := by
  subst h hm; simp

private def topPlus (ε : ℤˣ) (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
    (Compression.dualComplex A.cz.inv N D.subC).X i ⟶ D.subC.X j :=
  ε • ((D.σ (N - i)).ιU ≫ (φN P).f i ≫
    (P.C.XIsoOfEq (by simp only [ComplexShape.down_Rel] at hij; omega : i + 1 = j)).hom ≫
      (D.σ j).πU)

lemma topPlus_succ (ε : ℤˣ) (i : ℤ) (h : (ComplexShape.down ℤ).Rel (i + 1) i) :
    D.topPlus ε i (i + 1) h = ε • ((D.σ (N - i)).ιU ≫ (φN P).f i ≫ (D.σ (i + 1)).πU) := by
  simp [topPlus]

lemma deltaPlus_eq (hp : P.p = 𝟙 _) :
    Compression.dualHom A.cz.inv N D.jPlus ≫ (-D.thom.bdφ) ≫ D.jPlus =
      Homotopy.nullHomotopicMap' (D.topPlus N.negOnePow) := by
  ext i : 1
  rw [Homotopy.nullHomotopicMap'_f (k₂ := i + 1) (k₁ := i) (k₀ := i - 1) (by simp) (by simp),
    topPlus_succ]
  simp only [LTheory.SymComplex.bdφ, D.bdP_eq_id hp, comp_id, Preadditive.neg_comp, Preadditive.comp_neg,
    neg_f_apply, comp_f, dualHom_f, jPlus_f, jPlusF, LTheory.SymComplex.bdSwap_f,
    Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_comp, add_comp, comp_add, assoc,
    D.thom.star_fstX_swapF_assoc, D.thom.star_sndX_swapF_assoc, Linear.units_smul_comp,
    Linear.comp_units_smul, inrX_fstX_assoc, inrX_sndX_assoc, inlX_fstX_assoc, inlX_sndX_assoc,
    zero_comp, comp_zero, add_zero, zero_add, smul_zero, compA, cross, SplitCx.cross,
    SplitCx.sub_d, dualComplex_d, topPlus, star_σ_πU, star_σ_ιU, star_σ_πE, star_σ_ιE,
    D.πU_ιU', πU_ιU'_assoc, dualDesuspIso_hom_f, desuspMap_f, comp_sub, smul_sub, sub_comp]
  rw [D.πE_thomIso_ιE, D.πE_thomIso_ιE', star_φ_cast_assoc,
    D.star_d_E_cast (N - i) (show N - (i - 1) = N - i + 1 by omega) (show i - 1 + 1 = i by omega)
      (h₃ := by omega),
    φ_d_comm_assoc]
  have e₂ : (i * N).negOnePow * ((i + 1) * (N + 1 - (i + 1))).negOnePow = N.negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff,
      show i * N + (i + 1) * (N + 1 - (i + 1)) - N = 2 * (i * N) - i * (i + 1) by ring]
    exact (even_two_mul _).sub (Int.even_mul_succ_self i)
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Linear.comp_units_smul,
    Linear.units_smul_comp, assoc, smul_smul, smul_neg, e₂, Int.negOnePow_add]
  abel

private def deltaPlus (hp : P.p = 𝟙 _) :
    Homotopy (Compression.dualHom A.cz.inv N D.jPlus ≫ (-D.thom.bdφ) ≫ D.jPlus) 0 :=
  LTheory.homotopyCongr (Homotopy.nullHomotopy' (D.topPlus N.negOnePow)) (D.deltaPlus_eq hp).symm rfl

lemma deltaPlus_hom_of_rel (hp : P.p = 𝟙 _) {i j : ℤ} (h : (ComplexShape.down ℤ).Rel j i) :
    (D.deltaPlus hp).hom i j = D.topPlus N.negOnePow i j h := dif_pos h

lemma deltaPlus_hom_of_not_rel (hp : P.p = 𝟙 _) {i j : ℤ} (h : ¬ (ComplexShape.down ℤ).Rel j i) :
    (D.deltaPlus hp).hom i j = 0 := dif_neg h

lemma πU_eqToHom {a b : ℤ} (h : a = b) :
    (D.σ a).πU ≫ eqToHom (congrArg D.subC.X h) = (P.C.XIsoOfEq h).hom ≫ (D.σ b).πU := by
  subst h; simp

lemma deltaPlus_symm (hp : P.p = 𝟙 _) : LTheory.IsSymmHomotopy A.cz.inv N (D.deltaPlus hp) := by
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
  funext r r'
  simp only [LTheory.transposeHomFamily]
  by_cases h : (ComplexShape.down ℤ).Rel r' r
  · have h' : (ComplexShape.down ℤ).Rel (N - r) (N - r') := by
      simp only [ComplexShape.down_Rel] at h ⊢; omega
    rw [D.deltaPlus_hom_of_rel hp h', D.deltaPlus_hom_of_rel hp h]
    obtain rfl : r' = r + 1 := by simp only [ComplexShape.down_Rel] at h; omega
    simp only [topPlus, bidual_hom_f, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_comp,
      star_σ_πU, star_σ_ιU, φN_f, BoundaryConstruction.star_XIsoOfEq_hom, Linear.units_smul_comp,
      Linear.comp_units_smul, assoc, smul_smul]
    erw [D.πU_eqToHom (sub_sub_cancel N (r + 1))]
    rw [XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, star_φ_cast_assoc P (N - (r + 1) + 1) (r + 1)]
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
      XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_rfl, Iso.refl_hom, id_comp]
    simp only [assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc]
    congr 1
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨(r + 1) * (N - r), by ring⟩
  · have h' : ¬ (ComplexShape.down ℤ).Rel (N - r) (N - r') := by
      simp only [ComplexShape.down_Rel] at h ⊢; omega
    rw [D.deltaPlus_hom_of_not_rel hp h', D.deltaPlus_hom_of_not_rel hp h]
    simp

private def split₀ : LTheory.DegreewiseSplit D.inclS D.q where
  t r := (D.σ r).πU
  s r := (D.σ r).ιE
  it r := (D.σ r).ιU_πU
  sq r := (D.σ r).ιE_πE
  total r := (add_comm _ _).trans (D.σ r).total

@[simp] lemma split₀_s : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.cz.inv (N + 1)} (D : HSFormal.LTheory.CZ.CutData P) (r : ℤ), D.split₀.s r = (D.σ r).ιE := by intros; rfl
@[simp] lemma split₀_t : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.cz.inv (N + 1)} (D : HSFormal.LTheory.CZ.CutData P) (r : ℤ), D.split₀.t r = (D.σ r).πU := by intros; rfl
lemma glueHomotopy_hom {i j : ℤ} (h : (ComplexShape.down ℤ).Rel j i) :
    D.glueHomotopy.hom i j = D.glueHom i j h := by
  change (Homotopy.nullHomotopy' D.glueHom).hom i j + 0 = _
  rw [add_zero]
  exact dif_pos h

private abbrev φq : Compression.dualComplex A.cz.inv (N + 1) D.thomC ⟶ P.C := Compression.dualHom A.cz.inv (N + 1) D.q ≫ P.φ

private def coneH : Homotopy (D.jPlus ≫ D.inclS ≫ inr D.φq) 0 :=
  (LTheory.homotopyCongr (f' := D.jPlus ≫ D.inclS ≫ inr D.φq)
      (g' := LTheory.coneFst D.thom.φ ≫ D.φq ≫ inr D.φq) (D.glueHomotopy.compRight (inr D.φq))
      (by simp only [assoc]) (by simp only [assoc])).trans
    (LTheory.homotopyCongr (g' := 0) ((inrCompHomotopy D.φq down_exists_rel).compLeft (LTheory.coneFst D.thom.φ))
      rfl (by simp))

private def coneComp : LTheory.cone D.jPlus ⟶ LTheory.cone D.φq := desc D.jPlus (D.inclS ≫ inr D.φq) D.coneH

lemma inrX_coneComp (r : ℤ) :
    inrX D.jPlus r ≫ D.coneComp.f r = (D.σ r).ιU ≫ inrX D.φq r := by
  have := congrArg (fun f ↦ f.f r) (inr_desc D.jPlus (D.inclS ≫ inr D.φq) D.coneH)
  simpa [coneComp] using this

lemma inlX_coneComp (r : ℤ) :
    inlX D.jPlus (r - 1) r (by simp) ≫ D.coneComp.f r =
      fstX D.thom.φ (r - 1 + 1) (r - 1) (by simp) ≫ inlX D.φq (r - 1) r (by simp) +
        sndX D.thom.φ (r - 1 + 1) ≫ (D.σ (r - 1 + 1)).ιE ≫
          (P.C.XIsoOfEq (by omega : r - 1 + 1 = r)).hom ≫ inrX D.φq r := by
  rw [coneComp, inlX_desc_f]
  simp only [coneH, Homotopy.trans_hom, LTheory.homotopyCongr, Homotopy.compRight_hom,
    Homotopy.compLeft_hom, Pi.add_apply]
  rw [D.glueHomotopy_hom (by simp), inrCompHomotopy_hom _ _ _ _ (by simp),
    add_comm (D.glueHom (r - 1) r _ ≫ _)]
  simp [glueHom]

private def coneCompInvF (r : ℤ) : (LTheory.cone D.φq).X r ⟶ (LTheory.cone D.jPlus).X r :=
  fstX D.φq r (r - 1) (by simp) ≫ inlX D.thom.φ (r - 1) (r - 1 + 1) (by simp) ≫
      inlX D.jPlus (r - 1) r (by simp) +
    sndX D.φq r ≫ ((D.σ r).πE ≫ (D.thomC.XIsoOfEq (by omega : r = r - 1 + 1)).hom ≫
      inrX D.thom.φ (r - 1 + 1) ≫ inlX D.jPlus (r - 1) r (by simp) + (D.σ r).πU ≫ inrX D.jPlus r)

@[simp] lemma σ_ιU_πE (r : ℤ) : (D.σ r).ιU ≫ (D.σ r).πE = 0 := (D.σ r).ιU_πE
@[simp] lemma σ_ιU_πE_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.cz.inv (N + 1)} (D : HSFormal.LTheory.CZ.CutData P) (r : ℤ) {Z : HSFormal.LTheory.CZ.Obj A} (h : (D.σ r).E ⟶ Z), CategoryTheory.CategoryStruct.comp (D.σ r).ιU (CategoryTheory.CategoryStruct.comp (D.σ r).πE h) = CategoryTheory.CategoryStruct.comp 0 h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.CutData.σ_ιU_πE _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma σ_ιU_πU (r : ℤ) : (D.σ r).ιU ≫ (D.σ r).πU = 𝟙 _ := (D.σ r).ιU_πU
@[simp] lemma σ_ιU_πU_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.cz.inv (N + 1)} (D : HSFormal.LTheory.CZ.CutData P) (r : ℤ) {Z : HSFormal.LTheory.CZ.Obj A} (h : (D.σ r).U ⟶ Z), CategoryTheory.CategoryStruct.comp (D.σ r).ιU (CategoryTheory.CategoryStruct.comp (D.σ r).πU h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.CutData.σ_ιU_πU _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma σ_ιE_πE (r : ℤ) : (D.σ r).ιE ≫ (D.σ r).πE = 𝟙 _ := (D.σ r).ιE_πE
@[simp] lemma σ_ιE_πU (r : ℤ) : (D.σ r).ιE ≫ (D.σ r).πU = 0 := (D.σ r).ιE_πU

lemma ιE_cast_πE {a b : ℤ} (h : a = b) :
    (D.σ a).ιE ≫ (P.C.XIsoOfEq h).hom ≫ (D.σ b).πE ≫ (D.thomC.XIsoOfEq h.symm).hom = 𝟙 _ := by
  subst h; simp [HSFormal.Splitting.ιE_πE]

lemma ιE_cast_πE_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.cz.inv (N + 1)} (D : HSFormal.LTheory.CZ.CutData P) {a b : ℤ} (h : a = b) {Z : HSFormal.LTheory.CZ.Obj A} (h_1 : D.thomC.X a ⟶ Z), CategoryTheory.CategoryStruct.comp (D.σ a).ιE (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq P.C h).hom (CategoryTheory.CategoryStruct.comp (D.σ b).πE (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq D.thomC (Eq.symm h)).hom h_1))) = h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.CutData.ιE_cast_πE _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ιE_cast_πU {a b : ℤ} (h : a = b) :
    (D.σ a).ιE ≫ (P.C.XIsoOfEq h).hom ≫ (D.σ b).πU = 0 := by
  subst h; simp [HSFormal.Splitting.ιE_πU]

lemma ιE_cast_πU_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.cz.inv (N + 1)} (D : HSFormal.LTheory.CZ.CutData P) {a b : ℤ} (h : a = b) {Z : HSFormal.LTheory.CZ.Obj A} (h_1 : (D.σ b).U ⟶ Z), CategoryTheory.CategoryStruct.comp (D.σ a).ιE (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq P.C h).hom (CategoryTheory.CategoryStruct.comp (D.σ b).πU h_1)) = CategoryTheory.CategoryStruct.comp 0 h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.CutData.ιE_cast_πU _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma πE_cast_ιE {a b : ℤ} (h : a = b) :
    (D.σ a).πE ≫ (D.thomC.XIsoOfEq h).hom ≫ (D.σ b).ιE ≫ (P.C.XIsoOfEq h.symm).hom =
      (D.σ a).πE ≫ (D.σ a).ιE := by
  subst h; simp

lemma πE_cast_ιE_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.cz.inv (N + 1)} (D : HSFormal.LTheory.CZ.CutData P) {a b : ℤ} (h : a = b) {Z : HSFormal.LTheory.CZ.Obj A} (h_1 : P.C.X a ⟶ Z), CategoryTheory.CategoryStruct.comp (D.σ a).πE (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq D.thomC h).hom (CategoryTheory.CategoryStruct.comp (D.σ b).ιE (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq P.C (Eq.symm h)).hom h_1))) = CategoryTheory.CategoryStruct.comp (D.σ a).πE (CategoryTheory.CategoryStruct.comp (D.σ a).ιE h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.CutData.πE_cast_ιE _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma coneComp_inv (r : ℤ) : D.coneComp.f r ≫ D.coneCompInvF r = 𝟙 _ := by
  apply ext_from_X D.jPlus (r - 1) r (by simp)
  · rw [reassoc_of% D.inlX_coneComp]
    erw [comp_id]
    apply ext_from_X D.thom.φ (r - 1) (r - 1 + 1) (by simp)
    · simp [coneCompInvF]
    · simp [coneCompInvF, D.ιE_cast_πU_assoc, D.ιE_cast_πE_assoc]
  · rw [reassoc_of% D.inrX_coneComp]
    erw [comp_id]
    simp [coneCompInvF]; erw [reassoc_of% (D.σ r).ιU_πE, reassoc_of% (D.σ r).ιU_πU]; simp

lemma inv_coneComp (r : ℤ) : D.coneCompInvF r ≫ D.coneComp.f r = 𝟙 _ := by
  apply ext_from_X D.φq (r - 1) r (by simp)
  · simp [coneCompInvF, D.inlX_coneComp]
  · simp [coneCompInvF, D.inlX_coneComp, D.inrX_coneComp, D.πE_cast_ιE_assoc]
    simp only [← assoc, ← add_comp, HSFormal.Splitting.total, id_comp]

lemma coneComp_fstX (r : ℤ) :
    D.coneComp.f r ≫ fstX D.φq r (r - 1) (by simp) =
      fstX D.jPlus r (r - 1) (by simp) ≫ fstX D.thom.φ (r - 1 + 1) (r - 1) (by simp) := by
  apply ext_from_X D.jPlus (r - 1) r (by simp)
  · simp [reassoc_of% D.inlX_coneComp]
  · simp [reassoc_of% D.inrX_coneComp]

lemma coneComp_sndX (r : ℤ) :
    D.coneComp.f r ≫ sndX D.φq r =
      fstX D.jPlus r (r - 1) (by simp) ≫ sndX D.thom.φ (r - 1 + 1) ≫ (D.σ (r - 1 + 1)).ιE ≫
        (P.C.XIsoOfEq (by omega : r - 1 + 1 = r)).hom + sndX D.jPlus r ≫ (D.σ r).ιU := by
  apply ext_from_X D.jPlus (r - 1) r (by simp)
  · simp [reassoc_of% D.inlX_coneComp]
  · simp [reassoc_of% D.inrX_coneComp]

section Casts

variable {K L : ChainComplex A.cz ℤ} (f : K ⟶ L)

lemma cone_inrX_eqToHom {i i' : ℤ} (h : i = i') :
    inrX f i ≫ eqToHom (congrArg (homotopyCofiber f).X h) = (L.XIsoOfEq h).hom ≫ inrX f i' := by
  subst h; simp

lemma cone_inrX_eqToHom_assoc : ∀ {A : HSFormal.LTheory.InvCat} {K L : ChainComplex A.cz.carrier ℤ} (f : K ⟶ L) {i i' : ℤ} (h : i = i') {Z : HSFormal.LTheory.CZ.Obj A} (h_1 : (HomologicalComplex.homotopyCofiber f).X i' ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inrX f i) (CategoryTheory.CategoryStruct.comp (CategoryTheory.eqToHom (congrArg (HomologicalComplex.homotopyCofiber f).X h)) h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq L h).hom (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inrX f i') h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.CutData.cone_inrX_eqToHom _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma cone_inlX_eqToHom {k i i' : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) (h : i = i') :
    inlX f k i hk ≫ eqToHom (congrArg (homotopyCofiber f).X h) =
      (K.XIsoOfEq (show k = i' - 1 by simp only [ComplexShape.down_Rel] at hk; omega)).hom ≫
        inlX f (i' - 1) i' (by simp) := by
  subst h
  obtain rfl : k = i - 1 := by simp only [ComplexShape.down_Rel] at hk; omega
  simp

lemma cone_inlX_eqToHom_assoc : ∀ {A : HSFormal.LTheory.InvCat} {K L : ChainComplex A.cz.carrier ℤ} (f : K ⟶ L) {k i i' : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) (h : i = i') {Z : HSFormal.LTheory.CZ.Obj A} (h_1 : (HomologicalComplex.homotopyCofiber f).X i' ⟶ Z),
  CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inlX f k i hk) (CategoryTheory.CategoryStruct.comp (CategoryTheory.eqToHom (congrArg (HomologicalComplex.homotopyCofiber f).X h)) h_1) =
    CategoryTheory.CategoryStruct.comp
      (HomologicalComplex.XIsoOfEq K
          (have this := Decidable.byContradiction fun (a : ¬k = i' - 1) => HSFormal.LTheory.CZ.CutData.cone_inlX_eqToHom._proof_1 h (Eq.mp (ComplexShape.down_Rel ℤ i k) hk) a;
          this)).hom
      (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inlX f (i' - 1) i' (of_eq_true (Eq.trans (ComplexShape.down_Rel ℤ i' (i' - 1)) (Eq.trans (congrFun' (congrArg Eq (sub_add_cancel i' 1)) i') (eq_self i'))))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.CutData.cone_inlX_eqToHom _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma transposeHom_relDuality_f {B : ChainComplex A.cz ℤ} {j : B ⟶ L}
    {φ : Compression.dualComplex A.cz.inv N B ⟶ B} (H : Homotopy (Compression.dualHom A.cz.inv N j ≫ φ ≫ j) 0) (r : ℤ) :
    (LTheory.transposeHom A.cz.inv (N + 1) (LTheory.relDuality H)).f r = (r * (N + 1 - r)).negOnePow •
      (A.cz.inv.star (LTheory.relTop H (N + 1 - r)) ≫
          (L.XIsoOfEq (by omega : N + 1 - (N + 1 - r) = r)).hom ≫ inrX j r +
        (N + 1 - r + 1).negOnePow • A.cz.inv.star (j.f (N + 1 - r)) ≫
          A.cz.inv.star (φ.f (N + 1 - r)) ≫
            (B.XIsoOfEq (by omega : N - (N + 1 - r) = r - 1)).hom ≫
              inlX j (r - 1) r (by simp)) := by
  rw [transposeHom_f, relDuality_f]
  simp only [Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_comp,
    Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, add_comp, assoc,
    Linear.units_smul_comp]
  rw [cone_inrX_eqToHom (h := by omega), cone_inlX_eqToHom (h := by omega)]

end Casts

lemma bdC_cast_fstX {a b : ℤ} (h : a = b) :
    (D.thom.bdC.XIsoOfEq h).hom ≫ fstX D.thom.φ (b + 1) b (by simp) =
      fstX D.thom.φ (a + 1) a (by simp) ≫
        ((Compression.dualComplex A.cz.inv (N + 1) D.thomC).XIsoOfEq h).hom := by
  subst h; simp

lemma bdC_cast_sndX {a b : ℤ} (h : a = b) :
    (D.thom.bdC.XIsoOfEq h).hom ≫ sndX D.thom.φ (b + 1) =
      sndX D.thom.φ (a + 1) ≫ (D.thomC.XIsoOfEq (by omega : a + 1 = b + 1)).hom := by
  subst h; simp

lemma bdC_cast_sndX_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.cz.inv (N + 1)} (D : HSFormal.LTheory.CZ.CutData P) {a b : ℤ} (h : a = b) {Z : HSFormal.LTheory.CZ.Obj A} (h_1 : D.thom.C.X (b + 1) ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq D.thom.bdC h).hom (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.sndX D.thom.φ (b + 1)) h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.sndX D.thom.φ (a + 1)) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq D.thomC (Decidable.byContradiction fun (a_1 : ¬a + 1 = b + 1) => HSFormal.LTheory.CZ.CutData.bdC_cast_sndX._proof_1 h a_1)).hom h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.CutData.bdC_cast_sndX _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_d_πE_cast {a m : ℤ} (h : a = m) (b : ℤ) :
    A.cz.inv.star (P.C.d a b) ≫ (D.σ a).πE ≫ (D.thomC.XIsoOfEq h).hom =
      A.cz.inv.star (P.C.d m b) ≫ (D.σ m).πE := by
  subst h; simp

lemma star_d_πE_cast₂ {a m c : ℤ} (h : a = c) (h' : c = m) (b : ℤ) :
    A.cz.inv.star (P.C.d a b) ≫ (D.σ a).πE ≫ (D.thom.C.XIsoOfEq h).hom ≫
        (D.thomC.XIsoOfEq h').hom = A.cz.inv.star (P.C.d m b) ≫ (D.σ m).πE := by
  subst h h'; simp

lemma πE_cast_ιE_cast {a b c : ℤ} (h : a = b) (h' : b = c) :
    (D.σ a).πE ≫ (D.thomC.XIsoOfEq h).hom ≫ (D.σ b).ιE ≫ (P.C.XIsoOfEq h').hom =
      (P.C.XIsoOfEq (h.trans h')).hom ≫ (D.σ c).πE ≫ (D.σ c).ιE := by
  subst h h'; simp

lemma πU_cast {a b : ℤ} (h : a = b) :
    (D.σ a).πU ≫ (D.subC.XIsoOfEq h).hom = (P.C.XIsoOfEq h).hom ≫ (D.σ b).πU := by
  subst h; simp

lemma πU_cast_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.cz.inv (N + 1)} (D : HSFormal.LTheory.CZ.CutData P) {a b : ℤ} (h : a = b) {Z : HSFormal.LTheory.CZ.Obj A} (h_1 : D.subC.X b ⟶ Z), CategoryTheory.CategoryStruct.comp (D.σ a).πU (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq D.subC h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq P.C h).hom (CategoryTheory.CategoryStruct.comp (D.σ b).πU h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.CutData.πU_cast _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma relTop_deltaPlus_aux {k m a : ℤ} (hm : m = k) (ha : a = N + 1 - k) (h₀ : N + 1 - k = a)
    (h₁ : a = N + 1 - m) (h₂ : m = k) :
    (D.subC.XIsoOfEq h₀).hom ≫ (D.σ a).ιU ≫ (P.C.XIsoOfEq h₁).hom ≫ P.φ.f m ≫
      (P.C.XIsoOfEq h₂).hom ≫ (D.σ k).πU = (D.σ (N + 1 - k)).ιU ≫ P.φ.f k ≫ (D.σ k).πU := by
  subst hm ha; simp

lemma relTop_deltaPlus (hp : P.p = 𝟙 _) (k : ℤ) :
    LTheory.relTop (D.deltaPlus hp) k = N.negOnePow • ((D.σ (N + 1 - k)).ιU ≫ P.φ.f k ≫ (D.σ k).πU) := by
  rw [LTheory.relTop, D.deltaPlus_hom_of_rel hp (by simp), topPlus, Linear.comp_units_smul, φN_f]
  simp only [assoc]
  rw [D.relTop_deltaPlus_aux (by omega) (by omega)]

lemma πE_cast₂_ιE_cast {a b b' c : ℤ} (h : a = b) (h₀ : b = b') (h' : b' = c) :
    (D.σ a).πE ≫ (D.thom.C.XIsoOfEq h).hom ≫ (D.thomC.XIsoOfEq h₀).hom ≫ (D.σ b').ιE ≫
      (P.C.XIsoOfEq h').hom = (P.C.XIsoOfEq (h.trans (h₀.trans h'))).hom ≫ (D.σ c).πE ≫
        (D.σ c).ιE := by
  subst h h₀ h'; simp

private abbrev split₁ := D.split₀.dual A.cz.inv (N + 1)

private abbrev coneφ : LTheory.cone (Compression.dualHom A.cz.inv (N + 1) D.q) ⟶ LTheory.cone D.φq :=
  LTheory.coneMap (j := Compression.dualHom A.cz.inv (N + 1) D.q) (j' := D.φq) (𝟙 _) P.φ (by simp [φq])

lemma TΨ_comp_coneComp (hp : P.p = 𝟙 _) :
    LTheory.transposeHom A.cz.inv (N + 1) (LTheory.relDuality (D.deltaPlus hp)) ≫ D.coneComp =
      N.negOnePow • (LTheory.cokerToCone D.split₁ ≫ D.coneφ) := by
  ext r : 1
  apply ext_to_X D.φq r (r - 1) (by simp)
  · rw [comp_f, assoc, D.coneComp_fstX, transposeHom_relDuality_f]
    simp only [comp_f, assoc, D.coneComp_fstX, transposeHom_relDuality_f,
      Linear.units_smul_comp, Linear.comp_units_smul, Compression.StrictInvolution.star_add,
      Compression.StrictInvolution.star_comp, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star,
      add_comp, comp_add, HomologicalComplex.units_smul_f_apply, cokerToCone_f, coneMap_f_fstX,
      sub_comp, cone_inrX_eqToHom_assoc, cone_inlX_eqToHom_assoc, inrX_fstX_assoc,
      inlX_fstX_assoc, zero_comp, comp_zero, smul_zero, zero_add, add_zero,
      neg_f_apply, LTheory.SymComplex.bdφ, comp_f, D.bdP_eq_id hp, id_f, comp_id, Compression.StrictInvolution.star_neg,
      Preadditive.neg_comp, Preadditive.comp_neg, LTheory.SymComplex.bdSwap_f, LTheory.SymComplex.star_swapF,
      jPlus_f, jPlusF, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_sndX_inrX_assoc,
      LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_sndX_inlX_assoc]
    rw [D.bdC_cast_fstX]
    simp only [inlX_fstX_assoc, inrX_fstX_assoc, inlX_fstX, inrX_fstX, zero_comp, comp_zero,
      smul_zero, add_zero, comp_id, zero_sub, smul_neg, zero_add, Preadditive.comp_neg,
      Preadditive.neg_comp, LTheory.DegreewiseSplit.dual_s, LTheory.DegreewiseSplit.dual_t, split₀_s, split₀_t,
      star_σ_πU, star_σ_ιE, dualComplex_d, cross, SplitCx.cross, Compression.StrictInvolution.star_comp, assoc,
      BoundaryConstruction.dualComplex_XIsoOfEq_hom,
      Linear.units_smul_comp, Linear.comp_units_smul]
    erw [D.star_d_πE_cast₂, smul_smul, smul_smul, smul_smul, neg_inj]
    congr 1
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    have key : Even (2 * ((N + 1 - r) * r - r + 1) + (N + 1 - r) * (N + 1 - r - 1)) :=
      (even_two_mul _).add (Int.even_mul_pred_self _)
    convert key using 1
    ring
  · rw [comp_f, assoc, D.coneComp_sndX, transposeHom_relDuality_f]
    simp only [comp_add, Linear.units_smul_comp, add_comp, assoc, inrX_fstX_assoc,
      inrX_sndX_assoc, inlX_fstX_assoc, inlX_sndX_assoc, zero_comp, comp_zero, smul_zero,
      add_zero, zero_add, D.bdC_cast_sndX_assoc, neg_f_apply, LTheory.SymComplex.bdφ, comp_f,
      D.bdP_eq_id hp, id_f, comp_id, Compression.StrictInvolution.star_neg, Preadditive.neg_comp,
      Preadditive.comp_neg, LTheory.SymComplex.bdSwap_f, LTheory.SymComplex.star_swapF, jPlus_f, jPlusF,
      Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_comp, Compression.StrictInvolution.star_units_smul,
      LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_fstX_inlX_assoc,
      LTheory.cone.star_sndX_inlX_assoc, Linear.comp_units_smul, D.relTop_deltaPlus hp, compA,
      star_σ_πU, star_σ_ιU, star_σ_πE, star_σ_ιE, D.πU_cast_assoc,
      HomologicalComplex.units_smul_f_apply, cokerToCone_f, coneMap_f_sndX, sub_comp,
      inrX_sndX, inlX_sndX, LTheory.DegreewiseSplit.dual_s, split₀_t, smul_neg]
    erw [D.relTop_deltaPlus hp]; simp only [Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_comp, star_σ_πU, star_σ_ιU, D.πU_cast_assoc, Linear.comp_units_smul, Linear.units_smul_comp, assoc]; rw [D.πE_cast₂_ιE_cast]
    simp only [neg_zero, add_zero, sub_zero]
    rw [star_φ_cast_assoc, star_φ_cast_assoc]
    simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, Linear.units_smul_comp,
      Linear.comp_units_smul, smul_smul, assoc]
    have c₁ : (r * (N + 1 - r)).negOnePow * ((N + 1 - r + 1).negOnePow *
        ((N + (N + 1 - r)).negOnePow * (r * (N + 1 - r)).negOnePow)) = -N.negOnePow := by
      rw [← Int.negOnePow_succ, ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add,
        Int.negOnePow_eq_iff]
      exact ⟨r * (N + 1 - r) + (N + 1 - r), by ring⟩
    have c₂ : (r * (N + 1 - r)).negOnePow * (N.negOnePow * (r * (N + 1 - r)).negOnePow) =
        N.negOnePow := by
      rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      exact ⟨r * (N + 1 - r), by ring⟩
    rw [c₁, c₂, Units.neg_smul, neg_neg, ← smul_add, ← Preadditive.comp_add, ← Preadditive.comp_add,
      (D.σ r).total, comp_id]

protected instance (r : ℤ) : IsIso (D.coneComp.f r) :=
  ⟨⟨D.coneCompInvF r, D.coneComp_inv r, D.inv_coneComp r⟩⟩

protected instance : IsIso D.coneComp := HomologicalComplex.Hom.isIso_of_components _

lemma isKarEquiv_φ (hp : P.p = 𝟙 _) : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) P.φ := by
  have h := P.poincare
  rw [isPoincare_iff, hp, dualHom_id] at h
  exact h

lemma isKarEquiv_coneφ (hp : P.p = 𝟙 _) : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) D.coneφ := by
  have h := isKarEquiv_coneMap (B := Compression.dualComplex A.cz.inv (N + 1) D.thomC)
    (pB := 𝟙 _) (pD := 𝟙 _) (pB' := 𝟙 _) (pD' := 𝟙 _) (j := Compression.dualHom A.cz.inv (N + 1) D.q)
    (j' := D.φq) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (m := 𝟙 _) (n := P.φ) (by simp) (by simp) (by simp [φq])
    ⟨𝟙 _, by simp, ⟨Homotopy.ofEq (by simp)⟩, ⟨Homotopy.ofEq (by simp)⟩⟩ (isKarEquiv_φ hp)
  rwa [coneMap_id, coneMap_id] at h

lemma isKarEquiv_TΨ (hp : P.p = 𝟙 _) :
    LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (LTheory.transposeHom A.cz.inv (N + 1) (LTheory.relDuality (D.deltaPlus hp))) := by
  obtain ⟨E₂, hE₂⟩ := (isKarEquiv_id_iff _).mp (D.isKarEquiv_coneφ hp)
  let E : HomotopyEquiv (Compression.dualComplex A.cz.inv (N + 1) D.subC) (LTheory.cone D.jPlus) :=
    ((LTheory.coneToCokerEquiv D.split₁).symm.trans E₂).trans (HomotopyEquiv.ofIso (asIso D.coneComp).symm)
  have hE : E.hom = (LTheory.cokerToCone D.split₁ ≫ D.coneφ) ≫ inv D.coneComp := by
    simp [E, HomotopyEquiv.trans, HomotopyEquiv.symm, LTheory.coneToCokerEquiv, hE₂, HomotopyEquiv.ofIso]
  have key : LTheory.transposeHom A.cz.inv (N + 1) (LTheory.relDuality (D.deltaPlus hp)) =
      N.negOnePow • E.hom := by
    rw [hE, ← Linear.units_smul_comp, ← D.TΨ_comp_coneComp hp, assoc, IsIso.hom_inv_id, comp_id]
  apply (isKarEquiv_id_iff _).mpr
  rcases Int.units_eq_one_or N.negOnePow with h | h
  · exact ⟨E, by rw [key, h, one_smul]⟩
  · exact ⟨HomotopyEquiv.negHom E, by rw [key, h, Units.neg_smul, one_smul]; rfl⟩

theorem isKarEquiv_relDualityPlus (hp : P.p = 𝟙 _) :
    LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (LTheory.relDuality (D.deltaPlus hp)) := by
  have h := (D.isKarEquiv_TΨ hp)
  rw [← dualHom_id A.cz.inv (N + 1)] at h
  have h' := h.transposeHom (by simp) (by simp)
  rwa [transposeHom_transposeHom, dualHom_id] at h'

include D in
lemma isZero_subC (hp : P.p = 𝟙 _) {r : ℤ} (hr : r < 0 ∨ N + 1 < r) : IsZero (D.subC.X r) := by
  have h := isZero_X_of_p_eq_id hp hr
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (D.σ r).U = 0
  rw [← (D.σ r).ιU_πU, h.eq_of_src (D.σ r).πU 0, comp_zero]

private abbrev rawUpperPair (hp : P.p = 𝟙 _) : LTheory.RawPair A.cz.inv N where
  C := D.thom.bdC
  p := D.thom.bdP
  p_idem := D.thom.bdP_idem
  φ := -D.thom.bdφ
  φ_kar := by simp [D.thom.bdφ_kar]
  φ_symm := D.thom.bdφ_symm.neg
  φ_poincare := D.thom.bdφ_poincare.neg
  D := D.subC
  pD := 𝟙 _
  pD_idem := by simp
  support r hr := (D.isZero_subC hp hr).eq_of_src _ _
  j := D.jPlus
  j_kar := by rw [D.bdP_eq_id hp]; simp
  δφ := D.deltaPlus hp
  δφ_kar r r' := by simp
  symm := D.deltaPlus_symm hp
  poincare := by
    have key : ∀ h : D.thom.bdP ≫ D.jPlus = D.jPlus ≫ 𝟙 D.subC,
        LTheory.coneMap (j := D.jPlus) (j' := D.jPlus) D.thom.bdP (𝟙 D.subC) h = 𝟙 _ := by
      rw [D.bdP_eq_id hp]; intro h; exact coneMap_id _
    rw [key, dualHom_id]
    exact D.isKarEquiv_relDualityPlus hp

variable {D} (S : D.Sec) (hp : P.p = 𝟙 _) (hN : 0 ≤ N)

private abbrev upperPair : LTheory.SymPair A.cz.inv N :=
  (D.rawUpperPair hp).transportBd (truncEquiv S hp hN) (truncIdem_idem S hp hN)
    (truncIdem_support S hp hN)

lemma upperPair_D : (upperPair S hp hN).D = D.subC := rfl

lemma upperPair_j : (upperPair S hp hN).j = (truncEquiv S hp hN).g ≫ D.jPlus := rfl

theorem upperPair_bd : (upperPair S hp hN).bd = (lowerPair S hp hN).bd.neg :=
  LTheory.SymPoincare.ext_of_φ rfl HEq.rfl (heq_of_eq (by
    simp [upperPair, lowerPair, rawUpperPair, LTheory.RawPair.transportBd, LTheory.RawPair.bdTransport]))

lemma upperPair_D_posHalf (r : ℤ) : CZ.posHalf A ((upperPair S hp hN).D.X r) := D.subC_posHalf r

private def cutUnion : LTheory.SymPoincare A.cz.inv (N + 1) :=
  LTheory.SymPair.union (lowerPair S hp hN) (upperPair S hp hN) (upperPair_bd S hp hN)

end CutData

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CutHalf
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

namespace CZ

variable {A : LTheory.InvCat} {N : ℤ}

section Objects

variable (U : ObjectProperty A.cz) [LTheory.IsAdditiveSub U]

lemma cone_X_mem {K L : ChainComplex A.cz ℤ} (f : K ⟶ L) (hK : ∀ r, U (K.X r))
    (hL : ∀ r, U (L.X r)) (r : ℤ) : U ((LTheory.cone f).X r) :=
  U.prop_of_iso (XIsoBiprod f r (r - 1) (by simp)).symm
    (LTheory.IsAdditiveSub.biprod_mem _ (BinaryBiproduct.isBilimit _ _) (hK _) (hL _))

lemma sumComplex_X_mem {K L : ChainComplex A.cz ℤ} (b : ∀ r, BinaryBicone (K.X r) (L.X r))
    (hb : ∀ r, (b r).IsBilimit) (hK : ∀ r, U (K.X r)) (hL : ∀ r, U (L.X r)) (r : ℤ) :
    U ((LTheory.sumComplex b).X r) :=
  LTheory.IsAdditiveSub.biprod_mem _ (hb r) (hK r) (hL r)

lemma PairOn.cast_D {J : Compression.StrictInvolution A.cz} {P Q : LTheory.SymPoincare J N} (h : P = Q)
    (T : LTheory.PairOn P) : (h ▸ T).D = T.D := by
  subst h; rfl

lemma union_X_mem (X Y : LTheory.SymPair A.cz.inv N) (h : Y.bd = X.bd.neg)
    (hX : ∀ r, U (X.D.X r)) (hY : ∀ r, U (Y.D.X r)) (hB : ∀ r, U (X.bd.C.X r)) (r : ℤ) :
    U ((LTheory.SymPair.union X Y h).C.X r) := by
  refine cone_X_mem U _ hB (fun r ↦ sumComplex_X_mem U _ (fun _ ↦ BinaryBiproduct.isBilimit _ _)
    hX (fun r ↦ ?_) r) r
  change U ((h ▸ Y.toPairOn).D.X r)
  rw [CZ.PairOn.cast_D]
  exact hY r

end Objects

theorem cls_eq_zero_of_negHalf {M : ℤ} (P : LTheory.SymPoincare A.cz.inv M)
    (h : ∀ r, CZ.negHalf A (P.C.X r)) : LTheory.Lconc.cls P = 0 := by
  have e : P = (P.lift h).map (A.cz.subIncl (CZ.negHalf A)) := rfl
  have h0 : (LTheory.Lconc.cls (P.lift h) : LTheory.Lconc A.czNeg M) = 0 := LTheory.Lconc.czNeg_eq_zero A _
  erw [e, ← LTheory.Lconc.map_cls, h0, map_zero]

theorem cls_eq_zero_of_posHalf {M : ℤ} (P : LTheory.SymPoincare A.cz.inv M)
    (h : ∀ r, CZ.posHalf A (P.C.X r)) : LTheory.Lconc.cls P = 0 := by
  have e : P = (P.lift h).map (A.cz.subIncl (CZ.posHalf A)) := rfl
  have h0 : (LTheory.Lconc.cls (P.lift h) : LTheory.Lconc A.czPos M) = 0 := LTheory.Lconc.czPos_eq_zero A _
  erw [e, ← LTheory.Lconc.map_cls, h0, map_zero]

theorem cls_union_eq_zero_of_negHalf (X Y : LTheory.SymPair A.cz.inv N) (h : Y.bd = X.bd.neg)
    (hX : ∀ r, CZ.negHalf A (X.D.X r)) (hY : ∀ r, CZ.negHalf A (Y.D.X r))
    (hB : ∀ r, CZ.negHalf A (X.bd.C.X r)) : LTheory.Lconc.cls (LTheory.SymPair.union X Y h) = 0 :=
  cls_eq_zero_of_negHalf _ (union_X_mem _ X Y h hX hY hB)

theorem cls_union_eq_zero_of_posHalf (X Y : LTheory.SymPair A.cz.inv N) (h : Y.bd = X.bd.neg)
    (hX : ∀ r, CZ.posHalf A (X.D.X r)) (hY : ∀ r, CZ.posHalf A (Y.D.X r))
    (hB : ∀ r, CZ.posHalf A (X.bd.C.X r)) : LTheory.Lconc.cls (LTheory.SymPair.union X Y h) = 0 :=
  cls_eq_zero_of_posHalf _ (union_X_mem _ X Y h hX hY hB)

namespace CutData

variable {P : LTheory.SymPoincare A.cz.inv (N + 1)} {D : CutData P} (S : D.Sec) (hp : P.p = 𝟙 _)
  (hN : 0 ≤ N) {Q : LTheory.SymPoincare A.czBdd.inv N}
  (e : (lowerPair S hp hN).bd.HomotopyIsometry (Q.map (A.cz.subIncl (CZ.bdd A))))

private def lowerPairW : LTheory.SymPair A.cz.inv N :=
  (lowerPair S hp hN).transportBd e.toKarHtpyEquiv (Q.map (A.cz.subIncl (CZ.bdd A))).p_idem
    (Q.map (A.cz.subIncl (CZ.bdd A))).support

private def upperPairW : LTheory.SymPair A.cz.inv N :=
  (upperPair S hp hN).transportBd e.toKarHtpyEquiv (Q.map (A.cz.subIncl (CZ.bdd A))).p_idem
    (Q.map (A.cz.subIncl (CZ.bdd A))).support

theorem upperPairW_bd : (upperPairW S hp hN e).bd = (lowerPairW S hp hN e).bd.neg :=
  LTheory.SymPoincare.ext_of_φ rfl HEq.rfl (heq_of_eq (by
    simp [upperPairW, lowerPairW, LTheory.SymPair.transportBd, LTheory.SymPoincare.transport, upperPair,
      lowerPair, rawUpperPair, LTheory.RawPair.transportBd, LTheory.RawPair.bdTransport, LTheory.SymPoincare.neg]
    rfl))

lemma lowerPairW_D_negHalf (r : ℤ) : CZ.negHalf A ((lowerPairW S hp hN e).D.X r) :=
  lowerPair_D_negHalf S hp hN r

lemma upperPairW_D_posHalf (r : ℤ) : CZ.posHalf A ((upperPairW S hp hN e).D.X r) :=
  upperPair_D_posHalf S hp hN r

lemma lowerPairW_bd_bdd (r : ℤ) : CZ.bdd A ((lowerPairW S hp hN e).bd.C.X r) :=
  (Q.C.X r).property

private def lowerPairW_bdIsometry :
    (lowerPairW S hp hN e).bd.HomotopyIsometry (Q.map (A.cz.subIncl (CZ.bdd A))) :=
  ((lowerPair S hp hN).bd.transportIsometry _ _ e.toKarHtpyEquiv).symm.trans e

end CutData

theorem exists_cutPairs (hN : 0 ≤ N) (P : LTheory.SymPoincare A.cz.inv (N + 1)) (hp : P.p = 𝟙 _) :
    ∃ (X Y : LTheory.SymPair A.cz.inv N) (_ : Y.bd = X.bd.neg) (Q : LTheory.SymPoincare A.czBdd.inv N),
      (∀ r, CZ.negHalf A (X.D.X r)) ∧ (∀ r, CZ.posHalf A (Y.D.X r)) ∧ (∀ r, CZ.bdd A (X.bd.C.X r)) ∧
      Nonempty (X.bd.HomotopyIsometry (Q.map (A.cz.subIncl (CZ.bdd A)))) := by
  obtain ⟨ψ, -, ⟨H⟩, -⟩ := P.poincare
  obtain ⟨b₁, hb₁⟩ := exists_bound_family (X := fun r ↦ P.C.X r) (Y := fun r ↦ P.C.X (r - 1))
    (fun r ↦ P.C.d r (r - 1)) (Finset.Icc 1 (N + 1)) fun r hr ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr
      rcases hr with hr | hr
      · exact (isZero_X_of_p_eq_id hp (by omega)).eq_of_tgt _ _
      · exact (isZero_X_of_p_eq_id hp (by omega)).eq_of_src _ _
  obtain ⟨b₂, hb₂⟩ := exists_bound_family
    (X := fun r ↦ (Compression.dualComplex A.cz.inv (N + 1) P.C).X r) (Y := fun r ↦ P.C.X r)
    (fun r ↦ P.φ.f r) (Finset.Icc 0 (N + 1)) fun r hr ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr
      exact (isZero_X_of_p_eq_id hp (by omega)).eq_of_tgt _ _
  obtain ⟨b₃, hb₃⟩ := exists_propLE (ψ.f 0)
  obtain ⟨b₄, hb₄⟩ := exists_propLE (H.hom 0 1)
  set b := b₁ + b₂ + b₃ + b₄ with hb
  let D : CutData P :=
    { b := b
      t := fun r ↦ r * b
      hd := fun r ↦ (hb₁ r).mono (by omega)
      hφ := fun r ↦ (hb₂ r).mono (by omega)
      ht := fun r ↦ le_of_eq (by ring)
      hp := fun r ↦ Or.inl (by rw [hp, id_f]) }
  let S : D.Sec :=
    { ψ := ψ
      H := H
      hψ := hb₃.mono (show b₃ ≤ b by omega)
      hH := hb₄.mono (show b₄ ≤ b by omega)
      ht := by
        change 0 * (b : ℤ) + b ≤ (N + 1 - 0) * b
        nlinarith [(Nat.cast_nonneg b : (0 : ℤ) ≤ b)] }
  obtain ⟨Q, ⟨e⟩⟩ := CutData.exists_lowerPair_window S hp hN
  exact ⟨_, _, CutData.upperPairW_bd S hp hN e, Q, CutData.lowerPairW_D_negHalf S hp hN e,
    CutData.upperPairW_D_posHalf S hp hN e, CutData.lowerPairW_bd_bdd S hp hN e,
    ⟨CutData.lowerPairW_bdIsometry S hp hN e⟩⟩

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CutIso
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

lemma homotopyCongr_heq {V : Type*} [Category V] [Preadditive V] {C D : ChainComplex V ℤ}
    {f g f' g' : C ⟶ D} (H : Homotopy f g) (hf : f = f') (hg : g = g') :
    HEq (LTheory.homotopyCongr H hf hg) H := by
  subst hf hg; rfl

lemma cast_toPairOn_eq {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
    {J : Compression.StrictInvolution V} {N : ℤ} (T : LTheory.SymPair J N) {Q : LTheory.SymPoincare J N} (h : T.bd = Q)
    (T' : LTheory.PairOn Q) (hD : T'.D = T.D) (hpD : HEq T'.pD T.pD) (hj : HEq T'.j T.j)
    (hδ : HEq T'.δφ T.δφ) : h ▸ T.toPairOn = T' := by
  cases T
  subst h
  cases T'
  dsimp only at hD hpD hj hδ
  subst hD
  cases hpD
  cases hj
  cases hδ
  rfl

lemma bicone_total' {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] (X Y : C) :
    (BinaryBiproduct.bicone X Y).snd ≫ (BinaryBiproduct.bicone X Y).inr +
      (BinaryBiproduct.bicone X Y).fst ≫ (BinaryBiproduct.bicone X Y).inl = 𝟙 _ := by
  rw [add_comm]; exact biprod.total

namespace CZ

namespace CutData

variable {A : LTheory.InvCat} {N : ℤ} {P : LTheory.SymPoincare A.cz.inv (N + 1)} {D : CutData P}

section Upper

variable (S : D.Sec) (hp : P.p = 𝟙 _) (hN : 0 ≤ N)

private abbrev cutBd : LTheory.SymPoincare A.cz.inv N := (lowerPair S hp hN).bd

lemma cutBd_φ : (cutBd S hp hN).φ = Compression.dualHom A.cz.inv N (truncEquiv S hp hN).f ≫ D.thom.bdφ ≫
    (truncEquiv S hp hN).f := rfl

lemma cutBd_p : (cutBd S hp hN).p = CutData.truncIdem S := rfl

lemma upperPair_bd_φ : (upperPair S hp hN).bd.φ = Compression.dualHom A.cz.inv N (truncEquiv S hp hN).f ≫
    (-D.thom.bdφ) ≫ (truncEquiv S hp hN).f := rfl

lemma upperPair_δφ_eq : Compression.dualHom A.cz.inv N ((truncEquiv S hp hN).g ≫ D.jPlus) ≫
    (Compression.dualHom A.cz.inv N (truncEquiv S hp hN).f ≫ (-D.thom.bdφ) ≫ (truncEquiv S hp hN).f) ≫
      (truncEquiv S hp hN).g ≫ D.jPlus =
    Compression.dualHom A.cz.inv N ((truncEquiv S hp hN).g ≫ D.jPlus) ≫ (cutBd S hp hN).neg.φ ≫
      (truncEquiv S hp hN).g ≫ D.jPlus := by
  simp [LTheory.SymPoincare.neg, cutBd_φ]

private def upperOnδφ : Homotopy (Compression.dualHom A.cz.inv N ((truncEquiv S hp hN).g ≫ D.jPlus) ≫
    (cutBd S hp hN).neg.φ ≫ (truncEquiv S hp hN).g ≫ D.jPlus) 0 :=
  LTheory.homotopyCongr (upperPair S hp hN).δφ (upperPair_δφ_eq S hp hN) rfl

lemma relDuality_upperOnδφ :
    LTheory.relDuality (upperOnδφ S hp hN) = LTheory.relDuality (upperPair S hp hN).δφ := by
  ext r : 1
  simp only [relDuality_f]
  have h₁ : LTheory.relTop (upperOnδφ S hp hN) r = LTheory.relTop (upperPair S hp hN).δφ r := rfl
  have h₂ : (cutBd S hp hN).neg.φ.f r = (upperPair S hp hN).bd.φ.f r := by
    simp [LTheory.SymPoincare.neg, cutBd_φ, rawUpperPair, Preadditive.neg_comp, Preadditive.comp_neg]
  rw [h₁, h₂]

private abbrev upperOn : LTheory.PairOn (cutBd S hp hN).neg where
  D := D.subC
  pD := 𝟙 _
  pD_idem := by simp
  support := (upperPair S hp hN).support
  j := (truncEquiv S hp hN).g ≫ D.jPlus
  j_kar := (upperPair S hp hN).j_kar
  δφ := upperOnδφ S hp hN
  δφ_kar := (upperPair S hp hN).δφ_kar
  symm := (upperPair S hp hN).symm
  poincare := by
    rw [relDuality_upperOnδφ]
    exact (upperPair S hp hN).poincare

private abbrev cutUnion' : LTheory.SymPoincare A.cz.inv (N + 1) :=
  (lowerPair S hp hN).toPairOn.union (upperOn S hp hN)

lemma cutUnion_eq : cutUnion S hp hN = cutUnion' S hp hN := by
  rw [cutUnion, LTheory.SymPair.union, cast_toPairOn_eq (upperPair S hp hN) (upperPair_bd S hp hN)
    (upperOn S hp hN) rfl HEq.rfl HEq.rfl (homotopyCongr_heq _ (upperPair_δφ_eq S hp hN) rfl)]

end Upper

section Comparison

variable (S : D.Sec) (hp : P.p = 𝟙 _) (hN : 0 ≤ N)

include hp in
lemma bdJ_φq : D.thom.bdJ ≫ D.φq = LTheory.coneFst D.thom.φ ≫ D.φq := by
  rw [LTheory.SymComplex.bdJ, assoc]
  congr 1
  change Compression.dualHom A.cz.inv (N + 1) D.pT ≫ D.φq = D.φq
  rw [D.pT_eq_id hp, dualHom_id, id_comp]

private def glueHd : Homotopy (D.thom.bdJ ≫ D.φq + D.jPlus ≫ (-D.inclS)) 0 :=
  LTheory.homotopyCongr (Homotopy.equivSubZero D.glueHomotopy.symm)
    (by rw [bdJ_φq hp, Preadditive.comp_neg, ← sub_eq_add_neg]) rfl

lemma glueHd_hom (i k : ℤ) : (glueHd hp).hom i k = -D.glueHomotopy.hom i k := rfl

private def cmpα : Glue.S (lowerPair S hp hN).toPairOn (upperOn S hp hN) ⟶ P.C :=
  LTheory.sumFst _ ≫ D.φq + LTheory.sumSnd _ ≫ (-D.inclS)

lemma u_cmpα : Glue.u (LTheory.σU _) (lowerPair S hp hN).toPairOn (upperOn S hp hN) ≫ cmpα S hp hN =
    (truncEquiv S hp hN).g ≫ (D.thom.bdJ ≫ D.φq + D.jPlus ≫ (-D.inclS)) := by
  simp only [Glue.u, Glue.β, Glue.jY, cmpα, add_comp, comp_add, assoc, sumInl_sumFst_assoc,
    sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero,
    add_zero, zero_add]
  erw [assoc, (truncEquiv S hp hN).pg_assoc]

private def cmpHd : Homotopy (Glue.u (LTheory.σU _) (lowerPair S hp hN).toPairOn (upperOn S hp hN) ≫
    cmpα S hp hN) 0 :=
  LTheory.homotopyCongr ((glueHd hp).compLeft (truncEquiv S hp hN).g) (u_cmpα S hp hN).symm (by simp)

private def cutCmp : Glue.U (LTheory.σU _) (lowerPair S hp hN).toPairOn (upperOn S hp hN) ⟶ P.C :=
  desc _ (cmpα S hp hN) (cmpHd S hp hN)

private def cutW : Homotopy (Compression.dualHom A.cz.inv N (truncEquiv S hp hN).g ≫ (cutBd S hp hN).φ ≫
    (truncEquiv S hp hN).g) D.thom.bdφ :=
  LTheory.homotopyCongr ((D.thom.rawBoundaryPair D.pT_support).bdW (truncEquiv S hp hN))
    (by simp [cutBd_φ]) rfl

lemma cutW_hom (i k : ℤ) : (cutW S hp hN).hom i k =
    ((D.thom.rawBoundaryPair D.pT_support).bdW (truncEquiv S hp hN)).hom i k := rfl

lemma upper_bdW_hom (i k : ℤ) : ((D.rawUpperPair hp).bdW (truncEquiv S hp hN)).hom i k =
    -((D.thom.rawBoundaryPair D.pT_support).bdW (truncEquiv S hp hN)).hom i k := by
  simp only [LTheory.RawPair.bdW, symmHomotopy_hom, LTheory.RawPair.bdW₀, LTheory.transposeHomFamily, Pi.smul_apply,
    Pi.add_apply, karHomotopy_hom, LTheory.homotopyCongr, conjHomotopy_refl_hom]
  simp [rawUpperPair, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_neg, smul_add, smul_neg]
  abel

end Comparison

section Conj

variable (S : D.Sec) (hp : P.p = 𝟙 _) (hN : 0 ≤ N)

lemma claimA_t1 {a b c d : ℤ} (h₁ : a = b) (h₂ : b = c) (h₃ : c = d) {Z : A.cz}
    (Y : P.C.X d ⟶ Z) :
    (P.C.XIsoOfEq h₁).hom ≫ (P.C.XIsoOfEq h₂).hom ≫ (D.σ c).πE ≫ (D.thom.C.XIsoOfEq h₃).hom ≫
      (D.σ d).ιE ≫ Y = (P.C.XIsoOfEq (h₁.trans (h₂.trans h₃))).hom ≫ (D.σ d).πE ≫
        (D.σ d).ιE ≫ Y := by
  subst h₁ h₂ h₃; simp

lemma πE_castT_ιE_cast {b z w : ℤ} (h₂ : b = z) (h₃ : z = w) :
    (D.σ b).πE ≫ (D.thom.C.XIsoOfEq h₂).hom ≫ (D.σ z).ιE ≫ (P.C.XIsoOfEq h₃).hom =
      (P.C.XIsoOfEq (h₂.trans h₃)).hom ≫ (D.σ w).πE ≫ (D.σ w).ιE := by
  subst h₂ h₃; simp

lemma claimA_t2 {a x z w : ℤ} (h₁ : a = x) (h₂ : N + 1 - x = z) (h₃ : z = w) :
    (P.C.XIsoOfEq h₁).hom ≫ (D.σ x).πU ≫ (D.σ x).ιU ≫ A.cz.inv.star (P.φ.f x) ≫
      (D.σ (N + 1 - x)).πE ≫ (D.thom.C.XIsoOfEq h₂).hom ≫ (D.σ z).ιE ≫ (P.C.XIsoOfEq h₃).hom =
    (w * (N + 1 - w)).negOnePow • ((D.σ a).πU ≫ (D.σ a).ιU ≫
      (P.C.XIsoOfEq (by omega : a = N + 1 - w)).hom ≫ P.φ.f w ≫ (D.σ w).πE ≫ (D.σ w).ιE) := by
  rw [πE_castT_ιE_cast h₂ h₃, star_φ_cast_assoc P x w (h₂.trans h₃)]
  subst h₁
  simp

lemma claimA_t3 {a x m w : ℤ} (h₁ : a = x) (h₂ : x = N + 1 - m) (h₃ : m = w) {Z : A.cz}
    (Y : P.C.X w ⟶ Z) :
    (P.C.XIsoOfEq h₁).hom ≫ (D.σ x).πU ≫ (D.σ x).ιU ≫ (P.C.XIsoOfEq h₂).hom ≫ P.φ.f m ≫
      (P.C.XIsoOfEq h₃).hom ≫ Y = (D.σ a).πU ≫ (D.σ a).ιU ≫
        (P.C.XIsoOfEq (by omega : a = N + 1 - w)).hom ≫ P.φ.f w ≫ Y := by
  subst h₁ h₃; simp

lemma cut_rawFam (r : ℤ) : (N.negOnePow • P.φ).f r =
    (P.C.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫
      LTheory.rawFam D.thom.bdφ D.thom.bdJ D.jPlus D.φq (-D.inclS) D.thom.bdRel.hom
        (D.deltaPlus hp).hom (glueHd hp) (r - 1) r := by
  simp only [LTheory.rawFam, glueHd_hom, dualHomotopy_hom, LTheory.SymComplex.bdRel, Homotopy.ofEq,
    Pi.zero_apply, zero_comp, comp_zero, add_zero]
  rw [D.glueHomotopy_hom (by simp; omega), D.glueHomotopy_hom (by simp),
    D.deltaPlus_hom_of_rel hp (by simp)]
  have hφ : D.thom.bdφ = D.thom.bdSwap := by
    rw [LTheory.SymComplex.bdφ, D.bdP_eq_id hp, comp_id]
  have hJ : D.thom.bdJ = LTheory.coneFst D.thom.φ := by
    rw [LTheory.SymComplex.bdJ, D.thom_p, D.pT_eq_id hp]
    exact (congrArg _ (dualHom_id _ _ _)).trans (comp_id _)
  rw [hφ, hJ]
  simp only [glueHom, topPlus, comp_f, neg_f_apply, dualHom_f, LTheory.SymComplex.bdSwap_f, jPlus_f, jPlusF,
    SplitCx.fromSub_f, coneFst_f, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_comp,
    Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_units_smul, Preadditive.neg_comp,
    Preadditive.comp_neg, add_comp, comp_add, assoc, Linear.units_smul_comp,
    Linear.comp_units_smul, neg_neg, star_σ_πU, star_σ_ιU, star_σ_πE, star_σ_ιE,
    D.thom.star_sndX_swapF_assoc, D.thom.star_fstX_swapF_assoc, compA, cross,
    SplitCx.cross, BoundaryConstruction.star_XIsoOfEq_hom, inlX_fstX_assoc, inrX_sndX_assoc,
    inlX_sndX_assoc, inrX_fstX_assoc, zero_comp, comp_zero, smul_zero, add_zero, zero_add,
    SplitCx.toQuot_f, dualDesuspIso_hom_f, desuspMap_f]
  rw [claimA_t1, claimA_t2 _ _ _ (w := r), claimA_t3]
  simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, HomologicalComplex.units_smul_f_apply]
  have hs₁ : (r - 1 + 1).negOnePow * (N + r).negOnePow = N.negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨r, by ring⟩
  have hs₂ : ((r - 1) * N).negOnePow * (r * (N + 1 - r)).negOnePow = N.negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
    have e : (r - 1) * N + r * (N + 1 - r) - N = 2 * (r * N - N) - r * (r - 1) := by ring
    rw [e]
    exact (even_two_mul _).sub (Int.even_mul_pred_self r)
  have tot (x : ℤ) : (D.σ x).πE ≫ (D.σ x).ιE + (D.σ x).πU ≫ (D.σ x).ιU = 𝟙 _ := (D.σ x).total
  simp only [smul_neg, neg_neg, smul_smul, hs₁, hs₂, ← smul_add]
  congr 1
  have key : (D.σ (N + 1 - r)).πU ≫ (D.σ (N + 1 - r)).ιU ≫ P.φ.f r ≫ (D.σ r).πE ≫ (D.σ r).ιE +
      (D.σ (N + 1 - r)).πU ≫ (D.σ (N + 1 - r)).ιU ≫ P.φ.f r ≫ (D.σ r).πU ≫ (D.σ r).ιU =
      (D.σ (N + 1 - r)).πU ≫ (D.σ (N + 1 - r)).ιU ≫ P.φ.f r := by
    simp only [← comp_add, tot, comp_id]
  rw [add_assoc, key]
  simp only [← assoc, ← add_comp, tot, id_comp]

private def cutConj : Homotopy (Compression.dualHom A.cz.inv (N + 1) (cutCmp S hp hN) ≫
    LTheory.unionφ (lowerPair S hp hN).toPairOn (upperOn S hp hN) ≫ cutCmp S hp hN) (N.negOnePow • P.φ) :=
  LTheory.pushHomotopy (cutCmp S hp hN) (truncEquiv S hp hN).g (cutW S hp hN) D.thom.bdJ D.jPlus D.φq
    (-D.inclS) D.thom.bdRel.hom (D.deltaPlus hp).hom (glueHd hp)
    (truncEquiv S hp hN).pg rfl rfl (fun _ _ ↦ rfl)
    (fun i k ↦ by
      change ((Compression.dualHom A.cz.inv N D.jPlus).f i ≫
        ((D.rawUpperPair hp).bdW (truncEquiv S hp hN)).hom i k ≫ D.jPlus.f k) +
          (D.deltaPlus hp).hom i k = _
      rw [upper_bdW_hom, cutW_hom]
      erw [Preadditive.neg_comp, Preadditive.comp_neg])
    (by simp only [Glue.ιW, cutCmp, assoc]; erw [homotopyCofiber.inr_desc]; simp [cmpα])
    (by simp only [Glue.ιY, cutCmp, assoc]; erw [homotopyCofiber.inr_desc]; simp [cmpα])
    (fun i k ↦ by
      rw [Glue.K'_hom, cutCmp, inrCompHomotopy_hom_desc_hom]
      rfl)
    _ (cut_rawFam hp)

end Conj

section KarEquiv

variable (S : D.Sec) (hp : P.p = 𝟙 _) (hN : 0 ≤ N)

private abbrev cutS : ChainComplex A.cz ℤ := Glue.S (lowerPair S hp hN).toPairOn (upperOn S hp hN)

private abbrev rawU : D.thom.bdC ⟶ cutS S hp hN := D.thom.bdJ ≫ LTheory.sumInl _ + D.jPlus ≫ LTheory.sumInr _

lemma rawU_cmpα : rawU S hp hN ≫ cmpα S hp hN = D.thom.bdJ ≫ D.φq + D.jPlus ≫ (-D.inclS) := by
  simp [cmpα, add_comp, comp_add]

private def rawCmp : LTheory.cone (rawU S hp hN) ⟶ P.C :=
  desc _ (cmpα S hp hN) (LTheory.homotopyCongr (glueHd hp) (rawU_cmpα S hp hN).symm rfl)

lemma g_rawU : (truncEquiv S hp hN).g ≫ rawU S hp hN =
    Glue.u (LTheory.σU _) (lowerPair S hp hN).toPairOn (upperOn S hp hN) ≫ 𝟙 _ := by
  rw [comp_id]
  simp only [Glue.u, Glue.β, Glue.jY, comp_add]
  change _ = (CutData.truncIdem S ≫ (truncEquiv S hp hN).g ≫ D.thom.bdJ) ≫ _ + _
  rw [(truncEquiv S hp hN).pg_assoc]
  simp only [assoc]

lemma cutCmp_eq : cutCmp S hp hN =
    LTheory.coneMap (truncEquiv S hp hN).g (𝟙 _) (g_rawU S hp hN) ≫ rawCmp S hp hN := by
  ext n : 1
  apply ext_from_X (Glue.u (LTheory.σU _) (lowerPair S hp hN).toPairOn (upperOn S hp hN)) (n - 1) n
    (by simp)
  · simp [cutCmp, rawCmp, cmpHd]
  · simp [cutCmp, rawCmp]

lemma lowerPair_pD : (lowerPair S hp hN).pD = 𝟙 _ := by
  change Compression.dualHom A.cz.inv (N + 1) D.thom.p = 𝟙 _
  rw [D.thom_p, D.pT_eq_id hp]
  exact dualHom_id _ _ _

lemma cut_pS : Glue.pS (lowerPair S hp hN).toPairOn (upperOn S hp hN) = 𝟙 _ := by
  ext r : 1
  change (LTheory.sumFst _ ≫ (lowerPair S hp hN).pD ≫ LTheory.sumInl _ + LTheory.sumSnd _ ≫ 𝟙 _ ≫ LTheory.sumInr _).f r = _
  rw [lowerPair_pD]
  simp only [Glue.bS, add_f_apply, comp_f, sumFst_f, sumInl_f, sumSnd_f, sumInr_f, id_f,
    BinaryBiproduct.bicone_fst, BinaryBiproduct.bicone_inl, BinaryBiproduct.bicone_snd,
    BinaryBiproduct.bicone_inr, id_comp]
  exact biprod.total

lemma isKarEquiv_coneMap_g : LTheory.IsKarEquiv (cutUnion' S hp hN).p (𝟙 _)
    (LTheory.coneMap (truncEquiv S hp hN).g (𝟙 _) (g_rawU S hp hN)) := by
  have hpS := cut_pS S hp hN
  have em : LTheory.IsKarEquiv (CutData.truncIdem S) (𝟙 _) (truncEquiv S hp hN).g := by
    have h := (truncEquiv S hp hN).symm.isKarEquiv
    change LTheory.IsKarEquiv _ _ (truncEquiv S hp hN).g at h
    have key : ∀ (q g : D.thom.bdC ⟶ D.thom.bdC), q = 𝟙 _ → LTheory.IsKarEquiv (CutData.truncIdem S) q g →
        LTheory.IsKarEquiv (CutData.truncIdem S) (𝟙 _) g := fun _ _ hq h ↦ hq ▸ h
    exact key _ _ (D.bdP_eq_id hp) h
  have h := isKarEquiv_coneMap (j := Glue.u (LTheory.σU _) (lowerPair S hp hN).toPairOn (upperOn S hp hN))
    (j' := rawU S hp hN) (pB := CutData.truncIdem S)
    (pD := Glue.pS (lowerPair S hp hN).toPairOn (upperOn S hp hN)) (pB' := 𝟙 _) (pD' := 𝟙 _)
    (truncIdem_idem S hp hN) (Glue.pS_idem _ _) (by simp) (by simp)
    (by
      have := Glue.u_pS (LTheory.σU _) (lowerPair S hp hN).toPairOn (upperOn S hp hN)
      rw [hpS, comp_id] at this ⊢
      exact this) (by simp)
    (by simp) (by rw [hpS]; simp) (g_rawU S hp hN) em (by rw [hpS]; exact
      (LTheory.KarHtpyEquiv.refl (Category.comp_id _)).isKarEquiv)
  rwa [coneMap_id] at h

private abbrev rawI : D.subC ⟶ LTheory.cone (rawU S hp hN) :=
  LTheory.sumInr (Glue.bS (lowerPair S hp hN).toPairOn (upperOn S hp hN)) ≫ inr (rawU S hp hN)

lemma rawU_sumFst : rawU S hp hN ≫ LTheory.sumFst _ = D.thom.bdJ := by
  simp [rawU, add_comp]

private abbrev rawN : LTheory.cone (rawU S hp hN) ⟶ LTheory.cone D.thom.bdJ :=
  LTheory.coneMap (𝟙 _) (LTheory.sumFst _) (by rw [id_comp, rawU_sumFst])

private def rawSplit : LTheory.DegreewiseSplit (rawI S hp hN) (rawN S hp hN) where
  t n := sndX (rawU S hp hN) n ≫ (LTheory.sumSnd _).f n
  s n := fstX D.thom.bdJ n (n - 1) (by simp) ≫ inlX (rawU S hp hN) (n - 1) n (by simp) +
    sndX D.thom.bdJ n ≫ (LTheory.sumInl _).f n ≫ inrX (rawU S hp hN) n
  it n := by simp [Glue.bS]
  sq n := by
    apply ext_from_X D.thom.bdJ (n - 1) n (by simp)
    · simp [inlX_coneMap_f]
    · simp [Glue.bS]
  total n := by
    apply ext_from_X (rawU S hp hN) (n - 1) n (by simp)
    · simp [inlX_coneMap_f]
    · simp only [Glue.bS, comp_add, inrX_sndX_assoc, comp_f, sumInr_f, inr_f, assoc,
        inrX_coneMap_f_assoc, sumFst_f, inrX_fstX_assoc, zero_comp, inrX_sndX_assoc, comp_zero,
        zero_add, comp_id, sumSnd_f, sumInl_f]
      rw [← assoc, ← assoc, ← add_comp]
      erw [bicone_total']
      exact (id_comp _).trans (comp_id _).symm

private def cutSplitNeg : LTheory.DegreewiseSplit (-D.inclS) D.q where
  t n := -(D.σ n).πU
  s n := (D.σ n).ιE
  it n := by
    simp only [neg_f_apply, Preadditive.neg_comp_neg, SplitCx.fromSub_f]
    exact (D.σ n).ιU_πU
  sq n := (D.σ n).ιE_πE
  total n := by
    simp only [neg_f_apply, Preadditive.neg_comp_neg, SplitCx.fromSub_f, SplitCx.toQuot_f]
    exact (add_comm _ _).trans (D.σ n).total

include hp in
lemma thom_coneIdem : D.thom.coneIdem = 𝟙 _ := by
  ext n : 1
  apply ext_from_X D.thom.bdJ (n - 1) n (by simp)
  · simp [inlX_coneMap_f, D.bdP_eq_id hp]
  · simp [D.pT_eq_id hp]

private def coneπEquiv : HomotopyEquiv (LTheory.cone D.thom.bdJ) D.thomC where
  hom := -D.thom.coneπ
  inv := -D.thom.coneι
  homotopyHomInvId := LTheory.homotopyCongr D.thom.coneHomotopy.symm
    (by rw [thom_coneIdem hp, id_comp, Preadditive.neg_comp_neg]) (thom_coneIdem hp)
  homotopyInvHomId := Homotopy.ofEq (by rw [Preadditive.neg_comp_neg, LTheory.SymComplex.coneι_coneπ])

lemma ιE_cast_πE' {a b : ℤ} (h : a = b) :
    (D.σ a).ιE ≫ (P.C.XIsoOfEq h).hom ≫ (D.σ b).πE = (D.thomC.XIsoOfEq h).hom := by
  subst h; simp [HSFormal.Splitting.ιE_πE]

lemma rawN_coneπ : rawN S hp hN ≫ (coneπEquiv hp).hom = rawCmp S hp hN ≫ D.q := by
  ext n : 1
  apply ext_from_X (rawU S hp hN) (n - 1) n (by simp)
  · simp [coneπEquiv, rawCmp, glueHd_hom,
      D.glueHomotopy_hom (by simp : (ComplexShape.down ℤ).Rel n (n - 1)), glueHom]
    rw [ιE_cast_πE']
  · have := (D.σ n).ιU_πE
    simp [coneπEquiv, rawCmp, cmpα, Glue.bS]
    erw [this, comp_zero]

private def rawCmpEquiv : HomotopyEquiv (LTheory.cone (rawU S hp hN)) P.C :=
  LTheory.homotopyEquivMiddle (rawSplit S hp hN) cutSplitNeg (HomotopyEquiv.refl _) (coneπEquiv hp)
    (rawCmp S hp hN) (by simp [rawCmp, cmpα, HomotopyEquiv.refl]) (rawN_coneπ S hp hN)

lemma isKarEquiv_rawCmp : LTheory.IsKarEquiv (𝟙 _) (𝟙 _) (rawCmp S hp hN) :=
  (isKarEquiv_id_iff _).mpr ⟨rawCmpEquiv S hp hN, rfl⟩

lemma isKarEquiv_cutCmp : LTheory.IsKarEquiv (cutUnion' S hp hN).p P.p (cutCmp S hp hN) := by
  rw [cutCmp_eq, hp]
  exact (isKarEquiv_coneMap_g S hp hN).comp (isKarEquiv_rawCmp S hp hN)
    (cutUnion' S hp hN).p_idem (by simp) (by simp)

lemma cutCmp_kar : (cutUnion' S hp hN).p ≫ cutCmp S hp hN ≫ P.p = cutCmp S hp hN := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := isKarEquiv_cutCmp S hp hN
  rw [hp]; erw [comp_id]
  change Glue.pU (LTheory.σU _) (lowerPair S hp hN).toPairOn (upperOn S hp hN) ≫ cutCmp S hp hN = _
  rw [cutCmp_eq, ← assoc]
  congr 1
  ext n : 1
  apply ext_from_X (Glue.u (LTheory.σU _) (lowerPair S hp hN).toPairOn (upperOn S hp hN)) (n - 1) n
    (by simp)
  · have e : (CutData.truncIdem S).f (n - 1) ≫ (truncEquiv S hp hN).g.f (n - 1) =
        (truncEquiv S hp hN).g.f (n - 1) := by rw [← comp_f, (truncEquiv S hp hN).pg]
    simp [inlX_coneMap_f, reassoc_of% e]
  · simp [cut_pS S hp hN]

end KarEquiv

section Main

variable (S : D.Sec) (hp : P.p = 𝟙 _) (hN : 0 ≤ N)

lemma nonempty_isometry_of_conj {M : ℤ} {Q R : LTheory.SymPoincare A.cz.inv M} (f : Q.C ⟶ R.C)
    (hf : Q.p ≫ f ≫ R.p = f) (he : LTheory.IsKarEquiv Q.p R.p f)
    (H : Homotopy (Compression.dualHom A.cz.inv M f ≫ Q.φ ≫ f) R.φ) : Nonempty (Q.HomotopyIsometry R) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := he
  exact ⟨⟨f, g, hf, hg, H₂, H₁, H⟩⟩

theorem nonempty_cutUnion_isometry_of_even (h : Even N) :
    Nonempty ((cutUnion S hp hN).HomotopyIsometry P) := by
  rw [cutUnion_eq]
  refine nonempty_isometry_of_conj (cutCmp S hp hN) (cutCmp_kar S hp hN)
    (isKarEquiv_cutCmp S hp hN) (LTheory.homotopyCongr (cutConj S hp hN) rfl ?_)
  rw [Int.negOnePow_even N h, one_smul]

theorem nonempty_cutUnion_isometry_of_odd (h : Odd N) :
    Nonempty ((cutUnion S hp hN).HomotopyIsometry P.neg) := by
  rw [cutUnion_eq]
  refine nonempty_isometry_of_conj (cutCmp S hp hN) (cutCmp_kar S hp hN)
    (isKarEquiv_cutCmp S hp hN) (LTheory.homotopyCongr (cutConj S hp hN) rfl ?_)
  rw [Int.negOnePow_odd N h, Units.neg_smul, one_smul]

theorem cls_cutUnion :
    LTheory.Lconc.cls (cutUnion S hp hN) = ((N.negOnePow : ℤˣ) : ℤ) • LTheory.Lconc.cls P := by
  rcases Int.even_or_odd N with h | h
  · obtain ⟨e⟩ := nonempty_cutUnion_isometry_of_even S hp hN h
    rw [LTheory.Lconc.cls_eq_of_isometry e, Int.negOnePow_even N h]
    simp
  · obtain ⟨e⟩ := nonempty_cutUnion_isometry_of_odd S hp hN h
    rw [LTheory.Lconc.cls_eq_of_isometry e, Int.negOnePow_odd N h, LTheory.Lconc.cls_neg]
    simp

end Main

end CutData

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CutSurj
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber CZ

noncomputable section

section UnionRelChain

variable {A : LTheory.InvCat} {N : ℤ}

lemma bdd_neg_neg (B : LTheory.SymPoincare A.cz.inv N) : B.neg = B.neg.neg.neg := by
  rw [LTheory.SymPoincare.neg_neg]

theorem cls_union_eq_of_unionRel (hR : LTheory.UnionRel A.cz N) {B : LTheory.SymPoincare A.cz.inv N}
    (hB : ∀ r, CZ.bdd A (B.C.X r)) (X L : LTheory.PairOn B) (X' L' : LTheory.PairOn B.neg)
    (hX : ∀ r, CZ.negHalf A (X.D.X r)) (hL : ∀ r, CZ.negHalf A (L.D.X r))
    (hX' : ∀ r, CZ.posHalf A (X'.D.X r)) (hL' : ∀ r, CZ.posHalf A (L'.D.X r)) :
    LTheory.Lconc.cls (X.union X') = LTheory.Lconc.cls (L.union L') := by
  have h₁ := hR X.toPair L.toPair X'.toPair rfl rfl rfl
  have v₁ : LTheory.Lconc.cls (LTheory.SymPair.union X.toPair L.toPair.neg rfl) = 0 :=
    cls_union_eq_zero_of_negHalf X.toPair L.toPair.neg rfl hX hL (fun r ↦ (hB r).2)
  have h₂ := hR X'.toPair.neg L.toPair X'.toPair (bdd_neg_neg B) rfl (bdd_neg_neg B)
  have v₂ : LTheory.Lconc.cls (LTheory.SymPair.union X'.toPair.neg X'.toPair (bdd_neg_neg B)) = 0 :=
    cls_union_eq_zero_of_posHalf X'.toPair.neg X'.toPair _ hX' hX' (fun r ↦ (hB r).1)
  have h₃ := hR L'.toPair.neg L.toPair L'.toPair (bdd_neg_neg B) rfl (bdd_neg_neg B)
  have v₃ : LTheory.Lconc.cls (LTheory.SymPair.union L'.toPair.neg L'.toPair (bdd_neg_neg B)) = 0 :=
    cls_union_eq_zero_of_posHalf L'.toPair.neg L'.toPair _ hL' hL' (fun r ↦ (hB r).1)
  have h₄ := hR X'.toPair.neg L'.toPair.neg L.toPair.neg (bdd_neg_neg B) (bdd_neg_neg B) rfl
  have v₄ : LTheory.Lconc.cls (LTheory.SymPair.union X'.toPair.neg L'.toPair.neg.neg rfl) = 0 :=
    cls_union_eq_zero_of_posHalf X'.toPair.neg L'.toPair.neg.neg rfl hX' hL' (fun r ↦ (hB r).1)
  change LTheory.Lconc.cls (LTheory.SymPair.union X.toPair X'.toPair rfl) =
    LTheory.Lconc.cls (LTheory.SymPair.union L.toPair L'.toPair rfl)
  rw [v₁] at h₁
  rw [v₂] at h₂
  rw [v₃] at h₃
  rw [v₄] at h₄
  have e₁ := sub_eq_zero.mp h₁
  have e₄ := sub_eq_zero.mp h₄
  rw [zero_sub] at h₂ h₃
  rw [e₄, ← h₃] at h₂
  rw [e₁]
  exact neg_injective h₂

end UnionRelChain

namespace CZ

variable {A : LTheory.InvCat} {N : ℤ}

theorem exists_cutData_sec (hN : 0 ≤ N) (P : LTheory.SymPoincare A.cz.inv (N + 1)) (hp : P.p = 𝟙 _) :
    ∃ D : CutData P, Nonempty D.Sec := by
  obtain ⟨ψ, -, ⟨H⟩, -⟩ := P.poincare
  obtain ⟨b₁, hb₁⟩ := exists_bound_family (X := fun r ↦ P.C.X r) (Y := fun r ↦ P.C.X (r - 1))
    (fun r ↦ P.C.d r (r - 1)) (Finset.Icc 1 (N + 1)) fun r hr ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr
      rcases hr with hr | hr
      · exact (isZero_X_of_p_eq_id hp (by omega)).eq_of_tgt _ _
      · exact (isZero_X_of_p_eq_id hp (by omega)).eq_of_src _ _
  obtain ⟨b₂, hb₂⟩ := exists_bound_family
    (X := fun r ↦ (Compression.dualComplex A.cz.inv (N + 1) P.C).X r) (Y := fun r ↦ P.C.X r)
    (fun r ↦ P.φ.f r) (Finset.Icc 0 (N + 1)) fun r hr ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr
      exact (isZero_X_of_p_eq_id hp (by omega)).eq_of_tgt _ _
  obtain ⟨b₃, hb₃⟩ := exists_propLE (ψ.f 0)
  obtain ⟨b₄, hb₄⟩ := exists_propLE (H.hom 0 1)
  set b := b₁ + b₂ + b₃ + b₄ with hb
  let D : CutData P :=
    { b := b
      t := fun r ↦ r * b
      hd := fun r ↦ (hb₁ r).mono (by omega)
      hφ := fun r ↦ (hb₂ r).mono (by omega)
      ht := fun r ↦ le_of_eq (by ring)
      hp := fun r ↦ Or.inl (by rw [hp, id_f]) }
  let S : D.Sec :=
    { ψ := ψ
      H := H
      hψ := hb₃.mono (show b₃ ≤ b by omega)
      hH := hb₄.mono (show b₄ ≤ b by omega)
      ht := by
        change 0 * (b : ℤ) + b ≤ (N + 1 - 0) * b
        nlinarith [(Nat.cast_nonneg b : (0 : ℤ) ≤ b)] }
  exact ⟨D, ⟨S⟩⟩

theorem nonempty_window_isometry (Q : LTheory.SymPoincare A.czBdd.inv N) :
    Nonempty ((Q.map (A.cz.subIncl (CZ.bdd A))).HomotopyIsometry
      ((Q.map (Window.sumF A)).map (CZ.atZero A))) := by
  let e := Window.sumOfBaseIso A
  have hι : ∀ X, e.iso.inv.app X ≫ A.czBdd.inv.star (e.iso.inv.app X) = 𝟙 _ :=
    fun X ↦ by erw [e.star_inv]; exact e.iso.inv_hom_id_app X
  have hr : ∀ i, (LTheory.retractIdem e.iso.inv Q).f i = 𝟙 _ := fun i ↦ by
    change A.czBdd.inv.star (e.iso.inv.app (Q.C.X i)) ≫ e.iso.inv.app (Q.C.X i) = 𝟙 _
    erw [e.star_inv]
    exact e.iso.hom_inv_id_app _
  have hcut : (Q.map (Window.sumF A ≫ Window.ofBase A)).p ≫ LTheory.retractIdem e.iso.inv Q =
      (Q.map (Window.sumF A ≫ Window.ofBase A)).p := by
    ext i
    rw [comp_f, hr, comp_id]
  have e₁ := ((Q.map (Window.sumF A ≫ Window.ofBase A)).cutIsometry
    (isReducing_retractIdem Q hι) hcut).trans (LTheory.retractIsometry Q hι)
  exact ⟨e₁.symm.map (A.cz.subIncl (CZ.bdd A))⟩

end CZ

protected def HalfLineSplit (A : LTheory.InvCat) (N : ℤ) : Prop :=
  ∀ Q : LTheory.SymPoincare A.inv N, Q.p = 𝟙 _ →
    ∃ (Y : LTheory.PairOn (Q.map (CZ.atZero A))) (Z : LTheory.PairOn (Q.map (CZ.atZero A)).neg),
      (∀ r, CZ.negHalf A (Y.D.X r)) ∧ (∀ r, CZ.posHalf A (Z.D.X r)) ∧
      (LTheory.Lconc.cls (Y.union Z) = LTheory.Lconc.tensorLine A N (LTheory.Lconc.cls Q) ∨
        LTheory.Lconc.cls (Y.union Z) = -LTheory.Lconc.tensorLine A N (LTheory.Lconc.cls Q))

protected def HalfLineSplitKar (A : LTheory.InvCat) (N : ℤ) : Prop :=
  ∀ Q : LTheory.SymPoincare A.inv N,
    ∃ (Y : LTheory.PairOn (Q.map (CZ.atZero A))) (Z : LTheory.PairOn (Q.map (CZ.atZero A)).neg),
      (∀ r, CZ.negHalf A (Y.D.X r)) ∧ (∀ r, CZ.posHalf A (Z.D.X r)) ∧
      (LTheory.Lconc.cls (Y.union Z) = LTheory.Lconc.tensorLine A N (LTheory.Lconc.cls Q) ∨
        LTheory.Lconc.cls (Y.union Z) = -LTheory.Lconc.tensorLine A N (LTheory.Lconc.cls Q))

private def LineCutIso (A : LTheory.InvCat) (N : ℤ) : Prop :=
  ∀ Q : LTheory.SymPoincare A.inv N, Q.p = 𝟙 _ →
    ∃ (L₁ L₂ : LTheory.SymPair A.cz.inv N) (h : L₂.bd = L₁.bd.neg),
      (∀ r, CZ.negHalf A (L₁.D.X r)) ∧ (∀ r, CZ.posHalf A (L₂.D.X r)) ∧
      Nonempty (L₁.bd.HomotopyIsometry (Q.map (CZ.atZero A))) ∧
      (LTheory.Lconc.cls (LTheory.SymPair.union L₁ L₂ h) = LTheory.Lconc.tensorLine A N (LTheory.Lconc.cls Q) ∨
        LTheory.Lconc.cls (LTheory.SymPair.union L₁ L₂ h) = -LTheory.Lconc.tensorLine A N (LTheory.Lconc.cls Q))

theorem LineCutIso.halfLineSplit {A : LTheory.InvCat} {N : ℤ} (h : LineCutIso A N) :
    LTheory.HalfLineSplit A N := by
  intro Q hQ
  obtain ⟨L₁, L₂, hb, h₁, h₂, ⟨e⟩, hc⟩ := h Q hQ
  obtain ⟨eU⟩ := nonempty_union_retargetIso e L₁.toPairOn (hb ▸ L₂.toPairOn)
  refine ⟨L₁.toPairOn.retargetIso e, (hb ▸ L₂.toPairOn).retargetIsoNeg e, h₁, fun r ↦ ?_, ?_⟩
  · change CZ.posHalf A ((hb ▸ L₂.toPairOn).D.X r)
    rw [CZ.PairOn.cast_D]
    exact h₂ r
  · rw [LTheory.Lconc.cls_eq_of_isometry eU]
    exact hc

namespace CZ

variable {A : LTheory.InvCat} {N : ℤ}

lemma bdd_atZero_X (Q : LTheory.SymPoincare A.inv N) (r : ℤ) : CZ.bdd A ((Q.map (CZ.atZero A)).C.X r) :=
  ((Q.map (Window.ofBase A)).C.X r).property

theorem cls_mem_range_tensorLine (hR : LTheory.UnionRel A.cz N) (hL : LTheory.HalfLineSplit A N)
    (hfree : ∀ Q : LTheory.SymPoincare A.inv N, ∃ Q' : LTheory.SymPoincare A.inv N, Q'.p = 𝟙 _ ∧
      Nonempty (Q.HomotopyIsometry Q'))
    (hN : 0 ≤ N) (P : LTheory.SymPoincare A.cz.inv (N + 1)) (hp : P.p = 𝟙 _) :
    LTheory.Lconc.cls P ∈ Set.range (LTheory.Lconc.tensorLine A N) := by
  obtain ⟨D, ⟨S⟩⟩ := exists_cutData_sec hN P hp
  obtain ⟨Qw, ⟨ew⟩⟩ := CutData.exists_lowerPair_window S hp hN
  obtain ⟨e₁⟩ := nonempty_window_isometry Qw
  obtain ⟨Q, hQ, ⟨e₂⟩⟩ := hfree (Qw.map (Window.sumF A))
  let e : (CutData.cutBd S hp hN).HomotopyIsometry (Q.map (CZ.atZero A)) :=
    ew.trans (e₁.trans (e₂.map (CZ.atZero A)))
  obtain ⟨Y, Z, hY, hZ, hYZ⟩ := hL Q hQ
  have hU := cls_union_eq_of_unionRel hR (bdd_atZero_X Q)
    ((CutData.lowerPair S hp hN).toPairOn.retargetIso e) Y
    ((CutData.upperOn S hp hN).retargetIsoNeg e) Z
    (CutData.lowerPair_D_negHalf S hp hN) hY (D.subC_posHalf) hZ
  obtain ⟨eU⟩ := nonempty_union_retargetIso e (CutData.lowerPair S hp hN).toPairOn
    (CutData.upperOn S hp hN)
  rw [LTheory.Lconc.cls_eq_of_isometry eU, show (CutData.lowerPair S hp hN).toPairOn.union
    (CutData.upperOn S hp hN) = CutData.cutUnion S hp hN from (CutData.cutUnion_eq S hp hN).symm,
    CutData.cls_cutUnion] at hU
  rcases Int.units_eq_one_or N.negOnePow with hε | hε <;> rw [hε] at hU <;>
    rcases hYZ with h | h <;> rw [h] at hU <;>
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, neg_inj] at hU
  all_goals first
    | exact ⟨LTheory.Lconc.cls Q, hU.symm⟩
    | (refine ⟨-LTheory.Lconc.cls Q, ?_⟩; rw [map_neg, ← hU, neg_neg])
    | (refine ⟨-LTheory.Lconc.cls Q, ?_⟩; rw [map_neg, hU, neg_neg])
    | (refine ⟨-LTheory.Lconc.cls Q, ?_⟩; rw [map_neg, ← hU])

theorem cls_mem_range_tensorLine_kar (hR : LTheory.UnionRel A.cz N) (hL : LTheory.HalfLineSplitKar A N)
    (hN : 0 ≤ N) (P : LTheory.SymPoincare A.cz.inv (N + 1)) (hp : P.p = 𝟙 _) :
    LTheory.Lconc.cls P ∈ Set.range (LTheory.Lconc.tensorLine A N) := by
  obtain ⟨D, ⟨S⟩⟩ := exists_cutData_sec hN P hp
  obtain ⟨Qw, ⟨ew⟩⟩ := CutData.exists_lowerPair_window S hp hN
  obtain ⟨e₁⟩ := nonempty_window_isometry Qw
  let Q := Qw.map (Window.sumF A)
  let e : (CutData.cutBd S hp hN).HomotopyIsometry (Q.map (CZ.atZero A)) := ew.trans e₁
  obtain ⟨Y, Z, hY, hZ, hYZ⟩ := hL Q
  have hU := cls_union_eq_of_unionRel hR (bdd_atZero_X Q)
    ((CutData.lowerPair S hp hN).toPairOn.retargetIso e) Y
    ((CutData.upperOn S hp hN).retargetIsoNeg e) Z
    (CutData.lowerPair_D_negHalf S hp hN) hY (D.subC_posHalf) hZ
  obtain ⟨eU⟩ := nonempty_union_retargetIso e (CutData.lowerPair S hp hN).toPairOn
    (CutData.upperOn S hp hN)
  rw [LTheory.Lconc.cls_eq_of_isometry eU, show (CutData.lowerPair S hp hN).toPairOn.union
    (CutData.upperOn S hp hN) = CutData.cutUnion S hp hN from (CutData.cutUnion_eq S hp hN).symm,
    CutData.cls_cutUnion] at hU
  rcases Int.units_eq_one_or N.negOnePow with hε | hε <;> rw [hε] at hU <;>
    rcases hYZ with h | h <;> rw [h] at hU <;>
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, neg_inj] at hU
  all_goals first
    | exact ⟨LTheory.Lconc.cls Q, hU.symm⟩
    | (refine ⟨-LTheory.Lconc.cls Q, ?_⟩; rw [map_neg, ← hU, neg_neg])
    | (refine ⟨-LTheory.Lconc.cls Q, ?_⟩; rw [map_neg, hU, neg_neg])
    | (refine ⟨-LTheory.Lconc.cls Q, ?_⟩; rw [map_neg, ← hU])

end CZ

section FreeId

open FreeLine

theorem SymPoincare.exists_p_eq_id {A : LTheory.InvCat} {M : ℤ} (P : LTheory.SymPoincare A.inv M)
    (h : ∀ r, 0 ≤ r → r ≤ M → P.p.f r = 𝟙 _) :
    ∃ P' : LTheory.SymPoincare A.inv M, P'.p = 𝟙 _ ∧ Nonempty (P.HomotopyIsometry P') := by
  refine ⟨P.transport (cutP_idem P.support P.p_idem) (supportedIn_cutP P.support)
    (FreeLine.cutEquiv P.support P.p_idem), ?_, ⟨P.transportIsometry _ _ _⟩⟩
  ext r : 1
  change (FreeLine.cutP P.support).f r = 𝟙 _
  by_cases hr : 0 ≤ r ∧ r ≤ M
  · rw [cutP_f, h r hr.1 hr.2, id_comp, cutOut_cutIn]
  · exact (isZero_cutX hr).eq_of_src _ _

end FreeId

theorem NegK.tensorLine_surjective {B : LTheory.InvCat} (hK : LTheory.NegK B) {k : ℕ} (hk : 1 ≤ k) {N : ℤ}
    (hN : 1 ≤ N) (hR : LTheory.UnionRel (B.czIter k).cz N) (hL : LTheory.HalfLineSplit (B.czIter k) N) :
    Function.Surjective (LTheory.Lconc.tensorLine (B.czIter k) N) := by
  intro x
  obtain ⟨P, hP, rfl⟩ := hK.exists_free_of_lconc (k := k + 1) (by omega) x
  obtain ⟨P', hP', ⟨e⟩⟩ := P.exists_p_eq_id hP
  rw [LTheory.Lconc.cls_eq_of_isometry e]
  refine CZ.cls_mem_range_tensorLine hR hL (fun Q ↦ ?_) (by omega) P' hP'
  obtain ⟨Q₁, ⟨e₁⟩, hQ₁⟩ := hK.exists_isometric_free hk hN Q
  obtain ⟨Q₂, hQ₂, ⟨e₂⟩⟩ := Q₁.exists_p_eq_id hQ₁
  exact ⟨Q₂, hQ₂, ⟨e₁.trans e₂⟩⟩

theorem NegK.tensorLine_surjective_of_lineCutIso {B : LTheory.InvCat} (hK : LTheory.NegK B) {k : ℕ} (hk : 1 ≤ k)
    {N : ℤ} (hN : 1 ≤ N) (hR : LTheory.UnionRel (B.czIter k).cz N) (hL : LineCutIso (B.czIter k) N) :
    Function.Surjective (LTheory.Lconc.tensorLine (B.czIter k) N) :=
  hK.tensorLine_surjective hk hN hR hL.halfLineSplit

theorem NegK.tensorLine_surjective_kar {B : LTheory.InvCat} (hK : LTheory.NegK B) (k : ℕ) {N : ℤ} (hN : 0 ≤ N)
    (hR : LTheory.UnionRel (B.czIter k).cz N) (hL : LTheory.HalfLineSplitKar (B.czIter k) N) :
    Function.Surjective (LTheory.Lconc.tensorLine (B.czIter k) N) := by
  intro x
  obtain ⟨P, hP, rfl⟩ := hK.exists_free_of_lconc (k := k + 1) (by omega) x
  obtain ⟨P', hP', ⟨e⟩⟩ := P.exists_p_eq_id hP
  rw [LTheory.Lconc.cls_eq_of_isometry e]
  exact CZ.cls_mem_range_tensorLine_kar hR hL hN P' hP'

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ (A : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.InvCat) (N : ℤ), OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.HalfLineSplitKar A N

def H2 : Prop := (∀ (A : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.InvCat) (N : ℤ), OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.HalfLineSplitKar A N) → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.NegKAll → (∀ (A : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.InvCat) (N : ℤ), OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.UnionRel A N) → Nonempty OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.LowerLTheory

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1.H2 := fun h1 h2 hK hU ↦ h2 h1 hK hU

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1_H2_R1
