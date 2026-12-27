import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.LTheory.Model.CutInjQuot
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

universe v u

section Block

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
  [HasFiniteBiproducts V] {J : Compression.StrictInvolution V} {N : ℤ}
  {B : LTheory.SymPoincare J N} (X : LTheory.PairOn B) (Y : LTheory.PairOn B.neg)

def unionπX (r : ℤ) : (Glue.U (LTheory.σU B) X Y).X r ⟶ X.D.X r :=
  sndX (Glue.u (LTheory.σU B) X Y) r ≫ (LTheory.sumFst (Glue.bS X Y)).f r

lemma ιW_f_unionπX (r : ℤ) : (Glue.ιW (LTheory.σU B) X Y).f r ≫ unionπX X Y r = 𝟙 _ := by
  simp [unionπX, Glue.ιW]

lemma ιW_f_unionπX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} X) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} (HSFormal.LTheory.σU.{_lu0, _lu1} B) X Y) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.unionπX.{_lu0, _lu1} X Y r) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.ιW_f_unionπX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ιY_f_unionπX (r : ℤ) : (Glue.ιY (LTheory.σU B) X Y).f r ≫ unionπX X Y r = 0 := by
  simp [unionπX, Glue.ιY]

@[simp]
lemma K'_hom_unionπX (i k : ℤ) : (Glue.K' (LTheory.σU B) X Y).hom i k ≫ unionπX X Y k = 0 := by
  by_cases h : (ComplexShape.down ℤ).Rel k i
  · rw [Glue.K'_hom, inrCompHomotopy_hom _ _ _ _ h]
    simp [unionπX]
  · rw [Glue.K'_hom, (inrCompHomotopy _ _).zero _ _ h, zero_comp]

@[simp]
lemma star_unionπX_star_K'_hom (i k : ℤ) :
    J.star (unionπX X Y k) ≫ J.star ((Glue.K' (LTheory.σU B) X Y).hom i k) = 0 := by
  rw [← J.star_comp, K'_hom_unionπX, J.star_zero]

@[simp] lemma star_unionπX_star_K'_hom_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (i k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HSFormal.LTheory.unionπX.{_lu0, _lu1} X Y k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.K'.{_lu0, _lu1} (HSFormal.LTheory.σU.{_lu0, _lu1} B) X Y) i k)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_unionπX_star_K'_hom.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma block_G (i k : ℤ) :
    J.star (unionπX X Y (N - i)) ≫ (Glue.G (LTheory.σU B) X Y).hom i k ≫ unionπX X Y k = 0 := by
  simp [Glue.G, LTheory.conjHomotopy]

lemma block_HW (i k : ℤ) : J.star (unionπX X Y (N - i)) ≫ (Glue.HW (LTheory.σU B) X Y).hom i k ≫
    unionπX X Y k = X.δφ.hom i k := by
  simp only [Glue.HW, Homotopy.compLeft_hom, Homotopy.compRight_hom, dualHom_f, assoc,
    ιW_f_unionπX, comp_id]
  rw [← assoc, ← J.star_comp, ιW_f_unionπX]
  erw [J.star_id, id_comp]

lemma block_HY (i k : ℤ) : J.star (unionπX X Y (N - i)) ≫ (Glue.HY (LTheory.σU B) X Y).hom i k ≫
    unionπX X Y k = 0 := by
  simp [Glue.HY, ιY_f_unionπX]

lemma block_Hns (i k : ℤ) : J.star (unionπX X Y (N - i)) ≫ (Glue.Hns (LTheory.σU B) X Y).hom i k ≫
    unionπX X Y k = X.δφ.hom i k := by
  rw [Glue.Hns_hom]
  simp only [add_comp, comp_add, block_HW, block_HY, block_G, add_zero]

end Block

section BlockFam

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}
  {C D : ChainComplex V ℤ}

def blockFam (π : ∀ k, C.X k ⟶ D.X k) (h : ∀ i k, (Compression.dualComplex J N C).X i ⟶ C.X k) :
    ∀ i k, (Compression.dualComplex J N D).X i ⟶ D.X k :=
  fun i k ↦ J.star (π (N - i)) ≫ h i k ≫ π k

lemma fam_eqToHom (π : ∀ k, C.X k ⟶ D.X k) {a b : ℤ} (h : a = b) :
    π a ≫ eqToHom (congrArg D.X h) = eqToHom (congrArg C.X h) ≫ π b := by
  subst h; simp

lemma blockFam_transpose (π : ∀ k, C.X k ⟶ D.X k) (h : ∀ i k, (Compression.dualComplex J N C).X i ⟶ C.X k) :
    blockFam π (LTheory.transposeHomFamily J N h) = LTheory.transposeHomFamily J N (blockFam π h) := by
  funext i k
  simp only [blockFam, LTheory.transposeHomFamily, bidual_hom_f, Linear.comp_units_smul,
    Linear.units_smul_comp, J.star_comp, J.star_star, assoc]
  rw [fam_eqToHom π (sub_sub_cancel N k)]

lemma blockFam_smul_add [Linear ℚ V] (π : ∀ k, C.X k ⟶ D.X k) (q : ℚ)
    (h h' : ∀ i k, (Compression.dualComplex J N C).X i ⟶ C.X k) :
    blockFam π (q • (h + h')) = q • (blockFam π h + blockFam π h') := by
  funext i k
  simp [blockFam, comp_add, add_comp, Linear.comp_smul, Linear.smul_comp, smul_add]

lemma star_fam_XIsoOfEq (π : ∀ k, C.X k ⟶ D.X k) {a b : ℤ} (h : a = b) :
    J.star (π a) ≫ (C.XIsoOfEq h).hom = (D.XIsoOfEq h).hom ≫ J.star (π b) := by
  subst h; simp

end BlockFam

section Block2

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
  [HasFiniteBiproducts V] {J : Compression.StrictInvolution V} {N : ℤ}
  {B : LTheory.SymPoincare J N} (X : LTheory.PairOn B) (Y : LTheory.PairOn B.neg)

section Linear

variable [Linear ℚ V]

lemma blockFam_δφZ : blockFam (J := J) (N := N) (C := Glue.U (LTheory.σU B) X Y) (unionπX X Y)
    (Glue.δφZ (LTheory.σU B) X Y).hom = X.δφ.hom := by
  have e₁ : blockFam (J := J) (N := N) (C := Glue.U (LTheory.σU B) X Y) (unionπX X Y)
      (Glue.Hns (LTheory.σU B) X Y).hom = X.δφ.hom := by
    funext i k; exact block_Hns X Y i k
  have e₂ : LTheory.transposeHomFamily J N X.δφ.hom = X.δφ.hom := by
    have h := X.symm
    rwa [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at h
  rw [Glue.δφZ, symmHomotopy_hom, blockFam_smul_add, blockFam_transpose, e₁, e₂, ← two_smul ℚ,
    smul_smul]
  norm_num

lemma block_δφZ (i k : ℤ) : J.star (unionπX X Y (N - i)) ≫ (Glue.δφZ (LTheory.σU B) X Y).hom i k ≫
    unionπX X Y k = X.δφ.hom i k :=
  congrFun (congrFun (blockFam_δφZ X Y) i) k

lemma block_union_φ (r : ℤ) : J.star (unionπX X Y (N + 1 - r)) ≫ (X.union Y).φ.f r ≫
    unionπX X Y r = LTheory.relTop X.δφ r := by
  erw [union_φ_f, LTheory.relTop, LTheory.relTop, assoc, ← assoc (J.star _),
    star_fam_XIsoOfEq (C := Glue.U (LTheory.σU B) X Y) (unionπX X Y), assoc, block_δφZ]

end Linear

lemma ιW_f_pU_f (r : ℤ) : (Glue.ιW (LTheory.σU B) X Y).f r ≫ (Glue.pU (LTheory.σU B) X Y).f r =
    X.pD.f r ≫ (Glue.ιW (LTheory.σU B) X Y).f r := by
  rw [← comp_f, Glue.ιW_pU, comp_f]

lemma pU_f_unionπX (r : ℤ) :
    (Glue.pU (LTheory.σU B) X Y).f r ≫ unionπX X Y r = unionπX X Y r ≫ X.pD.f r := by
  simp [unionπX, Glue.pS]

lemma pU_f_unionπX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} X) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.pU.{_lu0, _lu1} (HSFormal.LTheory.σU.{_lu0, _lu1} B) X Y) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.unionπX.{_lu0, _lu1} X Y r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.unionπX.{_lu0, _lu1} X Y r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} X) r) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.pU_f_unionπX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma pU_f_decomp (r : ℤ) : (Glue.pU (LTheory.σU B) X Y).f r =
    (fstX (Glue.u (LTheory.σU B) X Y) r (r - 1) (by simp) ≫
        (B.p.f (r - 1) ≫ inlX (Glue.u (LTheory.σU B) X Y) (r - 1) r (by simp)) :
          (Glue.U (LTheory.σU B) X Y).X r ⟶ (Glue.U (LTheory.σU B) X Y).X r) +
      unionπX X Y r ≫ X.pD.f r ≫ (Glue.ιW (LTheory.σU B) X Y).f r +
      ((sndX (Glue.u (LTheory.σU B) X Y) r ≫ (LTheory.sumSnd (Glue.bS X Y)).f r) ≫
        (Y.pD.f r ≫ (Glue.ιY (LTheory.σU B) X Y).f r) :
          (Glue.U (LTheory.σU B) X Y).X r ⟶ (Glue.U (LTheory.σU B) X Y).X r) := by
  conv_lhs => rw [← id_comp ((Glue.pU (LTheory.σU B) X Y).f r),
    LTheory.cone.id_X (Glue.u (LTheory.σU B) X Y) r (r - 1) (by simp)]
  simp only [add_comp, assoc, inlX_coneMap_f, inrX_coneMap_f, unionπX, Glue.ιW, Glue.ιY,
    Glue.pS, comp_f, add_f_apply, sumFst_f, sumSnd_f, sumInl_f, sumInr_f, inr_f, comp_add]
  abel

end Block2

namespace CZ

variable {A : LTheory.InvCat}

abbrev low (X : A.cz) : HSFormal.Splitting X := CZ.cut X (fun v ↦ v < 0)

lemma factorsThrough_idem_cross {X Y : A.cz} (f : X ⟶ Y) :
    LTheory.FactorsThrough (CZ.bdd A) ((low X).idem ≫ f ≫ (𝟙 Y - (low Y).idem)) := by
  obtain ⟨b, hb⟩ := f.2
  refine factorsThrough_bdd_of_rows _ 0 b fun w v h ↦ ?_
  rw [cut_idem, cut_idem, comp_sub, comp_sub, comp_id, sub_apply, diag_comp_apply,
    diag_comp_apply, comp_diag_apply]
  by_cases hv : v < 0
  · by_cases hw : w < 0
    · simp [hv, hw]
    · rw [hb w v (by rw [lt_abs]; omega)]; simp
  · simp [hv]

lemma factorsThrough_low_cross {X Y : A.cz} (f : X ⟶ Y) :
    LTheory.FactorsThrough (CZ.bdd A) ((low X).ιE ≫ f ≫ (low Y).πU) := by
  have e : (low X).ιE ≫ f ≫ (low Y).πU =
      (low X).ιE ≫ ((low X).idem ≫ f ≫ (𝟙 Y - (low Y).idem)) ≫ (low Y).πU := by
    have t : 𝟙 Y - (low Y).idem = (low Y).πU ≫ (low Y).ιU := by
      rw [HSFormal.Splitting.idem, ← (low Y).total]; abel
    rw [t, HSFormal.Splitting.idem]
    simp only [assoc, HSFormal.Splitting.ιU_πU, comp_id]
    rw [← assoc (low X).ιE (low X).πE, (low X).ιE_πE, id_comp]
  rw [e, ← assoc]
  exact ((factorsThrough_idem_cross f).comp_left _).comp_right _

lemma low_E_bdd_of_posHalf {X : A.cz} (hX : CZ.posHalf A X) : CZ.bdd A (low X).E := by
  obtain ⟨c, hc⟩ := hX
  refine bdd_iff.2 ⟨c, -1, fun v hv ↦ ?_⟩
  rcases hv with hv | hv
  · have h0 : IsZero (X.obj v) := hc v hv
    change IsZero (if v < 0 then CZ.splitE (X.obj v) else CZ.splitU (X.obj v)).E
    split_ifs
    · exact h0
    · exact isZero_zero _
  · exact isZero_cut_E X _ (by omega)

lemma low_E_bdd_of_bdd {X : A.cz} (hX : CZ.bdd A X) : CZ.bdd A (low X).E :=
  low_E_bdd_of_posHalf hX.1

lemma low_U_bdd_of_negHalf {X : A.cz} (hX : CZ.negHalf A X) : CZ.bdd A (low X).U := by
  obtain ⟨c, hc⟩ := hX
  refine bdd_iff.2 ⟨0, c, fun v hv ↦ ?_⟩
  change IsZero (if v < 0 then CZ.splitE (X.obj v) else CZ.splitU (X.obj v)).U
  split_ifs with h
  · exact isZero_zero _
  · rcases hv with hv | hv
    · omega
    · exact hc v hv

variable (A) in

abbrev bddF : LTheory.KaroubiFiltration A.cz := CZ.bddFiltration A

abbrev pr {X Y : A.cz} (f : X ⟶ Y) := (bddF A).proj.F.map f

lemma pr_comp {X Y Z : A.cz} (f : X ⟶ Y) (g : Y ⟶ Z) : pr (f ≫ g) = pr f ≫ pr g :=
  (bddF A).proj.F.map_comp f g

lemma pr_eq_iff {X Y : A.cz} (f g : X ⟶ Y) : pr f = pr g ↔ LTheory.FactorsThrough (CZ.bdd A) (f - g) :=
  (bddF A).proj_map_eq_iff f g

lemma pr_eq_zero {X Y : A.cz} {f : X ⟶ Y} (h : LTheory.FactorsThrough (CZ.bdd A) f) : pr f = 0 := by
  rw [← (bddF A).proj.F.map_zero, pr_eq_iff, sub_zero]
  exact h

lemma proj_πE_ιE_of_negHalf {X : A.cz} (hX : CZ.negHalf A X) :
    pr ((low X).πE ≫ (low X).ιE) = 𝟙 _ := by
  rw [← (bddF A).proj.F.map_id, pr_eq_iff]
  have e : (low X).πE ≫ (low X).ιE - 𝟙 X = -((low X).πU ≫ (low X).ιU) := by
    rw [← (low X).total]; abel
  rw [e]
  exact (LTheory.FactorsThrough.of_mem (low_U_bdd_of_negHalf hX) _ _).neg

abbrev lowGermF : A.cz ⥤ (bddF A).quot where
  obj X := (bddF A).proj.F.obj (low X).E
  map {X Y} f := pr ((low X).ιE ≫ f ≫ (low Y).πE)
  map_id X := by
    rw [id_comp, (low X).ιE_πE]
    exact (bddF A).proj.F.map_id _
  map_comp {X Y Z} f g := by
    rw [← Functor.map_comp, pr_eq_iff]
    have e : (low X).ιE ≫ (f ≫ g) ≫ (low Z).πE -
        ((low X).ιE ≫ f ≫ (low Y).πE) ≫ (low Y).ιE ≫ g ≫ (low Z).πE =
        ((low X).ιE ≫ f ≫ (low Y).πU) ≫ (low Y).ιU ≫ g ≫ (low Z).πE := by
      have t := (low Y).total
      calc _ = (low X).ιE ≫ f ≫ ((low Y).πE ≫ (low Y).ιE + (low Y).πU ≫ (low Y).ιU) ≫ g ≫
            (low Z).πE - ((low X).ιE ≫ f ≫ (low Y).πE) ≫ (low Y).ιE ≫ g ≫ (low Z).πE := by
              rw [t, id_comp, assoc]
        _ = _ := by simp only [add_comp, comp_add, assoc]; abel
    rw [e]
    exact (factorsThrough_low_cross f).comp_right _

@[simp] lemma lowGermF_map : ∀ {A : HSFormal.LTheory.InvCat} {X Y : A.cz.carrier} (f : X ⟶ Y), HSFormal.LTheory.CZ.lowGermF.map f = HSFormal.LTheory.CZ.pr (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.low X).ιE (CategoryTheory.CategoryStruct.comp f (HSFormal.LTheory.CZ.low Y).πE)) := by intros; rfl
@[simp] lemma lowGermF_obj : ∀ {A : HSFormal.LTheory.InvCat} (X : A.cz.carrier), HSFormal.LTheory.CZ.lowGermF.obj X = (HSFormal.LTheory.CZ.bddF A).proj.F.obj (HSFormal.LTheory.CZ.low X).E := by intros; rfl
instance : (lowGermF (A := A)).Additive where
  map_add {X Y f g} := by
    simp only [lowGermF_map, add_comp, comp_add, Functor.map_add]

variable (A) in

abbrev lowGerm : A.cz ⟶ (bddF A).quot where
  F := lowGermF
  map_star {X Y} f := by
    change pr _ = (LTheory.quotInvolution A.cz.inv (CZ.bdd A)).star (pr _)
    erw [quotInvolution_star_map]
    congr 1
    rw [A.cz.inv.star_comp, A.cz.inv.star_comp, star_cut_ιE, star_cut_πE, assoc]

lemma lowGerm_map {X Y : A.cz} (f : X ⟶ Y) :
    (lowGerm A).F.map f = pr ((low X).ιE ≫ f ≫ (low Y).πE) := rfl

lemma lowGerm_obj (X : A.cz) : (lowGerm A).F.obj X = (bddF A).proj.F.obj (low X).E := rfl

lemma isZero_lowGerm_obj_of_bdd {X : A.cz} (hX : CZ.bdd A X) : IsZero ((lowGerm A).F.obj X) :=
  (bddF A).isZero_proj_obj (low_E_bdd_of_bdd hX)

lemma isZero_lowGerm_obj_of_posHalf {X : A.cz} (hX : CZ.posHalf A X) :
    IsZero ((lowGerm A).F.obj X) :=
  (bddF A).isZero_proj_obj (low_E_bdd_of_posHalf hX)

lemma lowGerm_map_comp_eq_zero {X Y Z : A.cz} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : IsZero ((lowGerm A).F.obj Y)) : (lowGerm A).F.map (f ≫ g) = 0 := by
  rw [Functor.map_comp, h.eq_of_src ((lowGerm A).F.map g) 0, comp_zero]

lemma pr_ιE_πE (X : A.cz) : pr (low X).ιE ≫ pr (low X).πE = 𝟙 _ := by
  rw [← Functor.map_comp, (low X).ιE_πE]; exact (bddF A).proj.F.map_id _

lemma pr_ιE_πE_assoc : ∀ {A : HSFormal.LTheory.InvCat} (X : A.cz.carrier) {Z : (HSFormal.LTheory.CZ.bddF A).quot.carrier} (h : (HSFormal.LTheory.CZ.bddF A).proj.F.obj (HSFormal.LTheory.CZ.low X).E ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.pr (HSFormal.LTheory.CZ.low X).ιE) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.pr (HSFormal.LTheory.CZ.low X).πE) h) = h := by
  intro _p0 _p1 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.pr_ιE_πE _p0 _p1) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma pr_πE_ιE {X : A.cz} (hX : CZ.negHalf A X) : pr (low X).πE ≫ pr (low X).ιE = 𝟙 _ := by
  rw [← Functor.map_comp]; exact proj_πE_ιE_of_negHalf hX

lemma pr_πE_ιE_assoc : ∀ {A : HSFormal.LTheory.InvCat} {X : A.cz.carrier}, HSFormal.LTheory.CZ.negHalf A X → ∀ {Z : (HSFormal.LTheory.CZ.bddF A).quot.carrier} (h : (HSFormal.LTheory.CZ.bddF A).proj.F.obj X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.pr (HSFormal.LTheory.CZ.low X).πE) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.pr (HSFormal.LTheory.CZ.low X).ιE) h) = h := by
  intro _p0 _p1 _p2 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.pr_πE_ιE _p0 _p1 _p2) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma lowGerm_map_pr_ιE {X Y : A.cz} (hY : CZ.negHalf A Y) (f : X ⟶ Y) :
    (lowGerm A).F.map f ≫ pr (low Y).ιE = pr (low X).ιE ≫ pr f := by
  rw [lowGerm_map, pr_comp, pr_comp, assoc, assoc, pr_πE_ιE hY, comp_id]

lemma lowGerm_map_pr_ιE_assoc : ∀ {A : HSFormal.LTheory.InvCat} {X Y : A.cz.carrier}, HSFormal.LTheory.CZ.negHalf A Y → ∀ (f : X ⟶ Y) {Z : (HSFormal.LTheory.CZ.bddF A).quot.carrier} (h : (HSFormal.LTheory.CZ.bddF A).proj.F.obj Y ⟶ Z), CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.CZ.lowGerm A).F.map f) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.pr (HSFormal.LTheory.CZ.low Y).ιE) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.pr (HSFormal.LTheory.CZ.low X).ιE) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.pr f) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.lowGerm_map_pr_ιE _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma pr_πE_lowGerm_map {X Y : A.cz} (hX : CZ.negHalf A X) (f : X ⟶ Y) :
    pr (low X).πE ≫ (lowGerm A).F.map f = pr f ≫ pr (low Y).πE := by
  rw [lowGerm_map, pr_comp, pr_comp, pr_πE_ιE_assoc hX]

lemma pr_πE_lowGerm_map_assoc : ∀ {A : HSFormal.LTheory.InvCat} {X Y : A.cz.carrier}, HSFormal.LTheory.CZ.negHalf A X → ∀ (f : X ⟶ Y) {Z : (HSFormal.LTheory.CZ.bddF A).quot.carrier} (h : (HSFormal.LTheory.CZ.lowGerm A).F.obj Y ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.pr (HSFormal.LTheory.CZ.low X).πE) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.CZ.lowGerm A).F.map f) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.pr f) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.pr (HSFormal.LTheory.CZ.low Y).πE) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.pr_πE_lowGerm_map _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_pr {X Y : A.cz} (f : X ⟶ Y) : (bddF A).quot.inv.star (pr f) = pr (A.cz.inv.star f) :=
  ((bddF A).proj.map_star f).symm

section NegGerm

variable {N : ℤ} (Z : LTheory.SymPair A.cz.inv N) (hU : ∀ r, CZ.bdd A (Z.bd.C.X r))
  (hD : ∀ r, CZ.negHalf A (Z.D.X r))

def negGermι : (lowGerm A).mapC Z.D ⟶ (bddF A).proj.mapC Z.D where
  f r := pr (low (Z.D.X r)).ιE
  comm' r r' _ := by
    change pr (low (Z.D.X r)).ιE ≫ pr (Z.D.d r r') =
      (lowGerm A).F.map (Z.D.d r r') ≫ pr (low (Z.D.X r')).ιE
    rw [lowGerm_map_pr_ιE (hD r')]

def negGermπ : (bddF A).proj.mapC Z.D ⟶ (lowGerm A).mapC Z.D where
  f r := pr (low (Z.D.X r)).πE
  comm' r r' _ := by
    change pr (low (Z.D.X r)).πE ≫ (lowGerm A).F.map (Z.D.d r r') =
      pr (Z.D.d r r') ≫ pr (low (Z.D.X r')).πE
    rw [pr_πE_lowGerm_map (hD r)]

lemma negGermι_f (r : ℤ) : (negGermι Z hD).f r = pr (low (Z.D.X r)).ιE := rfl

lemma negGermπ_f (r : ℤ) : (negGermπ Z hD).f r = pr (low (Z.D.X r)).πE := rfl

def negGermIso : (Z.toClosed (lowGerm A) fun r ↦ isZero_lowGerm_obj_of_bdd (hU r)).HomotopyIsometry
    (Z.toQuot (bddF A) hU) where
  f := negGermι Z hD ≫ (bddF A).proj.mapH Z.pD
  g := negGermπ Z hD ≫ (lowGerm A).mapH Z.pD
  f_kar := by
    ext r
    change (lowGerm A).F.map (Z.pD.f r) ≫
        (pr (low (Z.D.X r)).ιE ≫ pr (Z.pD.f r)) ≫ pr (Z.pD.f r) =
      pr (low (Z.D.X r)).ιE ≫ pr (Z.pD.f r)
    simp only [assoc]
    rw [lowGerm_map_pr_ιE_assoc (hD r), ← Functor.map_comp, ← Functor.map_comp, ← comp_f,
      ← comp_f, Z.pD_idem, Z.pD_idem]
  g_kar := by
    ext r
    change pr (Z.pD.f r) ≫
        (pr (low (Z.D.X r)).πE ≫ (lowGerm A).F.map (Z.pD.f r)) ≫ (lowGerm A).F.map (Z.pD.f r) =
      pr (low (Z.D.X r)).πE ≫ (lowGerm A).F.map (Z.pD.f r)
    simp only [assoc]
    rw [← pr_πE_lowGerm_map_assoc (hD r), ← (lowGerm A).F.map_comp, ← (lowGerm A).F.map_comp, ← comp_f,
      ← comp_f, Z.pD_idem, Z.pD_idem]
  fg := Homotopy.ofEq (by
    ext r
    change (pr (low (Z.D.X r)).ιE ≫ pr (Z.pD.f r)) ≫
        (pr (low (Z.D.X r)).πE ≫ (lowGerm A).F.map (Z.pD.f r)) =
      (lowGerm A).F.map (Z.pD.f r)
    simp only [assoc]
    rw [← pr_πE_lowGerm_map_assoc (hD r), pr_ιE_πE_assoc, ← Functor.map_comp, ← comp_f,
      Z.pD_idem])
  gf := Homotopy.ofEq (by
    ext r
    change (pr (low (Z.D.X r)).πE ≫ (lowGerm A).F.map (Z.pD.f r)) ≫
        (pr (low (Z.D.X r)).ιE ≫ pr (Z.pD.f r)) =
      pr (Z.pD.f r)
    simp only [assoc]
    rw [lowGerm_map_pr_ιE_assoc (hD r), pr_πE_ιE_assoc (hD r), ← Functor.map_comp, ← comp_f,
      Z.pD_idem])
  conj := Homotopy.ofEq (by
    ext r
    rw [comp_f, comp_f, dualHom_f, LTheory.SymPair.toClosed_φ_f, LTheory.SymPair.toClosed_φ_f]
    change (bddF A).quot.inv.star (pr (low (Z.D.X (N + 1 - r))).ιE ≫ pr (Z.pD.f (N + 1 - r))) ≫
        (lowGerm A).F.map (Z.top r) ≫ (pr (low (Z.D.X r)).ιE ≫ pr (Z.pD.f r)) =
      pr (Z.top r)
    simp only [assoc, (bddF A).quot.inv.star_comp, star_pr]
    erw [star_cut_ιE]
    rw [lowGerm_map_pr_ιE_assoc (hD r), pr_πE_ιE_assoc (hD _), ← Functor.map_comp,
      ← Functor.map_comp]
    congr 1
    exact (LTheory.PairData.ofPairOn Z.toPairOn).star_pD_comp_relTop_assoc r _ |>.trans
      ((LTheory.PairData.ofPairOn Z.toPairOn).relTop_comp_pD r))

end NegGerm

section UnionGerm

variable {N : ℤ} {B : LTheory.SymPoincare A.cz.inv N} (X : LTheory.PairOn B) (Y : LTheory.PairOn B.neg)
  (hB : ∀ r, CZ.bdd A (B.C.X r)) (hY : ∀ r, CZ.posHalf A (Y.D.X r))

include hB in

def unionGermπ : (lowGerm A).mapC (X.union Y).C ⟶ (lowGerm A).mapC X.D where
  f r := (lowGerm A).F.map (unionπX X Y r)
  comm' r r' h := by
    change (lowGerm A).F.map (unionπX X Y r) ≫ (lowGerm A).F.map (X.D.d r r') =
      (lowGerm A).F.map ((X.union Y).C.d r r') ≫ (lowGerm A).F.map (unionπX X Y r')
    erw [← (lowGerm A).F.map_comp, ← (lowGerm A).F.map_comp]
    have e : (Glue.U (LTheory.σU B) X Y).d r r' ≫ unionπX X Y r' =
        (fstX (Glue.u (LTheory.σU B) X Y) r r' h ≫ ((Glue.u (LTheory.σU B) X Y).f r' ≫
          (LTheory.sumFst (Glue.bS X Y)).f r') : (Glue.U (LTheory.σU B) X Y).X r ⟶ X.D.X r') +
            unionπX X Y r ≫ X.D.d r r' := by
      simp only [homotopyCofiber_d, unionπX, d_sndX_assoc _ _ _ h, add_comp,
        assoc]
      rw [(LTheory.sumFst (Glue.bS X Y)).comm r r']
      simp
    erw [e, Functor.map_add,
      lowGerm_map_comp_eq_zero _ _ (isZero_lowGerm_obj_of_bdd (hB r')),
      zero_add]; rfl

lemma unionGermπ_f (r : ℤ) : (unionGermπ X Y hB).f r = (lowGerm A).F.map (unionπX X Y r) := rfl

include hY in

def unionGermIso : ((X.union Y).map (lowGerm A)).HomotopyIsometry
    (X.toPair.toClosed (lowGerm A) fun r ↦ isZero_lowGerm_obj_of_bdd (hB r)) where
  f := unionGermπ X Y hB ≫ (lowGerm A).mapH X.pD
  g := (lowGerm A).mapH (X.pD ≫ Glue.ιW (LTheory.σU B) X Y)
  f_kar := by
    ext r
    change (lowGerm A).F.map ((X.union Y).p.f r) ≫
        ((lowGerm A).F.map (unionπX X Y r) ≫ (lowGerm A).F.map (X.pD.f r)) ≫
          (lowGerm A).F.map (X.pD.f r) =
      (lowGerm A).F.map (unionπX X Y r) ≫ (lowGerm A).F.map (X.pD.f r)
    repeat erw [← (lowGerm A).F.map_comp]
    congr 1; erw [union_p, assoc (unionπX X Y r), pU_f_unionπX_assoc, X.pD_idem_f_assoc, X.pD_idem_f]; rfl
  g_kar := by
    ext r
    change (lowGerm A).F.map (X.pD.f r) ≫
        (lowGerm A).F.map (X.pD.f r ≫ (Glue.ιW (LTheory.σU B) X Y).f r) ≫
          (lowGerm A).F.map ((X.union Y).p.f r) =
      (lowGerm A).F.map (X.pD.f r ≫ (Glue.ιW (LTheory.σU B) X Y).f r)
    repeat erw [← (lowGerm A).F.map_comp]
    congr 1
    erw [union_p, assoc, ιW_f_pU_f, X.pD_idem_f_assoc, X.pD_idem_f_assoc]; rfl
  fg := Homotopy.ofEq (by
    ext r
    change ((lowGerm A).F.map (unionπX X Y r) ≫ (lowGerm A).F.map (X.pD.f r)) ≫
        (lowGerm A).F.map (X.pD.f r ≫ (Glue.ιW (LTheory.σU B) X Y).f r) =
      (lowGerm A).F.map ((X.union Y).p.f r)
    repeat erw [← (lowGerm A).F.map_comp]
    erw [union_p, pU_f_decomp, (lowGerm A).F.map_add, (lowGerm A).F.map_add,
      lowGerm_map_comp_eq_zero _ _ (isZero_lowGerm_obj_of_bdd (hB (r - 1))),
      lowGerm_map_comp_eq_zero _ _ (isZero_lowGerm_obj_of_posHalf (hY r)), zero_add, add_zero]
    congr 1
    simp only [assoc, X.pD_idem_f_assoc])
  gf := Homotopy.ofEq (by
    ext r
    change (lowGerm A).F.map (X.pD.f r ≫ (Glue.ιW (LTheory.σU B) X Y).f r) ≫
        (lowGerm A).F.map (unionπX X Y r) ≫ (lowGerm A).F.map (X.pD.f r) =
      (lowGerm A).F.map (X.pD.f r)
    repeat erw [← (lowGerm A).F.map_comp]
    congr 1; simp only [assoc]
    erw [ιW_f_unionπX_assoc, X.pD_idem_f])
  conj := Homotopy.ofEq (by
    ext r
    rw [comp_f, comp_f, dualHom_f, LTheory.SymPoincare.map_φ, LTheory.InvFunctor.mapDual_f, LTheory.SymPair.toClosed_φ_f]
    change (bddF A).quot.inv.star ((lowGerm A).F.map (unionπX X Y (N + 1 - r)) ≫
          (lowGerm A).F.map (X.pD.f (N + 1 - r))) ≫
        (lowGerm A).F.map ((X.union Y).φ.f r) ≫
          ((lowGerm A).F.map (unionπX X Y r) ≫ (lowGerm A).F.map (X.pD.f r)) =
      (lowGerm A).F.map (LTheory.relTop X.δφ r)
    erw [← (lowGerm A).F.map_comp, ← (lowGerm A).F.map_comp, ← (lowGerm A).map_star, ← (lowGerm A).F.map_comp, ← (lowGerm A).F.map_comp]
    congr 1
    rw [A.cz.inv.star_comp]
    simp only [assoc]
    erw [← assoc ((X.union Y).φ.f r), reassoc_of% (block_union_φ X Y r)]
    exact (LTheory.PairData.ofPairOn X).star_pD_comp_relTop_assoc r _ |>.trans
      ((LTheory.PairData.ofPairOn X).relTop_comp_pD r))

end UnionGerm

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CutInj
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

namespace CZ

variable {A : LTheory.InvCat}

def unionGermQuotIso {N : ℤ} {B : LTheory.SymPoincare A.cz.inv N} (hB : ∀ r, CZ.bdd A (B.C.X r))
    (X : LTheory.PairOn B) (Y : LTheory.PairOn B.neg) (hX : ∀ r, CZ.negHalf A (X.D.X r))
    (hY : ∀ r, CZ.posHalf A (Y.D.X r)) :
    ((X.union Y).map (lowGerm A)).HomotopyIsometry (X.toPair.toQuot (bddF A) hB) :=
  (unionGermIso X Y hB hY).trans (negGermIso X.toPair hB hX)

theorem nullCobordant_lift_of_union_bound {N : ℤ} (hN : 0 ≤ N) {B : LTheory.SymPoincare A.cz.inv N}
    (hB : ∀ r, CZ.bdd A (B.C.X r)) (X : LTheory.PairOn B) (Y : LTheory.PairOn B.neg)
    (hX : ∀ r, CZ.negHalf A (X.D.X r)) (hY : ∀ r, CZ.posHalf A (Y.D.X r))
    (W : LTheory.SymPair A.cz.inv (N + 1)) (hW : W.bd = X.union Y)
    (hfree : ∀ r, 0 ≤ r → r ≤ N + 1 + 1 → W.pD.f r = 𝟙 _) :
    LTheory.NullCobordant (B.lift (U := CZ.bdd A) hB) := by
  have e : Nonempty ((W.map (lowGerm A)).bd.HomotopyIsometry (X.toPair.toQuot (bddF A) hB)) := by
    rw [show (W.map (lowGerm A)).bd = W.bd.map (lowGerm A) from rfl, hW]
    exact ⟨unionGermQuotIso hB X Y hX hY⟩
  obtain ⟨e⟩ := e
  let Y' : LTheory.PairOn (X.toPair.toQuot (bddF A) hB) := (W.map (lowGerm A)).toPairOn.retargetIso e
  refine LTheory.TriadOn.nullCobordant_lift_of_quotPair (F := bddF A) (W := LTheory.PairData.ofPairOn X) hB
    (LTheory.PairData.isPoincare_ofPairOn X) Y' (fun r h₀ h₁ ↦ ?_) (by omega)
  change (lowGerm A).F.map (W.pD.f r) = 𝟙 _
  rw [hfree r h₀ h₁, CategoryTheory.Functor.map_id]

end CZ

theorem NegK.tensorLine_injective_kar {B : LTheory.InvCat} (hK : LTheory.NegK B) (k : ℕ) {N : ℤ} (hN : 0 ≤ N)
    (hL : LTheory.HalfLineSplitKar (B.czIter k) N) :
    Function.Injective (LTheory.Lconc.tensorLine (B.czIter k) N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨Q, rfl⟩ := LTheory.Lconc.cls_surjective x
  obtain ⟨Y, Z, hY, hZ, hYZ⟩ := hL Q
  have h₀ : LTheory.Lconc.cls (Y.union Z) = 0 := by
    rcases hYZ with h | h <;> simp [h, hx]
  obtain ⟨W, hW, hfree⟩ :=
    hK.exists_free_nullCobordism (k := k + 1) (by omega) (N := N + 1) (by omega)
      (LTheory.Lconc.cls_eq_zero_iff.1 h₀)
  have hnc := CZ.nullCobordant_lift_of_union_bound hN (CZ.bdd_atZero_X Q) Y Z hY hZ W hW hfree
  have h₁ : (LTheory.Lconc.czBddEquiv (B.czIter k) N).symm (LTheory.Lconc.cls Q) = 0 := by
    rw [LTheory.Lconc.czBddEquiv_symm_apply, LTheory.Lconc.map_cls]
    exact LTheory.Lconc.cls_eq_zero hnc
  exact (AddEquiv.map_eq_zero_iff _).1 h₁

theorem NegK.tensorLine_bijective_kar {B : LTheory.InvCat} (hK : LTheory.NegK B) (k : ℕ) {N : ℤ} (hN : 0 ≤ N)
    (hR : LTheory.UnionRel (B.czIter k).cz N) (hL : LTheory.HalfLineSplitKar (B.czIter k) N) :
    Function.Bijective (LTheory.Lconc.tensorLine (B.czIter k) N) :=
  ⟨hK.tensorLine_injective_kar k hN hL, hK.tensorLine_surjective_kar k hN hR hL⟩

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CutInjDecBij
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

noncomputable section

theorem Lmodel.cls_bijective_of_negK {A : LTheory.InvCat} (hK : LTheory.NegK A) {n : ℤ} (hn : 0 ≤ n)
    (hR : ∀ (k : ℕ) (N : ℤ), 0 ≤ N → LTheory.UnionRel (A.czIter k).cz N)
    (hL : ∀ (k : ℕ) (N : ℤ), 0 ≤ N → LTheory.HalfLineSplitKar (A.czIter k) N) :
    Function.Bijective (LTheory.Lmodel.cls A n) :=
  LTheory.Lmodel.cls_bijective_of_nonneg hn fun k N hN ↦
    hK.tensorLine_bijective_kar k hN (hR k N hN) (hL k N hN)

theorem decBijModel_of_unionRel_halfLine (hK : LTheory.NegKAll)
    (hR : ∀ (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] (T : Set ℕ) (k : ℕ) (N : ℤ),
      0 ≤ N → LTheory.UnionRel ((LTheory.finSuppFreeQG G T).czIter k).cz N)
    (hL : ∀ (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] (T : Set ℕ) (k : ℕ) (N : ℤ),
      0 ≤ N → LTheory.HalfLineSplitKar ((LTheory.finSuppFreeQG G T).czIter k) N) :
    LTheory.DecBijModel := fun G _ _ T _ hn ↦
  LTheory.Lmodel.cls_bijective_of_negK (hK G T) hn (hR G T) (hL G T)

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := fun hHL hK hU ↦ OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.decBijModel_of_unionRel_halfLine hK (fun _ _ _ _ _ N _ ↦ hU _ N) (fun _ _ _ _ _ N _ ↦ hHL _ N)
