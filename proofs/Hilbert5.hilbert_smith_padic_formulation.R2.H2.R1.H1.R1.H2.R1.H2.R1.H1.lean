import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.LTheory.Model.HalfLineRel
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

section Hetero

variable {B D B' D' : ChainComplex V ℤ} {j : B ⟶ D} {φ : Compression.dualComplex J N B ⟶ B'} {j' : B' ⟶ D'}

def relTopH (H : Homotopy (Compression.dualHom J N j ≫ φ ≫ j') 0) (r : ℤ) : D.X (N + 1 - r) ⟶ D'.X r :=
  (D.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫ H.hom (r - 1) r

lemma relTopH_eq (H : Homotopy (Compression.dualHom J N j ≫ φ ≫ j') 0) (s r : ℤ) (h : s + 1 = r) :
    relTopH H r = (D.XIsoOfEq (by omega : N + 1 - r = N - s)).hom ≫ H.hom s r := by
  obtain rfl : s = r - 1 := by omega
  rfl

lemma relTopH_comm (H : Homotopy (Compression.dualHom J N j ≫ φ ≫ j') 0) (r r' : ℤ)
    (h : (ComplexShape.down ℤ).Rel r r') :
    relTopH H r ≫ D'.d r r' = ((Compression.dualComplex J (N + 1) D).d r r' ≫ relTopH H r' :
      D.X (N + 1 - r) ⟶ D'.X r') +
      (D.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h; omega : N + 1 - r = N - r')).hom ≫
        (Compression.dualHom J N j ≫ φ ≫ j').f r' := by
  obtain rfl : r = r' + 1 := by simp only [ComplexShape.down_Rel] at h; omega
  have hc : H.hom r' (r' + 1) ≫ D'.d (r' + 1) r' = (Compression.dualHom J N j ≫ φ ≫ j').f r' -
      (Compression.dualComplex J N D).d r' (r' - 1) ≫ H.hom (r' - 1) r' := by
    rw [H.comm r', dNext_eq _ (show (ComplexShape.down ℤ).Rel r' (r' - 1) by simp),
      prevD_eq _ h, zero_f, add_zero]
    abel
  rw [relTopH_eq H r' _ rfl, relTopH_eq H (r' - 1) r' (by omega), assoc, hc]
  simp only [dualComplex_d, comp_sub, Linear.units_smul_comp, Linear.comp_units_smul,
    XIsoOfEq_star_d_assoc D (show N + 1 - r' = N - (r' - 1) by omega)
      (show N + 1 - (r' + 1) = N - r' by omega)]
  rw [Int.negOnePow_succ, Units.neg_smul]
  abel

def homotopyOfTop (F : Compression.dualComplex J N D ⟶ D') (T : ∀ r, D.X (N + 1 - r) ⟶ D'.X r)
    (hT : ∀ r r' (h : (ComplexShape.down ℤ).Rel r r'), T r ≫ D'.d r r' =
      ((Compression.dualComplex J (N + 1) D).d r r' ≫ T r' : D.X (N + 1 - r) ⟶ D'.X r') +
      (D.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h; omega : N + 1 - r = N - r')).hom ≫
        F.f r') : Homotopy F 0 where
  hom i k := if h : (ComplexShape.down ℤ).Rel k i then
      (D.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h; omega : N - i = N + 1 - k)).hom ≫ T k
    else 0
  zero i k h := dif_neg h
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp), dif_pos (by simp),
      dif_pos (by simp), zero_f, add_zero]
    have h := hT (i + 1) i (by simp)
    have e : (Compression.dualComplex J N D).d i (i - 1) ≫ (D.XIsoOfEq (by omega : N - (i - 1) =
        N + 1 - i)).hom = -((D.XIsoOfEq (by omega : N - i = N + 1 - (i + 1))).hom ≫
          (Compression.dualComplex J (N + 1) D).d (i + 1) i) := by
      simp only [dualComplex_d, Linear.units_smul_comp, Linear.comp_units_smul,
        star_d_XIsoOfEq, Int.negOnePow_succ, Units.neg_smul, Preadditive.comp_neg, neg_neg,
        XIsoOfEq_star_d D (show N + 1 - i = N + 1 - i from rfl)
          (show N - i = N + 1 - (i + 1) by omega), XIsoOfEq_rfl, Iso.refl_hom, comp_id]
    rw [← assoc, e, assoc, h]
    simp only [comp_add, Preadditive.neg_comp, assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc,
      XIsoOfEq_rfl, Iso.refl_hom, id_comp]
    abel

lemma relTopH_homotopyOfTop {j : B ⟶ D} {φ : Compression.dualComplex J N B ⟶ B'} {j' : B' ⟶ D'}
    (T : ∀ r, D.X (N + 1 - r) ⟶ D'.X r)
    (hT : ∀ r r' (h : (ComplexShape.down ℤ).Rel r r'), T r ≫ D'.d r r' =
      ((Compression.dualComplex J (N + 1) D).d r r' ≫ T r' : D.X (N + 1 - r) ⟶ D'.X r') +
      (D.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h; omega : N + 1 - r = N - r')).hom ≫
        (Compression.dualHom J N j ≫ φ ≫ j').f r') (r : ℤ) :
    relTopH (homotopyOfTop _ T hT) r = T r := by
  simp [relTopH, homotopyOfTop]

variable [HasBinaryBiproducts V]

def relDualityH (H : Homotopy (Compression.dualHom J N j ≫ φ ≫ j') 0) :
    Compression.dualComplex J (N + 1) (LTheory.cone j) ⟶ D' where
  f r := J.star (inrX j (N + 1 - r)) ≫ relTopH H r +
    (r + 1).negOnePow • J.star (inlX j (N - r) (N + 1 - r) (down_rel_sub N r)) ≫ φ.f r ≫ j'.f r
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
        relTopH_comm H r r' h, comp_zero, smul_zero, add_zero, zero_add, comp_f, dualHom_f,
        star_f_XIsoOfEq_assoc]
      subst hr
      simp [Int.negOnePow_succ, smul_smul]

@[simp]
lemma relDualityH_f (H : Homotopy (Compression.dualHom J N j ≫ φ ≫ j') 0) (r : ℤ) :
    (relDualityH H).f r = J.star (inrX j (N + 1 - r)) ≫ relTopH H r +
      (r + 1).negOnePow • J.star (inlX j (N - r) (N + 1 - r) (down_rel_sub N r)) ≫ φ.f r ≫
        j'.f r :=
  rfl

end Hetero

section RelTopDiffH

variable {B D B' D' : ChainComplex V ℤ} {j : B ⟶ D} {φ : Compression.dualComplex J N B ⟶ B'} {j' : B' ⟶ D'}
  (H₁ H₂ : Homotopy (Compression.dualHom J N j ≫ φ ≫ j') 0)

def relTopDiffH : Compression.dualComplex J (N + 1) D ⟶ D' where
  f r := relTopH H₁ r - relTopH H₂ r
  comm' r r' h := by
    rw [sub_comp, relTopH_comm H₁ r r' h, relTopH_comm H₂ r r' h, comp_sub]
    abel

@[simp]
lemma relTopDiffH_f (r : ℤ) : (relTopDiffH H₁ H₂).f r = relTopH H₁ r - relTopH H₂ r := rfl

def relTopDiffHHomotopy (L : ∀ i k, (Compression.dualComplex J N D).X i ⟶ D'.X k)
    (hL : ∀ i i₀ i₁ i₂, i₀ + 1 = i → i + 1 = i₁ → i₁ + 1 = i₂ →
      H₁.hom i i₁ - H₂.hom i i₁ = L i i₂ ≫ D'.d i₂ i₁ - (Compression.dualComplex J N D).d i i₀ ≫ L i₀ i₁) :
    Homotopy (relTopDiffH H₁ H₂) 0 :=
  LTheory.homotopyCongr (Homotopy.nullHomotopy' fun r r' _ ↦
    (D.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫ L (r - 1) r') (by
      ext r
      rw [Homotopy.nullHomotopicMap'_f (down_rel_succ r) (down_rel_pred r)]
      have h := hL (r - 1) (r - 1 - 1) r (r + 1) (by omega) (by omega) (by omega)
      have e := XIsoOfEq_star_d (J := J) D (by omega : N + 1 - (r - 1) = N - (r - 1 - 1))
        (by omega : N + 1 - r = N - (r - 1))
      simp only [relTopDiffH_f, relTopH]
      rw [← comp_sub, h]
      simp only [comp_sub, dualComplex_d, Linear.units_smul_comp, Linear.comp_units_smul,
        reassoc_of% e]
      rw [show (r - 1).negOnePow = -r.negOnePow by rw [Int.negOnePow_sub, Int.negOnePow_one]; simp]
      simp only [Units.neg_smul, sub_neg_eq_add, assoc]
      abel) rfl

variable [HasBinaryBiproducts V]

lemma relDualityH_eq_add :
    relDualityH H₁ = relDualityH H₂ + Compression.dualHom J (N + 1) (inr j) ≫ relTopDiffH H₁ H₂ := by
  ext r
  simp only [relDualityH_f, add_f_apply, comp_f, dualHom_f, inr_f, relTopDiffH_f, comp_sub]
  abel

def relDualityHHomotopy (hΔ : Homotopy (relTopDiffH H₁ H₂) 0) :
    Homotopy (relDualityH H₁) (relDualityH H₂) :=
  LTheory.homotopyCongr ((Homotopy.refl (relDualityH H₂)).add (hΔ.compLeft (Compression.dualHom J (N + 1) (inr j))))
    (relDualityH_eq_add H₁ H₂).symm (by simp)

end RelTopDiffH

section Compare

variable [HasBinaryBiproducts V] {B D B' D' : ChainComplex V ℤ} {j : B ⟶ D}
  {φ : Compression.dualComplex J N B ⟶ B'} {j' : B' ⟶ D'} (H : Homotopy (Compression.dualHom J N j ≫ φ ≫ j') 0)

lemma relDuality_eq_relDualityH {B₀ D₀ : ChainComplex V ℤ} {j₀ : B₀ ⟶ D₀}
    {φ₀ : Compression.dualComplex J N B₀ ⟶ B₀} (δφ : Homotopy (Compression.dualHom J N j₀ ≫ φ₀ ≫ j₀) 0)
    (m : B ⟶ B₀) (n : D ⟶ D₀) (hmn : m ≫ j₀ = j ≫ n) (f : D' ⟶ D₀)
    (htop : ∀ r, J.star (n.f (N + 1 - r)) ≫ relTopH H r ≫ f.f r = LTheory.relTop δφ r)
    (hφ : ∀ r, J.star (m.f (N - r)) ≫ φ.f r ≫ j'.f r ≫ f.f r = φ₀.f r ≫ j₀.f r) :
    LTheory.relDuality δφ = Compression.dualHom J (N + 1) (LTheory.coneMap m n hmn) ≫ relDualityH H ≫ f := by
  ext r
  simp only [relDuality_f, comp_f, dualHom_f, relDualityH_f, star_coneMap_f hmn _ _
    (down_rel_sub N r), add_comp, comp_add, assoc, LTheory.cone.star_fstX_inrX_assoc,
    LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inlX_assoc,
    Linear.comp_units_smul, Linear.units_smul_comp, zero_comp, comp_zero, add_zero,
    zero_add, htop, hφ]

end Compare

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.HalfLineData
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

namespace InvNat

variable {A B : LTheory.InvCat} {Φ Ψ : A ⟶ B} (α : Φ.F ⟶ Ψ.F)

lemma app_map {X Y : A} (f : X ⟶ Y) : α.app X ≫ Ψ.F.map f = Φ.F.map f ≫ α.app Y :=
  (α.naturality f).symm

lemma app_map_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {Φ Ψ : A ⟶ B} (α : Φ.F ⟶ Ψ.F) {X Y : A.carrier} (f : X ⟶ Y) {Z : B.carrier} (h : Ψ.F.obj Y ⟶ Z), CategoryTheory.CategoryStruct.comp (α.app X) (CategoryTheory.CategoryStruct.comp (Ψ.F.map f) h) = CategoryTheory.CategoryStruct.comp (Φ.F.map f) (CategoryTheory.CategoryStruct.comp (α.app Y) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.InvNat.app_map _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma app_star_map {X Y : A} (f : X ⟶ Y) :
    α.app Y ≫ B.inv.star (Ψ.F.map f) = B.inv.star (Φ.F.map f) ≫ α.app X := by
  rw [← Ψ.map_star, ← Φ.map_star]; exact (α.naturality _).symm

lemma app_star_map_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {Φ Ψ : A ⟶ B} (α : Φ.F ⟶ Ψ.F) {X Y : A.carrier} (f : X ⟶ Y) {Z : B.carrier} (h : Ψ.F.obj X ⟶ Z), CategoryTheory.CategoryStruct.comp (α.app Y) (CategoryTheory.CategoryStruct.comp (B.inv.star (Ψ.F.map f)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star (Φ.F.map f)) (CategoryTheory.CategoryStruct.comp (α.app X) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.InvNat.app_star_map _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_app_map {X Y : A} (f : X ⟶ Y) :
    B.inv.star (α.app X) ≫ Φ.F.map f = Ψ.F.map f ≫ B.inv.star (α.app Y) := by
  have h := congrArg B.inv.star (α.naturality (A.inv.star f))
  rw [B.inv.star_comp, B.inv.star_comp, ← Φ.map_star, ← Ψ.map_star, A.inv.star_star] at h
  exact h

lemma star_app_star_map {X Y : A} (f : X ⟶ Y) :
    B.inv.star (α.app Y) ≫ B.inv.star (Φ.F.map f) = B.inv.star (Ψ.F.map f) ≫
      B.inv.star (α.app X) := by
  rw [← B.inv.star_comp, ← B.inv.star_comp, α.naturality]

lemma app_XIsoOfEq (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    α.app (C.X a) ≫ ((Ψ.mapC C).XIsoOfEq h).hom = ((Φ.mapC C).XIsoOfEq h).hom ≫ α.app (C.X b) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [comp_id, id_comp]

lemma star_app_XIsoOfEq (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    B.inv.star (α.app (C.X a)) ≫ ((Φ.mapC C).XIsoOfEq h).hom =
      ((Ψ.mapC C).XIsoOfEq h).hom ≫ B.inv.star (α.app (C.X b)) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [comp_id, id_comp]; rfl

end InvNat

namespace InvFunctor

variable {A B : LTheory.InvCat} (Φ : A ⟶ B)

lemma XIsoOfEq_map' {C D : ChainComplex A ℤ} (f : C ⟶ D) {a b : ℤ} (h : a = b) :
    ((Φ.mapC C).XIsoOfEq h).hom ≫ Φ.F.map (f.f b) =
      Φ.F.map (f.f a) ≫ ((Φ.mapC D).XIsoOfEq h).hom := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [id_comp, comp_id]

lemma XIsoOfEq_star_map' {C D : ChainComplex A ℤ} (f : C ⟶ D) {a b : ℤ} (h : a = b) :
    ((Φ.mapC D).XIsoOfEq h).hom ≫ B.inv.star (Φ.F.map (f.f b)) =
      B.inv.star (Φ.F.map (f.f a)) ≫ ((Φ.mapC C).XIsoOfEq h).hom := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [id_comp, comp_id]; rfl

lemma XIsoOfEq_map_fam' {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) {a a' : ℤ}
    (h : a = a') (b : ℤ) :
    ((Φ.mapC C).XIsoOfEq h).hom ≫ Φ.F.map (F a' b) = Φ.F.map (F a b) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [id_comp]

lemma map_fam_XIsoOfEq' {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) (a : ℤ) {b b' : ℤ}
    (h : b = b') :
    Φ.F.map (F a b) ≫ ((Φ.mapC D).XIsoOfEq h).hom = Φ.F.map (F a b') := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [comp_id]

lemma XIsoOfEq_star_map_fam' {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) {b b' : ℤ}
    (h : b = b') (a : ℤ) :
    ((Φ.mapC D).XIsoOfEq h).hom ≫ B.inv.star (Φ.F.map (F a b')) =
      B.inv.star (Φ.F.map (F a b)) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [id_comp]; rfl

lemma star_map_fam_XIsoOfEq' {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) (b : ℤ)
    {a a' : ℤ} (h : a = a') :
    B.inv.star (Φ.F.map (F a b)) ≫ ((Φ.mapC C).XIsoOfEq h).hom =
      B.inv.star (Φ.F.map (F a' b)) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [comp_id]

lemma map_eqToHom_X' (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    Φ.F.map (eqToHom (congrArg C.X h)) = ((Φ.mapC C).XIsoOfEq h).hom := by
  subst h; simp; rfl

lemma mapC_dual_XIsoOfEq' {M : ℤ} (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    (Φ.mapC (Compression.dualComplex A.inv M C)).XIsoOfEq h =
      (Φ.mapC C).XIsoOfEq (show M - a = M - b by omega) := by
  subst h; rfl

lemma mapC_dual_d' (M : ℤ) (C : ChainComplex A ℤ) (r r' : ℤ) :
    (Φ.mapC (Compression.dualComplex A.inv M C)).d r r' =
      r.negOnePow • B.inv.star ((Φ.mapC C).d (M - r') (M - r)) := by
  change Φ.F.map (r.negOnePow • A.inv.star (C.d (M - r') (M - r))) =
    r.negOnePow • B.inv.star (Φ.F.map (C.d (M - r') (M - r)))
  rw [Units.smul_def, Functor.map_zsmul, ← Units.smul_def, Φ.map_star]

def dualXIso (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (Φ.mapC C).X (M - r) ≅ (Φ.mapC (Compression.dualComplex A.inv M C)).X r where
  hom := 𝟙 (Φ.F.obj (C.X (M - r)))
  inv := 𝟙 (Φ.F.obj (C.X (M - r)))
  hom_inv_id := by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; exact id_comp _
  inv_hom_id := by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; exact id_comp _

lemma dualXIso_hom_d (M : ℤ) (C : ChainComplex A ℤ) (r r' : ℤ) :
    (Φ.dualXIso M C r).hom ≫ (Φ.mapC (Compression.dualComplex A.inv M C)).d r r' =
      (r.negOnePow • B.inv.star ((Φ.mapC C).d (M - r') (M - r))) ≫ (Φ.dualXIso M C r').hom := by
  change 𝟙 _ ≫ Φ.F.map (r.negOnePow • A.inv.star (C.d (M - r') (M - r))) =
    (r.negOnePow • B.inv.star (Φ.F.map (C.d (M - r') (M - r)))) ≫ 𝟙 _
  rw [id_comp, comp_id, Units.smul_def, Functor.map_zsmul, ← Units.smul_def, Φ.map_star]

lemma dualXIso_hom_d_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (Φ : A ⟶ B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r r' : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC Φ (HSFormal.Compression.dualComplex A.inv M C)).X r' ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso Φ M C r).hom (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapC Φ (HSFormal.Compression.dualComplex A.inv M C)).d r r') h) = CategoryTheory.CategoryStruct.comp (r.negOnePow • B.inv.star ((HSFormal.LTheory.InvFunctor.mapC Φ C).d (M - r') (M - r))) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso Φ M C r').hom h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.InvFunctor.dualXIso_hom_d _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualXIso_hom_mapH_dual (M : ℤ) {C D : ChainComplex A ℤ} (f : C ⟶ D) (r : ℤ) :
    (Φ.dualXIso M D r).hom ≫ (Φ.mapH (Compression.dualHom A.inv M f)).f r =
      B.inv.star ((Φ.mapH f).f (M - r)) ≫ (Φ.dualXIso M C r).hom := by
  change 𝟙 _ ≫ Φ.F.map (A.inv.star (f.f (M - r))) = B.inv.star (Φ.F.map (f.f (M - r))) ≫ 𝟙 _
  rw [id_comp, comp_id, Φ.map_star]

lemma dualXIso_hom_mapH_dual_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (Φ : A ⟶ B) (M : ℤ) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC Φ (HSFormal.Compression.dualComplex A.inv M C)).X r ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso Φ M D r).hom (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH Φ (HSFormal.Compression.dualHom A.inv M f)).f r) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH Φ f).f (M - r))) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso Φ M C r).hom h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.InvFunctor.dualXIso_hom_mapH_dual _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_dualXIso_hom (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    B.inv.star (Φ.dualXIso M C r).hom = (Φ.dualXIso M C r).inv := by
  change B.inv.star (𝟙 (Φ.F.obj (C.X (M - r)))) = 𝟙 (Φ.F.obj (C.X (M - r)))
  exact B.inv.star_id _

lemma star_dualXIso_inv (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    B.inv.star (Φ.dualXIso M C r).inv = (Φ.dualXIso M C r).hom := by
  change B.inv.star (𝟙 (Φ.F.obj (C.X (M - r)))) = 𝟙 (Φ.F.obj (C.X (M - r)))
  exact B.inv.star_id _

lemma mapDualIso_inv_f_dualXIso (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (Φ.mapDualIso M C).inv.f r = (Φ.dualXIso M C r).hom := rfl

lemma mapDualIso_hom_f_dualXIso (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (Φ.mapDualIso M C).hom.f r = (Φ.dualXIso M C r).inv := rfl

end InvFunctor

structure HalfLineData (A B : LTheory.InvCat) where
  
  E : A ⟶ B
  
  V : A ⟶ B
  
  O : A ⟶ B
  
  u : E.F ⟶ V.F
  
  w : E.F ⟶ V.F
  
  β : O.F ⟶ V.F
  u_star : ∀ X, u.app X ≫ B.inv.star (u.app X) = 𝟙 _
  star_u : ∀ X, B.inv.star (u.app X) ≫ u.app X = 𝟙 _
  w_star : ∀ X, w.app X ≫ B.inv.star (w.app X) = 𝟙 _
  β_star : ∀ X, β.app X ≫ B.inv.star (β.app X) = 𝟙 _
  w_star_β : ∀ X, w.app X ≫ B.inv.star (β.app X) = 0
  total : ∀ X, B.inv.star (w.app X) ≫ w.app X + B.inv.star (β.app X) ≫ β.app X = 𝟙 _

namespace HalfLineData

variable {A B : LTheory.InvCat} (H : HalfLineData A B)

@[simp] lemma u_star_simp : ∀ {A B : HSFormal.LTheory.InvCat} (self : HSFormal.LTheory.HalfLineData A B) (X : A.carrier), CategoryTheory.CategoryStruct.comp (self.u.app X) (B.inv.star (self.u.app X)) = CategoryTheory.CategoryStruct.id (self.E.F.obj X) := @HSFormal.LTheory.HalfLineData.u_star
@[simp] lemma star_u_simp : ∀ {A B : HSFormal.LTheory.InvCat} (self : HSFormal.LTheory.HalfLineData A B) (X : A.carrier), CategoryTheory.CategoryStruct.comp (B.inv.star (self.u.app X)) (self.u.app X) = CategoryTheory.CategoryStruct.id (self.V.F.obj X) := @HSFormal.LTheory.HalfLineData.star_u
@[simp] lemma w_star_simp : ∀ {A B : HSFormal.LTheory.InvCat} (self : HSFormal.LTheory.HalfLineData A B) (X : A.carrier), CategoryTheory.CategoryStruct.comp (self.w.app X) (B.inv.star (self.w.app X)) = CategoryTheory.CategoryStruct.id (self.E.F.obj X) := @HSFormal.LTheory.HalfLineData.w_star
@[simp] lemma β_star_simp : ∀ {A B : HSFormal.LTheory.InvCat} (self : HSFormal.LTheory.HalfLineData A B) (X : A.carrier), CategoryTheory.CategoryStruct.comp (self.β.app X) (B.inv.star (self.β.app X)) = CategoryTheory.CategoryStruct.id (self.O.F.obj X) := @HSFormal.LTheory.HalfLineData.β_star
@[simp] lemma w_star_β_simp : ∀ {A B : HSFormal.LTheory.InvCat} (self : HSFormal.LTheory.HalfLineData A B) (X : A.carrier), CategoryTheory.CategoryStruct.comp (self.w.app X) (B.inv.star (self.β.app X)) = 0 := @HSFormal.LTheory.HalfLineData.w_star_β

@[simp]
lemma β_star_w (X : A) : H.β.app X ≫ B.inv.star (H.w.app X) = 0 := by
  rw [← B.inv.star_star (H.β.app X), ← B.inv.star_comp, H.w_star_β, B.inv.star_zero]

lemma star_β_β' (X : A) : B.inv.star (H.β.app X) ≫ H.β.app X =
    𝟙 _ - B.inv.star (H.w.app X) ≫ H.w.app X := by
  rw [← H.total X]; abel

def g (C : ChainComplex A ℤ) : H.E.mapC C ⟶ H.V.mapC C where
  f i := H.u.app (C.X i) - H.w.app (C.X i)
  comm' i j _ := by
    change (H.u.app (C.X i) - H.w.app (C.X i)) ≫ H.V.F.map (C.d i j) =
      H.E.F.map (C.d i j) ≫ (H.u.app (C.X j) - H.w.app (C.X j))
    simp only [comp_sub, sub_comp, InvNat.app_map]

@[simp] lemma g_f (C : ChainComplex A ℤ) (i : ℤ) :
    (H.g C).f i = H.u.app (C.X i) - H.w.app (C.X i) := rfl

abbrev cx (C : ChainComplex A ℤ) : ChainComplex B ℤ := LTheory.cone (H.g C)

lemma mapH_comp_g {C D : ChainComplex A ℤ} (f : C ⟶ D) :
    H.E.mapH f ≫ H.g D = H.g C ≫ H.V.mapH f := by
  ext i
  change H.E.F.map (f.f i) ≫ (H.u.app (D.X i) - H.w.app (D.X i)) =
    (H.u.app (C.X i) - H.w.app (C.X i)) ≫ H.V.F.map (f.f i)
  simp [sub_comp, comp_sub, InvNat.app_map, -NatTrans.naturality, -NatTrans.naturality_assoc]

def map {C D : ChainComplex A ℤ} (f : C ⟶ D) : H.cx C ⟶ H.cx D :=
  LTheory.coneMap (H.E.mapH f) (H.V.mapH f) (H.mapH_comp_g f)

variable {H}

@[simp]
lemma inlX_map {C D : ChainComplex A ℤ} (f : C ⟶ D) (i k : ℤ)
    (hk : (ComplexShape.down ℤ).Rel i k) :
    inlX (H.g C) k i hk ≫ (H.map f).f i = H.E.F.map (f.f k) ≫ inlX (H.g D) k i hk :=
  inlX_coneMap_f _ i k hk

@[simp]
lemma inrX_map {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    inrX (H.g C) i ≫ (H.map f).f i = H.V.F.map (f.f i) ≫ inrX (H.g D) i :=
  inrX_coneMap_f _ i

@[simp]
lemma map_fstX {C D : ChainComplex A ℤ} (f : C ⟶ D) (i k : ℤ)
    (hk : (ComplexShape.down ℤ).Rel i k) :
    (H.map f).f i ≫ fstX (H.g D) i k hk = fstX (H.g C) i k hk ≫ H.E.F.map (f.f k) :=
  coneMap_f_fstX _ i k hk

@[simp]
lemma map_sndX {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    (H.map f).f i ≫ sndX (H.g D) i = sndX (H.g C) i ≫ H.V.F.map (f.f i) :=
  coneMap_f_sndX _ i

variable (H)

@[simp]
lemma map_comp {C D E : ChainComplex A ℤ} (f : C ⟶ D) (f' : D ⟶ E) :
    H.map (f ≫ f') = H.map f ≫ H.map f' := by
  rw [map, map, map, coneMap_comp]
  exact coneMap_congr _ (Functor.map_comp _ _ _) (Functor.map_comp _ _ _)

@[simp] lemma map_comp_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) {C D E : ChainComplex A.carrier ℤ} (f : C ⟶ D) (f' : D ⟶ E) {Z : ChainComplex B.carrier ℤ} (h : H.cx E ⟶ Z), CategoryTheory.CategoryStruct.comp (H.map (CategoryTheory.CategoryStruct.comp f f')) h = CategoryTheory.CategoryStruct.comp (H.map f) (CategoryTheory.CategoryStruct.comp (H.map f') h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.map_comp _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma map_id (C : ChainComplex A ℤ) : H.map (𝟙 C) = 𝟙 _ := by
  rw [map, coneMap_congr _ ((H.E.F.mapHomologicalComplex _).map_id C)
    ((H.V.F.mapHomologicalComplex _).map_id C)]
  exact coneMap_id _

def htpy {C D : ChainComplex A ℤ} {f f' : C ⟶ D} (Hf : Homotopy f f') :
    Homotopy (H.map f) (H.map f') :=
  LTheory.coneMapHomotopy _ _ (H.E.F.mapHomotopy Hf) (H.V.F.mapHomotopy Hf) fun i k ↦ by
    change H.E.F.map (Hf.hom i k) ≫ (H.u.app (D.X k) - H.w.app (D.X k)) =
      (H.u.app (C.X i) - H.w.app (C.X i)) ≫ H.V.F.map (Hf.hom i k)
    simp [sub_comp, comp_sub, InvNat.app_map, -NatTrans.naturality, -NatTrans.naturality_assoc]

lemma map_supportedIn {C : ChainComplex A ℤ} {p : C ⟶ C} {lo hi : ℤ}
    (hp : LTheory.SupportedIn p lo hi) : LTheory.SupportedIn (H.map p) lo (hi + 1) := fun r hr ↦ by
  apply ext_from_X (H.g C) (r - 1) r (by simp)
  · simp [hp (r - 1) (by omega)]; erw [zero_comp]; rfl
  · simp [hp r (by omega)]; erw [zero_comp]; rfl

def βC (C : ChainComplex A ℤ) : H.O.mapC C ⟶ H.V.mapC C where
  f i := H.β.app (C.X i)
  comm' i j _ := by
    change H.β.app (C.X i) ≫ H.V.F.map (C.d i j) = H.O.F.map (C.d i j) ≫ H.β.app (C.X j)
    exact InvNat.app_map H.β (C.d i j)

def jC (C : ChainComplex A ℤ) : H.O.mapC C ⟶ H.cx C := H.βC C ≫ inr (H.g C)

@[simp]
lemma jC_f (C : ChainComplex A ℤ) (i : ℤ) : (H.jC C).f i = H.β.app (C.X i) ≫ inrX (H.g C) i := by
  simp [jC, βC]; rfl

lemma jC_natural {C D : ChainComplex A ℤ} (f : C ⟶ D) :
    H.O.mapH f ≫ H.jC D = H.jC C ≫ H.map f := by
  ext i
  let bC : (H.O.mapC C).X i ⟶ (H.V.mapC C).X i := H.β.app (C.X i)
  let bD : (H.O.mapC D).X i ⟶ (H.V.mapC D).X i := H.β.app (D.X i)
  change (H.O.mapH f).f i ≫ bD ≫ inrX (H.g D) i = (bC ≫ inrX (H.g C) i) ≫ (H.map f).f i
  erw [assoc, inrX_map]
  change (H.O.mapH f).f i ≫ bD ≫ inrX (H.g D) i = bC ≫ (H.V.mapH f).f i ≫ inrX (H.g D) i
  rw [← assoc, ← assoc]
  exact congrArg (· ≫ inrX (H.g D) i) (InvNat.app_map H.β (f.f i)).symm

variable {H} in
lemma star_fstX_star_map {C D : ChainComplex A ℤ} (f : C ⟶ D) {i k : ℤ}
    (hk : (ComplexShape.down ℤ).Rel i k) :
    B.inv.star (fstX (H.g D) i k hk) ≫ B.inv.star ((H.map f).f i) =
      B.inv.star (H.E.F.map (f.f k)) ≫ B.inv.star (fstX (H.g C) i k hk) := by
  erw [← B.inv.star_comp, map_fstX, B.inv.star_comp]; rfl

variable {H} in
lemma star_sndX_star_map {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    B.inv.star (sndX (H.g D) i) ≫ B.inv.star ((H.map f).f i) =
      B.inv.star (H.V.F.map (f.f i)) ≫ B.inv.star (sndX (H.g C) i) := by
  erw [← B.inv.star_comp, map_sndX, B.inv.star_comp]; rfl

def uC (C : ChainComplex A ℤ) (i : ℤ) : (H.E.mapC C).X i ⟶ (H.V.mapC C).X i := H.u.app (C.X i)
def wC (C : ChainComplex A ℤ) (i : ℤ) : (H.E.mapC C).X i ⟶ (H.V.mapC C).X i := H.w.app (C.X i)
def βCf (C : ChainComplex A ℤ) (i : ℤ) : (H.O.mapC C).X i ⟶ (H.V.mapC C).X i := H.β.app (C.X i)

lemma g_fC (C : ChainComplex A ℤ) (i : ℤ) : (H.g C).f i = H.uC C i - H.wC C i := rfl
lemma jC_fC (C : ChainComplex A ℤ) (i : ℤ) : (H.jC C).f i = H.βCf C i ≫ inrX (H.g C) i :=
  H.jC_f C i

lemma uC_star (C : ChainComplex A ℤ) (i : ℤ) :
    H.uC C i ≫ B.inv.star (H.uC C i) = 𝟙 _ := H.u_star (C.X i)
lemma uC_star_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.E C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (H.uC C i) (CategoryTheory.CategoryStruct.comp (B.inv.star (H.uC C i)) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.uC_star _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_uC (C : ChainComplex A ℤ) (i : ℤ) :
    B.inv.star (H.uC C i) ≫ H.uC C i = 𝟙 _ := H.star_u (C.X i)
lemma star_uC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (H.uC C i)) (CategoryTheory.CategoryStruct.comp (H.uC C i) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_uC _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma wC_star (C : ChainComplex A ℤ) (i : ℤ) :
    H.wC C i ≫ B.inv.star (H.wC C i) = 𝟙 _ := H.w_star (C.X i)
lemma wC_star_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.E C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (H.wC C i) (CategoryTheory.CategoryStruct.comp (B.inv.star (H.wC C i)) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.wC_star _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma βCf_star (C : ChainComplex A ℤ) (i : ℤ) :
    H.βCf C i ≫ B.inv.star (H.βCf C i) = 𝟙 _ := H.β_star (C.X i)
lemma βCf_star_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.O C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (H.βCf C i) (CategoryTheory.CategoryStruct.comp (B.inv.star (H.βCf C i)) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.βCf_star _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma wC_star_βCf (C : ChainComplex A ℤ) (i : ℤ) :
    H.wC C i ≫ B.inv.star (H.βCf C i) = 0 := H.w_star_β (C.X i)
lemma wC_star_βCf_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.O C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (H.wC C i) (CategoryTheory.CategoryStruct.comp (B.inv.star (H.βCf C i)) h) = CategoryTheory.CategoryStruct.comp 0 h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.wC_star_βCf _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma βCf_star_wC (C : ChainComplex A ℤ) (i : ℤ) :
    H.βCf C i ≫ B.inv.star (H.wC C i) = 0 := H.β_star_w (C.X i)
lemma βCf_star_wC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.E C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (H.βCf C i) (CategoryTheory.CategoryStruct.comp (B.inv.star (H.wC C i)) h) = CategoryTheory.CategoryStruct.comp 0 h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.βCf_star_wC _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_βCf_βCf' (C : ChainComplex A ℤ) (i : ℤ) :
    B.inv.star (H.βCf C i) ≫ H.βCf C i = 𝟙 _ - B.inv.star (H.wC C i) ≫ H.wC C i :=
  H.star_β_β' (C.X i)

lemma star_βCf_βCf'_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (H.βCf C i)) (CategoryTheory.CategoryStruct.comp (H.βCf C i) h) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.id ((HSFormal.LTheory.InvFunctor.mapC H.V C).X i) - CategoryTheory.CategoryStruct.comp (B.inv.star (H.wC C i)) (H.wC C i)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_βCf_βCf' _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma uC_XIsoOfEq (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    H.uC C a ≫ ((H.V.mapC C).XIsoOfEq h).hom = ((H.E.mapC C).XIsoOfEq h).hom ≫ H.uC C b := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id]
lemma uC_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC H.V C).X b ⟶ Z), CategoryTheory.CategoryStruct.comp (H.uC C a) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.V C) h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.E C) h).hom (CategoryTheory.CategoryStruct.comp (H.uC C b) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.uC_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma wC_XIsoOfEq (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    H.wC C a ≫ ((H.V.mapC C).XIsoOfEq h).hom = ((H.E.mapC C).XIsoOfEq h).hom ≫ H.wC C b := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id]
lemma wC_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC H.V C).X b ⟶ Z), CategoryTheory.CategoryStruct.comp (H.wC C a) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.V C) h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.E C) h).hom (CategoryTheory.CategoryStruct.comp (H.wC C b) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.wC_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma βCf_XIsoOfEq (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    H.βCf C a ≫ ((H.V.mapC C).XIsoOfEq h).hom = ((H.O.mapC C).XIsoOfEq h).hom ≫ H.βCf C b := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id]
lemma βCf_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC H.V C).X b ⟶ Z), CategoryTheory.CategoryStruct.comp (H.βCf C a) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.V C) h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.O C) h).hom (CategoryTheory.CategoryStruct.comp (H.βCf C b) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.βCf_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_uC_XIsoOfEq (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    B.inv.star (H.uC C a) ≫ ((H.E.mapC C).XIsoOfEq h).hom =
      ((H.V.mapC C).XIsoOfEq h).hom ≫ B.inv.star (H.uC C b) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id]
lemma star_uC_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC H.E C).X b ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (H.uC C a)) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.E C) h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.V C) h).hom (CategoryTheory.CategoryStruct.comp (B.inv.star (H.uC C b)) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_uC_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_wC_XIsoOfEq (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    B.inv.star (H.wC C a) ≫ ((H.E.mapC C).XIsoOfEq h).hom =
      ((H.V.mapC C).XIsoOfEq h).hom ≫ B.inv.star (H.wC C b) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id]
lemma star_wC_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC H.E C).X b ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (H.wC C a)) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.E C) h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.V C) h).hom (CategoryTheory.CategoryStruct.comp (B.inv.star (H.wC C b)) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_wC_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_βCf_XIsoOfEq (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    B.inv.star (H.βCf C a) ≫ ((H.O.mapC C).XIsoOfEq h).hom =
      ((H.V.mapC C).XIsoOfEq h).hom ≫ B.inv.star (H.βCf C b) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id]

lemma star_βCf_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC H.O C).X b ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (H.βCf C a)) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.O C) h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.V C) h).hom (CategoryTheory.CategoryStruct.comp (B.inv.star (H.βCf C b)) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_βCf_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualXIso_hom_uC (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (H.E.dualXIso M C r).hom ≫ H.uC (Compression.dualComplex A.inv M C) r =
      H.uC C (M - r) ≫ (H.V.dualXIso M C r).hom := by
  change 𝟙 _ ≫ H.u.app (C.X (M - r)) = H.u.app (C.X (M - r)) ≫ 𝟙 _; rw [id_comp, comp_id]
lemma dualXIso_hom_uC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V (HSFormal.Compression.dualComplex A.inv M C)).X r ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.E M C r).hom (CategoryTheory.CategoryStruct.comp (H.uC (HSFormal.Compression.dualComplex A.inv M C) r) h) = CategoryTheory.CategoryStruct.comp (H.uC C (M - r)) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.V M C r).hom h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.dualXIso_hom_uC _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualXIso_hom_wC (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (H.E.dualXIso M C r).hom ≫ H.wC (Compression.dualComplex A.inv M C) r =
      H.wC C (M - r) ≫ (H.V.dualXIso M C r).hom := by
  change 𝟙 _ ≫ H.w.app (C.X (M - r)) = H.w.app (C.X (M - r)) ≫ 𝟙 _; rw [id_comp, comp_id]
lemma dualXIso_hom_wC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V (HSFormal.Compression.dualComplex A.inv M C)).X r ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.E M C r).hom (CategoryTheory.CategoryStruct.comp (H.wC (HSFormal.Compression.dualComplex A.inv M C) r) h) = CategoryTheory.CategoryStruct.comp (H.wC C (M - r)) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.V M C r).hom h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.dualXIso_hom_wC _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualXIso_hom_βCf (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (H.O.dualXIso M C r).hom ≫ H.βCf (Compression.dualComplex A.inv M C) r =
      H.βCf C (M - r) ≫ (H.V.dualXIso M C r).hom := by
  change 𝟙 _ ≫ H.β.app (C.X (M - r)) = H.β.app (C.X (M - r)) ≫ 𝟙 _; rw [id_comp, comp_id]

lemma dualXIso_hom_βCf_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V (HSFormal.Compression.dualComplex A.inv M C)).X r ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.O M C r).hom (CategoryTheory.CategoryStruct.comp (H.βCf (HSFormal.Compression.dualComplex A.inv M C) r) h) = CategoryTheory.CategoryStruct.comp (H.βCf C (M - r)) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.V M C r).hom h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.dualXIso_hom_βCf _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma uC_star_d (C : ChainComplex A ℤ) (a b : ℤ) :
    H.uC C b ≫ B.inv.star ((H.V.mapC C).d a b) = B.inv.star ((H.E.mapC C).d a b) ≫ H.uC C a :=
  InvNat.app_star_map H.u (C.d a b)
lemma uC_star_d_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (a b : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V C).X a ⟶ Z), CategoryTheory.CategoryStruct.comp (H.uC C b) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC H.V C).d a b)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC H.E C).d a b)) (CategoryTheory.CategoryStruct.comp (H.uC C a) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.uC_star_d _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma wC_star_d (C : ChainComplex A ℤ) (a b : ℤ) :
    H.wC C b ≫ B.inv.star ((H.V.mapC C).d a b) = B.inv.star ((H.E.mapC C).d a b) ≫ H.wC C a :=
  InvNat.app_star_map H.w (C.d a b)
lemma wC_star_d_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (a b : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V C).X a ⟶ Z), CategoryTheory.CategoryStruct.comp (H.wC C b) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC H.V C).d a b)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC H.E C).d a b)) (CategoryTheory.CategoryStruct.comp (H.wC C a) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.wC_star_d _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma βCf_star_d (C : ChainComplex A ℤ) (a b : ℤ) :
    H.βCf C b ≫ B.inv.star ((H.V.mapC C).d a b) = B.inv.star ((H.O.mapC C).d a b) ≫ H.βCf C a :=
  InvNat.app_star_map H.β (C.d a b)
lemma βCf_star_d_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (a b : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V C).X a ⟶ Z), CategoryTheory.CategoryStruct.comp (H.βCf C b) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC H.V C).d a b)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC H.O C).d a b)) (CategoryTheory.CategoryStruct.comp (H.βCf C a) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.βCf_star_d _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_uC_star_d (C : ChainComplex A ℤ) (a b : ℤ) :
    B.inv.star (H.uC C b) ≫ B.inv.star ((H.E.mapC C).d a b) =
      B.inv.star ((H.V.mapC C).d a b) ≫ B.inv.star (H.uC C a) :=
  InvNat.star_app_star_map H.u (C.d a b)
lemma star_uC_star_d_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (a b : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.E C).X a ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (H.uC C b)) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC H.E C).d a b)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC H.V C).d a b)) (CategoryTheory.CategoryStruct.comp (B.inv.star (H.uC C a)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_uC_star_d _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_wC_star_d (C : ChainComplex A ℤ) (a b : ℤ) :
    B.inv.star (H.wC C b) ≫ B.inv.star ((H.E.mapC C).d a b) =
      B.inv.star ((H.V.mapC C).d a b) ≫ B.inv.star (H.wC C a) :=
  InvNat.star_app_star_map H.w (C.d a b)
lemma star_wC_star_d_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (a b : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.E C).X a ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (H.wC C b)) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC H.E C).d a b)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC H.V C).d a b)) (CategoryTheory.CategoryStruct.comp (B.inv.star (H.wC C a)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_wC_star_d _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_βCf_star_d (C : ChainComplex A ℤ) (a b : ℤ) :
    B.inv.star (H.βCf C b) ≫ B.inv.star ((H.O.mapC C).d a b) =
      B.inv.star ((H.V.mapC C).d a b) ≫ B.inv.star (H.βCf C a) :=
  InvNat.star_app_star_map H.β (C.d a b)

lemma star_βCf_star_d_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (C : ChainComplex A.carrier ℤ) (a b : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.O C).X a ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (H.βCf C b)) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC H.O C).d a b)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC H.V C).d a b)) (CategoryTheory.CategoryStruct.comp (B.inv.star (H.βCf C a)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_βCf_star_d _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapH_uC {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    B.inv.star ((H.E.mapH f).f i) ≫ H.uC C i = H.uC D i ≫ B.inv.star ((H.V.mapH f).f i) :=
  (InvNat.app_star_map H.u (f.f i)).symm
lemma star_mapH_uC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH H.E f).f i)) (CategoryTheory.CategoryStruct.comp (H.uC C i) h) = CategoryTheory.CategoryStruct.comp (H.uC D i) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH H.V f).f i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_mapH_uC _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapH_wC {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    B.inv.star ((H.E.mapH f).f i) ≫ H.wC C i = H.wC D i ≫ B.inv.star ((H.V.mapH f).f i) :=
  (InvNat.app_star_map H.w (f.f i)).symm
lemma star_mapH_wC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH H.E f).f i)) (CategoryTheory.CategoryStruct.comp (H.wC C i) h) = CategoryTheory.CategoryStruct.comp (H.wC D i) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH H.V f).f i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_mapH_wC _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapH_βCf {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    B.inv.star ((H.O.mapH f).f i) ≫ H.βCf C i = H.βCf D i ≫ B.inv.star ((H.V.mapH f).f i) :=
  (InvNat.app_star_map H.β (f.f i)).symm
lemma star_mapH_βCf_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH H.O f).f i)) (CategoryTheory.CategoryStruct.comp (H.βCf C i) h) = CategoryTheory.CategoryStruct.comp (H.βCf D i) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH H.V f).f i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_mapH_βCf _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapH_star_uC {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    B.inv.star ((H.V.mapH f).f i) ≫ B.inv.star (H.uC C i) =
      B.inv.star (H.uC D i) ≫ B.inv.star ((H.E.mapH f).f i) :=
  (InvNat.star_app_star_map H.u (f.f i)).symm
lemma star_mapH_star_uC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.E C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH H.V f).f i)) (CategoryTheory.CategoryStruct.comp (B.inv.star (H.uC C i)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star (H.uC D i)) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH H.E f).f i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_mapH_star_uC _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapH_star_wC {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    B.inv.star ((H.V.mapH f).f i) ≫ B.inv.star (H.wC C i) =
      B.inv.star (H.wC D i) ≫ B.inv.star ((H.E.mapH f).f i) :=
  (InvNat.star_app_star_map H.w (f.f i)).symm
lemma star_mapH_star_wC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.E C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH H.V f).f i)) (CategoryTheory.CategoryStruct.comp (B.inv.star (H.wC C i)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star (H.wC D i)) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH H.E f).f i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_mapH_star_wC _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapH_XIsoOfEq {Φ : A ⟶ B} {C D : ChainComplex A ℤ} (f : C ⟶ D)
    {a b : ℤ} (h : a = b) :
    B.inv.star ((Φ.mapH f).f a) ≫ ((Φ.mapC C).XIsoOfEq h).hom =
      ((Φ.mapC D).XIsoOfEq h).hom ≫ B.inv.star ((Φ.mapH f).f b) :=
  (Φ.XIsoOfEq_star_map' f h).symm

lemma star_mapH_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {Φ : A ⟶ B} {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC Φ C).X b ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH Φ f).f a)) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC Φ C) h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC Φ D) h).hom (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH Φ f).f b)) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_mapH_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_fstX_star_mapC {C D : ChainComplex A ℤ} (f : C ⟶ D) {i k : ℤ}
    (hk : (ComplexShape.down ℤ).Rel i k) :
    B.inv.star (fstX (H.g D) i k hk) ≫ B.inv.star ((H.map f).f i) =
      B.inv.star ((H.E.mapH f).f k) ≫ B.inv.star (fstX (H.g C) i k hk) :=
  HalfLineData.star_fstX_star_map f hk
lemma star_fstX_star_mapC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) {i k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (H.cx C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (HomologicalComplex.homotopyCofiber.fstX (H.g D) i k hk)) (CategoryTheory.CategoryStruct.comp (B.inv.star ((H.map f).f i)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH H.E f).f k)) (CategoryTheory.CategoryStruct.comp (B.inv.star (HomologicalComplex.homotopyCofiber.fstX (H.g C) i k hk)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_fstX_star_mapC _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_sndX_star_mapC {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    B.inv.star (sndX (H.g D) i) ≫ B.inv.star ((H.map f).f i) =
      B.inv.star ((H.V.mapH f).f i) ≫ B.inv.star (sndX (H.g C) i) :=
  HalfLineData.star_sndX_star_map f i
lemma star_sndX_star_mapC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (H.cx C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (HomologicalComplex.homotopyCofiber.sndX (H.g D) i)) (CategoryTheory.CategoryStruct.comp (B.inv.star ((H.map f).f i)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH H.V f).f i)) (CategoryTheory.CategoryStruct.comp (B.inv.star (HomologicalComplex.homotopyCofiber.sndX (H.g C) i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_sndX_star_mapC _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapC_fstX {C D : ChainComplex A ℤ} (f : C ⟶ D) (i k : ℤ)
    (hk : (ComplexShape.down ℤ).Rel i k) :
    (H.map f).f i ≫ fstX (H.g D) i k hk = fstX (H.g C) i k hk ≫ (H.E.mapH f).f k :=
  HalfLineData.map_fstX f i k hk
lemma mapC_fstX_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.E D).X k ⟶ Z), CategoryTheory.CategoryStruct.comp ((H.map f).f i) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.fstX (H.g D) i k hk) h) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.fstX (H.g C) i k hk) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH H.E f).f k) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.mapC_fstX _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapC_sndX {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    (H.map f).f i ≫ sndX (H.g D) i = sndX (H.g C) i ≫ (H.V.mapH f).f i :=
  HalfLineData.map_sndX f i
lemma mapC_sndX_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V D).X i ⟶ Z), CategoryTheory.CategoryStruct.comp ((H.map f).f i) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.sndX (H.g D) i) h) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.sndX (H.g C) i) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH H.V f).f i) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.mapC_sndX _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma inrX_mapC {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    inrX (H.g C) i ≫ (H.map f).f i = (H.V.mapH f).f i ≫ inrX (H.g D) i :=
  HalfLineData.inrX_map f i

lemma inrX_mapC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (H.cx D).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inrX (H.g C) i) (CategoryTheory.CategoryStruct.comp ((H.map f).f i) h) = CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH H.V f).f i) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inrX (H.g D) i) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.inrX_mapC _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end HalfLineData

namespace HalfLineData

variable {A B : LTheory.InvCat} (H : HalfLineData A B)

variable (a b : ℚ)

abbrev cf' (X : A) : H.V.F.obj X ⟶ H.E.F.obj X :=
  a • B.inv.star (H.u.app X) + b • B.inv.star (H.w.app X)

abbrev cf (X : A) : H.E.F.obj X ⟶ H.V.F.obj X := a • H.w.app X + b • H.u.app X

variable (M : ℤ)

def T (C : ChainComplex A ℤ) (r : ℤ) :
    (H.cx C).X (M + 1 - r) ⟶ (H.cx (Compression.dualComplex A.inv M C)).X r :=
  B.inv.star (inrX (H.g C) (M + 1 - r)) ≫
      ((H.V.mapC C).XIsoOfEq (show M + 1 - r = M - (r - 1) by omega)).hom ≫
        (a • B.inv.star (H.uC C (M - (r - 1))) + b • B.inv.star (H.wC C (M - (r - 1)))) ≫
        (H.E.dualXIso M C (r - 1)).hom ≫ inlX (H.g (Compression.dualComplex A.inv M C)) (r - 1) r (by simp) +
    r.negOnePow • (B.inv.star (inlX (H.g C) (M - r) (M + 1 - r) (down_rel_sub M r)) ≫
      (a • H.wC C (M - r) + b • H.uC C (M - r)) ≫
      (H.V.dualXIso M C r).hom ≫ inrX (H.g (Compression.dualComplex A.inv M C)) r)

abbrev bdF (C : ChainComplex A ℤ) :
    Compression.dualComplex B.inv M (H.cx C) ⟶ H.cx (Compression.dualComplex A.inv M C) :=
  Compression.dualHom B.inv M (H.jC C) ≫ (H.O.mapDualIso M C).inv ≫ H.jC (Compression.dualComplex A.inv M C)

lemma T_comm (hab : a + b = 1) (C : ChainComplex A ℤ) (r r' : ℤ)
    (h : (ComplexShape.down ℤ).Rel r r') :
    H.T a b M C r ≫ (H.cx (Compression.dualComplex A.inv M C)).d r r' =
      ((Compression.dualComplex B.inv (M + 1) (H.cx C)).d r r' ≫ H.T a b M C r' :
        (H.cx C).X (M + 1 - r) ⟶ _) +
      ((H.cx C).XIsoOfEq (by simp only [ComplexShape.down_Rel] at h; omega :
        M + 1 - r = M - r')).hom ≫ (H.bdF M C).f r' := by
  obtain rfl : r' = r - 1 := by simp only [ComplexShape.down_Rel] at h; omega
  apply LTheory.cone.ext_star (J := B.inv) (H.g C) _ _ (down_rel_sub M r)
  all_goals apply ext_to_X (H.g (Compression.dualComplex A.inv M C)) (r - 1) (r - 1 - 1) (by simp)
  all_goals simp only [T, bdF]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))
  all_goals obtain rfl : b = 1 - a := by linarith
  all_goals try simp only [star_βCf_βCf'_assoc, star_βCf_βCf', comp_sub, sub_comp, comp_id,
    id_comp, assoc, sub_smul, one_smul, Linear.comp_smul, Linear.smul_comp, smul_add, smul_sub,
    neg_comp, comp_neg, comp_add, add_comp]
  all_goals abel

def δH (hab : a + b = 1) (C : ChainComplex A ℤ) : Homotopy (H.bdF M C) 0 :=
  homotopyOfTop _ (H.T a b M C) (H.T_comm a b M hab C)

lemma relTopH_δH (hab : a + b = 1) (C : ChainComplex A ℤ) (r : ℤ) :
    relTopH (H.δH a b M hab C) r = H.T a b M C r :=
  relTopH_homotopyOfTop _ _ r

def Θ (hab : a + b = 1) (C : ChainComplex A ℤ) :
    Compression.dualComplex B.inv (M + 1) (LTheory.cone (H.jC C)) ⟶ H.cx (Compression.dualComplex A.inv M C) :=
  relDualityH (H.δH a b M hab C)

lemma Θ_f (hab : a + b = 1) (C : ChainComplex A ℤ) (r : ℤ) :
    (H.Θ a b M hab C).f r = B.inv.star (inrX (H.jC C) (M + 1 - r)) ≫ H.T a b M C r +
      (r + 1).negOnePow • (B.inv.star (inlX (H.jC C) (M - r) (M + 1 - r) (down_rel_sub M r)) ≫
        (H.O.dualXIso M C r).hom ≫ H.βCf (Compression.dualComplex A.inv M C) r ≫
        inrX (H.g (Compression.dualComplex A.inv M C)) r :
          _ ⟶ (H.cx (Compression.dualComplex A.inv M C)).X r) := by
  simp only [Θ, relDualityH_f, relTopH_δH, jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, assoc]

lemma T_natural {C D : ChainComplex A ℤ} (f : C ⟶ D) (r : ℤ) :
    B.inv.star ((H.map f).f (M + 1 - r)) ≫ H.T a b M C r =
      H.T a b M D r ≫ (H.map (Compression.dualHom A.inv M f)).f r := by
  apply LTheory.cone.ext_star (J := B.inv) (H.g D) _ _ (down_rel_sub M r)
  all_goals apply ext_to_X (H.g (Compression.dualComplex A.inv M C)) r (r - 1) (by simp)
  all_goals simp only [T]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))

lemma T_natural_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (a b : ℚ) (M : ℤ) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (r : ℤ) {Z : B.carrier} (h : (H.cx (HSFormal.Compression.dualComplex A.inv M C)).X r ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star ((H.map f).f (M + 1 - r))) (CategoryTheory.CategoryStruct.comp (H.T a b M C r) h) = CategoryTheory.CategoryStruct.comp (H.T a b M D r) (CategoryTheory.CategoryStruct.comp ((H.map (HSFormal.Compression.dualHom A.inv M f)).f r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.T_natural _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma Θ_natural (hab : a + b = 1) {C D : ChainComplex A ℤ} (f : C ⟶ D) :
    Compression.dualHom B.inv (M + 1) (LTheory.coneMap (H.O.mapH f) (H.map f) (H.jC_natural f)) ≫
        H.Θ a b M hab C = H.Θ a b M hab D ≫ H.map (Compression.dualHom A.inv M f) := by
  ext r
  simp only [comp_f, dualHom_f, Θ_f, star_coneMap_f (H.jC_natural f) _ _ (down_rel_sub M r),
    add_comp, comp_add, assoc, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inlX_assoc,
    LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inlX_assoc, Linear.comp_units_smul,
    Linear.units_smul_comp, zero_comp, comp_zero, add_zero, zero_add,
    T_natural]
  ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))

lemma one_add_zero : (1 : ℚ) + 0 = 1 := by norm_num

def Θinvf (C : ChainComplex A ℤ) (r : ℤ) :
    (H.cx (Compression.dualComplex A.inv M C)).X r ⟶ (LTheory.cone (H.jC C)).X (M + 1 - r) :=
  fstX (H.g (Compression.dualComplex A.inv M C)) r (r - 1) (by simp) ≫ (H.E.dualXIso M C (r - 1)).inv ≫
      H.uC C (M - (r - 1)) ≫
      ((H.V.mapC C).XIsoOfEq (show M - (r - 1) = M + 1 - r by omega)).hom ≫
        B.inv.star (sndX (H.g C) (M + 1 - r)) ≫ B.inv.star (sndX (H.jC C) (M + 1 - r)) +
    sndX (H.g (Compression.dualComplex A.inv M C)) r ≫ (H.V.dualXIso M C r).inv ≫
      (r.negOnePow • (B.inv.star (H.wC C (M - r)) ≫
          B.inv.star (fstX (H.g C) (M + 1 - r) (M - r) (down_rel_sub M r)) ≫
            B.inv.star (sndX (H.jC C) (M + 1 - r))) +
        (r + 1).negOnePow • (B.inv.star (H.βCf C (M - r)) ≫
          B.inv.star (fstX (H.jC C) (M + 1 - r) (M - r) (down_rel_sub M r))))

set_option maxHeartbeats 400000 in
lemma Θ_Θinvf (C : ChainComplex A ℤ) (r : ℤ) :
    (H.Θ 1 0 M one_add_zero C).f r ≫ H.Θinvf M C r = 𝟙 _ := by
  have hid : 𝟙 ((LTheory.cone (H.jC C)).X (M + 1 - r)) = 𝟙 (homotopyCofiber.X (H.jC C) (M + 1 - r)) := rfl
  apply LTheory.cone.ext_star (J := B.inv) (H.jC C) _ _ (down_rel_sub M r)
  · apply ext_to_star (H.jC C) B.inv (down_rel_sub M r)
    · simp only [hid, Θ_f, Θinvf, T]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))
    · apply ext_to_star (H.g C) B.inv (down_rel_sub M r)
      all_goals simp only [hid, Θ_f, Θinvf, T]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))
  · apply LTheory.cone.ext_star (J := B.inv) (H.g C) _ _ (down_rel_sub M r)
    all_goals apply ext_to_star (H.jC C) B.inv (down_rel_sub M r)
    · simp only [hid, Θ_f, Θinvf, T]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))
    · apply ext_to_star (H.g C) B.inv (down_rel_sub M r)
      all_goals simp only [hid, Θ_f, Θinvf, T]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))
    · simp only [hid, Θ_f, Θinvf, T]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))
    · apply ext_to_star (H.g C) B.inv (down_rel_sub M r)
      · simp only [hid, Θ_f, Θinvf, T]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))
      · simp only [hid, Θ_f, Θinvf, T]; ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))

lemma Θinvf_Θ (C : ChainComplex A ℤ) (r : ℤ) :
    H.Θinvf M C r ≫ (H.Θ 1 0 M one_add_zero C).f r = 𝟙 _ := by
  have hid : 𝟙 ((H.cx (Compression.dualComplex A.inv M C)).X r) =
      𝟙 (homotopyCofiber.X (H.g (Compression.dualComplex A.inv M C)) r) := rfl
  apply ext_from_X (H.g (Compression.dualComplex A.inv M C)) (r - 1) r (by simp)
  all_goals apply ext_to_X (H.g (Compression.dualComplex A.inv M C)) r (r - 1) (by simp)
  all_goals simp only [hid, Θ_f, Θinvf, T]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))
  all_goals try simp only [star_βCf_βCf'_assoc, star_βCf_βCf', comp_sub, sub_comp, comp_id,
    id_comp, assoc, Iso.inv_hom_id]
  all_goals abel

def ΘIso (C : ChainComplex A ℤ) :
    Compression.dualComplex B.inv (M + 1) (LTheory.cone (H.jC C)) ≅ H.cx (Compression.dualComplex A.inv M C) :=
  Hom.isoOfComponents (fun r ↦ ⟨(H.Θ 1 0 M one_add_zero C).f r, H.Θinvf M C r,
    H.Θ_Θinvf M C r, H.Θinvf_Θ M C r⟩) (fun r r' _ ↦ (H.Θ 1 0 M one_add_zero C).comm r r')

@[simp]
lemma ΘIso_hom (C : ChainComplex A ℤ) : (H.ΘIso M C).hom = H.Θ 1 0 M one_add_zero C := by
  ext; rfl

def TdiffHtpy (hab : a + b = 1) (C : ChainComplex A ℤ) :
    Homotopy (relTopDiffH (H.δH a b M hab C) (H.δH 1 0 M one_add_zero C)) 0 where
  hom r r' := if hr : (ComplexShape.down ℤ).Rel r' r then
      b • r.negOnePow • (B.inv.star (inlX (H.g C) (M - r) (M + 1 - r) (down_rel_sub M r)) ≫
        (H.E.dualXIso M C r).hom ≫ inlX (H.g (Compression.dualComplex A.inv M C)) r r' hr)
    else 0
  zero r r' hr := dif_neg hr
  comm r := by
    have h₀ : (ComplexShape.down ℤ).Rel r (r - 1) := by simp
    have h₃ : (ComplexShape.down ℤ).Rel (r + 1) r := by simp
    rw [dNext_eq _ h₀, prevD_eq _ h₃, dif_pos h₀, dif_pos h₃]
    simp only [relTopDiffH_f, relTopH_δH, zero_f, add_zero]
    obtain rfl : a = 1 - b := by linarith
    apply LTheory.cone.ext_star (J := B.inv) (H.g C) _ _ (down_rel_sub M r)
    all_goals apply ext_to_X (H.g (Compression.dualComplex A.inv M C)) r (r - 1) h₀
    all_goals simp only [T]
    all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))
    all_goals (try simp only [sub_smul, one_smul])
    all_goals abel

def ΘHtpy (hab : a + b = 1) (C : ChainComplex A ℤ) :
    Homotopy (H.Θ a b M hab C) (H.Θ 1 0 M one_add_zero C) :=
  relDualityHHomotopy _ _ (H.TdiffHtpy a b M hab C)

end HalfLineData

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.HalfLinePair
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

section SymmTop

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}
  {B D : ChainComplex V ℤ} {j : B ⟶ D} {φ : Compression.dualComplex J N B ⟶ B}

lemma homotopy_hom_XIsoOfEq_right {K L : ChainComplex V ℤ} {f g : K ⟶ L} (H : Homotopy f g)
    (a : ℤ) {b b' : ℤ} (h : b = b') : H.hom a b ≫ (L.XIsoOfEq h).hom = H.hom a b' := by
  subst h; simp

lemma isSymmHomotopy_of_relTop (H : Homotopy (Compression.dualHom J N j ≫ φ ≫ j) 0)
    (h : ∀ r, J.star (LTheory.relTop H (N + 1 - r)) ≫ (LTheory.bidual J (N + 1) D).hom.f r = LTheory.relTop H r) :
    LTheory.IsSymmHomotopy J N H := by
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
  funext r r'
  by_cases hr : (ComplexShape.down ℤ).Rel r' r
  · obtain rfl : r' = r + 1 := by simp only [ComplexShape.down_Rel] at hr; omega
    have h₁ := h (r + 1)
    rw [relTop_eq H r (r + 1) rfl, relTop_eq H (N - (r + 1)) (N + 1 - (r + 1)) (by omega),
      ← homotopy_hom_XIsoOfEq_right H (N - (r + 1)) (show N - r = N + 1 - (r + 1) by omega)] at h₁
    simp only [J.star_comp, star_XIsoOfEq_hom, bidual_hom_f, assoc] at h₁
    rw [LTheory.transposeHomFamily, bidual_hom_f]
    rw [← cancel_epi (D.XIsoOfEq (show N + 1 - (r + 1) = N - r by omega)).hom, ← h₁]
    simp only [Linear.comp_units_smul, smul_smul, XIsoOfEq_inv_eq,
      ← Int.negOnePow_add]
    congr 1
    · exact negOnePow_eq_of_eq 0 (by ring)
    · simp [XIsoOfEq]
  · rw [LTheory.transposeHomFamily, H.zero r r' hr, H.zero (N - r') (N - r)
      (by simp only [ComplexShape.down_Rel] at hr ⊢; omega)]
    simp

end SymmTop

namespace HalfLineData

variable {A B : LTheory.InvCat} (H : HalfLineData A B) (a b : ℚ) (M : ℤ)

private lemma dualXIso_hom_bidual_hl {Φ : A ⟶ B} (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (Φ.dualXIso M (Compression.dualComplex A.inv M C) r).hom ≫ (Φ.mapH (LTheory.bidual A.inv M C).hom).f r =
      (r * (M - r)).negOnePow • ((Φ.dualXIso M C (M - r)).inv ≫
        ((Φ.mapC C).XIsoOfEq (show M - (M - r) = r by omega)).hom) := by
  change 𝟙 _ ≫ Φ.F.map ((r * (M - r)).negOnePow • eqToHom (congrArg C.X (by omega))) =
    (r * (M - r)).negOnePow • (𝟙 _ ≫ ((Φ.mapC C).XIsoOfEq (show M - (M - r) = r by omega)).hom)
  rw [id_comp, id_comp, Units.smul_def, Functor.map_zsmul, ← Units.smul_def,
    Φ.map_eqToHom_X' C (show M - (M - r) = r by omega)]; rfl

private lemma dualXIso_hom_bidual_hl_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {Φ : A ⟶ B} (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC Φ C).X r ⟶ Z),
  CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso Φ M (HSFormal.Compression.dualComplex A.inv M C) r).hom (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH Φ (HSFormal.LTheory.bidual A.inv M C).hom).f r) h) =
    CategoryTheory.CategoryStruct.comp
      ((r * (M - r)).negOnePow •
        CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso Φ M C (M - r)).inv
          (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC Φ C)
              (have this := Decidable.byContradiction fun (a : ¬M - (M - r) = r) => HSFormal.LTheory.HalfLineData.dualXIso_hom_bidual_hl._proof_1 M r a;
              this)).hom)
      h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.dualXIso_hom_bidual_hl _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private lemma XIsoOfEq_dualXIso_inv_hl {Φ : A ⟶ B} (M : ℤ) (C : ChainComplex A ℤ)
    {a b : ℤ} (h : a = b) :
    ((Φ.mapC (Compression.dualComplex A.inv M C)).XIsoOfEq h).hom ≫ (Φ.dualXIso M C b).inv =
      (Φ.dualXIso M C a).inv ≫ ((Φ.mapC C).XIsoOfEq (show M - a = M - b by omega)).hom := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id]

private lemma XIsoOfEq_dualXIso_inv_hl_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {Φ : A ⟶ B} (M : ℤ) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC Φ C).X (M - b) ⟶ Z),
  CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC Φ (HSFormal.Compression.dualComplex A.inv M C)) h).hom (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso Φ M C b).inv h_1) =
    CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso Φ M C a).inv
      (CategoryTheory.CategoryStruct.comp
        (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC Φ C)
            (by omega : M - a = M - b)).hom
        h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.XIsoOfEq_dualXIso_inv_hl _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private lemma uC_dualXIso_inv (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    H.uC (Compression.dualComplex A.inv M C) r ≫ (H.V.dualXIso M C r).inv =
      (H.E.dualXIso M C r).inv ≫ H.uC C (M - r) := by
  change H.u.app (C.X (M - r)) ≫ 𝟙 _ = 𝟙 _ ≫ H.u.app (C.X (M - r)); rw [id_comp, comp_id]

private lemma uC_dualXIso_inv_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V C).X (M - r) ⟶ Z), CategoryTheory.CategoryStruct.comp (H.uC (HSFormal.Compression.dualComplex A.inv M C) r) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.V M C r).inv h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.E M C r).inv (CategoryTheory.CategoryStruct.comp (H.uC C (M - r)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.uC_dualXIso_inv _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private lemma wC_dualXIso_inv (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    H.wC (Compression.dualComplex A.inv M C) r ≫ (H.V.dualXIso M C r).inv =
      (H.E.dualXIso M C r).inv ≫ H.wC C (M - r) := by
  change H.w.app (C.X (M - r)) ≫ 𝟙 _ = 𝟙 _ ≫ H.w.app (C.X (M - r)); rw [id_comp, comp_id]

private lemma wC_dualXIso_inv_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.V C).X (M - r) ⟶ Z), CategoryTheory.CategoryStruct.comp (H.wC (HSFormal.Compression.dualComplex A.inv M C) r) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.V M C r).inv h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.E M C r).inv (CategoryTheory.CategoryStruct.comp (H.wC C (M - r)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.wC_dualXIso_inv _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private lemma star_uC_dualXIso_inv (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    B.inv.star (H.uC (Compression.dualComplex A.inv M C) r) ≫ (H.E.dualXIso M C r).inv =
      (H.V.dualXIso M C r).inv ≫ B.inv.star (H.uC C (M - r)) := by
  change B.inv.star (H.u.app (C.X (M - r))) ≫ 𝟙 _ = 𝟙 _ ≫ B.inv.star (H.u.app (C.X (M - r)))
  rw [id_comp, comp_id]

private lemma star_uC_dualXIso_inv_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.E C).X (M - r) ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (H.uC (HSFormal.Compression.dualComplex A.inv M C) r)) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.E M C r).inv h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.V M C r).inv (CategoryTheory.CategoryStruct.comp (B.inv.star (H.uC C (M - r))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_uC_dualXIso_inv _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private lemma star_wC_dualXIso_inv (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    B.inv.star (H.wC (Compression.dualComplex A.inv M C) r) ≫ (H.E.dualXIso M C r).inv =
      (H.V.dualXIso M C r).inv ≫ B.inv.star (H.wC C (M - r)) := by
  change B.inv.star (H.w.app (C.X (M - r))) ≫ 𝟙 _ = 𝟙 _ ≫ B.inv.star (H.w.app (C.X (M - r)))
  rw [id_comp, comp_id]

private lemma star_wC_dualXIso_inv_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (H : HSFormal.LTheory.HalfLineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC H.E C).X (M - r) ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (H.wC (HSFormal.Compression.dualComplex A.inv M C) r)) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.E M C r).inv h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.dualXIso H.V M C r).inv (CategoryTheory.CategoryStruct.comp (B.inv.star (H.wC C (M - r))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_wC_dualXIso_inv _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma T_transpose (C : ChainComplex A ℤ) (r : ℤ) :
    B.inv.star (H.T a b M C (M + 1 - r)) ≫ (LTheory.bidual B.inv (M + 1) (H.cx C)).hom.f r =
      H.T b a M (Compression.dualComplex A.inv M C) r ≫ (H.map (LTheory.bidual A.inv M C).hom).f r := by
  apply LTheory.cone.ext_star (J := B.inv) (H.g (Compression.dualComplex A.inv M C)) _ _ (down_rel_sub M r)
  all_goals apply ext_to_X (H.g C) r (r - 1) (by simp)
  all_goals simp only [T, bidual_hom_f, B.inv.star_add, B.inv.star_comp,
    B.inv.star_units_smul, B.inv.star_star, star_rat_smul, Linear.units_smul_comp,
    Linear.comp_units_smul, assoc, add_comp, Linear.smul_comp]
  all_goals simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [inrX_eqToHom'_assoc, inlX_eqToHom'_assoc]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))
  all_goals try simp only [dualXIso_hom_bidual_hl, dualXIso_hom_bidual_hl_assoc,
    uC_dualXIso_inv_assoc, wC_dualXIso_inv_assoc, star_uC_dualXIso_inv_assoc,
    star_wC_dualXIso_inv_assoc, XIsoOfEq_dualXIso_inv_hl_assoc,
    XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom,
    uC_XIsoOfEq, wC_XIsoOfEq, star_uC_XIsoOfEq, star_wC_XIsoOfEq,
    uC_XIsoOfEq_assoc, wC_XIsoOfEq_assoc, star_uC_XIsoOfEq_assoc, star_wC_XIsoOfEq_assoc,
    Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp,
    smul_add, add_comp, comp_add, assoc]
  · rw [show (r * (M + 1 - r)).negOnePow = r.negOnePow * (r * (M - r)).negOnePow by
      rw [← Int.negOnePow_add]; congr 1; ring]
    simp only [mul_smul]
    abel
  · have e : (r * (M + 1 - r)).negOnePow * (M + 1 - r).negOnePow =
        ((r - 1) * (M - (r - 1))).negOnePow := by
      rw [← Int.negOnePow_add]; exact negOnePow_eq_of_eq (M + 1 - r) (by ring)
    simp only [smul_smul, e]
    abel

lemma δH_hom_natural (hab : a + b = 1) {C D : ChainComplex A ℤ} (f : C ⟶ D) (r r' : ℤ) :
    (Compression.dualHom B.inv M (H.map f)).f r ≫ (H.δH a b M hab C).hom r r' =
      (H.δH a b M hab D).hom r r' ≫ (H.map (Compression.dualHom A.inv M f)).f r' := by
  simp only [δH, homotopyOfTop, dualHom_f]
  split_ifs with h
  · rw [star_f_XIsoOfEq_assoc, T_natural, assoc]
  · simp

lemma isKarEquiv_map {C D : ChainComplex A ℤ} {e : C ⟶ C} {e' : D ⟶ D} {f : C ⟶ D}
    (h : LTheory.IsKarEquiv e e' f) : LTheory.IsKarEquiv (H.map e) (H.map e') (H.map f) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  exact ⟨H.map g, by rw [← map_comp, ← map_comp, hg],
    ⟨LTheory.homotopyCongr (H.htpy H₁) (map_comp _ _ _) rfl⟩,
    ⟨LTheory.homotopyCongr (H.htpy H₂) (map_comp _ _ _) rfl⟩⟩

variable {N : ℤ} (Q : LTheory.SymPoincare A.inv N)

lemma half_add_half : (1 / 2 : ℚ) + 1 / 2 = 1 := by norm_num

def δφ₀ : Homotopy (Compression.dualHom B.inv N (H.jC Q.C) ≫ (Q.map H.O).φ ≫ H.jC Q.C) 0 :=
  LTheory.homotopyCongr ((H.δH (1 / 2) (1 / 2) N half_add_half Q.C).compRight (H.map Q.φ))
    (by
      rw [bdF, assoc, assoc, ← H.jC_natural Q.φ, LTheory.SymPoincare.map_φ, LTheory.InvFunctor.mapDual_eq,
        assoc])
    (by simp)

abbrev jP : (Q.map H.O).C ⟶ H.cx Q.C := H.jC Q.C ≫ H.map Q.p

lemma jC_map_p : H.jC Q.C ≫ H.map Q.p = H.O.mapH Q.p ≫ H.jC Q.C := (H.jC_natural Q.p).symm

lemma conj_jP : Compression.dualHom B.inv N (H.jP Q) ≫ (Q.map H.O).φ ≫ H.jP Q =
    Compression.dualHom B.inv N (H.jC Q.C) ≫ (Q.map H.O).φ ≫ H.jC Q.C := by
  rw [jP, jC_map_p, dualHom_comp, assoc, ← assoc (Q.map H.O).φ]
  have := (Q.map H.O).φ_kar
  simp only [LTheory.SymPoincare.map_p] at this
  rw [← assoc (Compression.dualHom B.inv N (H.O.mapH Q.p)), ← assoc (Compression.dualHom B.inv N (H.O.mapH Q.p)),
    assoc (Compression.dualHom B.inv N (H.O.mapH Q.p)), this]

def δφ : Homotopy (Compression.dualHom B.inv N (H.jP Q) ≫ (Q.map H.O).φ ≫ H.jP Q) 0 :=
  LTheory.homotopyCongr (H.δφ₀ Q) (H.conj_jP Q).symm rfl

lemma δφ_hom (r r' : ℤ) :
    (H.δφ Q).hom r r' = (H.δH (1 / 2) (1 / 2) N half_add_half Q.C).hom r r' ≫
        (H.map Q.φ).f r' := rfl

lemma relTop_δφ (r : ℤ) :
    LTheory.relTop (H.δφ Q) r = H.T (1 / 2) (1 / 2) N Q.C r ≫ (H.map Q.φ).f r := by
  rw [← relTopH_δH H (1 / 2) (1 / 2) N half_add_half Q.C r]
  simp only [LTheory.relTop, relTopH, δφ_hom, assoc]

lemma δφ_kar (r r' : ℤ) : (Compression.dualHom B.inv N (H.map Q.p)).f r ≫ (H.δφ Q).hom r r' ≫
    (H.map Q.p).f r' = (H.δφ Q).hom r r' := by
  rw [δφ_hom]
  simp only [assoc]
  rw [reassoc_of% (H.δH_hom_natural (1 / 2) (1 / 2) N half_add_half Q.p r r'), ← comp_f,
    ← comp_f, ← map_comp, ← map_comp, Q.φ_kar]

lemma δφ_symm : LTheory.IsSymmHomotopy B.inv N (H.δφ Q) := by
  refine isSymmHomotopy_of_relTop _ fun r ↦ ?_
  rw [relTop_δφ, relTop_δφ, B.inv.star_comp, assoc, T_transpose, ← assoc, T_natural, assoc,
    ← comp_f, ← map_comp, ← LTheory.transposeHom, Q.transposeHom_φ]

lemma Op_jP : H.O.mapH Q.p ≫ H.jP Q = H.jC Q.C ≫ H.map Q.p := by
  rw [jP, ← assoc, ← jC_map_p, assoc, ← map_comp, Q.p_idem]

lemma Op_jC : H.O.mapH Q.p ≫ H.jC Q.C = H.jP Q ≫ H.map Q.p := by
  rw [jP, assoc, ← map_comp, Q.p_idem, jC_map_p]

abbrev coneIdemC : LTheory.cone (H.jC Q.C) ⟶ LTheory.cone (H.jC Q.C) :=
  LTheory.coneMap (H.O.mapH Q.p) (H.map Q.p) (H.jC_natural Q.p)

abbrev coneIdemP : LTheory.cone (H.jP Q) ⟶ LTheory.cone (H.jP Q) :=
  LTheory.coneMap (H.O.mapH Q.p) (H.map Q.p) (comm_of_kar (Q.map H.O).p_idem
    (by rw [← map_comp, Q.p_idem]) (by rw [← assoc, Op_jP, assoc, ← map_comp, Q.p_idem]))

lemma Op_idem : H.O.mapH Q.p ≫ H.O.mapH Q.p = H.O.mapH Q.p := by
  rw [← Functor.map_comp, Q.p_idem]

lemma mapp_idem : H.map Q.p ≫ H.map Q.p = H.map Q.p := by rw [← map_comp, Q.p_idem]

lemma coneIdemC_idem : H.coneIdemC Q ≫ H.coneIdemC Q = H.coneIdemC Q :=
  coneMap_idem _ (H.Op_idem Q) (H.mapp_idem Q)

lemma coneIdemP_idem : H.coneIdemP Q ≫ H.coneIdemP Q = H.coneIdemP Q :=
  coneMap_idem _ (H.Op_idem Q) (H.mapp_idem Q)

abbrev coneCP : LTheory.cone (H.jC Q.C) ⟶ LTheory.cone (H.jP Q) := LTheory.coneMap (H.O.mapH Q.p) (H.map Q.p) (H.Op_jP Q)

abbrev conePC : LTheory.cone (H.jP Q) ⟶ LTheory.cone (H.jC Q.C) := LTheory.coneMap (H.O.mapH Q.p) (H.map Q.p) (H.Op_jC Q)

lemma isKarEquiv_coneCP : LTheory.IsKarEquiv (H.coneIdemC Q) (H.coneIdemP Q) (H.coneCP Q) := by
  refine ⟨H.conePC Q, ?_, ⟨Homotopy.ofEq ?_⟩, ⟨Homotopy.ofEq ?_⟩⟩
  · simp only [coneMap_comp, H.Op_idem, H.mapp_idem]
  · simp only [coneMap_comp, H.Op_idem, H.mapp_idem]
  · simp only [coneMap_comp, H.Op_idem, H.mapp_idem]

lemma relDuality_pair : LTheory.relDuality (H.δφ Q) = Compression.dualHom B.inv (N + 1) (H.coneCP Q) ≫
    H.Θ (1 / 2) (1 / 2) N half_add_half Q.C ≫ H.map Q.φ := by
  refine relDuality_eq_relDualityH (H.δH (1 / 2) (1 / 2) N half_add_half Q.C) (H.δφ Q)
    (H.O.mapH Q.p) (H.map Q.p) (H.Op_jP Q) (H.map Q.φ) (fun r ↦ ?_) (fun r ↦ ?_)
  · rw [relTopH_δH, relTop_δφ, T_natural_assoc, ← comp_f, ← map_comp,
      LTheory.SymPoincare.dualHom_p_comp_φ]
  · have h₁ : A.inv.star (Q.p.f (N - r)) ≫ Q.φ.f r = Q.φ.f r := by
      rw [← dualHom_f, ← comp_f, Q.dualHom_p_comp_φ]
    have h₂ : Q.φ.f r ≫ Q.p.f r = Q.φ.f r := by rw [← comp_f, Q.φ_comp_p]
    have hmid : B.inv.star (H.O.F.map (Q.p.f (N - r))) ≫ H.β.app (Q.C.X (N - r)) ≫
          H.V.F.map (Q.φ.f r) =
        H.O.F.map (Q.φ.f r) ≫ H.β.app (Q.C.X r) ≫ H.V.F.map (Q.p.f r) := by
      rw [← InvNat.app_star_map_assoc, ← H.V.map_star, ← Functor.map_comp, h₁,
        ← InvNat.app_map_assoc, ← Functor.map_comp, h₂]
    have hjC : ∀ D r, (H.jC D).f r = H.βCf D r ≫ inrX (H.g D) r := fun _ _ ↦ rfl
    rw [LTheory.SymPoincare.map_φ, LTheory.InvFunctor.mapDual_f, jP, comp_f, hjC, hjC]
    simp only [assoc, inrX_mapC]
    have hL : B.inv.star ((H.O.mapH Q.p).f (N - r)) ≫ (H.O.mapDualIso N Q.C).inv.f r ≫
        H.βCf (Compression.dualComplex A.inv N Q.C) r ≫ (H.V.mapH Q.φ).f r =
        H.O.F.map (Q.φ.f r) ≫ H.βCf Q.C r ≫ (H.V.mapH Q.p).f r := by
      change B.inv.star (H.O.F.map (Q.p.f (N - r))) ≫ 𝟙 _ ≫ H.β.app (Q.C.X (N - r)) ≫
          H.V.F.map (Q.φ.f r) =
        H.O.F.map (Q.φ.f r) ≫ H.β.app (Q.C.X r) ≫ H.V.F.map (Q.p.f r)
      rw [id_comp]
      exact hmid
    have hL' := (reassoc_of% hL) (inrX (H.g Q.C) r)
    erw [assoc, assoc] at hL'
    exact hL'

lemma isKarEquiv_Θ1 : LTheory.IsKarEquiv (Compression.dualHom B.inv (N + 1) (H.coneIdemC Q))
    (H.map (Compression.dualHom A.inv N Q.p)) (H.Θ 1 0 N one_add_zero Q.C) := by
  have hn := H.Θ_natural 1 0 N one_add_zero Q.p
  have hinv : (H.ΘIso N Q.C).inv ≫ Compression.dualHom B.inv (N + 1) (H.coneIdemC Q) =
      H.map (Compression.dualHom A.inv N Q.p) ≫ (H.ΘIso N Q.C).inv := by
    rw [Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv, ΘIso_hom]
    exact hn
  have hp : H.map (Compression.dualHom A.inv N Q.p) ≫ H.map (Compression.dualHom A.inv N Q.p) =
      H.map (Compression.dualHom A.inv N Q.p) := by rw [← map_comp, ← dualHom_comp, Q.p_idem]
  refine ⟨H.map (Compression.dualHom A.inv N Q.p) ≫ (H.ΘIso N Q.C).inv, ?_, ⟨Homotopy.ofEq ?_⟩,
    ⟨Homotopy.ofEq ?_⟩⟩
  · rw [assoc, hinv, reassoc_of% hp, reassoc_of% hp]
  · rw [assoc, ← ΘIso_hom, Iso.inv_hom_id, comp_id]
  · rw [← assoc, ← hn, assoc, ← ΘIso_hom, Iso.hom_inv_id, comp_id]

lemma isKarEquiv_Θs : LTheory.IsKarEquiv (Compression.dualHom B.inv (N + 1) (H.coneIdemC Q))
    (H.map (Compression.dualHom A.inv N Q.p)) (H.Θ (1 / 2) (1 / 2) N half_add_half Q.C) :=
  (H.isKarEquiv_Θ1 Q).of_homotopy (H.ΘHtpy (1 / 2) (1 / 2) N half_add_half Q.C).symm

lemma poincare_pair :
    LTheory.IsKarEquiv (Compression.dualHom B.inv (N + 1) (H.coneIdemP Q)) (H.map Q.p) (LTheory.relDuality (H.δφ Q)) := by
  have hp' : H.map (Compression.dualHom A.inv N Q.p) ≫ H.map (Compression.dualHom A.inv N Q.p) =
      H.map (Compression.dualHom A.inv N Q.p) := by rw [← map_comp, ← dualHom_comp, Q.p_idem]
  rw [relDuality_pair]
  exact (H.isKarEquiv_coneCP Q).dualHom.comp ((H.isKarEquiv_Θs Q).comp
    (H.isKarEquiv_map Q.poincare) (dualHom_idem (H.coneIdemC_idem Q)) hp' (H.mapp_idem Q))
    (dualHom_idem (H.coneIdemP_idem Q)) (dualHom_idem (H.coneIdemC_idem Q)) (H.mapp_idem Q)

abbrev pair : LTheory.PairOn (Q.map H.O) where
  D := H.cx Q.C
  pD := H.map Q.p
  pD_idem := H.mapp_idem Q
  support := by simpa using H.map_supportedIn Q.support
  j := H.jP Q
  j_kar := by
    change H.O.mapH Q.p ≫ H.jP Q ≫ H.map Q.p = H.jP Q
    rw [← assoc, Op_jP, assoc, ← map_comp, Q.p_idem]
  δφ := H.δφ Q
  δφ_kar := H.δφ_kar Q
  symm := H.δφ_symm Q
  poincare := H.poincare_pair Q

@[simp] lemma pair_D : (H.pair Q).D = H.cx Q.C := rfl
@[simp] lemma pair_pD : (H.pair Q).pD = H.map Q.p := rfl
@[simp] lemma pair_j : (H.pair Q).j = H.jC Q.C ≫ H.map Q.p := rfl
lemma pair_δφ_hom (r r' : ℤ) : (H.pair Q).δφ.hom r r' =
    (H.δH (1 / 2) (1 / 2) N half_add_half Q.C).hom r r' ≫ (H.map Q.φ).f r' := rfl

end HalfLineData

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.HalfLineCZ
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

namespace CZ

variable (A : LTheory.InvCat)

abbrev Δc : A ⟶ A.cz := (CZ.lineData A).Δ

section Mat

variable {A}

abbrev sh (X : A) : (Δc A).F.obj X ⟶ (Δc A).F.obj X := (CZ.lineData A).s.iso.hom.app X

abbrev shi (X : A) : (Δc A).F.obj X ⟶ (Δc A).F.obj X := (CZ.lineData A).s.iso.inv.app X

abbrev χ (X : A) (p : ℤ → Prop) [DecidablePred p] : (Δc A).F.obj X ⟶ (Δc A).F.obj X :=
  (CZ.cut ((Δc A).F.obj X) p).idem

lemma χ_eq (X : A) (p : ℤ → Prop) [DecidablePred p] :
    χ X p = CZ.diag (X := CZ.constObj A X) (Y := CZ.constObj A X) fun v ↦ if p v then 𝟙 X else 0 :=
  cut_idem _ p

lemma diag_shift_diag_apply (X : A) (d e : ℤ → (X ⟶ X)) (k w v : ℤ) :
    (CZ.diag (X := CZ.constObj A X) (Y := CZ.constObj A X) d ≫ CZ.constShift k X ≫
      CZ.diag (X := CZ.constObj A X) (Y := CZ.constObj A X) e).1 w v =
        if w = v + k then d v ≫ e w else 0 := by
  rw [diag_comp_apply, comp_diag_apply, shift_apply]
  split_ifs <;> simp

lemma diag_shift_apply (X : A) (d : ℤ → (X ⟶ X)) (k w v : ℤ) :
    (CZ.diag (X := CZ.constObj A X) (Y := CZ.constObj A X) d ≫ CZ.constShift k X).1 w v =
        if w = v + k then d v else 0 := by
  rw [diag_comp_apply, shift_apply]
  split_ifs <;> simp

lemma idem_constShift_idem (X : A) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    (k : ℤ) (h : ∀ v, p v → q (v + k)) :
    χ X p ≫ CZ.constShift k X ≫ χ X q = χ X p ≫ CZ.constShift k X := by
  apply CZ.hom_ext; intro w v
  erw [χ_eq, χ_eq, diag_shift_diag_apply, diag_shift_apply]
  split_ifs with h₁ h₂ h₃ <;> first | rfl | (subst h₁; exact absurd (h v h₂) h₃) | simp

lemma idem_constShift_idem_eq_zero (X : A) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    (k : ℤ) (h : ∀ v, p v → ¬ q (v + k)) :
    χ X p ≫ CZ.constShift k X ≫ χ X q = 0 := by
  apply CZ.hom_ext; intro w v
  erw [χ_eq, χ_eq, diag_shift_diag_apply]
  split_ifs with h₁ h₂ h₃ <;> first | rfl | (subst h₁; exact absurd h₃ (h v h₂)) | (simp; try rfl)

lemma idem_sh_idem (X : A) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ v, p v → q (v + 1)) : χ X p ≫ sh X ≫ χ X q = χ X p ≫ sh X :=
  idem_constShift_idem X p q 1 h

lemma idem_sh_idem_assoc : ∀ {A : HSFormal.LTheory.InvCat} (X : A.carrier) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q], (∀ (v : ℤ), p v → q (v + 1)) → ∀ {Z : HSFormal.LTheory.CZ.Obj A} (h : (HSFormal.LTheory.CZ.Δc A).F.obj X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ X p) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.sh X) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ X q) h)) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ X p) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.sh X) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.idem_sh_idem _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma idem_shi_idem (X : A) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ v, p v → q (v + -1)) : χ X p ≫ shi X ≫ χ X q = χ X p ≫ shi X :=
  idem_constShift_idem X p q (-1) h

lemma idem_shi_idem_assoc : ∀ {A : HSFormal.LTheory.InvCat} (X : A.carrier) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q], (∀ (v : ℤ), p v → q (v + -1)) → ∀ {Z : HSFormal.LTheory.CZ.Obj A} (h : (HSFormal.LTheory.CZ.Δc A).F.obj X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ X p) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.shi X) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ X q) h)) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ X p) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.shi X) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.idem_shi_idem _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma idem_sh_idem_eq_zero (X : A) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ v, p v → ¬ q (v + 1)) : χ X p ≫ sh X ≫ χ X q = 0 :=
  idem_constShift_idem_eq_zero X p q 1 h

lemma idem_shi_idem_eq_zero (X : A) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ v, p v → ¬ q (v + -1)) : χ X p ≫ shi X ≫ χ X q = 0 :=
  idem_constShift_idem_eq_zero X p q (-1) h

lemma shift_diag_apply (X : A) (e : ℤ → (X ⟶ X)) (k w v : ℤ) :
    (CZ.constShift k X ≫ CZ.diag (X := CZ.constObj A X) (Y := CZ.constObj A X) e).1 w v =
        if w = v + k then e w else 0 := by
  rw [comp_diag_apply, shift_apply]
  split_ifs <;> simp

lemma constShift_idem (X : A) (q : ℤ → Prop) [DecidablePred q] (k : ℤ) :
    (CZ.constShift k X : (Δc A).F.obj X ⟶ (Δc A).F.obj X) ≫ χ X q =
      χ X (fun v ↦ q (v + k)) ≫ CZ.constShift k X := by
  apply CZ.hom_ext; intro w v
  erw [χ_eq, χ_eq, diag_shift_apply, shift_diag_apply]
  split_ifs with h₁ h₂ h₃ h₃ <;>
    first
    | rfl
    | (subst h₁; exact absurd h₃ h₂)
    | (subst h₁; exact absurd h₂ h₃)

lemma shi_idem (X : A) (q : ℤ → Prop) [DecidablePred q] :
    shi X ≫ χ X q = χ X (fun v ↦ q (v + -1)) ≫ shi X :=
  constShift_idem X q (-1)

lemma shi_idem_assoc : ∀ {A : HSFormal.LTheory.InvCat} (X : A.carrier) (q : ℤ → Prop) [DecidablePred q] {Z : HSFormal.LTheory.CZ.Obj A} (h : (HSFormal.LTheory.CZ.Δc A).F.obj X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.shi X) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ X q) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ X fun (v : ℤ) => q (v + -1)) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.shi X) h) := by
  intro _p0 _p1 _p2 _p3 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.shi_idem _p0 _p1 _p2 _p3) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma idem_eq_zero (X : A) (p : ℤ → Prop) [DecidablePred p] (h : ∀ v, ¬ p v) : χ X p = 0 := by
  rw [χ_eq]
  exact (diag_ext fun v ↦ by simp [h v]).trans diag_zero

lemma idem_idem (X : A) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    (r : ℤ → Prop) [DecidablePred r] (h : ∀ v, (p v ∧ q v) ↔ r v) :
    χ X p ≫ χ X q = χ X r := by
  rw [χ_eq, χ_eq, χ_eq]; erw [diag_comp_diag]
  refine diag_ext fun v ↦ ?_
  by_cases hp : p v <;> by_cases hq : q v <;> simp [hp, hq, ← h v]

lemma idem_idem_assoc : ∀ {A : HSFormal.LTheory.InvCat} (X : A.carrier) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q] (r : ℤ → Prop) [DecidablePred r], (∀ (v : ℤ), p v ∧ q v ↔ r v) → ∀ {Z : HSFormal.LTheory.CZ.Obj A} (h : (HSFormal.LTheory.CZ.Δc A).F.obj X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ X p) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ X q) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ X r) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.idem_idem _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma idem_add_idem (X : A) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    (r : ℤ → Prop) [DecidablePred r] (h : ∀ v, (p v ∨ q v) ↔ r v) (h' : ∀ v, ¬ (p v ∧ q v)) :
    χ X p + χ X q = χ X r := by
  rw [χ_eq, χ_eq, χ_eq]; erw [← diag_add]
  refine diag_ext fun v ↦ ?_
  by_cases hp : p v <;> by_cases hq : q v
  · exact absurd ⟨hp, hq⟩ (h' v)
  all_goals simp [hp, hq, ← h v]

lemma idem_eq_id (X : A) (p : ℤ → Prop) [DecidablePred p] (h : ∀ v, p v) : χ X p = 𝟙 _ := by
  rw [χ_eq]
  exact (diag_ext fun v ↦ by simp [h v]).trans (diag_id _)

lemma idem_Δmap {X Y : A} (f : X ⟶ Y) (p : ℤ → Prop) [DecidablePred p] :
    χ X p ≫ (Δc A).F.map f = (Δc A).F.map f ≫ χ Y p := by
  rw [χ_eq, χ_eq]
  change CZ.diag _ ≫ CZ.diag _ = CZ.diag _ ≫ CZ.diag _
  erw [diag_comp_diag, diag_comp_diag]
  exact diag_ext fun v ↦ by
    split_ifs
    · erw [comp_id, id_comp]
    · erw [comp_zero, zero_comp]

lemma idem_Δmap_assoc : ∀ {A : HSFormal.LTheory.InvCat} {X Y : A.carrier} (f : X ⟶ Y) (p : ℤ → Prop) [DecidablePred p] {Z : HSFormal.LTheory.CZ.Obj A} (h : (HSFormal.LTheory.CZ.Δc A).F.obj Y ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ X p) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.CZ.Δc A).F.map f) h) = CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.CZ.Δc A).F.map f) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.χ Y p) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.idem_Δmap _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ιE_idem {X : A.cz} (p : ℤ → Prop) [DecidablePred p] :
    (CZ.cut X p).ιE ≫ (CZ.cut X p).idem = (CZ.cut X p).ιE := by
  rw [HSFormal.Splitting.idem, ← assoc, (CZ.cut X p).ιE_πE, id_comp]

lemma ιE_idem_assoc : ∀ {A : HSFormal.LTheory.InvCat} {X : A.cz.carrier} (p : ℤ → Prop) [DecidablePred p] {Z : HSFormal.LTheory.CZ.Obj A} (h : X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut X p).ιE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut X p).idem h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut X p).ιE h := by
  intro _p0 _p1 _p2 _p3 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.ιE_idem _p0 _p1 _p2 _p3) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma idem_πE {X : A.cz} (p : ℤ → Prop) [DecidablePred p] :
    (CZ.cut X p).idem ≫ (CZ.cut X p).πE = (CZ.cut X p).πE := by
  rw [HSFormal.Splitting.idem, assoc, (CZ.cut X p).ιE_πE, comp_id]

lemma πE_ιE {X : A.cz} (p : ℤ → Prop) [DecidablePred p] :
    (CZ.cut X p).πE ≫ (CZ.cut X p).ιE = (CZ.cut X p).idem := by rw [HSFormal.Splitting.idem]

lemma πE_ιE_assoc : ∀ {A : HSFormal.LTheory.InvCat} {X : A.cz.carrier} (p : ℤ → Prop) [DecidablePred p] {Z : HSFormal.LTheory.CZ.Obj A} (h : X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut X p).πE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut X p).ιE h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut X p).idem h := by
  intro _p0 _p1 _p2 _p3 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.πE_ιE _p0 _p1 _p2 _p3) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma idem_idem_self {X : A.cz} (p : ℤ → Prop) [DecidablePred p] :
    (CZ.cut X p).idem ≫ (CZ.cut X p).idem = (CZ.cut X p).idem := by
  rw [HSFormal.Splitting.idem, assoc, reassoc_of% (CZ.cut X p).ιE_πE]

lemma cut_ext {X Y : A.cz} (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    {F G : (CZ.cut X p).E ⟶ (CZ.cut Y q).E}
    (h : (CZ.cut X p).πE ≫ F ≫ (CZ.cut Y q).ιE = (CZ.cut X p).πE ≫ G ≫ (CZ.cut Y q).ιE) : F = G := by
  have e (K : (CZ.cut X p).E ⟶ (CZ.cut Y q).E) :
      K = (CZ.cut X p).ιE ≫ ((CZ.cut X p).πE ≫ K ≫ (CZ.cut Y q).ιE) ≫ (CZ.cut Y q).πE := by
    have h₁ := (CZ.cut X p).ιE_πE
    have h₂ := (CZ.cut Y q).ιE_πE
    simp only [assoc, reassoc_of% h₁, h₂, comp_id]
  rw [e F, e G, h]

end Mat

section HalfF

variable (p : ℤ → Prop) [DecidablePred p]

abbrev halfObj (X : A) : A.cz := (CZ.cut ((Δc A).F.obj X) p).E

def halfMap {X Y : A} (f : X ⟶ Y) : halfObj A p X ⟶ halfObj A p Y :=
  (CZ.cut ((Δc A).F.obj X) p).ιE ≫ (Δc A).F.map f ≫ (CZ.cut ((Δc A).F.obj Y) p).πE

lemma halfMap_id (X : A) : halfMap A p (𝟙 X) = 𝟙 _ := by
  rw [halfMap, CategoryTheory.Functor.map_id, id_comp, (CZ.cut _ p).ιE_πE]

lemma halfMap_comp {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    halfMap A p (f ≫ g) = halfMap A p f ≫ halfMap A p g := by
  simp only [halfMap, CategoryTheory.Functor.map_comp, assoc]
  rw [πE_ιE_assoc, idem_Δmap_assoc, idem_πE]

lemma halfMap_add {X Y : A} (f g : X ⟶ Y) : halfMap A p (f + g) = halfMap A p f
    + halfMap A p g := by
  simp [halfMap, CategoryTheory.Functor.map_add, add_comp, comp_add]

lemma halfMap_star {X Y : A} (f : X ⟶ Y) :
    halfMap A p (A.inv.star f) = A.cz.inv.star (halfMap A p f) := by
  rw [halfMap, halfMap, A.cz.inv.star_comp, A.cz.inv.star_comp, star_cut_ιE, star_cut_πE,
    (Δc A).map_star, assoc]

abbrev halfF : A ⟶ A.cz where
  F :=
    { obj := halfObj A p
      map := halfMap A p
      map_id := halfMap_id A p
      map_comp := halfMap_comp A p }
  additive := ⟨fun {_ _ f g} ↦ halfMap_add A p f g⟩
  map_star := halfMap_star A p

@[simp] lemma halfF_obj (X : A) : (halfF A p).F.obj X = halfObj A p X := rfl

lemma halfF_map {X Y : A} (f : X ⟶ Y) : (halfF A p).F.map f = halfMap A p f := rfl

def κ : (halfF A p).F ⟶ (Δc A).F where
  app X := (CZ.cut ((Δc A).F.obj X) p).ιE
  naturality {X Y} f := by
    change halfMap A p f ≫ _ = _
    rw [halfMap, assoc, assoc, πE_ιE, ← idem_Δmap, ιE_idem_assoc]

@[simp] lemma κ_app (X : A) : (κ A p).app X = (CZ.cut ((Δc A).F.obj X) p).ιE := rfl

variable (q : ℤ → Prop) [DecidablePred q]

def cutNat (M : ∀ X : A, (Δc A).F.obj X ⟶ (Δc A).F.obj X)
    (hM : ∀ {X Y : A} (f : X ⟶ Y), (Δc A).F.map f ≫ M Y = M X ≫ (Δc A).F.map f) :
    (halfF A p).F ⟶ (halfF A q).F where
  app X := (CZ.cut ((Δc A).F.obj X) p).ιE ≫ M X ≫ (CZ.cut ((Δc A).F.obj X) q).πE
  naturality {X Y} f := by
    change halfMap A p f ≫ _ = _ ≫ halfMap A q f
    dsimp only [halfMap]
    erw [assoc, assoc, assoc, assoc, πE_ιE_assoc, πE_ιE_assoc, ← idem_Δmap_assoc f p, ιE_idem_assoc, idem_Δmap_assoc f q, idem_πE, reassoc_of% (hM f)]

lemma cutNat_app (M : ∀ X : A, (Δc A).F.obj X ⟶ (Δc A).F.obj X)
    (hM : ∀ {X Y : A} (f : X ⟶ Y), (Δc A).F.map f ≫ M Y = M X ≫ (Δc A).F.map f) (X : A) :
    (cutNat A p q M hM).app X =
      (CZ.cut ((Δc A).F.obj X) p).ιE ≫ M X ≫ (CZ.cut ((Δc A).F.obj X) q).πE := rfl

end HalfF

section Entries

variable {A}

lemma cs_comp_apply (k : ℤ) (X : A) {Y : A.cz} (g : (Δc A).F.obj X ⟶ Y) (w v : ℤ) :
    ((CZ.constShift k X : (Δc A).F.obj X ⟶ (Δc A).F.obj X) ≫ g).1 w v = g.1 w (v + k) := by
  erw [comp_apply, finsum_eq_single _ (v + k) fun u hu ↦ by simp [hu]]
  simp

lemma χ_comp_apply (X : A) (p : ℤ → Prop) [DecidablePred p] {Y : A.cz}
    (g : (Δc A).F.obj X ⟶ Y) (w v : ℤ) :
    (χ X p ≫ g).1 w v = if p v then g.1 w v else 0 := by
  rw [χ_eq]; erw [diag_comp_apply]
  split_ifs <;> ((try erw [id_comp]); (try erw [zero_comp]); (try rfl))

lemma χ_apply (X : A) (p : ℤ → Prop) [DecidablePred p] (w v : ℤ) :
    (χ X p).1 w v = if p v ∧ w = v then 𝟙 X else 0 := by
  rw [χ_eq]
  by_cases h : v = w
  · subst h; rw [diag_apply_self]; simp
  · rw [diag_apply_ne _ h]; simp [Ne.symm h]

lemma add_Δ_apply {X Y : A.cz} (f g : X ⟶ Y) (w v : ℤ) : (f + g).1 w v = f.1 w v + g.1 w v := rfl

lemma comp_sandwich {X : A} (p q r : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] (M₁ M₂ : (Δc A).F.obj X ⟶ (Δc A).F.obj X) :
    ((CZ.cut ((Δc A).F.obj X) p).ιE ≫ M₁ ≫ (CZ.cut ((Δc A).F.obj X) q).πE) ≫
        ((CZ.cut ((Δc A).F.obj X) q).ιE ≫ M₂ ≫ (CZ.cut ((Δc A).F.obj X) r).πE) =
      (CZ.cut ((Δc A).F.obj X) p).ιE ≫ (χ X p ≫ M₁ ≫ χ X q ≫ M₂ ≫ χ X r) ≫
        (CZ.cut ((Δc A).F.obj X) r).πE := by
  simp only [assoc]
  rw [πE_ιE_assoc, idem_πE, ιE_idem_assoc]

lemma id_sandwich {X : A} (p : ℤ → Prop) [DecidablePred p] :
    𝟙 ((CZ.cut ((Δc A).F.obj X) p).E) =
      (CZ.cut ((Δc A).F.obj X) p).ιE ≫ χ X p ≫ (CZ.cut ((Δc A).F.obj X) p).πE := by
  rw [ιE_idem_assoc, (CZ.cut _ p).ιE_πE]

lemma zero_sandwich {X : A} (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q] :
    (0 : (CZ.cut ((Δc A).F.obj X) p).E ⟶ (CZ.cut ((Δc A).F.obj X) q).E) =
      (CZ.cut ((Δc A).F.obj X) p).ιE ≫ 0 ≫ (CZ.cut ((Δc A).F.obj X) q).πE := by
  simp

end Entries

section Neg

abbrev leF (c : ℤ) : A ⟶ A.cz := halfF A (fun v ↦ v ≤ c)

def βNat (p : ℤ → Prop) [DecidablePred p] : (CZ.atZero A).F ⟶ (halfF A p).F where
  app X := ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫ 𝟙 _ ≫ (CZ.cut ((Δc A).F.obj X) p).πE :
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).E ⟶ _)
  naturality {X Y} f :=
    (cutNat A (fun v ↦ v = 0) p (fun X ↦ 𝟙 _) (fun f ↦ by simp)).naturality f

lemma βNat_app (p : ℤ → Prop) [DecidablePred p] (X : A) :
    (βNat A p).app X =
      (CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫ 𝟙 _ ≫ (CZ.cut ((Δc A).F.obj X) p).πE :=
  rfl

lemma sandwich_congr {X : A} (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    {M M' : (Δc A).F.obj X ⟶ (Δc A).F.obj X} (h : M = M') :
    (CZ.cut ((Δc A).F.obj X) p).ιE ≫ M ≫ (CZ.cut ((Δc A).F.obj X) q).πE =
      (CZ.cut ((Δc A).F.obj X) p).ιE ≫ M' ≫ (CZ.cut ((Δc A).F.obj X) q).πE := by rw [h]

variable {A}

lemma star_ιE' (X : A.cz) (p : ℤ → Prop) [DecidablePred p] :
    (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star (CZ.cut X p).ιE = (CZ.cut X p).πE := star_cut_ιE X p

lemma star_πE' (X : A.cz) (p : ℤ → Prop) [DecidablePred p] :
    (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star (CZ.cut X p).πE = (CZ.cut X p).ιE := star_cut_πE X p

lemma star_sh (X : A) : (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star (sh X) = shi X :=
  (CZ.lineData A).star_s_hom X

lemma comp_star_sandwich {X : A} (p q r : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] (M₁ M₂ : (Δc A).F.obj X ⟶ (Δc A).F.obj X) :
    ((CZ.cut ((Δc A).F.obj X) p).ιE ≫ M₁ ≫ (CZ.cut ((Δc A).F.obj X) q).πE) ≫
        (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star
          ((CZ.cut ((Δc A).F.obj X) r).ιE ≫ M₂ ≫ (CZ.cut ((Δc A).F.obj X) q).πE) =
      (CZ.cut ((Δc A).F.obj X) p).ιE ≫ (χ X p ≫ M₁ ≫ χ X q ≫
        (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star M₂ ≫ χ X r) ≫ (CZ.cut ((Δc A).F.obj X) r).πE := by
  rw [Compression.StrictInvolution.star_comp, Compression.StrictInvolution.star_comp, star_ιE', star_πE']
  simp only [assoc]
  rw [πE_ιE_assoc, idem_πE, ιE_idem_assoc]

lemma star_comp_sandwich {X : A} (p q r : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] (M₁ M₂ : (Δc A).F.obj X ⟶ (Δc A).F.obj X) :
    (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star
          ((CZ.cut ((Δc A).F.obj X) q).ιE ≫ M₁ ≫ (CZ.cut ((Δc A).F.obj X) p).πE) ≫
        ((CZ.cut ((Δc A).F.obj X) q).ιE ≫ M₂ ≫ (CZ.cut ((Δc A).F.obj X) r).πE) =
      (CZ.cut ((Δc A).F.obj X) p).ιE ≫ (χ X p ≫ (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star M₁ ≫
        χ X q ≫ M₂ ≫ χ X r) ≫ (CZ.cut ((Δc A).F.obj X) r).πE := by
  rw [Compression.StrictInvolution.star_comp, Compression.StrictInvolution.star_comp, star_ιE', star_πE']
  simp only [assoc]
  rw [πE_ιE_assoc, idem_πE, ιE_idem_assoc]

lemma star_id' (X : A.cz) : (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star (𝟙 X) = 𝟙 X :=
  Compression.StrictInvolution.star_id _ X

variable (A)

section NegRel

variable {A} (X : A)

lemma neg_u_star : ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫ sh X ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) ≫
        (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫
            sh X ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) = 𝟙 _ := by
  rw [comp_star_sandwich]
  refine (sandwich_congr _ _ _ ?_).trans (id_sandwich _).symm
  rw [star_sh, idem_sh_idem_assoc X _ _ (fun v hv ↦ by omega),
    LTheory.LineData.s_hom_inv_assoc, idem_idem_self]

lemma neg_star_u : (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((CZ.cut ((Δc A).F.obj X)
    (fun v ↦ v ≤ -1)).ιE ≫ sh X ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) ≫
        ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫ sh X ≫
            (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) = 𝟙 _ := by
  rw [star_comp_sandwich]
  refine (sandwich_congr _ _ _ ?_).trans (id_sandwich _).symm
  rw [star_sh, idem_shi_idem_assoc X _ _ (fun v hv ↦ by omega),
    LTheory.LineData.s_inv_hom_assoc, idem_idem_self]

lemma neg_w_star : ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫ 𝟙 _ ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) ≫
        (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫
            𝟙 _ ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) = 𝟙 _ := by
  rw [comp_star_sandwich]
  refine (sandwich_congr _ _ _ ?_).trans (id_sandwich _).symm
  rw [star_id', id_comp, id_comp, idem_idem_assoc X _ _ (fun v ↦ v ≤ -1)
    (fun v ↦ by (try dsimp only); omega), idem_idem_self]

lemma neg_β_star : ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫ 𝟙 _ ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) ≫
        (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫
            𝟙 _ ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) = 𝟙 _ := by
  rw [comp_star_sandwich]
  refine (sandwich_congr _ _ _ ?_).trans (id_sandwich _).symm
  rw [star_id', id_comp, id_comp, idem_idem_assoc X _ _ (fun v ↦ v = 0)
    (fun v ↦ by (try dsimp only); omega), idem_idem_self]

lemma neg_w_star_β : ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫ 𝟙 _ ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) ≫
        (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫
            𝟙 _ ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) = 0 := by
  rw [comp_star_sandwich]
  refine (sandwich_congr _ _ _ ?_).trans (zero_sandwich _ _).symm
  rw [star_id', id_comp, id_comp, idem_idem_assoc X _ _ (fun v ↦ v ≤ -1)
    (fun v ↦ by (try dsimp only); omega), idem_idem X _ _ (fun v ↦ v ≤ -1 ∧ v = 0)
    (fun v ↦ Iff.rfl), idem_eq_zero X _ (fun v h ↦ by omega)]

lemma neg_total : (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((CZ.cut ((Δc A).F.obj X)
    (fun v ↦ v ≤ -1)).ιE ≫ 𝟙 _ ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) ≫
        ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫ 𝟙 _ ≫
            (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) +
    (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫ 𝟙 _ ≫
        (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) ≫ ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫
            𝟙 _ ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) = 𝟙 _ := by
  rw [star_comp_sandwich, star_comp_sandwich, ← comp_add, ← add_comp]
  refine (sandwich_congr _ _ _ ?_).trans (id_sandwich _).symm
  rw [star_id']
  simp only [id_comp]
  rw [idem_idem_assoc X _ _ (fun v ↦ v ≤ -1) (fun v ↦ by (try dsimp only); omega),
    idem_idem X _ _ (fun v ↦ v ≤ -1) (fun v ↦ by (try dsimp only); omega),
    idem_idem_assoc X _ _ (fun v ↦ v = 0) (fun v ↦ by (try dsimp only); omega),
    idem_idem X _ _ (fun v ↦ v = 0) (fun v ↦ by (try dsimp only); omega),
    idem_add_idem X _ _ (fun v ↦ v ≤ 0) (fun v ↦ by (try dsimp only); omega)
      (fun v ↦ by omega)]

end NegRel

abbrev negLine : HalfLineData A A.cz where
  E := leF A (-1)
  V := leF A 0
  O := CZ.atZero A
  u := cutNat A (fun v ↦ v ≤ -1) (fun v ↦ v ≤ 0) (fun X ↦ sh X)
    (fun f ↦ (CZ.lineData A).s_hom_nat f)
  w := cutNat A (fun v ↦ v ≤ -1) (fun v ↦ v ≤ 0) (fun X ↦ 𝟙 _) (fun f ↦ by simp)
  β := βNat A (fun v ↦ v ≤ 0)
  u_star X := neg_u_star X
  star_u X := neg_star_u X
  w_star X := neg_w_star X
  β_star X := neg_β_star X
  w_star_β X := neg_w_star_β X
  total X := neg_total X

end Neg

section Pos

abbrev geF : A ⟶ A.cz := halfF A (fun v ↦ 0 ≤ v)

section PosRel

variable {A} (X : A)

lemma pos_w_star : ((CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).ιE ≫ sh X ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE) ≫
        (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).ιE ≫
            sh X ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE) = 𝟙 _ := by
  rw [comp_star_sandwich]
  refine (sandwich_congr _ _ _ ?_).trans (id_sandwich _).symm
  rw [star_sh, idem_sh_idem_assoc X _ _ (fun v hv ↦ by omega),
    LTheory.LineData.s_hom_inv_assoc, idem_idem_self]

lemma pos_β_star : ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫ 𝟙 _ ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE) ≫
        (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫
            𝟙 _ ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE) = 𝟙 _ := by
  rw [comp_star_sandwich]
  refine (sandwich_congr _ _ _ ?_).trans (id_sandwich _).symm
  rw [star_id', id_comp, id_comp, idem_idem_assoc X _ _ (fun v ↦ v = 0)
    (fun v ↦ by (try dsimp only); omega), idem_idem_self]

lemma pos_w_star_β : ((CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).ιE ≫ sh X ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE) ≫
        (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫
            𝟙 _ ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE) = 0 := by
  rw [comp_star_sandwich]
  refine (sandwich_congr _ _ _ ?_).trans (zero_sandwich _ _).symm
  rw [star_id', id_comp, idem_sh_idem_assoc X _ _ (fun v hv ↦ by omega),
    idem_sh_idem_eq_zero X _ _ (fun v hv ↦ by omega)]

lemma pos_total : (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((CZ.cut ((Δc A).F.obj X)
    (fun v ↦ 0 ≤ v)).ιE ≫ sh X ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE) ≫
        ((CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).ιE ≫ sh X ≫
            (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE) +
    (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫ 𝟙 _ ≫
        (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE) ≫ ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫
            𝟙 _ ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE) = 𝟙 _ := by
  rw [star_comp_sandwich, star_comp_sandwich, ← comp_add, ← add_comp]
  refine (sandwich_congr _ _ _ ?_).trans (id_sandwich _).symm
  rw [star_id', star_sh, id_comp, id_comp, shi_idem_assoc, LTheory.LineData.s_inv_hom_assoc,
    idem_idem_assoc X _ _ (fun v ↦ 0 ≤ v + -1) (fun v ↦ by (try dsimp only); omega),
    idem_idem X _ _ (fun v ↦ 0 ≤ v + -1) (fun v ↦ by (try dsimp only); omega),
    idem_idem_assoc X _ _ (fun v ↦ v = 0) (fun v ↦ by (try dsimp only); omega),
    idem_idem X _ _ (fun v ↦ v = 0) (fun v ↦ by (try dsimp only); omega),
    idem_add_idem X _ _ (fun v ↦ 0 ≤ v) (fun v ↦ by (try dsimp only); omega)
      (fun v ↦ by omega)]

end PosRel

abbrev posLine : HalfLineData A A.cz where
  E := geF A
  V := geF A
  O := CZ.atZero A
  u := 𝟙 _
  w := cutNat A (fun v ↦ 0 ≤ v) (fun v ↦ 0 ≤ v) (fun X ↦ sh X) (fun f ↦ (CZ.lineData A).s_hom_nat f)
  β := βNat A (fun v ↦ 0 ≤ v)
  u_star X := by simp
  star_u X := by simp
  w_star X := pos_w_star X
  β_star X := pos_β_star X
  w_star_β X := pos_w_star_β X
  total X := pos_total X

end Pos

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.HalfLineUnion
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

namespace HalfLineData

section Conj

variable {A B : LTheory.InvCat} (H : HalfLineData A B) (L : LTheory.LineData A B) (κE : H.E.F ⟶ L.Δ.F)
  (κV : H.V.F ⟶ L.Δ.F)
  (hκ : ∀ X, κE.app X ≫ L.s.iso.hom.app X - κE.app X = (H.u.app X - H.w.app X) ≫ κV.app X)

include hκ in
lemma aMap_comm (C : ChainComplex A ℤ) :
    (NatTrans.mapHomologicalComplex κE _).app C ≫ L.g C =
      H.g C ≫ (NatTrans.mapHomologicalComplex κV _).app C := by
  ext i
  change κE.app (C.X i) ≫ (L.s.iso.hom.app (C.X i) - 𝟙 _) =
    (H.u.app (C.X i) - H.w.app (C.X i)) ≫ κV.app (C.X i)
  rw [comp_sub, comp_id, hκ]

def aMap (C : ChainComplex A ℤ) : H.cx C ⟶ L.cx C :=
  LTheory.coneMap _ _ (H.aMap_comm L κE κV hκ C)

variable {H L κE κV}

private def κEC (H : HalfLineData A B) (L : LTheory.LineData A B) (κE : H.E.F ⟶ L.Δ.F)
    (C : ChainComplex A ℤ) (i : ℤ) : (H.E.mapC C).X i ⟶ (L.Δ.mapC C).X i := κE.app (C.X i)

private def κVC (H : HalfLineData A B) (L : LTheory.LineData A B) (κV : H.V.F ⟶ L.Δ.F)
    (C : ChainComplex A ℤ) (i : ℤ) : (H.V.mapC C).X i ⟶ (L.Δ.mapC C).X i := κV.app (C.X i)

@[simp]
lemma inlX_aMap (C : ChainComplex A ℤ) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    inlX (H.g C) k i hk ≫ (H.aMap L κE κV hκ C).f i = κE.app (C.X k) ≫ inlX (L.g C) k i hk := by
  simp [aMap]; rfl

@[simp]
lemma inrX_aMap (C : ChainComplex A ℤ) (i : ℤ) :
    inrX (H.g C) i ≫ (H.aMap L κE κV hκ C).f i = κV.app (C.X i) ≫ inrX (L.g C) i := by
  simp [aMap]; rfl

@[simp]
lemma aMap_fstX (C : ChainComplex A ℤ) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    (H.aMap L κE κV hκ C).f i ≫ fstX (L.g C) i k hk = fstX (H.g C) i k hk ≫ κE.app (C.X k) := by
  simp [aMap]; rfl

@[simp]
lemma aMap_sndX (C : ChainComplex A ℤ) (i : ℤ) :
    (H.aMap L κE κV hκ C).f i ≫ sndX (L.g C) i = sndX (H.g C) i ≫ κV.app (C.X i) := by
  simp [aMap]; rfl

private lemma inlX_aMapC (C : ChainComplex A ℤ) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    inlX (H.g C) k i hk ≫ (H.aMap L κE κV hκ C).f i =
      κEC H L κE C k ≫ inlX (L.g C) k i hk := inlX_aMap hκ C i k hk

private lemma inlX_aMapC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {H : HSFormal.LTheory.HalfLineData A B} {L : HSFormal.LTheory.LineData A B} {κE : H.E.F ⟶ L.Δ.F} {κV : H.V.F ⟶ L.Δ.F} (hκ : ∀ (X : A.carrier), CategoryTheory.CategoryStruct.comp (κE.app X) (L.s.iso.hom.app X) - κE.app X = CategoryTheory.CategoryStruct.comp (H.u.app X - H.w.app X) (κV.app X)) (C : ChainComplex A.carrier ℤ) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (L.cx C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inlX (H.g C) k i hk) (CategoryTheory.CategoryStruct.comp ((H.aMap L κE κV hκ C).f i) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.HalfLineData.κEC H L κE C k) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inlX (L.g C) k i hk) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.inlX_aMapC _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private lemma inrX_aMapC (C : ChainComplex A ℤ) (i : ℤ) :
    inrX (H.g C) i ≫ (H.aMap L κE κV hκ C).f i =
      κVC H L κV C i ≫ inrX (L.g C) i := inrX_aMap hκ C i

private lemma inrX_aMapC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {H : HSFormal.LTheory.HalfLineData A B} {L : HSFormal.LTheory.LineData A B} {κE : H.E.F ⟶ L.Δ.F} {κV : H.V.F ⟶ L.Δ.F} (hκ : ∀ (X : A.carrier), CategoryTheory.CategoryStruct.comp (κE.app X) (L.s.iso.hom.app X) - κE.app X = CategoryTheory.CategoryStruct.comp (H.u.app X - H.w.app X) (κV.app X)) (C : ChainComplex A.carrier ℤ) (i : ℤ) {Z : B.carrier} (h : (L.cx C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inrX (H.g C) i) (CategoryTheory.CategoryStruct.comp ((H.aMap L κE κV hκ C).f i) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.HalfLineData.κVC H L κV C i) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inrX (L.g C) i) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.inrX_aMapC _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private lemma aMap_fstXC (C : ChainComplex A ℤ) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    (H.aMap L κE κV hκ C).f i ≫ fstX (L.g C) i k hk =
      fstX (H.g C) i k hk ≫ κEC H L κE C k := aMap_fstX hκ C i k hk

private lemma aMap_sndXC (C : ChainComplex A ℤ) (i : ℤ) :
    (H.aMap L κE κV hκ C).f i ≫ sndX (L.g C) i =
      sndX (H.g C) i ≫ κVC H L κV C i := aMap_sndX hκ C i

private lemma star_fstX_star_aMapC (C : ChainComplex A ℤ) {i k : ℤ}
    (hk : (ComplexShape.down ℤ).Rel i k) :
    B.inv.star (fstX (L.g C) i k hk) ≫ B.inv.star ((H.aMap L κE κV hκ C).f i) =
      B.inv.star (κEC H L κE C k) ≫ B.inv.star (fstX (H.g C) i k hk) := by
  rw [← B.inv.star_comp, aMap_fstXC, B.inv.star_comp]

private lemma star_fstX_star_aMapC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {H : HSFormal.LTheory.HalfLineData A B} {L : HSFormal.LTheory.LineData A B} {κE : H.E.F ⟶ L.Δ.F} {κV : H.V.F ⟶ L.Δ.F} (hκ : ∀ (X : A.carrier), CategoryTheory.CategoryStruct.comp (κE.app X) (L.s.iso.hom.app X) - κE.app X = CategoryTheory.CategoryStruct.comp (H.u.app X - H.w.app X) (κV.app X)) (C : ChainComplex A.carrier ℤ) {i k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (H.cx C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (HomologicalComplex.homotopyCofiber.fstX (L.g C) i k hk)) (CategoryTheory.CategoryStruct.comp (B.inv.star ((H.aMap L κE κV hκ C).f i)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star (HSFormal.LTheory.HalfLineData.κEC H L κE C k)) (CategoryTheory.CategoryStruct.comp (B.inv.star (HomologicalComplex.homotopyCofiber.fstX (H.g C) i k hk)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_fstX_star_aMapC _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private lemma star_sndX_star_aMapC (C : ChainComplex A ℤ) (i : ℤ) :
    B.inv.star (sndX (L.g C) i) ≫ B.inv.star ((H.aMap L κE κV hκ C).f i) =
      B.inv.star (κVC H L κV C i) ≫ B.inv.star (sndX (H.g C) i) := by
  rw [← B.inv.star_comp, aMap_sndXC, B.inv.star_comp]

private lemma star_sndX_star_aMapC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {H : HSFormal.LTheory.HalfLineData A B} {L : HSFormal.LTheory.LineData A B} {κE : H.E.F ⟶ L.Δ.F} {κV : H.V.F ⟶ L.Δ.F} (hκ : ∀ (X : A.carrier), CategoryTheory.CategoryStruct.comp (κE.app X) (L.s.iso.hom.app X) - κE.app X = CategoryTheory.CategoryStruct.comp (H.u.app X - H.w.app X) (κV.app X)) (C : ChainComplex A.carrier ℤ) (i : ℤ) {Z : B.carrier} (h : (H.cx C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (HomologicalComplex.homotopyCofiber.sndX (L.g C) i)) (CategoryTheory.CategoryStruct.comp (B.inv.star ((H.aMap L κE κV hκ C).f i)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star (HSFormal.LTheory.HalfLineData.κVC H L κV C i)) (CategoryTheory.CategoryStruct.comp (B.inv.star (HomologicalComplex.homotopyCofiber.sndX (H.g C) i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_sndX_star_aMapC _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_fstX_star_aMap (C : ChainComplex A ℤ) {i k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) :
    B.inv.star (fstX (L.g C) i k hk) ≫ B.inv.star ((H.aMap L κE κV hκ C).f i) =
      B.inv.star (κE.app (C.X k)) ≫ B.inv.star (fstX (H.g C) i k hk) :=
  star_fstX_star_aMapC hκ C hk

lemma star_sndX_star_aMap (C : ChainComplex A ℤ) (i : ℤ) :
    B.inv.star (sndX (L.g C) i) ≫ B.inv.star ((H.aMap L κE κV hκ C).f i) =
      B.inv.star (κV.app (C.X i)) ≫ B.inv.star (sndX (H.g C) i) :=
  star_sndX_star_aMapC hκ C i

lemma aMap_natural {C D : ChainComplex A ℤ} (f : C ⟶ D) :
    H.map f ≫ H.aMap L κE κV hκ D = H.aMap L κE κV hκ C ≫ L.map f := by
  ext i
  have hH1 : inlX (H.g C) (i - 1) i (by simp) ≫ (H.map f).f i =
      (H.E.mapH f).f (i - 1) ≫ inlX (H.g D) (i - 1) i (by simp) := by simp [HalfLineData.map]
  have hH2 : inrX (H.g C) i ≫ (H.map f).f i = (H.V.mapH f).f i ≫ inrX (H.g D) i := by
    simp [HalfLineData.map]
  have hL1 : inlX (L.g C) (i - 1) i (by simp) ≫ (L.map f).f i =
      (L.Δ.mapH f).f (i - 1) ≫ inlX (L.g D) (i - 1) i (by simp) := by simp [LTheory.LineData.map]
  have hL2 : inrX (L.g C) i ≫ (L.map f).f i = (L.Δ.mapH f).f i ≫ inrX (L.g D) i := by
    simp [LTheory.LineData.map]
  apply ext_from_X (H.g C) (i - 1) i (by simp)
  · simp only [comp_f, assoc]
    rw [reassoc_of% hH1, inlX_aMapC, inlX_aMapC_assoc, hL1, ← assoc, ← assoc]
    exact congrArg (· ≫ inlX (L.g D) (i - 1) i (by simp)) (κE.naturality (f.f (i - 1)))
  · simp only [comp_f, assoc]
    rw [reassoc_of% hH2, inrX_aMapC, inrX_aMapC_assoc, hL2, ← assoc, ← assoc]
    exact congrArg (· ≫ inrX (L.g D) i) (κV.naturality (f.f i))

variable (a b : ℚ) (M : ℤ)

private lemma star_κVC_XIsoOfEq (C : ChainComplex A ℤ) {i j : ℤ} (h : i = j) :
    B.inv.star (κVC H L κV C i) ≫ ((H.V.mapC C).XIsoOfEq h).hom =
      ((L.Δ.mapC C).XIsoOfEq h).hom ≫ B.inv.star (κVC H L κV C j) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id]

private lemma star_κVC_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {H : HSFormal.LTheory.HalfLineData A B} {L : HSFormal.LTheory.LineData A B} {κV : H.V.F ⟶ L.Δ.F} (C : ChainComplex A.carrier ℤ) {i j : ℤ} (h : i = j) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC H.V C).X j ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (HSFormal.LTheory.HalfLineData.κVC H L κV C i)) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC H.V C) h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) h).hom (CategoryTheory.CategoryStruct.comp (B.inv.star (HSFormal.LTheory.HalfLineData.κVC H L κV C j)) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.HalfLineData.star_κVC_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private lemma dualXIso_κEC (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (H.E.dualXIso M C r).hom ≫ κEC H L κE (Compression.dualComplex A.inv M C) r =
      κEC H L κE C (M - r) ≫ (L.dualXIso M C r).hom := by
  change 𝟙 _ ≫ κE.app (C.X (M - r)) = κE.app (C.X (M - r)) ≫ 𝟙 _; rw [id_comp, comp_id]

private lemma dualXIso_κVC (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (H.V.dualXIso M C r).hom ≫ κVC H L κV (Compression.dualComplex A.inv M C) r =
      κVC H L κV C (M - r) ≫ (L.dualXIso M C r).hom := by
  change 𝟙 _ ≫ κV.app (C.X (M - r)) = κV.app (C.X (M - r)) ≫ 𝟙 _; rw [id_comp, comp_id]

lemma T_conjC (C : ChainComplex A ℤ) (r : ℤ) :
    B.inv.star ((H.aMap L κE κV hκ C).f (M + 1 - r)) ≫ H.T a b M C r ≫
        (H.aMap L κE κV hκ (Compression.dualComplex A.inv M C)).f r =
      B.inv.star (inrX (L.g C) (M + 1 - r)) ≫
        ((L.Δ.mapC C).XIsoOfEq (show M + 1 - r = M - (r - 1) by omega)).hom ≫
          (B.inv.star (κVC H L κV C (M - (r - 1))) ≫
            (a • B.inv.star (H.uC C (M - (r - 1))) + b • B.inv.star (H.wC C (M - (r - 1)))) ≫
            κEC H L κE C (M - (r - 1))) ≫
            (L.dualXIso M C (r - 1)).hom ≫ inlX (L.g (Compression.dualComplex A.inv M C)) (r - 1) r (by simp) +
      r.negOnePow • (B.inv.star (inlX (L.g C) (M - r) (M + 1 - r) (down_rel_sub M r)) ≫
        (B.inv.star (κEC H L κE C (M - r)) ≫
          (a • H.wC C (M - r) + b • H.uC C (M - r)) ≫ κVC H L κV C (M - r)) ≫
          (L.dualXIso M C r).hom ≫ inrX (L.g (Compression.dualComplex A.inv M C)) r) := by
  apply LTheory.cone.ext_star (J := B.inv) (L.g C) _ _ (down_rel_sub M r)
  all_goals apply ext_to_X (L.g (Compression.dualComplex A.inv M C)) r (r - 1) (by simp)
  all_goals simp only [T, star_fstX_star_aMapC_assoc, star_sndX_star_aMapC_assoc]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))
  all_goals simp only [aMap_fstXC, aMap_sndXC]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_add, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_rat_smul, Compression.StrictInvolution.star_units_smul, Compression.StrictInvolution.star_star, Compression.StrictInvolution.star_comp, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_star_inrX_assoc, XIsoOfEq_star_inrX, XIsoOfEq_star_inlX_assoc, XIsoOfEq_star_inlX, star_sndX_XIsoOfEq_assoc, star_sndX_XIsoOfEq, star_fstX_XIsoOfEq_assoc, star_fstX_XIsoOfEq, HalfLineData.g_fC, HalfLineData.jC_fC, LTheory.InvFunctor.mapDualIso_inv_f_dualXIso, LTheory.InvFunctor.mapDualIso_hom_f_dualXIso, LTheory.InvFunctor.dualXIso_hom_d_assoc, LTheory.InvFunctor.dualXIso_hom_d, LTheory.InvFunctor.dualXIso_hom_mapH_dual_assoc, LTheory.InvFunctor.dualXIso_hom_mapH_dual, LTheory.InvFunctor.star_dualXIso_hom, LTheory.InvFunctor.star_dualXIso_inv, HalfLineData.uC_star_assoc, HalfLineData.uC_star, HalfLineData.star_uC_assoc, HalfLineData.star_uC, HalfLineData.wC_star_assoc, HalfLineData.wC_star, HalfLineData.βCf_star_assoc, HalfLineData.βCf_star, HalfLineData.wC_star_βCf_assoc, HalfLineData.wC_star_βCf, HalfLineData.βCf_star_wC_assoc, HalfLineData.βCf_star_wC, HalfLineData.uC_XIsoOfEq_assoc, HalfLineData.uC_XIsoOfEq, HalfLineData.wC_XIsoOfEq_assoc, HalfLineData.wC_XIsoOfEq, HalfLineData.βCf_XIsoOfEq_assoc, HalfLineData.βCf_XIsoOfEq, HalfLineData.star_uC_XIsoOfEq_assoc, HalfLineData.star_uC_XIsoOfEq, HalfLineData.star_wC_XIsoOfEq_assoc, HalfLineData.star_wC_XIsoOfEq, HalfLineData.star_βCf_XIsoOfEq_assoc, HalfLineData.star_βCf_XIsoOfEq, HalfLineData.dualXIso_hom_uC_assoc, HalfLineData.dualXIso_hom_uC, HalfLineData.dualXIso_hom_wC_assoc, HalfLineData.dualXIso_hom_wC, HalfLineData.dualXIso_hom_βCf_assoc, HalfLineData.dualXIso_hom_βCf, HalfLineData.uC_star_d_assoc, HalfLineData.uC_star_d, HalfLineData.wC_star_d_assoc, HalfLineData.wC_star_d, HalfLineData.βCf_star_d_assoc, HalfLineData.βCf_star_d, HalfLineData.star_uC_star_d_assoc, HalfLineData.star_uC_star_d, HalfLineData.star_wC_star_d_assoc, HalfLineData.star_wC_star_d, HalfLineData.star_βCf_star_d_assoc, HalfLineData.star_βCf_star_d, HalfLineData.star_mapH_uC_assoc, HalfLineData.star_mapH_uC, HalfLineData.star_mapH_wC_assoc, HalfLineData.star_mapH_wC, HalfLineData.star_mapH_βCf_assoc, HalfLineData.star_mapH_βCf, HalfLineData.star_mapH_star_uC_assoc, HalfLineData.star_mapH_star_uC, HalfLineData.star_mapH_star_wC_assoc, HalfLineData.star_mapH_star_wC, HalfLineData.star_mapH_XIsoOfEq_assoc, HalfLineData.star_mapH_XIsoOfEq, HalfLineData.star_fstX_star_mapC_assoc, HalfLineData.star_fstX_star_mapC, HalfLineData.star_sndX_star_mapC_assoc, HalfLineData.star_sndX_star_mapC, HalfLineData.mapC_fstX_assoc, HalfLineData.mapC_fstX, HalfLineData.mapC_sndX_assoc, HalfLineData.mapC_sndX, HalfLineData.inrX_mapC_assoc, HalfLineData.inrX_mapC])) <;> (try rfl))
  all_goals simp only [star_κVC_XIsoOfEq_assoc, dualXIso_κEC, dualXIso_κVC, assoc]

lemma T_conj (C : ChainComplex A ℤ) (r : ℤ) :
    B.inv.star ((H.aMap L κE κV hκ C).f (M + 1 - r)) ≫ H.T a b M C r ≫
        (H.aMap L κE κV hκ (Compression.dualComplex A.inv M C)).f r =
      B.inv.star (inrX (L.g C) (M + 1 - r)) ≫
        ((L.Δ.mapC C).XIsoOfEq (show M + 1 - r = M - (r - 1) by omega)).hom ≫
          (B.inv.star (κV.app _) ≫ H.cf' a b (C.X (M - (r - 1))) ≫ κE.app _) ≫
            inlX (L.g (Compression.dualComplex A.inv M C)) (r - 1) r (by simp) +
      r.negOnePow • (B.inv.star (inlX (L.g C) (M - r) (M + 1 - r) (down_rel_sub M r)) ≫
        (B.inv.star (κE.app _) ≫ H.cf a b (C.X (M - r)) ≫ κV.app _) ≫
          inrX (L.g (Compression.dualComplex A.inv M C)) r) := by
  have h := T_conjC hκ a b M C r
  dsimp only [LTheory.LineData.dualXIso, Iso.refl_hom] at h
  erw [id_comp, id_comp] at h
  exact h

lemma conj_δH (hab : a + b = 1) (C : ChainComplex A ℤ) (φ : Compression.dualComplex A.inv M C ⟶ C) (r : ℤ) :
    ((L.cx C).XIsoOfEq (by omega : M + 1 - r = M - (r - 1))).hom ≫
        (Compression.dualHom B.inv M (H.aMap L κE κV hκ C)).f (r - 1) ≫ (H.δH a b M hab C).hom (r - 1) r ≫
          (H.map φ).f r ≫ (H.aMap L κE κV hκ C).f r =
      B.inv.star ((H.aMap L κE κV hκ C).f (M + 1 - r)) ≫ H.T a b M C r ≫
        (H.aMap L κE κV hκ (Compression.dualComplex A.inv M C)).f r ≫ (L.map φ).f r := by
  have e : ((H.cx C).XIsoOfEq (by omega : M + 1 - r = M - (r - 1))).hom ≫
      (H.δH a b M hab C).hom (r - 1) r = H.T a b M C r := H.relTopH_δH a b M hab C r
  rw [dualHom_f, ← star_f_XIsoOfEq_assoc, reassoc_of% e, ← comp_f, aMap_natural, comp_f]

end Conj

end HalfLineData

namespace CZ

variable (A : LTheory.InvCat)

@[simp] lemma negLine_u_app (X : A) : (negLine A).u.app X =
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫ sh X ≫
      (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE := rfl

@[simp] lemma negLine_w_app (X : A) : (negLine A).w.app X =
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫ 𝟙 _ ≫
      (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE := rfl

@[simp] lemma posLine_u_app (X : A) : (posLine A).u.app X = 𝟙 _ := rfl

@[simp] lemma posLine_w_app (X : A) : (posLine A).w.app X =
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).ιE ≫ sh X ≫
      (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE := rfl

variable {A} in

lemma cutNat_κ (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    (M : ∀ X : A, (Δc A).F.obj X ⟶ (Δc A).F.obj X) (X : A)
    (h : χ X p ≫ M X ≫ χ X q = χ X p ≫ M X) :
    ((CZ.cut ((Δc A).F.obj X) p).ιE ≫ M X ≫ (CZ.cut ((Δc A).F.obj X) q).πE) ≫
        (CZ.cut ((Δc A).F.obj X) q).ιE = (CZ.cut ((Δc A).F.obj X) p).ιE ≫ M X := by
  rw [assoc, assoc, πE_ιE, ← ιE_idem_assoc p, h, ιE_idem_assoc]

abbrev κYE : (negLine A).E.F ⟶ (CZ.lineData A).Δ.F := κ A (fun v ↦ v ≤ -1)

abbrev κYV : (negLine A).V.F ⟶ (CZ.lineData A).Δ.F := κ A (fun v ↦ v ≤ 0)

abbrev κZE : (posLine A).E.F ⟶ (CZ.lineData A).Δ.F := κ A (fun v ↦ 0 ≤ v)

abbrev κZV : (posLine A).V.F ⟶ (CZ.lineData A).Δ.F := -κ A (fun v ↦ 0 ≤ v)

lemma hκY (X : A) : (κYE A).app X ≫ (CZ.lineData A).s.iso.hom.app X - (κYE A).app X =
    ((negLine A).u.app X - (negLine A).w.app X) ≫ (κYV A).app X := by
  rw [sub_comp, negLine_u_app, negLine_w_app]
  simp only [κYE, κYV, κ_app]
  rw [cutNat_κ _ _ (fun X ↦ sh X) X (idem_sh_idem X _ _ (fun v hv ↦ by
      omega)),
    cutNat_κ _ _ (fun X ↦ 𝟙 _) X (by
      simp only [id_comp, comp_id]
      rw [idem_idem X _ _ (fun v ↦ v ≤ -1) (fun v ↦ by (try dsimp only); omega)]), comp_id]

lemma hκZ (X : A) : (κZE A).app X ≫ (CZ.lineData A).s.iso.hom.app X - (κZE A).app X =
    ((posLine A).u.app X - (posLine A).w.app X) ≫ (κZV A).app X := by
  rw [sub_comp, posLine_u_app, posLine_w_app]
  simp only [κZE, κZV, NatTrans.app_neg, κ_app, comp_neg, id_comp, sub_neg_eq_add]
  rw [cutNat_κ _ _ (fun X ↦ sh X) X (idem_sh_idem X _ _ (fun v hv ↦ by
      omega))]
  exact sub_eq_neg_add _ _

section Sandwich

variable {A} (X : A)

lemma starκ (p : ℤ → Prop) [DecidablePred p] :
    (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star ((κ A p).app X) =
      (CZ.cut ((Δc A).F.obj X) p).πE := star_cut_ιE _ p

lemma star_cutMat (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    (M : (Δc A).F.obj X ⟶ (Δc A).F.obj X) :
    (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star
        ((CZ.cut ((Δc A).F.obj X) p).ιE ≫ M ≫ (CZ.cut ((Δc A).F.obj X) q).πE) =
      (CZ.cut ((Δc A).F.obj X) q).ιE ≫ (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star M ≫
        (CZ.cut ((Δc A).F.obj X) p).πE := by
  rw [Compression.StrictInvolution.star_comp, Compression.StrictInvolution.star_comp, star_ιE', star_πE', assoc]

lemma star_cutMat0 (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q] :
    (CZ.involution : Compression.StrictInvolution (CZ.Obj A)).star
        ((CZ.cut ((Δc A).F.obj X) p).ιE ≫ (CZ.cut ((Δc A).F.obj X) q).πE) =
      (CZ.cut ((Δc A).F.obj X) q).ιE ≫ (CZ.cut ((Δc A).F.obj X) p).πE := by
  rw [Compression.StrictInvolution.star_comp, star_ιE', star_πE']

lemma sand2 (r q : ℤ → Prop) [DecidablePred r] [DecidablePred q] (a b : ℚ)
    (M M' : (Δc A).F.obj X ⟶ (Δc A).F.obj X) :
    (CZ.cut ((Δc A).F.obj X) r).πE ≫ (a • ((CZ.cut ((Δc A).F.obj X) r).ιE ≫ M ≫
      (CZ.cut ((Δc A).F.obj X) q).πE) + b • ((CZ.cut ((Δc A).F.obj X) r).ιE ≫ M' ≫
      (CZ.cut ((Δc A).F.obj X) q).πE)) ≫ (CZ.cut ((Δc A).F.obj X) q).ιE =
      a • (χ X r ≫ M ≫ χ X q) + b • (χ X r ≫ M' ≫ χ X q) := by
  simp only [add_comp, comp_add, Linear.smul_comp, Linear.comp_smul, ← assoc]
  repeat erw [πE_ιE]
  simp only [assoc]
  repeat erw [πE_ιE]

lemma sand2' (r : ℤ → Prop) [DecidablePred r] (a b : ℚ)
    (M' : (Δc A).F.obj X ⟶ (Δc A).F.obj X) :
    (CZ.cut ((Δc A).F.obj X) r).πE ≫ (a • 𝟙 _ + b • ((CZ.cut ((Δc A).F.obj X) r).ιE ≫ M' ≫
      (CZ.cut ((Δc A).F.obj X) r).πE)) ≫ (CZ.cut ((Δc A).F.obj X) r).ιE =
      a • χ X r + b • (χ X r ≫ M' ≫ χ X r) := by
  simp only [add_comp, comp_add, Linear.smul_comp, Linear.comp_smul, id_comp, ← assoc]
  repeat erw [πE_ιE]
  simp only [assoc]
  repeat erw [πE_ιE]

lemma sand2'' (r : ℤ → Prop) [DecidablePred r] (a b : ℚ)
    (M' : (Δc A).F.obj X ⟶ (Δc A).F.obj X) :
    (CZ.cut ((Δc A).F.obj X) r).πE ≫ (a • ((CZ.cut ((Δc A).F.obj X) r).ιE ≫ M' ≫
      (CZ.cut ((Δc A).F.obj X) r).πE) + b • 𝟙 _) ≫ (CZ.cut ((Δc A).F.obj X) r).ιE =
      a • (χ X r ≫ M' ≫ χ X r) + b • χ X r := by
  simp only [add_comp, comp_add, Linear.smul_comp, Linear.comp_smul, id_comp, ← assoc]
  repeat erw [πE_ιE]
  simp only [assoc]
  repeat erw [πE_ιE]

lemma idem_le_add_idem_ge (c : ℤ) :
    χ X (fun v ↦ v ≤ c) + χ X (fun v ↦ c + 1 ≤ v) = 𝟙 _ := by
  rw [idem_add_idem X _ _ (fun _ ↦ True) (fun v ↦ by simp only [iff_true]; omega)
    (fun v ↦ by omega), idem_eq_id X _ (fun _ ↦ trivial)]

lemma V1' : (CZ.lineData A).cf' (1 / 2) (1 / 2) X =
    A.cz.inv.star (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).ιE ≫
      ((1 / 2 : ℚ) • A.cz.inv.star ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫ sh X ≫
          (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) +
        (1 / 2 : ℚ) • A.cz.inv.star ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫ 𝟙 _ ≫
          (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE)) ≫
      (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE -
    A.cz.inv.star (-(CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).ιE) ≫
      ((1 / 2 : ℚ) • A.cz.inv.star (𝟙 _) +
        (1 / 2 : ℚ) • A.cz.inv.star ((CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).ιE ≫ sh X ≫
          (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE)) ≫
      (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).ιE := by
  simp only [Compression.StrictInvolution.star_comp, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id,
    star_ιE', star_πE', star_sh, assoc, neg_comp]
  rw [sand2, sand2']
  rw [idem_shi_idem X _ _ (fun v hv ↦ by omega), id_comp,
    idem_idem X _ _ (fun v ↦ v ≤ -1) (fun v ↦ by (try dsimp only); omega),
    shi_idem, idem_idem_assoc X _ _ (fun v ↦ 0 + 1 ≤ v) (fun v ↦ by (try dsimp only); omega)]
  have e : shi X = χ X (fun v ↦ v ≤ 0) ≫ shi X + χ X (fun v ↦ 0 + 1 ≤ v) ≫ shi X := by
    rw [← add_comp, idem_le_add_idem_ge, id_comp]
  show (1/2 : ℚ) • shi X + (1/2 : ℚ) • 𝟙 _ = _
  conv_lhs => rw [← idem_le_add_idem_ge X (-1), e]
  simp only [smul_add, sub_neg_eq_add, show (-1 : ℤ) + 1 = 0 from rfl]
  abel

lemma E1' : (CZ.lineData A).cf (1 / 2) (1 / 2) X =
    A.cz.inv.star (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫
      ((1 / 2 : ℚ) • ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫ 𝟙 _ ≫
          (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE) +
        (1 / 2 : ℚ) • ((CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫ sh X ≫
          (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE)) ≫
      (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).ιE -
    A.cz.inv.star (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).ιE ≫
      ((1 / 2 : ℚ) • ((CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).ιE ≫ sh X ≫
          (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE) + (1 / 2 : ℚ) • 𝟙 _) ≫
      (-(CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).ιE) := by
  simp only [star_ιE', comp_neg]
  rw [sand2, sand2'']
  rw [idem_sh_idem X _ _ (fun v hv ↦ by omega), id_comp,
    idem_idem X _ _ (fun v ↦ v ≤ -1) (fun v ↦ by (try dsimp only); omega),
    idem_sh_idem X _ _ (fun v hv ↦ by omega)]
  have e : sh X = χ X (fun v ↦ v ≤ -1) ≫ sh X + χ X (fun v ↦ -1 + 1 ≤ v) ≫ sh X := by
    rw [← add_comp, idem_le_add_idem_ge, id_comp]
  show (1/2 : ℚ) • 𝟙 _ + (1/2 : ℚ) • sh X = _
  conv_lhs => rw [← idem_le_add_idem_ge X (-1), e]
  simp only [smul_add, sub_neg_eq_add, show (-1 : ℤ) + 1 = 0 from rfl]
  abel

lemma V1 : (CZ.lineData A).cf' (1 / 2) (1 / 2) X =
    A.cz.inv.star ((κYV A).app X) ≫ (negLine A).cf' (1 / 2) (1 / 2) X ≫ (κYE A).app X -
      A.cz.inv.star ((κZV A).app X) ≫ (posLine A).cf' (1 / 2) (1 / 2) X ≫ (κZE A).app X :=
  V1' X

lemma E1 : (CZ.lineData A).cf (1 / 2) (1 / 2) X =
    A.cz.inv.star ((κYE A).app X) ≫ (negLine A).cf (1 / 2) (1 / 2) X ≫ (κYV A).app X -
      A.cz.inv.star ((κZE A).app X) ≫ (posLine A).cf (1 / 2) (1 / 2) X ≫ (κZV A).app X :=
  E1' X

end Sandwich

abbrev aY (C : ChainComplex A ℤ) : (negLine A).cx C ⟶ (CZ.lineData A).cx C :=
  (negLine A).aMap (CZ.lineData A) (κYE A) (κYV A) (hκY A) C

abbrev aZ (C : ChainComplex A ℤ) : (posLine A).cx C ⟶ (CZ.lineData A).cx C :=
  (posLine A).aMap (CZ.lineData A) (κZE A) (κZV A) (hκZ A) C

lemma θs_partition (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    ((CZ.lineData A).θ (1 / 2) (1 / 2) M C).f r =
      A.cz.inv.star ((aY A C).f (M + 1 - r)) ≫ (negLine A).T (1 / 2) (1 / 2) M C r ≫
          (aY A (Compression.dualComplex A.inv M C)).f r -
        A.cz.inv.star ((aZ A C).f (M + 1 - r)) ≫ (posLine A).T (1 / 2) (1 / 2) M C r ≫
          (aZ A (Compression.dualComplex A.inv M C)).f r := by
  have hV : (1 / 2 : ℚ) • (CZ.lineData A).sInvC C (M - (r - 1)) +
        (1 / 2 : ℚ) • 𝟙 (((CZ.lineData A).Δ.mapC C).X (M - (r - 1))) =
      A.cz.inv.star (HalfLineData.κVC (negLine A) (CZ.lineData A) (κYV A) C (M - (r - 1))) ≫
        ((1 / 2 : ℚ) • A.cz.inv.star ((negLine A).uC C (M - (r - 1))) +
          (1 / 2 : ℚ) • A.cz.inv.star ((negLine A).wC C (M - (r - 1)))) ≫
        HalfLineData.κEC (negLine A) (CZ.lineData A) (κYE A) C (M - (r - 1)) -
      A.cz.inv.star (HalfLineData.κVC (posLine A) (CZ.lineData A) (κZV A) C (M - (r - 1))) ≫
        ((1 / 2 : ℚ) • A.cz.inv.star ((posLine A).uC C (M - (r - 1))) +
          (1 / 2 : ℚ) • A.cz.inv.star ((posLine A).wC C (M - (r - 1)))) ≫
        HalfLineData.κEC (posLine A) (CZ.lineData A) (κZE A) C (M - (r - 1)) :=
    V1 (C.X (M - (r - 1)))
  have hE : (1 / 2 : ℚ) • 𝟙 (((CZ.lineData A).Δ.mapC C).X (M - r)) +
        (1 / 2 : ℚ) • (CZ.lineData A).sHomC C (M - r) =
      A.cz.inv.star (HalfLineData.κEC (negLine A) (CZ.lineData A) (κYE A) C (M - r)) ≫
        ((1 / 2 : ℚ) • (negLine A).wC C (M - r) + (1 / 2 : ℚ) • (negLine A).uC C (M - r)) ≫
        HalfLineData.κVC (negLine A) (CZ.lineData A) (κYV A) C (M - r) -
      A.cz.inv.star (HalfLineData.κEC (posLine A) (CZ.lineData A) (κZE A) C (M - r)) ≫
        ((1 / 2 : ℚ) • (posLine A).wC C (M - r) + (1 / 2 : ℚ) • (posLine A).uC C (M - r)) ≫
        HalfLineData.κVC (posLine A) (CZ.lineData A) (κZV A) C (M - r) :=
    E1 (C.X (M - r))
  rw [HalfLineData.T_conjC, HalfLineData.T_conjC, LTheory.LineData.θ_f, hV, hE]
  simp only [comp_sub, sub_comp, smul_sub, assoc]
  abel

end CZ

namespace CZ

variable (A : LTheory.InvCat)

lemma β_κ (p : ℤ → Prop) [DecidablePred p] (hp : p 0) (X : A) :
    (βNat A p).app X ≫ (κ A p).app X = (CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE := by
  erw [βNat_app, κ_app, cutNat_κ _ _ (fun X ↦ 𝟙 _) X (by
    simp only [id_comp, comp_id]
    exact idem_idem X _ _ (fun v ↦ v = 0) (fun v ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h,
        by rw [h]; exact hp⟩⟩)),
    comp_id]

lemma jC_aY_add (C : ChainComplex A ℤ) :
    (negLine A).jC C ≫ aY A C + (posLine A).jC C ≫ aZ A C = 0 := by
  ext i : 1
  have e : (negLine A).βCf C i ≫ HalfLineData.κVC (negLine A) (CZ.lineData A) (κYV A) C i +
      (posLine A).βCf C i ≫ HalfLineData.κVC (posLine A) (CZ.lineData A) (κZV A) C i = 0 := by
    change (βNat A (fun v ↦ v ≤ 0)).app (C.X i) ≫ (κYV A).app (C.X i) +
      (βNat A (fun v ↦ 0 ≤ v)).app (C.X i) ≫ (κZV A).app (C.X i) = 0
    simp only [κYV, κZV, NatTrans.app_neg, comp_neg]
    erw [β_κ A (fun v ↦ v ≤ 0) (le_refl 0), β_κ A (fun v ↦ 0 ≤ v) (le_refl 0), add_neg_cancel]
  have hjY : ((negLine A).jC C).f i = (negLine A).βCf C i ≫ inrX ((negLine A).g C) i := rfl
  have hjZ : ((posLine A).jC C).f i = (posLine A).βCf C i ≫ inrX ((posLine A).g C) i := rfl
  rw [add_f_apply, comp_f, comp_f, hjY, hjZ, assoc, assoc,
    HalfLineData.inrX_aMapC, HalfLineData.inrX_aMapC, zero_f, ← assoc, ← assoc, ← add_comp, e,
    zero_comp]

variable {A} {N : ℤ} (Q : LTheory.SymPoincare A.inv N)

abbrev pairY : LTheory.PairOn (Q.map (CZ.atZero A)) := (negLine A).pair Q

abbrev pairZ : LTheory.PairOn (Q.map (CZ.atZero A)).neg := ((posLine A).pair Q).toPair.neg.toPairOn

lemma pairZ_δφ_hom (r r' : ℤ) :
    (pairZ Q).δφ.hom r r' = -(((posLine A).pair Q).δφ.hom r r') := by
  change (-1 : ℤ) • _ = _
  rw [neg_one_zsmul]

abbrev σQ : LTheory.BdSplit (Q.map (CZ.atZero A)) LTheory.zeroP (Q.map (CZ.atZero A)) := LTheory.σU (Q.map (CZ.atZero A))

lemma pair_j_aY_add : (pairY Q).j ≫ aY A Q.C + Glue.jY (pairZ Q) ≫ aZ A Q.C = 0 := by
  change ((negLine A).jC Q.C ≫ (negLine A).map Q.p) ≫ aY A Q.C +
    ((posLine A).jC Q.C ≫ (posLine A).map Q.p) ≫ aZ A Q.C = 0
  rw [assoc, assoc, HalfLineData.aMap_natural, HalfLineData.aMap_natural, ← assoc, ← assoc,
    ← add_comp, jC_aY_add, zero_comp]

def unionα : Glue.S (pairY Q) (pairZ Q) ⟶ (CZ.lineData A).cx Q.C :=
  LTheory.sumFst _ ≫ aY A Q.C + LTheory.sumSnd _ ≫ aZ A Q.C

lemma u_unionα : Glue.u (σQ Q) (pairY Q) (pairZ Q) ≫ unionα Q = 0 := by
  simp only [Glue.u, Glue.β, Glue.jY, unionα, add_comp, comp_add, assoc, sumInl_sumFst_assoc,
    sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero,
    zero_add]
  have h1 : (σQ Q).ιB ≫ (negLine A).jC Q.C ≫ (negLine A).map Q.p = (pairY Q).j :=
    Glue.p_comp_W_j (pairY Q)
  rw [← assoc (σQ Q).ιB, ← assoc ((σQ Q).ιB ≫ _), assoc (σQ Q).ιB, h1]
  erw [← assoc ((posLine A).jC Q.C)]
  exact pair_j_aY_add Q

def unionF : Glue.U (σQ Q) (pairY Q) (pairZ Q) ⟶ (CZ.lineData A).cx Q.C :=
  desc _ (unionα Q) (Homotopy.ofEq (u_unionα Q))

def unionConj : Homotopy (Compression.dualHom A.cz.inv (N + 1) (unionF Q) ≫ LTheory.unionφ (pairY Q) (pairZ Q) ≫
    unionF Q) ((CZ.lineData A).sym Q).φ :=
  LTheory.pushHomotopy (unionF Q) (Q.map (CZ.atZero A)).p (Homotopy.ofEq (Q.map (CZ.atZero A)).φ_kar)
    (pairY Q).j (pairZ Q).j (aY A Q.C) (aZ A Q.C) (pairY Q).δφ.hom (pairZ Q).δφ.hom
    (Homotopy.ofEq (pair_j_aY_add Q))
    (Q.map (CZ.atZero A)).p_idem (Glue.p_comp_W_j (pairY Q)).symm (Glue.p_comp_Y_j (pairZ Q)).symm
    (fun i k ↦ by simp [Homotopy.ofEq]) (fun i k ↦ by simp [Homotopy.ofEq])
    (by simp [Glue.ιW, unionF, unionα]) (by simp [Glue.ιY, unionF, unionα])
    (fun i k ↦ by
      rw [Glue.K'_hom, unionF, inrCompHomotopy_hom_desc_hom]
      simp [Homotopy.ofEq]; exact comp_zero.symm)
    _ (fun r ↦ by
      simp only [LTheory.rawFam, dualHomotopy_hom, Homotopy.ofEq, Pi.zero_apply,
        Compression.StrictInvolution.star_zero, smul_zero, zero_comp, comp_zero, neg_zero, zero_add, comp_add,
        pairZ_δφ_hom, homotopyCongr_hom, Homotopy.smul_hom, neg_one_zsmul, HalfLineData.pair_δφ_hom, HalfLineData.δφ_hom, neg_comp, comp_neg, assoc]
      rw [HalfLineData.conj_δH, HalfLineData.conj_δH, comp_f, θs_partition]
      simp only [sub_comp, assoc]
      abel)

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.HalfLineSplit
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

namespace CZ

section SplitRel
variable {A : LTheory.InvCat} (X : A)

lemma cut_ιE_πE (Y : A.cz) (p : ℤ → Prop) [DecidablePred p] :
    (CZ.cut Y p).ιE ≫ (CZ.cut Y p).πE = 𝟙 _ := (CZ.cut Y p).ιE_πE

lemma cut_ιE_πE_assoc : ∀ {A : HSFormal.LTheory.InvCat} (Y : A.cz.carrier) (p : ℤ → Prop) [DecidablePred p] {Z : HSFormal.LTheory.CZ.Obj A} (h : (HSFormal.LTheory.CZ.cut Y p).E ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut Y p).ιE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut Y p).πE h) = h := by
  intro _p0 _p1 _p2 _p3 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.cut_ιE_πE _p0 _p1 _p2 _p3) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ιπ_eq_zero (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ v, ¬ (p v ∧ q v)) :
    (CZ.cut ((Δc A).F.obj X) p).ιE ≫ (CZ.cut ((Δc A).F.obj X) q).πE = 0 := by
  apply cut_ext
  simp only [← assoc, comp_zero, zero_comp]
  repeat erw [πE_ιE]
  simp only [assoc]
  erw [πE_ιE, idem_idem X p q (fun _ ↦ False) (fun v ↦ ⟨fun h' ↦ h v h', False.elim⟩),
    idem_eq_zero X _ (fun _ h ↦ h)]

lemma ιπι_of_le (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ v, p v → q v) :
    (CZ.cut ((Δc A).F.obj X) p).ιE ≫ (CZ.cut ((Δc A).F.obj X) q).πE ≫ (CZ.cut ((Δc A).F.obj X) q).ιE =
      (CZ.cut ((Δc A).F.obj X) p).ιE := by
  rw [πE_ιE, ← ιE_idem_assoc p, idem_idem X p q p (fun v ↦ ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', h v h'⟩⟩),
    ιE_idem]

lemma ιπι_of_le_assoc : ∀ {A : HSFormal.LTheory.InvCat} (X : A.carrier) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q], (∀ (v : ℤ), p v → q v) → ∀ {Z : HSFormal.LTheory.CZ.Obj A} (h : (HSFormal.LTheory.CZ.Δc A).F.obj X ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) p).ιE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) q).πE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) q).ιE h)) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) p).ιE h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.ιπι_of_le _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma cut_zero_le_zero : (CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).ιE ≫
        (CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).πE = 𝟙 _ := by
  rw [ιπι_of_le_assoc X _ _ (fun v h ↦ by omega), HSFormal.Splitting.ιE_πE]

lemma cut_ge_eq_sub_le : (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).ιE =
    𝟙 _ - (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).πE ≫
        (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE := by
  rw [πE_ιE, πE_ιE, ← idem_le_add_idem_ge X (-1)]
  abel

lemma cut_le_zero_split : (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).ιE ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).πE ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ -1)).ιE ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE =
    𝟙 _ - (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).ιE ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).πE ≫
      (CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).πE := by
  apply cut_ext
  simp only [comp_sub, sub_comp, id_comp, ← assoc]
  repeat erw [πE_ιE]
  simp only [assoc]
  repeat erw [πE_ιE_assoc]
  repeat erw [πE_ιE]
  erw [idem_idem_assoc X _ _ (fun v ↦ v ≤ -1) (fun v ↦ by (try dsimp only); omega),
    idem_idem X _ _ (fun v ↦ v ≤ -1) (fun v ↦ by (try dsimp only); omega),
    idem_idem_assoc X _ _ (fun v ↦ v = 0) (fun v ↦ by (try dsimp only); omega),
    idem_idem X _ _ (fun v ↦ v = 0) (fun v ↦ by (try dsimp only); omega)]
  rw [eq_sub_iff_add_eq, idem_add_idem X (fun v ↦ v ≤ -1) (fun v ↦ v = 0) (fun v ↦ v ≤ 0)
    (fun v ↦ by (try dsimp only); omega) (fun v ↦ by (try dsimp only); omega)]

lemma cut_le_zero_split_assoc : ∀ {A : HSFormal.LTheory.InvCat} (X : A.carrier) {Z : HSFormal.LTheory.CZ.Obj A} (h : (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v ≤ 0).E ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v ≤ 0).ιE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v ≤ -1).πE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v ≤ -1).ιE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v ≤ 0).πE h))) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.id (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v ≤ 0).E - CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v ≤ 0).ιE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v = 0).πE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v = 0).ιE (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v ≤ 0).πE))) h := by
  intro _p0 _p1 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.cut_le_zero_split _p0 _p1) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma cut_le_ge_via_zero : (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).ιE ≫
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE =
    (CZ.cut ((Δc A).F.obj X) (fun v ↦ v ≤ 0)).ιE ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).πE ≫
      (CZ.cut ((Δc A).F.obj X) (fun v ↦ v = 0)).ιE ≫ (CZ.cut ((Δc A).F.obj X) (fun v ↦ 0 ≤ v)).πE := by
  apply cut_ext
  simp only [← assoc]
  repeat erw [πE_ιE]
  simp only [assoc]
  repeat erw [πE_ιE_assoc]
  repeat erw [πE_ιE]
  erw [idem_idem X _ _ (fun v ↦ v = 0) (fun v ↦ by (try dsimp only); omega),
    idem_idem_assoc X _ _ (fun v ↦ v = 0) (fun v ↦ by (try dsimp only); omega),
    idem_idem X _ _ (fun v ↦ v = 0) (fun v ↦ by (try dsimp only); omega)]

lemma cut_le_ge_via_zero_assoc : ∀ {A : HSFormal.LTheory.InvCat} (X : A.carrier) {Z : HSFormal.LTheory.CZ.Obj A} (h : (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => 0 ≤ v).E ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v ≤ 0).ιE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => 0 ≤ v).πE h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v ≤ 0).ιE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v = 0).πE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => v = 0).ιE (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.cut ((HSFormal.LTheory.CZ.Δc A).F.obj X) fun (v : ℤ) => 0 ≤ v).πE h))) := by
  intro _p0 _p1 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.cut_le_ge_via_zero _p0 _p1) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end SplitRel

section Honest

lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.HalfLineData.aMap_f' {A B : LTheory.InvCat} {H : HalfLineData A B}
    {L : LTheory.LineData A B} {κE : H.E.F ⟶ L.Δ.F} {κV : H.V.F ⟶ L.Δ.F}
    (hκ : ∀ X, κE.app X ≫ L.s.iso.hom.app X - κE.app X = (H.u.app X - H.w.app X) ≫ κV.app X)
    (C : ChainComplex A ℤ) (i : ℤ) :
    (H.aMap L κE κV hκ C).f i = fstX (H.g C) i (i - 1) (by simp) ≫ κE.app (C.X (i - 1)) ≫
      inlX (L.g C) (i - 1) i (by simp) + sndX (H.g C) i ≫ κV.app (C.X i) ≫ inrX (L.g C) i := by
  apply ext_from_X (H.g C) (i - 1) i (by simp) <;> simp <;> rfl

variable {A : LTheory.InvCat} {N : ℤ} (Q : LTheory.SymPoincare A.inv N)

def uh : (Q.map (CZ.atZero A)).C ⟶ Glue.S (pairY Q) (pairZ Q) :=
  (negLine A).jC Q.C ≫ LTheory.sumInl _ + (posLine A).jC Q.C ≫ LTheory.sumInr _

set_option maxHeartbeats 800000 in
def splitYZ : LTheory.DegreewiseSplit (uh Q) (unionα Q) where
  t n := (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
    (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE ≫
        (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).πE
  s n := fstX ((CZ.lineData A).g Q.C) n (n - 1) (by simp) ≫
      ((CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).πE ≫
          inlX ((negLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n +
        (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).πE ≫
          inlX ((posLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n) +
    sndX ((CZ.lineData A).g Q.C) n ≫
      ((CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).πE ≫
          (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).ιE ≫
          (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE ≫
          inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n -
        (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE ≫ inrX ((posLine A).g Q.C) n ≫
          (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n)
  it n := by
    have h1 : inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n ≫
        (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n = 𝟙 _ := by
      erw [sumInl_f_sumFst_f_assoc, inrX_sndX]
    have h2 : inrX ((posLine A).g Q.C) n ≫ (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n ≫
        (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n = 0 := by
      erw [sumInr_f_sumFst_f_assoc, zero_comp, comp_zero]
    rw [uh, add_f_apply, comp_f, comp_f, HalfLineData.jC_f, HalfLineData.jC_f, add_comp]
    erw [assoc, assoc, assoc, assoc, assoc, assoc, reassoc_of% h1, reassoc_of% h2]
    simp only [zero_comp, comp_zero, add_zero, βNat_app, id_comp, assoc]
    erw [cut_zero_le_zero, comp_zero, add_zero]; rfl
  sq n := by
    have h1 : inlX ((negLine A).g Q.C) (n - 1) n (by simp) ≫
        (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n ≫ (unionα Q).f n =
        (κYE A).app (Q.C.X (n - 1)) ≫ inlX ((CZ.lineData A).g Q.C) (n - 1) n (by simp) := by
      dsimp only [Glue.S]
      rw [unionα, add_f_apply, comp_f, comp_f, comp_add, comp_add]
      erw [sumInl_f_sumFst_f_assoc, sumInl_f_sumSnd_f_assoc, zero_comp, comp_zero, add_zero,
        HalfLineData.inlX_aMap]
    have h2 : inlX ((posLine A).g Q.C) (n - 1) n (by simp) ≫
        (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n ≫ (unionα Q).f n =
        (κZE A).app (Q.C.X (n - 1)) ≫ inlX ((CZ.lineData A).g Q.C) (n - 1) n (by simp) := by
      dsimp only [Glue.S]
      rw [unionα, add_f_apply, comp_f, comp_f, comp_add, comp_add]
      erw [sumInr_f_sumFst_f_assoc, sumInr_f_sumSnd_f_assoc, zero_comp, comp_zero, zero_add,
        HalfLineData.inlX_aMap]
    have h3 : inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n ≫
        (unionα Q).f n = (κYV A).app (Q.C.X n) ≫ inrX ((CZ.lineData A).g Q.C) n := by
      dsimp only [Glue.S]
      rw [unionα, add_f_apply, comp_f, comp_f, comp_add, comp_add]
      erw [sumInl_f_sumFst_f_assoc, sumInl_f_sumSnd_f_assoc, zero_comp, comp_zero, add_zero,
        HalfLineData.inrX_aMap]
    have h4 : inrX ((posLine A).g Q.C) n ≫ (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n ≫
        (unionα Q).f n = (κZV A).app (Q.C.X n) ≫ inrX ((CZ.lineData A).g Q.C) n := by
      dsimp only [Glue.S]
      rw [unionα, add_f_apply, comp_f, comp_f, comp_add, comp_add]
      erw [sumInr_f_sumFst_f_assoc, sumInr_f_sumSnd_f_assoc, zero_comp, comp_zero, zero_add,
        HalfLineData.inrX_aMap]
    have hA : ((CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).πE ≫
          inlX ((negLine A).g Q.C) (n - 1) n (by simp) ≫
            (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n +
        (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).πE ≫
          inlX ((posLine A).g Q.C) (n - 1) n (by simp) ≫
            (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n) ≫ (unionα Q).f n =
        inlX ((CZ.lineData A).g Q.C) (n - 1) n (by simp) := by
      dsimp only [Glue.S] at h1 h2 ⊢
      have t1 : ((CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).πE ≫
            inlX ((negLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n) ≫ (unionα Q).f n =
          (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).πE ≫
            (κYE A).app (Q.C.X (n - 1)) ≫ inlX ((CZ.lineData A).g Q.C) (n - 1) n (by simp) :=
        (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans h1))
      have t2 : ((CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).πE ≫
            inlX ((posLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n) ≫ (unionα Q).f n =
          (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).πE ≫
            (κZE A).app (Q.C.X (n - 1)) ≫ inlX ((CZ.lineData A).g Q.C) (n - 1) n (by simp) :=
        (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans h2))
      rw [add_comp, t1, t2]
      simp only [κ_app]
      have hcutA : (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).ιE +
          (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).ιE = 𝟙 _ := by
        rw [cut_ge_eq_sub_le]; abel
      have c1 : (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).ιE ≫
              inlX ((CZ.lineData A).g Q.C) (n - 1) n (by simp) =
          ((CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).ιE) ≫
              inlX ((CZ.lineData A).g Q.C) (n - 1) n (by simp) := (Category.assoc _ _ _).symm
      have c2 : (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).ιE ≫
              inlX ((CZ.lineData A).g Q.C) (n - 1) n (by simp) =
          ((CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).ιE) ≫
              inlX ((CZ.lineData A).g Q.C) (n - 1) n (by simp) := (Category.assoc _ _ _).symm
      rw [c1, c2]
      exact (add_comp _ _ _ _ _ _).symm.trans
        ((congrArg (· ≫ inlX ((CZ.lineData A).g Q.C) (n - 1) n (by simp)) hcutA).trans (id_comp _))
    have hB : ((CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).πE ≫
          (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).ιE ≫
          (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE ≫
          inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n -
        (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE ≫ inrX ((posLine A).g Q.C) n ≫
          (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n) ≫ (unionα Q).f n =
        inrX ((CZ.lineData A).g Q.C) n := by
      dsimp only [Glue.S] at h3 h4 ⊢
      rw [sub_comp]
      erw [assoc, assoc, assoc, assoc, assoc, assoc, h3, h4]
      simp only [κ_app, NatTrans.app_neg]
      erw [neg_comp, comp_neg, sub_neg_eq_add]
      have hcutB : (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE +
          (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).ιE = 𝟙 _ := by
        rw [ιπι_of_le (Q.C.X n) (fun v ↦ v ≤ -1) (fun v ↦ v ≤ 0) (fun v h ↦ by omega),
          cut_ge_eq_sub_le]; abel
      have s1 : (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE ≫
              inrX ((CZ.lineData A).g Q.C) n =
          ((CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE) ≫
              inrX ((CZ.lineData A).g Q.C) n :=
        ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
          (congrArg _ (Category.assoc _ _ _))))).symm
      have s2 : (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).ιE ≫
              inrX ((CZ.lineData A).g Q.C) n =
          ((CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).ιE) ≫
              inrX ((CZ.lineData A).g Q.C) n := (Category.assoc _ _ _).symm
      rw [s1, s2]
      exact (add_comp _ _ _ _ _ _).symm.trans
        ((congrArg (· ≫ inrX ((CZ.lineData A).g Q.C) n) hcutB).trans (id_comp _))
    have hA' := (Category.assoc (fstX ((CZ.lineData A).g Q.C) n (n - 1) (by simp)) _ _).trans
      (congrArg (fstX ((CZ.lineData A).g Q.C) n (n - 1) (by simp) ≫ ·) hA)
    have hB' := (Category.assoc (sndX ((CZ.lineData A).g Q.C) n) _ _).trans
      (congrArg (sndX ((CZ.lineData A).g Q.C) n ≫ ·) hB)
    rw [add_comp]
    erw [hA', hB']
    exact (LTheory.cone.id_X _ n (n - 1) (by simp)).symm
  total n := by
    have h3 : (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫
        (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n +
        (LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫
          (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n = 𝟙 _ := by
      simp only [sumFst_f, sumInl_f, sumSnd_f, sumInr_f]
      rw [add_comm]; exact bicone_total' _ _
    have h1 : 𝟙 ((pairY Q).D.X n) = fstX ((negLine A).g Q.C) n (n - 1) (by simp) ≫
        inlX ((negLine A).g Q.C) (n - 1) n (by simp) + sndX ((negLine A).g Q.C) n ≫
          inrX ((negLine A).g Q.C) n := LTheory.cone.id_X _ n (n - 1) (by simp)
    have h2 : 𝟙 ((pairZ Q).D.X n) = fstX ((posLine A).g Q.C) n (n - 1) (by simp) ≫
        inlX ((posLine A).g Q.C) (n - 1) n (by simp) + sndX ((posLine A).g Q.C) n ≫
          inrX ((posLine A).g Q.C) n := LTheory.cone.id_X _ n (n - 1) (by simp)
    have hαf : (unionα Q).f n ≫ fstX ((CZ.lineData A).g Q.C) n (n - 1) (by simp) =
        (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ fstX ((negLine A).g Q.C) n (n - 1) (by simp) ≫
          (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).ιE +
        (LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫ fstX ((posLine A).g Q.C) n (n - 1) (by simp) ≫
          (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).ιE := by
      rw [unionα, add_f_apply, comp_f, comp_f, add_comp]
      erw [assoc, assoc, HalfLineData.aMap_fstX, HalfLineData.aMap_fstX]; rfl
    have hαs : (unionα Q).f n ≫ sndX ((CZ.lineData A).g Q.C) n =
        (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
          (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE -
        (LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((posLine A).g Q.C) n ≫
          (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).ιE := by
      rw [unionα, add_f_apply, comp_f, comp_f, add_comp]
      erw [assoc, assoc, HalfLineData.aMap_sndX, HalfLineData.aMap_sndX]
      simp only [κZV, κ_app, NatTrans.app_neg, sub_eq_add_neg]
      erw [comp_neg, comp_neg]; rfl
    have h_le1_ge0 : (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).ιE ≫
        (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).πE = 0 :=
      ιπ_eq_zero _ _ _ (fun v ↦ by omega)
    have h_ge0_le1 : (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).ιE ≫
        (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).πE = 0 :=
      ιπ_eq_zero _ _ _ (fun v ↦ by omega)
    have h_ge0_le1' : (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).ιE ≫
        (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).πE = 0 :=
      ιπ_eq_zero _ _ _ (fun v ↦ by omega)
    have hP1 : (unionα Q).f n ≫ fstX ((CZ.lineData A).g Q.C) n (n - 1) (by simp) ≫
        ((CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).πE ≫
            inlX ((negLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n +
          (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).πE ≫
            inlX ((posLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n) =
        (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ fstX ((negLine A).g Q.C) n (n - 1) (by simp) ≫
            inlX ((negLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n +
          (LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫ fstX ((posLine A).g Q.C) n (n - 1) (by simp) ≫
            inlX ((posLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n := by
      erw [← assoc ((unionα Q).f n), hαf, add_comp, comp_add, comp_add]
      have p11 : ((LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ fstX ((negLine A).g Q.C) n (n - 1) (by simp) ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).ιE) ≫
          ((CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).πE ≫
            inlX ((negLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n) =
          (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ fstX ((negLine A).g Q.C) n (n - 1) (by simp) ≫
            inlX ((negLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n := by
        erw [assoc, assoc, cut_ιE_πE_assoc]; rfl
      have p12 : ((LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ fstX ((negLine A).g Q.C) n (n - 1) (by simp) ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).ιE) ≫
          ((CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).πE ≫
            inlX ((posLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n) = 0 := by
        erw [assoc, assoc, reassoc_of% h_le1_ge0, zero_comp, comp_zero, comp_zero]
      have p21 : ((LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫ fstX ((posLine A).g Q.C) n (n - 1) (by simp) ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).ιE) ≫
          ((CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ v ≤ -1)).πE ≫
            inlX ((negLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n) = 0 := by
        erw [assoc, assoc, reassoc_of% h_ge0_le1, zero_comp, comp_zero, comp_zero]
      have p22 : ((LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫ fstX ((posLine A).g Q.C) n (n - 1) (by simp) ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).ιE) ≫
          ((CZ.cut ((Δc A).F.obj (Q.C.X (n - 1))) (fun v ↦ 0 ≤ v)).πE ≫
            inlX ((posLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n) =
          (LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫ fstX ((posLine A).g Q.C) n (n - 1) (by simp) ≫
            inlX ((posLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n := by
        erw [assoc, assoc, cut_ιE_πE_assoc]; rfl
      erw [p11, p12, p21, p22, add_zero, zero_add]
    have hP2 : (unionα Q).f n ≫ sndX ((CZ.lineData A).g Q.C) n ≫
        ((CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE ≫
            inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n -
          (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE ≫ inrX ((posLine A).g Q.C) n ≫
            (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n) =
        (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
            inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n -
          (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE ≫
            inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n -
          (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE ≫
            inrX ((posLine A).g Q.C) n ≫ (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n +
          (LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((posLine A).g Q.C) n ≫
            inrX ((posLine A).g Q.C) n ≫ (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n := by
      erw [← assoc ((unionα Q).f n), hαs, sub_comp, comp_sub, comp_sub]
      have q11 : ((LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE) ≫
          ((CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE ≫
            inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n) =
          (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
              inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n -
            (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
              (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE ≫
              (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).πE ≫
              (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).ιE ≫
              (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE ≫
              inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n := by
        erw [assoc, assoc, cut_le_zero_split_assoc, sub_comp, id_comp, comp_sub, comp_sub]
        simp only [assoc]; rfl
      have q12 : ((LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE) ≫
          ((CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE ≫
            inrX ((posLine A).g Q.C) n ≫ (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n) =
          (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE ≫
            inrX ((posLine A).g Q.C) n ≫ (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n := by
        erw [assoc, assoc, cut_le_ge_via_zero_assoc]; rfl
      have q21 : ((LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((posLine A).g Q.C) n ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).ιE) ≫
          ((CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ -1)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE ≫
            inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n) = 0 := by
        erw [assoc, assoc, reassoc_of% h_ge0_le1', zero_comp, comp_zero, comp_zero]
      have q22 : ((LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((posLine A).g Q.C) n ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).ιE) ≫
          ((CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE ≫
            inrX ((posLine A).g Q.C) n ≫ (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n) =
          (LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((posLine A).g Q.C) n ≫
            inrX ((posLine A).g Q.C) n ≫ (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n := by
        erw [assoc, assoc, cut_ιE_πE_assoc]; rfl
      erw [q11, q12, q21, q22]
      abel
    have hT : ((LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
          (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE ≫
          (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).πE) ≫ (uh Q).f n =
        (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE ≫
            inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n +
          (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).πE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE ≫
            inrX ((posLine A).g Q.C) n ≫ (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n := by
      rw [uh, add_f_apply, comp_f, comp_f, HalfLineData.jC_f, HalfLineData.jC_f]
      simp only [βNat_app, id_comp]
      have h1' : (((CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE) ≫
            inrX ((negLine A).g Q.C) n) ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n =
          (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).πE ≫
            inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n :=
        (Category.assoc _ _ _).trans (Category.assoc _ _ _)
      have h2' : (((CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE) ≫
            inrX ((posLine A).g Q.C) n) ≫ (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n =
          (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ 0 ≤ v)).πE ≫
            inrX ((posLine A).g Q.C) n ≫ (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n :=
        (Category.assoc _ _ _).trans (Category.assoc _ _ _)
      erw [h1', h2']
      change ((LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v ≤ 0)).ιE ≫
            (CZ.cut ((Δc A).F.obj (Q.C.X n)) (fun v ↦ v = 0)).πE) ≫ (_ + _) = _
      rw [comp_add]
      simp only [assoc]
      exact congrArg₂ (· + ·)
        (congrArg _ (congrArg _ (Category.assoc _ _ _)))
        (congrArg _ (congrArg _ (Category.assoc _ _ _)))
    have hR1 : (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫
          (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n =
        (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ fstX ((negLine A).g Q.C) n (n - 1) (by simp) ≫
            inlX ((negLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n +
          (LTheory.sumFst (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((negLine A).g Q.C) n ≫
            inrX ((negLine A).g Q.C) n ≫ (LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n := by
      conv_lhs => rw [← id_comp ((LTheory.sumInl (Glue.bS (pairY Q) (pairZ Q))).f n), h1]
      rw [add_comp, comp_add]
      exact congrArg₂ (· + ·) (congrArg _ (Category.assoc _ _ _)) (congrArg _ (Category.assoc _ _ _))
    have hR2 : (LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫
          (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n =
        (LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫ fstX ((posLine A).g Q.C) n (n - 1) (by simp) ≫
            inlX ((posLine A).g Q.C) (n - 1) n (by simp) ≫
              (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n +
          (LTheory.sumSnd (Glue.bS (pairY Q) (pairZ Q))).f n ≫ sndX ((posLine A).g Q.C) n ≫
            inrX ((posLine A).g Q.C) n ≫ (LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n := by
      conv_lhs => rw [← id_comp ((LTheory.sumInr (Glue.bS (pairY Q) (pairZ Q))).f n), h2]
      rw [add_comp, comp_add]
      exact congrArg₂ (· + ·) (congrArg _ (Category.assoc _ _ _)) (congrArg _ (Category.assoc _ _ _))
    refine (congrArg₂ (· + ·) hT ((comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·) hP1 hP2))).trans ?_
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hR1.symm hR2.symm).trans h3)
    abel

end Honest

lemma isKarEquiv_of_homotopyEquiv {V : Type*} [Category V] [Preadditive V]
    {X Y : ChainComplex V ℤ} (e : HomotopyEquiv X Y) {p : X ⟶ X} {q : Y ⟶ Y} (hp : p ≫ p = p)
    (hq : q ≫ q = q) (h : p ≫ e.hom = e.hom ≫ q) : LTheory.IsKarEquiv p q (p ≫ e.hom) := by
  refine ⟨q ≫ e.inv ≫ p, by simp [reassoc_of% hq, hp], ⟨?_⟩, ⟨?_⟩⟩
  · refine LTheory.homotopyCongr ((e.homotopyInvHomId.compRight q).compLeft q) ?_ (by simp [hq])
    simp only [assoc, reassoc_of% h, h, hq]
  · refine LTheory.homotopyCongr ((e.homotopyHomInvId.compRight p).compLeft p) ?_ (by simp [hp])
    simp only [assoc, ← reassoc_of% h, reassoc_of% hp]

section KarUnion

variable {A : LTheory.InvCat} {N : ℤ} (Q : LTheory.SymPoincare A.inv N)

lemma u_eq_uh : Glue.u (σQ Q) (pairY Q) (pairZ Q) = uh Q ≫ Glue.pS (pairY Q) (pairZ Q) := by
  have hY : (σQ Q).ιB ≫ (pairY Q).j = (negLine A).jC Q.C ≫ (pairY Q).pD :=
    Glue.p_comp_W_j (pairY Q)
  have hZ : Glue.jY (pairZ Q) = (posLine A).jC Q.C ≫ (pairZ Q).pD := rfl
  rw [Glue.u, Glue.β, hY, hZ, uh, Glue.pS]
  simp only [comp_add, add_comp, assoc, sumInl_sumFst_assoc, sumInl_sumSnd_assoc,
    sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero, zero_add]

lemma p_uh : (Q.map (CZ.atZero A)).p ≫ uh Q = uh Q ≫ Glue.pS (pairY Q) (pairZ Q) := by
  have h₁ : (Q.map (CZ.atZero A)).p ≫ (negLine A).jC Q.C = (negLine A).jC Q.C ≫ (pairY Q).pD :=
    (negLine A).jC_natural Q.p
  have h₂ : (Q.map (CZ.atZero A)).p ≫ (posLine A).jC Q.C = (posLine A).jC Q.C ≫ (pairZ Q).pD :=
    (posLine A).jC_natural Q.p
  rw [uh, Glue.pS]
  simp only [comp_add, add_comp, assoc, sumInl_sumFst_assoc, sumInl_sumSnd_assoc,
    sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero, zero_add,
    reassoc_of% h₁, reassoc_of% h₂]

lemma pS_unionα : Glue.pS (pairY Q) (pairZ Q) ≫ unionα Q = unionα Q ≫ (CZ.lineData A).map Q.p := by
  have h₁ : (pairY Q).pD ≫ aY A Q.C = aY A Q.C ≫ (CZ.lineData A).map Q.p :=
    HalfLineData.aMap_natural _ _
  have h₂ : (pairZ Q).pD ≫ aZ A Q.C = aZ A Q.C ≫ (CZ.lineData A).map Q.p :=
    HalfLineData.aMap_natural _ _
  rw [unionα, Glue.pS]
  simp only [comp_add, add_comp, assoc, sumInl_sumFst_assoc, sumInl_sumSnd_assoc,
    sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero, zero_add, h₁, h₂]

abbrev ph : LTheory.cone (uh Q) ⟶ LTheory.cone (uh Q) :=
  LTheory.coneMap (Q.map (CZ.atZero A)).p (Glue.pS (pairY Q) (pairZ Q)) (p_uh Q)

lemma ph_idem : ph Q ≫ ph Q = ph Q :=
  coneMap_idem _ (Q.map (CZ.atZero A)).p_idem (Glue.pS_idem _ _)

abbrev unionΦ : Glue.U (σQ Q) (pairY Q) (pairZ Q) ⟶ LTheory.cone (uh Q) :=
  LTheory.coneMap (Q.map (CZ.atZero A)).p (Glue.pS (pairY Q) (pairZ Q))
    (by rw [u_eq_uh, assoc, Glue.pS_idem, p_uh])

abbrev unionΨ : LTheory.cone (uh Q) ⟶ Glue.U (σQ Q) (pairY Q) (pairZ Q) :=
  LTheory.coneMap (Q.map (CZ.atZero A)).p (Glue.pS (pairY Q) (pairZ Q))
    (by rw [u_eq_uh, ← assoc, p_uh, assoc, Glue.pS_idem])

lemma isKarEquiv_unionΦ :
    LTheory.IsKarEquiv (Glue.pU (σQ Q) (pairY Q) (pairZ Q)) (ph Q) (unionΦ Q) :=
  ⟨unionΨ Q, by simp only [coneMap_comp, (Q.map (CZ.atZero A)).p_idem, Glue.pS_idem],
    ⟨Homotopy.ofEq (by simp only [coneMap_comp, (Q.map (CZ.atZero A)).p_idem, Glue.pS_idem])⟩,
    ⟨Homotopy.ofEq (by simp only [coneMap_comp, (Q.map (CZ.atZero A)).p_idem, Glue.pS_idem])⟩⟩

lemma ph_coneToCoker : ph Q ≫ LTheory.coneToCoker (splitYZ Q) =
    LTheory.coneToCoker (splitYZ Q) ≫ (CZ.lineData A).map Q.p := by
  ext n : 1
  apply ext_from_X (uh Q) (n - 1) n (by simp)
  · simp
  · have := congrArg (fun f ↦ f.f n) (pS_unionα Q)
    simp only [comp_f] at this
    simp [this]

lemma unionΦ_coneToCoker : unionΦ Q ≫ ph Q ≫ LTheory.coneToCoker (splitYZ Q) =
    Glue.pU (σQ Q) (pairY Q) (pairZ Q) ≫ unionF Q := by
  ext n : 1
  apply ext_from_X (Glue.u (σQ Q) (pairY Q) (pairZ Q)) (n - 1) n (by simp)
  · simp [unionF, Homotopy.ofEq]; exact comp_zero.symm
  · have := congrArg (fun f ↦ f.f n) (Glue.pS_idem (pairY Q) (pairZ Q))
    simp only [comp_f] at this
    simp [unionF, reassoc_of% this]

lemma isKarEquiv_unionF :
    LTheory.IsKarEquiv (Glue.pU (σQ Q) (pairY Q) (pairZ Q)) ((CZ.lineData A).map Q.p)
      (Glue.pU (σQ Q) (pairY Q) (pairZ Q) ≫ unionF Q) := by
  rw [← unionΦ_coneToCoker]
  exact (isKarEquiv_unionΦ Q).comp (isKarEquiv_of_homotopyEquiv (LTheory.coneToCokerEquiv (splitYZ Q))
    (ph_idem Q) ((CZ.lineData A).sym Q).p_idem (ph_coneToCoker Q)) (Glue.pU_idem _ _ _) (ph_idem Q)
    ((CZ.lineData A).sym Q).p_idem

lemma pU_unionΦ : Glue.pU (σQ Q) (pairY Q) (pairZ Q) ≫ unionΦ Q = unionΦ Q := by
  simp only [coneMap_comp, (Q.map (CZ.atZero A)).p_idem, Glue.pS_idem]

lemma unionF_kar : Glue.pU (σQ Q) (pairY Q) (pairZ Q) ≫
    (Glue.pU (σQ Q) (pairY Q) (pairZ Q) ≫ unionF Q) ≫ (CZ.lineData A).map Q.p =
      Glue.pU (σQ Q) (pairY Q) (pairZ Q) ≫ unionF Q := by
  rw [← unionΦ_coneToCoker]
  simp only [assoc]
  rw [← ph_coneToCoker, reassoc_of% (ph_idem Q), reassoc_of% (pU_unionΦ Q)]

def unionConjKar : Homotopy (Compression.dualHom A.cz.inv (N + 1) (Glue.pU (σQ Q) (pairY Q) (pairZ Q) ≫
    unionF Q) ≫ ((pairY Q).union (pairZ Q)).φ ≫ (Glue.pU (σQ Q) (pairY Q) (pairZ Q) ≫ unionF Q))
      ((CZ.lineData A).sym Q).φ :=
  LTheory.homotopyCongr (unionConj Q) (by
    have hk : Compression.dualHom A.cz.inv (N + 1) (Glue.pU (σQ Q) (pairY Q) (pairZ Q)) ≫
        LTheory.unionφ (pairY Q) (pairZ Q) ≫ Glue.pU (σQ Q) (pairY Q) (pairZ Q) =
          LTheory.unionφ (pairY Q) (pairZ Q) := ((pairY Q).union (pairZ Q)).φ_kar
    rw [dualHom_comp]
    simp only [assoc]
    erw [reassoc_of% hk]) rfl

end KarUnion

section Main

variable {A : LTheory.InvCat} {N : ℤ} (Q : LTheory.SymPoincare A.inv N)

theorem nonempty_union_isometry :
    Nonempty (((pairY Q).union (pairZ Q)).HomotopyIsometry ((CZ.lineData A).sym Q)) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := isKarEquiv_unionF Q
  exact ⟨⟨_, g, unionF_kar Q, hg, H₂, H₁, unionConjKar Q⟩⟩

theorem cls_union_pairY_pairZ :
    LTheory.Lconc.cls ((pairY Q).union (pairZ Q)) = LTheory.Lconc.tensorLine A N (LTheory.Lconc.cls Q) := by
  obtain ⟨e⟩ := nonempty_union_isometry Q
  rw [LTheory.Lconc.cls_eq_of_isometry e, LTheory.Lconc.tensorLine_cls]

lemma negHalf_pairY (r : ℤ) : CZ.negHalf A ((pairY Q).D.X r) :=
  cone_X_mem (CZ.negHalf A) ((negLine A).g Q.C)
    (fun _ ↦ Exists.intro (-1) fun _ hv ↦ isZero_cut_E _ _ (by omega))
    (fun _ ↦ Exists.intro 0 fun _ hv ↦ isZero_cut_E _ _ (by omega)) r

lemma posHalf_pairZ (r : ℤ) : CZ.posHalf A ((pairZ Q).D.X r) :=
  cone_X_mem (CZ.posHalf A) ((posLine A).g Q.C)
    (fun _ ↦ Exists.intro 0 fun _ hv ↦ isZero_cut_E _ _ (by omega))
    (fun _ ↦ Exists.intro 0 fun _ hv ↦ isZero_cut_E _ _ (by omega)) r

end Main

end CZ

theorem halfLineSplitKar (A : LTheory.InvCat) (N : ℤ) : LTheory.HalfLineSplitKar A N := fun Q ↦
  ⟨CZ.pairY Q, CZ.pairZ Q, CZ.negHalf_pairY Q, CZ.posHalf_pairZ Q,
    Or.inl (CZ.cls_union_pairY_pairZ Q)⟩

theorem halfLineSplit (A : LTheory.InvCat) (N : ℤ) : LTheory.HalfLineSplit A N := fun Q _ ↦
  halfLineSplitKar A N Q

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := fun A N ↦ OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.halfLineSplitKar A N
