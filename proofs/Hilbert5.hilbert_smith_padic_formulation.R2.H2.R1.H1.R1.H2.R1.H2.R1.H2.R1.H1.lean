import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.LTheory.Model.LiftingPairNull
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex

noncomputable section

namespace LineData

variable {A B : LTheory.InvCat} (L : LTheory.LineData A B) {N : ℤ} {D : LTheory.SymPoincare A.inv N}

def freePairOn (Y : LTheory.PairOn D) : LTheory.PairOn (L.sym D) :=
  ((L.pair Y.toPair).freeLineD L Y.pD_idem Y.support
    (LTheory.KarHtpyEquiv.refl (L.pair Y.toPair).pD_idem)).toPairOn

@[simp]
lemma freePairOn_pD (Y : LTheory.PairOn D) : (L.freePairOn Y).pD = 𝟙 _ := rfl

end LineData

namespace KaroubiFiltration

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A}

theorem LiftingPair.nullCobordant_bd {N : ℤ} {D' : LTheory.SymPoincare F.quot.inv (N + 1)}
    (P : F.LiftingPair D') (Y : LTheory.PairOn D')
    (hpY : ∀ r, 0 ≤ r → r ≤ N + 1 + 1 → Y.pD.f r = 𝟙 _) (hN : 0 ≤ N + 1) :
    LTheory.NullCobordant P.bd :=
  LTheory.TriadOn.nullCobordant_lift_of_quotPair (F := F) (W := LTheory.PairData.ofPairOn P.X.toPairOn) P.mem
    (LTheory.PairData.isPoincare_ofPairOn _) (Y.retargetIso P.iso.symm) hpY hN

theorem liftingPairNull (F : LTheory.KaroubiFiltration A) : F.LiftingPairNull := by
  intro k N D hN hD P n h
  obtain ⟨Y⟩ := nullCobordant_iff_nonempty_pairOn.1 hD
  let L := CZ.lineData (F.quot.czIter k)
  let Φ := (F.czIterQuotIso (k + 1)).inv
  let Z : LTheory.PairOn ((L.sym D).map Φ) := ((L.freePairOn Y).toPair.map Φ).toPairOn
  have hbd : LTheory.NullCobordant (KaroubiFiltration.LiftingPair.bd P) :=
    KaroubiFiltration.LiftingPair.nullCobordant_bd P Z (fun r _ _ ↦ by
      dsimp [Z, LTheory.SymPair.toPairOn]; simp; rfl) (by omega)
  have h0 : KaroubiFiltration.LiftingPair.bdCls P = 0 := LTheory.Lconc.cls_eq_zero hbd
  simp [KaroubiFiltration.LiftingPairAt.bdClsAt, h0]

end KaroubiFiltration

theorem liftingPairNullAll : LTheory.LiftingPairNullAll := fun _ F ↦ F.liftingPairNull

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.LiftingClosedSubAux
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

variable {V : Type*} [Category V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

variable (J N) in

structure RawSym where
  C : ChainComplex V ℤ
  p : C ⟶ C
  p_idem : p ≫ p = p
  φ : Compression.dualComplex J N C ⟶ C
  φ_kar : Compression.dualHom J N p ≫ φ ≫ p = φ
  symm : LTheory.IsStrictSymm J N φ
  poincare : LTheory.IsPoincare J N p φ

namespace RawSym

@[simp] lemma p_idem_simp.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (self : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} self) (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} self)) (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} self) := @HSFormal.LTheory.RawSym.p_idem.{_lu0, _lu1}
@[simp] lemma p_idem_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (self : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} self) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.RawSym.p_idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e

variable (P Q : RawSym J N)

abbrev ofSymPoincare (P : LTheory.SymPoincare J N) : RawSym J N :=
  ⟨P.C, P.p, P.p_idem, P.φ, P.φ_kar, P.symm, P.poincare⟩

@[simp] lemma ofSymPoincare_C.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} (HSFormal.LTheory.RawSym.ofSymPoincare.{_lu0, _lu1} P)) (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) := by intros; rfl
@[simp] lemma ofSymPoincare_p.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N), Eq.{_lu1 + 1} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} (HSFormal.LTheory.RawSym.ofSymPoincare.{_lu0, _lu1} P)) (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} P) := by intros; rfl
@[simp] lemma ofSymPoincare_φ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N), Eq.{_lu1 + 1} (HSFormal.LTheory.RawSym.φ.{_lu0, _lu1} (HSFormal.LTheory.RawSym.ofSymPoincare.{_lu0, _lu1} P)) (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} P) := by intros; rfl
abbrev neg : RawSym J N where
  C := P.C
  p := P.p
  p_idem := P.p_idem
  φ := -P.φ
  φ_kar := by simp [P.φ_kar]
  symm := P.symm.neg
  poincare := P.poincare.neg

@[simp] lemma neg_C.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} (HSFormal.LTheory.RawSym.neg.{_lu0, _lu1} P)) (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} P) := by intros; rfl
@[simp] lemma neg_p.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N), Eq.{_lu1 + 1} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} (HSFormal.LTheory.RawSym.neg.{_lu0, _lu1} P)) (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} P) := by intros; rfl
@[simp] lemma neg_φ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N), Eq.{_lu1 + 1} (HSFormal.LTheory.RawSym.φ.{_lu0, _lu1} (HSFormal.LTheory.RawSym.neg.{_lu0, _lu1} P)) (Neg.neg.{_lu1} (HSFormal.LTheory.RawSym.φ.{_lu0, _lu1} P)) := by intros; rfl
@[simp]
lemma φ_comp_p : P.φ ≫ P.p = P.φ := by
  rw [← P.φ_kar]; simp

@[simp] lemma φ_comp_p_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} P) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.φ.{_lu0, _lu1} P) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} P) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.φ.{_lu0, _lu1} P) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.RawSym.φ_comp_p.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma dualHom_p_comp_φ : Compression.dualHom J N P.p ≫ P.φ = P.φ := by
  conv_lhs => rw [← P.φ_kar]
  rw [← assoc, ← dualHom_comp, P.p_idem, P.φ_kar]

@[simp] lemma dualHom_p_comp_φ_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} P) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} P)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.φ.{_lu0, _lu1} P) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.φ.{_lu0, _lu1} P) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.RawSym.dualHom_p_comp_φ.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
abbrev sum (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r)) : RawSym J N where
  C := LTheory.sumComplex b
  p := LTheory.sumFst b ≫ P.p ≫ LTheory.sumInl b + LTheory.sumSnd b ≫ Q.p ≫ LTheory.sumInr b
  p_idem := by simp
  φ := Compression.dualHom J N (LTheory.sumInl b) ≫ P.φ ≫ LTheory.sumInl b + Compression.dualHom J N (LTheory.sumInr b) ≫ Q.φ ≫ LTheory.sumInr b
  φ_kar := by simp
  symm := (P.symm.conj _).add (Q.symm.conj _)
  poincare := by
    obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := P.poincare
    obtain ⟨ψ', hψ', ⟨H₁'⟩, ⟨H₂'⟩⟩ := Q.poincare
    refine ⟨LTheory.sumFst b ≫ ψ ≫ Compression.dualHom J N (LTheory.sumFst b) + LTheory.sumSnd b ≫ ψ' ≫ Compression.dualHom J N (LTheory.sumSnd b),
      by simp [reassoc_of% hψ, reassoc_of% hψ'], ⟨LTheory.homotopyCongr
        (((H₁.compLeft (LTheory.sumFst b)).compRight (LTheory.sumInl b)).add
          ((H₁'.compLeft (LTheory.sumSnd b)).compRight (LTheory.sumInr b))) (by simp) (by simp)⟩,
      ⟨LTheory.homotopyCongr
        (((H₂.compLeft (Compression.dualHom J N (LTheory.sumInl b))).compRight (Compression.dualHom J N (LTheory.sumFst b))).add
          ((H₂'.compLeft (Compression.dualHom J N (LTheory.sumInr b))).compRight (Compression.dualHom J N (LTheory.sumSnd b))))
        (by simp) (by simp)⟩⟩

@[simp] lemma sum_C_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P Q : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} Q) r)) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} (HSFormal.LTheory.RawSym.sum.{_lu0, _lu1} P Q b)) r) (CategoryTheory.Limits.BinaryBicone.pt.{_lu1, _lu0} (b r)) := by intros; rfl
@[simp] lemma sum_C_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P Q : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} Q) r)) (r r' : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} (HSFormal.LTheory.RawSym.sum.{_lu0, _lu1} P Q b)) r r') (HAdd.hAdd.{_lu1, _lu1, _lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Limits.BinaryBicone.fst.{_lu1, _lu0} (b r)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} P) r r') (CategoryTheory.Limits.BinaryBicone.inl.{_lu1, _lu0} (b r')))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Limits.BinaryBicone.snd.{_lu1, _lu0} (b r)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} Q) r r') (CategoryTheory.Limits.BinaryBicone.inr.{_lu1, _lu0} (b r'))))) := by intros; rfl
@[simp] lemma sum_p.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P Q : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} Q) r)), Eq.{_lu1 + 1} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} (HSFormal.LTheory.RawSym.sum.{_lu0, _lu1} P Q b)) (HAdd.hAdd.{_lu1, _lu1, _lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.sumFst.{_lu1, _lu0} b) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} P) (HSFormal.LTheory.sumInl.{_lu1, _lu0} b))) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.sumSnd.{_lu1, _lu0} b) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} Q) (HSFormal.LTheory.sumInr.{_lu1, _lu0} b)))) := by intros; rfl
@[simp] lemma sum_φ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P Q : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} Q) r)), Eq.{_lu1 + 1} (HSFormal.LTheory.RawSym.φ.{_lu0, _lu1} (HSFormal.LTheory.RawSym.sum.{_lu0, _lu1} P Q b)) (HAdd.hAdd.{_lu1, _lu1, _lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (HSFormal.LTheory.sumInl.{_lu1, _lu0} b)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.φ.{_lu0, _lu1} P) (HSFormal.LTheory.sumInl.{_lu1, _lu0} b))) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (HSFormal.LTheory.sumInr.{_lu1, _lu0} b)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.φ.{_lu0, _lu1} Q) (HSFormal.LTheory.sumInr.{_lu1, _lu0} b)))) := by intros; rfl
abbrev transport {C' : ChainComplex V ℤ} {p' : C' ⟶ C'} (e : LTheory.KarHtpyEquiv P.p p')
    (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) : LTheory.SymPoincare J N where
  C := C'
  p := p'
  p_idem := hp'
  support := hs
  φ := Compression.dualHom J N e.f ≫ P.φ ≫ e.f
  φ_kar := by simp only [assoc, e.fp]; rw [← assoc, ← dualHom_comp, e.fp]
  symm := P.symm.conj e.f
  poincare := (e.dual J N).isKarEquiv.comp (LTheory.IsKarEquiv.comp P.poincare e.isKarEquiv
    (dualHom_idem P.p_idem) P.p_idem hp') (dualHom_idem hp') (dualHom_idem P.p_idem) hp'

@[simp] lemma transport_C.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} P) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} (HSFormal.LTheory.RawSym.transport.{_lu0, _lu1} P e hp' hs)) C' := by intros; rfl
@[simp] lemma transport_p.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} P) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} (HSFormal.LTheory.RawSym.transport.{_lu0, _lu1} P e hp' hs)) p' := by intros; rfl
@[simp] lemma transport_φ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (P : HSFormal.LTheory.RawSym.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} P) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} (HSFormal.LTheory.RawSym.transport.{_lu0, _lu1} P e hp' hs)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (HSFormal.LTheory.KarHtpyEquiv.f.{_lu1, _lu0} e)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawSym.φ.{_lu0, _lu1} P) (HSFormal.LTheory.KarHtpyEquiv.f.{_lu1, _lu0} e))) := by intros; rfl
end RawSym

namespace KarHtpyEquiv

variable {C C' D D' : ChainComplex V ℤ} {p : C ⟶ C} {p' : C' ⟶ C'} {q : D ⟶ D}
  {q' : D' ⟶ D'} (e : LTheory.KarHtpyEquiv p p') (e' : LTheory.KarHtpyEquiv q q')
  (b : ∀ r, BinaryBicone (C.X r) (D.X r)) (b' : ∀ r, BinaryBicone (C'.X r) (D'.X r))

abbrev sum : LTheory.KarHtpyEquiv (LTheory.sumFst b ≫ p ≫ LTheory.sumInl b + LTheory.sumSnd b ≫ q ≫ LTheory.sumInr b)
    (LTheory.sumFst b' ≫ p' ≫ LTheory.sumInl b' + LTheory.sumSnd b' ≫ q' ≫ LTheory.sumInr b') where
  f := LTheory.sumFst b ≫ e.f ≫ LTheory.sumInl b' + LTheory.sumSnd b ≫ e'.f ≫ LTheory.sumInr b'
  g := LTheory.sumFst b' ≫ e.g ≫ LTheory.sumInl b + LTheory.sumSnd b' ≫ e'.g ≫ LTheory.sumInr b
  pf := by simp [add_comp, comp_add]
  fp := by simp [add_comp, comp_add]
  pg := by simp [add_comp, comp_add]
  gp := by simp [add_comp, comp_add]
  fg := LTheory.homotopyCongr (((e.fg.compLeft (LTheory.sumFst b)).compRight (LTheory.sumInl b)).add
      ((e'.fg.compLeft (LTheory.sumSnd b)).compRight (LTheory.sumInr b))) (by simp [add_comp, comp_add])
      (by simp)
  gf := LTheory.homotopyCongr (((e.gf.compLeft (LTheory.sumFst b')).compRight (LTheory.sumInl b')).add
      ((e'.gf.compLeft (LTheory.sumSnd b')).compRight (LTheory.sumInr b'))) (by simp [add_comp, comp_add])
      (by simp)

@[simp] lemma sum_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C C' D D' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} {q : Quiver.Hom.{_lu1, max _lu0 _lu1} D D} {q' : Quiver.Hom.{_lu1, max _lu0 _lu1} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} p p') (e' : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} q q') (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C r) (HomologicalComplex.X.{_lu1, _lu0, 0} D r)) (b' : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C' r) (HomologicalComplex.X.{_lu1, _lu0, 0} D' r)), Eq.{_lu1 + 1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu1, _lu0} (HSFormal.LTheory.KarHtpyEquiv.sum.{_lu0, _lu1} e e' b b')) (HAdd.hAdd.{_lu1, _lu1, _lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.sumFst.{_lu1, _lu0} b) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu1, _lu0} e) (HSFormal.LTheory.sumInl.{_lu1, _lu0} b'))) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.sumSnd.{_lu1, _lu0} b) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu1, _lu0} e') (HSFormal.LTheory.sumInr.{_lu1, _lu0} b')))) := by intros; rfl
@[simp] lemma sum_fg.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C C' D D' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} {q : Quiver.Hom.{_lu1, max _lu0 _lu1} D D} {q' : Quiver.Hom.{_lu1, max _lu0 _lu1} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} p p') (e' : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} q q') (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C r) (HomologicalComplex.X.{_lu1, _lu0, 0} D r)) (b' : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C' r) (HomologicalComplex.X.{_lu1, _lu0, 0} D' r)), Eq.{_lu1 + 1} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu1, _lu0} (HSFormal.LTheory.KarHtpyEquiv.sum.{_lu0, _lu1} e e' b b')) (HSFormal.LTheory.homotopyCongr.{_lu1, _lu0, 0} (Homotopy.add.{_lu1, _lu0, 0} (Homotopy.compRight.{_lu1, _lu0, 0} (Homotopy.compLeft.{_lu1, _lu0, 0} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu1, _lu0} e) (HSFormal.LTheory.sumFst.{_lu1, _lu0} b)) (HSFormal.LTheory.sumInl.{_lu1, _lu0} b)) (Homotopy.compRight.{_lu1, _lu0, 0} (Homotopy.compLeft.{_lu1, _lu0, 0} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu1, _lu0} e') (HSFormal.LTheory.sumSnd.{_lu1, _lu0} b)) (HSFormal.LTheory.sumInr.{_lu1, _lu0} b))) (HSFormal.LTheory.KarHtpyEquiv.sum._proof_5.{_lu1, _lu0} e e' b b') (HSFormal.LTheory.KarHtpyEquiv.sum._proof_6.{_lu1, _lu0} b)) := by intros; rfl
@[simp] lemma sum_g.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C C' D D' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} {q : Quiver.Hom.{_lu1, max _lu0 _lu1} D D} {q' : Quiver.Hom.{_lu1, max _lu0 _lu1} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} p p') (e' : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} q q') (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C r) (HomologicalComplex.X.{_lu1, _lu0, 0} D r)) (b' : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C' r) (HomologicalComplex.X.{_lu1, _lu0, 0} D' r)), Eq.{_lu1 + 1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu1, _lu0} (HSFormal.LTheory.KarHtpyEquiv.sum.{_lu0, _lu1} e e' b b')) (HAdd.hAdd.{_lu1, _lu1, _lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.sumFst.{_lu1, _lu0} b') (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu1, _lu0} e) (HSFormal.LTheory.sumInl.{_lu1, _lu0} b))) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.sumSnd.{_lu1, _lu0} b') (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu1, _lu0} e') (HSFormal.LTheory.sumInr.{_lu1, _lu0} b)))) := by intros; rfl
@[simp] lemma sum_gf.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C C' D D' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} {q : Quiver.Hom.{_lu1, max _lu0 _lu1} D D} {q' : Quiver.Hom.{_lu1, max _lu0 _lu1} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} p p') (e' : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} q q') (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C r) (HomologicalComplex.X.{_lu1, _lu0, 0} D r)) (b' : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C' r) (HomologicalComplex.X.{_lu1, _lu0, 0} D' r)), Eq.{_lu1 + 1} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu1, _lu0} (HSFormal.LTheory.KarHtpyEquiv.sum.{_lu0, _lu1} e e' b b')) (HSFormal.LTheory.homotopyCongr.{_lu1, _lu0, 0} (Homotopy.add.{_lu1, _lu0, 0} (Homotopy.compRight.{_lu1, _lu0, 0} (Homotopy.compLeft.{_lu1, _lu0, 0} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu1, _lu0} e) (HSFormal.LTheory.sumFst.{_lu1, _lu0} b')) (HSFormal.LTheory.sumInl.{_lu1, _lu0} b')) (Homotopy.compRight.{_lu1, _lu0, 0} (Homotopy.compLeft.{_lu1, _lu0, 0} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu1, _lu0} e') (HSFormal.LTheory.sumSnd.{_lu1, _lu0} b')) (HSFormal.LTheory.sumInr.{_lu1, _lu0} b'))) (HSFormal.LTheory.KarHtpyEquiv.sum._proof_7.{_lu1, _lu0} e e' b b') (HSFormal.LTheory.KarHtpyEquiv.sum._proof_6.{_lu1, _lu0} b')) := by intros; rfl
end KarHtpyEquiv

namespace RelRawPair

variable [HasBinaryBiproducts V] {P : LTheory.SymPoincare J N} (X : LTheory.RelRawPair P)
  (hZ : ∀ r, IsZero (P.C.X r))
include hZ

lemma j_f_eq_zero (r : ℤ) : X.j.f r = 0 := (hZ r).eq_of_src _ _

abbrev topHom : Compression.dualComplex J (N + 1) X.D ⟶ X.D where
  f r := LTheory.relTop X.δφ r
  comm' r r' h := by simp [relTop_comm X.δφ r r' h, X.j_f_eq_zero hZ]

omit hZ in
@[simp] lemma topHom_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) r)) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.RelRawPair.topHom.{_lu0, _lu1} X hZ) r) (HSFormal.LTheory.relTop.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.δφ.{_lu0, _lu1} X) r) := by intros; rfl
def coneSnd : LTheory.cone X.j ⟶ X.D where
  f i := sndX X.j i
  comm' i i' h := by simp [d_sndX X.j i i' h, X.j_f_eq_zero hZ]

omit hZ in
@[simp] lemma coneSnd_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) r)) (i : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.RelRawPair.coneSnd.{_lu0, _lu1} X hZ) i) (HomologicalComplex.homotopyCofiber.sndX.{_lu1, _lu0, 0} (HSFormal.LTheory.RelRawPair.j.{_lu0, _lu1} X) i) := by intros; rfl
def coneIso : LTheory.cone X.j ≅ X.D where
  hom := X.coneSnd hZ
  inv := inr X.j
  hom_inv_id := by
    ext i
    have h : fstX X.j i (i - 1) (by simp) = 0 := (hZ _).eq_of_tgt _ _
    rw [comp_f, id_f, LTheory.cone.id_X X.j i (i - 1) (by simp), h]
    simp
  inv_hom_id := by ext; simp

omit hZ in
@[simp] lemma coneIso_hom.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) r)), Eq.{_lu1 + 1} (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RelRawPair.coneIso.{_lu0, _lu1} X hZ)) (HSFormal.LTheory.RelRawPair.coneSnd.{_lu0, _lu1} X hZ) := by intros; rfl
omit hZ in
@[simp] lemma coneIso_inv.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) r)), Eq.{_lu1 + 1} (CategoryTheory.Iso.inv.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RelRawPair.coneIso.{_lu0, _lu1} X hZ)) (HomologicalComplex.homotopyCofiber.inr.{_lu1, _lu0, 0} (HSFormal.LTheory.RelRawPair.j.{_lu0, _lu1} X)) := by intros; rfl
lemma relDuality_eq_of_isZero : LTheory.relDuality X.δφ = Compression.dualHom J (N + 1) (inr X.j) ≫ X.topHom hZ := by
  ext r
  simp [X.j_f_eq_zero hZ]

lemma inr_comp_coneIdem_comp_coneSnd :
    inr X.j ≫ LTheory.coneMap P.p X.pD (comm_of_kar P.p_idem X.pD_idem X.j_kar) ≫ X.coneSnd hZ =
      X.pD := by
  ext; simp

omit hZ in
lemma dualHom_pD_comp_δφ_hom (r r' : ℤ) :
    (Compression.dualHom J N X.pD).f r ≫ X.δφ.hom r r' = X.δφ.hom r r' := by
  conv_lhs => rw [← X.δφ_kar]
  rw [← assoc, ← comp_f, ← dualHom_comp, X.pD_idem, X.δφ_kar]

omit hZ in
lemma δφ_hom_comp_pD (r r' : ℤ) : X.δφ.hom r r' ≫ X.pD.f r' = X.δφ.hom r r' := by
  conv_lhs => rw [← X.δφ_kar]
  rw [assoc, assoc, ← comp_f, X.pD_idem, X.δφ_kar]

abbrev rawClosed : RawSym J (N + 1) where
  C := X.D
  p := X.pD
  p_idem := X.pD_idem
  φ := X.topHom hZ
  φ_kar := by
    ext r
    simp only [comp_f, dualHom_f, topHom_f]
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
@[simp] lemma rawClosed_C.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) r)), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.RawSym.C.{_lu0, _lu1} (HSFormal.LTheory.RelRawPair.rawClosed.{_lu0, _lu1} X hZ)) (HSFormal.LTheory.RelRawPair.D.{_lu0, _lu1} X) := by intros; rfl
omit hZ in
@[simp] lemma rawClosed_p.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) r)), Eq.{_lu1 + 1} (HSFormal.LTheory.RawSym.p.{_lu0, _lu1} (HSFormal.LTheory.RelRawPair.rawClosed.{_lu0, _lu1} X hZ)) (HSFormal.LTheory.RelRawPair.pD.{_lu0, _lu1} X) := by intros; rfl
omit hZ in
@[simp] lemma rawClosed_φ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) (hZ : ∀ (r : ℤ), CategoryTheory.Limits.IsZero.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} P) r)), Eq.{_lu1 + 1} (HSFormal.LTheory.RawSym.φ.{_lu0, _lu1} (HSFormal.LTheory.RelRawPair.rawClosed.{_lu0, _lu1} X hZ)) (HSFormal.LTheory.RelRawPair.topHom.{_lu0, _lu1} X hZ) := by intros; rfl
end RelRawPair

section ZeroCone

variable [HasBinaryBiproducts V] [HasFiniteBiproducts V] (K : ChainComplex V ℤ)

abbrev zcone : ChainComplex V ℤ := LTheory.cone (0 : K ⟶ (HomologicalComplex.zero : ChainComplex V ℤ))

@[simp]
lemma zcone_fstX_inlX (n k : ℤ) (h : (ComplexShape.down ℤ).Rel n k) :
    fstX (0 : K ⟶ HomologicalComplex.zero) n k h ≫ inlX (0 : K ⟶ HomologicalComplex.zero) k n h =
      𝟙 _ := by
  have h0 : sndX (0 : K ⟶ HomologicalComplex.zero) n = 0 := (isZero_zero V).eq_of_tgt _ _
  apply ext_to_X _ n k h
  · simp
  · simp [h0]

def zconeIso : K ≅ LTheory.desusp (zcone K) where
  hom :=
    { f := fun r ↦ inlX (0 : K ⟶ HomologicalComplex.zero) r (r + 1) (down_rel_succ r)
      comm' := fun r r' h ↦ by
        obtain rfl : r = r' + 1 := by simp at h; omega
        simp [inlX_d _ (r' + 1 + 1) (r' + 1) r' (down_rel_succ _) (down_rel_succ _)] }
  inv := LTheory.coneFst (0 : K ⟶ HomologicalComplex.zero)
  hom_inv_id := by ext; simp [LTheory.coneFst]
  inv_hom_id := by ext n; simp [LTheory.coneFst]

@[simp] lemma zconeIso_hom_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (K : ChainComplex.{_lu1, _lu0, 0} V ℤ) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (CategoryTheory.Iso.hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.zconeIso.{_lu0, _lu1} K)) r) (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} 0 r (HAdd.hAdd.{0, 0, 0} r 1) (HSFormal.LTheory.down_rel_succ r)) := by intros; rfl
@[simp] lemma zconeIso_inv.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (K : ChainComplex.{_lu1, _lu0, 0} V ℤ), Eq.{_lu1 + 1} (CategoryTheory.Iso.inv.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.zconeIso.{_lu0, _lu1} K)) (HSFormal.LTheory.coneFst.{_lu1, _lu0} 0) := by intros; rfl
variable (J : Compression.StrictInvolution V) (M : ℤ)

def zconeDualIsoX (r : ℤ) : (Compression.dualComplex J (M + 1) (zcone K)).X r ≅ (Compression.dualComplex J M K).X r where
  hom := r.negOnePow • J.star (inlX (0 : K ⟶ HomologicalComplex.zero) (M - r) (M + 1 - r)
    (down_rel_sub M r))
  inv := r.negOnePow • J.star (fstX (0 : K ⟶ HomologicalComplex.zero) (M + 1 - r) (M - r)
    (down_rel_sub M r))
  hom_inv_id := by
    simp only [dualComplex_X, Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
      Int.units_mul_self, one_smul, ← J.star_comp, zcone_fstX_inlX]
    exact J.star_id _
  inv_hom_id := by
    simp only [dualComplex_X, Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
      Int.units_mul_self, one_smul, LTheory.cone.star_fstX_inlX]

@[simp] lemma zconeDualIsoX_hom.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (K : ChainComplex.{_lu1, _lu0, 0} V ℤ) (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (M r : ℤ), Eq.{_lu1 + 1} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HSFormal.LTheory.zconeDualIsoX.{_lu0, _lu1} K J M r)) (HSMul.hSMul.{0, _lu1, _lu1} r.negOnePow (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} 0 (HSub.hSub.{0, 0, 0} M r) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} M 1) r) (HSFormal.LTheory.down_rel_sub M r)))) := by intros; rfl
@[simp] lemma zconeDualIsoX_inv.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (K : ChainComplex.{_lu1, _lu0, 0} V ℤ) (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (M r : ℤ), Eq.{_lu1 + 1} (CategoryTheory.Iso.inv.{_lu1, _lu0} (HSFormal.LTheory.zconeDualIsoX.{_lu0, _lu1} K J M r)) (HSMul.hSMul.{0, _lu1, _lu1} r.negOnePow (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} 0 (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} M 1) r) (HSub.hSub.{0, 0, 0} M r) (HSFormal.LTheory.down_rel_sub M r)))) := by intros; rfl
def zconeDualIso : Compression.dualComplex J (M + 1) (zcone K) ≅ Compression.dualComplex J M K :=
  Hom.isoOfComponents (zconeDualIsoX K J M) fun r r' h ↦ by
    obtain rfl : r = r' + 1 := by simp at h; omega
    apply LTheory.cone.ext_star (J := J) (0 : K ⟶ HomologicalComplex.zero) (M + 1 - (r' + 1))
      (M - (r' + 1)) (down_rel_sub M (r' + 1))
    · simp only [zconeDualIsoX_hom, dualComplex_d, Linear.units_smul_comp, Linear.comp_units_smul,
        LTheory.cone.star_fstX_inlX_assoc, smul_smul, LTheory.cone.star_fstX_d_assoc _ (M + 1 - r')
          (M + 1 - (r' + 1)) (M - (r' + 1)) (by simp; omega) (down_rel_sub M (r' + 1)), neg_comp,
        assoc, LTheory.cone.star_fstX_inlX' _ (by simp; omega : (ComplexShape.down ℤ).Rel
          (M + 1 - r') (M + 1 - (r' + 1))) (down_rel_sub M r'), smul_neg, star_d_XIsoOfEq]
      rw [Int.negOnePow_succ]
      simp
    · exact (isZero_zero V).eq_of_src _ _

@[simp]
lemma zconeDualIso_hom_f (r : ℤ) : (zconeDualIso K J M).hom.f r = (zconeDualIsoX K J M r).hom :=
  rfl

@[simp]
lemma zconeDualIso_inv_f (r : ℤ) : (zconeDualIso K J M).inv.f r = (zconeDualIsoX K J M r).inv :=
  rfl

end ZeroCone

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.LiftingClosedSubTrace
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

namespace TriadOn

abbrev _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymPoincare.zconeIdem {A : LTheory.InvCat} {N : ℤ} (Q : LTheory.SymPoincare A.inv N) :
    zcone Q.C ⟶ zcone Q.C :=
  LTheory.coneMap Q.p (0 : (HomologicalComplex.zero : ChainComplex A ℤ) ⟶ HomologicalComplex.zero)
    (by simp)

lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymPoincare.zconeIdem_idem {A : LTheory.InvCat} {N : ℤ}
    (Q : LTheory.SymPoincare A.inv N) : Q.zconeIdem ≫ Q.zconeIdem = Q.zconeIdem :=
  coneMap_idem _ Q.p_idem (by simp)

def _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymPoincare.zconeDual {A : LTheory.InvCat} {N : ℤ} (Q : LTheory.SymPoincare A.inv (N + 1)) :
    Compression.dualComplex A.inv (N + 1 + 1) (zcone Q.C) ⟶ LTheory.desusp (zcone Q.C) :=
  -((zconeDualIso Q.C A.inv (N + 1)).hom ≫ Q.φ ≫ (zconeIso Q.C).hom)

lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymPoincare.zconeDual_f {A : LTheory.InvCat} {N : ℤ}
    (Q : LTheory.SymPoincare A.inv (N + 1)) (r : ℤ) :
    Q.zconeDual.f r = (r + 1).negOnePow • A.inv.star (inlX (0 : Q.C ⟶ HomologicalComplex.zero) (N + 1 - r)
      (N + 1 + 1 - r) (down_rel_sub (N + 1) r)) ≫ Q.φ.f r ≫
        inlX (0 : Q.C ⟶ HomologicalComplex.zero) r (r + 1) (down_rel_succ r) := by
  simp [LTheory.SymPoincare.zconeDual, Int.negOnePow_succ]

lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymPoincare.zconeDualIso_conj {A : LTheory.InvCat} {N : ℤ}
    (Q : LTheory.SymPoincare A.inv (N + 1)) :
    (zconeDualIso Q.C A.inv (N + 1)).hom ≫ Compression.dualHom A.inv (N + 1) Q.p ≫
      (zconeDualIso Q.C A.inv (N + 1)).inv = Compression.dualHom A.inv (N + 1 + 1) Q.zconeIdem := by
  ext r
  simp only [comp_f, zconeDualIso_hom_f, zconeDualIso_inv_f, zconeDualIsoX_hom, zconeDualIsoX_inv,
    dualHom_f, Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self,
    one_smul, star_coneMap_f _ (N + 1 + 1 - r) (N + 1 - r) (down_rel_sub (N + 1) r), zero_f,
    A.inv.star_zero, zero_comp, comp_zero, add_zero]

lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymPoincare.zconeIso_conj {A : LTheory.InvCat} {N : ℤ}
    (Q : LTheory.SymPoincare A.inv N) :
    (zconeIso Q.C).inv ≫ Q.p ≫ (zconeIso Q.C).hom = LTheory.desuspMap Q.zconeIdem := by
  ext r
  simp [LTheory.coneFst, coneMap_f _ (r + 1) r (down_rel_succ r)]

lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymPoincare.isKarEquiv_zconeDual {A : LTheory.InvCat} {N : ℤ}
    (Q : LTheory.SymPoincare A.inv (N + 1)) :
    LTheory.IsKarEquiv (Compression.dualHom A.inv (N + 1 + 1) Q.zconeIdem) (LTheory.desuspMap Q.zconeIdem) Q.zconeDual := by
  have h := ((isPoincare_iff.mp Q.poincare).conjIso
    (zconeDualIso Q.C A.inv (N + 1)).symm).conjIsoRight (zconeIso Q.C)
  simp only [Iso.symm_inv, Iso.symm_hom, Q.zconeDualIso_conj, Q.zconeIso_conj] at h
  exact h.neg.of_eq (by simp [LTheory.SymPoincare.zconeDual])

lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymPoincare.zconeDual_kar {A : LTheory.InvCat} {N : ℤ}
    (Q : LTheory.SymPoincare A.inv (N + 1)) :
    Compression.dualHom A.inv (N + 1 + 1) Q.zconeIdem ≫ Q.zconeDual ≫ LTheory.desuspMap Q.zconeIdem = Q.zconeDual := by
  rw [← Q.zconeDualIso_conj, ← Q.zconeIso_conj]
  simp only [LTheory.SymPoincare.zconeDual, neg_comp, comp_neg, assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc, LTheory.SymPoincare.dualHom_p_comp_φ_assoc, LTheory.SymPoincare.φ_comp_p_assoc]

variable {A : LTheory.InvCat} {N : ℤ} {Q : LTheory.SymPoincare A.inv (N + 1)}
  (T : LTheory.TriadOn (LTheory.PairData.ofClosedZero Q) (LTheory.PairData.zero (LTheory.zeroP (J := A.inv) (N := N))))
  (hW : (LTheory.PairData.ofClosedZero Q).IsPoincare)

lemma isZero_zeroP_C (r : ℤ) : IsZero ((LTheory.zeroP (J := A.inv) (N := N)).C.X r) :=
  isZero_zeroP_X r

abbrev Zr : RawSym A.inv (N + 1) := (T.relBdRaw hW).rawClosed isZero_zeroP_C

abbrev bT (r : ℤ) : BinaryBicone (Q.C.X r) (T.ZD.X r) := BinaryBiproduct.bicone _ _

abbrev Bu : RawSym A.inv (N + 1) := (RawSym.ofSymPoincare Q).sum (T.Zr hW).neg T.bT

abbrev jU : LTheory.sumComplex T.bT ⟶ T.MD := LTheory.sumFst T.bT ≫ T.i₀' + LTheory.sumSnd T.bT ≫ T.i₁'

@[simp]
lemma sumInl_jU : LTheory.sumInl T.bT ≫ T.jU = T.i₀' := by simp [jU]

@[simp]
lemma sumInr_jU : LTheory.sumInr T.bT ≫ T.jU = T.i₁' := by simp [jU]

lemma Zr_φ_f (r : ℤ) : (T.Zr hW).φ.f r = T.R (N + 1 - r) r (by omega) ≫ T.pZ.f r := by
  simp [LTheory.RelRawPair.rawClosed, relTop_δφZ]

lemma jU_cycle : Compression.dualHom A.inv (N + 1) T.jU ≫ (T.Bu hW).φ ≫ T.jU = 0 := by
  have e₁ : Compression.dualHom A.inv (N + 1) T.jU ≫ Compression.dualHom A.inv (N + 1) (LTheory.sumInl T.bT) =
      Compression.dualHom A.inv (N + 1) T.i₀' := by rw [← dualHom_comp, sumInl_jU]
  have e₂ : Compression.dualHom A.inv (N + 1) T.jU ≫ Compression.dualHom A.inv (N + 1) (LTheory.sumInr T.bT) =
      Compression.dualHom A.inv (N + 1) T.i₁' := by rw [← dualHom_comp, sumInr_jU]
  simp only [Bu, RawSym.sum_φ, RawSym.ofSymPoincare_φ, RawSym.neg_φ, comp_add, add_comp, assoc,
    sumInl_jU, sumInr_jU, reassoc_of% e₁, reassoc_of% e₂]
  ext r
  have h := T.trace_cycle (N + 1 - r) r (by omega)
  simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp] at h
  erw [LTheory.PairData.relTop_ofClosed] at h
  simp only [add_f_apply, comp_f, dualHom_f, neg_f_apply, Zr_φ_f, relTop_δφZ, zero_f, neg_comp, comp_neg,
    sumInl_sumFst_assoc, sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc,
    zero_comp, comp_zero, add_zero, zero_add, neg_one_zsmul, assoc, h]
  abel

@[simp]
lemma p_i₀' : Q.p ≫ T.i₀' = T.i₀' := T.pD_i₀'

lemma jU_kar : (T.Bu hW).p ≫ T.jU ≫ T.pM = T.jU := by
  simp [Bu, jU, add_comp, comp_add]

abbrev δφU : Homotopy (Compression.dualHom A.inv (N + 1) T.jU ≫ (T.Bu hW).φ ≫ T.jU) 0 :=
  Homotopy.ofEq (T.jU_cycle hW)

abbrev ιU : LTheory.cone T.i₁' ⟶ LTheory.cone T.jU := LTheory.coneMap (LTheory.sumInr T.bT) (𝟙 T.MD) (by simp)

abbrev πU : LTheory.cone T.jU ⟶ zcone Q.C := LTheory.coneMap (LTheory.sumFst T.bT) 0 (by simp)

abbrev eU : LTheory.cone T.jU ⟶ LTheory.cone T.jU :=
  LTheory.coneMap (T.Bu hW).p T.pM (comm_of_kar (T.Bu hW).p_idem T.pM_idem (T.jU_kar hW))

lemma eU_idem : T.eU hW ≫ T.eU hW = T.eU hW := coneMap_idem _ (T.Bu hW).p_idem T.pM_idem

def splitU : LTheory.DegreewiseSplit T.ιU T.πU where
  t n := fstX T.jU n (n - 1) (down_rel_pred n) ≫ (T.bT (n - 1)).snd ≫
      inlX T.i₁' (n - 1) n (down_rel_pred n) + sndX T.jU n ≫ inrX T.i₁' n
  s n := fstX (0 : Q.C ⟶ HomologicalComplex.zero) n (n - 1) (down_rel_pred n) ≫
    (T.bT (n - 1)).inl ≫ inlX T.jU (n - 1) n (down_rel_pred n)
  it n := by
    apply ext_from_X T.i₁' (n - 1) n (down_rel_pred n) <;> simp [ιU]
  sq n := by
    apply ext_from_X (0 : Q.C ⟶ HomologicalComplex.zero) (n - 1) n (down_rel_pred n)
    · simp [πU]
    · exact (isZero_zero A).eq_of_src _ _
  total n := by
    apply ext_from_X T.jU (n - 1) n (down_rel_pred n)
    · simp only [ιU, πU, comp_add, add_comp, inlX_fstX_assoc, inlX_sndX_assoc, zero_comp,
        add_zero, assoc, inlX_coneMap_f, sumInr_f, inlX_coneMap_f_assoc, sumFst_f,
        BinaryBiproduct.bicone_fst, BinaryBiproduct.bicone_snd,
        BinaryBiproduct.bicone_inl, BinaryBiproduct.bicone_inr]
      rw [← assoc, ← assoc, ← add_comp, add_comm (biprod.snd ≫ biprod.inr), biprod.total]
      exact (id_comp _).trans (comp_id _).symm
    · simp [ιU, πU]

lemma eMT_ιU : T.eMT ≫ T.ιU = T.ιU ≫ T.eU hW := by
  rw [ιU, coneMap_comp, coneMap_comp]
  exact coneMap_eq_of_eq _ _ (by simp [Bu]) (by simp)

lemma eU_πU : T.eU hW ≫ T.πU = T.πU ≫ Q.zconeIdem := by
  rw [πU, coneMap_comp, coneMap_comp]
  exact coneMap_eq_of_eq _ _ (by simp [Bu]) (by simp)

def karSplitU : LTheory.KarSplit T.eMT (T.eU hW) Q.zconeIdem T.ιU T.πU :=
  LTheory.KarSplit.ofDegreewise T.splitU T.eMT_idem (T.eU_idem hW) Q.zconeIdem_idem (T.eMT_ιU hW) (T.eU_πU hW)

@[simp]
lemma star_biprod_fst_inl (X Y : A) :
    A.inv.star (biprod.fst : X ⊞ Y ⟶ X) ≫ A.inv.star (biprod.inl : X ⟶ X ⊞ Y) = 𝟙 X := by
  rw [← A.inv.star_comp, biprod.inl_fst, A.inv.star_id]

@[simp] lemma star_biprod_fst_inl_assoc {A : HSFormal.LTheory.InvCat} (X Y : A) {Z : A} (h : X ⟶ Z) :
    A.inv.star (CategoryTheory.Limits.biprod.fst : X ⊞ Y ⟶ X) ≫ A.inv.star (CategoryTheory.Limits.biprod.inl : X ⟶ X ⊞ Y) ≫ h = h := by
  rw [← CategoryTheory.Category.assoc, star_biprod_fst_inl, CategoryTheory.Category.id_comp]
@[simp]
lemma star_biprod_fst_inr (X Y : A) :
    A.inv.star (biprod.fst : X ⊞ Y ⟶ X) ≫ A.inv.star (biprod.inr : Y ⟶ X ⊞ Y) = 0 := by
  rw [← A.inv.star_comp, biprod.inr_fst, A.inv.star_zero]

@[simp] lemma star_biprod_fst_inr_assoc {A : HSFormal.LTheory.InvCat} (X Y : A) {Z : A} (h : Y ⟶ Z) :
    A.inv.star (CategoryTheory.Limits.biprod.fst : X ⊞ Y ⟶ X) ≫ A.inv.star (CategoryTheory.Limits.biprod.inr : Y ⟶ X ⊞ Y) ≫ h = 0 ≫ h := by
  rw [← CategoryTheory.Category.assoc, star_biprod_fst_inr]
@[simp]
lemma inl_jU_f (r : ℤ) : (biprod.inl : Q.C.X r ⟶ Q.C.X r ⊞ T.ZD.X r) ≫ T.jU.f r = T.i₀'.f r := by
  simp [jU]

@[simp]
lemma inr_jU_f (r : ℤ) : (biprod.inr : T.ZD.X r ⟶ Q.C.X r ⊞ T.ZD.X r) ≫ T.jU.f r = T.i₁'.f r := by
  simp [jU]

@[simp]
lemma i₀'_f_fstX (r : ℤ) : T.i₀'.f r ≫ fstX T.ΦW (r + 1) r (down_rel_succ r) = 0 := by
  simp

@[simp]
lemma i₁'_f_fstX (r : ℤ) : T.i₁'.f r ≫ fstX T.ΦW (r + 1) r (down_rel_succ r) =
    fstX T.Φ (r + 1) r (down_rel_succ r) ≫ (Compression.dualHom A.inv (N + 1 + 1) T.pE).f r := by
  simp [desuspMap_f]

@[simp]
lemma φ_f_p_f (r : ℤ) : Q.φ.f r ≫ Q.p.f r = Q.φ.f r := by
  rw [← comp_f, Q.φ_comp_p]

@[simp] lemma φ_f_p_f_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {Q : HSFormal.LTheory.SymPoincare A.inv (N + 1)} (r : ℤ) {Z : A.carrier} (h : Q.C.X r ⟶ Z), CategoryTheory.CategoryStruct.comp (Q.φ.f r) (CategoryTheory.CategoryStruct.comp (Q.p.f r) h) = CategoryTheory.CategoryStruct.comp (Q.φ.f r) h := by
  intro _p0 _p1 _p2 _p3 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.φ_f_p_f _p0 _p1 _p2 _p3) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma relTop_δφU (r : ℤ) : LTheory.relTop (T.δφU hW) r = 0 := by
  simp [LTheory.relTop, δφU, Homotopy.ofEq]

lemma R_fstX (s k : ℤ) (h : s + k = N + 1) :
    T.R s k h ≫ fstX T.Φ (k + 1) k (down_rel_succ k) =
      (k + 1).negOnePow • (A.inv.star (inrX T.Φ (s + 1)) ≫ A.inv.star (inrX T.i₀ (s + 1)) ≫
        (T.E.XIsoOfEq (by omega : s + 1 = N + 1 + 1 - k)).hom) := by
  simp [TriadOn.R]

lemma R_fstX_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {Q : HSFormal.LTheory.SymPoincare A.inv (N + 1)} (T : HSFormal.LTheory.TriadOn (HSFormal.LTheory.PairData.ofClosedZero Q) (HSFormal.LTheory.PairData.zero HSFormal.LTheory.zeroP)) (s k : ℤ) (h : s + k = N + 1) {Z : A.carrier} (h_1 : T.E.X (N + 1 + 1 - k) ⟶ Z), CategoryTheory.CategoryStruct.comp (T.R s k h) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.fstX T.Φ (k + 1) k (HSFormal.LTheory.down_rel_succ k)) h_1) = CategoryTheory.CategoryStruct.comp ((k + 1).negOnePow • CategoryTheory.CategoryStruct.comp (A.inv.star (HomologicalComplex.homotopyCofiber.inrX T.Φ (s + 1))) (CategoryTheory.CategoryStruct.comp (A.inv.star (HomologicalComplex.homotopyCofiber.inrX T.i₀ (s + 1))) (HomologicalComplex.XIsoOfEq T.E (Decidable.byContradiction fun (a : ¬s + 1 = N + 1 + 1 - k) => HSFormal.LTheory.TriadOn.R_fstX._proof_1 s k h a)).hom)) h_1 := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.R_fstX _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma relTop_δφZ_fstX (r : ℤ) : LTheory.relTop T.δφZ r ≫ fstX T.Φ (r + 1) r (down_rel_succ r) =
    (r + 1).negOnePow • (A.inv.star (inrX T.Φ (N + 1 - r + 1)) ≫
      A.inv.star (inrX T.i₀ (N + 1 - r + 1)) ≫ (T.E.XIsoOfEq (by omega)).hom ≫
        (Compression.dualHom A.inv (N + 1 + 1) T.pE).f r) := by
  rw [relTop_δφZ, assoc, desuspMap_f, coneMap_f_fstX, R_fstX_assoc]
  simp only [Linear.units_smul_comp, assoc]

lemma relTop_δφZ_fstX_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {Q : HSFormal.LTheory.SymPoincare A.inv (N + 1)} (T : HSFormal.LTheory.TriadOn (HSFormal.LTheory.PairData.ofClosedZero Q) (HSFormal.LTheory.PairData.zero HSFormal.LTheory.zeroP)) (r : ℤ) {Z : A.carrier} (h : T.E.X (N + 1 + 1 - r) ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.relTop T.δφZ r) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.fstX T.Φ (r + 1) r (HSFormal.LTheory.down_rel_succ r)) h) = CategoryTheory.CategoryStruct.comp ((r + 1).negOnePow • CategoryTheory.CategoryStruct.comp (A.inv.star (HomologicalComplex.homotopyCofiber.inrX T.Φ (N + 1 - r + 1))) (CategoryTheory.CategoryStruct.comp (A.inv.star (HomologicalComplex.homotopyCofiber.inrX T.i₀ (N + 1 - r + 1))) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq T.E (Decidable.byContradiction fun (a : ¬N + 1 - r + 1 = N + 1 + 1 - r) => HSFormal.LTheory.TriadOn.relTop_δφZ_fstX._proof_1 r a)).hom ((HSFormal.Compression.dualHom A.inv (N + 1 + 1) T.pE).f r)))) h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.relTop_δφZ_fstX _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma square_leftU : Compression.dualHom A.inv (N + 1 + 1) T.πU ≫ LTheory.relDuality (T.δφU hW) =
    Q.zconeDual ≫ LTheory.desuspMap (inr T.ΦW) := by
  ext r
  simp [relDuality_f, πU, LTheory.SymPoincare.zconeDual_f, jU]

lemma iT_ιU_f (r : ℤ) : T.iT.f (N + 1 + 1 - r) ≫ T.ιU.f (N + 1 + 1 - r) =
    T.pE.f _ ≫ (T.E.XIsoOfEq (by omega : N + 1 + 1 - r = N + 1 - r + 1)).hom ≫
      inrX T.i₀ (N + 1 - r + 1) ≫ inrX T.Φ (N + 1 - r + 1) ≫ biprod.inr ≫
        inlX T.jU (N + 1 - r) (N + 1 + 1 - r) (down_rel_sub (N + 1) r) := by
  rw [iT_f, T.ιT_eq _ _ (N + 1 - r) _ (by omega)]
  simp [TriadOn.ιT, ιU]

lemma square_rightU : Compression.dualHom A.inv (N + 1 + 1) T.ιU ≫ (-Compression.dualHom A.inv (N + 1 + 1) T.iT) =
    LTheory.relDuality (T.δφU hW) ≫ LTheory.coneFst T.ΦW := by
  ext r
  have e : (Compression.dualHom A.inv (N + 1 + 1) T.ιU ≫ (-Compression.dualHom A.inv (N + 1 + 1) T.iT)).f r =
      -A.inv.star (T.iT.f (N + 1 + 1 - r) ≫ T.ιU.f (N + 1 + 1 - r)) := by
    simp [A.inv.star_comp]
  rw [e, T.iT_ιU_f]
  simp [relDuality_f, LTheory.coneFst, relTop_δφZ_fstX_assoc, A.inv.star_comp, jU]

lemma Bu_p_jU : (T.Bu hW).p ≫ T.jU = T.jU ≫ T.pM :=
  comm_of_kar (T.Bu hW).p_idem T.pM_idem (T.jU_kar hW)

lemma jU_pM : T.jU ≫ T.pM = T.jU := by simp [jU]

theorem isKarEquiv_unionRaw :
    LTheory.IsKarEquiv (Compression.dualHom A.inv (N + 1 + 1) (T.eU hW)) T.pM (LTheory.relDuality (T.δφU hW)) := by
  have hpE := dualHom_idem (J := A.inv) (N := N + 1 + 1) T.pE_idem
  refine isKarEquiv_middle_of_comm (dualHom_idem Q.zconeIdem_idem) (dualHom_idem (T.eU_idem hW))
    (dualHom_idem T.eMT_idem) (by rw [← desuspMap_comp]; exact congrArg LTheory.desuspMap Q.zconeIdem_idem)
    T.pM_idem hpE ?_ ?_
    (desuspMap_inr_comm T.ΦW T.ΦW_comm) (coneFst_comm T.ΦW T.ΦW_comm)
    ((T.karSplitU hW).dual A.inv (N + 1 + 1))
    (LTheory.desuspConeKarSplit T.ΦW (dualHom_idem T.pE_idem) Q.zconeIdem_idem T.ΦW_comm) Q.zconeDual_kar ?_ ?_
    (T.square_leftU hW) (T.square_rightU hW) Q.isKarEquiv_zconeDual T.isKarEquiv_iT.dualHom.neg
  · rw [← dualHom_comp, ← dualHom_comp, T.eU_πU hW]
  · rw [← dualHom_comp, ← dualHom_comp, T.eMT_ιU hW]
  · exact relDuality_kar (T.δφU hW) T.pM_idem (T.Bu_p_jU hW) T.jU_pM
      (T.Bu hW).dualHom_p_comp_φ (fun r r' ↦ by simp [δφU, Homotopy.ofEq])
  · simp only [neg_comp, comp_neg]
    rw [← dualHom_comp, ← dualHom_comp, T.pE_iT, T.iT_eMT]

abbrev unionRaw : LTheory.RawPair A.inv (N + 1) where
  C := LTheory.sumComplex T.bT
  p := (T.Bu hW).p
  p_idem := (T.Bu hW).p_idem
  φ := (T.Bu hW).φ
  φ_kar := (T.Bu hW).φ_kar
  φ_symm := (T.Bu hW).symm
  φ_poincare := (T.Bu hW).poincare
  D := T.MD
  pD := T.pM
  pD_idem := T.pM_idem
  support := T.pM_support
  j := T.jU
  j_kar := T.jU_kar hW
  δφ := T.δφU hW
  δφ_kar r r' := by simp [δφU, Homotopy.ofEq]
  symm := by
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
    funext r r'
    simp [δφU, Homotopy.ofEq, LTheory.transposeHomFamily]
  poincare := T.isKarEquiv_unionRaw hW

@[simp] lemma unionRaw_p : (T.unionRaw hW).p = (T.Bu hW).p := rfl
@[simp] lemma unionRaw_φ : (T.unionRaw hW).φ = (T.Bu hW).φ := rfl

end TriadOn

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.LiftingClosedSub
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

namespace TriadOn

variable {A : LTheory.InvCat} {N : ℤ} {Q : LTheory.SymPoincare A.inv (N + 1)}
  (T : LTheory.TriadOn (LTheory.PairData.ofClosedZero Q) (LTheory.PairData.zero (LTheory.zeroP (J := A.inv) (N := N))))

theorem exists_faceTrunc (hW : (LTheory.PairData.ofClosedZero Q).IsPoincare)
    (a : T.E.X 0 ⟶ T.E.X (N + 1 + 1 - 0)) (b : T.E.X 0 ⟶ Q.C.X 0) (c : T.E.X 0 ⟶ T.E.X 1)
    (hab : T.pE.f 0 ≫ (a ≫ T.top 0 + b ≫ T.i₀.f 0 + c ≫ T.E.d 1 0) ≫ T.pE.f 0 = T.pE.f 0) :
    ∃ q : T.ZD ⟶ T.ZD, q ≫ q = q ∧ LTheory.SupportedIn q 0 (N + 1) ∧ Nonempty (LTheory.KarHtpyEquiv T.pZ q) := by
  obtain ⟨q₁, hq₁, hneg, hle, ⟨e₁⟩⟩ := exists_truncBot T.pZc (T.botS a b c) T.pZc_idem
    (fun k hk ↦ T.pZc_f_neg hk) (T.botS_kar a b c) (T.botS_d a b c hab)
  have hs₁ : LTheory.SupportedIn q₁ 0 (N + 1 + 1) := by
    intro r hr
    rcases hr with hr | hr
    · exact hneg r hr
    · rw [← hle, comp_f, T.pZ_support T.support le_rfl (by omega) r (Or.inr (by omega)),
        comp_zero]
  let X₁ := (T.relBdRaw hW).transportD e₁ hq₁
  exact ⟨X₁.truncTopIdem hs₁, X₁.truncTopIdem_idem hs₁, X₁.supportedIn_truncTopIdem hs₁,
    ⟨e₁.trans (X₁.truncTopEquiv hs₁)⟩⟩

variable (hW : (LTheory.PairData.ofClosedZero Q).IsPoincare) {q : T.ZD ⟶ T.ZD} (hq : q ≫ q = q)
  (hs : LTheory.SupportedIn q 0 (N + 1)) (e : LTheory.KarHtpyEquiv T.pZ q)

abbrev faceZ : LTheory.SymPoincare A.inv (N + 1) := (T.Zr hW).transport e hq hs

abbrev eB : LTheory.KarHtpyEquiv (T.unionRaw hW).p
    (LTheory.sumFst T.bT ≫ Q.p ≫ LTheory.sumInl T.bT + LTheory.sumSnd T.bT ≫ q ≫ LTheory.sumInr T.bT) :=
  LTheory.KarHtpyEquiv.sum (LTheory.KarHtpyEquiv.refl Q.p_idem) e T.bT T.bT

include hq in
lemma pB'_idem : (LTheory.sumFst T.bT ≫ Q.p ≫ LTheory.sumInl T.bT + LTheory.sumSnd T.bT ≫ q ≫ LTheory.sumInr T.bT) ≫
    (LTheory.sumFst T.bT ≫ Q.p ≫ LTheory.sumInl T.bT + LTheory.sumSnd T.bT ≫ q ≫ LTheory.sumInr T.bT) =
      LTheory.sumFst T.bT ≫ Q.p ≫ LTheory.sumInl T.bT + LTheory.sumSnd T.bT ≫ q ≫ LTheory.sumInr T.bT := by
  simp [add_comp, comp_add, reassoc_of% hq]

include hs in
lemma pB'_support : LTheory.SupportedIn
    (LTheory.sumFst T.bT ≫ Q.p ≫ LTheory.sumInl T.bT + LTheory.sumSnd T.bT ≫ q ≫ LTheory.sumInr T.bT) 0 (N + 1) := by
  intro r hr
  simp [Q.support r hr, hs r hr]

lemma transportBd_bd : ((T.unionRaw hW).transportBd (T.eB hW e) (T.pB'_idem hq)
    (T.pB'_support hs)).bd = Q.sum (T.faceZ hW hq hs e).neg T.bT := by
  refine LTheory.SymPoincare.ext_of_φ rfl HEq.rfl (heq_of_eq ?_)
  simp only [LTheory.RawPair.transportBd_bd, LTheory.RawPair.bdTransport_φ, unionRaw_φ, Bu, RawSym.sum_φ,
    RawSym.ofSymPoincare_φ, RawSym.neg_φ, LTheory.KarHtpyEquiv.sum_f, LTheory.KarHtpyEquiv.refl_f,
    LTheory.SymPoincare.sum_φ, LTheory.SymPoincare.neg_φ, faceZ, RawSym.transport_φ]
  simp [add_comp, comp_add]

end TriadOn

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

theorem exists_cls_eq_map_incl {N : ℤ} (hN : 0 ≤ N + 1) (Q : LTheory.SymPoincare A.inv (N + 1))
    (Y : LTheory.PairOn (LTheory.TriadOn.quotBd F (LTheory.PairData.isPoincare_ofClosedZero Q)
      (LTheory.SymPoincare.closedPair_mem F Q)))
    (hpY : ∀ r, 0 ≤ r → r ≤ N + 1 + 1 → Y.pD.f r = 𝟙 _) :
    ∃ R : LTheory.SymPoincare F.sub.inv (N + 1), LTheory.Lconc.cls Q = LTheory.Lconc.cls (R.map F.inclI) := by
  have hW := LTheory.PairData.isPoincare_ofClosedZero Q
  have hP := LTheory.SymPoincare.closedPair_mem F Q
  obtain ⟨T, hT, -, hp⟩ := LTheory.TriadOn.exists_of_quotPair hW hP Y 0 le_rfl Y.support hpY
  have hp0 : T.pE.f 0 = 𝟙 _ := hp 0 le_rfl (by omega)
  obtain ⟨ε, hε, hU, a, b, c, hab⟩ := T.exists_flat hT hp0 hN
  have hT' := T.isPoincareTopMod_flat ε hp0 hε hW hP hU hN hT
  obtain ⟨q, hq, hs, ⟨e⟩⟩ := (T.flat ε hp0 hε hN).exists_faceTrunc hW a b c hab
  let T' := T.flat ε hp0 hε hN
  have hnull : LTheory.NullCobordant (Q.sum (T'.faceZ hW hq hs e).neg T'.bT) :=
    ⟨_, T'.transportBd_bd hW hq hs e⟩
  have hcls : LTheory.Lconc.cls Q = LTheory.Lconc.cls (T'.faceZ hW hq hs e) := by
    have h0 := LTheory.Lconc.cls_eq_zero hnull
    rw [LTheory.Lconc.cls_sum, LTheory.Lconc.cls_neg] at h0
    exact add_neg_eq_zero.mp h0
  have hc : F.ContractibleMod (T'.faceZ hW hq hs e).p :=
    (T'.contractibleMod_pZ hT').of_karHtpyEquiv e
  obtain ⟨R, ⟨iso⟩⟩ := (T'.faceZ hW hq hs e).exists_sub hc
  exact ⟨R, hcls.trans (LTheory.Lconc.cls_eq_of_isometry iso)⟩

theorem liftingClosedSub : F.LiftingClosedSub := by
  intro k N D hN hD W ⟨e₀⟩ n h
  obtain ⟨Y₀⟩ := nullCobordant_iff_nonempty_pairOn.1 hD
  let L := CZ.lineData (F.quot.czIter k)
  let Φ := (F.czIterQuotIso (k + 1)).inv
  let F' := F.czIter (k + 1)
  let Z : LTheory.PairOn ((L.sym D).map Φ) := ((L.freePairOn Y₀).toPair.map Φ).toPairOn
  have hq : LTheory.TriadOn.quotBd F' (LTheory.PairData.isPoincare_ofClosedZero W)
      (LTheory.SymPoincare.closedPair_mem F' W) = (W.map (CZ.mapIter (k + 1) F.proj)).map Φ := by
    rw [LTheory.TriadOn.quotBd, LTheory.SymPoincare.closedPair_toQuot]
    change _ = W.map (CZ.mapIter (k + 1) F.proj ≫ (F.czIterQuotIso (k + 1)).inv)
    rw [mapIter_proj_eq]
  let iso : LTheory.SymPoincare.HomotopyIsometry (LTheory.TriadOn.quotBd F' (LTheory.PairData.isPoincare_ofClosedZero W)
      (LTheory.SymPoincare.closedPair_mem F' W)) ((L.sym D).map Φ) :=
    (LTheory.SymPoincare.HomotopyIsometry.ofEq' hq).trans (e₀.map Φ)
  have hZ : ∀ r, 0 ≤ r → r ≤ N + 1 + 1 → Z.pD.f r = 𝟙 _ := fun r _ _ ↦ by
    dsimp [Z, LTheory.SymPair.toPairOn]; simp; rfl
  obtain ⟨R, hR⟩ := F'.exists_cls_eq_map_incl (by omega) W (Z.retargetIso iso.symm) hZ
  refine ⟨LTheory.Lmodel.ofDeg F.sub n (k + 1) h (LTheory.Lconc.cls (R.map (F.czIterSubIso (k + 1)).hom)), ?_⟩
  rw [LTheory.Lmodel.map_ofDeg, LTheory.Lconc.map_cls, hR]
  congr 2
  change R.map ((F.czIterSubIso (k + 1)).hom ≫ CZ.mapIter (k + 1) F.incl) = _
  rw [mapIter_incl_eq, Iso.hom_inv_id_assoc]

end KaroubiFiltration

theorem liftingClosedSubAll : LTheory.LiftingClosedSubAll := fun _ F ↦ F.liftingClosedSub

theorem Lmodel.exactAll_A_of_liftingClosedSub {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) (n : ℤ) :
    Function.Exact (LTheory.Lmodel.map F.incl n) (LTheory.Lmodel.map F.proj n) :=
  LTheory.Lmodel.exactAll_A liftingClosedSubAll F n

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := ⟨OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.liftingPairNullAll, OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.liftingClosedSubAll⟩
