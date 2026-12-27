import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.PGroup

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.IntegrationDuality
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal

open Filter Matrix CategoryTheory CategoryTheory.Limits Metric LTheory Compression
open scoped Classical ENNReal Topology Pointwise

universe u v

namespace QuotientLift

variable {C : Type*} [Category C] [Preadditive C] {D : Type*} [Category D] [Preadditive D]
  {r : HomRel C} [Preadditive (CategoryTheory.Quotient r)]
  [(Quotient.functor r).Additive]

theorem additive (F : C ⥤ D) [F.Additive] (h : ∀ (x y : C) (f₁ f₂ : x ⟶ y), r f₁ f₂ →
    F.map f₁ = F.map f₂) : (CategoryTheory.Quotient.lift r F h).Additive where
  map_add {_ _ φ ψ} := by
    obtain ⟨f, rfl⟩ := (Quotient.functor r).map_surjective φ
    obtain ⟨g, rfl⟩ := (Quotient.functor r).map_surjective ψ
    rw [← Functor.map_add, Quotient.lift_map_functor_map, Quotient.lift_map_functor_map,
      Quotient.lift_map_functor_map, F.map_add]

omit [(Quotient.functor r).Additive] in
theorem linear (R : Type*) [Semiring R] [Linear R C] [Linear R D]
    [Linear R (CategoryTheory.Quotient r)]
    [(Quotient.functor r).Linear R] (F : C ⥤ D) [F.Linear R]
    (h : ∀ (x y : C) (f₁ f₂ : x ⟶ y), r f₁ f₂ → F.map f₁ = F.map f₂) :
    (CategoryTheory.Quotient.lift r F h).Linear R where
  map_smul {_ _} φ c := by
    obtain ⟨f, rfl⟩ := (Quotient.functor r).map_surjective φ
    rw [← Functor.map_smul, Quotient.lift_map_functor_map, Quotient.lift_map_functor_map,
      F.map_smul]

theorem hasZeroObject [HasZeroObject C] : HasZeroObject (CategoryTheory.Quotient r) :=
  ⟨⟨_, (Quotient.functor r).map_isZero (isZero_zero C)⟩⟩

theorem hasBinaryBiproducts [HasBinaryBiproducts C] :
    HasBinaryBiproducts (CategoryTheory.Quotient r) :=
  ⟨fun X Y ↦ HasBinaryBiproduct.mk ⟨(Quotient.functor r).mapBinaryBicone
    (BinaryBiproduct.bicone X.as Y.as), LTheory.isBilimitMap _ (BinaryBiproduct.isBilimit _ _)⟩⟩

theorem hasFiniteBiproducts [HasZeroObject C] [HasBinaryBiproducts C] :
    HasFiniteBiproducts (CategoryTheory.Quotient r) :=
  haveI := hasZeroObject (r := r)
  haveI := hasBinaryBiproducts (r := r)
  hasFiniteBiproducts_of_binary

private def involution [Congruence r] (J : Compression.StrictInvolution C)
    (hJ : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), r f g → r (J.star f) (J.star g)) :
    Compression.StrictInvolution (CategoryTheory.Quotient r) where
  star φ := Quot.liftOn φ (fun f ↦ (Quotient.functor r).map (J.star f)) fun f g h ↦ by
    rw [HomRel.compClosure_eq_self] at h
    exact CategoryTheory.Quotient.sound _ (hJ f g h)
  star_comp := by
    rintro _ _ _ ⟨f⟩ ⟨g⟩
    exact congrArg (Quotient.functor r).map (J.star_comp f g)
  star_id X := congrArg (Quotient.functor r).map (J.star_id X.as)
  star_add {_ _} φ ψ := by
    obtain ⟨f, rfl⟩ := (Quotient.functor r).map_surjective φ
    obtain ⟨g, rfl⟩ := (Quotient.functor r).map_surjective ψ
    rw [← Functor.map_add]
    exact (congrArg (Quotient.functor r).map (J.star_add f g)).trans (Functor.map_add _)
  star_star := by
    rintro _ _ ⟨f⟩
    exact congrArg (Quotient.functor r).map (J.star_star f)

protected def invCat (A : LTheory.InvCat) (r : HomRel A) [Congruence r]
    (hadd : ∀ ⦃X Y : A⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y), r f₁ f₂ → r g₁ g₂ → r (f₁ + g₁) (f₂ + g₂))
    (hsmul : ∀ (c : ℚ) ⦃X Y : A⦄ (f₁ f₂ : X ⟶ Y), r f₁ f₂ → r (c • f₁) (c • f₂))
    (hstar : ∀ ⦃X Y : A⦄ (f g : X ⟶ Y), r f g → r (A.inv.star f) (A.inv.star g)) : LTheory.InvCat :=
  letI := Quotient.preadditive r hadd
  haveI : (Quotient.functor r).Additive := Quotient.functor_additive r hadd
  letI := Quotient.linear ℚ r hsmul
  haveI := hasFiniteBiproducts (r := r)
  { carrier := CategoryTheory.Quotient r
    inv := involution A.inv hstar
    unitary X Y := by
      obtain ⟨b⟩ := A.unitary X.as Y.as
      exact ⟨{ toBinaryBicone := (Quotient.functor r).mapBinaryBicone b.toBinaryBicone
               isBilimit := LTheory.isBilimitMap _ b.isBilimit
               star_inl := congrArg (Quotient.functor r).map b.star_inl
               star_inr := congrArg (Quotient.functor r).map b.star_inr }⟩ }

end QuotientLift

namespace ExteriorCategory

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X] {Z : Set X}

protected instance functor_linear : (ExteriorCategory.functor (π := π) (Z := Z)).Linear ℚ :=
  Quotient.linear_functor ℚ _ fun c _ _ _ _ h ↦ by
    simpa [HSFormal.AsymptoticCategory.idealRel, ← smul_sub] using h.smul c

end ExteriorCategory

theorem asymptoticInvolution_eq {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (G i)] (π : ∀ i, G i →* H) (X : Type) [MulAction H X] [PseudoEMetricSpace X] :
    LTheory.asymptoticInvolution π X = HSFormal.AsymptoticCategory.involution π X :=
  rfl

theorem exteriorInvCat_inv {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (G i)] (π : ∀ i, G i →* H) {X : Type} [MulAction H X] [PseudoEMetricSpace X]
    (Z : Set X) : (LTheory.exteriorInvCat π Z).inv = HSFormal.ExteriorCategory.involution π Z :=
  rfl

theorem supportKaroubiFiltration_sub_inv {H : Type*} [Group H] {G : ℕ → Type}
    [∀ i, Group (G i)] [∀ i, Fintype (G i)] (π : ∀ i, G i →* H) {X : Type} [MulAction H X]
    [PseudoEMetricSpace X] (S : Set X) :
    (LTheory.supportKaroubiFiltration π S).sub.inv = HSFormal.AsymptoticCategory.supportInvolution π S :=
  rfl

section FreeSheet

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]

namespace AsymptoticObject

protected instance freeSheet_additive : (AsymptoticObject.freeSheet (X := X) π).Additive where
  map_add {_ _ f g} := hom_ext fun i ↦ by
    change HSFormal.sheet (1 : G i) (AsymptoticObject.scalarMatrix π (f + g).1 i) =
      HSFormal.sheet (1 : G i) (AsymptoticObject.scalarMatrix π f.1 i) + HSFormal.sheet (1 : G i) (AsymptoticObject.scalarMatrix π g.1 i)
    rw [← sheet_add]
    rfl

protected instance freeSheet_linear : (AsymptoticObject.freeSheet (X := X) π).Linear ℚ where
  map_smul f c := hom_ext fun i ↦ by
    change HSFormal.sheet (1 : G i) (AsymptoticObject.scalarMatrix π (c • f).1 i) = c • HSFormal.sheet (1 : G i) (AsymptoticObject.scalarMatrix π f.1 i)
    rw [← sheet_smul]
    rfl

end AsymptoticObject

namespace AsymptoticCategory

protected instance freeSheet_linear : (AsymptoticCategory.freeSheet (X := X) π).Linear ℚ :=
  QuotientLift.linear ℚ _ _

private def freeSheetInv : LTheory.InvFunctor (AsymptoticCategory.involution (HSFormal.scalarHom H) X) (AsymptoticCategory.involution π X) where
  F := AsymptoticCategory.freeSheet π
  map_star := freeSheet_map_transpose

end AsymptoticCategory

namespace ExteriorCategory

variable {Z : Set X} (hZ : ∀ h : H, h • Z = Z)

protected instance freeSheet_additive : (ExteriorCategory.freeSheet π hZ).Additive :=
  QuotientLift.additive _ _

protected instance freeSheet_linear : (ExteriorCategory.freeSheet π hZ).Linear ℚ :=
  QuotientLift.linear ℚ _ _

theorem freeSheet_map_functor_map {A B : HSFormal.AsymptoticCategory (HSFormal.scalarHom H) X} (φ : A ⟶ B) :
    (ExteriorCategory.freeSheet π hZ).map (ExteriorCategory.functor.map φ) = ExteriorCategory.functor.map ((HSFormal.AsymptoticCategory.freeSheet π).map φ) :=
  rfl

theorem freeSheet_map_transpose {A B : HSFormal.ExteriorCategory (HSFormal.scalarHom H) Z} (φ : A ⟶ B) :
    (ExteriorCategory.freeSheet π hZ).map (ExteriorCategory.transpose φ) = ExteriorCategory.transpose ((ExteriorCategory.freeSheet π hZ).map φ) := by
  obtain ⟨f, rfl⟩ := ExteriorCategory.functor.map_surjective φ
  exact congrArg ExteriorCategory.functor.map (HSFormal.AsymptoticCategory.freeSheet_map_transpose f)

private def freeSheetInv : LTheory.InvFunctor (ExteriorCategory.involution (HSFormal.scalarHom H) Z) (ExteriorCategory.involution π Z) where
  F := ExteriorCategory.freeSheet π hZ
  map_star := freeSheet_map_transpose hZ

end ExteriorCategory

end FreeSheet

section FreeSheetFiltration

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]
  {Z : Set X}

private def freeSheetFiltrationHom (hZ : ∀ h : H, h • Z = Z) :
    LTheory.FiltrationHom (LTheory.supportKaroubiFiltration (HSFormal.scalarHom H) Z) (LTheory.supportKaroubiFiltration π Z) :=
  ⟨HSFormal.AsymptoticCategory.freeSheetInv, fun _ hA ↦
    (HSFormal.AsymptoticObject.isSupported_freeSheetObj_iff hZ).mpr hA⟩

theorem freeSheetFiltrationHom_quot (hZ : ∀ h : H, h • Z = Z) :
    (freeSheetFiltrationHom (π := π) hZ).quot.F = HSFormal.ExteriorCategory.freeSheet π hZ :=
  rfl

end FreeSheetFiltration

section Relabel

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X]
  {Y : Type v} [MulAction H Y] [PseudoEMetricSpace Y] {j : Y → X}
  (hjeq : ∀ (h : H) (y : Y), j (h • y) = h • j y)

protected instance AsymptoticObject.pushFunctor_additive (hj : UniformContinuous j) :
    (HSFormal.AsymptoticObject.pushFunctor (π := π) hjeq hj).Additive where
  map_add := rfl

protected instance AsymptoticObject.pushFunctor_linear (hj : UniformContinuous j) :
    (HSFormal.AsymptoticObject.pushFunctor (π := π) hjeq hj).Linear ℚ where
  map_smul _ _ := rfl

namespace AsymptoticCategory

protected instance pushTail_additive (hj : UniformContinuous j) : (AsymptoticCategory.pushTail (π := π) hjeq hj).Additive :=
  QuotientLift.additive _ _

protected instance pushTail_linear (hj : UniformContinuous j) : (AsymptoticCategory.pushTail (π := π) hjeq hj).Linear ℚ :=
  QuotientLift.linear ℚ _ _

protected def pushTailInv (hj : UniformContinuous j) : LTheory.InvFunctor (AsymptoticCategory.involution π Y) (AsymptoticCategory.involution π X) where
  F := AsymptoticCategory.pushTail hjeq hj
  map_star := pushTail_transpose hjeq hj

variable (hj : Isometry j) {T : Set X} (hT : Set.range j = T)

protected instance relabelFunctor_additive : (AsymptoticCategory.relabelFunctor (π := π) hjeq hj hT).Additive where
  map_add := by
    intros
    ext1
    exact (AsymptoticCategory.pushTail hjeq hj.uniformContinuous).map_add

protected instance relabelFunctor_linear : (AsymptoticCategory.relabelFunctor (π := π) hjeq hj hT).Linear ℚ where
  map_smul _ _ := by
    ext1
    exact (AsymptoticCategory.pushTail hjeq hj.uniformContinuous).map_smul _ _

private def relabelInv : LTheory.InvFunctor (AsymptoticCategory.involution π Y) (AsymptoticCategory.supportInvolution π T) where
  F := AsymptoticCategory.relabelFunctor hjeq hj hT
  map_star f := by
    ext1
    exact pushTail_transpose hjeq hj.uniformContinuous f

end AsymptoticCategory

end Relabel

section SupportQuotient

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X]

namespace AsymptoticCategory

variable {S A Y B : Set X}

theorem supportProperty_of_iso {P Q : HSFormal.AsymptoticCategory π X} (e : P ≅ Q)
    (hP : AsymptoticCategory.supportProperty S P) : AsymptoticCategory.supportProperty S Q :=
  (AsymptoticCategory.supportProperty S).prop_of_iso e hP

example : (AsymptoticCategory.supportProperty (π := π) S).IsClosedUnderIsomorphisms := inferInstance

protected instance SupportQuotient.hasZeroObject : HasZeroObject (AsymptoticCategory.SupportQuotient π A Y) :=
  QuotientLift.hasZeroObject

protected instance SupportQuotient.hasBinaryBiproducts : HasBinaryBiproducts (AsymptoticCategory.SupportQuotient π A Y) :=
  QuotientLift.hasBinaryBiproducts

protected instance SupportQuotient.hasFiniteBiproducts : HasFiniteBiproducts (AsymptoticCategory.SupportQuotient π A Y) :=
  QuotientLift.hasFiniteBiproducts

variable (π A Y) in

private def supportQuotientInvCat : LTheory.InvCat :=
  haveI : Congruence (C := (LTheory.supportKaroubiFiltration π A).sub) (AsymptoticCategory.subIdealRel π A Y) :=
    AsymptoticCategory.subIdealRel_congruence A Y
  QuotientLift.invCat (LTheory.supportKaroubiFiltration π A).sub (AsymptoticCategory.subIdealRel π A Y) subIdealRel_add
    subIdealRel_smul fun _ _ _ _ h ↦
      (congrArg (AsymptoticCategory.InIdeal Y) (transpose_sub _ _)).mp (inIdeal_transpose h)

theorem supportQuotientInvCat_carrier :
    (supportQuotientInvCat π A Y).carrier = AsymptoticCategory.SupportQuotient π A Y :=
  rfl

theorem supportQuotientInvCat_inv :
    (supportQuotientInvCat π A Y).inv = AsymptoticCategory.SupportQuotient.involution π A Y :=
  rfl

protected instance excisionFunctor_additive : (AsymptoticCategory.excisionFunctor (π := π) A B).Additive :=
  QuotientLift.additive _ _

protected instance excisionFunctor_linear : (AsymptoticCategory.excisionFunctor (π := π) A B).Linear ℚ :=
  QuotientLift.linear ℚ _ _

variable (A B) in

private def excisionInv :
    LTheory.InvFunctor (AsymptoticCategory.SupportQuotient.involution π A (A ∩ B)) (HSFormal.ExteriorCategory.involution π B) where
  F := AsymptoticCategory.excisionFunctor A B
  map_star φ := by
    obtain ⟨f, rfl⟩ := AsymptoticCategory.SupportQuotient.functor.map_surjective φ
    rfl

variable (π A B) in

private def excisionInvCatHom : supportQuotientInvCat π A (A ∩ B) ⟶ LTheory.exteriorInvCat π B :=
  excisionInv A B

end AsymptoticCategory

end SupportQuotient

namespace UnitaryInverse

variable {V : Type*} [Category V] [Preadditive V] {W : Type*} [Category W] [Preadditive W]
  {J : Compression.StrictInvolution V} {J' : Compression.StrictInvolution W} (Φ : LTheory.InvFunctor J J')

private def UnitarilyEssSurj : Prop :=
  ∀ Y : W, ∃ (X : V) (e : Φ.F.obj X ≅ Y), J'.star e.hom = e.inv

variable {Φ} (h : UnitarilyEssSurj Φ)

protected def obj (Y : W) : V := (h Y).choose

protected def iso (Y : W) : Φ.F.obj (UnitaryInverse.obj h Y) ≅ Y := (h Y).choose_spec.choose

theorem star_iso_hom (Y : W) : J'.star (UnitaryInverse.iso h Y).hom = (UnitaryInverse.iso h Y).inv :=
  (h Y).choose_spec.choose_spec

theorem star_iso_inv (Y : W) : J'.star (UnitaryInverse.iso h Y).inv = (UnitaryInverse.iso h Y).hom := by
  rw [← star_iso_hom, J'.star_star]

variable [Φ.F.Full] [Φ.F.Faithful]

protected abbrev functor : W ⥤ V where
  obj := UnitaryInverse.obj h
  map g := Φ.F.preimage ((UnitaryInverse.iso h _).hom ≫ g ≫ (UnitaryInverse.iso h _).inv)
  map_id _ := Φ.F.map_injective (by simp)
  map_comp _ _ := Φ.F.map_injective (by simp)

theorem map_functor_map {Y Y' : W} (g : Y ⟶ Y') :
    Φ.F.map ((UnitaryInverse.functor h).map g) = (UnitaryInverse.iso h Y).hom ≫ g ≫ (UnitaryInverse.iso h Y').inv :=
  Φ.F.map_preimage _

protected def inv : LTheory.InvFunctor J' J where
  F := UnitaryInverse.functor h
  additive := ⟨fun {_ _ _ _} ↦ Φ.F.map_injective (by
    simp only [Φ.F.map_add, map_functor_map, Functor.map_preimage, Preadditive.add_comp,
      Preadditive.comp_add])⟩
  map_star g := Φ.F.map_injective (by
    rw [Φ.map_star, map_functor_map, map_functor_map, J'.star_comp, J'.star_comp, star_iso_hom,
      star_iso_inv, Category.assoc])

private def counitIso : UnitaryInverse.functor h ⋙ Φ.F ≅ 𝟭 W :=
  NatIso.ofComponents (UnitaryInverse.iso h) fun g ↦ by simp [map_functor_map]

theorem counitIso_star (Y : W) : J'.star ((counitIso h).hom.app Y) = (counitIso h).inv.app Y :=
  star_iso_hom h Y

private def unitIso : Φ.F ⋙ UnitaryInverse.functor h ≅ 𝟭 V :=
  NatIso.ofComponents (fun X ↦ Φ.F.preimageIso (UnitaryInverse.iso h (Φ.F.obj X))) fun f ↦
    Φ.F.map_injective (by simp [map_functor_map])

theorem unitIso_star (X : V) : J.star ((unitIso h).hom.app X) = (unitIso h).inv.app X :=
  Φ.F.map_injective (by simp [unitIso, Φ.map_star, star_iso_hom])

theorem invCat_equiv {A B : LTheory.InvCat} {Φ : LTheory.InvFunctor A.inv B.inv} [Φ.F.Full] [Φ.F.Faithful]
    (h : UnitarilyEssSurj Φ) :
    ∃ Ψ : B ⟶ A, Nonempty (LTheory.InvCat.UnitaryIso ((Φ : A ⟶ B) ≫ Ψ) (𝟙 A)) ∧
      Nonempty (LTheory.InvCat.UnitaryIso (Ψ ≫ (Φ : A ⟶ B)) (𝟙 B)) :=
  ⟨UnitaryInverse.inv h, ⟨⟨unitIso h, unitIso_star h⟩⟩, ⟨⟨counitIso h, counitIso_star h⟩⟩⟩

end UnitaryInverse

section Equivalences

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X]

open AsymptoticObject

namespace AsymptoticCategory

variable {A B : Set X}

theorem excisionInv_unitarilyEssSurj (hAinv : ∀ h : H, h • A = A) (hcover : A ∪ B = Set.univ) :
    UnitaryInverse.UnitarilyEssSurj (excisionInv (π := π) A B) := fun T ↦ by
  set N := T.as.as
  let P : ∀ i, Fin (N.rank i) → Prop := fun i k ↦ N.label i k ∈ A
  have hsupp : AsymptoticCategory.supportProperty A (AsymptoticCategory.functor.obj (N.restrict P)) :=
    tendsto_zero_of_forall_eq_zero fun i ↦
    le_antisymm (iSup_le fun b ↦ (infEDist_zero_of_mem ((smul_mem_iff_of_invariant hAinv _ _).mpr
      ((N.mem_range_restrictEmb P i _).mp ⟨b.1, rfl⟩))).le) bot_le
  let E := HSFormal.ExteriorCategory.functor (π := π) (Z := B)
  refine ⟨⟨⟨AsymptoticCategory.functor.obj (N.restrict P), hsupp⟩⟩,
    { hom := E.map (AsymptoticCategory.functor.map (N.restrictEmb P).incl)
      inv := E.map (AsymptoticCategory.functor.map (N.restrictEmb P).proj)
      hom_inv_id := ?_
      inv_hom_id := ?_ }, rfl⟩
  · erw [← Functor.map_comp, ← Functor.map_comp, AsymptoticObject.OrbitEmbedding.incl_proj]
    rfl
  erw [← Functor.map_comp, ← Functor.map_comp, restrict_proj_incl]
  change E.map _ = E.map (AsymptoticCategory.functor.map (𝟙 N))
  rw [HSFormal.ExteriorCategory.functor_map_eq_iff, ← Functor.map_sub, inIdeal_map_iff]
  refine tendsto_zero_of_forall_eq_zero fun i ↦
    le_antisymm (endpointDist_le_iff.mpr fun c a hca ↦ ?_) bot_le
  have hc : c = a ∧ ¬ P i a.1 := by
    by_cases hca' : c = a
    · subst hca'
      by_cases hP : P i c.1
      · simp [hP] at hca
      · exact ⟨rfl, hP⟩
    · simp [diagonal_apply_ne _ hca', one_apply_ne hca'] at hca
  obtain ⟨rfl, hP⟩ := hc
  have hB' : N.fullLabel i c ∈ B := by
    have hx : N.fullLabel i c ∈ A ∪ B := hcover ▸ Set.mem_univ _
    exact hx.resolve_left fun hxA ↦ hP ((smul_mem_iff_of_invariant hAinv _ _).mp hxA)
  exact ⟨(infEDist_zero_of_mem hB').le, (infEDist_zero_of_mem hB').le⟩

theorem excisionInvCatHom_equiv [CompactSpace X] (hA : IsClosed A) (hB : IsClosed B)
    (hAinv : ∀ h : H, h • A = A) (hcover : A ∪ B = Set.univ) :
    ∃ Ψ : LTheory.exteriorInvCat π B ⟶ supportQuotientInvCat π A (A ∩ B),
      Nonempty (LTheory.InvCat.UnitaryIso (excisionInvCatHom π A B ≫ Ψ) (𝟙 _)) ∧
        Nonempty (LTheory.InvCat.UnitaryIso (Ψ ≫ excisionInvCatHom π A B) (𝟙 _)) :=
  haveI := excisionFunctor_isEquivalence (π := π) hA hB hAinv hcover
  haveI hFull : (excisionInv (π := π) A B).F.Full := inferInstanceAs (AsymptoticCategory.excisionFunctor A B).Full
  haveI hFaith : (excisionInv (π := π) A B).F.Faithful :=
    inferInstanceAs (AsymptoticCategory.excisionFunctor A B).Faithful
  @UnitaryInverse.invCat_equiv (supportQuotientInvCat π A (A ∩ B)) (LTheory.exteriorInvCat π B)
    (excisionInv A B) hFull hFaith (excisionInv_unitarilyEssSurj hAinv hcover)

variable {Y : Type} [MulAction H Y] [PseudoEMetricSpace Y] {j : Y → X}
  (hjeq : ∀ (h : H) (y : Y), j (h • y) = h • j y) (hj : Isometry j) {T : Set X}
  (hT : Set.range j = T)

theorem relabelInv_unitarilyEssSurj [IsIsometricSMul H X] [CompactSpace Y] [Nonempty Y] :
    UnitaryInverse.UnitarilyEssSurj (relabelInv (π := π) hjeq hj hT) := by
  subst hT
  intro O
  set N := O.obj.as
  have hK : IsCompact (Set.range j) := isCompact_range hj.continuous
  choose z hz hzeq using fun x : X ↦ hK.exists_infEDist_eq_edist (Set.range_nonempty j) x
  choose y hy using hz
  let M : HSFormal.AsymptoticObject π Y := ⟨N.rank, fun i k ↦ y (N.label i k)⟩
  have hbound : ∀ i (b : Fin (N.rank i) × G i),
      edist (N.fullLabel i b) ((M.push j).fullLabel i b) ≤ N.supportDist (Set.range j) i := by
    intro i b
    have : (M.push j).fullLabel i b = π i b.2 • j (y (N.label i b.1)) := rfl
    rw [this, AsymptoticObject.fullLabel, edist_smul_left, hy, ← hzeq, ← fullLabel_one N i b.1]
    exact infEDist_le_supportDist i _
  let u : M.push j ⟶ N := ⟨fun i ↦ (1 : Matrix (Fin (N.rank i) × G i) (Fin (N.rank i) × G i) ℚ),
    ⟨fun _ ↦ HSFormal.IsEquivariant.one, tendsto_zero_of_le O.property fun i ↦
      prop_one_le _ _ fun b ↦ hbound i b⟩⟩
  let w : N ⟶ M.push j := ⟨fun i ↦ (1 : Matrix (Fin (N.rank i) × G i) (Fin (N.rank i) × G i) ℚ),
    ⟨fun _ ↦ HSFormal.IsEquivariant.one, tendsto_zero_of_le O.property fun i ↦
      prop_one_le _ _ fun b ↦ (edist_comm _ _).trans_le (hbound i b)⟩⟩
  refine ⟨AsymptoticCategory.functor.obj M, ObjectProperty.isoMk _ (AsymptoticCategory.functor.mapIso
    { hom := u, inv := w, hom_inv_id := ?_, inv_hom_id := ?_ }), ?_⟩
  · exact hom_ext fun i ↦ Matrix.one_mul 1
  · exact hom_ext fun i ↦ Matrix.one_mul 1
  · ext1
    exact congrArg AsymptoticCategory.functor.map (hom_ext fun _ ↦ Matrix.transpose_one)

private def relabelInvCatHom : LTheory.asymptoticInvCat π Y ⟶ (LTheory.supportKaroubiFiltration π T).sub :=
  relabelInv hjeq hj hT

theorem relabelInvCatHom_equiv [IsIsometricSMul H X] [CompactSpace Y] [Nonempty Y] :
    ∃ Ψ : (LTheory.supportKaroubiFiltration π T).sub ⟶ LTheory.asymptoticInvCat π Y,
      Nonempty (LTheory.InvCat.UnitaryIso (relabelInvCatHom hjeq hj hT ≫ Ψ) (𝟙 _)) ∧
        Nonempty (LTheory.InvCat.UnitaryIso (Ψ ≫ relabelInvCatHom hjeq hj hT) (𝟙 _)) :=
  haveI := relabelFunctor_isEquivalence (π := π) hjeq hj hT
  haveI hFull : (relabelInv (π := π) hjeq hj hT).F.Full :=
    inferInstanceAs (AsymptoticCategory.relabelFunctor hjeq hj hT).Full
  haveI hFaith : (relabelInv (π := π) hjeq hj hT).F.Faithful :=
    inferInstanceAs (AsymptoticCategory.relabelFunctor hjeq hj hT).Faithful
  @UnitaryInverse.invCat_equiv (LTheory.asymptoticInvCat π Y) (LTheory.supportKaroubiFiltration π T).sub
    (relabelInv hjeq hj hT) hFull hFaith (relabelInv_unitarilyEssSurj hjeq hj hT)

end AsymptoticCategory

end Equivalences

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.GridFlag
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker

namespace BasedComplex

variable {C D : Cubical.BasedComplex}

protected def coord : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} → (BasedComplex.prodComplex n C).X → (i : Fin n) → (C i).X
  | 0, _, _ => fun i ↦ i.elim0
  | n + 1, _, p => Fin.cons p.1 (BasedComplex.coord n p.2)

@[simp] theorem coord_zero {n : ℕ} {C : Fin (n + 1) → Cubical.BasedComplex}
    (p : (BasedComplex.prodComplex (n + 1) C).X) : BasedComplex.coord (n + 1) p 0 = p.1 := rfl

@[simp] theorem coord_succ {n : ℕ} {C : Fin (n + 1) → Cubical.BasedComplex}
    (p : (BasedComplex.prodComplex (n + 1) C).X) (i : Fin n) : BasedComplex.coord (n + 1) p i.succ = BasedComplex.coord n p.2 i := rfl

theorem prodComplex_d_ne_zero : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} →
    {σ τ : (BasedComplex.prodComplex n C).X} → (BasedComplex.prodComplex n C).d σ τ ≠ 0 →
    ∃ i, (C i).d (BasedComplex.coord n σ i) (BasedComplex.coord n τ i) ≠ 0 ∧ ∀ j, j ≠ i → BasedComplex.coord n σ j = BasedComplex.coord n τ j
  | 0, _, _, _, h => (h rfl).elim
  | n + 1, _, ⟨σ, σ'⟩, ⟨τ, τ'⟩, h => by
    rcases tensor_d_ne_zero h with ⟨h₁, rfl⟩ | ⟨rfl, h₂⟩
    · refine ⟨0, h₁, fun j hj ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj
      rfl
    · obtain ⟨i, hi, hj⟩ := prodComplex_d_ne_zero n h₂
      refine ⟨i.succ, hi, fun j hj' ↦ ?_⟩
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact hj j fun h ↦ hj' (h ▸ rfl)

variable {n : ℕ} {C' : Fin n → Cubical.BasedComplex}

theorem isSub_coord_forall {P : ∀ i, (C' i).X → Prop} (hP : ∀ i, (C' i).IsSub (P i)) :
    (BasedComplex.prodComplex n C').IsSub fun σ ↦ ∀ i, P i (BasedComplex.coord n σ i) := by
  intro σ τ h hτ i
  obtain ⟨k, hk, hj⟩ := prodComplex_d_ne_zero n h
  by_cases hik : i = k
  · subst hik; exact hP i _ _ hk (hτ i)
  · rw [hj i hik]; exact hτ i

theorem isSub_coord_exists {P : ∀ i, (C' i).X → Prop} (hP : ∀ i, (C' i).IsSub (P i)) :
    (BasedComplex.prodComplex n C').IsSub fun σ ↦ ∃ i, P i (BasedComplex.coord n σ i) := by
  rintro σ τ h ⟨i, hi⟩
  obtain ⟨k, hk, hj⟩ := prodComplex_d_ne_zero n h
  refine ⟨i, ?_⟩
  by_cases hik : i = k
  · subst hik; exact hP i _ _ hk hi
  · rw [hj i hik]; exact hi

theorem isSub_coord (i : Fin n) {P : (C' i).X → Prop} (hP : (C' i).IsSub P) :
    (BasedComplex.prodComplex n C').IsSub fun σ ↦ P (BasedComplex.coord n σ i) := by
  intro σ τ h hτ
  obtain ⟨k, hk, hj⟩ := prodComplex_d_ne_zero n h
  by_cases hik : i = k
  · subst hik; exact hP _ _ hk hτ
  · rw [hj i hik]; exact hτ

theorem isSub_snd {B : D.X → Prop} (hB : D.IsSub B) : (C.tensor D).IsSub fun p ↦ B p.2 := by
  rintro ⟨σ, σ'⟩ ⟨τ, τ'⟩ h hτ
  rcases tensor_d_ne_zero h with ⟨-, rfl⟩ | ⟨-, h₂⟩
  · exact hτ
  · exact hB _ _ h₂ hτ

theorem IsSub.or {P Q : C.X → Prop} (hP : C.IsSub P) (hQ : C.IsSub Q) :
    C.IsSub fun σ ↦ P σ ∨ Q σ :=
  fun σ τ h ↦ Or.imp (hP σ τ h) (hQ σ τ h)

theorem isSub_of_deg_zero {P : C.X → Prop} (hP : ∀ σ, P σ → C.deg σ = 0) : C.IsSub P :=
  fun σ τ h hτ ↦ by have := C.d_deg σ τ h; have := hP τ hτ; omega

section Torus

variable (m : ℕ) [NeZero m]

theorem fin_val_add_one {x : Fin m} :
    ((x + 1 : Fin m) : ℕ) = if (x : ℕ) + 1 < m then (x : ℕ) + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show (x : ℕ) + 1 = m by have := x.2; omega, Nat.mod_self]

protected def circle.InArc (a : Fin m) (ℓ : ℕ) : (BasedComplex.circle m).X → Prop
  | .inl v => ((v - a : Fin m) : ℕ) ≤ ℓ
  | .inr e => ((e - a : Fin m) : ℕ) < ℓ

protected def circle.OffArc (a : Fin m) (ℓ : ℕ) : (BasedComplex.circle m).X → Prop
  | .inl v => ((v - a : Fin m) : ℕ) = 0 ∨ ℓ ≤ ((v - a : Fin m) : ℕ)
  | .inr e => ℓ ≤ ((e - a : Fin m) : ℕ)

theorem circle.face_cases {σ τ : (BasedComplex.circle m).X} (h : (BasedComplex.circle m).d σ τ ≠ 0) :
    ∃ v e, σ = .inl v ∧ τ = .inr e ∧ (v = e ∨ v = e + 1) := by
  have := BasedComplex.circle.adj_of_d m h
  rcases σ with v | e <;> rcases τ with w | f <;> simp only [BasedComplex.circle.Adj] at this
  · exact ⟨v, f, rfl, rfl, this⟩
  · simp at h

theorem circle.sub_succ (e a : Fin m) : e + 1 - a = (e - a) + 1 := by abel

theorem circle.isSub_inArc (a : Fin m) {ℓ : ℕ} (hℓ : ℓ < m) :
    (BasedComplex.circle m).IsSub (BasedComplex.circle.InArc m a ℓ) := by
  intro σ τ h hτ
  obtain ⟨v, e, rfl, rfl, rfl | rfl⟩ := BasedComplex.circle.face_cases m h
  · exact le_of_lt hτ
  · change ((e + 1 - a : Fin m) : ℕ) ≤ ℓ
    change ((e - a : Fin m) : ℕ) < ℓ at hτ
    rw [BasedComplex.circle.sub_succ, fin_val_add_one, if_pos (by omega)]
    omega

theorem circle.isSub_offArc (a : Fin m) (ℓ : ℕ) : (BasedComplex.circle m).IsSub (BasedComplex.circle.OffArc m a ℓ) := by
  intro σ τ h hτ
  obtain ⟨v, e, rfl, rfl, rfl | rfl⟩ := BasedComplex.circle.face_cases m h
  · exact .inr hτ
  · change ((e + 1 - a : Fin m) : ℕ) = 0 ∨ ℓ ≤ ((e + 1 - a : Fin m) : ℕ)
    change ℓ ≤ ((e - a : Fin m) : ℕ) at hτ
    rw [BasedComplex.circle.sub_succ, fin_val_add_one]
    split_ifs
    · exact .inr (by omega)
    · exact .inl rfl

theorem circle.offArc_or_inArc (a : Fin m) (ℓ : ℕ) (σ : (BasedComplex.circle m).X) :
    BasedComplex.circle.OffArc m a ℓ σ ∨ BasedComplex.circle.InArc m a ℓ σ := by
  rcases σ with v | e
  · by_cases h : ((v - a : Fin m) : ℕ) ≤ ℓ
    · exact .inr h
    · exact .inl (.inr (by omega))
  · exact (le_or_gt ℓ _).imp id id

variable (n : ℕ) (a : Fin n → Fin m) (ℓ : Fin n → ℕ)

protected def torus.InBox (σ : (BasedComplex.torus m n).X) : Prop := ∀ i, BasedComplex.circle.InArc m (a i) (ℓ i) (BasedComplex.coord n σ i)

protected def torus.OffBox (σ : (BasedComplex.torus m n).X) : Prop := ∃ i, BasedComplex.circle.OffArc m (a i) (ℓ i) (BasedComplex.coord n σ i)

theorem torus.isSub_inBox (hℓ : ∀ i, ℓ i < m) : (BasedComplex.torus m n).IsSub (BasedComplex.torus.InBox m n a ℓ) :=
  isSub_coord_forall fun i ↦ BasedComplex.circle.isSub_inArc m (a i) (hℓ i)

theorem torus.isSub_offBox : (BasedComplex.torus m n).IsSub (BasedComplex.torus.OffBox m n a ℓ) :=
  isSub_coord_exists fun i ↦ BasedComplex.circle.isSub_offArc m (a i) (ℓ i)

theorem torus.offBox_or_inBox (σ : (BasedComplex.torus m n).X) :
    BasedComplex.torus.OffBox m n a ℓ σ ∨ BasedComplex.torus.InBox m n a ℓ σ := by
  by_cases h : ∃ i, BasedComplex.circle.OffArc m (a i) (ℓ i) (BasedComplex.coord n σ i)
  · exact .inl h
  · push_neg at h
    exact .inr fun i ↦ (BasedComplex.circle.offArc_or_inArc m (a i) (ℓ i) _).resolve_left (h i)

theorem torus.boxCut_inter (σ : (BasedComplex.torus m n).X) :
    BasedComplex.torus.OffBox m n a ℓ σ ∧ BasedComplex.torus.InBox m n a ℓ σ ↔ BasedComplex.torus.InBox m n a ℓ σ ∧
      ∃ i v, BasedComplex.coord n σ i = .inl v ∧
        (((v - a i : Fin m) : ℕ) = 0 ∨ ((v - a i : Fin m) : ℕ) = ℓ i) := by
  constructor
  · rintro ⟨⟨i, hi⟩, hB⟩
    refine ⟨hB, i, ?_⟩
    have hBi := hB i
    generalize BasedComplex.coord n σ i = x at hi hBi ⊢
    rcases x with v | e
    · rcases hi with h | h
      · exact ⟨v, rfl, .inl h⟩
      · exact ⟨v, rfl, .inr (le_antisymm hBi h)⟩
    · exact absurd hi (not_le.mpr hBi)
  · rintro ⟨hB, i, v, hv, h⟩
    refine ⟨⟨i, ?_⟩, hB⟩
    rw [hv]
    exact h.imp id ge_of_eq

theorem CellEmbedding.prod_range_iff : (n : ℕ) → {Y C : Fin n → Cubical.BasedComplex} →
    (e : ∀ i, BasedComplex.CellEmbedding (Y i) (C i)) → (σ : (BasedComplex.prodComplex n C).X) →
    (BasedComplex.CellEmbedding.prod n e).range σ ↔ ∀ i, (e i).range (BasedComplex.coord n σ i)
  | 0, _, _, _, _ => ⟨fun _ i ↦ i.elim0, fun _ ↦ ⟨(), rfl⟩⟩
  | n + 1, _, _, e, ⟨σ, σ'⟩ => by
    constructor
    · rintro ⟨⟨τ, τ'⟩, h⟩ i
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      induction i using Fin.cases with
      | zero => exact ⟨τ, h₁⟩
      | succ i => exact (BasedComplex.CellEmbedding.prod_range_iff n (fun i ↦ e i.succ) σ').mp ⟨τ', h₂⟩ i
    · intro h
      obtain ⟨τ, hτ⟩ := h 0
      obtain ⟨τ', hτ'⟩ := (BasedComplex.CellEmbedding.prod_range_iff n (fun i ↦ e i.succ) σ').mpr
        fun i ↦ h i.succ
      exact ⟨(τ, τ'), Prod.ext hτ hτ'⟩

theorem circle.arc_range_iff (a : Fin m) (ℓ : ℕ) (h : ℓ < m) (σ : (BasedComplex.circle m).X) :
    (BasedComplex.circle.arc m a ℓ h).range σ ↔ BasedComplex.circle.InArc m a ℓ σ := by
  constructor
  · rintro ⟨τ | τ, rfl⟩
    · change ((a + Fin.castLE _ τ - a : Fin m) : ℕ) ≤ ℓ
      rw [add_sub_cancel_left, Fin.val_castLE]; omega
    · change ((a + Fin.castLE _ τ - a : Fin m) : ℕ) < ℓ
      rw [add_sub_cancel_left, Fin.val_castLE]; exact τ.2
  · rcases σ with v | e
    · intro hv
      refine ⟨.inl ⟨((v - a : Fin m) : ℕ), by change _ ≤ ℓ at hv; omega⟩, ?_⟩
      change Sum.inl (a + Fin.castLE _ _) = Sum.inl v
      rw [show Fin.castLE _ _ = v - a from Fin.ext rfl, add_sub_cancel]
    · intro he
      refine ⟨.inr ⟨((e - a : Fin m) : ℕ), he⟩, ?_⟩
      change Sum.inr (a + Fin.castLE _ _) = Sum.inr e
      rw [show Fin.castLE _ _ = e - a from Fin.ext rfl, add_sub_cancel]

theorem torus.boxEmb_range_iff (h : ∀ i, ℓ i < m) (σ : (BasedComplex.torus m n).X) :
    (BasedComplex.torus.boxEmb m a ℓ h).range σ ↔ BasedComplex.torus.InBox m n a ℓ σ :=
  (BasedComplex.CellEmbedding.prod_range_iff n _ σ).trans
    (forall_congr' fun i ↦ BasedComplex.circle.arc_range_iff m (a i) (ℓ i) (h i) _)

protected def SubContraction.congr {P Q : C.X → Prop} (S : BasedComplex.SubContraction C P) (h : ∀ σ, P σ ↔ Q σ) :
    BasedComplex.SubContraction C Q where
  s := S.s
  deg1 := S.deg1
  supp σ τ hs := ⟨(h σ).mp (S.supp σ τ hs).1, (h τ).mp (S.supp σ τ hs).2⟩
  base := S.base
  base_mem := (h _).mp S.base_mem
  base_deg := S.base_deg
  eq σ τ hτ := S.eq σ τ ((h τ).mpr hτ)

protected def torus.inBoxContraction (h : ∀ i, ℓ i < m) : BasedComplex.SubContraction (BasedComplex.torus m n) (BasedComplex.torus.InBox m n a ℓ) :=
  (BasedComplex.torus.boxContraction m a ℓ h).congr (BasedComplex.torus.boxEmb_range_iff m n a ℓ h)

protected abbrev torusCP.WA (σ : (BasedComplex.torusCP m n).X) : Prop := BasedComplex.torus.OffBox m n a ℓ σ.1

protected abbrev torusCP.WB (σ : (BasedComplex.torusCP m n).X) : Prop := BasedComplex.torus.InBox m n a ℓ σ.1

theorem torusCP.isSub_WA : (BasedComplex.torusCP m n).IsSub (BasedComplex.torusCP.WA m n a ℓ) :=
  isSub_fst (BasedComplex.torus.isSub_offBox m n a ℓ)

theorem torusCP.isSub_WB (hℓ : ∀ i, ℓ i < m) : (BasedComplex.torusCP m n).IsSub (BasedComplex.torusCP.WB m n a ℓ) :=
  isSub_fst (BasedComplex.torus.isSub_inBox m n a ℓ hℓ)

variable {m n a ℓ}

theorem torusCP.boxCut_local (hm : 2 ≤ m) (hℓ : ∀ i, ℓ i < m) (σ τ : (BasedComplex.torusCP m n).X)
    (h : (BasedComplex.torusCP.duality m n).hom.f σ τ ≠ 0) :
    (¬BasedComplex.torusCP.WB m n a ℓ τ → BasedComplex.torusCP.WA m n a ℓ σ) ∧
      (¬BasedComplex.torusCP.WA m n a ℓ τ → BasedComplex.torusCP.WB m n a ℓ σ) :=
  ⟨BasedComplex.torusCP.local m n hm (BasedComplex.torus.isSub_offBox m n a ℓ) (BasedComplex.torus.isSub_inBox m n a ℓ hℓ)
      (BasedComplex.torus.offBox_or_inBox m n a ℓ) σ τ h,
    BasedComplex.torusCP.local m n hm (BasedComplex.torus.isSub_inBox m n a ℓ hℓ) (BasedComplex.torus.isSub_offBox m n a ℓ)
      (fun σ ↦ (BasedComplex.torus.offBox_or_inBox m n a ℓ σ).symm) σ τ h⟩

open Classical in

theorem torusCP.boxCut_ladderLeft_comm (hm : 2 ≤ m) (hℓ : ∀ i, ℓ i < m) :
    (BasedComplex.inclHom (BasedComplex.torusCP.isSub_WA m n a ℓ)).comp (BasedComplex.ladderLeft (BasedComplex.torusCP.dimLE m n)
      (BasedComplex.torusCP.duality m n).hom (BasedComplex.torusCP.isSub_WA m n a ℓ) (BasedComplex.torusCP.isSub_WB m n a ℓ hℓ)
        fun σ τ h ↦ (BasedComplex.torusCP.boxCut_local hm hℓ σ τ h).1) =
    (BasedComplex.torusCP.duality m n).hom.comp ((BasedComplex.projHom (BasedComplex.torusCP.isSub_WB m n a ℓ hℓ)).dual (n + 4)
      (BasedComplex.torusCP.dimLE m n) ((BasedComplex.torusCP.dimLE m n).restrict _ _)) :=
  ladderLeft_comm _ _ _ _ _

open Classical in

theorem torusCP.boxCut_ladderRight_comm (hm : 2 ≤ m) (hℓ : ∀ i, ℓ i < m) :
    (BasedComplex.projHom (BasedComplex.torusCP.isSub_WA m n a ℓ)).comp (BasedComplex.torusCP.duality m n).hom =
    (BasedComplex.ladderRight (BasedComplex.torusCP.dimLE m n) (BasedComplex.torusCP.duality m n).hom (BasedComplex.torusCP.isSub_WA m n a ℓ)
      (BasedComplex.torusCP.isSub_WB m n a ℓ hℓ) fun σ τ h ↦ (BasedComplex.torusCP.boxCut_local hm hℓ σ τ h).1).comp
      ((BasedComplex.inclHom (BasedComplex.torusCP.isSub_WB m n a ℓ hℓ)).dual (n + 4) ((BasedComplex.torusCP.dimLE m n).restrict _ _)
        (BasedComplex.torusCP.dimLE m n)) :=
  ladderRight_comm _ _ _ _ _

end Torus

section Cube

variable {ℓ : ℕ}

private def interval.lo : (BasedComplex.interval ℓ).X → ℕ
  | .inl v => v
  | .inr e => e

protected def interval.hi : (BasedComplex.interval ℓ).X → ℕ
  | .inl v => v
  | .inr e => e + 1

theorem interval.face_le {σ τ : (BasedComplex.interval ℓ).X} (h : (BasedComplex.interval ℓ).d σ τ ≠ 0) :
    BasedComplex.interval.lo τ ≤ BasedComplex.interval.lo σ ∧ BasedComplex.interval.hi σ ≤ BasedComplex.interval.hi τ := by
  rcases σ with v | e <;> rcases τ with w | f <;> simp at h
  have : v = f.succ ∨ v = f.castSucc := by
    by_contra h'; push_neg at h'; exact h (by simp [h'.1, h'.2])
  rcases this with rfl | rfl <;> simp [BasedComplex.interval.lo, BasedComplex.interval.hi]

theorem interval.isSub_hi_le (a : ℕ) : (BasedComplex.interval ℓ).IsSub fun σ ↦ BasedComplex.interval.hi σ ≤ a :=
  fun _ _ h hτ ↦ (BasedComplex.interval.face_le h).2.trans hτ

theorem interval.isSub_le_lo (a : ℕ) : (BasedComplex.interval ℓ).IsSub fun σ ↦ a ≤ BasedComplex.interval.lo σ :=
  fun _ _ h hτ ↦ hτ.trans (BasedComplex.interval.face_le h).1

variable (ℓ) {n : ℕ}

private def cube.Below (i : Fin n) (a : ℕ) (σ : (BasedComplex.cube ℓ n).X) : Prop := BasedComplex.interval.hi (BasedComplex.coord n σ i) ≤ a

private def cube.Above (i : Fin n) (a : ℕ) (σ : (BasedComplex.cube ℓ n).X) : Prop := a ≤ BasedComplex.interval.lo (BasedComplex.coord n σ i)

theorem cube.isSub_below (i : Fin n) (a : ℕ) : (BasedComplex.cube ℓ n).IsSub (BasedComplex.cube.Below ℓ i a) :=
  isSub_coord (C' := fun _ ↦ BasedComplex.interval ℓ) (P := fun x ↦ BasedComplex.interval.hi x ≤ a) i
    (BasedComplex.interval.isSub_hi_le a)

theorem cube.isSub_above (i : Fin n) (a : ℕ) : (BasedComplex.cube ℓ n).IsSub (BasedComplex.cube.Above ℓ i a) :=
  isSub_coord (C' := fun _ ↦ BasedComplex.interval ℓ) (P := fun x ↦ a ≤ BasedComplex.interval.lo x) i
    (BasedComplex.interval.isSub_le_lo a)

theorem cube.below_or_above (i : Fin n) (a : ℕ) (σ : (BasedComplex.cube ℓ n).X) :
    BasedComplex.cube.Below ℓ i a σ ∨ BasedComplex.cube.Above ℓ i a σ := by
  unfold BasedComplex.cube.Below BasedComplex.cube.Above
  rcases BasedComplex.coord n σ i with v | e <;> simp only [BasedComplex.interval.lo, BasedComplex.interval.hi] <;> omega

theorem cube.below_and_above_iff (i : Fin n) (a : ℕ) (σ : (BasedComplex.cube ℓ n).X) :
    BasedComplex.cube.Below ℓ i a σ ∧ BasedComplex.cube.Above ℓ i a σ ↔ ∃ v, BasedComplex.coord n σ i = .inl v ∧ (v : ℕ) = a := by
  unfold BasedComplex.cube.Below BasedComplex.cube.Above
  rcases BasedComplex.coord n σ i with v | e
  · simp only [BasedComplex.interval.lo, BasedComplex.interval.hi, Sum.inl.injEq, exists_eq_left']
    omega
  · simp only [BasedComplex.interval.lo, BasedComplex.interval.hi, reduceCtorEq, false_and, exists_false, iff_false]
    omega

protected def interval.IsVEnd (σ : (BasedComplex.interval ℓ).X) : Prop := σ = .inl 0 ∨ σ = .inl (Fin.last ℓ)

theorem interval.isSub_isVEnd : (BasedComplex.interval ℓ).IsSub (BasedComplex.interval.IsVEnd ℓ) :=
  isSub_of_deg_zero fun σ h ↦ by rcases h with rfl | rfl <;> rfl

protected def cube.Bdry (σ : (BasedComplex.cube ℓ n).X) : Prop := ∃ i, BasedComplex.interval.IsVEnd ℓ (BasedComplex.coord n σ i)

theorem cube.isSub_bdry : (BasedComplex.cube ℓ n).IsSub (BasedComplex.cube.Bdry ℓ (n := n)) :=
  isSub_coord_exists fun _ ↦ BasedComplex.interval.isSub_isVEnd ℓ

theorem cube.bdry_succ_iff (σ : (BasedComplex.cube ℓ (n + 1)).X) :
    BasedComplex.cube.Bdry ℓ σ ↔ BasedComplex.interval.IsVEnd ℓ σ.1 ∨ BasedComplex.cube.Bdry ℓ σ.2 := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero => exact .inl hi
    | succ i => exact .inr ⟨i, hi⟩
  · rintro (h | ⟨i, hi⟩)
    · exact ⟨0, h⟩
    · exact ⟨i.succ, hi⟩

protected def cube.Top (σ : (BasedComplex.cube ℓ (n + 1)).X) : Prop := σ.1 = .inl (Fin.last ℓ)

protected def cube.Rest (σ : (BasedComplex.cube ℓ (n + 1)).X) : Prop := σ.1 = .inl 0 ∨ BasedComplex.cube.Bdry ℓ σ.2

theorem interval.isSub_eq_inl (v : Fin (ℓ + 1)) : (BasedComplex.interval ℓ).IsSub fun σ ↦ σ = .inl v :=
  isSub_of_deg_zero fun σ h ↦ by rw [h]; rfl

theorem cube.isSub_top : (BasedComplex.cube ℓ (n + 1)).IsSub (BasedComplex.cube.Top ℓ (n := n)) :=
  isSub_fst (C := BasedComplex.interval ℓ) (D := BasedComplex.cube ℓ n) (BasedComplex.interval.isSub_eq_inl ℓ (Fin.last ℓ))

theorem cube.isSub_rest : (BasedComplex.cube ℓ (n + 1)).IsSub (BasedComplex.cube.Rest ℓ (n := n)) :=
  BasedComplex.IsSub.or (isSub_fst (C := BasedComplex.interval ℓ) (D := BasedComplex.cube ℓ n) (BasedComplex.interval.isSub_eq_inl ℓ 0))
    (isSub_snd (C := BasedComplex.interval ℓ) (D := BasedComplex.cube ℓ n) (BasedComplex.cube.isSub_bdry ℓ))

theorem cube.bdry_iff_top_or_rest (σ : (BasedComplex.cube ℓ (n + 1)).X) :
    BasedComplex.cube.Bdry ℓ σ ↔ BasedComplex.cube.Top ℓ σ ∨ BasedComplex.cube.Rest ℓ σ := by
  rw [BasedComplex.cube.bdry_succ_iff]
  unfold BasedComplex.interval.IsVEnd BasedComplex.cube.Top BasedComplex.cube.Rest
  tauto

theorem cube.top_and_rest_iff (hℓ : 1 ≤ ℓ) (σ : (BasedComplex.cube ℓ (n + 1)).X) :
    BasedComplex.cube.Top ℓ σ ∧ BasedComplex.cube.Rest ℓ σ ↔ BasedComplex.cube.Top ℓ σ ∧ BasedComplex.cube.Bdry ℓ σ.2 := by
  unfold BasedComplex.cube.Top BasedComplex.cube.Rest
  constructor
  · rintro ⟨h, h' | h'⟩
    · rw [h] at h'
      exact absurd (congrArg Fin.val (Sum.inl_injective h')) (by simp; omega)
    · exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨h, .inr h'⟩

protected def cube.topEmb : BasedComplex.CellEmbedding (BasedComplex.cube ℓ n) (BasedComplex.cube ℓ (n + 1)) where
  toFun σ := (.inl (Fin.last ℓ), σ)
  inj _ _ h := (Prod.mk.inj h).2
  deg_eq _ := by simp [BasedComplex.prodComplex]
  d_eq σ τ := by
    change (BasedComplex.interval ℓ).d _ _ * (1 : Matrix _ _ ℚ) σ τ +
      (BasedComplex.interval ℓ).sgn (.inl (Fin.last ℓ)) (.inl (Fin.last ℓ)) * (BasedComplex.cube ℓ n).d σ τ = _
    simp [BasedComplex.sgn]
  closed := by
    rintro ⟨ρ, ρ'⟩ τ h
    rcases tensor_d_ne_zero h with ⟨h₁, rfl⟩ | ⟨rfl, -⟩
    · exact absurd h₁ (by rcases ρ with _ | _ <;> simp)
    · exact ⟨ρ', rfl⟩

theorem cube.top_iff_range (σ : (BasedComplex.cube ℓ (n + 1)).X) : BasedComplex.cube.Top ℓ σ ↔ (BasedComplex.cube.topEmb ℓ).range σ :=
  ⟨fun h ↦ ⟨σ.2, by obtain ⟨σ₁, σ₂⟩ := σ; change σ₁ = _ at h; subst h; rfl⟩,
    by rintro ⟨τ, rfl⟩; rfl⟩

theorem cube.rest_topEmb_iff (hℓ : 1 ≤ ℓ) (σ : (BasedComplex.cube ℓ n).X) :
    BasedComplex.cube.Rest ℓ ((BasedComplex.cube.topEmb ℓ).toFun σ) ↔ BasedComplex.cube.Bdry ℓ σ := by
  have h := (BasedComplex.cube.top_and_rest_iff ℓ hℓ ((BasedComplex.cube.topEmb ℓ).toFun σ))
  exact ⟨fun h' ↦ (h.mp ⟨rfl, h'⟩).2, fun h' ↦ (h.mpr ⟨rfl, h'⟩).2⟩

theorem cube.top_zero_iff (σ : (BasedComplex.cube ℓ 1).X) : BasedComplex.cube.Top ℓ σ ↔ σ = (.inl (Fin.last ℓ), ()) := by
  obtain ⟨σ, ⟨⟩⟩ := σ
  exact ⟨fun h ↦ by change σ = _ at h; rw [h], fun h ↦ congrArg Prod.fst h⟩

end Cube

theorem torus.duality_zero_hom_f (m : ℕ) [NeZero m] : (BasedComplex.torus.duality m 0).hom.f = 1 := rfl

theorem torusCP.duality_zero_hom_f (m : ℕ) [NeZero m] :
    (BasedComplex.torusCP.duality m 0).hom.f = (1 ⊗ₖ BasedComplex.CPcell.φ.f) * BasedComplex.koszul (BasedComplex.torus m 0) BasedComplex.CPcell 4 := by
  rw [BasedComplex.torusCP.duality, BasedComplex.SymDuality.tensor_hom_f, BasedComplex.torus.duality_zero_hom_f]; rfl

end BasedComplex

end HSFormal.Cubical

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.GraphBridge
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal

open Filter Matrix CategoryTheory
open scoped ENNReal Topology

section PropOn

variable {H X A B C : Type*} [PseudoEMetricSpace X] {u v : Matrix B A ℚ} {source : A → X}
  {target : B → X} {buf buf' : A → Prop}

private def propOn (buf : A → Prop) (u : Matrix B A ℚ) (source : A → X) (target : B → X) : ℝ≥0∞ :=
  ⨆ (b) (a) (_ : buf a) (_ : u b a ≠ 0), edist (target b) (source a)

theorem propOn_le_iff {r : ℝ≥0∞} :
    propOn buf u source target ≤ r ↔
      ∀ b a, buf a → u b a ≠ 0 → edist (target b) (source a) ≤ r := by
  simp only [propOn, iSup_le_iff]

theorem edist_le_propOn {b : B} {a : A} (ha : buf a) (h : u b a ≠ 0) :
    edist (target b) (source a) ≤ propOn buf u source target :=
  propOn_le_iff.mp le_rfl b a ha h

theorem propOn_le_prop : propOn buf u source target ≤ HSFormal.prop u source target :=
  propOn_le_iff.mpr fun _ _ _ h ↦ edist_le_prop h

@[simp]
theorem propOn_true : propOn (fun _ ↦ True) u source target = HSFormal.prop u source target :=
  le_antisymm propOn_le_prop (prop_le_iff.mpr fun _ _ h ↦ edist_le_propOn trivial h)

theorem propOn_mono (h : ∀ a, buf a → buf' a) :
    propOn buf u source target ≤ propOn buf' u source target :=
  propOn_le_iff.mpr fun _ _ ha hu ↦ edist_le_propOn (h _ ha) hu

@[simp]
theorem propOn_zero : propOn buf (0 : Matrix B A ℚ) source target = 0 :=
  le_antisymm (propOn_le_iff.mpr fun _ _ _ h ↦ (h rfl).elim) bot_le

theorem propOn_add_le :
    propOn buf (u + v) source target ≤
      max (propOn buf u source target) (propOn buf v source target) :=
  propOn_le_iff.mpr fun b a ha h ↦ by
    by_cases hu : u b a = 0
    · exact (edist_le_propOn ha (by simpa [hu] using h)).trans (le_max_right _ _)
    · exact (edist_le_propOn ha hu).trans (le_max_left _ _)

theorem propOn_smul_le (c : ℚ) : propOn buf (c • u) source target ≤ propOn buf u source target :=
  propOn_le_iff.mpr fun _ _ ha h ↦ edist_le_propOn ha (right_ne_zero_of_mul h)

@[simp]
theorem propOn_neg : propOn buf (-u) source target = propOn buf u source target := by
  simp [propOn]

theorem propOn_sub_le :
    propOn buf (u - v) source target ≤
      max (propOn buf u source target) (propOn buf v source target) := by
  simpa [sub_eq_add_neg] using propOn_add_le (u := u) (v := -v)

theorem prop_submatrix_le_propOn {A' B' : Type*} (f : A' → A) (g : B' → B) (hf : ∀ a, buf (f a)) :
    HSFormal.prop (u.submatrix g f) (source ∘ f) (target ∘ g) ≤ propOn buf u source target :=
  prop_le_iff.mpr fun _ a h ↦ edist_le_propOn (hf a) h

theorem propOn_submatrix_le {A' B' : Type*} (f : A' → A) (g : B' → B) :
    propOn (buf ∘ f) (u.submatrix g f) (source ∘ f) (target ∘ g) ≤ propOn buf u source target :=
  propOn_le_iff.mpr fun b a ha h ↦ edist_le_propOn (u := u) (b := g b) (a := f a) ha h

theorem propOn_mul_le [Fintype B] {bufB : B → Prop} (w : Matrix C B ℚ) (middle : B → X)
    (target' : C → X) (hbuf : ∀ b a, buf a → u b a ≠ 0 → bufB b) :
    propOn buf (w * u) source target' ≤ propOn buf u source middle + propOn bufB w middle target' :=
  propOn_le_iff.mpr fun c a ha h ↦ by
    obtain ⟨b, hw, hu⟩ := matrix_mul_entry_nonzero_witness u w c a h
    calc edist (target' c) (source a)
        ≤ edist (target' c) (middle b) + edist (middle b) (source a) := edist_triangle _ _ _
      _ ≤ _ := by
          rw [add_comm]
          exact add_le_add (edist_le_propOn ha hu) (edist_le_propOn (hbuf b a ha hu) hw)

theorem propOn_sum_le {ι : Type*} (s : Finset ι) (w : ι → Matrix B A ℚ) :
    propOn buf (∑ j ∈ s, w j) source target ≤ ⨆ j ∈ s, propOn buf (w j) source target :=
  propOn_le_iff.mpr fun b a ha hba ↦ by
    rw [Matrix.sum_apply] at hba
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hba
    exact (edist_le_propOn ha hne).trans (le_iSup₂_of_le j hj le_rfl)

variable [Group H] [MulAction H X]

protected def graphPropOn (buf : A → Prop) (h : H) (u : Matrix B A ℚ) (source : A → X) (target : B → X) :
    ℝ≥0∞ :=
  propOn buf u (fun a ↦ h • source a) target

theorem graphPropOn_le_iff {h : H} {r : ℝ≥0∞} :
    HSFormal.graphPropOn buf h u source target ≤ r ↔
      ∀ b a, buf a → u b a ≠ 0 → edist (target b) (h • source a) ≤ r :=
  propOn_le_iff

theorem graphPropOn_le_graphProp (h : H) :
    HSFormal.graphPropOn buf h u source target ≤ HSFormal.graphProp h u source target :=
  propOn_le_prop

@[simp]
theorem graphPropOn_true (h : H) :
    HSFormal.graphPropOn (fun _ ↦ True) h u source target = HSFormal.graphProp h u source target :=
  propOn_true

@[simp]
theorem graphPropOn_one : HSFormal.graphPropOn buf (1 : H) u source target = propOn buf u source target := by
  simp [HSFormal.graphPropOn]

theorem graphProp_submatrix_le_graphPropOn {A' B' : Type*} (f : A' → A) (g : B' → B)
    (hf : ∀ a, buf (f a)) (h : H) :
    HSFormal.graphProp h (u.submatrix g f) (source ∘ f) (target ∘ g) ≤ HSFormal.graphPropOn buf h u source target :=
  prop_submatrix_le_propOn (source := fun a ↦ h • source a) f g hf

theorem graphPropOn_prod_le_iff {T Y : Type*} [PseudoEMetricSpace T] [PseudoEMetricSpace Y]
    [MulAction H T] [MulAction H Y] (htriv : ∀ (h : H) (y : Y), h • y = y)
    {source : A → T × Y} {target : B → T × Y} {h : H} {r : ℝ≥0∞} :
    HSFormal.graphPropOn buf h u source target ≤ r ↔ ∀ b a, buf a → u b a ≠ 0 →
      edist (target b).1 (h • (source a).1) ≤ r ∧ edist (target b).2 (source a).2 ≤ r := by
  simp only [graphPropOn_le_iff, Prod.edist_eq, max_le_iff, Prod.smul_fst, Prod.smul_snd, htriv]

theorem graphPropOn_mul_le [IsIsometricSMul H X] [Fintype B] {bufB : B → Prop} (g h : H)
    (w : Matrix C B ℚ) (middle : B → X) (target' : C → X)
    (hbuf : ∀ b a, buf a → u b a ≠ 0 → bufB b) :
    HSFormal.graphPropOn buf (g * h) (w * u) source target' ≤
      HSFormal.graphPropOn buf h u source middle + HSFormal.graphPropOn bufB g w middle target' :=
  graphPropOn_le_iff.mpr fun c a ha hca ↦ by
    obtain ⟨b, hw, hu⟩ := matrix_mul_entry_nonzero_witness u w c a hca
    calc edist (target' c) ((g * h) • source a)
        ≤ edist (target' c) (g • middle b) + edist (g • middle b) ((g * h) • source a) :=
          edist_triangle _ _ _
      _ = edist (target' c) (g • middle b) + edist (middle b) (h • source a) := by
          rw [← smul_smul, edist_smul_left]
      _ ≤ _ := by
          rw [add_comm]
          exact add_le_add (graphPropOn_le_iff.mp le_rfl b a ha hu)
            (graphPropOn_le_iff.mp le_rfl c b (hbuf b a ha hu) hw)

end PropOn

section Seq

variable {H X : Type*} [Group H] [MulAction H X] [PseudoEMetricSpace X]
  {α β γ : ℕ → Type*} {J J' : ℕ → Type*}

protected def PropTendstoOn (buf : ∀ i, α i → Prop) (u : ∀ i, Matrix (β i) (α i) ℚ) (a : ∀ i, α i → X)
    (b : ∀ i, β i → X) : Prop :=
  Tendsto (fun i ↦ propOn (buf i) (u i) (a i) (b i)) atTop (𝓝 0)

protected def graphErr (buf : ∀ i, α i → Prop) (θ : ∀ i, J i → H) (u : ∀ i, J i → Matrix (β i) (α i) ℚ)
    (a : ∀ i, α i → X) (b : ∀ i, β i → X) (i : ℕ) : ℝ≥0∞ :=
  ⨆ j, HSFormal.graphPropOn (buf i) (θ i j) (u i j) (a i) (b i)

protected def GraphTendsto (buf : ∀ i, α i → Prop) (θ : ∀ i, J i → H)
    (u : ∀ i, J i → Matrix (β i) (α i) ℚ) (a : ∀ i, α i → X) (b : ∀ i, β i → X) : Prop :=
  Tendsto (HSFormal.graphErr buf θ u a b) atTop (𝓝 0)

variable {buf buf' : ∀ i, α i → Prop} {θ θ' : ∀ i, J i → H}
  {u u' : ∀ i, J i → Matrix (β i) (α i) ℚ} {a : ∀ i, α i → X} {b : ∀ i, β i → X}
  {c : ∀ i, γ i → X}

theorem graphPropOn_le_graphErr (i : ℕ) (j : J i) :
    HSFormal.graphPropOn (buf i) (θ i j) (u i j) (a i) (b i) ≤ HSFormal.graphErr buf θ u a b i :=
  le_iSup (fun j ↦ HSFormal.graphPropOn (buf i) (θ i j) (u i j) (a i) (b i)) j

theorem graphErr_le_iff {i : ℕ} {r : ℝ≥0∞} :
    HSFormal.graphErr buf θ u a b i ≤ r ↔
      ∀ j y x, buf i x → u i j y x ≠ 0 → edist (b i y) (θ i j • a i x) ≤ r := by
  simp only [HSFormal.graphErr, iSup_le_iff, graphPropOn_le_iff]

namespace GraphTendsto

theorem of_le {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, ∀ j y x, buf i x → u i j y x ≠ 0 → edist (b i y) (θ i j • a i x) ≤ e i) :
    HSFormal.GraphTendsto buf θ u a b :=
  tendsto_zero_of_eventually_le he (h.mono fun _ ↦ graphErr_le_iff.mpr)

theorem mono_buf (hu : HSFormal.GraphTendsto buf θ u a b) (h : ∀ᶠ i in atTop, ∀ x, buf' i x → buf i x) :
    HSFormal.GraphTendsto buf' θ u a b :=
  tendsto_zero_of_eventually_le hu <| h.mono fun _ hi ↦ iSup_mono fun _ ↦ propOn_mono hi

theorem reindex (hu : HSFormal.GraphTendsto buf θ u a b) (e : ∀ i, J' i → J i) :
    HSFormal.GraphTendsto buf (fun i j ↦ θ i (e i j)) (fun i j ↦ u i (e i j)) a b :=
  tendsto_zero_of_le hu fun i ↦ iSup_le fun j ↦ graphPropOn_le_graphErr (θ := θ) (u := u) i (e i j)

theorem add (hu : HSFormal.GraphTendsto buf θ u a b) (hu' : HSFormal.GraphTendsto buf θ u' a b) :
    HSFormal.GraphTendsto buf θ (fun i j ↦ u i j + u' i j) a b :=
  tendsto_zero_of_le (by simpa using hu.max hu') fun i ↦ iSup_le fun j ↦
    propOn_add_le.trans (max_le_max (graphPropOn_le_graphErr i j) (graphPropOn_le_graphErr i j))

theorem smul (k : ∀ i, J i → ℚ) (hu : HSFormal.GraphTendsto buf θ u a b) :
    HSFormal.GraphTendsto buf θ (fun i j ↦ k i j • u i j) a b :=
  tendsto_zero_of_le hu fun i ↦ iSup_le fun j ↦
    (propOn_smul_le _).trans (graphPropOn_le_graphErr i j)

theorem neg (hu : HSFormal.GraphTendsto buf θ u a b) : HSFormal.GraphTendsto buf θ (fun i j ↦ -u i j) a b := by
  have : HSFormal.graphErr buf θ (fun i j ↦ -u i j) a b = HSFormal.graphErr buf θ u a b :=
    funext fun _ ↦ by simp [HSFormal.graphErr, HSFormal.graphPropOn]
  rwa [HSFormal.GraphTendsto, this]

theorem sub (hu : HSFormal.GraphTendsto buf θ u a b) (hu' : HSFormal.GraphTendsto buf θ u' a b) :
    HSFormal.GraphTendsto buf θ (fun i j ↦ u i j - u' i j) a b := by
  simpa [sub_eq_add_neg] using hu.add hu'.neg

theorem zero : HSFormal.GraphTendsto buf θ (fun _ _ ↦ (0 : Matrix (β _) (α _) ℚ)) a b :=
  tendsto_zero_of_forall_eq_zero fun _ ↦ le_antisymm (iSup_le fun _ ↦ by simp [HSFormal.graphPropOn]) bot_le

theorem congr (hu : HSFormal.GraphTendsto buf θ u a b) (hθ : θ = θ') (hu' : u = u') :
    HSFormal.GraphTendsto buf θ' u' a b := hθ ▸ hu' ▸ hu

theorem restrict {α' β' : ℕ → Type*} (hu : HSFormal.GraphTendsto buf θ u a b) (f : ∀ i, α' i → α i)
    (g : ∀ i, β' i → β i) (hf : ∀ᶠ i in atTop, ∀ x, buf i (f i x)) :
    HSFormal.GraphTendsto (fun _ _ ↦ True) θ (fun i j ↦ (u i j).submatrix (g i) (f i))
      (fun i ↦ a i ∘ f i) (fun i ↦ b i ∘ g i) :=
  tendsto_zero_of_eventually_le hu <| hf.mono fun i hi ↦ iSup_le fun j ↦ by
    rw [graphPropOn_true]
    exact (graphProp_submatrix_le_graphPropOn (f i) (g i) hi _).trans
      (graphPropOn_le_graphErr i j)

variable [IsIsometricSMul H X] [∀ i, Fintype (β i)]

theorem prodMul {bufB : ∀ i, β i → Prop} {θ' : ∀ i, J' i → H}
    {v : ∀ i, J' i → Matrix (γ i) (β i) ℚ} (hu : HSFormal.GraphTendsto buf θ u a b)
    (hv : HSFormal.GraphTendsto bufB θ' v b c)
    (hbuf : ∀ᶠ i in atTop, ∀ j y x, buf i x → u i j y x ≠ 0 → bufB i y) :
    HSFormal.GraphTendsto (J := fun i ↦ J i × J' i) buf (fun i p ↦ θ' i p.2 * θ i p.1)
      (fun i p ↦ v i p.2 * u i p.1) a c :=
  tendsto_zero_of_eventually_le (by simpa using Filter.Tendsto.add hu hv) <| hbuf.mono fun i hi ↦
    iSup_le fun p ↦ (graphPropOn_mul_le _ _ _ (b i) _ (hi p.1)).trans
      (add_le_add (graphPropOn_le_graphErr i p.1) (graphPropOn_le_graphErr i p.2))

theorem mul {bufB : ∀ i, β i → Prop} {v : ∀ i, J i → Matrix (γ i) (β i) ℚ}
    (hu : HSFormal.GraphTendsto buf θ u a b) (hv : HSFormal.GraphTendsto bufB θ' v b c)
    (hbuf : ∀ᶠ i in atTop, ∀ j y x, buf i x → u i j y x ≠ 0 → bufB i y) :
    HSFormal.GraphTendsto buf (fun i j ↦ θ' i j * θ i j) (fun i j ↦ v i j * u i j) a c :=
  tendsto_zero_of_le (hu.prodMul hv hbuf) fun _ ↦ iSup_le fun j ↦
    le_iSup_of_le (j, j) le_rfl

omit [∀ i, Fintype (β i)] in

theorem transpose (hu : HSFormal.GraphTendsto (fun _ _ ↦ True) θ u a b) :
    HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ (θ i j)⁻¹) (fun i j ↦ (u i j)ᵀ) b a := by
  have : HSFormal.graphErr (fun _ _ ↦ True) (fun i j ↦ (θ i j)⁻¹) (fun i j ↦ (u i j)ᵀ) b a =
      HSFormal.graphErr (fun _ _ ↦ True) θ u a b :=
    funext fun _ ↦ by simp [HSFormal.graphErr]
  rwa [HSFormal.GraphTendsto, this]

end GraphTendsto

namespace PropTendstoOn

variable {w : ∀ i, Matrix (β i) (α i) ℚ}

theorem mono_buf (hw : HSFormal.PropTendstoOn buf w a b) (h : ∀ᶠ i in atTop, ∀ x, buf' i x → buf i x) :
    HSFormal.PropTendstoOn buf' w a b :=
  tendsto_zero_of_eventually_le hw <| h.mono fun _ hi ↦ propOn_mono hi

theorem graphTendsto (hw : HSFormal.PropTendstoOn buf w a b) :
    HSFormal.GraphTendsto (J := J) buf (fun _ _ ↦ (1 : H)) (fun i _ ↦ w i) a b :=
  tendsto_zero_of_le hw fun _ ↦ iSup_le fun _ ↦ graphPropOn_one.le

theorem restrict {α' β' : ℕ → Type*} (hw : HSFormal.PropTendstoOn buf w a b) (f : ∀ i, α' i → α i)
    (g : ∀ i, β' i → β i) (hf : ∀ᶠ i in atTop, ∀ x, buf i (f i x)) :
    Tendsto (fun i ↦ HSFormal.prop ((w i).submatrix (g i) (f i)) (a i ∘ f i) (b i ∘ g i)) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le hw <| hf.mono fun _ hi ↦ prop_submatrix_le_propOn _ _ hi

end PropTendstoOn

namespace GraphTendsto

variable [IsIsometricSMul H X] [∀ i, Fintype (β i)]

theorem mul_left {bufB : ∀ i, β i → Prop} {w : ∀ i, Matrix (γ i) (β i) ℚ}
    (hw : HSFormal.PropTendstoOn bufB w b c) (hu : HSFormal.GraphTendsto buf θ u a b)
    (hbuf : ∀ᶠ i in atTop, ∀ j y x, buf i x → u i j y x ≠ 0 → bufB i y) :
    HSFormal.GraphTendsto buf θ (fun i j ↦ w i * u i j) a c := by
  simpa using hu.mul (hw.graphTendsto (H := H)) hbuf

omit [∀ i, Fintype (β i)] in

theorem mul_right {w : ∀ i, Matrix (α i) (γ i) ℚ} [∀ i, Fintype (α i)] {bufC : ∀ i, γ i → Prop}
    {d : ∀ i, γ i → X} (hw : HSFormal.PropTendstoOn bufC w d a) (hu : HSFormal.GraphTendsto buf θ u a b)
    (hbuf : ∀ᶠ i in atTop, ∀ x z, bufC i z → w i x z ≠ 0 → buf i x) :
    HSFormal.GraphTendsto bufC θ (fun i j ↦ u i j * w i) d b := by
  simpa using (hw.graphTendsto (J := J) (H := H)).mul hu (hbuf.mono fun _ hi _ ↦ hi)

end GraphTendsto

end Seq

namespace AsymptoticObject

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] {π : ∀ i, G i →* H}
  {X : Type*} [MulAction H X] [PseudoEMetricSpace X] {M N : HSFormal.AsymptoticObject π X}
  {J : ℕ → Type*} {τ : ∀ i, J i → G i}

theorem hasGraphType_iff_graphTendsto {a : AsymptoticObject.GraphFamily J M N} :
    AsymptoticObject.HasGraphType τ a ↔
      HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) a M.label N.label := by
  have : AsymptoticObject.graphPropSeq τ a = HSFormal.graphErr (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) a M.label N.label :=
    funext fun _ ↦ by simp [AsymptoticObject.graphPropSeq, HSFormal.graphErr]
  rw [AsymptoticObject.HasGraphType, HSFormal.GraphTendsto, this]

end AsymptoticObject

section Mod

variable {V W : Type*} [Category V] [Category W] [Preadditive V] [Preadditive W] (F : V ⥤ W)
  [F.Additive] {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex V c}

private def chainMapOfMod (f : ∀ i, K.X i ⟶ L.X i)
    (hf : ∀ i j, c.Rel i j → F.map (f i ≫ L.d i j) = F.map (K.d i j ≫ f j)) :
    (F.mapHomologicalComplex c).obj K ⟶ (F.mapHomologicalComplex c).obj L where
  f i := F.map (f i)
  comm' i j hij := by
    change F.map (f i) ≫ F.map (L.d i j) = F.map (K.d i j) ≫ F.map (f j)
    rw [← F.map_comp, ← F.map_comp]
    exact hf i j hij

@[simp] lemma chainMapOfMod_f.{_lu0, _lu1, _lu2, _lu3, _lu4} : ∀ {V : Type _lu0} {W : Type _lu1} [CategoryTheory.Category.{_lu3, _lu0} V] [CategoryTheory.Category.{_lu4, _lu1} W] [CategoryTheory.Preadditive.{_lu3, _lu0} V] [CategoryTheory.Preadditive.{_lu4, _lu1} W] (F : CategoryTheory.Functor.{_lu3, _lu4, _lu0, _lu1} V W) [CategoryTheory.Functor.Additive.{_lu3, _lu0, _lu4, _lu1} F] {ι : Type _lu2} {c : ComplexShape.{_lu2} ι} {K L : HomologicalComplex.{_lu3, _lu0, _lu2} V c} (f : (i : ι) → Quiver.Hom.{_lu3, _lu0} (HomologicalComplex.X.{_lu3, _lu0, _lu2} K i) (HomologicalComplex.X.{_lu3, _lu0, _lu2} L i)) (hf : ∀ (i j : ι), ComplexShape.Rel.{_lu2} c i j → Eq.{_lu4 + 1} (CategoryTheory.Functor.map.{_lu3, _lu4, _lu0, _lu1} F (CategoryTheory.CategoryStruct.comp.{_lu3, _lu0} (f i) (HomologicalComplex.d.{_lu3, _lu0, _lu2} L i j))) (CategoryTheory.Functor.map.{_lu3, _lu4, _lu0, _lu1} F (CategoryTheory.CategoryStruct.comp.{_lu3, _lu0} (HomologicalComplex.d.{_lu3, _lu0, _lu2} K i j) (f j)))) (i : ι), Eq.{_lu4 + 1} (HomologicalComplex.Hom.f.{_lu4, _lu1, _lu2} (HSFormal.chainMapOfMod.{_lu0, _lu1, _lu2, _lu3, _lu4} F f hf) i) (CategoryTheory.Functor.map.{_lu3, _lu4, _lu0, _lu1} F (f i)) := by intros; rfl
private def homotopyOfMod {f g : ∀ i, K.X i ⟶ L.X i} (hf hg) (h : ∀ i j, K.X i ⟶ L.X j)
    (hzero : ∀ i j, ¬c.Rel j i → h i j = 0)
    (hcomm : ∀ i, F.map (f i) = F.map (dNext i h + prevD i h + g i)) :
    Homotopy (chainMapOfMod F f hf) (chainMapOfMod F g hg) where
  hom i j := F.map (h i j)
  zero i j hij := by change F.map (h i j) = 0; rw [hzero i j hij, F.map_zero]
  comm i := by
    have H := hcomm i
    change F.map (f i) =
      F.map (K.d i (c.next i) ≫ h (c.next i) i + h i (c.prev i) ≫ L.d (c.prev i) i + g i) at H
    change F.map (f i) =
      F.map (K.d i (c.next i)) ≫ F.map (h (c.next i) i) +
      F.map (h i (c.prev i)) ≫ F.map (L.d (c.prev i) i) + F.map (g i)
    rw [H, F.map_add, F.map_add, F.map_comp, F.map_comp]

@[simp] lemma homotopyOfMod_hom.{_lu0, _lu1, _lu2, _lu3, _lu4} : ∀ {V : Type _lu0} {W : Type _lu1} [CategoryTheory.Category.{_lu3, _lu0} V] [CategoryTheory.Category.{_lu4, _lu1} W] [CategoryTheory.Preadditive.{_lu3, _lu0} V] [CategoryTheory.Preadditive.{_lu4, _lu1} W] (F : CategoryTheory.Functor.{_lu3, _lu4, _lu0, _lu1} V W) [CategoryTheory.Functor.Additive.{_lu3, _lu0, _lu4, _lu1} F] {ι : Type _lu2} {c : ComplexShape.{_lu2} ι} {K L : HomologicalComplex.{_lu3, _lu0, _lu2} V c} {f g : (i : ι) → Quiver.Hom.{_lu3, _lu0} (HomologicalComplex.X.{_lu3, _lu0, _lu2} K i) (HomologicalComplex.X.{_lu3, _lu0, _lu2} L i)} (hf : ∀ (i j : ι), ComplexShape.Rel.{_lu2} c i j → Eq.{_lu4 + 1} (CategoryTheory.Functor.map.{_lu3, _lu4, _lu0, _lu1} F (CategoryTheory.CategoryStruct.comp.{_lu3, _lu0} (f i) (HomologicalComplex.d.{_lu3, _lu0, _lu2} L i j))) (CategoryTheory.Functor.map.{_lu3, _lu4, _lu0, _lu1} F (CategoryTheory.CategoryStruct.comp.{_lu3, _lu0} (HomologicalComplex.d.{_lu3, _lu0, _lu2} K i j) (f j)))) (hg : ∀ (i j : ι), ComplexShape.Rel.{_lu2} c i j → Eq.{_lu4 + 1} (CategoryTheory.Functor.map.{_lu3, _lu4, _lu0, _lu1} F (CategoryTheory.CategoryStruct.comp.{_lu3, _lu0} (g i) (HomologicalComplex.d.{_lu3, _lu0, _lu2} L i j))) (CategoryTheory.Functor.map.{_lu3, _lu4, _lu0, _lu1} F (CategoryTheory.CategoryStruct.comp.{_lu3, _lu0} (HomologicalComplex.d.{_lu3, _lu0, _lu2} K i j) (g j)))) (h : (i j : ι) → Quiver.Hom.{_lu3, _lu0} (HomologicalComplex.X.{_lu3, _lu0, _lu2} K i) (HomologicalComplex.X.{_lu3, _lu0, _lu2} L j)) (hzero : ∀ (i j : ι), ¬ComplexShape.Rel.{_lu2} c j i → Eq.{_lu3 + 1} (h i j) 0) (hcomm : ∀ (i : ι), Eq.{_lu4 + 1} (CategoryTheory.Functor.map.{_lu3, _lu4, _lu0, _lu1} F (f i)) (CategoryTheory.Functor.map.{_lu3, _lu4, _lu0, _lu1} F (HAdd.hAdd.{_lu3, _lu3, _lu3} (HAdd.hAdd.{_lu3, _lu3, _lu3} ((dNext.{_lu3, _lu0, _lu2} i) h) ((prevD.{_lu3, _lu0, _lu2} i) h)) (g i)))) (i j : ι), Eq.{_lu4 + 1} (Homotopy.hom.{_lu4, _lu1, _lu2} (HSFormal.homotopyOfMod.{_lu0, _lu1, _lu2, _lu3, _lu4} F hf hg h hzero hcomm) i j) (CategoryTheory.Functor.map.{_lu3, _lu4, _lu0, _lu1} F (h i j)) := by intros; rfl
theorem chainMapOfMod_comp {M : HomologicalComplex V c} {f : ∀ i, K.X i ⟶ L.X i}
    {g : ∀ i, L.X i ⟶ M.X i} (hf hg) (hfg) :
    chainMapOfMod F f hf ≫ chainMapOfMod F g hg = chainMapOfMod F (fun i ↦ f i ≫ g i) hfg := by
  ext i; change F.map (f i) ≫ F.map (g i) = F.map (f i ≫ g i); rw [F.map_comp]

theorem chainMapOfMod_add {f g : ∀ i, K.X i ⟶ L.X i} (hf hg) (hfg) :
    chainMapOfMod F f hf + chainMapOfMod F g hg = chainMapOfMod F (fun i ↦ f i + g i) hfg := by
  ext i; change F.map (f i) + F.map (g i) = F.map (f i + g i); rw [F.map_add]

theorem chainMapOfMod_ext {f g : ∀ i, K.X i ⟶ L.X i} (hf hg) (h : ∀ i, F.map (f i) = F.map (g i)) :
    chainMapOfMod F f hf = chainMapOfMod F g hg := by
  ext i; exact h i

theorem chainMapOfMod_hom (φ : K ⟶ L) (hf) :
    chainMapOfMod F φ.f hf = (F.mapHomologicalComplex c).map φ := rfl

end Mod

namespace AsymptoticObject

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] (π : ∀ i, G i →* H)
  {X : Type*} [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] (Z : Set X)

protected abbrev extFunctor : HSFormal.AsymptoticObject π X ⥤ HSFormal.ExteriorCategory π Z :=
  HSFormal.AsymptoticCategory.functor ⋙ HSFormal.ExteriorCategory.functor

variable {π Z}

theorem extFunctor_map_eq_iff {M N : HSFormal.AsymptoticObject π X} (f g : M ⟶ N) :
    (AsymptoticObject.extFunctor π Z).map f = (AsymptoticObject.extFunctor π Z).map g ↔
      HSFormal.AsymptoticCategory.InIdeal Z (HSFormal.AsymptoticCategory.functor.map (f - g)) := by
  rw [Functor.comp_map, Functor.comp_map, HSFormal.ExteriorCategory.functor_map_eq_iff, Functor.map_sub]

theorem extFunctor_map_eq_zero_iff {M N : HSFormal.AsymptoticObject π X} (f : M ⟶ N) :
    (AsymptoticObject.extFunctor π Z).map f = 0 ↔
      HSFormal.AsymptoticCategory.InIdeal Z (HSFormal.AsymptoticCategory.functor.map f) := by
  rw [← (AsymptoticObject.extFunctor π Z).map_zero, extFunctor_map_eq_iff, sub_zero]

end AsymptoticObject

end HSFormal

namespace HSFormal.Cubical

open Filter Matrix CategoryTheory HSFormal.AsymptoticObject
open scoped ENNReal Topology Pointwise

namespace BasedComplex

section Block

variable {C D E : Cubical.BasedComplex}

protected def blockMat (u : Matrix D.X C.X ℚ) (r r' : ℤ) :
    Matrix (Fin (Fintype.card (BasedComplex.Cells D r'))) (Fin (Fintype.card (BasedComplex.Cells C r))) ℚ :=
  u.submatrix (fun k ↦ ((BasedComplex.cellEquiv D r').symm k).1) (fun k ↦ ((BasedComplex.cellEquiv C r).symm k).1)

theorem blockMat_mul (u : Matrix D.X C.X ℚ) (v : Matrix E.X D.X ℚ) {r r' r'' : ℤ}
    (h : ∀ κ σ, u κ σ ≠ 0 → (C.deg σ : ℤ) = r → (D.deg κ : ℤ) = r') :
    BasedComplex.blockMat (v * u) r r'' = BasedComplex.blockMat v r' r'' * BasedComplex.blockMat u r r' := by
  ext k'' k
  simp only [BasedComplex.blockMat, submatrix_apply, mul_apply]
  exact (sum_cells _ _ (fun κ ↦ v _ κ * u κ _) fun κ hκ ↦
    h κ _ (right_ne_zero_of_mul hκ) ((BasedComplex.cellEquiv C r).symm k).2).symm

theorem blockMat_one (r : ℤ) : BasedComplex.blockMat (1 : Matrix C.X C.X ℚ) r r = 1 := by
  ext k' k
  simp only [BasedComplex.blockMat, submatrix_apply, one_apply, Subtype.val_inj, Equiv.apply_eq_iff_eq]

theorem blockMat_eq_zero {u : Matrix D.X C.X ℚ} {r r' : ℤ}
    (h : ∀ κ σ, (C.deg σ : ℤ) = r → (D.deg κ : ℤ) = r' → u κ σ = 0) : BasedComplex.blockMat u r r' = 0 := by
  ext k' k
  exact h _ _ ((BasedComplex.cellEquiv C r).symm k).2 ((BasedComplex.cellEquiv D r').symm k').2

theorem blockMat_transpose (u : Matrix D.X C.X ℚ) (r r' : ℤ) :
    BasedComplex.blockMat uᵀ r' r = (BasedComplex.blockMat u r r')ᵀ := rfl

end Block

namespace ControlledSeq

variable {X : Type*} [PseudoEMetricSpace X] {A B B' : BasedComplex.ControlledSeq X}

theorem _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Cubical.BasedComplex.PropTendsto.on {C D : ℕ → Cubical.BasedComplex}
    {u : ∀ i, Matrix (D i).X (C i).X ℚ} {a : ∀ i, (C i).X → X} {b : ∀ i, (D i).X → X}
    (hu : BasedComplex.PropTendsto u a b) (buf : ∀ i, (C i).X → Prop) : HSFormal.PropTendstoOn buf u a b :=
  tendsto_zero_of_le hu fun _ ↦ propOn_le_prop

section GraphHom

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] (π : ∀ i, G i →* H)
  [MulAction H X] [IsIsometricSMul H X] [∀ i, Fintype (G i)] {J J' : ℕ → Type*}
  [∀ i, Fintype (J i)] [∀ i, Fintype (J' i)] {τ τ' : ∀ i, J i → G i}

protected def gblock (u : ∀ i, J i → Matrix (B.C i).X (A.C i).X ℚ) (r r' : ℤ) :
    AsymptoticObject.GraphFamily J (A.obj π r) (B.obj π r') :=
  fun i j ↦ BasedComplex.blockMat (u i j) r r'

omit [IsIsometricSMul H X] [∀ i, Fintype (G i)] [∀ i, Fintype (J i)] in
theorem hasGraphType_gblock {u : ∀ i, J i → Matrix (B.C i).X (A.C i).X ℚ}
    (hu : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) u A.label B.label) (r r' : ℤ) :
    AsymptoticObject.HasGraphType τ (ControlledSeq.gblock π u r r') :=
  hasGraphType_iff_graphTendsto.mpr <| hu.restrict _ _ (Eventually.of_forall fun _ _ ↦ trivial)

private def graphHom (τ : ∀ i, J i → G i) (u : ∀ i, J i → Matrix (B.C i).X (A.C i).X ℚ)
    (hu : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) u A.label B.label) (r r' : ℤ) :
    A.obj π r ⟶ B.obj π r' :=
  AsymptoticObject.graphSum τ (ControlledSeq.gblock π u r r') (hasGraphType_gblock π hu r r')

variable {π} {u u' : ∀ i, J i → Matrix (B.C i).X (A.C i).X ℚ}

theorem graphHom_val (hu) (r r' : ℤ) (i : ℕ) :
    (graphHom π τ u hu r r').1 i = ∑ j, HSFormal.sheet (τ i j) (BasedComplex.blockMat (u i j) r r') := rfl

theorem graphHom_eq_of_blockMat {r r' : ℤ} (hu hu')
    (h : ∀ i j, BasedComplex.blockMat (u i j) r r' = BasedComplex.blockMat (u' i j) r r') :
    graphHom π τ u hu r r' = graphHom π τ u' hu' r r' :=
  hom_ext fun i ↦ by simp only [graphHom_val, h]

theorem graphHom_congr (hτ : τ = τ') (hu' : u = u') (hu h') (r r' : ℤ) :
    graphHom π τ u hu r r' = graphHom π τ' u' h' r r' := by
  subst hτ hu'; rfl

theorem graphHom_eq_zero (hu) {r r' : ℤ}
    (h : ∀ i j κ σ, (A.C i).deg σ = r → (B.C i).deg κ = r' → u i j κ σ = 0) :
    graphHom π τ u hu r r' = 0 :=
  hom_ext fun i ↦ by
    simp [graphHom_val, blockMat_eq_zero (h i _)]

theorem hom_eq_graphHom (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu : BasedComplex.PropTendsto u A.label B.label)
    (r r' : ℤ) :
    ControlledSeq.hom π u hu r r' = graphHom π (J := fun _ ↦ Unit) (fun _ _ ↦ 1) (fun i _ ↦ u i)
      (by simpa using (hu.on (fun _ _ ↦ True)).graphTendsto (H := H)) r r' :=
  hom_ext fun i ↦ by simp [graphHom_val, hom_val]; rfl

theorem graphHom_add (hu hu') (r r' : ℤ) :
    graphHom π τ u hu r r' + graphHom π τ u' hu' r r' =
      graphHom π τ (fun i j ↦ u i j + u' i j) (hu.add hu') r r' :=
  graphSum_add _ _

theorem graphHom_sub (hu hu') (r r' : ℤ) :
    graphHom π τ u hu r r' - graphHom π τ u' hu' r r' =
      graphHom π τ (fun i j ↦ u i j - u' i j) (hu.sub hu') r r' :=
  graphSum_sub _ _

theorem graphHom_neg (hu) (r r' : ℤ) :
    -graphHom π τ u hu r r' = graphHom π τ (fun i j ↦ -u i j) hu.neg r r' :=
  hom_ext fun i ↦ by simp [graphHom_val, sheet_neg, BasedComplex.blockMat, submatrix_neg]

theorem graphHom_smul (c : ℚ) (hu) (r r' : ℤ) :
    c • graphHom π τ u hu r r' = graphHom π τ (fun i j ↦ c • u i j) (hu.smul fun _ _ ↦ c) r r' :=
  graphSum_smul _ _

theorem hom_comp_graphHom (w : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hw)
    {v : ∀ i, J i → Matrix (B'.C i).X (B.C i).X ℚ} (hv) {r r' r'' : ℤ}
    (h : ∀ i κ σ, w i κ σ ≠ 0 → (A.C i).deg σ = r → (B.C i).deg κ = r') :
    ControlledSeq.hom π w hw r r' ≫ graphHom π τ v hv r' r'' =
      graphHom π τ (fun i j ↦ v i j * w i)
        (hv.mul_right (hw.on _) (Eventually.of_forall fun _ _ _ _ _ ↦ trivial)) r r'' :=
  hom_ext fun i ↦ by
    rw [comp_val, graphHom_val, graphHom_val, hom_val, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sheet_mul, mul_one, blockMat_mul _ _ (h i)]
    rfl

theorem graphHom_comp_hom (hu) (w : ∀ i, Matrix (B'.C i).X (B.C i).X ℚ) (hw) {r r' r'' : ℤ}
    (h : ∀ i j κ σ, u i j κ σ ≠ 0 → (A.C i).deg σ = r → (B.C i).deg κ = r') :
    graphHom π τ u hu r r' ≫ ControlledSeq.hom π w hw r' r'' =
      graphHom π τ (fun i j ↦ w i * u i j)
        (hu.mul_left (hw.on _) (Eventually.of_forall fun _ _ _ _ _ _ ↦ trivial)) r r'' :=
  hom_ext fun i ↦ by
    rw [comp_val, graphHom_val, graphHom_val, hom_val, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sheet_mul, one_mul, blockMat_mul _ _ (h i j)]
    rfl

theorem graphHom_comp (hu) {τ' : ∀ i, J' i → G i} {v : ∀ i, J' i → Matrix (B'.C i).X (B.C i).X ℚ}
    (hv) {r r' r'' : ℤ} (h : ∀ i j κ σ, u i j κ σ ≠ 0 → (A.C i).deg σ = r → (B.C i).deg κ = r') :
    graphHom π τ u hu r r' ≫ graphHom π τ' v hv r' r'' =
      graphHom π (J := fun i ↦ J i × J' i) (fun i p ↦ τ' i p.2 * τ i p.1)
        (fun i p ↦ v i p.2 * u i p.1)
        (by simpa using hu.prodMul hv (Eventually.of_forall fun _ _ _ _ _ _ ↦ trivial)) r r'' := by
  rw [graphHom, graphHom, graphSum_comp]
  refine hom_ext fun i ↦ ?_
  rw [graphSum_val, graphHom_val]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [blockMat_mul _ _ (h i p.1)]
  rfl

theorem transpose_graphHom (hu) (r r' : ℤ) :
    HSFormal.AsymptoticObject.transpose (graphHom π τ u hu r r') =
      graphHom π (fun i j ↦ (τ i j)⁻¹) (fun i j ↦ (u i j)ᵀ) (by simpa using hu.transpose) r' r :=
  transpose_graphSum _

end GraphHom

section Families

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] (π : ∀ i, G i →* H)
  [MulAction H X] {J J' : ℕ → Type*} {τ : ∀ i, J i → G i}

private structure GraphHom (τ : ∀ i, J i → G i) (A B : BasedComplex.ControlledSeq X) where
  f : ∀ i, J i → Cubical.BasedComplex.Hom (A.C i) (B.C i)
  tendsto : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) (fun i j ↦ (f i j).f)
    A.label B.label

private structure GraphHtpy (F F' : GraphHom π τ A B) where
  h : ∀ i j, Cubical.BasedComplex.Htpy (F.f i j) (F'.f i j)
  tendsto : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) (fun i j ↦ (h i j).h)
    A.label B.label

namespace GraphHom

variable {π}

private def ofHom (F : ControlledSeq.Hom A B) : GraphHom π (J := J) (fun _ _ ↦ 1) A B :=
  ⟨fun i _ ↦ F.f i, by simpa using (F.tendsto.on fun _ _ ↦ True).graphTendsto (J := J) (H := H)⟩

protected def add (F F' : GraphHom π τ A B) : GraphHom π τ A B :=
  ⟨fun i j ↦ (F.f i j).add (F'.f i j), F.tendsto.add F'.tendsto⟩

protected def smul (c : ∀ i, J i → ℚ) (F : GraphHom π τ A B) : GraphHom π τ A B :=
  ⟨fun i j ↦ (F.f i j).smul (c i j), F.tendsto.smul c⟩

protected def reindex (F : GraphHom π τ A B) (e : ∀ i, J' i → J i) :
    GraphHom π (fun i j ↦ τ i (e i j)) A B :=
  ⟨fun i j ↦ F.f i (e i j), F.tendsto.reindex e⟩

protected def comp [IsIsometricSMul H X] {τ' : ∀ i, J' i → G i} (F' : GraphHom π τ' B B')
    (F : GraphHom π τ A B) :
    GraphHom π (J := fun i ↦ J i × J' i) (fun i p ↦ τ' i p.2 * τ i p.1) A B' :=
  ⟨fun i p ↦ (F'.f i p.2).comp (F.f i p.1), by
    simpa using F.tendsto.prodMul F'.tendsto (Eventually.of_forall fun _ _ _ _ _ _ ↦ trivial)⟩

variable [IsIsometricSMul H X] [∀ i, Fintype (G i)] [∀ i, Fintype (J i)] [∀ i, Fintype (J' i)]

variable (π) in

protected def toComplex (F : GraphHom π τ A B) : A.toComplex π ⟶ B.toComplex π where
  f r := graphHom π τ (fun i j ↦ (F.f i j).f) F.tendsto r r
  comm' r r' (h : r' + 1 = r) := by
    change graphHom π τ _ F.tendsto r r ≫ ControlledSeq.hom π (fun i ↦ (B.C i).d) B.tendsto_d r r' =
      ControlledSeq.hom π (fun i ↦ (A.C i).d) A.tendsto_d r r' ≫ graphHom π τ _ F.tendsto r' r'
    rw [graphHom_comp_hom _ _ _ fun i j κ σ hne hσ ↦ by have := (F.f i j).deg0 κ σ hne; omega,
      hom_comp_graphHom _ _ _ fun i κ σ hne hσ ↦ by have := (A.C i).d_deg κ σ hne; omega]
    exact graphHom_congr rfl (funext₂ fun i j ↦ (F.f i j).comm) _ _ _ _

theorem toComplex_f (F : GraphHom π τ A B) (r : ℤ) :
    (F.toComplex π).f r = graphHom π τ (fun i j ↦ (F.f i j).f) F.tendsto r r := rfl

theorem toComplex_ofHom (F : ControlledSeq.Hom A B) :
    (ofHom (J := fun _ ↦ Unit) F).toComplex π = F.toComplex π := by
  ext r; exact (hom_eq_graphHom _ F.tendsto _ _).symm

theorem toComplex_add (F F' : GraphHom π τ A B) :
    (F.add F').toComplex π = F.toComplex π + F'.toComplex π := by
  ext r
  rw [HomologicalComplex.add_f_apply]
  exact (graphHom_add F.tendsto F'.tendsto _ _).symm

theorem toComplex_smul (c : ℚ) (F : GraphHom π τ A B) :
    (F.smul fun _ _ ↦ c).toComplex π = c • F.toComplex π := by
  ext r
  rw [HomologicalComplex.smul_f_apply]
  exact (graphHom_smul _ F.tendsto _ _).symm

theorem toComplex_comp {τ' : ∀ i, J' i → G i} (F' : GraphHom π τ' B B') (F : GraphHom π τ A B) :
    (F'.comp F).toComplex π = F.toComplex π ≫ F'.toComplex π := by
  ext r
  rw [HomologicalComplex.comp_f]
  exact (graphHom_comp F.tendsto F'.tendsto fun i j κ σ hne hσ ↦ by
    have := (F.f i j).deg0 κ σ hne; omega).symm

end GraphHom

variable [IsIsometricSMul H X] [∀ i, Fintype (G i)] [∀ i, Fintype (J i)]

variable {π} in

protected def GraphHtpy.toHomotopy {F F' : GraphHom π τ A B} (K : GraphHtpy π F F') :
    Homotopy (F.toComplex π) (F'.toComplex π) where
  hom r r' := graphHom π τ (fun i j ↦ (K.h i j).h) K.tendsto r r'
  zero r r' h := graphHom_eq_zero _ fun i j κ σ hσ hκ ↦ by_contra fun hne ↦ h (by
    have := (K.h i j).deg1 κ σ hne; change r + 1 = r'; omega)
  comm r := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp)]
    change graphHom π τ _ F.tendsto r r =
      ControlledSeq.hom π (fun i ↦ (A.C i).d) A.tendsto_d r (r - 1) ≫ graphHom π τ _ K.tendsto (r - 1) r +
        graphHom π τ _ K.tendsto r (r + 1) ≫ ControlledSeq.hom π (fun i ↦ (B.C i).d) B.tendsto_d (r + 1) r +
          graphHom π τ _ F'.tendsto r r
    rw [hom_comp_graphHom _ _ _ fun i κ σ hne hσ ↦ by have := (A.C i).d_deg κ σ hne; omega,
      graphHom_comp_hom _ _ _ fun i j κ σ hne hσ ↦ by have := (K.h i j).deg1 κ σ hne; omega,
      graphHom_add, graphHom_add]
    refine graphHom_congr rfl (funext₂ fun i j ↦ ?_) _ _ _ _
    have := (K.h i j).eq
    rw [sub_eq_iff_eq_add] at this
    rw [this]; abel

section Exterior

variable (Z : Set X) {u u' h : ∀ i, J i → Matrix (B.C i).X (A.C i).X ℚ}

protected abbrev extComplex (A : BasedComplex.ControlledSeq X) : ChainComplex (HSFormal.ExteriorCategory π Z) ℤ :=
  ((AsymptoticObject.extFunctor π Z).mapHomologicalComplex _).obj (A.toComplex π)

private def commFamily (u : ∀ i, J i → Matrix (B.C i).X (A.C i).X ℚ) :
    ∀ i, J i → Matrix (B.C i).X (A.C i).X ℚ :=
  fun i j ↦ (B.C i).d * u i j - u i j * (A.C i).d

private def htpyFamily (u u' h : ∀ i, J i → Matrix (B.C i).X (A.C i).X ℚ) :
    ∀ i, J i → Matrix (B.C i).X (A.C i).X ℚ :=
  fun i j ↦ u i j - u' i j - ((B.C i).d * h i j + h i j * (A.C i).d)

variable {π Z}

omit [∀ i, Fintype (G i)] [∀ i, Fintype (J i)] in
theorem graphTendsto_commFamily
    (hu : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) u A.label B.label) :
    HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) (commFamily u) A.label B.label :=
  (hu.mul_left (B.tendsto_d.on _) (Eventually.of_forall fun _ _ _ _ _ _ ↦ trivial)).sub
    (hu.mul_right (A.tendsto_d.on _) (Eventually.of_forall fun _ _ _ _ _ ↦ trivial))

omit [∀ i, Fintype (G i)] [∀ i, Fintype (J i)] in
theorem graphTendsto_htpyFamily
    (hu : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) u A.label B.label)
    (hu' : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) u' A.label B.label)
    (hh : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) h A.label B.label) :
    HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) (htpyFamily u u' h) A.label B.label :=
  (hu.sub hu').sub ((hh.mul_left (B.tendsto_d.on _)
    (Eventually.of_forall fun _ _ _ _ _ _ ↦ trivial)).add
      (hh.mul_right (A.tendsto_d.on _) (Eventually.of_forall fun _ _ _ _ _ ↦ trivial)))

variable (Z) in

private def graphChainMap (hu : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) u A.label B.label)
    (hdeg : ∀ i j, BasedComplex.HasDeg (A.C i) (B.C i) 0 (u i j))
    (hcomm : ∀ r, HSFormal.AsymptoticCategory.InIdeal Z (HSFormal.AsymptoticCategory.functor.map
      (graphHom π τ (commFamily u) (graphTendsto_commFamily hu) r (r - 1)))) :
    A.extComplex π Z ⟶ B.extComplex π Z :=
  chainMapOfMod (AsymptoticObject.extFunctor π Z) (fun r ↦ graphHom π τ u hu r r) fun r r' (hr : r' + 1 = r) ↦ by
    obtain rfl : r' = r - 1 := by omega
    rw [extFunctor_map_eq_iff]
    convert hcomm r using 2
    change graphHom π τ u hu r r ≫ ControlledSeq.hom π (fun i ↦ (B.C i).d) B.tendsto_d r (r - 1) -
      ControlledSeq.hom π (fun i ↦ (A.C i).d) A.tendsto_d r (r - 1) ≫ graphHom π τ u hu (r - 1) (r - 1) = _
    rw [graphHom_comp_hom _ _ _ fun i j κ σ hne hσ ↦ by have := hdeg i j κ σ hne; omega,
      hom_comp_graphHom _ _ _ fun i κ σ hne hσ ↦ by have := (A.C i).d_deg κ σ hne; omega,
      graphHom_sub]
    rfl

theorem graphChainMap_f (hu) (hdeg) (hcomm) (r : ℤ) :
    (graphChainMap (A := A) (B := B) Z hu hdeg hcomm).f r =
      (AsymptoticObject.extFunctor π Z).map (graphHom π τ u hu r r) := rfl

theorem GraphHom.map_toComplex (F : GraphHom π τ A B) (hcomm) :
    ((AsymptoticObject.extFunctor π Z).mapHomologicalComplex _).map (F.toComplex π) =
      graphChainMap Z F.tendsto (fun i j ↦ (F.f i j).deg0) hcomm := rfl

private def graphHomotopy (hu hu') (hdeg hdeg') (hcomm hcomm')
    (hh : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) h A.label B.label)
    (hhdeg : ∀ i j, BasedComplex.HasDeg (A.C i) (B.C i) 1 (h i j))
    (hres : ∀ r, HSFormal.AsymptoticCategory.InIdeal Z (HSFormal.AsymptoticCategory.functor.map
      (graphHom π τ (htpyFamily u u' h) (graphTendsto_htpyFamily hu hu' hh) r r))) :
    Homotopy (graphChainMap (A := A) (B := B) Z hu hdeg hcomm) (graphChainMap Z hu' hdeg' hcomm') :=
  homotopyOfMod _ _ _ (fun r r' ↦ graphHom π τ h hh r r')
    (fun r r' hr ↦ graphHom_eq_zero _ fun i j κ σ hσ hκ ↦ by_contra fun hne ↦ hr (by
      have := hhdeg i j κ σ hne; change r + 1 = r'; omega))
    fun r ↦ by
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp), extFunctor_map_eq_iff]
      convert hres r using 2
      change graphHom π τ u hu r r - (ControlledSeq.hom π (fun i ↦ (A.C i).d) A.tendsto_d r (r - 1) ≫
        graphHom π τ h hh (r - 1) r + graphHom π τ h hh r (r + 1) ≫
          ControlledSeq.hom π (fun i ↦ (B.C i).d) B.tendsto_d (r + 1) r + graphHom π τ u' hu' r r) = _
      rw [hom_comp_graphHom _ _ _ fun i κ σ hne hσ ↦ by have := (A.C i).d_deg κ σ hne; omega,
        graphHom_comp_hom _ _ _ fun i j κ σ hne hσ ↦ by have := hhdeg i j κ σ hne; omega,
        graphHom_add, graphHom_add, graphHom_sub]
      refine graphHom_congr rfl (funext₂ fun i j ↦ ?_) _ _ _ _
      simp only [htpyFamily]; abel

theorem inIdeal_graphHom (hZ : ∀ h : H, h • Z = Z) (hu) {e : ℕ → ℝ≥0∞}
    (he : Tendsto e atTop (𝓝 0)) (hend : ∀ i j κ σ, u i j κ σ ≠ 0 →
      Metric.infEDist (B.label i κ) Z ≤ e i ∧ Metric.infEDist (A.label i σ) Z ≤ e i)
    (r r' : ℤ) :
    HSFormal.AsymptoticCategory.InIdeal Z (HSFormal.AsymptoticCategory.functor.map (graphHom π τ u hu r r')) :=
  inIdeal_graphSum hZ _ he fun i j _ _ hne ↦ hend i j _ _ hne

theorem extFunctor_map_graphHom_eq_zero (hZ : ∀ h : H, h • Z = Z) (hu) {e : ℕ → ℝ≥0∞}
    (he : Tendsto e atTop (𝓝 0)) (hend : ∀ i j κ σ, u i j κ σ ≠ 0 →
      Metric.infEDist (B.label i κ) Z ≤ e i ∧ Metric.infEDist (A.label i σ) Z ≤ e i)
    (r r' : ℤ) : (AsymptoticObject.extFunctor π Z).map (graphHom π τ u hu r r') = 0 :=
  (extFunctor_map_eq_zero_iff _).mpr (inIdeal_graphHom hZ hu he hend r r')

end Exterior

end Families

end ControlledSeq

section Near

variable {α : Type*} [DecidableEq α] {P : α → Prop}

variable (P) in

protected def nearIncl : Matrix α {a // P a} ℚ := Matrix.of fun ρ σ ↦ if σ.1 = ρ then 1 else 0

variable (P) in

protected def nearProj : Matrix {a // P a} α ℚ := Matrix.of fun σ ρ ↦ if σ.1 = ρ then 1 else 0

theorem nearIncl_ne_zero {ρ : α} {σ : {a // P a}} (h : BasedComplex.nearIncl P ρ σ ≠ 0) : σ.1 = ρ := by
  by_contra h'; simp [BasedComplex.nearIncl, h'] at h

theorem nearProj_ne_zero {ρ : α} {σ : {a // P a}} (h : BasedComplex.nearProj P σ ρ ≠ 0) : σ.1 = ρ := by
  by_contra h'; simp [BasedComplex.nearProj, h'] at h

theorem nearProj_mul [Fintype α] {β : Type*} (u : Matrix α β ℚ) :
    BasedComplex.nearProj P * u = u.submatrix Subtype.val id := by
  ext σ b; simp [BasedComplex.nearProj, mul_apply]

theorem mul_nearIncl [Fintype α] {β : Type*} (u : Matrix β α ℚ) :
    u * BasedComplex.nearIncl P = u.submatrix id Subtype.val := by
  ext b σ; simp [BasedComplex.nearIncl, mul_apply]

theorem nearProj_mul_mul_nearIncl [Fintype α] {β : Type*} [DecidableEq β] [Fintype β]
    {Q : β → Prop} (u : Matrix α β ℚ) :
    BasedComplex.nearProj P * u * BasedComplex.nearIncl Q = u.submatrix Subtype.val Subtype.val := by
  rw [nearProj_mul, mul_nearIncl]; rfl

theorem nearProj_mul_nearIncl [Fintype α] : BasedComplex.nearProj P * BasedComplex.nearIncl P = 1 := by
  rw [nearProj_mul]
  ext σ σ'
  simp [BasedComplex.nearIncl, one_apply, Subtype.ext_iff, eq_comm]

theorem nearIncl_mul_nearProj_apply [DecidablePred P] [Fintype {a // P a}] (ρ ρ' : α) :
    (BasedComplex.nearIncl P * BasedComplex.nearProj P) ρ ρ' = if P ρ ∧ ρ = ρ' then 1 else 0 := by
  rw [mul_apply]
  by_cases hρ : P ρ
  · rw [Finset.sum_eq_single ⟨ρ, hρ⟩ (fun σ _ hσ ↦ ?_) (by simp)]
    · by_cases h : ρ = ρ'
      · subst h; simp [BasedComplex.nearIncl, BasedComplex.nearProj, hρ]
      · simp [BasedComplex.nearIncl, BasedComplex.nearProj, h]
    · have : σ.1 ≠ ρ := fun h ↦ hσ (Subtype.ext h)
      simp [BasedComplex.nearIncl, this]
  · rw [Finset.sum_eq_zero fun σ _ ↦ ?_]
    · simp [hρ]
    · have : σ.1 ≠ ρ := fun h ↦ hρ (h ▸ σ.2)
      simp [BasedComplex.nearIncl, this]

theorem one_sub_nearIncl_mul_nearProj [Fintype α] (far : α → Prop) [DecidablePred far] :
    1 - BasedComplex.nearIncl (fun a ↦ ¬far a) * BasedComplex.nearProj (fun a ↦ ¬far a) = HSFormal.farProj far := by
  ext ρ ρ'
  rw [Matrix.sub_apply, nearIncl_mul_nearProj_apply]
  by_cases h : ρ = ρ'
  · subst h; by_cases hf : far ρ <;> simp [HSFormal.farProj, hf]
  · simp [HSFormal.farProj, h]

variable {Y : Type*} [PseudoEMetricSpace Y]

theorem prop_nearIncl (ℓ : α → Y) : HSFormal.prop (BasedComplex.nearIncl P) (fun σ ↦ ℓ σ.1) ℓ = 0 :=
  le_antisymm (prop_le_iff.mpr fun ρ σ h ↦ by obtain rfl := nearIncl_ne_zero h; simp) bot_le

theorem prop_nearProj (ℓ : α → Y) : HSFormal.prop (BasedComplex.nearProj P) ℓ (fun σ ↦ ℓ σ.1) = 0 :=
  le_antisymm (prop_le_iff.mpr fun σ ρ h ↦ by obtain rfl := nearProj_ne_zero h; simp) bot_le

theorem prop_farProj [Fintype α] (far : α → Prop) (ℓ : α → Y) : HSFormal.prop (HSFormal.farProj far) ℓ ℓ = 0 := by
  rw [HSFormal.farProj]; convert prop_diagonal _ ℓ

end Near

private abbrev nearMat {α β : Type*} (P : α → Prop) (Q : β → Prop) (u : Matrix α β ℚ) :
    Matrix {a // P a} {b // Q b} ℚ :=
  u.submatrix Subtype.val Subtype.val

section CompressMat

variable {C C' C'' : Cubical.BasedComplex} {far : C.X → Prop} {far' : C'.X → Prop}
  {far'' : C''.X → Prop} [DecidablePred far] [DecidablePred far'] [DecidablePred far'']

theorem nearProj_mul_d_mul_farProj (hfar : C.IsSub far) :
    BasedComplex.nearProj (fun σ ↦ ¬far σ) * C.d * HSFormal.farProj far = 0 := by
  ext σ ρ
  simp only [nearProj_mul, HSFormal.farProj, mul_diagonal, submatrix_apply, id, Matrix.zero_apply]
  by_cases hρ : far ρ
  · rw [if_pos hρ, mul_one]
    by_contra h
    exact σ.2 (hfar σ.1 ρ h hρ)
  · rw [if_neg hρ, mul_zero]

theorem nearMat_d_mul_farProj_mul (hfar : C.IsSub far) {β : Type*} [DecidableEq β] [Fintype β]
    {Q : β → Prop} (u : Matrix C.X β ℚ) :
    nearMat (fun σ ↦ ¬far σ) Q (C.d * (HSFormal.farProj far * u)) = 0 := by
  rw [nearMat, ← nearProj_mul_mul_nearIncl, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    nearProj_mul_d_mul_farProj hfar, Matrix.zero_mul, Matrix.zero_mul]

omit [DecidablePred far] [DecidablePred far''] in

theorem nearMat_mul (u : Matrix C'.X C.X ℚ) (v : Matrix C''.X C'.X ℚ) :
    nearMat (fun σ ↦ ¬far'' σ) (fun σ ↦ ¬far σ) (v * u) =
      nearMat (fun σ ↦ ¬far'' σ) (fun σ ↦ ¬far' σ) v *
          nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) u +
        nearMat (fun σ ↦ ¬far'' σ) (fun σ ↦ ¬far σ) (v * (HSFormal.farProj far' * u)) := by
  have h := one_sub_nearIncl_mul_nearProj far'
  simp only [nearMat, ← nearProj_mul_mul_nearIncl (P := fun σ ↦ ¬far'' σ)
    (Q := fun σ ↦ ¬far σ), ← nearProj_mul_mul_nearIncl (P := fun σ ↦ ¬far'' σ)
    (Q := fun σ ↦ ¬far' σ), ← nearProj_mul_mul_nearIncl (P := fun σ ↦ ¬far' σ)
    (Q := fun σ ↦ ¬far σ), ← h]
  simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]
  abel

theorem nearMat_comm (hfar' : C'.IsSub far') (a : BasedComplex.Hom C C') :
    nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far' σ) C'.d *
          nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) a.f -
        nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) a.f *
          nearMat (fun σ ↦ ¬far σ) (fun σ ↦ ¬far σ) C.d =
      nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) (a.f * (HSFormal.farProj far * C.d)) := by
  have h₁ := nearMat_mul (far := far) (far' := far') (far'' := far') a.f C'.d
  have h₂ := nearMat_mul (far := far) (far' := far) (far'' := far') C.d a.f
  rw [nearMat_d_mul_farProj_mul hfar', add_zero, a.comm] at h₁
  rw [← h₁, h₂]
  abel

theorem nearMat_htpy (hfar' : C'.IsSub far') {f g : BasedComplex.Hom C C'} (H : BasedComplex.Htpy f g) :
    nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) f.f -
        nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) g.f -
        (nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far' σ) C'.d *
            nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) H.h +
          nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) H.h *
            nearMat (fun σ ↦ ¬far σ) (fun σ ↦ ¬far σ) C.d) =
      nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) (H.h * (HSFormal.farProj far * C.d)) := by
  have h₁ := nearMat_mul (far := far) (far' := far') (far'' := far') H.h C'.d
  have h₂ := nearMat_mul (far := far) (far' := far) (far'' := far') C.d H.h
  rw [nearMat_d_mul_farProj_mul hfar', add_zero] at h₁
  have hH : f.f - g.f = C'.d * H.h + H.h * C.d := H.eq
  rw [← h₁, ← sub_eq_zero]
  have : nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) f.f -
      nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) g.f =
      nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) (C'.d * H.h) +
        nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ) (H.h * C.d) :=
    congrArg (nearMat (fun σ ↦ ¬far' σ) (fun σ ↦ ¬far σ)) hH
  rw [this, h₂]
  abel

end CompressMat

namespace Geometry

variable {C : Cubical.BasedComplex} {E : Type*} (g : BasedComplex.Geometry C E) (K : Set E)

protected def carrierFar (σ : C.X) : Prop := Disjoint (g.carrier σ) K

theorem isSub_carrierFar : C.IsSub (g.carrierFar K) :=
  fun σ τ h hτ ↦ hτ.mono_left (g.face_sub σ τ h)

variable {g K}

theorem center_notMem_of_carrierFar {σ : C.X} (h : g.carrierFar K σ) : g.center σ ∉ K :=
  Set.disjoint_left.mp h (g.center_mem σ)

variable {Y : Type*} [PseudoMetricSpace Y] {lab : E → Y} {y : Y} {t : ℝ}

theorem lt_dist_of_carrierFar (hK : lab ⁻¹' Metric.closedBall y t ⊆ K) {σ : C.X}
    (h : g.carrierFar K σ) : t < dist (lab (g.center σ)) y :=
  lt_of_not_ge fun h' ↦ center_notMem_of_carrierFar h (hK h')

theorem dist_le_of_not_carrierFar (hK : K ⊆ lab ⁻¹' Metric.closedBall y t) {σ : C.X} {κ : ℝ}
    (hosc : ∀ x ∈ g.carrier σ, dist (lab (g.center σ)) (lab x) ≤ κ) (h : ¬g.carrierFar K σ) :
    dist (lab (g.center σ)) y ≤ t + κ := by
  obtain ⟨x, hx, hxK⟩ := Set.not_disjoint_iff.mp h
  calc dist (lab (g.center σ)) y ≤ dist (lab (g.center σ)) (lab x) + dist (lab x) y :=
        dist_triangle _ _ _
    _ ≤ κ + t := add_le_add (hosc x hx) (hK hxK)
    _ = t + κ := add_comm _ _

end Geometry

namespace ControlledSeq

variable {X : Type*} [PseudoEMetricSpace X]

protected def quotOfBuffer (D : ℕ → Cubical.BasedComplex) (label : ∀ i, (D i).X → X) (buf : ∀ i, (D i).X → Prop)
    (far : ∀ i, (D i).X → Prop) [∀ i, DecidablePred (far i)] (hfar : ∀ i, (D i).IsSub (far i))
    (hd : HSFormal.PropTendstoOn buf (fun i ↦ (D i).d) label label)
    (hnear : ∀ᶠ i in atTop, ∀ σ, ¬far i σ → buf i σ) : BasedComplex.ControlledSeq X where
  C i := (D i).restrict (fun σ ↦ ¬far i σ) (hfar i).isLocallyClosed_compl
  label i σ := label i σ.1
  tendsto_d := hd.restrict (fun _ ↦ Subtype.val) (fun _ ↦ Subtype.val)
    (hnear.mono fun _ h σ ↦ h σ.1 σ.2)

protected def quot (D : BasedComplex.ControlledSeq X) (far : ∀ i, (D.C i).X → Prop) [∀ i, DecidablePred (far i)]
    (hfar : ∀ i, (D.C i).IsSub (far i)) : BasedComplex.ControlledSeq X :=
  ControlledSeq.quotOfBuffer D.C D.label (fun _ _ ↦ True) far hfar (D.tendsto_d.on _)
    (Eventually.of_forall fun _ _ _ ↦ trivial)

private def relabel {Y : Type*} [PseudoEMetricSpace Y] (A : BasedComplex.ControlledSeq X) (ℓ : ∀ i, (A.C i).X → Y)
    (h : BasedComplex.PropTendsto (fun i ↦ (A.C i).d) ℓ ℓ) : BasedComplex.ControlledSeq Y :=
  ⟨A.C, ℓ, h⟩

theorem quotOfBuffer_eq_relabel (D : BasedComplex.ControlledSeq X) {Y : Type*} [PseudoEMetricSpace Y]
    (ℓ : ∀ i, (D.C i).X → Y) (buf : ∀ i, (D.C i).X → Prop) (far : ∀ i, (D.C i).X → Prop)
    [∀ i, DecidablePred (far i)] (hfar : ∀ i, (D.C i).IsSub (far i)) (hd) (hnear) :
    ControlledSeq.quotOfBuffer D.C ℓ buf far hfar hd hnear =
      (D.quot far hfar).relabel (fun i σ ↦ ℓ i σ.1)
        (ControlledSeq.quotOfBuffer D.C ℓ buf far hfar hd hnear).tendsto_d :=
  rfl

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] {π : ∀ i, G i →* H}
  [MulAction H X] {J J' : ℕ → Type*} {τ : ∀ i, J i → G i}

theorem _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.GraphTendsto.quotOfBuffer {D D' : ℕ → Cubical.BasedComplex} {ℓ : ∀ i, (D i).X → X}
    {ℓ' : ∀ i, (D' i).X → X} {buf : ∀ i, (D i).X → Prop} {buf' : ∀ i, (D' i).X → Prop}
    {far : ∀ i, (D i).X → Prop} {far' : ∀ i, (D' i).X → Prop} [∀ i, DecidablePred (far i)]
    [∀ i, DecidablePred (far' i)] {hfar : ∀ i, (D i).IsSub (far i)}
    {hfar' : ∀ i, (D' i).IsSub (far' i)} {hd hnear hd' hnear'} {θ : ∀ i, J i → H}
    {u : ∀ i, J i → Matrix (D' i).X (D i).X ℚ} (hu : HSFormal.GraphTendsto buf θ u ℓ ℓ') :
    HSFormal.GraphTendsto (fun _ _ ↦ True) θ (fun i j ↦ (u i j).submatrix Subtype.val Subtype.val)
      (ControlledSeq.quotOfBuffer D ℓ buf far hfar hd hnear).label
      (ControlledSeq.quotOfBuffer D' ℓ' buf' far' hfar' hd' hnear').label :=
  hu.restrict _ _ (hnear.mono fun _ h σ ↦ h σ.1 σ.2)

section QuotFamilies

variable {D D' D'' : ℕ → Cubical.BasedComplex} {ℓ : ∀ i, (D i).X → X} {ℓ' : ∀ i, (D' i).X → X}
  {ℓ'' : ∀ i, (D'' i).X → X} {buf : ∀ i, (D i).X → Prop} {buf' : ∀ i, (D' i).X → Prop}
  {buf'' : ∀ i, (D'' i).X → Prop} {far : ∀ i, (D i).X → Prop} {far' : ∀ i, (D' i).X → Prop}
  {far'' : ∀ i, (D'' i).X → Prop} [∀ i, DecidablePred (far i)] [∀ i, DecidablePred (far' i)]
  [∀ i, DecidablePred (far'' i)] {hfar : ∀ i, (D i).IsSub (far i)}
  {hfar' : ∀ i, (D' i).IsSub (far' i)} {hfar'' : ∀ i, (D'' i).IsSub (far'' i)}
  {hd hnear hd' hnear' hd'' hnear''}

theorem commFamily_quotOfBuffer (a : ∀ i, J i → Cubical.BasedComplex.Hom (D i) (D' i)) :
    commFamily (A := ControlledSeq.quotOfBuffer D ℓ buf far hfar hd hnear)
        (B := ControlledSeq.quotOfBuffer D' ℓ' buf' far' hfar' hd' hnear')
        (fun i j ↦ nearMat (fun σ ↦ ¬far' i σ) (fun σ ↦ ¬far i σ) (a i j).f) =
      fun i j ↦ nearMat (fun σ ↦ ¬far' i σ) (fun σ ↦ ¬far i σ)
        ((a i j).f * (HSFormal.farProj (far i) * (D i).d)) :=
  funext₂ fun i j ↦ nearMat_comm (hfar' i) (a i j)

theorem htpyFamily_quotOfBuffer (a : ∀ i, J i → Cubical.BasedComplex.Hom (D i) (D' i))
    (a' : ∀ i, J i → Cubical.BasedComplex.Hom (D' i) (D'' i))
    (b : ∀ i, J i → Cubical.BasedComplex.Hom (D i) (D'' i))
    (B : ∀ i j, Cubical.BasedComplex.Htpy ((a' i j).comp (a i j)) (b i j)) :
    htpyFamily (A := ControlledSeq.quotOfBuffer D ℓ buf far hfar hd hnear)
        (B := ControlledSeq.quotOfBuffer D'' ℓ'' buf'' far'' hfar'' hd'' hnear'')
        (fun i j ↦ nearMat (fun σ ↦ ¬far'' i σ) (fun σ ↦ ¬far' i σ) (a' i j).f *
          nearMat (fun σ ↦ ¬far' i σ) (fun σ ↦ ¬far i σ) (a i j).f)
        (fun i j ↦ nearMat (fun σ ↦ ¬far'' i σ) (fun σ ↦ ¬far i σ) (b i j).f)
        (fun i j ↦ nearMat (fun σ ↦ ¬far'' i σ) (fun σ ↦ ¬far i σ) (B i j).h) =
      fun i j ↦ nearMat (fun σ ↦ ¬far'' i σ) (fun σ ↦ ¬far i σ)
          ((B i j).h * (HSFormal.farProj (far i) * (D i).d)) -
        nearMat (fun σ ↦ ¬far'' i σ) (fun σ ↦ ¬far i σ)
          ((a' i j).f * (HSFormal.farProj (far' i) * (a i j).f)) :=
  funext₂ fun i j ↦ by
    have h := nearMat_htpy (far := far i) (hfar'' i) (B i j)
    have hm := nearMat_mul (far := far i) (far' := far' i) (far'' := far'' i) (a i j).f (a' i j).f
    rw [Cubical.BasedComplex.Hom.comp_f] at h
    rw [hm] at h
    rw [← h]
    simp only [htpyFamily]
    abel

end QuotFamilies

variable [IsIsometricSMul H X] [∀ i, Fintype (G i)] [∀ i, Fintype (J i)]

theorem graphHom_relabel {A B : BasedComplex.ControlledSeq X} {Y : Type*} [PseudoEMetricSpace Y]
    [MulAction H Y] [IsIsometricSMul H Y] {ℓA : ∀ i, (A.C i).X → Y} {ℓB : ∀ i, (B.C i).X → Y}
    {hA hB}
    {J₁ J₂ : ℕ → Type*} [∀ i, Fintype (J₁ i)] [∀ i, Fintype (J₂ i)] {τ₁ : ∀ i, J₁ i → G i}
    {τ₂ : ∀ i, J₂ i → G i} {u : ∀ i, J₁ i → Matrix (B.C i).X (A.C i).X ℚ}
    {v : ∀ i, J₂ i → Matrix (B.C i).X (A.C i).X ℚ} {hu hv hu' hv'} {r r' : ℤ}
    (h : graphHom π τ₁ u hu r r' = graphHom π τ₂ v hv r r') :
    graphHom π (A := A.relabel ℓA hA) (B := B.relabel ℓB hB) τ₁ u hu' r r' =
      graphHom π (A := A.relabel ℓA hA) (B := B.relabel ℓB hB) τ₂ v hv' r r' :=
  hom_ext fun i ↦ by
    have := congrArg (fun φ ↦ φ.1 i) h
    simp only [graphHom_val] at this ⊢
    exact this

section NearPart

variable (π) (D : BasedComplex.ControlledSeq X) (far : ∀ i, (D.C i).X → Prop) [∀ i, DecidablePred (far i)]
  (hfar : ∀ i, (D.C i).IsSub (far i))

protected def toQuot : ControlledSeq.Hom D (D.quot far hfar) :=
  ⟨fun i ↦ BasedComplex.projHom (hfar i), tendsto_zero_of_forall_eq_zero fun _ ↦ prop_nearProj _⟩

theorem tendsto_nearIncl :
    BasedComplex.PropTendsto (C := (D.quot far hfar).C) (D := D.C) (fun i ↦ BasedComplex.nearIncl fun σ ↦ ¬far i σ)
      (D.quot far hfar).label D.label :=
  tendsto_zero_of_forall_eq_zero fun _ ↦ prop_nearIncl _

private def nearPart : Compression.NearPart (fun r ↦ (D.quot far hfar).obj π r) (D.toComplex π) :=
  fun r ↦
    { i := ControlledSeq.hom π (A := D.quot far hfar) (B := D) (fun i ↦ BasedComplex.nearIncl fun σ ↦ ¬far i σ)
        (tendsto_nearIncl D far hfar) r r
      r := ((D.toQuot far hfar).toComplex π).f r
      retract := by
        erw [ControlledSeq.Hom.toComplex_f, hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
          rw [← nearIncl_ne_zero h]; exact hσ]
        exact (hom_congr (funext fun _ ↦ nearProj_mul_nearIncl) _ _ _ _).trans hom_one }

theorem nearPart_i (r : ℤ) :
    (nearPart π D far hfar r).i = ControlledSeq.hom π (A := D.quot far hfar) (B := D)
      (fun i ↦ BasedComplex.nearIncl fun σ ↦ ¬far i σ) (tendsto_nearIncl D far hfar) r r := rfl

theorem nearPart_r (r : ℤ) :
    (nearPart π D far hfar r).r = ControlledSeq.hom π (A := D) (B := D.quot far hfar)
      (fun i ↦ BasedComplex.nearProj fun σ ↦ ¬far i σ) (D.toQuot far hfar).tendsto r r := rfl

theorem farClosed_nearPart : Compression.FarClosed (nearPart π D far hfar) :=
  Compression.farClosed_of_hom (C := (D.quot far hfar).toComplex π) _
    ((D.toQuot far hfar).toComplex π) fun _ ↦ rfl

theorem compressed_nearPart :
    Compression.compressed (nearPart π D far hfar) (.inl (farClosed_nearPart π D far hfar)) =
      (D.quot far hfar).toComplex π :=
  HomologicalComplex.ext rfl fun r r' _ ↦
    (Category.comp_id _).trans ((Compression.hatD_eq_of_hom (C := (D.quot far hfar).toComplex π)
      (nearPart π D far hfar) ((D.toQuot far hfar).toComplex π) (fun _ ↦ rfl) r r').trans
        (Category.id_comp _).symm)

theorem quotientMap_nearPart_f (r : ℤ) :
    (Compression.quotientMap (nearPart π D far hfar) (farClosed_nearPart π D far hfar)).f r =
      ((D.toQuot far hfar).toComplex π).f r := rfl

theorem hom_sub {A B : BasedComplex.ControlledSeq X} (u v : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu hv)
    (r r' : ℤ) : ControlledSeq.hom π u hu r r' - ControlledSeq.hom π v hv r r' = ControlledSeq.hom π (fun i ↦ u i - v i) (hu.sub hv) r r' :=
  hom_ext fun i ↦ by simp only [sub_val, hom_val, ← sheet_sub]; rfl

omit [∀ i, DecidablePred (far i)] in
theorem tendsto_farProj : BasedComplex.PropTendsto (fun i ↦ HSFormal.farProj (far i)) D.label D.label :=
  tendsto_zero_of_forall_eq_zero fun _ ↦ prop_farProj _ _

theorem far_nearPart (r : ℤ) :
    Compression.far (nearPart π D far hfar r) =
      ControlledSeq.hom π (fun i ↦ HSFormal.farProj (far i)) (tendsto_farProj D far) r r := by
  rw [Compression.far, nearPart_i, nearPart_r]
  erw [hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
    obtain rfl := nearProj_ne_zero h; exact hσ]
  refine (congrArg (· - _) (hom_one (A := D) (π := π) (r := r)).symm).trans ?_
  rw [hom_sub]
  exact hom_congr (funext fun _ ↦ one_sub_nearIncl_mul_nearProj _) _ _ _ _

section Compress

variable {D D' D'' : BasedComplex.ControlledSeq X} {far : ∀ i, (D.C i).X → Prop}
  {far' : ∀ i, (D'.C i).X → Prop} {far'' : ∀ i, (D''.C i).X → Prop} [∀ i, DecidablePred (far i)]
  [∀ i, DecidablePred (far' i)] [∀ i, DecidablePred (far'' i)] {hfar : ∀ i, (D.C i).IsSub (far i)}
  {hfar' : ∀ i, (D'.C i).IsSub (far' i)} {hfar'' : ∀ i, (D''.C i).IsSub (far'' i)}
  [∀ i, Fintype (J' i)] {τ' : ∀ i, J' i → G i}

theorem compress_graphHom (u : ∀ i, J i → Matrix (D'.C i).X (D.C i).X ℚ) (hu) {r r' : ℤ}
    (hdeg : ∀ i j κ σ, u i j κ σ ≠ 0 → (D.C i).deg σ = r → (D'.C i).deg κ = r') :
    Compression.compress (nearPart π D far hfar r) (nearPart π D' far' hfar' r')
        (graphHom π τ u hu r r') =
      graphHom π (A := D.quot far hfar) (B := D'.quot far' hfar') τ
        (fun i j ↦ (u i j).submatrix Subtype.val Subtype.val)
        (hu.restrict _ _ (Eventually.of_forall fun _ _ ↦ trivial)) r r' := by
  rw [Compression.compress, nearPart_i, nearPart_r]
  erw [graphHom_comp_hom _ _ _ hdeg,
    hom_comp_graphHom _ _ _ fun i κ σ h hσ ↦ by obtain rfl := nearIncl_ne_zero h; exact hσ]
  exact graphHom_congr rfl (funext₂ fun _ _ ↦ nearProj_mul_mul_nearIncl _) _ _ _ _

theorem farProj_ne_zero {α : Type*} [Fintype α] {far : α → Prop} {κ σ : α}
    (h : HSFormal.farProj far κ σ ≠ 0) : κ = σ := by
  by_contra h'; exact h (by simp [HSFormal.farProj, h'])

theorem nearPart_word (u : ∀ i, J i → Matrix (D'.C i).X (D.C i).X ℚ)
    (v : ∀ i, J' i → Matrix (D''.C i).X (D'.C i).X ℚ) (hu hv) {r r' r'' : ℤ}
    (hdu : ∀ i j κ σ, u i j κ σ ≠ 0 → (D.C i).deg σ = r → (D'.C i).deg κ = r')
    (hdv : ∀ i j κ σ, v i j κ σ ≠ 0 → (D'.C i).deg σ = r' → (D''.C i).deg κ = r'') :
    (nearPart π D far hfar r).i ≫ graphHom π τ u hu r r' ≫
        Compression.far (nearPart π D' far' hfar' r') ≫ graphHom π τ' v hv r' r'' ≫
          (nearPart π D'' far'' hfar'' r'').r =
      graphHom π (A := D.quot far hfar) (B := D''.quot far'' hfar'') (J := fun i ↦ J i × J' i)
        (fun i p ↦ τ' i p.2 * τ i p.1)
        (fun i p ↦ (v i p.2 * (HSFormal.farProj (far' i) * u i p.1)).submatrix Subtype.val Subtype.val)
        (by simp only [map_mul]
            exact ((hu.mul_left ((tendsto_farProj D' far').on fun _ _ ↦ True)
          (Eventually.of_forall fun _ _ _ _ _ _ ↦ trivial)).prodMul hv
            (Eventually.of_forall fun _ _ _ _ _ _ ↦ trivial)).restrict
              (fun _ ↦ Subtype.val) (fun _ ↦ Subtype.val)
                (Eventually.of_forall fun _ _ ↦ trivial)) r r'' := by
  rw [far_nearPart]
  have hre : (nearPart π D far hfar r).i ≫ graphHom π τ u hu r r' ≫
      ControlledSeq.hom π (fun i ↦ HSFormal.farProj (far' i)) (tendsto_farProj D' far') r' r' ≫
      graphHom π τ' v hv r' r'' ≫ (nearPart π D'' far'' hfar'' r'').r =
    Compression.compress (nearPart π D far hfar r) (nearPart π D'' far'' hfar'' r'')
      (graphHom π τ u hu r r' ≫
        ControlledSeq.hom π (fun i ↦ HSFormal.farProj (far' i)) (tendsto_farProj D' far') r' r' ≫
        graphHom π τ' v hv r' r'') := by
    simp only [Compression.compress, Category.assoc]
  rw [hre, hom_comp_graphHom _ _ _ (fun i κ σ h hσ ↦ by rw [farProj_ne_zero h]; exact hσ),
    graphHom_comp _ _ hdu, compress_graphHom]
  · exact graphHom_congr rfl (funext₂ fun _ _ ↦ by
      congr 1; exact Matrix.mul_assoc _ _ _) _ _ _ _
  · intro i p κ σ h hσ
    rw [Matrix.mul_apply] at h
    obtain ⟨ρ, _, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hv0 : (v i p.2 * HSFormal.farProj (far' i)) κ ρ ≠ 0 := left_ne_zero_of_mul hρ
    have hu0 : u i p.1 ρ σ ≠ 0 := right_ne_zero_of_mul hρ
    rw [Matrix.mul_apply] at hv0
    obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv0
    obtain rfl := farProj_ne_zero (right_ne_zero_of_mul hμ)
    exact hdv i p.2 κ μ (left_ne_zero_of_mul hμ) (hdu i p.1 μ σ hu0 hσ)

theorem nearPart_word_hom (u : ∀ i, Matrix (D'.C i).X (D.C i).X ℚ) (hu : BasedComplex.PropTendsto u _ _)
    (v : ∀ i, J' i → Matrix (D''.C i).X (D'.C i).X ℚ) (hv) {r r' r'' : ℤ}
    (hdu : ∀ i κ σ, u i κ σ ≠ 0 → (D.C i).deg σ = r → (D'.C i).deg κ = r')
    (hdv : ∀ i j κ σ, v i j κ σ ≠ 0 → (D'.C i).deg σ = r' → (D''.C i).deg κ = r'') :
    (nearPart π D far hfar r).i ≫ ControlledSeq.hom π u hu r r' ≫
        Compression.far (nearPart π D' far' hfar' r') ≫ graphHom π τ' v hv r' r'' ≫
          (nearPart π D'' far'' hfar'' r'').r =
      graphHom π (A := D.quot far hfar) (B := D''.quot far'' hfar'') τ'
        (fun i j ↦ (v i j * (HSFormal.farProj (far' i) * u i)).submatrix Subtype.val Subtype.val)
        ((hv.mul_right (((tendsto_farProj D' far').mul hu).on fun _ _ ↦ True)
          (Eventually.of_forall fun _ _ _ _ _ ↦ trivial)).restrict
            (fun _ ↦ Subtype.val) (fun _ ↦ Subtype.val) (Eventually.of_forall fun _ _ ↦ trivial))
        r r'' := by
  rw [far_nearPart]
  have hmid : ControlledSeq.hom π u hu r r' ≫
      ControlledSeq.hom π (fun i ↦ HSFormal.farProj (far' i)) (tendsto_farProj D' far') r' r' ≫
      graphHom π τ' v hv r' r'' =
    graphHom π τ' (fun i j ↦ v i j * (HSFormal.farProj (far' i) * u i))
      (hv.mul_right (((tendsto_farProj D' far').mul hu).on fun _ _ ↦ True)
        (Eventually.of_forall fun _ _ _ _ _ ↦ trivial)) r r'' := by
    rw [hom_comp_graphHom _ _ _ (fun i κ σ h hσ ↦ by rw [farProj_ne_zero h]; exact hσ),
      hom_comp_graphHom _ _ _ hdu]
    exact graphHom_congr rfl (funext₂ fun _ _ ↦ Matrix.mul_assoc _ _ _) _ _ _ _
  have hre : (nearPart π D far hfar r).i ≫ ControlledSeq.hom π u hu r r' ≫
      ControlledSeq.hom π (fun i ↦ HSFormal.farProj (far' i)) (tendsto_farProj D' far') r' r' ≫
      graphHom π τ' v hv r' r'' ≫ (nearPart π D'' far'' hfar'' r'').r =
    Compression.compress (nearPart π D far hfar r) (nearPart π D'' far'' hfar'' r'')
      (ControlledSeq.hom π u hu r r' ≫
        ControlledSeq.hom π (fun i ↦ HSFormal.farProj (far' i)) (tendsto_farProj D' far') r' r' ≫
        graphHom π τ' v hv r' r'') := by
    simp only [Compression.compress, Category.assoc]
  rw [hre, hmid, compress_graphHom]
  intro i j κ σ h hσ
  rw [Matrix.mul_apply] at h
  obtain ⟨ρ, _, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hv0 : v i j κ ρ ≠ 0 := left_ne_zero_of_mul hρ
  have hu0 : (HSFormal.farProj (far' i) * u i) ρ σ ≠ 0 := right_ne_zero_of_mul hρ
  rw [Matrix.mul_apply] at hu0
  obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu0
  obtain rfl := farProj_ne_zero (left_ne_zero_of_mul hμ)
  exact hdv i j κ ρ hv0 (hdu i ρ σ (right_ne_zero_of_mul hμ) hσ)

end Compress

end NearPart

section FreeSheet

variable {A B : BasedComplex.ControlledSeq X}

variable (π) in

theorem freeSheet_map_hom (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu) (r r' : ℤ) :
    (HSFormal.AsymptoticObject.freeSheet π).map (ControlledSeq.hom (HSFormal.scalarHom H) u hu r r') = ControlledSeq.hom π u hu r r' :=
  hom_ext fun i ↦ by
    rw [freeSheet_map, sheetHom_val, hom_val]
    congr 1
    ext k' k
    simp [AsymptoticObject.scalarMatrix, hom_val, sheet_apply, ControlledSeq.block]

variable (π) in

theorem freeSheet_toComplex (A : BasedComplex.ControlledSeq X) :
    ((HSFormal.AsymptoticObject.freeSheet π).mapHomologicalComplex _).obj (A.toComplex (HSFormal.scalarHom H)) =
      A.toComplex π :=
  HomologicalComplex.ext rfl fun r r' _ ↦
    (Category.comp_id _).trans ((freeSheet_map_hom π (fun i ↦ (A.C i).d) A.tendsto_d r r').trans
      (Category.id_comp _).symm)

variable (π) in

theorem exteriorFreeSheet_extComplex {Z : Set X} (hZ : ∀ h : H, h • Z = Z) (A : BasedComplex.ControlledSeq X) :
    ((HSFormal.ExteriorCategory.freeSheet π hZ).mapHomologicalComplex _).obj
        (A.extComplex (HSFormal.scalarHom H) Z) = A.extComplex π Z :=
  HomologicalComplex.ext rfl fun r r' _ ↦
    (Category.comp_id _).trans ((congrArg (fun f ↦ (AsymptoticObject.extFunctor π Z).map f)
      (freeSheet_map_hom π (fun i ↦ (A.C i).d) A.tendsto_d r r')).trans (Category.id_comp _).symm)

end FreeSheet

end ControlledSeq

end BasedComplex

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Integration
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal

open Filter Matrix CategoryTheory CategoryTheory.Limits Metric LTheory Compression
open scoped Classical ENNReal Topology Pointwise

universe u v

theorem prop_submatrix_equiv {A B A' B' Y : Type*} [PseudoEMetricSpace Y] (u : Matrix B A ℚ)
    (source : A → Y) (target : B → Y) (e : A' ≃ A) (e' : B' ≃ B) :
    HSFormal.prop (u.submatrix e' e) (source ∘ e) (target ∘ e') = HSFormal.prop u source target := by
  refine le_antisymm (prop_submatrix_le _ _) (prop_le_iff.mpr fun b a h ↦ ?_)
  simpa using edist_le_prop (u := u.submatrix e' e) (source := source ∘ e)
    (target := target ∘ e') (b := e'.symm b) (a := e.symm a) (by simpa using h)

section Forget

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X]

namespace AsymptoticObject

protected abbrev forgetObj (M : HSFormal.AsymptoticObject π X) : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X where
  rank i := M.rank i * Fintype.card (G i)
  label i r := M.fullLabel i ((HSFormal.tensorIdx (G i) (M.rank i)).symm r)

protected def forgetCoord (M : HSFormal.AsymptoticObject π X) (i : ℕ) :
    Fin ((AsymptoticObject.forgetObj M).rank i) × Unit ≃ Fin (M.rank i) × G i :=
  (Equiv.prodPUnit _).trans (HSFormal.tensorIdx (G i) (M.rank i)).symm

omit [PseudoEMetricSpace X] in
theorem fullLabel_forgetObj (M : HSFormal.AsymptoticObject π X) (i : ℕ)
    (b : Fin ((AsymptoticObject.forgetObj M).rank i) × Unit) :
    (AsymptoticObject.forgetObj M).fullLabel i b = M.fullLabel i (AsymptoticObject.forgetCoord M i b) := by
  simp [AsymptoticObject.fullLabel, AsymptoticObject.forgetObj, AsymptoticObject.forgetCoord]

omit [PseudoEMetricSpace X] in
theorem fullLabel_forgetObj_comp (M : HSFormal.AsymptoticObject π X) (i : ℕ) :
    (AsymptoticObject.forgetObj M).fullLabel i = M.fullLabel i ∘ AsymptoticObject.forgetCoord M i :=
  funext (fullLabel_forgetObj M i)

theorem supportDist_forgetObj (S : Set X) (M : HSFormal.AsymptoticObject π X) (i : ℕ) :
    (AsymptoticObject.forgetObj M).supportDist S i = M.supportDist S i := by
  simp only [AsymptoticObject.supportDist, fullLabel_forgetObj]
  exact (AsymptoticObject.forgetCoord M i).iSup_comp (g := fun b ↦ infEDist (M.fullLabel i b) S)

theorem isSupported_forgetObj_iff {S : Set X} {M : HSFormal.AsymptoticObject π X} :
    (AsymptoticObject.forgetObj M).IsSupported S ↔ M.IsSupported S := by
  simp only [AsymptoticObject.IsSupported, funext (supportDist_forgetObj S M)]

variable {M N P : HSFormal.AsymptoticObject π X}

private def forgetMatrix (f : AsymptoticObject.Family M N) : AsymptoticObject.Family (AsymptoticObject.forgetObj M) (AsymptoticObject.forgetObj N) :=
  fun i ↦ (f i).submatrix (AsymptoticObject.forgetCoord N i) (AsymptoticObject.forgetCoord M i)

theorem propSeq_forgetMatrix (f : AsymptoticObject.Family M N) (i : ℕ) :
    AsymptoticObject.propSeq (AsymptoticObject.forgetObj M) (AsymptoticObject.forgetObj N) (forgetMatrix f) i = AsymptoticObject.propSeq M N f i := by
  simp only [AsymptoticObject.propSeq, forgetMatrix, fullLabel_forgetObj_comp]
  exact prop_submatrix_equiv _ _ _ _ _

protected def forgetHom (f : M ⟶ N) : AsymptoticObject.forgetObj M ⟶ AsymptoticObject.forgetObj N :=
  ⟨forgetMatrix f.1, (⟨fun _ _ _ _ ↦ rfl, (tendsto_propSeq f).congr fun i ↦
    (propSeq_forgetMatrix f.1 i).symm⟩ :
      AsymptoticObject.IsControlled (AsymptoticObject.forgetObj M) (AsymptoticObject.forgetObj N) (forgetMatrix f.1))⟩

@[simp]
theorem forgetHom_val (f : M ⟶ N) (i : ℕ) :
    (AsymptoticObject.forgetHom f).1 i = (f.1 i).submatrix (AsymptoticObject.forgetCoord N i) (AsymptoticObject.forgetCoord M i) :=
  rfl

variable (π X) in

protected def forgetFunctor : HSFormal.AsymptoticObject π X ⥤ HSFormal.AsymptoticObject (HSFormal.scalarHom H) X where
  obj := AsymptoticObject.forgetObj
  map := AsymptoticObject.forgetHom
  map_id M := hom_ext fun i ↦ by
    ext a b
    simp only [forgetHom_val, id_val, submatrix_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
    congr
  map_comp f g := hom_ext fun i ↦ (submatrix_mul_equiv _ _ _ _ _).symm

@[simp] lemma forgetFunctor_obj.{_lu0, _lu1} : ∀ {H : Type _lu1} [Group.{_lu1} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] (π : (i : ℕ) → MonoidHom.{0, _lu1} (G i) H) (X : Type _lu0) [MulAction.{_lu1, _lu0} H X] [PseudoEMetricSpace.{_lu0} X] (M : HSFormal.AsymptoticObject.{_lu0, _lu1} π X), Eq.{_lu0 + 1} (CategoryTheory.Functor.obj.{0, 0, _lu0, _lu0} (HSFormal.AsymptoticObject.forgetFunctor.{_lu0, _lu1} π X) M) (HSFormal.AsymptoticObject.forgetObj.{_lu0, _lu1} M) := by intros; rfl
protected instance forgetFunctor_additive : (AsymptoticObject.forgetFunctor π X).Additive where
  map_add := rfl

protected instance forgetFunctor_linear : (AsymptoticObject.forgetFunctor π X).Linear ℚ where
  map_smul _ _ := rfl

theorem forgetHom_transpose (f : M ⟶ N) :
    AsymptoticObject.forgetHom (AsymptoticObject.transpose f) = AsymptoticObject.transpose (AsymptoticObject.forgetHom f) :=
  hom_ext fun _ ↦ (transpose_submatrix _ _ _).symm

end AsymptoticObject

open AsymptoticObject

namespace AsymptoticCategory

variable (π X) in

protected def forget : HSFormal.AsymptoticCategory π X ⥤ HSFormal.AsymptoticCategory (HSFormal.scalarHom H) X :=
  CategoryTheory.Quotient.lift _ (AsymptoticObject.forgetFunctor π X ⋙ AsymptoticCategory.functor) fun _ _ _ _ h ↦
    (functor_map_eq_iff _ _).mpr <| h.mono fun i hi ↦ by
      change (AsymptoticObject.forgetHom _).1 i = (AsymptoticObject.forgetHom _).1 i
      simp only [forgetHom_val, hi]

theorem forget_obj (A : HSFormal.AsymptoticCategory π X) :
    (AsymptoticCategory.forget π X).obj A = AsymptoticCategory.functor.obj (AsymptoticObject.forgetObj A.as) :=
  rfl

theorem forget_map_functor_map {M N : HSFormal.AsymptoticObject π X} (f : M ⟶ N) :
    (AsymptoticCategory.forget π X).map (AsymptoticCategory.functor.map f) = AsymptoticCategory.functor.map (AsymptoticObject.forgetHom f) :=
  rfl

protected instance forget_additive : (AsymptoticCategory.forget π X).Additive :=
  QuotientLift.additive _ _

protected instance forget_linear : (AsymptoticCategory.forget π X).Linear ℚ :=
  QuotientLift.linear ℚ _ _

theorem forget_map_transpose {A B : HSFormal.AsymptoticCategory π X} (φ : A ⟶ B) :
    (AsymptoticCategory.forget π X).map (AsymptoticCategory.transpose φ) = AsymptoticCategory.transpose ((AsymptoticCategory.forget π X).map φ) := by
  obtain ⟨f, rfl⟩ := exists_rep φ
  exact congrArg AsymptoticCategory.functor.map (forgetHom_transpose f)

protected def forgetInv : LTheory.InvFunctor (AsymptoticCategory.involution π X) (AsymptoticCategory.involution (HSFormal.scalarHom H) X) where
  F := AsymptoticCategory.forget π X
  map_star := forget_map_transpose

variable {S : Set X}

theorem supportProperty_forget_obj_iff {A : HSFormal.AsymptoticCategory π X} :
    AsymptoticCategory.supportProperty S ((AsymptoticCategory.forget π X).obj A) ↔ AsymptoticCategory.supportProperty S A :=
  isSupported_forgetObj_iff

theorem InIdeal.forget_map {A B : HSFormal.AsymptoticCategory π X} {φ : A ⟶ B} (h : AsymptoticCategory.InIdeal S φ) :
    AsymptoticCategory.InIdeal S ((AsymptoticCategory.forget π X).map φ) := by
  obtain ⟨W, hW, u, v, rfl⟩ := h
  exact ⟨(AsymptoticCategory.forget π X).obj W, supportProperty_forget_obj_iff.mpr hW, (AsymptoticCategory.forget π X).map u,
    (AsymptoticCategory.forget π X).map v, by simp⟩

variable (π S) in

private def supportForget : AsymptoticCategory.SupportCategory π S ⥤ AsymptoticCategory.SupportCategory (HSFormal.scalarHom H) S :=
  (AsymptoticCategory.supportProperty S).lift ((AsymptoticCategory.supportProperty S).ι ⋙ AsymptoticCategory.forget π X) fun A ↦
    supportProperty_forget_obj_iff.mpr A.property

@[simp]
theorem supportForget_map_hom {A B : AsymptoticCategory.SupportCategory π S} (f : A ⟶ B) :
    ((supportForget π S).map f).hom = (AsymptoticCategory.forget π X).map f.hom :=
  rfl

protected instance supportForget_additive : (supportForget π S).Additive where
  map_add := by intros; ext1; exact (AsymptoticCategory.forget π X).map_add

protected instance supportForget_linear : (supportForget π S).Linear ℚ where
  map_smul _ _ := by ext1; exact (AsymptoticCategory.forget π X).map_smul _ _

private def supportForgetInv : LTheory.InvFunctor (AsymptoticCategory.supportInvolution π S) (AsymptoticCategory.supportInvolution (HSFormal.scalarHom H) S) where
  F := supportForget π S
  map_star f := by ext1; exact forget_map_transpose f.hom

theorem supportForget_comp_ι :
    supportForget π S ⋙ (AsymptoticCategory.supportProperty S).ι = (AsymptoticCategory.supportProperty S).ι ⋙ AsymptoticCategory.forget π X :=
  rfl

end AsymptoticCategory

namespace ExteriorCategory

variable (π) in

protected def forget (Z : Set X) : HSFormal.ExteriorCategory π Z ⥤ HSFormal.ExteriorCategory (HSFormal.scalarHom H) Z :=
  CategoryTheory.Quotient.lift _ (HSFormal.AsymptoticCategory.forget π X ⋙ ExteriorCategory.functor) fun _ _ _ _ h ↦
    (functor_map_eq_iff _ _).mpr (by rw [← Functor.map_sub]; exact h.forget_map)

variable {Z : Set X}

theorem forget_map_functor_map {A B : HSFormal.AsymptoticCategory π X} (φ : A ⟶ B) :
    (ExteriorCategory.forget π Z).map (ExteriorCategory.functor.map φ) = ExteriorCategory.functor.map ((HSFormal.AsymptoticCategory.forget π X).map φ) :=
  rfl

theorem functor_comp_forget :
    ExteriorCategory.functor ⋙ ExteriorCategory.forget π Z = HSFormal.AsymptoticCategory.forget π X ⋙ ExteriorCategory.functor :=
  CategoryTheory.Quotient.lift_spec _ _ _

protected instance forget_additive : (ExteriorCategory.forget π Z).Additive :=
  QuotientLift.additive _ _

protected instance forget_linear : (ExteriorCategory.forget π Z).Linear ℚ :=
  QuotientLift.linear ℚ _ _

theorem forget_map_transpose {A B : HSFormal.ExteriorCategory π Z} (φ : A ⟶ B) :
    (ExteriorCategory.forget π Z).map (ExteriorCategory.transpose φ) = ExteriorCategory.transpose ((ExteriorCategory.forget π Z).map φ) := by
  obtain ⟨f, rfl⟩ := ExteriorCategory.functor.map_surjective φ
  exact congrArg ExteriorCategory.functor.map (HSFormal.AsymptoticCategory.forget_map_transpose f)

protected def forgetInv : LTheory.InvFunctor (ExteriorCategory.involution π Z) (ExteriorCategory.involution (HSFormal.scalarHom H) Z) where
  F := ExteriorCategory.forget π Z
  map_star := forget_map_transpose

end ExteriorCategory

end Forget

section ForgetFiltration

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X]

variable (π) in

protected def forgetFiltrationHom (S : Set X) :
    LTheory.FiltrationHom (LTheory.supportKaroubiFiltration π S) (LTheory.supportKaroubiFiltration (HSFormal.scalarHom H) S) :=
  ⟨HSFormal.AsymptoticCategory.forgetInv, fun _ hA ↦
    HSFormal.AsymptoticCategory.supportProperty_forget_obj_iff.mpr hA⟩

theorem forgetFiltrationHom_quot (Z : Set X) :
    (HSFormal.forgetFiltrationHom π Z).quot.F = HSFormal.ExteriorCategory.forget π Z :=
  rfl

end ForgetFiltration

section ForgetQuotient

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X]

namespace AsymptoticCategory

variable (π) in

protected def SupportQuotient.forget (A Y : Set X) :
    AsymptoticCategory.SupportQuotient π A Y ⥤ AsymptoticCategory.SupportQuotient (HSFormal.scalarHom H) A Y :=
  CategoryTheory.Quotient.lift _ (supportForget π A ⋙ AsymptoticCategory.SupportQuotient.functor) fun _ _ _ _ h ↦
    CategoryTheory.Quotient.sound _ <| by
      have := h.forget_map
      rw [Functor.map_sub] at this
      exact this

variable {A Y B : Set X}

theorem SupportQuotient.functor_comp_forget :
    AsymptoticCategory.SupportQuotient.functor ⋙ AsymptoticCategory.SupportQuotient.forget π A Y =
      supportForget π A ⋙ AsymptoticCategory.SupportQuotient.functor :=
  CategoryTheory.Quotient.lift_spec _ _ _

protected instance SupportQuotient.forget_additive : (AsymptoticCategory.SupportQuotient.forget π A Y).Additive :=
  QuotientLift.additive _ _

protected instance SupportQuotient.forget_linear : (AsymptoticCategory.SupportQuotient.forget π A Y).Linear ℚ :=
  QuotientLift.linear ℚ _ _

protected def SupportQuotient.forgetInv :
    LTheory.InvFunctor (AsymptoticCategory.SupportQuotient.involution π A Y) (AsymptoticCategory.SupportQuotient.involution (HSFormal.scalarHom H) A Y)
    where
  F := AsymptoticCategory.SupportQuotient.forget π A Y
  map_star φ := by
    obtain ⟨f, rfl⟩ := AsymptoticCategory.SupportQuotient.functor.map_surjective φ
    exact congrArg AsymptoticCategory.SupportQuotient.functor.map ((supportForgetInv (π := π) (S := A)).map_star f)

theorem excisionFunctor_comp_forget :
    AsymptoticCategory.excisionFunctor A B ⋙ HSFormal.ExteriorCategory.forget π B =
      AsymptoticCategory.SupportQuotient.forget π A (A ∩ B) ⋙ AsymptoticCategory.excisionFunctor A B := by
  refine CategoryTheory.Quotient.lift_unique' _ _ _ ?_
  rw [← Functor.assoc, ← Functor.assoc, functor_comp_excisionFunctor,
    AsymptoticCategory.SupportQuotient.functor_comp_forget, Functor.assoc, Functor.assoc,
    HSFormal.ExteriorCategory.functor_comp_forget, functor_comp_excisionFunctor, ← Functor.assoc,
    ← Functor.assoc, supportForget_comp_ι]

end AsymptoticCategory

end ForgetQuotient

section Push

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X]
  {Y : Type v} [MulAction H Y] [PseudoEMetricSpace Y] {j : Y → X}
  (hjeq : ∀ (h : H) (y : Y), j (h • y) = h • j y)

omit [MulAction H X] [MulAction H Y] in
theorem exists_infEDist_lt_of_uniformContinuous (hj : UniformContinuous j) {Z : Set Y}
    {Z' : Set X} (hZ : Set.MapsTo j Z Z') {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, infEDist y Z < δ → infEDist (j y) Z' < ε := by
  obtain ⟨δ, hδ, h⟩ := EMetric.uniformContinuous_iff.mp hj ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := infEDist_lt_iff.mp hy
  exact (infEDist_le_edist_of_mem (hZ hz)).trans_lt (h hyz)

omit [∀ i, Fintype (G i)] in
include hjeq in

theorem AsymptoticObject.IsSupported.push (hj : UniformContinuous j) {Z : Set Y} {Z' : Set X}
    (hZ : Set.MapsTo j Z Z') {M : HSFormal.AsymptoticObject π Y} (hM : M.IsSupported Z) :
    (M.push j).IsSupported Z' := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := exists_infEDist_lt_of_uniformContinuous hj hZ hε
  filter_upwards [(tendsto_order.1 hM).2 δ hδ] with i hi
  refine iSup_le fun b ↦ ?_
  rw [HSFormal.AsymptoticObject.fullLabel_push hjeq]
  exact (h _ ((HSFormal.AsymptoticObject.infEDist_le_supportDist (M := M) i b).trans_lt hi)).le

namespace AsymptoticCategory

variable (hj : UniformContinuous j) {Z : Set Y} {Z' : Set X} (hZ : Set.MapsTo j Z Z')
include hZ

theorem supportProperty_pushTail_obj {A : HSFormal.AsymptoticCategory π Y} (hA : AsymptoticCategory.supportProperty Z A) :
    AsymptoticCategory.supportProperty Z' ((AsymptoticCategory.pushTail hjeq hj).obj A) :=
  HSFormal.AsymptoticObject.IsSupported.push hjeq hj hZ hA

theorem InIdeal.pushTail_map {A B : HSFormal.AsymptoticCategory π Y} {φ : A ⟶ B} (h : AsymptoticCategory.InIdeal Z φ) :
    AsymptoticCategory.InIdeal Z' ((AsymptoticCategory.pushTail hjeq hj).map φ) := by
  obtain ⟨W, hW, u, v, rfl⟩ := h
  exact ⟨(AsymptoticCategory.pushTail hjeq hj).obj W, supportProperty_pushTail_obj hjeq hj hZ hW,
    (AsymptoticCategory.pushTail hjeq hj).map u, (AsymptoticCategory.pushTail hjeq hj).map v, by simp⟩

end AsymptoticCategory

namespace ExteriorCategory

variable (hj : UniformContinuous j) {Z : Set Y} {Z' : Set X} (hZ : Set.MapsTo j Z Z')

protected def push : HSFormal.ExteriorCategory π Z ⥤ HSFormal.ExteriorCategory π Z' :=
  CategoryTheory.Quotient.lift _ (HSFormal.AsymptoticCategory.pushTail hjeq hj ⋙ ExteriorCategory.functor)
    fun _ _ _ _ h ↦ (functor_map_eq_iff _ _).mpr (by
      rw [← Functor.map_sub]; exact HSFormal.AsymptoticCategory.InIdeal.pushTail_map hjeq hj hZ h)

protected instance push_additive : (ExteriorCategory.push (π := π) hjeq hj hZ).Additive :=
  QuotientLift.additive _ _

protected instance push_linear : (ExteriorCategory.push (π := π) hjeq hj hZ).Linear ℚ :=
  QuotientLift.linear ℚ _ _

theorem push_map_transpose {A B : HSFormal.ExteriorCategory π Z} (φ : A ⟶ B) :
    (ExteriorCategory.push hjeq hj hZ).map (ExteriorCategory.transpose φ) = ExteriorCategory.transpose ((ExteriorCategory.push hjeq hj hZ).map φ) := by
  obtain ⟨f, rfl⟩ := ExteriorCategory.functor.map_surjective φ
  exact congrArg ExteriorCategory.functor.map (HSFormal.AsymptoticCategory.pushTail_transpose hjeq hj f)

private def pushInv : LTheory.InvFunctor (ExteriorCategory.involution π Z) (ExteriorCategory.involution π Z') where
  F := ExteriorCategory.push hjeq hj hZ
  map_star := push_map_transpose hjeq hj hZ

end ExteriorCategory

variable (π X) in

protected def AsymptoticCategory.toPointInv :
    LTheory.InvFunctor (HSFormal.AsymptoticCategory.involution π X)
      (HSFormal.AsymptoticCategory.involution (HSFormal.scalarHom H) Unit) :=
  HSFormal.AsymptoticCategory.forgetInv.comp
    (HSFormal.AsymptoticCategory.pushTailInv (j := fun _ : X ↦ ()) (fun _ _ ↦ rfl) uniformContinuous_const)

end Push

section PushFiltration

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X]
  {Y : Type} [MulAction H Y] [PseudoEMetricSpace Y] {j : Y → X}

protected def pushFiltrationHom (hjeq : ∀ (h : H) (y : Y), j (h • y) = h • j y) (hj : UniformContinuous j)
    {Z : Set Y} {Z' : Set X} (hZ : Set.MapsTo j Z Z') :
    LTheory.FiltrationHom (LTheory.supportKaroubiFiltration π Z) (LTheory.supportKaroubiFiltration π Z') :=
  ⟨HSFormal.AsymptoticCategory.pushTailInv hjeq hj, fun _ hA ↦
    HSFormal.AsymptoticCategory.supportProperty_pushTail_obj hjeq hj hZ hA⟩

end PushFiltration

namespace FixedData

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
  (d : HSFormal.FixedData p n M) {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* d.Cp)

protected def U : LTheory.InvFunctor (HSFormal.ExteriorCategory.involution π d.ZS)
    (HSFormal.ExteriorCategory.involution (HSFormal.scalarHom d.Cp) d.Z₀S) :=
  (HSFormal.ExteriorCategory.forgetInv (π := π) (Z := d.ZS)).comp
    (HSFormal.ExteriorCategory.pushInv (j := Prod.snd) (fun _ _ ↦ rfl) uniformContinuous_snd
      fun _ hx ↦ hx.2)

theorem U_eq : (d.U π).F = ((HSFormal.forgetFiltrationHom π d.ZS).comp (HSFormal.pushFiltrationHom
    (j := Prod.snd) (fun _ _ ↦ rfl) uniformContinuous_snd fun _ hx ↦ hx.2)).quot.F := by
  rw [LTheory.FiltrationHom.comp_quot]
  rfl

end FixedData

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.SignatureCobordism
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
open LinearMap (BilinForm)
open scoped Matrix

noncomputable section

namespace PermRep

variable {G S : Type} [Group G] [MulAction G S] [Fintype S] [DecidableEq S]

section Biprod

@[simp] lemma add_val {X Y : LTheory.PermRep G S} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl

private def ofFin {X Y : LTheory.PermRep G S} (e : Fin X.rank → Fin Y.rank) : X ⟶ Y :=
  ⟨Matrix.of fun y x ↦ if y = (e x.1, x.2) then 1 else 0, fun g i s j t ↦ by
    simp [Prod.ext_iff, smul_left_cancel_iff]⟩

lemma ofFin_val {X Y : LTheory.PermRep G S} (e : Fin X.rank → Fin Y.rank) (y : Y.Idx) (x : X.Idx) :
    (ofFin e).1 y x = if y = (e x.1, x.2) then 1 else 0 := rfl

lemma ofFin_comp_star_self {X Y : LTheory.PermRep G S} {e : Fin X.rank → Fin Y.rank}
    (he : Function.Injective e) : ofFin e ≫ (LTheory.PermRep.inv G S).star (ofFin e) = 𝟙 X := by
  apply LTheory.PermRep.hom_ext; ext x x'
  simp only [comp_val, star_val, id_val, Matrix.mul_apply, Matrix.transpose_apply, ofFin_val,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
  simp [Prod.ext_iff, he.eq_iff]

lemma ofFin_comp_star_eq_zero {X Y Z : LTheory.PermRep G S} {e : Fin X.rank → Fin Z.rank}
    {e' : Fin Y.rank → Fin Z.rank} (h : ∀ i i', e i ≠ e' i') :
    ofFin e ≫ (LTheory.PermRep.inv G S).star (ofFin e') = 0 := by
  apply LTheory.PermRep.hom_ext; ext x x'
  simp only [comp_val, star_val, Matrix.mul_apply, Matrix.transpose_apply, ofFin_val,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Prod.ext_iff, Ne.symm (h _ _)]

lemma sum_ofFin_val {X Y : LTheory.PermRep G S} {e : Fin X.rank → Fin Y.rank} (he : Function.Injective e)
    (i : Fin X.rank) (s : S) (z : Y.Idx) :
    ∑ x : X.Idx, (ofFin e).1 (e i, s) x * (ofFin e).1 z x = if z = (e i, s) then 1 else 0 := by
  have h (x : X.Idx) : ((e i, s) = (e x.1, x.2)) ↔ (i, s) = x := by simp [Prod.ext_iff, he.eq_iff]
  simp only [ofFin_val, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma sum_ofFin_val_eq_zero {X Y : LTheory.PermRep G S} {e : Fin X.rank → Fin Y.rank} {k : Fin Y.rank}
    (hk : ∀ i, e i ≠ k) (s : S) (z : Y.Idx) :
    ∑ x : X.Idx, (ofFin e).1 (k, s) x * (ofFin e).1 z x = 0 :=
  Finset.sum_eq_zero fun x _ ↦ by simp [ofFin_val, Prod.ext_iff, Ne.symm (hk _)]

lemma castAdd_ne_natAdd {a b : ℕ} (i : Fin a) (j : Fin b) : Fin.castAdd b i ≠ Fin.natAdd a j :=
  fun h ↦ by have := congrArg Fin.val h; simp at this; omega

variable (X Y : LTheory.PermRep G S)

private abbrev blockSum : LTheory.PermRep G S := ⟨X.rank + Y.rank⟩

lemma total : (LTheory.PermRep.inv G S).star (ofFin (Y := X.blockSum Y) (Fin.castAdd Y.rank)) ≫
      ofFin (Fin.castAdd Y.rank) + (LTheory.PermRep.inv G S).star (ofFin (Y := X.blockSum Y) (Fin.natAdd X.rank)) ≫
      ofFin (Fin.natAdd X.rank) = 𝟙 _ := by
  apply LTheory.PermRep.hom_ext; ext ⟨k, s⟩ z
  simp only [add_val, comp_val, star_val, id_val, Matrix.one_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  induction k using Fin.addCases with
  | left i =>
    rw [sum_ofFin_val (Fin.castAdd_injective _ _), sum_ofFin_val_eq_zero fun _ ↦
      (castAdd_ne_natAdd _ _).symm, add_zero]
    simp [eq_comm]
  | right i =>
    rw [sum_ofFin_val (Fin.natAdd_injective _ _), sum_ofFin_val_eq_zero fun _ ↦
      castAdd_ne_natAdd _ _, zero_add]
    simp [eq_comm]

private def unitaryBicone : LTheory.UnitaryBicone (LTheory.PermRep.inv G S) X Y where
  pt := X.blockSum Y
  fst := (LTheory.PermRep.inv G S).star (ofFin (Fin.castAdd Y.rank))
  snd := (LTheory.PermRep.inv G S).star (ofFin (Fin.natAdd X.rank))
  inl := ofFin (Fin.castAdd Y.rank)
  inr := ofFin (Fin.natAdd X.rank)
  inl_fst := ofFin_comp_star_self (Fin.castAdd_injective _ _)
  inl_snd := ofFin_comp_star_eq_zero castAdd_ne_natAdd
  inr_fst := ofFin_comp_star_eq_zero fun _ _ ↦ (castAdd_ne_natAdd _ _).symm
  inr_snd := ofFin_comp_star_self (Fin.natAdd_injective _ _)
  isBilimit := isBinaryBilimitOfTotal _ (total X Y)
  star_inl := rfl
  star_inr := rfl

protected instance : HasZeroObject (LTheory.PermRep G S) :=
  ⟨⟨⟨0⟩, (IsZero.iff_id_eq_zero _).mpr (hom_ext (Matrix.ext fun i _ ↦ i.1.elim0))⟩⟩

protected instance : HasBinaryBiproducts (LTheory.PermRep G S) :=
  ⟨fun X Y ↦ .mk ⟨_, (unitaryBicone X Y).isBilimit⟩⟩

protected instance : HasFiniteBiproducts (LTheory.PermRep G S) := hasFiniteBiproducts_of_binary

end Biprod

variable (G S) in

protected abbrev invCat : LTheory.InvCat where
  carrier := LTheory.PermRep G S
  inv := PermRep.inv G S
  unitary X Y := ⟨unitaryBicone X Y⟩

section Exactness

open homotopyCofiber

variable {N : ℤ} {C D : ChainComplex (LTheory.PermRep G S) ℤ} (j : C ⟶ D)

private abbrev coneRes : Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) (LTheory.cone j) ⟶ Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) D :=
  Compression.dualHom (LTheory.PermRep.inv G S) (N + 1) (inr j)

private def bdRet (r : ℤ) :
    (Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) (LTheory.cone j)).X r ⟶ (Compression.dualComplex (LTheory.PermRep.inv G S) N C).X r :=
  r.negOnePow • (LTheory.PermRep.inv G S).star (inlX j (N - r) (N + 1 - r) (down_rel_sub N r))

private def coneSec (r : ℤ) :
    (Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) D).X r ⟶ (Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) (LTheory.cone j)).X r :=
  (LTheory.PermRep.inv G S).star (sndX j (N + 1 - r))

lemma bdInc_f_comp_bdRet (r : ℤ) : (LTheory.bdInc j).f r ≫ bdRet (N := N) j r = 𝟙 _ := by
  simp [bdRet, smul_smul]

lemma bdInc_comp_coneRes : LTheory.bdInc (J := PermRep.inv G S) (N := N) j ≫ coneRes j = 0 := by
  ext r
  simp

lemma bdRet_comp_bdInc_add (r : ℤ) :
    bdRet (N := N) j r ≫ (LTheory.bdInc j).f r + (coneRes j).f r ≫ coneSec j r = 𝟙 _ := by
  simp only [bdRet, coneSec, bdInc_f, dualHom_f, inr_f, Linear.units_smul_comp,
    Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul]
  rw [← (LTheory.PermRep.inv G S).star_comp, ← (LTheory.PermRep.inv G S).star_comp, ← (LTheory.PermRep.inv G S).star_add,
    ← LTheory.cone.id_X j _ _ (down_rel_sub N r)]
  exact (LTheory.PermRep.inv G S).star_id _

variable (N D) in

private def shiftIso (m : ℤ) :
    (Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) D).X (m + 1) ⟶ (Compression.dualComplex (LTheory.PermRep.inv G S) N D).X m :=
  (D.XIsoOfEq (by omega : N + 1 - (m + 1) = N - m)).hom

lemma shiftIso_comp_d (m : ℤ) :
    shiftIso N D m ≫ (Compression.dualComplex (LTheory.PermRep.inv G S) N D).d m (m - 1) =
      (Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) D).d (m + 1) m ≫
        (-(D.XIsoOfEq (by omega : N + 1 - m = N - (m - 1))).hom) := by
  simp [shiftIso, XIsoOfEq_star_d D (by omega : N + 1 - m = N - (m - 1))
    (by omega : N + 1 - (m + 1) = N - m), Int.negOnePow_succ]

lemma coneSec_d_bdRet (m : ℤ) :
    coneSec j (m + 1) ≫ (Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) (LTheory.cone j)).d (m + 1) m ≫ bdRet j m =
      -(shiftIso N D m ≫ (Compression.dualHom (LTheory.PermRep.inv G S) N j).f m) := by
  have h₀ : N + 1 - (m + 1) = N - m := by omega
  have hi : (ComplexShape.down ℤ).Rel (N + 1 - m) (N + 1 - (m + 1)) := by simp; omega
  simp only [coneSec, bdRet, dualComplex_d, Linear.units_smul_comp, Linear.comp_units_smul,
    LTheory.cone.star_sndX_d_assoc j _ _ hi, add_comp, assoc, LTheory.cone.star_fstX_inlX' j hi (down_rel_sub N m),
    LTheory.cone.star_sndX_inlX, comp_zero, add_zero, star_f_XIsoOfEq, dualHom_f, smul_smul]
  rw [Int.negOnePow_succ, mul_neg, Int.units_mul_self, Units.neg_smul, one_smul]
  rfl

lemma exists_of_bdInc_eq_d (m : ℤ) {x : ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m).Sp}
    {z : ((Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) (LTheory.cone j)).X (m + 1)).Sp}
    (h : PermRep.toLin ((LTheory.bdInc j).f m) x =
      PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) (LTheory.cone j)).d (m + 1) m) z) :
    ∃ β ∈ PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N D) m, ∃ α, x =
      PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N j).f m) β +
        PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).d (m + 1) m) α := by
  have hz : z = PermRep.toLin ((LTheory.bdInc j).f (m + 1)) (PermRep.toLin (bdRet j (m + 1)) z) +
      PermRep.toLin (coneSec j (m + 1)) (PermRep.toLin ((coneRes j).f (m + 1)) z) := by
    rw [← toLin_comp, ← toLin_comp, ← toLin_add, bdRet_comp_bdInc_add, toLin_id]
  have hb : PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) D).d (m + 1) m)
      (PermRep.toLin ((coneRes j).f (m + 1)) z) = 0 := by
    rw [← toLin_comp, (coneRes j).comm, toLin_comp, ← h, ← toLin_comp, ← comp_f,
      bdInc_comp_coneRes, zero_f, toLin_zero]
  refine ⟨-PermRep.toLin (shiftIso N D m) (PermRep.toLin ((coneRes j).f (m + 1)) z), neg_mem ?_,
    PermRep.toLin (bdRet j (m + 1)) z, ?_⟩
  · rw [PermRep.cycles, LinearMap.mem_ker, ← toLin_comp, shiftIso_comp_d, toLin_comp, hb, map_zero]
  · have e₁ (a) : PermRep.toLin (bdRet j m) (PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) (LTheory.cone j)).d (m + 1) m)
        (PermRep.toLin ((LTheory.bdInc j).f (m + 1)) a)) = PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).d (m + 1) m) a := by
      rw [toLin_comp_eq ((LTheory.bdInc j).comm (m + 1) m), ← toLin_comp, bdInc_f_comp_bdRet, toLin_id]
    have e₂ (b) : PermRep.toLin (bdRet j m) (PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) (LTheory.cone j)).d (m + 1) m)
        (PermRep.toLin (coneSec j (m + 1)) b)) =
          -PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N j).f m) (PermRep.toLin (shiftIso N D m) b) := by
      rw [← toLin_comp, ← toLin_comp, coneSec_d_bdRet, toLin_neg, toLin_comp]
    have hx := congrArg (PermRep.toLin (bdRet j m)) h
    rw [← toLin_comp, bdInc_f_comp_bdRet, toLin_id, hz, map_add, map_add, e₁, e₂] at hx
    rw [hx, map_neg, add_comm]

end Exactness

end PermRep

open PermRep

namespace SymPair

variable {G S : Type} [Group G] [MulAction G S] [Fintype S] [DecidableEq S] {N : ℤ}
  (X : LTheory.SymPair (LTheory.PermRep.inv G S) N) (m : ℤ)

protected def restrict :
    PermRep.karHomology (Compression.dualComplex (LTheory.PermRep.inv G S) N X.D) (Compression.dualHom (LTheory.PermRep.inv G S) N X.pD) m →ₗ[ℚ] X.bd.middle m :=
  PermRep.karMap m (Compression.dualHom (LTheory.PermRep.inv G S) N X.j)
    (by rw [← dualHom_comp, ← dualHom_comp, X.j_comp_pD, X.p_comp_j])

private def lagrangian : Submodule ℚ (X.bd.middle m) :=
  LinearMap.range (X.restrict m)

lemma lagrangian_le_comap (g : G) :
    X.lagrangian m ≤ (X.lagrangian m).comap (X.bd.middleRep m g) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨PermRep.karRep _ _ m g y, karMap_karRep m _ _ g y⟩

variable (hm : m = N - m)

theorem lagrangian_isotropic :
    ∀ u ∈ X.lagrangian m, ∀ v ∈ X.lagrangian m, X.bd.middleForm m hm u v = 0 := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change PermRep.pairing m hm X.bd.φ (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N X.j).f m) y.1)
    (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N X.j).f m) y'.1) = 0
  rw [← pairing_conj, pairing_homotopy m hm X.δφ y.2 y'.2, pairing_apply, zero_f, toLin_zero,
    dotProduct_zero]

theorem exists_sub_mem_karBoundaries {x : ((Compression.dualComplex (LTheory.PermRep.inv G S) N X.bd.C).X m).Sp}
    (hx : x ∈ PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N X.bd.C) m)
    (h : ∀ y ∈ PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N X.D) m,
      PermRep.pairing m hm X.bd.φ (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N X.j).f m) y) x = 0) :
    ∃ y ∈ PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N X.D) m, x - PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N X.j).f m) y ∈
      PermRep.karBoundaries (Compression.dualComplex (LTheory.PermRep.inv G S) N X.bd.C) (Compression.dualHom (LTheory.PermRep.inv G S) N X.bd.p) m := by
  obtain ⟨w, hw⟩ : ∃ w, PermRep.toLin ((X.bd.φ ≫ X.j).f m) x = PermRep.toLin (X.D.d (m + 1) m) w := by
    have key : ∀ u, (X.D.d (N - (m - 1)) (N - m)).1ᵀ *ᵥ u = 0 →
        PermRep.toLin (eqToHom (congrArg X.D.X hm)) (PermRep.toLin ((X.bd.φ ≫ X.j).f m) x) ⬝ᵥ u = 0 := by
      intro u hu
      have hy : u ∈ PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N X.D) m := by
        rw [LTheory.PermRep.cycles, LinearMap.mem_ker, dualComplex_d]
        erw [toLin_units_smul, toLin_apply, star_val, hu, smul_zero]
      have := h u hy
      simp only [pairing_apply, dualHom_f, toLin_star_dotProduct, ← toLin_comp] at this
      erw [assoc, ← comp_f, ← f_comp_eqToHom (X.bd.φ ≫ X.j) hm, toLin_comp] at this
      rwa [dotProduct_comm]
    obtain ⟨w, hw⟩ := exists_transpose_mulVec_eq _ key
    refine ⟨PermRep.toLin (eqToHom (congrArg X.D.X (show N - (m - 1) = m + 1 by omega))) w, ?_⟩
    rw [Matrix.transpose_transpose, ← toLin_apply] at hw
    rw [← toLin_comp_eq (eqToHom_naturality₂ X.D.d (by omega) hm.symm), hw, toLin_eqToHom_trans,
      eqToHom_refl, toLin_id]
  obtain ⟨g, -, -, ⟨K⟩⟩ := X.poincare
  have hv : PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) (LTheory.cone X.j)).d m (m - 1))
      (PermRep.toLin ((LTheory.bdInc X.j).f m) x) = 0 := by
    rw [← toLin_comp, (LTheory.bdInc X.j).comm, toLin_comp, LinearMap.mem_ker.mp hx, map_zero]
  have hΨ : PermRep.toLin (X.Ψ.f m) (PermRep.toLin ((LTheory.bdInc X.j).f m) x) = -PermRep.toLin (X.D.d (m + 1) m) w := by
    rw [← toLin_comp, ← comp_f, X.bdInc_comp_Ψ, neg_f_apply, toLin_neg, hw]
  have hc := congrArg (fun f ↦ PermRep.toLin f (PermRep.toLin ((LTheory.bdInc X.j).f m) x)) (K.comm m)
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel m (m - 1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (m + 1) m by simp)] at hc
  simp only [comp_f, toLin_add, toLin_comp, hv, map_zero, zero_add, hΨ, map_neg] at hc
  rw [← toLin_comp_eq (g.comm (m + 1) m)] at hc
  have hz : PermRep.toLin ((LTheory.bdInc X.j).f m) (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N X.bd.p).f m) x) =
      PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) (N + 1) (LTheory.cone X.j)).d (m + 1) m)
        (-PermRep.toLin (g.f (m + 1)) w - PermRep.toLin (K.hom m (m + 1)) (PermRep.toLin ((LTheory.bdInc X.j).f m) x)) := by
    rw [← toLin_comp, ← comp_f,
      ← bdInc_comp_dualHom_coneMap (comm_of_kar X.bd.p_idem X.pD_idem X.j_kar), comp_f,
      toLin_comp, map_sub, map_neg, hc]
    abel
  obtain ⟨β, hβ, α, hα⟩ := exists_of_bdInc_eq_d X.j m hz
  refine ⟨β, hβ, ?_⟩
  have e : x - PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N X.j).f m) β =
      (x - PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N X.bd.p).f m) x) +
        PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) N X.bd.C).d (m + 1) m) α := by
    rw [hα]
    abel
  rw [e]
  refine add_mem (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ⟨α, rfl⟩)
  rw [LinearMap.mem_ker, map_sub, ← toLin_comp, ← comp_f, ← dualHom_comp, X.bd.p_idem, sub_self]

theorem mem_lagrangian_of_forall (u : X.bd.middle m)
    (h : ∀ v ∈ X.lagrangian m, X.bd.middleForm m hm v u = 0) : u ∈ X.lagrangian m := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, hy, hxy⟩ := X.exists_sub_mem_karBoundaries m hm x.2 fun y hy ↦
    h _ ⟨Submodule.Quotient.mk ⟨y, hy⟩, rfl⟩
  refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, (Submodule.Quotient.eq _).mpr ?_⟩
  rw [Submodule.mem_comap, ← neg_sub]
  exact neg_mem hxy

theorem orthogonal_lagrangian :
    (X.bd.middleForm m hm).orthogonal (X.lagrangian m) = X.lagrangian m :=
  le_antisymm (fun u hu ↦ X.mem_lagrangian_of_forall m hm u hu)
    fun u hu v hv ↦ X.lagrangian_isotropic m hm v hv u hu

include hm in

theorem two_mul_finrank_lagrangian :
    2 * Module.finrank ℚ (X.lagrangian m) = Module.finrank ℚ (X.bd.middle m) := by
  have h₁ := LinearMap.BilinForm.finrank_orthogonal (X.bd.middleForm_nondegenerate m hm)
    (X.lagrangian m)
  have h₂ := Submodule.finrank_le (X.lagrangian m)
  rw [X.orthogonal_lagrangian m hm] at h₁
  omega

theorem sign_bd [Finite G] (he : Even m) : X.bd.sign m hm = 0 :=
  ratEquivariantSignature_eq_zero_of_isotropic (X.bd.isInvariantForm_middleForm m hm he)
    (X.lagrangian_le_comap m) (X.lagrangian_isotropic m hm) (X.two_mul_finrank_lagrangian m hm)

end SymPair

namespace SymPoincare

variable {G S : Type} [Group G] [MulAction G S] [Fintype S] [DecidableEq S] [Finite G] {N : ℤ}
  (m : ℤ) (hm : m = N - m)

theorem sign_eq_zero_of_nullCobordant {P : LTheory.SymPoincare (LTheory.PermRep.inv G S) N} (hP : LTheory.NullCobordant P)
    (he : Even m) : P.sign m hm = 0 := by
  obtain ⟨X, rfl⟩ := hP
  exact X.sign_bd m hm he

theorem sign_eq_of_cobordant {P Q : LTheory.SymPoincare (LTheory.PermRep.inv G S) N} (h : LTheory.Cobordant P Q) (he : Even m) :
    P.sign m hm = Q.sign m hm := by
  obtain ⟨b, hb⟩ := h
  have := sign_eq_zero_of_nullCobordant m hm hb he
  rwa [sign_sum _ _ m hm _ he, sign_neg _ m hm he, add_neg_eq_zero] at this

end SymPoincare

section RatSign

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℚ V₁] [FiniteDimensional ℚ V₁]
  [AddCommGroup V₂] [Module ℚ V₂] [FiniteDimensional ℚ V₂] {b₁ : BilinForm ℚ V₁}
  {b₂ : BilinForm ℚ V₂}

theorem ratSignature_congr (hb₁ : b₁.IsSymm) (hnd₁ : b₁.Nondegenerate) (hb₂ : b₂.IsSymm)
    (hnd₂ : b₂.Nondegenerate) (e : V₁ ≃ₗ[ℚ] V₂) (he : ∀ v w, b₂ (e v) (e w) = b₁ v w) :
    HSFormal.ratSignature b₂ = HSFormal.ratSignature b₁ := by
  have h := ratEquivariantSignature_congr (G := Unit) (ρ₁ := 1) (ρ₂ := 1)
    ⟨hb₁, hnd₁, fun _ _ _ ↦ rfl⟩ e (fun _ _ ↦ rfl) he
  have h₁ := ratEquivariantSignature_one (G := Unit) (ρ := 1) hb₁ hnd₁ fun _ _ _ ↦ rfl
  have h₂ := ratEquivariantSignature_one (G := Unit) (ρ := 1) hb₂ hnd₂ fun _ _ _ ↦ rfl
  exact_mod_cast h₂.symm.trans ((congrFun h 1).trans h₁)

end RatSign

namespace PermRep

variable {G S : Type} [Group G] [MulAction G S] [Fintype S] [DecidableEq S] {N : ℤ}

variable (G S) in

protected def forget : PermRep.invCat G S ⟶ PermRep.invCat Unit S where
  F :=
    { obj X := ⟨X.rank⟩
      map f := ⟨f.1, fun _ _ _ _ _ ↦ rfl⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  additive := ⟨rfl⟩
  map_star _ := rfl

@[simp] lemma forget_F_obj_rank : ∀ (G S : Type) [Group G] [MulAction G S] [Fintype S] [DecidableEq S] (X : (HSFormal.LTheory.PermRep.invCat G S).carrier), ((HSFormal.LTheory.PermRep.forget G S).F.obj X).rank = X.rank := by intros; rfl
lemma toLin_eqToHom_map_forget (P : LTheory.SymPoincare (LTheory.PermRep.inv G S) N) {a b : ℤ} (h : a = b)
    (v : ((Compression.dualComplex (LTheory.PermRep.inv G S) N P.C).X a).Sp) :
    PermRep.toLin (eqToHom (congrArg (Compression.dualComplex (PermRep.inv Unit S) N (P.map (PermRep.forget G S)).C).X h)) v =
      PermRep.toLin (eqToHom (congrArg (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C).X h)) v := by
  subst h
  simp
  erw [toLin_id]

private def middleForget (P : LTheory.SymPoincare (LTheory.PermRep.inv G S) N) (m : ℤ) :
    (P.map (PermRep.forget G S)).middle m ≃ₗ[ℚ] P.middle m :=
  LinearEquiv.refl ℚ (P.middle m)

lemma middleForm_middleForget (P : LTheory.SymPoincare (LTheory.PermRep.inv G S) N) (m : ℤ) (hm : m = N - m)
    (u v : (P.map (PermRep.forget G S)).middle m) :
    P.middleForm m hm (middleForget P m u) (middleForget P m v) =
      (P.map (PermRep.forget G S)).middleForm m hm u v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change PermRep.pairing m hm P.φ x.1 y.1 = PermRep.pairing m hm (P.map (PermRep.forget G S)).φ x.1 y.1
  erw [pairing_apply, pairing_apply, toLin_eqToHom_map_forget P hm]
  rfl

variable [Finite G]

theorem sign_map_forget_one (m : ℤ) (hm : m = N - m) (he : Even m)
    (P : LTheory.SymPoincare (LTheory.PermRep.inv G S) N) : (P.map (PermRep.forget G S)).sign m hm 1 = P.sign m hm 1 := by
  rw [LTheory.SymPoincare.sign_one _ m hm he]
  erw [LTheory.SymPoincare.sign_one _ m hm he]
  have h₁ := P.isInvariantForm_middleForm m hm he
  have h₂ := (P.map (PermRep.forget G S)).isInvariantForm_middleForm m hm he
  exact congrArg _ (ratSignature_congr h₂.isSymm h₂.nondegenerate h₁.isSymm h₁.nondegenerate
    (middleForget P m) (middleForm_middleForget P m hm)).symm

protected def signHom (m : ℤ) (hm : m = N - m) (he : Even m) : LTheory.Lconc (PermRep.invCat G S) N →+ (G → ℂ) :=
  LTheory.Lconc.lift (fun P ↦ LTheory.SymPoincare.sign P m hm) (fun P Q _ ↦ P.sign_sum Q m hm _ he)
    fun _ hP ↦ LTheory.SymPoincare.sign_eq_zero_of_nullCobordant m hm hP he

@[simp]
lemma signHom_cls (m : ℤ) (hm : m = N - m) (he : Even m) (P : LTheory.SymPoincare (PermRep.invCat G S).inv N) :
    PermRep.signHom m hm he (LTheory.Lconc.cls P) = P.sign m hm :=
  LTheory.Lconc.lift_cls _ _ _ P

theorem signHom_cls_one (m : ℤ) (hm : m = N - m) (he : Even m)
    (P : LTheory.SymPoincare (PermRep.invCat G S).inv N) :
    PermRep.signHom m hm he (LTheory.Lconc.cls P) 1 = HSFormal.ratSignature (P.middleForm m hm) := by
  rw [signHom_cls, P.sign_one m hm he]

theorem signHom_map_forget_one (m : ℤ) (hm : m = N - m) (he : Even m)
    (x : LTheory.Lconc (PermRep.invCat G S) N) :
    PermRep.signHom m hm he (LTheory.Lconc.map (PermRep.forget G S) x) 1 = PermRep.signHom m hm he x 1 := by
  obtain ⟨P, rfl⟩ := LTheory.Lconc.cls_surjective x
  rw [LTheory.Lconc.map_cls, signHom_cls, signHom_cls]
  exact sign_map_forget_one m hm he P

protected abbrev sign₄Hom : LTheory.Lconc (PermRep.invCat G S) 4 →+ (G → ℂ) :=
  PermRep.signHom 2 (by norm_num) even_two

end PermRep

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.SeqDual
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Filter Matrix CategoryTheory CategoryTheory.Limits HSFormal.Compression HSFormal.LTheory
open scoped ENNReal Topology

universe u

section Inv

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) (X : Type u) [MulAction H X] [PseudoEMetricSpace X]

protected def asymptoticObjInvolution : Compression.StrictInvolution (HSFormal.AsymptoticObject π X) where
  star := HSFormal.AsymptoticObject.transpose
  star_comp := HSFormal.AsymptoticObject.transpose_comp
  star_id _ := HSFormal.AsymptoticObject.transpose_id
  star_add := HSFormal.AsymptoticObject.transpose_add
  star_star := HSFormal.AsymptoticObject.transpose_transpose

@[simp] lemma asymptoticObjInvolution_star.{_lu0, _lu1} : ∀ {H : Type _lu1} [Group.{_lu1} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] (π : (i : ℕ) → MonoidHom.{0, _lu1} (G i) H) (X : Type _lu0) [MulAction.{_lu1, _lu0} H X] [PseudoEMetricSpace.{_lu0} X] {X_1 Y : HSFormal.AsymptoticObject.{_lu0, _lu1} π X} (f : Quiver.Hom.{0, _lu0} X_1 Y), Eq.{1} (HSFormal.Compression.StrictInvolution.star.{_lu0, 0} (HSFormal.Cubical.asymptoticObjInvolution.{_lu0, _lu1} π X) f) (HSFormal.AsymptoticObject.transpose.{_lu0, _lu1} f) := by intros; rfl
end Inv

section InvQuot

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) (X : Type) [MulAction H X] [PseudoEMetricSpace X]

protected def asymptoticQuotInv :
    LTheory.InvFunctor (Cubical.asymptoticObjInvolution π X) (LTheory.asymptoticInvCat π X).inv where
  F := HSFormal.AsymptoticCategory.functor
  additive := HSFormal.AsymptoticCategory.functor_additive
  map_star _ := rfl

theorem asymptoticQuotInv_F : (Cubical.asymptoticQuotInv π X).F = HSFormal.AsymptoticCategory.functor := rfl

end InvQuot

namespace BasedComplex

section PropTendsto

variable {X : Type*} [PseudoEMetricSpace X] {C D : ℕ → Cubical.BasedComplex} {a : ∀ i, (C i).X → X}
  {b : ∀ i, (D i).X → X}

theorem PropTendsto.transpose {u : ∀ i, Matrix (D i).X (C i).X ℚ} (hu : BasedComplex.PropTendsto u a b) :
    BasedComplex.PropTendsto (fun i ↦ (u i)ᵀ) b a := by
  simpa [BasedComplex.PropTendsto, prop_transpose] using hu

theorem PropTendsto.diagonal (v : ∀ i, (C i).X → ℚ) :
    BasedComplex.PropTendsto (fun i ↦ Matrix.diagonal (v i)) a a :=
  tendsto_zero_of_forall_eq_zero fun _ ↦ prop_diagonal _ _

theorem PropTendsto.sgn : BasedComplex.PropTendsto (fun i ↦ (C i).sgn) a a := BasedComplex.PropTendsto.diagonal _

theorem PropTendsto.eps (N : ℕ) : BasedComplex.PropTendsto (fun i ↦ (C i).eps N) a a := BasedComplex.PropTendsto.diagonal _

end PropTendsto

namespace ControlledSeq

variable {X : Type u} [PseudoEMetricSpace X] {A B B' : BasedComplex.ControlledSeq X} {N : ℕ}

theorem Hom.ext_f {F F' : ControlledSeq.Hom A B} (h : ∀ i, F.f i = F'.f i) : F = F' := by
  cases F; cases F'; congr; exact funext h

protected def Htpy.congr {F G F' G' : ControlledSeq.Hom A B} (K : ControlledSeq.Htpy F G) (hF : F = F') (hG : G = G') : ControlledSeq.Htpy F' G' :=
  hF ▸ hG ▸ K

protected abbrev DimLE (A : BasedComplex.ControlledSeq X) (N : ℕ) : Prop := ∀ i, (A.C i).DimLE N

@[simp] theorem dual_C (hN : A.DimLE N) (i : ℕ) : (A.dual N hN).C i = (A.C i).dual N (hN i) := rfl

@[simp] theorem dual_label (hN : A.DimLE N) : (A.dual N hN).label = A.label := rfl

theorem dimLE_dual (hN : A.DimLE N) : (A.dual N hN).DimLE N :=
  fun i ↦ Cubical.BasedComplex.dimLE_dual (hN i)

protected def Hom.dual (F : ControlledSeq.Hom A B) (N : ℕ) (hA : A.DimLE N) (hB : B.DimLE N) :
    ControlledSeq.Hom (B.dual N hB) (A.dual N hA) :=
  ⟨fun i ↦ (F.f i).dual N (hA i) (hB i), BasedComplex.PropTendsto.transpose F.tendsto⟩

@[simp] lemma Hom.dual_f.{_lu0} : ∀ {X : Type _lu0} [PseudoEMetricSpace.{_lu0} X] {A B : HSFormal.Cubical.BasedComplex.ControlledSeq.{_lu0} X} (F : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.{_lu0} A B) (N : ℕ) (hA : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{_lu0} A N) (hB : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{_lu0} B N) (i : ℕ), Eq.{1} (HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.f.{_lu0} (HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.dual.{_lu0} F N hA hB) i) ((HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.f.{_lu0} F i).dual N (hA i) (hB i)) := by intros; rfl
theorem Hom.dual_comp (G : ControlledSeq.Hom B B') (F : ControlledSeq.Hom A B) (hA : A.DimLE N) (hB : B.DimLE N)
    (hB' : B'.DimLE N) : (G.comp F).dual N hA hB' = (F.dual N hA hB).comp (G.dual N hB hB') :=
  ControlledSeq.Hom.ext_f fun _ ↦ Cubical.BasedComplex.Hom.dual_comp _ _ _ _ _

theorem Hom.dual_id (hA : A.DimLE N) : (ControlledSeq.Hom.id A).dual N hA hA = ControlledSeq.Hom.id (A.dual N hA) :=
  ControlledSeq.Hom.ext_f fun _ ↦ Cubical.BasedComplex.Hom.dual_id _

protected def Htpy.dual {F G : ControlledSeq.Hom A B} (K : ControlledSeq.Htpy F G) (hA : A.DimLE N) (hB : B.DimLE N) :
    ControlledSeq.Htpy (F.dual N hA hB) (G.dual N hA hB) :=
  ⟨fun i ↦ (K.h i).dual (hA i) (hB i), (K.tendsto.transpose.mul BasedComplex.PropTendsto.sgn).smul _⟩

@[simp] lemma Htpy.dual_h.{_lu0} : ∀ {X : Type _lu0} [PseudoEMetricSpace.{_lu0} X] {A B : HSFormal.Cubical.BasedComplex.ControlledSeq.{_lu0} X} {N : ℕ} {F G : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.{_lu0} A B} (K : HSFormal.Cubical.BasedComplex.ControlledSeq.Htpy.{_lu0} F G) (hA : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{_lu0} A N) (hB : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{_lu0} B N) (i : ℕ), Eq.{1} (HSFormal.Cubical.BasedComplex.ControlledSeq.Htpy.h.{_lu0} (HSFormal.Cubical.BasedComplex.ControlledSeq.Htpy.dual.{_lu0} K hA hB) i) ((HSFormal.Cubical.BasedComplex.ControlledSeq.Htpy.h.{_lu0} K i).dual (hA i) (hB i)) := by intros; rfl
protected def HtpyEquiv.dual (e : ControlledSeq.HtpyEquiv A B) (hA : A.DimLE N) (hB : B.DimLE N) :
    ControlledSeq.HtpyEquiv (B.dual N hB) (A.dual N hA) where
  hom := e.hom.dual N hA hB
  inv := e.inv.dual N hB hA
  homInv := (e.invHom.dual hB hB).congr (ControlledSeq.Hom.dual_comp _ _ _ _ _) (ControlledSeq.Hom.dual_id _)
  invHom := (e.homInv.dual hA hA).congr (ControlledSeq.Hom.dual_comp _ _ _ _ _) (ControlledSeq.Hom.dual_id _)

protected def transpose (hA : A.DimLE N) (hB : B.DimLE N) (φ : ControlledSeq.Hom (A.dual N hA) B) :
    ControlledSeq.Hom (B.dual N hB) A :=
  ⟨fun i ↦ Cubical.BasedComplex.transpose (hA i) (hB i) (φ.f i),
    (BasedComplex.PropTendsto.eps N).mul (BasedComplex.PropTendsto.transpose φ.tendsto)⟩

@[simp] lemma transpose_f.{_lu0} : ∀ {X : Type _lu0} [PseudoEMetricSpace.{_lu0} X] {A B : HSFormal.Cubical.BasedComplex.ControlledSeq.{_lu0} X} {N : ℕ} (hA : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{_lu0} A N) (hB : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{_lu0} B N) (φ : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.{_lu0} (HSFormal.Cubical.BasedComplex.ControlledSeq.dual.{_lu0} A N hA) B) (i : ℕ), Eq.{1} (HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.f.{_lu0} (HSFormal.Cubical.BasedComplex.ControlledSeq.transpose.{_lu0} hA hB φ) i) (HSFormal.Cubical.BasedComplex.transpose (hA i) (hB i) (HSFormal.Cubical.BasedComplex.ControlledSeq.Hom.f.{_lu0} φ i)) := by intros; rfl
@[simp]
theorem transpose_transpose (hA : A.DimLE N) (hB : B.DimLE N) (φ : ControlledSeq.Hom (A.dual N hA) B) :
    ControlledSeq.transpose hB hA (ControlledSeq.transpose hA hB φ) = φ :=
  ControlledSeq.Hom.ext_f fun _ ↦ Cubical.BasedComplex.transpose_transpose _ _ _

protected def IsSymm (hN : A.DimLE N) (φ : ControlledSeq.Hom (A.dual N hN) A) : Prop :=
  ∀ i, Cubical.BasedComplex.IsSymm (hN i) (φ.f i)

theorem isSymm_iff_transpose_eq (hN : A.DimLE N) (φ : ControlledSeq.Hom (A.dual N hN) A) :
    ControlledSeq.IsSymm hN φ ↔ ControlledSeq.transpose hN hN φ = φ :=
  ⟨fun h ↦ ControlledSeq.Hom.ext_f h, fun h i ↦ congrArg (fun F : ControlledSeq.Hom _ _ ↦ F.f i) h⟩

section Asymptotic

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} [MulAction H X] [IsIsometricSMul H X]

theorem hom_eq_of_block {u v : ∀ i, Matrix (B.C i).X (A.C i).X ℚ} (hu hv) {r r' : ℤ}
    (h : ∀ i κ σ, ((A.C i).deg σ : ℤ) = r → ((B.C i).deg κ : ℤ) = r' → u i κ σ = v i κ σ) :
    ControlledSeq.hom π u hu r r' = ControlledSeq.hom π v hv r r' :=
  HSFormal.AsymptoticObject.hom_ext fun i ↦ by
    rw [hom_val, hom_val]
    congr 1
    ext k' k
    exact h i _ _ ((BasedComplex.cellEquiv (A.C i) r).symm k).2 ((BasedComplex.cellEquiv (B.C i) r').symm k').2

theorem transpose_hom (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu) (r r' : ℤ) :
    HSFormal.AsymptoticObject.transpose (ControlledSeq.hom π u hu r r') =
      ControlledSeq.hom π (fun i ↦ (u i)ᵀ) (BasedComplex.PropTendsto.transpose hu) r' r :=
  HSFormal.AsymptoticObject.hom_ext fun i ↦ by
    rw [HSFormal.AsymptoticObject.transpose_val, hom_val, hom_val, sheet_transpose, inv_one]
    rfl

theorem smul_hom (c : ℚ) (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu) (r r' : ℤ) :
    c • ControlledSeq.hom π u hu r r' = ControlledSeq.hom π (fun i ↦ c • u i) (hu.smul c) r r' :=
  HSFormal.AsymptoticObject.hom_ext fun i ↦ by
    rw [HSFormal.AsymptoticObject.smul_val, hom_val, hom_val, ← sheet_smul]
    rfl

theorem units_smul_hom (c : ℤˣ) (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu) (r r' : ℤ) :
    c • ControlledSeq.hom π u hu r r' = ControlledSeq.hom π (fun i ↦ (((c : ℤ) : ℚ)) • u i) (hu.smul _) r r' := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, smul_hom]

theorem eqToHom_toComplex_X (A : BasedComplex.ControlledSeq X) {a b : ℤ} (h : a = b) :
    eqToHom (congrArg (A.toComplex π).X h) =
      ControlledSeq.hom (A := A) (B := A) π (fun _ ↦ 1) BasedComplex.PropTendsto.one a b := by
  subst h
  rw [eqToHom_refl, hom_one]

theorem Hom.toComplex_congr {F F' : ControlledSeq.Hom A B} (h : ∀ i, (F.f i).f = (F'.f i).f) :
    F.toComplex π = F'.toComplex π := by
  ext r
  exact hom_congr (funext h) F.tendsto F'.tendsto r r

theorem eq_of_one_ne_zero {α : Type*} [DecidableEq α] {κ σ : α}
    (h : (1 : Matrix α α ℚ) κ σ ≠ 0) : κ = σ := by
  by_contra h'; exact h (one_apply_ne h')

theorem deg_dual_iff (hN : A.DimLE N) {i : ℕ} (σ : (A.C i).X) {r : ℤ} :
    ((A.C i).deg σ : ℤ) = N - r ↔ (((A.dual N hN).C i).deg σ : ℤ) = r := by
  have := hN i σ
  change _ ↔ ((N - (A.C i).deg σ : ℕ) : ℤ) = r
  omega

variable (π) in

protected def dualIso (A : BasedComplex.ControlledSeq X) (N : ℕ) (hN : A.DimLE N) :
    Compression.dualComplex (Cubical.asymptoticObjInvolution π X) N (A.toComplex π) ≅ (A.dual N hN).toComplex π :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r ↦
      { hom := ControlledSeq.hom (A := A) (B := A.dual N hN) π (fun i ↦ (1 : Matrix (A.C i).X (A.C i).X ℚ))
          BasedComplex.PropTendsto.one (N - r) r
        inv := ControlledSeq.hom (A := A.dual N hN) (B := A) π (fun i ↦ (1 : Matrix (A.C i).X (A.C i).X ℚ))
          BasedComplex.PropTendsto.one r (N - r)
        hom_inv_id := by
          erw [hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
            obtain rfl := eq_of_one_ne_zero h; exact (deg_dual_iff hN κ).mp hσ]
          exact (hom_congr (funext fun _ ↦ Matrix.one_mul _) _ _ _ _).trans hom_one
        inv_hom_id := by
          erw [hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
            obtain rfl := eq_of_one_ne_zero h; exact (deg_dual_iff hN κ).mpr hσ]
          exact (hom_congr (funext fun _ ↦ Matrix.one_mul _) _ _ _ _).trans hom_one })
    (fun r r' h ↦ by
      change r' + 1 = r at h
      change ControlledSeq.hom (A := A) (B := A.dual N hN) π (fun i ↦ (1 : Matrix (A.C i).X (A.C i).X ℚ))
          BasedComplex.PropTendsto.one (N - r) r ≫ ControlledSeq.hom π _ (A.dual N hN).tendsto_d r r' =
        (r.negOnePow • HSFormal.AsymptoticObject.transpose (ControlledSeq.hom π _ A.tendsto_d (N - r') (N - r))) ≫
          ControlledSeq.hom (A := A) (B := A.dual N hN) π (fun i ↦ (1 : Matrix (A.C i).X (A.C i).X ℚ))
            BasedComplex.PropTendsto.one (N - r') r'
      erw [transpose_hom, units_smul_hom, hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
          obtain rfl := eq_of_one_ne_zero h; exact (deg_dual_iff hN κ).mp hσ,
        hom_comp _ _ _ _ fun i κ σ h hσ ↦ ?_]
      · refine hom_eq_of_block _ _ fun i κ σ hσ hκ ↦ ?_
        have hle := hN i σ
        rw [Matrix.mul_one, Matrix.one_mul]
        change ((A.C i).dual N (hN i)).d κ σ = _
        rw [dual_d_apply, Matrix.smul_apply, transpose_apply,
          Cubical.MatRealization.negOnePow_cast_eq (k := (A.C i).deg σ) (by omega), smul_eq_mul,
          mul_assoc]
      · rw [Matrix.smul_apply, transpose_apply] at h
        have := (A.C i).d_deg σ κ (right_ne_zero_of_mul h)
        omega)

theorem dualIso_hom_f (A : BasedComplex.ControlledSeq X) (N : ℕ) (hN : A.DimLE N) (r : ℤ) :
    (ControlledSeq.dualIso π A N hN).hom.f r =
      ControlledSeq.hom (A := A) (B := A.dual N hN) π (fun i ↦ (1 : Matrix (A.C i).X (A.C i).X ℚ))
        BasedComplex.PropTendsto.one (N - r) r := rfl

theorem dualIso_inv_f (A : BasedComplex.ControlledSeq X) (N : ℕ) (hN : A.DimLE N) (r : ℤ) :
    (ControlledSeq.dualIso π A N hN).inv.f r =
      ControlledSeq.hom (A := A.dual N hN) (B := A) π (fun i ↦ (1 : Matrix (A.C i).X (A.C i).X ℚ))
        BasedComplex.PropTendsto.one r (N - r) := rfl

theorem Htpy.toHomotopy_hom {F G : ControlledSeq.Hom A B} (K : ControlledSeq.Htpy F G) (r r' : ℤ) :
    (K.toHomotopy π).hom r r' = ControlledSeq.hom π (fun i ↦ (K.h i).h) K.tendsto r r' := rfl

set_option maxHeartbeats 1000000 in

theorem dualHom_toComplex (F : ControlledSeq.Hom A B) (N : ℕ) (hA : A.DimLE N) (hB : B.DimLE N) :
    Compression.dualHom (Cubical.asymptoticObjInvolution π X) N (F.toComplex π) =
      (ControlledSeq.dualIso π B N hB).hom ≫ (F.dual N hA hB).toComplex π ≫ (ControlledSeq.dualIso π A N hA).inv := by
  ext r
  simp only [HomologicalComplex.comp_f, dualHom_f, asymptoticObjInvolution_star, ControlledSeq.Hom.toComplex_f,
    dualIso_hom_f, dualIso_inv_f, transpose_hom]
  erw [hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
      exact (((F.f i).dual N (hA i) (hB i)).deg0 κ σ h).trans ((add_zero _).trans hσ),
    hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
      obtain rfl := eq_of_one_ne_zero h; exact (deg_dual_iff hB κ).mp hσ]
  exact hom_congr (funext fun i ↦ by simp) _ _ _ _

set_option maxHeartbeats 1000000 in

theorem dualHomotopy_toHomotopy_hom {F G : ControlledSeq.Hom A B} (K : ControlledSeq.Htpy F G) (hA : A.DimLE N)
    (hB : B.DimLE N) (r r' : ℤ) :
    (Compression.dualHomotopy (Cubical.asymptoticObjInvolution π X) N (K.toHomotopy π)).hom r r' =
      (ControlledSeq.dualIso π B N hB).hom.f r ≫ ((K.dual hA hB).toHomotopy π).hom r r' ≫
        (ControlledSeq.dualIso π A N hA).inv.f r' := by
  by_cases hr : r + 1 = r'
  swap
  · have h₁ := (Compression.dualHomotopy (Cubical.asymptoticObjInvolution π X) N (K.toHomotopy π)).zero r r'
      (by simpa using hr)
    have h₂ := ((K.dual hA hB).toHomotopy π).zero r r' (by simpa using hr)
    rw [h₁, h₂, zero_comp, comp_zero]
  subst hr
  simp only [dualHomotopy_hom, ControlledSeq.Htpy.toHomotopy_hom, asymptoticObjInvolution_star, transpose_hom,
    dualIso_hom_f, dualIso_inv_f]
  erw [units_smul_hom, hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
      exact (((K.h i).dual (hA i) (hB i)).deg1 κ σ h).trans (congrArg (· + 1) hσ),
    hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
      obtain rfl := eq_of_one_ne_zero h; exact (deg_dual_iff hB κ).mp hσ]
  refine hom_eq_of_block _ _ fun i κ σ hσ hκ ↦ ?_
  simp only [Matrix.mul_one, Matrix.one_mul, ControlledSeq.Htpy.dual_h, Cubical.BasedComplex.Htpy.dual, Matrix.smul_apply,
    transpose_apply, BasedComplex.sgn, mul_diagonal, smul_eq_mul]
  rw [Int.negOnePow_succ, Units.val_neg, Int.cast_neg,
    Cubical.MatRealization.negOnePow_cast_eq (k := (B.C i).deg σ) hσ]
  ring

variable (π) in

protected def dualityMap (hA : A.DimLE N) (φ : ControlledSeq.Hom (A.dual N hA) B) :
    Compression.dualComplex (Cubical.asymptoticObjInvolution π X) N (A.toComplex π) ⟶ B.toComplex π :=
  (ControlledSeq.dualIso π A N hA).hom ≫ φ.toComplex π

theorem dualityMap_f (hA : A.DimLE N) (φ : ControlledSeq.Hom (A.dual N hA) B) (r : ℤ) :
    (ControlledSeq.dualityMap π hA φ).f r = ControlledSeq.hom (A := A) (B := B) π (fun i ↦ (φ.f i).f) φ.tendsto (N - r) r := by
  erw [ControlledSeq.dualityMap, HomologicalComplex.comp_f, dualIso_hom_f, ControlledSeq.Hom.toComplex_f,
    hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
      obtain rfl := eq_of_one_ne_zero h; exact (deg_dual_iff hA κ).mp hσ]
  exact hom_congr (funext fun _ ↦ Matrix.mul_one _) _ _ _ _

theorem transposeHom_dualityMap (hA : A.DimLE N) (hB : B.DimLE N) (φ : ControlledSeq.Hom (A.dual N hA) B) :
    LTheory.transposeHom (Cubical.asymptoticObjInvolution π X) N (ControlledSeq.dualityMap π hA φ) =
      ControlledSeq.dualityMap π hB (ControlledSeq.transpose hA hB φ) := by
  ext r
  erw [transposeHom_f, dualityMap_f, dualityMap_f, asymptoticObjInvolution_star, transpose_hom,
    eqToHom_toComplex_X A (sub_sub_cancel (N : ℤ) r), hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
      have h₁ := (φ.f i).deg0 σ κ h
      have h₂ := hA i κ
      change (((A.C i).deg κ : ℕ) : ℤ) = N - (N - r)
      change ((B.C i).deg σ : ℤ) = ((N - (A.C i).deg κ : ℕ) : ℤ) + 0 at h₁
      omega, units_smul_hom]
  refine hom_eq_of_block _ _ fun i κ σ hσ hκ ↦ ?_
  have hle := hA i κ
  have hc : (((r * (N - r)).negOnePow : ℤˣ) : ℤ) =
      (((((A.C i).deg κ * (N - (A.C i).deg κ) : ℕ) : ℤ).negOnePow : ℤˣ) : ℤ) := by
    congr 2; push_cast [Nat.cast_sub hle]; rw [hκ]
  simp only [Matrix.smul_apply, Matrix.one_mul, transpose_apply, smul_eq_mul, hc,
    Int.cast_negOnePow_natCast, transpose_f, Cubical.BasedComplex.transpose_f_apply,
    ← eps_eq_neg_one_pow (A.C i) (hA i)]

theorem isStrictSymm_dualityMap {hN : A.DimLE N} {φ : ControlledSeq.Hom (A.dual N hN) A} (h : ControlledSeq.IsSymm hN φ) :
    LTheory.IsStrictSymm (Cubical.asymptoticObjInvolution π X) N (ControlledSeq.dualityMap π hN φ) := by
  rw [LTheory.IsStrictSymm, transposeHom_dualityMap, (isSymm_iff_transpose_eq hN φ).mp h]

end Asymptotic

section AsymptoticQuot

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) {Y : Type} [MulAction H Y] [PseudoEMetricSpace Y] [IsIsometricSMul H Y]

private def dualIsoQuot (A : BasedComplex.ControlledSeq Y) (N : ℕ) (hN : A.DimLE N) :
    Compression.dualComplex (LTheory.asymptoticInvCat π Y).inv N ((Cubical.asymptoticQuotInv π Y).mapC (A.toComplex π)) ≅
      (Cubical.asymptoticQuotInv π Y).mapC ((A.dual N hN).toComplex π) :=
  ((Cubical.asymptoticQuotInv π Y).mapDualIso N (A.toComplex π)).symm ≪≫
    ((Cubical.asymptoticQuotInv π Y).F.mapHomologicalComplex _).mapIso (ControlledSeq.dualIso π A N hN)

theorem dualIsoQuot_hom_f (A : BasedComplex.ControlledSeq Y) (N : ℕ) (hN : A.DimLE N) (r : ℤ) :
    (dualIsoQuot π A N hN).hom.f r =
      HSFormal.AsymptoticCategory.functor.map ((ControlledSeq.dualIso π A N hN).hom.f r) := by
  simp [dualIsoQuot, asymptoticQuotInv_F]
  erw [Iso.trans_hom, HomologicalComplex.comp_f, Iso.symm_hom, LTheory.InvFunctor.mapDualIso_inv_f,
    Category.id_comp]
  rfl

end AsymptoticQuot

protected structure SymDuality (A : BasedComplex.ControlledSeq X) (N : ℕ) (hN : A.DimLE N) extends
    BasedComplex.ControlledSeq.HtpyEquiv (A.dual N hN) A where
  symm : ControlledSeq.IsSymm hN toHtpyEquiv.hom

namespace SymDuality

variable {hN : A.DimLE N}

protected def ofSeq (Φ : ∀ i, Cubical.BasedComplex.SymDuality (A.C i) N (hN i))
    (hφ : BasedComplex.PropTendsto (fun i ↦ (Φ i).hom.f) A.label A.label)
    (hψ : BasedComplex.PropTendsto (fun i ↦ (Φ i).inv.f) A.label A.label)
    (h₁ : BasedComplex.PropTendsto (fun i ↦ (Φ i).homInv.h) A.label A.label)
    (h₂ : BasedComplex.PropTendsto (fun i ↦ (Φ i).invHom.h) A.label A.label) : A.SymDuality N hN where
  hom := ⟨fun i ↦ (Φ i).hom, hφ⟩
  inv := ⟨fun i ↦ (Φ i).inv, hψ⟩
  homInv := ⟨fun i ↦ (Φ i).homInv, h₁⟩
  invHom := ⟨fun i ↦ (Φ i).invHom, h₂⟩
  symm i := (Φ i).symm

private def ofFlip (e : BasedComplex.ControlledSeq.HtpyEquiv (A.dual N hN) A)
    (U : ControlledSeq.Htpy e.hom (ControlledSeq.transpose hN hN e.hom)) : A.SymDuality N hN :=
  SymDuality.ofSeq (fun i ↦ Cubical.BasedComplex.SymDuality.ofFlip ⟨e.hom.f i, e.inv.f i, e.homInv.h i, e.invHom.h i⟩
      (U.h i))
    ((e.hom.tendsto.add (ControlledSeq.transpose hN hN e.hom).tendsto).smul (1 / 2)) e.inv.tendsto
    ((e.inv.tendsto.mul (U.tendsto.smul (1 / 2)).neg).add e.homInv.tendsto)
    (((U.tendsto.smul (1 / 2)).neg.mul e.inv.tendsto).add e.invHom.tendsto)

theorem ofFlip_hom_f (e : BasedComplex.ControlledSeq.HtpyEquiv (A.dual N hN) A)
    (U : ControlledSeq.Htpy e.hom (ControlledSeq.transpose hN hN e.hom)) (i : ℕ) :
    (ofFlip e U).hom.f i = BasedComplex.sym (hN i) (e.hom.f i) := rfl

theorem ofFlip_inv (e : BasedComplex.ControlledSeq.HtpyEquiv (A.dual N hN) A)
    (U : ControlledSeq.Htpy e.hom (ControlledSeq.transpose hN hN e.hom)) : (ofFlip e U).inv = e.inv := rfl

protected def term (P : A.SymDuality N hN) (i : ℕ) : Cubical.BasedComplex.SymDuality (A.C i) N (hN i) where
  hom := P.hom.f i
  inv := P.inv.f i
  homInv := P.homInv.h i
  invHom := P.invHom.h i
  symm := P.symm i

section Asymptotic

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) [MulAction H X] [IsIsometricSMul H X]

theorem supportedIn_id (hN : A.DimLE N) :
    LTheory.SupportedIn (𝟙 (A.toComplex π)) 0 N := fun r hr ↦ by
  rw [HomologicalComplex.id_f]
  change 𝟙 (A.obj π r) = 0
  rw [← hom_one (A := A) (π := π) (r := r)]
  refine hom_eq_zero _ _ fun i κ σ hσ _ ↦ ?_
  have := hN i σ
  omega

protected abbrev symPoincareObj (P : A.SymDuality N hN) : LTheory.SymPoincare (Cubical.asymptoticObjInvolution π X) N where
  C := A.toComplex π
  p := 𝟙 _
  p_idem := by simp
  support := supportedIn_id π hN
  φ := ControlledSeq.dualityMap π hN P.hom
  φ_kar := by simp
  symm := isStrictSymm_dualityMap P.symm
  poincare := by
    refine ⟨P.inv.toComplex π ≫ (ControlledSeq.dualIso π A N hN).inv, by simp, ⟨?_⟩, ⟨?_⟩⟩
    · refine LTheory.homotopyCongr (P.invHom.toHomotopy π) ?_ (ControlledSeq.Hom.toComplex_id A)
      rw [ControlledSeq.Hom.toComplex_comp]; simp [ControlledSeq.dualityMap]
    · refine LTheory.homotopyCongr (((P.homInv.toHomotopy π).compRight (ControlledSeq.dualIso π A N hN).inv).compLeft
        (ControlledSeq.dualIso π A N hN).hom) ?_ ?_
      · rw [ControlledSeq.Hom.toComplex_comp]; simp [ControlledSeq.dualityMap]
      · simp [ControlledSeq.Hom.toComplex_id]

theorem symPoincareObj_C (P : A.SymDuality N hN) : (P.symPoincareObj π).C = A.toComplex π := rfl

theorem symPoincareObj_φ (P : A.SymDuality N hN) :
    (P.symPoincareObj π).φ = ControlledSeq.dualityMap π hN P.hom := rfl

end Asymptotic

section InvCat

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) {Y : Type} [MulAction H Y] [PseudoEMetricSpace Y] [IsIsometricSMul H Y]
  {A : BasedComplex.ControlledSeq Y} {hN : A.DimLE N}

protected def symPoincare (P : A.SymDuality N hN) : LTheory.SymPoincare (LTheory.asymptoticInvCat π Y).inv N :=
  (P.symPoincareObj π).map (Cubical.asymptoticQuotInv π Y)

theorem symPoincare_C (P : A.SymDuality N hN) :
    (P.symPoincare π).C =
      (HSFormal.AsymptoticCategory.functor.mapHomologicalComplex _).obj (A.toComplex π) := rfl

private def extSymPoincare (Z : Set Y) (P : A.SymDuality N hN) :
    LTheory.SymPoincare (LTheory.exteriorInvCat π Z).inv N :=
  (P.symPoincare π).map (LTheory.supportKaroubiFiltration π Z).proj

end InvCat

end SymDuality

section Graph

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] {π : ∀ i, G i →* H}
  [MulAction H X] [IsIsometricSMul H X] {J : ℕ → Type*} {τ : ∀ i, J i → G i}

protected def GraphHom.dual (F : GraphHom π τ A B) (N : ℕ) (hA : A.DimLE N) (hB : B.DimLE N) :
    GraphHom π (fun i j ↦ (τ i j)⁻¹) (B.dual N hB) (A.dual N hA) :=
  ⟨fun i j ↦ (F.f i j).dual N (hA i) (hB i), by simpa using F.tendsto.transpose⟩

@[simp] lemma GraphHom.dual_f.{_lu0, _lu1, _lu2} : ∀ {X : Type _lu0} [PseudoEMetricSpace.{_lu0} X] {A B : HSFormal.Cubical.BasedComplex.ControlledSeq.{_lu0} X} {H : Type _lu1} [Group.{_lu1} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] {π : (i : ℕ) → MonoidHom.{0, _lu1} (G i) H} [MulAction.{_lu1, _lu0} H X] [IsIsometricSMul.{_lu1, _lu0} H X] {J : ℕ → Type _lu2} {τ : (i : ℕ) → J i → G i} (F : HSFormal.Cubical.BasedComplex.ControlledSeq.GraphHom.{_lu0, _lu1, _lu2} π τ A B) (N : ℕ) (hA : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{_lu0} A N) (hB : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{_lu0} B N) (i : ℕ) (j : J i), Eq.{1} (HSFormal.Cubical.BasedComplex.ControlledSeq.GraphHom.f.{_lu0, _lu1, _lu2} (HSFormal.Cubical.BasedComplex.ControlledSeq.GraphHom.dual.{_lu0, _lu1, _lu2} F N hA hB) i j) ((HSFormal.Cubical.BasedComplex.ControlledSeq.GraphHom.f.{_lu0, _lu1, _lu2} F i j).dual N (hA i) (hB i)) := by intros; rfl
protected def GraphHtpy.dual {F F' : GraphHom π τ A B} (K : GraphHtpy π F F') (hA : A.DimLE N)
    (hB : B.DimLE N) : GraphHtpy π (F.dual N hA hB) (F'.dual N hA hB) :=
  ⟨fun i j ↦ (K.h i j).dual (hA i) (hB i),
    ((K.tendsto.transpose.mul_right (BasedComplex.PropTendsto.sgn.on fun _ _ ↦ True)
      (Eventually.of_forall fun _ _ _ _ _ ↦ trivial)).smul fun _ _ ↦ -(-1 : ℚ) ^ N).congr
      (funext₂ fun _ _ ↦ (map_inv _ _).symm) rfl⟩

@[simp] lemma GraphHtpy.dual_h.{_lu0, _lu1, _lu2} : ∀ {X : Type _lu0} [PseudoEMetricSpace.{_lu0} X] {A B : HSFormal.Cubical.BasedComplex.ControlledSeq.{_lu0} X} {N : ℕ} {H : Type _lu1} [Group.{_lu1} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] {π : (i : ℕ) → MonoidHom.{0, _lu1} (G i) H} [MulAction.{_lu1, _lu0} H X] [IsIsometricSMul.{_lu1, _lu0} H X] {J : ℕ → Type _lu2} {τ : (i : ℕ) → J i → G i} {F F' : HSFormal.Cubical.BasedComplex.ControlledSeq.GraphHom.{_lu0, _lu1, _lu2} π τ A B} (K : HSFormal.Cubical.BasedComplex.ControlledSeq.GraphHtpy.{_lu0, _lu1, _lu2} π F F') (hA : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{_lu0} A N) (hB : HSFormal.Cubical.BasedComplex.ControlledSeq.DimLE.{_lu0} B N) (i : ℕ) (j : J i), Eq.{1} (HSFormal.Cubical.BasedComplex.ControlledSeq.GraphHtpy.h.{_lu0, _lu1, _lu2} (HSFormal.Cubical.BasedComplex.ControlledSeq.GraphHtpy.dual.{_lu0, _lu1, _lu2} K hA hB) i j) ((HSFormal.Cubical.BasedComplex.ControlledSeq.GraphHtpy.h.{_lu0, _lu1, _lu2} K i j).dual (hA i) (hB i)) := by intros; rfl
variable [∀ i, Fintype (G i)] [∀ i, Fintype (J i)]

set_option maxHeartbeats 1000000 in

theorem GraphHom.dualHom_toComplex (F : GraphHom π τ A B) (hA : A.DimLE N) (hB : B.DimLE N) :
    Compression.dualHom (Cubical.asymptoticObjInvolution π X) N (F.toComplex π) =
      (ControlledSeq.dualIso π B N hB).hom ≫ (F.dual N hA hB).toComplex π ≫ (ControlledSeq.dualIso π A N hA).inv := by
  ext r
  simp only [HomologicalComplex.comp_f, dualHom_f, asymptoticObjInvolution_star,
    GraphHom.toComplex_f, dualIso_hom_f, dualIso_inv_f, transpose_graphHom]
  erw [graphHom_comp_hom _ _ _ fun i j κ σ h hσ ↦ by
      exact (((F.f i j).dual N (hA i) (hB i)).deg0 κ σ h).trans ((add_zero _).trans hσ),
    hom_comp_graphHom _ _ _ fun i κ σ h hσ ↦ by
      obtain rfl := eq_of_one_ne_zero h; exact (deg_dual_iff hB κ).mp hσ]
  exact graphHom_congr rfl (funext₂ fun i j ↦ by simp) _ _ _ _

set_option maxHeartbeats 1000000 in

theorem GraphHtpy.dualHomotopy_toHomotopy_hom {F F' : GraphHom π τ A B} (K : GraphHtpy π F F')
    (hA : A.DimLE N) (hB : B.DimLE N) (r r' : ℤ) :
    (Compression.dualHomotopy (Cubical.asymptoticObjInvolution π X) N K.toHomotopy).hom r r' =
      (ControlledSeq.dualIso π B N hB).hom.f r ≫ (K.dual hA hB).toHomotopy.hom r r' ≫
        (ControlledSeq.dualIso π A N hA).inv.f r' := by
  by_cases hr : r + 1 = r'
  swap
  · have h₁ := (Compression.dualHomotopy (Cubical.asymptoticObjInvolution π X) N K.toHomotopy).zero r r'
      (by simpa using hr)
    have h₂ := (K.dual hA hB).toHomotopy.zero r r' (by simpa using hr)
    rw [h₁, h₂, zero_comp, comp_zero]
  subst hr
  change (r + 1).negOnePow • HSFormal.AsymptoticObject.transpose (graphHom π τ (fun i j ↦ (K.h i j).h)
      K.tendsto (N - (r + 1)) (N - r)) =
    ControlledSeq.hom (A := B) (B := B.dual N hB) π (fun i ↦ (1 : Matrix (B.C i).X (B.C i).X ℚ))
        BasedComplex.PropTendsto.one (N - r) r ≫
      graphHom π (fun i j ↦ (τ i j)⁻¹) (fun i j ↦ ((K.dual hA hB).h i j).h) (K.dual hA hB).tendsto
        r (r + 1) ≫
      ControlledSeq.hom (A := A.dual N hA) (B := A) π (fun i ↦ (1 : Matrix (A.C i).X (A.C i).X ℚ))
        BasedComplex.PropTendsto.one (r + 1) (N - (r + 1))
  erw [transpose_graphHom, Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, graphHom_smul,
    graphHom_comp_hom _ _ _ fun i j κ σ h hσ ↦ by
      exact (((K.h i j).dual (hA i) (hB i)).deg1 κ σ h).trans (congrArg (· + 1) hσ),
    hom_comp_graphHom _ _ _ fun i κ σ h hσ ↦ by
      obtain rfl := eq_of_one_ne_zero h; exact (deg_dual_iff hB κ).mp hσ]
  refine graphHom_eq_of_blockMat _ _ fun i j ↦ ?_
  ext k' k
  have hσ : ((B.C i).deg ((BasedComplex.cellEquiv (B.C i) (N - r)).symm k).1 : ℤ) = N - r :=
    ((BasedComplex.cellEquiv (B.C i) (N - r)).symm k).2
  simp only [BasedComplex.blockMat, submatrix_apply, Matrix.mul_one, Matrix.one_mul, GraphHtpy.dual_h,
    Cubical.BasedComplex.Htpy.dual, Matrix.smul_apply, transpose_apply, BasedComplex.sgn, mul_diagonal, smul_eq_mul]
  rw [Int.negOnePow_succ, Units.val_neg, Int.cast_neg,
    Cubical.MatRealization.negOnePow_cast_eq (k := (B.C i).deg _) hσ]
  ring

end Graph

section Compress

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} [MulAction H X] [IsIsometricSMul H X]

variable (π) in

private def toDualMap (hB : B.DimLE N) (ψ : ControlledSeq.Hom A (B.dual N hB)) :
    A.toComplex π ⟶ Compression.dualComplex (Cubical.asymptoticObjInvolution π X) N (B.toComplex π) :=
  ψ.toComplex π ≫ (ControlledSeq.dualIso π B N hB).inv

theorem toDualMap_f (hB : B.DimLE N) (ψ : ControlledSeq.Hom A (B.dual N hB)) (r : ℤ) :
    (toDualMap π hB ψ).f r = ControlledSeq.hom (A := A) (B := B) π (fun i ↦ (ψ.f i).f) ψ.tendsto r (N - r) := by
  erw [toDualMap, HomologicalComplex.comp_f, dualIso_inv_f, ControlledSeq.Hom.toComplex_f,
    hom_comp _ _ _ _ fun i κ σ h hσ ↦ by exact ((ψ.f i).deg0 κ σ h).trans ((add_zero _).trans hσ)]
  exact hom_congr (funext fun _ ↦ Matrix.one_mul _) _ _ _ _

variable {D D' : BasedComplex.ControlledSeq X} {far : ∀ i, (D.C i).X → Prop} {far' : ∀ i, (D'.C i).X → Prop}
  [∀ i, DecidablePred (far i)] [∀ i, DecidablePred (far' i)]
  {hfar : ∀ i, (D.C i).IsSub (far i)} {hfar' : ∀ i, (D'.C i).IsSub (far' i)}

theorem dimLE_quot (hD : D.DimLE N) : (D.quot far hfar).DimLE N := fun i σ ↦ hD i σ.1

theorem PropTendsto.quot {u : ∀ i, Matrix (D'.C i).X (D.C i).X ℚ}
    (hu : BasedComplex.PropTendsto u D.label D'.label) :
    BasedComplex.PropTendsto (fun i ↦ (u i).submatrix Subtype.val Subtype.val) (D.quot far hfar).label
      (D'.quot far' hfar').label :=
  tendsto_zero_of_le hu fun _ ↦ prop_submatrix_le _ _

theorem nearProj_transpose {α : Type*} [DecidableEq α] (P : α → Prop) :
    (BasedComplex.nearProj P)ᵀ = BasedComplex.nearIncl P := by
  ext ρ σ; simp [BasedComplex.nearProj, BasedComplex.nearIncl]

theorem nearIncl_transpose {α : Type*} [DecidableEq α] (P : α → Prop) :
    (BasedComplex.nearIncl P)ᵀ = BasedComplex.nearProj P := by
  rw [← nearProj_transpose, Matrix.transpose_transpose]

theorem dualNearPart_nearPart_i (r : ℤ) :
    (Compression.dualNearPart (Cubical.asymptoticObjInvolution π X) N (nearPart π D far hfar) r).i =
      ControlledSeq.hom (A := D.quot far hfar) (B := D) π (fun i ↦ BasedComplex.nearIncl fun σ ↦ ¬far i σ)
        (tendsto_nearIncl D far hfar) (N - r) (N - r) := by
  erw [Compression.dualNearPart_i, nearPart_r, asymptoticObjInvolution_star, transpose_hom]
  exact hom_congr (funext fun _ ↦ nearProj_transpose _) _ _ _ _

theorem dualNearPart_nearPart_r (r : ℤ) :
    (Compression.dualNearPart (Cubical.asymptoticObjInvolution π X) N (nearPart π D far hfar) r).r =
      ControlledSeq.hom (A := D) (B := D.quot far hfar) π (fun i ↦ BasedComplex.nearProj fun σ ↦ ¬far i σ)
        (D.toQuot far hfar).tendsto (N - r) (N - r) := by
  erw [Compression.dualNearPart_r, nearPart_i, asymptoticObjInvolution_star, transpose_hom]
  exact hom_congr (funext fun _ ↦ nearIncl_transpose _) _ _ _ _

theorem far_dualNearPart (r : ℤ) :
    Compression.far (Compression.dualNearPart (Cubical.asymptoticObjInvolution π X) N (nearPart π D far hfar) r) =
      ControlledSeq.hom π (fun i ↦ HSFormal.farProj (far i)) (tendsto_farProj D far) (N - r) (N - r) := by
  rw [Compression.dualNearPart, far_starRetract, far_nearPart, asymptoticObjInvolution_star, transpose_hom]
  refine hom_congr (funext fun i ↦ ?_) _ _ _ _
  ext a b
  simp only [transpose_apply, HSFormal.farProj, Matrix.diagonal, Matrix.of_apply]
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

set_option maxHeartbeats 1000000 in
theorem compress_dualityMap (hD : D.DimLE N) (φ : ControlledSeq.Hom (D.dual N hD) D') (r : ℤ) :
    Compression.compress (Compression.dualNearPart (Cubical.asymptoticObjInvolution π X) N (nearPart π D far hfar) r)
        (nearPart π D' far' hfar' r) ((ControlledSeq.dualityMap π hD φ).f r) =
      ControlledSeq.hom (A := D.quot far hfar) (B := D'.quot far' hfar') π
        (fun i ↦ (φ.f i).f.submatrix Subtype.val Subtype.val)
        (BasedComplex.ControlledSeq.PropTendsto.quot (D := D) (D' := D') (hfar := hfar) (hfar' := hfar') φ.tendsto)
        (N - r) r := by
  erw [Compression.compress, dualNearPart_nearPart_i, dualityMap_f, nearPart_r,
    hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
      exact ((φ.f i).deg0 κ σ h).trans ((add_zero _).trans ((deg_dual_iff hD σ).mp hσ)),
    hom_comp _ _ _ _ fun i κ σ h hσ ↦ by obtain rfl := nearIncl_ne_zero h; exact hσ]
  exact hom_congr (funext fun _ ↦ nearProj_mul_mul_nearIncl _) _ _ _ _

set_option maxHeartbeats 1000000 in
theorem compress_toDualMap (hD' : D'.DimLE N) (ψ : ControlledSeq.Hom D (D'.dual N hD')) (r : ℤ) :
    Compression.compress (nearPart π D far hfar r)
        (Compression.dualNearPart (Cubical.asymptoticObjInvolution π X) N (nearPart π D' far' hfar') r)
        ((toDualMap π hD' ψ).f r) =
      ControlledSeq.hom (A := D.quot far hfar) (B := D'.quot far' hfar') π
        (fun i ↦ (ψ.f i).f.submatrix Subtype.val Subtype.val)
        (BasedComplex.ControlledSeq.PropTendsto.quot (D := D) (D' := D') (hfar := hfar) (hfar' := hfar') ψ.tendsto)
        r (N - r) := by
  erw [Compression.compress, nearPart_i, toDualMap_f, dualNearPart_nearPart_r,
    hom_comp _ _ _ _ fun i κ σ h hσ ↦ by
      exact (deg_dual_iff hD' κ).mpr (((ψ.f i).deg0 κ σ h).trans ((add_zero _).trans hσ)),
    hom_comp _ _ _ _ fun i κ σ h hσ ↦ by obtain rfl := nearIncl_ne_zero h; exact hσ]
  exact hom_congr (funext fun _ ↦ nearProj_mul_mul_nearIncl _) _ _ _ _

protected def compressDuality (hD : D.DimLE N) (φ : ControlledSeq.Hom (D.dual N hD) D') :
    ControlledSeq.Hom ((D.quot far hfar).dual N (dimLE_quot hD)) (D'.quot far' hfar') :=
  (D'.toQuot far' hfar').comp (φ.comp ((D.toQuot far hfar).dual N hD (dimLE_quot hD)))

theorem compressDuality_f (hD : D.DimLE N) (φ : ControlledSeq.Hom (D.dual N hD) D') (i : ℕ) :
    ((ControlledSeq.compressDuality (far := far) (far' := far') (hfar := hfar) (hfar' := hfar') hD φ).f i).f =
      (φ.f i).f.submatrix Subtype.val Subtype.val := by
  rw [← nearProj_mul_mul_nearIncl (P := fun σ ↦ ¬far' i σ) (Q := fun σ ↦ ¬far i σ),
    ← nearProj_transpose, Matrix.mul_assoc]
  rfl

theorem hatPhi_dualityMap (hD : D.DimLE N) (φ : ControlledSeq.Hom (D.dual N hD) D) (r : ℤ) :
    (Compression.hatPhi (Cubical.asymptoticObjInvolution π X) N (nearPart π D far hfar)
        (farClosed_nearPart π D far hfar) (ControlledSeq.dualityMap π hD φ)).f r =
      (ControlledSeq.dualityMap π (dimLE_quot hD) (ControlledSeq.compressDuality (far := far) (far' := far) (hfar := hfar)
        (hfar' := hfar) hD φ)).f r := by
  erw [hatPhi_f, compress_dualityMap, dualityMap_f]
  exact hom_congr (funext fun i ↦ (compressDuality_f hD φ i).symm) _ _ _ _

end Compress

end ControlledSeq

end BasedComplex

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Assembly
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal

open Filter

protected abbrev Tail : Type := Germ (atTop : Filter ℕ) ℤ

protected def divTail (p : ℕ) : AddSubgroup HSFormal.Tail where
  carrier := {s | s.LiftPred fun z ↦ (p : ℤ) ∣ z}
  zero_mem' := Germ.liftPred_coe.mpr (Eventually.of_forall fun _ ↦ dvd_zero _)
  add_mem' {a b} := Germ.inductionOn₂ a b fun _ _ hf hg ↦ Germ.liftPred_coe.mpr <|
    (Germ.liftPred_coe.mp hf).and (Germ.liftPred_coe.mp hg) |>.mono fun _ h ↦ dvd_add h.1 h.2
  neg_mem' {a} := Germ.inductionOn a fun _ hf ↦ Germ.liftPred_coe.mpr <|
    (Germ.liftPred_coe.mp hf).mono fun _ h ↦ (dvd_neg).mpr h

theorem coe_mem_divTail {p : ℕ} {s : ℕ → ℤ} :
    (s : HSFormal.Tail) ∈ HSFormal.divTail p ↔ ∀ᶠ i in atTop, (p : ℤ) ∣ s i :=
  Germ.liftPred_coe

protected def IsSignTail (s : HSFormal.Tail) : Prop :=
  s.LiftPred IsUnit

theorem isSignTail_coe {s : ℕ → ℤ} : HSFormal.IsSignTail (s : HSFormal.Tail) ↔ ∀ᶠ i in atTop, IsUnit (s i) :=
  Germ.liftPred_coe

theorem notMem_divTail_of_isSignTail {p : ℕ} (hp : p.Prime) {s : HSFormal.Tail} (hs : HSFormal.IsSignTail s) :
    s ∉ HSFormal.divTail p := by
  induction s using Germ.inductionOn with
  | h s =>
  intro hdiv
  refine tail_divisibility_excludes_eventual_one p hp (fun i ↦ s i * s i) ?_ ?_
  · filter_upwards [coe_mem_divTail.mp hdiv] with i hi using dvd_mul_of_dvd_left hi _
  · filter_upwards [isSignTail_coe.mp hs] with i hi
    rcases Int.isUnit_iff.mp hi with h | h <;> simp [h]

theorem false_of_section12 {Ld Ls LG L1 : Type*} [AddCommGroup Ld] [AddCommGroup Ls]
    [AddCommGroup LG] [AddCommGroup L1] {p : ℕ} (hp : p.Prime) (U : Ld →+ Ls) (ΔT : Ld →+ LG)
    (Δ1 : Ls →+ L1) (U4 : LG →+ L1) (σG : LG →+ HSFormal.Tail) (σ1 : L1 →+ HSFormal.Tail)
    (h11_2 : ∀ x, U4 (ΔT x) = Δ1 (U x)) (htrace : ∀ a, σG a = σ1 (U4 a)) (𝔡 : Ld) (𝔪 : Ls)
    (h10_4 : U 𝔡 = 𝔪) (h11_5 : HSFormal.IsSignTail (σ1 (Δ1 𝔪))) (h6_3 : ∀ a, σG a ∈ HSFormal.divTail p) :
    False :=
  notMem_divTail_of_isSignTail hp h11_5 <| by
    simpa [htrace, h11_2, h10_4] using h6_3 (ΔT 𝔡)

open CategoryTheory LTheory AsymptoticObject Compression
open scoped Pointwise

protected structure ControlData (p : ℕ) where
  m : ℕ
  n : ℕ
  n_pos : 0 < n
  Cp : Subgroup Circle
  card_Cp : Nat.card Cp = p
  y : HSFormal.RoundSphere n
  dist_y_infty : dist y HSFormal.RoundSphere.infty = 2
  r : ℝ
  R : ℝ
  r_pos : 0 < r
  r_lt_R : r < R
  R_lt : R < 2

namespace ControlData

variable {p : ℕ} (cd : HSFormal.ControlData p)

protected abbrev N : ℤ := cd.n + 4

protected abbrev X : Type := HSFormal.LabelSpace cd.m cd.n

protected def Z₀ : Set (HSFormal.RoundSphere cd.n) := {z | cd.R ≤ dist cd.y z}

protected def Z : Set cd.X := Set.univ ×ˢ cd.Z₀

theorem smul_Z (h : cd.Cp) : h • cd.Z = cd.Z :=
  smul_univ_prod h _

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] (π : ∀ i, G i →* cd.Cp)

protected abbrev B1 : LTheory.InvCat := LTheory.exteriorInvCat (HSFormal.scalarHom cd.Cp) cd.Z

protected abbrev BG : LTheory.InvCat := LTheory.exteriorInvCat π cd.Z

protected abbrev A1S : LTheory.InvCat := LTheory.asymptoticInvCat (HSFormal.scalarHom cd.Cp) (HSFormal.RoundSphere cd.n)

protected abbrev B1S : LTheory.InvCat := LTheory.exteriorInvCat (HSFormal.scalarHom cd.Cp) cd.Z₀

protected def ind : cd.B1 ⟶ cd.BG π :=
  (freeSheetFiltrationHom (π := π) (X := cd.X) fun h ↦ cd.smul_Z h).quot

protected def res : cd.BG π ⟶ cd.B1 :=
  (HSFormal.forgetFiltrationHom π cd.Z).quot

protected def push : cd.B1 ⟶ cd.B1S :=
  (HSFormal.pushFiltrationHom (j := Prod.snd) (fun _ _ ↦ rfl) uniformContinuous_snd
    fun _ hx ↦ hx.2).quot

protected def proj : cd.A1S ⟶ cd.B1S :=
  (LTheory.supportKaroubiFiltration (HSFormal.scalarHom cd.Cp) cd.Z₀).proj

theorem res_push_F : (cd.res π ≫ cd.push).F = HSFormal.ExteriorCategory.forget π cd.Z ⋙
    HSFormal.ExteriorCategory.push (j := Prod.snd) (fun _ _ ↦ rfl) uniformContinuous_snd
      fun _ hx ↦ hx.2 :=
  rfl

protected abbrev sheetObj (A : cd.B1) : HSFormal.AsymptoticObject π cd.X :=
  AsymptoticObject.freeSheetObj π A.as.as

protected def shift {A A' : cd.B1} (g : ∀ i, G i) (u : AsymptoticObject.ScalarFamily (cd.sheetObj π A) (cd.sheetObj π A'))
    (hu : AsymptoticObject.IsGraphType g u) : (cd.ind π).F.obj A ⟶ (cd.ind π).F.obj A' :=
  HSFormal.ExteriorCategory.functor.map (HSFormal.AsymptoticCategory.functor.map
    (AsymptoticObject.sheetHom (M := cd.sheetObj π A) (N := cd.sheetObj π A') g u hu))

protected structure SheetAction where
  C : LTheory.SymPoincare cd.B1.inv cd.N
  p_eq : C.p = 𝟙 C.C
  A : ∀ r : ℤ, AsymptoticObject.GraphFamily G (cd.sheetObj π (C.C.X r)) (cd.sheetObj π (C.C.X r))
  hA : ∀ r, AsymptoticObject.HasGraphType (fun _ ↦ id) (A r)
  A_one : ∀ r i, A r i 1 = 1
  comm : ∀ (g : ∀ i, G i) (r r' : ℤ),
    cd.shift π g (fun i ↦ A r i (g i)) ((hA r).apply g) ≫ ((cd.ind π).mapC C.C).d r r' =
      ((cd.ind π).mapC C.C).d r r' ≫ cd.shift π g (fun i ↦ A r' i (g i)) ((hA r').apply g)

namespace SheetAction

variable {cd π} (S : ControlData.SheetAction cd π)

protected abbrev CG : ChainComplex (cd.BG π) ℤ := (cd.ind π).mapC S.C.C

protected abbrev φG : Compression.dualComplex (cd.BG π).inv cd.N S.CG ⟶ S.CG := (cd.ind π).mapDual S.C.φ

protected def act (g : ∀ i, G i) : S.CG ⟶ S.CG where
  f r := cd.shift π g (fun i ↦ S.A r i (g i)) ((S.hA r).apply g)
  comm' r r' _ := S.comm g r r'

end SheetAction

protected structure SheetData where
  toAction : ControlData.SheetAction cd π
  B : ∀ r : ℤ, AsymptoticObject.GraphFamily (fun i ↦ G i × G i) (cd.sheetObj π (toAction.C.C.X r))
    (cd.sheetObj π (toAction.C.C.X (r + 1)))
  hB : ∀ r, AsymptoticObject.HasGraphType (fun _ gh ↦ gh.1 * gh.2) (B r)
  mul : ∀ g h : ∀ i, G i,
    ∃ H : Homotopy (toAction.act h ≫ toAction.act g) (toAction.act (g * h)),
      ∀ r, H.hom r (r + 1) =
        cd.shift π (g * h) (fun i ↦ B r i (g i, h i)) ((hB r).apply fun i ↦ (g i, h i))
  V : ∀ r : ℤ, AsymptoticObject.GraphFamily G (cd.sheetObj π (toAction.C.C.X (cd.N - r)))
    (cd.sheetObj π (toAction.C.C.X (r + 1)))
  hV : ∀ r, AsymptoticObject.HasGraphType (fun _ ↦ id) (V r)
  adj : ∀ g : ∀ i, G i,
    ∃ H : Homotopy (toAction.φG ≫ toAction.act g)
      (Compression.dualHom (cd.BG π).inv cd.N (toAction.act g⁻¹) ≫ toAction.φG),
      ∀ r, H.hom r (r + 1) = cd.shift π g (fun i ↦ V r i (g i)) ((hV r).apply g)

end ControlData

protected structure TailGroups (p : ℕ) (Cp : Subgroup Circle) where
  G : ℕ → Type
  [group : ∀ i, Group (G i)]
  [fintype : ∀ i, Fintype (G i)]
  π : ∀ i, G i →* Cp
  isCyclic : ∀ i, IsCyclic (G i)
  isPGroup : ∀ i, IsPGroup p (G i)
  surjective : ∀ i, Function.Surjective (π i)

protected instance inst_TailGroups_group : {p : ℕ} → {Cp : Subgroup Circle} → (self : HSFormal.TailGroups p Cp) → (i : ℕ) → Group (self.G i) := @HSFormal.TailGroups.group
protected instance inst_TailGroups_fintype : {p : ℕ} → {Cp : Subgroup Circle} → (self : HSFormal.TailGroups p Cp) → (i : ℕ) → Fintype (self.G i) := @HSFormal.TailGroups.fintype

private def circleRoots (p : ℕ) [NeZero p] : Subgroup Circle :=
  (ZMod.toCircle (N := p)).toMonoidHom.range

theorem card_circleRoots (p : ℕ) [NeZero p] : Nat.card (circleRoots p) = p := by
  rw [circleRoots, ← Nat.card_congr (MonoidHom.ofInjective
    (f := (ZMod.toCircle (N := p)).toMonoidHom) ZMod.injective_toCircle).toEquiv]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)

protected instance (p : ℕ) [NeZero p] : Nonempty (HSFormal.ControlData p) :=
  ⟨{ m := 1, n := 1, n_pos := one_pos, Cp := circleRoots p, card_Cp := card_circleRoots p
     y := _, dist_y_infty := HSFormal.RoundSphere.dist_zero_infty (n := 1), r := 1 / 2, R := 1
     r_pos := by norm_num, r_lt_R := by norm_num, R_lt := by norm_num }⟩

protected def TailGroups.const {p : ℕ} [hp : Fact p.Prime] {Cp : Subgroup Circle}
    (h : Nat.card Cp = p) : HSFormal.TailGroups p Cp :=
  haveI : Finite Cp := Nat.finite_of_card_ne_zero (h ▸ hp.out.ne_zero)
  haveI : Fintype Cp := Fintype.ofFinite _
  { G := fun _ ↦ Cp
    π := fun _ ↦ MonoidHom.id _
    isCyclic := fun _ ↦ isCyclic_of_prime_card h
    isPGroup := fun _ ↦ IsPGroup.of_card (n := 1) (by rw [h, pow_one])
    surjective := fun _ ↦ Function.surjective_id }

namespace ChartData

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]

theorem n_pos (c : HSFormal.ChartData p n M) : 0 < n := by
  refine Nat.pos_of_ne_zero fun hn ↦ ?_
  subst hn
  have hmem : (p : ℤ_[p]) ^ c.j ∈ HSFormal.padicPowerSubgroup p c.j :=
    show (p : ℤ_[p]) ^ c.j ∈ (Ideal.span {(p : ℤ_[p]) ^ c.j} : Ideal ℤ_[p]) from
      Ideal.mem_span_singleton_self _
  have hstab : (p : ℤ_[p]) ^ c.j ∈ AddAction.stabilizer ℤ_[p] c.x₀ :=
    c.φ.injOn (c.vadd_mem_source _ hmem _ c.x₀_mem_source (by simp [c.φ_x₀])) c.x₀_mem_source
      (Subsingleton.elim _ _)
  rw [c.stabilizer_x₀, AddSubgroup.mem_bot] at hstab
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hstab

end ChartData

namespace FixedData

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
  (d : HSFormal.FixedData p n M)

protected def control : HSFormal.ControlData p where
  m := d.m
  n := n
  n_pos := d.n_pos
  Cp := d.Cp
  card_Cp := d.card_Cp
  y := d.yS
  dist_y_infty := d.dist_yS_infty
  r := d.r
  R := d.R
  r_pos := d.r_pos
  r_lt_R := d.r_lt_R
  R_lt := d.R_lt_t.trans (d.t_lt_u.trans (d.u_lt.trans_eq d.roundDist_y_infty))

theorem control_Z₀ : d.control.Z₀ = d.Z₀S := rfl

theorem control_Z : d.control.Z = d.ZS := rfl

theorem U_eq_res_push {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
    (π : ∀ i, G i →* d.Cp) : (d.U π).F = (d.control.res π ≫ d.control.push).F := by
  rw [U_eq, LTheory.FiltrationHom.comp_quot]
  rfl

variable [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M] [FirstCountableTopology M]

protected def fhatS : C(HSFormal.RoundSphere n, HSFormal.RoundSphere n) := d.fhat

theorem fhatS_homotopic : d.fhatS.Homotopic (ContinuousMap.id _) :=
  d.fhat_homotopicRel_id.homotopic

end FixedData

protected abbrev FibreSignature : Type :=
  ∀ ⦃p : ℕ⦄ (cd : HSFormal.ControlData p), LTheory.Lconc cd.B1S cd.N →+ HSFormal.Tail

protected abbrev ManifoldGerm : Type :=
  ∀ ⦃p : ℕ⦄ (cd : HSFormal.ControlData p), C(HSFormal.RoundSphere cd.n, HSFormal.RoundSphere cd.n) → LTheory.Lconc cd.A1S cd.N

protected def ClassConstruction (germ : HSFormal.ManifoldGerm) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [LocallyCompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ConnectedSpace M] [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M] (d : HSFormal.FixedData p n M),
    ∃ (Γ : HSFormal.TailGroups p d.Cp) (S : d.control.SheetData Γ.π),
      LTheory.Lconc.map d.control.push (LTheory.Lconc.cls S.toAction.C) =
        LTheory.Lconc.map d.control.proj (germ d.control d.fhatS)

protected def ClassConstruction' (germ : HSFormal.ManifoldGerm) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [LocallyCompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ConnectedSpace M] [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M] (_d : HSFormal.FixedData p n M),
    ∃ (cd : HSFormal.ControlData p) (Γ : HSFormal.TailGroups p cd.Cp) (S : cd.SheetData Γ.π)
      (c : C(HSFormal.RoundSphere cd.n, HSFormal.RoundSphere cd.n)), c.Homotopic (ContinuousMap.id _) ∧
      LTheory.Lconc.map cd.push (LTheory.Lconc.cls S.toAction.C) = LTheory.Lconc.map cd.proj (germ cd c)

theorem classConstruction'_of {germ : HSFormal.ManifoldGerm} (h : HSFormal.ClassConstruction germ) :
    HSFormal.ClassConstruction' germ := by
  intro p _ n M _ _ _ _ _ _ _ _ d
  obtain ⟨Γ, S, hS⟩ := h p n M d
  exact ⟨d.control, Γ, S, d.fhatS, d.fhatS_homotopic, hS⟩

protected def InducedClass : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (cd : HSFormal.ControlData p) (Γ : HSFormal.TailGroups p cd.Cp)
    (S : cd.SheetData Γ.π),
    ∃ 𝔡 : LTheory.Lconc (cd.BG Γ.π) cd.N, LTheory.Lconc.map (cd.res Γ.π) 𝔡 = LTheory.Lconc.cls S.toAction.C

protected def InducedClassWeak : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (cd : HSFormal.ControlData p) (Γ : HSFormal.TailGroups p cd.Cp)
    (S : cd.SheetData Γ.π),
    ∃ 𝔡 : LTheory.Lconc (cd.BG Γ.π) cd.N,
      LTheory.Lconc.map (cd.res Γ.π ≫ cd.push) 𝔡 = LTheory.Lconc.map cd.push (LTheory.Lconc.cls S.toAction.C)

theorem InducedClass.toWeak (h : HSFormal.InducedClass) : HSFormal.InducedClassWeak := by
  intro p _ cd Γ S
  obtain ⟨𝔡, h𝔡⟩ := h p cd Γ S
  exact ⟨𝔡, by rw [LTheory.Lconc.map_comp, AddMonoidHom.comp_apply, h𝔡]⟩

protected def TransferDivisibility (σ : HSFormal.FibreSignature) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (cd : HSFormal.ControlData p) (Γ : HSFormal.TailGroups p cd.Cp)
    (x : LTheory.Lconc (cd.BG Γ.π) cd.N), σ cd (LTheory.Lconc.map (cd.res Γ.π ≫ cd.push) x) ∈ HSFormal.divTail p

private def CruxStar (σ : HSFormal.FibreSignature) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (cd : HSFormal.ControlData p) (Γ : HSFormal.TailGroups p cd.Cp)
    (S : cd.SheetData Γ.π), σ cd (LTheory.Lconc.map cd.push (LTheory.Lconc.cls S.toAction.C)) ∈ HSFormal.divTail p

protected def GermHomotopyInvariance (germ : HSFormal.ManifoldGerm) : Prop :=
  ∀ ⦃p : ℕ⦄ [Fact p.Prime] (cd : HSFormal.ControlData p) (c₀ c₁ : C(HSFormal.RoundSphere cd.n, HSFormal.RoundSphere cd.n)),
    c₀.Homotopic c₁ → germ cd c₀ = germ cd c₁

protected def PinchSignature (σ : HSFormal.FibreSignature) (germ : HSFormal.ManifoldGerm) : Prop :=
  ∀ ⦃p : ℕ⦄ [Fact p.Prime] (cd : HSFormal.ControlData p),
    HSFormal.IsSignTail (σ cd (LTheory.Lconc.map cd.proj (germ cd (ContinuousMap.id _))))

private def ScalarSignatureOne (σ : HSFormal.FibreSignature) (germ : HSFormal.ManifoldGerm) : Prop :=
  ∀ ⦃p : ℕ⦄ [Fact p.Prime] (cd : HSFormal.ControlData p) (c : C(HSFormal.RoundSphere cd.n, HSFormal.RoundSphere cd.n)),
    c.Homotopic (ContinuousMap.id _) → HSFormal.IsSignTail (σ cd (LTheory.Lconc.map cd.proj (germ cd c)))

theorem not_isSignTail_zero : ¬ HSFormal.IsSignTail (0 : HSFormal.Tail) := fun h ↦ by
  obtain ⟨i, hi⟩ :=
    (isSignTail_coe.mp (show HSFormal.IsSignTail ((fun _ : ℕ ↦ (0 : ℤ)) : HSFormal.Tail) from h)).exists
  simp at hi

theorem transferDivisibility_zero : HSFormal.TransferDivisibility 0 :=
  fun _ _ _ _ _ ↦ zero_mem _

theorem cruxStar_zero : CruxStar 0 :=
  fun _ _ _ _ _ ↦ zero_mem _

theorem not_pinchSignature_zero (germ : HSFormal.ManifoldGerm) : ¬ HSFormal.PinchSignature 0 germ := fun h ↦ by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨cd⟩ := (inferInstance : Nonempty (HSFormal.ControlData 2))
  exact not_isSignTail_zero (h cd)

theorem not_pinchSignature_zero_germ (σ : HSFormal.FibreSignature) : ¬ HSFormal.PinchSignature σ 0 := fun h ↦ by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨cd⟩ := (inferInstance : Nonempty (HSFormal.ControlData 2))
  exact not_isSignTail_zero (by simpa using h cd)

variable {σ : HSFormal.FibreSignature} {germ : HSFormal.ManifoldGerm}

theorem cruxStar_of_steps (h₁ : HSFormal.InducedClassWeak) (h₂ : HSFormal.TransferDivisibility σ) :
    CruxStar σ := by
  intro p _ cd Γ S
  obtain ⟨𝔡, h𝔡⟩ := h₁ p cd Γ S
  have := h₂ p cd Γ 𝔡
  rwa [h𝔡] at this

theorem scalarSignatureOne_of_steps (h₁ : HSFormal.GermHomotopyInvariance germ)
    (h₂ : HSFormal.PinchSignature σ germ) : ScalarSignatureOne σ germ := by
  intro p _ cd c hc
  rw [h₁ cd c _ hc]
  exact h₂ cd

theorem FixedData.false_of_steps (hcons : HSFormal.ClassConstruction germ) (hcrux : CruxStar σ)
    (hone : ScalarSignatureOne σ germ) {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] [AddAction ℤ_[p] M]
    [ContinuousVAdd ℤ_[p] M] (d : HSFormal.FixedData p n M) : False := by
  obtain ⟨Γ, S, hS⟩ := hcons p n M d
  have hdiv := hcrux p d.control Γ S
  rw [hS] at hdiv
  exact notMem_divTail_of_isSignTail hp.out (hone d.control _ d.fhatS_homotopic) hdiv

theorem padicExclusion_of_steps (hMon : HSFormal.PointwisePeriodicIsPeriodic) (σ : HSFormal.FibreSignature)
    (germ : HSFormal.ManifoldGerm) (hcons : HSFormal.ClassConstruction germ) (hcrux : CruxStar σ)
    (hone : ScalarSignatureOne σ germ) : HSFormal.PadicExclusion := by
  intro p _ n M _ _ _ _ _ _ _ _
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨d⟩ := exists_fixedData (p := p) (n := n) (M := M) hMon
  exact d.false_of_steps hcons hcrux hone

theorem padicExclusion_of_steps' (hMon : HSFormal.PointwisePeriodicIsPeriodic) (σ : HSFormal.FibreSignature)
    (germ : HSFormal.ManifoldGerm) (hcons : HSFormal.ClassConstruction' germ) (hcrux : CruxStar σ)
    (hone : ScalarSignatureOne σ germ) : HSFormal.PadicExclusion := by
  intro p hp n M _ _ _ _ _ _ _ _
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨d⟩ := exists_fixedData (p := p) (n := n) (M := M) hMon
  obtain ⟨cd, Γ, S, c, hc, hS⟩ := hcons p n M d
  have hdiv := hcrux p cd Γ S
  rw [hS] at hdiv
  exact notMem_divTail_of_isSignTail hp.out (hone cd c hc) hdiv

theorem padicExclusion_of_fine_steps (hMon : HSFormal.PointwisePeriodicIsPeriodic) (σ : HSFormal.FibreSignature)
    (germ : HSFormal.ManifoldGerm) (hcons : HSFormal.ClassConstruction germ) (hind : HSFormal.InducedClassWeak)
    (htrans : HSFormal.TransferDivisibility σ) (hhtpy : HSFormal.GermHomotopyInvariance germ)
    (hpinch : HSFormal.PinchSignature σ germ) : HSFormal.PadicExclusion :=
  padicExclusion_of_steps hMon σ germ hcons (cruxStar_of_steps hind htrans)
    (scalarSignatureOne_of_steps hhtpy hpinch)

theorem hilbertSmith_of_steps (hNSS : HSFormal.NSSIsLie) (hLee : HSFormal.CompactNonLieContainsPadic)
    (hNew : HSFormal.UniformNewman) (σ : HSFormal.FibreSignature) (germ : HSFormal.ManifoldGerm)
    (hcons : HSFormal.ClassConstruction germ) (hcrux : CruxStar σ) (hone : ScalarSignatureOne σ germ) :
    HSFormal.HilbertSmith ∧ HSFormal.HilbertSmithWithBoundary ∧ HSFormal.PadicExclusionWithBoundary :=
  hilbertSmith_all_of_padicExclusion hNSS hLee hNew <|
    padicExclusion_of_steps (pointwisePeriodicIsPeriodic_of_uniformNewman hNew) σ germ hcons
      hcrux hone

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Localization
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HSFormal.MVNilpotence

noncomputable section

variable {A B C : LTheory.InvCat}

protected def IsUnitaryEquiv (Φ : A ⟶ B) : Prop :=
  ∃ Ψ : B ⟶ A, Nonempty (LTheory.InvCat.UnitaryIso (Φ ≫ Ψ) (𝟙 A)) ∧
    Nonempty (LTheory.InvCat.UnitaryIso (Ψ ≫ Φ) (𝟙 B))

theorem IsUnitaryEquiv.of_iso (u : A ≅ B) : LTheory.IsUnitaryEquiv u.hom :=
  ⟨u.inv, ⟨u.hom_inv_id ▸ LTheory.InvCat.UnitaryIso.refl _⟩, ⟨u.inv_hom_id ▸ LTheory.InvCat.UnitaryIso.refl _⟩⟩

section MVNatural

variable {A₁ C₁ C₁' B₁' A₂ C₂ C₂' B₂' : ℤ → Type*} [∀ n, AddCommGroup (A₁ n)]
  [∀ n, AddCommGroup (C₁ n)] [∀ n, AddCommGroup (C₁' n)] [∀ n, AddCommGroup (B₁' n)]
  [∀ n, AddCommGroup (A₂ n)] [∀ n, AddCommGroup (C₂ n)] [∀ n, AddCommGroup (C₂' n)]
  [∀ n, AddCommGroup (B₂' n)]
  {δ₁ : ∀ n, C₁ (n + 1) →+ A₁ n} {j₁ : ∀ n, B₁' n →+ C₁' n} {h₁ : ∀ n, C₁ n ≃+ C₁' n}
  {δ₂ : ∀ n, C₂ (n + 1) →+ A₂ n} {j₂ : ∀ n, B₂' n →+ C₂' n} {h₂ : ∀ n, C₂ n ≃+ C₂' n}

theorem mvBdry_natural {n : ℤ} (a : A₁ n →+ A₂ n) (c : C₁ (n + 1) →+ C₂ (n + 1))
    (c' : C₁' (n + 1) →+ C₂' (n + 1)) (b : B₁' (n + 1) →+ B₂' (n + 1))
    (hδ : a.comp (δ₁ n) = (δ₂ n).comp c)
    (hh : (h₂ (n + 1)).toAddMonoidHom.comp c = c'.comp (h₁ (n + 1)).toAddMonoidHom)
    (hj : (j₂ (n + 1)).comp b = c'.comp (j₁ (n + 1))) :
    a.comp (MVNilpotence.mvBdry δ₁ j₁ h₁ n) = (MVNilpotence.mvBdry δ₂ j₂ h₂ n).comp b := by
  ext x
  simp only [AddMonoidHom.comp_apply, mvBdry_apply]
  have e₂ : (h₂ (n + 1)).symm (c' (j₁ (n + 1) x)) = c ((h₁ (n + 1)).symm (j₁ (n + 1) x)) := by
    rw [AddEquiv.symm_apply_eq]
    simpa using (DFunLike.congr_fun hh ((h₁ (n + 1)).symm (j₁ (n + 1) x))).symm
  rw [show j₂ (n + 1) (b x) = c' (j₁ (n + 1) x) from DFunLike.congr_fun hj x, e₂]
  exact DFunLike.congr_fun hδ _

end MVNatural

namespace LowerLTheory

variable (𝕃 : LTheory.LowerLTheory)

section Degree

protected def castDeg (A : LTheory.InvCat) {m n : ℤ} (h : m = n) : 𝕃.L A m ≃+ 𝕃.L A n :=
  h ▸ AddEquiv.refl _

@[simp]
theorem castDeg_rfl (A : LTheory.InvCat) (n : ℤ) : 𝕃.castDeg A (rfl : n = n) = AddEquiv.refl _ := rfl

@[simp]
theorem castDeg_symm (A : LTheory.InvCat) {m n : ℤ} (h : m = n) :
    (𝕃.castDeg A h).symm = 𝕃.castDeg A h.symm := by
  subst h
  rfl

@[simp]
theorem castDeg_trans (A : LTheory.InvCat) {l m n : ℤ} (h : l = m) (h' : m = n) (x : 𝕃.L A l) :
    𝕃.castDeg A h' (𝕃.castDeg A h x) = 𝕃.castDeg A (h.trans h') x := by
  subst h h'
  rfl

theorem map_castDeg (Φ : A ⟶ B) {m n : ℤ} (h : m = n) (x : 𝕃.L A m) :
    𝕃.map Φ n (𝕃.castDeg A h x) = 𝕃.castDeg B h (𝕃.map Φ m x) := by
  subst h
  rfl

theorem natDeg_succ (k : ℕ) (d : ℤ) : ((k + 1 : ℕ) : ℤ) + d = (k : ℤ) + d + 1 := by
  push_cast
  ring

private def bdryOf (F : LTheory.KaroubiFiltration A) {m n : ℤ} (h : m = n + 1) : 𝕃.L F.quot m →+ 𝕃.L F.sub n :=
  (𝕃.bdry F n).comp (𝕃.castDeg F.quot h).toAddMonoidHom

@[simp]
theorem bdryOf_rfl (F : LTheory.KaroubiFiltration A) (n : ℤ) :
    𝕃.bdryOf F (rfl : n + 1 = n + 1) = 𝕃.bdry F n :=
  rfl

theorem bdryOf_natural {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B} (Φ : LTheory.FiltrationHom F F')
    {m n : ℤ} (h : m = n + 1) :
    (𝕃.bdryOf F' h).comp (𝕃.map Φ.quot m) = (𝕃.map Φ.sub n).comp (𝕃.bdryOf F h) := by
  subst h
  exact 𝕃.bdry_natural Φ n

protected def iterDown (C : ℕ → LTheory.InvCat) (d : ℤ)
    (f : ∀ k : ℕ, 𝕃.L (C (k + 1)) ((k : ℤ) + d + 1) →+ 𝕃.L (C k) ((k : ℤ) + d)) :
    ∀ n : ℕ, 𝕃.L (C n) ((n : ℤ) + d) →+ 𝕃.L (C 0) d
  | 0 => (𝕃.castDeg (C 0) (by simp)).toAddMonoidHom
  | n + 1 => (LowerLTheory.iterDown C d f n).comp ((f n).comp (𝕃.castDeg _ (natDeg_succ n d)).toAddMonoidHom)

theorem iterDown_natural {C C' : ℕ → LTheory.InvCat} (Φ : ∀ k, C k ⟶ C' k) (d : ℤ)
    {f : ∀ k : ℕ, 𝕃.L (C (k + 1)) ((k : ℤ) + d + 1) →+ 𝕃.L (C k) ((k : ℤ) + d)}
    {f' : ∀ k : ℕ, 𝕃.L (C' (k + 1)) ((k : ℤ) + d + 1) →+ 𝕃.L (C' k) ((k : ℤ) + d)}
    (hf : ∀ k, (𝕃.map (Φ k) _).comp (f k) = (f' k).comp (𝕃.map (Φ (k + 1)) _)) (n : ℕ) :
    (𝕃.map (Φ 0) d).comp (𝕃.iterDown C d f n) = (𝕃.iterDown C' d f' n).comp (𝕃.map (Φ n) _) := by
  induction n with
  | zero => ext x; exact 𝕃.map_castDeg _ _ x
  | succ n ih =>
    ext x
    simp only [LowerLTheory.iterDown, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [← AddMonoidHom.comp_apply (𝕃.map (Φ 0) d), ih, AddMonoidHom.comp_apply,
      ← AddMonoidHom.comp_apply (𝕃.map (Φ n) _), hf, AddMonoidHom.comp_apply, map_castDeg]

end Degree

section LES

theorem isLES (F : LTheory.KaroubiFiltration A) :
    MVNilpotence.IsLES (fun n ↦ 𝕃.map F.incl n) (fun n ↦ 𝕃.map F.proj n) (𝕃.bdry F) :=
  ⟨𝕃.exact_A F, 𝕃.exact_Q F, 𝕃.exact_U F⟩

protected abbrev mapEnd (Φ : A ⟶ A) (n : ℤ) : AddMonoid.End (𝕃.L A n) := 𝕃.map Φ n

protected def mapIso (u : A ≅ B) (n : ℤ) : 𝕃.L A n ≃+ 𝕃.L B n where
  toFun := 𝕃.map u.hom n
  invFun := 𝕃.map u.inv n
  left_inv x := by rw [← AddMonoidHom.comp_apply, ← 𝕃.map_comp, u.hom_inv_id, 𝕃.map_id]; rfl
  right_inv x := by rw [← AddMonoidHom.comp_apply, ← 𝕃.map_comp, u.inv_hom_id, 𝕃.map_id]; rfl
  map_add' := map_add _

@[simp] lemma mapIso_apply : ∀ {A B : HSFormal.LTheory.InvCat} (𝕃 : HSFormal.LTheory.LowerLTheory) (u : A ≅ B) (n : ℤ) (a : 𝕃.L A n), (𝕃.mapIso u n) a = (𝕃.map u.hom n) a := by intros; rfl
@[simp] lemma mapIso_symm_apply : ∀ {A B : HSFormal.LTheory.InvCat} (𝕃 : HSFormal.LTheory.LowerLTheory) (u : A ≅ B) (n : ℤ) (a : 𝕃.L B n), (𝕃.mapIso u n).symm a = (𝕃.map u.inv n) a := by intros; rfl
theorem map_comp_apply (Φ : A ⟶ B) (Ψ : B ⟶ C) (n : ℤ) (x : 𝕃.L A n) :
    𝕃.map Ψ n (𝕃.map Φ n x) = 𝕃.map (Φ ≫ Ψ) n x := by
  rw [𝕃.map_comp]
  rfl

theorem map_comp_eq {B' : LTheory.InvCat} {Φ : A ⟶ B} {Ψ : B ⟶ C} {Φ' : A ⟶ B'} {Ψ' : B' ⟶ C}
    (h : Φ ≫ Ψ = Φ' ≫ Ψ') (n : ℤ) :
    (𝕃.map Ψ n).comp (𝕃.map Φ n) = (𝕃.map Ψ' n).comp (𝕃.map Φ' n) := by
  rw [← 𝕃.map_comp, ← 𝕃.map_comp, h]

theorem isLES_iso (F : LTheory.KaroubiFiltration A) {C : LTheory.InvCat} (u : F.sub ≅ C) (ι : C ⟶ A)
    (h : u.hom ≫ ι = F.incl) :
    MVNilpotence.IsLES (fun n ↦ 𝕃.map ι n) (fun n ↦ 𝕃.map F.proj n)
      (fun n ↦ (𝕃.map u.hom n).comp (𝕃.bdry F n)) where
  exact_ij n := Function.Exact.of_ladder_addEquiv_of_exact (𝕃.mapIso u n) (AddEquiv.refl _)
    (AddEquiv.refl _) (by ext x; exact (𝕃.map_comp_apply _ _ _ x).trans (by rw [h]; rfl))
    rfl (𝕃.exact_A F n)
  exact_jδ n := Function.Exact.of_ladder_addEquiv_of_exact (AddEquiv.refl _) (AddEquiv.refl _)
    (𝕃.mapIso u n) rfl rfl (𝕃.exact_Q F n)
  exact_δi n := Function.Exact.of_ladder_addEquiv_of_exact (AddEquiv.refl _) (𝕃.mapIso u n)
    (AddEquiv.refl _) rfl
    (by ext x; exact (𝕃.map_comp_apply _ _ _ x).trans (by rw [h]; rfl)) (𝕃.exact_U F n)

end LES

section Equiv

theorem map_bijective {Φ : A ⟶ B} (hΦ : LTheory.IsUnitaryEquiv Φ) (n : ℤ) :
    Function.Bijective (𝕃.map Φ n) := by
  obtain ⟨Ψ, ⟨h₁⟩, ⟨h₂⟩⟩ := hΦ
  exact (𝕃.mapAddEquiv Φ Ψ h₁ h₂ n).bijective

protected def equivOf {Φ : A ⟶ B} (hΦ : LTheory.IsUnitaryEquiv Φ) (n : ℤ) : 𝕃.L A n ≃+ 𝕃.L B n :=
  AddEquiv.ofBijective (𝕃.map Φ n) (𝕃.map_bijective hΦ n)

@[simp]
theorem equivOf_apply {Φ : A ⟶ B} (hΦ : LTheory.IsUnitaryEquiv Φ) (n : ℤ) (x : 𝕃.L A n) :
    𝕃.equivOf hΦ n x = 𝕃.map Φ n x :=
  rfl

theorem equivOf_symm_map {Φ : A ⟶ B} (hΦ : LTheory.IsUnitaryEquiv Φ) (n : ℤ) (x : 𝕃.L A n) :
    (𝕃.equivOf hΦ n).symm (𝕃.map Φ n x) = x :=
  (𝕃.equivOf hΦ n).symm_apply_apply x

theorem equivOf_symm_natural {A₂ B₂ : LTheory.InvCat} {Φ : A ⟶ B} {Φ₂ : A₂ ⟶ B₂} (hΦ : LTheory.IsUnitaryEquiv Φ)
    (hΦ₂ : LTheory.IsUnitaryEquiv Φ₂) (a : A ⟶ A₂) (b : B ⟶ B₂) (h : Φ ≫ b = a ≫ Φ₂) (n : ℤ)
    (y : 𝕃.L B n) :
    (𝕃.equivOf hΦ₂ n).symm (𝕃.map b n y) = 𝕃.map a n ((𝕃.equivOf hΦ n).symm y) := by
  rw [AddEquiv.symm_apply_eq, equivOf_apply, map_comp_apply, ← h, ← map_comp_apply,
    ← equivOf_apply 𝕃 hΦ, AddEquiv.apply_symm_apply]

end Equiv

end LowerLTheory

section Criteria

variable {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B}

theorem FiltrationHom.isUnitaryEquiv_quot (Φ : LTheory.FiltrationHom F F') [Φ.toHom.F.Full]
    (hrefl : ∀ {X Y : A} (f : X ⟶ Y), LTheory.FactorsThrough F'.U (Φ.toHom.F.map f) → LTheory.FactorsThrough F.U f)
    (hess : ∀ Y : B, ∃ (X : A) (u : Φ.toHom.F.obj X ⟶ Y) (v : Y ⟶ Φ.toHom.F.obj X),
      B.inv.star u = v ∧ LTheory.FactorsThrough F'.U (u ≫ v - 𝟙 _) ∧
        LTheory.FactorsThrough F'.U (v ≫ u - 𝟙 _)) :
    LTheory.IsUnitaryEquiv Φ.quot := by
  haveI : Φ.quot.F.Full := ⟨fun {X Y} g ↦ by
    obtain ⟨g, rfl⟩ := (Quotient.functor (LTheory.factorRel F'.U)).map_surjective g
    exact ⟨(Quotient.functor _).map (Φ.toHom.F.preimage g), by
      change (Quotient.functor _).map (Φ.toHom.F.map _) = _
      rw [Functor.map_preimage]⟩⟩
  haveI : Φ.quot.F.Faithful := ⟨fun {X Y} f g hfg ↦ by
    obtain ⟨f, rfl⟩ := (Quotient.functor (LTheory.factorRel F.U)).map_surjective f
    obtain ⟨g, rfl⟩ := (Quotient.functor (LTheory.factorRel F.U)).map_surjective g
    change (Quotient.functor _).map (Φ.toHom.F.map f) =
      (Quotient.functor _).map (Φ.toHom.F.map g) at hfg
    rw [quot_map_eq_iff, ← Functor.map_sub] at hfg
    exact (quot_map_eq_iff _ _).mpr (hrefl _ hfg)⟩
  refine UnitaryInverse.invCat_equiv (A := F.quot) (B := F'.quot) (Φ := Φ.quot) fun Y ↦ ?_
  obtain ⟨X, u, v, huv, h₁, h₂⟩ := hess Y.as
  refine ⟨⟨X⟩, ⟨(Quotient.functor _).map u, (Quotient.functor _).map v, ?_, ?_⟩, ?_⟩
  · erw [← Functor.map_comp]
    exact ((quot_map_eq_iff _ (𝟙 _)).mpr h₁).trans ((Quotient.functor _).map_id _)
  · erw [← Functor.map_comp]
    exact (quot_map_eq_iff _ _).mpr h₂
  · change (Quotient.functor _).map (B.inv.star u) = _
    rw [huv]

theorem isUnitaryEquiv_comp_proj {V : LTheory.InvCat} (ι : V ⟶ B) [ι.F.Full]
    (hrefl : ∀ {X Y : V} (f : X ⟶ Y), LTheory.FactorsThrough F'.U (ι.F.map f) → f = 0)
    (hess : ∀ Y : B, ∃ (X : V) (u : ι.F.obj X ⟶ Y) (v : Y ⟶ ι.F.obj X),
      B.inv.star u = v ∧ LTheory.FactorsThrough F'.U (u ≫ v - 𝟙 _) ∧
        LTheory.FactorsThrough F'.U (v ≫ u - 𝟙 _)) :
    LTheory.IsUnitaryEquiv (ι ≫ F'.proj) := by
  haveI : (ι ≫ F'.proj).F.Full := ⟨fun {X Y} g ↦ by
    obtain ⟨g, rfl⟩ := (Quotient.functor (LTheory.factorRel F'.U)).map_surjective g
    exact ⟨ι.F.preimage g, by
      change (Quotient.functor _).map (ι.F.map _) = _
      rw [Functor.map_preimage]⟩⟩
  haveI : (ι ≫ F'.proj).F.Faithful := ⟨fun {X Y} f g hfg ↦ by
    change (Quotient.functor _).map (ι.F.map f) = (Quotient.functor _).map (ι.F.map g) at hfg
    rw [quot_map_eq_iff, ← Functor.map_sub] at hfg
    exact sub_eq_zero.mp (hrefl _ hfg)⟩
  refine UnitaryInverse.invCat_equiv (A := V) (B := F'.quot) (Φ := ι ≫ F'.proj) fun Y ↦ ?_
  obtain ⟨X, u, v, huv, h₁, h₂⟩ := hess Y.as
  refine ⟨X, ⟨(Quotient.functor _).map u, (Quotient.functor _).map v, ?_, ?_⟩, ?_⟩
  · erw [← Functor.map_comp]
    exact ((quot_map_eq_iff _ (𝟙 _)).mpr h₁).trans ((Quotient.functor _).map_id _)
  · erw [← Functor.map_comp]
    exact (quot_map_eq_iff _ _).mpr h₂
  · change (Quotient.functor _).map (B.inv.star u) = _
    rw [huv]

end Criteria

namespace InvCat

variable (A)

protected def subMap {V V' : ObjectProperty A} [LTheory.IsAdditiveSub V] [LTheory.IsAdditiveSub V'] (h : ∀ X, V X → V' X) :
    A.sub V ⟶ A.sub V' where
  F := ObjectProperty.ιOfLE h
  additive := ⟨ObjectProperty.hom_ext _ rfl⟩
  map_star _ := rfl

protected instance {V V' : ObjectProperty A} [LTheory.IsAdditiveSub V] [LTheory.IsAdditiveSub V'] (h : ∀ X, V X → V' X) :
    (A.subMap h).F.Full :=
  inferInstanceAs (ObjectProperty.ιOfLE h).Full

protected def subRestrict (T : A ⟶ A) {V : ObjectProperty A} [LTheory.IsAdditiveSub V]
    (hT : ∀ X, V X → V (T.F.obj X)) : A.sub V ⟶ A.sub V where
  F := V.lift (V.ι ⋙ T.F) fun X ↦ hT _ X.2
  additive := ⟨ObjectProperty.hom_ext _ T.F.map_add⟩
  map_star f := ObjectProperty.hom_ext _ (T.map_star f.hom)

variable {A}

theorem subRestrict_comp_subMap (T : A ⟶ A) {V V' : ObjectProperty A} [LTheory.IsAdditiveSub V]
    [LTheory.IsAdditiveSub V'] (hT : ∀ X, V X → V (T.F.obj X)) (hT' : ∀ X, V' X → V' (T.F.obj X))
    (h : ∀ X, V X → V' X) : A.subRestrict T hT ≫ A.subMap h = A.subMap h ≫ A.subRestrict T hT' :=
  rfl

protected def subTopIso (V : ObjectProperty A) [LTheory.IsAdditiveSub V] (hV : ∀ X, V X) : A.sub V ≅ A where
  hom := A.subIncl V
  inv :=
    { F := V.lift (𝟭 A) hV
      additive := ⟨ObjectProperty.hom_ext _ rfl⟩
      map_star _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem subTopIso_hom_comp (T : A ⟶ A) (V : ObjectProperty A) [LTheory.IsAdditiveSub V] (hV : ∀ X, V X) :
    A.subRestrict T (fun X _ ↦ hV (T.F.obj X)) ≫ (InvCat.subTopIso V hV).hom = (InvCat.subTopIso V hV).hom ≫ T :=
  rfl

end InvCat

theorem factorsThrough_sub_of_eq {U : ObjectProperty A} [LTheory.IsAdditiveSub U] {X Y : A}
    {f g : X ⟶ Y} (h : f = g) : LTheory.FactorsThrough U (f - g) := by
  rw [h, sub_self]
  exact LTheory.FactorsThrough.zero

namespace KaroubiFiltration

variable (F F' : LTheory.KaroubiFiltration A) {V V' : ObjectProperty A} [LTheory.IsAdditiveSub V]
  [V.IsStableUnderRetracts] [LTheory.IsAdditiveSub V'] [V'.IsStableUnderRetracts]

theorem factorsThrough_restrict_iff (hFV : ∀ X, F.U X → V X) {X Y : A.sub V} (f : X ⟶ Y) :
    LTheory.FactorsThrough (F.restrict V).U f ↔ LTheory.FactorsThrough F.U f.hom := by
  constructor
  · rintro ⟨W, hW, u, v, rfl⟩
    exact ⟨W.obj, hW, u.hom, v.hom, rfl⟩
  · rintro ⟨W, hW, u, v, h⟩
    exact ⟨⟨W, hFV _ hW⟩, hW, ObjectProperty.homMk u, ObjectProperty.homMk v,
      ObjectProperty.hom_ext _ h⟩

protected def restrictMap (hU : ∀ X, F.U X → F'.U X) (hV : ∀ X, V X → V' X) :
    LTheory.FiltrationHom (F.restrict V) (F'.restrict V') :=
  ⟨A.subMap hV, fun _ h ↦ hU _ h⟩

protected def restrictTo (hU : ∀ X, F.U X → F'.U X) : LTheory.FiltrationHom (F.restrict V) F' :=
  ⟨A.subIncl V, fun _ h ↦ hU _ h⟩

protected instance : (A.subIncl V).F.Full := inferInstanceAs V.ι.Full

private def restrictEndo (T : A ⟶ A) (hTU : ∀ X, F.U X → F.U (T.F.obj X))
    (hTV : ∀ X, V X → V (T.F.obj X)) : LTheory.FiltrationHom (F.restrict V) (F.restrict V) :=
  ⟨A.subRestrict T hTV, fun _ h ↦ hTU _ h⟩

variable {F F'}

theorem restrictSubIso_hom_comp (hFV : ∀ X, F.U X → V X) :
    (F.restrictSubIso V hFV).hom ≫ A.subMap hFV = (F.restrict V).incl :=
  rfl

theorem restrictTo_sub_comp (hU : ∀ X, F.U X → F'.U X) (hFV : ∀ X, F.U X → V X) :
    (F.restrictTo F' (V := V) hU).sub ≫ (Iso.refl F'.sub).hom =
      (F.restrictSubIso V hFV).hom ≫ A.subMap hU :=
  rfl

theorem restrictMap_sub_comp (hU : ∀ X, F.U X → F'.U X) (hV : ∀ X, V X → V' X)
    (hFV : ∀ X, F.U X → V X) (hF'V' : ∀ X, F'.U X → V' X) :
    (F.restrictMap F' hU hV).sub ≫ (F'.restrictSubIso V' hF'V').hom =
      (F.restrictSubIso V hFV).hom ≫ A.subMap hU :=
  rfl

theorem restrictEndo_sub_comp (T : A ⟶ A) (hTU : ∀ X, F.U X → F.U (T.F.obj X))
    (hTV : ∀ X, V X → V (T.F.obj X)) (hFV : ∀ X, F.U X → V X) :
    (F.restrictEndo T hTU hTV).sub ≫ (F.restrictSubIso V hFV).hom =
      (F.restrictSubIso V hFV).hom ≫ A.subRestrict T hTU :=
  rfl

theorem restrictEndo_comp_restrictMap (T : A ⟶ A) (hU : ∀ X, F.U X → F'.U X)
    (hV : ∀ X, V X → V' X) (hTU : ∀ X, F.U X → F.U (T.F.obj X))
    (hTV : ∀ X, V X → V (T.F.obj X)) (hTU' : ∀ X, F'.U X → F'.U (T.F.obj X))
    (hTV' : ∀ X, V' X → V' (T.F.obj X)) :
    (F.restrictEndo T hTU hTV).comp (F.restrictMap F' hU hV) =
      (F.restrictMap F' hU hV).comp (F'.restrictEndo T hTU' hTV') :=
  rfl

theorem bdLift_map_restrictSubIso (hU : ∀ X, F.U X → F'.U X) (hFV : ∀ X, F.U X → V X)
    (hF'V : ∀ X, F'.U X → V X) {N : ℤ} (X : LTheory.SymPair (A.sub V).inv N)
    (hY : ∀ r, (F.restrict V).U (X.bd.C.X r)) :
    ((X.bdLift (F.restrict V) hY).map (F.restrictSubIso V hFV).hom).map (A.subMap hU) =
      (X.bdLift (F'.restrict V) fun r ↦ hU _ (hY r)).map (F'.restrictSubIso V hF'V).hom :=
  rfl

theorem isUnitaryEquiv_restrictMap (hU : ∀ X, F.U X → F'.U X) (hV : ∀ X, V X → V' X)
    (hFV : ∀ X, F.U X → V X) (hF'V' : ∀ X, F'.U X → V' X)
    (hrefl : ∀ {X Y : A} (f : X ⟶ Y), V X → V Y → LTheory.FactorsThrough F'.U f → LTheory.FactorsThrough F.U f)
    (hess : ∀ Y : A, V' Y → ∃ (X : A) (_ : V X) (u : X ⟶ Y) (v : Y ⟶ X),
      A.inv.star u = v ∧ u ≫ v = 𝟙 X ∧ LTheory.FactorsThrough F'.U (v ≫ u - 𝟙 Y)) :
    LTheory.IsUnitaryEquiv (F.restrictMap F' hU hV).quot := by
  haveI : (F.restrictMap F' hU hV).toHom.F.Full := inferInstanceAs (A.subMap hV).F.Full
  refine LTheory.FiltrationHom.isUnitaryEquiv_quot _ (fun {X Y} f hf ↦ ?_) fun Y ↦ ?_
  · rw [factorsThrough_restrict_iff F' hF'V'] at hf
    exact (factorsThrough_restrict_iff F hFV f).mpr (hrefl f.hom X.2 Y.2 hf)
  · obtain ⟨X, hX, u, v, huv, h₁, h₂⟩ := hess Y.obj Y.2
    refine ⟨⟨X, hX⟩, ObjectProperty.homMk u, ObjectProperty.homMk v,
      ObjectProperty.hom_ext _ huv, ?_, (factorsThrough_restrict_iff F' hF'V' _).mpr h₂⟩
    exact factorsThrough_sub_of_eq (ObjectProperty.hom_ext _ h₁)

theorem isUnitaryEquiv_restrictTo (hU : ∀ X, F.U X → F'.U X) (hFV : ∀ X, F.U X → V X)
    (hrefl : ∀ {X Y : A} (f : X ⟶ Y), V X → V Y → LTheory.FactorsThrough F'.U f → LTheory.FactorsThrough F.U f)
    (hess : ∀ Y : A, ∃ (X : A) (_ : V X) (u : X ⟶ Y) (v : Y ⟶ X),
      A.inv.star u = v ∧ u ≫ v = 𝟙 X ∧ LTheory.FactorsThrough F'.U (v ≫ u - 𝟙 Y)) :
    LTheory.IsUnitaryEquiv (F.restrictTo F' (V := V) hU).quot := by
  haveI : (F.restrictTo F' (V := V) hU).toHom.F.Full := inferInstanceAs (A.subIncl V).F.Full
  refine LTheory.FiltrationHom.isUnitaryEquiv_quot _ (fun {X Y} f hf ↦ ?_) fun Y ↦ ?_
  · exact (factorsThrough_restrict_iff F hFV f).mpr (hrefl f.hom X.2 Y.2 hf)
  · obtain ⟨X, hX, u, v, huv, h₁, h₂⟩ := hess Y
    refine ⟨⟨X, hX⟩, u, v, huv, ?_, h₂⟩
    exact factorsThrough_sub_of_eq h₁

omit [V.IsStableUnderRetracts] in

theorem isUnitaryEquiv_subMap_proj (hV : ∀ X, V X → V' X) (hF'V' : ∀ X, F'.U X → V' X)
    (hrefl : ∀ {X Y : A} (f : X ⟶ Y), V X → V Y → LTheory.FactorsThrough F'.U f → f = 0)
    (hess : ∀ Y : A, V' Y → ∃ (X : A) (_ : V X) (u : X ⟶ Y) (v : Y ⟶ X),
      A.inv.star u = v ∧ u ≫ v = 𝟙 X ∧ LTheory.FactorsThrough F'.U (v ≫ u - 𝟙 Y)) :
    LTheory.IsUnitaryEquiv (A.subMap hV ≫ (F'.restrict V').proj) := by
  refine isUnitaryEquiv_comp_proj _ (fun {X Y} f hf ↦ ?_) fun Y ↦ ?_
  · rw [factorsThrough_restrict_iff F' hF'V'] at hf
    exact ObjectProperty.hom_ext _ (hrefl f.hom X.2 Y.2 hf)
  · obtain ⟨X, hX, u, v, huv, h₁, h₂⟩ := hess Y.obj Y.2
    refine ⟨⟨X, hX⟩, ObjectProperty.homMk u, ObjectProperty.homMk v,
      ObjectProperty.hom_ext _ huv, ?_, (factorsThrough_restrict_iff F' hF'V' _).mpr h₂⟩
    exact factorsThrough_sub_of_eq (ObjectProperty.hom_ext _ h₁)

end KaroubiFiltration

namespace LowerLTheory

variable (𝕃 : LTheory.LowerLTheory)

section MayerVietoris

variable {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B} (Φ : LTheory.FiltrationHom F F')
  (hΦ : LTheory.IsUnitaryEquiv Φ.quot) {C₁ C₂ : LTheory.InvCat} (u₁ : F.sub ≅ C₁) (u₂ : F'.sub ≅ C₂)
  (ι₁ : C₁ ⟶ A) (ι₂ : C₂ ⟶ B) (k : C₁ ⟶ C₂)

protected def mvBdryOf (n : ℤ) : 𝕃.L B (n + 1) →+ 𝕃.L C₁ n :=
  MVNilpotence.mvBdry (fun n ↦ (𝕃.map u₁.hom n).comp (𝕃.bdry F n)) (fun n ↦ 𝕃.map F'.proj n)
    (𝕃.equivOf hΦ) n

theorem isLES_mayerVietoris (h₁ : u₁.hom ≫ ι₁ = F.incl) (h₂ : u₂.hom ≫ ι₂ = F'.incl)
    (hk : Φ.sub ≫ u₂.hom = u₁.hom ≫ k) :
    MVNilpotence.IsLES (MVNilpotence.mvIn (fun n ↦ 𝕃.map ι₁ n) (fun n ↦ 𝕃.map k n))
      (MVNilpotence.mvOut (fun n ↦ 𝕃.map ι₂ n) (fun n ↦ 𝕃.map Φ.toHom n)) (𝕃.mvBdryOf Φ hΦ u₁) := by
  have hι : ι₁ ≫ Φ.toHom = k ≫ ι₂ := by
    rw [← cancel_epi u₁.hom, ← assoc, h₁, Φ.incl_comp, ← h₂, ← assoc, hk, assoc]
  refine MVNilpotence.IsLES.mayerVietoris (𝕃.isLES_iso F u₁ ι₁ h₁) (𝕃.isLES_iso F' u₂ ι₂ h₂)
    (fun n ↦ 𝕃.map_comp_eq hι n) (fun n ↦ 𝕃.map_comp_eq Φ.comp_proj n) fun n ↦ ?_
  ext x
  change 𝕃.map k n (𝕃.map u₁.hom n (𝕃.bdry F n x)) =
    𝕃.map u₂.hom n (𝕃.bdry F' n (𝕃.map Φ.quot (n + 1) x))
  rw [← AddMonoidHom.comp_apply (𝕃.bdry F' n), 𝕃.bdry_natural, AddMonoidHom.comp_apply,
    map_comp_apply, map_comp_apply, hk]

end MayerVietoris

section Representatives

variable {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B} (Φ : LTheory.FiltrationHom F F')

theorem bdry_symm_cls (e : ∀ n, 𝕃.L F.quot n ≃+ 𝕃.L F'.quot n)
    (he : ∀ n x, e n x = 𝕃.map Φ.quot n x) {N : ℤ} (X : LTheory.SymPair A.inv N)
    (hU : ∀ r, F.U (X.bd.C.X r)) (Q : LTheory.SymPoincare F'.quot.inv (N + 1))
    (hQ : LTheory.SymPoincare.Isometric ((X.map Φ.toHom).toQuot F' fun r ↦ Φ.map_mem _ (hU r)) Q) :
    𝕃.bdry F N ((e (N + 1)).symm (𝕃.cls F'.quot (N + 1) (LTheory.Lconc.cls Q))) =
      𝕃.bsign N • 𝕃.cls F.sub N (LTheory.Lconc.cls (X.bdLift F hU)) := by
  have : 𝕃.cls F'.quot (N + 1) (LTheory.Lconc.cls Q) =
      e (N + 1) (𝕃.cls F.quot (N + 1) (LTheory.Lconc.cls (X.toQuot F hU))) := by
    rw [he, ← 𝕃.cls_map, LTheory.Lconc.map_cls, LTheory.SymPair.toQuot_map F X hU Φ fun r ↦ Φ.map_mem _ (hU r),
      LTheory.Lconc.cls_eq_of_isometric hQ]
  rw [this, AddEquiv.symm_apply_apply, 𝕃.bdry_pair]

theorem bdry_symm_proj_cls (e : ∀ n, 𝕃.L F.quot n ≃+ 𝕃.L F'.quot n)
    (he : ∀ n x, e n x = 𝕃.map Φ.quot n x) {N : ℤ} (X : LTheory.SymPair A.inv N)
    (hU : ∀ r, F.U (X.bd.C.X r)) (P : LTheory.SymPoincare B.inv (N + 1))
    (hP : LTheory.SymPoincare.Isometric ((X.map Φ.toHom).toQuot F' fun r ↦ Φ.map_mem _ (hU r))
      (P.map F'.proj)) :
    𝕃.bdry F N ((e (N + 1)).symm (𝕃.map F'.proj (N + 1) (𝕃.cls B (N + 1) (LTheory.Lconc.cls P)))) =
      𝕃.bsign N • 𝕃.cls F.sub N (LTheory.Lconc.cls (X.bdLift F hU)) := by
  rw [← 𝕃.cls_map, LTheory.Lconc.map_cls, 𝕃.bdry_symm_cls Φ e he X hU _ hP]

variable (hΦ : LTheory.IsUnitaryEquiv Φ.quot) {C₁ : LTheory.InvCat} (u₁ : F.sub ≅ C₁)

theorem mvBdryOf_cls {N : ℤ} (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r))
    (P : LTheory.SymPoincare B.inv (N + 1))
    (hP : LTheory.SymPoincare.Isometric ((X.map Φ.toHom).toQuot F' fun r ↦ Φ.map_mem _ (hU r))
      (P.map F'.proj)) :
    𝕃.mvBdryOf Φ hΦ u₁ N (𝕃.cls B (N + 1) (LTheory.Lconc.cls P)) =
      𝕃.bsign N • 𝕃.cls C₁ N (LTheory.Lconc.cls ((X.bdLift F hU).map u₁.hom)) := by
  change 𝕃.map u₁.hom N (𝕃.bdry F N ((𝕃.equivOf hΦ (N + 1)).symm
    (𝕃.map F'.proj (N + 1) (𝕃.cls B (N + 1) (LTheory.Lconc.cls P))))) = _
  rw [𝕃.bdry_symm_proj_cls Φ _ (fun _ _ ↦ rfl) X hU P hP, Units.smul_def, Units.smul_def,
    map_zsmul, ← 𝕃.cls_map, LTheory.Lconc.map_cls]

end Representatives

section Restrict

variable {F F' : LTheory.KaroubiFiltration A} {V V' : ObjectProperty A} [LTheory.IsAdditiveSub V]
  [V.IsStableUnderRetracts] [LTheory.IsAdditiveSub V'] [V'.IsStableUnderRetracts]
  (hU : ∀ X, F.U X → F'.U X) (hV : ∀ X, V X → V' X) (hFV : ∀ X, F.U X → V X)
  (hF'V' : ∀ X, F'.U X → V' X) (hΦ : LTheory.IsUnitaryEquiv (F.restrictMap F' hU hV).quot)

theorem isLES_mayerVietoris_restrict :
    MVNilpotence.IsLES (MVNilpotence.mvIn (fun n ↦ 𝕃.map (A.subMap hFV) n) (fun n ↦ 𝕃.map (A.subMap hU) n))
      (MVNilpotence.mvOut (fun n ↦ 𝕃.map (A.subMap hF'V') n) (fun n ↦ 𝕃.map (A.subMap hV) n))
      (𝕃.mvBdryOf (F.restrictMap F' hU hV) hΦ (F.restrictSubIso V hFV)) :=
  𝕃.isLES_mayerVietoris _ hΦ _ (F'.restrictSubIso V' hF'V') _ _ _
    (LTheory.KaroubiFiltration.restrictSubIso_hom_comp hFV)
    (LTheory.KaroubiFiltration.restrictSubIso_hom_comp hF'V')
    (LTheory.KaroubiFiltration.restrictMap_sub_comp hU hV hFV hF'V')

theorem isLES_mayerVietoris_restrictTo
    (hΦ : LTheory.IsUnitaryEquiv (F.restrictTo F' (V := V) hU).quot) :
    MVNilpotence.IsLES (MVNilpotence.mvIn (fun n ↦ 𝕃.map (A.subMap hFV) n) (fun n ↦ 𝕃.map (A.subMap hU) n))
      (MVNilpotence.mvOut (fun n ↦ 𝕃.map F'.incl n) (fun n ↦ 𝕃.map (A.subIncl V) n))
      (𝕃.mvBdryOf (F.restrictTo F' hU) hΦ (F.restrictSubIso V hFV)) :=
  𝕃.isLES_mayerVietoris _ hΦ _ (Iso.refl F'.sub) _ _ _
    (LTheory.KaroubiFiltration.restrictSubIso_hom_comp hFV) (Category.id_comp _)
    (LTheory.KaroubiFiltration.restrictTo_sub_comp hU hFV)

theorem mvBdryOf_restrict_comm (T : A ⟶ A) (hTU : ∀ X, F.U X → F.U (T.F.obj X))
    (hTV : ∀ X, V X → V (T.F.obj X)) (hTU' : ∀ X, F'.U X → F'.U (T.F.obj X))
    (hTV' : ∀ X, V' X → V' (T.F.obj X)) (n : ℤ) (x : 𝕃.L (A.sub V') (n + 1)) :
    𝕃.mvBdryOf (F.restrictMap F' hU hV) hΦ (F.restrictSubIso V hFV) n
        (𝕃.map (A.subRestrict T hTV') (n + 1) x) =
      𝕃.map (A.subRestrict T hTU) n
        (𝕃.mvBdryOf (F.restrictMap F' hU hV) hΦ (F.restrictSubIso V hFV) n x) := by
  refine mvBdry_comm (νC := 𝕃.map (F.restrictEndo T hTU hTV).quot (n + 1))
    (νC' := 𝕃.map (F'.restrictEndo T hTU' hTV').quot (n + 1)) (fun c ↦ ?_) (fun c ↦ ?_)
    (fun b ↦ ?_) x
  · change 𝕃.map _ n (𝕃.bdry _ n (𝕃.map _ (n + 1) c)) = 𝕃.map _ n (𝕃.map _ n (𝕃.bdry _ n c))
    rw [← AddMonoidHom.comp_apply (𝕃.bdry _ n), 𝕃.bdry_natural, AddMonoidHom.comp_apply,
      map_comp_apply, map_comp_apply, LTheory.KaroubiFiltration.restrictEndo_sub_comp T hTU hTV hFV]
  · change 𝕃.map _ (n + 1) (𝕃.map _ (n + 1) c) = 𝕃.map _ (n + 1) (𝕃.map _ (n + 1) c)
    rw [map_comp_apply, map_comp_apply, ← LTheory.FiltrationHom.comp_quot, ← LTheory.FiltrationHom.comp_quot,
      LTheory.KaroubiFiltration.restrictEndo_comp_restrictMap T hU hV hTU hTV hTU' hTV']
  · rw [map_comp_apply, map_comp_apply]
    exact congrArg (fun Θ ↦ 𝕃.map Θ (n + 1) b) (F'.restrictEndo T hTU' hTV').comp_proj

omit [V.IsStableUnderRetracts] in

protected def projSepOf (hS : LTheory.IsUnitaryEquiv (A.subMap hV ≫ (F'.restrict V').proj)) (n : ℤ) :
    𝕃.L (A.sub V') n →+ 𝕃.L (A.sub V) n :=
  (𝕃.equivOf hS n).symm.toAddMonoidHom.comp (𝕃.map (F'.restrict V').proj n)

omit [V.IsStableUnderRetracts] in
theorem projSepOf_subMap (hS : LTheory.IsUnitaryEquiv (A.subMap hV ≫ (F'.restrict V').proj)) (n : ℤ)
    (x : 𝕃.L (A.sub V) n) : 𝕃.projSepOf hV hS n (𝕃.map (A.subMap hV) n x) = x := by
  simp only [LowerLTheory.projSepOf, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, map_comp_apply]
  exact 𝕃.equivOf_symm_map hS n x

end Restrict

section Cut

variable {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B} {Φ : LTheory.FiltrationHom F F'}

theorem _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.FiltrationHom.ext' {Ψ₁ Ψ₂ : LTheory.FiltrationHom F F'}
    (h : Ψ₁.toHom = Ψ₂.toHom) : Ψ₁ = Ψ₂ := by
  cases Ψ₁
  cases Ψ₂
  cases h
  rfl

protected def cutOf (hΦ : LTheory.IsUnitaryEquiv Φ.quot) {Q₀ : LTheory.InvCat} (q : Q₀ ⟶ F'.quot) (n : ℤ) :
    𝕃.L Q₀ (n + 1) →+ 𝕃.L F.sub n :=
  (𝕃.bdry F n).comp ((𝕃.equivOf hΦ (n + 1)).symm.toAddMonoidHom.comp (𝕃.map q (n + 1)))

theorem cutOf_natural {A₂ B₂ : LTheory.InvCat} {F₂ : LTheory.KaroubiFiltration A₂} {F₂' : LTheory.KaroubiFiltration B₂}
    {Φ₂ : LTheory.FiltrationHom F₂ F₂'} (hΦ : LTheory.IsUnitaryEquiv Φ.quot) (hΦ₂ : LTheory.IsUnitaryEquiv Φ₂.quot)
    {Q₀ Q₂ : LTheory.InvCat} (q : Q₀ ⟶ F'.quot) (q₂ : Q₂ ⟶ F₂'.quot) (α : LTheory.FiltrationHom F F₂)
    (β : LTheory.FiltrationHom F' F₂') (γ : Q₀ ⟶ Q₂) (hαβ : Φ.toHom ≫ β.toHom = α.toHom ≫ Φ₂.toHom)
    (hq : q ≫ β.quot = γ ≫ q₂) (n : ℤ) :
    (𝕃.map α.sub n).comp (𝕃.cutOf hΦ q n) = (𝕃.cutOf hΦ₂ q₂ n).comp (𝕃.map γ (n + 1)) := by
  have hquot : Φ.quot ≫ β.quot = α.quot ≫ Φ₂.quot := by
    rw [← LTheory.FiltrationHom.comp_quot, ← LTheory.FiltrationHom.comp_quot,
      LTheory.FiltrationHom.ext' (Ψ₁ := Φ.comp β) (Ψ₂ := α.comp Φ₂) hαβ]
  ext x
  simp only [LowerLTheory.cutOf, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [map_comp_apply, ← hq, ← map_comp_apply,
    𝕃.equivOf_symm_natural hΦ hΦ₂ α.quot β.quot hquot, ← AddMonoidHom.comp_apply (𝕃.map α.sub n),
    ← 𝕃.bdry_natural, AddMonoidHom.comp_apply]

end Cut

end LowerLTheory

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.InducedClassUniform
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal

open Filter Matrix CategoryTheory CategoryTheory.Limits Metric
open scoped ENNReal Topology Pointwise

theorem tendsto_iSup_of_forall_seq {J : ℕ → Type*} [∀ i, Finite (J i)] [∀ i, Nonempty (J i)]
    {f : ∀ i, J i → ℝ≥0∞} (h : ∀ j : ∀ i, J i, Tendsto (fun i ↦ f i (j i)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ ⨆ j, f i j) atTop (𝓝 0) := by
  choose j hj using fun i ↦ exists_eq_ciSup_of_finite (f := f i)
  exact (h j).congr fun i ↦ hj i

section MatEd

variable {H X A B : Type*} [Group H] [MulAction H X] [PseudoEMetricSpace X] (Z : Set X)

protected def matEd (u : Matrix B A ℚ) (source : A → X) (target : B → X) : ℝ≥0∞ :=
  ⨆ (b) (a) (_ : u b a ≠ 0), max (infEDist (target b) Z) (infEDist (source a) Z)

variable {Z} {u v : Matrix B A ℚ} {source : A → X} {target : B → X}

theorem matEd_le_iff {r : ℝ≥0∞} :
    HSFormal.matEd Z u source target ≤ r ↔
      ∀ b a, u b a ≠ 0 → infEDist (target b) Z ≤ r ∧ infEDist (source a) Z ≤ r := by
  simp only [HSFormal.matEd, iSup_le_iff, max_le_iff]

theorem infEDist_le_matEd {b : B} {a : A} (h : u b a ≠ 0) :
    infEDist (target b) Z ≤ HSFormal.matEd Z u source target ∧
      infEDist (source a) Z ≤ HSFormal.matEd Z u source target :=
  matEd_le_iff.mp le_rfl b a h

theorem matEd_smul_le (c : ℚ) : HSFormal.matEd Z (c • u) source target ≤ HSFormal.matEd Z u source target :=
  matEd_le_iff.mpr fun b a h ↦ infEDist_le_matEd (by
    rw [Matrix.smul_apply, smul_eq_mul] at h
    exact right_ne_zero_of_mul h)

theorem matEd_neg : HSFormal.matEd Z (-u) source target = HSFormal.matEd Z u source target := by
  simp [HSFormal.matEd]

theorem matEd_sum_le {ι : Type*} (s : Finset ι) (w : ι → Matrix B A ℚ) :
    HSFormal.matEd Z (∑ j ∈ s, w j) source target ≤ ⨆ j ∈ s, HSFormal.matEd Z (w j) source target := by
  refine matEd_le_iff.mpr fun b a hba ↦ ?_
  erw [Finset.sum_apply, Finset.sum_apply] at hba
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hba
  have := infEDist_le_matEd (Z := Z) (source := source) (target := target) hne
  exact ⟨this.1.trans (le_iSup₂_of_le j hj le_rfl), this.2.trans (le_iSup₂_of_le j hj le_rfl)⟩

theorem matEd_sheet [IsIsometricSMul H X] {Γ : Type*} [Group Γ] (hZ : ∀ h : H, h • Z = Z) (ρ : Γ →* H) (g : Γ)
    (u : Matrix B A ℚ) :
    HSFormal.matEd Z (HSFormal.sheet g u) (HSFormal.sheetLabel ρ source) (HSFormal.sheetLabel ρ target) =
      HSFormal.matEd Z u source target := by
  refine le_antisymm (matEd_le_iff.mpr fun p q hpq ↦ ?_) (matEd_le_iff.mpr fun b a hba ↦ ?_)
  · obtain ⟨-, hu⟩ := sheet_apply_ne_zero hpq
    simpa [HSFormal.sheetLabel, infEDist_smul_of_invariant hZ] using infEDist_le_matEd (Z := Z)
      (source := source) (target := target) hu
  · have h : HSFormal.sheet g u (b, 1) (a, g) ≠ 0 := by simpa using hba
    simpa [HSFormal.sheetLabel, infEDist_smul_of_invariant hZ] using
      infEDist_le_matEd (Z := Z) (source := HSFormal.sheetLabel ρ source) (target := HSFormal.sheetLabel ρ target) h

end MatEd

open LTheory AsymptoticObject AsymptoticCategory Compression

section Ext

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X] (Z : Set X)

private abbrev extO (M : HSFormal.AsymptoticObject π X) : LTheory.exteriorInvCat π Z :=
  HSFormal.ExteriorCategory.functor.obj (HSFormal.AsymptoticCategory.functor.obj M)

protected abbrev extM {M N : HSFormal.AsymptoticObject π X} (f : M ⟶ N) : extO Z M ⟶ extO Z N :=
  HSFormal.ExteriorCategory.functor.map (HSFormal.AsymptoticCategory.functor.map f)

variable {Z} {M N P : HSFormal.AsymptoticObject π X}

theorem extM_comp (f : M ⟶ N) (g : N ⟶ P) : HSFormal.extM Z f ≫ HSFormal.extM Z g = HSFormal.extM Z (f ≫ g) := by
  simp only [HSFormal.extM, Functor.map_comp]
  rfl

theorem extM_add (f g : M ⟶ N) : HSFormal.extM Z f + HSFormal.extM Z g = HSFormal.extM Z (f + g) := by
  simp only [HSFormal.extM, Functor.map_add]
  rfl

theorem extM_sub (f g : M ⟶ N) : HSFormal.extM Z f - HSFormal.extM Z g = HSFormal.extM Z (f - g) := by
  simp only [HSFormal.extM, Functor.map_sub]
  rfl

theorem extM_zsmul (n : ℤ) (f : M ⟶ N) : n • HSFormal.extM Z f = HSFormal.extM Z (n • f) := by
  simp only [HSFormal.extM, Functor.map_zsmul]
  rfl

theorem extM_units_smul (u : ℤˣ) (f : M ⟶ N) : u • HSFormal.extM Z f = HSFormal.extM Z ((u : ℤ) • f) := by
  rw [Units.smul_def, extM_zsmul]

theorem extM_units_smul_rat (u : ℤˣ) (f : M ⟶ N) :
    u • HSFormal.extM Z f = HSFormal.extM Z (((u : ℤ) : ℚ) • f) := by
  rw [extM_units_smul, Int.cast_smul_eq_zsmul]

theorem extM_id (M : HSFormal.AsymptoticObject π X) : HSFormal.extM Z (𝟙 M) = 𝟙 _ := by
  rw [HSFormal.extM, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

theorem extM_star (f : M ⟶ N) :
    (LTheory.exteriorInvCat π Z).inv.star (HSFormal.extM Z f) = HSFormal.extM Z (HSFormal.AsymptoticObject.transpose f) :=
  rfl

theorem extM_eq_iff (f g : M ⟶ N) :
    HSFormal.extM Z f = HSFormal.extM Z g ↔ Tendsto (AsymptoticObject.endpointDist Z (f - g).1) atTop (𝓝 0) := by
  erw [HSFormal.extM, HSFormal.extM, HSFormal.ExteriorCategory.functor_map_eq_iff, ← Functor.map_sub, inIdeal_map_iff]

theorem exists_extM {A B : LTheory.exteriorInvCat π Z} (φ : A ⟶ B) :
    ∃ f : A.as.as ⟶ B.as.as, HSFormal.extM Z f = φ := by
  obtain ⟨φ', rfl⟩ := (HSFormal.ExteriorCategory.functor (Z := Z)).map_surjective φ
  obtain ⟨f, rfl⟩ := HSFormal.AsymptoticCategory.exists_rep φ'
  exact ⟨f, rfl⟩

protected def repM {A B : LTheory.exteriorInvCat π Z} (φ : A ⟶ B) : A.as.as ⟶ B.as.as :=
  (exists_extM φ).choose

@[simp]
theorem extM_repM {A B : LTheory.exteriorInvCat π Z} (φ : A ⟶ B) : HSFormal.extM Z (HSFormal.repM φ) = φ :=
  (exists_extM φ).choose_spec

end Ext

section Uniform

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]
  {Z : Set X} (hZ : ∀ h : H, h • Z = Z) {M N : HSFormal.AsymptoticObject π X}

omit [IsIsometricSMul H X] [∀ i, Fintype (G i)] in
theorem endpointDist_eq_matEd (f : AsymptoticObject.Family M N) (i : ℕ) :
    AsymptoticObject.endpointDist Z f i = HSFormal.matEd Z (f i) (M.fullLabel i) (N.fullLabel i) :=
  rfl

include hZ in

theorem tendsto_matEd_of_extM_eq {f g : M ⟶ N} (h : HSFormal.extM Z f = HSFormal.extM Z g) (τ : ∀ i, G i)
    (R : AsymptoticObject.ScalarFamily M N) (hR : ∀ i, f.1 i - g.1 i = HSFormal.sheet (τ i) (R i)) :
    Tendsto (fun i ↦ HSFormal.matEd Z (R i) (M.label i) (N.label i)) atTop (𝓝 0) := by
  refine ((extM_eq_iff f g).mp h).congr fun i ↦ ?_
  rw [endpointDist_eq_matEd, sub_val, hR, fullLabel_eq_sheetLabel, fullLabel_eq_sheetLabel,
    matEd_sheet hZ]

include hZ in

theorem extM_eq_of_sum {J : ℕ → Type*} [∀ i, Fintype (J i)] (τ : ∀ i, J i → G i)
    (R : AsymptoticObject.GraphFamily J M N) {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (hR : ∀ i p, HSFormal.matEd Z (R i p) (M.label i) (N.label i) ≤ r i) {f g : M ⟶ N}
    (hfg : ∀ i, f.1 i - g.1 i = ∑ p, HSFormal.sheet (τ i p) (R i p)) : HSFormal.extM Z f = HSFormal.extM Z g := by
  rw [extM_eq_iff]
  refine tendsto_zero_of_le hr fun i ↦ ?_
  rw [endpointDist_eq_matEd, sub_val, hfg]
  refine (matEd_sum_le _ _).trans (iSup₂_le fun p _ ↦ ?_)
  rw [fullLabel_eq_sheetLabel, fullLabel_eq_sheetLabel, matEd_sheet hZ]
  exact hR i p

include hZ in

theorem extM_eq_of_sum_unif {J : ℕ → Type*} [∀ i, Fintype (J i)] (τ : ∀ i, J i → G i)
    (R : AsymptoticObject.GraphFamily J M N) (c : ∀ i, J i → ℚ)
    (hR : Tendsto (fun i ↦ ⨆ p, HSFormal.matEd Z (R i p) (M.label i) (N.label i)) atTop (𝓝 0))
    {f g : M ⟶ N} (hfg : ∀ i, f.1 i - g.1 i = ∑ p, HSFormal.sheet (τ i p) (c i p • R i p)) :
    HSFormal.extM Z f = HSFormal.extM Z g :=
  extM_eq_of_sum hZ τ (fun i p ↦ c i p • R i p) hR
    (fun _ p ↦ (matEd_smul_le _).trans (le_iSup_of_le p le_rfl)) hfg

omit [IsIsometricSMul H X] in

theorem extM_eq_of_forget_entries {f g : AsymptoticObject.forgetObj M ⟶ AsymptoticObject.forgetObj N} {r : ℕ → ℝ≥0∞}
    (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ i x y, (f.1 i - g.1 i) x y ≠ 0 →
      infEDist (N.fullLabel i (AsymptoticObject.forgetCoord N i x)) Z ≤ r i ∧
        infEDist (M.fullLabel i (AsymptoticObject.forgetCoord M i y)) Z ≤ r i) :
    HSFormal.extM Z f = HSFormal.extM Z g := by
  rw [extM_eq_iff]
  refine tendsto_zero_of_le hr fun i ↦ endpointDist_le_iff.mpr fun x y hxy ↦ ?_
  rw [fullLabel_forgetObj, fullLabel_forgetObj]
  exact h i x y hxy

end Uniform

section Scalar

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X] (Z : Set X)

protected def seqScalar (c : ℕ → ℚ) (M : HSFormal.AsymptoticObject π X) : M ⟶ M :=
  ⟨fun i ↦ c i • (𝟙 M : M ⟶ M).1 i,
    ⟨fun i ↦ ((𝟙 M : M ⟶ M).2.equivariant i).smul _,
      tendsto_zero_of_le (tendsto_propSeq (𝟙 M)) fun _ ↦ prop_smul_le _⟩⟩

@[simp]
theorem seqScalar_val (c : ℕ → ℚ) (M : HSFormal.AsymptoticObject π X) (i : ℕ) :
    (HSFormal.seqScalar c M).1 i = c i • (𝟙 M : M ⟶ M).1 i :=
  rfl

variable {M N : HSFormal.AsymptoticObject π X}

theorem comp_seqScalar_val (c : ℕ → ℚ) (f : M ⟶ N) (i : ℕ) :
    (f ≫ HSFormal.seqScalar c N).1 i = c i • f.1 i := by
  rw [comp_val, seqScalar_val, Matrix.smul_mul, ← comp_val, Category.comp_id]

theorem seqScalar_comm (c : ℕ → ℚ) (f : M ⟶ N) : HSFormal.seqScalar c M ≫ f = f ≫ HSFormal.seqScalar c N :=
  hom_ext fun i ↦ by simp

theorem seqScalar_comp (c c' : ℕ → ℚ) (M : HSFormal.AsymptoticObject π X) :
    HSFormal.seqScalar c M ≫ HSFormal.seqScalar c' M = HSFormal.seqScalar (c * c') M :=
  hom_ext fun i ↦ by simp [smul_smul]

theorem seqScalar_one (M : HSFormal.AsymptoticObject π X) : HSFormal.seqScalar 1 M = 𝟙 M :=
  hom_ext fun i ↦ by simp

theorem transpose_seqScalar (c : ℕ → ℚ) (M : HSFormal.AsymptoticObject π X) :
    HSFormal.AsymptoticObject.transpose (HSFormal.seqScalar c M) = HSFormal.seqScalar c M :=
  hom_ext fun i ↦ by simp

theorem forgetHom_seqScalar (c : ℕ → ℚ) (M : HSFormal.AsymptoticObject π X) :
    AsymptoticObject.forgetHom (HSFormal.seqScalar c M) = HSFormal.seqScalar c (AsymptoticObject.forgetObj M) :=
  hom_ext fun i ↦ by
    have h : (𝟙 (AsymptoticObject.forgetObj M) : AsymptoticObject.forgetObj M ⟶ AsymptoticObject.forgetObj M).1 i = (AsymptoticObject.forgetHom (𝟙 M)).1 i :=
      congrArg (fun f ↦ f.1 i) ((AsymptoticObject.forgetFunctor π X).map_id M).symm
    rw [forgetHom_val, seqScalar_val, seqScalar_val, h, forgetHom_val]
    rfl

protected def seqUnit (c : ℕ → ℚ) (hc : ∀ i, c i ≠ 0) : LTheory.CentralUnit (LTheory.exteriorInvCat π Z).inv where
  hom A := HSFormal.extM Z (HSFormal.seqScalar c A.as.as)
  inv A := HSFormal.extM Z (HSFormal.seqScalar c⁻¹ A.as.as)
  hom_inv A := by
    erw [extM_comp, seqScalar_comp, show c * c⁻¹ = 1 from funext fun i ↦ mul_inv_cancel₀ (hc i),
      seqScalar_one, extM_id]
    rfl
  inv_hom A := by
    erw [extM_comp, seqScalar_comp, show c⁻¹ * c = 1 from funext fun i ↦ inv_mul_cancel₀ (hc i),
      seqScalar_one, extM_id]
    rfl
  comm φ := by
    obtain ⟨f, rfl⟩ := exists_extM φ
    erw [extM_comp, extM_comp, seqScalar_comm]
  star_hom A := by erw [extM_star, transpose_seqScalar]

@[simp] lemma seqUnit_hom.{_lu0} : ∀ {H : Type _lu0} [Group.{_lu0} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] {π : (i : ℕ) → MonoidHom.{0, _lu0} (G i) H} {X : Type} [MulAction.{_lu0, 0} H X] [PseudoEMetricSpace.{0} X] (Z : Set.{0} X) (c : ℕ → ℚ) (hc : ∀ (i : ℕ), Ne.{1} (c i) 0) (A : (HSFormal.LTheory.exteriorInvCat.{_lu0} π Z).carrier), Eq.{1} (HSFormal.LTheory.CentralUnit.hom.{0, 0} (HSFormal.seqUnit.{_lu0} Z c hc) A) (HSFormal.extM.{_lu0} Z (HSFormal.seqScalar.{_lu0} c (CategoryTheory.Quotient.as.{0, 0} (CategoryTheory.Quotient.as.{0, 0} A)))) := by intros; rfl
@[simp] lemma seqUnit_inv.{_lu0} : ∀ {H : Type _lu0} [Group.{_lu0} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] {π : (i : ℕ) → MonoidHom.{0, _lu0} (G i) H} {X : Type} [MulAction.{_lu0, 0} H X] [PseudoEMetricSpace.{0} X] (Z : Set.{0} X) (c : ℕ → ℚ) (hc : ∀ (i : ℕ), Ne.{1} (c i) 0) (A : (HSFormal.LTheory.exteriorInvCat.{_lu0} π Z).carrier), Eq.{1} (HSFormal.LTheory.CentralUnit.inv.{0, 0} (HSFormal.seqUnit.{_lu0} Z c hc) A) (HSFormal.extM.{_lu0} Z (HSFormal.seqScalar.{_lu0} (Inv.inv.{0} c) (CategoryTheory.Quotient.as.{0, 0} (CategoryTheory.Quotient.as.{0, 0} A)))) := by intros; rfl
end Scalar

section SheetOne

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X]

theorem isEquivariant_unit {m n : ℕ} (u : Matrix (Fin n × Unit) (Fin m × Unit) ℚ) :
    HSFormal.IsEquivariant u := by
  intro x b' b
  rfl

omit [∀ i, Fintype (G i)] in
theorem id_val_scalar_apply (M : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X) (i : ℕ)
    (c b : Fin (M.rank i) × Unit) :
    (𝟙 M : M ⟶ M).1 i c b = (1 : Matrix (Fin (M.rank i)) (Fin (M.rank i)) ℚ) c.1 b.1 := by
  rw [id_val]
  rcases c with ⟨c, ⟨⟩⟩
  rcases b with ⟨b, ⟨⟩⟩
  by_cases h : c = b
  · subst h; simp
  · simp [h]

omit [PseudoEMetricSpace X] in
theorem sum_forgetCoord (M : HSFormal.AsymptoticObject π X) (i : ℕ) {β : Type*} [AddCommMonoid β]
    (F : Fin ((AsymptoticObject.forgetObj M).rank i) × Unit → β) :
    ∑ x, F x = ∑ p, F ((AsymptoticObject.forgetCoord M i).symm p) :=
  Fintype.sum_equiv (AsymptoticObject.forgetCoord M i) _ _ fun x ↦ by simp

variable (π) in
open scoped Classical in

private def sheetInclMat (M : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X) (i : ℕ) :
    Matrix (Fin ((AsymptoticObject.forgetObj (AsymptoticObject.freeSheetObj π M)).rank i) × Unit) (Fin (M.rank i) × Unit) ℚ :=
  Matrix.of fun x a ↦ if AsymptoticObject.forgetCoord (AsymptoticObject.freeSheetObj π M) i x = (a.1, 1) then 1 else 0

omit [PseudoEMetricSpace X] in
theorem mul_sheetInclMat (M : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X) (i : ℕ) {β : Type*} [Fintype β]
    (B : Matrix β (Fin ((AsymptoticObject.forgetObj (AsymptoticObject.freeSheetObj π M)).rank i) × Unit) ℚ) (y : β)
    (a : Fin (M.rank i) × Unit) :
    (B * sheetInclMat π M i) y a = B y ((AsymptoticObject.forgetCoord (AsymptoticObject.freeSheetObj π M) i).symm (a.1, 1)) := by
  classical
  rw [Matrix.mul_apply, sum_forgetCoord]
  simp [sheetInclMat]

omit [PseudoEMetricSpace X] in
theorem sheetInclMat_transpose_mul (M : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X) (i : ℕ) {β : Type*}
    [Fintype β] (B : Matrix (Fin ((AsymptoticObject.forgetObj (AsymptoticObject.freeSheetObj π M)).rank i) × Unit) β ℚ) (y : β)
    (a : Fin (M.rank i) × Unit) :
    ((sheetInclMat π M i)ᵀ * B) a y = B ((AsymptoticObject.forgetCoord (AsymptoticObject.freeSheetObj π M) i).symm (a.1, 1)) y := by
  classical
  rw [Matrix.mul_apply, sum_forgetCoord]
  simp [sheetInclMat]

variable (π) in

protected def sheetIncl (M : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X) : M ⟶ AsymptoticObject.forgetObj (AsymptoticObject.freeSheetObj π M) :=
  ⟨sheetInclMat π M, ⟨fun _ ↦ isEquivariant_unit _, tendsto_zero_of_forall_eq_zero fun i ↦
    le_antisymm (prop_le_iff.mpr fun x a hxa ↦ by
      have hx : AsymptoticObject.forgetCoord (AsymptoticObject.freeSheetObj π M) i x = (a.1, 1) := by
        by_contra h
        simp [sheetInclMat, h] at hxa
      rw [fullLabel_forgetObj, hx]
      simp [AsymptoticObject.fullLabel, AsymptoticObject.freeSheetObj]) bot_le⟩⟩

variable (π) in

protected def sheetProj (M : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X) : AsymptoticObject.forgetObj (AsymptoticObject.freeSheetObj π M) ⟶ M :=
  HSFormal.AsymptoticObject.transpose (HSFormal.sheetIncl π M)

@[simp]
theorem sheetIncl_val (M : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X) (i : ℕ) :
    (HSFormal.sheetIncl π M).1 i = sheetInclMat π M i :=
  rfl

@[simp]
theorem sheetProj_val (M : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X) (i : ℕ) :
    (HSFormal.sheetProj π M).1 i = (sheetInclMat π M i)ᵀ :=
  rfl

theorem sheetIncl_comp_sheetProj (M : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X) :
    HSFormal.sheetIncl π M ≫ HSFormal.sheetProj π M = 𝟙 M :=
  hom_ext fun i ↦ by
    classical
    ext a' a
    rw [comp_val, sheetIncl_val, sheetProj_val, sheetInclMat_transpose_mul]
    simp only [sheetInclMat, Matrix.of_apply, Equiv.apply_symm_apply, Prod.mk.injEq, and_true,
      id_val, Matrix.one_apply]
    rcases a' with ⟨a', ⟨⟩⟩
    rcases a with ⟨a, ⟨⟩⟩
    by_cases h : a' = a <;> simp [h]

theorem transpose_sheetProj (M : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X) :
    HSFormal.AsymptoticObject.transpose (HSFormal.sheetProj π M) = HSFormal.sheetIncl π M :=
  HSFormal.AsymptoticObject.transpose_transpose _

variable [IsIsometricSMul H X]

theorem sheetIncl_naturality {M N : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X} (f : M ⟶ N) :
    HSFormal.sheetIncl π M ≫ AsymptoticObject.forgetHom ((HSFormal.AsymptoticObject.freeSheet π).map f) = f ≫ HSFormal.sheetIncl π N :=
  hom_ext fun i ↦ by
    classical
    ext y ⟨a, ⟨⟩⟩
    erw [comp_val, comp_val, sheetIncl_val, sheetIncl_val, mul_sheetInclMat, forgetHom_val,
      Matrix.submatrix_apply, Equiv.apply_symm_apply, freeSheet_map, sheetHom_val,
      Matrix.mul_apply]
    obtain ⟨⟨k, s⟩, hy⟩ : ∃ p, AsymptoticObject.forgetCoord (AsymptoticObject.freeSheetObj π N) i y = p := ⟨_, rfl⟩
    have hy' : AsymptoticObject.forgetCoord ((HSFormal.AsymptoticObject.freeSheet π).obj N) i y = (k, s) := hy
    rw [hy', Fintype.sum_prod_type]
    simp only [sheetInclMat, Matrix.of_apply, hy, sheet_apply, Pi.one_apply, mul_one,
      AsymptoticObject.scalarMatrix, Prod.mk.injEq]
    by_cases hs : s = 1
    · subst hs; simp
    · simp [hs, Ne.symm hs]

theorem sheetProj_naturality {M N : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X} (f : M ⟶ N) :
    AsymptoticObject.forgetHom ((HSFormal.AsymptoticObject.freeSheet π).map f) ≫ HSFormal.sheetProj π N = HSFormal.sheetProj π M ≫ f := by
  have h := congrArg HSFormal.AsymptoticObject.transpose (sheetIncl_naturality (π := π)
    (HSFormal.AsymptoticObject.transpose f))
  erw [HSFormal.AsymptoticObject.transpose_comp, HSFormal.AsymptoticObject.transpose_comp,
    HSFormal.AsymptoticObject.transpose_transpose, ← forgetHom_transpose,
    ← HSFormal.AsymptoticObject.freeSheet_map_transpose, HSFormal.AsymptoticObject.transpose_transpose] at h
  exact h

theorem sheetIncl_graphSum_sheetProj {M N : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X}
    (a : AsymptoticObject.GraphFamily G (AsymptoticObject.freeSheetObj π M) (AsymptoticObject.freeSheetObj π N))
    (ha : AsymptoticObject.HasGraphType (fun _ ↦ id) a) (i : ℕ) :
    (HSFormal.sheetIncl π M ≫ AsymptoticObject.forgetHom (AsymptoticObject.graphSum _ a ha) ≫ HSFormal.sheetProj π N).1 i =
      Matrix.of fun c b ↦ a i 1 c.1 b.1 := by
  ext c b
  rw [comp_val, comp_val, sheetProj_val, sheetIncl_val, mul_sheetInclMat,
    sheetInclMat_transpose_mul, forgetHom_val, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, graphSum_id_apply]
  simp

end SheetOne

section Blocks

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X]

protected def blockMat {M N : HSFormal.AsymptoticObject π X} (b : ∀ i, G i → G i → Matrix (Fin (N.rank i)) (Fin (M.rank i)) ℚ)
    (i : ℕ) : Matrix (Fin ((AsymptoticObject.forgetObj N).rank i) × Unit) (Fin ((AsymptoticObject.forgetObj M).rank i) × Unit) ℚ :=
  Matrix.of fun x y ↦ b i (AsymptoticObject.forgetCoord N i x).2 (AsymptoticObject.forgetCoord M i y).2 (AsymptoticObject.forgetCoord N i x).1
    (AsymptoticObject.forgetCoord M i y).1

variable {M N P : HSFormal.AsymptoticObject π X}

omit [PseudoEMetricSpace X] in
@[simp]
theorem blockMat_apply (b : ∀ i, G i → G i → Matrix (Fin (N.rank i)) (Fin (M.rank i)) ℚ) (i : ℕ)
    (x y) : HSFormal.blockMat b i x y = b i (AsymptoticObject.forgetCoord N i x).2 (AsymptoticObject.forgetCoord M i y).2
      (AsymptoticObject.forgetCoord N i x).1 (AsymptoticObject.forgetCoord M i y).1 :=
  rfl

omit [PseudoEMetricSpace X] in
theorem blockMat_add (b b' : ∀ i, G i → G i → Matrix (Fin (N.rank i)) (Fin (M.rank i)) ℚ)
    (i : ℕ) : HSFormal.blockMat b i + HSFormal.blockMat b' i = HSFormal.blockMat (fun i s' s ↦ b i s' s + b' i s' s) i := by
  ext; simp

omit [PseudoEMetricSpace X] in
theorem blockMat_sub (b b' : ∀ i, G i → G i → Matrix (Fin (N.rank i)) (Fin (M.rank i)) ℚ)
    (i : ℕ) : HSFormal.blockMat b i - HSFormal.blockMat b' i = HSFormal.blockMat (fun i s' s ↦ b i s' s - b' i s' s) i := by
  ext; simp

theorem forgetHom_graphSum [IsIsometricSMul H X] (a : AsymptoticObject.GraphFamily G M N)
    (ha : AsymptoticObject.HasGraphType (fun _ ↦ id) a) (i : ℕ) :
    (AsymptoticObject.forgetHom (AsymptoticObject.graphSum _ a ha)).1 i = HSFormal.blockMat (fun i s' s ↦ a i (s'⁻¹ * s)) i := by
  ext x y
  rw [forgetHom_val, Matrix.submatrix_apply, graphSum_id_apply, blockMat_apply]

omit [∀ i, Fintype (G i)] in
theorem edist_fullLabel_le [IsIsometricSMul H X] {M N : HSFormal.AsymptoticObject π X} (i : ℕ)
    (x : Fin (N.rank i) × G i) (y : Fin (M.rank i) × G i) (u : Matrix (Fin (N.rank i)) (Fin (M.rank i)) ℚ)
    (h : u x.1 y.1 ≠ 0) :
    edist (N.fullLabel i x) (M.fullLabel i y) ≤
      HSFormal.graphProp (π i (x.2⁻¹ * y.2)) u (M.label i) (N.label i) := by
  have e : M.fullLabel i y = π i x.2 • (π i (x.2⁻¹ * y.2) • M.label i y.1) := by
    rw [smul_smul, ← map_mul, mul_inv_cancel_left]; rfl
  rw [e, AsymptoticObject.fullLabel, edist_smul_left]
  exact edist_le_graphProp h

theorem isControlled_blockMat [IsIsometricSMul H X] (b : AsymptoticObject.GraphFamily (fun i ↦ G i × G i) M N)
    (hb : AsymptoticObject.HasGraphType (fun _ p ↦ p.1 * p.2) b) (c : ℕ → ℚ) :
    AsymptoticObject.IsControlled (AsymptoticObject.forgetObj M) (AsymptoticObject.forgetObj N)
      (HSFormal.blockMat (M := M) (N := N) fun i s' s ↦ c i • b i (s'⁻¹, s)) := by
  refine ⟨fun _ ↦ isEquivariant_unit _, tendsto_zero_of_le hb fun i ↦ prop_le_iff.mpr ?_⟩
  intro x y hxy
  have hb' : b i ((AsymptoticObject.forgetCoord N i x).2⁻¹, (AsymptoticObject.forgetCoord M i y).2) (AsymptoticObject.forgetCoord N i x).1
      (AsymptoticObject.forgetCoord M i y).1 ≠ 0 := by
    rw [blockMat_apply, Matrix.smul_apply, smul_eq_mul] at hxy
    exact right_ne_zero_of_mul hxy
  rw [fullLabel_forgetObj, fullLabel_forgetObj]
  exact (edist_fullLabel_le i _ _ _ hb').trans
    (graphProp_le_graphPropSeq (fun _ p ↦ p.1 * p.2) b i
      ((AsymptoticObject.forgetCoord N i x).2⁻¹, (AsymptoticObject.forgetCoord M i y).2))

protected def blockHom [IsIsometricSMul H X] (b : AsymptoticObject.GraphFamily (fun i ↦ G i × G i) M N)
    (hb : AsymptoticObject.HasGraphType (fun _ p ↦ p.1 * p.2) b) (c : ℕ → ℚ) : AsymptoticObject.forgetObj M ⟶ AsymptoticObject.forgetObj N :=
  ⟨HSFormal.blockMat (M := M) (N := N) fun i s' s ↦ c i • b i (s'⁻¹, s), isControlled_blockMat b hb c⟩

variable {M₀ N₀ P₀ : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X} [IsIsometricSMul H X]

theorem blockMat_mul_freeSheet
    (b : ∀ i, G i → G i →
      Matrix (Fin ((AsymptoticObject.freeSheetObj π P₀).rank i)) (Fin ((AsymptoticObject.freeSheetObj π N₀).rank i)) ℚ)
    (f : M₀ ⟶ N₀) (i : ℕ) :
    HSFormal.blockMat (M := AsymptoticObject.freeSheetObj π N₀) (N := AsymptoticObject.freeSheetObj π P₀) b i *
        (AsymptoticObject.forgetHom (AsymptoticObject.sheetHom 1 (AsymptoticObject.scalarMatrix π f.1) (isGraphType_scalarMatrix f))).1 i =
      HSFormal.blockMat (M := AsymptoticObject.freeSheetObj π M₀) (N := AsymptoticObject.freeSheetObj π P₀)
        (fun i s' s ↦ b i s' s * AsymptoticObject.scalarMatrix π f.1 i) i := by
  classical
  ext x y
  rw [Matrix.mul_apply, sum_forgetCoord, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [blockMat_apply, Equiv.apply_symm_apply, forgetHom_val, Matrix.submatrix_apply,
    sheetHom_val, Pi.one_apply, sheet_apply, mul_one, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (AsymptoticObject.forgetCoord (AsymptoticObject.freeSheetObj π M₀) i y).2]
  · simp [Matrix.mul_apply]
  · intro t _ ht
    exact Finset.sum_eq_zero fun k _ ↦ if_neg (Ne.symm ht)
  · simp

theorem freeSheet_mul_blockMat
    (b : ∀ i, G i → G i →
      Matrix (Fin ((AsymptoticObject.freeSheetObj π N₀).rank i)) (Fin ((AsymptoticObject.freeSheetObj π M₀).rank i)) ℚ)
    (f : N₀ ⟶ P₀) (i : ℕ) :
    (AsymptoticObject.forgetHom (AsymptoticObject.sheetHom 1 (AsymptoticObject.scalarMatrix π f.1) (isGraphType_scalarMatrix f))).1 i *
        HSFormal.blockMat (M := AsymptoticObject.freeSheetObj π M₀) (N := AsymptoticObject.freeSheetObj π N₀) b i =
      HSFormal.blockMat (M := AsymptoticObject.freeSheetObj π M₀) (N := AsymptoticObject.freeSheetObj π P₀)
        (fun i s' s ↦ AsymptoticObject.scalarMatrix π f.1 i * b i s' s) i := by
  classical
  ext x y
  rw [Matrix.mul_apply, sum_forgetCoord, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [blockMat_apply, Equiv.apply_symm_apply, forgetHom_val, Matrix.submatrix_apply,
    sheetHom_val, Pi.one_apply, sheet_apply, mul_one, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (AsymptoticObject.forgetCoord (AsymptoticObject.freeSheetObj π P₀) i x).2]
  · simp [Matrix.mul_apply]
  · intro t _ ht
    exact Finset.sum_eq_zero fun k _ ↦ if_neg ht
  · simp

theorem forgetHom_sheetOne_comp
    (a : AsymptoticObject.GraphFamily G (AsymptoticObject.freeSheetObj π M₀) (AsymptoticObject.freeSheetObj π N₀))
    (ha : AsymptoticObject.HasGraphType (fun _ ↦ id) a)
    (b : AsymptoticObject.GraphFamily G (AsymptoticObject.freeSheetObj π N₀) (AsymptoticObject.freeSheetObj π P₀))
    (hb : AsymptoticObject.HasGraphType (fun _ ↦ id) b) (c : ℕ → ℚ) (i : ℕ) :
    (AsymptoticObject.forgetHom (AsymptoticObject.graphSum _ a ha) ≫ HSFormal.sheetProj π N₀ ≫ HSFormal.seqScalar c N₀ ≫ HSFormal.sheetIncl π N₀ ≫
        AsymptoticObject.forgetHom (AsymptoticObject.graphSum _ b hb)).1 i =
      HSFormal.blockMat (fun i s' s ↦ c i • (b i s'⁻¹ * a i s)) i := by
  ext x y
  simp only [← Category.assoc]
  rw [comp_val, comp_val, comp_seqScalar_val, comp_val, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_apply, sheetProj_val, sheetIncl_val, ← Matrix.mul_assoc, Matrix.mul_apply,
    Fintype.sum_prod_type]
  have key : ∀ (p : Fin (N₀.rank i) × Unit),
      ((AsymptoticObject.forgetHom (AsymptoticObject.graphSum _ b hb)).1 i * sheetInclMat π N₀ i) x p =
        (AsymptoticObject.forgetHom (AsymptoticObject.graphSum _ b hb)).1 i x ((AsymptoticObject.forgetCoord (AsymptoticObject.freeSheetObj π N₀) i).symm (p.1, 1)) :=
    fun p ↦ mul_sheetInclMat N₀ i _ x p
  have key' : ∀ (p : Fin (N₀.rank i) × Unit),
      ((sheetInclMat π N₀ i)ᵀ * (AsymptoticObject.forgetHom (AsymptoticObject.graphSum _ a ha)).1 i) p y =
        (AsymptoticObject.forgetHom (AsymptoticObject.graphSum _ a ha)).1 i ((AsymptoticObject.forgetCoord (AsymptoticObject.freeSheetObj π N₀) i).symm (p.1, 1)) y :=
    fun p ↦ sheetInclMat_transpose_mul N₀ i _ y p
  simp only [key, key']
  simp only [forgetHom_graphSum, blockMat_apply,
    Equiv.apply_symm_apply, Finset.univ_unique, Finset.sum_singleton, mul_one, inv_one, one_mul,
    smul_eq_mul, Matrix.mul_apply, Matrix.smul_apply]

end Blocks

section SheetOneExterior

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) {X : Type} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]
  {Z : Set X} (hZ : ∀ h : H, h • Z = Z)

private abbrev indQ : LTheory.exteriorInvCat (HSFormal.scalarHom H) Z ⟶ LTheory.exteriorInvCat π Z :=
  (freeSheetFiltrationHom (π := π) hZ).quot

private abbrev resQ : LTheory.exteriorInvCat π Z ⟶ LTheory.exteriorInvCat (HSFormal.scalarHom H) Z :=
  (HSFormal.forgetFiltrationHom π Z).quot

protected def sheetInclE (A : LTheory.exteriorInvCat (HSFormal.scalarHom H) Z) :
    A ⟶ (resQ π).F.obj ((indQ π hZ).F.obj A) :=
  HSFormal.extM Z (HSFormal.sheetIncl π A.as.as)

protected def sheetProjE (A : LTheory.exteriorInvCat (HSFormal.scalarHom H) Z) :
    (resQ π).F.obj ((indQ π hZ).F.obj A) ⟶ A :=
  HSFormal.extM Z (HSFormal.sheetProj π A.as.as)

variable {π hZ}

theorem sheetInclE_naturality {A B : LTheory.exteriorInvCat (HSFormal.scalarHom H) Z} (φ : A ⟶ B) :
    HSFormal.sheetInclE π hZ A ≫ (resQ π).F.map ((indQ π hZ).F.map φ) = φ ≫ HSFormal.sheetInclE π hZ B := by
  obtain ⟨f, rfl⟩ := exists_extM φ
  exact (extM_comp _ _).trans ((congrArg (HSFormal.extM Z) (sheetIncl_naturality f)).trans
    (extM_comp _ _).symm)

theorem sheetProjE_naturality {A B : LTheory.exteriorInvCat (HSFormal.scalarHom H) Z} (φ : A ⟶ B) :
    (resQ π).F.map ((indQ π hZ).F.map φ) ≫ HSFormal.sheetProjE π hZ B = HSFormal.sheetProjE π hZ A ≫ φ := by
  obtain ⟨f, rfl⟩ := exists_extM φ
  exact (extM_comp _ _).trans ((congrArg (HSFormal.extM Z) (sheetProj_naturality f)).trans
    (extM_comp _ _).symm)

@[simp]
theorem sheetInclE_comp_sheetProjE (A : LTheory.exteriorInvCat (HSFormal.scalarHom H) Z) :
    HSFormal.sheetInclE π hZ A ≫ HSFormal.sheetProjE π hZ A = 𝟙 A := by
  erw [HSFormal.sheetInclE, HSFormal.sheetProjE, extM_comp, sheetIncl_comp_sheetProj, extM_id]
  rfl

theorem star_sheetProjE (A : LTheory.exteriorInvCat (HSFormal.scalarHom H) Z) :
    (LTheory.exteriorInvCat (HSFormal.scalarHom H) Z).inv.star (HSFormal.sheetProjE π hZ A) = HSFormal.sheetInclE π hZ A := by
  erw [HSFormal.sheetProjE, extM_star, transpose_sheetProj]
  rfl

variable (π hZ)

protected def sheetInclC (C : ChainComplex (LTheory.exteriorInvCat (HSFormal.scalarHom H) Z) ℤ) :
    C ⟶ (resQ π).mapC ((indQ π hZ).mapC C) where
  f r := HSFormal.sheetInclE π hZ (C.X r)
  comm' r r' _ := sheetInclE_naturality (C.d r r')

@[simp] lemma sheetInclC_f.{_lu0} : ∀ {H : Type _lu0} [Group.{_lu0} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] (π : (i : ℕ) → MonoidHom.{0, _lu0} (G i) H) {X : Type} [MulAction.{_lu0, 0} H X] [PseudoEMetricSpace.{0} X] [IsIsometricSMul.{_lu0, 0} H X] {Z : Set.{0} X} (hZ : ∀ (h : H), Eq.{1} (HSMul.hSMul.{_lu0, 0, 0} h Z) Z) (C : ChainComplex.{0, 0, 0} (HSFormal.LTheory.exteriorInvCat.{_lu0} (HSFormal.scalarHom.{_lu0} H) Z).carrier ℤ) (r : ℤ), Eq.{1} (HomologicalComplex.Hom.f.{0, 0, 0} (HSFormal.sheetInclC.{_lu0} π hZ C) r) (HSFormal.sheetInclE.{_lu0} π hZ (HomologicalComplex.X.{0, 0, 0} C r)) := by intros; rfl
protected def sheetProjC (C : ChainComplex (LTheory.exteriorInvCat (HSFormal.scalarHom H) Z) ℤ) :
    (resQ π).mapC ((indQ π hZ).mapC C) ⟶ C where
  f r := HSFormal.sheetProjE π hZ (C.X r)
  comm' r r' _ := (sheetProjE_naturality (C.d r r')).symm

@[simp] lemma sheetProjC_f.{_lu0} : ∀ {H : Type _lu0} [Group.{_lu0} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] (π : (i : ℕ) → MonoidHom.{0, _lu0} (G i) H) {X : Type} [MulAction.{_lu0, 0} H X] [PseudoEMetricSpace.{0} X] [IsIsometricSMul.{_lu0, 0} H X] {Z : Set.{0} X} (hZ : ∀ (h : H), Eq.{1} (HSMul.hSMul.{_lu0, 0, 0} h Z) Z) (C : ChainComplex.{0, 0, 0} (HSFormal.LTheory.exteriorInvCat.{_lu0} (HSFormal.scalarHom.{_lu0} H) Z).carrier ℤ) (r : ℤ), Eq.{1} (HomologicalComplex.Hom.f.{0, 0, 0} (HSFormal.sheetProjC.{_lu0} π hZ C) r) (HSFormal.sheetProjE.{_lu0} π hZ (HomologicalComplex.X.{0, 0, 0} C r)) := by intros; rfl
variable {π hZ}

@[simp]
theorem sheetInclC_comp_sheetProjC (C : ChainComplex (LTheory.exteriorInvCat (HSFormal.scalarHom H) Z) ℤ) :
    HSFormal.sheetInclC π hZ C ≫ HSFormal.sheetProjC π hZ C = 𝟙 C := by
  ext r
  change HSFormal.sheetInclE π hZ (C.X r) ≫ HSFormal.sheetProjE π hZ (C.X r) = 𝟙 (C.X r)
  simp

theorem dualHom_sheetProjC_comp {C : ChainComplex (LTheory.exteriorInvCat (HSFormal.scalarHom H) Z) ℤ} {N : ℤ}
    (φ : Compression.dualComplex (LTheory.exteriorInvCat (HSFormal.scalarHom H) Z).inv N C ⟶ C) :
    Compression.dualHom _ N (HSFormal.sheetProjC π hZ C) ≫ (resQ π).mapDual ((indQ π hZ).mapDual φ) =
      φ ≫ HSFormal.sheetInclC π hZ C := by
  ext r
  simp only [HomologicalComplex.comp_f, dualHom_f, sheetProjC_f, LTheory.InvFunctor.mapDual_f,
    sheetInclC_f]
  exact sheetInclE_naturality (φ.f r)

end SheetOneExterior

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.InducedClassWeak

def H2 : Prop := OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.InducedClassWeak → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.SphereSelfMapSurjective → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.PointwisePeriodicIsPeriodic → Nonempty OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.LowerLTheory → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.PadicExclusion

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1.H2 := fun h1 h2 hSph hMon hL ↦ h2 h1 hSph hMon hL

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1_H2_R1
