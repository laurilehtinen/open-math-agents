import OMAReductions.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleComparison ===
section
namespace OAI
open CategoryTheory
noncomputable section

namespace DerivedBar.BimoduleTensor
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]

/-- Canonical scalar restriction agrees with every supplied compatible field action. -/
theorem scalarModule_eq (V : Type u) [AddCommGroup V] [Module k V]
    [Module D V] [IsScalarTower k D V] :
    scalarModule k D (ModuleCat.of D V) = (inferInstance : Module k V) := by
  apply Module.ext
  funext c v
  exact IsScalarTower.algebraMap_smul D c v

/-- Coherence between the categorical tensor functor and the literal balancing quotient. -/
public def tensorFunctorObjIso (V : Type u) [AddCommGroup V] [Module k V]
    [Module D V] [IsScalarTower k D V] :
    (tensorFunctor k D X).obj (ModuleCat.of D V) ≅ ModuleCat.of D (tensor k D X V) := by
  have h := scalarModule_eq k D V
  cases h
  exact Iso.refl _

omit [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k Dᵐᵒᵖ X] in
/-- The scalar-action coherence is natural for every D-linear map. -/
theorem tensorFunctorObjIso_natural (V W : Type u)
    [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]
    [AddCommGroup W] [Module k W] [Module D W] [IsScalarTower k D W]
    (h : V →ₗ[D] W) :
    (tensorFunctor k D X).map (ModuleCat.ofHom h) ≫ (tensorFunctorObjIso k D X W).hom =
      (tensorFunctorObjIso k D X V).hom ≫ ModuleCat.ofHom (map k D X V W h) := by
  have hV := scalarModule_eq k D V
  have hW := scalarModule_eq k D W
  cases hV
  cases hW
  rfl

local instance (V : ModuleCat.{u} D) : Module k V := scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- The categorical derived-resolution model and the explicit balanced bar complex agree. -/
public def resolvedTensorIso (N : ModuleCat.{u} D) :
    resolvedTensor k D X N ≅ tensorResolution k D X N :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => tensorFunctorObjIso k D X (DerivedBar.term k D N (n+1)))
    (by
      intro i j hij
      change j+1 = i at hij
      subst i
      rw [show (tensorResolution k D X N).d (j+1) j =
        ModuleCat.ofHom (map k D X _ _ (DerivedBar.differential k D N (j+1))) from by
          dsimp only [tensorResolution]; exact ChainComplex.of_d _ _ j]
      rw [show (resolvedTensor k D X N).d (j+1) j =
        (tensorFunctor k D X).map (ModuleCat.ofHom (DerivedBar.differential k D N (j+1))) from by
          dsimp only [resolvedTensor, Functor.mapHomologicalComplex_obj_d,
            DerivedBar.projectiveResolution, DerivedBar.complex]
          exact congrArg (tensorFunctor k D X).map (by dsimp only [HomologicalComplex.d]; exact ChainComplex.of_d _ _ j)]
      exact (tensorFunctorObjIso_natural k D X _ _ _).symm)

/-- The literal arbitrary-bimodule two-sided bar computes genuine derived tensor of a module.
There is no flatness assumption or ordinary tensor-power replacement. -/
public def explicitBarComputesDerivedTensor (N : ModuleCat.{u} D) :
    (tensorFunctor k D X).leftDerivedToHomotopyCategory.obj N ≅
      (HomotopyCategory.quotient (ModuleCat.{u} D) (ComplexShape.down ℕ)).obj
        (barComplex k D X N) :=
  barComputesDerivedTensor k D X N ≪≫
    (HomotopyCategory.quotient (ModuleCat.{u} D) (ComplexShape.down ℕ)).mapIso
      (resolvedTensorIso k D X N ≪≫ tensorResolutionIso k D X N)

/-- Actual left-derived tensor homology (Tor), computed by the explicit two-sided bar. -/
public def barHomologyIso (N : ModuleCat.{u} D) (i : ℕ) :
    ((tensorFunctor k D X).leftDerived i).obj N ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} D) (ComplexShape.down ℕ) i).obj
        (barComplex k D X N) :=
  (DerivedBar.projectiveResolution k D N).isoLeftDerivedObj (tensorFunctor k D X) i ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} D) (ComplexShape.down ℕ) i).mapIso
      (resolvedTensorIso k D X N ≪≫ tensorResolutionIso k D X N)
end DerivedBar.BimoduleTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TwoSidedBarFunctor ===
section
namespace OAI
open CategoryTheory TensorProduct
open scoped TensorProduct
noncomputable section
namespace DerivedBar.BimoduleTensor
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (N : ModuleCat.{u} D) : Module k N := scalarModule k D N
local instance (N : ModuleCat.{u} D) : IsScalarTower k D N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- The component comparison to the explicit two-sided bar. -/
public def freeBarTensorIso (N : ModuleCat.{u} D) :
    ((barFunctor k D ⋙ (tensorFunctor k D X).mapHomologicalComplex (ComplexShape.down ℕ)).obj N) ≅
      barComplex k D X N :=
  resolvedTensorIso k D X N ≪≫ tensorResolutionIso k D X N

/-- The map on the explicit field-tensor bar terms. -/
public def barTermMap {V W : ModuleCat.{u} D} (f : V ⟶ W) (n : ℕ) :
    X ⊗[k] term k D V n →ₗ[D] X ⊗[k] term k D W n :=
  AlgebraTensorModule.lTensor D X ((termMap k D V W f.hom n).restrictScalars k)

theorem freeMap_termMap {V W : ModuleCat.{u} D} (f : V ⟶ W) (n : ℕ) :
    freeMap k D X _ _ (termMap k D V W f.hom (n+1)) =
      barTermMap k D X f n := by
  apply AlgebraTensorModule.ext
  intro x v
  change descend k D X _ (map k D X _ _ (termMap k D V W f.hom (n+1))
    (insert k D X _ (x ⊗ₜ[k] v))) = x ⊗ₜ[k] termMap k D V W f.hom n v
  rw [insert_tmul, map_quotient, termMap_tmul, descend_quotient,
    collapse_tmul, MulOpposite.op_one, one_smul]

theorem barDifferential_natural {V W : ModuleCat.{u} D} (f : V ⟶ W) (n : ℕ) :
    (barDifferential k D X W n).comp (barTermMap k D X f (n+1)) =
      (barTermMap k D X f n).comp (barDifferential k D X V n) := by
  rw [← freeMap_termMap, ← freeMap_termMap]
  unfold barDifferential
  rw [← freeMap_comp, ← freeMap_comp, differential_natural]

/-- The two-sided bar map is defined on literal tensor coordinates. -/
public def twoSidedBarMap {V W : ModuleCat.{u} D} (f : V ⟶ W) :
    barComplex k D X V ⟶ barComplex k D X W where
  f n := ModuleCat.ofHom (barTermMap k D X f n)
  comm' i j hij := by
    change j+1=i at hij
    subst i
    apply ModuleCat.hom_ext
    simpa only [barComplex, ChainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
      using! barDifferential_natural k D X f j

/-- A functor with both maps and differential defined on the explicit bar tensors. -/
public def twoSidedBarFunctor : ModuleCat.{u} D ⥤ ChainComplex (ModuleCat.{u} D) ℕ where
  obj N := barComplex k D X N
  map f := twoSidedBarMap k D X f
  map_id N := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext
    intro x v
    change x ⊗ₜ[k] termMap k D N N LinearMap.id n v = x ⊗ₜ[k] v
    rw [termMap_id]; rfl
  map_comp {V W U} f g := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext
    intro x v
    change x ⊗ₜ[k] termMap k D V U (g.hom.comp f.hom) n v =
      x ⊗ₜ[k] termMap k D W U g.hom n (termMap k D V W f.hom n v)
    rw [termMap_comp]; rfl

public instance twoSidedBarFunctor_preservesZero : (twoSidedBarFunctor k D X).PreservesZeroMorphisms where
  map_zero V W := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext
    intro x v
    change x ⊗ₜ[k] termMap k D V W 0 n v = 0
    rw [termMap_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]

/-- Natural comparison, preserving the exterior D-action. -/
public def freeBarTensorNatIso :
    barFunctor k D ⋙ (tensorFunctor k D X).mapHomologicalComplex (ComplexShape.down ℕ) ≅
      twoSidedBarFunctor k D X :=
  NatIso.ofComponents (freeBarTensorIso k D X) (by
    intro V W f
    apply HomologicalComplex.Hom.ext
    funext n
    change (tensorFunctor k D X).map (ModuleCat.ofHom (termMap k D V W f.hom (n+1))) ≫
        (tensorFunctorObjIso k D X (term k D W (n+1))).hom ≫
        (freeEquiv k D X (term k D W n)).toModuleIso.hom =
      (tensorFunctorObjIso k D X (term k D V (n+1))).hom ≫
        (freeEquiv k D X (term k D V n)).toModuleIso.hom ≫
        ModuleCat.ofHom (barTermMap k D X f n)
    rw [← Category.assoc, tensorFunctorObjIso_natural, Category.assoc]
    congr 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (freeMap_termMap k D X f n ▸
      freeMap_descend k D X (term k D V n) (term k D W n)
        (termMap k D V W f.hom (n+1)) z).symm)

/-- The literal two-sided bar bicomplex of an arbitrary nonnegative chain input. -/
public def twoSidedBarBicomplex (Z : ChainComplex (ModuleCat.{u} D) ℕ) :
    HomologicalComplex₂ (ModuleCat.{u} D) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  HomologicalComplex₂.flip (((twoSidedBarFunctor k D X).mapHomologicalComplex (ComplexShape.down ℕ)).obj Z)

/-- Horizontal differential is the explicit two-sided bar, without count transport. -/
theorem twoSidedBarBicomplex_d₁ (Z : ChainComplex (ModuleCat.{u} D) ℕ) (i q : ℕ) :
    ((twoSidedBarBicomplex k D X Z).d (i+1) i).f q =
      ModuleCat.ofHom (barDifferential k D X (Z.X q) i) := by
  change (barComplex k D X (Z.X q)).d (i+1) i = _
  simp only [barComplex, ChainComplex.of_d]
end DerivedBar.BimoduleTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TotalBar ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
noncomputable section
namespace DerivedBar
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
local instance (N : ModuleCat.{u} A) : Module k N := Module.compHom N (algebraMap k A)
local instance (N : ModuleCat.{u} A) : IsScalarTower k A N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- Total terms are projective for every nonnegative input, without projectivity
or flatness assumptions on the input terms. -/
public instance barTotal_projective (Z : ChainComplex (ModuleCat.{u} A) ℕ) (n : ℕ) :
    Projective ((barTotal k A Z).X n) where
  factors f e he := by
    dsimp only [barTotal] at f ⊢
    refine ⟨(barBicomplex k A Z).totalDesc
      (fun i q h => Projective.factorThru
        ((barBicomplex k A Z).ιTotal _ i q n h ≫ f) e), ?_⟩
    apply HomologicalComplex₂.total.hom_ext
    intro i q h
    simp

variable (Z : ChainComplex (ModuleCat.{u} A) ℕ)

/-- The augmentation is the action in bar length zero and zero elsewhere. -/
public def barTotalAugmentationF (n : ℕ) : ((barTotal k A Z)).X n ⟶ Z.X n :=
  ((barBicomplex k A Z)).totalDesc (fun i q h => match i with
    | 0 => ModuleCat.ofHom (differential k A (Z.X q) 0) ≫
        (Z.XIsoOfEq (by simpa using h)).hom
    | _+1 => 0)

@[simp]
theorem ι_barTotalAugmentationF_zero (q n : ℕ) (h : 0 + q = n) :
    ((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) 0 q n h ≫ barTotalAugmentationF k A Z n =
      ModuleCat.ofHom (differential k A (Z.X q) 0) ≫
        (Z.XIsoOfEq (by omega : q = n)).hom := by
  apply HomologicalComplex₂.ι_totalDesc

theorem ι_barTotalAugmentationF_zero_assoc (q n : ℕ) (h : 0 + q = n) {Y : ModuleCat.{u} A}
    (g : Z.X n ⟶ Y) :
    ((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) 0 q n h ≫ barTotalAugmentationF k A Z n ≫ g =
      ModuleCat.ofHom (differential k A (Z.X q) 0) ≫ (Z.XIsoOfEq (by omega : q = n)).hom ≫ g := by
  erw [← Category.assoc, ι_barTotalAugmentationF_zero, Category.assoc]

@[simp]
theorem ι_barTotalAugmentationF_succ (i q n : ℕ) (h : i+1+q=n) :
    ((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) (i+1) q n h ≫ barTotalAugmentationF k A Z n = 0 := by
  apply HomologicalComplex₂.ι_totalDesc

theorem ι_barTotalAugmentationF_succ_assoc (i q n : ℕ) (h : i+1+q=n) {Y : ModuleCat.{u} A}
    (g : Z.X n ⟶ Y) :
    ((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) (i+1) q n h ≫ barTotalAugmentationF k A Z n ≫ g = 0 := by
  erw [← Category.assoc, ι_barTotalAugmentationF_succ, Limits.zero_comp]

/-- Horizontal face formula in positive bar length. -/
theorem barTotal_d₁_succ (i q n : ℕ) (h : i+q=n) :
    ((barBicomplex k A Z)).d₁ (ComplexShape.down ℕ) (i+1) q n =
      ModuleCat.ofHom (differential k A (Z.X q) (i+1)) ≫ ((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) i q n h := by
  rw [HomologicalComplex₂.d₁_eq _ _ (by rfl : ((ComplexShape.down ℕ)).Rel (i+1) i) q n h]
  change (1 : ℤˣ) • ((complex k A (Z.X q)).d (i+1) i ≫ _) = _
  erw [one_smul]
  simp only [complex, ChainComplex.of_d]

/-- The horizontal differential is absent in bar length zero. -/
@[simp] theorem barTotal_d₁_zero (q n : ℕ) : ((barBicomplex k A Z)).d₁ (ComplexShape.down ℕ) 0 q n = 0 := by
  apply HomologicalComplex₂.d₁_eq_zero
  simp

/-- The vertical differential is absent in input degree zero. -/
@[simp] theorem barTotal_d₂_zero (i n : ℕ) : ((barBicomplex k A Z)).d₂ (ComplexShape.down ℕ) i 0 n = 0 := by
  apply HomologicalComplex₂.d₂_eq_zero
  simp

/-- Vertical face formula, with the standard totalization sign. -/
theorem barTotal_d₂_succ (i q n : ℕ) (h : i+q=n) :
    ((barBicomplex k A Z)).d₂ (ComplexShape.down ℕ) i (q+1) n =
      ((-1 : ℤˣ)^i) • (ModuleCat.ofHom
        (termMap k A (Z.X (q+1)) (Z.X q) (Z.d (q+1) q).hom (i+1)) ≫
          ((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) i q n h) := by
  rw [HomologicalComplex₂.d₂_eq _ _ i (by rfl : ((ComplexShape.down ℕ)).Rel (q+1) q) n h]
  rfl

/-- The total augmentation is a chain map. -/
theorem barTotalAugmentation_comm (n : ℕ) :
    ((barTotal k A Z)).d (n+1) n ≫ barTotalAugmentationF k A Z n =
      barTotalAugmentationF k A Z (n+1) ≫ Z.d (n+1) n := by
  apply HomologicalComplex₂.total.hom_ext
  intro i q h
  change i+q=n+1 at h
  simp only [barTotal, HomologicalComplex₂.total_d]
  erw [add_comp, comp_add, HomologicalComplex₂.ι_D₁_assoc,
    HomologicalComplex₂.ι_D₂_assoc]
  cases i with
  | zero =>
    have hq : q=n+1 := by omega
    subst q
    erw [barTotal_d₁_zero, zero_comp, zero_add,
      barTotal_d₂_succ k A Z 0 n n (by omega)]
    erw [pow_zero, one_smul, Category.assoc, ι_barTotalAugmentationF_zero,
      ι_barTotalAugmentationF_zero_assoc]
    simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.comp_id]
    apply ModuleCat.hom_ext
    exact differential_natural k A (Z.X (n+1)) (Z.X n) (Z.d (n+1) n).hom 0
  | succ i =>
    erw [barTotal_d₁_succ k A Z i q n (by omega)]
    erw [Category.assoc]
    erw [ι_barTotalAugmentationF_succ_assoc k A Z i q (n+1) h]
    have hhor : ModuleCat.ofHom (differential k A (Z.X q) (i+1)) ≫
        ((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) i q n (show i+q=n by omega) ≫ barTotalAugmentationF k A Z n = 0 := by
      cases i with
      | zero =>
        have hn : q=n := by omega
        subst n
        erw [ι_barTotalAugmentationF_zero]
        simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl,
          Iso.refl_hom, Category.comp_id]
        exact ModuleCat.hom_ext (differential_sq k A (Z.X q) 0)
      | succ i => erw [ι_barTotalAugmentationF_succ, comp_zero]
    erw [hhor, zero_add]
    cases q with
    | zero => erw [barTotal_d₂_zero, zero_comp]
    | succ q =>
      erw [barTotal_d₂_succ k A Z (i+1) q n (by omega)]
      erw [CategoryTheory.Linear.units_smul_comp, Category.assoc,
        ι_barTotalAugmentationF_succ, comp_zero, smul_zero]

public def barTotalAugmentation : (barTotal k A Z) ⟶ Z where
  f := barTotalAugmentationF k A Z
  comm' i j h := by
    change j+1=i at h
    subst i
    exact (barTotalAugmentation_comm k A Z j).symm
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TotalAdditive ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section

namespace DerivedBar
universe u
public abbrev moduleForgetAdd (A : Type u) [Ring A] : ModuleCat.{u} A ⥤ AddCommGrpCat.{u} :=
  forget₂ (ModuleCat.{u} A) AddCommGrpCat
variable {A : Type u} [Ring A]
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) (ComplexShape.down ℕ) (ComplexShape.down ℕ))


/-- Additive maps out of a module totalization, using its preserved coproduct.
This permits unit insertion, which need not be A-linear. -/
public def totalAddDesc {n : ℕ} {Y : AddCommGrpCat.{u}}
    (f : ∀ i q (_ : i+q=n), ((moduleForgetAdd A)).obj ((K.X i).X q) ⟶ Y) :
    ((moduleForgetAdd A)).obj ((K.total (ComplexShape.down ℕ)).X n) ⟶ Y :=
  (isColimitOfPreserves (moduleForgetAdd A) (K.toGradedObject.isColimitCofanMapObj
      (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) n)).desc
    { pt := Y
      ι := Discrete.natTrans (fun j => f j.as.val.1 j.as.val.2 j.as.property) }

@[simp]
theorem ι_totalAddDesc {n : ℕ} {Y : AddCommGrpCat.{u}}
    (f : ∀ i q (_ : i+q=n), ((moduleForgetAdd A)).obj ((K.X i).X q) ⟶ Y)
    (i q : ℕ) (h : i+q=n) :
    ((moduleForgetAdd A)).map (K.ιTotal (ComplexShape.down ℕ) i q n h) ≫ totalAddDesc K f = f i q h := by
  exact (isColimitOfPreserves (moduleForgetAdd A) (K.toGradedObject.isColimitCofanMapObj
    (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) n)).fac _ ⟨⟨⟨i,q⟩,h⟩⟩

theorem totalAdd_hom_ext {n : ℕ} {Y : AddCommGrpCat.{u}}
    {f g : ((moduleForgetAdd A)).obj ((K.total (ComplexShape.down ℕ)).X n) ⟶ Y}
    (h : ∀ i q (hi : i+q=n),
      ((moduleForgetAdd A)).map (K.ιTotal (ComplexShape.down ℕ) i q n hi) ≫ f = ((moduleForgetAdd A)).map (K.ιTotal (ComplexShape.down ℕ) i q n hi) ≫ g) : f=g := by
  apply IsColimit.hom_ext
    (isColimitOfPreserves (moduleForgetAdd A) (K.toGradedObject.isColimitCofanMapObj
      (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) n))
  rintro ⟨⟨⟨i,q⟩,hi⟩⟩
  exact h i q hi
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TotalBarContraction ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
noncomputable section
namespace DerivedBar
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
local instance (N : ModuleCat.{u} A) : Module k N := Module.compHom N (algebraMap k A)
local instance (N : ModuleCat.{u} A) : IsScalarTower k A N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (Z : ChainComplex (ModuleCat.{u} A) ℕ)

/-- Horizontal contribution with the declared total object as codomain. -/
public def barTotalDH (i q n : ℕ) : ((moduleForgetAdd A)).obj ((((barBicomplex k A Z)).X i).X q) ⟶ ((moduleForgetAdd A)).obj (((barTotal k A Z)).X n) :=
  ((moduleForgetAdd A)).map (((barBicomplex k A Z)).d₁ (ComplexShape.down ℕ) i q n)

/-- Vertical contribution with the declared total object as codomain. -/
public def barTotalDV (i q n : ℕ) : ((moduleForgetAdd A)).obj ((((barBicomplex k A Z)).X i).X q) ⟶ ((moduleForgetAdd A)).obj (((barTotal k A Z)).X n) :=
  ((moduleForgetAdd A)).map (((barBicomplex k A Z)).d₂ (ComplexShape.down ℕ) i q n)

/-- Unit insertion on an individual bar term, viewed as an additive map. -/
public def barUnit (i q : ℕ) :
    AddCommGrpCat.of (term k A (Z.X q) i) ⟶ AddCommGrpCat.of (term k A (Z.X q) (i+1)) :=
  AddCommGrpCat.ofHom (contraction k A (Z.X q) i).toAddMonoidHom

/-- Unit insertion with the exact bicomplex source and target objects. -/
public def barRaise (i q : ℕ) :
    ((moduleForgetAdd A)).obj ((((barBicomplex k A Z)).X i).X q) ⟶ ((moduleForgetAdd A)).obj ((((barBicomplex k A Z)).X (i+1)).X q) :=
  barUnit k A Z (i+1) q

/-- Natural unit insertion in the total bar, increasing bar length by one. -/
public def barTotalH (n : ℕ) : ((moduleForgetAdd A)).obj (((barTotal k A Z)).X n) ⟶ ((moduleForgetAdd A)).obj (((barTotal k A Z)).X (n+1)) :=
  totalAddDesc (barBicomplex k A Z) (fun i q h => barRaise k A Z i q ≫
    ((moduleForgetAdd A)).map (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) (i+1) q (n+1) (show i+1+q=n+1 by omega)))

@[simp]
theorem ι_barTotalH (i q n : ℕ) (h : i+q=n) :
    ((moduleForgetAdd A)).map (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) i q n h) ≫ barTotalH k A Z n =
      barRaise k A Z i q ≫
        ((moduleForgetAdd A)).map (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) (i+1) q (n+1) (show i+1+q=n+1 by omega)) := by
  exact ι_totalAddDesc _ _ _ _ _

/-- Unit insertion in bar length zero gives the additive section. -/
public def barTotalSectionF (n : ℕ) : ((moduleForgetAdd A)).obj (Z.X n) ⟶ ((moduleForgetAdd A)).obj (((barTotal k A Z)).X n) :=
  barUnit k A Z 0 n ≫ ((moduleForgetAdd A)).map (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) 0 n n (Nat.zero_add n))

@[simp]
theorem barTotalSectionF_augmentation (n : ℕ) :
    barTotalSectionF k A Z n ≫ ((moduleForgetAdd A)).map ((barTotalAugmentation k A Z).f n) = 𝟙 _ := by
  dsimp only [barTotal]
  dsimp only [barTotalSectionF, barTotalAugmentation]
  erw [Category.assoc, ← Functor.map_comp, ι_barTotalAugmentationF_zero]
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  ext x
  exact contraction_zero k A (Z.X n) x

/-- Naturality of unit insertion under the input differential. -/
theorem barUnit_natural (i p q : ℕ) :
    ((moduleForgetAdd A)).map (ModuleCat.ofHom (termMap k A (Z.X p) (Z.X q) (Z.d p q).hom i)) ≫
      barUnit k A Z i q =
    barUnit k A Z i p ≫
      ((moduleForgetAdd A)).map (ModuleCat.ofHom (termMap k A (Z.X p) (Z.X q) (Z.d p q).hom (i+1))) := by
  ext x
  exact (contraction_natural k A (Z.X p) (Z.X q) (Z.d p q).hom i x).symm

theorem barUnit_natural_assoc (i p q : ℕ) {Y : AddCommGrpCat.{u}}
    (g : ((moduleForgetAdd A)).obj (ModuleCat.of A (term k A (Z.X q) (i+1))) ⟶ Y) :
    ((moduleForgetAdd A)).map (ModuleCat.ofHom (termMap k A (Z.X p) (Z.X q) (Z.d p q).hom i)) ≫
      barUnit k A Z i q ≫ g =
    barUnit k A Z i p ≫
      ((moduleForgetAdd A)).map (ModuleCat.ofHom (termMap k A (Z.X p) (Z.X q) (Z.d p q).hom (i+1))) ≫ g := by
  rw [← Category.assoc, barUnit_natural, Category.assoc]

/-- The additive section commutes with the input differential. -/
theorem barTotalSectionF_comm (n : ℕ) :
    barTotalSectionF k A Z (n+1) ≫ ((moduleForgetAdd A)).map (((barTotal k A Z)).d (n+1) n) =
      ((moduleForgetAdd A)).map (Z.d (n+1) n) ≫ barTotalSectionF k A Z n := by
  dsimp only [barTotal]
  dsimp only [barTotalSectionF]
  erw [Category.assoc, ← Functor.map_comp]
  simp only [barTotal, HomologicalComplex₂.total_d, comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    barTotal_d₁_zero, zero_add]
  erw [barTotal_d₂_succ k A Z 0 n n (by omega)]
  simp only [pow_zero, one_smul]
  erw [Functor.map_comp, ← Category.assoc, ← barUnit_natural]

/-- The row contraction identity, expressed in additive maps. -/
theorem barUnit_identity (i q : ℕ) :
    barUnit k A Z (i+1) q ≫ ((moduleForgetAdd A)).map (ModuleCat.ofHom (differential k A (Z.X q) (i+1))) +
      ((moduleForgetAdd A)).map (ModuleCat.ofHom (differential k A (Z.X q) i)) ≫ barUnit k A Z i q = 𝟙 _ := by
  ext x
  exact contraction_identity k A (Z.X q) i x

theorem ι_barTotal_d (i q n m : ℕ) (h : i+q=n) :
    ((moduleForgetAdd A)).map (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) i q n h) ≫ ((moduleForgetAdd A)).map (((barTotal k A Z)).d n m) =
      barTotalDH k A Z i q m + barTotalDV k A Z i q m := by
  dsimp only [barTotal, barTotalDH, barTotalDV]
  erw [← Functor.map_comp]
  simp only [HomologicalComplex₂.total_d, comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂, Functor.map_add]
  rfl

/-- The vertical contributions cancel because unit insertion changes bar parity. -/
theorem barTotal_vertical_cancel (i q n : ℕ) (h : i+q=n) :
    barTotalDV k A Z i (q+1) n ≫ barTotalH k A Z n +
      barRaise k A Z i (q+1) ≫ barTotalDV k A Z (i+1) (q+1) (n+1) = 0 := by
  dsimp only [barTotalDV]
  erw [barTotal_d₂_succ k A Z i q n h,
    barTotal_d₂_succ k A Z (i+1) q (n+1) (by omega)]
  erw [Functor.map_units_smul, Functor.map_units_smul,
    Functor.map_comp, Functor.map_comp, Linear.units_smul_comp,
    Linear.comp_units_smul, Category.assoc, ι_barTotalH]
  dsimp only [barRaise]
  erw [barUnit_natural_assoc]
  erw [pow_succ, mul_neg_one, Units.neg_smul, add_neg_cancel]

/-- Total contraction equation in degree zero. -/
theorem barTotalH_identity_zero :
    barTotalH k A Z 0 ≫ ((moduleForgetAdd A)).map (((barTotal k A Z)).d 1 0) +
      ((moduleForgetAdd A)).map ((barTotalAugmentation k A Z).f 0) ≫ barTotalSectionF k A Z 0 = 𝟙 _ := by
  dsimp only [barTotal]
  apply totalAdd_hom_ext (barBicomplex k A Z)
  intro i q h
  have hi : i=0 := by omega
  have hq : q=0 := by omega
  subst i q
  erw [comp_add, ← Category.assoc, ι_barTotalH]
  erw [Category.assoc, ι_barTotal_d]
  dsimp only [barTotalDH, barTotalDV]
  erw [barTotal_d₁_succ k A Z 0 0 0 rfl, barTotal_d₂_zero]
  erw [Functor.map_zero, add_zero, Functor.map_comp]
  have ha : ((moduleForgetAdd A)).map (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) 0 0 0 h) ≫
      ((moduleForgetAdd A)).map ((barTotalAugmentation k A Z).f 0) =
        ((moduleForgetAdd A)).map (ModuleCat.ofHom (differential k A (Z.X 0) 0)) := by
    erw [← Functor.map_comp]
    change ((moduleForgetAdd A)).map (_ ≫ barTotalAugmentationF k A Z 0) = _
    erw [ι_barTotalAugmentationF_zero]
    simp
    rfl
  erw [← Category.assoc (((moduleForgetAdd A)).map (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) 0 0 0 h))
    (((moduleForgetAdd A)).map ((barTotalAugmentation k A Z).f 0)) (barTotalSectionF k A Z 0), ha]
  dsimp only [barTotalSectionF]
  erw [← Category.assoc]
  dsimp only [barRaise]
  erw [← Category.assoc, ← add_comp, barUnit_identity]
  ext x
  rfl

private theorem barTotal_horizontal_identity (n i q : ℕ) (h : i+q=n+1) :
    barTotalDH k A Z i q n ≫ barTotalH k A Z n +
      barRaise k A Z i q ≫ barTotalDH k A Z (i+1) q (n+1) +
      ((moduleForgetAdd A)).map (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) i q (n+1) h) ≫
        ((moduleForgetAdd A)).map ((barTotalAugmentation k A Z).f (n+1)) ≫
          barTotalSectionF k A Z (n+1) = ((moduleForgetAdd A)).map (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) i q (n+1) h) := by
  dsimp only [barTotalDH]
  erw [barTotal_d₁_succ k A Z i q (n+1) h]
  cases i with
  | zero =>
    have hq : q=n+1 := by omega
    subst q
    erw [barTotal_d₁_zero, Functor.map_zero, zero_comp, zero_add,
      Functor.map_comp]
    dsimp only [barTotalAugmentation]
    erw [← Functor.map_comp_assoc ((moduleForgetAdd A)) (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) 0 (n+1) (n+1) h)
      (barTotalAugmentationF k A Z (n+1)) (barTotalSectionF k A Z (n+1))]
    erw [ι_barTotalAugmentationF_zero]
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
    dsimp only [barTotalSectionF]
    erw [← Category.assoc]
    dsimp only [barRaise]
    erw [← Category.assoc, ← add_comp, barUnit_identity]
    ext x
    rfl
  | succ i =>
    erw [barTotal_d₁_succ k A Z i q n (by omega)]
    erw [Functor.map_comp, Functor.map_comp, Category.assoc,
      ι_barTotalH k A Z i q n (by omega)]
    dsimp only [barTotalAugmentation]
    erw [← Functor.map_comp_assoc ((moduleForgetAdd A)) (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) (i+1) q (n+1) h)
      (barTotalAugmentationF k A Z (n+1)) (barTotalSectionF k A Z (n+1))]
    erw [ι_barTotalAugmentationF_succ k A Z i q (n+1) h]
    erw [Functor.map_zero, zero_comp, add_zero, ← Category.assoc, ← Category.assoc]
    dsimp only [barRaise]
    erw [← add_comp]
    ext x
    exact congrArg (((moduleForgetAdd A)).map (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) (i+1) q (n+1) h)).hom
      ((add_comm _ _).trans (contraction_identity k A (Z.X q) (i+1) x))

private theorem add_interleave {M : Type*} [AddCommMonoid M] (aa bb cc dd ee : M) :
    aa + bb + (cc + dd) + ee = (aa + cc + ee) + (bb + dd) := by
  abel

/-- Total contraction equation in every positive degree. -/
theorem barTotalH_identity_succ (n : ℕ) :
    ((moduleForgetAdd A)).map (((barTotal k A Z)).d (n+1) n) ≫ barTotalH k A Z n +
      barTotalH k A Z (n+1) ≫ ((moduleForgetAdd A)).map (((barTotal k A Z)).d (n+2) (n+1)) +
      ((moduleForgetAdd A)).map ((barTotalAugmentation k A Z).f (n+1)) ≫
        barTotalSectionF k A Z (n+1) = 𝟙 _ := by
  dsimp only [barTotal]
  apply totalAdd_hom_ext (barBicomplex k A Z)
  intro i q h
  have hv : barTotalDV k A Z i q n ≫ barTotalH k A Z n +
      barRaise k A Z i q ≫ barTotalDV k A Z (i+1) q (n+1) = 0 := by
    cases q with
    | zero =>
      dsimp only [barTotalDV]
      erw [barTotal_d₂_zero, barTotal_d₂_zero, Functor.map_zero,
        Functor.map_zero, zero_comp, comp_zero, add_zero]
    | succ q => exact barTotal_vertical_cancel k A Z i q n (by omega)
  have hh := barTotal_horizontal_identity k A Z n i q h
  erw [comp_add, comp_add, ← Category.assoc, ← Category.assoc,
    ι_barTotalH k A Z i q (n+1) h]
  erw [ι_barTotal_d, Category.assoc, ι_barTotal_d, add_comp, comp_add]
  calc
    _ = (barTotalDH k A Z i q n ≫ barTotalH k A Z n +
        barRaise k A Z i q ≫ barTotalDH k A Z (i+1) q (n+1) +
        ((moduleForgetAdd A)).map (((barBicomplex k A Z)).ιTotal (ComplexShape.down ℕ) i q (n+1) h) ≫
          ((moduleForgetAdd A)).map ((barTotalAugmentation k A Z).f (n+1)) ≫
            barTotalSectionF k A Z (n+1)) +
      (barTotalDV k A Z i q n ≫ barTotalH k A Z n +
        barRaise k A Z i q ≫ barTotalDV k A Z (i+1) q (n+1)) :=
      add_interleave _ _ _ _ _
    _ = _ := by
      erw [hh, hv, add_zero]
      ext x
      rfl
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TotalBarResolution ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace DerivedBar
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Z : ChainComplex (ModuleCat.{u} A) ℕ)

/-- Unit insertion is an actual additive chain section of the total augmentation. -/
public def barTotalSection : (CategoryTheory.Functor.obj (CategoryTheory.Functor.mapHomologicalComplex (moduleForgetAdd A) (ComplexShape.down ℕ)) Z) ⟶ (CategoryTheory.Functor.obj (CategoryTheory.Functor.mapHomologicalComplex (moduleForgetAdd A) (ComplexShape.down ℕ)) (barTotal k A Z)) where
  f := barTotalSectionF k A Z
  comm' i j h := by
    change j+1=i at h
    subst i
    exact barTotalSectionF_comm k A Z j

/-- The explicit additive contraction, with its degree condition. -/
public def barTotalHomotopy : Homotopy (𝟙 (CategoryTheory.Functor.obj (CategoryTheory.Functor.mapHomologicalComplex (moduleForgetAdd A) (ComplexShape.down ℕ)) (barTotal k A Z))) ((CategoryTheory.Functor.map (CategoryTheory.Functor.mapHomologicalComplex (moduleForgetAdd A) (ComplexShape.down ℕ)) (barTotalAugmentation k A Z)) ≫ barTotalSection k A Z) where
  hom i j := if h : i+1=j then barTotalH k A Z i ≫ (((CategoryTheory.Functor.obj (CategoryTheory.Functor.mapHomologicalComplex (moduleForgetAdd A) (ComplexShape.down ℕ)) (barTotal k A Z))).XIsoOfEq h).hom else 0
  zero i j h := by
    change ¬ i+1=j at h
    exact dif_neg h
  comm i := by
    rw [prevD_eq _ (by rfl : ((ComplexShape.down ℕ)).Rel (i+1) i)]
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
    cases i with
    | zero =>
      rw [dNext_eq_zero _ 0 (by simp), zero_add]
      exact (barTotalH_identity_zero k A Z).symm
    | succ n =>
      rw [dNext_eq _ (by rfl : ((ComplexShape.down ℕ)).Rel (n+1) n)]
      simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
      exact (barTotalH_identity_succ k A Z n).symm

/-- The total augmentation is a homotopy equivalence after forgetting the A-action.
The inverse and homotopy are explicit unit insertions, not A-linear splittings. -/
public def barTotalAdditiveEquiv : HomotopyEquiv (CategoryTheory.Functor.obj (CategoryTheory.Functor.mapHomologicalComplex (moduleForgetAdd A) (ComplexShape.down ℕ)) (barTotal k A Z)) (CategoryTheory.Functor.obj (CategoryTheory.Functor.mapHomologicalComplex (moduleForgetAdd A) (ComplexShape.down ℕ)) Z) where
  hom := (CategoryTheory.Functor.map (CategoryTheory.Functor.mapHomologicalComplex (moduleForgetAdd A) (ComplexShape.down ℕ)) (barTotalAugmentation k A Z))
  inv := barTotalSection k A Z
  homotopyHomInvId := (barTotalHomotopy k A Z).symm
  homotopyInvHomId := Homotopy.ofEq (by
    apply HomologicalComplex.Hom.ext
    funext n
    exact barTotalSectionF_augmentation k A Z n)

/-- The actual D-linear total-bar augmentation is a quasi-isomorphism for every
nonnegative chain input; neither projectivity nor flatness of the input is assumed. -/
public instance barTotalAugmentation_quasiIso : QuasiIso (barTotalAugmentation k A Z) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    (barTotalAugmentation k A Z) (moduleForgetAdd A)]
  exact (barTotalAdditiveEquiv k A Z).quasiIso_hom

/-- The source's bounded-above cochain model is obtained by the literal n ↦ -n extension. -/
public def barTotalCochain : CochainComplex (ModuleCat.{u} A) ℤ :=
  (barTotal k A Z).extend ComplexShape.embeddingDownNat

/-- The proved projective total terms make the cochain extension K-projective. -/
public instance barTotalCochain_isKProjective : (barTotalCochain k A Z).IsKProjective := by
  let : ∀ n, Projective ((barTotal k A Z).X n) := barTotal_projective k A Z
  exact inferInstanceAs (CochainComplex.IsKProjective ((barTotal k A Z).extend ComplexShape.embeddingDownNat))
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TotalBarFunctor ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace DerivedBar
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
local instance (N : ModuleCat.{u} A) : Module k N := Module.compHom N (algebraMap k A)
local instance (N : ModuleCat.{u} A) : IsScalarTower k A N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- The total bar resolution is a functor on nonnegative chain complexes. -/
public def barTotalFunctor : ChainComplex (ModuleCat.{u} A) ℕ ⥤ ChainComplex (ModuleCat.{u} A) ℕ :=
  (barFunctor k A).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    HomologicalComplex₂.flipFunctor _ (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⋙ HomologicalComplex₂.totalFunctor _ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)

theorem ι_barTotalFunctor_map {Z W : ChainComplex (ModuleCat.{u} A) ℕ} (f : Z ⟶ W)
    (i q n : ℕ) (h : i+q=n) :
    (barBicomplex k A Z).ιTotal (ComplexShape.down ℕ) i q n h ≫ ((barTotalFunctor k A).map f).f n =
      ModuleCat.ofHom (termMap k A (Z.X q) (W.X q) (f.f q).hom (i+1)) ≫
        (barBicomplex k A W).ιTotal (ComplexShape.down ℕ) i q n h := by
  dsimp only [barTotalFunctor, Functor.comp_map, HomologicalComplex₂.totalFunctor]
  erw [HomologicalComplex₂.ιTotal_map]
  rfl

theorem ι_barTotalFunctor_map_assoc {Z W : ChainComplex (ModuleCat.{u} A) ℕ} (f : Z ⟶ W)
    (i q n : ℕ) (h : i+q=n) {Y : ModuleCat.{u} A}
    (g : ((barBicomplex k A W).total (ComplexShape.down ℕ)).X n ⟶ Y) :
    (barBicomplex k A Z).ιTotal (ComplexShape.down ℕ) i q n h ≫ ((barTotalFunctor k A).map f).f n ≫ g =
      ModuleCat.ofHom (termMap k A (Z.X q) (W.X q) (f.f q).hom (i+1)) ≫
        (barBicomplex k A W).ιTotal (ComplexShape.down ℕ) i q n h ≫ g := by
  erw [← Category.assoc, ι_barTotalFunctor_map]; rfl

private theorem augmentation_zero_diagonal (Z : ChainComplex (ModuleCat.{u} A) ℕ) (n : ℕ)
    (h : 0 + n = n) :
    (barBicomplex k A Z).ιTotal (ComplexShape.down ℕ) 0 n n h ≫ barTotalAugmentationF k A Z n =
      ModuleCat.ofHom (differential k A (Z.X n) 0) := by
  erw [ι_barTotalAugmentationF_zero, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Category.comp_id]

/-- The augmentation is natural for all chain maps, not only quasi-isomorphisms. -/
public def barTotalAugmentationNat : barTotalFunctor k A ⟶ 𝟭 _ where
  app Z := barTotalAugmentation k A Z
  naturality {Z W} f := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply HomologicalComplex₂.total.hom_ext (K := barBicomplex k A Z)
    intro i q h
    change i+q=n at h
    change (barBicomplex k A Z).ιTotal (ComplexShape.down ℕ) i q n h ≫ ((barTotalFunctor k A).map f).f n ≫ barTotalAugmentationF k A W n =
      (barBicomplex k A Z).ιTotal (ComplexShape.down ℕ) i q n h ≫ barTotalAugmentationF k A Z n ≫ f.f n
    erw [ι_barTotalFunctor_map_assoc]
    cases i with
    | zero =>
      have hq : q=n := by omega
      subst q
      erw [augmentation_zero_diagonal k A W n h,
        ← Category.assoc, augmentation_zero_diagonal k A Z n h]
      exact ModuleCat.hom_ext (differential_natural k A (Z.X n) (W.X n) (f.f n).hom 0)
    | succ i =>
      erw [ι_barTotalAugmentationF_succ k A W i q n h,
        ← Category.assoc, ι_barTotalAugmentationF_succ k A Z i q n h]
      simp only [zero_comp]
      exact comp_zero
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TotalBarTensor ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
namespace DerivedBar
universe u
variable (k D : Type u) [Field k] [Ring D] [Algebra k D]

/-- Resolving a quasi-isomorphism gives a quasi-isomorphism between projective complexes. -/
public instance barTotalFunctor_map_quasiIso {Z W : ChainComplex (ModuleCat.{u} D) ℕ}
    (f : Z ⟶ W) [QuasiIso f] : QuasiIso ((barTotalFunctor k D).map f) := by
  apply (quasiIso_iff_comp_right (K := barTotal k D Z) (L := barTotal k D W)
    ((barTotalFunctor k D).map f) (barTotalAugmentation k D W)).mp
  erw [(barTotalAugmentationNat k D).naturality f]
  exact inferInstanceAs (QuasiIso (barTotalAugmentation k D Z ≫ f))

/-- Additive functors preserve quasi-isomorphisms between nonnegative projective complexes.
This uses the proved homotopy-equivalence criterion, not a flatness hypothesis. -/
theorem additive_map_quasiIso_of_projective (G : ModuleCat.{u} D ⥤ ModuleCat.{u} D)
    [G.Additive] {P Q : ChainComplex (ModuleCat.{u} D) ℕ}
    [∀ n, Projective (P.X n)] [∀ n, Projective (Q.X n)]
    (f : P ⟶ Q) [QuasiIso f] :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.down ℕ)).map f) := by
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective f).mp inferInstance
  rw [← he]
  exact (G.mapHomotopyEquiv e).quasiIso_hom

variable (X : Type u) [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]

/-- Resolve the entire input complex before applying the actual balanced tensor functor. -/
public def tensorTotalFunctor : ChainComplex (ModuleCat.{u} D) ℕ ⥤ ChainComplex (ModuleCat.{u} D) ℕ :=
  barTotalFunctor k D ⋙
    (BimoduleTensor.tensorFunctor k D X).mapHomologicalComplex (ComplexShape.down ℕ)

/-- The resolved tensor construction preserves all quasi-isomorphisms. -/
public instance tensorTotalFunctor_map_quasiIso {Z W : ChainComplex (ModuleCat.{u} D) ℕ}
    (f : Z ⟶ W) [QuasiIso f] : QuasiIso ((tensorTotalFunctor k D X).map f) := by
  let : ∀ n, Projective (((barTotalFunctor k D).obj Z).X n) := barTotal_projective k D Z
  let : ∀ n, Projective (((barTotalFunctor k D).obj W).X n) := barTotal_projective k D W
  exact additive_map_quasiIso_of_projective D (BimoduleTensor.tensorFunctor k D X)
    ((barTotalFunctor k D).map f)

/-- On a projective chain input, tensoring the augmentation is a quasi-isomorphism,
even when X is not flat. This identifies the construction with tensor of that projective model. -/
public instance tensorTotalAugmentation_quasiIso (P : ChainComplex (ModuleCat.{u} D) ℕ)
    [∀ n, Projective (P.X n)] :
    QuasiIso (((BimoduleTensor.tensorFunctor k D X).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (barTotalAugmentation k D P)) := by
  let : ∀ n, Projective ((barTotal k D P).X n) := barTotal_projective k D P
  exact additive_map_quasiIso_of_projective D (BimoduleTensor.tensorFunctor k D X)
    (barTotalAugmentation k D P)

/-- Repeated resolution and balanced tensor, proceeding from the right as in Section 6.
The identification with the independently signed literal multibar is a separate obligation. -/
public def tensorTotalIterate : ℕ → (ChainComplex (ModuleCat.{u} D) ℕ ⥤ ChainComplex (ModuleCat.{u} D) ℕ)
  | 0 => 𝟭 _
  | r+1 => tensorTotalIterate r ⋙ tensorTotalFunctor k D X

public instance tensorTotalIterate_map_quasiIso (r : ℕ) {Z W : ChainComplex (ModuleCat.{u} D) ℕ}
    (f : Z ⟶ W) [QuasiIso f] : QuasiIso ((tensorTotalIterate k D X r).map f) := by
  induction r with
  | zero => exact inferInstanceAs (QuasiIso f)
  | succ r ih =>
    let := ih
    exact tensorTotalFunctor_map_quasiIso k D X ((tensorTotalIterate k D X r).map f)
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TotalBarComparison ===
section
namespace OAI
open CategoryTheory CategoryTheory.Preadditive
open scoped TensorProduct
noncomputable section
namespace DerivedBar.BimoduleTensor
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (N : ModuleCat.{u} D) : Module k N := scalarModule k D N
local instance (N : ModuleCat.{u} D) : IsScalarTower k D N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- The termwise balanced/free comparison is an isomorphism of bicomplexes. -/
public def tensorBarBicomplexIso (Z : ChainComplex (ModuleCat.{u} D) ℕ) :
    mapBicomplex (tensorFunctor k D X) (barBicomplex k D Z) ≅
      twoSidedBarBicomplex k D X Z :=
  (HomologicalComplex₂.flipFunctor _ (ComplexShape.down ℕ) (ComplexShape.down ℕ)).mapIso
    ((NatIso.mapHomologicalComplex (freeBarTensorNatIso k D X) (ComplexShape.down ℕ)).app Z)

/-- The explicit two-sided total bar on a nonnegative chain complex. -/
public def explicitBarTotal (Z : ChainComplex (ModuleCat.{u} D) ℕ) :
    ChainComplex (ModuleCat.{u} D) ℕ :=
  (twoSidedBarBicomplex k D X Z).total (ComplexShape.down ℕ)

/-- Resolving the whole input and applying balanced tensor gives precisely the
explicit two-sided bar total. Finite diagonal sums suffice; X need not be flat. -/
public def tensorTotalExplicitIso (Z : ChainComplex (ModuleCat.{u} D) ℕ) :
    (tensorTotalFunctor k D X).obj Z ≅ explicitBarTotal k D X Z :=
  totalMapIso (tensorFunctor k D X) (barBicomplex k D Z) ≪≫
    HomologicalComplex₂.total.mapIso (tensorBarBicomplexIso k D X Z) (ComplexShape.down ℕ)

/-- Actual horizontal endpoint-minus-tail face in the explicit bicomplex. -/
theorem explicitBar_horizontal (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (i q : ℕ) (x : X) (z : term k D (Z.X q) (i+1)) :
    (((twoSidedBarBicomplex k D X Z).d (i+1) i).f q).hom (x ⊗ₜ[k] z) =
      collapse k D X (term k D (Z.X q) i) (x ⊗ₜ[k] z) -
        x ⊗ₜ[k] differential k D (Z.X q) i z := by
  rw [twoSidedBarBicomplex_d₁]
  exact barDifferential_tmul k D X (Z.X q) i x z

/-- Actual vertical differential applies the input differential to the last factor. -/
theorem explicitBar_vertical (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (i q q' : ℕ) :
    ((twoSidedBarBicomplex k D X Z).X i).d q q' =
      ModuleCat.ofHom (barTermMap k D X (Z.d q q') i) := rfl

/-- Horizontal differential in the explicit total. -/
theorem explicitBarTotal_d₁_succ (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (i q n : ℕ) (h : i+q=n) :
    (twoSidedBarBicomplex k D X Z).d₁ (ComplexShape.down ℕ) (i+1) q n =
      ModuleCat.ofHom (barDifferential k D X (Z.X q) i) ≫
        (twoSidedBarBicomplex k D X Z).ιTotal (ComplexShape.down ℕ) i q n h := by
  rw [HomologicalComplex₂.d₁_eq _ _ (by rfl : ((ComplexShape.down ℕ)).Rel (i+1) i) q n h]
  change (1 : ℤˣ) • (_ ≫ _) = _
  rw [one_smul, twoSidedBarBicomplex_d₁]
  rfl

/-- Standard vertical totalization sign, independent of the count differential. -/
theorem explicitBarTotal_d₂_succ (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (i q n : ℕ) (h : i+q=n) :
    (twoSidedBarBicomplex k D X Z).d₂ (ComplexShape.down ℕ) i (q+1) n =
      ((-1 : ℤˣ)^i) • (ModuleCat.ofHom (barTermMap k D X (Z.d (q+1) q) i) ≫
        (twoSidedBarBicomplex k D X Z).ιTotal (ComplexShape.down ℕ) i q n h) := by
  rw [HomologicalComplex₂.d₂_eq _ _ i (by rfl : ((ComplexShape.down ℕ)).Rel (q+1) q) n h]
  rfl

@[simp] theorem explicitBarTotal_d₁_zero (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (q n : ℕ) : (twoSidedBarBicomplex k D X Z).d₁ (ComplexShape.down ℕ) 0 q n = 0 := by
  apply HomologicalComplex₂.d₁_eq_zero
  simp

@[simp] theorem explicitBarTotal_d₂_zero (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (i n : ℕ) : (twoSidedBarBicomplex k D X Z).d₂ (ComplexShape.down ℕ) i 0 n = 0 := by
  apply HomologicalComplex₂.d₂_eq_zero
  simp
end DerivedBar.BimoduleTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TotalBarDerived ===
section
namespace OAI
open CategoryTheory CategoryTheory.Functor HomologicalComplex
noncomputable section
namespace DerivedBar
universe u
variable (k D : Type u) [Field k] [Ring D] [Algebra k D]

public abbrev chainQuasiIso := HomologicalComplex.quasiIso (ModuleCat.{u} D) (ComplexShape.down ℕ)
public abbrev chainDerived := (chainQuasiIso D).Localization
public abbrev chainQ : ChainComplex (ModuleCat.{u} D) ℕ ⥤ chainDerived D := (chainQuasiIso D).Q

variable (X : Type u) [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]

/-- Ordinary balanced tensor on chains followed by the quasi-isomorphism localization. -/
public def ordinaryTensorToDerived : ChainComplex (ModuleCat.{u} D) ℕ ⥤ chainDerived D :=
  (BimoduleTensor.tensorFunctor k D X).mapHomologicalComplex (ComplexShape.down ℕ) ⋙ chainQ D

omit [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k Dᵐᵒᵖ X] in
theorem tensorTotal_inverts : (chainQuasiIso D).IsInvertedBy
    (tensorTotalFunctor k D X ⋙ chainQ D) := by
  intro Z U f hf
  have : QuasiIso f := hf
  exact Localization.inverts (chainQ D) (chainQuasiIso D) _
    (show QuasiIso ((tensorTotalFunctor k D X).map f) from inferInstance)

/-- Left derived balanced tensor on the localization of nonnegative chain complexes. -/
public def derivedTensor : chainDerived D ⥤ chainDerived D :=
  Localization.lift (tensorTotalFunctor k D X ⋙ chainQ D)
    (tensorTotal_inverts k D X) (chainQ D)

public def derivedTensorResolutionIso : chainQ D ⋙ derivedTensor k D X ≅
    barTotalFunctor k D ⋙ ordinaryTensorToDerived k D X :=
  Localization.fac (tensorTotalFunctor k D X ⋙ chainQ D)
    (tensorTotal_inverts k D X) (chainQ D)

public def derivedTensorCounit : chainQ D ⋙ derivedTensor k D X ⟶ ordinaryTensorToDerived k D X :=
  (derivedTensorResolutionIso k D X).hom ≫
    whiskerRight (barTotalAugmentationNat k D) (ordinaryTensorToDerived k D X)

/-- The constructed tensor functor satisfies mathlib's genuine left-derived
universal property, proved using the projective total bar and its augmentation. -/
public instance derivedTensor_isLeftDerivedFunctor :
    (derivedTensor k D X).IsLeftDerivedFunctor (derivedTensorCounit k D X) (chainQuasiIso D) := by
  apply isLeftDerivedFunctor_of_resolution (chainQuasiIso D) (chainQ D)
    (barTotalFunctor k D) (barTotalAugmentationNat k D)
    (fun Z => (show QuasiIso (barTotalAugmentation k D Z) from inferInstance))
    (ordinaryTensorToDerived k D X) (derivedTensor k D X)
    (derivedTensorResolutionIso k D X) (derivedTensorCounit k D X) rfl
  intro Z
  let : ∀ n, Projective (((barTotalFunctor k D).obj Z).X n) := barTotal_projective k D Z
  have ht : QuasiIso
      (((BimoduleTensor.tensorFunctor k D X).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (barTotalAugmentation k D ((barTotalFunctor k D).obj Z))) := inferInstance
  have hi := Localization.inverts (chainQ D) (chainQuasiIso D) _ ht
  exact IsIso.comp_isIso' inferInstance hi


/-- The explicit two-sided total represents the genuine derived tensor of the input. -/
public def derivedTensorExplicitIso (Z : ChainComplex (ModuleCat.{u} D) ℕ) :
    (derivedTensor k D X).obj ((chainQ D).obj Z) ≅
      (chainQ D).obj (BimoduleTensor.explicitBarTotal k D X Z) :=
  (derivedTensorResolutionIso k D X).app Z ≪≫
    (chainQ D).mapIso (BimoduleTensor.tensorTotalExplicitIso k D X Z)

/-- Genuine derived functor iteration, with the manuscript's right-to-left order. -/
public def derivedTensorIterate : ℕ → (chainDerived D ⥤ chainDerived D)
  | 0 => 𝟭 _
  | r+1 => derivedTensorIterate r ⋙ derivedTensor k D X

/-- Successive resolve-and-tensor complexes represent iteration of the genuine
left derived functor. No derived comparison is included as a hypothesis. -/
public def derivedTensorIterateIso : (r : ℕ) →
    chainQ D ⋙ derivedTensorIterate k D X r ≅ tensorTotalIterate k D X r ⋙ chainQ D
  | 0 => (Functor.rightUnitor _ ) ≪≫ (Functor.leftUnitor _).symm
  | r+1 =>
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (derivedTensorIterateIso r) (derivedTensor k D X) ≪≫
      Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (tensorTotalIterate k D X r) (derivedTensorResolutionIso k D X) ≪≫
      (Functor.associator _ _ _).symm

/-- The independent recursive multibar. Every new block uses the explicit
endpoint-minus-tail horizontal differential and the standard vertical total sign. -/
public def explicitMultibar : ℕ → ChainComplex (ModuleCat.{u} D) ℕ → ChainComplex (ModuleCat.{u} D) ℕ
  | 0, Z => Z
  | r+1, Z => BimoduleTensor.explicitBarTotal k D X (explicitMultibar r Z)

public def iterateExplicitMultibarIso (Z : ChainComplex (ModuleCat.{u} D) ℕ) : (r : ℕ) →
    (tensorTotalIterate k D X r).obj Z ≅ explicitMultibar k D X r Z
  | 0 => Iso.refl _
  | r+1 => (tensorTotalFunctor k D X).mapIso (iterateExplicitMultibarIso Z r) ≪≫
      BimoduleTensor.tensorTotalExplicitIso k D X (explicitMultibar k D X r Z)

/-- The independent recursive multibar represents genuine finite derived iteration. -/
public def derivedIterateMultibarIso (Z : ChainComplex (ModuleCat.{u} D) ℕ) (r : ℕ) :
    (derivedTensorIterate k D X r).obj ((chainQ D).obj Z) ≅
      (chainQ D).obj (explicitMultibar k D X r Z) :=
  (derivedTensorIterateIso k D X r).app Z ≪≫
    (chainQ D).mapIso (iterateExplicitMultibarIso k D X Z r)

/-- The final leading D-bar resolution leaves the represented derived iterate unchanged. -/
public def derivedIterateLeadingBarIso (Z : ChainComplex (ModuleCat.{u} D) ℕ) (r : ℕ) :
    (derivedTensorIterate k D X r).obj ((chainQ D).obj Z) ≅
      (chainQ D).obj (barTotal k D (explicitMultibar k D X r Z)) := by
  have := Localization.inverts (chainQ D) (chainQuasiIso D)
    (barTotalAugmentation k D (explicitMultibar k D X r Z))
    (show QuasiIso (barTotalAugmentation k D (explicitMultibar k D X r Z)) from inferInstance)
  exact derivedIterateMultibarIso k D X Z r ≪≫
    (asIso ((chainQ D).map (barTotalAugmentation k D (explicitMultibar k D X r Z)))).symm
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.BarBimoduleCongruence ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Functor TensorProduct
open scoped TensorProduct
namespace DerivedBar.BimoduleTensor
universe u
variable (k D : Type u) [Field k] [Ring D] [Algebra k D]
variable {X Y : Type u}
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup Y] [Module k Y] [Module D Y] [Module Dᵐᵒᵖ Y]
  [SMulCommClass D Dᵐᵒᵖ Y] [IsScalarTower k D Y] [IsScalarTower k Dᵐᵒᵖ Y]
variable (e : X ≃ₗ[D] Y) (he : ∀ d : Dᵐᵒᵖ, ∀ x, e (d • x) = d • e x)
variable (V : Type u) [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]

include he in
omit [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ Y] [IsScalarTower k Dᵐᵒᵖ Y] [IsScalarTower k D V] in
private theorem leftMap_relations : relations k D X V ≤
    ((quotient k D Y V).comp (AlgebraTensorModule.rTensor k V e.toLinearMap)).ker := by
  apply Submodule.span_le.mpr
  rintro z ⟨x,d,v,rfl⟩
  change quotient k D Y V (AlgebraTensorModule.rTensor k V e.toLinearMap
    ((MulOpposite.op d • x) ⊗ₜ[k] v - x ⊗ₜ[k] (d • v))) = 0
  simp only [_root_.map_sub, AlgebraTensorModule.rTensor_tmul, LinearEquiv.coe_coe, he]
  rw [balanced, sub_self]

/-- The actual left-factor map on the bar's balanced quotient. -/
public def leftMap : tensor k D X V →ₗ[D] tensor k D Y V :=
  (relations k D X V).liftQ
    ((quotient k D Y V).comp (AlgebraTensorModule.rTensor k V e.toLinearMap))
      (leftMap_relations k D e he V)

omit [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ Y] [IsScalarTower k Dᵐᵒᵖ Y] [IsScalarTower k D V] in
@[simp] theorem leftMap_quotient (x : X) (v : V) :
    leftMap k D e he V (quotient k D X V (x ⊗ₜ[k] v)) =
      quotient k D Y V (e x ⊗ₜ[k] v) := rfl

include he in
omit [SMulCommClass D Dᵐᵒᵖ X] [SMulCommClass D Dᵐᵒᵖ Y] in
private theorem symm_right (d : Dᵐᵒᵖ) (y : Y) : e.symm (d • y) = d • e.symm y := by
  apply e.injective
  simp only [LinearEquiv.apply_symm_apply, he]

/-- A genuine bimodule equivalence induces an equivalence of the actual balanced tensors. -/
public def congrLeft : tensor k D X V ≃ₗ[D] tensor k D Y V :=
  LinearEquiv.ofLinearMap (leftMap k D e he V)
    (leftMap k D e.symm (symm_right D e he) V)
    (by
      apply (relations k D Y V).linearMap_qext
      apply AlgebraTensorModule.ext
      intro y v
      change quotient k D Y V (e (e.symm y) ⊗ₜ[k] v) = quotient k D Y V (y ⊗ₜ[k] v)
      rw [e.apply_symm_apply])
    (by
      apply (relations k D X V).linearMap_qext
      apply AlgebraTensorModule.ext
      intro x v
      change quotient k D X V (e.symm (e x) ⊗ₜ[k] v) = quotient k D X V (x ⊗ₜ[k] v)
      rw [e.symm_apply_apply])

local instance (N : ModuleCat.{u} D) : Module k N := scalarModule k D N
local instance (N : ModuleCat.{u} D) : IsScalarTower k D N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- Naturality in every input module retains the exterior D-action. -/
public def tensorFunctorCongr : tensorFunctor k D X ≅ tensorFunctor k D Y :=
  NatIso.ofComponents (fun N => (congrLeft k D e he N).toModuleIso) (by
    intro N N' f
    apply ModuleCat.hom_ext
    apply (relations k D X N).linearMap_qext
    apply AlgebraTensorModule.ext
    intro x n
    rfl)

/-- The same actual tensor equivalence descends to the genuine bar-derived functor. -/
public def derivedTensorCongr : derivedTensor k D X ≅ derivedTensor k D Y :=
  (Localization.fullyFaithfulWhiskeringLeft (chainQ D) (chainQuasiIso D) (chainDerived D)).preimageIso
    (derivedTensorResolutionIso k D X ≪≫
      isoWhiskerLeft (barTotalFunctor k D)
        (isoWhiskerRight (NatIso.mapHomologicalComplex (tensorFunctorCongr k D e he) (.down ℕ)) (chainQ D)) ≪≫
      (derivedTensorResolutionIso k D Y).symm)

/-- All finite genuine iterations are compatible with the original bimodule equivalence. -/
public def derivedIterateCongr : (r : ℕ) → derivedTensorIterate k D X r ≅ derivedTensorIterate k D Y r
  | 0 => Iso.refl _
  | r+1 => isoWhiskerRight (derivedIterateCongr r) (derivedTensor k D X) ≪≫
      isoWhiskerLeft (derivedTensorIterate k D Y r) (derivedTensorCongr k D e he)
end DerivedBar.BimoduleTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTensorAcross ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {M M' M'' : ModuleCat.{u} (Enveloping k B)}
variable {N N' N'' : ModuleCat.{u} B}

/-- Tensor a bimodule map and an input map, retaining the outside B-action. -/
public def tensorAcross (f : M ⟶ M') (g : N ⟶ N') :
    InputTensor k B M N →ₗ[B] InputTensor k B M' N' :=
  ((BimoduleBalancedTensor.functor k B (BalancedTensor.ScalarLeftModule k B N')).map f).hom.comp
    (inputModuleMap k B M g)

@[simp] theorem tensorAcross_mk (f : M ⟶ M') (g : N ⟶ N')
    (m : BimoduleBalancedTensor.Input k B M) (n : BalancedTensor.ScalarLeftModule k B N) :
    tensorAcross f g (BalancedTensor.mk k B _ _ m n) =
      BalancedTensor.mk k B (BimoduleBalancedTensor.Input k B M')
        (BalancedTensor.ScalarLeftModule k B N') (f.hom m) (g.hom n) := rfl

@[simp] theorem tensorAcross_comp (f : M ⟶ M') (f' : M' ⟶ M'')
    (g : N ⟶ N') (g' : N' ⟶ N'') :
    (tensorAcross f' g').comp (tensorAcross f g) = tensorAcross (f ≫ f') (g ≫ g') := by
  apply LinearMap.ext
  intro x
  induction x using BalancedTensor.induction_on with
  | hz => simp
  | ht m n => rfl
  | ha x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

@[simp] theorem tensorAcross_id :
    tensorAcross (𝟙 M) (𝟙 N) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using BalancedTensor.induction_on with
  | hz => simp
  | ht m n => rfl
  | ha x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

@[simp] theorem tensorAcross_zero_left (g : N ⟶ N') :
    tensorAcross (0 : M ⟶ M') g = 0 := by
  apply LinearMap.ext
  intro x
  induction x using BalancedTensor.induction_on with
  | hz => simp
  | ht m n =>
    exact LinearMap.congr_fun ((BalancedTensor.mk k B (BimoduleBalancedTensor.Input k B M')
      (BalancedTensor.ScalarLeftModule k B N')).map_zero) (g.hom n)
  | ha x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

@[simp] theorem tensorAcross_zero_right (f : M ⟶ M') :
    tensorAcross f (0 : N ⟶ N') = 0 := by
  apply LinearMap.ext
  intro x
  induction x using BalancedTensor.induction_on with
  | hz => simp
  | ht m n =>
    exact (BalancedTensor.mk k B (BimoduleBalancedTensor.Input k B M')
      (BalancedTensor.ScalarLeftModule k B N') (f.hom m)).map_zero
  | ha x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

variable {P : BiComplex k B} {Z Z' : CochainComplex (ModuleCat.{u} B) ℤ}
variable {a b q r : ℤ}

theorem tensorAcross_eq_termMap (f : P.X a ⟶ P.X b) (g : Z.X q ⟶ Z'.X r) :
    tensorAcross f g = termMap f g := by
  apply LinearMap.ext
  intro x
  induction x using BalancedTensor.induction_on with
  | hz => simp
  | ht m n => rfl
  | ha x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleLeftTotalMap ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {P P' P'' : BiComplex k B} (f : P ⟶ P')
variable (Z : CochainComplex (ModuleCat.{u} B) ℤ)

/-- The actual tensor map induced by a bimodule-complex morphism in each bidegree. -/
public def leftTermMap (a q : ℤ) : Term k B P Z a q →ₗ[B] Term k B P' Z a q :=
  tensorAcross (f.f a) (𝟙 (Z.X q))

theorem leftTermMap_horizontal (n m a b : ℤ) (h : n+1=m) (hab : a+1=b) :
    (leftTermMap f Z b (m + -b)).comp (horizontalBetween k B P Z n m a b h hab) =
      (horizontalBetween k B P' Z n m a b h hab).comp (leftTermMap f Z a (n + -a)) := by
  unfold horizontalBetween leftTermMap
  rw [← tensorAcross_eq_termMap, ← tensorAcross_eq_termMap,
    tensorAcross_comp,tensorAcross_comp]
  simp only [Category.comp_id,Category.id_comp]
  rw [f.comm]

theorem leftTermMap_entry (n m a b : ℤ) (h : n+1=m) :
    (leftTermMap f Z b (m + -b)).comp (entryBetween k B P Z n m a b h) =
      (entryBetween k B P' Z n m a b h).comp (leftTermMap f Z a (n + -a)) := by
  unfold entryBetween
  split_ifs with hab
  · exact leftTermMap_horizontal f Z n m a b h hab
  · simp

theorem leftTermMap_vertical (n m a : ℤ) (x : Term k B P Z a (n + -a)) :
    leftTermMap f Z a (m + -a)
      (((ComplexTensor.column k B (right k B P) Z a).d n m).hom x) =
      ((ComplexTensor.column k B (right k B P') Z a).d n m).hom
        (leftTermMap f Z a (n + -a) x) := by
  let L := (leftTermMap f Z a (m + -a)).toAddMonoidHom.comp
    ((ComplexTensor.column k B (right k B P) Z a).d n m).hom.toAddMonoidHom
  let R := ((ComplexTensor.column k B (right k B P') Z a).d n m).hom.toAddMonoidHom.comp
    (leftTermMap f Z a (n + -a)).toAddMonoidHom
  induction x using BalancedTensor.induction_on with
  | hz => exact L.map_zero.trans R.map_zero.symm
  | ht x y =>
    rw [ComplexTensor.column_d,ComplexTensor.column_d]
    change leftTermMap f Z a (m + -a)
      ((-a).negOnePow • BalancedTensor.mk k B (BimoduleBalancedTensor.Input k B (P.X a))
        (ComplexTensor.leftTerm k B Z (m + -a)) x ((Z.d (n + -a) (m + -a)).hom y)) =
        (-a).negOnePow • BalancedTensor.mk k B (BimoduleBalancedTensor.Input k B (P'.X a))
        (ComplexTensor.leftTerm k B Z (m + -a)) ((f.f a).hom x) ((Z.d (n + -a) (m + -a)).hom y)
    simp only [Units.smul_def, map_zsmul]
    rfl
  | ha x y hx hy =>
    exact (L.map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (R.map_add x y).symm)

variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

public def leftTotalMapF (n : ℤ) : TotalTerm k B P p Z n →ₗ[B] TotalTerm k B P' p Z n where
  toFun x i := leftTermMap f Z (p i) (n + -(p i)) (x i)
  map_add' x y := by ext i; exact map_add _ _ _
  map_smul' b x := by
    funext i
    exact (leftTermMap f Z (p i) (n + -(p i))).map_smul b (x i)

/-- Tensoring an actual bimodule chain map gives an actual B-linear total chain map. -/
public def leftTotalMap : total k B P p hp Z ⟶ total k B P' p hp Z where
  f n := ModuleCat.ofHom (leftTotalMapF f Z p n)
  comm' n m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j
    change ((total k B P' p hp Z).d n m).hom (leftTotalMapF f Z p n x) j =
      leftTermMap f Z (p j) (m + -(p j)) (((total k B P p hp Z).d n m).hom x j)
    erw [total_d_apply k B P' Z p hp n m h, total_d_apply k B P Z p hp n m h,
      map_add, map_sum]
    congr 1
    · exact (leftTermMap_vertical f Z n m (p j) (x j)).symm
    · apply Finset.sum_congr rfl
      intro i _
      exact (LinearMap.congr_fun (leftTermMap_entry f Z n m (p i) (p j) h) (x i)).symm

@[simp] theorem leftTotalMap_apply (n : ℤ) (x : TotalTerm k B P p Z n) (i : Fin l) :
    ((leftTotalMap f Z p hp).f n).hom x i = leftTermMap f Z (p i) (n + -(p i)) (x i) := rfl
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleLeftNaturality ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {P P' P'' : BiComplex k B}
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
variable {Z Z' : CochainComplex (ModuleCat.{u} B) ℤ}

/-- Naturality of the actual bimodule-induced tensor map on arbitrary complexes. -/
theorem leftTotalMap_naturality (f : P ⟶ P') (g : Z ⟶ Z') :
    totalMap k B P p hp g ≫ leftTotalMap f Z' p hp =
      leftTotalMap f Z p hp ≫ totalMap k B P' p hp g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  change leftTermMap f Z' (p i) (n + -(p i))
    (((ComplexTensor.finiteTotalMap k B (right k B P) p hp g).f n).hom x i) =
      ((ComplexTensor.finiteTotalMap k B (right k B P') p hp g).f n).hom
        (leftTotalMapF f Z p n x) i
  erw [ComplexTensor.finiteTotalMap_apply,ComplexTensor.finiteTotalMap_apply]
  change leftTermMap f Z' (p i) (n + -(p i))
    (ComplexTensor.inputMap k B (right k B P) g (p i) (n + -(p i)) (x i)) =
      ComplexTensor.inputMap k B (right k B P') g (p i) (n + -(p i))
        (leftTermMap f Z (p i) (n + -(p i)) (x i))
  let L := (leftTermMap f Z' (p i) (n + -(p i))).toAddMonoidHom.comp
    (ComplexTensor.inputMap k B (right k B P) g (p i) (n + -(p i))).toAddMonoidHom
  let R := (ComplexTensor.inputMap k B (right k B P') g (p i) (n + -(p i))).toAddMonoidHom.comp
    (leftTermMap f Z (p i) (n + -(p i))).toAddMonoidHom
  induction x i using BalancedTensor.induction_on with
  | hz => exact L.map_zero.trans R.map_zero.symm
  | ht m n => rfl
  | ha x y hx hy =>
    exact (L.map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (R.map_add x y).symm)

/-- An augmentation of bimodule complexes induces this concrete natural transformation. -/
public def leftTensorNat (f : P ⟶ P') : functor k B P p hp ⟶ functor k B P' p hp where
  app Z := leftTotalMap f Z p hp
  naturality {_ _} g := leftTotalMap_naturality p hp f g

@[simp] theorem leftTotalMap_id (Z : CochainComplex (ModuleCat.{u} B) ℤ) :
    leftTotalMap (𝟙 P) Z p hp = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  change tensorAcross (𝟙 (P.X (p i))) (𝟙 (Z.X (n + -(p i)))) (x i) = x i
  rw [tensorAcross_id,LinearMap.id_apply]

@[simp] theorem leftTotalMap_comp (f : P ⟶ P') (g : P' ⟶ P'')
    (Z : CochainComplex (ModuleCat.{u} B) ℤ) :
    leftTotalMap (f ≫ g) Z p hp = leftTotalMap f Z p hp ≫ leftTotalMap g Z p hp := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  change tensorAcross ((f.f (p i)) ≫ g.f (p i)) (𝟙 (Z.X (n + -(p i)))) (x i) =
    tensorAcross (g.f (p i)) (𝟙 (Z.X (n + -(p i))))
      (tensorAcross (f.f (p i)) (𝟙 (Z.X (n + -(p i)))) (x i))
  have h := LinearMap.congr_fun (tensorAcross_comp (f.f (p i)) (g.f (p i))
    (𝟙 (Z.X (n + -(p i)))) (𝟙 (Z.X (n + -(p i))))) (x i)
  simpa only [Category.id_comp,LinearMap.comp_apply] using h.symm

/-- The finite signed total is functorial in the genuine bimodule complex too. -/
public def leftTensorFunctor : BiComplex k B ⥤
    (CochainComplex (ModuleCat.{u} B) ℤ ⥤ CochainComplex (ModuleCat.{u} B) ℤ) where
  obj P := functor k B P p hp
  map f := leftTensorNat p hp f
  map_id P := by
    apply NatTrans.ext
    funext Z
    exact leftTotalMap_id p hp Z
  map_comp f g := by
    apply NatTrans.ext
    funext Z
    exact leftTotalMap_comp p hp f g Z
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.Weight ===
section
namespace OAI
open scoped TensorProduct
open TensorProduct CategoryTheory TrivSqZeroExt
noncomputable section

namespace DerivedBar
namespace SquareZero
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]

/-- (TrivSqZeroExt D X) pure bar word with precisely r factors in the square-zero ideal. -/
public inductive Word : (n r : ℕ) → term k (TrivSqZeroExt D X) N n → Prop
  | nil (v : N) : Word 0 0 v
  | base {n r : ℕ} {v : term k (TrivSqZeroExt D X) N n} (d : D) (h : Word n r v) :
      Word (n+1) r ((inl d : (TrivSqZeroExt D X)) ⊗ₜ[k] v)
  | ideal {n r : ℕ} {v : term k (TrivSqZeroExt D X) N n} (x : X) (h : Word n r v) :
      Word (n+1) (r+1) ((inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] v)

/-- The homogeneous subspace, defined by actual tensors rather than formal signs. -/
public def weight (n r : ℕ) : Submodule k (term k (TrivSqZeroExt D X) N n) :=
  Submodule.span k {v | Word k D X N n r v}

private theorem map_span_mem {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (g : V →ₗ[k] W) (s : Set V) (t : Submodule k W)
    (h : ∀ v ∈ s, g v ∈ t) {v : V} (hv : v ∈ Submodule.span k s) : g v ∈ t := by
  have hle : Submodule.span k s ≤ t.comap g := Submodule.span_le.mpr h
  exact hle hv

variable {k D X N}

theorem base_tmul_mem {n r : ℕ} (d : D) {v : term k (TrivSqZeroExt D X) N n}
    (hv : v ∈ weight k D X N n r) :
    (inl d : (TrivSqZeroExt D X)) ⊗ₜ[k] v ∈ weight k D X N (n+1) r :=
  map_span_mem k (TensorProduct.mk k (TrivSqZeroExt D X) (term k (TrivSqZeroExt D X) N n) (inl d)) _ _
    (fun _ h => Submodule.subset_span (Word.base d h)) hv

theorem ideal_tmul_mem {n r : ℕ} (x : X) {v : term k (TrivSqZeroExt D X) N n}
    (hv : v ∈ weight k D X N n r) :
    (inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] v ∈ weight k D X N (n+1) (r+1) :=
  map_span_mem k (TensorProduct.mk k (TrivSqZeroExt D X) (term k (TrivSqZeroExt D X) N n) (inr x)) _ _
    (fun _ h => Submodule.subset_span (Word.ideal x h)) hv

variable [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]

/-- Degree-zero multiplication preserves the number of ideal factors. -/
theorem base_smul_mem {n r : ℕ} (d : D) {v : term k (TrivSqZeroExt D X) N n}
    (hv : v ∈ weight k D X N n r) :
    (inl d : (TrivSqZeroExt D X)) • v ∈ weight k D X N n r := by
  apply map_span_mem k (Algebra.lsmul k k (term k (TrivSqZeroExt D X) N n) (inl d)) _ _ _ hv
  intro v h
  cases h with
  | nil v => exact Submodule.subset_span (Word.nil _)
  | base b hb =>
    simp only [Algebra.lsmul_coe, TensorProduct.smul_tmul', smul_eq_mul,
      inl_mul_inl, weight]
    exact Submodule.subset_span (Word.base (d*b) hb)
  | ideal x hx =>
    simp only [Algebra.lsmul_coe, TensorProduct.smul_tmul', smul_eq_mul,
      inl_mul_inr, weight]
    exact Submodule.subset_span (Word.ideal (d • x) hx)

/-- Degree-one multiplication raises the count, with square-zero products vanishing. -/
theorem ideal_smul_mem (hN : ∀ (x : X) (v : N), (inr x : (TrivSqZeroExt D X)) • v = 0)
    {n r : ℕ} (x : X) {v : term k (TrivSqZeroExt D X) N n}
    (hv : v ∈ weight k D X N n r) :
    (inr x : (TrivSqZeroExt D X)) • v ∈ weight k D X N n (r+1) := by
  apply map_span_mem k (Algebra.lsmul k k (term k (TrivSqZeroExt D X) N n) (inr x)) _ _ _ hv
  intro v h
  cases h with
  | nil v =>
    simp only [Algebra.lsmul_coe, hN]

    exact Submodule.zero_mem _
  | base b hb =>
    simp only [Algebra.lsmul_coe, TensorProduct.smul_tmul', smul_eq_mul,
      inr_mul_inl, weight]
    exact Submodule.subset_span (Word.ideal (MulOpposite.op b • x) hb)
  | ideal y hy =>
    simp only [Algebra.lsmul_coe, TensorProduct.smul_tmul', smul_eq_mul,
      inr_mul_inr, TensorProduct.zero_tmul]
    exact Submodule.zero_mem _

/-- Every face of the augmented algebra bar differential preserves the X-count. -/
theorem differential_mem (hN : ∀ (x : X) (v : N), (inr x : (TrivSqZeroExt D X)) • v = 0)
    (n r : ℕ) {v : term k (TrivSqZeroExt D X) N (n+1)} (hv : v ∈ weight k D X N (n+1) r) :
    differential k (TrivSqZeroExt D X) N n v ∈ weight k D X N n r := by
  induction n generalizing r with
  | zero =>
    apply map_span_mem k ((differential k (TrivSqZeroExt D X) N 0).restrictScalars k) _ _ _ hv
    intro v h
    cases h with
    | base d h =>
      cases h with
      | nil v =>
        exact Submodule.subset_span (Word.nil _)
    | ideal x h =>
      cases h with
      | nil v =>
        simp only [LinearMap.coe_restrictScalars,
          differential_zero_tmul k (TrivSqZeroExt D X) N, hN]
        exact Submodule.zero_mem _
  | succ n ih =>
    apply map_span_mem k ((differential k (TrivSqZeroExt D X) N (n+1)).restrictScalars k) _ _ _ hv
    intro v h
    cases h with
    | base d h =>
      rw [LinearMap.coe_restrictScalars, differential_succ_tmul k (TrivSqZeroExt D X) N n]
      exact Submodule.sub_mem _ (base_smul_mem d (Submodule.subset_span h))
        (base_tmul_mem d (ih _ (Submodule.subset_span h)))
    | ideal x h =>
      rw [LinearMap.coe_restrictScalars, differential_succ_tmul k (TrivSqZeroExt D X) N n]
      exact Submodule.sub_mem _ (ideal_smul_mem hN x (Submodule.subset_span h))
        (ideal_tmul_mem x (ih _ (Submodule.subset_span h)))

variable (k D X N)

/-- The actual complex formed by the fixed-count homogeneous bar subspaces. -/
public def weightComplex (hN : ∀ (x : X) (v : N), (inr x : (TrivSqZeroExt D X)) • v = 0) (r : ℕ) :
    ChainComplex (ModuleCat k) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of k (weight k D X N n r))
    (fun n => ModuleCat.ofHom
      (((differential k (TrivSqZeroExt D X) N n).restrictScalars k).restrict
        (fun v hv => differential_mem hN n r hv)))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact LinearMap.congr_fun (differential_sq k (TrivSqZeroExt D X) N n) v)
end SquareZero
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TwoSidedWeight ===
section
namespace OAI
open scoped TensorProduct
open TensorProduct CategoryTheory TrivSqZeroExt
noncomputable section

namespace DerivedBar.SquareZero
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]

/-- Count-r submodule of the two-sided bar term, with the leading D coefficient uncounted. -/
public def twoSidedWeight (n r : ℕ) : Submodule D (D ⊗[k] term k (TrivSqZeroExt D X) N n) :=
  Submodule.span D {w | ∃ (d : D) (v : term k (TrivSqZeroExt D X) N n),
    Word k D X N n r v ∧ w = d ⊗ₜ[k] v}

variable {k D X N}

theorem word_count_le {n r : ℕ} {v : term k (TrivSqZeroExt D X) N n}
    (hv : Word k D X N n r v) : r ≤ n := by
  induction hv with
  | nil => exact Nat.le_refl 0
  | base d h ih => exact Nat.le_trans ih (Nat.le_succ _)
  | ideal x h ih => exact Nat.succ_le_succ ih

theorem weight_eq_bot_of_lt {n r : ℕ} (h : n < r) : weight k D X N n r = ⊥ := by
  apply Submodule.span_eq_bot.mpr
  intro v hv
  exact False.elim (Nat.not_le_of_gt h (word_count_le hv))

/-- A count-r two-sided bar term is zero below degree r. -/
theorem twoSidedWeight_eq_bot_of_lt {n r : ℕ} (h : n < r) :
    twoSidedWeight k D X N n r = ⊥ := by
  apply Submodule.span_eq_bot.mpr
  rintro v ⟨d, z, hz, rfl⟩
  exact False.elim (Nat.not_le_of_gt h (word_count_le hz))

theorem tensor_weight_mem {n r : ℕ} (d : D) {v : term k (TrivSqZeroExt D X) N n}
    (hv : v ∈ weight k D X N n r) : d ⊗ₜ[k] v ∈ twoSidedWeight k D X N n r := by
  let g := TensorProduct.mk k D (term k (TrivSqZeroExt D X) N n) d
  have hle : weight k D X N n r ≤
      ((twoSidedWeight k D X N n r).restrictScalars k).comap g := by
    apply Submodule.span_le.mpr
    intro z hz
    exact Submodule.subset_span ⟨d, z, hz, rfl⟩
  exact hle hv

/-- Projection of the leading square-zero coefficient kills an ideal letter and retains a base letter. -/
theorem coefficient_weight_mem {n r : ℕ}
    {v : term k (TrivSqZeroExt D X) N (n+1)} (hv : v ∈ weight k D X N (n+1) r) :
    FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N n) v ∈
      twoSidedWeight k D X N n r := by
  let g := FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N n)
  have hle : weight k D X N (n+1) r ≤
      ((twoSidedWeight k D X N n r).restrictScalars k).comap g := by
    apply Submodule.span_le.mpr
    intro z hz
    cases hz with
    | base d h =>
      exact Submodule.subset_span ⟨d, _, h, rfl⟩
    | ideal x h =>
      change (0 : D) ⊗ₜ[k] _ ∈ twoSidedWeight k D X N n _
      rw [TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
  exact hle hv

variable [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]

/-- The actual D-linear two-sided differential preserves X-count; no flatness enters the proof. -/
theorem twoSidedDifferential_mem
    (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = 0)
    (n r : ℕ) {v : D ⊗[k] term k (TrivSqZeroExt D X) N (n+1)}
    (hv : v ∈ twoSidedWeight k D X N (n+1) r) :
    twoSidedDifferential k (TrivSqZeroExt D X) D N (fstHom k D X) n v ∈
      twoSidedWeight k D X N n r := by
  have hle : twoSidedWeight k D X N (n+1) r ≤
      (twoSidedWeight k D X N n r).comap
        (twoSidedDifferential k (TrivSqZeroExt D X) D N (fstHom k D X) n) := by
    apply Submodule.span_le.mpr
    rintro v ⟨d, z, hz, rfl⟩
    change twoSidedDifferential k (TrivSqZeroExt D X) D N (fstHom k D X) n
      (d ⊗ₜ[k] z) ∈ twoSidedWeight k D X N n r
    rw [twoSidedDifferential_tmul]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ d (coefficient_weight_mem (Submodule.subset_span hz)))
      (tensor_weight_mem d (differential_mem hN n r (Submodule.subset_span hz)))
  exact hle hv

variable (k D X N)

/-- A genuine D-module chain complex for each fixed number of square-zero entries. -/
public def twoSidedWeightComplex
    (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = 0) (r : ℕ) :
    ChainComplex (ModuleCat D) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of D (twoSidedWeight k D X N n r))
    (fun n => ModuleCat.ofHom
      ((twoSidedDifferential k (TrivSqZeroExt D X) D N (fstHom k D X) n).restrict
        (fun v hv => twoSidedDifferential_mem hN n r hv)))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact LinearMap.congr_fun
        (twoSidedDifferential_sq k (TrivSqZeroExt D X) D N (fstHom k D X) n) v)
end DerivedBar.SquareZero

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.Projection ===
section
namespace OAI
open scoped TensorProduct
open TensorProduct CategoryTheory TrivSqZeroExt
noncomputable section

namespace DerivedBar.SquareZero
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]

public def baseProjection : Module.End k (TrivSqZeroExt D X) :=
  (inlAlgHom k D X).toLinearMap.comp (fstHom k D X).toLinearMap

public def idealProjection : Module.End k (TrivSqZeroExt D X) :=
  LinearMap.id - baseProjection k D X

@[simp] theorem baseProjection_inl (d : D) :
    baseProjection k D X (inl d) = inl d := rfl
@[simp] theorem baseProjection_inr (x : X) :
    baseProjection k D X (inr x) = 0 := rfl
@[simp] theorem idealProjection_inl (d : D) :
    idealProjection k D X (inl d) = 0 := by simp [idealProjection]
@[simp] theorem idealProjection_inr (x : X) :
    idealProjection k D X (inr x) = inr x := by simp [idealProjection]

/-- The actual linear projection onto words with a prescribed X-count. -/
public def projection : (n r : ℕ) → Module.End k (term k (TrivSqZeroExt D X) N n)
  | 0, 0 => LinearMap.id
  | 0, _+1 => 0
  | n+1, 0 => TensorProduct.map (baseProjection k D X) (projection n 0)
  | n+1, r+1 => TensorProduct.map (baseProjection k D X) (projection n (r+1)) +
      TensorProduct.map (idealProjection k D X) (projection n r)

@[simp] theorem projection_base (n r : ℕ) (d : D)
    (v : term k (TrivSqZeroExt D X) N n) :
    projection k D X N (n+1) r ((inl d : TrivSqZeroExt D X) ⊗ₜ[k] v) =
      (inl d : TrivSqZeroExt D X) ⊗ₜ[k] projection k D X N n r v := by
  cases r <;> simp [projection]

@[simp] theorem projection_ideal_zero (n : ℕ) (x : X)
    (v : term k (TrivSqZeroExt D X) N n) :
    projection k D X N (n+1) 0 ((inr x : TrivSqZeroExt D X) ⊗ₜ[k] v) = 0 := by
  simp [projection]

@[simp] theorem projection_ideal_succ (n r : ℕ) (x : X)
    (v : term k (TrivSqZeroExt D X) N n) :
    projection k D X N (n+1) (r+1) ((inr x : TrivSqZeroExt D X) ⊗ₜ[k] v) =
      (inr x : TrivSqZeroExt D X) ⊗ₜ[k] projection k D X N n r v := by
  simp [projection]

variable {k D X N}

/-- The projections separate homogeneous bar words exactly. -/
theorem projection_word {n s : ℕ} {v : term k (TrivSqZeroExt D X) N n}
    (hv : Word k D X N n s v) (r : ℕ) :
    projection k D X N n r v = if r = s then v else 0 := by
  induction hv generalizing r with
  | nil v => cases r <;> simp [projection]
  | @base n s v d h ih =>
    rw [projection_base, ih]
    split <;> simp_all
  | @ideal n s v x h ih =>
    cases r with
    | zero =>
      rw [projection_ideal_zero k D X N n x v]
      simp
    | succ r =>
      rw [projection_ideal_succ, ih]
      by_cases hrs : r = s <;> simp [hrs]

/-- Identity on the whole homogeneous subspace, not merely on individual words. -/
theorem projection_self {n r : ℕ} {v : term k (TrivSqZeroExt D X) N n}
    (hv : v ∈ weight k D X N n r) : projection k D X N n r v = v := by
  have hle : weight k D X N n r ≤
      (projection k D X N n r - LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    intro z hz
    change projection k D X N n r z - z = 0
    rw [projection_word hz r, if_pos rfl, sub_self]
  have h := hle hv
  change projection k D X N n r v - v = 0 at h
  exact sub_eq_zero.mp h

/-- Distinct counts are annihilated by the projection. -/
theorem projection_other {n r s : ℕ} (hrs : r ≠ s)
    {v : term k (TrivSqZeroExt D X) N n} (hv : v ∈ weight k D X N n s) :
    projection k D X N n r v = 0 := by
  have hle : weight k D X N n s ≤ (projection k D X N n r).ker := by
    apply Submodule.span_le.mpr
    intro z hz
    change projection k D X N n r z = 0
    rw [projection_word hz r, if_neg hrs]
  exact hle hv

/-- Homogeneous bar subspaces with distinct counts have zero intersection. -/
theorem weight_disjoint (n : ℕ) {r s : ℕ} (hrs : r ≠ s) :
    Disjoint (weight k D X N n r) (weight k D X N n s) := by
  rw [Submodule.disjoint_def]
  intro v hr hs
  rw [← projection_self hr, projection_other hrs hs]


variable (k D X N)

/-- Expanding each actual algebra entry as D ⊕ X spans every absolute bar term. -/
theorem all_words_span (n : ℕ) :
    Submodule.span k {v : term k (TrivSqZeroExt D X) N n |
      ∃ r, Word k D X N n r v} = ⊤ := by
  induction n with
  | zero =>
    apply top_unique
    intro v _
    exact Submodule.subset_span ⟨0, Word.nil v⟩
  | succ n ih =>
    apply top_unique
    intro v _
    induction v using _oai_tp_inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
    | tmul a v =>
      let T := Submodule.span k {w : term k (TrivSqZeroExt D X) N (n+1) |
        ∃ r, Word k D X N (n+1) r w}
      let g := TensorProduct.mk k (TrivSqZeroExt D X) (term k (TrivSqZeroExt D X) N n) a
      have hle : Submodule.span k {w | ∃ r, Word k D X N n r w} ≤ T.comap g := by
        apply Submodule.span_le.mpr
        rintro w ⟨r, hw⟩
        change a ⊗ₜ[k] w ∈ T
        rw [← inl_fst_add_inr_snd_eq a, TensorProduct.add_tmul]
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨r, Word.base a.fst hw⟩)
          (Submodule.subset_span ⟨r+1, Word.ideal a.snd hw⟩)
      apply hle
      rw [ih]
      trivial

/-- Every value of the count projection lies in the corresponding homogeneous subspace. -/
theorem projection_mem (n r : ℕ) (v : term k (TrivSqZeroExt D X) N n) :
    projection k D X N n r v ∈ weight k D X N n r := by
  have hle : Submodule.span k {w | ∃ s, Word k D X N n s w} ≤
      (weight k D X N n r).comap (projection k D X N n r) := by
    apply Submodule.span_le.mpr
    rintro w ⟨s, hw⟩
    change projection k D X N n r w ∈ weight k D X N n r
    rw [projection_word hw r]
    split_ifs with h
    · subst s
      exact Submodule.subset_span hw
    · exact Submodule.zero_mem _
  apply hle
  rw [all_words_span]
  trivial

/-- The count subspaces span the entire bar term. -/
theorem weight_iSup (n : ℕ) : (⨆ r, weight k D X N n r) = ⊤ := by
  apply top_unique
  rw [← all_words_span k D X N n]
  apply Submodule.span_le.mpr
  rintro v ⟨r, hr⟩
  exact (le_iSup (fun r => weight k D X N n r) r) (Submodule.subset_span hr)
end DerivedBar.SquareZero

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.Splitting ===
section
namespace OAI
open scoped TensorProduct DirectSum
open TensorProduct CategoryTheory TrivSqZeroExt
noncomputable section

namespace DerivedBar.SquareZero
universe u

private theorem internal_of_projections {R V : Type u} [Ring R] [AddCommGroup V] [Module R V]
    (S : ℕ → Submodule R V) (p : ℕ → Module.End R V)
    (hself : ∀ r v, v ∈ S r → p r v = v)
    (hother : ∀ r s, r ≠ s → ∀ v, v ∈ S s → p r v = 0)
    (htop : iSup S = ⊤) : DirectSum.IsInternal S := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top _ htop
  intro r
  rw [Submodule.disjoint_def]
  intro v hv hrest
  have hle : (⨆ (s : ℕ) (_ : s ≠ r), S s) ≤ (p r).ker := by
    refine iSup_le fun s => iSup_le fun hs => ?_
    intro w hw
    exact hother r s (Ne.symm hs) w hw
  have hz := hle hrest
  change p r v = 0 at hz
  rwa [hself r v hv] at hz

variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]

/-- The homogeneous absolute bar term is an internal direct sum. -/
theorem weight_internal (n : ℕ) : DirectSum.IsInternal (weight k D X N n) :=
  internal_of_projections _ (projection k D X N n)
    (fun _ _ h => projection_self h) (fun _ _ h _ hv => projection_other h hv)
    (weight_iSup k D X N n)

/-- Actual D-linear count projection on the two-sided bar term. -/
public def twoSidedProjection (n r : ℕ) : Module.End D (D ⊗[k] term k (TrivSqZeroExt D X) N n) :=
  AlgebraTensorModule.lTensor D D (projection k D X N n r)

@[simp] theorem twoSidedProjection_tmul (n r : ℕ) (d : D)
    (v : term k (TrivSqZeroExt D X) N n) :
    twoSidedProjection k D X N n r (d ⊗ₜ[k] v) = d ⊗ₜ[k] projection k D X N n r v := rfl

variable {k D X N}

theorem twoSidedProjection_self {n r : ℕ}
    {v : D ⊗[k] term k (TrivSqZeroExt D X) N n} (hv : v ∈ twoSidedWeight k D X N n r) :
    twoSidedProjection k D X N n r v = v := by
  have hle : twoSidedWeight k D X N n r ≤
      (twoSidedProjection k D X N n r - LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    rintro w ⟨d, z, hz, rfl⟩
    change d ⊗ₜ[k] projection k D X N n r z - d ⊗ₜ[k] z = 0
    rw [projection_word hz r, if_pos rfl, sub_self]
  have hz := hle hv
  change twoSidedProjection k D X N n r v - v = 0 at hz
  exact sub_eq_zero.mp hz

theorem twoSidedProjection_other {n r s : ℕ} (hrs : r ≠ s)
    {v : D ⊗[k] term k (TrivSqZeroExt D X) N n} (hv : v ∈ twoSidedWeight k D X N n s) :
    twoSidedProjection k D X N n r v = 0 := by
  have hle : twoSidedWeight k D X N n s ≤ (twoSidedProjection k D X N n r).ker := by
    apply Submodule.span_le.mpr
    rintro w ⟨d, z, hz, rfl⟩
    change d ⊗ₜ[k] projection k D X N n r z = 0
    rw [projection_word hz r, if_neg hrs, TensorProduct.tmul_zero]
  exact hle hv

variable (k D X N)

/-- Expansion of internal A entries as D ⊕ X spans the two-sided bar term as a D-module. -/
theorem twoSidedWeight_iSup (n : ℕ) : (⨆ r, twoSidedWeight k D X N n r) = ⊤ := by
  apply top_unique
  intro v hv
  clear hv
  induction v using _oai_tp_inductionOn with
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul d v =>
    let T := (⨆ r, twoSidedWeight k D X N n r)
    let g := TensorProduct.mk k D (term k (TrivSqZeroExt D X) N n) d
    have hle : Submodule.span k {w | ∃ r, Word k D X N n r w} ≤
        (T.restrictScalars k).comap g := by
      apply Submodule.span_le.mpr
      rintro w ⟨r, hw⟩
      exact (le_iSup (twoSidedWeight k D X N n) r)
        (Submodule.subset_span ⟨d, w, hw, rfl⟩)
    apply hle
    rw [all_words_span]
    trivial

/-- The genuine D-module decomposition of each two-sided bar term by X-count. -/
theorem twoSidedWeight_internal (n : ℕ) : DirectSum.IsInternal (twoSidedWeight k D X N n) :=
  internal_of_projections _ (twoSidedProjection k D X N n)
    (fun _ _ h => twoSidedProjection_self h)
    (fun _ _ h _ hv => twoSidedProjection_other h hv)
    (twoSidedWeight_iSup k D X N n)

/-- Canonical sum of homogeneous tensors, as a linear equivalence. -/
public def twoSidedWeightEquiv (n : ℕ) :
    (⨁ r : ℕ, twoSidedWeight k D X N n r) ≃ₗ[D]
      D ⊗[k] term k (TrivSqZeroExt D X) N n :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (twoSidedWeight_internal k D X N n)
end DerivedBar.SquareZero

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.MultibarSigns ===
section
namespace OAI
open scoped TensorProduct
open TensorProduct TrivSqZeroExt
noncomputable section

namespace DerivedBar.SquareZero
universe u

private theorem sign_square {k : Type u} [Field k] (r : ℕ) :
    (-1 : k)^r * (-1 : k)^r = 1 := by
  rw [← mul_pow]
  simp

variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]

/-- Projection to count r, rescaled by one minus sign per base/ideal inversion.
For block lengths i₀,...,iᵣ the exponent is Σⱼ (r-j)iⱼ. -/
public def signedProjection : (n r : ℕ) → Module.End k (term k (TrivSqZeroExt D X) N n)
  | 0, 0 => LinearMap.id
  | 0, _+1 => 0
  | n+1, 0 => TensorProduct.map (baseProjection k D X) (signedProjection n 0)
  | n+1, r+1 => (-1 : k)^(r+1) •
      TensorProduct.map (baseProjection k D X) (signedProjection n (r+1)) +
      TensorProduct.map (idealProjection k D X) (signedProjection n r)

@[simp] theorem signedProjection_base (n r : ℕ) (d : D)
    (v : term k (TrivSqZeroExt D X) N n) :
    signedProjection k D X N (n+1) r ((inl d : TrivSqZeroExt D X) ⊗ₜ[k] v) =
      (-1 : k)^r • ((inl d : TrivSqZeroExt D X) ⊗ₜ[k]
        signedProjection k D X N n r v) := by
  cases r <;> simp [signedProjection]

@[simp] theorem signedProjection_ideal_zero (n : ℕ) (x : X)
    (v : term k (TrivSqZeroExt D X) N n) :
    signedProjection k D X N (n+1) 0 ((inr x : TrivSqZeroExt D X) ⊗ₜ[k] v) = 0 := by
  simp [signedProjection]

@[simp] theorem signedProjection_ideal_succ (n r : ℕ) (x : X)
    (v : term k (TrivSqZeroExt D X) N n) :
    signedProjection k D X N (n+1) (r+1) ((inr x : TrivSqZeroExt D X) ⊗ₜ[k] v) =
      (inr x : TrivSqZeroExt D X) ⊗ₜ[k] signedProjection k D X N n r v := by
  simp [signedProjection]

variable {k D X N}

/-- The rescaling stays inside the actual count subspace. -/
theorem signedProjection_word_mem {n r : ℕ} {v : term k (TrivSqZeroExt D X) N n}
    (hv : Word k D X N n r v) :
    signedProjection k D X N n r v ∈ weight k D X N n r := by
  induction hv with
  | nil v => exact Submodule.subset_span (Word.nil v)
  | base d h ih =>
    rw [signedProjection_base]
    exact Submodule.smul_mem _ _ (base_tmul_mem d ih)
  | ideal x h ih =>
    rw [signedProjection_ideal_succ]
    exact ideal_tmul_mem x ih

/-- The sign rescaling is its own inverse on homogeneous pure tensors. -/
theorem signedProjection_sq_word {n r : ℕ} {v : term k (TrivSqZeroExt D X) N n}
    (hv : Word k D X N n r v) :
    signedProjection k D X N n r (signedProjection k D X N n r v) = v := by
  induction hv with
  | nil v => rfl
  | @base n r v d h ih =>
    rw [signedProjection_base, map_smul, signedProjection_base, ih, smul_smul,
      sign_square, one_smul]
  | @ideal n r v x h ih =>
    rw [signedProjection_ideal_succ, signedProjection_ideal_succ, ih]

theorem signedProjection_mem {n r : ℕ} {v : term k (TrivSqZeroExt D X) N n}
    (hv : v ∈ weight k D X N n r) :
    signedProjection k D X N n r v ∈ weight k D X N n r := by
  have h : weight k D X N n r ≤
      (weight k D X N n r).comap (signedProjection k D X N n r) :=
    Submodule.span_le.mpr (fun _ hw => signedProjection_word_mem hw)
  exact h hv

/-- Involutivity holds on the entire submodule, including sums of block tensors. -/
theorem signedProjection_sq {n r : ℕ} {v : term k (TrivSqZeroExt D X) N n}
    (hv : v ∈ weight k D X N n r) :
    signedProjection k D X N n r (signedProjection k D X N n r v) = v := by
  have h : weight k D X N n r ≤
      ((signedProjection k D X N n r).comp (signedProjection k D X N n r) -
        LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    intro w hw
    change signedProjection k D X N n r (signedProjection k D X N n r w) - w = 0
    rw [signedProjection_sq_word hw, sub_self]
  exact sub_eq_zero.mp (h hv)

variable (k D X N)

/-- The signed count operator preserves the exterior left D-action. -/
public def twoSidedSignedProjection (n r : ℕ) :
    Module.End D (D ⊗[k] term k (TrivSqZeroExt D X) N n) :=
  AlgebraTensorModule.lTensor D D (signedProjection k D X N n r)

variable {k D X N}

theorem twoSidedSignedProjection_mem {n r : ℕ}
    {v : D ⊗[k] term k (TrivSqZeroExt D X) N n}
    (hv : v ∈ twoSidedWeight k D X N n r) :
    twoSidedSignedProjection k D X N n r v ∈ twoSidedWeight k D X N n r := by
  have h : twoSidedWeight k D X N n r ≤
      (twoSidedWeight k D X N n r).comap (twoSidedSignedProjection k D X N n r) := by
    apply Submodule.span_le.mpr
    rintro w ⟨d, z, hz, rfl⟩
    exact tensor_weight_mem d (signedProjection_word_mem hz)
  exact h hv

theorem twoSidedSignedProjection_sq {n r : ℕ}
    {v : D ⊗[k] term k (TrivSqZeroExt D X) N n}
    (hv : v ∈ twoSidedWeight k D X N n r) :
    twoSidedSignedProjection k D X N n r (twoSidedSignedProjection k D X N n r v) = v := by
  have h : twoSidedWeight k D X N n r ≤
      ((twoSidedSignedProjection k D X N n r).comp
        (twoSidedSignedProjection k D X N n r) - LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    rintro w ⟨d, z, hz, rfl⟩
    change d ⊗ₜ[k] signedProjection k D X N n r (signedProjection k D X N n r z) -
      d ⊗ₜ[k] z = 0
    rw [signedProjection_sq_word hz, sub_self]
  exact sub_eq_zero.mp (h hv)

variable (k D X N)

/-- Actual D-linear involution giving the manuscript's component rescaling.
This alone is not the chain comparison or the derived tensor identification. -/
public def signEquiv (n r : ℕ) : twoSidedWeight k D X N n r ≃ₗ[D]
    twoSidedWeight k D X N n r where
  toLinearMap := (twoSidedSignedProjection k D X N n r).restrict
    (fun _ hv => twoSidedSignedProjection_mem hv)
  invFun v := ⟨twoSidedSignedProjection k D X N n r v, twoSidedSignedProjection_mem v.property⟩
  left_inv v := Subtype.ext (twoSidedSignedProjection_sq v.property)
  right_inv v := Subtype.ext (twoSidedSignedProjection_sq v.property)
end DerivedBar.SquareZero

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.MultibarBlocks ===
section
namespace OAI
open scoped TensorProduct
open TensorProduct TrivSqZeroExt
noncomputable section

namespace DerivedBar.Multibar
universe u

/-- `false` records a D slot, `true` an X slot. The leading D is separate. -/
public def count : List Bool → ℕ
  | [] => 0
  | false :: p => count p
  | true :: p => count p + 1

/-- Number of ordered pairs consisting of a D slot followed by an X slot. -/
public def inversions : List Bool → ℕ
  | [] => 0
  | false :: p => count p + inversions p
  | true :: p => inversions p

/-- The r+1 block lengths, with no empty-list ambiguity at r=0. -/
public def Blocks : ℕ → Type
  | 0 => ℕ
  | r+1 => ℕ × Blocks r

public def total : (r : ℕ) → Blocks r → ℕ
  | 0, i => i
  | r+1, (i, tail) => i + total r tail

/-- This recursive sum is exactly Σⱼ (r-j)iⱼ. -/
public def exponent : (r : ℕ) → Blocks r → ℕ
  | 0, _ => 0
  | r+1, (i, tail) => (r+1)*i + exponent r tail

public def pattern : (r : ℕ) → Blocks r → List Bool
  | 0, i => List.replicate i false
  | r+1, (i, tail) => List.replicate i false ++ true :: pattern r tail

@[simp] theorem count_bases (i : ℕ) (p : List Bool) :
    count (List.replicate i false ++ p) = count p := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [List.replicate_succ, count] using ih

@[simp] theorem inversions_bases (i : ℕ) (p : List Bool) :
    inversions (List.replicate i false ++ p) = i * count p + inversions p := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [List.replicate_succ, List.cons_append, inversions, count_bases, ih]
    rw [Nat.succ_mul]
    omega

@[simp] theorem count_pattern (r : ℕ) (b : Blocks r) : count (pattern r b) = r := by
  induction r with
  | zero => simpa [pattern, count] using count_bases b []
  | succ r ih =>
    rcases b with ⟨i, tail⟩
    simp [pattern, count, ih]

/-- The actual word length agrees with source cohomological degree -r-Σiⱼ. -/
@[simp] theorem length_pattern (r : ℕ) (b : Blocks r) :
    (pattern r b).length = r + total r b := by
  induction r with
  | zero =>
    change ℕ at b
    simp [pattern, total]
  | succ r ih =>
    rcases b with ⟨i, tail⟩
    simp only [pattern, List.length_append, List.length_replicate, List.length_cons, ih, total]
    omega

/-- The combinatorial rescaling is exactly the component factor in prop:bar-splitting. -/
@[simp] theorem inversions_pattern (r : ℕ) (b : Blocks r) :
    inversions (pattern r b) = exponent r b := by
  induction r with
  | zero =>
    change ℕ at b
    simpa [pattern, exponent, inversions, count] using inversions_bases b []
  | succ r ih =>
    rcases b with ⟨i, tail⟩
    simp [pattern, inversions, count, exponent, ih, Nat.mul_comm]

variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]

/-- Genuine iterated tensors over k for a prescribed D/X pattern, ending in N.
No ordinary tensor over D is used in these bar terms. -/
public abbrev patternTerm : List Bool → ModuleCat k
  | [] => ModuleCat.of k N
  | false :: p => ModuleCat.of k (D ⊗[k] patternTerm p)
  | true :: p => ModuleCat.of k (X ⊗[k] patternTerm p)

/-- Inclusion of each D/X tensor into the actual A bar term. -/
public def embed : (p : List Bool) → patternTerm k D X N p →ₗ[k]
    DerivedBar.term k (TrivSqZeroExt D X) N p.length
  | [] => LinearMap.id
  | false :: p => TensorProduct.map (inlAlgHom k D X).toLinearMap (embed p)
  | true :: p => TensorProduct.map ((inrHom D X).restrictScalars k) (embed p)

/-- Slotwise projection back to the prescribed tensor; this proves no tensor relations were lost. -/
public def extract : (p : List Bool) → DerivedBar.term k (TrivSqZeroExt D X) N p.length →ₗ[k]
    patternTerm k D X N p
  | [] => LinearMap.id
  | false :: p => TensorProduct.map (fstHom k D X).toLinearMap (extract p)
  | true :: p => TensorProduct.map ((sndHom D X).restrictScalars k) (extract p)

/-- Every block inclusion has an actual linear left inverse. -/
theorem extract_embed (p : List Bool) (v : patternTerm k D X N p) :
    extract k D X N p (embed k D X N p v) = v := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b <;>
      dsimp only [patternTerm, embed, extract] at * <;>
      induction v using _oai_tp_inductionOn with
      | tmul a v =>
        change a ⊗ₜ[k] extract k D X N p (embed k D X N p v) = a ⊗ₜ[k] v
        rw [ih]
      | add v w hv hw => simp only [map_add, hv, hw]

/-- Each tensor embeds into its correct count subspace. -/
theorem embed_mem (p : List Bool) (v : patternTerm k D X N p) :
    embed k D X N p v ∈ SquareZero.weight k D X N p.length (count p) := by
  induction p with
  | nil => exact Submodule.subset_span (SquareZero.Word.nil v)
  | cons b p ih =>
    cases b <;>
      dsimp only [patternTerm, embed, extract] at * <;>
      induction v using _oai_tp_inductionOn with
      | tmul a v =>
        first
        | exact SquareZero.base_tmul_mem a (ih v)
        | exact SquareZero.ideal_tmul_mem a (ih v)
      | add v w hv hw =>
        simpa only [map_add] using Submodule.add_mem _ hv hw

/-- Evaluation of the constructed sign operator on genuine pattern tensors. -/
theorem signedProjection_embed (p : List Bool) (v : patternTerm k D X N p) :
    SquareZero.signedProjection k D X N p.length (count p) (embed k D X N p v) =
      (-1 : k)^(inversions p) • embed k D X N p v := by
  induction p with
  | nil => simp [embed, count, inversions, SquareZero.signedProjection]
  | cons b p ih =>
    cases b <;>
      dsimp only [patternTerm, embed, extract] at * <;>
      induction v using _oai_tp_inductionOn with
      | tmul a v =>
        first
        | change SquareZero.signedProjection k D X N (p.length+1) (count p)
            ((inl a : TrivSqZeroExt D X) ⊗ₜ[k] embed k D X N p v) = _
          rw [SquareZero.signedProjection_base, ih, TensorProduct.tmul_smul, smul_smul,
            ← pow_add]
          rfl
        | change SquareZero.signedProjection k D X N (p.length+1) (count p+1)
            ((inr a : TrivSqZeroExt D X) ⊗ₜ[k] embed k D X N p v) = _
          rw [SquareZero.signedProjection_ideal_succ, ih, TensorProduct.tmul_smul]
          rfl
      | add v w hv hw => simp only [map_add, hv, hw, smul_add]

/-- The source block tensor, including the exterior D coefficient. -/
public abbrev blockTerm (r : ℕ) (b : Blocks r) := D ⊗[k] patternTerm k D X N (pattern r b)

public def blockEmbed (r : ℕ) (b : Blocks r) : blockTerm k D X N r b →ₗ[D]
    D ⊗[k] DerivedBar.term k (TrivSqZeroExt D X) N (pattern r b).length :=
  AlgebraTensorModule.lTensor D D (embed k D X N (pattern r b))

public def blockExtract (r : ℕ) (b : Blocks r) :
    D ⊗[k] DerivedBar.term k (TrivSqZeroExt D X) N (pattern r b).length →ₗ[D]
      blockTerm k D X N r b :=
  AlgebraTensorModule.lTensor D D (extract k D X N (pattern r b))

theorem blockExtract_embed (r : ℕ) (b : Blocks r) (v : blockTerm k D X N r b) :
    blockExtract k D X N r b (blockEmbed k D X N r b v) = v := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    change d ⊗ₜ[k] extract k D X N (pattern r b) (embed k D X N (pattern r b) v) = _
    rw [extract_embed]
  | add v w hv hw => simp only [map_add, hv, hw]

/-- Actual block tensors inject, with no D-flatness hypothesis. -/
theorem blockEmbed_injective (r : ℕ) (b : Blocks r) :
    Function.Injective (blockEmbed k D X N r b) :=
  Function.LeftInverse.injective (blockExtract_embed k D X N r b)

theorem blockEmbed_mem (r : ℕ) (b : Blocks r) (v : blockTerm k D X N r b) :
    blockEmbed k D X N r b v ∈
      SquareZero.twoSidedWeight k D X N (pattern r b).length r := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    have h := SquareZero.tensor_weight_mem d (embed_mem k D X N (pattern r b) v)
    simpa only [count_pattern, blockEmbed, AlgebraTensorModule.lTensor_tmul] using h
  | add v w hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw

/-- The D-linear rescaling on each source block is exactly (-1)^(Σⱼ(r-j)iⱼ). -/
theorem sign_on_block (r : ℕ) (b : Blocks r) (v : blockTerm k D X N r b) :
    SquareZero.twoSidedSignedProjection k D X N (pattern r b).length r
      (blockEmbed k D X N r b v) =
        (-1 : k)^(exponent r b) • blockEmbed k D X N r b v := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    change d ⊗ₜ[k] SquareZero.signedProjection k D X N (pattern r b).length r
      (embed k D X N (pattern r b) v) = _
    have h := signedProjection_embed k D X N (pattern r b) v
    rw [count_pattern, inversions_pattern] at h
    rw [h, TensorProduct.tmul_smul]
    rfl
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]
end DerivedBar.Multibar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.PatternTensorCoherence ===
section
namespace OAI
open CategoryTheory TensorProduct
open scoped TensorProduct
noncomputable section
namespace DerivedBar.Multibar
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]

/-- The exterior D action on a literal pattern is the action on its first slot. -/
public instance patternModule : (p : List Bool) → Module D (patternTerm k D X N p)
  | [] => inferInstanceAs (Module D N)
  | false :: p => inferInstanceAs (Module D (D ⊗[k] patternTerm k D X N p))
  | true :: p => inferInstanceAs (Module D (X ⊗[k] patternTerm k D X N p))

public instance patternTower : (p : List Bool) → IsScalarTower k D (patternTerm k D X N p)
  | [] => inferInstanceAs (IsScalarTower k D N)
  | false :: p => inferInstanceAs (IsScalarTower k D (D ⊗[k] patternTerm k D X N p))
  | true :: p => inferInstanceAs (IsScalarTower k D (X ⊗[k] patternTerm k D X N p))

omit [Module D X] [Module Dᵐᵒᵖ X] [SMulCommClass D Dᵐᵒᵖ X]
  [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X] [Module D N] [IsScalarTower k D N] in
/-- Prefixing i D slots is literally the i-fold free bar term. -/
theorem term_pattern (i : ℕ) (p : List Bool) :
    DerivedBar.term k D (patternTerm k D X N p) i =
      patternTerm k D X N (List.replicate i false ++ p) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simpa only [DerivedBar.term, List.replicate_succ, List.cons_append, patternTerm] using
      congrArg (fun V : ModuleCat k => ModuleCat.of k (D ⊗[k] V)) ih

/-- Exterior actions agree as well as the underlying field-tensor modules. -/
public def termPatternIso (i : ℕ) (p : List Bool) :
    ModuleCat.of D (DerivedBar.term k D (patternTerm k D X N p) i) ≅
      ModuleCat.of D (patternTerm k D X N (List.replicate i false ++ p)) := by
  induction i with
  | zero => exact Iso.refl _
  | succ i ih =>
    let e := ih.toLinearEquiv
    exact (AlgebraTensorModule.congr (LinearEquiv.refl D D) (e.restrictScalars k)).toModuleIso

/-- Coherence between canonical categorical scalars and supplied compatible scalars. -/
public def freeBarObjIso (V : Type u) [AddCommGroup V] [Module k V]
    [Module D V] [IsScalarTower k D V] (i : ℕ) :
    ((DerivedBar.barFunctor k D).obj (ModuleCat.of D V)).X i ≅
      ModuleCat.of D (DerivedBar.term k D V (i+1)) := by
  have h := BimoduleTensor.scalarModule_eq k D V
  cases h
  exact Iso.refl _

/-- The same coherence for arbitrary X bimodule coefficients. -/
public def twoSidedBarObjIso (V : Type u) [AddCommGroup V] [Module k V]
    [Module D V] [IsScalarTower k D V] (i : ℕ) :
    ((BimoduleTensor.twoSidedBarFunctor k D X).obj (ModuleCat.of D V)).X i ≅
      ModuleCat.of D (X ⊗[k] DerivedBar.term k D V i) := by
  have h := BimoduleTensor.scalarModule_eq k D V
  cases h
  exact Iso.refl _

/-- Coherence of a free bar term with a literal leading block. -/
public def freeBarPatternIso (i : ℕ) (p : List Bool) :
    ((DerivedBar.barFunctor k D).obj (ModuleCat.of D (patternTerm k D X N p))).X i ≅
      ModuleCat.of D (patternTerm k D X N (List.replicate (i+1) false ++ p)) :=
  freeBarObjIso k D (patternTerm k D X N p) i ≪≫ termPatternIso k D X N (i+1) p

/-- Coherence of a two-sided bar term with its literal X and D slots. -/
public def twoSidedBarPatternIso (i : ℕ) (p : List Bool) :
    ((BimoduleTensor.twoSidedBarFunctor k D X).obj
      (ModuleCat.of D (patternTerm k D X N p))).X i ≅
      ModuleCat.of D (patternTerm k D X N (true :: (List.replicate i false ++ p))) :=
  twoSidedBarObjIso k D X (patternTerm k D X N p) i ≪≫
    (AlgebraTensorModule.congr (LinearEquiv.refl D X)
      ((termPatternIso k D X N i p).toLinearEquiv.restrictScalars k)).toModuleIso
end DerivedBar.Multibar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.RecursiveTotalFlatten ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped DirectSum
noncomputable section
namespace DerivedBar.RecursiveTotal
universe u
variable {D : Type u} [Ring D]

public abbrev Diagonal (n : ℕ) := {p : ℕ × ℕ // p.1+p.2=n}

/-- Every index records every bar length and the final input degree. -/
public def Index : ℕ → ℕ → Type
  | 0, _ => Unit
  | r+1, n => (p : Diagonal n) × Index r p.val.2

public instance indexFinite (r n : ℕ) : Finite (Index r n) := by
  induction r generalizing n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ r ih =>
    have : Finite (Diagonal n) := DerivedBar.finiteTotalDiagonal n
    have (degree : ℕ) : Finite (Index r degree) := ih degree
    exact inferInstanceAs (Finite ((p : Diagonal n) × Index r p.val.2))

local instance (r n : ℕ) : DecidableEq (Index r n) := Classical.decEq _

variable (B : ℕ → ModuleCat.{u} D ⥤ ChainComplex (ModuleCat.{u} D) ℕ)
  [∀ r, (B r).Additive]

public abbrev degreeFunctor (r i : ℕ) : ModuleCat.{u} D ⥤ ModuleCat.{u} D :=
  B r ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i

variable (Z : ChainComplex (ModuleCat.{u} D) ℕ)

public def bicomplex (r : ℕ) (W : ChainComplex (ModuleCat.{u} D) ℕ) :
    HomologicalComplex₂ (ModuleCat.{u} D) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  HomologicalComplex₂.flip (((B r).mapHomologicalComplex (ComplexShape.down ℕ)).obj W)

/-- Successively totalize the given module-to-chain functors. -/
public def iter : ℕ → ChainComplex (ModuleCat.{u} D) ℕ
  | 0 => Z
  | r+1 => (bicomplex B r (iter r)).total (ComplexShape.down ℕ)

/-- Literal nested terms, before any coproducts are taken. -/
public def summand : (r n : ℕ) → Index r n → ModuleCat.{u} D
  | 0, n, _ => Z.X n
  | r+1, _, ⟨p,t⟩ => (degreeFunctor B r p.val.1).obj (summand r p.val.2 t)

/-- Insert a literal nested term into the actual recursive total. -/
public def inclusion : (r n : ℕ) → (t : Index r n) → summand B Z r n t ⟶ (iter B Z r).X n
  | 0, _, _ => 𝟙 _
  | r+1, n, ⟨p,t⟩ =>
    (degreeFunctor B r p.val.1).map (inclusion r p.val.2 t) ≫
      (bicomplex B r (iter B Z r)).ιTotal (ComplexShape.down ℕ) p.val.1 p.val.2 n p.property

/-- A map out of an additive image of the recursive total is specified on all
literal nested terms. Only finite diagonal coproducts are distributed. -/
public def desc : (r : ℕ) → (G : ModuleCat.{u} D ⥤ ModuleCat.{u} D) → [G.Additive] →
    {n : ℕ} → {Y : ModuleCat.{u} D} →
    (∀ t : Index r n, G.obj (summand B Z r n t) ⟶ Y) →
    (G.obj ((iter B Z r).X n) ⟶ Y)
  | 0, _, _, _, _, f => f ()
  | r+1, G, _, _, _, f => totalMapDesc G (bicomplex B r (iter B Z r))
      (fun i q h => desc r (degreeFunctor B r i ⋙ G) (fun t => f ⟨⟨⟨i,q⟩,h⟩,t⟩))

@[simp]
theorem inclusion_desc (r : ℕ) (G : ModuleCat.{u} D ⥤ ModuleCat.{u} D) [G.Additive]
    {n : ℕ} {Y : ModuleCat.{u} D}
    (f : ∀ t : Index r n, G.obj (summand B Z r n t) ⟶ Y) (t : Index r n) :
    G.map (inclusion B Z r n t) ≫ desc B Z r G f = f t := by
  induction r generalizing G n with
  | zero =>
    cases t
    change G.map (𝟙 (Z.X n)) ≫ f () = f ()
    erw [G.map_id, Category.id_comp]
  | succ r ih =>
    rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
    simp only [inclusion, desc]
    erw [Functor.map_comp, Category.assoc, ι_totalMapDesc]
    exact ih (degreeFunctor B r i ⋙ G) _ t

theorem hom_ext (r : ℕ) (G : ModuleCat.{u} D ⥤ ModuleCat.{u} D) [G.Additive]
    {n : ℕ} {Y : ModuleCat.{u} D}
    {f g : G.obj ((iter B Z r).X n) ⟶ Y}
    (h : ∀ t : Index r n, G.map (inclusion B Z r n t) ≫ f =
      G.map (inclusion B Z r n t) ≫ g) : f=g := by
  induction r generalizing G n with
  | zero =>
    have hh := h ()
    change G.map (𝟙 (Z.X n)) ≫ f = G.map (𝟙 (Z.X n)) ≫ g at hh
    erw [G.map_id, Category.id_comp, Category.id_comp] at hh
    exact hh
  | succ r ih =>
    apply totalMap_hom_ext G (bicomplex B r (iter B Z r))
    intro i q hq
    apply ih (degreeFunctor B r i ⋙ G)
    intro t
    have hh := h ⟨⟨⟨i,q⟩,hq⟩,t⟩
    dsimp only [inclusion] at hh
    erw [Functor.map_comp] at hh
    simpa only [Category.assoc, Functor.comp_map] using! hh

/-- Actual degreewise flattening into an ordinary direct sum of nested tensors.
The universal property is proved for the recursive totals, not assumed. -/
public def flattenIso (r n : ℕ) (G : ModuleCat.{u} D ⥤ ModuleCat.{u} D) [G.Additive] :
    G.obj ((iter B Z r).X n) ≅
      ModuleCat.of D (⨁ t : Index r n, G.obj (summand B Z r n t)) where
  hom := desc B Z r G (fun t => ModuleCat.ofHom (DirectSum.lof D (Index r n) (fun t => G.obj (summand B Z r n t)) t))
  inv := ModuleCat.ofHom (DirectSum.toModule D _ _
    (fun t => (G.map (inclusion B Z r n t)).hom))
  hom_inv_id := by
    apply hom_ext B Z r G
    intro t
    rw [← Category.assoc, inclusion_desc, Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      DirectSum.toModule_lof]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro t
    apply LinearMap.ext
    intro v
    have h := congrArg (fun f => f.hom v)
      (inclusion_desc B Z r G
        (fun t => ModuleCat.ofHom (DirectSum.lof D (Index r n) (fun t => G.obj (summand B Z r n t)) t)) t)
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      DirectSum.toModule_lof, ModuleCat.hom_id, LinearMap.id_apply] using h
end DerivedBar.RecursiveTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.RecursiveTotalDifferential ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped DirectSum
noncomputable section
namespace DerivedBar.RecursiveTotal
universe u
variable {D : Type u} [Ring D]
local instance (r n : ℕ) : DecidableEq (Index r n) := Classical.decEq _

section Sums
variable {I : Type} [Finite I] [DecidableEq I] (V : I → ModuleCat.{u} D)
  (G : ModuleCat.{u} D ⥤ ModuleCat.{u} D) [G.Additive]
local instance : Fintype I := Fintype.ofFinite I

/-- Distribution over a finite direct sum, defined by its coproduct property. -/
public def sumDesc {Y : ModuleCat.{u} D} (f : ∀ t, G.obj (V t) ⟶ Y) :
    G.obj (ModuleCat.of D (⨁ t, V t)) ⟶ Y :=
  (isColimitOfPreserves G (ModuleCat.coproductCoconeIsColimit V)).desc
    { pt := Y
      ι := Discrete.natTrans (fun t => f t.as) }

@[simp]
theorem lof_sumDesc {Y : ModuleCat.{u} D} (f : ∀ t, G.obj (V t) ⟶ Y) (t : I) :
    G.map (ModuleCat.ofHom (DirectSum.lof D I (fun t => V t) t)) ≫
      sumDesc V G f = f t :=
  (isColimitOfPreserves G (ModuleCat.coproductCoconeIsColimit V)).fac _ ⟨t⟩

theorem lof_sumDesc_assoc {Y Z : ModuleCat.{u} D} (f : ∀ t, G.obj (V t) ⟶ Y) (t : I)
    (g : Y ⟶ Z) :
    G.map (ModuleCat.ofHom (DirectSum.lof D I (fun t => V t) t)) ≫
      sumDesc V G f ≫ g = f t ≫ g := by
  rw [← Category.assoc, lof_sumDesc]

theorem sum_hom_ext {Y : ModuleCat.{u} D}
    {f g : G.obj (ModuleCat.of D (⨁ t, V t)) ⟶ Y}
    (h : ∀ t, G.map (ModuleCat.ofHom (DirectSum.lof D I (fun t => V t) t)) ≫ f =
      G.map (ModuleCat.ofHom (DirectSum.lof D I (fun t => V t) t)) ≫ g) : f=g := by
  apply (isColimitOfPreserves G (ModuleCat.coproductCoconeIsColimit V)).hom_ext
  rintro ⟨t⟩
  exact h t
end Sums

variable (B : ℕ → ModuleCat.{u} D ⥤ ChainComplex (ModuleCat.{u} D) ℕ)
  [∀ r, (B r).Additive] (Z : ChainComplex (ModuleCat.{u} D) ℕ)

public abbrev flat (r n : ℕ) : ModuleCat.{u} D :=
  ModuleCat.of D (⨁ t : Index r n, summand B Z r n t)

public def lof (r n : ℕ) (t : Index r n) : summand B Z r n t ⟶ flat B Z r n :=
  ModuleCat.ofHom (DirectSum.lof D (Index r n) (fun t => summand B Z r n t) t)

public abbrev assemble (r n : ℕ) : flat B Z r n ⟶ (iter B Z r).X n :=
  (flattenIso B Z r n (𝟭 _)).inv

@[simp]
theorem lof_assemble (r n : ℕ) (t : Index r n) :
    lof B Z r n t ≫ assemble B Z r n = inclusion B Z r n t := by
  apply (cancel_mono (flattenIso B Z r n (𝟭 _)).hom).mp
  change lof B Z r n t ≫ (flattenIso B Z r n (𝟭 _)).inv ≫ _ = _
  rw [Iso.inv_hom_id, Category.comp_id]
  exact (inclusion_desc B Z r (𝟭 _)
    (fun t => ModuleCat.ofHom (DirectSum.lof D (Index r n)
      (fun t => (𝟭 (ModuleCat D)).obj (summand B Z r n t)) t)) t).symm

theorem lof_assemble_assoc (r n : ℕ) (t : Index r n) {Y : ModuleCat.{u} D}
    (g : (iter B Z r).X n ⟶ Y) :
    lof B Z r n t ≫ assemble B Z r n ≫ g = inclusion B Z r n t ≫ g := by
  rw [← Category.assoc, lof_assemble]

/-- The horizontal face in a literal outer block; there is no face at length zero. -/
public def horizontal (r n i q : ℕ) (h : i+q=n+1) (t : Index r q) :
    (degreeFunctor B r i).obj (summand B Z r q t) ⟶ flat B Z (r+1) n :=
  match i with
  | 0 => 0
  | i+1 => ((B r).obj (summand B Z r q t)).d (i+1) i ≫
      lof B Z (r+1) n ⟨⟨⟨i,q⟩,by omega⟩,t⟩

/-- The vertical face applies the already defined inner differential, with
exactly the totalization sign (-1)^i, then distributes the resulting finite sum. -/
public def vertical (r n i q : ℕ) (h : i+q=n+1) (t : Index r q)
    (d : ∀ q, flat B Z r (q+1) ⟶ flat B Z r q) :
    (degreeFunctor B r i).obj (summand B Z r q t) ⟶ flat B Z (r+1) n :=
  match q with
  | 0 => 0
  | q+1 => ((-1 : ℤˣ)^i) •
      ((degreeFunctor B r i).map (lof B Z r (q+1) t ≫ d q) ≫
        sumDesc (summand B Z r q) (degreeFunctor B r i)
          (fun s => lof B Z (r+1) n ⟨⟨⟨i,q⟩,by omega⟩,s⟩))

/-- Independently recursive differential on the flattened direct sum. Its
construction uses only the original functor differentials, finite-sum distribution,
and the previously constructed inner differential, never the total differential. -/
public def differential : (r n : ℕ) → flat B Z r (n+1) ⟶ flat B Z r n
  | 0, n => ModuleCat.ofHom (DirectSum.toModule D _ _
      (fun _ => (Z.d (n+1) n ≫ lof B Z 0 n ()).hom))
  | r+1, n => ModuleCat.ofHom (DirectSum.toModule D _ _
      (fun t => (horizontal B Z r n t.1.val.1 t.1.val.2 t.1.property t.2 +
        vertical B Z r n t.1.val.1 t.1.val.2 t.1.property t.2
          (differential r)).hom))

@[simp]
theorem lof_differential_succ (r n i q : ℕ) (h : i+q=n+1) (t : Index r q) :
    lof B Z (r+1) (n+1) ⟨⟨⟨i,q⟩,h⟩,t⟩ ≫ differential B Z (r+1) n =
      horizontal B Z r n i q h t + vertical B Z r n i q h t (differential B Z r) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  simp only [lof, differential, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.comp_apply]
  erw [DirectSum.toModule_lof]
  rfl

theorem lof_differential_succ_assoc (r n i q : ℕ) (h : i+q=n+1) (t : Index r q)
    {Y : ModuleCat.{u} D} (g : flat B Z (r+1) n ⟶ Y) :
    lof B Z (r+1) (n+1) ⟨⟨⟨i,q⟩,h⟩,t⟩ ≫ differential B Z (r+1) n ≫ g =
      (horizontal B Z r n i q h t + vertical B Z r n i q h t (differential B Z r)) ≫ g := by
  rw [← Category.assoc, lof_differential_succ]; rfl

@[simp]
theorem sumDesc_assemble (r n i q : ℕ) (h : i+q=n) :
    sumDesc (summand B Z r q) (degreeFunctor B r i)
      (fun s => lof B Z (r+1) n ⟨⟨⟨i,q⟩,h⟩,s⟩) ≫ assemble B Z (r+1) n =
    (degreeFunctor B r i).map (assemble B Z r q) ≫
      (bicomplex B r (iter B Z r)).ιTotal (ComplexShape.down ℕ) i q n h := by
  apply sum_hom_ext
  intro t
  erw [lof_sumDesc_assoc, lof_assemble]
  erw [← Category.assoc, ← Functor.map_comp]
  change _ = (degreeFunctor B r i).map (lof B Z r q t ≫ assemble B Z r q) ≫ _
  rw [lof_assemble]
  rfl

/-- The horizontal face agrees with the actual total on every nested tensor. -/
theorem horizontal_assemble (r n i q : ℕ) (h : i+q=n+1) (t : Index r q) :
    horizontal B Z r n i q h t ≫ assemble B Z (r+1) n =
      (degreeFunctor B r i).map (inclusion B Z r q t) ≫
        (bicomplex B r (iter B Z r)).d₁ (ComplexShape.down ℕ) i q n := by
  cases i with
  | zero =>
    erw [horizontal, zero_comp, HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), comp_zero]
    rfl
  | succ i =>
    erw [horizontal, Category.assoc, lof_assemble,
      HomologicalComplex₂.d₁_eq _ _ (by rfl : ((ComplexShape.down ℕ)).Rel (i+1) i) q n (by change i+q=n; omega)]
    change _ = _ ≫ ((1 : ℤˣ) • _)
    erw [one_smul]
    change ((B r).obj (summand B Z r q t)).d (i+1) i ≫
        (degreeFunctor B r i).map (inclusion B Z r q t) ≫ _ =
      (degreeFunctor B r (i+1)).map (inclusion B Z r q t) ≫
        ((B r).obj ((iter B Z r).X q)).d (i+1) i ≫ _
    exact (((B r).map (inclusion B Z r q t)).comm_assoc (i+1) i
      ((bicomplex B r (iter B Z r)).ιTotal (ComplexShape.down ℕ) i q n (by change i+q=n; omega))).symm

/-- The signed vertical face agrees with the actual total whenever the inner
comparison has been proved; the induction below discharges that premise. -/
theorem vertical_assemble (r n i q : ℕ) (h : i+q=n+1) (t : Index r q)
    (ih : ∀ q, differential B Z r q ≫ assemble B Z r q =
      assemble B Z r (q+1) ≫ (iter B Z r).d (q+1) q) :
    vertical B Z r n i q h t (differential B Z r) ≫ assemble B Z (r+1) n =
      (degreeFunctor B r i).map (inclusion B Z r q t) ≫
        (bicomplex B r (iter B Z r)).d₂ (ComplexShape.down ℕ) i q n := by
  cases q with
  | zero =>
    erw [vertical, zero_comp, HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), comp_zero]
    rfl
  | succ q =>
    erw [vertical, HomologicalComplex₂.d₂_eq _ _ i (by rfl : ((ComplexShape.down ℕ)).Rel (q+1) q) n
      (by change i+q=n; omega)]
    change _ = _ ≫ (((-1 : ℤˣ)^i) • _)
    erw [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
      sumDesc_assemble]
    congr 1
    erw [← Category.assoc, ← Functor.map_comp, Category.assoc, ih,
      ← Category.assoc, lof_assemble, Functor.map_comp, Category.assoc]

theorem differential_assemble (r n : ℕ) :
    differential B Z r n ≫ assemble B Z r n =
      assemble B Z r (n+1) ≫ (iter B Z r).d (n+1) n := by
  induction r generalizing n with
  | zero =>
    apply sum_hom_ext (summand B Z 0 (n+1)) (𝟭 _)
    intro t
    cases t
    have hf : lof B Z 0 (n+1) () ≫ differential B Z 0 n =
        Z.d (n+1) n ≫ lof B Z 0 n () := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      simp only [lof, differential, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
        LinearMap.comp_apply]
      erw [DirectSum.toModule_lof]
      rfl
    change lof B Z 0 (n+1) () ≫ _ = lof B Z 0 (n+1) () ≫ _
    erw [← Category.assoc, hf, Category.assoc, lof_assemble, lof_assemble_assoc]
    simp only [inclusion, iter]
    exact Category.comp_id _
  | succ r ih =>
    apply sum_hom_ext (summand B Z (r+1) (n+1)) (𝟭 _)
    rintro ⟨⟨⟨i,q⟩,h⟩,t⟩
    change lof B Z (r+1) (n+1) _ ≫ _ = lof B Z (r+1) (n+1) _ ≫ _
    erw [lof_differential_succ_assoc, add_comp, horizontal_assemble,
      vertical_assemble B Z r n i q h t ih, lof_assemble_assoc]
    simp only [inclusion, iter, HomologicalComplex₂.total_d, comp_add]
    erw [Category.assoc, Category.assoc, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
    rfl

/-- Square-zero is a consequence of the proved differential comparison. -/
theorem differential_sq (r n : ℕ) :
    differential B Z r (n+1) ≫ differential B Z r n = 0 := by
  apply (cancel_mono (assemble B Z r n)).mp
  rw [Category.assoc, differential_assemble, ← Category.assoc,
    differential_assemble, Category.assoc, HomologicalComplex.d_comp_d,
    comp_zero, zero_comp]

/-- The direct sum with its independently recursive signed differential. -/
public def flatComplex (r : ℕ) : ChainComplex (ModuleCat.{u} D) ℕ :=
  ChainComplex.of (flat B Z r) (differential B Z r) (differential_sq B Z r)

/-- An actual chain isomorphism flattening every recursive total, with both
horizontal and signed vertical differential verified on literal summands. -/
public def flattenChainIso (r : ℕ) : flatComplex B Z r ≅ iter B Z r :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (flattenIso B Z r n (𝟭 _)).symm)
    (by
      intro i j hij
      change j+1=i at hij
      subst i
      change assemble B Z r (j+1) ≫ (iter B Z r).d (j+1) j =
        (flatComplex B Z r).d (j+1) j ≫ assemble B Z r j
      simpa only [flatComplex, ChainComplex.of_d] using
        (differential_assemble B Z r j).symm)
end DerivedBar.RecursiveTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.BarAdditive ===
section
namespace OAI
open CategoryTheory TensorProduct
open scoped TensorProduct
noncomputable section
namespace DerivedBar
universe u
variable (k D : Type u) [Field k] [Ring D] [Algebra k D]
variable (V W : Type u) [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]
  [AddCommGroup W] [Module k W] [Module D W] [IsScalarTower k D W]

/-- Each iterated free bar term preserves addition of maps. -/
theorem termMap_add (f g : V →ₗ[D] W) (n : ℕ) :
    termMap k D V W (f+g) n = termMap k D V W f n + termMap k D V W g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply AlgebraTensorModule.ext
    intro d v
    change d ⊗ₜ[k] termMap k D V W (f+g) n v =
      d ⊗ₜ[k] termMap k D V W f n v + d ⊗ₜ[k] termMap k D V W g n v
    rw [ih, LinearMap.add_apply, TensorProduct.tmul_add]

local instance barAdditiveScalarModule (N : ModuleCat.{u} D) : Module k N :=
  BimoduleTensor.scalarModule k D N
local instance barAdditiveScalarTower (N : ModuleCat.{u} D) : IsScalarTower k D N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

public instance barFunctor_additive : (barFunctor k D).Additive where
  map_add := by
    intro V W f g
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    exact termMap_add k D V W f.hom g.hom (n+1)

namespace BimoduleTensor
variable (X : Type u) [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]

public instance twoSidedBarFunctor_additive : (twoSidedBarFunctor k D X).Additive where
  map_add := by
    intro V W f g
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext
    intro x v
    change x ⊗ₜ[k] termMap k D V W (f.hom+g.hom) n v =
      x ⊗ₜ[k] termMap k D V W f.hom n v + x ⊗ₜ[k] termMap k D V W g.hom n v
    rw [termMap_add, LinearMap.add_apply, TensorProduct.tmul_add]
end BimoduleTensor
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.MultibarFlattenDerived ===
section
namespace OAI
open CategoryTheory
noncomputable section
namespace DerivedBar
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]

/-- The actual sequence of two-sided X bars, ending in one leading free D bar. -/
public def leadingBarSequence (r j : ℕ) :
    ModuleCat.{u} D ⥤ ChainComplex (ModuleCat.{u} D) ℕ :=
  if j<r then BimoduleTensor.twoSidedBarFunctor k D X else barFunctor k D

public instance leadingBarSequence_additive (r j : ℕ) :
    (leadingBarSequence k D X r j).Additive := by
  unfold leadingBarSequence
  split <;> infer_instance

variable (Z : ChainComplex (ModuleCat.{u} D) ℕ)

/-- Before the final D bar, the actual recursive complexes agree. -/
theorem leadingBarSequence_prefix (r n : ℕ) (h : n≤r) :
    RecursiveTotal.iter (leadingBarSequence k D X r) Z n = explicitMultibar k D X n Z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n<r := by omega
    simp only [RecursiveTotal.iter, RecursiveTotal.bicomplex, leadingBarSequence,
      if_pos hn, ih (by omega), explicitMultibar,
      BimoduleTensor.explicitBarTotal, BimoduleTensor.twoSidedBarBicomplex]

/-- The final recursive total is precisely the manuscript's leading D bar. -/
theorem leadingBarSequence_total (r : ℕ) :
    RecursiveTotal.iter (leadingBarSequence k D X r) Z (r+1) =
      barTotal k D (explicitMultibar k D X r Z) := by
  simp only [RecursiveTotal.iter, RecursiveTotal.bicomplex, leadingBarSequence,
    lt_self_iff_false, ite_false, leadingBarSequence_prefix k D X Z r r le_rfl,
    barTotal, barBicomplex]

/-- Literal finite direct sums, equipped with the independently recursive bar
faces. No count differential or derived comparison is used in this definition. -/
public def flatLeadingMultibar (r : ℕ) : ChainComplex (ModuleCat.{u} D) ℕ :=
  RecursiveTotal.flatComplex (leadingBarSequence k D X r) Z (r+1)

/-- Chain isomorphism distributing all recursive X and leading-D totals. -/
public def flatLeadingMultibarIso (r : ℕ) : flatLeadingMultibar k D X Z r ≅
    barTotal k D (explicitMultibar k D X r Z) :=
  RecursiveTotal.flattenChainIso (leadingBarSequence k D X r) Z (r+1) ≪≫
    eqToIso (leadingBarSequence_total k D X Z r)

/-- The flattened complex represents actual finite iteration of the constructed
left derived tensor. This uses the previously proved derived universal property. -/
public def derivedIterateFlatIso (r : ℕ) :
    (derivedTensorIterate k D X r).obj ((chainQ D).obj Z) ≅
      (chainQ D).obj (flatLeadingMultibar k D X Z r) :=
  derivedIterateLeadingBarIso k D X Z r ≪≫
    (chainQ D).mapIso (flatLeadingMultibarIso k D X Z r).symm
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.MultibarIndex ===
section
namespace OAI
namespace DerivedBar.Multibar


/-- Add one D slot in block j. Every nonzero block differential starts at such a tuple. -/
public def increment : (r : ℕ) → Blocks r → Fin (r+1) → Blocks r
  | 0, i, _ => Nat.succ i
  | r+1, (i, tail), j =>
      Fin.cases (i+1, tail) (fun j => (i, increment r tail j)) j

/-- Number of D entries strictly before block j, the ordinary totalization offset. -/
public def blockOffset : (r : ℕ) → Blocks r → Fin (r+1) → ℕ
  | 0, _, _ => 0
  | r+1, (i, tail), j => Fin.cases 0 (fun j => i + blockOffset r tail j) j

/-- The degree drops by one under a nonzero face in any block. -/
theorem total_increment (r : ℕ) (b : Blocks r) (j : Fin (r+1)) :
    total r (increment r b j) = total r b + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rcases b with ⟨i, tail⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · change (i+1) + total r tail = i + total r tail + 1
      omega
    · change i + total r (increment r tail j) = i + total r tail + 1
      rw [ih]
      omega

/-- The exponent changes by r-j when a face removes a D slot in block j. -/
theorem exponent_increment (r : ℕ) (b : Blocks r) (j : Fin (r+1)) :
    exponent r (increment r b j) = exponent r b + (r-j.val) := by
  induction r with
  | zero => simp [exponent]
  | succ r ih =>
    rcases b with ⟨i, tail⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · change (r+1) * (i+1) + exponent r tail = (r+1) * i + exponent r tail + (r+1)
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    · change (r+1) * i + exponent r (increment r tail j) =
        (r+1) * i + exponent r tail + ((r+1) - (j.val+1))
      rw [ih]
      omega

/-- Equality of the actual scalar coefficients for each signed block face.
The left side applies the rescaling followed by the shifted multibar sign;
the right side applies the absolute bar sign followed by the target rescaling.
`ell` is the local bar-face number, and the offset `blockOffset` counts earlier D slots. -/
theorem face_sign {k : Type*} [Field k] (r : ℕ) (b : Blocks r)
    (j : Fin (r+1)) (ell : ℕ) :
    (-1 : k)^(exponent r (increment r b j)) *
        (-1 : k)^(r + blockOffset r b j + ell) =
      (-1 : k)^(j.val + blockOffset r b j + ell) * (-1 : k)^(exponent r b) := by
  rw [exponent_increment, ← pow_add, ← pow_add]
  have hj : j.val ≤ r := by omega
  have he : exponent r b + (r-j.val) + (r + blockOffset r b j + ell) =
      j.val + blockOffset r b j + ell + exponent r b + 2*(r-j.val) := by omega
  rw [he, pow_add, pow_mul]
  simp

/-- Raise the first block length. -/
public def leadingBase : (r : ℕ) → Blocks r → Blocks r
  | 0, i => Nat.succ i
  | _+1, (i, tail) => (i+1, tail)

@[simp] theorem pattern_leadingBase (r : ℕ) (b : Blocks r) :
    pattern r (leadingBase r b) = false :: pattern r b := by
  cases r with
  | zero => exact List.replicate_succ
  | succ r => rcases b with ⟨i, tail⟩
              simp [leadingBase, pattern, List.replicate_succ]

/-- Parse any word into its unique consecutive D blocks. -/
public def parse : (p : List Bool) → Blocks (count p)
  | [] => (0 : ℕ)
  | false :: p => leadingBase (count p) (parse p)
  | true :: p => (0, parse p)

/-- Every D/X word has a block-length description, including zero-length blocks. -/
@[simp] theorem pattern_parse (p : List Bool) : pattern (count p) (parse p) = p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b <;> simp [parse, count, pattern, ih]

/-- Block indices of bounded total degree form a finite type. -/
theorem finite_bounded (r m : ℕ) : Finite {b : Blocks r // total r b ≤ m} := by
  induction r with
  | zero =>
    exact Finite.of_injective (fun b => (⟨b.val, Nat.lt_succ_of_le b.property⟩ : Fin (m+1)))
      (fun a b h => Subtype.ext (Fin.mk.inj h))
  | succ r ih =>
    have := ih
    let f : {b : Blocks (r+1) // total (r+1) b ≤ m} →
        Fin (m+1) × {b : Blocks r // total r b ≤ m} := fun b =>
      (⟨b.val.1, by have h := b.property; change b.val.1 + total r b.val.2 ≤ m at h; omega⟩,
       ⟨b.val.2, by have h := b.property; change b.val.1 + total r b.val.2 ≤ m at h; omega⟩)
    apply Finite.of_injective f
    intro a b h
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.mk.inj (congrArg Prod.fst h)
    · exact congrArg Subtype.val (congrArg Prod.snd h)

/-- The fixed-r multibar uses finitely many block tensors in every total degree. -/
theorem finite_degree (r n : ℕ) : Finite {b : Blocks r // r + total r b = n} := by
  have := finite_bounded r n
  exact Finite.of_injective
    (fun b : {b : Blocks r // r + total r b = n} =>
      (⟨b.val, by have h := b.property; omega⟩ : {b : Blocks r // total r b ≤ n}))
    (fun a b h => Subtype.ext (congrArg (fun x : {b : Blocks r // total r b ≤ n} => x.val) h))
end DerivedBar.Multibar

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.MultibarDecomposition ===
section
namespace OAI
open scoped TensorProduct DirectSum
open TensorProduct TrivSqZeroExt
noncomputable section

namespace DerivedBar.Multibar.Indexed
universe u

/-- A D/X pattern with length and X-count in its type, avoiding any degree casts. -/
public inductive Shape : ℕ → ℕ → Type
  | nil : Shape 0 0
  | base {n r : ℕ} : Shape n r → Shape (n+1) r
  | ideal {n r : ℕ} : Shape n r → Shape (n+1) (r+1)

local instance (n r : ℕ) : DecidableEq (Shape n r) := Classical.decEq _

public def toList : {n r : ℕ} → Shape n r → List Bool
  | _, _, .nil => []
  | _, _, .base p => false :: toList p
  | _, _, .ideal p => true :: toList p

@[simp] theorem length_toList {n r : ℕ} (p : Shape n r) : (toList p).length = n := by
  induction p <;> simp_all [toList]

@[simp] theorem count_toList {n r : ℕ} (p : Shape n r) : count (toList p) = r := by
  induction p <;> simp_all [toList, count]

variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]

public abbrev tensor : {n r : ℕ} → Shape n r → ModuleCat k
  | _, _, .nil => ModuleCat.of k N
  | _, _, .base p => ModuleCat.of k (D ⊗[k] tensor p)
  | _, _, .ideal p => ModuleCat.of k (X ⊗[k] tensor p)

public def inclusion : {n r : ℕ} → (p : Shape n r) →
    tensor k D X N p →ₗ[k] DerivedBar.term k (TrivSqZeroExt D X) N n
  | _, _, .nil => LinearMap.id
  | _, _, .base p => TensorProduct.map (inlAlgHom k D X).toLinearMap (inclusion p)
  | _, _, .ideal p => TensorProduct.map ((inrHom D X).restrictScalars k) (inclusion p)

public def retraction : {n r : ℕ} → (p : Shape n r) →
    DerivedBar.term k (TrivSqZeroExt D X) N n →ₗ[k] tensor k D X N p
  | _, _, .nil => LinearMap.id
  | _, _, .base p => TensorProduct.map (fstHom k D X).toLinearMap (retraction p)
  | _, _, .ideal p => TensorProduct.map ((sndHom D X).restrictScalars k) (retraction p)

theorem retraction_inclusion {n r : ℕ} (p : Shape n r) (v : tensor k D X N p) :
    retraction k D X N p (inclusion k D X N p v) = v := by
  induction p with
  | nil => rfl
  | base p ih =>
    induction v using _oai_tp_inductionOn with
    | tmul d v =>
      change d ⊗ₜ[k] retraction k D X N p (inclusion k D X N p v) = _
      rw [ih]
    | add v w hv hw => simp only [map_add, hv, hw]
  | ideal p ih =>
    induction v using _oai_tp_inductionOn with
    | tmul x v =>
      change x ⊗ₜ[k] retraction k D X N p (inclusion k D X N p v) = _
      rw [ih]
    | add v w hv hw => simp only [map_add, hv, hw]

/-- Distinct patterns are separated by slotwise projections, including non-flat bimodules. -/
theorem retraction_other {n r : ℕ} (p q : Shape n r) (hpq : p ≠ q)
    (v : tensor k D X N q) : retraction k D X N p (inclusion k D X N q v) = 0 := by
  induction p with
  | nil => cases q; exact (hpq rfl).elim
  | base p ih =>
    cases q with
    | base q =>
      have h : p ≠ q := fun h => hpq (congrArg Shape.base h)
      induction v using _oai_tp_inductionOn with
      | tmul d v =>
        change d ⊗ₜ[k] retraction k D X N p (inclusion k D X N q v) = 0
        rw [ih q h, TensorProduct.tmul_zero]
      | add v w hv hw => simp only [map_add, hv, hw, add_zero]
    | ideal q =>
      induction v using _oai_tp_inductionOn with
      | tmul x v => exact TensorProduct.zero_tmul _ _
      | add v w hv hw => simp only [map_add, hv, hw, add_zero]
  | ideal p ih =>
    cases q with
    | base q =>
      induction v using _oai_tp_inductionOn with
      | tmul d v => exact TensorProduct.zero_tmul _ _
      | add v w hv hw => simp only [map_add, hv, hw, add_zero]
    | ideal q =>
      have h : p ≠ q := fun h => hpq (congrArg Shape.ideal h)
      induction v using _oai_tp_inductionOn with
      | tmul x v =>
        change x ⊗ₜ[k] retraction k D X N p (inclusion k D X N q v) = 0
        rw [ih q h, TensorProduct.tmul_zero]
      | add v w hv hw => simp only [map_add, hv, hw, add_zero]

theorem inclusion_mem {n r : ℕ} (p : Shape n r) (v : tensor k D X N p) :
    inclusion k D X N p v ∈ SquareZero.weight k D X N n r := by
  induction p with
  | nil => exact Submodule.subset_span (SquareZero.Word.nil v)
  | base p ih =>
    induction v using _oai_tp_inductionOn with
    | tmul d v => exact SquareZero.base_tmul_mem d (ih v)
    | add v w hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw
  | ideal p ih =>
    induction v using _oai_tp_inductionOn with
    | tmul x v => exact SquareZero.ideal_tmul_mem x (ih v)
    | add v w hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw

/-- Every homogeneous word is an actual tensor in one of the prescribed blocks. -/
theorem word_inclusion {n r : ℕ} {z : DerivedBar.term k (TrivSqZeroExt D X) N n}
    (hz : SquareZero.Word k D X N n r z) :
    ∃ (p : Shape n r) (v : tensor k D X N p), inclusion k D X N p v = z := by
  induction hz with
  | nil v => exact ⟨.nil, v, rfl⟩
  | base d h ih =>
    obtain ⟨p, v, hv⟩ := ih
    exact ⟨.base p, d ⊗ₜ[k] v, by change (inl d : TrivSqZeroExt D X) ⊗ₜ[k] _ = _; rw [hv]⟩
  | ideal x h ih =>
    obtain ⟨p, v, hv⟩ := ih
    exact ⟨.ideal p, x ⊗ₜ[k] v, by change (inr x : TrivSqZeroExt D X) ⊗ₜ[k] _ = _; rw [hv]⟩

public abbrev outerTensor {n r : ℕ} (p : Shape n r) := D ⊗[k] tensor k D X N p

public def outerInclusion {n r : ℕ} (p : Shape n r) : outerTensor k D X N p →ₗ[D]
    D ⊗[k] DerivedBar.term k (TrivSqZeroExt D X) N n :=
  AlgebraTensorModule.lTensor D D (inclusion k D X N p)

public def outerRetraction {n r : ℕ} (p : Shape n r) :
    D ⊗[k] DerivedBar.term k (TrivSqZeroExt D X) N n →ₗ[D] outerTensor k D X N p :=
  AlgebraTensorModule.lTensor D D (retraction k D X N p)

theorem outerRetraction_inclusion {n r : ℕ} (p : Shape n r) (v : outerTensor k D X N p) :
    outerRetraction k D X N p (outerInclusion k D X N p v) = v := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    change d ⊗ₜ[k] retraction k D X N p (inclusion k D X N p v) = _
    rw [retraction_inclusion]
  | add v w hv hw => simp only [map_add, hv, hw]

theorem outerRetraction_other {n r : ℕ} (p q : Shape n r) (hpq : p ≠ q)
    (v : outerTensor k D X N q) :
    outerRetraction k D X N p (outerInclusion k D X N q v) = 0 := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    change d ⊗ₜ[k] retraction k D X N p (inclusion k D X N q v) = 0
    rw [retraction_other k D X N p q hpq, TensorProduct.tmul_zero]
  | add v w hv hw => simp only [map_add, hv, hw, add_zero]

theorem outerInclusion_mem {n r : ℕ} (p : Shape n r) (v : outerTensor k D X N p) :
    outerInclusion k D X N p v ∈ SquareZero.twoSidedWeight k D X N n r := by
  induction v using _oai_tp_inductionOn with
  | tmul d v => exact SquareZero.tensor_weight_mem d (inclusion_mem k D X N p v)
  | add v w hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw

/-- The actual sum of all tensor-block inclusions in count r and degree n. -/
public def assemble (n r : ℕ) : (⨁ p : Shape n r, outerTensor k D X N p) →ₗ[D]
    SquareZero.twoSidedWeight k D X N n r :=
  DirectSum.toModule D (Shape n r) _ (fun p =>
    (outerInclusion k D X N p).codRestrict _ (outerInclusion_mem k D X N p))

/-- Surjectivity is proved from the original homogeneous-word spanning definition. -/
theorem assemble_surjective (n r : ℕ) : Function.Surjective (assemble k D X N n r) := by
  let S := LinearMap.range (assemble k D X N n r)
  have hle : SquareZero.twoSidedWeight k D X N n r ≤
      S.map (SquareZero.twoSidedWeight k D X N n r).subtype := by
    apply Submodule.span_le.mpr
    rintro z ⟨d, v, hv, rfl⟩
    obtain ⟨p, w, hw⟩ := word_inclusion k D X N hv
    refine ⟨assemble k D X N n r (DirectSum.lof D _ _ p (d ⊗ₜ[k] w)), ⟨_, rfl⟩, ?_⟩
    simp only [assemble, DirectSum.toModule_lof, LinearMap.codRestrict_apply,
      Submodule.subtype_apply]
    change d ⊗ₜ[k] inclusion k D X N p w = d ⊗ₜ[k] v
    rw [hw]
  intro v
  obtain ⟨w, ⟨z, hz⟩, hw⟩ := hle v.property
  refine ⟨z, ?_⟩
  apply Subtype.ext
  rw [hz]
  exact hw

/-- Projection onto an actual block after summation recovers the direct-sum component. -/
theorem outerRetraction_assemble (n r : ℕ) (p : Shape n r)
    (z : ⨁ p : Shape n r, outerTensor k D X N p) :
    outerRetraction k D X N p (assemble k D X N n r z) = z p := by
  have h : (outerRetraction k D X N p).comp
      ((SquareZero.twoSidedWeight k D X N n r).subtype.comp (assemble k D X N n r)) =
      DirectSum.component D (Shape n r) (outerTensor k D X N) p := by
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro v
    by_cases hpq : p = q
    · subst q
      simpa only [LinearMap.comp_apply, assemble, DirectSum.toModule_lof,
        LinearMap.codRestrict_apply, Submodule.subtype_apply,
        DirectSum.component.lof_self] using
          outerRetraction_inclusion k D X N p v
    · simpa only [LinearMap.comp_apply, assemble, DirectSum.toModule_lof,
        LinearMap.codRestrict_apply, Submodule.subtype_apply,
        DirectSum.component.of, Ne.symm hpq, dif_neg, dite_false] using
          outerRetraction_other k D X N p q hpq v
  exact LinearMap.congr_fun h z

/-- The block direct sum is linearly isomorphic to the entire actual count submodule. -/
public def decomposition (n r : ℕ) : (⨁ p : Shape n r, outerTensor k D X N p) ≃ₗ[D]
    SquareZero.twoSidedWeight k D X N n r :=
  LinearEquiv.ofBijective (assemble k D X N n r)
    ⟨by
      intro z w h
      apply DFinsupp.ext
      intro p
      rw [← outerRetraction_assemble k D X N n r p z,
        ← outerRetraction_assemble k D X N n r p w, h],
     assemble_surjective k D X N n r⟩
end DerivedBar.Multibar.Indexed

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.SignedBlockModel ===
section
namespace OAI
open scoped TensorProduct DirectSum
open TensorProduct TrivSqZeroExt CategoryTheory
noncomputable section

namespace DerivedBar.Multibar.Indexed
universe u

/-- The degree-indexed shapes faithfully record their D/X words. -/
theorem toList_injective {n r : ℕ} : Function.Injective (@toList n r) := by
  intro p
  induction p with
  | nil => intro q h; cases q; rfl
  | base p ih =>
    intro q h
    cases q with
    | base q => exact congrArg Shape.base (ih (List.cons.inj h).2)
    | ideal q => exact Bool.noConfusion (List.cons.inj h).1
  | ideal p ih =>
    intro q h
    cases q with
    | base q => exact Bool.noConfusion (List.cons.inj h).1
    | ideal q => exact congrArg Shape.ideal (ih (List.cons.inj h).2)

/-- The block direct sum is finite in every degree, without any completion. -/
public instance shape_finite (n r : ℕ) : Finite (Shape n r) :=
  @Finite.of_injective (Shape n r) (List.Vector Bool n) _ (fun p => (⟨toList p, length_toList p⟩ : List.Vector Bool n))
    (fun _ _ h => toList_injective (congrArg Subtype.val h))

variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]

omit [Module D X] [Module Dᵐᵒᵖ X] [SMulCommClass D Dᵐᵒᵖ X]
  [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X] in
/-- The indexed tensor is exactly the earlier literal D/X pattern tensor. -/
theorem tensor_toList {n r : ℕ} (p : Shape n r) :
    tensor k D X N p = patternTerm k D X N (toList p) := by
  induction p with
  | nil => rfl
  | base p ih => exact congrArg (fun V : ModuleCat k => ModuleCat.of k (D ⊗[k] V)) ih
  | ideal p ih => exact congrArg (fun V : ModuleCat k => ModuleCat.of k (X ⊗[k] V)) ih

/-- The sign involution acts by the prescribed inversion count on each tensor summand. -/
theorem inclusion_sign {n r : ℕ} (p : Shape n r) (v : tensor k D X N p) :
    SquareZero.signedProjection k D X N n r (inclusion k D X N p v) =
      (-1 : k)^(inversions (toList p)) • inclusion k D X N p v := by
  induction p with
  | nil => simp only [inclusion, toList, inversions, pow_zero, one_smul,
      SquareZero.signedProjection, LinearMap.id_apply]
  | @base n r p ih =>
    induction v using _oai_tp_inductionOn with
    | tmul d v =>
      change SquareZero.signedProjection k D X N (n+1) r
        ((inl d : TrivSqZeroExt D X) ⊗ₜ[k] inclusion k D X N p v) = _
      rw [SquareZero.signedProjection_base, ih, TensorProduct.tmul_smul, smul_smul,
        ← pow_add]
      simp only [toList, inversions, count_toList]
      rfl
    | add v w hv hw => simp only [map_add, hv, hw, smul_add]
  | @ideal n r p ih =>
    induction v using _oai_tp_inductionOn with
    | tmul x v =>
      change SquareZero.signedProjection k D X N (n+1) (r+1)
        ((inr x : TrivSqZeroExt D X) ⊗ₜ[k] inclusion k D X N p v) = _
      rw [SquareZero.signedProjection_ideal_succ, ih, TensorProduct.tmul_smul]
      rfl
    | add v w hv hw => simp only [map_add, hv, hw, smul_add]

theorem outerInclusion_sign {n r : ℕ} (p : Shape n r) (v : outerTensor k D X N p) :
    SquareZero.twoSidedSignedProjection k D X N n r (outerInclusion k D X N p v) =
      (-1 : k)^(inversions (toList p)) • outerInclusion k D X N p v := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    change d ⊗ₜ[k] SquareZero.signedProjection k D X N n r (inclusion k D X N p v) = _
    rw [inclusion_sign, TensorProduct.tmul_smul]
    rfl
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]

/-- Summation of genuine tensor blocks followed by the source's sign rescaling. -/
public def signedAssembly (n r : ℕ) : (⨁ p : Shape n r, outerTensor k D X N p) ≃ₗ[D]
    SquareZero.twoSidedWeight k D X N n r :=
  (decomposition k D X N n r).trans (SquareZero.signEquiv k D X N n r)

variable [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]
variable (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = 0)

/-- Transport of the actual count differential to signed tensor blocks. -/
public def blockDifferential (n r : ℕ) :
    (⨁ p : Shape (n+1) r, outerTensor k D X N p) →ₗ[D]
      (⨁ p : Shape n r, outerTensor k D X N p) :=
  (signedAssembly k D X N n r).symm.toLinearMap.comp
    (((SquareZero.twoSidedWeightComplex k D X N hN r).d (n+1) n).hom.comp
      (signedAssembly k D X N (n+1) r).toLinearMap)

theorem blockDifferential_sq (n r : ℕ) :
    (blockDifferential k D X N hN n r).comp (blockDifferential k D X N hN (n+1) r) = 0 := by
  apply LinearMap.ext
  intro z
  change (signedAssembly k D X N n r).symm
    (((SquareZero.twoSidedWeightComplex k D X N hN r).d (n+1) n).hom
      (signedAssembly k D X N (n+1) r
        ((signedAssembly k D X N (n+1) r).symm
          (((SquareZero.twoSidedWeightComplex k D X N hN r).d (n+1+1) (n+1)).hom
            (signedAssembly k D X N (n+1+1) r z))))) = 0
  erw [LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    ((SquareZero.twoSidedWeightComplex k D X N hN r).d_comp_d (n+1+1) (n+1) n))
      (signedAssembly k D X N (n+1+1) r z)
  change ((SquareZero.twoSidedWeightComplex k D X N hN r).d (n+1) n).hom
    (((SquareZero.twoSidedWeightComplex k D X N hN r).d (n+1+1) (n+1)).hom
      (signedAssembly k D X N (n+1+1) r z)) = 0 at h
  change (signedAssembly k D X N n r).symm _ = 0
  exact (congrArg (signedAssembly k D X N n r).symm h).trans
    (map_zero (signedAssembly k D X N n r).symm)

/-- Signed block chain model, still indexed by the full homological degree r+Σiⱼ. -/
public def signedBlockComplex (r : ℕ) : ChainComplex (ModuleCat D) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of D (⨁ p : Shape n r, outerTensor k D X N p))
    (fun n => ModuleCat.ofHom (blockDifferential k D X N hN n r))
    (fun n => ModuleCat.hom_ext (blockDifferential_sq k D X N hN n r))

/-- Chain isomorphism between the signed block model and the preserved count subcomplex. -/
public def signedBlockIso (r : ℕ) : signedBlockComplex k D X N hN r ≅
    SquareZero.twoSidedWeightComplex k D X N hN r :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (signedAssembly k D X N n r).toModuleIso)
    (by
      intro i j hij
      change j+1 = i at hij
      subst i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      simp only [LinearEquiv.toModuleIso_hom, signedBlockComplex, ChainComplex.of_d]
      change ((SquareZero.twoSidedWeightComplex k D X N hN r).d (j+1) j).hom
          (signedAssembly k D X N (j+1) r v) =
        signedAssembly k D X N j r (blockDifferential k D X N hN j r v)
      exact (LinearEquiv.apply_symm_apply (signedAssembly k D X N j r) _).symm)
end DerivedBar.Multibar.Indexed

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.BlockIndexEquiv ===
section
namespace OAI
noncomputable section
namespace DerivedBar.Multibar

/-- The first X uniquely determines the length of the preceding D block. -/
theorem base_run_injective (i j : ℕ) (p q : List Bool)
    (h : List.replicate i false ++ true :: p = List.replicate j false ++ true :: q) :
    i=j ∧ p=q := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j => simp [List.replicate_succ] at h
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ] at h
    | succ j =>
      have ht : List.replicate i false ++ true :: p = List.replicate j false ++ true :: q := by
        simpa only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] using h
      obtain ⟨hij,hpq⟩ := ih j ht
      exact ⟨congrArg Nat.succ hij,hpq⟩

/-- Consecutive block lengths have a unique literal D/X word. -/
theorem pattern_injective (r : ℕ) : Function.Injective (pattern r) := by
  induction r with
  | zero =>
    intro i j h
    change List.replicate i false = List.replicate j false at h
    exact List.length_replicate.symm.trans ((congrArg List.length h).trans List.length_replicate)
  | succ r ih =>
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    obtain ⟨hij,hpq⟩ := base_run_injective i j (pattern r p) (pattern r q) h
    exact Prod.ext hij (ih hpq)

/-- Parse a word of a specified count without changing its block data. -/
public def parseOfCount (r : ℕ) (p : List Bool) (h : count p=r) : Blocks r := h ▸ parse p

@[simp] theorem pattern_parseOfCount (r : ℕ) (p : List Bool) (h : count p=r) :
    pattern r (parseOfCount r p h) = p := by
  subst r
  exact pattern_parse p

@[simp] theorem parseOfCount_pattern (r : ℕ) (b : Blocks r) :
    parseOfCount r (pattern r b) (count_pattern r b) = b := by
  apply pattern_injective r
  simp

namespace Indexed

public def shapeOfList : (p : List Bool) → Shape p.length (count p)
  | [] => .nil
  | false :: p => .base (shapeOfList p)
  | true :: p => .ideal (shapeOfList p)

@[simp] theorem toList_shapeOfList (p : List Bool) : toList (shapeOfList p) = p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b with
    | false => exact congrArg (false :: ·) ih
    | true => exact congrArg (true :: ·) ih

public def castShape {n m r s : ℕ} (hn : n=m) (hr : r=s) (p : Shape n r) : Shape m s := hn ▸ hr ▸ p

@[simp] theorem toList_castShape {n m r s : ℕ} (hn : n=m) (hr : r=s) (p : Shape n r) :
    toList (castShape hn hr p) = toList p := by
  subst m s
  rfl

/-- Construct the degree-indexed tensor shape of a tuple of block lengths. -/
public def shapeOfBlocks (r : ℕ) (b : Blocks r) : Shape (r+total r b) r :=
  castShape (length_pattern r b) (count_pattern r b) (shapeOfList (pattern r b))

@[simp] theorem toList_shapeOfBlocks (r : ℕ) (b : Blocks r) :
    toList (shapeOfBlocks r b) = pattern r b := by
  simp [shapeOfBlocks]

public def blocksOfShape {n r : ℕ} (p : Shape n r) : Blocks r :=
  parseOfCount r (toList p) (count_toList p)

@[simp] theorem pattern_blocksOfShape {n r : ℕ} (p : Shape n r) :
    pattern r (blocksOfShape p) = toList p := by simp [blocksOfShape]

theorem total_blocksOfShape {n r : ℕ} (p : Shape n r) : r+total r (blocksOfShape p)=n := by
  have h := length_pattern r (blocksOfShape p)
  rw [pattern_blocksOfShape, length_toList] at h
  exact h.symm

/-- Reindex the finite block-length diagonal by the existing tensor shapes.
The shift by r occurs in the degree, not in a hidden tensor-power replacement. -/
public def blockDegreeEquiv (r m : ℕ) : {b : Blocks r // total r b=m} ≃ Shape (r+m) r where
  toFun b := castShape (congrArg (r+·) b.property) rfl (shapeOfBlocks r b.val)
  invFun p := ⟨blocksOfShape p, by have := total_blocksOfShape p; omega⟩
  left_inv b := by
    apply Subtype.ext
    apply pattern_injective r
    simp
  right_inv p := by
    apply toList_injective
    simp
end Indexed
end DerivedBar.Multibar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.RecursiveBlockIndex ===
section
namespace OAI
noncomputable section
namespace DerivedBar.RecursiveTotal
open DerivedBar.Multibar

/-- Recursive total diagonals record exactly r+1 block lengths; the final
input degree is the last block length. -/
public def blocks (r : ℕ) : {n : ℕ} → Index r n → Blocks r := by
  induction r with
  | zero => exact fun {n} _ => n
  | succ r ih => exact fun ⟨p,t⟩ => (p.val.1, ih t)

@[simp] theorem total_blocks (r n : ℕ) (t : Index r n) :
    total r (blocks r t) = n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
    change i + total r (blocks r t) = n
    rw [ih, h]

/-- Recover the successive diagonal choices from the literal block lengths. -/
public def indexOfBlocks : (r : ℕ) → (b : Blocks r) → Index r (total r b)
  | 0, _ => ()
  | r+1, (i,b) => ⟨⟨⟨i,total r b⟩,rfl⟩,indexOfBlocks r b⟩

public def castIndex {r n m : ℕ} (h : n=m) (t : Index r n) : Index r m := h ▸ t

@[simp] theorem blocks_castIndex {r n m : ℕ} (h : n=m) (t : Index r n) :
    blocks r (castIndex h t) = blocks r t := by subst m; rfl

@[simp] theorem blocks_indexOfBlocks (r : ℕ) (b : Blocks r) :
    blocks r (indexOfBlocks r b) = b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rcases b with ⟨i,b⟩
    change (i, blocks r (indexOfBlocks r b)) = (i,b)
    rw [ih]

theorem blocks_injective (r n : ℕ) : Function.Injective (@blocks r n) := by
  induction r generalizing n with
  | zero => intro t s _; cases t; cases s; rfl
  | succ r ih =>
    rintro ⟨⟨⟨i,q⟩,h⟩,t⟩ ⟨⟨⟨j,p⟩,g⟩,s⟩ e
    change (i,blocks r t) = (j,blocks r s) at e
    have hi := congrArg Prod.fst e
    dsimp at hi
    subst j
    have hq : q=p := by omega
    subst p
    have ht := ih q (congrArg Prod.snd e)
    subst s
    rfl

/-- Actual equivalence used to flatten the recursively nested finite diagonals. -/
public def blockIndexEquiv (r n : ℕ) : Index r n ≃ {b : Blocks r // total r b=n} where
  toFun t := ⟨blocks r t,total_blocks r n t⟩
  invFun b := castIndex b.property (indexOfBlocks r b.val)
  left_inv t := by apply blocks_injective r n; simp
  right_inv b := by apply Subtype.ext; simp

/-- The recursive total index is exactly the manuscript's full-degree D/X shape. -/
public def shapeIndexEquiv (r n : ℕ) : Index r n ≃ Multibar.Indexed.Shape (r+n) r :=
  (blockIndexEquiv r n).trans (Multibar.Indexed.blockDegreeEquiv r n)
end DerivedBar.RecursiveTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.LiteralMultibarCoordinates ===
section
namespace OAI
open CategoryTheory TensorProduct
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.RecursiveTotal
open DerivedBar.Multibar
universe u

/-- The final input degree, separated from all bar lengths. -/
public def inputDegree : (r : ℕ) → {n : ℕ} → Index r n → ℕ
  | 0, n, _ => n
  | r+1, _, ⟨_,t⟩ => inputDegree r t

/-- The literal slots from the X bars, ordered outside to inside. -/
public def innerPattern : (r : ℕ) → {n : ℕ} → Index r n → List Bool
  | 0, _, _ => []
  | r+1, _, ⟨p,t⟩ => true :: (List.replicate p.val.1 false ++ innerPattern r t)

@[simp] theorem count_innerPattern (r n : ℕ) (t : Index r n) :
    count (innerPattern r t) = r := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
    simp [innerPattern, count, ih]

theorem length_innerPattern (r n : ℕ) (t : Index r n) :
    (innerPattern r t).length + inputDegree r t = r+n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
    have ht := ih q t
    simp only [innerPattern, inputDegree, List.length_cons, List.length_append,
      List.length_replicate]
    omega

/-- Leading internal D slots; the exterior D coefficient is kept separate. -/
public def leadingPattern (r n : ℕ) (t : Index (r+1) n) : List Bool :=
  List.replicate t.1.val.1 false ++ innerPattern r t.2

@[simp] theorem count_leadingPattern (r n : ℕ) (t : Index (r+1) n) :
    count (leadingPattern r n t) = r := by
  simp [leadingPattern]

theorem length_leadingPattern (r n : ℕ) (t : Index (r+1) n) :
    (leadingPattern r n t).length + inputDegree (r+1) t = r+n := by
  rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
  have ht := length_innerPattern r q t
  simp only [leadingPattern, inputDegree, List.length_append, List.length_replicate]
  omega

variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (N : ModuleCat.{u} D) : Module k N := BimoduleTensor.scalarModule k D N
local instance (N : ModuleCat.{u} D) : IsScalarTower k D N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (Z : ChainComplex (ModuleCat.{u} D) ℕ)

/-- Every inner summand is isomorphic, D-linearly, to its literal field tensor. -/
public def innerSummandIso : (r n : ℕ) → (t : Index r n) →
    summand (fun _ => (BimoduleTensor.twoSidedBarFunctor k D X)) Z r n t ≅
      ModuleCat.of D (patternTerm k D X (Z.X (inputDegree r t)) (innerPattern r t))
  | 0, _, _ => Iso.refl _
  | r+1, _, ⟨p,t⟩ =>
    ((BimoduleTensor.twoSidedBarFunctor k D X) ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) p.val.1).mapIso (innerSummandIso r p.val.2 t) ≪≫
      twoSidedBarPatternIso k D X (Z.X (inputDegree r t)) p.val.1 (innerPattern r t)

/-- The prefix of the leading sequence is exactly the sequence of X bars,
also at the literal summand level. -/
theorem leadingSummand_prefix (r m n : ℕ) (h : m≤r) (t : Index m n) :
    summand (leadingBarSequence k D X r) Z m n t = summand (fun _ => (BimoduleTensor.twoSidedBarFunctor k D X)) Z m n t := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rcases t with ⟨⟨⟨i,q⟩,hq⟩,t⟩
    change (degreeFunctor (leadingBarSequence k D X r) m i).obj _ = _
    simp only [degreeFunctor, leadingBarSequence, if_pos (show m<r by omega),
      Functor.comp_obj, summand, ih q (by omega) t]

/-- The source tensor D ⊗ D^i₀ ⊗ X ⊗ ... ⊗ D^iᵣ ⊗ Z^q,
with every field scalar action and every exterior D action checked. -/
public def leadingSummandIso (r n : ℕ) (t : Index (r+1) n) :
    summand (leadingBarSequence k D X r) Z (r+1) n t ≅
      ModuleCat.of D (D ⊗[k]
        patternTerm k D X (Z.X (inputDegree (r+1) t)) (leadingPattern r n t)) := by
  rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
  simp only [summand, degreeFunctor, leadingBarSequence, lt_self_iff_false, ite_false]
  change ((barFunctor k D ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).obj
      (summand (leadingBarSequence k D X r) Z r q t)) ≅ _
  exact (barFunctor k D ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).mapIso
      (eqToIso (leadingSummand_prefix k D X Z r r q le_rfl t) ≪≫
        innerSummandIso k D X Z r q t) ≪≫
    freeBarPatternIso k D X (Z.X (inputDegree r t)) i (innerPattern r t)
end DerivedBar.RecursiveTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.ModuleBlockIndex ===
section
namespace OAI
noncomputable section
namespace DerivedBar.RecursiveTotal
open DerivedBar.Multibar

/-- Remove the zero input degree from the list of bar lengths. -/
public def moduleBlocks : (r : ℕ) → {n : ℕ} → (t : Index (r+1) n) → Blocks r
  | 0, _, ⟨p,_⟩ => p.val.1
  | r+1, _, ⟨p,t⟩ => (p.val.1, moduleBlocks r t)

theorem total_moduleBlocks (r n : ℕ) (t : Index (r+1) n) :
    total r (moduleBlocks r t) + inputDegree (r+1) t = n := by
  induction r generalizing n with
  | zero => rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩; exact h
  | succ r ih =>
    rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
    have ht := ih q t
    change i + total r (moduleBlocks r t) + inputDegree (r+1) t = n
    omega

theorem pattern_moduleBlocks (r n : ℕ) (t : Index (r+1) n) :
    pattern r (moduleBlocks r t) = leadingPattern r n t := by
  induction r generalizing n with
  | zero =>
    rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
    simp [moduleBlocks, pattern, leadingPattern, innerPattern]
  | succ r ih =>
    rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
    change List.replicate i false ++ true :: pattern r (moduleBlocks r t) = _
    rw [ih q t]
    rfl

/-- The recursive total index attached to a block tuple, with input degree zero. -/
public def moduleIndex : (r : ℕ) → (b : Blocks r) → Index (r+1) (total r b)
  | 0, i => ⟨⟨⟨i,0⟩,by exact Nat.add_zero i⟩,()⟩
  | r+1, (i,b) => ⟨⟨⟨i,total r b⟩,rfl⟩,moduleIndex r b⟩

@[simp] theorem inputDegree_moduleIndex (r : ℕ) (b : Blocks r) :
    inputDegree (r+1) (moduleIndex r b) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rcases b with ⟨i,b⟩; exact ih b

@[simp] theorem moduleBlocks_moduleIndex (r : ℕ) (b : Blocks r) :
    moduleBlocks r (moduleIndex r b) = b := by
  induction r with
  | zero => rfl
  | succ r ih => rcases b with ⟨i,b⟩; change (i,moduleBlocks r (moduleIndex r b)) = _; rw [ih]

@[simp] theorem inputDegree_castIndex {r n m : ℕ} (h : n=m) (t : Index r n) :
    inputDegree r (castIndex h t) = inputDegree r t := by subst m; rfl

@[simp] theorem moduleBlocks_castIndex {r n m : ℕ} (h : n=m) (t : Index (r+1) n) :
    moduleBlocks r (castIndex h t) = moduleBlocks r t := by subst m; rfl

/-- All indices are recovered from the blocks and input degree; no quotient of
block tensors or identification of distinct patterns is introduced. -/
theorem moduleBlocks_injective (r n : ℕ) (t s : Index (r+1) n)
    (ht : inputDegree (r+1) t=0) (hs : inputDegree (r+1) s=0)
    (h : moduleBlocks r t=moduleBlocks r s) : t=s := by
  induction r generalizing n with
  | zero =>
    rcases t with ⟨⟨⟨i,q⟩,hq⟩,t⟩
    rcases s with ⟨⟨⟨j,p⟩,hp⟩,s⟩
    change q=0 at ht
    change p=0 at hs
    subst q p
    have hij : i=j := by omega
    subst j
    cases t; cases s; rfl
  | succ r ih =>
    rcases t with ⟨⟨⟨i,q⟩,hq⟩,t⟩
    rcases s with ⟨⟨⟨j,p⟩,hp⟩,s⟩
    change (i,moduleBlocks r t) = (j,moduleBlocks r s) at h
    have hij := congrArg Prod.fst h
    dsimp at hij
    subst j
    have hqp : q=p := by omega
    subst p
    have hts := ih q t s ht hs (congrArg Prod.snd h)
    subst s
    rfl

/-- Exact module-input indexing by the manuscript's tuples of r+1 block lengths. -/
public def moduleBlockEquiv (r n : ℕ) :
    {t : Index (r+1) n // inputDegree (r+1) t=0} ≃
      {b : Blocks r // total r b=n} where
  toFun t := ⟨moduleBlocks r t.val, by
    have h := total_moduleBlocks r n t.val
    rw [t.property, Nat.add_zero] at h
    exact h⟩
  invFun b := ⟨castIndex b.property (moduleIndex r b.val), by simp⟩
  left_inv t := by
    apply Subtype.ext
    apply moduleBlocks_injective r n _ _ (by simp) t.property
    simp
  right_inv b := by apply Subtype.ext; simp

/-- Exact full-degree shape index, including the shift by the number of X slots. -/
public def moduleShapeEquiv (r n : ℕ) :
    {t : Index (r+1) n // inputDegree (r+1) t=0} ≃
      Multibar.Indexed.Shape (r+n) r :=
  (moduleBlockEquiv r n).trans (Multibar.Indexed.blockDegreeEquiv r n)
end DerivedBar.RecursiveTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.FiniteSumSupport ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits
open scoped DirectSum
noncomputable section
namespace DerivedBar.RecursiveTotal
universe u
variable {D : Type u} [Ring D]
variable {I : Type} [Finite I] [DecidableEq I] (V : I → ModuleCat.{u} D)
  (P : I → Prop) [DecidablePred P]

/-- Omitting zero summands is an isomorphism of ordinary direct sums. -/
public def supportIso (hzero : ∀ i, ¬P i → IsZero (V i)) :
    ModuleCat.of D (⨁ i, V i) ≅ ModuleCat.of D (⨁ i : {i // P i}, V i.val) where
  hom := ModuleCat.ofHom (DirectSum.toModule D _ _ (fun i =>
    if h : P i then DirectSum.lof D {i // P i} (fun i => V i.val) ⟨i,h⟩ else 0))
  inv := ModuleCat.ofHom (DirectSum.toModule D _ _
    (fun i => DirectSum.lof D I (fun i => V i) i.val))
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro v
    by_cases h : P i
    · simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom,
        LinearMap.comp_apply, DirectSum.toModule_lof, dif_pos h,
        ModuleCat.hom_id, LinearMap.id_apply]
    · have hz : (𝟙 (V i)) = 0 := (hzero i h).eq_of_src _ _
      have hv : v=0 := congrArg (fun f : V i ⟶ V i => f.hom v) hz
      subst v
      simp
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro v
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.comp_apply, DirectSum.toModule_lof, dif_pos i.property,
      ModuleCat.hom_id, LinearMap.id_apply]
end DerivedBar.RecursiveTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.ModuleMultibarCoordinates ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.RecursiveTotal
open DerivedBar.Multibar
universe u
local instance (r n : ℕ) : DecidableEq (Index r n) := Classical.decEq _
local instance (r n : ℕ) : DecidableEq (Multibar.Indexed.Shape r n) := Classical.decEq _

/-- The supported index change preserves the literal D/X word. -/
theorem moduleShape_toList (r n : ℕ)
    (t : {t : Index (r+1) n // inputDegree (r+1) t=0}) :
    Multibar.Indexed.toList (moduleShapeEquiv r n t) = leadingPattern r n t.val := by
  simp [moduleShapeEquiv, moduleBlockEquiv, Multibar.Indexed.blockDegreeEquiv,
    pattern_moduleBlocks]

section General
variable {D : Type u} [Ring D]

/-- A zero input term remains zero through every additive bar degree functor. -/
theorem summand_isZero
    (B : ℕ → ModuleCat.{u} D ⥤ ChainComplex (ModuleCat.{u} D) ℕ)
    [∀ r, (B r).Additive] (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (r n : ℕ) (t : Index r n) (h : IsZero (Z.X (inputDegree r t))) :
    IsZero (summand B Z r n t) := by
  induction r generalizing n with
  | zero => exact h
  | succ r ih =>
    rcases t with ⟨p,t⟩
    exact Functor.map_isZero (degreeFunctor B r p.val.1) (ih p.val.2 t h)

end General
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (N : ModuleCat.{u} D) : Module k N := BimoduleTensor.scalarModule k D N
local instance (N : ModuleCat.{u} D) : IsScalarTower k D N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat.{u} D)

/-- Positive final input degrees contribute zero, without any assumption on X. -/
theorem moduleSummand_isZero (r n : ℕ) (t : Index (r+1) n)
    (h : inputDegree (r+1) t ≠ 0) :
    IsZero (summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n t) :=
  summand_isZero _ (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) _ _ t (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 N _ h)

/-- Each surviving recursive-total summand is the exact previously indexed
block tensor in degree r+n; the input is the original D-module. -/
public def moduleSummandIso (r n : ℕ)
    (t : {t : Index (r+1) n // inputDegree (r+1) t=0}) :
    summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n t.val ≅
      ModuleCat.of D (Multibar.Indexed.outerTensor k D X N (moduleShapeEquiv r n t)) := by
  have h : Multibar.Indexed.tensor k D X N (moduleShapeEquiv r n t) =
      patternTerm k D X N (leadingPattern r n t.val) := by
    rw [Multibar.Indexed.tensor_toList, moduleShape_toList]
  have e : summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n t.val ≅
      ModuleCat.of D (D ⊗[k] patternTerm k D X N (leadingPattern r n t.val)) := by
    have hn : ((Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)).X (inputDegree (r+1) t.val) = N := by
      rw [t.property]
      rfl
    exact leadingSummandIso k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t.val ≪≫ eqToIso
      (congrArg (fun V : ModuleCat D => ModuleCat.of D
        (D ⊗[k] patternTerm k D X V (leadingPattern r n t.val))) hn)
  exact e ≪≫ eqToIso (congrArg (fun V : ModuleCat k => ModuleCat.of D (D ⊗[k] V)) h.symm)

/-- The exact block tensor after reindexing supported summands by Shape. -/
public def reindexedModuleSummandIso (r n : ℕ) (p : Multibar.Indexed.Shape (r+n) r) :
    summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ((moduleShapeEquiv r n).symm p).val ≅
      ModuleCat.of D (Multibar.Indexed.outerTensor k D X N p) := by
  exact moduleSummandIso k D X N r n ((moduleShapeEquiv r n).symm p) ≪≫
    eqToIso (congrArg (fun s : Multibar.Indexed.Shape (r+n) r =>
      ModuleCat.of D (Multibar.Indexed.outerTensor k D X N s))
        ((moduleShapeEquiv r n).apply_symm_apply p))

/-- All recursive-total terms are identified with the manuscript's exact finite
sum of tensor blocks. This includes discarding only proved zero input-degree terms. -/
public def moduleFlatCoordinates (r n : ℕ) :
    (flatLeadingMultibar k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).X n ≅
      ModuleCat.of D (⨁ p : Multibar.Indexed.Shape (r+n) r,
        Multibar.Indexed.outerTensor k D X N p) := by
  let V := summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n
  let P := fun t : Index (r+1) n => inputDegree (r+1) t=0
  let e := moduleShapeEquiv r n
  exact supportIso V P (moduleSummand_isZero k D X N r n) ≪≫
    (DirectSum.lequivCongrLeft D (M := fun t : {t // P t} => V t.val) e).toModuleIso ≪≫
    (DirectSum.congrLinearEquiv (fun p =>
      (reindexedModuleSummandIso k D X N r n p).toLinearEquiv)).toModuleIso

/-- The degreewise tensor-block isomorphism for the actual recursive leading total. -/
public def leadingModuleCoordinates (r n : ℕ) :
    (barTotal k D (explicitMultibar k D X r (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N))).X n ≅
      ModuleCat.of D (⨁ p : Multibar.Indexed.Shape (r+n) r,
        Multibar.Indexed.outerTensor k D X N p) :=
  (HomologicalComplex.eval _ (ComplexShape.down ℕ) n).mapIso (flatLeadingMultibarIso k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).symm ≪≫
    moduleFlatCoordinates k D X N r n
end DerivedBar.RecursiveTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.IndexedMultibarTotal ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive TensorProduct
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.RecursiveTotal
open DerivedBar.Multibar
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (N : ModuleCat.{u} D) : Module k N := BimoduleTensor.scalarModule k D N
local instance (N : ModuleCat.{u} D) : IsScalarTower k D N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat.{u} D)

public abbrev indexedModule (r n : ℕ) : ModuleCat.{u} D :=
  ModuleCat.of D (⨁ p : Multibar.Indexed.Shape (r+n) r,
    Multibar.Indexed.outerTensor k D X N p)

/-- The independently recursive multibar faces in the exact Shape coordinates.
This uses the horizontal/vertical differential of RecursiveTotal, not the count
complex differential. -/
public def indexedDifferential (r n : ℕ) : indexedModule k D X N r (n+1) ⟶ indexedModule k D X N r n :=
  (moduleFlatCoordinates k D X N r (n+1)).inv ≫
    ((flatLeadingMultibar k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).d (n+1) n ≫ (moduleFlatCoordinates k D X N r n).hom

theorem indexedDifferential_sq (r n : ℕ) :
    indexedDifferential k D X N r (n+1) ≫ indexedDifferential k D X N r n = 0 := by
  simp only [indexedDifferential, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (((flatLeadingMultibar k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).d (n+2) (n+1)), HomologicalComplex.d_comp_d,
    zero_comp, comp_zero]

/-- Exact tensor-block coordinates, with the unshifted multibar total degree n. -/
public def indexedMultibar (r : ℕ) : ChainComplex (ModuleCat.{u} D) ℕ :=
  ChainComplex.of (indexedModule k D X N r) (indexedDifferential k D X N r)
    (indexedDifferential_sq k D X N r)

/-- Chain isomorphism from the exact tensor-block direct sum to the recursive flat model. -/
public def indexedFlatIso (r : ℕ) : indexedMultibar k D X N r ≅ (flatLeadingMultibar k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (moduleFlatCoordinates k D X N r n).symm)
    (by
      intro i j hij
      change j+1=i at hij
      subst i
      change (moduleFlatCoordinates k D X N r (j+1)).inv ≫ ((flatLeadingMultibar k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).d (j+1) j =
        (indexedMultibar k D X N r).d (j+1) j ≫ (moduleFlatCoordinates k D X N r j).inv
      simp only [indexedMultibar, ChainComplex.of_d, indexedDifferential,
        Category.assoc, Iso.hom_inv_id, Category.comp_id])

/-- Actual chain isomorphism flattening the recursive leading total into the
same Shape-indexed block tensors as the square-zero count decomposition. -/
public def indexedLeadingIso (r : ℕ) : indexedMultibar k D X N r ≅
    barTotal k D (explicitMultibar k D X r (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) :=
  indexedFlatIso k D X N r ≪≫ flatLeadingMultibarIso k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r

/-- Exact signed differential formula on a recursive generator, now in the
literal Shape-indexed block coordinates. The vertical face includes (-1)^i. -/
theorem indexedDifferential_on_generator (r n i q : ℕ) (h : i+q=n+1) (t : Index r q) :
    lof ((leadingBarSequence k D X) r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) (n+1) ⟨⟨⟨i,q⟩,h⟩,t⟩ ≫
      (moduleFlatCoordinates k D X N r (n+1)).hom ≫ indexedDifferential k D X N r n =
    (horizontal ((leadingBarSequence k D X) r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n i q h t +
      vertical ((leadingBarSequence k D X) r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n i q h t (differential ((leadingBarSequence k D X) r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r)) ≫
        (moduleFlatCoordinates k D X N r n).hom := by
  dsimp only [indexedDifferential]
  erw [Iso.hom_inv_id_assoc]
  simp only [flatLeadingMultibar, flatComplex, ChainComplex.of_d]
  change lof ((leadingBarSequence k D X) r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) (n+1) _ ≫ differential ((leadingBarSequence k D X) r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ≫ _ = _
  rw [lof_differential_succ_assoc]

/-- Genuine derived tensor iteration represented by the exact indexed block
complex. No count splitting or projective-dimension statement is assumed. -/
public def derivedIterateIndexedIso (r : ℕ) :
    (derivedTensorIterate k D X r).obj ((chainQ D).obj (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) ≅
      (chainQ D).obj (indexedMultibar k D X N r) :=
  derivedIterateFlatIso k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r ≪≫ (chainQ D).mapIso (indexedFlatIso k D X N r).symm
end DerivedBar.RecursiveTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.IntegerDerivedMultibar ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
namespace DerivedBar
universe u
variable (D : Type u) [Ring D]

/-- Choose mathlib's constructed localization, rather than postulating a derived category. -/
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- Nonnegative homological degree n is genuine integer cochain degree -n;
positive cochain degrees are extended by zero. -/
public abbrev integerExtension : ChainComplex (ModuleCat.{u} D) ℕ ⥤
    CochainComplex (ModuleCat.{u} D) ℤ :=
  ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} D)

/-- The actual integer derived-category value of a nonnegative chain complex. -/
public def integerQ : ChainComplex (ModuleCat.{u} D) ℕ ⥤ DerivedCategory (ModuleCat.{u} D) :=
  integerExtension D ⋙ DerivedCategory.Q

theorem integerQ_inverts : (chainQuasiIso D).IsInvertedBy (integerQ D) := by
  intro Z W f hf
  have : QuasiIso f := hf
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map
    (HomologicalComplex.extendMap f ComplexShape.embeddingDownNat)))

/-- Comparison from the nonnegative-chain localization into the genuine integer
cochain derived category, obtained by its localization universal property. -/
public def chainToIntegerDerived : chainDerived D ⥤ DerivedCategory (ModuleCat.{u} D) :=
  Localization.lift (integerQ D) (integerQ_inverts D) (chainQ D)

public def chainToIntegerDerivedIso : chainQ D ⋙ chainToIntegerDerived D ≅ integerQ D :=
  Localization.fac (integerQ D) (integerQ_inverts D) (chainQ D)

/-- Exact homology-degree comparison for the integer construction. -/
public def integerExtensionHomologyIso (Z : ChainComplex (ModuleCat.{u} D) ℕ) (n : ℕ) :
    ((integerExtension D).obj Z).homology (-(n : ℤ)) ≅ Z.homology n :=
  Z.extendHomologyIso ComplexShape.embeddingDownNat rfl

variable (k X : Type u) [Field k] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
variable (N : ModuleCat.{u} D)

/-- The constructed finite derived iterate, now viewed in the actual integer
cochain derived category, is represented by the exact indexed block complex.
This does not assert an extension of the tensor functor to arbitrary integer inputs. -/
public def integerDerivedIterateIndexedIso (r : ℕ) :
    (chainToIntegerDerived D).obj
      ((derivedTensorIterate k D X r).obj ((chainQ D).obj (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N))) ≅
    DerivedCategory.Q.obj
      ((integerExtension D).obj (RecursiveTotal.indexedMultibar k D X N r)) :=
  (chainToIntegerDerived D).mapIso (RecursiveTotal.derivedIterateIndexedIso k D X N r) ≪≫
    (chainToIntegerDerivedIso D).app (RecursiveTotal.indexedMultibar k D X N r)

/-- The entire leading-bar chain isomorphism survives in the integer derived category. -/
public def integerIndexedLeadingIso (r : ℕ) :
    (integerQ D).obj (RecursiveTotal.indexedMultibar k D X N r) ≅
      (integerQ D).obj (barTotal k D (explicitMultibar k D X r (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N))) :=
  (integerQ D).mapIso (RecursiveTotal.indexedLeadingIso k D X N r)
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleBarResolution ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} B) :=
  HasDerivedCategory.standard (ModuleCat.{u} B)
variable {P : BiComplex k B} (data : BoundedProjective k B P)

public abbrev integerTotalFunctor := DerivedBar.integerExtension B ⋙
  functor k B P data.degrees (intervalDegrees_strictMono data.lower data.upper) ⋙ DerivedCategory.Q

/-- The original bar augmentation, followed by the fixed finite bimodule total. -/
public def barInputAugmentation : DerivedBar.barTotalFunctor k B ⋙ integerTotalFunctor data ⟶
    integerTotalFunctor data :=
  Functor.whiskerRight (DerivedBar.barTotalAugmentationNat k B) (integerTotalFunctor data)

/-- The left leg of the actual comparison zigzag is invertible for every chain input. -/
public instance barInputAugmentation_isIso : IsIso (barInputAugmentation data) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Z
  let : ∀ i, Module.Projective Bᵐᵒᵖ
      (ComplexTensor.rightTerm k B (right k B P) (data.degrees i)) :=
    fun i => data.projective (data.degrees i)
  let ε := (DerivedBar.integerExtension B).map (DerivedBar.barTotalAugmentation k B Z)
  have : QuasiIso ε := inferInstanceAs (QuasiIso
    (HomologicalComplex.extendMap (DerivedBar.barTotalAugmentation k B Z)
      ComplexShape.embeddingDownNat))
  have := totalMap_quasiIso k B P data.degrees
    (intervalDegrees_strictMono data.lower data.upper) ε
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map
    (totalMap k B P data.degrees (intervalDegrees_strictMono data.lower data.upper) ε)))

/-- The native derived tensor of the integer extension is computed on its genuine
projective bar resolution, with no hypothesis on the input's terms. -/
public def nativeBarResolutionIso : DerivedBar.integerQ B ⋙ data.derived ≅
    DerivedBar.barTotalFunctor k B ⋙ integerTotalFunctor data :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DerivedBar.integerExtension B) data.comparison ≪≫
    (asIso (barInputAugmentation data)).symm

/-- The same comparison written using the native chain-localization inclusion. -/
public def nativeChainBarResolutionIso :
    DerivedBar.chainQ B ⋙ (DerivedBar.chainToIntegerDerived B ⋙ data.derived) ≅
      DerivedBar.barTotalFunctor k B ⋙ integerTotalFunctor data :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedBar.chainToIntegerDerivedIso B) data.derived ≪≫
    nativeBarResolutionIso data
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Tensor.BalancedFreeLeft ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.BalancedTensor.FreeLeft
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable (I M : Type u) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k Aᵐᵒᵖ M]

/-- A coefficient of a free left module acts on the right tensor factor. -/
public def coefficientAction : A →ₗ[k] M →ₗ[k] M :=
  (Algebra.lsmul k k M).toLinearMap.comp (MulOpposite.opLinearEquiv k).toLinearMap

public def evaluateBilinear : M →ₗ[k] (I →₀ A) →ₗ[k] (I →₀ M) :=
  (Finsupp.lsum k (fun i =>
    (coefficientAction (k := k) (A := A) M).compr₂ (Finsupp.lsingle i))).flip

@[simp] theorem evaluateBilinear_single (i : I) (a : A) (m : M) :
    evaluateBilinear (k := k) I M m (Finsupp.single i a) =
      Finsupp.single i (MulOpposite.op a • m) := by
  simp only [evaluateBilinear,LinearMap.flip_apply,Finsupp.lsum_single]
  rfl

public def evaluation : Tensor k A M (I →₀ A) →ₗ[k] (I →₀ M) :=
  lift (evaluateBilinear (k := k) I M) (by
    intro a m n
    induction n using Finsupp.induction_linear with
    | zero => simp only [smul_zero,map_zero]
    | add x y hx hy => simp only [smul_add,map_add,hx,hy]
    | single i x =>
      rw [Finsupp.smul_single,evaluateBilinear_single,evaluateBilinear_single]
      change Finsupp.single i (MulOpposite.op x • (MulOpposite.op a • m)) =
        Finsupp.single i (MulOpposite.op (a*x) • m)
      rw [← mul_smul,MulOpposite.op_mul])

@[simp] theorem evaluation_single (i : I) (a : A) (m : M) :
    evaluation (k := k) I M (mk k A M (I →₀ A) m (Finsupp.single i a)) =
      Finsupp.single i (MulOpposite.op a • m) := evaluateBilinear_single I M i a m

public def insertion : (I →₀ M) →ₗ[k] Tensor k A M (I →₀ A) :=
  Finsupp.lsum k (fun i => (mk k A M (I →₀ A)).flip (Finsupp.single i 1))

omit [IsScalarTower k Aᵐᵒᵖ M] in
@[simp] theorem insertion_single (i : I) (m : M) :
    insertion (k := k) (A := A) I M (Finsupp.single i m) =
      mk k A M (I →₀ A) m (Finsupp.single i 1) := by
  simp only [insertion,Finsupp.lsum_single,LinearMap.flip_apply]

theorem evaluation_insertion (z : I →₀ M) :
    evaluation (k := k) (A := A) I M (insertion I M z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single i m => rw [insertion_single,evaluation_single,MulOpposite.op_one,one_smul]

theorem insertion_evaluation (z : Tensor k A M (I →₀ A)) :
    insertion I M (evaluation (k := k) I M z) = z := by
  induction z using BalancedTensor.induction_on with
  | hz => simp only [map_zero]
  | ht m n =>
    induction n using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | single i a =>
      rw [evaluation_single,insertion_single,balance]
      congr 1
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  | ha x y hx hy => simp only [map_add,hx,hy]

/-- Tensor with an arbitrary free left module is the direct sum of the right module. -/
public def equivalence : Tensor k A M (I →₀ A) ≃ₗ[k] (I →₀ M) where
  __ := evaluation (k := k) I M
  invFun := insertion I M
  left_inv := insertion_evaluation I M
  right_inv := evaluation_insertion I M

variable {M} {M' M'' : Type u}
variable [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M'] [IsScalarTower k Aᵐᵒᵖ M']
variable [AddCommGroup M''] [Module k M''] [Module Aᵐᵒᵖ M''] [IsScalarTower k Aᵐᵒᵖ M'']

theorem evaluation_naturality (f : M →ₗ[Aᵐᵒᵖ] M') (z : Tensor k A M (I →₀ A)) :
    evaluation (k := k) I M' (mapLeft (I →₀ A) f z) =
      Finsupp.mapRange.linearMap (f.restrictScalars k) (evaluation (k := k) I M z) := by
  induction z using BalancedTensor.induction_on with
  | hz => simp only [map_zero]
  | ht m n =>
    induction n using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | single i a =>
      simp only [mapLeft_mk,evaluation_single]
      ext j
      change (Finsupp.single i (MulOpposite.op a • f m)) j =
        (Finsupp.mapRange f f.map_zero (Finsupp.single i (MulOpposite.op a • m))) j
      rw [Finsupp.mapRange_single, f.map_smul]
  | ha x y hx hy => simp only [map_add,hx,hy]

/-- Free left tensor preserves exact sequences of right modules. -/
theorem tensor_exact (f : M →ₗ[Aᵐᵒᵖ] M') (g : M' →ₗ[Aᵐᵒᵖ] M'')
    (h : Function.Exact f g) :
    Function.Exact (mapLeft (k := k) (I →₀ A) f) (mapLeft (k := k) (I →₀ A) g) := by
  intro z
  constructor
  · intro hz
    have hz' : Finsupp.mapRange.linearMap (g.restrictScalars k) (evaluation (k := k) I M' z) = 0 := by
      rw [← evaluation_naturality,hz,map_zero]
    obtain ⟨y,hy⟩ := (Free.finsupp_exact (k := k) I f g h _).mp hz'
    refine ⟨(equivalence (k := k) (A := A) I M).symm y, ?_⟩
    apply (equivalence (k := k) (A := A) I M').injective
    change evaluation (k := k) I M' (mapLeft (I →₀ A) f
      ((equivalence (k := k) (A := A) I M).symm y)) = _
    rw [evaluation_naturality]
    change Finsupp.mapRange.linearMap (f.restrictScalars k)
      ((equivalence (k := k) (A := A) I M) ((equivalence (k := k) (A := A) I M).symm y)) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hy
  · rintro ⟨y,rfl⟩
    induction y using BalancedTensor.induction_on with
    | hz => simp only [map_zero]
    | ht m n =>
      rw [mapLeft_mk,mapLeft_mk,(h (f m)).mpr ⟨m,rfl⟩,map_zero,LinearMap.zero_apply]
    | ha x y hx hy => simp only [map_add,hx,hy,add_zero]
end LittleFinitistic.BalancedTensor.FreeLeft

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Tensor.BalancedProjectiveLeft ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BalancedTensor
universe u
variable {k A M M' M'' N N' : Type u} [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
variable [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M'] [IsScalarTower k Aᵐᵒᵖ M']
variable [AddCommGroup M''] [Module k M''] [Module Aᵐᵒᵖ M''] [IsScalarTower k Aᵐᵒᵖ M'']
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']

omit [IsScalarTower k Aᵐᵒᵖ M] in
theorem mapRightTo_split (i : N →ₗ[A] N') (p : N' →ₗ[A] N)
    (hp : p.comp i = LinearMap.id) (z : Tensor k A M N) :
    mapRightTo p (mapRightTo i z) = z := by
  induction z using BalancedTensor.induction_on with
  | hz => simp
  | ht m n =>
    rw [mapRightTo_mk,mapRightTo_mk]
    exact congrArg (mk k A M N m) (LinearMap.congr_fun hp n)
  | ha x y hx hy => simp only [map_add,hx,hy]

theorem leftTensor_exact_of_split (i : N →ₗ[A] N') (p : N' →ₗ[A] N)
    (hp : p.comp i = LinearMap.id) (f : M →ₗ[Aᵐᵒᵖ] M') (g : M' →ₗ[Aᵐᵒᵖ] M'')
    (h : Function.Exact f g)
    (h' : Function.Exact (mapLeft (k := k) N' f) (mapLeft (k := k) N' g)) :
    Function.Exact (mapLeft (k := k) N f) (mapLeft (k := k) N g) := by
  intro z
  constructor
  · intro hz
    have hi : mapLeft N' g (mapRightTo i z) = 0 := by
      rw [mapLeft_mapRightTo,hz,map_zero]
    obtain ⟨y,hy⟩ := (h' _).mp hi
    refine ⟨mapRightTo p y, ?_⟩
    rw [mapLeft_mapRightTo,hy,mapRightTo_split i p hp]
  · rintro ⟨y,rfl⟩
    induction y using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => rw [mapLeft_mk,mapLeft_mk,(h (f m)).mpr ⟨m,rfl⟩,map_zero,LinearMap.zero_apply]
    | ha x y hx hy => simp only [map_add,hx,hy,add_zero]

/-- Projectivity of the left input preserves every exact sequence in the right variable. -/
theorem projectiveLeftTensor_exact [Module.Projective A N]
    (f : M →ₗ[Aᵐᵒᵖ] M') (g : M' →ₗ[Aᵐᵒᵖ] M'') (h : Function.Exact f g) :
    Function.Exact (mapLeft (k := k) N f) (mapLeft (k := k) N g) := by
  obtain ⟨i,hi⟩ := (Module.projective_def' (R := A) (P := N)).mp inferInstance
  exact leftTensor_exact_of_split i (Finsupp.linearCombination A id) hi f g h
    (FreeLeft.tensor_exact (k := k) N f g h)
end LittleFinitistic.BalancedTensor

namespace LittleFinitistic.BimoduleBalancedTensor
open ExternalTensor.Section4
universe u
variable (k B N : Type u) [Field k] [Ring B] [Algebra k B]
variable [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]
variable [Module.Projective B N]

/-- Exactness of tensoring genuine bimodules with a projective left module,
with the result still in B-Mod. -/
theorem projectiveInput_mapsExact
    (S : ShortComplex (ModuleCat.{u} (Enveloping k B))) (hS : S.Exact) :
    (S.map (functor k B N)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  have h : Function.Exact
      (((forgetRight k B).map S.f).hom : Input k B S.X₁ →ₗ[Bᵐᵒᵖ] Input k B S.X₂)
      (((forgetRight k B).map S.g).hom : Input k B S.X₂ →ₗ[Bᵐᵒᵖ] Input k B S.X₃) := by
    intro x
    constructor
    · exact (ShortComplex.moduleCat_exact_iff S).mp hS x
    · rintro ⟨y,rfl⟩
      exact congrArg (fun t => t.hom y) S.zero
  intro z hz
  exact ((BalancedTensor.projectiveLeftTensor_exact (k := k) (N := N)
    (((forgetRight k B).map S.f).hom : Input k B S.X₁ →ₗ[Bᵐᵒᵖ] Input k B S.X₂)
    (((forgetRight k B).map S.g).hom : Input k B S.X₂ →ₗ[Bᵐᵒᵖ] Input k B S.X₃) h) z).mp hz

theorem projectiveInput_preservesHomology : (functor k B N).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (projectiveInput_mapsExact k B N)

/-- An actual bimodule augmentation quasi-isomorphism remains one on each projective input row. -/
theorem projectiveInput_quasiIso {P Q : BiComplex k B} (ε : P ⟶ Q) [QuasiIso ε] :
    QuasiIso (((functor k B N).mapHomologicalComplex (.up ℤ)).map ε) := by
  have := projectiveInput_preservesHomology k B N
  infer_instance
end LittleFinitistic.BimoduleBalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleAugmentedResolution ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

public abbrev bimoduleStalk (X : ModuleCat.{u} (Enveloping k B)) : BiComplex k B :=
  (HomologicalComplex.single (ModuleCat (Enveloping k B)) (.up ℤ) 0).obj X

/-- Actual bounded right-projective resolution data, including the bimodule
augmentation and its quasi-isomorphism; no tensor comparison is assumed. -/
public structure AugmentedProjective (P : BiComplex k B) (X : ModuleCat.{u} (Enveloping k B)) where
  data : BoundedProjective k B P
  augmentation : P ⟶ bimoduleStalk k B X
  quasiIso : QuasiIso augmentation

namespace AugmentedProjective
variable {k B} {P : BiComplex k B} {X : ModuleCat.{u} (Enveloping k B)}
variable (res : AugmentedProjective k B P X)

/-- The augmentation induces the concrete finite-total transformation. -/
public def tensorAugmentation : functor k B P res.data.degrees
    (intervalDegrees_strictMono res.data.lower res.data.upper) ⟶
    functor k B (bimoduleStalk k B X) res.data.degrees
      (intervalDegrees_strictMono res.data.lower res.data.upper) :=
  leftTensorNat res.data.degrees (intervalDegrees_strictMono res.data.lower res.data.upper)
    res.augmentation

/-- Each horizontal augmentation row is a B-linear quasi-isomorphism on a
projective left-module input, including every term of the total bar. -/
theorem projectiveRow_quasiIso (N : ModuleCat.{u} B) [Projective N] :
    QuasiIso (((BimoduleBalancedTensor.functor k B
      (BalancedTensor.ScalarLeftModule k B N)).mapHomologicalComplex (.up ℤ)).map
        res.augmentation) := by
  let : Module.Projective B (BalancedTensor.ScalarLeftModule k B N) :=
    inferInstanceAs (Module.Projective B N)
  let := res.quasiIso
  exact BimoduleBalancedTensor.projectiveInput_quasiIso k B _ res.augmentation

/-- In particular the actual resolution supplied by DerivedBar has all the
projective rows needed for the remaining finite-total quasi-isomorphism proof. -/
theorem barRow_quasiIso (Z : ChainComplex (ModuleCat.{u} B) ℕ) (n : ℕ) :
    QuasiIso (((BimoduleBalancedTensor.functor k B
      (BalancedTensor.ScalarLeftModule k B ((DerivedBar.barTotal k B Z).X n))).mapHomologicalComplex
        (.up ℤ)).map res.augmentation) := by
  let : Projective ((DerivedBar.barTotal k B Z).X n) := DerivedBar.barTotal_projective k B Z n
  exact projectiveRow_quasiIso res _
end AugmentedProjective
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleStalkTotal ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (X : ModuleCat.{u} (Enveloping k B))
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p) (i₀ : Fin l) (hi₀ : p i₀=0)

include hp hi₀ in
/-- Every off-zero column of the stalk bimodule total is actually zero. -/
theorem stalkTerm_isZero (Z : CochainComplex (ModuleCat.{u} B) ℤ) (n : ℤ)
    (i : Fin l) (hi : i ≠ i₀) :
    IsZero (ModuleCat.of B (Term k B (bimoduleStalk k B X) Z (p i) (n + -(p i)))) := by
  have hpi : p i ≠ 0 := fun h => hi (hp.injective (h.trans hi₀.symm))
  exact (BimoduleBalancedTensor.functor k B (ComplexTensor.leftTerm k B Z (n + -(p i)))).map_isZero
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X (p i) hpi)

/-- Projecting onto its sole nonzero column is a genuine B-linear chain isomorphism. -/
public def stalkTotalColumnIso (Z : CochainComplex (ModuleCat.{u} B) ℤ) :
    total k B (bimoduleStalk k B X) p hp Z ≅
      (columnFunctor k B (bimoduleStalk k B X) (p i₀)).obj Z :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (piSingleEquiv (fun i => Term k B (bimoduleStalk k B X) Z (p i) (n + -(p i)))
      i₀ (fun i hi => ModuleCat.subsingleton_of_isZero
        (stalkTerm_isZero k B X p hp i₀ hi₀ Z n i hi))).toModuleIso)
    (by
      intro n m h
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (((columnFunctor k B (bimoduleStalk k B X) (p i₀)).obj Z).d n m).hom (x i₀) =
        ((total k B (bimoduleStalk k B X) p hp Z).d n m).hom x i₀
      erw [fullColumn_d,total_d_apply k B (bimoduleStalk k B X) Z p hp n m h]
      have hd (a b : ℤ) : (bimoduleStalk k B X).d a b = 0 := by
        simp [bimoduleStalk]
      have he (i : Fin l) : entryBetween k B (bimoduleStalk k B X) Z n m (p i) (p i₀) h = 0 := by
        unfold entryBetween horizontalBetween
        split_ifs
        · rw [hd,← tensorAcross_eq_termMap,tensorAcross_zero_left]
        · rfl
      simp only [he,LinearMap.zero_apply,Finset.sum_const_zero]
      exact (add_zero _).symm)

/-- The stalk-total comparison is natural in the entire input complex. -/
public def stalkTotalColumnNatIso : functor k B (bimoduleStalk k B X) p hp ≅
    columnFunctor k B (bimoduleStalk k B X) (p i₀) :=
  NatIso.ofComponents (stalkTotalColumnIso k B X p hp i₀ hi₀) (by
    intro Z Z' f
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((ComplexTensor.finiteTotalMap k B (right k B (bimoduleStalk k B X)) p hp f).f n).hom x i₀ = _
    erw [ComplexTensor.finiteTotalMap_apply]
    change ComplexTensor.inputMap k B (right k B (bimoduleStalk k B X)) f
      (p i₀) (n + -(p i₀)) (x i₀) =
        inputModuleMap k B ((bimoduleStalk k B X).X (p i₀)) (f.f (n + -(p i₀))) (x i₀)
    induction x i₀ using BalancedTensor.induction_on with
    | hz => exact (map_zero _).trans (map_zero _).symm
    | ht m n => rfl
    | ha x y hx hy => erw [map_add, map_add, hx, hy]; rfl)

/-- An actual bimodule isomorphism induces a natural isomorphism of input tensor functors. -/
public def inputBimoduleIso {M M' : ModuleCat.{u} (Enveloping k B)} (e : M ≅ M') :
    inputFunctor k B M ≅ inputFunctor k B M' :=
  NatIso.ofComponents (fun N =>
    (BimoduleBalancedTensor.functor k B (BalancedTensor.ScalarLeftModule k B N)).mapIso e)
    (by intro N N' f; exact input_tensor_square k B e.hom f)

/-- Finite total with the stalk bimodule is the ordinary tensor functor on all
integer complexes. The only indexing condition is that degree zero is included. -/
public def stalkTotalIso : functor k B (bimoduleStalk k B X) p hp ≅
    (inputFunctor k B X).mapHomologicalComplex (.up ℤ) := by
  refine stalkTotalColumnNatIso k B X p hp i₀ hi₀ ≪≫ ?_
  rw [hi₀]
  exact Functor.isoWhiskerLeft
      ((inputFunctor k B ((bimoduleStalk k B X).X 0)).mapHomologicalComplex (.up ℤ))
      (shiftFunctorZero (CochainComplex (ModuleCat.{u} B) ℤ) ℤ) ≪≫
    Functor.rightUnitor _ ≪≫
    NatIso.mapHomologicalComplex
      (inputBimoduleIso k B (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 X 0 rfl)) (.up ℤ)
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.IntegerExtensionFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.IntegerExtensionFunctor
universe u
variable {B : Type u} [Ring B]
variable (F : ModuleCat.{u} B ⥤ ModuleCat.{u} B) [F.Additive]
variable (Z : ChainComplex (ModuleCat.{u} B) ℕ)

/-- Additive functors preserve the zero components added by integer extension. -/
public def termIso : (o : Option ℕ) → F.obj (HomologicalComplex.extend.X Z o) ≅
    HomologicalComplex.extend.X ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Z) o
  | none => (F.map_isZero (isZero_zero _)).iso (isZero_zero _)
  | some _ => Iso.refl _

theorem termIso_d (o o' : Option ℕ) :
    (termIso F Z o).hom ≫ HomologicalComplex.extend.d ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Z) o o' =
      F.map (HomologicalComplex.extend.d Z o o') ≫ (termIso F Z o').hom := by
  cases o <;> cases o' <;>
    simp [termIso,HomologicalComplex.extend.d,HomologicalComplex.extend.X]
  · erw [Functor.map_zero, zero_comp, comp_zero]
  · erw [Functor.map_zero, zero_comp, comp_zero]
  · erw [Functor.map_zero, zero_comp, comp_zero]
  · erw [Category.id_comp]

/-- Applying an additive module functor commutes with the actual n ↦ -n zero extension. -/
public def complexIso : (F.mapHomologicalComplex (.up ℤ)).obj ((DerivedBar.integerExtension B).obj Z) ≅
    (DerivedBar.integerExtension B).obj ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Z) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => termIso F Z (ComplexShape.embeddingDownNat.r n))
    (by intro n m h; exact termIso_d F Z (ComplexShape.embeddingDownNat.r n) (ComplexShape.embeddingDownNat.r m))

variable {Z} {Z' : ChainComplex (ModuleCat.{u} B) ℕ}
theorem termIso_natural (f : Z ⟶ Z') (o : Option ℕ) :
    F.map (HomologicalComplex.extend.mapX f o) ≫ (termIso F Z' o).hom =
      (termIso F Z o).hom ≫
        HomologicalComplex.extend.mapX ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map f) o := by
  cases o <;> simp [termIso,HomologicalComplex.extend.mapX,HomologicalComplex.extend.X]
  · erw [Functor.map_zero,comp_zero,zero_comp]
  · erw [Category.comp_id]

/-- Naturality holds on every chain map, including the added zero degrees. -/
public def naturalIso : DerivedBar.integerExtension B ⋙ F.mapHomologicalComplex (.up ℤ) ≅
    F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙ DerivedBar.integerExtension B :=
  NatIso.ofComponents (complexIso F) (by
    intro Z Z' f
    apply HomologicalComplex.Hom.ext
    funext n
    exact termIso_natural F f (ComplexShape.embeddingDownNat.r n))
end LittleFinitistic.IntegerExtensionFunctor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleBarComparisonMap ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} B) :=
  HasDerivedCategory.standard (ModuleCat.{u} B)
variable {P : BiComplex k B} {X : ModuleCat.{u} (Enveloping k B)}
variable (res : AugmentedProjective k B P X)
variable (i₀ : Fin ((res.data.upper-res.data.lower).toNat+1)) (hi₀ : res.data.degrees i₀=0)

public abbrev barModule := BimoduleBarComparison.Actions k B X
public abbrev actualBarFunctor := DerivedBar.BimoduleTensor.tensorFunctor k B (barModule (X := X))

/-- The stalk total on extended chains agrees with the exact tensor functor used by DerivedBar. -/
public def stalkChainIso : DerivedBar.integerExtension B ⋙
    functor k B (bimoduleStalk k B X) res.data.degrees
      (intervalDegrees_strictMono res.data.lower res.data.upper) ≅
    (actualBarFunctor (X := X)).mapHomologicalComplex (.down ℕ) ⋙ DerivedBar.integerExtension B :=
  isoWhiskerLeft (DerivedBar.integerExtension B)
    (stalkTotalIso k B X res.data.degrees
      (intervalDegrees_strictMono res.data.lower res.data.upper) i₀ hi₀) ≪≫
  isoWhiskerLeft (DerivedBar.integerExtension B)
    (NatIso.mapHomologicalComplex (BimoduleBarComparison.tensorFunctorIso k B X) (.up ℤ)) ≪≫
  IntegerExtensionFunctor.naturalIso (actualBarFunctor (X := X))

public def resolvedStalkIso :
    DerivedBar.barTotalFunctor k B ⋙ DerivedBar.integerExtension B ⋙
      functor k B (bimoduleStalk k B X) res.data.degrees
        (intervalDegrees_strictMono res.data.lower res.data.upper) ⋙ DerivedCategory.Q ≅
    DerivedBar.tensorTotalFunctor k B (barModule (X := X)) ⋙ DerivedBar.integerQ B :=
  isoWhiskerLeft (DerivedBar.barTotalFunctor k B)
    ((Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (stalkChainIso res i₀ hi₀) DerivedCategory.Q ≪≫
      Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm

/-- The native bar functor's defining localization comparisons, with integer extension. -/
public def actualBarResolutionIso :
    DerivedBar.chainQ B ⋙
      (DerivedBar.derivedTensor k B (barModule (X := X)) ⋙ DerivedBar.chainToIntegerDerived B) ≅
    DerivedBar.tensorTotalFunctor k B (barModule (X := X)) ⋙ DerivedBar.integerQ B :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (DerivedBar.derivedTensorResolutionIso k B (barModule (X := X)))
      (DerivedBar.chainToIntegerDerived B) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (DerivedBar.tensorTotalFunctor k B (barModule (X := X)))
      (DerivedBar.chainToIntegerDerivedIso B)

/-- Actual comparison induced by the actual bimodule augmentation, before
localization descent. Invertibility is a separate finite-total proof obligation. -/
public def augmentationComparisonOnChains :
    DerivedBar.chainQ B ⋙ (DerivedBar.chainToIntegerDerived B ⋙ res.data.derived) ⟶
    DerivedBar.chainQ B ⋙
      (DerivedBar.derivedTensor k B (barModule (X := X)) ⋙ DerivedBar.chainToIntegerDerived B) :=
  (nativeChainBarResolutionIso res.data).hom ≫
    whiskerLeft (DerivedBar.barTotalFunctor k B)
      (whiskerLeft (DerivedBar.integerExtension B)
        (whiskerRight res.tensorAugmentation DerivedCategory.Q)) ≫
    (resolvedStalkIso res i₀ hi₀).hom ≫
    (actualBarResolutionIso (X := X)).inv

/-- The concrete augmentation comparison descends to the genuine chain localization.
This constructs a map; it does not assert the still-unproved isomorphism property. -/
public def augmentationComparison :
    DerivedBar.chainToIntegerDerived B ⋙ res.data.derived ⟶
      DerivedBar.derivedTensor k B (barModule (X := X)) ⋙ DerivedBar.chainToIntegerDerived B :=
  (Localization.fullyFaithfulWhiskeringLeft (DerivedBar.chainQ B)
    (DerivedBar.chainQuasiIso B) (DerivedCategory (ModuleCat.{u} B))).preimage
      (augmentationComparisonOnChains res i₀ hi₀)

/-- Descent preserves the original comparison, rather than choosing an unrelated map. -/
theorem augmentationComparison_fac :
    whiskerLeft (DerivedBar.chainQ B) (augmentationComparison res i₀ hi₀) =
      augmentationComparisonOnChains res i₀ hi₀ :=
  (Localization.fullyFaithfulWhiskeringLeft (DerivedBar.chainQ B)
    (DerivedBar.chainQuasiIso B) (DerivedCategory (ModuleCat.{u} B))).map_preimage _
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleAugmentationEpi ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {P : BiComplex k B} {X : ModuleCat.{u} (Enveloping k B)}
variable (res : AugmentedProjective k B P X)

/-- A quasi-isomorphism onto a stalk is surjective in each degree; this is
proved from its homology map, not imposed on the resolution data. -/
theorem augmentation_epi_f (n : ℤ) : Epi (res.augmentation.f n) := by
  let T := bimoduleStalk k B X
  let := res.quasiIso
  have : IsIso (T.homologyπ n) := T.isIso_homologyπ (n-1) n (by simp) (by simp [T,bimoduleStalk])
  have : IsIso (T.iCycles n) := T.isIso_iCycles n (n+1) (by simp) (by simp [T,bimoduleStalk])
  have heq : cyclesMap res.augmentation n = P.homologyπ n ≫
      homologyMap res.augmentation n ≫ inv (T.homologyπ n) := by
    rw [← Category.assoc,homologyπ_naturality,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  have : Epi (cyclesMap res.augmentation n) := by
    rw [heq]
    infer_instance
  have : Epi (P.iCycles n ≫ res.augmentation.f n) := by
    rw [← cyclesMap_i]
    infer_instance
  exact epi_of_epi (P.iCycles n) (res.augmentation.f n)
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleExactRows ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- The cross-variable tensor map with an identity input is the original bimodule map. -/
theorem tensorAcross_right_id {M M' : ModuleCat.{u} (Enveloping k B)}
    (f : M ⟶ M') (N : ModuleCat.{u} B) :
    tensorAcross f (𝟙 N) = BimoduleBalancedTensor.map k B (BalancedTensor.ScalarLeftModule k B N) f := by
  apply LinearMap.ext
  intro x
  induction x using BalancedTensor.induction_on with
  | hz => simp
  | ht m n => rfl
  | ha x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

variable (k B) (P : BiComplex k B) (Z : CochainComplex (ModuleCat.{u} B) ℤ)
variable (hP : P.Acyclic) [∀ q, Projective (Z.X q)]

include hP in
/-- Every row of an acyclic bimodule complex tensored with a projective input term is exact. -/
theorem row_exact (a q : ℤ) :
    Function.Exact (tensorAcross (P.d (a-1) a) (𝟙 (Z.X q)))
      (tensorAcross (P.d a (a+1)) (𝟙 (Z.X q))) := by
  let : Module.Projective B (BalancedTensor.ScalarLeftModule k B (Z.X q)) :=
    inferInstanceAs (Module.Projective B (Z.X q))
  let S := ShortComplex.mk (P.d (a-1) a) (P.d a (a+1)) (P.d_comp_d (a-1) a (a+1))
  have hs : S.Exact :=
    (HomologicalComplex.exactAt_iff' P (a-1) a (a+1) (by simp) (by simp)).mp (hP a)
  have ht := BimoduleBalancedTensor.projectiveInput_mapsExact k B
    (BalancedTensor.ScalarLeftModule k B (Z.X q)) S hs
  rw [tensorAcross_right_id,tensorAcross_right_id]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ht

include hP in
/-- The row exactness statement with precisely the transports occurring in the signed total. -/
theorem horizontal_exact (n a : ℤ) :
    Function.Exact
      (horizontalBetween k B P Z (n-1) n (a-1) a (by omega) (by omega))
      (horizontalBetween k B P Z n (n+1) a (a+1) rfl rfl) := by
  have ht := row_exact k B P Z hP a (n + -a)
  have transport (q₀ q₂ : ℤ) (h₀ : q₀ = n + -a) (h₂ : n + -a = q₂) :
      Function.Exact
        (tensorAcross (P.d (a-1) a) (eqToHom (congrArg Z.X h₀)))
        (tensorAcross (P.d a (a+1)) (eqToHom (congrArg Z.X h₂))) := by
    subst q₀ q₂
    exact ht
  unfold horizontalBetween
  rw [← tensorAcross_eq_termMap,← tensorAcross_eq_termMap]
  exact transport ((n-1) + -(a-1)) ((n+1) + -(a+1)) (by omega) (by omega)
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTotalShortExact ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (Z : CochainComplex (ModuleCat.{u} B) ℤ) [∀ q, Projective (Z.X q)]
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

/-- Fixed-input finite tensor total as an actual functor on bimodule complexes. -/
public def leftTotalFunctor : BiComplex k B ⥤ CochainComplex (ModuleCat.{u} B) ℤ where
  obj P := total k B P p hp Z
  map f := leftTotalMap f Z p hp
  map_id _ := leftTotalMap_id p hp Z
  map_comp f g := leftTotalMap_comp p hp f g Z

public instance leftTotalFunctor_preservesZeroMorphisms : (leftTotalFunctor k B Z p hp).PreservesZeroMorphisms where
  map_zero := by
    intros P P'
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    change tensorAcross (0 : P.X (p i) ⟶ P'.X (p i)) (𝟙 (Z.X (n + -(p i)))) (x i) = 0
    rw [tensorAcross_zero_left,LinearMap.zero_apply]

/-- Short exact sequences of bimodules remain short exact after the finite total
on an input complex of projective left modules. -/
theorem leftTotal_shortExact (S : ShortComplex (BiComplex k B)) (hS : S.ShortExact) :
    (S.map (leftTotalFunctor k B Z p hp)).ShortExact := by
  let := hS.mono_f
  let := hS.epi_g
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have hs (i : Fin l) :
      ((S.map (HomologicalComplex.eval _ (.up ℤ) (p i))).map
        (BimoduleBalancedTensor.functor k B (ComplexTensor.leftTerm k B Z (n + -(p i))))).ShortExact := by
    let : Module.Projective B (ComplexTensor.leftTerm k B Z (n + -(p i))) :=
      inferInstanceAs (Module.Projective B (Z.X (n + -(p i))))
    let := BimoduleBalancedTensor.projectiveInput_preservesHomology k B
      (ComplexTensor.leftTerm k B Z (n + -(p i)))
    let F := BimoduleBalancedTensor.functor k B (ComplexTensor.leftTerm k B Z (n + -(p i)))
    let := Functor.preservesMonomorphisms_of_map_exact F
      (BimoduleBalancedTensor.projectiveInput_mapsExact k B _)
    let := Functor.preservesEpimorphisms_of_map_exact F
      (BimoduleBalancedTensor.projectiveInput_mapsExact k B _)
    have hSe := hS.map (HomologicalComplex.eval _ (.up ℤ) (p i))
    let := hSe.mono_f
    let := hSe.epi_g
    exact hSe.map F
  have hf (i : Fin l) : Function.Injective
      (leftTermMap S.f Z (p i) (n + -(p i))) := by
    have := (hs i).mono_f
    rw [leftTermMap,tensorAcross_right_id]
    exact (ModuleCat.mono_iff_injective
      ((BimoduleBalancedTensor.functor k B (ComplexTensor.leftTerm k B Z (n + -(p i)))).map (S.f.f (p i)))).mp (hs i).mono_f
  have hg (i : Fin l) : Function.Surjective
      (leftTermMap S.g Z (p i) (n + -(p i))) := by
    have := (hs i).epi_g
    rw [leftTermMap,tensorAcross_right_id]
    exact (ModuleCat.epi_iff_surjective
      ((BimoduleBalancedTensor.functor k B (ComplexTensor.leftTerm k B Z (n + -(p i)))).map (S.g.f (p i)))).mp (hs i).epi_g
  have he (i : Fin l) : Function.Exact
      (leftTermMap S.f Z (p i) (n + -(p i)))
      (leftTermMap S.g Z (p i) (n + -(p i))) := by
    rw [leftTermMap,leftTermMap,tensorAcross_right_id,tensorAcross_right_id]
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hs i).exact
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    have hyi (i : Fin l) : leftTermMap S.g Z (p i) (n + -(p i)) (y i) = 0 :=
      congrArg (fun x => x i) hy
    choose x hx using fun i => (he i (y i)).mp (hyi i)
    exact ⟨x,funext hx⟩
  · rw [ModuleCat.mono_iff_injective]
    intro x y h
    funext i
    exact hf i (congrArg (fun x => x i) h)
  · rw [ModuleCat.epi_iff_surjective]
    intro y
    choose x hx using fun i => hg i (y i)
    exact ⟨x,funext hx⟩
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.FiniteSupportReindex ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.FiniteSupportReindex
universe u
variable {R : Type u} [Ring R]
variable (V : ℤ → ModuleCat.{u} R)
variable {l m : ℕ} (p : Fin l → ℤ) (q : Fin m → ℤ)

/-- Extend a finite family of actual components by zero in every other degree. -/
public def coefficient (n : ℤ) : (∀ i, V (p i)) →ₗ[R] V n := by
  classical
  exact if h : ∃ i, p i = n then
    ((eqToHom (congrArg V h.choose_spec)).hom).comp (LinearMap.proj h.choose)
  else 0

@[simp] theorem coefficient_at (hp : Function.Injective p) (i : Fin l) (x : ∀ i, V (p i)) :
    coefficient V p (p i) x = x i := by
  classical
  unfold coefficient
  split_ifs with h
  · have transport (j : Fin l) (hji : j=i) (hpi : p j=p i) :
        (eqToHom (congrArg V hpi)).hom (x j) = x i := by
      subst j
      rfl
    exact transport h.choose (hp h.choose_spec) h.choose_spec
  · exact False.elim (h ⟨i,rfl⟩)

theorem coefficient_outside (n : ℤ) (hn : ∀ i, p i ≠ n) : coefficient V p n = 0 := by
  classical
  exact dif_neg (by simpa only [not_exists] using hn)

/-- Read the same family using another finite set of support degrees. -/
public def reindex : (∀ i, V (p i)) →ₗ[R] (∀ j, V (q j)) :=
  LinearMap.pi (fun j => coefficient V p (q j))

@[simp] theorem reindex_apply (x : ∀ i, V (p i)) (j : Fin m) :
    reindex V p q x j = coefficient V p (q j) x := rfl

theorem coefficient_reindex (hq : Function.Injective q)
    (hV : ∀ n, (∀ j, q j ≠ n) → IsZero (V n))
    (n : ℤ) (x : ∀ i, V (p i)) :
    coefficient V q n (reindex V p q x) = coefficient V p n x := by
  classical
  by_cases h : ∃ j, q j=n
  · obtain ⟨j,rfl⟩ := h
    rw [coefficient_at V q hq,reindex_apply]
  · let := ModuleCat.subsingleton_of_isZero (hV n (by simpa only [not_exists] using h))
    exact Subsingleton.elim _ _

/-- Changing finite support indices adds or removes only zero terms. The maps
are the actual coordinate inclusions/projections, including all degree transports. -/
public def equivalence (hp : Function.Injective p) (hq : Function.Injective q)
    (hVp : ∀ n, (∀ i, p i ≠ n) → IsZero (V n))
    (hVq : ∀ n, (∀ j, q j ≠ n) → IsZero (V n)) :
    (∀ i, V (p i)) ≃ₗ[R] (∀ j, V (q j)) where
  __ := reindex V p q
  invFun := reindex V q p
  left_inv x := by
    funext i
    change coefficient V q (p i) (reindex V p q x) = x i
    rw [coefficient_reindex V p q hq hVq,coefficient_at V p hp]
  right_inv x := by
    funext j
    change coefficient V p (q j) (reindex V q p x) = x j
    rw [coefficient_reindex V q p hp hVp,coefficient_at V q hq]
end LittleFinitistic.FiniteSupportReindex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTotalCoefficient ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) (Z : CochainComplex (ModuleCat.{u} B) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

public def coefficient (n a : ℤ) : TotalTerm k B P p Z n →ₗ[B] Term k B P Z a (n + -a) :=
  FiniteSupportReindex.coefficient (fun a => ModuleCat.of B (Term k B P Z a (n + -a))) p a

include hp in
@[simp] theorem coefficient_at (n : ℤ) (i : Fin l) (x : TotalTerm k B P p Z n) :
    coefficient k B P Z p n (p i) x = x i :=
  FiniteSupportReindex.coefficient_at
    (fun a => ModuleCat.of B (Term k B P Z a (n + -a))) p hp.injective i x

theorem coefficient_outside (n a : ℤ) (ha : ∀ i, p i ≠ a) : coefficient k B P Z p n a = 0 :=
  FiniteSupportReindex.coefficient_outside _ p a ha

theorem term_left_isZero (a q : ℤ) (ha : IsZero (P.X a)) :
    IsZero (ModuleCat.of B (Term k B P Z a q)) :=
  (BimoduleBalancedTensor.functor k B (ComplexTensor.leftTerm k B Z q)).map_isZero ha

variable (hP : ∀ a, (∀ i, p i ≠ a) → IsZero (P.X a))

include hP in
/-- The original total differential, read in any integer left degree, including
zero degrees outside the chosen finite support. -/
theorem coefficient_d_sum (n a : ℤ) (x : TotalTerm k B P p Z n) :
    coefficient k B P Z p (n+1) a (((total k B P p hp Z).d n (n+1)).hom x) =
      (show Term k B P Z a ((n+1) + -a) from
        ((ComplexTensor.column k B (right k B P) Z a).d n (n+1)).hom
          (coefficient k B P Z p n a x)) +
      ∑ i : Fin l, entryBetween k B P Z n (n+1) (p i) a rfl (x i) := by
  classical
  by_cases ha : ∃ i, p i=a
  · obtain ⟨i,rfl⟩ := ha
    erw [coefficient_at k B P Z p hp,coefficient_at k B P Z p hp]
    exact total_d_apply k B P Z p hp n (n+1) rfl x i
  · let := ModuleCat.subsingleton_of_isZero
      (term_left_isZero k B P Z a ((n+1) + -a) (hP a (by simpa only [not_exists] using ha)))
    exact Subsingleton.elim _ _

include hp in
/-- The horizontal sum has at most its immediately preceding left-degree component. -/
theorem horizontal_sum_predecessor (n a : ℤ) (x : TotalTerm k B P p Z n) :
    (∑ i : Fin l, entryBetween k B P Z n (n+1) (p i) a rfl (x i)) =
      horizontalBetween k B P Z n (n+1) (a-1) a rfl (by omega)
        (coefficient k B P Z p n (a-1) x) := by
  classical
  by_cases ha : ∃ i, p i=a-1
  · obtain ⟨i,hi⟩ := ha
    rw [Finset.sum_eq_single i]
    · have transfer (b : ℤ) (hb : b=p i) (hba : b+1=a) :
          horizontalBetween k B P Z n (n+1) b a rfl hba
            (coefficient k B P Z p n b x) =
          entryBetween k B P Z n (n+1) (p i) a rfl (x i) := by
        subst b
        rw [coefficient_at k B P Z p hp]
        unfold entryBetween
        rw [dif_pos hba]
      exact (transfer (a-1) hi.symm (by omega)).symm
    · intro j _ hji
      unfold entryBetween
      rw [dif_neg (fun h => hji (hp.injective (by omega)))]
      rfl
    · simp
  · have ha' : ∀ i, p i ≠ a-1 := by simpa only [not_exists] using ha
    rw [coefficient_outside k B P Z p n (a-1) ha',LinearMap.zero_apply,map_zero]
    apply Finset.sum_eq_zero
    intro i _
    unfold entryBetween
    rw [dif_neg (fun h => ha' i (by omega))]
    rfl

include hP in
/-- The complete finite tensor differential consists of its signed vertical term
and its immediately preceding horizontal term. -/
theorem coefficient_d (n a : ℤ) (x : TotalTerm k B P p Z n) :
    coefficient k B P Z p (n+1) a (((total k B P p hp Z).d n (n+1)).hom x) =
      (show Term k B P Z a ((n+1) + -a) from
        ((ComplexTensor.column k B (right k B P) Z a).d n (n+1)).hom
          (coefficient k B P Z p n a x)) +
      horizontalBetween k B P Z n (n+1) (a-1) a rfl (by omega)
        (coefficient k B P Z p n (a-1) x) := by
  rw [coefficient_d_sum k B P Z p hp hP,horizontal_sum_predecessor k B P Z p hp]
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTotalInsertion ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) (Z : CochainComplex (ModuleCat.{u} B) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

/-- Insert one actual left-degree component into the finite total. -/
public def insertion (n a : ℤ) : Term k B P Z a (n + -a) →ₗ[B] TotalTerm k B P p Z n := by
  classical
  exact LinearMap.pi (fun i => if h : p i=a then
    (eqToHom (congrArg (fun a => ModuleCat.of B (Term k B P Z a (n + -a))) h.symm)).hom else 0)

@[simp] theorem insertion_same (n : ℤ) (i : Fin l) (y : Term k B P Z (p i) (n + -(p i))) :
    insertion k B P Z p n (p i) y i = y := by
  classical
  simp [insertion]

theorem insertion_other (n a : ℤ) (i : Fin l) (h : p i ≠ a) (y : Term k B P Z a (n + -a)) :
    insertion k B P Z p n a y i = 0 := by
  classical
  simp only [insertion,LinearMap.pi_apply,dif_neg h,LinearMap.zero_apply]

include hp in
theorem coefficient_insertion_other (n a b : ℤ) (h : b ≠ a) (y : Term k B P Z a (n + -a)) :
    coefficient k B P Z p n b (insertion k B P Z p n a y) = 0 := by
  classical
  by_cases hb : ∃ i, p i=b
  · obtain ⟨i,rfl⟩ := hb
    rw [coefficient_at k B P Z p hp]
    exact insertion_other k B P Z p n a i h y
  · rw [coefficient_outside k B P Z p n b (by simpa only [not_exists] using hb),LinearMap.zero_apply]

variable (hP : ∀ a, (∀ i, p i ≠ a) → IsZero (P.X a))

include hp hP in
theorem coefficient_insertion_self (n a : ℤ) (y : Term k B P Z a (n + -a)) :
    coefficient k B P Z p n a (insertion k B P Z p n a y) = y := by
  classical
  by_cases ha : ∃ i, p i=a
  · obtain ⟨i,rfl⟩ := ha
    rw [coefficient_at k B P Z p hp,insertion_same]
  · let := ModuleCat.subsingleton_of_isZero
      (term_left_isZero k B P Z a (n + -a) (hP a (by simpa only [not_exists] using ha)))
    exact Subsingleton.elim _ _

include hP in
theorem coefficient_d_between (n m : ℤ) (h : n+1=m) (a : ℤ) (x : TotalTerm k B P p Z n) :
    coefficient k B P Z p m a (((total k B P p hp Z).d n m).hom x) =
      (show Term k B P Z a (m + -a) from
        ((ComplexTensor.column k B (right k B P) Z a).d n m).hom
          (coefficient k B P Z p n a x)) +
      horizontalBetween k B P Z n m (a-1) a h (by omega)
        (coefficient k B P Z p n (a-1) x) := by
  subst m
  exact coefficient_d k B P Z p hp hP n a x

include hP in
/-- A correction inserted in degree a cannot affect total coordinates above a+1. -/
theorem coefficient_d_insertion_above (n m : ℤ) (h : n+1=m) (a b : ℤ) (hab : a+1<b)
    (y : Term k B P Z a (n + -a)) :
    coefficient k B P Z p m b
      (((total k B P p hp Z).d n m).hom (insertion k B P Z p n a y)) = 0 := by
  rw [coefficient_d_between k B P Z p hp hP n m h b]
  rw [coefficient_insertion_other k B P Z p hp n a b (by omega),
    coefficient_insertion_other k B P Z p hp n a (b-1) (by omega)]
  erw [map_zero, add_zero]
  rfl

include hP in
/-- The next coordinate of the inserted correction is exactly its horizontal differential. -/
theorem coefficient_d_insertion_next (n m : ℤ) (h : n+1=m) (a b : ℤ) (hab : a+1=b)
    (y : Term k B P Z a (n + -a)) :
    coefficient k B P Z p m b
      (((total k B P p hp Z).d n m).hom (insertion k B P Z p n a y)) =
      horizontalBetween k B P Z n m a b h hab y := by
  rw [coefficient_d_between k B P Z p hp hP n m h b]
  erw [coefficient_insertion_other k B P Z p hp n a b (by omega),map_zero,zero_add]
  have transfer (c : ℤ) (hc : c=a) (hcb : c+1=b) :
      horizontalBetween k B P Z n m c b h hcb
        (coefficient k B P Z p n c (insertion k B P Z p n a y)) =
      horizontalBetween k B P Z n m a b h hab y := by
    subst c
    rw [coefficient_insertion_self k B P Z p hp hP]
  exact transfer (b-1) (by omega) (by omega)
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleFiniteRowsAcyclic ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) (Z : CochainComplex (ModuleCat.{u} B) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
variable (hP : ∀ a, (∀ i, p i ≠ a) → IsZero (P.X a))
variable (hacyc : P.Acyclic) [∀ q, Projective (Z.X q)]

include hP in
omit [∀ q, Projective (Z.X q)] in
/-- A closed total element whose higher coordinates vanish is closed in the next row. -/
theorem closed_horizontal (n a : ℤ) (x : TotalTerm k B P p Z n)
    (hx : ((total k B P p hp Z).d n (n+1)).hom x = 0)
    (hhigh : coefficient k B P Z p n (a+1) x = 0) :
    horizontalBetween k B P Z n (n+1) a (a+1) rfl rfl
      (coefficient k B P Z p n a x) = 0 := by
  have hc := congrArg (coefficient k B P Z p (n+1) (a+1)) hx
  erw [coefficient_d k B P Z p hp hP,hhigh,map_zero,zero_add,map_zero] at hc
  have transfer (b : ℤ) (hb : b=a) (hba : b+1=a+1) :
      horizontalBetween k B P Z n (n+1) b (a+1) rfl hba
        (coefficient k B P Z p n b x) =
      horizontalBetween k B P Z n (n+1) a (a+1) rfl rfl
        (coefficient k B P Z p n a x) := by
    subst b
    rfl
  rw [transfer (a+1-1) (by omega) (by omega)] at hc
  exact hc

include hP hacyc in
/-- Row-by-row elimination gives an actual preimage for every closed finite-total element. -/
theorem total_exact_of_rows (lo hi n : ℤ) (hlo : ∀ i, lo ≤ p i) (hhi : ∀ i, p i ≤ hi) :
    Function.Exact ((total k B P p hp Z).d (n-1) n).hom
      ((total k B P p hp Z).d n (n+1)).hom := by
  intro z
  constructor
  · intro hz
    let d := ((total k B P p hp Z).d (n-1) n).hom
    let e := ((total k B P p hp Z).d n (n+1)).hom
    have ed (w : TotalTerm k B P p Z (n-1)) : e (d w) = 0 :=
      congrArg (fun f => f.hom w) ((total k B P p hp Z).d_comp_d (n-1) n (n+1))
    have step (j : ℕ) : ∃ w : TotalTerm k B P p Z (n-1),
        ∀ b : ℤ, hi+1-(j : ℤ) ≤ b → coefficient k B P Z p n b (z-d w) = 0 := by
      induction j with
      | zero =>
        refine ⟨0, ?_⟩
        intro b hb
        erw [map_zero,sub_zero,coefficient_outside k B P Z p n b (by
          intro i heq
          have := hhi i
          omega),LinearMap.zero_apply]
      | succ j ih =>
        obtain ⟨w,hw⟩ := ih
        let a : ℤ := hi-(j : ℤ)
        let x := z-d w
        have hx : e x = 0 := by
          dsimp [x]
          rw [map_sub,hz,ed,sub_self]
        have hxhigh : coefficient k B P Z p n (a+1) x = 0 := hw (a+1) (by dsimp [a]; omega)
        have hc := closed_horizontal k B P Z p hp hP n a x hx hxhigh
        obtain ⟨y,hy⟩ := (horizontal_exact k B P Z hacyc n a _).mp hc
        let v := insertion k B P Z p (n-1) (a-1) y
        have hv : coefficient k B P Z p n a (d v) = coefficient k B P Z p n a x := by
          exact (coefficient_d_insertion_next k B P Z p hp hP (n-1) n (by omega)
            (a-1) a (by omega) y).trans hy
        refine ⟨w+v, ?_⟩
        intro b hb
        have hba : a ≤ b := by dsimp [a] at *; omega
        have hr : coefficient k B P Z p n b (z-d (w+v)) =
            coefficient k B P Z p n b x - coefficient k B P Z p n b (d v) := by
          dsimp [x]
          erw [map_add,map_sub,map_sub,map_add]
          abel
        rw [hr]
        by_cases hbeq : b=a
        · subst b
          rw [hv,sub_self]
        · have hbgt : a < b := lt_of_le_of_ne hba (Ne.symm hbeq)
          have hx0 := hw b (by dsimp [a] at *; omega)
          have hv0 : coefficient k B P Z p n b (d v) = 0 :=
            coefficient_d_insertion_above k B P Z p hp hP (n-1) n (by omega) (a-1) b (by omega) y
          rw [hx0,hv0,sub_self]
    obtain ⟨w,hw⟩ := step ((hi-lo).toNat+1)
    refine ⟨w, ?_⟩
    funext i
    have hwi := hw (p i) (by have := hlo i; omega)
    erw [coefficient_at k B P Z p hp] at hwi
    exact (sub_eq_zero.mp hwi).symm
  · rintro ⟨w,rfl⟩
    exact congrArg (fun f => f.hom w) ((total k B P p hp Z).d_comp_d (n-1) n (n+1))

include hP hacyc in
/-- A bounded acyclic bimodule complex tensors to an acyclic finite total with
any complex of projective left modules. The full outside B-action is retained. -/
theorem total_acyclic_of_rows (lo hi : ℤ) (hlo : ∀ i, lo ≤ p i) (hhi : ∀ i, p i ≤ hi) :
    (total k B P p hp Z).Acyclic := by
  intro n
  apply (HomologicalComplex.exactAt_iff' _ (n-1) n (n+1) (by simp) (by simp)).mpr
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    (total_exact_of_rows k B P Z p hp hP hacyc lo hi n hlo hhi)
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleAugmentationQuasiIso ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- An acyclic kernel in an actual short exact sequence makes the quotient map
an isomorphism on homology. -/
theorem shortExact_quasiIso_g (S : ShortComplex (CochainComplex (ModuleCat.{u} B) ℤ))
    (hS : S.ShortExact) (hK : S.X₁.Acyclic) : QuasiIso S.g := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz (a : ℤ) : IsZero (S.X₁.homology a) :=
    (exactAt_iff_isZero_homology _ _).mp (hK a)
  have : Mono (homologyMap S.g n) := (hS.homology_exact₂ n).mono_g_iff.mpr
    ((hz n).eq_of_src _ _)
  have : Epi (homologyMap S.g n) := (hS.homology_exact₃ n (n+1) rfl).epi_f_iff.mpr
    ((hz (n+1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable {P : BiComplex k B} {X : ModuleCat.{u} (Enveloping k B)}
variable (res : AugmentedProjective k B P X)

/-- The actual bimodule augmentation is an epimorphism of complexes. -/
theorem augmentation_epi : Epi res.augmentation := by
  let : ∀ n, Epi (res.augmentation.f n) := augmentation_epi_f res
  constructor
  intro Y f g h
  apply HomologicalComplex.Hom.ext
  funext n
  apply (cancel_epi (res.augmentation.f n)).mp
  exact congrArg (fun φ => φ.f n) h

/-- Tensoring the actual bounded resolution augmentation with a complex of
projective left modules gives a quasi-isomorphism of B-module complexes. -/
theorem augmentation_total_quasiIso (Z : CochainComplex (ModuleCat.{u} B) ℤ)
    [∀ q, Projective (Z.X q)] :
    QuasiIso (leftTotalMap res.augmentation Z res.data.degrees
      (intervalDegrees_strictMono res.data.lower res.data.upper)) := by
  let := augmentation_epi res
  let K := kernel res.augmentation
  let S : ShortComplex (BiComplex k B) :=
    ShortComplex.mk (kernel.ι res.augmentation) res.augmentation (kernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel res.augmentation }
  have hK : K.Acyclic := hS.acyclic_X₁ res.quasiIso
  have hb (a : ℤ) (ha : ∀ i, res.data.degrees i ≠ a) : IsZero (K.X a) := by
    have hz : IsZero (P.X a) := outside_interval_isZero k B P
      res.data.lower res.data.upper res.data.bounded a ha
    have : Subsingleton (P.X a) := ModuleCat.isZero_iff_subsingleton.mp hz
    have hinj := (ModuleCat.mono_iff_injective ((kernel.ι res.augmentation).f a)).mp inferInstance
    have : Subsingleton (K.X a) := ⟨fun x y => hinj (Subsingleton.elim _ _)⟩
    exact ModuleCat.isZero_of_subsingleton _
  have htK : (total k B K res.data.degrees
      (intervalDegrees_strictMono res.data.lower res.data.upper) Z).Acyclic := by
    apply total_acyclic_of_rows k B K Z res.data.degrees
      (intervalDegrees_strictMono res.data.lower res.data.upper) hb hK
      res.data.lower (res.data.lower + (res.data.upper-res.data.lower).toNat)
    · intro i
      dsimp [BoundedProjective.degrees,intervalDegrees]
      omega
    · intro i
      have := i.isLt
      dsimp [BoundedProjective.degrees,intervalDegrees]
      omega
  exact shortExact_quasiIso_g _
    (leftTotal_shortExact k B Z res.data.degrees
      (intervalDegrees_strictMono res.data.lower res.data.upper) S hS) htK
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleBarComparisonIso ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} B) :=
  HasDerivedCategory.standard (ModuleCat.{u} B)
variable {P : BiComplex k B} {X : ModuleCat.{u} (Enveloping k B)}
variable (res : AugmentedProjective k B P X)
variable (i₀ : Fin ((res.data.upper-res.data.lower).toNat+1)) (hi₀ : res.data.degrees i₀=0)

/-- The original augmentation, evaluated on the actual free bar resolution,
becomes an isomorphism in the integer derived category. -/
public instance resolvedTensorAugmentation_isIso : IsIso
    (whiskerLeft (DerivedBar.barTotalFunctor k B)
      (whiskerLeft (DerivedBar.integerExtension B)
        (whiskerRight res.tensorAugmentation DerivedCategory.Q))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Z
  let : ∀ n, Projective ((DerivedBar.barTotal k B Z).X n) :=
    DerivedBar.barTotal_projective k B Z
  let Z' := (DerivedBar.integerExtension B).obj (DerivedBar.barTotal k B Z)
  have : ∀ n, Projective (Z'.X n) := by
    intro n
    exact inferInstanceAs (Projective
      (((DerivedBar.barTotal k B Z).extend ComplexShape.embeddingDownNat).X n))
  have := augmentation_total_quasiIso res Z'
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map
    (leftTotalMap res.augmentation Z' res.data.degrees
      (intervalDegrees_strictMono res.data.lower res.data.upper))))

public instance augmentationComparisonOnChains_isIso :
    IsIso (augmentationComparisonOnChains res i₀ hi₀) := by
  unfold augmentationComparisonOnChains
  infer_instance

/-- Natural identification of the native D(B-Mod) tensor by the actual bounded
right-projective bimodule resolution and DerivedBar's genuine localized tensor,
after chainToIntegerDerived. Both outside module actions are retained. -/
public def nativeBarIso :
    DerivedBar.chainToIntegerDerived B ⋙ res.data.derived ≅
      DerivedBar.derivedTensor k B (barModule (X := X)) ⋙ DerivedBar.chainToIntegerDerived B :=
  (Localization.fullyFaithfulWhiskeringLeft (DerivedBar.chainQ B)
    (DerivedBar.chainQuasiIso B) (DerivedCategory (ModuleCat.{u} B))).preimageIso
      (asIso (augmentationComparisonOnChains res i₀ hi₀))

/-- This isomorphism uses precisely the original augmentation-induced map. -/
theorem nativeBarIso_hom : (nativeBarIso res i₀ hi₀).hom = augmentationComparison res i₀ hi₀ := rfl
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleBarIteration ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} B) :=
  HasDerivedCategory.standard (ModuleCat.{u} B)
variable {P : BiComplex k B} {X : ModuleCat.{u} (Enveloping k B)}
variable (res : AugmentedProjective k B P X)
variable (i₀ : Fin ((res.data.upper-res.data.lower).toNat+1)) (hi₀ : res.data.degrees i₀=0)

/-- Iteration of the native full-left-action integer derived endofunctor. -/
public def nativeIterate : ℕ → (DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} B))
  | 0 => 𝟭 _
  | r+1 => nativeIterate r ⋙ res.data.derived

/-- The augmentation comparison iterates naturally on the genuine localized
chain category. This identifies actual derived functors, not only vector spaces. -/
public def nativeBarIterateIso : (r : ℕ) →
    DerivedBar.chainToIntegerDerived B ⋙ nativeIterate res r ≅
      DerivedBar.derivedTensorIterate k B (barModule (X := X)) r ⋙ DerivedBar.chainToIntegerDerived B
  | 0 => (Functor.rightUnitor _) ≪≫ (Functor.leftUnitor _).symm
  | r+1 =>
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (nativeBarIterateIso r) res.data.derived ≪≫
      Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (DerivedBar.derivedTensorIterate k B (barModule (X := X)) r)
        (nativeBarIso res i₀ hi₀) ≪≫
      (Functor.associator _ _ _).symm

/-- The native iterate on an extended chain input is the manuscript's actual
recursive bar total, with the endpoint-minus-tail and signed vertical differentials. -/
public def nativeIterateMultibarIso (Z : ChainComplex (ModuleCat.{u} B) ℕ) (r : ℕ) :
    (nativeIterate res r).obj ((DerivedBar.integerQ B).obj Z) ≅
      (DerivedBar.integerQ B).obj (DerivedBar.explicitMultibar k B (barModule (X := X)) r Z) :=
  (nativeIterate res r).mapIso ((DerivedBar.chainToIntegerDerivedIso B).app Z).symm ≪≫
    (nativeBarIterateIso res i₀ hi₀ r).app ((DerivedBar.chainQ B).obj Z) ≪≫
    (DerivedBar.chainToIntegerDerived B).mapIso
      (DerivedBar.derivedIterateMultibarIso k B (barModule (X := X)) Z r) ≪≫
    (DerivedBar.chainToIntegerDerivedIso B).app _

/-- On degree-zero modules, the same native derived iteration is represented
by the actual Section 6 indexed multibar with all module actions retained. -/
public def nativeIterateIndexedIso (N : ModuleCat.{u} B) (r : ℕ) :
    (nativeIterate res r).obj ((DerivedBar.integerQ B).obj ((ChainComplex.single₀ _).obj N)) ≅
      DerivedCategory.Q.obj ((DerivedBar.integerExtension B).obj
        (DerivedBar.RecursiveTotal.indexedMultibar k B (barModule (X := X)) N r)) :=
  (nativeIterate res r).mapIso
      ((DerivedBar.chainToIntegerDerivedIso B).app ((ChainComplex.single₀ _).obj N)).symm ≪≫
    (nativeBarIterateIso res i₀ hi₀ r).app ((DerivedBar.chainQ B).obj ((ChainComplex.single₀ _).obj N)) ≪≫
    DerivedBar.integerDerivedIterateIndexedIso B k (barModule (X := X)) N r
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleBarStalk ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} B) :=
  HasDerivedCategory.standard (ModuleCat.{u} B)
variable {P : BiComplex k B} {X : ModuleCat.{u} (Enveloping k B)}
variable (res : AugmentedProjective k B P X)

/-- A support interval containing degree zero supplies the finite-total index;
this is automatic for the ordinary resolution's interval [-length,0]. -/
public def zeroDegreeIndex (hlo : res.data.lower ≤ 0) (hhi : 0 ≤ res.data.upper) :
    Fin ((res.data.upper-res.data.lower).toNat+1) :=
  Classical.choose (intervalDegrees_covers res.data.lower res.data.upper 0 ⟨hlo,hhi⟩)

theorem zeroDegreeIndex_eq (hlo : res.data.lower ≤ 0) (hhi : 0 ≤ res.data.upper) :
    res.data.degrees (zeroDegreeIndex res hlo hhi) = 0 :=
  Classical.choose_spec (intervalDegrees_covers res.data.lower res.data.upper 0 ⟨hlo,hhi⟩)

/-- The chain stalk's integer extension is the native integer stalk. -/
public def integerSingleIso (N : ModuleCat.{u} B) :
    (DerivedBar.integerQ B).obj ((ChainComplex.single₀ _).obj N) ≅
      DerivedCategory.Q.obj (singleInput B N) :=
  DerivedCategory.Q.mapIso
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat N 0 0 (by simp))

/-- Genuine native iteration on the native integer stalk, identified with the
actual Section 6 indexed multibar. No bar comparison is supplied as a premise. -/
public def nativeStalkIndexedIso (hlo : res.data.lower ≤ 0) (hhi : 0 ≤ res.data.upper)
    (N : ModuleCat.{u} B) (r : ℕ) :
    (nativeIterate res r).obj (DerivedCategory.Q.obj (singleInput B N)) ≅
      DerivedCategory.Q.obj ((DerivedBar.integerExtension B).obj
        (DerivedBar.RecursiveTotal.indexedMultibar k B (barModule (X := X)) N r)) :=
  (nativeIterate res r).mapIso (integerSingleIso N).symm ≪≫
    nativeIterateIndexedIso res (zeroDegreeIndex res hlo hhi)
      (zeroDegreeIndex_eq res hlo hhi) N r

/-- Functor iteration here is the usual repeated application of the native
integer-derived tensor on objects. -/
theorem nativeIterate_obj (r : ℕ) (Y : DerivedCategory (ModuleCat.{u} B)) :
    (nativeIterate res r).obj Y = (res.data.derived.obj^[r]) Y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change res.data.derived.obj ((nativeIterate res r).obj Y) = _
    rw [ih,Function.iterate_succ_apply']
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleResolutionBarAPI ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} B) :=
  HasDerivedCategory.standard (ModuleCat.{u} B)
variable (P : BiComplex k B) (X : ModuleCat.{u} (Enveloping k B)) (length : ℕ)
variable (ε : P ⟶ bimoduleStalk k B X) (hε : QuasiIso ε)
variable (hproj : ∀ n, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) n))
variable (hbound : ∀ n, n < -(length : ℤ) ∨ 0 < n → IsZero (P.X n))

/-- Package exactly the ordinary worker's actual bounded bimodule resolution
API. Augmentation, quasi-isomorphism, projectivity and support are all explicit. -/
public def ofNonpositiveResolution : AugmentedProjective k B P X where
  data := { lower := -(length : ℤ), upper := 0, bounded := hbound, projective := hproj }
  augmentation := ε
  quasiIso := hε


/-- Integration API for Q_X: the native integer-derived functor agrees naturally
with the genuine bar-derived functor after chainToIntegerDerived. -/
public def nonpositiveResolutionBarIso :
    DerivedBar.chainToIntegerDerived B ⋙ ((ofNonpositiveResolution P X length ε hε hproj hbound)).data.derived ≅
      DerivedBar.derivedTensor k B (barModule (X := X)) ⋙ DerivedBar.chainToIntegerDerived B :=
  nativeBarIso (ofNonpositiveResolution P X length ε hε hproj hbound) (zeroDegreeIndex (ofNonpositiveResolution P X length ε hε hproj hbound) (by dsimp [ofNonpositiveResolution]; omega) (by rfl))
    (zeroDegreeIndex_eq (ofNonpositiveResolution P X length ε hε hproj hbound) (by dsimp [ofNonpositiveResolution]; omega) (by rfl))

/-- Exact source-style F^r applied to a native degree-zero module, represented
by the genuine Section 6 indexed multibar. All comparison data is constructed. -/
public def nonpositiveResolutionPowerIso (N : ModuleCat.{u} B) (r : ℕ) :
    (((ofNonpositiveResolution P X length ε hε hproj hbound)).data.derived.obj^[r]) (DerivedCategory.Q.obj (singleInput B N)) ≅
      DerivedCategory.Q.obj ((DerivedBar.integerExtension B).obj
        (DerivedBar.RecursiveTotal.indexedMultibar k B (barModule (X := X)) N r)) :=
  (eqToIso (nativeIterate_obj (ofNonpositiveResolution P X length ε hε hproj hbound) r _)).symm ≪≫
    nativeStalkIndexedIso (ofNonpositiveResolution P X length ε hε hproj hbound) (by dsimp [ofNonpositiveResolution]; omega) (by rfl) N r
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedOrdinaryModules ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedOrdinaryModules
open SelectedFixedDiagram QuadraticEncoding SelectedOrdinaryAlgebra
open FiniteSelectionFamily

/-- The source module M(Y), supported on the first D-block and inflated to A. -/
public def Inflated (Y : S.{0}) := (representation Y).Evaluation
public instance (Y : S.{0}) : AddCommGroup (Inflated Y) :=
  inferInstanceAs (AddCommGroup (representation Y).Evaluation)
public instance (Y : S.{0}) : Module ℂ (Inflated Y) :=
  inferInstanceAs (Module ℂ (representation Y).Evaluation)
public instance (Y : S.{0}) : Module (B P) (Inflated Y) :=
  inferInstanceAs (Module (B P) (representation Y).Evaluation)
public instance (Y : S.{0}) : IsScalarTower ℂ (B P) (Inflated Y) :=
  inferInstanceAs (IsScalarTower ℂ (B P) (representation Y).Evaluation)

public abbrev firstProjection : D →+* B P := RingHom.fst _ _
public abbrev augmentationRing : A →+* D := SelectedOrdinaryAlgebra.augmentation.toRingHom
public instance (Y : S.{0}) : Module D (Inflated Y) := Module.compHom (Inflated Y) firstProjection
public instance (Y : S.{0}) : Module A (Inflated Y) :=
  Module.compHom (Inflated Y) (firstProjection.comp augmentationRing)
public instance (Y : S.{0}) : IsScalarTower ℂ D (Inflated Y) where
  smul_assoc c d x := by
    change (c • d.1) • x = c • (d.1 • x)
    exact smul_assoc c d.1 x
public instance (Y : S.{0}) : IsScalarTower ℂ A (Inflated Y) where
  smul_assoc c a x := by
    change (c • a.fst.1) • x = c • (a.fst.1 • x)
    exact smul_assoc c a.fst.1 x
public instance (Y : S.{0}) : FiniteDimensional ℂ (Inflated Y) :=
  inferInstanceAs (FiniteDimensional ℂ (representation Y).Evaluation)

public instance (Y : S.{0}) : Module.Finite A (Inflated Y) :=
  Module.Finite.of_restrictScalars_finite ℂ A (Inflated Y)

public abbrev module (Y : S.{0}) := ModuleCat.of A (Inflated Y)

/-- The actual D-action is exactly the original first B-block action. -/
theorem first_action (Y : S.{0}) (d : D) (n : Inflated Y) : d • n = d.1 • n := rfl
/-- The square-zero ideal acts by zero, as required by the bar calculation. -/
theorem ideal_annihilates (Y : S.{0}) (x : X) (n : Inflated Y) :
    (TrivSqZeroExt.inr x : A) • n = 0 := by
  change (0 : B P) • n = 0
  exact zero_smul _ _
theorem base_action (Y : S.{0}) (d : D) (n : Inflated Y) :
    (TrivSqZeroExt.inl d : A) • n = d • n := rfl

/-- Inflation preserves exactly the original module's zero criterion. -/
theorem isZero_iff (Y : S.{0}) : IsZero (module Y) ↔ Subsingleton Y.val := by
  rw [← FiniteSelectionFamily.module_zero Y]
  change IsZero (ModuleCat.of A (Inflated Y)) ↔ IsZero (FiniteSelectionFamily.module Y)
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  rfl

/-- Actual finite-dimensional modules over the one fixed A; their projective
 dimensions are the remaining homological conclusion. -/
public abbrev testModule (m : ℕ) [NeZero m] := module (test m)

theorem test_nonzero (m : ℕ) [NeZero m] : ¬ IsZero (testModule m) := by
  intro h
  have hs := (isZero_iff (test m)).mp h
  have hn := selectionIterate_test_nontrivial m 0 (NeZero.pos m)
  exact @not_subsingleton _ hn hs
end LittleFinitistic.SelectedOrdinaryModules

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.ProjectiveTail ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DerivedBar.ProjectiveTail
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : ChainComplex C ℕ)

public abbrev cyclesSequence (i : ℕ) : ShortComplex C :=
  ShortComplex.mk (K.iCycles (i+1)) (K.toCycles (i+1) i) (by
    rw [← cancel_mono (K.iCycles i), Category.assoc, K.toCycles_i,
      K.iCycles_d, zero_comp])

public def cyclesSequenceKernel (i : ℕ) :
    IsLimit (KernelFork.ofι (cyclesSequence K i).f (cyclesSequence K i).zero) := by
  refine isLimitAux _ (fun s => K.liftCycles s.ι i (by simp) ?_) ?_ ?_
  · calc
      s.ι ≫ K.d (i+1) i = (s.ι ≫ K.toCycles (i+1) i) ≫ K.iCycles i := by simp only [Category.assoc, K.toCycles_i]
      _ = 0 := by rw [show s.ι ≫ K.toCycles (i+1) i = 0 from s.condition]; simp
  · intro s
    exact K.liftCycles_i _ _ _ _
  · intro s m hm
    apply (cancel_mono (K.iCycles (i+1))).mp
    exact hm.trans (K.liftCycles_i _ _ _ _).symm

theorem cyclesSequence_exact (i : ℕ) : (cyclesSequence K i).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (cyclesSequenceKernel K i)

theorem cyclesSequence_shortExact (i : ℕ) (h : K.ExactAt i) :
    (cyclesSequence K i).ShortExact := by
  have : Epi (K.toCycles (i+1) i) := by
    have hs : (K.sc' (i+1) i ((ComplexShape.down ℕ).next i)).Exact :=
      (K.exactAt_iff' (i+1) i _ (by simp) rfl).mp h
    have hf : K.toCycles (i+1) i ≫
        (K.cyclesIsoSc' (i+1) i _ (by simp) rfl).hom =
        (K.sc' (i+1) i ((ComplexShape.down ℕ).next i)).toCycles := by
      exact K.toCycles_cyclesIsoSc'_hom _ _ _ _ _
    apply (epi_comp_iff_of_isIso (K.toCycles (i+1) i)
      (K.cyclesIsoSc' (i+1) i _ (by simp) rfl).hom).mp
    rw [hf]
    exact hs.epi_toCycles
  have : Mono (cyclesSequence K i).f := inferInstanceAs (Mono (K.iCycles (i+1)))
  have : Epi (cyclesSequence K i).g := inferInstanceAs (Epi (K.toCycles (i+1) i))
  exact ⟨cyclesSequence_exact K i⟩

/-- In an exact tail of projective terms, projective dimension drops by one
at each successive cycle. This does not identify free terms with finite length. -/
theorem cycles_projective (a g : ℕ)
    (he : ∀ i, a ≤ i → K.ExactAt i)
    (hp : ∀ i, Projective (K.X i))
    (hd : HasProjectiveDimensionLE (K.cycles a) g) :
    Projective (K.cycles (a+g)) := by
  induction g generalizing a with
  | zero => simpa using (projective_iff_hasProjectiveDimensionLE_zero _).mpr hd
  | succ g ih =>
    have hs := cyclesSequence_shortExact K a (he a le_rfl)
    have : Projective (cyclesSequence K a).X₂ := hp (a+1)
    have hnext : HasProjectiveDimensionLE (K.cycles (a+1)) g :=
      (hs.hasProjectiveDimensionLT_X₃_iff g inferInstance).mp hd
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (a+1) (fun i hi => he i (by omega)) hnext
end DerivedBar.ProjectiveTail

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.SplitProjectiveTail ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Category
namespace DerivedBar.ProjectiveTail
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {E : Type u'} [Category.{v'} E] [Abelian E]

/-- A local contracting identity forces exactness, without assumptions on the
first or third term. -/
theorem exact_of_local_contraction (S : ShortComplex C)
    (a : S.X₂ ⟶ S.X₁) (b : S.X₃ ⟶ S.X₂)
    (h : a ≫ S.f + S.g ≫ b = 𝟙 _) : S.Exact := by
  apply S.exact_iff_epi_toCycles.mpr
  have : IsSplitEpi S.toCycles := ⟨⟨{
    section_ := S.iCycles ≫ a
    id := by
      apply (cancel_mono S.iCycles).mp
      rw [Category.assoc, S.toCycles_i]
      have hh := congrArg (fun f => S.iCycles ≫ f) h
      simpa only [comp_add, Category.assoc, S.iCycles_g_assoc, zero_comp,
        add_zero, comp_id, id_comp] using hh }⟩⟩
  infer_instance

variable (K : ChainComplex C ℕ)

/-- Three adjacent split cycle sequences contract the middle degree. -/
theorem contraction_of_splittings (n : ℕ)
    (s0 : (cyclesSequence K n).Splitting)
    (s1 : (cyclesSequence K (n+1)).Splitting)
    (s2 : (cyclesSequence K (n+2)).Splitting) :
    (s1.r ≫ s2.s) ≫ K.d (n+3) (n+2) +
      K.d (n+2) (n+1) ≫ (s0.r ≫ s1.s) = 𝟙 (K.X (n+2)) := by
  have hleft : (s1.r ≫ s2.s) ≫ K.d (n+3) (n+2) =
      s1.r ≫ (cyclesSequence K (n+1)).f := by
    rw [← K.toCycles_i (n+3) (n+2)]
    change (s1.r ≫ s2.s) ≫ (cyclesSequence K (n+2)).g ≫
      (cyclesSequence K (n+1)).f = _
    simp only [Category.assoc, s2.s_g_assoc]
  have hright : K.d (n+2) (n+1) ≫ (s0.r ≫ s1.s) =
      (cyclesSequence K (n+1)).g ≫ s1.s := by
    rw [← K.toCycles_i (n+2) (n+1)]
    change ((cyclesSequence K (n+1)).g ≫ (cyclesSequence K n).f) ≫
      (s0.r ≫ s1.s) = _
    simp only [Category.assoc, s0.f_r_assoc]
  rw [hleft, hright]
  exact s1.id

/-- Every additive functor preserves exactness in such a split tail. -/
theorem map_exact_of_splittings (F : C ⥤ E) [F.Additive] (n : ℕ)
    (s0 : (cyclesSequence K n).Splitting)
    (s1 : (cyclesSequence K (n+1)).Splitting)
    (s2 : (cyclesSequence K (n+2)).Splitting) :
    ((F.mapHomologicalComplex (.down ℕ)).obj K).ExactAt (n+2) := by
  let L := (F.mapHomologicalComplex (.down ℕ)).obj K
  apply (L.exactAt_iff' (n+3) (n+2) (n+1) (by simp) (by simp)).mpr
  apply exact_of_local_contraction _ (F.map (s1.r ≫ s2.s)) (F.map (s0.r ≫ s1.s))
  change F.map (s1.r ≫ s2.s) ≫ F.map (K.d (n+3) (n+2)) +
    F.map (K.d (n+2) (n+1)) ≫ F.map (s0.r ≫ s1.s) = 𝟙 _
  rw [← F.map_comp, ← F.map_comp, ← F.map_add, contraction_of_splittings K n s0 s1 s2,
    F.map_id]

/-- A global dimension bound makes the exact projective tail split, uniformly
for every additive functor. The harmless two-degree allowance avoids boundary
conventions and suffices for finite cohomological amplitude. -/
theorem map_exact_tail (F : C ⥤ E) [F.Additive] (a g : ℕ)
    (he : ∀ i, a ≤ i → K.ExactAt i)
    (hp : ∀ i, Projective (K.X i))
    (hg : ∀ M : C, HasProjectiveDimensionLE M g)
    (n : ℕ) (hn : a+g+2 ≤ n) :
    ((F.mapHomologicalComplex (.down ℕ)).obj K).ExactAt n := by
  have hc (i : ℕ) (hi : a+g ≤ i) : Projective (K.cycles i) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      cycles_projective K (a+t) g (fun j hj => he j (by omega)) hp (hg _)
  let split (i : ℕ) (hi : a+g ≤ i) : (cyclesSequence K i).Splitting := by
    haveI : Projective (cyclesSequence K i).X₃ := hc i hi
    exact (cyclesSequence_shortExact K i (he i (by omega))).splittingOfProjective
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    map_exact_of_splittings K F (a+g+t)
      (split _ (by omega)) (split _ (by omega)) (split _ (by omega))
end DerivedBar.ProjectiveTail

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Iteration.IntegerIterateSupport ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DerivedBar.IterateSupport
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)
variable (N : ModuleCat.{u} D)

/-- The already constructed genuine derived iterate, viewed in integer degrees. -/
public abbrev object (r : ℕ) := (chainToIntegerDerived D).obj
  ((derivedTensorIterate k D X r).obj
    ((chainQ D).obj ((ChainComplex.single₀ (ModuleCat D)).obj N)))

/-- Every actual iterate is cohomologically nonpositive. This uses the proved
integer comparison and its actual nonnegative chain representative. -/
public instance isLE_zero (r : ℕ) : (object k D X N r).IsLE 0 := by
  let Z := RecursiveTotal.indexedMultibar k D X N r
  have : ((integerExtension D).obj Z).IsStrictlyLE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyLE (Z.extend ComplexShape.embeddingDownNat) 0)
  have : (DerivedCategory.Q.obj ((integerExtension D).obj Z)).IsLE 0 := inferInstance
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (integerDerivedIterateIndexedIso D k X N r).symm 0

theorem positive_homology_zero (r : ℕ) (i : ℤ) (hi : 0 < i) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) i).obj (object k D X N r)) :=
  DerivedCategory.isZero_of_isLE _ 0 i hi

/-- Nonzero actual iterates have a nonzero cohomology group in nonpositive degree. -/
theorem nonzero_homology (r : ℕ) (h : ¬ IsZero (object k D X N r)) :
    ∃ n : ℕ, ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj
      (object k D X N r)) := by
  by_contra hn
  push Not at hn
  have hz (i : ℤ) : IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) i).obj
      (object k D X N r)) := by
    by_cases hi : i ≤ 0
    · obtain ⟨n,rfl⟩ := Int.exists_eq_neg_ofNat hi
      exact hn n
    · exact positive_homology_zero k D X N r i (by omega)
  have : (object k D X N r).IsLE (-1) :=
    (DerivedCategory.isLE_iff _ _).mpr (fun i _ => hz i)
  have : (object k D X N r).IsGE 0 :=
    (DerivedCategory.isGE_iff _ _).mpr (fun i _ => hz i)
  apply h
  apply (IsZero.iff_id_eq_zero _).mpr
  exact DerivedCategory.TStructure.t.zero (𝟙 _) (-1) 0 (by omega)
end DerivedBar.IterateSupport

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Iteration.FiniteIntegerIterate ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum
namespace DerivedBar.IterateSupport
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)
local instance (N : ModuleCat.{u} D) : Module k N := BimoduleTensor.scalarModule k D N
local instance (N : ModuleCat.{u} D) : IsScalarTower k D N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable [FiniteDimensional k D] [FiniteDimensional k X]
variable (N : ModuleCat.{u} D) [FiniteDimensional k N]

public instance tensor_finite {n r : ℕ} (p : Multibar.Indexed.Shape n r) :
    FiniteDimensional k (Multibar.Indexed.tensor k D X N p) := by
  induction p with
  | nil => exact inferInstanceAs (FiniteDimensional k N)
  | base p ih =>
    let := ih
    exact inferInstanceAs (FiniteDimensional k (D ⊗[k] Multibar.Indexed.tensor k D X N p))
  | ideal p ih =>
    let := ih
    exact inferInstanceAs (FiniteDimensional k (X ⊗[k] Multibar.Indexed.tensor k D X N p))

public instance indexed_finite (r n : ℕ) : FiniteDimensional k
    ((ModuleCat.restrictScalars (algebraMap k D)).obj
      ((RecursiveTotal.indexedMultibar k D X N r).X n)) := by
  let V := ⨁ p : Multibar.Indexed.Shape (r+n) r,
    Multibar.Indexed.outerTensor k D X N p
  have : Module.Finite k V := inferInstance
  have : Module.Finite D V := Module.Finite.of_restrictScalars_finite k D V
  have : Module.Finite D ((ModuleCat.restrictScalars (algebraMap k D)).obj
      ((RecursiveTotal.indexedMultibar k D X N r).X n)) :=
    inferInstanceAs (Module.Finite D V)
  have : IsScalarTower k D ((ModuleCat.restrictScalars (algebraMap k D)).obj
      ((RecursiveTotal.indexedMultibar k D X N r).X n)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact Module.Finite.trans D ((ModuleCat.restrictScalars (algebraMap k D)).obj
    ((RecursiveTotal.indexedMultibar k D X N r).X n))

omit [FiniteDimensional k D] in
/-- Homology is a quotient of a subspace of the term in that degree. -/
theorem homology_finite {ι : Type*} (c : ComplexShape ι)
    (Z : HomologicalComplex (ModuleCat.{u} D) c) (i : ι)
    [FiniteDimensional k ((ModuleCat.restrictScalars (algebraMap k D)).obj (Z.X i))] :
    FiniteDimensional k ((ModuleCat.restrictScalars (algebraMap k D)).obj (Z.homology i)) := by
  let F := ModuleCat.restrictScalars (algebraMap k D)
  have : FiniteDimensional k (F.obj (Z.sc i).X₂) :=
    inferInstanceAs (FiniteDimensional k ((ModuleCat.restrictScalars (algebraMap k D)).obj (Z.X i)))
  have : FiniteDimensional k (F.obj (Z.sc i).cycles) :=
    FiniteDimensional.of_injective (F.map (Z.sc i).iCycles).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact FiniteDimensional.of_surjective (F.map (Z.sc i).homologyπ).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

/-- Actual cohomology of every derived iterate is finite-dimensional in every degree. -/
theorem cohomology_finite (r : ℕ) (i : ℤ) : FiniteDimensional k
    ((ModuleCat.restrictScalars (algebraMap k D)).obj
      ((DerivedCategory.homologyFunctor (ModuleCat D) i).obj (object k D X N r))) := by
  let F := ModuleCat.restrictScalars (algebraMap k D)
  by_cases hi : i ≤ 0
  · obtain ⟨n,rfl⟩ := Int.exists_eq_neg_ofNat hi
    let Z := RecursiveTotal.indexedMultibar k D X N r
    let e := (DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).mapIso
      (integerDerivedIterateIndexedIso D k X N r) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat D) (-(n : ℤ))).app
        ((integerExtension D).obj Z) ≪≫ integerExtensionHomologyIso D Z n
    have : FiniteDimensional k (F.obj (Z.homology n)) :=
      homology_finite k D (.down ℕ) Z n
    exact FiniteDimensional.of_injective (F.map e.hom).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  · have hz := Functor.map_isZero F (positive_homology_zero k D X N r i (by omega))
    have := ModuleCat.isZero_iff_subsingleton.mp hz
    infer_instance
end DerivedBar.IterateSupport

end

end OAI
end

namespace OAI.Finitistic
noncomputable section
open scoped TensorProduct
open CategoryTheory
public def _milestoneProp_8 : Prop := ∀ (m : ℕ) [NeZero m], ¬ CategoryTheory.Limits.IsZero (OAI.LittleFinitistic.SelectedOrdinaryModules.testModule m)
end
end OAI.Finitistic

namespace OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.Finitistic._milestoneProp_8
def H2 : Prop := OAI.Finitistic._milestoneProp_1 → OAI.Finitistic._milestoneProp_2 → OAI.Finitistic._milestoneProp_3 → OAI.Finitistic._milestoneProp_4 → OAI.Finitistic._milestoneProp_5 → OAI.Finitistic._milestoneProp_6 → OAI.Finitistic._milestoneProp_7 → OAI.Finitistic._milestoneProp_8 → ∃ (K : Type) (_ : CommRing K) (A : Type) (_ : Ring A) (_ : Algebra K A), IsNoetherianRing K ∧ ringKrullDim K < ⊤ ∧ Module.Finite K A ∧ OMA.S_mo_438166.littleFinitisticDimension A = ⊤
theorem main : H1 → H2 → OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h hm1 hm2 hm3 hm4 hm5 hm6 hm7 => h hm1 hm2 hm3 hm4 hm5 hm6 hm7 hk
end OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
