import OMAReductions.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.Algebra.Finitistic.Bar.CoproductHomotopy ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
namespace DerivedBar

section
universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasColimitsOfShape (Discrete ℕ) C] {ι : Type w} {c : ComplexShape ι}
  (F : Discrete ℕ ⥤ HomologicalComplex C c) (s : Cocone F) (hs : IsColimit s)
  {Y : HomologicalComplex C c} (f g : s.pt ⟶ Y)
  (h : ∀ r, Homotopy (s.ι.app r ≫ f) (s.ι.app r ≫ g))

def coproductHomotopyHom (i j : ι) : s.pt.X i ⟶ Y.X j :=
  (isColimitOfPreserves (HomologicalComplex.eval C c i) hs).desc
    { pt := Y.X j, ι := Discrete.natTrans (fun r => (h r).hom i j) }

theorem ι_coproductHomotopyHom (i j : ι) (r : Discrete ℕ) :
    (s.ι.app r).f i ≫ coproductHomotopyHom F s hs f g h i j = (h r).hom i j :=
  (isColimitOfPreserves (HomologicalComplex.eval C c i) hs).fac _ r

theorem ι_coproductHomotopyHom_assoc (i j : ι) (r : Discrete ℕ) {Z : C}
    (k : Y.X j ⟶ Z) :
    (s.ι.app r).f i ≫ coproductHomotopyHom F s hs f g h i j ≫ k = (h r).hom i j ≫ k := by
  rw [← Category.assoc, ι_coproductHomotopyHom]

/-- Homotopies out of the summands assemble through the actual degreewise
coproduct, so equality after the homotopy quotient is still detected summandwise. -/
def coproductHomotopy : Homotopy f g where
  hom := coproductHomotopyHom F s hs f g h
  zero i j hij := by
    apply (isColimitOfPreserves (HomologicalComplex.eval C c i) hs).hom_ext
    intro r
    change (s.ι.app r).f i ≫ coproductHomotopyHom F s hs f g h i j = _
    erw [ι_coproductHomotopyHom, CategoryTheory.Limits.comp_zero]
    exact (h r).zero i j hij
  comm i := by
    apply (isColimitOfPreserves (HomologicalComplex.eval C c i) hs).hom_ext
    intro r
    change (s.ι.app r).f i ≫ f.f i = (s.ι.app r).f i ≫
      (s.pt.d i (c.next i) ≫ coproductHomotopyHom F s hs f g h (c.next i) i +
       coproductHomotopyHom F s hs f g h i (c.prev i) ≫ Y.d (c.prev i) i + g.f i)
    simp only [Preadditive.comp_add]
    erw [(s.ι.app r).comm_assoc i (c.next i)]
    rw [ι_coproductHomotopyHom, ι_coproductHomotopyHom_assoc]
    exact (h r).comm i

end
universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasColimitsOfShape (Discrete ℕ) C] {ι : Type w} {c : ComplexShape ι}
  (F : Discrete ℕ ⥤ HomologicalComplex C c) (s : Cocone F) (hs : IsColimit s)

def homotopyCoconeLift (t : Cocone (F ⋙ (HomotopyCategory.quotient C c))) : Cocone F where
  pt := t.pt.as
  ι := Discrete.natTrans (fun r => (t.ι.app r).out)

/-- The actual coproduct survives the homotopy quotient. Both existence and
uniqueness are proved; the latter assembles the component homotopies. -/
def homotopyCoproductIsColimit : IsColimit (((HomotopyCategory.quotient C c)).mapCocone s) where
  desc t := ((HomotopyCategory.quotient C c)).map (hs.desc (homotopyCoconeLift F t))
  fac t r := by
    change ((HomotopyCategory.quotient C c)).map (s.ι.app r) ≫ ((HomotopyCategory.quotient C c)).map (hs.desc (homotopyCoconeLift F t)) = _
    rw [← Functor.map_comp, hs.fac]
    exact HomotopyCategory.quotient_map_out _
  uniq t m hm := by
    have h : Homotopy m.out (hs.desc (homotopyCoconeLift F t)) :=
      coproductHomotopy F s hs m.out (hs.desc (homotopyCoconeLift F t)) (fun r =>
        HomotopyCategory.homotopyOfEq _ _ (by
          erw [hs.fac]
          have hmr := hm r
          change ((HomotopyCategory.quotient C c)).map (s.ι.app r) ≫ m = t.ι.app r at hmr
          erw [Functor.map_comp, HomotopyCategory.quotient_map_out]
          exact hmr.trans (HomotopyCategory.quotient_map_out _).symm))
    exact (HomotopyCategory.quotient_map_out m).symm.trans
      (HomotopyCategory.eq_of_homotopy _ _ h)
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.CoproductHomBijections ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace DerivedBar
universe u v u' v'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (G : C ⥤ D) [G.EssSurj] (F : Discrete ℕ ⥤ C) (s : Cocone F) (hs : IsColimit s)
  (hp : ∀ T : C, Function.Bijective (G.map : (s.pt ⟶ T) → (G.obj s.pt ⟶ G.obj T)))
  (hF : ∀ (r : Discrete ℕ) (T : C),
    Function.Bijective (G.map : (F.obj r ⟶ T) → (G.obj (F.obj r) ⟶ G.obj T)))

def homBijectionCoconeLift (t : Cocone (F ⋙ G)) : Cocone F where
  pt := G.objPreimage t.pt
  ι := Discrete.natTrans (fun r =>
    (Equiv.ofBijective _ (hF r (G.objPreimage t.pt))).symm
      (t.ι.app r ≫ (G.objObjPreimageIso t.pt).inv))

theorem homBijectionCoconeLift_map (t : Cocone (F ⋙ G)) (r : Discrete ℕ) :
    G.map ((homBijectionCoconeLift G F hF t).ι.app r) =
      t.ι.app r ≫ (G.objObjPreimageIso t.pt).inv :=
  (Equiv.ofBijective _ (hF r (G.objPreimage t.pt))).apply_symm_apply _

/-- A coproduct's full Hom universal property transfers through an essentially
surjective functor when Hom is bijective on its summands and its point. -/
def mapCoproductOfHomBijections : IsColimit (G.mapCocone s) where
  desc t := G.map (hs.desc (homBijectionCoconeLift G F hF t)) ≫ (G.objObjPreimageIso t.pt).hom
  fac t r := by
    change G.map (s.ι.app r) ≫ G.map (hs.desc (homBijectionCoconeLift G F hF t)) ≫
      (G.objObjPreimageIso t.pt).hom = t.ι.app r
    erw [← Category.assoc, ← Functor.map_comp, hs.fac, homBijectionCoconeLift_map]
    change (t.ι.app r ≫ (G.objObjPreimageIso t.pt).inv) ≫ (G.objObjPreimageIso t.pt).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  uniq t m hm := by
    let e := G.objObjPreimageIso t.pt
    let u := (Equiv.ofBijective _ (hp (G.objPreimage t.pt))).symm (m ≫ e.inv)
    have hu : G.map u=m ≫ e.inv :=
      (Equiv.ofBijective _ (hp (G.objPreimage t.pt))).apply_symm_apply _
    have heq : u=hs.desc (homBijectionCoconeLift G F hF t) := by
      apply hs.hom_ext
      intro r
      erw [hs.fac]
      apply (hF r (G.objPreimage t.pt)).injective
      have hmr := hm r
      change G.map (s.ι.app r) ≫ m = t.ι.app r at hmr
      have hleft : G.map (s.ι.app r ≫ u) = t.ι.app r ≫ e.inv := by
        rw [Functor.map_comp, hu, ← Category.assoc, hmr]
      exact hleft.trans (homBijectionCoconeLift_map G F hF t r).symm
    calc
      m = G.map u ≫ e.hom := by rw [hu]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := by rw [heq]; rfl
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.KProjectiveCoproduct ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
namespace DerivedBar
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasColimitsOfShape (Discrete ℕ) C] [HasDerivedCategory.{w} C]
  (F : Discrete ℕ ⥤ CochainComplex C ℤ) (s : Cocone F) (hs : IsColimit s)
  [s.pt.IsKProjective] [∀ r, (F.obj r).IsKProjective]

/-- An actual coproduct of K-projective cochain complexes with K-projective
coproduct object remains a coproduct in the genuine derived category. -/
def kProjectiveCoproductIsColimit : IsColimit (DerivedCategory.Q.mapCocone s) := by
  let H := HomotopyCategory.quotient C (.up ℤ)
  let hsH := homotopyCoproductIsColimit F s hs
  let hsD := mapCoproductOfHomBijections DerivedCategory.Qh (F ⋙ H) (H.mapCocone s) hsH
    (fun T => CochainComplex.IsKProjective.Qh_map_bijective s.pt T)
    (fun r T => CochainComplex.IsKProjective.Qh_map_bijective (F.obj r) T)
  letI : PreservesColimit F (H ⋙ DerivedCategory.Qh) :=
    preservesColimit_of_preserves_colimit_cocone hs hsD
  letI : PreservesColimit F (DerivedCategory.Q : CochainComplex C ℤ ⥤ _) :=
    preservesColimit_of_natIso F (DerivedCategory.quotientCompQhIso C)
  exact isColimitOfPreserves DerivedCategory.Q hs
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.ExtensionColimits ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
namespace DerivedBar
universe u v w w' z z'
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c')

/-- Evaluation of extension at an index in its image is the original evaluation,
naturally on all complexes and chain maps. -/
def extensionEvalIso (i : ι) (j : ι') (h : e.f i=j) :
    e.extendFunctor C ⋙ HomologicalComplex.eval C c' j ≅ HomologicalComplex.eval C c i :=
  NatIso.ofComponents (fun K => K.extendXIso e h) (by
    intro K L f
    change (HomologicalComplex.extendMap f e).f j ≫ (L.extendXIso e h).hom =
      (K.extendXIso e h).hom ≫ f.f i
    rw [HomologicalComplex.extendMap_f f e h]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Extension by zero preserves the actual colimit, proved degreewise including
the zero degrees. In particular it preserves the count coproduct. -/
theorem extensionPreservesColimit {J : Type z} [Category.{z'} J] [HasColimitsOfShape J C]
    (F : J ⥤ HomologicalComplex C c) : PreservesColimit F (e.extendFunctor C) := by
  classical
  apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
  apply HomologicalComplex.isColimitOfEval
  intro j
  by_cases hj : ∃ i, e.f i=j
  · let i := hj.choose
    have hi : e.f i=j := hj.choose_spec
    letI : PreservesColimit F (e.extendFunctor C ⋙ HomologicalComplex.eval C c' j) :=
      preservesColimit_of_natIso F (extensionEvalIso e i j hi).symm
    exact isColimitOfPreserves (e.extendFunctor C ⋙ HomologicalComplex.eval C c' j) (colimit.isColimit F)
  · refine { desc := fun t => 0, fac := ?_, uniq := ?_ }
    · intro t obj
      exact ((F.obj obj).isZero_extend_X e j (not_exists.mp hj)).eq_of_src _ _
    · intro t m hm
      exact ((colimit F).isZero_extend_X e j (not_exists.mp hj)).eq_of_src _ _
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.DerivedCountCoproduct ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex TrivSqZeroExt
noncomputable section
namespace DerivedBar
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]
  [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]
  (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = 0)
local instance derivedCountCoproductHasDerivedCategory :
    HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- The original count direct sum, with its original inclusions, is an actual
coproduct after passing to the genuine integer derived category. -/
def derivedCountCoproductIsColimit :
    IsColimit ((integerQ D).mapCocone (directSumComplexCocone D (SquareZero.twoSidedWeightComplex k D X N hN))) := by
  letI : PreservesColimit (Discrete.functor (SquareZero.twoSidedWeightComplex k D X N hN)) (integerExtension D) :=
    extensionPreservesColimit ComplexShape.embeddingDownNat (Discrete.functor (SquareZero.twoSidedWeightComplex k D X N hN))
  let s := (integerExtension D).mapCocone (directSumComplexCocone D (SquareZero.twoSidedWeightComplex k D X N hN))
  let hs := isColimitOfPreserves (integerExtension D) (directSumComplexIsColimit D (SquareZero.twoSidedWeightComplex k D X N hN))
  letI : s.pt.IsKProjective := integerCountSum_isKProjective k D X N hN
  letI (r : Discrete ℕ) : (((Discrete.functor (SquareZero.twoSidedWeightComplex k D X N hN)) ⋙ integerExtension D).obj r).IsKProjective :=
    integerCount_isKProjective k D X N hN r.as
  exact kProjectiveCoproductIsColimit ((Discrete.functor (SquareZero.twoSidedWeightComplex k D X N hN)) ⋙ integerExtension D) s hs
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.DerivedBarCoproduct ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- The actual discrete diagram of genuine shifted finite derived tensor iterates. -/
def shiftedIterateDiagram : Discrete ℕ ⥤ DerivedCategory (ModuleCat.{u} D) :=
  Discrete.functor (fun r : ℕ =>
    ((chainToIntegerDerived D).obj
      ((derivedTensorIterate k D X r).obj ((chainQ D).obj (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N))))⟦(r:ℤ)⟧)

def shiftedIterateCountIso : shiftedIterateDiagram k D X N ≅
    Discrete.functor (SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) ⋙ integerQ D :=
  Discrete.natIso (fun r => derivedIterateWeightShiftIso k D X N r.as)

def shiftedIterateCocone : Cocone (shiftedIterateDiagram k D X N) :=
  (Cocone.precompose (shiftedIterateCountIso k D X N).hom).obj
    ((integerQ D).mapCocone (directSumComplexCocone D (SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N))))

/-- Both existence and uniqueness in the derived coproduct universal property
hold for the shifted iterates, without assuming a central splitting theorem. -/
def shiftedIterateIsColimit : IsColimit (shiftedIterateCocone k D X N) :=
  (IsColimit.precomposeHomEquiv (shiftedIterateCountIso k D X N) _).symm
    (derivedCountCoproductIsColimit k D X N (inflated_ideal_zero D X N))

instance hasColimitShiftedIterates : HasColimit (shiftedIterateDiagram k D X N) :=
  ⟨⟨_, shiftedIterateIsColimit k D X N⟩⟩

/-- Manuscript prop:bar-splitting, eq:bar-splitting: the balanced tensor of
D with the verified free A-bar resolution is isomorphic, in the genuine
integer derived category, to the actual coproduct of (F^r N)[r]. -/
def derivedBarSplitting :
    (integerQ D).obj (tensorBarComplex k (TrivSqZeroExt D X) D N (fstHom k D X)) ≅
      colimit (shiftedIterateDiagram k D X N) :=
  (integerQ D).mapIso (SquareZero.tensorCountSplitting k D X N
    (inflated_ideal_zero D X N)) ≪≫
  (shiftedIterateIsColimit k D X N).coconePointUniqueUpToIso
    (colimit.isColimit (shiftedIterateDiagram k D X N))
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.BalancedTensorFunctor ===
section
namespace OAI
open CategoryTheory TensorProduct
open scoped TensorProduct
noncomputable section
namespace DerivedBar.Balanced
universe u
variable {k A D : Type u} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
  (f : A →ₐ[k] D)

local instance (V : ModuleCat.{u} A) : Module k V := BimoduleTensor.scalarModule k A V
local instance (V : ModuleCat.{u} A) : IsScalarTower k A V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

def tensorFunctor : ModuleCat.{u} A ⥤ ModuleCat.{u} D where
  obj V := ModuleCat.of D (tensor f V)
  map h := ModuleCat.ofHom (map f _ _ h.hom)
  map_id V := ModuleCat.hom_ext (map_id f V)
  map_comp h g := ModuleCat.hom_ext (map_comp f _ _ _ h.hom g.hom)

instance tensorFunctor_additive : (tensorFunctor f).Additive where
  map_add := by
    intro V W h g
    apply ModuleCat.hom_ext
    apply (relations f V).linearMap_qext
    apply AlgebraTensorModule.ext
    intro d v
    change quotient f W (d ⊗ₜ[k] (h.hom v + g.hom v)) =
      quotient f W (d ⊗ₜ[k] h.hom v) + quotient f W (d ⊗ₜ[k] g.hom v)
    rw [TensorProduct.tmul_add, map_add]

def tensorFunctorObjIso (V : Type u) [AddCommGroup V] [Module k V]
    [Module A V] [IsScalarTower k A V] :
    (tensorFunctor f).obj (ModuleCat.of A V) ≅ ModuleCat.of D (tensor f V) := by
  have h := BimoduleTensor.scalarModule_eq k A V
  cases h
  exact Iso.refl _

theorem tensorFunctorObjIso_natural (V W : Type u)
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
    (h : V →ₗ[A] W) :
    (tensorFunctor f).map (ModuleCat.ofHom h) ≫ (tensorFunctorObjIso f W).hom =
      (tensorFunctorObjIso f V).hom ≫ ModuleCat.ofHom (map f V W h) := by
  have hV := BimoduleTensor.scalarModule_eq k A V
  have hW := BimoduleTensor.scalarModule_eq k A W
  cases hV
  cases hW
  rfl

variable (N : Type u) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

def resolvedTensorIso :
    ((tensorFunctor f).mapHomologicalComplex (.down ℕ)).obj
      (DerivedBar.projectiveResolution k A N).complex ≅ tensorBarComplex k A D N f :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => tensorFunctorObjIso f (DerivedBar.term k A N (n+1)))
    (by
      intro i j hij
      change j+1=i at hij
      subst i
      rw [show (tensorBarComplex k A D N f).d (j+1) j =
        ModuleCat.ofHom (map f _ _ (DerivedBar.differential k A N (j+1))) from by
          dsimp only [tensorBarComplex]; exact ChainComplex.of_d _ _ j]
      rw [show (((tensorFunctor f).mapHomologicalComplex (.down ℕ)).obj
          (DerivedBar.projectiveResolution k A N).complex).d (j+1) j =
        (tensorFunctor f).map (ModuleCat.ofHom (DerivedBar.differential k A N (j+1))) from by
          dsimp only [DerivedBar.projectiveResolution, DerivedBar.complex, Functor.mapHomologicalComplex_obj_d]
          exact congrArg (tensorFunctor f).map (by dsimp only [HomologicalComplex.d]; exact ChainComplex.of_d _ _ j)]
      exact (tensorFunctorObjIso_natural f (DerivedBar.term k A N (j+1+1))
        (DerivedBar.term k A N (j+1)) (DerivedBar.differential k A N (j+1))).symm)

/-- The left-derived balanced tensor functor is computed by exactly the
original tensorBarComplex, via the proved free bar projective resolution. -/
def tensorBarComputesLeftDerived :
    (tensorFunctor f).leftDerivedToHomotopyCategory.obj (ModuleCat.of A N) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} D) (.down ℕ)).obj (tensorBarComplex k A D N f) :=
  (DerivedBar.projectiveResolution k A N).isoLeftDerivedToHomotopyCategoryObj (tensorFunctor f) ≪≫
    (HomotopyCategory.quotient (ModuleCat.{u} D) (.down ℕ)).mapIso (resolvedTensorIso f N)

def tensorBarHomologyIso (i : ℕ) :
    ((tensorFunctor f).leftDerived i).obj (ModuleCat.of A N) ≅
      (tensorBarComplex k A D N f).homology i :=
  (DerivedBar.projectiveResolution k A N).isoLeftDerivedObj (tensorFunctor f) i ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} D) (.down ℕ) i).mapIso (resolvedTensorIso f N)
end DerivedBar.Balanced

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.DerivedTensorBarSplitting ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TrivSqZeroExt
noncomputable section
namespace DerivedBar
universe u
variable (D : Type u) [Ring D]
local instance derivedTensorBarSplittingHasDerivedCategory :
    HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- Extension of the nonnegative homotopy category followed by the genuine
integer derived localization. -/
abbrev homotopyToIntegerDerived : HomotopyCategory (ModuleCat.{u} D) (.down ℕ) ⥤
    DerivedCategory (ModuleCat.{u} D) :=
  ComplexShape.embeddingDownNat.extendHomotopyFunctor (ModuleCat.{u} D) ⋙ DerivedCategory.Qh

def homotopyToIntegerDerivedIso (K : ChainComplex (ModuleCat.{u} D) ℕ) :
    (homotopyToIntegerDerived D).obj ((HomotopyCategory.quotient _ _).obj K) ≅
      (integerQ D).obj K :=
  (DerivedCategory.quotientCompQhIso (ModuleCat.{u} D)).app ((integerExtension D).obj K)

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [Algebra k D]
  (f : A →ₐ[k] D)

/-- The actual left-derived balanced base-change functor on modules, viewed
in the integer derived category. -/
abbrev derivedBaseChange : ModuleCat.{u} A ⥤ DerivedCategory (ModuleCat.{u} D) :=
  (Balanced.tensorFunctor f).leftDerivedToHomotopyCategory ⋙ homotopyToIntegerDerived D

def derivedBaseChangeBarIso (N : Type u) [AddCommGroup N] [Module k N]
    [Module A N] [IsScalarTower k A N] :
    (derivedBaseChange D f).obj (ModuleCat.of A N) ≅
      (integerQ D).obj (tensorBarComplex k A D N f) :=
  (homotopyToIntegerDerived D).mapIso (Balanced.tensorBarComputesLeftDerived f N) ≪≫
    homotopyToIntegerDerivedIso D _
end DerivedBar
namespace DerivedBar.ParityBridge
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- The actual left-derived D tensor over A is the actual categorical
coproduct of genuine shifted derived iterates. This proves the manuscript's
bar-splitting proposition; projective-dimension detection is a separate result. -/
def derivedTensorBarSplitting :
    (derivedBaseChange D (fstHom k D X)).obj (ModuleCat.of (TrivSqZeroExt D X) N) ≅
      colimit (shiftedIterateDiagram k D X N) :=
  derivedBaseChangeBarIso D (fstHom k D X) N ≪≫ derivedBarSplitting k D X N
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.CountRetracts ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex TrivSqZeroExt
open scoped DirectSum
noncomputable section
namespace DerivedBar
universe u
variable (D : Type u) [Ring D]

/-- Projection from the original chain direct sum to its r-th complex. -/
def directSumComplexProjection (S : ℕ → ChainComplex (ModuleCat.{u} D) ℕ) (r : ℕ) :
    directSumComplex S ⟶ S r where
  f n := ModuleCat.ofHom (DirectSum.component D ℕ (fun s => (S s).X n) r)
  comm' i j hij := by
    change j+1=i at hij
    subst i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    simp only [directSumComplex, ChainComplex.of_d, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom]
    rfl

@[simp] theorem directSumComplex_inclusion_projection
    (S : ℕ → ChainComplex (ModuleCat.{u} D) ℕ) (r : ℕ) :
    directSumComplexInclusion D S r ≫ directSumComplexProjection D S r = 𝟙 (S r) := by
  ext degree value
  change DirectSum.component D ℕ (fun summand => (S summand).X degree) r
    (DirectSum.lof D ℕ (fun summand => (S summand).X degree) r value) = value
  exact DirectSum.component.lof_self D (M := fun summand => (S summand).X degree) r value

end DerivedBar
namespace DerivedBar.ParityBridge

private theorem mapped_retract {C E : Type*} [Category C] [Category E]
    (F : C ⥤ E) {V W : C} {U T : E} (e : U ≅ F.obj V) (f : T ≅ F.obj W)
    (i : V ⟶ W) (p : W ⟶ V) (h : i ≫ p = 𝟙 V) :
    (e.hom ≫ F.map i ≫ f.inv) ≫ (f.hom ≫ F.map p ≫ e.inv) = 𝟙 U := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, h, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.hom_inv_id]

universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance countRetractsScalarModule (V : ModuleCat D) : Module k V :=
  BimoduleTensor.scalarModule k D V
local instance countRetractsScalarTower (V : ModuleCat D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat D)
local instance countRetractsInflatedModule : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance countRetractsInflatedScalarTower : IsScalarTower k (TrivSqZeroExt D X) N :=
  IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)
local instance countRetractsHasDerivedCategory : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- The original count subcomplex included into the actual balanced tensor bar. -/
def countTensorBarInclusion (r : ℕ) : (SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r ⟶ (tensorBarComplex k (TrivSqZeroExt D X) D N (fstHom k D X)) :=
  directSumComplexInclusion D (SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r ≫
    (SquareZero.tensorCountSplitting k D X N (inflated_ideal_zero D X N)).inv

def countTensorBarProjection (r : ℕ) : (tensorBarComplex k (TrivSqZeroExt D X) D N (fstHom k D X)) ⟶ (SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r :=
  (SquareZero.tensorCountSplitting k D X N (inflated_ideal_zero D X N)).hom ≫
    directSumComplexProjection D (SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r

@[simp] theorem countTensorBar_retract (r : ℕ) :
    countTensorBarInclusion k D X N r ≫ countTensorBarProjection k D X N r = 𝟙 ((SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r) := by
  simp only [countTensorBarInclusion, countTensorBarProjection, Category.assoc,
    Iso.inv_hom_id_assoc, directSumComplex_inclusion_projection]

/-- The genuine shifted iterate included into actual left-derived base change. -/
def shiftedIterateInclusion (r : ℕ) :
    (shiftedIterateDiagram k D X N).obj ⟨r⟩ ⟶
      (derivedBaseChange D (fstHom k D X)).obj (ModuleCat.of (TrivSqZeroExt D X) N) :=
  (derivedIterateWeightShiftIso k D X N r).hom ≫
    (integerQ D).map (countTensorBarInclusion k D X N r) ≫
      (derivedBaseChangeBarIso D (fstHom k D X) N).inv

def shiftedIterateProjection (r : ℕ) :
    (derivedBaseChange D (fstHom k D X)).obj (ModuleCat.of (TrivSqZeroExt D X) N) ⟶
      (shiftedIterateDiagram k D X N).obj ⟨r⟩ :=
  (derivedBaseChangeBarIso D (fstHom k D X) N).hom ≫
    (integerQ D).map (countTensorBarProjection k D X N r) ≫
      (derivedIterateWeightShiftIso k D X N r).inv

@[simp] theorem shiftedIterate_retract (r : ℕ) :
    shiftedIterateInclusion k D X N r ≫ shiftedIterateProjection k D X N r =
      𝟙 ((shiftedIterateDiagram k D X N).obj ⟨r⟩) := by
  exact mapped_retract (integerQ D) (derivedIterateWeightShiftIso k D X N r)
    (derivedBaseChangeBarIso D (fstHom k D X) N) _ _ (countTensorBar_retract k D X N r)
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.DirectSumExactness ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped DirectSum
noncomputable section
namespace DerivedBar
universe u
variable (D : Type u) [Ring D]
  (S : ℕ → ChainComplex (ModuleCat.{u} D) ℕ)

theorem directSumComplex_d (i j : ℕ) :
    ((directSumComplex S).d i j).hom = DirectSum.lmap (fun r => ((S r).d i j).hom) := by
  by_cases h : j+1=i
  · subst i
    simp only [directSumComplex, ChainComplex.of_d, ModuleCat.hom_ofHom]
    rfl
  · have hrel : ¬ (ComplexShape.down ℕ).Rel i j := h
    rw [(directSumComplex S).shape i j hrel]
    have hf : (fun r => ((S r).d i j).hom) = (fun r => (0 : (S r).X i →ₗ[D] (S r).X j)) := by
      funext r
      rw [(S r).shape i j hrel, ModuleCat.hom_zero]
    rw [hf]
    apply LinearMap.ext
    intro v
    apply DFinsupp.ext
    intro r
    rfl

/-- The original componentwise direct sum is exact at a degree whenever every
summand is exact there. This includes the degree-zero boundary. -/
theorem directSumComplex_exactAt (n : ℕ) (h : ∀ r, (S r).ExactAt n) :
    (directSumComplex S).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change LinearMap.range (((directSumComplex S).d ((ComplexShape.down ℕ).prev n) n).hom) =
    LinearMap.ker (((directSumComplex S).d n ((ComplexShape.down ℕ).next n)).hom)
  erw [directSumComplex_d, directSumComplex_d, DirectSum.range_lmap, DirectSum.ker_lmap]
  congr 2
  funext r
  exact ShortComplex.Exact.moduleCat_range_eq_ker (h r)

theorem directSumComplex_homology_zero (n : ℕ) (h : ∀ r, IsZero ((S r).homology n)) :
    IsZero ((directSumComplex S).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact directSumComplex_exactAt D S n
    (fun r => (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (h r))
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.CountHomologyDetection ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex TrivSqZeroExt
noncomputable section
namespace DerivedBar
universe u v w z

theorem nonzero_of_functor_retract {C : Type u} [Category.{v} C]
    {E : Type w} [Category.{z} E] [HasZeroMorphisms E]
    (F : C ⥤ E) {V W : C} (i : V ⟶ W) (p : W ⟶ V) (hip : i ≫ p = 𝟙 V)
    (h : ¬ IsZero (F.obj V)) : ¬ IsZero (F.obj W) := by
  intro hz
  apply h
  rw [IsZero.iff_id_eq_zero]
  have hm := congrArg F.map hip
  rw [F.map_comp, F.map_id] at hm
  rw [← hm, hz.eq_of_tgt (F.map i) 0, zero_comp]

variable (D : Type u) [Ring D]
local instance countHomologyDetectionHasDerivedCategory :
    HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- Exact comparison of integer derived homology and the original chain degree. -/
def integerQHomologyIso (K : ChainComplex (ModuleCat.{u} D) ℕ) (n : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} D) (-(n:ℤ))).obj ((integerQ D).obj K) ≅
      K.homology n :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} D) (-(n:ℤ))).app
    ((integerExtension D).obj K) ≪≫ integerExtensionHomologyIso D K n
end DerivedBar
namespace DerivedBar.ParityBridge
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- Uniform vanishing of the original count homologies implies vanishing of
the entire actual balanced tensor bar, including its infinite count family. -/
theorem tensorBar_homology_zero_of_counts (n : ℕ) (h : ∀ r, IsZero (((SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r).homology n)) :
    IsZero (((tensorBarComplex k (TrivSqZeroExt D X) D N (fstHom k D X))).homology n) :=
  (directSumComplex_homology_zero D (SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) n h).of_iso
    ((HomologicalComplex.homologyFunctor (ModuleCat D) (.down ℕ) n).mapIso
      (SquareZero.tensorCountSplitting k D X N (inflated_ideal_zero D X N)))

theorem tensorBar_homology_nonzero_of_count (r n : ℕ) (h : ¬ IsZero (((SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r).homology n)) :
    ¬ IsZero (((tensorBarComplex k (TrivSqZeroExt D X) D N (fstHom k D X))).homology n) :=
  nonzero_of_functor_retract (HomologicalComplex.homologyFunctor (ModuleCat D) (.down ℕ) n)
    (countTensorBarInclusion k D X N r) (countTensorBarProjection k D X N r)
      (countTensorBar_retract k D X N r) h

/-- Direct input bridge for uniform bounds on the original count objects in
the integer derived category, yielding actual base-change Tor vanishing. -/
theorem baseChangeTor_zero_of_counts (n : ℕ)
    (h : ∀ r, IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n:ℤ))).obj
      ((integerQ D).obj ((SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r)))) :
    IsZero (((Balanced.tensorFunctor (fstHom k D X)).leftDerived n).obj (ModuleCat.of (TrivSqZeroExt D X) N)) :=
  (tensorBar_homology_zero_of_counts k D X N n
    (fun r => (h r).of_iso (integerQHomologyIso D ((SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r) n).symm)).of_iso
      (Balanced.tensorBarHomologyIso (fstHom k D X) N n)

/-- A surviving original count homology is a nonzero actual Tor group. -/
theorem baseChangeTor_nonzero_of_count (r n : ℕ)
    (h : ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n:ℤ))).obj
      ((integerQ D).obj ((SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r)))) :
    ¬ IsZero (((Balanced.tensorFunctor (fstHom k D X)).leftDerived n).obj (ModuleCat.of (TrivSqZeroExt D X) N)) := by
  intro hz
  have hc : IsZero (((SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r).homology n) → False := by
    intro hc
    exact h (hc.of_iso (integerQHomologyIso D ((SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r) n))
  apply tensorBar_homology_nonzero_of_count k D X N r n hc
  exact hz.of_iso (Balanced.tensorBarHomologyIso (fstHom k D X) N n).symm
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.CountTorBounds ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TrivSqZeroExt
noncomputable section
namespace DerivedBar.ParityBridge
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- Exact degreewise vanishing criterion for actual base-change Tor, in terms
of the original integer-derived count objects. -/
theorem baseChangeTor_zero_iff_counts (n : ℕ) :
    IsZero (((Balanced.tensorFunctor (fstHom k D X)).leftDerived n).obj (ModuleCat.of (TrivSqZeroExt D X) N)) ↔
      ∀ r, IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n:ℤ))).obj
        ((integerQ D).obj ((SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r))) := by
  constructor
  · intro hz r
    by_contra hr
    exact baseChangeTor_nonzero_of_count k D X N r n hr hz
  · exact baseChangeTor_zero_of_counts k D X N n

/-- A uniform upper bound on the original count homologies is a uniform bound
on actual base-change Tor. This is the consumer for Native's uniform count window. -/
theorem baseChangeTor_bounded_of_counts (B : ℕ)
    (h : ∀ r n, B < n →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n:ℤ))).obj
        ((integerQ D).obj ((SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r)))) :
    ∀ n, B < n →
      IsZero (((Balanced.tensorFunctor (fstHom k D X)).leftDerived n).obj (ModuleCat.of (TrivSqZeroExt D X) N)) :=
  fun n hn => baseChangeTor_zero_of_counts k D X N n (fun r => h r n hn)

/-- Any nonzero count homology witness above r gives a nonzero actual Tor
witness above r, without replacing projective dimension by an invented invariant. -/
theorem baseChangeTor_nonzero_ge_of_count (r : ℕ)
    (h : ∃ n, r ≤ n ∧
      ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n:ℤ))).obj
        ((integerQ D).obj ((SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)) r)))) :
    ∃ n, r ≤ n ∧
      ¬ IsZero (((Balanced.tensorFunctor (fstHom k D X)).leftDerived n).obj (ModuleCat.of (TrivSqZeroExt D X) N)) := by
  obtain ⟨n, hn, hnonzero⟩ := h
  exact ⟨n, hn, baseChangeTor_nonzero_of_count k D X N r n hnonzero⟩
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Iteration.IntegerIterateExtinction ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject
namespace DerivedBar.IterateSupport
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance integerIterateExtinctionHasDerivedCategory : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- The integer derived object of an actual nonnegative chain complex vanishes
exactly when the original chain complex is exact in every degree. -/
theorem integerQ_isZero_iff (Z : ChainComplex (ModuleCat.{u} D) ℕ) :
    IsZero ((integerQ D).obj Z) ↔ ∀ n, Z.ExactAt n := by
  constructor
  · intro h n
    apply (exactAt_iff_isZero_homology _ _).mpr
    have hz := (DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).map_isZero h
    exact ((DerivedCategory.homologyFunctorFactors (ModuleCat D) (-(n : ℤ))).app
      ((integerExtension D).obj Z) ≪≫ integerExtensionHomologyIso D Z n).isZero_iff.mp hz
  · intro h
    have : ((integerExtension D).obj Z).IsStrictlyLE 0 := by
      exact inferInstanceAs (CochainComplex.IsStrictlyLE
        (Z.extend ComplexShape.embeddingDownNat) 0)
    have : ((integerQ D).obj Z).IsLE 0 := by
      change (DerivedCategory.Q.obj ((integerExtension D).obj Z)).IsLE 0
      infer_instance
    have hz (i : ℤ) : IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) i).obj
        ((integerQ D).obj Z)) := by
      by_cases hi : i ≤ 0
      · obtain ⟨n,rfl⟩ := Int.exists_eq_neg_ofNat hi
        exact ((DerivedCategory.homologyFunctorFactors (ModuleCat D) (-(n : ℤ))).app
          ((integerExtension D).obj Z) ≪≫ integerExtensionHomologyIso D Z n).isZero_iff.mpr
            ((exactAt_iff_isZero_homology _ _).mp (h n))
      · exact DerivedCategory.isZero_of_isLE _ 0 i (by omega)
    have : ((integerQ D).obj Z).IsLE (-1) :=
      (DerivedCategory.isLE_iff _ _).mpr (fun i _ => hz i)
    have : ((integerQ D).obj Z).IsGE 0 :=
      (DerivedCategory.isGE_iff _ _).mpr (fun i _ => hz i)
    apply (IsZero.iff_id_eq_zero _).mpr
    exact DerivedCategory.TStructure.t.zero (𝟙 _) (-1) 0 (by omega)

local instance : (barTotalFunctor k D).PreservesZeroMorphisms where
  map_zero Z W := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply HomologicalComplex₂.total.hom_ext (K := barBicomplex k D Z)
    intro i q h
    erw [ι_barTotalFunctor_map k D (0 : Z ⟶ W) i q n h]
    simp [termMap_zero]
    erw [zero_comp,comp_zero]
    rfl
local instance : (tensorTotalFunctor k D X).PreservesZeroMorphisms := by
  dsimp [tensorTotalFunctor]
  infer_instance

omit [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k Dᵐᵒᵖ X]
/-- The actual resolve-and-tensor functor sends an acyclic chain input to an acyclic output. -/
theorem tensor_acyclic (Z : ChainComplex (ModuleCat.{u} D) ℕ)
    (h : ∀ n, Z.ExactAt n) : ∀ n, ((tensorTotalFunctor k D X).obj Z).ExactAt n := by
  let f : Z ⟶ 0 := 0
  have : QuasiIso f := ⟨fun n => (quasiIsoAt_iff_exactAt f n (h n)).mpr
    ((exactAt_iff_isZero_homology _ _).mpr
      ((HomologicalComplex.homologyFunctor _ (.down ℕ) n).map_isZero (Limits.isZero_zero _)))⟩
  let G := tensorTotalFunctor k D X
  have hz := G.map_isZero (Limits.isZero_zero (ChainComplex (ModuleCat.{u} D) ℕ))
  intro n
  apply (exactAt_iff_of_quasiIsoAt (G.map f) n).mpr
  exact (exactAt_iff_isZero_homology _ _).mpr
    ((HomologicalComplex.homologyFunctor _ (.down ℕ) n).map_isZero hz)

variable (N : ModuleCat.{u} D)

/-- Extinction is permanent for the genuine bar-derived iteration. -/
theorem zero_succ (r : ℕ) (h : IsZero (object k D X N r)) :
    IsZero (object k D X N (r+1)) := by
  apply (resolvedModelIso k D X N (r+1)).isZero_iff.mpr
  apply (integerQ_isZero_iff (D := D) (resolvedModel k D X N (r+1))).mpr
  apply tensor_acyclic k D X (resolvedModel k D X N r)
  exact (integerQ_isZero_iff (D := D) (resolvedModel k D X N r)).mp
    ((resolvedModelIso k D X N r).isZero_iff.mp h)

/-- A proved zero iterate kills every later iterate, without a native-functor comparison premise. -/
theorem zero_of_le (t r : ℕ) (htr : t ≤ r) (h : IsZero (object k D X N t)) :
    IsZero (object k D X N r) := by
  induction r, htr using Nat.le_induction with
  | base => exact h
  | succ r _ ih => exact zero_succ k D X N r ih
end DerivedBar.IterateSupport

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedCountExtinction ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedCountExtinction
open SelectedOrdinaryAlgebra SelectedBaseIterates SelectedCountCohomology
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- After actual tensor extinction, all later original count summands vanish. -/
theorem tail_zero (Y : FiniteSelectionFamily.S.{0}) (t r : ℕ) (htr : t ≤ r)
    (h : IsZero (object Y t)) : IsZero (count Y r) :=
  (SelectedCountCohomology.isZero_iff Y r).mpr
    (DerivedBar.IterateSupport.zero_of_le ℂ D X (input Y) t r htr h)

/-- A zero iterate gives one finite cohomological window for the entire original
count family, including the infinitely many counts that have already vanished. -/
theorem uniform_bounded (Y : FiniteSelectionFamily.S.{0}) (t : ℕ)
    (h : IsZero (object Y t)) (r : ℕ) :
    (count Y r).IsGE (-((t * (3 * length + 5) : ℕ) : ℤ)) ∧ (count Y r).IsLE 0 := by
  have := (SelectedCountCohomology.bounded Y r).1
  have := (SelectedCountCohomology.bounded Y r).2
  constructor
  · by_cases htr : t ≤ r
    · apply (DerivedCategory.isGE_iff _ _).mpr
      intro i _
      exact (DerivedCategory.homologyFunctor (ModuleCat D) i).map_isZero (tail_zero Y t r htr h)
    · apply DerivedCategory.TStructure.t.isGE_of_ge (count Y r)
        (-((t * (3 * length + 5) : ℕ) : ℤ)) (-((r * (3 * length + 5) : ℕ) : ℤ)) ?_
      have hm := Nat.mul_le_mul_right (3 * length + 5) (show r ≤ t by omega)
      exact neg_le_neg (by exact_mod_cast hm)
  · exact DerivedCategory.TStructure.t.isLE_of_le (count Y r) (-(r : ℤ)) 0 (by omega)

/-- Every original count has zero cohomology outside that single finite window. -/
theorem uniform_homology_zero (Y : FiniteSelectionFamily.S.{0}) (t : ℕ)
    (h : IsZero (object Y t)) (r : ℕ) (i : ℤ)
    (hi : i < -((t * (3 * length + 5) : ℕ) : ℤ) ∨ 0 < i) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) i).obj (count Y r)) := by
  have := (uniform_bounded Y t h r).1
  have := (uniform_bounded Y t h r).2
  exact hi.elim (fun h => DerivedCategory.isZero_of_isGE _ _ i h)
    (fun h => DerivedCategory.isZero_of_isLE _ 0 i h)
end LittleFinitistic.SelectedCountExtinction

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedPDConclusion ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedPDConclusion
open SelectedOrdinaryAlgebra SelectedOrdinaryModules
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- The canonical base-change Tor is computed by the actual selected bar,
independently of which compatible field-scalar instance presents that bar. -/
def baseTorIso (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    ((DerivedBar.Balanced.tensorFunctor augmentation).leftDerived n).obj (module Y) ≅
      (SelectedPDDetection.baseBar Y).homology n :=
  DerivedBar.Balanced.tensorBarHomologyIso augmentation (Inflated Y) n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat D) (.down ℕ) n).mapIso
      (DerivedBar.tensorBarIso ℂ A D (Inflated Y) augmentation)

/-- Actual tensor extinction implies finite projective dimension over the
one fixed square-zero algebra A. The bar bounds and minimal detector are proved. -/
theorem finite_pd_of_extinction (Y : FiniteSelectionFamily.S.{0}) (t : ℕ)
    (h : IsZero (SelectedBaseIterates.object Y t)) :
    projectiveDimension (module Y) < ⊤ := by
  apply SelectedPDDetection.finite_pd_of_bounded_base_bar Y
  refine ⟨t * (3 * length + 5), fun n hn => ?_⟩
  have hc := DerivedBar.ParityBridge.baseChangeTor_bounded_of_counts ℂ D X
    (SelectedBaseIterates.input Y) (t * (3 * length + 5))
    (fun r n hn => SelectedCountExtinction.uniform_homology_zero Y t h r (-(n : ℤ))
      (Or.inl (by omega))) n hn
  exact hc.of_iso (baseTorIso Y n).symm

/-- A surviving actual derived iterate supplies a nonzero original count
class and hence the manuscript's projective-dimension lower bound. -/
theorem lower_bound_of_survival (Y : FiniteSelectionFamily.S.{0}) (r : ℕ)
    (h : ¬ IsZero (SelectedBaseIterates.object Y r)) :
    (r : WithBot ℕ∞) ≤ projectiveDimension (module Y) := by
  obtain ⟨n,hrn,_,hn⟩ := SelectedCountCohomology.nonzero_degree Y r h
  have hc := DerivedBar.ParityBridge.baseChangeTor_nonzero_of_count ℂ D X
    (SelectedBaseIterates.input Y) r n hn
  apply SelectedPDDetection.lower_bound_of_base_bar Y r n hrn
  intro hz
  exact hc (hz.of_iso (baseTorIso Y n))

/-- Both conclusions of the manuscript's projective-dimension detector for
the actual finite selected family; no bar comparison or pd bound is a premise. -/
theorem detection (Y : FiniteSelectionFamily.S.{0}) :
    (∀ t, IsZero (SelectedBaseIterates.object Y t) → projectiveDimension (module Y) < ⊤) ∧
    (∀ r, ¬ IsZero (SelectedBaseIterates.object Y r) →
      (r : WithBot ℕ∞) ≤ projectiveDimension (module Y)) :=
  ⟨finite_pd_of_extinction Y, lower_bound_of_survival Y⟩
end LittleFinitistic.SelectedPDConclusion

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Basic ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic
universe u
variable (A : Type u) [Ring A]

/-- The little finitistic dimension: the supremum of the actual projective
dimensions of finitely generated modules whose projective dimension is finite.
The value of the zero module follows mathlib's -∞ convention. -/
def littleFinitisticDimension : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{u} A) (_ : Module.Finite A M) (_ : projectiveDimension M < ⊤),
    projectiveDimension M

theorem le_littleFinitisticDimension (M : ModuleCat.{u} A) [Module.Finite A M]
    (h : projectiveDimension M < ⊤) :
    projectiveDimension M ≤ littleFinitisticDimension A := by
  unfold littleFinitisticDimension
  exact le_iSup_of_le M (le_iSup_of_le inferInstance (le_iSup_of_le h le_rfl))

/-- Unbounded finite projective dimensions of actual finitely generated modules
force the little finitistic dimension to be infinite. -/
theorem littleFinitisticDimension_eq_top_of_unbounded
    (h : ∀ n : ℕ, ∃ M : ModuleCat.{u} A, Module.Finite A M ∧
      projectiveDimension M < ⊤ ∧ (n : WithBot ℕ∞) ≤ projectiveDimension M) :
    littleFinitisticDimension A = ⊤ := by
  apply ENat.WithBot.eq_top_iff_forall_ge.mpr
  intro n
  obtain ⟨M, hM, hfinite, hn⟩ := h n
  let := hM
  exact hn.trans (le_littleFinitisticDimension A M hfinite)

/-- The manuscript's concrete lower-bound pattern is sufficient; all finite
projective-dimension premises must still be supplied by the constructed modules. -/
theorem littleFinitisticDimension_eq_top_of_two_mul_bounds
    (h : ∀ m : ℕ, 0 < m → ∃ M : ModuleCat.{u} A, Module.Finite A M ∧
      projectiveDimension M < ⊤ ∧ ((2*m-2 : ℕ) : WithBot ℕ∞) ≤ projectiveDimension M) :
    littleFinitisticDimension A = ⊤ := by
  apply littleFinitisticDimension_eq_top_of_unbounded
  intro n
  obtain ⟨M,hM,hfinite,hm⟩ := h (n+1) (by omega)
  refine ⟨M,hM,hfinite,le_trans ?_ hm⟩
  exact_mod_cast (show n ≤ 2*(n+1)-2 by omega)
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Main ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.Main
open SelectedOrdinaryAlgebra SelectedOrdinaryModules

/-- The fixed algebra and every actual witness are finite dimensional over ℂ. -/
theorem algebra_finite : FiniteDimensional ℂ A := inferInstance

theorem test_finite (m : ℕ) [NeZero m] : FiniteDimensional ℂ (testModule m) := inferInstance

/-- For the one fixed finite-dimensional complex algebra constructed in the
manuscript, every positive m has the actual finite module N_m with the stated
finite projective-dimension bounds. -/
theorem projective_dimension_bounds (m : ℕ) [NeZero m] :
    ((2*m-2 : ℕ) : WithBot ℕ∞) ≤ projectiveDimension (testModule m) ∧
      projectiveDimension (testModule m) < ⊤ := by
  have h := SelectedOrdinaryOrbit.extinction m
  exact ⟨SelectedPDConclusion.lower_bound_of_survival (FiniteSelectionFamily.test m) (2*m-2) h.2,
    SelectedPDConclusion.finite_pd_of_extinction (FiniteSelectionFamily.test m) (2*m) h.1⟩

/-- The actual constructed algebra has infinite little finitistic dimension. -/
theorem infinite_littleFinitisticDimension : littleFinitisticDimension A = ⊤ := by
  apply littleFinitisticDimension_eq_top_of_two_mul_bounds
  intro m hm
  let : NeZero m := ⟨by omega⟩
  exact ⟨testModule m, inferInstance, (projective_dimension_bounds m).2,
    (projective_dimension_bounds m).1⟩

/-- Main theorem, with finite dimensionality of the one fixed A explicit and
with actual finitely generated witness modules for every positive m. -/
theorem counterexample : FiniteDimensional ℂ A ∧ littleFinitisticDimension A = ⊤ ∧
    ∀ m : ℕ, 0 < m → ∃ N : ModuleCat.{0} A, Module.Finite A N ∧
      ((2*m-2 : ℕ) : WithBot ℕ∞) ≤ projectiveDimension N ∧ projectiveDimension N < ⊤ := by
  refine ⟨inferInstance, infinite_littleFinitisticDimension, ?_⟩
  intro m hm
  let : NeZero m := ⟨by omega⟩
  exact ⟨testModule m, inferInstance, projective_dimension_bounds m⟩

theorem exists_counterexample :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A),
      FiniteDimensional ℂ A ∧ littleFinitisticDimension A = ⊤ ∧
        ∀ m : ℕ, 0 < m → ∃ N : ModuleCat.{0} A, Module.Finite A N ∧
          ((2*m-2 : ℕ) : WithBot ℕ∞) ≤ projectiveDimension N ∧
            projectiveDimension N < ⊤ := by
  exact ⟨SelectedOrdinaryAlgebra.A, inferInstance, inferInstance, counterexample⟩

end LittleFinitistic.Main

end

end OAI
end

theorem mo438166_of_oai
    (h : ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A),
      FiniteDimensional ℂ A ∧ OAI.LittleFinitistic.littleFinitisticDimension A = ⊤ ∧
        ∀ m : ℕ, 0 < m → ∃ N : ModuleCat.{0} A, Module.Finite A N ∧
          ((2 * m - 2 : ℕ) : WithBot ℕ∞) ≤ CategoryTheory.projectiveDimension N ∧
            CategoryTheory.projectiveDimension N < ⊤) :
    type_of% @OMA.S_mo_438166.main := by
  obtain ⟨A, hR, hAlg, hFin, hTop, _⟩ := h
  refine ⟨ℂ, inferInstance, A, hR, hAlg, inferInstance, ?_, hFin, hTop⟩
  rw [ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ)]
  decide

theorem OMA.solution : OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun _ _ _ _ _ _ _ _ _ => mo438166_of_oai OAI.LittleFinitistic.Main.exists_counterexample
