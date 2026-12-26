import OMAReductions.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.Algebra.Finitistic.Iteration.IntegerIterateAmplitude ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace DerivedBar.IterateSupport
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [IsScalarTower k D X]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)
variable (g : ℕ) (hg : ∀ M : ModuleCat.{u} D, HasProjectiveDimensionLE M g)
variable (N : ModuleCat.{u} D)

public abbrev resolvedModel (r : ℕ) := (tensorTotalIterate k D X r).obj
  ((ChainComplex.single₀ (ModuleCat D)).obj N)

include hg in
/-- A bounded input remains cohomologically bounded after actual derived tensor.
The input is resolved by its genuine projective bar total. -/
theorem tensor_exact_above (Z : ChainComplex (ModuleCat.{u} D) ℕ) (m : ℕ)
    (hZ : ∀ i, m < i → Z.ExactAt i) (n : ℕ) (hn : m+g+2 < n) :
    ((tensorTotalFunctor k D X).obj Z).ExactAt n := by
  apply ProjectiveTail.map_exact_tail (barTotal k D Z) (BimoduleTensor.tensorFunctor k D X)
    (m+1) g
  · intro i hi
    exact (exactAt_iff_of_quasiIsoAt (barTotalAugmentation k D Z) i).mpr (hZ i (by omega))
  · exact barTotal_projective k D Z
  · exact hg
  · omega

include hg in
/-- The actual finite iteration has an explicit finite homological support bound.
This bound has a two-degree allowance per step; no optimal upper bound is claimed. -/
theorem resolvedModel_exact_above (r n : ℕ) (hn : r*(g+2) < n) :
    (resolvedModel k D X N r).ExactAt n := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero => simp at hn
    | succ n => exact ChainComplex.exactAt_succ_single_obj _ _
  | succ r ih =>
    apply tensor_exact_above k D X g hg (resolvedModel k D X N r) (r*(g+2)) ih n
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using hn

public def resolvedModelIso (r : ℕ) : object k D X N r ≅
    DerivedCategory.Q.obj ((integerExtension D).obj (resolvedModel k D X N r)) :=
  (chainToIntegerDerived D).mapIso
    ((derivedTensorIterateIso k D X r).app ((ChainComplex.single₀ (ModuleCat D)).obj N)) ≪≫
    (chainToIntegerDerivedIso D).app (resolvedModel k D X N r)

include hg in
/-- Actual derived tensor iterates have finite lower cohomological support over
any ring with the supplied genuine global projective-dimension bound. -/
theorem isGE_bound (r : ℕ) : (object k D X N r).IsGE (-((r*(g+2) : ℕ) : ℤ)) := by
  apply (DerivedCategory.isGE_iff _ _).mpr
  intro i hi
  obtain ⟨n,rfl⟩ := Int.exists_eq_neg_ofNat (show i ≤ 0 by omega)
  let e := (DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).mapIso
    (resolvedModelIso k D X N r) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat D) (-(n : ℤ))).app
      ((integerExtension D).obj (resolvedModel k D X N r)) ≪≫
    integerExtensionHomologyIso D (resolvedModel k D X N r) n
  exact e.isZero_iff.mpr ((resolvedModel_exact_above k D X g hg N r n (by omega)).isZero_homology)

variable [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k Dᵐᵒᵖ X]

include hg in
theorem bounded_amplitude (r : ℕ) :
    (object k D X N r).IsGE (-((r*(g+2) : ℕ) : ℤ)) ∧ (object k D X N r).IsLE 0 :=
  ⟨isGE_bound k D X g hg N r, inferInstance⟩
end DerivedBar.IterateSupport

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Iteration.AdditiveIterateAmplitude ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace DerivedBar.IterateSupport
universe u w v
variable (k D : Type u) [Field k] [Ring D] [Algebra k D]
variable {E : Type w} [Category.{v} E] [Abelian E]
variable (F : ModuleCat.{u} D ⥤ E) [F.Additive]
variable (g : ℕ) (hg : ∀ M : ModuleCat.{u} D, HasProjectiveDimensionLE M g)

include hg in
/-- A terminal additive functor applied to the actual projective bar resolution
has finite support when the input has finite cohomological support. This covers
balanced tensor with arbitrary right modules, not just the fixed bimodule. -/
theorem additive_resolved_exact_above (Z : ChainComplex (ModuleCat.{u} D) ℕ) (m : ℕ)
    (hZ : ∀ i, m < i → Z.ExactAt i) (n : ℕ) (hn : m+g+2 < n) :
    ((F.mapHomologicalComplex (.down ℕ)).obj (barTotal k D Z)).ExactAt n := by
  apply ProjectiveTail.map_exact_tail (barTotal k D Z) F (m+1) g
  · intro i hi
    exact (exactAt_iff_of_quasiIsoAt (barTotalAugmentation k D Z) i).mpr (hZ i (by omega))
  · exact barTotal_projective k D Z
  · exact hg
  · omega

variable (X : Type u) [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
variable (N : ModuleCat.{u} D)

include hg in
omit [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k Dᵐᵒᵖ X] in
/-- The extra resolved tensor used for residue/base Tor also has a finite
bound, uniformly after every actual derived iteration. -/
theorem iterated_additive_exact_above (r n : ℕ) (hn : (r+1)*(g+2) < n) :
    ((F.mapHomologicalComplex (.down ℕ)).obj
      (barTotal k D (resolvedModel k D X N r))).ExactAt n := by
  apply additive_resolved_exact_above k D F g hg (resolvedModel k D X N r)
    (r*(g+2)) (resolvedModel_exact_above k D X g hg N r) n
  simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using hn

local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

include hg in
/-- Nonzero genuine iterates are detected in a proved finite cohomological window. -/
theorem nonzero_in_finite_window (r : ℕ) (h : ¬ IsZero (object k D X N r)) :
    ∃ n : ℕ, n ≤ r*(g+2) ∧
      ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj
        (object k D X N r)) := by
  obtain ⟨n,hn⟩ := nonzero_homology k D X N r h
  refine ⟨n, ?_, hn⟩
  by_contra hbound
  have := isGE_bound k D X g hg N r
  apply hn
  exact DerivedCategory.isZero_of_isGE _ (-((r*(g+2) : ℕ) : ℤ)) (-(n : ℤ)) (by omega)
end DerivedBar.IterateSupport

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedBaseIterates ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedBaseIterates
open SelectedOrdinaryAlgebra SelectedOrdinaryModules

/-- The actual first-block D-module underlying the inflated A-module. -/
public abbrev input (Y : FiniteSelectionFamily.S.{0}) := ModuleCat.of D (Inflated Y)

local instance (N : ModuleCat.{0} D) : Module ℂ N := DerivedBar.BimoduleTensor.scalarModule ℂ D N
local instance (N : ModuleCat.{0} D) : IsScalarTower ℂ D N where
  smul_assoc c d n := by
    change (c • d) • n = (algebraMap ℂ D c) • (d • n)
    have hd : c • d = (algebraMap ℂ D c) * d := by
      exact Algebra.smul_def c d
    rw [hd, mul_smul]

public instance input_finiteD (Y : FiniteSelectionFamily.S.{0}) : Module.Finite D (input Y) :=
  Module.Finite.of_restrictScalars_finite ℂ D (Inflated Y)

public instance input_finite (Y : FiniteSelectionFamily.S.{0}) : FiniteDimensional ℂ (input Y) :=
  Module.Finite.trans D (input Y)

local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- Genuine bar-derived iteration of the actual X over the actual D. -/
public abbrev object (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :=
  DerivedBar.IterateSupport.object ℂ D X (input Y) r

theorem cohomology_finite (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) (i : ℤ) :
    FiniteDimensional ℂ ((ModuleCat.restrictScalars (algebraMap ℂ D)).obj
      ((DerivedCategory.homologyFunctor (ModuleCat D) i).obj (object Y r))) := by
  let : Module ℂ (input Y) := DerivedBar.BimoduleTensor.scalarModule ℂ D (input Y)
  have : IsScalarTower ℂ D (input Y) := by
    refine ⟨fun c d n => ?_⟩
    change (c • d) • n = (algebraMap ℂ D c) • (d • n)
    have hd : c • d = (algebraMap ℂ D c) * d := by exact Algebra.smul_def c d
    rw [hd, mul_smul]
  have : FiniteDimensional ℂ (input Y) := Module.Finite.trans D (input Y)
  exact DerivedBar.IterateSupport.cohomology_finite ℂ D X (input Y) r i

/-- A global-dimension bound on D bounds the amplitude of every derived iterate. -/
theorem bounded (g : ℕ) (hg : ∀ M : ModuleCat.{0} D, HasProjectiveDimensionLE M g)
    (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :
    (object Y r).IsGE (-((r*(g+2) : ℕ) : ℤ)) ∧ (object Y r).IsLE 0 :=
  DerivedBar.IterateSupport.bounded_amplitude ℂ D X g hg (input Y) r
end LittleFinitistic.SelectedBaseIterates

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedFirstBlockFamily ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedFirstBlockFamily
local instance {C D} [CategoryTheory.Category C] [CategoryTheory.Category D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (F : CategoryTheory.Functor C D) [CategoryTheory.Functor.PreservesZeroMorphisms F] [CategoryTheory.Limits.PreservesBiproductsOfShape CategoryTheory.Limits.WalkingPair F] : CategoryTheory.Limits.PreservesBinaryBiproducts F := CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBiproducts F
open SelectedOrdinaryAlgebra SelectedFixedDiagram QuadraticEncoding
local instance : HasDerivedCategory.{1} (ModuleCat.{0} (B P)) :=
  HasDerivedCategory.standard (ModuleCat.{0} (B P))
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- The actual exact inflation functor from B-modules to the first D-block. -/
public abbrev inflation : ModuleCat.{0} (B P) ⥤ ModuleCat.{0} D := ModuleCat.restrictScalars SelectedOrdinaryModules.firstProjection
public instance inflation_preservesFiniteLimits : PreservesFiniteLimits inflation := by
  have h : PreservesFiniteLimits inflation ∧ PreservesFiniteColimits inflation :=
    ((Functor.exact_tfae inflation).out 1 3).mp
      (RestrictionHomology.mapsExact SelectedOrdinaryModules.firstProjection)
  exact h.1
public instance inflation_preservesFiniteColimits : PreservesFiniteColimits inflation := by
  have h : PreservesFiniteLimits inflation ∧ PreservesFiniteColimits inflation :=
    ((Functor.exact_tfae inflation).out 1 3).mp
      (RestrictionHomology.mapsExact SelectedOrdinaryModules.firstProjection)
  exact h.2
public abbrev derivedInflation := inflation.mapDerivedCategory

public instance derivedInflation_additive : derivedInflation.Additive := by
  rw [Localization.functor_additive_iff DerivedCategory.Qh
    (HomotopyCategory.subcategoryAcyclic (ModuleCat.{0} (B P))).trW]
  exact Functor.additive_of_iso inflation.mapDerivedCategoryFactorsh.symm

/-- This is the original selected input, with precisely its constructed D-action. -/
public def moduleIso (Y : FiniteSelectionFamily.S.{0}) :
    inflation.obj (FiniteSelectionFamily.module Y) ≅ SelectedBaseIterates.input Y :=
  Iso.refl _

public abbrev derived (Y : FiniteSelectionFamily.S.{0}) :=
  (DerivedCategory.singleFunctor (ModuleCat D) 0).obj (SelectedBaseIterates.input Y)

/-- Exact inflation on derived categories agrees with the selected first-block stalk. -/
public def stalkIso (Y : FiniteSelectionFamily.S.{0}) :
    derivedInflation.obj (FiniteSelectionFamily.derived Y) ≅ derived Y :=
  (inflation.mapDerivedCategorySingleFunctor 0).app (FiniteSelectionFamily.module Y) ≪≫
    (DerivedCategory.singleFunctor (ModuleCat D) 0).mapIso (moduleIso Y)

theorem module_zero (Y : FiniteSelectionFamily.S.{0}) :
    IsZero (SelectedBaseIterates.input Y) ↔ Subsingleton Y.val := by
  rw [← FiniteSelectionFamily.module_zero Y]
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  rfl

theorem derived_zero (Y : FiniteSelectionFamily.S.{0}) :
    IsZero (derived Y) ↔ Subsingleton Y.val := by
  rw [← module_zero Y]
  constructor
  · intro h
    exact ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat D) 0).app
      (SelectedBaseIterates.input Y)).isZero_iff.mp
        ((DerivedCategory.homologyFunctor (ModuleCat D) 0).map_isZero h)
  · exact (DerivedCategory.singleFunctor (ModuleCat D) 0).map_isZero

/-- The already proved Phi realization, transported by the actual first-block
inflation, with no ordinary F² identity assumed or asserted. -/
public def inflated_realization (Y : FiniteSelectionFamily.S.{0}) :
    derivedInflation.obj (SelectedDerivedFunctor.Phi.obj (FiniteSelectionFamily.derived Y)) ≅
      derived (FiniteSelectionFamily.H Y) ⊞ (derived (FiniteSelectionFamily.H Y))⟦(3 : ℤ)⟧ :=
  derivedInflation.mapIso (SelectedDerivedFunctor.comparison Y ≪≫ FiniteSelectionFamily.realization Y) ≪≫
    derivedInflation.mapBiprod _ _ ≪≫
      biprod.mapIso (stalkIso _) ((derivedInflation.commShiftIso (3 : ℤ)).app _ ≪≫
        (shiftFunctor _ (3 : ℤ)).mapIso (stalkIso _))
end LittleFinitistic.SelectedFirstBlockFamily

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.IntegerStalk ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace DerivedBar
universe u
variable (D : Type u) [Ring D]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- The original nonnegative stalk maps to the actual integer derived stalk. -/
public def integerStalkIso (N : ModuleCat.{u} D) :
    (integerQ D).obj ((ChainComplex.single₀ (ModuleCat D)).obj N) ≅
      (DerivedCategory.singleFunctor (ModuleCat D) 0).obj N :=
  DerivedCategory.Q.mapIso (HomologicalComplex.extendSingleIso
    ComplexShape.embeddingDownNat N 0 0 rfl) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat D) 0).app N).symm
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedBarStart ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedBarStart
open SelectedOrdinaryAlgebra SelectedBaseIterates
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- Bar iteration starts at exactly the same first-block derived stalk as the
ordinary simulation, through the actual extension and localization isomorphisms. -/
public def startIso (Y : FiniteSelectionFamily.S.{0}) :
    object Y 0 ≅ SelectedFirstBlockFamily.derived Y :=
  DerivedBar.IterateSupport.resolvedModelIso ℂ D X (input Y) 0 ≪≫
    DerivedBar.integerStalkIso D (input Y)

theorem start_zero (Y : FiniteSelectionFamily.S.{0}) :
    IsZero (object Y 0) ↔ Subsingleton Y.val :=
  (startIso Y).isZero_iff.trans (SelectedFirstBlockFamily.derived_zero Y)

/-- The selected first-block stalk family has the exact original H-extinction. -/
theorem firstBlock_extinction (m : ℕ) [NeZero m] :
    (∀ j < m, ¬ IsZero (SelectedFirstBlockFamily.derived
      ((FiniteSelectionFamily.H^[j]) (FiniteSelectionFamily.test m)))) ∧
    IsZero (SelectedFirstBlockFamily.derived
      ((FiniteSelectionFamily.H^[m]) (FiniteSelectionFamily.test m))) := by
  simpa only [SelectedFirstBlockFamily.derived_zero, FiniteSelectionFamily.derived_zero] using
    FiniteSelectionFamily.extinction m
end LittleFinitistic.SelectedBarStart

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedBarComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace LittleFinitistic.SelectedBarComparison
open SelectedOrdinaryAlgebra SelectedBarBimodule
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- The actual fixed resolution supplies every generic native/bar premise. -/
public def resolution := BimoduleTotal.ofNonpositiveResolution
  SelectedOrdinaryResolution.complex SelectedOrdinaryResolution.target length
  SelectedOrdinaryResolution.augmentation SelectedOrdinaryResolution.augmentation_quasiIso
  (fun n => SelectedOrdinaryResolution.right_projective n) SelectedOrdinaryResolution.bounded

/-- The native finite-interval presentation of tensor by the actual Q_X. Its
comparison to the ordinary total presentation is proved separately. -/
public abbrev native := resolution.data.derived

/-- The native tensor of the actual Q_X agrees naturally with bar-derived
 tensor by the ORIGINAL X, with no remaining augmentation or action premise. -/
public def naturalIso : DerivedBar.chainToIntegerDerived D ⋙ native ≅
    DerivedBar.derivedTensor ℂ D X ⋙ DerivedBar.chainToIntegerDerived D :=
  BimoduleTotal.nonpositiveResolutionBarIso
    SelectedOrdinaryResolution.complex SelectedOrdinaryResolution.target length
    SelectedOrdinaryResolution.augmentation SelectedOrdinaryResolution.augmentation_quasiIso
    (fun n => SelectedOrdinaryResolution.right_projective n) SelectedOrdinaryResolution.bounded ≪≫
  isoWhiskerRight (DerivedBar.BimoduleTensor.derivedTensorCongr ℂ D leftEquiv right_action)
    (DerivedBar.chainToIntegerDerived D)

/-- Every actual native iterate on a stalk is the original-X bar-derived iterate. -/
public def powerIso (N : ModuleCat.{0} D) (r : ℕ) :
    (native.obj^[r]) (DerivedCategory.Q.obj (BimoduleTotal.singleInput D N)) ≅
      DerivedBar.IterateSupport.object ℂ D X N r :=
  BimoduleTotal.nonpositiveResolutionPowerIso
    SelectedOrdinaryResolution.complex SelectedOrdinaryResolution.target length
    SelectedOrdinaryResolution.augmentation SelectedOrdinaryResolution.augmentation_quasiIso
    (fun n => SelectedOrdinaryResolution.right_projective n) SelectedOrdinaryResolution.bounded N r ≪≫
  (DerivedBar.integerDerivedIterateIndexedIso D ℂ comparisonX N r).symm ≪≫
  (DerivedBar.chainToIntegerDerived D).mapIso
    ((DerivedBar.BimoduleTensor.derivedIterateCongr ℂ D leftEquiv right_action r).app
      ((DerivedBar.chainQ D).obj ((ChainComplex.single₀ (ModuleCat D)).obj N)))
end LittleFinitistic.SelectedBarComparison

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedBarPowers ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedBarPowers
open SelectedOrdinaryAlgebra SelectedBarComparison
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- All powers on the exact selected first-block derived family are the original
bar-derived powers; every resolution, scalar, action and stalk bridge is discharged. -/
public def comparison (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :
    (native.obj^[r]) (SelectedFirstBlockFamily.derived Y) ≅ SelectedBaseIterates.object Y r :=
  (eqToIso (BimoduleTotal.nativeIterate_obj resolution r (SelectedFirstBlockFamily.derived Y))).symm ≪≫
  (BimoduleTotal.nativeIterate resolution r).mapIso
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat D) 0).app (SelectedBaseIterates.input Y)) ≪≫
  eqToIso (BimoduleTotal.nativeIterate_obj resolution r
    (DerivedCategory.Q.obj (BimoduleTotal.singleInput D (SelectedBaseIterates.input Y)))) ≪≫
  powerIso (SelectedBaseIterates.input Y) r

theorem isZero_iff (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :
    IsZero ((native.obj^[r]) (SelectedFirstBlockFamily.derived Y)) ↔
      IsZero (SelectedBaseIterates.object Y r) := (comparison Y r).isZero_iff
end LittleFinitistic.SelectedBarPowers

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Iteration.FunctorObjectIteration ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic
universe u v
variable {C : Type u} [Category.{v} C] {F G : C ⥤ C}

/-- An actual natural isomorphism identifies every objectwise iterate. -/
public def functorObjectIteration (e : F ≅ G) (r : ℕ) (Y : C) :
    (F.obj^[r]) Y ≅ (G.obj^[r]) Y := by
  induction r with
  | zero => exact Iso.refl _
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact F.mapIso ih ≪≫ e.app _

/-- Transport an object isomorphism through an actual repeated functor. -/
public def mapObjectIteration (F : C ⥤ C) {X Y : C} (e : X ≅ Y) (r : ℕ) :
    (F.obj^[r]) X ≅ (F.obj^[r]) Y := by
  induction r with
  | zero => exact e
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact F.mapIso ih
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedOrdinaryOrbit ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace LittleFinitistic.SelectedOrdinaryOrbit
open SelectedOrdinaryAlgebra SelectedFixedDiagram QuadraticEncoding
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)
local instance : HasDerivedCategory.{1} (ModuleCat.{0} (B P)) :=
  HasDerivedCategory.standard (ModuleCat.{0} (B P))

public abbrev first := BlockModule.derivedFirst (B P) ((B P) ⊗[ℂ] OrdinarySimulation.ChainAlgebra ℂ length)
public abbrev ordinary := SelectedOrdinaryResolution.derived

/-- The source's first-block localization is the actual selected exact inflation. -/
public def firstIso : first ≅ SelectedFirstBlockFamily.derivedInflation :=
  BlockModule.derivedFirstIso (B P) ((B P) ⊗[ℂ] OrdinarySimulation.ChainAlgebra ℂ length)

public def firstStalk (Y : FiniteSelectionFamily.S.{0}) :
    first.obj (FiniteSelectionFamily.derived Y) ≅ SelectedFirstBlockFamily.derived Y :=
  firstIso.app _ ≪≫ SelectedFirstBlockFamily.stalkIso Y

local instance resolution_projective : ∀ n, Module.Projective Dᵐᵒᵖ
    (ComplexTensor.rightTerm ℂ D (BimoduleTotal.right ℂ D SelectedOrdinaryResolution.complex) n) :=
  fun n => SelectedOrdinaryResolution.right_projective n

/-- Both tensor presentations use the identical Q_X and signed finite total. -/
public def nativeIso : ordinary ≅ SelectedBarComparison.native :=
  BimoduleTotalPresentation.boundedNonpositiveDerivedIso ℂ D SelectedOrdinaryResolution.complex
    SelectedBarComparison.resolution.data length rfl rfl

/-- The source's shifted P[b] tensor is the concrete selecting shifted model. -/
public def shiftedIso : OrdinarySimulation.shiftedDerivedTensor SelectedRectification.bimodule b length ≅
    SelectedShiftedRealization.G :=
  BimoduleTotalPresentation.shiftedDerivedIso SelectedRectification.bimodule b length
    SelectedShiftedRealization.model rfl rfl

/-- Every ordinary iterate on the selected first-block stalk is the original bar iterate. -/
public def barPower (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :
    (ordinary.obj^[r]) (SelectedFirstBlockFamily.derived Y) ≅ SelectedBaseIterates.object Y r :=
  functorObjectIteration nativeIso r _ ≪≫ SelectedBarPowers.comparison Y r

/-- Exact Section 5 even-iteration formula, with both presentation distinctions discharged. -/
public def evenIteration (Y : FiniteSelectionFamily.S.{0}) (j : ℕ) :
    SelectedBaseIterates.object Y (2*j) ≅
      first.obj ((SelectedShiftedRealization.G.obj^[j]) (FiniteSelectionFamily.derived Y)) :=
  (barPower Y (2*j)).symm ≪≫ mapObjectIteration ordinary (firstStalk Y).symm (2*j) ≪≫
    OrdinarySimulation.XResolution.derivedEvenIterate SelectedRectification.bimodule a length b
      endpoints support j (FiniteSelectionFamily.derived Y) ≪≫
    first.mapIso (functorObjectIteration shiftedIso j _)

/-- Every even original-X iterate is zero exactly at the original selection stopping time. -/
theorem isZero_iff (Y : FiniteSelectionFamily.S.{0}) (j : ℕ) :
    IsZero (SelectedBaseIterates.object Y (2*j)) ↔ Subsingleton (selectionIterate Y.val j) :=
  (evenIteration Y j).isZero_iff.trans
    ((BlockModule.derivedFirst_isZero_iff (B P)
      ((B P) ⊗[ℂ] OrdinarySimulation.ChainAlgebra ℂ length) _).trans
        (SelectedShiftedRealization.isZero_iff j Y))

/-- Actual extinction/survival pair required by the main theorem, on one fixed A. -/
theorem extinction (m : ℕ) [NeZero m] :
    IsZero (SelectedBaseIterates.object (FiniteSelectionFamily.test m) (2*m)) ∧
      ¬ IsZero (SelectedBaseIterates.object (FiniteSelectionFamily.test m) (2*m-2)) := by
  constructor
  · exact (isZero_iff (FiniteSelectionFamily.test m) m).mpr (selectionIterate_test_subsingleton m)
  · have hm := NeZero.pos m
    have he : 2*m-2 = 2*(m-1) := by omega
    rw [he]
    intro hz
    exact @not_subsingleton _ (selectionIterate_test_nontrivial m (m-1) (by omega))
      ((isZero_iff (FiniteSelectionFamily.test m) (m-1)).mp hz)
end LittleFinitistic.SelectedOrdinaryOrbit

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDBalancedRight ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open LinearMap Submodule
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable (U : Type u) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]
variable {M N : Type u} [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M] [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

public def mapRight (f : M →ₗ[A] N) : BalancedTensor.Tensor k A U M →ₗ[k]
    BalancedTensor.Tensor k A U N :=
  BalancedTensor.lift
    ((BalancedTensor.mk k A U N).compl₁₂ LinearMap.id (f.restrictScalars k)) (by
      intro a u m
      change BalancedTensor.mk k A U N (MulOpposite.op a • u) (f m) =
        BalancedTensor.mk k A U N u (f (a • m))
      rw [f.map_smul, BalancedTensor.balance])

@[simp] theorem mapRight_mk (f : M →ₗ[A] N) (u : U) (m : M) :
    mapRight (k := k) U f (BalancedTensor.mk k A U M u m) =
      BalancedTensor.mk k A U N u (f m) := rfl

omit [Algebra k A] [IsScalarTower k A N] in
/-- Radical multiplication is killed by tensor with any right module
annihilated by the ring radical. -/
theorem mk_radical_zero
    (hU : ∀ a ∈ Ring.jacobson A, ∀ u : U, MulOpposite.op a • u = 0)
    (n : N) (hn : n ∈ Ring.jacobson A • (⊤ : Submodule A N)) (u : U) :
    BalancedTensor.mk k A U N u n = 0 := by
  let K : Submodule A N :=
    { carrier := {n | ∀ u : U, BalancedTensor.mk k A U N u n = 0}
      zero_mem' := fun u => map_zero _
      add_mem' := fun hx hy u => by rw [map_add, hx, hy, add_zero]
      smul_mem' := fun a x hx u => by rw [← BalancedTensor.balance]; exact hx _ }
  have hK : Ring.jacobson A • (⊤ : Submodule A N) ≤ K := by
    apply Submodule.smul_le.mpr
    intro a ha x _ u
    rw [← BalancedTensor.balance, hU a ha u]
    exact LinearMap.congr_fun (map_zero (BalancedTensor.mk k A U N)) x
  exact hK hn u

theorem mapRight_radical_zero
    (hU : ∀ a ∈ Ring.jacobson A, ∀ u : U, MulOpposite.op a • u = 0)
    (f : M →ₗ[A] N)
    (hf : LinearMap.range f ≤ Ring.jacobson A • (⊤ : Submodule A N)) :
    mapRight (k := k) U f = 0 := by
  apply BalancedTensor.ext
  intro u m
  exact mk_radical_zero (k := k) U hU (f m) (hf (mem_range_self f m)) u

/-- The actual right radical quotient of the regular module. -/
public def rightRadical : Submodule Aᵐᵒᵖ A where
  carrier := Ring.jacobson A
  zero_mem' := (Ring.jacobson A).zero_mem
  add_mem' := (Ring.jacobson A).add_mem
  smul_mem' b _ ha := (Ring.jacobson A).mul_mem_right b.unop ha

public abbrev Residue := A ⧸ (rightRadical (A := A))

theorem residue_annihilated (a : A) (ha : a ∈ Ring.jacobson A) (s : Residue (A := A)) :
    MulOpposite.op a • s = 0 := by
  induction s using Submodule.Quotient.induction_on with
  | _ b =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (Ring.jacobson A).mul_mem_left b ha
end LittleFinitistic.PDTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDRadical ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDRadical
open Module LinearMap Submodule
universe u v
variable {A : Type u} [Ring A]
variable (P : Type v) [AddCommGroup P] [Module A P]

/-- For a finitely generated projective module the module radical is exactly
multiplication by the ring Jacobson radical. No commutativity is assumed. -/
theorem jacobson_eq_smul [Module.Finite A P] [Module.Projective A P] :
    Module.jacobson A P = Ring.jacobson A • (⊤ : Submodule A P) := by
  apply le_antisymm _ (Ring.jacobson_smul_top_le A P)
  intro x hx
  obtain ⟨n, f, g, hf, hg, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A P
  have hcoord (i : Fin n) : g x i ∈ Ring.jacobson A :=
    Module.le_comap_jacobson ((LinearMap.proj i).comp g) hx
  have hsum : g x = ∑ i : Fin n, Pi.single i (g x i) := by
    classical
    ext j
    simp
  have hxsum : x = ∑ i : Fin n, (g x i) • f (Pi.single i 1) := by
    classical
    calc
      x = f (g x) := (DFunLike.congr_fun hfg x).symm
      _ = ∑ i : Fin n, f (Pi.single i (g x i)) := by conv_lhs => rw [hsum, map_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have he : Pi.single i (g x i) = (g x i) • (Pi.single i 1 : Fin n → A) := by
          ext j
          by_cases hj : i = j
          · subst j; simp
          · simp [Ne.symm hj]
        rw [he, map_smul]
  rw [hxsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hcoord i) mem_top

/-- The noncommutative Nakayama step used in the manuscript. -/
theorem quotient_radical_nontrivial [Module.Finite A P] [Nontrivial P] :
    Nontrivial (P ⧸ (Ring.jacobson A • (⊤ : Submodule A P))) := by
  apply Submodule.Quotient.nontrivial_iff.mpr
  exact ne_of_lt (Submodule.jacobson_smul_lt_top (R := A) (M := P) ⊤)

/-- Any map into a simple module annihilates the radical of its domain. -/
theorem simple_map_radical_zero
    {S : Type v} [AddCommGroup S] [Module A S] [IsSimpleModule A S]
    (f : P →ₗ[A] S) (x : P) (hx : x ∈ Module.jacobson A P) : f x = 0 := by
  have h := Module.le_comap_jacobson f hx
  have hs : Module.jacobson A S = ⊥ := by
    apply bot_unique
    exact sInf_le isCoatom_bot
  simpa [hs] using h
end LittleFinitistic.PDRadical

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDResidueTensor ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open LinearMap Submodule
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable (N : Type u) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

public abbrev radicalProduct := Ring.jacobson A • (⊤ : Submodule A N)
public abbrev Top := N ⧸ radicalProduct (A := A) N

public def residuePair : Residue (A := A) →ₗ[k] N →ₗ[k] Top (A := A) N := by
  let f : A →ₗ[k] N →ₗ[k] Top (A := A) N :=
    { toFun := fun a =>
        { toFun := fun n => (radicalProduct N).mkQ (a • n)
          map_add' := fun x y => by simp [smul_add]
          map_smul' := fun c n => by simp [smul_comm a c] }
      map_add' := fun a b => by ext n; simp [add_smul]
      map_smul' := fun c a => by ext n; simp [smul_assoc] }
  exact ((rightRadical (A := A)).restrictScalars k).liftQ f (by
    intro a ha
    ext n
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact Submodule.smul_mem_smul ha mem_top)

@[simp] theorem residuePair_mk (a : A) (n : N) :
    residuePair (k := k) N (Submodule.Quotient.mk a) n =
      (radicalProduct N).mkQ (a • n) := rfl

public def residueEval : BalancedTensor.Tensor k A (Residue (A := A)) N →ₗ[k] Top (A := A) N :=
  BalancedTensor.lift (residuePair (k := k) N) (by
    intro a s n
    induction s using Submodule.Quotient.induction_on with
    | _ b => change (radicalProduct N).mkQ ((b*a) • n) = _; rw [mul_smul]; rfl)

public def residueInverse : Top (A := A) N →ₗ[k] BalancedTensor.Tensor k A (Residue (A := A)) N :=
  ((radicalProduct (A := A) N).restrictScalars k).liftQ
    (BalancedTensor.mk k A (Residue (A := A)) N (Submodule.Quotient.mk (1 : A))) (by
      intro n hn
      exact mk_radical_zero (k := k) (Residue (A := A)) residue_annihilated n hn _)

@[simp] theorem residueEval_mk (a : A) (n : N) :
    residueEval (k := k) N (BalancedTensor.mk k A (Residue (A := A)) N
      (Submodule.Quotient.mk a) n) = (radicalProduct N).mkQ (a • n) := rfl

@[simp] theorem residueInverse_mk (n : N) :
    residueInverse (k := k) N ((radicalProduct N).mkQ n) =
      BalancedTensor.mk k A (Residue (A := A)) N (Submodule.Quotient.mk (1 : A)) n := rfl

/-- The actual noncommutative tensor/quotient identification in cor:pd-detection. -/
public def residueTensorEquiv : BalancedTensor.Tensor k A (Residue (A := A)) N ≃ₗ[k] Top (A := A) N where
  __ := residueEval (k := k) N
  invFun := residueInverse (k := k) N
  left_inv z := by
    change residueInverse (k := k) N (residueEval (k := k) N z) = z
    induction z using BalancedTensor.induction_on with
    | hz => simp
    | ht s n =>
      induction s using Submodule.Quotient.induction_on with
      | _ a =>
        rw [residueEval_mk, residueInverse_mk, ← BalancedTensor.balance]
        congr 2
        change Submodule.Quotient.mk ((1 : A)*a) = Submodule.Quotient.mk a
        rw [one_mul]
    | ha x y hx hy => simp [hx,hy]
  right_inv z := by
    induction z using Submodule.Quotient.induction_on with
    | _ n =>
      change residueEval (k := k) N (residueInverse (k := k) N ((radicalProduct N).mkQ n)) = _
      rw [residueInverse_mk, residueEval_mk, one_smul]
      rfl

/-- Nakayama proves tensor detection for every finitely generated nonzero module. -/
theorem residueTensor_nontrivial [Module.Finite A N] [Nontrivial N] :
    Nontrivial (BalancedTensor.Tensor k A (Residue (A := A)) N) := by
  have := PDRadical.quotient_radical_nontrivial (A := A) N
  exact (residueTensorEquiv (k := k) N).toEquiv.nontrivial
end LittleFinitistic.PDTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDSquareZero ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDSquareZero
open Submodule
universe u
variable {A D : Type u} [Ring A] [Ring D]

/-- A square-zero ideal lies in the actual noncommutative Jacobson radical. -/
theorem squareZero_le_jacobson (I : Ideal A)
    (hI : ∀ a ∈ I, ∀ b ∈ I, a*b=0) : I ≤ Ring.jacobson A := by
  apply le_sInf
  intro L hL
  by_contra hn
  have hlt : L < L ⊔ I := lt_of_le_of_ne le_sup_left (fun he => hn (he ▸ le_sup_right))
  have htop : L ⊔ I = ⊤ := hL.2 _ hlt
  have hone : (1 : A) ∈ L ⊔ I := htop.symm ▸ mem_top
  obtain ⟨l, hl, x, hx, hlx⟩ := Submodule.mem_sup.mp hone
  have hxx : x*x=0 := hI x hx x hx
  have hleq : l=1-x := eq_sub_iff_add_eq.mpr hlx
  have heq : (1+x)*l=1 := by
    simp [hleq, mul_sub, add_mul, hxx]
  have h1 : (1 : A) ∈ L := heq ▸ L.smul_mem (1+x) hl
  exact hL.1 (Ideal.eq_top_of_isUnit_mem L h1 isUnit_one)

/-- A surjection with square-zero kernel pulls back the ring radical exactly. -/
theorem comap_jacobson (f : A →+* D) (hf : Function.Surjective f)
    (hsq : ∀ a ∈ RingHom.ker f, ∀ b ∈ RingHom.ker f, a*b=0) :
    Ideal.comap f (Ring.jacobson D) = Ring.jacobson A := by
  let : RingHomSurjective f := ⟨hf⟩
  exact Module.comap_jacobson_of_ker_le (f := f.toSemilinearMap) hf
    (squareZero_le_jacobson (RingHom.ker f) hsq)

variable {k : Type u} [Field k] [Algebra k D]
variable (X : Type u) [AddCommGroup X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [Module k X]
  [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]

/-- The manuscript's actual split square-zero projection has square-zero kernel. -/
theorem kernel_square_zero (a b : TrivSqZeroExt D X)
    (ha : a ∈ RingHom.ker (TrivSqZeroExt.fstHom k D X).toRingHom)
    (hb : b ∈ RingHom.ker (TrivSqZeroExt.fstHom k D X).toRingHom) : a*b=0 := by
  have ha0 : a.fst=0 := ha
  have hb0 : b.fst=0 := hb
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha0, hb0]

/-- rad(D ⋉ X) is the preimage of rad(D), hence consists precisely of pairs
whose D coordinate is in rad(D). The X coordinate is unrestricted. -/
theorem radical_eq_comap :
    Ring.jacobson (TrivSqZeroExt D X) =
      Ideal.comap (TrivSqZeroExt.fstHom k D X).toRingHom (Ring.jacobson D) := by
  symm
  apply comap_jacobson
  · intro d; exact ⟨TrivSqZeroExt.inl d, rfl⟩
  · exact fun a ha b hb => kernel_square_zero X a b ha hb

/-- Every simple A-module is annihilated by the square-zero ideal, as used
when identifying the simple modules with those over D. -/
theorem square_zero_ideal_le_radical :
    RingHom.ker (TrivSqZeroExt.fstHom k D X).toRingHom ≤ Ring.jacobson (TrivSqZeroExt D X) :=
  squareZero_le_jacobson _ (fun a ha b hb => kernel_square_zero X a b ha hb)
end LittleFinitistic.PDSquareZero

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDResidueRing ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- The right-module quotient used by tensor detection is the underlying
vector space of the usual quotient ring A/rad A. -/
public def residueRingEquiv : Residue (A := A) ≃ₗ[k] A ⧸ Ring.jacobson A :=
  LinearEquiv.refl k _
end LittleFinitistic.PDTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDResidueScalar ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDResidueScalar
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

/-- Name the generic residue scalar structure so concrete square-zero algebras
need not unfold their entire construction during typeclass search. -/
public abbrev moduleK : Module k (PDTensor.Residue (A := A)) := inferInstance

local instance {k A} [Field k] [Ring A] [Algebra k A] : Module k (OAI.LittleFinitistic.PDTensor.Residue (A := A)) := OAI.LittleFinitistic.PDResidueScalar.moduleK k A

theorem towerK : IsScalarTower k Aᵐᵒᵖ (PDTensor.Residue (A := A)) := inferInstance
end LittleFinitistic.PDResidueScalar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.FiniteBarResolution ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
open CategoryTheory
namespace DerivedBar
universe u
variable (k A N : Type u) [Field k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [FiniteDimensional k A] [FiniteDimensional k N]

/-- Every absolute bar word remains finite dimensional over the base field. -/
public instance term_finiteDimensional : (n : ℕ) → FiniteDimensional k (term k A N n)
  | 0 => inferInstanceAs (FiniteDimensional k N)
  | n+1 => by
    let := term_finiteDimensional n
    exact inferInstanceAs (FiniteDimensional k (A ⊗[k] term k A N n))

public instance term_finite (n : ℕ) : Module.Finite A (term k A N n) :=
  Module.Finite.of_restrictScalars_finite k A (term k A N n)

/-- The actual bar projective resolution has finitely generated free terms. -/
theorem projectiveResolution_finite (n : ℕ) :
    Module.Finite A ((projectiveResolution k A N).complex.X n) :=
  term_finite k A N (n+1)
omit [FiniteDimensional k A] [FiniteDimensional k N] in
theorem projectiveResolution_free (n : ℕ) :
    Module.Free A ((projectiveResolution k A N).complex.X n) :=
  term_free k A N n
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedBarResolution ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SelectedBarResolution
open SelectedOrdinaryAlgebra SelectedOrdinaryModules

/-- The genuine absolute bar projective resolution of each actual inflated
module. It can have infinitely many nonzero degrees. -/
public def resolution (Y : FiniteSelectionFamily.S.{0}) : ProjectiveResolution (module Y) :=
  DerivedBar.projectiveResolution ℂ A (Inflated Y)

theorem finite_free (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    Module.Finite A ((resolution Y).complex.X n) ∧
      Module.Free A ((resolution Y).complex.X n) :=
  ⟨DerivedBar.projectiveResolution_finite ℂ A (Inflated Y) n,
    DerivedBar.projectiveResolution_free ℂ A (Inflated Y) n⟩
end LittleFinitistic.SelectedBarResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDCovers ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDCovers
open Module LinearMap Submodule
universe u v
variable {A : Type u} [Ring A]
variable {E N : Type v} [AddCommGroup E] [Module A E]
  [AddCommGroup N] [Module A N]

/-- An epimorphism is right minimal if every endomorphism over it is surjective. -/
public def RightMinimal (p : E →ₗ[A] N) : Prop :=
  ∀ f : Module.End A E, p.comp f = p → Function.Surjective f

lemma comp_pow_eq {p : E →ₗ[A] N} {f : Module.End A E}
    (h : p.comp f = p) (n : ℕ) : p.comp (f ^ n) = p := by
  induction n with
  | zero => ext x; rfl
  | succ n ih => rw [pow_succ, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih, h]

/-- Fitting decomposition upgrades minimality among projective submodules to
right minimality of an actual epimorphism. -/
theorem rightMinimal_of_minimal [IsArtinian A E] [IsNoetherian A E]
    (p : E →ₗ[A] N) (S : Submodule A E)
    (hS : Minimal (fun T : Submodule A E =>
      Module.Projective A T ∧ Function.Surjective (p.comp T.subtype)) S) :
    RightMinimal (p.comp S.subtype) := by
  have : Module.Projective A S := hS.1.1
  intro f hf
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp f.eventually_isCompl_ker_pow_range_pow
  let r := f ^ (n+1)
  have hc : IsCompl (LinearMap.range r) (LinearMap.ker r) :=
    (hn (n+1) (by omega)).symm
  let R := LinearMap.range r
  have : Module.Projective A R := Module.Projective.of_split R.subtype
    (R.projectionOnto (LinearMap.ker r) hc) (Submodule.projectionOnto_comp_subtype hc)
  let T := R.map S.subtype
  let i : R →ₗ[A] E := S.subtype.comp R.subtype
  have hi : Function.Injective i := S.injective_subtype.comp R.injective_subtype
  have he : LinearMap.range i = T := by simp [i, T, LinearMap.range_comp]
  let e : R ≃ₗ[A] T := (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ he)
  have : Module.Projective A T := Module.Projective.of_equiv e
  have hpr : (p.comp S.subtype).comp r = p.comp S.subtype := comp_pow_eq hf _
  have hTsurj : Function.Surjective (p.comp T.subtype) := by
    intro y
    obtain ⟨x, hx⟩ := hS.1.2 y
    refine ⟨⟨S.subtype (r x), ⟨r x, mem_range_self r x, rfl⟩⟩, ?_⟩
    exact (DFunLike.congr_fun hpr x).trans hx
  have hTS : T ≤ S := by
    rintro x ⟨z, hz, rfl⟩
    exact z.property
  have hST : S ≤ T := hS.2 ⟨inferInstance, hTsurj⟩ hTS
  have hr : Function.Surjective r := by
    intro x
    obtain ⟨z, ⟨w, hw⟩, hz⟩ := hST x.property
    refine ⟨w, ?_⟩
    exact hw.trans (Subtype.ext hz)
  intro x
  obtain ⟨y, hy⟩ := hr x
  refine ⟨(f ^ n) y, ?_⟩
  simpa [r, pow_succ', Module.End.mul_eq_comp] using hy

/-- Every projective epimorphism from a finite-length module contains a
projective cover. This proves existence rather than assuming covers. -/
theorem exists_rightMinimal [IsArtinian A E] [IsNoetherian A E]
    [Module.Projective A E] (p : E →ₗ[A] N) (hp : Function.Surjective p) :
    ∃ S : Submodule A E, Module.Projective A S ∧
      Function.Surjective (p.comp S.subtype) ∧ RightMinimal (p.comp S.subtype) := by
  have : Module.Projective A (⊤ : Submodule A E) :=
    Module.Projective.of_equiv (Submodule.topEquiv : (⊤ : Submodule A E) ≃ₗ[A] E).symm
  obtain ⟨S, hS⟩ := WellFoundedLT.exists_minimal (inferInstance : WellFoundedLT (Submodule A E))
    {T : Submodule A E | Module.Projective A T ∧ Function.Surjective (p.comp T.subtype)}
    ⟨⊤, inferInstance, fun y => by obtain ⟨x, hx⟩ := hp y; exact ⟨⟨x, mem_top⟩, hx⟩⟩
  exact ⟨S, hS.1.1, hS.1.2, rightMinimal_of_minimal p S hS⟩
end LittleFinitistic.PDCovers

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDCoverRadical ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDCovers
open Module LinearMap Submodule
universe u
variable {A : Type u} [Ring A]
variable {E N : Type u} [AddCommGroup E] [Module A E]
  [AddCommGroup N] [Module A N]

/-- A projective right-minimal epimorphism has a superfluous kernel. -/
theorem eq_top_of_sup_ker [Module.Projective A E]
    (p : E →ₗ[A] N) (hp : Function.Surjective p) (hm : RightMinimal p)
    (L : Submodule A E) (hL : L ⊔ LinearMap.ker p = ⊤) : L = ⊤ := by
  have hsurj : Function.Surjective (p.comp L.subtype) := by
    intro y
    obtain ⟨x, hx⟩ := hp y
    have hm : x ∈ L ⊔ LinearMap.ker p := hL.symm ▸ mem_top
    obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp hm
    refine ⟨⟨z, hz⟩, ?_⟩
    have hw0 : p w = 0 := hw
    change p z = y
    rw [← hx, ← hzw, map_add, hw0, add_zero]
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (p.comp L.subtype) p hsurj
  have hfg : p.comp (L.subtype.comp g) = p := by rwa [← LinearMap.comp_assoc]
  have hfgsurj := hm (L.subtype.comp g) hfg
  apply top_unique
  intro x _
  obtain ⟨z, hz⟩ := hfgsurj x
  rw [← hz]
  exact (g z).property

/-- Projective-cover kernels lie in the actual module Jacobson radical. -/
theorem ker_le_jacobson [Module.Projective A E]
    (p : E →ₗ[A] N) (hp : Function.Surjective p) (hm : RightMinimal p) :
    LinearMap.ker p ≤ Module.jacobson A E := by
  apply le_sInf
  intro L hL
  by_contra h
  have hlt : L < L ⊔ LinearMap.ker p := lt_of_le_of_ne le_sup_left (fun he => h (he ▸ le_sup_right))
  have htop : L ⊔ LinearMap.ker p = ⊤ := hL.2 _ hlt
  exact hL.1 (eq_top_of_sup_ker p hp hm L htop)

/-- Over a finite-dimensional algebra every finite-dimensional module has an
actual finitely generated projective cover, constructed inside a finite free module. -/
theorem exists_finite_projective_cover
    {k : Type u} [Field k] [Algebra k A] [FiniteDimensional k A]
    [Module k N] [IsScalarTower k A N] [FiniteDimensional k N] :
    ∃ (n : ℕ) (S : Submodule A (Fin n → A)) (p : S →ₗ[A] N),
      Module.Projective A S ∧ Function.Surjective p ∧
      RightMinimal p ∧ LinearMap.ker p ≤ Module.jacobson A S := by
  have : Module.Finite A N := Module.Finite.of_restrictScalars_finite k A N
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A N
  have : IsArtinian A (Fin n → A) := isArtinian_of_tower k inferInstance
  have : IsNoetherian A (Fin n → A) := isNoetherian_of_tower k inferInstance
  obtain ⟨S, hS, hs, hm⟩ := exists_rightMinimal p hp
  have := hS
  exact ⟨n, S, p.comp S.subtype, hS, hs, hm, ker_le_jacobson _ hs hm⟩
end LittleFinitistic.PDCovers

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDMinimalData ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDMinimal
open Module LinearMap Submodule
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

/-- Finite-dimensional actual left modules, retaining the scalar compatibility. -/
public structure FiniteModule where
  carrier : Type u
  [add : AddCommGroup carrier]
  [moduleA : Module A carrier]
  [moduleK : Module k carrier]
  [tower : IsScalarTower k A carrier]
  [finite : FiniteDimensional k carrier]
public instance {k A} [Field k] [Ring A] [Algebra k A] (M : FiniteModule k A) : AddCommGroup M.carrier := M.add
public instance {k A} [Field k] [Ring A] [Algebra k A] (M : FiniteModule k A) : Module A M.carrier := M.moduleA
public instance {k A} [Field k] [Ring A] [Algebra k A] (M : FiniteModule k A) : Module k M.carrier := M.moduleK
public instance {k A} [Field k] [Ring A] [Algebra k A] (M : FiniteModule k A) : IsScalarTower k A M.carrier := M.tower
public instance {k A} [Field k] [Ring A] [Algebra k A] (M : FiniteModule k A) : FiniteDimensional k M.carrier := M.finite
public instance : CoeSort (FiniteModule k A) (Type u) := ⟨FiniteModule.carrier⟩

namespace FiniteModule
variable {k A}
public abbrev of (M : Type u) [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] [FiniteDimensional k M] : FiniteModule k A := ⟨M⟩
public def cat (M : FiniteModule k A) : ModuleCat A := ModuleCat.of A M
public instance (M : FiniteModule k A) : Module.Finite A M :=
  Module.Finite.of_restrictScalars_finite k A M
end FiniteModule

variable [FiniteDimensional k A]
/-- Projective covers with their actual maps and radical-kernel property. -/
public structure Cover (M : FiniteModule k A) where
  source : FiniteModule k A
  [projective : Module.Projective A source]
  π : source →ₗ[A] M
  surjective : Function.Surjective π
  minimal : PDCovers.RightMinimal π
  radical : LinearMap.ker π ≤ Ring.jacobson A • (⊤ : Submodule A source)
public instance {k A} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] {M : FiniteModule k A} (c : Cover k A M) : Module.Projective A c.source.carrier := c.projective

variable {k A}
theorem cover_nonempty (M : FiniteModule k A) : Nonempty (Cover k A M) := by
  obtain ⟨n, S, p, hP, hp, hm, hr⟩ := PDCovers.exists_finite_projective_cover (k := k) (A := A) (N := M)
  have := hP
  have : FiniteDimensional k S := Module.Finite.of_injective
    (S.subtype.restrictScalars k) S.injective_subtype
  have : Module.Finite A S := Module.Finite.of_restrictScalars_finite k A S
  refine ⟨⟨FiniteModule.of S, p, hp, hm, ?_⟩⟩
  exact hr.trans (PDRadical.jacobson_eq_smul S).le

public def cover (M : FiniteModule k A) : Cover k A M := Classical.choice (cover_nonempty M)

public abbrev next (M : FiniteModule k A) : FiniteModule k A := by
  have : FiniteDimensional k (LinearMap.ker (cover M).π) :=
    Module.Finite.of_injective ((LinearMap.ker (cover M).π).subtype.restrictScalars k)
      (Submodule.injective_subtype _)
  exact FiniteModule.of (LinearMap.ker (cover M).π)

public abbrev syzygy (M : FiniteModule k A) : ℕ → FiniteModule k A
  | 0 => M
  | n+1 => next (syzygy M n)

public abbrev term (M : FiniteModule k A) (n : ℕ) := (cover (syzygy M n)).source
public abbrev augment (M : FiniteModule k A) (n : ℕ) := (cover (syzygy M n)).π

public def differential (M : FiniteModule k A) (n : ℕ) : term M (n+1) →ₗ[A] term M n :=
  (LinearMap.ker (augment M n)).subtype.comp (augment M (n+1))

@[simp] theorem augment_differential (M : FiniteModule k A) (n : ℕ) :
    (augment M n).comp (differential M n) = 0 := by
  ext x
  exact (augment M (n+1) x).property

@[simp] theorem differential_comp (M : FiniteModule k A) (n : ℕ) :
    (differential M n).comp (differential M (n+1)) = 0 := by
  rw [differential, LinearMap.comp_assoc, augment_differential, LinearMap.comp_zero]

theorem range_differential (M : FiniteModule k A) (n : ℕ) :
    LinearMap.range (differential M n) = LinearMap.ker (augment M n) := by
  rw [differential, LinearMap.range_comp, LinearMap.range_eq_top.mpr (cover _).surjective,
    Submodule.map_top, Submodule.range_subtype]

theorem ker_differential (M : FiniteModule k A) (n : ℕ) :
    LinearMap.ker (differential M n) = LinearMap.ker (augment M (n+1)) := by
  ext x
  change ((augment M (n+1) x : LinearMap.ker (augment M n)) : term M n) = 0 ↔
    augment M (n+1) x = 0
  constructor
  · intro h; exact Subtype.ext h
  · intro h; exact congrArg (fun z : LinearMap.ker (augment M n) => z.val) h

theorem exact_differential (M : FiniteModule k A) (n : ℕ) :
    LinearMap.range (differential M (n+1)) = LinearMap.ker (differential M n) := by
  rw [range_differential, ker_differential]

theorem differential_radical (M : FiniteModule k A) (n : ℕ) :
    LinearMap.range (differential M n) ≤
      Ring.jacobson A • (⊤ : Submodule A (term M n)) := by
  rw [range_differential]
  exact (cover _).radical
end LittleFinitistic.PDMinimal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDMinimalResolution ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDMinimal
open CategoryTheory CategoryTheory.Limits
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
variable (M : FiniteModule k A)

/-- The actual chain complex of the successive projective covers. -/
public def complex : ChainComplex (ModuleCat A) ℕ := ChainComplex.of
  (fun n => (term M n).cat)
  (fun n => ModuleCat.ofHom (differential M n))
  (fun n => ModuleCat.hom_ext (differential_comp M n))

@[simp] theorem complex_d (n : ℕ) :
    (complex M).d (n+1) n = ModuleCat.ofHom (differential M n) := by
  exact ChainComplex.of_d (fun n => (term M n).cat)
    (fun n => ModuleCat.ofHom (differential M n)) n

public instance term_projective (n : ℕ) : Projective ((complex M).X n) := by
  exact (IsProjective.iff_projective _).mp (cover (syzygy M n)).projective

lemma complex_exactAt (n : ℕ) : (complex M).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
  change LinearMap.range ((complex M).d (n+2) (n+1)).hom =
    LinearMap.ker ((complex M).d (n+1) n).hom
  rw [complex_d, complex_d]
  exact exact_differential M n

lemma complex_d_augment : (complex M).d 1 0 ≫ ModuleCat.ofHom (augment M 0) = 0 := by
  rw [complex_d]
  exact ModuleCat.hom_ext (augment_differential M 0)

lemma complex_exact_augment :
    (ShortComplex.mk _ _ (complex_d_augment M)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
  change LinearMap.range ((complex M).d 1 0).hom = LinearMap.ker (augment M 0)
  rw [complex_d]
  exact range_differential M 0

public instance augment_epi : Epi (ModuleCat.ofHom (augment M 0)) :=
  (ModuleCat.epi_iff_surjective _).mpr (cover _).surjective

/-- A projective resolution, including its augmentation quasi-isomorphism. -/
public def resolution : ProjectiveResolution M.cat where
  complex := complex M
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (augment M 0),
    complex_d_augment M⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      ·
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨complex_exact_augment M, augment_epi M⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by erw [Category.id_comp])
          (by erw [Category.id_comp])
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact complex_exactAt M n
      · apply ChainComplex.exactAt_succ_single_obj⟩
end LittleFinitistic.PDMinimal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDDimension ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDMinimal
open CategoryTheory CategoryTheory.Limits
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

lemma cover_subsingleton (M : FiniteModule k A) [Subsingleton M] :
    Subsingleton (cover M).source := by
  have hp : (cover M).π = 0 := Subsingleton.elim _ _
  have hsurj := (cover M).minimal 0 (by simp [hp])
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, ha⟩ := hsurj x
  obtain ⟨b, hb⟩ := hsurj y
  exact ha.symm.trans hb

lemma cover_injective (M : FiniteModule k A) [Module.Projective A M] :
    Function.Injective (cover M).π := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (cover M).π LinearMap.id
    (cover M).surjective
  have he : (cover M).π.comp (g.comp (cover M).π) = (cover M).π := by
    rw [← LinearMap.comp_assoc, hg, LinearMap.id_comp]
  have hs := (cover M).minimal _ he
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨y, hy⟩ := hs x
    exact ⟨(cover M).π y, hy⟩
  have hgp : g.comp (cover M).π = LinearMap.id := by
    ext x
    obtain ⟨y, rfl⟩ := hgs x
    exact congrArg g (DFunLike.congr_fun hg y)
  exact LinearMap.injective_of_comp_eq_id _ _ hgp

lemma next_subsingleton_of_projective (M : FiniteModule k A) [Module.Projective A M] :
    Subsingleton (next M) := by
  have he := LinearMap.ker_eq_bot.mpr (cover_injective M)
  change Subsingleton (LinearMap.ker (cover M).π)
  rw [he]
  infer_instance

/-- Vanishing of a term of the constructed resolution gives the standard
categorical projective-dimension bound. -/
theorem pdLT_of_term_zero (M : FiniteModule k A) (n i : ℕ)
    (hz : Subsingleton (term M (i+n))) :
    HasProjectiveDimensionLT (syzygy M i).cat n := by
  induction n generalizing i with
  | zero =>
    have : Subsingleton (term M i) := by simpa using hz
    have : Subsingleton (syzygy M i) :=
      Function.Surjective.subsingleton (cover _).surjective
    exact (hasProjectiveDimensionLT_zero_iff_isZero _).mpr
      (ModuleCat.isZero_iff_subsingleton.mpr (show Subsingleton (syzygy M i) from inferInstance))
  | succ n ih =>
    have hnext : HasProjectiveDimensionLT (syzygy M (i+1)).cat n :=
      ih (i+1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz)
    have hs := LinearMap.shortExact_shortComplexKer (cover (syzygy M i)).surjective
    exact hs.hasProjectiveDimensionLT_X₃ n hnext inferInstance

lemma syzygy_projective (M : FiniteModule k A) (n i : ℕ)
    (h : HasProjectiveDimensionLT (syzygy M i).cat (n+1)) :
    Projective (syzygy M (i+n)).cat := by
  induction n generalizing i with
  | zero =>
    simpa using projective_iff_hasProjectiveDimensionLT_one.mpr h
  | succ n ih =>
    have hs := LinearMap.shortExact_shortComplexKer (cover (syzygy M i)).surjective
    have hn : HasProjectiveDimensionLT (syzygy M (i+1)).cat (n+1) :=
      (hs.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp h
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (i+1) hn

/-- Finite projective dimension forces the minimal resolution to terminate. -/
theorem term_zero_of_pdLE (M : FiniteModule k A) (n : ℕ)
    (h : HasProjectiveDimensionLE M.cat n) : Subsingleton (term M (n+1)) := by
  have hp := syzygy_projective M n 0 h
  rw [Nat.zero_add] at hp
  have : Module.Projective A (syzygy M n) :=
    (IsProjective.iff_projective _).mpr (by simpa only [Nat.zero_add, FiniteModule.cat] using hp)
  have : Subsingleton (syzygy M (n+1)) := next_subsingleton_of_projective (syzygy M n)
  exact cover_subsingleton _

/-- The actual minimal-resolution term criterion, proved from covers and
short-exact-sequence dimension shifting. -/
theorem pdLE_iff_term_zero (M : FiniteModule k A) (n : ℕ) :
    HasProjectiveDimensionLE M.cat n ↔ Subsingleton (term M (n+1)) :=
  ⟨term_zero_of_pdLE M n, fun h => pdLT_of_term_zero M (n+1) 0 (by simpa using h)⟩
end LittleFinitistic.PDMinimal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedMinimalResolution ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedMinimalResolution
open SelectedOrdinaryAlgebra SelectedOrdinaryModules

public abbrev finiteModule (Y : FiniteSelectionFamily.S.{0}) : PDMinimal.FiniteModule ℂ A :=
  PDMinimal.FiniteModule.of (Inflated Y)

/-- A genuine minimal projective resolution of each actual constructed A-module. -/
public def resolution (Y : FiniteSelectionFamily.S.{0}) : ProjectiveResolution (SelectedOrdinaryModules.module Y) :=
  PDMinimal.resolution (finiteModule Y)

/-- The constructed A-module has projective dimension at most n precisely when
its actual minimal projective resolution has zero term n+1. -/
theorem dimension_iff (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    HasProjectiveDimensionLE (SelectedOrdinaryModules.module Y) n ↔
      Subsingleton (PDMinimal.term (finiteModule Y) (n+1)) :=
  PDMinimal.pdLE_iff_term_zero (finiteModule Y) n

/-- The actual minimal-resolution terms are projective. -/
theorem projective (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    Projective ((resolution Y).complex.X n) := inferInstance
end LittleFinitistic.SelectedMinimalResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDResidueSemisimple ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

include k in
/-- The actual residue right module is semisimple. -/
theorem residue_semisimple : IsSemisimpleModule Aᵐᵒᵖ (Residue (A := A)) := by
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  let S := A ⧸ Ring.jacobson A
  let q : A →+* S := Ideal.Quotient.mk (Ring.jacobson A)
  have : IsSemisimpleRing S := inferInstance
  have : IsSemisimpleRing Sᵐᵒᵖ := inferInstance
  have : RingHomSurjective q.op := ⟨fun s => by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective s.unop
    exact ⟨MulOpposite.op a, congrArg MulOpposite.op ha⟩⟩
  let f : A →ₛₗ[q.op] Sᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op (q a)
      map_add' := fun a b => by simp
      map_smul' := fun a b => by change MulOpposite.op (q (b*a.unop)) = _; simp }
  let e : Residue (A := A) →ₛₗ[q.op] Sᵐᵒᵖ :=
    (rightRadical (A := A)).liftQ f (by
      intro a ha
      change MulOpposite.op (Ideal.Quotient.mk (Ring.jacobson A) a) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr ha, MulOpposite.op_zero])
  have hef : (fun s => e s) = (fun s : Residue (A := A) => MulOpposite.op (residueRingEquiv (k := k) s)) := by
    funext s
    induction s using Submodule.Quotient.induction_on with
    | _ a => rfl
  have he : Function.Bijective e := by
    change Function.Bijective (fun s => e s)
    rw [hef]
    exact MulOpposite.op_bijective.comp (residueRingEquiv (k := k)).bijective
  exact (e.isSemisimpleModule_iff_of_bijective he).mpr inferInstance
end LittleFinitistic.PDTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDTensorFunctor ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open CategoryTheory
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

public abbrev ScalarModule (M : ModuleCat.{u} A) :=
  (ModuleCat.restrictScalars (algebraMap k A)).obj M

public instance scalarModuleTower (M : ModuleCat.{u} A) :
    IsScalarTower k A (ScalarModule k A M) where
  smul_assoc c a m := by
    change (c • a) • (m : M) = algebraMap k A c • (a • (m : M))
    rw [Algebra.smul_def, mul_smul]

variable (U : Type u) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]

/-- Tensor with a fixed right module, on actual left modules over A. -/
public def tensorFunctor : ModuleCat.{u} A ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k (BalancedTensor.Tensor k A U (ScalarModule k A M))
  map {M N} f := ModuleCat.ofHom
    (mapRight (k := k) (M := ScalarModule k A M) (N := ScalarModule k A N) U f.hom)
  map_id M := by apply ModuleCat.hom_ext; apply BalancedTensor.ext; intros; rfl
  map_comp f g := by apply ModuleCat.hom_ext; apply BalancedTensor.ext; intros; rfl

public instance tensorFunctorAdditive : (tensorFunctor k A U).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    apply BalancedTensor.ext
    intro u m
    exact map_add (BalancedTensor.mk k A U (ScalarModule k A N) u) (f.hom m) (g.hom m)
end LittleFinitistic.PDTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDTor ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open CategoryTheory CategoryTheory.Limits
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable (U : Type u) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]

/-- Tor is the left derived functor of the actual balanced tensor functor. -/
public abbrev Tor (M : ModuleCat.{u} A) (n : ℕ) : ModuleCat.{u} k :=
  ((tensorFunctor k A U).leftDerived n).obj M

variable [FiniteDimensional k A] (M : PDMinimal.FiniteModule k A)

public def model : ChainComplex (ModuleCat k) ℕ :=
  ((tensorFunctor k A U).mapHomologicalComplex _).obj (PDMinimal.complex M)

/-- The chosen minimal resolution computes this actual derived functor. -/
public def torIsoModel (n : ℕ) : Tor (k := k) U M.cat n ≅ (model U M).homology n :=
  (PDMinimal.resolution M).isoLeftDerivedObj (tensorFunctor k A U) n

variable (hU : ∀ a ∈ Ring.jacobson A, ∀ u : U, MulOpposite.op a • u = 0)

include hU in
/-- Minimality annihilates every tensor differential, including non-adjacent ones. -/
theorem model_d_zero (i j : ℕ) : (model U M).d i j = 0 := by
  change (tensorFunctor k A U).map ((PDMinimal.complex M).d i j) = 0
  by_cases h : i = j+1
  · subst i
    rw [PDMinimal.complex_d]
    apply ModuleCat.hom_ext
    exact @mapRight_radical_zero k A _ _ _ U _ _ _
      (ScalarModule k A (PDMinimal.term M (j+1)).cat)
      (ScalarModule k A (PDMinimal.term M j).cat)
      _ _ _ (scalarModuleTower k A (PDMinimal.term M (j+1)).cat)
      _ _ _ (scalarModuleTower k A (PDMinimal.term M j).cat)
      hU (PDMinimal.differential M j) (PDMinimal.differential_radical M j)
  · rw [(PDMinimal.complex M).shape i j (by change ¬ j+1=i; exact Ne.symm h)]
    exact Functor.map_zero _ _ _

/-- Homology of the tensor of a minimal resolution is its term, because all
its differentials have been proved zero. -/
public def torIsoTerm (n : ℕ) : Tor (k := k) U M.cat n ≅
    (tensorFunctor k A U).obj (PDMinimal.term M n).cat :=
  torIsoModel U M n ≪≫
    (ShortComplex.LeftHomologyData.ofZeros ((model U M).sc n)
      (model_d_zero U M hU _ _) (model_d_zero U M hU _ _)).homologyIso
end LittleFinitistic.PDTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDSimpleTensor ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open CategoryTheory CategoryTheory.Limits
universe u
variable {A : Type u} [Ring A]

/-- For an Artinian ring the left-defined ring radical annihilates every
actual simple right module. The proof uses cyclicity and a genuine inverse;
it does not assume a left/right-radical identification theorem. -/
theorem right_simple_annihilated [IsArtinianRing A]
    (U : Type u) [AddCommGroup U] [Module Aᵐᵒᵖ U] [IsSimpleModule Aᵐᵒᵖ U]
    (a : A) (ha : a ∈ Ring.jacobson A) (u : U) : MulOpposite.op a • u=0 := by
  by_contra hv
  obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective Aᵐᵒᵖ hv u
  change b • (MulOpposite.op a • u) = u at hb
  have hab : -(a*b.unop) ∈ (⊥ : Ideal A).jacobson := by
    rw [Ideal.jacobson_bot]
    exact (Ring.jacobson A).neg_mem ((Ring.jacobson A).mul_mem_right b.unop ha)
  obtain ⟨z, hz⟩ := Ideal.exists_mul_add_sub_mem_of_mem_jacobson (-(a*b.unop)) hab
  have hz1 : z * (1-a*b.unop)=1 := by
    have h : z * (-(a*b.unop)+1)-1=0 := hz
    simpa [sub_eq_add_neg, add_comm] using sub_eq_zero.mp h
  have hz2 : (1-a*b.unop)*z=1 := mul_eq_one_comm.mp hz1
  have hu : MulOpposite.op (1-a*b.unop) • u=0 := by
    simp [MulOpposite.op_sub, MulOpposite.op_mul, sub_smul, mul_smul, hb]
  have hu0 : u=0 := by
    calc
      u = MulOpposite.op ((1-a*b.unop)*z) • u := by rw [hz2, MulOpposite.op_one, one_smul]
      _ = MulOpposite.op z • (MulOpposite.op (1-a*b.unop) • u) := by
        rw [MulOpposite.op_mul, mul_smul]
      _ = 0 := by rw [hu, smul_zero]
  apply hv
  rw [hu0, smul_zero]

variable {k : Type u} [Field k] [Algebra k A] [FiniteDimensional k A]
variable (U : Type u) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]
  [IsSimpleModule Aᵐᵒᵖ U]
variable (M : PDMinimal.FiniteModule k A)

/-- The derived tensor with every actual simple right module is the tensor
of that simple module with the n-th minimal projective-resolution term. -/
public def simpleTorIsoTerm (n : ℕ) : Tor (k := k) U M.cat n ≅
    (tensorFunctor k A U).obj (PDMinimal.term M n).cat := by
  haveI : IsArtinianRing A := isArtinian_of_tower k inferInstance
  exact torIsoTerm U M (right_simple_annihilated U) n
end LittleFinitistic.PDTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDDetection ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open CategoryTheory CategoryTheory.Limits
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- Nakayama detects zero modules using the actual radical-quotient tensor. -/
theorem residueTensor_subsingleton_iff
    (N : Type u) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    [Module.Finite A N] :
    Subsingleton (BalancedTensor.Tensor k A (Residue (A := A)) N) ↔ Subsingleton N := by
  constructor
  · intro h
    by_contra hn
    have : Nontrivial N := not_subsingleton_iff_nontrivial.mp hn
    have := residueTensor_nontrivial (k := k) (A := A) N
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (BalancedTensor.Tensor k A (Residue (A := A)) N)
    exact hxy (h.elim x y)
  · intro h
    have := h
    infer_instance

variable [FiniteDimensional k A] (M : PDMinimal.FiniteModule k A)

/-- For the semisimple quotient S, the n-th Tor is zero exactly when the n-th
term of the constructed minimal projective resolution is zero. -/
theorem residueTor_zero_iff_term (n : ℕ) :
    IsZero (Tor (k := k) (Residue (A := A)) M.cat n) ↔
      Subsingleton (PDMinimal.term M n) := by
  let e := torIsoTerm (Residue (A := A)) M residue_annihilated n
  rw [e.isZero_iff]
  change IsZero (ModuleCat.of k (BalancedTensor.Tensor k A (Residue (A := A))
    (ScalarModule k A (PDMinimal.term M n).cat))) ↔ _
  rw [ModuleCat.isZero_iff_subsingleton]
  have : Module.Finite A (ScalarModule k A (PDMinimal.term M n).cat) :=
    show Module.Finite A (PDMinimal.term M n) from inferInstance
  exact residueTensor_subsingleton_iff (k := k) (ScalarModule k A (PDMinimal.term M n).cat)

/-- Projective dimension of a finite-dimensional module over an actual
finite-dimensional algebra is detected by its derived tensor with A/rad A.
No detection theorem is assumed: the proof constructs minimal resolutions. -/
theorem pdLE_iff_residueTor_zero (n : ℕ) :
    HasProjectiveDimensionLE M.cat n ↔
      IsZero (Tor (k := k) (Residue (A := A)) M.cat (n+1)) := by
  rw [PDMinimal.pdLE_iff_term_zero, residueTor_zero_iff_term]

/-- The finite-projective-dimension implication used in cor:pd-detection. -/
theorem finite_pd_of_bounded_residueTor
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero (Tor (k := k) (Residue (A := A)) M.cat n)) :
    ∃ b : ℕ, HasProjectiveDimensionLE M.cat b := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, (pdLE_iff_residueTor_zero M b).mpr (hb (b+1) (by omega))⟩

/-- The conclusion uses mathlib's actual numerical projective dimension. -/
theorem projectiveDimension_le_of_residueTor_zero (n : ℕ)
    (h : IsZero (Tor (k := k) (Residue (A := A)) M.cat (n+1))) :
    projectiveDimension M.cat ≤ n :=
  (projectiveDimension_le_iff _ _).mpr ((pdLE_iff_residueTor_zero M n).mpr h)
end LittleFinitistic.PDTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDLowerBound ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open CategoryTheory CategoryTheory.Limits
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
variable (U : Type u) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]
variable (M : PDMinimal.FiniteModule k A)

/-- Any right module detects a lower bound through nonzero Tor; it need not
be flat, finite-dimensional, or annihilated by the radical. -/
theorem tor_zero_of_pdLT (n : ℕ) (h : HasProjectiveDimensionLT M.cat n) :
    IsZero (Tor (k := k) U M.cat n) := by
  have ht : Subsingleton (PDMinimal.term M n) := by
    cases n with
    | zero =>
      have hm := (hasProjectiveDimensionLT_zero_iff_isZero _).mp h
      have : Subsingleton M := ModuleCat.subsingleton_of_isZero hm
      exact PDMinimal.cover_subsingleton M
    | succ n => exact PDMinimal.term_zero_of_pdLE M n h
  have hz : IsZero (PDMinimal.term M n).cat := ModuleCat.isZero_iff_subsingleton.mpr ht
  have hm : IsZero ((model U M).X n) := (tensorFunctor k A U).map_isZero hz
  exact (HomologicalComplex.ExactAt.of_isZero hm).isZero_homology.of_iso (torIsoModel U M n)

theorem le_projectiveDimension_of_nonzero_Tor (n : ℕ)
    (h : ¬ IsZero (Tor (k := k) U M.cat n)) : n ≤ projectiveDimension M.cat := by
  by_contra hn
  exact h (tor_zero_of_pdLT U M n (projectiveDimension_lt_iff.mp (lt_of_not_ge hn)))

theorem lower_bound_of_nonzero_Tor (r n : ℕ) (hrn : r ≤ n)
    (h : ¬ IsZero (Tor (k := k) U M.cat n)) : r ≤ projectiveDimension M.cat := by
  exact le_trans (by exact_mod_cast hrn) (le_projectiveDimension_of_nonzero_Tor U M n h)

/-- Bounded radical-quotient Tor gives finite numerical projective dimension. -/
theorem projectiveDimension_lt_top_of_bounded_residueTor
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero (Tor (k := k) (Residue (A := A)) M.cat n)) :
    projectiveDimension M.cat < ⊤ := by
  obtain ⟨b, hb⟩ := h
  exact lt_of_le_of_lt
    (projectiveDimension_le_of_residueTor_zero M b (hb (b+1) (by omega))) (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top b))
end LittleFinitistic.PDTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDAllSimples ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open CategoryTheory CategoryTheory.Limits Submodule
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- A nonzero finite module is detected by tensor with an actual simple right
submodule of A/rad A. This is an existence proof, not an assumed simple detector. -/
theorem exists_simple_tensor_nonzero
    (N : Type u) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    [Module.Finite A N] [Nontrivial N] :
    ∃ S : Submodule Aᵐᵒᵖ (Residue (A := A)), IsSimpleModule Aᵐᵒᵖ S ∧
      ¬ Subsingleton (BalancedTensor.Tensor k A S N) := by
  have := residue_semisimple (k := k) (A := A)
  by_contra h
  have hS (S : Submodule Aᵐᵒᵖ (Residue (A := A))) (hs : IsSimpleModule Aᵐᵒᵖ S) :
      Subsingleton (BalancedTensor.Tensor k A S N) := by
    by_contra hn
    exact h ⟨S, hs, hn⟩
  let K : Submodule Aᵐᵒᵖ (Residue (A := A)) :=
    { carrier := {u | ∀ n : N, BalancedTensor.mk k A (Residue (A := A)) N u n=0}
      zero_mem' := fun n => LinearMap.congr_fun (map_zero (BalancedTensor.mk k A (Residue (A := A)) N)) n
      add_mem' := fun hu hv n => by
        change (BalancedTensor.mk k A (Residue (A := A)) N ( _ + _)) n=0
        rw [map_add, LinearMap.add_apply, hu, hv, add_zero]
      smul_mem' := fun a u hu n => by
        rw [show a = MulOpposite.op a.unop from rfl, BalancedTensor.balance]
        exact hu _ }
  have hK : (⊤ : Submodule Aᵐᵒᵖ (Residue (A := A))) ≤ K := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top Aᵐᵒᵖ (Residue (A := A))]
    apply sSup_le
    intro S hs u hu n
    let f := BalancedTensor.mapLeft (k := k) N S.subtype
    have hz : BalancedTensor.mk k A S N ⟨u,hu⟩ n = 0 := (hS S hs).elim _ _
    have hz' := congrArg f hz
    simpa [f] using hz'
  have hz (z : BalancedTensor.Tensor k A (Residue (A := A)) N) : z=0 := by
    induction z using BalancedTensor.induction_on with
    | hz => rfl
    | ht u n => exact hK mem_top n
    | ha x y hx hy => rw [hx,hy,add_zero]
  have := residueTensor_nontrivial (k := k) (A := A) N
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (BalancedTensor.Tensor k A (Residue (A := A)) N)
  exact hxy ((hz x).trans (hz y).symm)

variable (M : PDMinimal.FiniteModule k A)

/-- The exact simple-module form of projective-dimension detection. The test
modules here are actual simple right submodules of the fixed radical quotient. -/
theorem pdLE_iff_simpleTor_zero (n : ℕ) :
    HasProjectiveDimensionLE M.cat n ↔
      ∀ S : Submodule Aᵐᵒᵖ (Residue (A := A)), IsSimpleModule Aᵐᵒᵖ S →
        IsZero (Tor (k := k) S M.cat (n+1)) := by
  constructor
  · intro h S _
    exact tor_zero_of_pdLT S M (n+1) h
  · intro h
    apply (PDMinimal.pdLE_iff_term_zero M n).mpr
    by_contra ht
    have : Nontrivial (PDMinimal.term M (n+1)) := not_subsingleton_iff_nontrivial.mp ht
    have : Nontrivial (ScalarModule k A (PDMinimal.term M (n+1)).cat) :=
      show Nontrivial (PDMinimal.term M (n+1)) from inferInstance
    have : Module.Finite A (ScalarModule k A (PDMinimal.term M (n+1)).cat) :=
      show Module.Finite A (PDMinimal.term M (n+1)) from inferInstance
    obtain ⟨S, hS, hnonzero⟩ := exists_simple_tensor_nonzero (k := k) (A := A)
      (ScalarModule k A (PDMinimal.term M (n+1)).cat)
    have := hS
    have hz := (h S hS).of_iso (simpleTorIsoTerm S M (n+1)).symm
    exact hnonzero (ModuleCat.isZero_iff_subsingleton.mp hz)
end LittleFinitistic.PDTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDResolutionDetection ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open CategoryTheory CategoryTheory.Limits
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
variable (M : PDMinimal.FiniteModule k A)

theorem bounded_residueTor_of_finite_pd
    (h : ∃ b : ℕ, HasProjectiveDimensionLE M.cat b) :
    ∃ b : ℕ, ∀ n, b < n → IsZero (Tor (k := k) (Residue (A := A)) M.cat n) := by
  obtain ⟨b, hb⟩ := h
  have : HasProjectiveDimensionLT M.cat (b+1) := hb
  refine ⟨b, fun n hn => tor_zero_of_pdLT (Residue (A := A)) M n ?_⟩
  exact hasProjectiveDimensionLT_of_ge M.cat (b+1) n (by omega)

/-- Finite projective dimension is equivalent to bounded actual residue Tor. -/
theorem finite_pd_iff_bounded_residueTor :
    projectiveDimension M.cat ≠ ⊤ ↔
      ∃ b : ℕ, ∀ n, b < n → IsZero (Tor (k := k) (Residue (A := A)) M.cat n) := by
  rw [projectiveDimension_ne_top_iff]
  exact ⟨bounded_residueTor_of_finite_pd M, finite_pd_of_bounded_residueTor M⟩

/-- The upper detector accepts any actual projective resolution, including a
bar resolution once its exactness and projectivity have been proved. -/
theorem finite_pd_of_resolution
    (P : ProjectiveResolution M.cat)
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero
      (((tensorFunctor k A (Residue (A := A))).mapHomologicalComplex _).obj P.complex |>.homology n)) :
    projectiveDimension M.cat < ⊤ := by
  apply projectiveDimension_lt_top_of_bounded_residueTor M
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun n hn => (hb n hn).of_iso
    (P.isoLeftDerivedObj (tensorFunctor k A (Residue (A := A))) n)⟩

variable (U : Type u) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]

/-- The lower detector also accepts any actual projective resolution.
The nonzero class can be supplied by a summand of the bar decomposition. -/
theorem lower_bound_of_resolution (P : ProjectiveResolution M.cat) (r n : ℕ) (hrn : r ≤ n)
    (h : ¬ IsZero (((tensorFunctor k A U).mapHomologicalComplex _).obj P.complex |>.homology n)) :
    r ≤ projectiveDimension M.cat := by
  apply lower_bound_of_nonzero_Tor U M r n hrn
  intro hz
  exact h (hz.of_iso (P.isoLeftDerivedObj (tensorFunctor k A U) n).symm)
end LittleFinitistic.PDTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDBarDetection ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.PDBar
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
variable (M : PDMinimal.FiniteModule k A)
variable (U : Type u) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]

public abbrev tensorComplex (P : ProjectiveResolution M.cat) : ChainComplex (ModuleCat k) ℕ :=
  ((PDTensor.tensorFunctor k A U).mapHomologicalComplex _).obj P.complex

/-- Any actual projective resolution computes the same Tor, including the
constructed absolute bar resolution. -/
public def torIsoResolution (P : ProjectiveResolution M.cat) (n : ℕ) :
    PDTensor.Tor (k := k) U M.cat n ≅ (tensorComplex M U P).homology n :=
  P.isoLeftDerivedObj (PDTensor.tensorFunctor k A U) n

public abbrev resolution : ProjectiveResolution M.cat := DerivedBar.projectiveResolution k A M

/-- No extra identification between the bar augmentation and M is assumed. -/
public def torIsoBar (n : ℕ) :
    PDTensor.Tor (k := k) U M.cat n ≅ (tensorComplex M U (resolution M)).homology n :=
  torIsoResolution M U (resolution M) n

variable {U}
theorem pdLE_iff_residue_resolution (P : ProjectiveResolution M.cat) (n : ℕ) :
    HasProjectiveDimensionLE M.cat n ↔
      IsZero ((tensorComplex M (PDTensor.Residue (A := A)) P).homology (n+1)) := by
  rw [PDTensor.pdLE_iff_residueTor_zero M n]
  exact (torIsoResolution M _ P (n+1)).isZero_iff

theorem pdLE_iff_simple_resolution (P : ProjectiveResolution M.cat) (n : ℕ) :
    HasProjectiveDimensionLE M.cat n ↔
      ∀ S : Submodule Aᵐᵒᵖ (PDTensor.Residue (A := A)), IsSimpleModule Aᵐᵒᵖ S →
        IsZero ((tensorComplex M S P).homology (n+1)) := by
  rw [PDTensor.pdLE_iff_simpleTor_zero M n]
  exact forall_congr' fun S => imp_congr_right fun _ =>
    (torIsoResolution M S P (n+1)).isZero_iff
end LittleFinitistic.PDBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDDerivedBarConsumer ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.PDBar
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} k) :=
  HasDerivedCategory.standard (ModuleCat.{u} k)

/-- Actual derived object of a nonnegative chain complex, with degree n sent to -n. -/
public abbrev derivedObject (C : ChainComplex (ModuleCat.{u} k) ℕ) :=
  DerivedCategory.Q.obj (C.extend ComplexShape.embeddingDownNat)

public def derivedHomologyIso (C : ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat k) (-(n : ℤ))).obj (derivedObject C) ≅
      C.homology n :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat k) (-(n : ℤ))).app _ ≪≫
    C.extendHomologyIso ComplexShape.embeddingDownNat rfl

variable (M : PDMinimal.FiniteModule k A) (P : ProjectiveResolution M.cat)

/-- A supplied actual derived bar comparison and bounded residue cohomology
imply finite projective dimension. The comparison is an explicit input. -/
theorem finite_pd_of_derived_iso
    (Z : DerivedCategory (ModuleCat.{u} k))
    (e : derivedObject (tensorComplex M (PDTensor.Residue (A := A)) P) ≅ Z)
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat k) (-(n : ℤ))).obj Z)) :
    projectiveDimension M.cat < ⊤ := by
  apply PDTensor.finite_pd_of_resolution M P
  obtain ⟨b,hb⟩ := h
  refine ⟨b, fun n hn => ?_⟩
  exact (hb n hn).of_iso
    ((DerivedCategory.homologyFunctor (ModuleCat k) (-(n : ℤ))).mapIso e.symm ≪≫
      derivedHomologyIso _ n).symm

variable (U : Type u) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]

/-- Nonzero cohomology of a retract of the supplied actual derived bar object
provides the lower pd bound. Inclusion and projection retain the summand data. -/
theorem lower_bound_of_derived_retract
    (Z T : DerivedCategory (ModuleCat.{u} k))
    (e : derivedObject (tensorComplex M U P) ≅ Z)
    (i : T ⟶ Z) (p : Z ⟶ T) (hip : i ≫ p = 𝟙 T)
    (r n : ℕ) (hrn : r ≤ n)
    (h : ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat k) (-(n : ℤ))).obj T)) :
    r ≤ projectiveDimension M.cat := by
  apply PDTensor.lower_bound_of_resolution M U P r n hrn
  intro hz
  let F := DerivedCategory.homologyFunctor (ModuleCat k) (-(n : ℤ))
  have hz' : IsZero (F.obj Z) := hz.of_iso
    (F.mapIso e.symm ≪≫ derivedHomologyIso _ n)
  apply h
  apply (IsZero.iff_id_eq_zero _).mpr
  have he : F.map i ≫ F.map p = 𝟙 (F.obj T) := by rw [← F.map_comp, hip, F.map_id]
  rw [← he, hz'.eq_of_tgt (F.map i) 0, zero_comp]
end LittleFinitistic.PDBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDSquareZeroResidue ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.PDSquareZero
universe u
variable {A D : Type u} [Ring A] [Ring D]

/-- The radical quotient is unchanged by a square-zero kernel. -/
public def residueQuotientEquiv (f : A →+* D) (hf : Function.Surjective f)
    (hsq : ∀ a ∈ RingHom.ker f, ∀ b ∈ RingHom.ker f, a*b=0) :
    A ⧸ Ring.jacobson A ≃+* D ⧸ Ring.jacobson D := by
  let g := (Ideal.Quotient.mk (Ring.jacobson D)).comp f
  have hk : RingHom.ker g = Ring.jacobson A := by
    ext a
    change Ideal.Quotient.mk (Ring.jacobson D) (f a) = 0 ↔ a ∈ Ring.jacobson A
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change a ∈ Ideal.comap f (Ring.jacobson D) ↔ _
    rw [comap_jacobson f hf hsq]
  exact (Ideal.quotEquivOfEq hk.symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := g) (Ideal.Quotient.mk_surjective.comp hf))

@[simp] theorem residueQuotientEquiv_mk (f : A →+* D) (hf : Function.Surjective f)
    (hsq : ∀ a ∈ RingHom.ker f, ∀ b ∈ RingHom.ker f, a*b=0) (a : A) :
    residueQuotientEquiv f hf hsq (Ideal.Quotient.mk (Ring.jacobson A) a) =
      Ideal.Quotient.mk (Ring.jacobson D) (f a) := by
  simp [residueQuotientEquiv]

/-- The nilpotent ideal annihilates every actual simple left A-module. -/
theorem kernel_annihilates_simple (f : A →+* D)
    (hsq : ∀ a ∈ RingHom.ker f, ∀ b ∈ RingHom.ker f, a*b=0)
    (S : Type u) [AddCommGroup S] [Module A S] [IsSimpleModule A S]
    (a : A) (ha : a ∈ RingHom.ker f) (s : S) : a • s=0 :=
  Module.mem_annihilator.mp
    (IsSemisimpleModule.jacobson_le_annihilator A S
      (squareZero_le_jacobson (RingHom.ker f) hsq ha)) s

variable {k : Type u} [Field k] [Algebra k D]
variable (X : Type u) [AddCommGroup X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [Module k X]
  [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]

/-- The exact quotient-ring isomorphism S in Section 6. -/
public def squareZeroResidueEquiv :
    TrivSqZeroExt D X ⧸ Ring.jacobson (TrivSqZeroExt D X) ≃+* D ⧸ Ring.jacobson D :=
  residueQuotientEquiv (TrivSqZeroExt.fstHom k D X).toRingHom
    (fun d => ⟨TrivSqZeroExt.inl d, rfl⟩)
    (fun a ha b hb => kernel_square_zero X a b ha hb)

@[simp] theorem squareZeroResidueEquiv_mk (a : TrivSqZeroExt D X) :
    squareZeroResidueEquiv (k := k) X (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk (Ring.jacobson D) a.fst := residueQuotientEquiv_mk _ _ _ _
end LittleFinitistic.PDSquareZero

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedPDDetection ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedPDDetection
open SelectedOrdinaryAlgebra SelectedOrdinaryModules

public instance residueModuleK : Module ℂ (PDTensor.Residue (A := A)) := PDResidueScalar.moduleK ℂ A
public instance residueTowerK : IsScalarTower ℂ Aᵐᵒᵖ (PDTensor.Residue (A := A)) := PDResidueScalar.towerK ℂ A

open SelectedMinimalResolution (finiteModule)

public abbrev barTensor (Y : FiniteSelectionFamily.S.{0})
    (U : Type) [AddCommGroup U] [Module ℂ U] [Module Aᵐᵒᵖ U] :=
  PDBar.tensorComplex (finiteModule Y) U (SelectedBarResolution.resolution Y)

public def torIsoBar (Y : FiniteSelectionFamily.S.{0})
    (U : Type) [AddCommGroup U] [Module ℂ U] [Module Aᵐᵒᵖ U] (n : ℕ) :
    PDTensor.Tor (k := ℂ) U (module Y) n ≅ (barTensor Y U).homology n :=
  PDBar.torIsoResolution (finiteModule Y) U (SelectedBarResolution.resolution Y) n

theorem pdLE_iff_residue_bar (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    HasProjectiveDimensionLE (module Y) n ↔
      IsZero ((barTensor Y (PDTensor.Residue (A := A))).homology (n+1)) :=
  PDBar.pdLE_iff_residue_resolution (finiteModule Y) (SelectedBarResolution.resolution Y) n

theorem pdLE_iff_simple_bar (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    HasProjectiveDimensionLE (module Y) n ↔
      ∀ S : Submodule Aᵐᵒᵖ (PDTensor.Residue (A := A)), IsSimpleModule Aᵐᵒᵖ S →
        IsZero ((barTensor Y S).homology (n+1)) :=
  PDBar.pdLE_iff_simple_resolution (finiteModule Y) (SelectedBarResolution.resolution Y) n

theorem finite_pd_of_bar (Y : FiniteSelectionFamily.S.{0})
    (h : ∃ b : ℕ, ∀ n, b < n →
      IsZero ((barTensor Y (PDTensor.Residue (A := A))).homology n)) :
    projectiveDimension (module Y) < ⊤ :=
  PDTensor.finite_pd_of_resolution (finiteModule Y) (SelectedBarResolution.resolution Y) h

theorem lower_bound_of_bar (Y : FiniteSelectionFamily.S.{0})
    (U : Type) [AddCommGroup U] [Module ℂ U] [Module Aᵐᵒᵖ U]
    (r n : ℕ) (hrn : r ≤ n) (h : ¬ IsZero ((barTensor Y U).homology n)) :
    r ≤ projectiveDimension (module Y) :=
  PDTensor.lower_bound_of_resolution (finiteModule Y) U
    (SelectedBarResolution.resolution Y) r n hrn h

local instance : HasDerivedCategory.{1} (ModuleCat.{0} ℂ) :=
  HasDerivedCategory.standard (ModuleCat.{0} ℂ)

theorem finite_pd_of_derived_bar (Y : FiniteSelectionFamily.S.{0})
    (Z : DerivedCategory (ModuleCat.{0} ℂ))
    (e : PDBar.derivedObject (barTensor Y (PDTensor.Residue (A := A))) ≅ Z)
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat ℂ) (-(n : ℤ))).obj Z)) :
    projectiveDimension (module Y) < ⊤ :=
  PDBar.finite_pd_of_derived_iso (finiteModule Y) (SelectedBarResolution.resolution Y) Z e h

theorem lower_bound_of_derived_bar (Y : FiniteSelectionFamily.S.{0})
    (U : Type) [AddCommGroup U] [Module ℂ U] [Module Aᵐᵒᵖ U]
    (Z T : DerivedCategory (ModuleCat.{0} ℂ))
    (e : PDBar.derivedObject (barTensor Y U) ≅ Z)
    (i : T ⟶ Z) (p : Z ⟶ T) (hip : i ≫ p = 𝟙 T)
    (r n : ℕ) (hrn : r ≤ n)
    (h : ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat ℂ) (-(n : ℤ))).obj T)) :
    r ≤ projectiveDimension (module Y) :=
  PDBar.lower_bound_of_derived_retract (finiteModule Y) (SelectedBarResolution.resolution Y)
    U Z T e i p hip r n hrn h
end LittleFinitistic.SelectedPDDetection

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDResidueProjection ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.PDResidueProjection
universe u
variable {k A D : Type u} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
variable (f : A →ₐ[k] D) (hf : Function.Surjective f)
variable (hsq : ∀ a ∈ RingHom.ker f.toRingHom, ∀ b ∈ RingHom.ker f.toRingHom, a*b=0)

public def InflatedResidue (_f : A →ₐ[k] D) := PDTensor.Residue (A := D)
public instance : AddCommGroup (InflatedResidue f) := inferInstanceAs (AddCommGroup (PDTensor.Residue (A := D)))
public instance : Module k (InflatedResidue f) := inferInstanceAs (Module k (PDTensor.Residue (A := D)))
public instance : Module Aᵐᵒᵖ (InflatedResidue f) :=
  Module.compHom (PDTensor.Residue (A := D)) f.toRingHom.op
public instance (priority := 50) : Module Dᵐᵒᵖ (InflatedResidue f) :=
  inferInstanceAs (Module Dᵐᵒᵖ (PDTensor.Residue (A := D)))
public instance (priority := 50) : IsScalarTower k Dᵐᵒᵖ (InflatedResidue f) :=
  inferInstanceAs (IsScalarTower k Dᵐᵒᵖ (PDTensor.Residue (A := D)))
public instance : IsScalarTower k Aᵐᵒᵖ (InflatedResidue f) where
  smul_assoc c a s := by
    change MulOpposite.op (f (c • a.unop)) • (s : PDTensor.Residue (A := D)) =
      c • (MulOpposite.op (f a.unop) • (s : PDTensor.Residue (A := D)))
    rw [map_smul, MulOpposite.op_smul, smul_assoc]

public def map : PDTensor.Residue (A := A) →ₗ[k] InflatedResidue f :=
  ((PDTensor.rightRadical (A := A)).restrictScalars k).liftQ
    (((PDTensor.rightRadical (A := D)).restrictScalars k).mkQ.comp f.toLinearMap) (by
      intro a ha
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      have he := PDSquareZero.comap_jacobson f.toRingHom hf hsq
      change a ∈ Ring.jacobson A at ha
      rw [← he] at ha
      exact ha)

@[simp] theorem map_mk (a : A) : map f hf hsq (Submodule.Quotient.mk a) =
    (Submodule.Quotient.mk (f a) : PDTensor.Residue (A := D)) := rfl

/-- The radical quotient-ring comparison also respects the actual k action. -/
public def equiv : PDTensor.Residue (A := A) ≃ₗ[k] InflatedResidue f :=
  LinearEquiv.ofBijective (map f hf hsq) (by
    have he : (fun s => map f hf hsq s) =
        (fun s => PDSquareZero.residueQuotientEquiv f.toRingHom hf hsq s) := by
      funext s
      induction s using Submodule.Quotient.induction_on with
      | _ a => exact (PDSquareZero.residueQuotientEquiv_mk f.toRingHom hf hsq a).symm
    change Function.Bijective (fun s => map f hf hsq s)
    rw [he]
    exact (PDSquareZero.residueQuotientEquiv f.toRingHom hf hsq).bijective)

/-- Its right A action is precisely restriction through the canonical projection. -/
public def rightEquiv : PDTensor.Residue (A := A) ≃ₗ[Aᵐᵒᵖ] InflatedResidue f where
  __ := (equiv f hf hsq).toAddEquiv
  map_smul' a s := by
    induction s using Submodule.Quotient.induction_on with
    | _ b =>
      change (Submodule.Quotient.mk (f (b*a.unop)) : PDTensor.Residue (A := D)) =
        Submodule.Quotient.mk (f b * f a.unop)
      rw [map_mul]

variable (N : Type u) [AddCommGroup N] [Module k N] [Module A N]

public def tensorEquiv : BalancedTensor.Tensor k A (PDTensor.Residue (A := A)) N ≃ₗ[k]
    BalancedTensor.Tensor k A (InflatedResidue f) N :=
  LinearEquiv.ofLinearMap
    (BalancedTensor.mapLeft (k := k) N (rightEquiv f hf hsq).toLinearMap)
    (BalancedTensor.mapLeft (k := k) N (rightEquiv f hf hsq).symm.toLinearMap)
    (by
      apply BalancedTensor.ext
      intro s n
      simp only [LinearMap.comp_apply, BalancedTensor.mapLeft_mk, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.id_apply])
    (by
      apply BalancedTensor.ext
      intro s n
      simp only [LinearMap.comp_apply, BalancedTensor.mapLeft_mk, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, LinearMap.id_apply])

/-- The residue projection comparison is natural on all actual left A-modules. -/
public def tensorNatIso : PDTensor.tensorFunctor k A (PDTensor.Residue (A := A)) ≅
    PDTensor.tensorFunctor k A (InflatedResidue f) :=
  NatIso.ofComponents (fun M => (tensorEquiv f hf hsq (PDTensor.ScalarModule k A M)).toModuleIso)
    (by
      intro M L h
      apply ModuleCat.hom_ext
      apply BalancedTensor.ext
      intro s n
      rfl)

variable (M : ModuleCat.{u} A) (P : ProjectiveResolution M)
public def resolutionIso :
    ((PDTensor.tensorFunctor k A (PDTensor.Residue (A := A))).mapHomologicalComplex _).obj P.complex ≅
    ((PDTensor.tensorFunctor k A (InflatedResidue f)).mapHomologicalComplex _).obj P.complex :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (tensorNatIso f hf hsq).app (P.complex.X n))
    (fun i j _ => ((tensorNatIso f hf hsq).hom.naturality (P.complex.d i j)).symm)

/-- Actual derived residue tensor is unchanged by the proved right-module identification. -/
public def torIso (n : ℕ) : PDTensor.Tor (k := k) (PDTensor.Residue (A := A)) M n ≅
    PDTensor.Tor (k := k) (InflatedResidue f) M n :=
  P.isoLeftDerivedObj (PDTensor.tensorFunctor k A (PDTensor.Residue (A := A))) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (resolutionIso f hf hsq M P) ≪≫
    (P.isoLeftDerivedObj (PDTensor.tensorFunctor k A (InflatedResidue f)) n).symm
end LittleFinitistic.PDResidueProjection

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedPDResidueProjection ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedPDDetection
open SelectedOrdinaryAlgebra SelectedOrdinaryModules

theorem augmentation_surjective : Function.Surjective augmentation :=
  fun d => ⟨TrivSqZeroExt.inl d, rfl⟩

theorem augmentation_kernel_square_zero :
    ∀ a ∈ RingHom.ker augmentation.toRingHom, ∀ b ∈ RingHom.ker augmentation.toRingHom, a*b=0 :=
  fun a ha b hb => PDSquareZero.kernel_square_zero X a b ha hb

/-- The detector's canonical residue is the right D-residue inflated along A → D. -/
public def rightResidueEquiv : PDTensor.Residue (A := A) ≃ₗ[Aᵐᵒᵖ]
    PDResidueProjection.InflatedResidue augmentation :=
  PDResidueProjection.rightEquiv augmentation augmentation_surjective augmentation_kernel_square_zero

public def residueTorIso (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    PDTensor.Tor (k := ℂ) (PDTensor.Residue (A := A)) (module Y) n ≅
      PDTensor.Tor (k := ℂ) (PDResidueProjection.InflatedResidue augmentation) (module Y) n :=
  PDResidueProjection.torIso augmentation augmentation_surjective augmentation_kernel_square_zero
    (module Y) (SelectedBarResolution.resolution Y) n

theorem pdLE_iff_inflated_D_residueTor (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    HasProjectiveDimensionLE (module Y) n ↔ IsZero
      (PDTensor.Tor (k := ℂ) (PDResidueProjection.InflatedResidue augmentation) (module Y) (n+1)) :=
  (PDTensor.pdLE_iff_residueTor_zero (SelectedMinimalResolution.finiteModule Y) n).trans
    (residueTorIso Y (n+1)).isZero_iff
end LittleFinitistic.SelectedPDDetection

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryChainDirected ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.OrdinarySimulation.ChainAlgebra
universe u
variable (k : Type u) [Field k] (l : ℕ)

theorem vertex_orthogonal (i j : Fin (l+1)) (hij : i ≠ j) : vertex k l i * vertex k l j = 0 := by
  apply Prod.ext
  · funext t
    change (Pi.single i (1:k) : Fin (l+1) → k) t * (Pi.single j (1:k) : Fin (l+1) → k) t = 0
    by_cases ht : t=i
    · subst t; simp [hij.symm]
    · simp [ht]
  · funext t
    change (Pi.single i (1:k) : Fin (l+1) → k) t.succ * 0 + 0 * (Pi.single j (1:k) : Fin (l+1) → k) t.castSucc = 0
    simp

theorem vertex_complete : ∑ i : Fin (l+1), vertex k l i = 1 := by
  apply Prod.ext
  · funext t
    have h := map_sum ((LinearMap.proj t).comp
      (LinearMap.fst k (Fin (l+1) → k) (Fin l → k))) (fun i : Fin (l+1) => vertex k l i) Finset.univ
    change (∑ i : Fin (l+1), vertex k l i).1 t = 1
    exact h.trans (by
      change (∑ i : Fin (l+1), (Pi.single i (1:k) : Fin (l+1) → k) t) = 1
      simp [Pi.single_apply])
  · funext t
    have h := map_sum ((LinearMap.proj t).comp
      (LinearMap.snd k (Fin (l+1) → k) (Fin l → k))) (fun i : Fin (l+1) => vertex k l i) Finset.univ
    change (∑ i : Fin (l+1), vertex k l i).2 t = 0
    exact h.trans (by
      change (∑ _i : Fin (l+1), (0:k)) = 0
      simp)

theorem vertex_corner_diagonal (i : Fin (l+1)) (x : ChainAlgebra k l) :
    vertex k l i * x * vertex k l i = x.1 i • vertex k l i := by
  apply Prod.ext
  · funext t
    change ((Pi.single i (1:k) : Fin (l+1) → k) t * x.1 t) *
      (Pi.single i (1:k) : Fin (l+1) → k) t = x.1 i * (Pi.single i (1:k) : Fin (l+1) → k) t
    by_cases ht : t=i <;> simp [ht]
  · funext t
    change ((Pi.single i (1:k) : Fin (l+1) → k) t.succ * x.1 t.succ) * 0 +
      ((Pi.single i (1:k) : Fin (l+1) → k) t.succ * x.2 t + 0 * x.1 t.castSucc) *
        (Pi.single i (1:k) : Fin (l+1) → k) t.castSucc = x.1 i * 0
    by_cases h₁ : t.succ = i
    · have h₂ : t.castSucc ≠ i := by intro h; have := congrArg Fin.val h₁; have := congrArg Fin.val h; simp at *; omega
      simp [h₂]
    · simp [h₁]

theorem vertex_directed (i j : Fin (l+1)) (hij : j < i) (x : ChainAlgebra k l) :
    vertex k l j * x * vertex k l i = 0 := by
  apply Prod.ext
  · funext t
    change ((Pi.single j (1:k) : Fin (l+1) → k) t * x.1 t) *
      (Pi.single i (1:k) : Fin (l+1) → k) t = 0
    by_cases ht : t=j
    · subst t; simp [ne_of_lt hij]
    · simp [ht]
  · funext t
    change ((Pi.single j (1:k) : Fin (l+1) → k) t.succ * x.1 t.succ) * 0 +
      ((Pi.single j (1:k) : Fin (l+1) → k) t.succ * x.2 t + 0 * x.1 t.castSucc) *
        (Pi.single i (1:k) : Fin (l+1) → k) t.castSucc = 0
    by_cases h₁ : t.succ=j
    · have h₂ : t.castSucc ≠ i := by
        intro h
        have := congrArg Fin.val h₁
        have := congrArg Fin.val h
        change j.val < i.val at hij
        simp at *
        omega
      simp [h₂]
    · simp [h₁]

/-- The actual chain algebra has the source's directed vertex system, including l=0. -/
public def directedSystem : DirectedBound.DirectedSystem k (ChainAlgebra k l) (l+1) where
  e := vertex k l
  idem := vertex_idempotent k l
  orthogonal := vertex_orthogonal k l
  complete := vertex_complete k l
  diagonal i x := ⟨x.1 i,vertex_corner_diagonal k l i x⟩
  directed := vertex_directed k l
end LittleFinitistic.OrdinarySimulation.ChainAlgebra

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorDirected ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.TensorDirected
universe u
variable {k B C : Type u} [Field k] [Ring B] [Ring C] [Algebra k B] [Algebra k C]
variable {n : ℕ} (DB : DirectedBound.DirectedSystem k B 3) (DC : DirectedBound.DirectedSystem k C n)

public def bIndex (i : Fin (n*3)) : Fin 3 := (finProdFinEquiv.symm i).2
public def cIndex (i : Fin (n*3)) : Fin n := (finProdFinEquiv.symm i).1

theorem index_value (i : Fin (n*3)) : (bIndex i).val + 3 * (cIndex i).val = i.val :=
  congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)

public def vertex (i : Fin (n*3)) : B ⊗[k] C := DB.e (bIndex i) ⊗ₜ[k] DC.e (cIndex i)

theorem vertex_idempotent (i : Fin (n*3)) : vertex DB DC i * vertex DB DC i = vertex DB DC i := by
  simp only [vertex,Algebra.TensorProduct.tmul_mul_tmul,DB.idem,DC.idem]

theorem vertex_orthogonal (i j : Fin (n*3)) (hij : i ≠ j) : vertex DB DC i * vertex DB DC j = 0 := by
  simp only [vertex,Algebra.TensorProduct.tmul_mul_tmul]
  by_cases hb : bIndex i = bIndex j
  · have hc : cIndex i ≠ cIndex j := by
      intro h
      apply hij
      apply Fin.ext
      have hi := index_value i
      have hj := index_value j
      rw [hb,h] at hi
      omega
    rw [DC.orthogonal _ _ hc,TensorProduct.tmul_zero]
  · rw [DB.orthogonal _ _ hb,TensorProduct.zero_tmul]

theorem vertex_complete : ∑ i : Fin (n*3), vertex DB DC i = 1 := by
  have h := Equiv.sum_comp (finProdFinEquiv : Fin n × Fin 3 ≃ Fin (n*3)) (vertex DB DC)
  rw [← h]
  simp only [vertex,bIndex,cIndex,Equiv.symm_apply_apply,Fintype.sum_prod_type]
  have ht (x : Fin n) : (∑ j : Fin 3, DB.e j ⊗ₜ[k] DC.e x) = (1:B) ⊗ₜ[k] DC.e x := by
    rw [← TensorProduct.sum_tmul,DB.complete]
  simp_rw [ht]
  rw [← TensorProduct.tmul_sum,DC.complete]
  rfl

theorem vertex_diagonal (i : Fin (n*3)) (x : B ⊗[k] C) :
    ∃ r : k, vertex DB DC i * x * vertex DB DC i = r • vertex DB DC i := by
  induction x using _oai_tp_inductionOn with
  | tmul b c =>
    obtain ⟨r,hr⟩ := DB.diagonal (bIndex i) b
    obtain ⟨s,hs⟩ := DC.diagonal (cIndex i) c
    refine ⟨r*s,?_⟩
    simp only [vertex,Algebra.TensorProduct.tmul_mul_tmul,hr,hs,
      TensorProduct.smul_tmul,TensorProduct.tmul_smul,smul_smul,mul_comm s r]
  | add x y hx hy =>
    obtain ⟨r,hr⟩ := hx
    obtain ⟨s,hs⟩ := hy
    exact ⟨r+s,by rw [mul_add,add_mul,hr,hs,add_smul]⟩

theorem vertex_directed (i j : Fin (n*3)) (hij : j < i) (x : B ⊗[k] C) :
    vertex DB DC j * x * vertex DB DC i = 0 := by
  have hi := index_value i
  have hj := index_value j
  have hbi := (bIndex i).isLt
  have hbj := (bIndex j).isLt
  change j.val < i.val at hij
  have hc : cIndex j < cIndex i ∨ (cIndex j = cIndex i ∧ bIndex j < bIndex i) := by
    by_cases h : cIndex j < cIndex i
    · exact Or.inl h
    · right
      have he : cIndex j = cIndex i := Fin.ext (by change ¬(cIndex j).val < (cIndex i).val at h; omega)
      exact ⟨he,by change (bIndex j).val < (bIndex i).val; rw [he] at hj; omega⟩
  induction x using _oai_tp_inductionOn with
  | tmul b c =>
    simp only [vertex,Algebra.TensorProduct.tmul_mul_tmul]
    rcases hc with h | ⟨h,hb⟩
    · rw [DC.directed _ _ h,TensorProduct.tmul_zero]
    · rw [DB.directed _ _ hb,TensorProduct.zero_tmul]
  | add x y hx hy => rw [mul_add,add_mul,hx,hy,add_zero]

/-- A concrete linear extension of the source's product order, with exactly 3n vertices. -/
public def directedSystem : DirectedBound.DirectedSystem k (B ⊗[k] C) (n*3) where
  e := vertex DB DC
  idem := vertex_idempotent DB DC
  orthogonal := vertex_orthogonal DB DC
  complete := vertex_complete DB DC
  diagonal := vertex_diagonal DB DC
  directed := vertex_directed DB DC
end LittleFinitistic.OrdinarySimulation.TensorDirected

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorGlobalDimension ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u v
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- The source tensor algebra bound uses exactly 3(l+1) directed vertices, on both sides. -/
theorem tensor_globalDimension_bound (DB : DirectedBound.DirectedSystem k B 3) (l : ℕ) :
    (⨆ M : ModuleCat.{max u v} (B ⊗[k] ChainAlgebra k l), projectiveDimension M) ≤ (3*l+2 : ℕ) ∧
    (⨆ M : ModuleCat.{max u v} (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ, projectiveDimension M) ≤ (3*l+2 : ℕ) := by
  have h := DirectedBound.DirectedSystem.both_sides_globalDimension_le.{u,v}
    (TensorDirected.directedSystem DB (ChainAlgebra.directedSystem k l))
  have hn : (l+1)*3-1 = 3*l+2 := by omega
  simpa only [hn] using h

/-- The corresponding bound holds for each arbitrary left or right module. -/
theorem tensor_projectiveDimension_bound (DB : DirectedBound.DirectedSystem k B 3) (l : ℕ) :
    (∀ M : ModuleCat.{max u v} (B ⊗[k] ChainAlgebra k l), projectiveDimension M ≤ (3*l+2 : ℕ)) ∧
    (∀ M : ModuleCat.{max u v} (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ, projectiveDimension M ≤ (3*l+2 : ℕ)) := by
  have h := DirectedBound.DirectedSystem.both_sides_projectiveDimension_le.{u,v}
    (TensorDirected.directedSystem DB (ChainAlgebra.directedSystem k l))
  have hn : (l+1)*3-1 = 3*l+2 := by omega
  simpa only [hn] using h

variable {V W U : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]

/-- The bound for the actual three-vertex coefficient algebra used by the manuscript. -/
theorem source_tensor_globalDimension_bound (μ : W →ₗ[k] V →ₗ[k] U) (l : ℕ) :
    (⨆ M : ModuleCat.{max u v} (ThreeVertexAlgebra μ ⊗[k] ChainAlgebra k l), projectiveDimension M) ≤ (3*l+2 : ℕ) ∧
    (⨆ M : ModuleCat.{max u v} (ThreeVertexAlgebra μ ⊗[k] ChainAlgebra k l)ᵐᵒᵖ, projectiveDimension M) ≤ (3*l+2 : ℕ) :=
  tensor_globalDimension_bound (ThreeVertexAlgebra.directedSystem μ) l
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryGlobalDimension ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u v
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- The manuscript's exact bound for D, on both sides and for arbitrary modules. -/
theorem ordinary_globalDimension_bound (DB : DirectedBound.DirectedSystem k B 3) (l : ℕ) :
    (⨆ M : ModuleCat.{max u v} (AlgebraD k l B), projectiveDimension M) ≤ (3*l+2 : ℕ) ∧
    (⨆ M : ModuleCat.{max u v} (AlgebraD k l B)ᵐᵒᵖ, projectiveDimension M) ≤ (3*l+2 : ℕ) := by
  have hB := DirectedBound.DirectedSystem.both_sides_projectiveDimension_le.{u,v} DB
  have hBC := tensor_projectiveDimension_bound.{u,v} DB l
  have hL (M : ModuleCat.{max u v} B) : projectiveDimension M ≤ (3*l+2 : ℕ) := by
    apply (hB.1 M).trans
    exact_mod_cast (show 3-1 ≤ 3*l+2 by omega)
  have hR (M : ModuleCat.{max u v} Bᵐᵒᵖ) : projectiveDimension M ≤ (3*l+2 : ℕ) := by
    apply (hB.2 M).trans
    exact_mod_cast (show 3-1 ≤ 3*l+2 by omega)
  exact ⟨iSup_le (fun M => ProductModules.product_module_bound B (B ⊗[k] ChainAlgebra k l)
      (3*l+2) hL hBC.1 M),
    iSup_le (fun M => ProductModules.opposite_product_module_bound B (B ⊗[k] ChainAlgebra k l)
      (3*l+2) hR hBC.2 M)⟩

variable {V W U : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]

/-- The bound for the actual three-vertex coefficient algebra and the actual Section 5 product D. -/
theorem source_ordinary_globalDimension_bound (μ : W →ₗ[k] V →ₗ[k] U) (l : ℕ) :
    (⨆ M : ModuleCat.{max u v} (AlgebraD k l (ThreeVertexAlgebra μ)), projectiveDimension M) ≤ (3*l+2 : ℕ) ∧
    (⨆ M : ModuleCat.{max u v} (AlgebraD k l (ThreeVertexAlgebra μ))ᵐᵒᵖ, projectiveDimension M) ≤ (3*l+2 : ℕ) :=
  ordinary_globalDimension_bound (ThreeVertexAlgebra.directedSystem μ) l
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedOrdinaryDimension ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SelectedOrdinaryDimension
open SelectedOrdinaryAlgebra SelectedFixedDiagram

/-- A fixed numerical bound determined solely by the fixed selecting bimodule. -/
public abbrev bound : ℕ := 3 * length + 2

/-- The actual D has the manuscript's global dimension bound on both sides. -/
theorem both_sides :
    (⨆ M : ModuleCat.{0} D, projectiveDimension M) ≤ bound ∧
    (⨆ M : ModuleCat.{0} Dᵐᵒᵖ, projectiveDimension M) ≤ bound :=
  OrdinarySimulation.source_ordinary_globalDimension_bound (QuadraticEncoding.composition P) length

theorem left_module (M : ModuleCat.{0} D) : HasProjectiveDimensionLE M bound := by
  apply (projectiveDimension_le_iff M bound).mp
  exact (le_iSup (fun N : ModuleCat.{0} D => projectiveDimension N) M).trans both_sides.1

theorem right_module (M : ModuleCat.{0} Dᵐᵒᵖ) : HasProjectiveDimensionLE M bound := by
  apply (projectiveDimension_le_iff M bound).mp
  exact (le_iSup (fun N : ModuleCat.{0} Dᵐᵒᵖ => projectiveDimension N) M).trans both_sides.2
end LittleFinitistic.SelectedOrdinaryDimension

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDBarQuotient ===
section
namespace OAI
noncomputable section
open CategoryTheory TensorProduct
open scoped TensorProduct
namespace LittleFinitistic.PDBarQuotient
universe u
variable {k A D : Type u} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
variable (f : A →ₐ[k] D)

/-- D with the actual right A action through f. -/
public def RightBase (_f : A →ₐ[k] D) := D
public instance : Ring (RightBase f) := inferInstanceAs (Ring D)
public instance : Algebra k (RightBase f) := inferInstanceAs (Algebra k D)
public instance : Module Aᵐᵒᵖ (RightBase f) := Module.compHom D f.toRingHom.op

@[simp] theorem right_smul (a : A) (d : RightBase f) :
    MulOpposite.op a • d = (show RightBase f from (show D from d) * f a) := rfl

variable (V : Type u) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- Quotient map from the detector tensor to the actual left D-linear bar quotient. -/
public def forward : BalancedTensor.Tensor k A (RightBase f) V →ₗ[k] DerivedBar.Balanced.tensor f V :=
  BalancedTensor.lift
    ((TensorProduct.mk k (RightBase f) V).compr₂
      ((DerivedBar.Balanced.quotient f V).restrictScalars k))
    (fun a d v => DerivedBar.Balanced.balanced f V d a v)

omit [IsScalarTower k A V] in
/-- Every D-linear balancing relation lies in the detector's k-linear relation
space; the proof retains all left D multiples, rather than assuming the quotients equal. -/
theorem relations_kill : (DerivedBar.Balanced.relations f V).restrictScalars k ≤
    (BalancedTensor.relations k A (RightBase f) V).mkQ.ker := by
  intro z hz
  change (BalancedTensor.relations k A (RightBase f) V).mkQ z = 0
  have h : ∀ d : D, (BalancedTensor.relations k A (RightBase f) V).mkQ (d • z) = 0 := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b,a,v,rfl⟩ := hx
      intro d
      rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      change (BalancedTensor.relations k A (RightBase f) V).mkQ
        ((d*(b*f a)) ⊗ₜ[k] v - (d*b) ⊗ₜ[k] (a • v)) = 0
      erw [← mul_assoc, map_sub]
      exact sub_eq_zero.mpr (BalancedTensor.balance (k := k) (M := RightBase f) a (d*b) v)
    | zero => intro d; rw [smul_zero]; exact map_zero _
    | add x y hx hy ihx ihy =>
      intro d
      rw [smul_add]
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (ihx d) (ihy d)).trans (add_zero _))
    | smul c x hx ih => intro d; simpa [smul_smul] using ih (d*c)
  simpa only [one_smul] using h 1

public def inverse : DerivedBar.Balanced.tensor f V →ₗ[k] BalancedTensor.Tensor k A (RightBase f) V :=
  ((DerivedBar.Balanced.relations f V).restrictScalars k).liftQ
    (BalancedTensor.relations k A (RightBase f) V).mkQ (relations_kill f V)

omit [IsScalarTower k A V] in
@[simp] theorem forward_mk (d : RightBase f) (v : V) :
    forward f V (BalancedTensor.mk k A (RightBase f) V d v) =
      DerivedBar.Balanced.quotient f V (d ⊗ₜ[k] v) := rfl

omit [IsScalarTower k A V] in
@[simp] theorem inverse_quotient (d : D) (v : V) :
    inverse f V (DerivedBar.Balanced.quotient f V (d ⊗ₜ[k] v)) =
      BalancedTensor.mk k A (RightBase f) V d v := rfl

/-- Canonical actual quotient equivalence, on representatives d tensor v. -/
public def equiv : BalancedTensor.Tensor k A (RightBase f) V ≃ₗ[k] DerivedBar.Balanced.tensor f V :=
  LinearEquiv.ofLinearMap (forward f V) (inverse f V) (by
    apply ((DerivedBar.Balanced.relations f V).restrictScalars k).linearMap_qext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro d
    apply LinearMap.ext
    intro v
    rfl) (by
    apply BalancedTensor.ext
    intro base vector
    rfl)

variable {V} {W : Type u} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
theorem natural (h : V →ₗ[A] W) :
    (forward f W).comp (PDTensor.mapRight (k := k) (RightBase f) h) =
      ((DerivedBar.Balanced.map f V W h).restrictScalars k).comp (forward f V) := by
  apply BalancedTensor.ext
  intro d v
  rfl

omit [IsScalarTower k A V] in
/-- Exterior D multiplication agrees on every tensor generator. -/
theorem left_action (d b : D) (v : V) :
    forward f V (BalancedTensor.mk k A (RightBase f) V (d*b) v) =
      d • forward f V (BalancedTensor.mk k A (RightBase f) V b v) := by
  change DerivedBar.Balanced.quotient f V ((d*b) ⊗ₜ[k] v) =
    d • DerivedBar.Balanced.quotient f V (b ⊗ₜ[k] v)
  rw [← LinearMap.map_smul, TensorProduct.smul_tmul']
  rfl
end LittleFinitistic.PDBarQuotient

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDBarQuotientAction ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.PDBarQuotient
universe u
variable {k A D : Type u} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
variable (f : A →ₐ[k] D)
variable (V : Type u) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- The actual exterior D-action transferred through the proved quotient equivalence. -/
public instance leftModule : Module D (BalancedTensor.Tensor k A (RightBase f) V) :=
  (equiv f V).toAddEquiv.module D

public instance leftTower : IsScalarTower k D (BalancedTensor.Tensor k A (RightBase f) V) :=
  (equiv f V).isScalarTower (A := D)

public def linearEquiv : BalancedTensor.Tensor k A (RightBase f) V ≃ₗ[D]
    DerivedBar.Balanced.tensor f V := (equiv f V).toAddEquiv.linearEquiv D

omit [IsScalarTower k A V] in
/-- The transferred action is the original left regular multiplication. -/
@[simp] theorem smul_mk (d b : D) (v : V) :
    d • BalancedTensor.mk k A (RightBase f) V b v =
      BalancedTensor.mk k A (RightBase f) V (d*b) v := by
  apply (equiv f V).injective
  exact ((linearEquiv f V).map_smul d _).trans (left_action f d b v).symm

omit [IsScalarTower k A V] in
/-- Compatibility with every exterior scalar, on arbitrary balanced tensors. -/
theorem equiv_smul (d : D) (z : BalancedTensor.Tensor k A (RightBase f) V) :
    equiv f V (d • z) = d • equiv f V z := (linearEquiv f V).map_smul d z

variable {V} {W : Type u} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
public def map (h : V →ₗ[A] W) : BalancedTensor.Tensor k A (RightBase f) V →ₗ[D]
    BalancedTensor.Tensor k A (RightBase f) W :=
  (linearEquiv f W).symm.toLinearMap.comp
    ((DerivedBar.Balanced.map f V W h).comp (linearEquiv f V).toLinearMap)

theorem map_eq (h : V →ₗ[A] W) :
    (map f h).restrictScalars k = PDTensor.mapRight (k := k) (RightBase f) h := by
  apply BalancedTensor.ext
  intro d v
  rfl
end LittleFinitistic.PDBarQuotient

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.ChainSplitting ===
section
namespace OAI
open scoped TensorProduct DirectSum
open TensorProduct CategoryTheory TrivSqZeroExt
noncomputable section

namespace DerivedBar
universe u

/-- The direct sum of module chain complexes, with the componentwise actual differential. -/
public def directSumComplex {R : Type u} [Ring R] (C : ℕ → ChainComplex (ModuleCat R) ℕ) :
    ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (⨁ r, (C r).X n))
    (fun n => ModuleCat.ofHom (DirectSum.lmap (fun r => ((C r).d (n+1) n).hom)))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      apply DFinsupp.ext
      intro r
      exact LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.mp ((C r).d_comp_d (n+1+1) (n+1) n)) (z r))

namespace SquareZero
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]
  [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]
variable (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = 0)

/-- Chain-level count splitting of the actual two-sided absolute bar complex.
This is the first chain isomorphism in the proof of manuscript prop:bar-splitting.
Identification of these summands with derived tensor iterates is a separate dependency. -/
public def countSplitting :
    directSumComplex (twoSidedWeightComplex k D X N hN) ≅
      twoSidedComplex k (TrivSqZeroExt D X) D N (fstHom k D X) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (twoSidedWeightEquiv k D X N n).toModuleIso)
    (by
      intro i j hij
      change j+1 = i at hij
      subst i
      apply ModuleCat.hom_ext
      apply DirectSum.linearMap_ext
      intro r
      apply LinearMap.ext
      intro v
      simp only [directSumComplex, twoSidedComplex, ChainComplex.of_d,
        ModuleCat.hom_comp, ModuleCat.hom_ofHom, twoSidedWeightEquiv]
      change twoSidedDifferential k (TrivSqZeroExt D X) D N (fstHom k D X) j
          (DirectSum.coeLinearMap (twoSidedWeight k D X N (j+1))
            (DirectSum.lof D ℕ _ r v)) =
        DirectSum.coeLinearMap (twoSidedWeight k D X N j)
          (DirectSum.lmap (fun r => ((twoSidedWeightComplex k D X N hN r).d (j+1) j).hom)
            (DirectSum.lof D ℕ _ r v))
      rw [DirectSum.lmap_lof]
      erw [DirectSum.coeLinearMap_lof, DirectSum.coeLinearMap_lof]
      simp only [twoSidedWeightComplex, ChainComplex.of_d, ModuleCat.hom_ofHom]
      rfl)
end SquareZero
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TensorModel ===
section
namespace OAI
open scoped TensorProduct DirectSum
open TensorProduct CategoryTheory TrivSqZeroExt
noncomputable section

namespace DerivedBar
universe u
variable {k A D : Type u} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
variable (f : A →ₐ[k] D)

/-- The balanced free-tensor equivalence respects arbitrary A-linear maps, including bar faces. -/
theorem freeEquiv_natural (V W : Type u) [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (h : A ⊗[k] V →ₗ[A] A ⊗[k] W) :
    (Balanced.descend f W).comp (Balanced.map f (A ⊗[k] V) (A ⊗[k] W) h) =
      (FreeBaseChange.map f V W h).comp (Balanced.descend f V) := by
  apply (Balanced.relations f (A ⊗[k] V)).linearMap_qext
  apply AlgebraTensorModule.ext
  intro d z
  change d • FreeBaseChange.coefficient f W (h z) =
    FreeBaseChange.map f V W h (d • FreeBaseChange.coefficient f V z)
  rw [LinearMap.map_smul, FreeBaseChange.map_coefficient]

variable (k A D N : Type u) [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable (f : A →ₐ[k] D)

/-- The actual balanced tensor of D with every term and differential of the verified bar resolution. -/
public def tensorBarComplex : ChainComplex (ModuleCat D) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of D (Balanced.tensor f (term k A N (n+1))))
    (fun n => ModuleCat.ofHom (Balanced.map f _ _ (differential k A N (n+1))))
    (fun n => by
      apply ModuleCat.hom_ext
      change (Balanced.map f _ _ (differential k A N (n+1))).comp
        (Balanced.map f _ _ (differential k A N (n+1+1))) = 0
      rw [← Balanced.map_comp, differential_sq, Balanced.map_zero])

/-- The explicit two-sided bar is isomorphic to balanced tensor applied to a genuine projective resolution. -/
public def tensorBarIso : tensorBarComplex k A D N f ≅ twoSidedComplex k A D N f :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (Balanced.freeEquiv f (term k A N n)).toModuleIso)
    (by
      intro i j hij
      change j+1 = i at hij
      subst i
      apply ModuleCat.hom_ext
      simp only [tensorBarComplex, twoSidedComplex, ChainComplex.of_d,
        ModuleCat.hom_comp, ModuleCat.hom_ofHom]
      exact (freeEquiv_natural f (term k A N (j+1)) (term k A N j)
        (differential k A N (j+1))).symm)

namespace SquareZero
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]
  [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]

/-- The tensor of the actual free resolution splits by X-count as a D-module chain complex.
The identification of count r with the shifted r-fold derived tensor remains separate. -/
public def tensorCountSplitting
    (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = 0) :
    tensorBarComplex k (TrivSqZeroExt D X) D N (fstHom k D X) ≅
      directSumComplex (twoSidedWeightComplex k D X N hN) :=
  tensorBarIso k (TrivSqZeroExt D X) D N (fstHom k D X) ≪≫
    (countSplitting k D X N hN).symm

end SquareZero
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDBarTensorComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.PDBarQuotient
universe u
variable {k A D : Type u} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
variable (f : A →ₐ[k] D)
variable (V : Type u) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- The restricted scalar convention in the detector agrees with the original
compatible k action by actual tensor maps in both directions. -/
public def scalarEquiv :
    (PDTensor.tensorFunctor k A (RightBase f)).obj (ModuleCat.of A V) ≃ₗ[k]
      BalancedTensor.Tensor k A (RightBase f) V :=
  LinearEquiv.ofLinearMap
    (PDTensor.mapRight (k := k) (M := PDTensor.ScalarModule k A (ModuleCat.of A V))
      (N := V) (RightBase f) LinearMap.id)
    (PDTensor.mapRight (k := k) (M := V)
      (N := PDTensor.ScalarModule k A (ModuleCat.of A V)) (RightBase f) LinearMap.id)
    (by apply BalancedTensor.ext; intros; rfl)
    (by apply BalancedTensor.ext; intros; rfl)

public def nativeScalarEquiv : DerivedBar.Balanced.tensor f V ≃ₗ[k]
    (ModuleCat.restrictScalars (algebraMap k D)).obj
      (ModuleCat.of D (DerivedBar.Balanced.tensor f V)) where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' c z := (IsScalarTower.algebraMap_smul D c z).symm

public def objectIso :
    (PDTensor.tensorFunctor k A (RightBase f)).obj (ModuleCat.of A V) ≅
      (ModuleCat.restrictScalars (algebraMap k D)).obj
        (ModuleCat.of D (DerivedBar.Balanced.tensor f V)) :=
  (((scalarEquiv f V).trans (equiv f V)).trans (nativeScalarEquiv f V)).toModuleIso

variable {V} {W : Type u} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
theorem objectIso_natural (h : V →ₗ[A] W) :
    (PDTensor.tensorFunctor k A (RightBase f)).map (ModuleCat.ofHom h) ≫ (objectIso f W).hom =
      (objectIso f V).hom ≫ (ModuleCat.restrictScalars (algebraMap k D)).map
        (ModuleCat.ofHom (DerivedBar.Balanced.map f V W h)) := by
  apply ModuleCat.hom_ext
  apply BalancedTensor.ext
  intro d v
  rfl

variable (N : Type u) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- The detector's tensor of the actual bar resolution is the bar worker's
balanced complex, after restricting only its exterior scalars. -/
public def barQuotientIso :
    ((PDTensor.tensorFunctor k A (RightBase f)).mapHomologicalComplex _).obj
      (DerivedBar.projectiveResolution k A N).complex ≅
    ((ModuleCat.restrictScalars (algebraMap k D)).mapHomologicalComplex _).obj
      (DerivedBar.tensorBarComplex k A D N f) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => objectIso f (DerivedBar.term k A N (n+1))) (by
      intro i j hij
      change j+1=i at hij
      subst i
      rw [show (((ModuleCat.restrictScalars (algebraMap k D)).mapHomologicalComplex _).obj
          (DerivedBar.tensorBarComplex k A D N f)).d (j+1) j =
        (ModuleCat.restrictScalars (algebraMap k D)).map (ModuleCat.ofHom (DerivedBar.Balanced.map f _ _ (DerivedBar.differential k A N (j+1)))) from by
          dsimp only [DerivedBar.tensorBarComplex, Functor.mapHomologicalComplex_obj_d]
          exact congrArg (ModuleCat.restrictScalars (algebraMap k D)).map (by dsimp only [HomologicalComplex.d]; exact ChainComplex.of_d _ _ j)]
      rw [show (((PDTensor.tensorFunctor k A (RightBase f)).mapHomologicalComplex _).obj
          (DerivedBar.projectiveResolution k A N).complex).d (j+1) j =
        (PDTensor.tensorFunctor k A (RightBase f)).map (ModuleCat.ofHom (DerivedBar.differential k A N (j+1))) from by
          dsimp only [DerivedBar.projectiveResolution, DerivedBar.complex, Functor.mapHomologicalComplex_obj_d]
          exact congrArg (PDTensor.tensorFunctor k A (RightBase f)).map (by dsimp only [HomologicalComplex.d]; exact ChainComplex.of_d _ _ j)]
      exact (objectIso_natural f (DerivedBar.differential k A N (j+1))).symm)

/-- Comparison to the literal two-sided bar complex used in the splitting. -/
public def twoSidedIso :
    ((PDTensor.tensorFunctor k A (RightBase f)).mapHomologicalComplex _).obj
      (DerivedBar.projectiveResolution k A N).complex ≅
    ((ModuleCat.restrictScalars (algebraMap k D)).mapHomologicalComplex _).obj
      (DerivedBar.twoSidedComplex k A D N f) :=
  barQuotientIso f N ≪≫
    ((ModuleCat.restrictScalars (algebraMap k D)).mapHomologicalComplex _).mapIso
      (DerivedBar.tensorBarIso k A D N f)

variable [FiniteDimensional k A] [FiniteDimensional k N]
/-- Tor computed by the literal two-sided bar, with no assumed quotient comparison. -/
public def torIsoTwoSided (n : ℕ) :
    PDTensor.Tor (k := k) (RightBase f) (ModuleCat.of A N) n ≅
      (((ModuleCat.restrictScalars (algebraMap k D)).mapHomologicalComplex _).obj
        (DerivedBar.twoSidedComplex k A D N f)).homology n :=
  (DerivedBar.projectiveResolution k A N).isoLeftDerivedObj
    (PDTensor.tensorFunctor k A (RightBase f)) n ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso (twoSidedIso f N)
end LittleFinitistic.PDBarQuotient

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDResidueAssociativity ===
section
namespace OAI
noncomputable section
open CategoryTheory TensorProduct
open scoped TensorProduct
namespace LittleFinitistic.PDResidueAssociativity
universe u
variable {k A D : Type u} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
variable (f : A →ₐ[k] D)
variable (V : Type u) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

public def coefficient (s : (PDTensor.Residue (A := D))) : PDBarQuotient.RightBase f →ₗ[k] V →ₗ[k] (BalancedTensor.Tensor k A (PDResidueProjection.InflatedResidue f) V) where
  toFun d := BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V (MulOpposite.op (show D from d) • s)
  map_add' a b := by
    ext v
    exact (congrArg (fun x : (PDResidueProjection.InflatedResidue f) => BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V x v)
      (add_smul (MulOpposite.op (show D from a))
        (MulOpposite.op (show D from b)) s)).trans
      (LinearMap.congr_fun ((BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V).map_add _ _) v)
  map_smul' c d := by
    ext v
    change BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V (MulOpposite.op (c • (show D from d)) • s) v = _
    rw [MulOpposite.op_smul, smul_assoc]
    exact LinearMap.congr_fun ((BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V).map_smul c _) v

public def inner (s : (PDTensor.Residue (A := D))) : (DerivedBar.Balanced.tensor f V) →ₗ[k] (BalancedTensor.Tensor k A (PDResidueProjection.InflatedResidue f) V) :=
  (BalancedTensor.lift (coefficient f V s) (by
    intro a d v
    change BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V (MulOpposite.op ((show D from d)*f a) • s) v =
      BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V (MulOpposite.op (show D from d) • s) (a • v)
    rw [MulOpposite.op_mul, mul_smul]
    exact BalancedTensor.balance (k := k) (M := (PDResidueProjection.InflatedResidue f)) a _ v)).comp (PDBarQuotient.inverse f V)

omit [IsScalarTower k A V] in
@[simp] theorem inner_mk (s : (PDTensor.Residue (A := D))) (d : D) (v : V) :
    inner f V s (DerivedBar.Balanced.quotient f V (d ⊗ₜ[k] v)) =
      BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V (MulOpposite.op d • s) v := rfl

public def pair : (PDTensor.Residue (A := D)) →ₗ[k] (DerivedBar.Balanced.tensor f V) →ₗ[k] (BalancedTensor.Tensor k A (PDResidueProjection.InflatedResidue f) V) where
  toFun := inner f V
  map_add' s t := by
    apply ((DerivedBar.Balanced.relations f V).restrictScalars k).linearMap_qext
    apply TensorProduct.ext
    ext d v
    change BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V (MulOpposite.op d • (s+t)) v =
      BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V (MulOpposite.op d • s) v + BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V (MulOpposite.op d • t) v
    rw [smul_add]
    exact LinearMap.congr_fun ((BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V).map_add _ _) v
  map_smul' c s := by
    apply ((DerivedBar.Balanced.relations f V).restrictScalars k).linearMap_qext
    apply TensorProduct.ext
    ext d v
    change BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V (MulOpposite.op d • (c • s)) v =
      c • BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V (MulOpposite.op d • s) v
    rw [smul_comm]
    exact LinearMap.congr_fun ((BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V).map_smul c _) v

public def forward : BalancedTensor.Tensor k D (PDTensor.Residue (A := D)) (DerivedBar.Balanced.tensor f V) →ₗ[k] (BalancedTensor.Tensor k A (PDResidueProjection.InflatedResidue f) V) :=
  BalancedTensor.lift (pair f V) (by
    intro d s z
    induction z using Submodule.Quotient.induction_on with
    | _ z =>
      induction z using _oai_tp_inductionOn with
      | tmul b v =>
        change inner f V (MulOpposite.op d • s) (DerivedBar.Balanced.quotient f V (b ⊗ₜ[k] v)) =
          inner f V s (d • DerivedBar.Balanced.quotient f V (b ⊗ₜ[k] v))
        rw [inner_mk, ← LinearMap.map_smul, TensorProduct.smul_tmul', inner_mk]
        rw [← mul_smul, ← MulOpposite.op_mul]
        rfl
      | add x y hx hy => simpa only [Submodule.Quotient.mk_add, map_add, smul_add] using congrArg₂ (·+·) hx hy)

public def unit : V →ₗ[k] (DerivedBar.Balanced.tensor f V) :=
  ((DerivedBar.Balanced.quotient f V).restrictScalars k).comp (TensorProduct.mk k D V 1)

public def inverse : (BalancedTensor.Tensor k A (PDResidueProjection.InflatedResidue f) V) →ₗ[k] BalancedTensor.Tensor k D (PDTensor.Residue (A := D)) (DerivedBar.Balanced.tensor f V) :=
  BalancedTensor.lift ((BalancedTensor.mk k D (PDTensor.Residue (A := D)) (DerivedBar.Balanced.tensor f V)).compl₁₂ LinearMap.id (unit f V)) (by
    intro a s v
    change BalancedTensor.mk k D (PDTensor.Residue (A := D)) (DerivedBar.Balanced.tensor f V) (MulOpposite.op (f a) • s) (unit f V v) =
      BalancedTensor.mk k D (PDTensor.Residue (A := D)) (DerivedBar.Balanced.tensor f V) s (unit f V (a • v))
    erw [BalancedTensor.balance (k := k) (A := D) (M := (PDTensor.Residue (A := D))) (N := (DerivedBar.Balanced.tensor f V))
      (f a) (show (PDTensor.Residue (A := D)) from s) (unit f V v)]
    congr 1
    change f a • DerivedBar.Balanced.quotient f V ((1 : D) ⊗ₜ[k] v) =
      DerivedBar.Balanced.quotient f V ((1 : D) ⊗ₜ[k] (a • v))
    rw [← LinearMap.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simpa only [one_mul] using DerivedBar.Balanced.balanced f V (1 : D) a v)

omit [IsScalarTower k A V] in
@[simp] theorem inverse_mk (s : (PDResidueProjection.InflatedResidue f)) (v : V) :
    inverse f V (BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V s v) = BalancedTensor.mk k D (PDTensor.Residue (A := D)) (DerivedBar.Balanced.tensor f V) s (unit f V v) := rfl

/-- Actual balanced associativity S tensor_D (D tensor_A V) = S tensor_A V,
with the right A action restricted along f. -/
public def equiv : BalancedTensor.Tensor k D (PDTensor.Residue (A := D)) (DerivedBar.Balanced.tensor f V) ≃ₗ[k] (BalancedTensor.Tensor k A (PDResidueProjection.InflatedResidue f) V) :=
  LinearEquiv.ofLinearMap (forward f V) (inverse f V) (by
    apply BalancedTensor.ext
    intro s v
    change BalancedTensor.mk k A (PDResidueProjection.InflatedResidue f) V (MulOpposite.op (1 : D) • s) v = _
    rw [MulOpposite.op_one, one_smul]
    rfl) (by
    apply BalancedTensor.ext
    intro s z
    induction z using Submodule.Quotient.induction_on with
    | _ z =>
      induction z using _oai_tp_inductionOn with
      | tmul d v =>
        change BalancedTensor.mk k D (PDTensor.Residue (A := D)) (DerivedBar.Balanced.tensor f V) (MulOpposite.op d • s) (unit f V v) =
          BalancedTensor.mk k D (PDTensor.Residue (A := D)) (DerivedBar.Balanced.tensor f V) s (DerivedBar.Balanced.quotient f V (d ⊗ₜ[k] v))
        rw [BalancedTensor.balance]
        congr 1
        change d • DerivedBar.Balanced.quotient f V ((1 : D) ⊗ₜ[k] v) = _
        rw [← LinearMap.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add x y hx hy => simpa only [Submodule.Quotient.mk_add, map_add] using congrArg₂ (·+·) hx hy)
end LittleFinitistic.PDResidueAssociativity

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDBaseBarConsumer ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.PDBarQuotient
universe u
variable {k A D : Type u} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
variable (f : A →ₐ[k] D)
variable (N : Type u) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [FiniteDimensional k A] [FiniteDimensional k N]

/-- Restriction of scalars preserves the actual homology of a D-complex. -/
public def restrictHomologyIso (C : ChainComplex (ModuleCat.{u} D) ℕ) (n : ℕ) :
    (((ModuleCat.restrictScalars (algebraMap k D)).mapHomologicalComplex _).obj C).homology n ≅
      (ModuleCat.restrictScalars (algebraMap k D)).obj (C.homology n) :=
  by
    let F : ModuleCat.{u} D ⥤ ModuleCat.{u} k := ModuleCat.restrictScalars (algebraMap k D)
    letI : F.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels F
    exact (C.sc n).mapHomologyIso F

/-- Actual nonzero D-module bar homology, with its exterior action intact,
forces the same projective-dimension lower bound over A. -/
theorem lower_bound_of_base_bar (r n : ℕ) (hrn : r ≤ n)
    (h : ¬ IsZero ((DerivedBar.twoSidedComplex k A D N f).homology n)) :
    r ≤ projectiveDimension (ModuleCat.of A N) := by
  apply PDTensor.lower_bound_of_nonzero_Tor (RightBase f) (PDMinimal.FiniteModule.of (k := k) (A := A) N) r n hrn
  intro hz
  have hz' := hz.of_iso ((torIsoTwoSided f N n) ≪≫
    restrictHomologyIso (DerivedBar.twoSidedComplex k A D N f) n).symm
  apply h
  have hs := (ModuleCat.isZero_iff_subsingleton (R := k)).mp hz'
  exact ModuleCat.isZero_iff_subsingleton.mpr hs

local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

public abbrev baseDerived := DerivedCategory.Q.obj
  ((DerivedBar.twoSidedComplex k A D N f).extend ComplexShape.embeddingDownNat)

public def baseDerivedHomologyIso (n : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj (baseDerived f N) ≅
      (DerivedBar.twoSidedComplex k A D N f).homology n :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat D) (-(n : ℤ))).app _ ≪≫
    (DerivedBar.twoSidedComplex k A D N f).extendHomologyIso ComplexShape.embeddingDownNat rfl

/-- Consumer of an actual D-linear derived bar splitting. No splitting or
nonzero-iterate theorem is assumed implicitly; the iso, retract and class are inputs. -/
theorem lower_bound_of_base_derived_retract
    (Z T : DerivedCategory (ModuleCat.{u} D)) (e : baseDerived f N ≅ Z)
    (i : T ⟶ Z) (p : Z ⟶ T) (hip : i ≫ p = 𝟙 T)
    (r n : ℕ) (hrn : r ≤ n)
    (h : ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj T)) :
    r ≤ projectiveDimension (ModuleCat.of A N) := by
  apply lower_bound_of_base_bar f N r n hrn
  intro hz
  let F := DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))
  have hz' : IsZero (F.obj Z) := hz.of_iso (F.mapIso e.symm ≪≫ baseDerivedHomologyIso f N n)
  apply h
  apply (IsZero.iff_id_eq_zero _).mpr
  have he : F.map i ≫ F.map p = 𝟙 (F.obj T) := by rw [← F.map_comp, hip, F.map_id]
  rw [← he, hz'.eq_of_tgt (F.map i) 0, zero_comp]
end LittleFinitistic.PDBarQuotient

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Dimension.PDResidueBaseBar ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct
namespace LittleFinitistic.PDResidueAssociativity
universe u
variable {k A D : Type u} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]

/-- Scalar restriction coherence for an arbitrary right tensor factor. -/
public def scalarTensorEquiv {R : Type u} [Ring R] [Algebra k R]
    (U V : Type u) [AddCommGroup U] [Module k U] [Module Rᵐᵒᵖ U]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] :
    (PDTensor.tensorFunctor k R U).obj (ModuleCat.of R V) ≃ₗ[k] BalancedTensor.Tensor k R U V :=
  LinearEquiv.ofLinearMap
    (PDTensor.mapRight (k := k) (M := PDTensor.ScalarModule k R (ModuleCat.of R V)) (N := V) U LinearMap.id)
    (PDTensor.mapRight (k := k) (M := V) (N := PDTensor.ScalarModule k R (ModuleCat.of R V)) U LinearMap.id)
    (by apply BalancedTensor.ext; intros; rfl) (by apply BalancedTensor.ext; intros; rfl)

variable (f : A →ₐ[k] D)
variable (V : Type u) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

public def objectIso : (PDTensor.tensorFunctor k A (PDResidueProjection.InflatedResidue f)).obj (ModuleCat.of A V) ≅
    (PDTensor.tensorFunctor k D (PDTensor.Residue (A := D))).obj (ModuleCat.of D (DerivedBar.Balanced.tensor f V)) :=
  (((scalarTensorEquiv (PDResidueProjection.InflatedResidue f) V).trans (equiv f V).symm).trans
    (scalarTensorEquiv (PDTensor.Residue (A := D)) (DerivedBar.Balanced.tensor f V)).symm).toModuleIso

variable {V} {W : Type u} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
theorem objectIso_natural (h : V →ₗ[A] W) :
    (PDTensor.tensorFunctor k A (PDResidueProjection.InflatedResidue f)).map (ModuleCat.ofHom h) ≫ (objectIso f W).hom =
      (objectIso f V).hom ≫ (PDTensor.tensorFunctor k D (PDTensor.Residue (A := D))).map
        (ModuleCat.ofHom (DerivedBar.Balanced.map f V W h)) := by
  apply ModuleCat.hom_ext
  apply BalancedTensor.ext
  intro s v
  rfl

variable (N : Type u) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

public def barIso :
    ((PDTensor.tensorFunctor k A (PDResidueProjection.InflatedResidue f)).mapHomologicalComplex _).obj (DerivedBar.projectiveResolution k A N).complex ≅
      ((PDTensor.tensorFunctor k D (PDTensor.Residue (A := D))).mapHomologicalComplex _).obj (DerivedBar.tensorBarComplex k A D N f) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => objectIso f (DerivedBar.term k A N (n+1))) (by
    intro i j hij
    change j+1=i at hij
    subst i
    rw [show (((PDTensor.tensorFunctor k D (PDTensor.Residue (A := D))).mapHomologicalComplex _).obj
        (DerivedBar.tensorBarComplex k A D N f)).d (j+1) j =
      (PDTensor.tensorFunctor k D (PDTensor.Residue (A := D))).map (ModuleCat.ofHom (DerivedBar.Balanced.map f _ _ (DerivedBar.differential k A N (j+1)))) from by
        dsimp only [DerivedBar.tensorBarComplex, Functor.mapHomologicalComplex_obj_d]
        exact congrArg (PDTensor.tensorFunctor k D (PDTensor.Residue (A := D))).map (by dsimp only [HomologicalComplex.d]; exact ChainComplex.of_d _ _ j)]
    rw [show (((PDTensor.tensorFunctor k A (PDResidueProjection.InflatedResidue f)).mapHomologicalComplex _).obj
        (DerivedBar.projectiveResolution k A N).complex).d (j+1) j =
      (PDTensor.tensorFunctor k A (PDResidueProjection.InflatedResidue f)).map (ModuleCat.ofHom (DerivedBar.differential k A N (j+1))) from by
        dsimp only [DerivedBar.projectiveResolution, DerivedBar.complex, Functor.mapHomologicalComplex_obj_d]
        exact congrArg (PDTensor.tensorFunctor k A (PDResidueProjection.InflatedResidue f)).map (by dsimp only [HomologicalComplex.d]; exact ChainComplex.of_d _ _ j)]
    exact (objectIso_natural f (DerivedBar.differential k A N (j+1))).symm)

public def twoSidedIso :
    ((PDTensor.tensorFunctor k A (PDResidueProjection.InflatedResidue f)).mapHomologicalComplex _).obj (DerivedBar.projectiveResolution k A N).complex ≅
      ((PDTensor.tensorFunctor k D (PDTensor.Residue (A := D))).mapHomologicalComplex _).obj (DerivedBar.twoSidedComplex k A D N f) :=
  barIso f N ≪≫ ((PDTensor.tensorFunctor k D (PDTensor.Residue (A := D))).mapHomologicalComplex _).mapIso
    (DerivedBar.tensorBarIso k A D N f)

variable (hf : Function.Surjective f)
variable (hsq : ∀ a ∈ RingHom.ker f.toRingHom, ∀ b ∈ RingHom.ker f.toRingHom, a*b=0)

/-- Actual residue Tor is computed by tensoring the free D-bar with D/rad D.
This proves the needed change-of-rings comparison on the actual models. -/
public def residueTorIso (n : ℕ) : PDTensor.Tor (k := k) (PDTensor.Residue (A := A)) (ModuleCat.of A N) n ≅
    (((PDTensor.tensorFunctor k D (PDTensor.Residue (A := D))).mapHomologicalComplex _).obj
      (DerivedBar.twoSidedComplex k A D N f)).homology n :=
  PDResidueProjection.torIso f hf hsq (ModuleCat.of A N) (DerivedBar.projectiveResolution k A N) n ≪≫
    (DerivedBar.projectiveResolution k A N).isoLeftDerivedObj (PDTensor.tensorFunctor k A (PDResidueProjection.InflatedResidue f)) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (twoSidedIso f N)

/-- The actual D-bar has projective terms, even when its length is infinite. -/
theorem twoSided_projective (n : ℕ) : Projective ((DerivedBar.twoSidedComplex k A D N f).X n) := by
  have : Module.Free D (D ⊗[k] DerivedBar.term k A N n) :=
    Module.Free.of_basis (Algebra.TensorProduct.basis D (Module.Free.chooseBasis k (DerivedBar.term k A N n)))
  change Projective (ModuleCat.of D (D ⊗[k] DerivedBar.term k A N n))
  infer_instance

include hf hsq

variable [FiniteDimensional k A] [FiniteDimensional k N]

/-- Bounded D-derived bar homology suffices for finite pd over A. The
exact-tail theorem supplies the amplitude after residue tensor. -/
theorem finite_pd_of_bounded_base_bar (g : ℕ) (hg : ∀ M : ModuleCat.{u} D, HasProjectiveDimensionLE M g)
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero ((DerivedBar.twoSidedComplex k A D N f).homology n)) :
    projectiveDimension (ModuleCat.of A N) < ⊤ := by
  apply PDTensor.projectiveDimension_lt_top_of_bounded_residueTor (PDMinimal.FiniteModule.of (k := k) (A := A) N)
  obtain ⟨b,hb⟩ := h
  refine ⟨b+g+3, fun n hn => ?_⟩
  have he : ∀ i, b+1 ≤ i → (DerivedBar.twoSidedComplex k A D N f).ExactAt i := by
    intro i hi
    exact ((DerivedBar.twoSidedComplex k A D N f).exactAt_iff_isZero_homology i).mpr (hb i (by omega))
  have ht := DerivedBar.ProjectiveTail.map_exact_tail (DerivedBar.twoSidedComplex k A D N f)
    (PDTensor.tensorFunctor k D (PDTensor.Residue (A := D))) (b+1) g he (twoSided_projective f N) hg n (by omega)
  exact ht.isZero_homology.of_iso (residueTorIso f N hf hsq n)

local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) := HasDerivedCategory.standard (ModuleCat.{u} D)

theorem finite_pd_of_base_derived_iso (g : ℕ) (hg : ∀ M : ModuleCat.{u} D, HasProjectiveDimensionLE M g)
    (Z : DerivedCategory (ModuleCat.{u} D)) (e : PDBarQuotient.baseDerived f N ≅ Z)
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj Z)) :
    projectiveDimension (ModuleCat.of A N) < ⊤ := by
  apply finite_pd_of_bounded_base_bar f N hf hsq g hg
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun n hn => ?_⟩
  exact (hb n hn).of_iso
    (((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).mapIso e.symm) ≪≫
      PDBarQuotient.baseDerivedHomologyIso f N n).symm
end LittleFinitistic.PDResidueAssociativity

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedPDBarConsumer ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedPDDetection
open SelectedOrdinaryAlgebra SelectedOrdinaryModules

/-- The literal two-sided bar over the one fixed square-zero algebra. -/
public abbrev baseBar (Y : FiniteSelectionFamily.S.{0}) :=
  DerivedBar.twoSidedComplex ℂ A D (Inflated Y) augmentation

/-- Actual Tor at the native bar model, using the canonical augmentation. -/
public def torIsoBaseBar (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    PDTensor.Tor (k := ℂ) (PDBarQuotient.RightBase augmentation) (module Y) n ≅
      (((ModuleCat.restrictScalars (algebraMap ℂ D)).mapHomologicalComplex _).obj
        (baseBar Y)).homology n :=
  PDBarQuotient.torIsoTwoSided augmentation (Inflated Y) n

theorem lower_bound_of_base_bar (Y : FiniteSelectionFamily.S.{0})
    (r n : ℕ) (hrn : r ≤ n) (h : ¬ IsZero ((baseBar Y).homology n)) :
    r ≤ projectiveDimension (module Y) :=
  PDBarQuotient.lower_bound_of_base_bar augmentation (Inflated Y) r n hrn h

local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- Native supplies its actual D-linear derived splitting and the surviving
summand's cohomology. The detector constructs the projective-dimension bound. -/
theorem lower_bound_of_base_derived_bar (Y : FiniteSelectionFamily.S.{0})
    (Z T : DerivedCategory (ModuleCat.{0} D))
    (e : PDBarQuotient.baseDerived augmentation (Inflated Y) ≅ Z)
    (i : T ⟶ Z) (p : Z ⟶ T) (hip : i ≫ p = 𝟙 T)
    (r n : ℕ) (hrn : r ≤ n)
    (h : ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj T)) :
    r ≤ projectiveDimension (module Y) :=
  PDBarQuotient.lower_bound_of_base_derived_retract augmentation (Inflated Y)
    Z T e i p hip r n hrn h
end LittleFinitistic.SelectedPDDetection

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedFiniteAmplitude ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SelectedFiniteAmplitude
open SelectedOrdinaryAlgebra SelectedBaseIterates
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- Every genuine X-derived iterate of each actual test input has finite amplitude.
The extra two degrees per iteration are harmless for the finite-dimension argument. -/
theorem bounded (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :
    (object Y r).IsGE (-((r * (3 * length + 4) : ℕ) : ℤ)) ∧
    (object Y r).IsLE 0 := by
  simpa only [SelectedOrdinaryDimension.bound, Nat.add_assoc] using
    SelectedBaseIterates.bounded SelectedOrdinaryDimension.bound
      SelectedOrdinaryDimension.left_module Y r

/-- A nonzero actual iterate is detected in a finite, explicit cohomological window. -/
theorem nonzero_in_window (Y : FiniteSelectionFamily.S.{0}) (r : ℕ)
    (h : ¬ Limits.IsZero (object Y r)) :
    ∃ n : ℕ, n ≤ r * (3 * length + 4) ∧
      ¬ Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj
        (object Y r)) := by
  simpa only [SelectedOrdinaryDimension.bound, Nat.add_assoc] using
    DerivedBar.IterateSupport.nonzero_in_finite_window ℂ D
      SelectedOrdinaryDimension.bound SelectedOrdinaryDimension.left_module X (input Y) r h

/-- Any additive terminal tensor applied to a resolved actual iterate has a
uniform finite homological bound. This supplies the later residue/simple tests. -/
theorem terminal_exact {E : Type*} [Category E] [Abelian E]
    (F : ModuleCat.{0} D ⥤ E) [F.Additive]
    (Y : FiniteSelectionFamily.S.{0}) (r n : ℕ)
    (hn : (r+1) * (3 * length + 4) < n) :
    ((F.mapHomologicalComplex (.down ℕ)).obj
      (DerivedBar.barTotal ℂ D (DerivedBar.IterateSupport.resolvedModel ℂ D X (input Y) r))).ExactAt n := by
  apply DerivedBar.IterateSupport.iterated_additive_exact_above ℂ D F
    SelectedOrdinaryDimension.bound SelectedOrdinaryDimension.left_module X (input Y) r n
  simpa only [SelectedOrdinaryDimension.bound, Nat.add_assoc] using hn
end LittleFinitistic.SelectedFiniteAmplitude

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.ExplicitSignedDifferential ===
section
namespace OAI
open CategoryTheory TensorProduct TrivSqZeroExt
open scoped TensorProduct
noncomputable section
namespace DerivedBar.SquareZero
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]
  [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]

/-- The parity operator is +1 on a D slot and -1 on an X slot. -/
public def slotParity : Module.End k (TrivSqZeroExt D X) := baseProjection k D X - idealProjection k D X

@[simp] theorem slotParity_base (d : D) : slotParity k D X (inl d) = inl d := by
  simp [slotParity]

@[simp] theorem slotParity_ideal (x : X) : slotParity k D X (inr x) = -inr x := by
  simp [slotParity]

/-- Explicit bar faces with a sign change on crossing a D slot and no sign
change on crossing an X slot. This is defined independently of count transport. -/
public def multibarAugmentedDifferential : (n : ℕ) → term k (TrivSqZeroExt D X) N (n+1) →ₗ[k] term k (TrivSqZeroExt D X) N n
  | 0 => ((action k (TrivSqZeroExt D X) N).restrictScalars k).comp
      (TensorProduct.map (slotParity k D X) LinearMap.id)
  | n+1 => (((action k (TrivSqZeroExt D X) (term k (TrivSqZeroExt D X) N (n+1))).restrictScalars k) -
      TensorProduct.map LinearMap.id (multibarAugmentedDifferential n)).comp
        (TensorProduct.map (slotParity k D X) LinearMap.id)

@[simp] theorem multibarAugmentedDifferential_zero (a : (TrivSqZeroExt D X)) (v : N) :
    multibarAugmentedDifferential k D X N 0 (a ⊗ₜ[k] v) = slotParity k D X a • v := rfl

theorem multibarAugmentedDifferential_succ (n : ℕ) (a : (TrivSqZeroExt D X)) (v : term k (TrivSqZeroExt D X) N (n+1)) :
    multibarAugmentedDifferential k D X N (n+1) (a ⊗ₜ[k] v) =
      slotParity k D X a • v -
        slotParity k D X a ⊗ₜ[k] multibarAugmentedDifferential k D X N n v := rfl

/-- The independent two-sided differential. The first face uses D's right
A-action by projection. All remaining faces use the explicit slot parity recursion. -/
public def multibarTwoSidedDifferential (n : ℕ) :
    D ⊗[k] term k (TrivSqZeroExt D X) N (n+1) →ₗ[D] D ⊗[k] term k (TrivSqZeroExt D X) N n :=
  (action k D (D ⊗[k] term k (TrivSqZeroExt D X) N n)).comp
    (AlgebraTensorModule.lTensor D D
      (FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N n))) -
    AlgebraTensorModule.lTensor D D (multibarAugmentedDifferential k D X N n)

/-- Literal endpoint-minus-tail formula; no signed assembly occurs in the definition. -/
theorem multibarTwoSidedDifferential_tmul (n : ℕ) (d : D) (v : term k (TrivSqZeroExt D X) N (n+1)) :
    multibarTwoSidedDifferential k D X N n (d ⊗ₜ[k] v) =
      d • FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N n) v -
        d ⊗ₜ[k] multibarAugmentedDifferential k D X N n v := rfl


/-- A zero-length internal D block has no multiplication face: X squared is zero.
The displayed surviving term consists only of the later blocks' faces. -/
theorem multibarAugmented_empty_block (n : ℕ) (x y : X) (v : term k (TrivSqZeroExt D X) N n) :
    multibarAugmentedDifferential k D X N (n+1)
      ((inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] ((inr y : (TrivSqZeroExt D X)) ⊗ₜ[k] v)) =
    (inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] multibarAugmentedDifferential k D X N n
      ((inr y : (TrivSqZeroExt D X)) ⊗ₜ[k] v) := by
  rw [multibarAugmentedDifferential_succ, slotParity_ideal]
  have ha : (-inr x : (TrivSqZeroExt D X)) • ((inr y : (TrivSqZeroExt D X)) ⊗ₜ[k] v) = 0 := by
    change ((-inr x : (TrivSqZeroExt D X)) * inr y) ⊗ₜ[k] v = 0
    simp only [neg_mul, inr_mul_inr, neg_zero, TensorProduct.zero_tmul]
  rw [ha, zero_sub, TensorProduct.neg_tmul, neg_neg]

/-- At the inflated module endpoint, an X action vanishes. -/
theorem multibarAugmented_ideal_endpoint
    (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = (0 : N))
    (x : X) (v : N) :
    multibarAugmentedDifferential k D X N 0 ((inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] v) = 0 := by
  rw [multibarAugmentedDifferential_zero, slotParity_ideal, _root_.neg_smul, hN, neg_zero]

omit [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- Rescaling commutes with the D-action on each word. -/
theorem signedProjection_base_action_word {n r : ℕ} {v : term k (TrivSqZeroExt D X) N n}
    (hv : Word k D X N n r v) (d : D) :
    signedProjection k D X N n r ((inl d : (TrivSqZeroExt D X)) • v) =
      (inl d : (TrivSqZeroExt D X)) • signedProjection k D X N n r v := by
  cases hv with
  | nil v => rfl
  | @base n r v b hv =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, inl_mul_inl,
      signedProjection_base, signedProjection_base]
    have ha : (inl d : (TrivSqZeroExt D X)) • ((inl b : (TrivSqZeroExt D X)) ⊗ₜ[k] signedProjection k D X N n r v) =
        (inl (d*b) : (TrivSqZeroExt D X)) ⊗ₜ[k] signedProjection k D X N n r v := by
      change ((inl d : (TrivSqZeroExt D X)) * inl b) ⊗ₜ[k] _ = _
      rw [inl_mul_inl]
    rw [smul_comm (inl d : (TrivSqZeroExt D X)) ((-1 : k)^r), ha]
  | @ideal n r v x hv =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, inl_mul_inr,
      signedProjection_ideal_succ, signedProjection_ideal_succ,
      TensorProduct.smul_tmul', smul_eq_mul, inl_mul_inr]

omit [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- Multiplying a D slot by X removes its r inversions with the remaining X slots. -/
theorem signedProjection_ideal_action_word
    (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = (0 : N)) {n r : ℕ} {v : term k (TrivSqZeroExt D X) N n}
    (hv : Word k D X N n r v) (x : X) :
    signedProjection k D X N n (r+1) ((inr x : (TrivSqZeroExt D X)) • v) =
      (-1 : k)^r • ((inr x : (TrivSqZeroExt D X)) • signedProjection k D X N n r v) := by
  cases hv with
  | nil v => simp [signedProjection, hN]
  | @base n r v d hv =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, inr_mul_inl,
      signedProjection_ideal_succ, signedProjection_base,
      smul_comm (inr x : (TrivSqZeroExt D X)) ((-1 : k)^r), smul_smul, ← mul_pow]
    simp only [neg_one_mul, neg_neg, one_pow, one_smul,
      TensorProduct.smul_tmul', smul_eq_mul, inr_mul_inl]
  | @ideal n r v y hv =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, inr_mul_inr, TensorProduct.zero_tmul,
      map_zero, signedProjection_ideal_succ, TensorProduct.smul_tmul', smul_eq_mul,
      inr_mul_inr, TensorProduct.zero_tmul, smul_zero]

/-- Exact sign identity between the literal augmented faces and the ordinary bar
on every homogeneous word. The differential was defined independently above. -/
theorem multibarAugmented_sign_word
    (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = (0 : N)) (n r : ℕ) (v : term k (TrivSqZeroExt D X) N (n+1))
    (hv : Word k D X N (n+1) r v) :
    multibarAugmentedDifferential k D X N n (signedProjection k D X N (n+1) r v) =
      (-1 : k)^r • signedProjection k D X N n r (differential k (TrivSqZeroExt D X) N n v) := by
  induction n generalizing r with
  | zero =>
    cases hv with
    | base d hv =>
      cases hv
      simp [signedProjection, multibarAugmentedDifferential,
        slotParity_base, differential]
    | ideal x hv =>
      cases hv
      simp [signedProjection, multibarAugmentedDifferential,
        slotParity_ideal, differential, hN]
  | succ n ih =>
    cases hv with
    | @base m r v d hv =>
      rw [signedProjection_base, map_smul, multibarAugmentedDifferential_succ,
        slotParity_base, ih r v hv, differential_succ_tmul, map_sub,
        signedProjection_base_action_word k D X N hv d, signedProjection_base,
        TensorProduct.tmul_smul]
    | @ideal m r v x hv =>
      rw [signedProjection_ideal_succ, multibarAugmentedDifferential_succ,
        slotParity_ideal, ih r v hv, differential_succ_tmul, map_sub,
        signedProjection_ideal_action_word k D X N hN hv x, signedProjection_ideal_succ]
      simp only [TensorProduct.neg_tmul, TensorProduct.tmul_smul, smul_sub, smul_smul]
      rw [← pow_add, show r+1+r=2*r+1 by omega, pow_add, pow_mul]
      simp [pow_succ]
      exact _root_.neg_smul (inr x : (TrivSqZeroExt D X)) (signedProjection k D X N (n+1) r v)


omit [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- The leading endpoint has the same prescribed rescaling. -/
theorem coefficient_signed_word (n r : ℕ) (v : term k (TrivSqZeroExt D X) N (n+1))
    (hv : Word k D X N (n+1) r v) :
    FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N n)
        (signedProjection k D X N (n+1) r v) =
      (-1 : k)^r • twoSidedSignedProjection k D X N n r
        (FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N n) v) := by
  cases hv with
  | base d hv =>
    rw [signedProjection_base, map_smul, FreeBaseChange.coefficient_tmul,
      FreeBaseChange.coefficient_tmul]
    rfl
  | ideal x hv =>
    rw [signedProjection_ideal_succ, FreeBaseChange.coefficient_tmul,
      FreeBaseChange.coefficient_tmul]
    simp

/-- Equality of the independently defined two-sided faces and the shifted signed
ordinary bar differential, on every homogeneous pure tensor. -/
theorem multibarTwoSided_sign_word
    (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = (0 : N))
    (n r : ℕ) (d : D) (v : term k (TrivSqZeroExt D X) N (n+1))
    (hv : Word k D X N (n+1) r v) :
    multibarTwoSidedDifferential k D X N n
        (twoSidedSignedProjection k D X N (n+1) r (d ⊗ₜ[k] v)) =
      (-1 : k)^r • twoSidedSignedProjection k D X N n r
        (twoSidedDifferential k (TrivSqZeroExt D X) D N (fstHom k D X) n (d ⊗ₜ[k] v)) := by
  change multibarTwoSidedDifferential k D X N n
      (d ⊗ₜ[k] signedProjection k D X N (n+1) r v) = _
  rw [multibarTwoSidedDifferential_tmul, coefficient_signed_word k D X N n r v hv,
    multibarAugmented_sign_word k D X N hN n r v hv, twoSidedDifferential_tmul,
    map_sub, map_smul, smul_sub, TensorProduct.tmul_smul,
    smul_comm d ((-1 : k)^r)]
  rfl

/-- The sign comparison extends to the whole count submodule by linearity. -/
theorem multibarTwoSided_sign
    (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = (0 : N))
    (n r : ℕ) {z : D ⊗[k] term k (TrivSqZeroExt D X) N (n+1)}
    (hz : z ∈ twoSidedWeight k D X N (n+1) r) :
    multibarTwoSidedDifferential k D X N n (twoSidedSignedProjection k D X N (n+1) r z) =
      (-1 : k)^r • twoSidedSignedProjection k D X N n r
        (twoSidedDifferential k (TrivSqZeroExt D X) D N (fstHom k D X) n z) := by
  have h : twoSidedWeight k D X N (n+1) r ≤
      ((multibarTwoSidedDifferential k D X N n).comp
          (twoSidedSignedProjection k D X N (n+1) r) -
        (-1 : k)^r • (twoSidedSignedProjection k D X N n r).comp
          (twoSidedDifferential k (TrivSqZeroExt D X) D N (fstHom k D X) n)).ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨d,v,hv,rfl⟩
    exact sub_eq_zero.mpr (multibarTwoSided_sign_word k D X N hN n r d v hv)
  exact sub_eq_zero.mp (h hz)
end DerivedBar.SquareZero

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.InflatedParityFaces ===
section
namespace OAI
open CategoryTheory TensorProduct TrivSqZeroExt
open scoped TensorProduct
noncomputable section
namespace DerivedBar.ParityBridge
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]

/-- The original D module is inflated by the actual projection, without a new action hypothesis. -/
public abbrev inflatedModule : Module (TrivSqZeroExt D X) N := Module.compHom N
  { toFun := fun a => a.fst
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
section Compatible
variable [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]
variable (hbase : ∀ (d : D) (v : N), (inl d : TrivSqZeroExt D X) • v = d • v)

/-- Literal insertion of D slots into square-zero-extension slots. -/
public def baseEmbed : (n : ℕ) → term k D N n →ₗ[k] term k (TrivSqZeroExt D X) N n
  | 0 => LinearMap.id
  | n+1 => TensorProduct.map (inlAlgHom k D X).toLinearMap (baseEmbed n)

omit [Module D N] [IsScalarTower k D N] [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
@[simp] theorem baseEmbed_tmul (n : ℕ) (d : D) (v : term k D N n) :
    baseEmbed k D X N (n+1) (d ⊗ₜ[k] v) = (inl d : (TrivSqZeroExt D X)) ⊗ₜ[k] baseEmbed k D X N n v := rfl

include hbase in
omit [IsScalarTower k D N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- D-equivariance of insertion, including the inflated module endpoint. -/
theorem baseEmbed_smul (n : ℕ) (d : D) (v : term k D N n) :
    baseEmbed k D X N n (d • v) = (inl d : (TrivSqZeroExt D X)) • baseEmbed k D X N n v := by
  cases n with
  | zero => exact (hbase d v).symm
  | succ n =>
    induction v using _oai_tp_inductionOn with
    | tmul b v =>
      change (inl (d*b) : (TrivSqZeroExt D X)) ⊗ₜ[k] baseEmbed k D X N n v =
        ((inl d : (TrivSqZeroExt D X))*inl b) ⊗ₜ[k] baseEmbed k D X N n v
      rw [inl_mul_inl]
    | add v w hv hw => simp only [smul_add, map_add, hv, hw]

include hbase in
/-- All-D faces in the independently defined parity recursion are exactly
ordinary D-bar faces. This is an equality of actual maps on tensors. -/
theorem parity_baseEmbed (n : ℕ) (v : term k D N (n+1)) :
    SquareZero.multibarAugmentedDifferential k D X N n (baseEmbed k D X N (n+1) v) =
      baseEmbed k D X N n (DerivedBar.differential k D N n v) := by
  induction n with
  | zero =>
    induction v using _oai_tp_inductionOn with
    | tmul d v =>
      rw [baseEmbed_tmul, SquareZero.multibarAugmentedDifferential_zero,
        SquareZero.slotParity_base]
      exact hbase d v
    | add v w hv hw => simp only [map_add, hv, hw]
  | succ n ih =>
    induction v using _oai_tp_inductionOn with
    | tmul d v =>
      rw [baseEmbed_tmul, SquareZero.multibarAugmentedDifferential_succ,
        SquareZero.slotParity_base, ih, DerivedBar.differential_succ_tmul,
        map_sub, baseEmbed_smul k D X N hbase, baseEmbed_tmul]
    | add v w hv hw => simp only [map_add, hv, hw]

/-- Literal insertion of a leading X and its following D block. -/
public def idealEmbed (n : ℕ) : X ⊗[k] term k D N n →ₗ[k] term k (TrivSqZeroExt D X) N (n+1) :=
  TensorProduct.map ((inrHom D X).restrictScalars k) (baseEmbed k D X N n)

omit [Module D N] [IsScalarTower k D N] [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
@[simp] theorem idealEmbed_tmul (n : ℕ) (x : X) (v : term k D N n) :
    idealEmbed k D X N n (x ⊗ₜ[k] v) = (inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] baseEmbed k D X N n v := rfl

omit [Module D N] [IsScalarTower k D N] [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- The D action on a leading X is its original left bimodule action. -/
theorem idealEmbed_base_smul (n : ℕ) (d : D) (v : X ⊗[k] term k D N n) :
    idealEmbed k D X N n (d • v) = (inl d : (TrivSqZeroExt D X)) • idealEmbed k D X N n v := by
  induction v using _oai_tp_inductionOn with
  | tmul x v =>
    change (inr (d • x) : (TrivSqZeroExt D X)) ⊗ₜ[k] baseEmbed k D X N n v =
      ((inl d : (TrivSqZeroExt D X)) * inr x) ⊗ₜ[k] baseEmbed k D X N n v
    rw [inl_mul_inr]
  | add v w hv hw => simp only [smul_add, map_add, hv, hw]

omit [Module D N] [IsScalarTower k D N] [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- An inner bar beginning with X is annihilated by the square-zero ideal.
This is the boundary fact needed when the following D block has length zero. -/
theorem idealEmbed_ideal_smul (n : ℕ) (x : X) (v : X ⊗[k] term k D N n) :
    (inr x : (TrivSqZeroExt D X)) • idealEmbed k D X N n v = 0 := by
  induction v using _oai_tp_inductionOn with
  | tmul y v =>
    change ((inr x : (TrivSqZeroExt D X)) * inr y) ⊗ₜ[k] baseEmbed k D X N n v = 0
    rw [inr_mul_inr, TensorProduct.zero_tmul]
  | add v w hv hw => simp only [map_add, smul_add, hv, hw, add_zero]

omit [Module D N] [IsScalarTower k D N] [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- Multiplying X by the first D entry is precisely the original right
D action used by the two-sided bar collapse map. -/
theorem ideal_action_baseEmbed (n : ℕ) (x : X) (v : term k D N (n+1)) :
    (inr x : (TrivSqZeroExt D X)) • baseEmbed k D X N (n+1) v =
      idealEmbed k D X N n
        (BimoduleTensor.collapse k D X (term k D N n) (x ⊗ₜ[k] v)) := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    rw [baseEmbed_tmul, BimoduleTensor.collapse_tmul, idealEmbed_tmul]
    change ((inr x : (TrivSqZeroExt D X)) * inl d) ⊗ₜ[k] baseEmbed k D X N n v =
      (inr (MulOpposite.op d • x) : (TrivSqZeroExt D X)) ⊗ₜ[k] baseEmbed k D X N n v
    rw [inr_mul_inl]
  | add v w hv hw => simp only [map_add, smul_add, TensorProduct.tmul_add, hv, hw]

include hbase in
/-- The inner X bar is minus the augmented slot-parity recursion. The leading
D two-sided differential contributes the other minus sign in the full multibar. -/
theorem parity_idealEmbed (n : ℕ) (v : X ⊗[k] term k D N (n+1)) :
    SquareZero.multibarAugmentedDifferential k D X N (n+1) (idealEmbed k D X N (n+1) v) =
      -idealEmbed k D X N n (BimoduleTensor.barDifferential k D X N n v) := by
  induction v using _oai_tp_inductionOn with
  | tmul x v =>
    rw [idealEmbed_tmul, SquareZero.multibarAugmentedDifferential_succ,
      SquareZero.slotParity_ideal, parity_baseEmbed k D X N hbase,
      BimoduleTensor.barDifferential_tmul, map_sub, idealEmbed_tmul]
    have hneg : (-inr x : (TrivSqZeroExt D X)) • baseEmbed k D X N (n+1) v =
        -((inr x : (TrivSqZeroExt D X)) • baseEmbed k D X N (n+1) v) :=
      _root_.neg_smul (inr x : (TrivSqZeroExt D X)) (baseEmbed k D X N (n+1) v)
    rw [hneg, ideal_action_baseEmbed, TensorProduct.neg_tmul, sub_neg_eq_add, neg_sub]
    exact add_comm _ _
  | add v w hv hw => simp only [map_add, hv, hw, neg_add]

omit [Module D N] [IsScalarTower k D N] in
/-- The missing outgoing face at the module end of an empty X bar is zero. -/
theorem parity_idealEmbed_zero
    (hN : ∀ (x : X) (v : N), (inr x : (TrivSqZeroExt D X)) • v = 0) (v : X ⊗[k] N) :
    SquareZero.multibarAugmentedDifferential k D X N 0 (idealEmbed k D X N 0 v) = 0 := by
  induction v using _oai_tp_inductionOn with
  | tmul x v =>
    exact SquareZero.multibarAugmented_ideal_endpoint k D X N
      hN x v
  | add v w hv hw => simp only [map_add, hv, hw, add_zero]

end Compatible

/-- Direct specialization to the original module inflated along A -> D.
The inflation is a local instance for this N, never a blanket action on bar terms. -/
theorem inflated_parity_idealEmbed (n : ℕ) (v : X ⊗[k] term k D N (n+1)) :
    letI : Module (TrivSqZeroExt D X) N := inflatedModule D X N
    letI : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
      (fun a v => IsScalarTower.algebraMap_smul D a v)
    SquareZero.multibarAugmentedDifferential k D X N (n+1) (idealEmbed k D X N (n+1) v) =
      -idealEmbed k D X N n (BimoduleTensor.barDifferential k D X N n v) := by
  let : Module (TrivSqZeroExt D X) N := inflatedModule D X N
  let : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)
  exact parity_idealEmbed k D X N (fun _ _ => rfl) n v

theorem inflated_parity_baseEmbed (n : ℕ) (v : term k D N (n+1)) :
    letI : Module (TrivSqZeroExt D X) N := inflatedModule D X N
    letI : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
      (fun a v => IsScalarTower.algebraMap_smul D a v)
    SquareZero.multibarAugmentedDifferential k D X N n (baseEmbed k D X N (n+1) v) =
      baseEmbed k D X N n (DerivedBar.differential k D N n v) := by
  let : Module (TrivSqZeroExt D X) N := inflatedModule D X N
  let : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)
  exact parity_baseEmbed k D X N (fun _ _ => rfl) n v

theorem inflated_parity_idealEmbed_zero (v : X ⊗[k] N) :
    letI : Module (TrivSqZeroExt D X) N := inflatedModule D X N
    letI : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
      (fun a v => IsScalarTower.algebraMap_smul D a v)
    SquareZero.multibarAugmentedDifferential k D X N 0 (idealEmbed k D X N 0 v) = 0 := by
  let : Module (TrivSqZeroExt D X) N := inflatedModule D X N
  let : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)
  exact parity_idealEmbed_zero k D X N (fun _ v => zero_smul D v) v
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.SuffixParityFaces ===
section
namespace OAI
open CategoryTheory TensorProduct TrivSqZeroExt
open scoped TensorProduct
noncomputable section
namespace DerivedBar.ParityBridge
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]

/-- Explicit degree transport; it changes no tensor factor or action. -/
public def termCast {a b : ℕ} (h : a=b) : term k (TrivSqZeroExt D X) N a →ₗ[k] term k (TrivSqZeroExt D X) N b := by
  subst b
  exact LinearMap.id

@[simp] theorem termCast_refl (a : ℕ) (v : term k (TrivSqZeroExt D X) N a) :
    termCast k D X N (rfl : a=a) v = v := rfl

theorem termCast_tmul {a b : ℕ} (h : a=b) (h' : a+1=b+1)
    (x : (TrivSqZeroExt D X)) (v : term k (TrivSqZeroExt D X) N a) :
    termCast k D X N h' (x ⊗ₜ[k] v) = x ⊗ₜ[k] termCast k D X N h v := by
  subst b
  rfl

variable (M : Type u) [AddCommGroup M] [Module k M] [Module D M]
  [IsScalarTower k D M]

/-- Insert any D block before an arbitrary linear suffix, preserving its tensor order. -/
public def suffixEmbed (s : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N s) :
    (n : ℕ) → term k D M n →ₗ[k] term k (TrivSqZeroExt D X) N (s+n)
  | 0 => e
  | n+1 => TensorProduct.map (inlAlgHom k D X).toLinearMap (suffixEmbed s e n)

omit [Module D M] [IsScalarTower k D M] in
@[simp] theorem suffixEmbed_tmul (s n : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (d : D) (v : term k D M n) :
    suffixEmbed k D X N M s e (n+1) (d ⊗ₜ[k] v) =
      (inl d : (TrivSqZeroExt D X)) ⊗ₜ[k] suffixEmbed k D X N M s e n v := rfl

variable [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]

omit [IsScalarTower k D M] [IsScalarTower k (TrivSqZeroExt D X) N] in
theorem suffixEmbed_smul (s n : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (he : ∀ (d : D) (v : M), e (d • v) = (inl d : (TrivSqZeroExt D X)) • e v)
    (d : D) (v : term k D M n) :
    suffixEmbed k D X N M s e n (d • v) =
      (inl d : (TrivSqZeroExt D X)) • suffixEmbed k D X N M s e n v := by
  cases n with
  | zero => exact he d v
  | succ n =>
    induction v using _oai_tp_inductionOn with
    | tmul b v =>
      change (inl (d*b) : (TrivSqZeroExt D X)) ⊗ₜ[k] _ = ((inl d : (TrivSqZeroExt D X))*inl b) ⊗ₜ[k] _
      rw [inl_mul_inl]
    | add v w hv hw => simp only [smul_add, map_add, hv, hw]

/-- General D-block comparison, including the differential of an arbitrary
positive-length suffix. The second term is the totalization sign, not zero. -/
theorem parity_suffixEmbed (s n : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N (s+1))
    (he : ∀ (d : D) (v : M), e (d • v) = (inl d : (TrivSqZeroExt D X)) • e v)
    (v : term k D M (n+1)) :
    SquareZero.multibarAugmentedDifferential k D X N ((s+1)+n)
      (suffixEmbed k D X N M (s+1) e (n+1) v) =
    suffixEmbed k D X N M (s+1) e n (DerivedBar.differential k D M n v) +
      (-1 : k)^(n+1) • termCast k D X N (show s+(n+1)=(s+1)+n by omega)
        (suffixEmbed k D X N M s
          ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) (n+1) v) := by
  induction n with
  | zero =>
    induction v using _oai_tp_inductionOn with
    | tmul d v =>
      rw [suffixEmbed_tmul, SquareZero.multibarAugmentedDifferential_succ,
        SquareZero.slotParity_base, DerivedBar.differential_zero_tmul,
        suffixEmbed_tmul]
      change (inl d : (TrivSqZeroExt D X)) • e v - (inl d : (TrivSqZeroExt D X)) ⊗ₜ[k] _ = e (d • v) + (-1:k)^1 • _
      rw [he]
      simp only [pow_one, neg_one_smul, sub_eq_add_neg]
      rfl
    | add v w hv hw => simp only [map_add, hv, hw, smul_add]; abel
  | succ n ih =>
    induction v using _oai_tp_inductionOn with
    | tmul d v =>
      rw [suffixEmbed_tmul]
      change SquareZero.slotParity k D X (inl d) • suffixEmbed k D X N M (s+1) e (n+1) v -
        SquareZero.slotParity k D X (inl d) ⊗ₜ[k]
          SquareZero.multibarAugmentedDifferential k D X N (s+1+n)
            (suffixEmbed k D X N M (s+1) e (n+1) v) = _
      rw [SquareZero.slotParity_base, ih, DerivedBar.differential_succ_tmul,
        map_sub, suffixEmbed_smul k D X N M (s+1) (n+1) e he,
        suffixEmbed_tmul, suffixEmbed_tmul]
      erw [termCast_tmul k D X N (show s+(n+1)=(s+1)+n by omega)
          (show (s+(n+1))+1=((s+1)+n)+1 by omega) (inl d)
          (suffixEmbed k D X N M s ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) (n+1) v)]
      erw [TensorProduct.tmul_add, TensorProduct.tmul_smul]
      have hs : (-1 : k)^(n+1+1) = -((-1 : k)^(n+1)) := by
        rw [pow_succ, mul_neg_one]
      rw [hs]
      erw [neg_smul]
      abel
    | add v w hv hw => simp only [map_add, hv, hw, smul_add]; abel


/-- Literal X coefficient followed by any D block and any recursive suffix. -/
public def idealSuffixEmbed (s n : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N s) :
    X ⊗[k] term k D M n →ₗ[k] term k (TrivSqZeroExt D X) N ((s+n)+1) :=
  TensorProduct.map ((inrHom D X).restrictScalars k) (suffixEmbed k D X N M s e n)

omit [Module D M] [IsScalarTower k D M] [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
@[simp] theorem idealSuffixEmbed_tmul (s n : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (x : X) (v : term k D M n) :
    idealSuffixEmbed k D X N M s n e (x ⊗ₜ[k] v) =
      (inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] suffixEmbed k D X N M s e n v := rfl

omit [Module D M] [IsScalarTower k D M] [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- The original right D action supplies the first face for every suffix. -/
theorem ideal_action_suffixEmbed (s n : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (x : X) (v : term k D M (n+1)) :
    (inr x : (TrivSqZeroExt D X)) • suffixEmbed k D X N M s e (n+1) v =
      idealSuffixEmbed k D X N M s n e
        (BimoduleTensor.collapse k D X (term k D M n) (x ⊗ₜ[k] v)) := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    rw [suffixEmbed_tmul, BimoduleTensor.collapse_tmul, idealSuffixEmbed_tmul]
    change ((inr x : (TrivSqZeroExt D X)) * inl d) ⊗ₜ[k] _ = (inr (MulOpposite.op d • x) : (TrivSqZeroExt D X)) ⊗ₜ[k] _
    rw [inr_mul_inl]
  | add v w hv hw => simp only [map_add, smul_add, TensorProduct.tmul_add, hv, hw]

/-- General two-sided X-bar comparison. Both horizontal and signed suffix
faces are retained; the right D action is the bimodule's original action. -/
theorem parity_idealSuffixEmbed (s n : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N (s+1))
    (he : ∀ (d : D) (v : M), e (d • v) = (inl d : (TrivSqZeroExt D X)) • e v)
    (v : X ⊗[k] term k D M (n+1)) :
    SquareZero.multibarAugmentedDifferential k D X N (((s+1)+n)+1)
      (idealSuffixEmbed k D X N M (s+1) (n+1) e v) =
    -idealSuffixEmbed k D X N M (s+1) n e (BimoduleTensor.barDifferential k D X M n v) +
      (-1 : k)^(n+1) • termCast k D X N (show (s+(n+1))+1=((s+1)+n)+1 by omega)
        (idealSuffixEmbed k D X N M s (n+1)
          ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) v) := by
  induction v using _oai_tp_inductionOn with
  | tmul x v =>
    rw [idealSuffixEmbed_tmul, SquareZero.multibarAugmentedDifferential_succ,
      SquareZero.slotParity_ideal, parity_suffixEmbed k D X N M s n e he,
      BimoduleTensor.barDifferential_tmul, map_sub, idealSuffixEmbed_tmul,
      idealSuffixEmbed_tmul, termCast_tmul k D X N (show s+(n+1)=(s+1)+n by omega)]
    have hn : (-inr x : (TrivSqZeroExt D X)) • suffixEmbed k D X N M (s+1) e (n+1) v =
        -((inr x : (TrivSqZeroExt D X)) • suffixEmbed k D X N M (s+1) e (n+1) v) :=
      _root_.neg_smul (inr x : (TrivSqZeroExt D X)) (suffixEmbed k D X N M (s+1) e (n+1) v)
    rw [hn, ideal_action_suffixEmbed]
    erw [TensorProduct.neg_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul]
    abel
  | add v w hv hw => simp only [map_add, hv, hw, neg_add, smul_add]; abel

omit [Module D M] [IsScalarTower k D M] in
/-- At an empty D block the ideal endpoint vanishes, leaving all suffix faces. -/
theorem parity_idealSuffixEmbed_zero (s : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N (s+1))
    (he : ∀ (x : X) (v : M), (inr x : (TrivSqZeroExt D X)) • e v = 0)
    (v : X ⊗[k] M) :
    SquareZero.multibarAugmentedDifferential k D X N (s+1)
      (idealSuffixEmbed k D X N M (s+1) 0 e v) =
    idealSuffixEmbed k D X N M s 0
      ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) v := by
  induction v using _oai_tp_inductionOn with
  | tmul x v =>
    rw [idealSuffixEmbed_tmul, SquareZero.multibarAugmentedDifferential_succ,
      SquareZero.slotParity_ideal]
    change (-inr x : (TrivSqZeroExt D X)) • e v - (-inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] _ = (inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] _
    have hn : (-inr x : (TrivSqZeroExt D X)) • e v = -((inr x : (TrivSqZeroExt D X)) • e v) :=
      _root_.neg_smul (inr x : (TrivSqZeroExt D X)) (e v)
    rw [hn, he, neg_zero, TensorProduct.neg_tmul, zero_sub, neg_neg]
    rfl
  | add v w hv hw => simp only [map_add, hv, hw]
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.LeadingSuffixFaces ===
section
namespace OAI
open CategoryTheory TensorProduct TrivSqZeroExt
open scoped TensorProduct
noncomputable section
namespace DerivedBar.ParityBridge
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]

variable (M : Type u) [AddCommGroup M] [Module k M] [Module D M]
  [IsScalarTower k D M]
variable [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]

/-- Retain the exterior D coefficient while inserting an arbitrary suffix. -/
public def outerSuffixEmbed (s n : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N s) :
    D ⊗[k] term k D M n →ₗ[D] D ⊗[k] term k (TrivSqZeroExt D X) N (s+n) :=
  AlgebraTensorModule.lTensor D D (suffixEmbed k D X N M s e n)

omit [Module D M] [IsScalarTower k D M] [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
@[simp] theorem outerSuffixEmbed_tmul (s n : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (d : D) (v : term k D M n) :
    outerSuffixEmbed k D X N M s n e (d ⊗ₜ[k] v) =
      d ⊗ₜ[k] suffixEmbed k D X N M s e n v := rfl

omit [Module D M] [IsScalarTower k D M] [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- The projected leading face is exactly the original D multiplication. -/
theorem coefficient_suffixEmbed (s n : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (v : term k D M (n+1)) :
    FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N (s+n))
      (suffixEmbed k D X N M s e (n+1) v) = outerSuffixEmbed k D X N M s n e v := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    rw [suffixEmbed_tmul, FreeBaseChange.coefficient_tmul]
    rfl
  | add v w hv hw => simp only [map_add, hv, hw]

/-- Exterior D comparison with the genuine free-bar differential and all later
suffix faces. Negating the suffix differential gives the total sign (-1)^i. -/
theorem parity_outerSuffixEmbed (s n : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N (s+1))
    (he : ∀ (d : D) (v : M), e (d • v) = (inl d : (TrivSqZeroExt D X)) • e v)
    (v : D ⊗[k] term k D M (n+1)) :
    SquareZero.multibarTwoSidedDifferential k D X N ((s+1)+n)
      (outerSuffixEmbed k D X N M (s+1) (n+1) e v) =
    outerSuffixEmbed k D X N M (s+1) n e (DerivedBar.differential k D M (n+1) v) +
      (-1 : k)^n • AlgebraTensorModule.lTensor D D
        (termCast k D X N (show s+(n+1)=(s+1)+n by omega))
        (outerSuffixEmbed k D X N M s (n+1)
          ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) v) := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    rw [outerSuffixEmbed_tmul, SquareZero.multibarTwoSidedDifferential_tmul,
      coefficient_suffixEmbed, parity_suffixEmbed k D X N M s n e he,
      DerivedBar.differential_succ_tmul, map_sub, map_smul, outerSuffixEmbed_tmul,
      outerSuffixEmbed_tmul, AlgebraTensorModule.lTensor_tmul]
    erw [TensorProduct.tmul_add, TensorProduct.tmul_smul]
    have hs : (-1 : k)^(n+1) = -((-1 : k)^n) := by rw [pow_succ, mul_neg_one]
    rw [hs]
    have hn : (-((-1 : k)^n)) •
        (d ⊗ₜ[k] termCast k D X N (show s+(n+1)=(s+1)+n by omega)
          (suffixEmbed k D X N M s ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) (n+1) v)) =
        -(((-1 : k)^n) • (d ⊗ₜ[k] termCast k D X N (show s+(n+1)=(s+1)+n by omega)
          (suffixEmbed k D X N M s ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) (n+1) v))) :=
      _root_.neg_smul ((-1:k)^n)
        (d ⊗ₜ[k] termCast k D X N (show s+(n+1)=(s+1)+n by omega)
          (suffixEmbed k D X N M s ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) (n+1) v))
    rw [hn]
    abel
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]; abel

omit [Module D M] [IsScalarTower k D M] in
/-- At a zero-length leading D block the projected X endpoint is zero. -/
theorem parity_outerSuffixEmbed_zero (s : ℕ) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N (s+1))
    (he : ∀ v, FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N s) (e v) = 0)
    (v : D ⊗[k] M) :
    SquareZero.multibarTwoSidedDifferential k D X N s
      (outerSuffixEmbed k D X N M (s+1) 0 e v) =
    -outerSuffixEmbed k D X N M s 0
      ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) v := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    rw [outerSuffixEmbed_tmul, SquareZero.multibarTwoSidedDifferential_tmul]
    change d • FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N s) (e v) -
      d ⊗ₜ[k] SquareZero.multibarAugmentedDifferential k D X N s (e v) = _
    rw [he, smul_zero, zero_sub]
    rfl
  | add v w hv hw => simp only [map_add, hv, hw, neg_add]
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.SuffixNaturality ===
section
namespace OAI
open CategoryTheory TensorProduct TrivSqZeroExt
open scoped TensorProduct
noncomputable section
namespace DerivedBar.ParityBridge
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]

variable (M : Type u) [AddCommGroup M] [Module k M] [Module D M]
  [IsScalarTower k D M]
variable [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]

variable (W : Type u) [AddCommGroup W] [Module k W] [Module D W] [IsScalarTower k D W]

omit [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- Inserting D slots commutes with every actual vertical map of suffix modules. -/
theorem suffixEmbed_termMap (s n : ℕ) (e : W →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (f : M →ₗ[D] W) (v : term k D M n) :
    suffixEmbed k D X N W s e n (termMap k D M W f n v) =
    suffixEmbed k D X N M s (e.comp (f.restrictScalars k)) n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    induction v using _oai_tp_inductionOn with
    | tmul d v =>
      rw [termMap_tmul, suffixEmbed_tmul, suffixEmbed_tmul, ih]
    | add v w hv hw => simp only [map_add, hv, hw]

omit [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- X coefficients commute with the same vertical suffix maps. -/
theorem idealSuffixEmbed_termMap (s n : ℕ) (e : W →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (f : M →ₗ[D] W) (v : X ⊗[k] term k D M n) :
    idealSuffixEmbed k D X N W s n e
      (AlgebraTensorModule.lTensor D X ((termMap k D M W f n).restrictScalars k) v) =
    idealSuffixEmbed k D X N M s n (e.comp (f.restrictScalars k)) v := by
  induction v using _oai_tp_inductionOn with
  | tmul x v =>
    rw [AlgebraTensorModule.lTensor_tmul, idealSuffixEmbed_tmul, idealSuffixEmbed_tmul]
    change (inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] suffixEmbed k D X N W s e n (termMap k D M W f n v) = _
    rw [suffixEmbed_termMap]
  | add v w hv hw => simp only [map_add, hv, hw]

omit [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- Exterior D coefficients commute with all vertical suffix maps. -/
theorem outerSuffixEmbed_termMap (s n : ℕ) (e : W →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (f : M →ₗ[D] W) (v : D ⊗[k] term k D M n) :
    outerSuffixEmbed k D X N W s n e (termMap k D M W f (n+1) v) =
    outerSuffixEmbed k D X N M s n (e.comp (f.restrictScalars k)) v := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    rw [termMap_tmul, outerSuffixEmbed_tmul, outerSuffixEmbed_tmul, suffixEmbed_termMap]
  | add v w hv hw => simp only [map_add, hv, hw]

omit [Module D M] [IsScalarTower k D M] [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- The prefix construction is additive in the whole suffix map. -/
theorem suffixEmbed_add_map (s n : ℕ) (e f : M →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (v : term k D M n) :
    suffixEmbed k D X N M s (e+f) n v =
      suffixEmbed k D X N M s e n v + suffixEmbed k D X N M s f n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    induction v using _oai_tp_inductionOn with
    | tmul d v =>
      rw [suffixEmbed_tmul, suffixEmbed_tmul, suffixEmbed_tmul, ih, TensorProduct.tmul_add]
    | add v w hv hw => simp only [map_add, hv, hw]; abel

omit [Module D M] [IsScalarTower k D M] [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- Scalar totalization signs pass through the unchanged tensor prefix. -/
theorem suffixEmbed_smul_map (s n : ℕ) (a : k) (e : M →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (v : term k D M n) :
    suffixEmbed k D X N M s (a • e) n v = a • suffixEmbed k D X N M s e n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    induction v using _oai_tp_inductionOn with
    | tmul d v =>
      rw [suffixEmbed_tmul, suffixEmbed_tmul, ih]
      exact TensorProduct.tmul_smul _ _ _
    | add v w hv hw => simp only [map_add, hv, hw, smul_add]

/-- A genuine linear operation on suffix maps, so finite sums distribute exactly. -/
public def suffixEmbedLinear (s n : ℕ) :
    (M →ₗ[k] term k (TrivSqZeroExt D X) N s) →ₗ[k] (term k D M n →ₗ[k] term k (TrivSqZeroExt D X) N (s+n)) where
  toFun e := suffixEmbed k D X N M s e n
  map_add' e f := by
    ext v
    exact suffixEmbed_add_map k D X N M s n e f v
  map_smul' a e := by
    ext v
    exact suffixEmbed_smul_map k D X N M s n a e v

omit [Module D M] [IsScalarTower k D M] [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- The actual finite-sum distribution needed for an arbitrary recursive suffix differential. -/
theorem suffixEmbed_sum {I : Type*} (S : Finset I) (s n : ℕ)
    (e : I → M →ₗ[k] term k (TrivSqZeroExt D X) N s) (v : term k D M n) :
    suffixEmbed k D X N M s (∑ i ∈ S, e i) n v =
      ∑ i ∈ S, suffixEmbed k D X N M s (e i) n v := by
  change suffixEmbedLinear k D X N M s n (∑ i ∈ S, e i) v = _
  rw [map_sum, LinearMap.sum_apply]
  rfl

/-- Mathlib's unit-valued totalization sign is exactly the field-valued sign. -/
theorem totalSign_smul (n : ℕ) (v : M) :
    ((-1 : ℤˣ)^n) • v = (-1 : k)^n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : (-1 : ℤˣ) • v = -v := by
      change (-1 : ℤ) • v = -v
      exact neg_one_zsmul v
    simpa only [pow_succ, mul_smul, hu, neg_one_smul, smul_neg] using congrArg Neg.neg ih
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.BarCoordinateNaturality ===
section
namespace OAI
open CategoryTheory TensorProduct
open scoped TensorProduct
noncomputable section
namespace DerivedBar.Multibar
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
variable (V W : Type u) [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]
  [AddCommGroup W] [Module k W] [Module D W] [IsScalarTower k D W]

/-- The categorical free-bar differential is the supplied-scalars literal one. -/
theorem freeBarObjIso_d (n : ℕ) :
    ((barFunctor k D).obj (ModuleCat.of D V)).d (n+1) n ≫
      (freeBarObjIso k D V n).hom =
    (freeBarObjIso k D V (n+1)).hom ≫
      ModuleCat.ofHom (DerivedBar.differential k D V (n+1)) := by
  have h := BimoduleTensor.scalarModule_eq k D V
  cases h
  simp only [barFunctor, complex, ChainComplex.of_d]
  rfl

/-- The X-bar differential retains the original noncommutative bimodule actions. -/
theorem twoSidedBarObjIso_d (n : ℕ) :
    ((BimoduleTensor.twoSidedBarFunctor k D X).obj (ModuleCat.of D V)).d (n+1) n ≫
      (twoSidedBarObjIso k D X V n).hom =
    (twoSidedBarObjIso k D X V (n+1)).hom ≫
      ModuleCat.ofHom (BimoduleTensor.barDifferential k D X V n) := by
  have h := BimoduleTensor.scalarModule_eq k D V
  cases h
  simp only [BimoduleTensor.twoSidedBarFunctor, BimoduleTensor.barComplex, ChainComplex.of_d]
  rfl

/-- Scalar coherence is natural for every D-linear map of input modules. -/
theorem freeBarObjIso_map (f : V →ₗ[D] W) (n : ℕ) :
    ((barFunctor k D).map (ModuleCat.ofHom f)).f n ≫ (freeBarObjIso k D W n).hom =
    (freeBarObjIso k D V n).hom ≫ ModuleCat.ofHom (termMap k D V W f (n+1)) := by
  have hv := BimoduleTensor.scalarModule_eq k D V
  have hw := BimoduleTensor.scalarModule_eq k D W
  cases hv
  cases hw
  rfl

/-- All vertical maps of the categorical X bar become literal tensor maps. -/
theorem twoSidedBarObjIso_map (f : V →ₗ[D] W) (n : ℕ) :
    ((BimoduleTensor.twoSidedBarFunctor k D X).map (ModuleCat.ofHom f)).f n ≫
      (twoSidedBarObjIso k D X W n).hom =
    (twoSidedBarObjIso k D X V n).hom ≫ ModuleCat.ofHom
      (AlgebraTensorModule.lTensor D X ((termMap k D V W f n).restrictScalars k)) := by
  have hv := BimoduleTensor.scalarModule_eq k D V
  have hw := BimoduleTensor.scalarModule_eq k D W
  cases hv
  cases hw
  rfl
end DerivedBar.Multibar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.RecursiveSuffixEmbedding ===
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
local instance (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance (r n : ℕ) : DecidableEq (RecursiveTotal.Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)

/-- Prefix one original categorical X bar to a linear suffix map. -/
public def barSuffix (V : ModuleCat.{u} D) (s i : ℕ)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N s) :
    (((BimoduleTensor.twoSidedBarFunctor k D X)).obj V).X i →ₗ[k] term k (TrivSqZeroExt D X) N ((s+i)+1) :=
  (idealSuffixEmbed k D X N V s i e).comp
    ((Multibar.twoSidedBarObjIso k D X V i).hom.hom.restrictScalars k)

/-- The prefix keeps the original left D action. -/
theorem barSuffix_smul (V : ModuleCat.{u} D) (s i : ℕ)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N s) (d : D) (v : (((BimoduleTensor.twoSidedBarFunctor k D X)).obj V).X i) :
    letI : Module (TrivSqZeroExt D X) N := inflatedModule D X N
    barSuffix k D X N V s i e (d • v) =
      (inl d : (TrivSqZeroExt D X)) • barSuffix k D X N V s i e v := by
  let : Module (TrivSqZeroExt D X) N := inflatedModule D X N
  unfold barSuffix
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul]
  generalize (Multibar.twoSidedBarObjIso k D X V i).hom.hom v = w
  induction w using _oai_tp_inductionOn with
  | tmul x w =>
    change (inr (d • x) : (TrivSqZeroExt D X)) ⊗ₜ[k] _ = ((inl d : (TrivSqZeroExt D X)) * inr x) ⊗ₜ[k] _
    rw [inl_mul_inr]
  | add v w hv hw => simp only [map_add, smul_add, hv, hw]

theorem barSuffix_ideal_zero (V : ModuleCat.{u} D) (s i : ℕ)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N s) (x : X) (v : (((BimoduleTensor.twoSidedBarFunctor k D X)).obj V).X i) :
    letI : Module (TrivSqZeroExt D X) N := inflatedModule D X N
    (inr x : (TrivSqZeroExt D X)) • barSuffix k D X N V s i e v = 0 := by
  let : Module (TrivSqZeroExt D X) N := inflatedModule D X N
  unfold barSuffix
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  generalize (Multibar.twoSidedBarObjIso k D X V i).hom.hom v = w
  induction w using _oai_tp_inductionOn with
  | tmul y w =>
    change ((inr x : (TrivSqZeroExt D X)) * inr y) ⊗ₜ[k] _ = 0
    rw [inr_mul_inr, TensorProduct.zero_tmul]
  | add v w hv hw => simp only [map_add, smul_add, hv, hw, add_zero]

/-- Naturality uses the original bar functor, including its supplied scalar coherence. -/
theorem barSuffix_map (V W : ModuleCat.{u} D) (s i : ℕ)
    (e : W →ₗ[k] term k (TrivSqZeroExt D X) N s) (f : V ⟶ W) (v : (((BimoduleTensor.twoSidedBarFunctor k D X)).obj V).X i) :
    barSuffix k D X N W s i e (((((BimoduleTensor.twoSidedBarFunctor k D X)).map f).f i).hom v) =
      barSuffix k D X N V s i (e.comp (f.hom.restrictScalars k)) v := by
  have h := congrArg (fun g => g.hom v)
    (Multibar.twoSidedBarObjIso_map k D X V W f.hom i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h
  unfold barSuffix
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  erw [h]
  let : Module (TrivSqZeroExt D X) N := inflatedModule D X N
  let : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)
  exact idealSuffixEmbed_termMap k D X N V W s i e f.hom _

/-- Literal recursive suffix embedding on every summand, including zero input degrees. -/
public def innerEmbedding : (r n : ℕ) →
    RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n →ₗ[k] term k (TrivSqZeroExt D X) N (r+n)
  | 0, 0 => DirectSum.toModule k _ _ (fun _ => LinearMap.id)
  | 0, n+1 => 0
  | r+1, n => DirectSum.toModule k _ _ (fun t =>
      (termCast k D X N (show ((r+t.1.val.2)+t.1.val.1)+1=(r+1)+n by
        have h := t.1.property; omega)).comp
      (barSuffix k D X N (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r t.1.val.2 t.2)
        (r+t.1.val.2) t.1.val.1
        ((innerEmbedding r t.1.val.2).comp
          ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r t.1.val.2 t.2).hom.restrictScalars k))))

theorem toModule_of_scalar {I : Type} [DecidableEq I]
    (V : I → Type u) [∀ t, AddCommGroup (V t)] [∀ t, Module k (V t)]
    (W : Type u) [AddCommGroup W] [Module k W]
    (f : ∀ t, V t →ₗ[k] W) (t : I) (v : V t) :
    DirectSum.toModule k I W f (DirectSum.of V t v) = f t v :=
  DirectSum.toModule_lof (M := V) (N := W) (φ := f) k t v

@[simp] theorem innerEmbedding_lof_succ (r n i q : ℕ) (h : i+q=n)
    (t : RecursiveTotal.Index r q) (v : RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,h⟩,t⟩) :
    innerEmbedding k D X N (r+1) n
      ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,h⟩,t⟩).hom v) =
    termCast k D X N (show ((r+q)+i)+1=(r+1)+n by omega)
      (barSuffix k D X N (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t) (r+q) i
        ((innerEmbedding k D X N r q).comp
          ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t).hom.restrictScalars k)) v) := by
  simp only [innerEmbedding, RecursiveTotal.lof, ModuleCat.hom_ofHom]
  erw [DirectSum.lof_eq_of, toModule_of_scalar]
  rfl

theorem termCast_smul {a b : ℕ} (h : a=b) (d : (TrivSqZeroExt D X)) (v : term k (TrivSqZeroExt D X) N a) :
    letI : Module (TrivSqZeroExt D X) N := inflatedModule D X N
    termCast k D X N h (d • v) = d • termCast k D X N h v := by
  subst b
  rfl

/-- The complete finite-sum suffix map has its original D action. -/
theorem innerEmbedding_smul (r n : ℕ) (d : D) (v : RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n) :
    letI : Module (TrivSqZeroExt D X) N := inflatedModule D X N
    innerEmbedding k D X N r n (d • v) =
      (inl d : (TrivSqZeroExt D X)) • innerEmbedding k D X N r n v := by
  let : Module (TrivSqZeroExt D X) N := inflatedModule D X N
  induction v using DirectSum.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add v w hv hw => simp only [smul_add, map_add, hv, hw]
  | of t v =>
    change innerEmbedding k D X N r n
      (d • (RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t).hom v) =
        (inl d : (TrivSqZeroExt D X)) • innerEmbedding k D X N r n ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t).hom v)
    rw [← map_smul]
    cases r with
    | zero =>
      cases n with
      | zero =>
        simp only [innerEmbedding, RecursiveTotal.lof, ModuleCat.hom_ofHom,
          DirectSum.lof_eq_of]
        erw [toModule_of_scalar, toModule_of_scalar]
        rfl
      | succ n => simp only [innerEmbedding, LinearMap.zero_apply, smul_zero]
    | succ r =>
      rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
      erw [innerEmbedding_lof_succ, innerEmbedding_lof_succ, barSuffix_smul,
        termCast_smul]

/-- Every recursive X-leading sum is killed by the square-zero ideal;
the r=0 degree-zero input is killed by the specified inflation. -/
theorem innerEmbedding_ideal_zero (r n : ℕ) (x : X) (v : RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n) :
    letI : Module (TrivSqZeroExt D X) N := inflatedModule D X N
    (inr x : (TrivSqZeroExt D X)) • innerEmbedding k D X N r n v = 0 := by
  let : Module (TrivSqZeroExt D X) N := inflatedModule D X N
  induction v using DirectSum.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add v w hv hw => simp only [map_add, smul_add, hv, hw, add_zero]
  | of t v =>
    change (inr x : (TrivSqZeroExt D X)) • innerEmbedding k D X N r n
      ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t).hom v) = 0
    cases r with
    | zero =>
      cases n with
      | zero => exact zero_smul D _
      | succ n => simp only [innerEmbedding, LinearMap.zero_apply, smul_zero]
    | succ r =>
      rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
      erw [innerEmbedding_lof_succ, ← termCast_smul, barSuffix_ideal_zero, map_zero]
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.RecursiveSuffixFaces ===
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
local instance (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance (r n : ℕ) : DecidableEq (RecursiveTotal.Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

/-- The original augmented parity operator commutes with degree transport. -/
theorem parity_termCast {a b : ℕ} (h : a=b) (h' : a+1=b+1)
    (v : term k (TrivSqZeroExt D X) N (a+1)) :
    SquareZero.multibarAugmentedDifferential k D X N b (termCast k D X N h' v) =
      termCast k D X N h (SquareZero.multibarAugmentedDifferential k D X N a v) := by
  subst b
  rfl

/-- Positive-block face comparison for the actual categorical bar functor. -/
theorem parity_barSuffix (V : ModuleCat.{u} D) (s i : ℕ)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N (s+1))
    (he : ∀ (d : D) (v : V), e (d • v) = (inl d : (TrivSqZeroExt D X)) • e v)
    (v : (((BimoduleTensor.twoSidedBarFunctor k D X)).obj V).X (i+1)) :
    SquareZero.multibarAugmentedDifferential k D X N (((s+1)+i)+1)
      (barSuffix k D X N V (s+1) (i+1) e v) =
    -barSuffix k D X N V (s+1) i e (((((BimoduleTensor.twoSidedBarFunctor k D X)).obj V).d (i+1) i).hom v) +
      (-1:k)^(i+1) • termCast k D X N (show (s+(i+1))+1=((s+1)+i)+1 by omega)
        (barSuffix k D X N V s (i+1)
          ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) v) := by
  have h := congrArg (fun g => g.hom v) (Multibar.twoSidedBarObjIso_d k D X V i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h
  unfold barSuffix
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  erw [h]
  exact parity_idealSuffixEmbed k D X N V s i e he _

/-- Empty blocks retain the suffix face with no extra sign. -/
theorem parity_barSuffix_zero (V : ModuleCat.{u} D) (s : ℕ)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N (s+1))
    (he : ∀ (x : X) (v : V), (inr x : (TrivSqZeroExt D X)) • e v = 0)
    (v : (((BimoduleTensor.twoSidedBarFunctor k D X)).obj V).X 0) :
    SquareZero.multibarAugmentedDifferential k D X N (s+1)
      (barSuffix k D X N V (s+1) 0 e v) =
    barSuffix k D X N V s 0
      ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) v :=
  parity_idealSuffixEmbed_zero k D X N V s e he _

/-- A terminal empty block has zero face by the actual inflation of N. -/
theorem parity_barSuffix_endpoint (V : ModuleCat.{u} D)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N 0) (v : (((BimoduleTensor.twoSidedBarFunctor k D X)).obj V).X 0) :
    SquareZero.multibarAugmentedDifferential k D X N 0
      (barSuffix k D X N V 0 0 e v) = 0 := by
  unfold barSuffix
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  generalize (Multibar.twoSidedBarObjIso k D X V 0).hom.hom v = w
  induction w using _oai_tp_inductionOn with
  | tmul x w =>
    exact SquareZero.multibarAugmented_ideal_endpoint k D X N
      (fun _ v => zero_smul D v) x (e w)
  | add v w hv hw => simp only [map_add, hv, hw, add_zero]

/-- Prefix insertion is linear in the complete suffix map. -/
theorem barSuffix_neg (V : ModuleCat.{u} D) (s i : ℕ)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N s) :
    barSuffix k D X N V s i (-e) = -barSuffix k D X N V s i e := by
  ext v
  unfold barSuffix
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  generalize (Multibar.twoSidedBarObjIso k D X V i).hom.hom v = w
  induction w using _oai_tp_inductionOn with
  | tmul x w =>
    change (inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] suffixEmbed k D X N V s (-e) i w =
      -((inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] suffixEmbed k D X N V s e i w)
    rw [← neg_one_smul k e, suffixEmbed_smul_map, neg_one_smul, TensorProduct.tmul_neg]
  | add v w hv hw => simp only [map_add, neg_add, hv, hw]

theorem barSuffix_zero (V : ModuleCat.{u} D) (s i : ℕ) :
    barSuffix k D X N V s i 0 = 0 := by
  ext v
  unfold barSuffix
  simp only [LinearMap.zero_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  generalize (Multibar.twoSidedBarObjIso k D X V i).hom.hom v = w
  induction w using _oai_tp_inductionOn with
  | tmul x w =>
    change (inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] suffixEmbed k D X N V s 0 i w = 0
    have hz := suffixEmbed_smul_map k D X N V s i (0:k) (0 : V →ₗ[k] term k (TrivSqZeroExt D X) N s) w
    simp only [zero_smul] at hz
    rw [hz, TensorProduct.tmul_zero]
  | add v w hv hw => simp only [map_add, hv, hw, add_zero]

/-- Prefix insertion commutes with exact degree casts on a suffix. -/
theorem barSuffix_termCast (V : ModuleCat.{u} D) {a b : ℕ} (h : a=b) (i : ℕ)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N a) (v : (((BimoduleTensor.twoSidedBarFunctor k D X)).obj V).X i) :
    barSuffix k D X N V b i ((termCast k D X N h).comp e) v =
      termCast k D X N (show (a+i)+1=(b+i)+1 by omega)
        (barSuffix k D X N V a i e v) := by
  subst b
  rfl

theorem suffixEmbed_id (i : ℕ) (v : term k D N i) :
    suffixEmbed k D X N N 0 LinearMap.id i v =
      termCast k D X N (Nat.zero_add i).symm (baseEmbed k D X N i v) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    induction v using _oai_tp_inductionOn with
    | tmul d v =>
      rw [suffixEmbed_tmul, baseEmbed_tmul, ih]
      exact (termCast_tmul k D X N (Nat.zero_add i).symm
        (show i+1=(0+i)+1 by omega) (inl d) (baseEmbed k D X N i v)).symm
    | add v w hv hw => simp only [map_add, hv, hw]

theorem idealSuffixEmbed_id (i : ℕ) (v : X ⊗[k] term k D N i) :
    idealSuffixEmbed k D X N N 0 i LinearMap.id v =
      termCast k D X N (show i+1=(0+i)+1 by omega) (idealEmbed k D X N i v) := by
  induction v using _oai_tp_inductionOn with
  | tmul x v =>
    rw [idealSuffixEmbed_tmul, idealEmbed_tmul,
      termCast_tmul k D X N (Nat.zero_add i).symm, suffixEmbed_id]
  | add v w hv hw => simp only [map_add, hv, hw]

/-- The degree-zero input embedding is the identity on its sole summand. -/
theorem innerEmbedding_zero_lof (t : RecursiveTotal.Index 0 0) :
    (innerEmbedding k D X N 0 0).comp
      ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) 0 0 t).hom.restrictScalars k) = LinearMap.id := by
  ext v
  simp only [innerEmbedding, RecursiveTotal.lof, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, DirectSum.lof_eq_of]
  erw [toModule_of_scalar]

/-- The terminal positive X bar has exactly minus its original bar differential. -/
theorem parity_barSuffix_terminal (i : ℕ) (v : (((BimoduleTensor.twoSidedBarFunctor k D X)).obj N).X (i+1)) :
    SquareZero.multibarAugmentedDifferential k D X N ((0+i)+1)
      (barSuffix k D X N N 0 (i+1) LinearMap.id v) =
    -barSuffix k D X N N 0 i LinearMap.id
      (((((BimoduleTensor.twoSidedBarFunctor k D X)).obj N).d (i+1) i).hom v) := by
  have h := congrArg (fun g => g.hom v) (Multibar.twoSidedBarObjIso_d k D X N i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h
  unfold barSuffix
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  erw [h]
  rw [idealSuffixEmbed_id, idealSuffixEmbed_id]
  erw [parity_termCast k D X N (show i+1=(0+i)+1 by omega)
    (show (i+1)+1=((0+i)+1)+1 by omega)]
  rw [inflated_parity_idealEmbed, map_neg]

/-- The augmented bottom face vanishes at every recursive depth. -/
theorem innerEmbedding_bottom (r : ℕ) (v : RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) 0) :
    SquareZero.multibarAugmentedDifferential k D X N r
      (termCast k D X N (show (r+1)+0=r+1 by omega)
        (innerEmbedding k D X N (r+1) 0 v)) = 0 := by
  induction r with
  | zero =>
    induction v using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add v w hv hw => simp only [map_add, hv, hw, add_zero]
    | of t v =>
      rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
      have hi : i=0 := by omega
      have hq : q=0 := by omega
      subst i; subst q
      change SquareZero.multibarAugmentedDifferential k D X N 0
        (innerEmbedding k D X N 1 0 ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) 1 0 _).hom v)) = 0
      rw [innerEmbedding_lof_succ]
      exact parity_barSuffix_endpoint k D X N _ _ v
  | succ r ih =>
    induction v using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add v w hv hw => simp only [map_add, hv, hw, add_zero]
    | of t v =>
      rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
      have hi : i=0 := by omega
      have hq : q=0 := by omega
      subst i; subst q
      change SquareZero.multibarAugmentedDifferential k D X N (r+1)
        (innerEmbedding k D X N (r+1+1) 0 ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1+1) 0 _).hom v)) = 0
      rw [innerEmbedding_lof_succ]
      change SquareZero.multibarAugmentedDifferential k D X N (r+1)
        (barSuffix k D X N _ (r+1) 0 _ v) = 0
      erw [parity_barSuffix_zero k D X N _ r _
        (fun x w => innerEmbedding_ideal_zero k D X N (r+1) 0 x
          ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) 0 t).hom w))]
      have hz : (SquareZero.multibarAugmentedDifferential k D X N r).comp
          ((innerEmbedding k D X N (r+1) 0).comp
            ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) 0 t).hom.restrictScalars k)) = 0 := by
        ext w
        exact ih _
      rw [hz]
      rw [barSuffix_zero]
      rfl
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.RecursiveSuffixSums ===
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
local instance recursiveSuffixSumsScalarModule (V : ModuleCat.{u} D) : Module k V :=
  BimoduleTensor.scalarModule k D V
local instance recursiveSuffixSumsScalarTower (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance recursiveSuffixSumsIndexDecidableEq (r n : ℕ) :
    DecidableEq (RecursiveTotal.Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)

/-- Finite coproduct extensionality also holds for k-linear maps out of a D bar. -/
theorem sum_hom_ext_scalar {I : Type} [Finite I] [DecidableEq I]
    (V : I → ModuleCat.{u} D) (G : ModuleCat.{u} D ⥤ ModuleCat.{u} D) [G.Additive]
    (W : ModuleCat.{u} k)
    {f g : G.obj (ModuleCat.of D (⨁ t, V t)) →ₗ[k] W}
    (h : ∀ t, f.comp ((G.map (ModuleCat.ofHom (DirectSum.lof D I (fun t => V t) t))).hom.restrictScalars k) =
      g.comp ((G.map (ModuleCat.ofHom (DirectSum.lof D I (fun t => V t) t))).hom.restrictScalars k)) :
    f=g := by
  let : Fintype I := Fintype.ofFinite I
  let R := ModuleCat.restrictScalars (algebraMap k D)
  have he : (ModuleCat.ofHom f : R.obj (G.obj (ModuleCat.of D (⨁ t, V t))) ⟶ W) =
      ModuleCat.ofHom g := by
    apply (isColimitOfPreserves (G ⋙ R) (ModuleCat.coproductCoconeIsColimit V)).hom_ext
    rintro ⟨t⟩
    exact ModuleCat.hom_ext (h t)
  exact congrArg ModuleCat.Hom.hom he

/-- Suffix insertion commutes with the actual finite-sum distribution map
appearing in the independently defined vertical differential. -/
theorem innerEmbedding_sumDesc (r n i q : ℕ) (h : i+q=n)
    (v : (RecursiveTotal.degreeFunctor (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) r i).obj (RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q)) :
    innerEmbedding k D X N (r+1) n
      ((RecursiveTotal.sumDesc (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q)
        (RecursiveTotal.degreeFunctor (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) r i)
        (fun t => RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,h⟩,t⟩)).hom v) =
    termCast k D X N (show ((r+q)+i)+1=(r+1)+n by omega)
      (barSuffix k D X N (RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q) (r+q) i
        (innerEmbedding k D X N r q) v) := by
  let C := termCast k D X N (show ((r+q)+i)+1=(r+1)+n by omega)
  let S := RecursiveTotal.sumDesc (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q)
    (RecursiveTotal.degreeFunctor (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) r i)
    (fun t => RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,h⟩,t⟩)
  have he : (innerEmbedding k D X N (r+1) n).comp (S.hom.restrictScalars k) =
      C.comp (barSuffix k D X N (RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q) (r+q) i
        (innerEmbedding k D X N r q)) := by
    apply sum_hom_ext_scalar k D (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q)
      (RecursiveTotal.degreeFunctor (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) r i) (term k (TrivSqZeroExt D X) N ((r+1)+n))
    intro t
    ext w
    have hs := congrArg (fun f => f.hom w)
      (RecursiveTotal.lof_sumDesc (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q)
        (RecursiveTotal.degreeFunctor (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) r i)
        (fun t => RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,h⟩,t⟩) t)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hs
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    change innerEmbedding k D X N (r+1) n (S.hom _) = C _
    erw [hs]
    erw [innerEmbedding_lof_succ k D X N r n i q h t w]
    change C _ = C (barSuffix k D X N (RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q) (r+q) i
      (innerEmbedding k D X N r q) (((((BimoduleTensor.twoSidedBarFunctor k D X)).map (RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t)).f i).hom w))
    erw [barSuffix_map]
  exact congrArg (fun f => f v) he
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.RecursiveSuffixDifferential ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance recursiveSuffixDifferentialScalarModule (V : ModuleCat.{u} D) : Module k V :=
  BimoduleTensor.scalarModule k D V
local instance recursiveSuffixDifferentialScalarTower (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance recursiveSuffixDifferentialIndexDecidableEq (r n : ℕ) :
    DecidableEq (RecursiveTotal.Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)
local instance recursiveSuffixDifferentialInflatedModule : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance recursiveSuffixDifferentialInflatedScalarTower : IsScalarTower k (TrivSqZeroExt D X) N :=
  IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

/-- The actual horizontal differential followed by the complete suffix embedding. -/
theorem innerEmbedding_horizontal (r n i q : ℕ) (h : (i+1)+q=n+1)
    (t : RecursiveTotal.Index r q)
    (v : (RecursiveTotal.degreeFunctor (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) r (i+1)).obj (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t)) :
    innerEmbedding k D X N (r+1) n
      ((RecursiveTotal.horizontal (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n (i+1) q h t).hom v) =
    termCast k D X N (show ((r+q)+i)+1=(r+1)+n by omega)
      (barSuffix k D X N (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t) (r+q) i
        ((innerEmbedding k D X N r q).comp
          ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t).hom.restrictScalars k))
        (((((BimoduleTensor.twoSidedBarFunctor k D X)).obj (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t)).d (i+1) i).hom v)) := by
  simp only [RecursiveTotal.horizontal]
  exact innerEmbedding_lof_succ k D X N r n i q (by omega) t _

/-- The actual signed vertical face is computed after distribution over the
whole inner sum, rather than on an assumed single supported output summand. -/
theorem innerEmbedding_vertical (r n i q : ℕ) (h : i+(q+1)=n+1)
    (t : RecursiveTotal.Index r (q+1))
    (d : ∀ q, RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) ⟶ RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q)
    (v : (RecursiveTotal.degreeFunctor (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) r i).obj (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t)) :
    innerEmbedding k D X N (r+1) n
      ((RecursiveTotal.vertical (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n i (q+1) h t d).hom v) =
    (-1:k)^i • termCast k D X N (show ((r+q)+i)+1=(r+1)+n by omega)
      (barSuffix k D X N (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t) (r+q) i
        ((innerEmbedding k D X N r q).comp
          ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t ≫ d q).hom.restrictScalars k)) v) := by
  change innerEmbedding k D X N (r+1) n
    (((-1:ℤˣ)^i) •
      ((RecursiveTotal.sumDesc (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q)
        (RecursiveTotal.degreeFunctor (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) r i)
        (fun s => RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,by omega⟩,s⟩)).hom
          (((RecursiveTotal.degreeFunctor (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) r i).map
            (RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t ≫ d q)).hom v))) = _
  rw [totalSign_smul k (RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n), map_smul,
    innerEmbedding_sumDesc]
  change (-1:k)^i • termCast k D X N _
    (barSuffix k D X N (RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q) (r+q) i
      (innerEmbedding k D X N r q)
      (((((BimoduleTensor.twoSidedBarFunctor k D X)).map (RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t ≫ d q)).f i).hom v)) = _
  erw [barSuffix_map]

/-- Evaluation of the independently recursive differential on one input summand. -/
theorem innerEmbedding_differential_lof (r n i q : ℕ) (h : i+q=n+1)
    (t : RecursiveTotal.Index r q)
    (v : RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) (n+1) ⟨⟨⟨i,q⟩,h⟩,t⟩) :
    innerEmbedding k D X N (r+1) n
      ((RecursiveTotal.differential (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n).hom
        ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) (n+1) ⟨⟨⟨i,q⟩,h⟩,t⟩).hom v)) =
    innerEmbedding k D X N (r+1) n
      ((RecursiveTotal.horizontal (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n i q h t).hom v) +
    innerEmbedding k D X N (r+1) n
      ((RecursiveTotal.vertical (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n i q h t (RecursiveTotal.differential (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r)).hom v) := by
  have he := congrArg (fun f => f.hom v)
    (RecursiveTotal.lof_differential_succ (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n i q h t)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at he
  erw [ModuleCat.hom_add, LinearMap.add_apply] at he
  erw [he, map_add]
  rfl

/-- Degree transports compose by equality elimination alone. -/
theorem termCast_trans {a b c : ℕ} (h : a=b) (g : b=c) (v : term k (TrivSqZeroExt D X) N a) :
    termCast k D X N g (termCast k D X N h v) = termCast k D X N (h.trans g) v := by
  subst b; subst c
  rfl

/-- Composition of the induction hypothesis with an actual summand inclusion. -/
theorem innerEmbedding_suffix_induction (r q : ℕ) (t : RecursiveTotal.Index r (q+1))
    (ih : ∀ (v : RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1)),
      SquareZero.multibarAugmentedDifferential k D X N (r+q)
        (innerEmbedding k D X N r (q+1) v) =
      -innerEmbedding k D X N r q ((RecursiveTotal.differential (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q).hom v)) :
    (SquareZero.multibarAugmentedDifferential k D X N (r+q)).comp
      ((innerEmbedding k D X N r (q+1)).comp
        ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t).hom.restrictScalars k)) =
    -((innerEmbedding k D X N r q).comp
      ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t ≫ RecursiveTotal.differential (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q).hom.restrictScalars k)) := by
  ext v
  exact ih ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t).hom v)
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.RecursiveSuffixInduction ===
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
local instance (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance recursiveSuffixInductionIndexDecidableEq (r n : ℕ) :
    DecidableEq (RecursiveTotal.Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

theorem innerEmbedding_generator_positive (r n i q : ℕ) (h : i+(q+1)=n+1)
    (t : RecursiveTotal.Index r (q+1))
    (ih : ∀ (v : RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1)),
      SquareZero.multibarAugmentedDifferential k D X N (r+q)
        (innerEmbedding k D X N r (q+1) v) =
      -innerEmbedding k D X N r q ((RecursiveTotal.differential (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q).hom v))
    (v : RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) (n+1) ⟨⟨⟨i,q+1⟩,h⟩,t⟩) :
    SquareZero.multibarAugmentedDifferential k D X N ((r+1)+n)
      (innerEmbedding k D X N (r+1) (n+1)
        ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) (n+1) ⟨⟨⟨i,q+1⟩,h⟩,t⟩).hom v)) =
    -innerEmbedding k D X N (r+1) n
      ((RecursiveTotal.differential (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n).hom
        ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) (n+1) ⟨⟨⟨i,q+1⟩,h⟩,t⟩).hom v)) := by
  erw [innerEmbedding_differential_lof, neg_add, innerEmbedding_lof_succ]
  have hδ := innerEmbedding_suffix_induction k D X N r q t ih
  let V := RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t
  let e : V →ₗ[k] term k (TrivSqZeroExt D X) N ((r+q)+1) :=
    (innerEmbedding k D X N r (q+1)).comp
      ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t).hom.restrictScalars k)
  have he : ∀ (d : D) (w : V), e (d • w) = (inl d : (TrivSqZeroExt D X)) • e w := by
    intro d w
    change innerEmbedding k D X N r (q+1)
      ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t).hom (d • w)) =
        (inl d : (TrivSqZeroExt D X)) • innerEmbedding k D X N r (q+1)
          ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t).hom w)
    rw [map_smul]
    exact innerEmbedding_smul k D X N r (q+1) d _
  cases i with
  | zero =>
    have hn : n=q := by omega
    subst n
    erw [parity_termCast k D X N (show ((r+(q+1))+0)=(r+1)+q by omega)
      (show ((r+(q+1))+0)+1=((r+1)+q)+1 by omega)]
    erw [parity_barSuffix_zero k D X N V (r+q) e
      (fun x w => innerEmbedding_ideal_zero k D X N r (q+1) x
        ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (q+1) t).hom w))]
    erw [hδ, barSuffix_neg, LinearMap.neg_apply, map_neg, innerEmbedding_vertical]
    simp only [RecursiveTotal.horizontal, ModuleCat.hom_zero, pow_zero, one_smul]
    erw [LinearMap.zero_apply (σ₁₂ := RingHom.id D)
      (M₂ := RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) q) v]
    simp only [map_zero, neg_zero, zero_add]
    rfl
  | succ i =>
    erw [parity_termCast k D X N (show ((r+(q+1))+(i+1))=(r+1)+n by omega)
      (show ((r+(q+1))+(i+1))+1=((r+1)+n)+1 by omega)]
    erw [parity_barSuffix k D X N V (r+q) i e he]
    simp only [e, hδ, barSuffix_neg, map_add, map_neg, map_smul]
    erw [LinearMap.neg_apply, map_neg, map_neg, smul_neg]
    erw [innerEmbedding_horizontal k D X N r n i (q+1) h t v]
    erw [innerEmbedding_vertical k D X N r n (i+1) q h t (RecursiveTotal.differential (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r) v]
    erw [termCast_trans k D X N
      (show ((r+q)+(i+1))+1=((r+q+1)+i)+1 by omega)
      (show ((r+q+1)+i)+1=(r+1)+n by omega)]
    rfl

/-- A zero final input term cannot contribute an element, at any recursive depth. -/
theorem innerSummand_positive_input_zero (r n : ℕ) (t : RecursiveTotal.Index r n)
    (h : RecursiveTotal.inputDegree r t ≠ 0) (v : RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t) : v=0 := by
  have hz := RecursiveTotal.summand_isZero (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 N _ h)
  exact congrArg (fun f : RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t ⟶
    RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t => f.hom v) (hz.eq_of_src (𝟙 _) 0)

/-- The only remaining generator case has suffix total degree zero. Its tail
face vanishes by the already proved augmented bottom identity. -/
theorem innerEmbedding_generator_bottom (r n i : ℕ) (h : i+0=n+1)
    (t : RecursiveTotal.Index r 0)
    (v : RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) (n+1) ⟨⟨⟨i,0⟩,h⟩,t⟩) :
    SquareZero.multibarAugmentedDifferential k D X N ((r+1)+n)
      (innerEmbedding k D X N (r+1) (n+1)
        ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) (n+1) ⟨⟨⟨i,0⟩,h⟩,t⟩).hom v)) =
    -innerEmbedding k D X N (r+1) n
      ((RecursiveTotal.differential (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n).hom
        ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) (n+1) ⟨⟨⟨i,0⟩,h⟩,t⟩).hom v)) := by
  have hi : i=n+1 := by omega
  subst i
  erw [innerEmbedding_differential_lof, innerEmbedding_lof_succ]
  simp only [RecursiveTotal.vertical, ModuleCat.hom_zero]
  erw [LinearMap.zero_apply (σ₁₂ := RingHom.id D)
    (M₂ := RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n) v]
  simp only [map_zero, add_zero]
  erw [innerEmbedding_horizontal]
  cases r with
  | zero =>
    cases t
    erw [innerEmbedding_zero_lof]
    erw [parity_termCast k D X N (show (0+0)+(n+1)=(0+1)+n by omega)
      (show ((0+0)+(n+1))+1=((0+1)+n)+1 by omega)]
    erw [parity_barSuffix_terminal, map_neg]
    rfl
  | succ r =>
    erw [parity_termCast k D X N (show ((r+1)+0)+(n+1)=((r+1)+1)+n by omega)
      (show (((r+1)+0)+(n+1))+1=(((r+1)+1)+n)+1 by omega)]
    erw [parity_barSuffix k D X N (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) 0 t) r n
      ((innerEmbedding k D X N (r+1) 0).comp
        ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) 0 t).hom.restrictScalars k))
      (fun d w => by
        change innerEmbedding k D X N (r+1) 0
          ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) 0 t).hom (d • w)) =
            (inl d : (TrivSqZeroExt D X)) • innerEmbedding k D X N (r+1) 0
              ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) 0 t).hom w)
        rw [map_smul]
        exact innerEmbedding_smul k D X N (r+1) 0 d _)]
    have hz : (SquareZero.multibarAugmentedDifferential k D X N r).comp
        ((innerEmbedding k D X N (r+1) 0).comp
          ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) 0 t).hom.restrictScalars k)) = 0 := by
      ext w
      exact innerEmbedding_bottom k D X N r _
    simp only [hz, barSuffix_zero]
    erw [LinearMap.zero_apply]
    simp only [map_zero, smul_zero, add_zero, map_neg]

/-- The canonical inner finite-sum embedding compares the actual independently
recursive differential with minus augmented slot parity, at every depth and degree. -/
theorem innerEmbedding_differential (r n : ℕ) (v : RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (n+1)) :
    SquareZero.multibarAugmentedDifferential k D X N (r+n)
      (innerEmbedding k D X N r (n+1) v) =
    -innerEmbedding k D X N r n ((RecursiveTotal.differential (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n).hom v) := by
  induction r generalizing n with
  | zero =>
    induction v using DirectSum.induction_on with
    | zero => simp only [map_zero, neg_zero]
    | add v w hv hw => simp only [map_add, hv, hw, neg_add]
    | of t v =>
      have hv := innerSummand_positive_input_zero k D X N 0 (n+1) t (by simp [RecursiveTotal.inputDegree]) v
      subst v
      simp only [map_zero, neg_zero]
  | succ r ih =>
    induction v using DirectSum.induction_on with
    | zero => simp only [map_zero, neg_zero]
    | add v w hv hw => simp only [map_add, hv, hw, neg_add]
    | of t v =>
      rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
      change SquareZero.multibarAugmentedDifferential k D X N ((r+1)+n)
        (innerEmbedding k D X N (r+1) (n+1)
          ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) (n+1) ⟨⟨⟨i,q⟩,h⟩,t⟩).hom v)) = _
      cases q with
      | zero => exact innerEmbedding_generator_bottom k D X N r n i h t v
      | succ q => exact innerEmbedding_generator_positive k D X N r n i q h t (ih q) v
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.PatternSuffixFaces ===
section
namespace OAI
open CategoryTheory TensorProduct TrivSqZeroExt
open scoped TensorProduct
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]
variable [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]

omit [IsScalarTower k D N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- Every literal recursive suffix has its original D action. -/
theorem patternEmbed_smul (p : List Bool)
    (hbase : ∀ (d : D) (v : N), (inl d : (TrivSqZeroExt D X)) • v = d • v)
    (d : D) (v : patternTerm k D X N p) :
    embed k D X N p (d • v) = (inl d : (TrivSqZeroExt D X)) • embed k D X N p v := by
  cases p with
  | nil => exact (hbase d v).symm
  | cons b p =>
    cases b <;> induction v using _oai_tp_inductionOn with
    | tmul a v =>
      first
      | change (inl (d*a) : (TrivSqZeroExt D X)) ⊗ₜ[k] _ = ((inl d : (TrivSqZeroExt D X))*inl a) ⊗ₜ[k] _
        rw [inl_mul_inl]
      | change (inr (d • a) : (TrivSqZeroExt D X)) ⊗ₜ[k] _ = ((inl d : (TrivSqZeroExt D X))*inr a) ⊗ₜ[k] _
        rw [inl_mul_inr]
    | add v w hv hw => simp only [smul_add, map_add, hv, hw]

omit [Module D N] [IsScalarTower k D N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- The leading X annihilates any X-leading suffix, irrespective of later blocks. -/
theorem patternEmbed_ideal_zero (p : List Bool) (x : X)
    (v : patternTerm k D X N (true :: p)) :
    (inr x : (TrivSqZeroExt D X)) • embed k D X N (true :: p) v = 0 := by
  induction v using _oai_tp_inductionOn with
  | tmul y v =>
    change ((inr x : (TrivSqZeroExt D X))*inr y) ⊗ₜ[k] _ = 0
    rw [inr_mul_inr, TensorProduct.zero_tmul]
  | add v w hv hw => simp only [map_add, smul_add, hv, hw, add_zero]

omit [Module D N] [IsScalarTower k D N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- Compatibility of every X-leading recursive suffix needs no condition at N. -/
theorem idealPatternEmbed_smul (p : List Bool) (d : D)
    (v : patternTerm k D X N (true :: p)) :
    embed k D X N (true :: p) (d • v) =
      (inl d : (TrivSqZeroExt D X)) • embed k D X N (true :: p) v := by
  induction v using _oai_tp_inductionOn with
  | tmul x v =>
    change (inr (d • x) : (TrivSqZeroExt D X)) ⊗ₜ[k] _ = ((inl d : (TrivSqZeroExt D X))*inr x) ⊗ₜ[k] _
    rw [inl_mul_inr]
  | add v w hv hw => simp only [map_add, smul_add, hv, hw]

omit [Module D N] [IsScalarTower k D N] in
/-- All later X and D blocks are admitted literally, with no assumed chain comparison. -/
theorem parity_recursiveSuffix (p : List Bool) (n : ℕ)
    (v : X ⊗[k] term k D (patternTerm k D X N (true :: p)) (n+1)) :
    let M := patternTerm k D X N (true :: p)
    let e := embed k D X N (true :: p)
    SquareZero.multibarAugmentedDifferential k D X N (((p.length+1)+n)+1)
      (idealSuffixEmbed k D X N M (p.length+1) (n+1) e v) =
    -idealSuffixEmbed k D X N M (p.length+1) n e (BimoduleTensor.barDifferential k D X M n v) +
      (-1 : k)^(n+1) • termCast k D X N
        (show (p.length+(n+1))+1=((p.length+1)+n)+1 by omega)
        (idealSuffixEmbed k D X N M p.length (n+1)
          ((SquareZero.multibarAugmentedDifferential k D X N p.length).comp e) v) := by
  exact parity_idealSuffixEmbed k D X N _ p.length n _
    (idealPatternEmbed_smul k D X N p) v

omit [Module D N] [IsScalarTower k D N] in
/-- Empty intervening D blocks retain exactly the later suffix differential. -/
theorem parity_recursiveSuffix_zero (p : List Bool)
    (v : X ⊗[k] patternTerm k D X N (true :: p)) :
    SquareZero.multibarAugmentedDifferential k D X N (p.length+1)
      (idealSuffixEmbed k D X N _ (p.length+1) 0 (embed k D X N (true :: p)) v) =
    idealSuffixEmbed k D X N _ p.length 0
      ((SquareZero.multibarAugmentedDifferential k D X N p.length).comp
        (embed k D X N (true :: p))) v := by
  exact parity_idealSuffixEmbed_zero k D X N _ p.length _
    (patternEmbed_ideal_zero k D X N p) v
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.PatternPrefixCoordinates ===
section
namespace OAI
open CategoryTheory TensorProduct TrivSqZeroExt
open scoped TensorProduct
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]
variable [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]


omit [Module Dᵐᵒᵖ X] [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k Dᵐᵒᵖ X]
  [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- Prefix coordinates act literally on each tensor generator. -/
theorem termPatternIso_hom_tmul (i : ℕ) (p : List Bool) (d : D)
    (v : term k D (patternTerm k D X N p) i) :
    (termPatternIso k D X N (i+1) p).hom.hom (d ⊗ₜ[k] v) =
      d ⊗ₜ[k] (termPatternIso k D X N i p).hom.hom v := rfl

omit [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N] in
/-- The recursive suffix embedding is exactly the existing literal block embedding,
with every degree cast exposed. -/
theorem embed_termPatternIso (i : ℕ) (p : List Bool)
    (v : term k D (patternTerm k D X N p) i) :
    embed k D X N (List.replicate i false ++ p)
      ((termPatternIso k D X N i p).hom.hom v) =
    termCast k D X N (show p.length+i=(List.replicate i false ++ p).length by simp; omega)
      (suffixEmbed k D X N (patternTerm k D X N p) p.length (embed k D X N p) i v) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    induction v using _oai_tp_inductionOn with
    | tmul d v =>
      rw [termPatternIso_hom_tmul, suffixEmbed_tmul]
      change (inl d : (TrivSqZeroExt D X)) ⊗ₜ[k]
        embed k D X N (List.replicate i false ++ p) ((termPatternIso k D X N i p).hom.hom v) = _
      rw [ih]
      exact (termCast_tmul k D X N
        (show p.length+i=(List.replicate i false ++ p).length by simp; omega)
        (show (p.length+i)+1=(List.replicate i false ++ p).length+1 by simp; omega)
        (inl d) (suffixEmbed k D X N _ p.length (embed k D X N p) i v)).symm
    | add v w hv hw => simp only [map_add, hv, hw]
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.BarPatternEmbedding ===
section
namespace OAI
open CategoryTheory TensorProduct TrivSqZeroExt
open scoped TensorProduct
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]


/-- The categorical X-bar pattern coordinates and the suffix formula have
exactly the same embedding into the original A bar, including the degree cast. -/
theorem embed_twoSidedBarPatternIso (i : ℕ) (p : List Bool)
    (v : ((BimoduleTensor.twoSidedBarFunctor k D X).obj
      (ModuleCat.of D (patternTerm k D X N p))).X i) :
    embed k D X N (true :: (List.replicate i false ++ p))
      ((twoSidedBarPatternIso k D X N i p).hom.hom v) =
    termCast k D X N
      (show (p.length+i)+1=(true :: (List.replicate i false ++ p)).length by simp; omega)
      (idealSuffixEmbed k D X N (patternTerm k D X N p) p.length i (embed k D X N p)
        ((twoSidedBarObjIso k D X (patternTerm k D X N p) i).hom.hom v)) := by
  let e := (termPatternIso k D X N i p).toLinearEquiv.restrictScalars k
  suffices h : ∀ w : X ⊗[k] term k D (patternTerm k D X N p) i,
      embed k D X N (true :: (List.replicate i false ++ p))
        (AlgebraTensorModule.congr (LinearEquiv.refl D X) e w) =
      termCast k D X N
        (show (p.length+i)+1=(true :: (List.replicate i false ++ p)).length by simp; omega)
        (idealSuffixEmbed k D X N (patternTerm k D X N p) p.length i (embed k D X N p) w) from
    h ((twoSidedBarObjIso k D X (patternTerm k D X N p) i).hom.hom v)
  intro w
  induction w using _oai_tp_inductionOn with
  | tmul x w =>
    change (inr x : (TrivSqZeroExt D X)) ⊗ₜ[k]
      embed k D X N (List.replicate i false ++ p) ((termPatternIso k D X N i p).hom.hom w) = _
    rw [embed_termPatternIso, idealSuffixEmbed_tmul]
    exact (termCast_tmul k D X N
      (show p.length+i=(List.replicate i false ++ p).length by simp; omega)
      (show (p.length+i)+1=(List.replicate i false ++ p).length+1 by simp; omega)
      (inr x) (suffixEmbed k D X N _ p.length (embed k D X N p) i w)).symm
  | add v w hv hw => simp only [map_add, hv, hw]

/-- The same compatibility for the final free D bar, before projecting its exterior slot. -/
theorem embed_freeBarPatternIso (i : ℕ) (p : List Bool)
    (v : ((barFunctor k D).obj (ModuleCat.of D (patternTerm k D X N p))).X i) :
    embed k D X N (List.replicate (i+1) false ++ p)
      ((freeBarPatternIso k D X N i p).hom.hom v) =
    termCast k D X N
      (show p.length+(i+1)=(List.replicate (i+1) false ++ p).length by simp; omega)
      (suffixEmbed k D X N (patternTerm k D X N p) p.length (embed k D X N p) (i+1)
        ((freeBarObjIso k D (patternTerm k D X N p) i).hom.hom v)) :=
  embed_termPatternIso k D X N (i+1) p
    ((freeBarObjIso k D (patternTerm k D X N p) i).hom.hom v)
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.SupportedInnerCoordinates ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar DerivedBar.RecursiveTotal
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance supportedInnerCoordinatesScalarModule (V : ModuleCat.{u} D) : Module k V :=
  BimoduleTensor.scalarModule k D V
local instance supportedInnerCoordinatesScalarTower (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance supportedInnerCoordinatesIndexDecidableEq (r n : ℕ) :
    DecidableEq (Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)
local instance supportedInnerCoordinatesInflatedModule : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance supportedInnerCoordinatesInflatedTower : IsScalarTower k (TrivSqZeroExt D X) N :=
  IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

/-- Re-express a supplied k-linear map using the canonical scalars of ModuleCat D. -/
public def canonicalLinear (V : Type u) [AddCommGroup V] [Module k V] [Module D V]
    [IsScalarTower k D V] (s : ℕ) (e : V →ₗ[k] term k (TrivSqZeroExt D X) N s) :
    letI : Module k V := BimoduleTensor.scalarModule k D (ModuleCat.of D V)
    V →ₗ[k] term k (TrivSqZeroExt D X) N s := by
  have h := BimoduleTensor.scalarModule_eq k D V
  cases h
  exact e

@[simp] theorem canonicalLinear_apply (V : Type u) [AddCommGroup V] [Module k V]
    [Module D V] [IsScalarTower k D V] (s : ℕ) (e : V →ₗ[k] term k (TrivSqZeroExt D X) N s) (v : V) :
    canonicalLinear k D X N V s e v = e v := by
  have h := BimoduleTensor.scalarModule_eq k D V
  cases h
  rfl

/-- Prefixing a canonically re-expressed map recovers the supplied-scalars literal formula. -/
theorem barSuffix_canonicalLinear (V : Type u) [AddCommGroup V] [Module k V]
    [Module D V] [IsScalarTower k D V] (s i : ℕ) (e : V →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (v : (((BimoduleTensor.twoSidedBarFunctor k D X)).obj (ModuleCat.of D V)).X i) :
    barSuffix k D X N (ModuleCat.of D V) s i (canonicalLinear k D X N V s e) v =
      idealSuffixEmbed k D X N V s i e ((twoSidedBarObjIso k D X V i).hom.hom v) := by
  have h := BimoduleTensor.scalarModule_eq k D V
  cases h
  rfl

/-- The same literal inner coordinates, with the proved degree-zero input made explicit. -/
public def supportedInnerIso : (r n : ℕ) → (t : Index r n) → (h : inputDegree r t=0) →
    summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t ≅ ModuleCat.of D (patternTerm k D X N (innerPattern r t))
  | 0, n, t, h => by
      change n=0 at h
      subst n
      exact Iso.refl _
  | r+1, _, ⟨p,t⟩, h =>
      ((BimoduleTensor.twoSidedBarFunctor k D X) ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) p.val.1).mapIso (supportedInnerIso r p.val.2 t h) ≪≫
        twoSidedBarPatternIso k D X N p.val.1 (innerPattern r t)

/-- Transport of the terminal input along an equality of D-modules commutes
with the genuine categorical bar pattern coordinates. -/
theorem twoSidedBarPatternIso_eqToIso (V W : ModuleCat.{u} D) (h : V=W)
    (i : ℕ) (p : List Bool) :
    ((BimoduleTensor.twoSidedBarFunctor k D X) ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).mapIso
      (eqToIso (congrArg (fun V : ModuleCat D => ModuleCat.of D (patternTerm k D X V p)) h)) ≪≫
        twoSidedBarPatternIso k D X W i p =
    twoSidedBarPatternIso k D X V i p ≪≫
      eqToIso (congrArg (fun V : ModuleCat D =>
        ModuleCat.of D (patternTerm k D X V (true :: (List.replicate i false ++ p)))) h) := by
  subst W
  simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans, Iso.trans_refl]; rfl

/-- The supported recursion equals the already existing innerSummandIso,
followed only by the forced zero-degree input transport. -/
theorem supportedInnerIso_eq (r n : ℕ) (t : Index r n) (h : inputDegree r t=0) :
    supportedInnerIso k D X N r n t h =
      innerSummandIso k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t ≪≫ eqToIso
        (congrArg (fun V : ModuleCat D => ModuleCat.of D (patternTerm k D X V (innerPattern r t)))
          (show ((Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)).X (inputDegree r t)=N by rw [h]; rfl)) := by
  induction r generalizing n with
  | zero =>
    change n=0 at h
    subst n
    rfl
  | succ r ih =>
    rcases t with ⟨⟨⟨i,q⟩,hq⟩,t⟩
    let F := (BimoduleTensor.twoSidedBarFunctor k D X) ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i
    let p := innerPattern r t
    let V := ((Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)).X (inputDegree r t)
    have hv : V=N := by change ((Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)).X (inputDegree r t)=N; rw [show inputDegree r t=0 from h]; rfl
    change F.mapIso (supportedInnerIso k D X N r q t h) ≪≫
      twoSidedBarPatternIso k D X N i p =
      (F.mapIso (innerSummandIso k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t) ≪≫ twoSidedBarPatternIso k D X V i p) ≪≫
        eqToIso (congrArg (fun W : ModuleCat D =>
          ModuleCat.of D (patternTerm k D X W (true :: (List.replicate i false ++ p)))) hv)
    erw [ih q t h, Functor.mapIso_trans, Iso.trans_assoc, Iso.trans_assoc]
    congr 1
    exact twoSidedBarPatternIso_eqToIso k D X V N hv i p

/-- Every surviving summand has exactly r+n literal internal slots. -/
theorem supportedInner_length (r n : ℕ) (t : Index r n) (h : inputDegree r t=0) :
    (innerPattern r t).length = r+n := by
  have ht := length_innerPattern r n t
  omega

public def canonicalRestrict (V W : ModuleCat.{u} D) (f : V ⟶ W) : V →ₗ[k] W :=
  f.hom.restrictScalars k

@[simp] theorem canonicalRestrict_apply (V W : ModuleCat.{u} D) (f : V ⟶ W) (v : V) :
    canonicalRestrict k D V W f v = f.hom v := rfl

/-- The canonical recursive embedding agrees with the original literal word
embedding on every supported summand, through the actual bar coordinate maps. -/
theorem innerEmbedding_supported (r n : ℕ) (t : Index r n) (h : inputDegree r t=0)
    (v : summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t) :
    innerEmbedding k D X N r n ((lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t).hom v) =
      termCast k D X N (supportedInner_length r n t h)
        (embed k D X N (innerPattern r t) ((supportedInnerIso k D X N r n t h).hom.hom v)) := by
  induction r generalizing n with
  | zero =>
    change n=0 at h
    subst n
    have he := congrArg (fun f => f v) (innerEmbedding_zero_lof k D X N t)
    exact he
  | succ r ih =>
    rcases t with ⟨⟨⟨i,q⟩,hq⟩,t⟩
    let p := innerPattern r t
    let V := summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t
    let W := ModuleCat.of D (patternTerm k D X N p)
    let f : V ⟶ W := (supportedInnerIso k D X N r q t h).hom
    let e := canonicalLinear k D X N (patternTerm k D X N p) p.length (embed k D X N p)
    have hp : p.length=r+q := supportedInner_length r q t h
    have he : (innerEmbedding k D X N r q).comp ((lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t).hom.restrictScalars k) =
        (termCast k D X N hp).comp (e.comp (canonicalRestrict k D V W f)) := by
      ext w
      change innerEmbedding k D X N r q ((lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t).hom w) =
        termCast k D X N hp
          (canonicalLinear k D X N (patternTerm k D X N p) p.length (embed k D X N p)
            ((supportedInnerIso k D X N r q t h).hom.hom w))
      rw [canonicalLinear_apply]
      exact ih q t h w
    erw [innerEmbedding_lof_succ k D X N r n i q hq t v, he]
    erw [barSuffix_termCast k D X N V hp i (e.comp (canonicalRestrict k D V W f)) v]
    erw [← barSuffix_map k D X N V W p.length i e f v]
    change termCast k D X N (show ((r+q)+i)+1=(r+1)+n by omega)
      (termCast k D X N (show (p.length+i)+1=((r+q)+i)+1 by omega)
      (barSuffix k D X N W p.length i e (((((BimoduleTensor.twoSidedBarFunctor k D X)).map f).f i).hom v))) = _
    erw [barSuffix_canonicalLinear k D X N (patternTerm k D X N p) p.length i
      (embed k D X N p)]
    change _ = termCast k D X N
      (show (true :: (List.replicate i false ++ p)).length=(r+1)+n by
        simp only [List.length_cons, List.length_append, List.length_replicate]; omega)
      (embed k D X N (true :: (List.replicate i false ++ p))
        ((twoSidedBarPatternIso k D X N i p).hom.hom (((((BimoduleTensor.twoSidedBarFunctor k D X)).map f).f i).hom v)))
    erw [embed_twoSidedBarPatternIso k D X N i p]
    erw [termCast_trans k D X N
      (show (p.length+i)+1=((r+q)+i)+1 by omega)
      (show ((r+q)+i)+1=(r+1)+n by omega)]
    erw [termCast_trans k D X N
      (show (p.length+i)+1=(true :: (List.replicate i false ++ p)).length by simp; omega)
      (show (true :: (List.replicate i false ++ p)).length=(r+1)+n by
        simp only [List.length_cons, List.length_append, List.length_replicate]; omega)]
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.RecursiveSuffixTotal ===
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
local instance (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance recursiveSuffixTotalIndexDecidableEq (r n : ℕ) :
    DecidableEq (RecursiveTotal.Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

/-- The same canonical embedding on the actual recursive total, through the
previously proved finite-sum flattening. -/
public def innerTotalEmbedding (r n : ℕ) :
    (RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).X n →ₗ[k] term k (TrivSqZeroExt D X) N (r+n) :=
  (innerEmbedding k D X N r n).comp
    ((RecursiveTotal.flattenIso (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n (𝟭 _)).hom.hom.restrictScalars k)

theorem innerTotalEmbedding_assemble (r n : ℕ) (v : RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n) :
    innerTotalEmbedding k D X N r n ((RecursiveTotal.assemble (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n).hom v) =
      innerEmbedding k D X N r n v := by
  change innerEmbedding k D X N r n
    ((RecursiveTotal.flattenIso (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n (𝟭 _)).hom.hom
      ((RecursiveTotal.flattenIso (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n (𝟭 _)).inv.hom v)) = _
  have h := congrArg (fun f => f.hom v) (RecursiveTotal.flattenIso (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n (𝟭 _)).inv_hom_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h
  exact congrArg (innerEmbedding k D X N r n) h

theorem innerTotalEmbedding_differential (r n : ℕ)
    (v : (RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).X (n+1)) :
    SquareZero.multibarAugmentedDifferential k D X N (r+n)
      (innerTotalEmbedding k D X N r (n+1) v) =
    -innerTotalEmbedding k D X N r n (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).d (n+1) n).hom v) := by
  obtain ⟨w,rfl⟩ := (RecursiveTotal.flattenIso (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (n+1) (𝟭 _)).toLinearEquiv.symm.surjective v
  change SquareZero.multibarAugmentedDifferential k D X N (r+n)
    (innerTotalEmbedding k D X N r (n+1) ((RecursiveTotal.assemble (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r (n+1)).hom w)) = _
  rw [innerTotalEmbedding_assemble, innerEmbedding_differential]
  have h := congrArg (fun f => f.hom w) (RecursiveTotal.differential_assemble (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  erw [← h, innerTotalEmbedding_assemble]

theorem innerTotalEmbedding_smul (r n : ℕ) (d : D)
    (v : (RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).X n) :
    innerTotalEmbedding k D X N r n (d • v) =
      (inl d : (TrivSqZeroExt D X)) • innerTotalEmbedding k D X N r n v := by
  change innerEmbedding k D X N r n
    ((RecursiveTotal.flattenIso (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n (𝟭 _)).hom.hom (d • v)) =
      (inl d : (TrivSqZeroExt D X)) • innerEmbedding k D X N r n
        ((RecursiveTotal.flattenIso (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n (𝟭 _)).hom.hom v)
  rw [map_smul]
  exact innerEmbedding_smul k D X N r n d _

theorem innerTotalEmbedding_ideal_zero (r n : ℕ) (x : X)
    (v : (RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).X n) :
    (inr x : (TrivSqZeroExt D X)) • innerTotalEmbedding k D X N r n v = 0 :=
  innerEmbedding_ideal_zero k D X N r n x _

theorem innerTotalEmbedding_bottom (r : ℕ) (v : (RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1)).X 0) :
    SquareZero.multibarAugmentedDifferential k D X N r
      (innerTotalEmbedding k D X N (r+1) 0 v) = 0 :=
  innerEmbedding_bottom k D X N r _

theorem innerTotalEmbedding_inclusion (r n : ℕ) (t : RecursiveTotal.Index r n)
    (v : RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t) :
    innerTotalEmbedding k D X N r n ((RecursiveTotal.inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t).hom v) =
      innerEmbedding k D X N r n ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t).hom v) := by
  have h := congrArg (fun f => f.hom v) (RecursiveTotal.lof_assemble (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [← h, innerTotalEmbedding_assemble]

theorem innerTotalEmbedding_zero : innerTotalEmbedding k D X N 0 0 = LinearMap.id := by
  ext v
  have h := innerTotalEmbedding_inclusion k D X N 0 0 () v
  change innerTotalEmbedding k D X N 0 0 v = _ at h
  have he := congrArg (fun f => f v) (innerEmbedding_zero_lof k D X N ())
  exact h.trans he

theorem innerTotalEmbedding_zero_succ (n : ℕ) : innerTotalEmbedding k D X N 0 (n+1) = 0 := by
  unfold innerTotalEmbedding
  simp only [innerEmbedding, LinearMap.zero_comp]
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.RecursiveSuffixCoefficient ===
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
local instance (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance recursiveSuffixCoefficientIndexDecidableEq (r n : ℕ) :
    DecidableEq (RecursiveTotal.Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

theorem coefficient_termCast {a b : ℕ} (h : a=b) (h' : a+1=b+1)
    (v : term k (TrivSqZeroExt D X) N (a+1)) :
    FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N b) (termCast k D X N h' v) =
      AlgebraTensorModule.lTensor D D (termCast k D X N h)
        (FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N a) v) := by
  subst b
  simp only [termCast, LinearMap.id_apply, AlgebraTensorModule.lTensor_id]

/-- The first X factor is killed by the exterior projection A -> D. -/
theorem barSuffix_coefficient_zero (V : ModuleCat.{u} D) (s i : ℕ)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N s) (v : (((BimoduleTensor.twoSidedBarFunctor k D X)).obj V).X i) :
    FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N (s+i))
      (barSuffix k D X N V s i e v) = 0 := by
  unfold barSuffix
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  generalize (Multibar.twoSidedBarObjIso k D X V i).hom.hom v = w
  induction w using _oai_tp_inductionOn with
  | tmul x w =>
    rw [idealSuffixEmbed_tmul, FreeBaseChange.coefficient_tmul]
    simp
  | add v w hv hw => simp only [map_add, hv, hw, add_zero]

/-- The exterior endpoint vanishes at every positive suffix degree, including
zero input summands when no X has yet been inserted. -/
theorem innerEmbedding_coefficient_of_pos (r n s : ℕ) (hs : r+n=s+1)
    (v : RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n) :
    FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N s)
      (termCast k D X N hs (innerEmbedding k D X N r n v)) = 0 := by
  cases r with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp only [innerEmbedding, LinearMap.zero_apply, map_zero]
  | succ r =>
    induction v using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add v w hv hw => simp only [map_add, hv, hw, add_zero]
    | of t v =>
      rcases t with ⟨⟨⟨i,q⟩,h⟩,t⟩
      change FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N s)
        (termCast k D X N hs (innerEmbedding k D X N (r+1) n
          ((RecursiveTotal.lof (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,h⟩,t⟩).hom v))) = 0
      erw [innerEmbedding_lof_succ k D X N r n i q h t v]
      erw [termCast_trans k D X N (show ((r+q)+i)+1=(r+1)+n by omega) hs]
      erw [coefficient_termCast k D X N (show (r+q)+i=s by omega)
        (show ((r+q)+i)+1=s+1 by omega)]
      erw [barSuffix_coefficient_zero k D X N (RecursiveTotal.summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t)
        (r+q) i _ v]
      exact map_zero _

theorem innerTotalEmbedding_coefficient_of_pos (r n s : ℕ) (hs : r+n=s+1)
    (v : (RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).X n) :
    FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N s)
      (termCast k D X N hs (innerTotalEmbedding k D X N r n v)) = 0 :=
  innerEmbedding_coefficient_of_pos k D X N r n s hs _

theorem innerEmbedding_coefficient_zero (r n : ℕ)
    (v : RecursiveTotal.flat (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n) :
    FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N (r+n))
      (termCast k D X N (show (r+1)+n=(r+n)+1 by omega)
        (innerEmbedding k D X N (r+1) n v)) = 0 :=
  innerEmbedding_coefficient_of_pos k D X N (r+1) n (r+n) (by omega) v

theorem innerTotalEmbedding_coefficient_zero (r n : ℕ)
    (v : (RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1)).X n) :
    FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N (r+n))
      (termCast k D X N (show (r+1)+n=(r+n)+1 by omega)
        (innerTotalEmbedding k D X N (r+1) n v)) = 0 :=
  innerTotalEmbedding_coefficient_of_pos k D X N (r+1) n (r+n) (by omega) v
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.LeadingBarSuffix ===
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
local instance leadingBarSuffixScalarModule (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance leadingBarSuffixScalarTower (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat.{u} D)
local instance leadingBarSuffixInflatedModule : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance leadingBarSuffixInflatedTower : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

/-- Retain the exterior D coefficient while applying an exact degree transport. -/
public def outerCast {a b : ℕ} (h : a=b) :
    D ⊗[k] term k (TrivSqZeroExt D X) N a →ₗ[D] D ⊗[k] term k (TrivSqZeroExt D X) N b :=
  AlgebraTensorModule.lTensor D D (termCast k D X N h)

@[simp] theorem outerCast_refl (a : ℕ) : outerCast k D X N (rfl : a=a) = LinearMap.id := by
  ext value
  rfl

theorem outerCast_trans {a b c : ℕ} (h : a=b) (g : b=c)
    (v : D ⊗[k] term k (TrivSqZeroExt D X) N a) :
    outerCast k D X N g (outerCast k D X N h v) = outerCast k D X N (h.trans g) v := by
  subst b; subst c
  simp only [outerCast_refl, LinearMap.id_apply]

theorem twoSidedParity_outerCast {a b : ℕ} (h : a=b) (h' : a+1=b+1)
    (v : D ⊗[k] term k (TrivSqZeroExt D X) N (a+1)) :
    SquareZero.multibarTwoSidedDifferential k D X N b (outerCast k D X N h' v) =
    outerCast k D X N h (SquareZero.multibarTwoSidedDifferential k D X N a v) := by
  subst b
  simp only [outerCast_refl, LinearMap.id_apply]

/-- The exterior free D bar uses its actual categorical coordinates. -/
public def outerBarSuffix (V : ModuleCat.{u} D) (s i : ℕ)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N s) :
    (((barFunctor k D)).obj V).X i →ₗ[D] D ⊗[k] term k (TrivSqZeroExt D X) N (s+i) :=
  (outerSuffixEmbed k D X N V s i e).comp (Multibar.freeBarObjIso k D V i).hom.hom

theorem outerBarSuffix_map (V W : ModuleCat.{u} D) (s i : ℕ)
    (e : W →ₗ[k] term k (TrivSqZeroExt D X) N s) (f : V ⟶ W) (v : (((barFunctor k D)).obj V).X i) :
    outerBarSuffix k D X N W s i e (((((barFunctor k D)).map f).f i).hom v) =
    outerBarSuffix k D X N V s i (e.comp (f.hom.restrictScalars k)) v := by
  have h := congrArg (fun g => g.hom v) (Multibar.freeBarObjIso_map k D V W f.hom i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h
  unfold outerBarSuffix
  simp only [LinearMap.comp_apply]
  erw [h]
  exact outerSuffixEmbed_termMap k D X N V W s i e f.hom _

theorem parity_outerBarSuffix (V : ModuleCat.{u} D) (s i : ℕ)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N (s+1))
    (he : ∀ (d : D) (v : V), e (d • v) = (inl d : (TrivSqZeroExt D X)) • e v)
    (v : (((barFunctor k D)).obj V).X (i+1)) :
    SquareZero.multibarTwoSidedDifferential k D X N ((s+1)+i)
      (outerBarSuffix k D X N V (s+1) (i+1) e v) =
    outerBarSuffix k D X N V (s+1) i e (((((barFunctor k D)).obj V).d (i+1) i).hom v) +
      (-1:k)^i • outerCast k D X N (show s+(i+1)=(s+1)+i by omega)
        (outerBarSuffix k D X N V s (i+1)
          ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) v) := by
  have h := congrArg (fun g => g.hom v) (Multibar.freeBarObjIso_d k D V i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h
  unfold outerBarSuffix
  simp only [LinearMap.comp_apply]
  erw [h]
  exact parity_outerSuffixEmbed k D X N V s i e he _

theorem parity_outerBarSuffix_zero (V : ModuleCat.{u} D) (s : ℕ)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N (s+1))
    (he : ∀ v, FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N s) (e v) = 0)
    (v : (((barFunctor k D)).obj V).X 0) :
    SquareZero.multibarTwoSidedDifferential k D X N s
      (outerBarSuffix k D X N V (s+1) 0 e v) =
    -outerBarSuffix k D X N V s 0
      ((SquareZero.multibarAugmentedDifferential k D X N s).comp e) v :=
  parity_outerSuffixEmbed_zero k D X N V s e he _

theorem outerBarSuffix_neg (V : ModuleCat.{u} D) (s i : ℕ)
    (e : V →ₗ[k] term k (TrivSqZeroExt D X) N s) :
    outerBarSuffix k D X N V s i (-e) = -outerBarSuffix k D X N V s i e := by
  ext v
  unfold outerBarSuffix
  simp only [LinearMap.neg_apply, LinearMap.comp_apply]
  generalize (Multibar.freeBarObjIso k D V i).hom.hom v = w
  induction w using _oai_tp_inductionOn with
  | tmul d w =>
    change d ⊗ₜ[k] suffixEmbed k D X N V s (-e) i w =
      -(d ⊗ₜ[k] suffixEmbed k D X N V s e i w)
    rw [← neg_one_smul k e, suffixEmbed_smul_map, neg_one_smul, TensorProduct.tmul_neg]
  | add v w hv hw => simp only [map_add, neg_add, hv, hw]

theorem outerBarSuffix_zero (V : ModuleCat.{u} D) (s i : ℕ) :
    outerBarSuffix k D X N V s i 0 = 0 := by
  ext v
  unfold outerBarSuffix
  simp only [LinearMap.zero_apply, LinearMap.comp_apply]
  generalize (Multibar.freeBarObjIso k D V i).hom.hom v = w
  induction w using _oai_tp_inductionOn with
  | tmul d w =>
    change d ⊗ₜ[k] suffixEmbed k D X N V s 0 i w = 0
    have hz := suffixEmbed_smul_map k D X N V s i (0:k) (0 : V →ₗ[k] term k (TrivSqZeroExt D X) N s) w
    simp only [zero_smul] at hz
    rw [hz, TensorProduct.tmul_zero]
  | add v w hv hw => simp only [map_add, hv, hw, add_zero]

public def outerBaseEmbed (i : ℕ) : D ⊗[k] term k D N i →ₗ[D] D ⊗[k] term k (TrivSqZeroExt D X) N i :=
  AlgebraTensorModule.lTensor D D (baseEmbed k D X N i)

theorem coefficient_baseEmbed (i : ℕ) (v : term k D N (i+1)) :
    FreeBaseChange.coefficient (fstHom k D X) (term k (TrivSqZeroExt D X) N i)
      (baseEmbed k D X N (i+1) v) = outerBaseEmbed k D X N i v := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    rw [baseEmbed_tmul, FreeBaseChange.coefficient_tmul]
    rfl
  | add v w hv hw => simp only [map_add, hv, hw]

theorem parity_outerBaseEmbed (i : ℕ) (v : D ⊗[k] term k D N (i+1)) :
    SquareZero.multibarTwoSidedDifferential k D X N i (outerBaseEmbed k D X N (i+1) v) =
      outerBaseEmbed k D X N i (DerivedBar.differential k D N (i+1) v) := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    change SquareZero.multibarTwoSidedDifferential k D X N i
      (d ⊗ₜ[k] baseEmbed k D X N (i+1) v) = _
    rw [SquareZero.multibarTwoSidedDifferential_tmul, coefficient_baseEmbed,
      inflated_parity_baseEmbed, DerivedBar.differential_succ_tmul, map_sub, map_smul]
    rfl
  | add v w hv hw => simp only [map_add, hv, hw]

theorem outerSuffixEmbed_id (i : ℕ) (v : D ⊗[k] term k D N i) :
    outerSuffixEmbed k D X N N 0 i LinearMap.id v =
      outerCast k D X N (Nat.zero_add i).symm (outerBaseEmbed k D X N i v) := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    rw [outerSuffixEmbed_tmul, suffixEmbed_id]
    rfl
  | add v w hv hw => simp only [map_add, hv, hw]

theorem parity_outerBarSuffix_terminal (i : ℕ) (v : (((barFunctor k D)).obj N).X (i+1)) :
    SquareZero.multibarTwoSidedDifferential k D X N (0+i)
      (outerBarSuffix k D X N N 0 (i+1) LinearMap.id v) =
    outerBarSuffix k D X N N 0 i LinearMap.id (((((barFunctor k D)).obj N).d (i+1) i).hom v) := by
  have h := congrArg (fun g => g.hom v) (Multibar.freeBarObjIso_d k D N i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h
  unfold outerBarSuffix
  simp only [LinearMap.comp_apply]
  erw [h]
  rw [outerSuffixEmbed_id, outerSuffixEmbed_id]
  erw [twoSidedParity_outerCast k D X N (Nat.zero_add i).symm
    (show i+1=(0+i)+1 by omega), parity_outerBaseEmbed]
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.LeadingTotalEmbedding ===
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
local instance (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat.{u} D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

/-- The exterior D bar is assembled on its actual finite totalization diagonal. -/
public def leadingTotalEmbedding (r n : ℕ) :
    (barTotal k D ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).X n ⟶ ModuleCat.of D (D ⊗[k] term k (TrivSqZeroExt D X) N (r+n)) :=
  totalMapDesc (𝟭 _) (barBicomplex k D ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)) (fun i q h =>
    ModuleCat.ofHom ((outerCast k D X N (show (r+q)+i=r+n by omega)).comp
      (outerBarSuffix k D X N (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X q) (r+q) i (innerTotalEmbedding k D X N r q))))

@[simp] theorem leadingTotalEmbedding_ι (r n i q : ℕ) (h : i+q=n) :
    (barBicomplex k D ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).ιTotal (ComplexShape.down ℕ) i q n h ≫ leadingTotalEmbedding k D X N r n =
      ModuleCat.ofHom ((outerCast k D X N (show (r+q)+i=r+n by omega)).comp
        (outerBarSuffix k D X N (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X q) (r+q) i (innerTotalEmbedding k D X N r q))) := by
  exact ι_totalMapDesc (𝟭 _) (barBicomplex k D ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)) _ i q h

/-- The independently recursive inner total is the previously constructed explicit multibar. -/
theorem innerIter_eq_explicit (r : ℕ) : (RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r = explicitMultibar k D X r (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [RecursiveTotal.iter, RecursiveTotal.bicomplex, ih, explicitMultibar,
      BimoduleTensor.explicitBarTotal, BimoduleTensor.twoSidedBarBicomplex]
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.LeadingTotalDifferential ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat.{u} D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

theorem leadingTotalEmbedding_d₁ (r n i q : ℕ) (h : (i+1)+q=n+1)
    (v : ((((barFunctor k D)).obj (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X q)).X (i+1))) :
    ((((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).d₁ (ComplexShape.down ℕ) (i+1) q n ≫ leadingTotalEmbedding k D X N r n).hom v) =
    outerCast k D X N (show (r+q)+i=r+n by omega)
      (outerBarSuffix k D X N (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X q) (r+q) i (innerTotalEmbedding k D X N r q)
        (((((barFunctor k D)).obj (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X q)).d (i+1) i).hom v)) := by
  rw [HomologicalComplex₂.d₁_eq _ _ (by rfl : ((ComplexShape.down ℕ)).Rel (i+1) i) q n (by change i+q=n; omega)]
  change (((1:ℤˣ) • (((((barFunctor k D)).obj (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X q)).d (i+1) i) ≫
    ((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).ιTotal (ComplexShape.down ℕ) i q n (by change i+q=n; omega))) ≫ leadingTotalEmbedding k D X N r n).hom v = _
  erw [one_smul, Category.assoc, leadingTotalEmbedding_ι]
  rfl

theorem leadingTotalEmbedding_d₂ (r n i q : ℕ) (h : i+(q+1)=n+1)
    (v : ((((barFunctor k D)).obj (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X (q+1))).X i)) :
    ((((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).d₂ (ComplexShape.down ℕ) i (q+1) n ≫ leadingTotalEmbedding k D X N r n).hom v) =
    (-1:k)^i • outerCast k D X N (show (r+q)+i=r+n by omega)
      (outerBarSuffix k D X N (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X (q+1)) (r+q) i
        ((innerTotalEmbedding k D X N r q).comp
          ((((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).d (q+1) q).hom.restrictScalars k)) v) := by
  rw [HomologicalComplex₂.d₂_eq _ _ i (by rfl : ((ComplexShape.down ℕ)).Rel (q+1) q) n (by change i+q=n; omega)]
  change ((((-1:ℤˣ)^i) • ((((barFunctor k D)).map (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).d (q+1) q)).f i ≫
    ((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).ιTotal (ComplexShape.down ℕ) i q n (by change i+q=n; omega))) ≫ leadingTotalEmbedding k D X N r n).hom v = _
  erw [Linear.units_smul_comp, Category.assoc, leadingTotalEmbedding_ι]
  change ((-1:ℤˣ)^i) •
    outerCast k D X N _
      (outerBarSuffix k D X N (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X q) (r+q) i (innerTotalEmbedding k D X N r q)
        (((((barFunctor k D)).map (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).d (q+1) q)).f i).hom v)) = _
  rw [totalSign_smul k (D ⊗[k] term k (TrivSqZeroExt D X) N (r+n)), outerBarSuffix_map]

/-- Both total faces vanish at the respective zero degree by the actual chain shape. -/
theorem leadingTotalEmbedding_d₁_zero (r n q : ℕ) :
    ((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).d₁ (ComplexShape.down ℕ) 0 q n ≫ leadingTotalEmbedding k D X N r n = 0 := by
  erw [HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), zero_comp]

theorem leadingTotalEmbedding_d₂_zero (r n i : ℕ) :
    ((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).d₂ (ComplexShape.down ℕ) i 0 n ≫ leadingTotalEmbedding k D X N r n = 0 := by
  erw [HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), zero_comp]

theorem leadingTotalEmbedding_ι_d (r n i q : ℕ) (h : i+q=n+1) :
    ((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).ιTotal (ComplexShape.down ℕ) i q (n+1) h ≫ (barTotal k D ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).d (n+1) n ≫
      leadingTotalEmbedding k D X N r n =
    ((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).d₁ (ComplexShape.down ℕ) i q n ≫ leadingTotalEmbedding k D X N r n +
      ((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).d₂ (ComplexShape.down ℕ) i q n ≫ leadingTotalEmbedding k D X N r n := by
  simp only [barTotal, HomologicalComplex₂.total_d]
  erw [add_comp, comp_add, HomologicalComplex₂.ι_D₁_assoc,
    HomologicalComplex₂.ι_D₂_assoc]
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.LeadingTotalComparison ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat.{u} D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

theorem outerCast_smul {a b : ℕ} (h : a=b) (z : k)
    (v : D ⊗[k] term k (TrivSqZeroExt D X) N a) :
    outerCast k D X N h (z • v) = z • outerCast k D X N h v := by
  subst b
  simp only [outerCast_refl, LinearMap.id_apply]

theorem leadingTotalComparison_positive (r n i q : ℕ) (h : i+(q+1)=n+1)
    (v : ((((barFunctor k D)).obj (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X (q+1))).X i)) :
    SquareZero.multibarTwoSidedDifferential k D X N (r+n)
      (outerCast k D X N (show (r+(q+1))+i=r+(n+1) by omega)
        (outerBarSuffix k D X N (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X (q+1)) (r+(q+1)) i
          (innerTotalEmbedding k D X N r (q+1)) v)) =
    ((((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).d₁ (ComplexShape.down ℕ) i (q+1) n ≫ leadingTotalEmbedding k D X N r n).hom v) +
      ((((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).d₂ (ComplexShape.down ℕ) i (q+1) n ≫ leadingTotalEmbedding k D X N r n).hom v) := by
  have hδ : (SquareZero.multibarAugmentedDifferential k D X N (r+q)).comp
      (innerTotalEmbedding k D X N r (q+1)) =
    -((innerTotalEmbedding k D X N r q).comp ((((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).d (q+1) q).hom.restrictScalars k)) := by
    ext w
    exact innerTotalEmbedding_differential k D X N r q w
  cases i with
  | zero =>
    have hn : n=q := by omega
    subst n
    simp only [Nat.add_zero, outerCast_refl, LinearMap.id_apply]
    erw [parity_outerBarSuffix_zero k D X N (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X (q+1)) (r+q)
      (innerTotalEmbedding k D X N r (q+1))
      (fun w => innerTotalEmbedding_coefficient_of_pos k D X N r (q+1) (r+q) rfl w)]
    rw [hδ, outerBarSuffix_neg, LinearMap.neg_apply, neg_neg]
    rw [leadingTotalEmbedding_d₁_zero]
    erw [leadingTotalEmbedding_d₂ k D X N r q 0 q h v]
    simp only [ModuleCat.hom_zero,
      pow_zero, one_smul, Nat.add_zero, outerCast_refl, LinearMap.id_apply]
    erw [LinearMap.zero_apply (σ₁₂ := RingHom.id D)
      (M₂ := D ⊗[k] term k (TrivSqZeroExt D X) N (r+q)) v, zero_add]
  | succ i =>
    erw [twoSidedParity_outerCast k D X N
      (show (r+(q+1))+i=r+n by omega)
      (show ((r+(q+1))+i)+1=(r+n)+1 by omega)]
    erw [parity_outerBarSuffix k D X N (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X (q+1)) (r+q) i
      (innerTotalEmbedding k D X N r (q+1)) (innerTotalEmbedding_smul k D X N r (q+1))]
    simp only [hδ, outerBarSuffix_neg, LinearMap.neg_apply, map_add, outerCast_smul, map_neg]
    erw [leadingTotalEmbedding_d₁ k D X N r n i (q+1) h v]
    erw [leadingTotalEmbedding_d₂ k D X N r n (i+1) q h v]
    apply congrArg₂ (· + ·) (by rfl)
    let w := outerBarSuffix k D X N (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X (q+1)) (r+q) (i+1)
      ((innerTotalEmbedding k D X N r q).comp ((((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).d (q+1) q).hom.restrictScalars k)) v
    have hc := outerCast_trans k D X N
      (show (r+q)+(i+1)=(r+q+1)+i by omega)
      (show (r+q+1)+i=r+n by omega) w
    change (-1:k)^i • -(outerCast k D X N (show (r+q+1)+i=r+n by omega)
      (outerCast k D X N (show (r+q)+(i+1)=(r+q+1)+i by omega) w)) =
      (-1:k)^(i+1) • outerCast k D X N (show (r+q)+(i+1)=r+n by omega) w
    rw [hc]
    have hs : (-1:k)^(i+1) = -((-1:k)^i) := by rw [pow_succ, mul_neg_one]
    rw [hs]
    exact (smul_neg _ _).trans (_root_.neg_smul _ _).symm

theorem leadingTotalComparison_bottom (r n i : ℕ) (h : i+0=n+1)
    (v : ((((barFunctor k D)).obj (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X 0)).X i)) :
    SquareZero.multibarTwoSidedDifferential k D X N (r+n)
      (outerCast k D X N (show (r+0)+i=r+(n+1) by omega)
        (outerBarSuffix k D X N (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X 0) (r+0) i
          (innerTotalEmbedding k D X N r 0) v)) =
    ((((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).d₁ (ComplexShape.down ℕ) i 0 n ≫ leadingTotalEmbedding k D X N r n).hom v) +
      ((((barBicomplex k D) ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).d₂ (ComplexShape.down ℕ) i 0 n ≫ leadingTotalEmbedding k D X N r n).hom v) := by
  have hi : i=n+1 := by omega
  subst i
  simp only [Nat.add_zero, outerCast_refl, LinearMap.id_apply]
  rw [leadingTotalEmbedding_d₂_zero]
  simp only [ModuleCat.hom_zero]
  erw [LinearMap.zero_apply (σ₁₂ := RingHom.id D)
    (M₂ := D ⊗[k] term k (TrivSqZeroExt D X) N (r+n)) v]
  simp only [add_zero]
  erw [leadingTotalEmbedding_d₁ k D X N r n n 0 h v]
  simp only [Nat.add_zero, outerCast_refl, LinearMap.id_apply]
  cases r with
  | zero =>
    rw [innerTotalEmbedding_zero]
    exact parity_outerBarSuffix_terminal k D X N n v
  | succ r =>
    erw [parity_outerBarSuffix k D X N (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) (r+1)).X 0) r n
      (innerTotalEmbedding k D X N (r+1) 0) (innerTotalEmbedding_smul k D X N (r+1) 0)]
    have hz : (SquareZero.multibarAugmentedDifferential k D X N r).comp
      (innerTotalEmbedding k D X N (r+1) 0) = 0 := by
      ext w
      exact innerTotalEmbedding_bottom k D X N r w
    simp only [hz, outerBarSuffix_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

/-- The canonical leading total embedding intertwines its original total
horizontal/vertical differential with the literal square-zero-extension faces. -/
theorem leadingTotalEmbedding_differential (r n : ℕ) :
    leadingTotalEmbedding k D X N r (n+1) ≫
      ModuleCat.ofHom (SquareZero.multibarTwoSidedDifferential k D X N (r+n)) =
    (barTotal k D ((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r)).d (n+1) n ≫ leadingTotalEmbedding k D X N r n := by
  apply HomologicalComplex₂.total.hom_ext
  intro i q h
  erw [← Category.assoc, leadingTotalEmbedding_ι, leadingTotalEmbedding_ι_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change SquareZero.multibarTwoSidedDifferential k D X N (r+n)
    (outerCast k D X N _ (outerBarSuffix k D X N (((RecursiveTotal.iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)) r).X q) (r+q) i
      (innerTotalEmbedding k D X N r q) v)) = _
  cases q with
  | zero => exact leadingTotalComparison_bottom k D X N r n i h v
  | succ q => exact leadingTotalComparison_positive k D X N r n i q h v
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.SupportedOuterCoordinates ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar DerivedBar.RecursiveTotal
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance supportedOuterScalarModule (V : ModuleCat.{u} D) : Module k V :=
  BimoduleTensor.scalarModule k D V
local instance supportedOuterScalarTower (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance supportedOuterIndexDecidableEq (r n : ℕ) : DecidableEq (Index r n) :=
  Classical.decEq _
variable (N : ModuleCat.{u} D)
local instance supportedOuterInflatedModule : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance supportedOuterInflatedScalarTower : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

/-- The projected exterior coefficient remains D while the internal word uses
exactly the old literal pattern embedding. -/
theorem outerEmbed_freeBarPatternIso (i : ℕ) (p : List Bool)
    (v : ((barFunctor k D).obj (ModuleCat.of D (patternTerm k D X N p))).X i) :
    AlgebraTensorModule.lTensor D D (embed k D X N (List.replicate i false ++ p))
      ((freeBarPatternIso k D X N i p).hom.hom v) =
    outerCast k D X N
      (show p.length+i=(List.replicate i false ++ p).length by simp; omega)
      (outerSuffixEmbed k D X N (patternTerm k D X N p) p.length i (embed k D X N p)
        ((freeBarObjIso k D (patternTerm k D X N p) i).hom.hom v)) := by
  suffices h : ∀ w : D ⊗[k] term k D (patternTerm k D X N p) i,
      AlgebraTensorModule.lTensor D D (embed k D X N (List.replicate i false ++ p))
        ((termPatternIso k D X N (i+1) p).hom.hom w) =
      outerCast k D X N
        (show p.length+i=(List.replicate i false ++ p).length by simp; omega)
        (outerSuffixEmbed k D X N (patternTerm k D X N p) p.length i (embed k D X N p) w) from
    h ((freeBarObjIso k D (patternTerm k D X N p) i).hom.hom v)
  intro w
  induction w using _oai_tp_inductionOn with
  | tmul d w =>
    change d ⊗ₜ[k] embed k D X N (List.replicate i false ++ p)
      ((termPatternIso k D X N i p).hom.hom w) =
      d ⊗ₜ[k] termCast k D X N _
        (suffixEmbed k D X N (patternTerm k D X N p) p.length (embed k D X N p) i w)
    rw [embed_termPatternIso]
  | add v w hv hw => simp only [map_add, hv, hw]

theorem outerBarSuffix_canonicalLinear (V : Type u) [AddCommGroup V] [Module k V]
    [Module D V] [IsScalarTower k D V] (s i : ℕ) (e : V →ₗ[k] term k (TrivSqZeroExt D X) N s)
    (v : ((barFunctor k D).obj (ModuleCat.of D V)).X i) :
    outerBarSuffix k D X N (ModuleCat.of D V) s i (canonicalLinear k D X N V s e) v =
      outerSuffixEmbed k D X N V s i e ((freeBarObjIso k D V i).hom.hom v) := by
  have h := BimoduleTensor.scalarModule_eq k D V
  cases h
  rfl

theorem outerBarSuffix_termCast (V : ModuleCat.{u} D) {a b : ℕ} (h : a=b)
    (i : ℕ) (e : V →ₗ[k] term k (TrivSqZeroExt D X) N a)
    (v : ((barFunctor k D).obj V).X i) :
    outerBarSuffix k D X N V b i ((termCast k D X N h).comp e) v =
      outerCast k D X N (congrArg (fun n => n+i) h)
        (outerBarSuffix k D X N V a i e v) := by
  subst b
  rw [show termCast k D X N (rfl : a=a) = LinearMap.id from rfl, LinearMap.id_comp,
    outerCast_refl, LinearMap.id_apply]

omit [Module Dᵐᵒᵖ X] [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k Dᵐᵒᵖ X] in
theorem freeBarPatternIso_eqToIso (V W : ModuleCat.{u} D) (h : V=W)
    (i : ℕ) (p : List Bool) :
    (barFunctor k D ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).mapIso
      (eqToIso (congrArg (fun V : ModuleCat D => ModuleCat.of D (patternTerm k D X V p)) h)) ≪≫
        freeBarPatternIso k D X W i p =
    freeBarPatternIso k D X V i p ≪≫
      eqToIso (congrArg (fun V : ModuleCat D =>
        ModuleCat.of D (patternTerm k D X V (List.replicate (i+1) false ++ p))) h) := by
  subst W
  simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans, Iso.trans_refl]; rfl
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.RecursivePrefixInclusions ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace DerivedBar.ParityBridge
universe u
section General
variable {D : Type u} [Ring D]

theorem hom_square_of_heq {U U' V V' : ModuleCat.{u} D} (hU : U=U') (hV : V=V')
    (f : U ⟶ V) (g : U' ⟶ V') (h : HEq f g) :
    f ≫ eqToHom hV = eqToHom hU ≫ g := by
  subst U'; subst V'
  cases h
  simp

theorem hom_heq_of_square {U V V' : ModuleCat.{u} D} (hV : V=V')
    (f : U ⟶ V) (g : U ⟶ V') (h : f ≫ eqToHom hV=g) : HEq f g := by
  subst V'
  simpa using h

theorem barInclusionStep_heq
    (G G' : ModuleCat.{u} D ⥤ ChainComplex (ModuleCat.{u} D) ℕ) [G.Additive] [G'.Additive]
    (hG : G=G')
    {U U' : ModuleCat.{u} D} {V V' : ChainComplex (ModuleCat.{u} D) ℕ}
    (hU : U=U') (hV : V=V') (i q n : ℕ) (h : i+q=n)
    (f : U ⟶ V.X q) (g : U' ⟶ V'.X q) (hf : HEq f g) :
    HEq ((G ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).map f ≫
      (RecursiveTotal.bicomplex (fun _ => G) 0 V).ιTotal (ComplexShape.down ℕ) i q n h)
      ((G' ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).map g ≫
        (RecursiveTotal.bicomplex (fun _ => G') 0 V').ιTotal (ComplexShape.down ℕ) i q n h) := by
  subst G'; subst U'; subst V'
  cases hf
  rfl

theorem barInclusionStep_target
    (G : ModuleCat.{u} D ⥤ ChainComplex (ModuleCat.{u} D) ℕ) [G.Additive]
    {U : ModuleCat.{u} D} {V V' : ChainComplex (ModuleCat.{u} D) ℕ}
    (hV : V=V') (i q n : ℕ) (h : i+q=n) (f : U ⟶ V.X q) :
    (G ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).map f ≫
      (RecursiveTotal.bicomplex (fun _ => G) 0 V).ιTotal (ComplexShape.down ℕ) i q n h ≫
      eqToHom (congrArg (fun W => ((RecursiveTotal.bicomplex (fun _ => G) 0 W).total (ComplexShape.down ℕ)).X n) hV) =
    (G ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).map (f ≫ eqToHom (congrArg (fun W => W.X q) hV)) ≫
      (RecursiveTotal.bicomplex (fun _ => G) 0 V').ιTotal (ComplexShape.down ℕ) i q n h := by
  subst V'
  simp
  erw [Category.comp_id]
end General

open DerivedBar.RecursiveTotal
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
variable (N : ModuleCat.{u} D)

theorem leadingIter_prefix (r m : ℕ) (h : m≤r) :
    iter (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) m = iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) m :=
  (leadingBarSequence_prefix k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r m h).trans (innerIter_eq_explicit k D X N m).symm

/-- Literal recursive inclusions depend only on the functors in their prefix. -/
theorem leadingInclusion_prefix_heq (r m n : ℕ) (h : m≤r) (t : Index m n) :
    HEq (inclusion (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) m n t) (inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) m n t) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rcases t with ⟨⟨⟨i,q⟩,hq⟩,t⟩
    have hm : m<r := by omega
    have he := barInclusionStep_heq (leadingBarSequence k D X r m) (BimoduleTensor.twoSidedBarFunctor k D X)
      (by simp only [leadingBarSequence, if_pos hm])
      (leadingSummand_prefix k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r m q (by omega) t)
      (leadingIter_prefix k D X N r m (by omega)) i q n hq
      (inclusion (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) m q t) (inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) m q t)
      (ih q (by omega) t)
    exact he

theorem leadingInclusion_prefix (r m n : ℕ) (h : m≤r) (t : Index m n) :
    inclusion (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) m n t ≫
      eqToHom (congrArg (fun W => W.X n) (leadingIter_prefix k D X N r m h)) =
    eqToHom (leadingSummand_prefix k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r m n h t) ≫ inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) m n t :=
  hom_square_of_heq _ _ _ _ (leadingInclusion_prefix_heq k D X N r m n h t)

/-- The final total agrees with the actual exterior bar on the constant-X prefix. -/
theorem leadingIter_total (r : ℕ) :
    iter (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) = barTotal k D (iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r) :=
  (leadingBarSequence_total k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).trans
    (congrArg (barTotal k D) (innerIter_eq_explicit k D X N r).symm)

theorem leadingSummand_last (r n i q : ℕ) (h : i+q=n) (t : Index r q) :
    summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,h⟩,t⟩ =
      (barFunctor k D ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).obj
        (summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t) := by
  simp only [summand, degreeFunctor, leadingBarSequence, lt_self_iff_false, ite_false]

/-- The exterior inclusion is exactly the free-bar map of the original inner inclusion. -/
theorem leadingInclusion_total (r n i q : ℕ) (h : i+q=n) (t : Index r q) :
    inclusion (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,h⟩,t⟩ ≫
      eqToHom (congrArg (fun W => W.X n) (leadingIter_total k D X N r)) =
    eqToHom (leadingSummand_last k D X N r n i q h t) ≫
    (barFunctor k D ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).map
      (eqToHom (leadingSummand_prefix k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r r q le_rfl t) ≫ inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t) ≫
        (barBicomplex k D (iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r)).ιTotal (ComplexShape.down ℕ) i q n h := by
  have hi := hom_heq_of_square
    (congrArg (fun W => W.X q) (leadingIter_prefix k D X N r r le_rfl))
    (inclusion (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t)
    (eqToHom (leadingSummand_prefix k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r r q le_rfl t) ≫ inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t)
    (leadingInclusion_prefix k D X N r r q le_rfl t)
  have he := barInclusionStep_heq (leadingBarSequence k D X r r) (barFunctor k D)
    (by simp only [leadingBarSequence, lt_self_iff_false, ite_false]) rfl
    (leadingIter_prefix k D X N r r le_rfl) i q n h
    (inclusion (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t)
    (eqToHom (leadingSummand_prefix k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r r q le_rfl t) ≫ inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t) hi
  exact hom_square_of_heq _ _ _ _ he
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.LeadingSupportedComparison ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar DerivedBar.RecursiveTotal

private theorem mapIso_trans_congr {R : Type*} [Ring R]
    (F : ModuleCat R ⥤ ModuleCat R) {U V W Z T : ModuleCat R}
    (e : U ≅ V) (f : V ≅ W) (g : W ≅ Z)
    (j : F.obj Z ≅ T) (j' : F.obj W ≅ T) (h : F.mapIso g ≪≫ j = j') :
    F.mapIso (e ≪≫ (f ≪≫ g)) ≪≫ j = F.mapIso (e ≪≫ f) ≪≫ j' := by
  simpa only [Functor.mapIso_trans, Iso.trans_assoc] using
    congrArg (fun t => F.mapIso (e ≪≫ f) ≪≫ t) h

universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance leadingSupportedComparisonIndexDecidableEq (r n : ℕ) :
    DecidableEq (Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

public def supportedLeadingIso (r n : ℕ) (t : Index (r+1) n) (h : inputDegree (r+1) t=0) :
    summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n t ≅
      ModuleCat.of D (D ⊗[k] patternTerm k D X N (leadingPattern r n t)) := by
  rcases t with ⟨⟨⟨i,q⟩,hq⟩,t⟩
  exact eqToIso (leadingSummand_last k D X N r n i q hq t) ≪≫
    (barFunctor k D ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).mapIso
    (eqToIso (leadingSummand_prefix k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r r q le_rfl t) ≪≫
      supportedInnerIso k D X N r q t h) ≪≫ freeBarPatternIso k D X N i (innerPattern r t)

theorem iso_mpr_source {U U' V : ModuleCat.{u} D} (h : U=U') (e : U' ≅ V) :
    Eq.mpr (congrArg (fun W : ModuleCat D => W ≅ V) h) e = eqToIso h ≪≫ e := by
  subst U'
  simp

theorem leadingSummandIso_explicit (r n i q : ℕ) (hq : i+q=n) (t : Index r q) :
    leadingSummandIso k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n ⟨⟨⟨i,q⟩,hq⟩,t⟩ =
      eqToIso (leadingSummand_last k D X N r n i q hq t) ≪≫
        (barFunctor k D ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).mapIso
          (eqToIso (leadingSummand_prefix k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r r q le_rfl t) ≪≫
            innerSummandIso k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t) ≪≫
          freeBarPatternIso k D X (((Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)).X (inputDegree r t)) i (innerPattern r t) := by
  unfold leadingSummandIso
  change Eq.mpr (congrArg (fun W : ModuleCat D => W ≅
      ModuleCat.of D (D ⊗[k] patternTerm k D X (((Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)).X (inputDegree r t))
        (List.replicate i false ++ innerPattern r t)))
      (leadingSummand_last k D X N r n i q hq t)) _ = _
  erw [iso_mpr_source]
  rfl

theorem supportedLeadingIso_eq (r n : ℕ) (t : Index (r+1) n) (h : inputDegree (r+1) t=0) :
    supportedLeadingIso k D X N r n t h = leadingSummandIso k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t ≪≫
      eqToIso (congrArg (fun V : ModuleCat D => ModuleCat.of D
        (D ⊗[k] patternTerm k D X V (leadingPattern r n t)))
        (show ((Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)).X (inputDegree (r+1) t)=N by rw [h]; rfl)) := by
  rcases t with ⟨⟨⟨i,q⟩,hq⟩,t⟩
  let F := barFunctor k D ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i
  let p := innerPattern r t
  let V := ((Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)).X (inputDegree r t)
  have hv : V=N := by change ((Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)).X (inputDegree r t)=N; rw [show inputDegree r t=0 from h]; rfl
  rw [leadingSummandIso_explicit]
  dsimp only [supportedLeadingIso]
  erw [Iso.trans_assoc]
  congr 1
  change F.mapIso (eqToIso _ ≪≫ supportedInnerIso k D X N r q t h) ≪≫
    freeBarPatternIso k D X N i p =
    F.mapIso (eqToIso _ ≪≫ innerSummandIso k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t) ≪≫ (freeBarPatternIso k D X V i p ≪≫
      eqToIso (congrArg (fun W : ModuleCat D =>
        ModuleCat.of D (patternTerm k D X W (List.replicate (i+1) false ++ p))) hv))
  erw [supportedInnerIso_eq]
  exact mapIso_trans_congr F _ _ _ _ _ (freeBarPatternIso_eqToIso k D X V N hv i p)

theorem supportedLeading_length (r n : ℕ) (t : Index (r+1) n) (h : inputDegree (r+1) t=0) :
    (leadingPattern r n t).length=r+n := by
  have ht := length_leadingPattern r n t
  omega

private theorem innerTotalEmbedding_supported_comp (r q : ℕ) (t : Index r q)
    (h : inputDegree r t = 0) :
    let p := innerPattern r t
    let V := summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t
    let W := ModuleCat.of D (patternTerm k D X N p)
    let e := canonicalLinear k D X N (patternTerm k D X N p) p.length (embed k D X N p)
    (innerTotalEmbedding k D X N r q).comp
      (canonicalRestrict k D V ((iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).X q) (inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t)) =
      (termCast k D X N (supportedInner_length r q t h)).comp
        (e.comp (canonicalRestrict k D V W (supportedInnerIso k D X N r q t h).hom)) := by
  dsimp only
  ext w
  change innerTotalEmbedding k D X N r q ((inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t).hom w) =
    termCast k D X N (supportedInner_length r q t h)
      (canonicalLinear k D X N (patternTerm k D X N (innerPattern r t))
        (innerPattern r t).length (embed k D X N (innerPattern r t))
        ((supportedInnerIso k D X N r q t h).hom.hom w))
  rw [canonicalLinear_apply, innerTotalEmbedding_inclusion]
  exact innerEmbedding_supported k D X N r q t h w

private theorem leadingTotalEmbedding_on_summand (r n i q : ℕ) (hq : i+q=n)
    (t : Index r q)
    (v : summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,hq⟩,t⟩) :
    let g := eqToHom (leadingSummand_prefix k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r r q le_rfl t)
    let v' := (eqToHom (leadingSummand_last k D X N r n i q hq t)).hom v
    let u := ((barFunctor k D ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).map g).hom v'
    ((inclusion (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,hq⟩,t⟩ ≫
      eqToHom (congrArg (fun W => W.X n) (leadingIter_total k D X N r)) ≫
      leadingTotalEmbedding k D X N r n).hom v) =
    outerCast k D X N (show (r+q)+i=r+n by omega)
      (outerBarSuffix k D X N ((iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).X q) (r+q) i
        (innerTotalEmbedding k D X N r q)
        ((((barFunctor k D).map (inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t)).f i).hom u)) := by
  dsimp only
  rw [← Category.assoc, leadingInclusion_total]
  erw [Category.assoc, Category.assoc, leadingTotalEmbedding_ι]
  simp only [Functor.map_comp, Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom]
  rfl

private theorem supportedLeadingIso_apply (r n i q : ℕ) (hq : i+q=n)
    (t : Index r q) (h : inputDegree r t = 0)
    (v : summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,hq⟩,t⟩) :
    let p := innerPattern r t
    let g := eqToHom (leadingSummand_prefix k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r r q le_rfl t)
    let f := (supportedInnerIso k D X N r q t h).hom
    let v' := (eqToHom (leadingSummand_last k D X N r n i q hq t)).hom v
    let u := ((barFunctor k D ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).map g).hom v'
    (supportedLeadingIso k D X N r n ⟨⟨⟨i,q⟩,hq⟩,t⟩ h).hom.hom v =
      (freeBarPatternIso k D X N i p).hom.hom ((((barFunctor k D).map f).f i).hom u) := by
  dsimp only
  simp only [supportedLeadingIso, Iso.trans_hom,
    ModuleCat.hom_comp, LinearMap.comp_apply, eqToIso.hom]
  erw [Iso.trans_hom, Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp]
  rfl

private theorem outerBarSuffix_of_pattern (V : ModuleCat.{u} D) (p : List Bool)
    (f : V ⟶ ModuleCat.of D (patternTerm k D X N p)) (i b m : ℕ)
    (hp : p.length=b) (h₁ : b+i=m) (h₂ : (List.replicate i false ++ p).length=m)
    (v : ((barFunctor k D).obj V).X i) :
    outerCast k D X N h₁
      (outerBarSuffix k D X N V b i
        ((termCast k D X N hp).comp
          ((canonicalLinear k D X N (patternTerm k D X N p) p.length (embed k D X N p)).comp
            (canonicalRestrict k D V (ModuleCat.of D (patternTerm k D X N p)) f))) v) =
    outerCast k D X N h₂
      (AlgebraTensorModule.lTensor D D (embed k D X N (List.replicate i false ++ p))
        ((freeBarPatternIso k D X N i p).hom.hom ((((barFunctor k D).map f).f i).hom v))) := by
  rw [outerBarSuffix_termCast]
  erw [← outerBarSuffix_map k D X N V (ModuleCat.of D (patternTerm k D X N p))
    p.length i (canonicalLinear k D X N (patternTerm k D X N p) p.length
      (embed k D X N p)) f v]
  erw [outerBarSuffix_canonicalLinear k D X N (patternTerm k D X N p) p.length i
    (embed k D X N p)]
  rw [outerEmbed_freeBarPatternIso, outerCast_trans, outerCast_trans]

private theorem outerBarSuffix_supported (r n i q : ℕ) (hq : i+q=n)
    (t : Index r q) (h : inputDegree r t=0)
    (u : ((barFunctor k D).obj (summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t)).X i) :
    outerCast k D X N (show (r+q)+i=r+n by omega)
      (outerBarSuffix k D X N (summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t) (r+q) i
        ((innerTotalEmbedding k D X N r q).comp
          (canonicalRestrict k D (summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t) ((iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).X q)
            (inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t))) u) =
    outerCast k D X N (supportedLeading_length r n ⟨⟨⟨i,q⟩,hq⟩,t⟩ h)
      (AlgebraTensorModule.lTensor D D (embed k D X N (List.replicate i false ++ innerPattern r t))
        ((freeBarPatternIso k D X N i (innerPattern r t)).hom.hom
          ((((barFunctor k D).map (supportedInnerIso k D X N r q t h).hom).f i).hom u))) := by
  let p := innerPattern r t
  let V := summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t
  let W := ModuleCat.of D (patternTerm k D X N p)
  let f : V ⟶ W := (supportedInnerIso k D X N r q t h).hom
  let e := canonicalLinear k D X N (patternTerm k D X N p) p.length (embed k D X N p)
  have hp : p.length=r+q := supportedInner_length r q t h
  have he : (innerTotalEmbedding k D X N r q).comp
      (canonicalRestrict k D V ((iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).X q) (inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t)) =
      (termCast k D X N hp).comp (e.comp (canonicalRestrict k D V W f)) :=
    innerTotalEmbedding_supported_comp k D X N r q t h
  rw [he]
  exact outerBarSuffix_of_pattern k D X N V p f i (r+q) (r+n) hp _ _ u

/-- The leading total embedding on every surviving recursive summand is the
original literal tensor inclusion under the previously constructed coordinates. -/
theorem leadingTotalEmbedding_supported (r n i q : ℕ) (hq : i+q=n) (t : Index r q)
    (h : inputDegree r t=0)
    (v : summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,hq⟩,t⟩) :
    ((inclusion (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟨⟨⟨i,q⟩,hq⟩,t⟩ ≫
      eqToHom (congrArg (fun W => W.X n) (leadingIter_total k D X N r)) ≫
      leadingTotalEmbedding k D X N r n).hom v) =
    outerCast k D X N (supportedLeading_length r n ⟨⟨⟨i,q⟩,hq⟩,t⟩ h)
      (AlgebraTensorModule.lTensor D D (embed k D X N (List.replicate i false ++ innerPattern r t))
        ((supportedLeadingIso k D X N r n ⟨⟨⟨i,q⟩,hq⟩,t⟩ h).hom.hom v)) := by
  let p := innerPattern r t
  let V := summand (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t
  let g : summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t ⟶ V :=
    eqToHom (leadingSummand_prefix k D X (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r r q le_rfl t)
  let v' := (eqToHom (leadingSummand_last k D X N r n i q hq t)).hom v
  let u := (((barFunctor k D ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) i).map g).hom v')
  refine (leadingTotalEmbedding_on_summand k D X N r n i q hq t v).trans ?_
  change outerCast k D X N (show (r+q)+i=r+n by omega)
    (outerBarSuffix k D X N ((iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).X q) (r+q) i (innerTotalEmbedding k D X N r q)
      ((((barFunctor k D).map (inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t)).f i).hom u)) = _
  erw [outerBarSuffix_map]
  change outerCast k D X N _ (outerBarSuffix k D X N V (r+q) i
    ((innerTotalEmbedding k D X N r q).comp
      (canonicalRestrict k D V ((iter (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r).X q) (inclusion (fun _ : ℕ => (BimoduleTensor.twoSidedBarFunctor k D X)) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r q t))) u) = _
  refine (outerBarSuffix_supported k D X N r n i q hq t h u).trans ?_
  exact (congrArg (fun w =>
    outerCast k D X N (supportedLeading_length r n ⟨⟨⟨i,q⟩,hq⟩,t⟩ h)
      (AlgebraTensorModule.lTensor D D (embed k D X N (List.replicate i false ++ p)) w))
    (supportedLeadingIso_apply k D X N r n i q hq t h v)).symm
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.IndexedPatternEmbedding ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar DerivedBar.RecursiveTotal
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance indexedPatternEmbeddingScalarModule (V : ModuleCat.{u} D) :
    Module k V := BimoduleTensor.scalarModule k D V
local instance indexedPatternEmbeddingScalarTower (V : ModuleCat.{u} D) :
    IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance indexedPatternEmbeddingIndexDecidableEq (r n : ℕ) :
    DecidableEq (Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)
local instance indexedPatternEmbeddingInflatedModule : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance indexedPatternEmbeddingInflatedScalarTower : IsScalarTower k (TrivSqZeroExt D X) N :=
  IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

theorem eqToHom_tensor_tmul (L : Type u) [AddCommGroup L] [Module k L]
    (V W : ModuleCat.{u} k) (h : V=W) (x : L) (v : V) :
    (eqToHom (congrArg (fun T : ModuleCat k => ModuleCat.of k (L ⊗[k] T)) h)).hom (x ⊗ₜ[k] v) =
      x ⊗ₜ[k] (eqToHom h).hom v := by
  subst W
  rfl

theorem eqToHom_outer_tmul (V W : ModuleCat.{u} k) (h : V=W) (d : D) (v : V) :
    (eqToHom (congrArg (fun T : ModuleCat k => ModuleCat.of D (D ⊗[k] T)) h)).hom (d ⊗ₜ[k] v) =
      d ⊗ₜ[k] (eqToHom h).hom v := by
  subst W
  rfl

/-- The old indexed inclusion and old list-pattern embedding agree; transports
come solely from the proved equality of their tensor objects and their degrees. -/
theorem indexedInclusion_toList {n r : ℕ} (p : Multibar.Indexed.Shape n r)
    (v : Multibar.Indexed.tensor k D X N p) :
    Multibar.Indexed.inclusion k D X N p v =
      termCast k D X N (Multibar.Indexed.length_toList p)
        (embed k D X N (Multibar.Indexed.toList p)
          ((eqToHom (Multibar.Indexed.tensor_toList k D X N p)).hom v)) := by
  induction p with
  | nil => rfl
  | @base n r p ih =>
    induction v using _oai_tp_inductionOn with
    | tmul d v =>
      change (inl d : (TrivSqZeroExt D X)) ⊗ₜ[k] Multibar.Indexed.inclusion k D X N p v =
        termCast k D X N (show (false :: Multibar.Indexed.toList p).length=n+1 by simp)
          (embed k D X N (false :: Multibar.Indexed.toList p)
            ((eqToHom (congrArg (fun T : ModuleCat k => ModuleCat.of k (D ⊗[k] T))
              (Multibar.Indexed.tensor_toList k D X N p))).hom (d ⊗ₜ[k] v)))
      rw [eqToHom_tensor_tmul k D (Multibar.Indexed.tensor k D X N p)
        (patternTerm k D X N (Multibar.Indexed.toList p))
        (Multibar.Indexed.tensor_toList k D X N p) d v]
      change (inl d : (TrivSqZeroExt D X)) ⊗ₜ[k] Multibar.Indexed.inclusion k D X N p v =
        termCast k D X N (show (false :: Multibar.Indexed.toList p).length=n+1 by simp) ((inl d : (TrivSqZeroExt D X)) ⊗ₜ[k] _)
      rw [ih]
      exact (termCast_tmul k D X N (Multibar.Indexed.length_toList p)
        (by simp) _ _).symm
    | add v w hv hw => simp only [map_add, hv, hw]
  | @ideal n r p ih =>
    induction v using _oai_tp_inductionOn with
    | tmul x v =>
      change (inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] Multibar.Indexed.inclusion k D X N p v =
        termCast k D X N (show (true :: Multibar.Indexed.toList p).length=n+1 by simp)
          (embed k D X N (true :: Multibar.Indexed.toList p)
            ((eqToHom (congrArg (fun T : ModuleCat k => ModuleCat.of k (X ⊗[k] T))
              (Multibar.Indexed.tensor_toList k D X N p))).hom (x ⊗ₜ[k] v)))
      rw [eqToHom_tensor_tmul k X (Multibar.Indexed.tensor k D X N p)
        (patternTerm k D X N (Multibar.Indexed.toList p))
        (Multibar.Indexed.tensor_toList k D X N p) x v]
      change (inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] Multibar.Indexed.inclusion k D X N p v =
        termCast k D X N (show (true :: Multibar.Indexed.toList p).length=n+1 by simp) ((inr x : (TrivSqZeroExt D X)) ⊗ₜ[k] _)
      rw [ih]
      exact (termCast_tmul k D X N (Multibar.Indexed.length_toList p)
        (by simp) _ _).symm
    | add v w hv hw => simp only [map_add, hv, hw]

theorem outerInclusion_toList {n r : ℕ} (p : Multibar.Indexed.Shape n r)
    (v : Multibar.Indexed.outerTensor k D X N p) :
    Multibar.Indexed.outerInclusion k D X N p v =
      outerCast k D X N (Multibar.Indexed.length_toList p)
        (AlgebraTensorModule.lTensor D D (embed k D X N (Multibar.Indexed.toList p))
          ((eqToHom (congrArg (fun T : ModuleCat k => ModuleCat.of D (D ⊗[k] T))
            (Multibar.Indexed.tensor_toList k D X N p))).hom v)) := by
  induction v using _oai_tp_inductionOn with
  | tmul d v =>
    rw [eqToHom_outer_tmul k D (Multibar.Indexed.tensor k D X N p)
      (patternTerm k D X N (Multibar.Indexed.toList p))
      (Multibar.Indexed.tensor_toList k D X N p) d v]
    change d ⊗ₜ[k] Multibar.Indexed.inclusion k D X N p v =
      d ⊗ₜ[k] termCast k D X N _
        (embed k D X N (Multibar.Indexed.toList p)
          ((eqToHom (Multibar.Indexed.tensor_toList k D X N p)).hom v))
    rw [indexedInclusion_toList]
  | add v w hv hw => simp only [map_add, hv, hw]

theorem outerInclusion_pattern {n r : ℕ} (s : Multibar.Indexed.Shape n r)
    (p : List Bool) (hp : Multibar.Indexed.toList s=p)
    (ht : Multibar.Indexed.tensor k D X N s=patternTerm k D X N p)
    (hl : p.length=n) (v : Multibar.Indexed.outerTensor k D X N s) :
    Multibar.Indexed.outerInclusion k D X N s v =
      outerCast k D X N hl (AlgebraTensorModule.lTensor D D (embed k D X N p)
        ((eqToHom (congrArg (fun T : ModuleCat k => ModuleCat.of D (D ⊗[k] T)) ht)).hom v)) := by
  subst p
  exact outerInclusion_toList k D X N s v
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.FlatSupportedAssembly ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar DerivedBar.RecursiveTotal
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance (r n : ℕ) : DecidableEq (Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

public def flatEmbedding (r n : ℕ) : flat (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ⟶
    ModuleCat.of D (D ⊗[k] term k (TrivSqZeroExt D X) N (r+n)) :=
  assemble (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ≫
    eqToHom (congrArg (fun W => W.X n) (leadingIter_total k D X N r)) ≫
      leadingTotalEmbedding k D X N r n

theorem flatEmbedding_lof (r n : ℕ) (t : Index (r+1) n) :
    lof (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n t ≫ flatEmbedding k D X N r n =
      inclusion (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n t ≫
        eqToHom (congrArg (fun W => W.X n) (leadingIter_total k D X N r)) ≫
          leadingTotalEmbedding k D X N r n := by
  rw [flatEmbedding, lof_assemble_assoc]

theorem moduleSummandIso_supported (r n : ℕ)
    (t : {t : Index (r+1) n // inputDegree (r+1) t=0})
    (ht : Multibar.Indexed.tensor k D X N (moduleShapeEquiv r n t)=
      patternTerm k D X N (leadingPattern r n t.val)) :
    moduleSummandIso k D X N r n t = supportedLeadingIso k D X N r n t.val t.property ≪≫
      eqToIso (congrArg (fun V : ModuleCat k => ModuleCat.of D (D ⊗[k] V)) ht.symm) := by
  rw [supportedLeadingIso_eq]
  rfl

theorem flatEmbedding_supported (r n : ℕ)
    (t : {t : Index (r+1) n // inputDegree (r+1) t=0}) :
    lof (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n t.val ≫ flatEmbedding k D X N r n =
      (moduleSummandIso k D X N r n t).hom ≫
        ModuleCat.ofHom (Multibar.Indexed.outerInclusion k D X N (moduleShapeEquiv r n t)) := by
  rw [flatEmbedding_lof]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  let p := leadingPattern r n t.val
  let s := moduleShapeEquiv r n t
  have hp : Multibar.Indexed.toList s=p := moduleShape_toList r n t
  have ht : Multibar.Indexed.tensor k D X N s=patternTerm k D X N p := by
    rw [Multibar.Indexed.tensor_toList, hp]
  have hl : p.length=r+n := supportedLeading_length r n t.val t.property
  have hs := outerInclusion_pattern k D X N s p hp ht hl
    ((moduleSummandIso k D X N r n t).hom.hom v)
  have hc : (eqToHom (congrArg (fun V : ModuleCat k => ModuleCat.of D (D ⊗[k] V)) ht)).hom
      ((moduleSummandIso k D X N r n t).hom.hom v) =
      (supportedLeadingIso k D X N r n t.val t.property).hom.hom v := by
    rw [moduleSummandIso_supported k D X N r n t ht]
    simp only [Iso.trans_hom, eqToIso.hom, ModuleCat.hom_comp, LinearMap.comp_apply]
    have he := congrArg (fun f => f.hom
      ((supportedLeadingIso k D X N r n t.val t.property).hom.hom v))
      (eqToHom_trans (congrArg (fun V : ModuleCat k => ModuleCat.of D (D ⊗[k] V)) ht.symm)
        (congrArg (fun V : ModuleCat k => ModuleCat.of D (D ⊗[k] V)) ht))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, eqToHom_refl,
      ModuleCat.hom_id, LinearMap.id_apply] using he
  rw [hc] at hs
  change _ = Multibar.Indexed.outerInclusion k D X N s ((moduleSummandIso k D X N r n t).hom.hom v)
  rw [hs]
  rcases t with ⟨⟨⟨⟨i,q⟩,hq⟩,t⟩,h⟩
  exact leadingTotalEmbedding_supported k D X N r n i q hq t h v
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.BlockCoordinateGenerators ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.RecursiveTotal
universe u
section Congr
variable {D : Type u} [Ring D]
variable {I : Type} [DecidableEq I] (V W : I → ModuleCat.{u} D)
  (e : ∀ i, V i ≅ W i)

theorem congrLinearEquiv_symm_lof (i : I) (v : W i) :
    (DirectSum.congrLinearEquiv (fun i => (e i).toLinearEquiv)).symm
      (DirectSum.lof D I (fun i => W i) i v) =
    DirectSum.lof D I (fun i => V i) i ((e i).inv.hom v) := by
  change DirectSum.lmap (fun i => (e i).toLinearEquiv.symm.toLinearMap)
    (DirectSum.lof D I (fun i => W i) i v) = _
  rw [DirectSum.lmap_lof]
  rfl
end Congr

variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (N : ModuleCat.{u} D) : Module k N := BimoduleTensor.scalarModule k D N
local instance (N : ModuleCat.{u} D) : IsScalarTower k D N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat.{u} D)
local instance (r n : ℕ) : DecidableEq (Index r n) := Classical.decEq _
local instance (r n : ℕ) : DecidableEq (Multibar.Indexed.Shape r n) := Classical.decEq _

/-- The inverse coordinate map on a literal block generator is exactly its
recursive tensor inclusion, with the proved tensor-coordinate isomorphism. -/
theorem moduleFlatCoordinates_inv_lof (r n : ℕ) (p : Multibar.Indexed.Shape (r+n) r) :
    ModuleCat.ofHom (DirectSum.lof D (Multibar.Indexed.Shape (r+n) r)
      (Multibar.Indexed.outerTensor k D X N) p) ≫ (moduleFlatCoordinates k D X N r n).inv =
    (reindexedModuleSummandIso k D X N r n p).inv ≫
      lof (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ((moduleShapeEquiv r n).symm p).val := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  dsimp only [moduleFlatCoordinates]
  erw [Iso.trans_inv, Iso.trans_inv]
  simp only [ModuleCat.hom_comp,
    LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  erw [congrLinearEquiv_symm_lof, DirectSum.lequivCongrLeft_symm_lof]
  simp only [supportIso]
  exact DirectSum.toModule_lof D
    (N := flat (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n)
    (M := fun t : {t : Index (r+1) n // inputDegree (r+1) t=0} =>
      summand (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n t.val)
    ((moduleShapeEquiv r n).symm p) ((reindexedModuleSummandIso k D X N r n p).inv.hom v)

/-- The same inverse map into the actual leading total; this is the concrete
map to use when comparing the literal parity faces with the recursive total. -/
theorem leadingModuleCoordinates_inv_lof (r n : ℕ) (p : Multibar.Indexed.Shape (r+n) r) :
    ModuleCat.ofHom (DirectSum.lof D (Multibar.Indexed.Shape (r+n) r)
      (Multibar.Indexed.outerTensor k D X N) p) ≫ (moduleFlatCoordinates k D X N r n).inv ≫
      assemble (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n =
    (reindexedModuleSummandIso k D X N r n p).inv ≫
      inclusion (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ((moduleShapeEquiv r n).symm p).val := by
  erw [← Category.assoc, moduleFlatCoordinates_inv_lof, Category.assoc, lof_assemble]

/-- Full horizontal-plus-signed-vertical formula on each actual Shape summand.
The index is obtained by the proved inverse parsing, not an assumed correspondence. -/
theorem indexedDifferential_on_block (r n : ℕ)
    (p : Multibar.Indexed.Shape (r+(n+1)) r) :
    let t := ((moduleShapeEquiv r (n+1)).symm p).val
    ModuleCat.ofHom (DirectSum.lof D (Multibar.Indexed.Shape (r+(n+1)) r)
      (Multibar.Indexed.outerTensor k D X N) p) ≫ indexedDifferential k D X N r n =
    (reindexedModuleSummandIso k D X N r (n+1) p).inv ≫
      (horizontal (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t.1.val.1 t.1.val.2 t.1.property t.2 +
       vertical (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n t.1.val.1 t.1.val.2 t.1.property t.2
         (differential (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r)) ≫
      (moduleFlatCoordinates k D X N r n).hom := by
  dsimp only
  erw [indexedDifferential, ← Category.assoc, moduleFlatCoordinates_inv_lof, Category.assoc]
  simp only [flatLeadingMultibar, flatComplex, ChainComplex.of_d]
  congr 1
  let t := ((moduleShapeEquiv r (n+1)).symm p).val
  exact lof_differential_succ_assoc (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) r n
    t.1.val.1 t.1.val.2 t.1.property t.2 (moduleFlatCoordinates k D X N r n).hom
end DerivedBar.RecursiveTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.IndexedAssemblyComparison ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar DerivedBar.RecursiveTotal

private theorem assembly_eq {C : Type*} [Category C] {A B V W U T : C}
    {l : A ⟶ B} {e : B ⟶ V} {f : V ⟶ W} {i : A ⟶ U}
    {s : U ⟶ V} {a : U ⟶ T} {b : T ⟶ W} {t : A ⟶ W} {u : B ⟶ W}
    (h₁ : l ≫ e = i ≫ s) (h₂ : s ≫ f = a ≫ b)
    (h₃ : i ≫ a ≫ b = t) (h₄ : l ≫ u = t) : l ≫ e ≫ f = l ≫ u := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, h₃, h₄]

universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance indexedAssemblyComparisonIndexDecidableEq (r n : ℕ) :
    DecidableEq (Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

local instance indexedAssemblyComparisonShapeDecidableEq (n r : ℕ) :
    DecidableEq (Multibar.Indexed.Shape n r) := Classical.decEq _

public def shapeAssembly (r n : ℕ) : indexedModule k D X N r n ⟶
    ModuleCat.of D (D ⊗[k] term k (TrivSqZeroExt D X) N (r+n)) :=
  ModuleCat.ofHom ((SquareZero.twoSidedWeight k D X N (r+n) r).subtype.comp
    (Multibar.Indexed.decomposition k D X N (r+n) r).toLinearMap)

theorem shapeAssembly_injective (r n : ℕ) : Function.Injective (shapeAssembly k D X N r n).hom := by
  intro v w h
  exact (Multibar.Indexed.decomposition k D X N (r+n) r).injective (Subtype.ext h)

theorem shapeAssembly_lof (r n : ℕ) (p : Multibar.Indexed.Shape (r+n) r) :
    ModuleCat.ofHom (DirectSum.lof D _ (Multibar.Indexed.outerTensor k D X N) p) ≫
      shapeAssembly k D X N r n = ModuleCat.ofHom (Multibar.Indexed.outerInclusion k D X N p) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change (Multibar.Indexed.assemble k D X N (r+n) r
    (DirectSum.lof D _ _ p v)).val = _
  simp only [Multibar.Indexed.assemble, DirectSum.toModule_lof, LinearMap.codRestrict_apply]
  rfl

theorem outerInclusion_eqToHom {n r : ℕ} (p q : Multibar.Indexed.Shape n r) (h : p=q) :
    eqToHom (congrArg (fun t => ModuleCat.of D (Multibar.Indexed.outerTensor k D X N t)) h) ≫
      ModuleCat.ofHom (Multibar.Indexed.outerInclusion k D X N q) =
    ModuleCat.ofHom (Multibar.Indexed.outerInclusion k D X N p) := by
  subst q
  simp

theorem reindexedModuleSummand_assembly (r n : ℕ) (p : Multibar.Indexed.Shape (r+n) r) :
    (reindexedModuleSummandIso k D X N r n p).inv ≫
      (moduleSummandIso k D X N r n ((moduleShapeEquiv r n).symm p)).hom ≫
        ModuleCat.ofHom (Multibar.Indexed.outerInclusion k D X N
          (moduleShapeEquiv r n ((moduleShapeEquiv r n).symm p))) =
    ModuleCat.ofHom (Multibar.Indexed.outerInclusion k D X N p) := by
  simp only [reindexedModuleSummandIso, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
  exact outerInclusion_eqToHom k D X N _ _ ((moduleShapeEquiv r n).apply_symm_apply p).symm

/-- The new embedding is exactly the old Shape assembly after the old inverse
coordinates. No new differential or replacement coordinate system is used. -/
theorem moduleFlatCoordinates_inv_flatEmbedding (r n : ℕ) :
    (moduleFlatCoordinates k D X N r n).inv ≫ flatEmbedding k D X N r n =
      shapeAssembly k D X N r n := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro p
  change (ModuleCat.ofHom (DirectSum.lof D _ (Multibar.Indexed.outerTensor k D X N) p) ≫
    (moduleFlatCoordinates k D X N r n).inv ≫ flatEmbedding k D X N r n).hom =
    (ModuleCat.ofHom (DirectSum.lof D _ (Multibar.Indexed.outerTensor k D X N) p) ≫
      shapeAssembly k D X N r n).hom
  apply congrArg ModuleCat.Hom.hom
  exact assembly_eq (moduleFlatCoordinates_inv_lof k D X N r n p)
    (flatEmbedding_supported k D X N r n ((moduleShapeEquiv r n).symm p))
    (reindexedModuleSummand_assembly k D X N r n p) (shapeAssembly_lof k D X N r n p)

theorem flatEmbedding_coordinates (r n : ℕ) : flatEmbedding k D X N r n =
    (moduleFlatCoordinates k D X N r n).hom ≫ shapeAssembly k D X N r n := by
  apply (cancel_epi (moduleFlatCoordinates k D X N r n).inv).mp
  rw [moduleFlatCoordinates_inv_flatEmbedding, Iso.inv_hom_id_assoc]
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.SignedBlockExplicit ===
section
namespace OAI
open CategoryTheory TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.SquareZero
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]
  [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]
variable (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = (0 : N))

include hN in
/-- The explicit faces equal the conjugated ordinary faces; this is a theorem,
not the definition of the independent differential. -/
theorem multibarTwoSided_eq_conjugate (n r : ℕ)
    {z : D ⊗[k] term k (TrivSqZeroExt D X) N (n+1)} (hz : z ∈ twoSidedWeight k D X N (n+1) r) :
    multibarTwoSidedDifferential k D X N n z =
      (-1 : k)^r • twoSidedSignedProjection k D X N n r
        (twoSidedDifferential k (TrivSqZeroExt D X) D N (fstHom k D X) n
          (twoSidedSignedProjection k D X N (n+1) r z)) := by
  have h := multibarTwoSided_sign k D X N hN n r (twoSidedSignedProjection_mem hz)
  rw [twoSidedSignedProjection_sq hz] at h
  exact h

include hN in
theorem multibarTwoSided_mem (n r : ℕ)
    {z : D ⊗[k] term k (TrivSqZeroExt D X) N (n+1)} (hz : z ∈ twoSidedWeight k D X N (n+1) r) :
    multibarTwoSidedDifferential k D X N n z ∈ twoSidedWeight k D X N n r := by
  rw [multibarTwoSided_eq_conjugate k D X N hN n r hz]
  exact (twoSidedWeight k D X N n r).restrictScalars k |>.smul_mem _
    (twoSidedSignedProjection_mem (twoSidedDifferential_mem hN n r
      (twoSidedSignedProjection_mem hz)))

include hN in
theorem multibarTwoSided_shifted (n r : ℕ)
    {z : D ⊗[k] term k (TrivSqZeroExt D X) N (n+1)} (hz : z ∈ twoSidedWeight k D X N (n+1) r) :
    (-1 : k)^r • multibarTwoSidedDifferential k D X N n z =
      twoSidedSignedProjection k D X N n r
        (twoSidedDifferential k (TrivSqZeroExt D X) D N (fstHom k D X) n
          (twoSidedSignedProjection k D X N (n+1) r z)) := by
  rw [multibarTwoSided_eq_conjugate k D X N hN n r hz, smul_smul, ← mul_pow]
  simp

/-- Restriction of the independently defined literal faces to count r. -/
public def multibarCountDifferential (n r : ℕ) :
    twoSidedWeight k D X N (n+1) r →ₗ[D] twoSidedWeight k D X N n r :=
  (multibarTwoSidedDifferential k D X N n).restrict
    (fun _ hz => multibarTwoSided_mem k D X N hN n r hz)

/-- There is no outgoing differential from an all-X word, or below its count.
The ordinary r=0 degree-zero boundary is supplied by the chain shape. -/
theorem multibarCountDifferential_zero_of_lt (n r : ℕ) (hn : n < r) :
    multibarCountDifferential k D X N hN n r = 0 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  have hz := (multibarCountDifferential k D X N hN n r z).property
  exact (show twoSidedWeight k D X N n r ≤ ⊥ from
    le_of_eq (twoSidedWeight_eq_bot_of_lt hn)) hz

end DerivedBar.SquareZero
namespace DerivedBar.Multibar.Indexed
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]
  [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]
variable (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = (0 : N))

/-- Literal multibar faces on the direct sum of actual tensor blocks, with the
[r] sign. Only the degreewise tensor decomposition is used for coordinates. -/
public def explicitBlockDifferential (n r : ℕ) :
    (⨁ p : Shape (n+1) r, outerTensor k D X N p) →ₗ[D]
      (⨁ p : Shape n r, outerTensor k D X N p) :=
  (decomposition k D X N n r).symm.toLinearMap.comp
    (((-1 : k)^r • SquareZero.multibarCountDifferential k D X N hN n r).comp
      (decomposition k D X N (n+1) r).toLinearMap)

/-- The previously transported signed differential is identified with independent
literal faces, including the endpoint and square-zero empty-block cases. -/
theorem blockDifferential_eq_explicit (n r : ℕ) :
    blockDifferential k D X N hN n r = explicitBlockDifferential k D X N hN n r := by
  apply LinearMap.ext
  intro z
  apply (decomposition k D X N n r).injective
  apply Subtype.ext
  change ((decomposition k D X N n r)
    ((decomposition k D X N n r).symm
      ((SquareZero.signEquiv k D X N n r).symm
        (((SquareZero.twoSidedWeightComplex k D X N hN r).d (n+1) n).hom
          (SquareZero.signEquiv k D X N (n+1) r (decomposition k D X N (n+1) r z)))))).val =
    ((decomposition k D X N n r) ((decomposition k D X N n r).symm
      (((-1 : k)^r • SquareZero.multibarCountDifferential k D X N hN n r)
        (decomposition k D X N (n+1) r z)))).val
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [SquareZero.twoSidedWeightComplex, ChainComplex.of_d, ModuleCat.hom_ofHom]
  exact (SquareZero.multibarTwoSided_shifted k D X N hN n r
    (decomposition k D X N (n+1) r z).property).symm

/-- Square-zero follows after identifying the independent differential with the
verified chain differential; no transported differential was used to define it. -/
theorem explicitBlockDifferential_sq (n r : ℕ) :
    (explicitBlockDifferential k D X N hN n r).comp
      (explicitBlockDifferential k D X N hN (n+1) r) = 0 := by
  rw [← blockDifferential_eq_explicit, ← blockDifferential_eq_explicit]
  exact blockDifferential_sq k D X N hN n r

theorem explicitBlockDifferential_zero_of_lt (n r : ℕ) (hn : n < r) :
    explicitBlockDifferential k D X N hN n r = 0 := by
  unfold explicitBlockDifferential
  rw [SquareZero.multibarCountDifferential_zero_of_lt k D X N hN n r hn]
  simp
end DerivedBar.Multibar.Indexed

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.GlobalIndexedComparison ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar DerivedBar.RecursiveTotal
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat.{u} D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance globalIndexedComparisonIndexDecidableEq (r n : ℕ) :
    DecidableEq (Index r n) := Classical.decEq _
variable (N : ModuleCat.{u} D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)

theorem eqToHom_chain_d {Y W : ChainComplex (ModuleCat.{u} D) ℕ}
    (h : Y=W) (i j : ℕ) :
    Y.d i j ≫ eqToHom (congrArg (fun T => T.X j) h) =
      eqToHom (congrArg (fun T => T.X i) h) ≫ W.d i j := by
  subst W
  simp

theorem eqToHom_chain_d_assoc {Y W : ChainComplex (ModuleCat.{u} D) ℕ}
    (h : Y=W) (i j : ℕ) {Z₀ : ModuleCat.{u} D} (g : W.X j ⟶ Z₀) :
    Y.d i j ≫ eqToHom (congrArg (fun T => T.X j) h) ≫ g =
      eqToHom (congrArg (fun T => T.X i) h) ≫ W.d i j ≫ g := by
  subst W; simp

/-- The full leading comparison transferred through the actual flattening. -/
theorem flatEmbedding_differential (r n : ℕ) :
    flatEmbedding k D X N r (n+1) ≫
      ModuleCat.ofHom (SquareZero.multibarTwoSidedDifferential k D X N (r+n)) =
    RecursiveTotal.differential (leadingBarSequence k D X r) (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N) (r+1) n ≫ flatEmbedding k D X N r n := by
  simp only [flatEmbedding, Category.assoc, leadingTotalEmbedding_differential]
  rw [← eqToHom_chain_d_assoc (h := leadingIter_total k D X N r)]
  rw [← Category.assoc, ← differential_assemble, Category.assoc]

private theorem conjugated_differential_comp {C : Type*} [Category C]
    {S₁ S₀ T₁ T₀ V₁ V₀ : C} (a : T₁ ⟶ S₁) (b : S₀ ⟶ T₀)
    (d : S₁ ⟶ S₀) (δ : V₁ ⟶ V₀) (s₁ : T₁ ⟶ V₁) (s₀ : T₀ ⟶ V₀)
    (f₁ : S₁ ⟶ V₁) (f₀ : S₀ ⟶ V₀)
    (h₀ : f₀ = b ≫ s₀) (h₁ : a ≫ f₁ = s₁) (hd : f₁ ≫ δ = d ≫ f₀) :
    (a ≫ d ≫ b) ≫ s₀ = s₁ ≫ δ := by
  rw [Category.assoc, Category.assoc, ← h₀, ← hd, ← Category.assoc, h₁]

/-- The original Shape differential intertwines the independently defined literal
parity faces through the original tensor-block assembly. -/
theorem indexedDifferential_assembly (r n : ℕ) :
    indexedDifferential k D X N r n ≫ shapeAssembly k D X N r n =
      shapeAssembly k D X N r (n+1) ≫
        ModuleCat.ofHom (SquareZero.multibarTwoSidedDifferential k D X N (r+n)) := by
  simp only [indexedDifferential, flatLeadingMultibar, flatComplex, ChainComplex.of_d]
  exact conjugated_differential_comp _ _ _ _ _ _ _ _
    (flatEmbedding_coordinates k D X N r n)
    (moduleFlatCoordinates_inv_flatEmbedding k D X N r (n+1))
    (flatEmbedding_differential k D X N r n)

theorem inflated_ideal_zero (x : X) (v : N) : (inr x : (TrivSqZeroExt D X)) • v=0 := by
  change (0:D) • v=0
  exact zero_smul D v

/-- The global comparison identifies the independently defined recursive differential,
Shape coordinates, signed block differential, and both sign identities. -/
theorem globalIndexedComparison (r n : ℕ) :
    (indexedDifferential k D X N r n).hom =
      (-1:k)^r • Multibar.Indexed.blockDifferential k D X N
        (fun x v => inflated_ideal_zero D X N x v) (r+n) r := by
  apply LinearMap.ext
  intro v
  apply shapeAssembly_injective k D X N r n
  have hd := congrArg (fun f => f.hom v) (indexedDifferential_assembly k D X N r n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hd
  rw [hd]
  rw [Multibar.Indexed.blockDifferential_eq_explicit]
  change SquareZero.multibarTwoSidedDifferential k D X N (r+n)
      (Multibar.Indexed.decomposition k D X N (r+(n+1)) r v).val =
    (Multibar.Indexed.decomposition k D X N (r+n) r
      ((-1:k)^r • ((Multibar.Indexed.decomposition k D X N (r+n) r).symm
        ((-1:k)^r • SquareZero.multibarCountDifferential k D X N
          (fun x v => inflated_ideal_zero D X N x v) (r+n) r
          (Multibar.Indexed.decomposition k D X N (r+(n+1)) r v))))).val
  have hs := ((Multibar.Indexed.decomposition k D X N (r+n) r).toLinearMap.restrictScalars k).map_smul
    ((-1:k)^r) ((Multibar.Indexed.decomposition k D X N (r+n) r).symm
        ((-1:k)^r • SquareZero.multibarCountDifferential k D X N
          (fun x v => inflated_ideal_zero D X N x v) (r+n) r
          (Multibar.Indexed.decomposition k D X N (r+(n+1)) r v)))
  change Multibar.Indexed.decomposition k D X N (r+n) r (_ • _) =
    _ • Multibar.Indexed.decomposition k D X N (r+n) r _ at hs
  rw [hs, LinearEquiv.apply_symm_apply, smul_smul, ← mul_pow]
  simp only [neg_one_mul, neg_neg, one_pow, one_smul]
  rfl
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.StrictSupportExtension ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
namespace DerivedBar
universe u v w w'
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c') [e.IsRelIff] (K : HomologicalComplex C c')
  [K.IsStrictlySupported e]

/-- Actual component isomorphisms for extension after restriction of a complex
which is already zero outside the index embedding. -/
public def supportedExtensionXIso (j : ι') : ((K.restriction e).extend e).X j ≅ K.X j := by
  classical
  exact if h : ∃ i, e.f i=j then
    (K.restriction e).extendXIso e h.choose_spec ≪≫ K.restrictionXIso e h.choose_spec
  else
    ((K.restriction e).isZero_extend_X e j (not_exists.mp h)).iso
      (K.isZero_X_of_isStrictlySupported e j (not_exists.mp h))

theorem supportedExtensionXIso_image (i : ι) (j : ι') (hi : e.f i=j) :
    supportedExtensionXIso e K j =
      (K.restriction e).extendXIso e hi ≪≫ K.restrictionXIso e hi := by
  classical
  unfold supportedExtensionXIso
  split_ifs with h
  · have hh : h.choose=i := e.injective_f (h.choose_spec.trans hi.symm)
    subst i
    rfl
  · exact (h ⟨i,hi⟩).elim

/-- The genuine chain isomorphism, including all boundary differentials. -/
public def strictSupportExtensionIso : (K.restriction e).extend e ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (supportedExtensionXIso e K) (by
    intro i' j' hij
    classical
    by_cases hi : ∃ i, e.f i=i'
    · by_cases hj : ∃ j, e.f j=j'
      · obtain ⟨i,hi⟩ := hi
        obtain ⟨j,hj⟩ := hj
        rw [supportedExtensionXIso_image e K i i' hi, supportedExtensionXIso_image e K j j' hj,
          extend_d_eq _ e hi hj, restriction_d_eq _ e hi hj]
        simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      · exact (K.isZero_X_of_isStrictlySupported e j' (not_exists.mp hj)).eq_of_tgt _ _
    · exact ((K.restriction e).isZero_extend_X e i' (not_exists.mp hi)).eq_of_src _ _)
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.IntegerCountRestriction ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt HomologicalComplex
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar DerivedBar.RecursiveTotal
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance integerCountRestrictionScalarModule (V : ModuleCat D) : Module k V :=
  BimoduleTensor.scalarModule k D V
local instance integerCountRestrictionScalarTower (V : ModuleCat D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance integerCountRestrictionIndexDecidableEq (r n : ℕ) :
    DecidableEq (Index r n) := Classical.decEq _
local instance integerCountRestrictionShapeDecidableEq (n r : ℕ) :
    DecidableEq (Multibar.Indexed.Shape n r) := Classical.decEq _
variable (N : ModuleCat D)
local instance integerCountRestrictionInflatedModule : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance integerCountRestrictionInflatedScalarTower : IsScalarTower k (TrivSqZeroExt D X) N :=
  IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)


/-- The actual integer cochain count complex shifted by -r. -/
public def deshiftedCount (r : ℕ) : CochainComplex (ModuleCat D) ℤ :=
  ((integerExtension D).obj ((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r))⟦-(r:ℤ)⟧

public def deshiftedCountRestriction (r : ℕ) : ChainComplex (ModuleCat D) ℕ :=
  (deshiftedCount k D X N r).restriction ComplexShape.embeddingDownNat

public def deshiftedCountXIso (r n : ℕ) : (deshiftedCountRestriction k D X N r).X n ≅
    indexedModule k D X N r n :=
  ((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r).extendXIso ComplexShape.embeddingDownNat
    (show (ComplexShape.embeddingDownNat).f (r+n) = (ComplexShape.embeddingDownNat).f n + -(r:ℤ) by change -((r+n:ℕ):ℤ) = -(n:ℤ) + -(r:ℤ); push_cast; omega)

theorem units_hom_apply (V W : ModuleCat.{u} D) (s : ℤˣ) (f : V ⟶ W) (v : V) :
    (s • f).hom v = s • f.hom v := by
  change ((s:ℤ) • f).hom v = (s:ℤ) • f.hom v
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply]

/-- The standard unit-valued cochain shift sign is the proved count sign. -/
theorem deshiftedCount_sign (r n : ℕ) :
    (-(r:ℤ)).negOnePow • ((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r).d (r+(n+1)) (r+n) = indexedDifferential k D X N r n := by
  have hd : ((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r).d (r+(n+1)) (r+n) =
      ModuleCat.ofHom (Multibar.Indexed.blockDifferential k D X N (inflated_ideal_zero D X N) (r+n) r) := by
    change ChainComplex.of.d
      (fun m => ModuleCat.of D (⨁ p : Multibar.Indexed.Shape m r, Multibar.Indexed.outerTensor k D X N p))
      (fun m => ModuleCat.ofHom (Multibar.Indexed.blockDifferential k D X N
        (inflated_ideal_zero D X N) m r)) ((r+n)+1) (r+n) = _
    exact ChainComplex.of_d _ _ (r+n)
  rw [hd]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  erw [units_hom_apply]
  erw [globalIndexedComparison]
  change (-(r:ℤ)).negOnePow •
      Multibar.Indexed.blockDifferential k D X N (inflated_ideal_zero D X N) (r+n) r v =
    (-1:k)^r •
      Multibar.Indexed.blockDifferential k D X N (inflated_ideal_zero D X N) (r+n) r v
  have hu : (r:ℤ).negOnePow = (-1:ℤˣ)^r := by
    apply Units.ext
    simpa using Int.coe_negOnePow_natCast r
  rw [Int.negOnePow_neg, hu]
  exact totalSign_smul k (⨁ p : Multibar.Indexed.Shape (r+n) r, Multibar.Indexed.outerTensor k D X N p) r
    (Multibar.Indexed.blockDifferential k D X N (inflated_ideal_zero D X N) (r+n) r v)

theorem deshiftedCount_d (r n : ℕ) :
    (deshiftedCountRestriction k D X N r).d (n+1) n =
      (deshiftedCountXIso k D X N r (n+1)).hom ≫ indexedDifferential k D X N r n ≫
        (deshiftedCountXIso k D X N r n).inv := by
  change (-(r:ℤ)).negOnePow • (((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r).extend ComplexShape.embeddingDownNat).d ((ComplexShape.embeddingDownNat).f (n+1) + -(r:ℤ)) ((ComplexShape.embeddingDownNat).f n + -(r:ℤ)) = _
  rw [extend_d_eq ((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r) ComplexShape.embeddingDownNat
    (show (ComplexShape.embeddingDownNat).f (r+(n+1))=(ComplexShape.embeddingDownNat).f (n+1) + -(r:ℤ) by change -((r+(n+1):ℕ):ℤ) = -((n+1:ℕ):ℤ) + -(r:ℤ); push_cast; omega)
    (show (ComplexShape.embeddingDownNat).f (r+n)=(ComplexShape.embeddingDownNat).f n + -(r:ℤ) by change -((r+n:ℕ):ℤ) = -(n:ℤ) + -(r:ℤ); push_cast; omega)]
  rw [← deshiftedCount_sign]
  erw [CategoryTheory.Linear.units_smul_comp, CategoryTheory.Linear.comp_units_smul]
  rfl

/-- A genuine chain isomorphism using the standard integer shift differential,
not a newly stipulated shift or transported count differential. -/
public def indexedDeshiftedCountIso (r : ℕ) : indexedMultibar k D X N r ≅
    deshiftedCountRestriction k D X N r :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (deshiftedCountXIso k D X N r n).symm) (by
      intro i j hij
      change j+1=i at hij
      subst i
      rw [deshiftedCount_d]
      simp only [Iso.symm_hom]
      erw [Iso.inv_hom_id_assoc]
      simp only [indexedMultibar, ChainComplex.of_d])
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.IntegerCountShift ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar DerivedBar.RecursiveTotal
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance (r n : ℕ) : DecidableEq (Index r n) := Classical.decEq _
local instance (n r : ℕ) : DecidableEq (Multibar.Indexed.Shape n r) := Classical.decEq _
variable (N : ModuleCat D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)


theorem shapeCount_le {n r : ℕ} (p : Multibar.Indexed.Shape n r) : r≤n := by
  induction p <;> omega

theorem signedBlock_isZero_of_lt (n r : ℕ) (h : n<r) : IsZero (((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r).X n) := by
  have : IsEmpty (Multibar.Indexed.Shape n r) :=
    ⟨fun shape => (Nat.not_le_of_lt h) (shapeCount_le shape)⟩
  change IsZero (ModuleCat.of D (⨁ p : Multibar.Indexed.Shape n r, Multibar.Indexed.outerTensor k D X N p))
  exact ModuleCat.isZero_of_subsingleton _

/-- The actual -r-shifted count complex is strictly zero in positive cochain
degrees, including the range cut off by the lower count bound. -/
theorem deshiftedCount_isZero_positive (r : ℕ) (j : ℤ) (hj : 0<j) :
    IsZero ((deshiftedCount k D X N r).X j) := by
  change IsZero ((((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r).extend ComplexShape.embeddingDownNat).X (j + -(r:ℤ)))
  by_cases hle : j + -(r:ℤ) ≤ 0
  · let n := (-(j + -(r:ℤ))).toNat
    have hn : (ComplexShape.embeddingDownNat).f n=j + -(r:ℤ) := by
      change -(n:ℤ)=j + -(r:ℤ)
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hnr : n<r := by
      change -(n:ℤ)=j + -(r:ℤ) at hn
      omega
    exact (signedBlock_isZero_of_lt k D X N n r hnr).of_iso (((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r).extendXIso ComplexShape.embeddingDownNat hn)
  · exact ((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r).isZero_extend_X ComplexShape.embeddingDownNat _ (fun i hi => by
      change -(i:ℤ)=j + -(r:ℤ) at hi
      omega)

public instance deshiftedCount_strictSupport (r : ℕ) : (deshiftedCount k D X N r).IsStrictlySupported ComplexShape.embeddingDownNat where
  isZero j hj := deshiftedCount_isZero_positive k D X N r j (by
    by_contra h
    have hle : j≤0 := by omega
    apply hj (-j).toNat
    change -((-j).toNat:ℤ)=j
    rw [Int.toNat_of_nonneg (by omega)]
    omega)

/-- Extension of the genuine recursive complex is the actual -r shift of
the count complex. Strict support, not truncation by assumption, supplies the inverse. -/
public def integerIndexedDeshiftedCountIso (r : ℕ) :
    (integerExtension D).obj (indexedMultibar k D X N r) ≅ deshiftedCount k D X N r :=
  (integerExtension D).mapIso (indexedDeshiftedCountIso k D X N r) ≪≫
    strictSupportExtensionIso ComplexShape.embeddingDownNat (deshiftedCount k D X N r)

/-- The manuscript's actual [r] cochain shift of the indexed recursive bar
is isomorphic to the entire signed count complex. -/
public def integerIndexedCountShiftIso (r : ℕ) :
    ((integerExtension D).obj (indexedMultibar k D X N r))⟦(r:ℤ)⟧ ≅
      (integerExtension D).obj ((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r) :=
  (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat D) ℤ) (r:ℤ)).mapIso
    (integerIndexedDeshiftedCountIso k D X N r) ≪≫
      ((CategoryTheory.shiftFunctorAdd' (CochainComplex (ModuleCat D) ℤ) (-(r:ℤ)) (r:ℤ) 0 (by omega)).symm.app
        ((integerExtension D).obj ((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r))) ≪≫
      (CategoryTheory.shiftFunctorZero (CochainComplex (ModuleCat D) ℤ) ℤ).app ((integerExtension D).obj ((Multibar.Indexed.signedBlockComplex k D X N (inflated_ideal_zero D X N)) r))
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.DerivedCountShift ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar DerivedBar.RecursiveTotal
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance derivedCountShiftIndexDecidableEq (r n : ℕ) :
    DecidableEq (Index r n) := Classical.decEq _
local instance derivedCountShiftShapeDecidableEq (n r : ℕ) :
    DecidableEq (Multibar.Indexed.Shape n r) := Classical.decEq _
variable (N : ModuleCat D)
local instance : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)


/-- Identification with the original count subcomplex, using the actual integer
cochain shift and the already verified component sign involution. -/
public def integerIndexedWeightShiftIso (r : ℕ) :
    ((integerExtension D).obj (indexedMultibar k D X N r))⟦(r:ℤ)⟧ ≅
      (integerExtension D).obj (SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N) r) :=
  integerIndexedCountShiftIso k D X N r ≪≫
    (integerExtension D).mapIso (Multibar.Indexed.signedBlockIso k D X N (inflated_ideal_zero D X N) r)

local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- Each original count summand is the genuine [r] shift of the constructed
finite derived tensor iterate. -/
public def derivedIterateWeightShiftIso (r : ℕ) :
    ((chainToIntegerDerived D).obj
      ((derivedTensorIterate k D X r).obj ((chainQ D).obj (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N))))⟦(r:ℤ)⟧ ≅
    (integerQ D).obj (SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N) r) :=
  (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{u} D)) (r:ℤ)).mapIso
    (integerDerivedIterateIndexedIso D k X N r) ≪≫
      ((DerivedCategory.Q.commShiftIso (r:ℤ)).symm.app
        ((integerExtension D).obj (indexedMultibar k D X N r))) ≪≫
      DerivedCategory.Q.mapIso (integerIndexedWeightShiftIso k D X N r)
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.IntegerCountObject ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
open DerivedBar.Multibar DerivedBar.RecursiveTotal
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance integerCountScalarModule (V : ModuleCat D) : Module k V :=
  BimoduleTensor.scalarModule k D V
local instance integerCountScalarTower (V : ModuleCat D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance integerCountIndexDecidableEq (r n : ℕ) : DecidableEq (Index r n) :=
  Classical.decEq _
local instance integerCountShapeDecidableEq (n r : ℕ) :
    DecidableEq (Multibar.Indexed.Shape n r) := Classical.decEq _
variable (N : ModuleCat D)
local instance integerCountInflatedModule : Module (TrivSqZeroExt D X) N := inflatedModule D X N
local instance integerCountInflatedScalarTower : IsScalarTower k (TrivSqZeroExt D X) N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)


/-- The original r-count object, with exactly the original scalar and inflated actions. -/
public abbrev countObject (r : ℕ) :=
  (integerQ D).obj (SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N) r)

local instance integerCountHasDerivedCategory : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- The proved genuine shift comparison, with its target named for downstream use. -/
public def countObjectComparison (r : ℕ) :
    ((chainToIntegerDerived D).obj
      ((derivedTensorIterate k D X r).obj ((chainQ D).obj (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N))))⟦(r:ℤ)⟧ ≅ countObject k D X N r :=
  derivedIterateWeightShiftIso k D X N r
end DerivedBar.ParityBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedCountCohomology ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedCountCohomology
open SelectedOrdinaryAlgebra SelectedBaseIterates
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- The original summand with exactly r square-zero factors in the actual bar complex. -/
public abbrev count (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :=
  DerivedBar.ParityBridge.countObject ℂ D X (input Y) r

/-- Its exact standard integer-shift identification with the genuine derived iterate. -/
public def comparison (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :
    (object Y r)⟦(r : ℤ)⟧ ≅ count Y r :=
  DerivedBar.ParityBridge.countObjectComparison ℂ D X (input Y) r

theorem isZero_iff (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :
    IsZero (count Y r) ↔ IsZero (object Y r) :=
  (comparison Y r).isZero_iff.symm.trans
    (ExternalTensor.Binomial.isZero_shift_iff (object Y r) (r : ℤ))

theorem bounded (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :
    (count Y r).IsGE (-((r * (3 * length + 5) : ℕ) : ℤ)) ∧
    (count Y r).IsLE (-(r : ℤ)) := by
  have := (SelectedFiniteAmplitude.bounded Y r).1
  have := (SelectedFiniteAmplitude.bounded Y r).2
  have : ((object Y r)⟦(r : ℤ)⟧).IsGE (-((r * (3 * length + 5) : ℕ) : ℤ)) := by
    apply DerivedCategory.TStructure.t.isGE_shift (object Y r)
      (-((r * (3 * length + 4) : ℕ) : ℤ)) (r : ℤ)
      (-((r * (3 * length + 5) : ℕ) : ℤ)) ?_
    push_cast
    ring
  have : ((object Y r)⟦(r : ℤ)⟧).IsLE (-(r : ℤ)) :=
    DerivedCategory.TStructure.t.isLE_shift (object Y r) 0 (r : ℤ) (-(r : ℤ)) (by omega)
  exact ⟨DerivedCategory.TStructure.t.isGE_of_iso (comparison Y r) _,
    DerivedCategory.TStructure.t.isLE_of_iso (comparison Y r) _⟩

/-- Every surviving iterate contributes a nonzero original count class in a
homological degree at least r, with an explicit finite upper bound. -/
theorem nonzero_degree (Y : FiniteSelectionFamily.S.{0}) (r : ℕ)
    (h : ¬ IsZero (object Y r)) :
    ∃ n : ℕ, r ≤ n ∧ n ≤ r * (3 * length + 5) ∧
      ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj (count Y r)) := by
  have := (bounded Y r).1
  have := (bounded Y r).2
  by_contra hn
  push Not at hn
  have hz (i : ℤ) : IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) i).obj (count Y r)) := by
    by_cases hi : i ≤ 0
    · obtain ⟨n,rfl⟩ := Int.exists_eq_neg_ofNat hi
      by_cases hlo : r ≤ n
      · by_cases hhi : n ≤ r * (3 * length + 5)
        · exact hn n hlo hhi
        · exact DerivedCategory.isZero_of_isGE _ (-((r * (3 * length + 5) : ℕ) : ℤ))
            (-(n : ℤ)) (by omega)
      · exact DerivedCategory.isZero_of_isLE _ (-(r : ℤ)) (-(n : ℤ)) (by omega)
    · exact DerivedCategory.isZero_of_isLE _ (-(r : ℤ)) i (by omega)
  have : (count Y r).IsLE (-1) := (DerivedCategory.isLE_iff _ _).mpr (fun i _ => hz i)
  have : (count Y r).IsGE 0 := (DerivedCategory.isGE_iff _ _).mpr (fun i _ => hz i)
  apply h
  apply (isZero_iff Y r).mp
  apply (IsZero.iff_id_eq_zero _).mpr
  exact DerivedCategory.TStructure.t.zero (𝟙 _) (-1) 0 (by omega)
end LittleFinitistic.SelectedCountCohomology

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedCountPDConsumer ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedPDDetection
open SelectedOrdinaryAlgebra SelectedOrdinaryModules
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- A supplied inclusion/retraction of the original count summand into the
actual full bar converts native iterate survival directly into the pd bound.
Native supplies the proved nonzero degree; no shift/amplitude proof is duplicated. -/
theorem lower_bound_of_surviving_count (Y : FiniteSelectionFamily.S.{0}) (r : ℕ)
    (h : ¬ IsZero (SelectedBaseIterates.object Y r))
    (i : SelectedCountCohomology.count Y r ⟶ PDBarQuotient.baseDerived augmentation (Inflated Y))
    (p : PDBarQuotient.baseDerived augmentation (Inflated Y) ⟶ SelectedCountCohomology.count Y r)
    (hip : i ≫ p = 𝟙 (SelectedCountCohomology.count Y r)) :
    r ≤ projectiveDimension (module Y) := by
  obtain ⟨n,hrn,_,hn⟩ := SelectedCountCohomology.nonzero_degree Y r h
  exact lower_bound_of_base_derived_bar Y _ _ (Iso.refl _) i p hip r n hrn hn
end LittleFinitistic.SelectedPDDetection

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedPDUpperConsumer ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedPDDetection
open SelectedOrdinaryAlgebra SelectedOrdinaryModules
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- Exact scalar/action-preserving identification with the source of the
bar worker's actual derived splitting. -/
public def tensorBarDerivedIso (Y : FiniteSelectionFamily.S.{0}) :
    (DerivedBar.integerQ D).obj
      (DerivedBar.tensorBarComplex ℂ A D (Inflated Y) augmentation) ≅
        PDBarQuotient.baseDerived augmentation (Inflated Y) :=
  (DerivedBar.integerQ D).mapIso
    (DerivedBar.tensorBarIso ℂ A D (Inflated Y) augmentation)

/-- For the fixed actual A and Inflated Y, bounded actual D-bar homology
implies finite projective dimension, using the proved global dimension of D. -/
theorem finite_pd_of_bounded_base_bar (Y : FiniteSelectionFamily.S.{0})
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero
      ((DerivedBar.twoSidedComplex ℂ A D (Inflated Y) augmentation).homology n)) :
    projectiveDimension (module Y) < ⊤ :=
  PDResidueAssociativity.finite_pd_of_bounded_base_bar augmentation (Inflated Y)
    augmentation_surjective augmentation_kernel_square_zero
    SelectedOrdinaryDimension.bound SelectedOrdinaryDimension.left_module h

/-- Consumer of a supplied actual D-derived bar splitting with bounded target. -/
theorem finite_pd_of_base_derived_splitting (Y : FiniteSelectionFamily.S.{0})
    (Z : DerivedCategory (ModuleCat.{0} D))
    (e : PDBarQuotient.baseDerived augmentation (Inflated Y) ≅ Z)
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj Z)) :
    projectiveDimension (module Y) < ⊤ :=
  PDResidueAssociativity.finite_pd_of_base_derived_iso augmentation (Inflated Y)
    augmentation_surjective augmentation_kernel_square_zero
    SelectedOrdinaryDimension.bound SelectedOrdinaryDimension.left_module Z e h

/-- Direct consumer whose source is literally the bar worker's integerQ value. -/
theorem finite_pd_of_tensor_bar_splitting (Y : FiniteSelectionFamily.S.{0})
    (Z : DerivedCategory (ModuleCat.{0} D))
    (e : (DerivedBar.integerQ D).obj
      (DerivedBar.tensorBarComplex ℂ A D (Inflated Y) augmentation) ≅ Z)
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj Z)) :
    projectiveDimension (module Y) < ⊤ :=
  finite_pd_of_base_derived_splitting Y Z ((tensorBarDerivedIso Y).symm ≪≫ e) h

/-- The count retract can likewise be supplied at the bar worker's exact source. -/
theorem lower_bound_of_tensor_bar_count (Y : FiniteSelectionFamily.S.{0}) (r : ℕ)
    (h : ¬ IsZero (SelectedBaseIterates.object Y r))
    (i : SelectedCountCohomology.count Y r ⟶ (DerivedBar.integerQ D).obj
      (DerivedBar.tensorBarComplex ℂ A D (Inflated Y) augmentation))
    (p : (DerivedBar.integerQ D).obj
      (DerivedBar.tensorBarComplex ℂ A D (Inflated Y) augmentation) ⟶ SelectedCountCohomology.count Y r)
    (hip : i ≫ p = 𝟙 _) : r ≤ projectiveDimension (module Y) := by
  apply lower_bound_of_surviving_count Y r h (i ≫ (tensorBarDerivedIso Y).hom)
    ((tensorBarDerivedIso Y).inv ≫ p)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hip
end LittleFinitistic.SelectedPDDetection

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.DirectSumCoproduct ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped DirectSum
noncomputable section
namespace DerivedBar
universe u
variable (D : Type u) [Ring D]

/-- The native algebraic direct sum, with its actual coproduct maps. -/
public def moduleSumCocone (F : Discrete ℕ ⥤ ModuleCat.{u} D) : Cocone F where
  pt := ModuleCat.of D (⨁ r : ℕ, F.obj ⟨r⟩)
  ι := Discrete.natTrans (fun r => ModuleCat.ofHom (DirectSum.lof D ℕ (fun s => F.obj ⟨s⟩) r.as))

public def moduleSumIsColimit (F : Discrete ℕ ⥤ ModuleCat.{u} D) : IsColimit (moduleSumCocone D F) where
  desc s := ModuleCat.ofHom (DirectSum.toModule D ℕ s.pt (M := fun r => F.obj ⟨r⟩)
    (fun r => (s.ι.app ⟨r⟩).hom))
  fac s j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    simp only [moduleSumCocone, Discrete.natTrans_app, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, LinearMap.comp_apply, DirectSum.toModule_lof]

  uniq s m hm := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro r
    apply LinearMap.ext
    intro v
    have h := congrArg (fun f => f.hom v) (hm ⟨r⟩)
    change m.hom (DirectSum.lof D ℕ (fun s => F.obj ⟨s⟩) r v) = (s.ι.app ⟨r⟩).hom v at h
    simp only [moduleSumCocone, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      DirectSum.toModule_lof]
    exact h

/-- The canonical summand map into the already constructed chain direct sum. -/
public def directSumComplexInclusion (S : ℕ → ChainComplex (ModuleCat.{u} D) ℕ) (r : ℕ) :
    S r ⟶ directSumComplex S where
  f n := ModuleCat.ofHom (DirectSum.lof D ℕ (fun s => (S s).X n) r)
  comm' i j hij := by
    change j+1=i at hij
    subst i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    simp only [directSumComplex, ChainComplex.of_d, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom]
    change DirectSum.lmap (fun r => ((S r).d (j+1) j).hom)
      (DirectSum.lof D ℕ (fun s => (S s).X (j+1)) r v) =
        DirectSum.lof D ℕ (fun s => (S s).X j) r (((S r).d (j+1) j).hom v)
    exact DirectSum.lmap_lof _ _ _

public def directSumComplexCocone (S : ℕ → ChainComplex (ModuleCat.{u} D) ℕ) :
    Cocone (Discrete.functor S) where
  pt := directSumComplex S
  ι := Discrete.natTrans (fun r => directSumComplexInclusion D S r.as)

/-- The native componentwise chain direct sum is the actual categorical coproduct. -/
public def directSumComplexIsColimit (S : ℕ → ChainComplex (ModuleCat.{u} D) ℕ) :
    IsColimit (directSumComplexCocone D S) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  exact moduleSumIsColimit D (Discrete.functor S ⋙ HomologicalComplex.eval _ _ n)
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.CountProjective ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar
universe u
variable (k D X N : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
  [AddCommGroup N] [Module k N]
open Multibar.Indexed
local instance countProjectiveShapeDecidableEq (n r : ℕ) : DecidableEq (Shape n r) :=
  Classical.decEq _

public instance outerTensor_free {n r : ℕ} (p : Shape n r) :
    Module.Free D (outerTensor k D X N p) :=
  Module.Free.of_basis (Algebra.TensorProduct.basis D
    (Module.Free.chooseBasis k (tensor k D X N p)))

public instance countWeight_free (n r : ℕ) :
    Module.Free D (SquareZero.twoSidedWeight k D X N n r) :=
  Module.Free.of_equiv (decomposition k D X N n r)

variable [Module (TrivSqZeroExt D X) N] [IsScalarTower k (TrivSqZeroExt D X) N]
  (hN : ∀ (x : X) (v : N), (inr x : TrivSqZeroExt D X) • v = 0)

public instance countComplex_projective (r n : ℕ) :
    Projective ((SquareZero.twoSidedWeightComplex k D X N hN r).X n) := by
  change Projective (ModuleCat.of D (SquareZero.twoSidedWeight k D X N n r))
  infer_instance

public instance countSum_projective (n : ℕ) :
    Projective ((directSumComplex (SquareZero.twoSidedWeightComplex k D X N hN)).X n) := by
  classical
  let (r : ℕ) : Module.Free D ((SquareZero.twoSidedWeightComplex k D X N hN r).X n) :=
    countWeight_free k D X N n r
  change Projective (ModuleCat.of D (⨁ r : ℕ, (SquareZero.twoSidedWeightComplex k D X N hN r).X n))
  infer_instance

public instance integerCount_isKProjective (r : ℕ) :
    ((integerExtension D).obj (SquareZero.twoSidedWeightComplex k D X N hN r)).IsKProjective := by
  change CochainComplex.IsKProjective ((SquareZero.twoSidedWeightComplex k D X N hN r).extend
    ComplexShape.embeddingDownNat)
  infer_instance

public instance integerCountSum_isKProjective :
    ((integerExtension D).obj (directSumComplex
      (SquareZero.twoSidedWeightComplex k D X N hN))).IsKProjective := by
  change CochainComplex.IsKProjective ((directSumComplex (SquareZero.twoSidedWeightComplex k D X N hN)).extend
    ComplexShape.embeddingDownNat)
  infer_instance
end DerivedBar

end

end OAI
end

namespace OAI.Finitistic
noncomputable section
open scoped TensorProduct
open CategoryTheory
local instance : HasDerivedCategory.{1} (ModuleCat.{0} OAI.LittleFinitistic.SelectedOrdinaryAlgebra.D) := HasDerivedCategory.standard _
public def _milestoneProp_9 : Prop := ∀ (Y : OAI.LittleFinitistic.FiniteSelectionFamily.S.{0}) (r : ℕ), ¬ CategoryTheory.Limits.IsZero (OAI.LittleFinitistic.SelectedBaseIterates.object Y r) → ∀ (i : OAI.LittleFinitistic.SelectedCountCohomology.count Y r ⟶ (OAI.DerivedBar.integerQ OAI.LittleFinitistic.SelectedOrdinaryAlgebra.D).obj (OAI.DerivedBar.tensorBarComplex ℂ OAI.LittleFinitistic.SelectedOrdinaryAlgebra.A OAI.LittleFinitistic.SelectedOrdinaryAlgebra.D (OAI.LittleFinitistic.SelectedOrdinaryModules.Inflated Y) OAI.LittleFinitistic.SelectedOrdinaryAlgebra.augmentation)) (p : (OAI.DerivedBar.integerQ OAI.LittleFinitistic.SelectedOrdinaryAlgebra.D).obj (OAI.DerivedBar.tensorBarComplex ℂ OAI.LittleFinitistic.SelectedOrdinaryAlgebra.A OAI.LittleFinitistic.SelectedOrdinaryAlgebra.D (OAI.LittleFinitistic.SelectedOrdinaryModules.Inflated Y) OAI.LittleFinitistic.SelectedOrdinaryAlgebra.augmentation) ⟶ OAI.LittleFinitistic.SelectedCountCohomology.count Y r), i ≫ p = CategoryTheory.CategoryStruct.id _ → (r : WithBot ℕ∞) ≤ CategoryTheory.projectiveDimension (OAI.LittleFinitistic.SelectedOrdinaryModules.module Y)
end
end OAI.Finitistic

namespace OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.Finitistic._milestoneProp_9
def H2 : Prop := OAI.Finitistic._milestoneProp_1 → OAI.Finitistic._milestoneProp_2 → OAI.Finitistic._milestoneProp_3 → OAI.Finitistic._milestoneProp_4 → OAI.Finitistic._milestoneProp_5 → OAI.Finitistic._milestoneProp_6 → OAI.Finitistic._milestoneProp_7 → OAI.Finitistic._milestoneProp_8 → OAI.Finitistic._milestoneProp_9 → ∃ (K : Type) (_ : CommRing K) (A : Type) (_ : Ring A) (_ : Algebra K A), IsNoetherianRing K ∧ ringKrullDim K < ⊤ ∧ Module.Finite K A ∧ OMA.S_mo_438166.littleFinitisticDimension A = ⊤
theorem main : H1 → H2 → OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 => h hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hk
end OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
