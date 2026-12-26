import OMAReductions.R_mo_438166_R2_H2_R1_H2_R1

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

-- === MOD: OAI.Algebra.Finitistic.Localization.TwoConeVerdier ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits Pretriangulated Category
namespace LittleFinitistic.TwoConeVerdier

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Two specified cone triangles, with the first maps the denominators to invert. -/
public structure ConePair (C : Type*) [Category* C] [HasShift C ℤ] [Preadditive C]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] where
  first : Triangle C
  second : Triangle C
  first_distinguished : first ∈ distTriang C
  second_distinguished : second ∈ distTriang C

namespace ConePair
variable (T : ConePair C)

/-- Only the two cone objects are generators. -/
public def generators : ObjectProperty C := fun X => X = T.first.obj₃ ∨ X = T.second.obj₃
public instance : T.generators.Nonempty := ⟨T.first.obj₃, Or.inl rfl⟩

/-- The least thick subcategory containing these two cones. -/
public abbrev S : ObjectProperty C := T.generators.triangEnvelope

/-- Exactly the maps whose cone lies in S. -/
public abbrev Sigma : MorphismProperty C := T.S.trW

/-- The Verdier localization at the cone class. -/
public abbrev Q := T.Sigma.Localization
public abbrev q : C ⥤ T.Q := T.Sigma.Q

/-- This is a proved fraction calculus, inherited from the triangle axioms. -/
theorem rightFractions [IsTriangulated C] : T.Sigma.HasRightCalculusOfFractions := inferInstance

theorem quotient_triangulated [IsTriangulated C] : IsTriangulated T.Q := inferInstance

theorem source_localization : T.q.IsLocalization T.Sigma := inferInstance

theorem first_cone_mem : T.S T.first.obj₃ := T.generators.le_triangEnvelope _ (Or.inl rfl)
theorem second_cone_mem : T.S T.second.obj₃ := T.generators.le_triangEnvelope _ (Or.inr rfl)

theorem first_mem : T.Sigma T.first.mor₁ :=
  ObjectProperty.trW.mk _ T.first_distinguished T.first_cone_mem

theorem second_mem : T.Sigma T.second.mor₁ :=
  ObjectProperty.trW.mk _ T.second_distinguished T.second_cone_mem

public instance : IsIso (T.q.map T.first.mor₁) := Localization.inverts _ _ _ T.first_mem
public instance : IsIso (T.q.map T.second.mor₁) := Localization.inverts _ _ _ T.second_mem

/-- The cone criterion agrees with any distinguished cone triangle. -/
theorem sigma_iff (U : Triangle C) (hU : U ∈ distTriang C) :
    T.Sigma U.mor₁ ↔ T.S U.obj₃ := T.S.trW_iff_of_distinguished U hU

/-- Exact minimality, including closure under retracts. -/
theorem thick_minimal (P : ObjectProperty C) [P.IsTriangulated] [P.IsStableUnderRetracts]
    (h₁ : P T.first.obj₃) (h₂ : P T.second.obj₃) : T.S ≤ P := by
  change T.generators.triangEnvelope ≤ P
  apply (ObjectProperty.triangEnvelope_le_iff T.generators (Q := P)).mpr
  intro X hX
  rcases hX with rfl | rfl <;> assumption

/-- Every morphism is a roof with a source denominator. -/
theorem roof [IsTriangulated C] {X Y : C} (f : T.q.obj X ⟶ T.q.obj Y) :
    ∃ (r : T.Sigma.RightFraction X Y), f = r.map T.q (Localization.inverts _ _) :=
  Localization.exists_rightFraction _ _ f

/-- The manuscript's zero-fraction rule, with a genuine denominator. -/
theorem zero_fraction [IsTriangulated C] {X Y : C} (f : X ⟶ Y) (hf : T.q.map f = 0) :
    ∃ (Z : C) (v : Z ⟶ X), T.Sigma v ∧ v ≫ f = 0 := by
  have he : T.q.map f = T.q.map (0 : X ⟶ Y) := by simpa using hf
  obtain ⟨Z,v,hv,h⟩ := (MorphismProperty.map_eq_iff_precomp T.q T.Sigma f 0).mp he
  exact ⟨Z,v,hv,by simpa using h⟩

variable {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

public instance zeroRetracts : ObjectProperty.IsStableUnderRetracts (IsZero (C := D)) where
  of_retract r h := by
    rw [IsZero.iff_id_eq_zero, ← r.retract, h.eq_of_tgt r.i 0, zero_comp]

public instance zeroShift : ObjectProperty.IsStableUnderShift (IsZero (C := D)) ℤ where
  isStableUnderShiftBy n := { le_shift := fun _ h => (shiftFunctor D n).map_isZero h }

public instance zeroTriangulated : ObjectProperty.IsTriangulated (IsZero (C := D)) where
  toIsTriangulatedClosed₂ := .mk' (fun U hU h₁ h₃ => U.isZero₂_of_isZero₁₃ hU h₁ h₃)

variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  [IsIso (F.map T.first.mor₁)] [IsIso (F.map T.second.mor₁)]

public instance kernelRetracts : F.kernel.IsStableUnderRetracts where
  of_retract r h := ObjectProperty.IsStableUnderRetracts.of_retract (P := IsZero (C := D)) (r.map F) h

/-- An exact functor inverting the two displayed arrows kills both
required generating cones, hence their entire thick closure. -/
theorem evaluation_kills : T.S ≤ F.kernel := by
  apply T.thick_minimal F.kernel
  · exact (F.mapTriangle.obj T.first).isZero₃_of_isIso₁
      (F.map_distinguished _ T.first_distinguished)
      (inferInstanceAs (IsIso (F.map T.first.mor₁)))
  · exact (F.mapTriangle.obj T.second).isZero₃_of_isIso₁
      (F.map_distinguished _ T.second_distinguished)
      (inferInstanceAs (IsIso (F.map T.second.mor₁)))

theorem evaluation_inverts : T.Sigma.IsInvertedBy F := by
  intro X Y f hf
  obtain ⟨Z,g,h,hU,hZ⟩ := hf
  exact ((F.mapTriangle.obj (Triangle.mk f g h)).isZero₃_iff_isIso₁
    (F.map_distinguished _ hU)).mp (T.evaluation_kills F _ hZ)

/-- The induced functor from the actual quotient. -/
public def evaluation : T.Q ⥤ D := Localization.lift F (T.evaluation_inverts F) T.q

public def evaluation_fac : T.q ⋙ T.evaluation F ≅ F :=
  Localization.fac F (T.evaluation_inverts F) T.q

end ConePair
end LittleFinitistic.TwoConeVerdier

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SourceVerdier ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits Category Pretriangulated
namespace LittleFinitistic.SourceVerdier
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)

open QuadraticEncoding
public abbrev Proj := ProjectiveComplexes.Proj (B P)
public abbrev K := ProjectiveComplexes.K (B P)

/-- The manuscript's specified vertex idempotent. -/
public abbrev vertex (i : Fin 3) : B P := ThreeVertexAlgebra.vertex (QuadraticEncoding.composition P) i

theorem vertex_idem (i : Fin 3) : vertex P i * vertex P i = vertex P i :=
  (ThreeVertexAlgebra.directedSystem (QuadraticEncoding.composition P)).idem i

/-- E_i = e_i B as an actual finite projective right module. -/
public def E (i : Fin 3) : Proj P := VertexProjectives.object (vertex P i) (vertex_idem P i)

theorem target01 (i : Fin (d+1)) : vertex P 1 * QuadraticEncoding.arrow01 P i =
    QuadraticEncoding.arrow01 P i := by
  ext <;> simp [vertex, ThreeVertexAlgebra.vertex, QuadraticEncoding.arrow01,
    ThreeVertexAlgebra.mul]

theorem target12 (i : Fin (d+1)) : vertex P 2 * QuadraticEncoding.arrow12 P i =
    QuadraticEncoding.arrow12 P i := by
  ext <;> simp [vertex, ThreeVertexAlgebra.vertex, QuadraticEncoding.arrow12,
    ThreeVertexAlgebra.mul]

/-- The actual right-module arrow maps, given by left multiplication. -/
public def arrow01 (i : Fin (d+1)) : E P 0 ⟶ E P 1 :=
  VertexProjectives.arrow (vertex_idem P 0) (vertex_idem P 1)
    (QuadraticEncoding.arrow01 P i) (target01 P i)
public def arrow12 (i : Fin (d+1)) : E P 1 ⟶ E P 2 :=
  VertexProjectives.arrow (vertex_idem P 1) (vertex_idem P 2)
    (QuadraticEncoding.arrow12 P i) (target12 P i)

/-- Regard a projective as a bounded complex concentrated in degree zero. -/
public def stalk : Proj P ⥤ K P :=
  ObjectProperty.lift _
    (HomologicalComplex.single (Proj P) (.up ℤ) 0 ⋙ HomotopyCategory.quotient _ _)
    (fun _ => (BoundedHomotopy.bounded_quotient_obj_iff _ _).mpr
      ⟨0,0,inferInstance,inferInstance⟩)

public def s : (stalk P).obj (E P 0) ⟶ (stalk P).obj (E P 1) := (stalk P).map (arrow01 P 0)
public def s' : (stalk P).obj (E P 1) ⟶ (stalk P).obj (E P 2) := (stalk P).map (arrow12 P 0)

/-- The cone choices are made once, in K, before any evaluation module is chosen. -/
public def cones : TwoConeVerdier.ConePair (K P) := by
  let H := distinguished_cocone_triangle (s P)
  let H' := distinguished_cocone_triangle (s' P)
  exact ⟨Triangle.mk (s P) H.choose_spec.choose H.choose_spec.choose_spec.choose,
    Triangle.mk (s' P) H'.choose_spec.choose H'.choose_spec.choose_spec.choose,
    H.choose_spec.choose_spec.choose_spec, H'.choose_spec.choose_spec.choose_spec⟩

@[simp] theorem cones_first : (cones P).first.mor₁ = s P := rfl
@[simp] theorem cones_second : (cones P).second.mor₁ = s' P := rfl

/-- Exactly the thick closure of Cone(s), Cone(s'). -/
public abbrev S : ObjectProperty (K P) := (cones P).S
public abbrev Sigma : MorphismProperty (K P) := (cones P).Sigma
/-- Section 3's actual Verdier quotient K/S. -/
public abbrev Q := (cones P).Q
public abbrev q : K P ⥤ Q P := (cones P).q

/-- The actual, proved fraction and localization hypotheses needed by DiagramLifting. -/
theorem fraction_calculus : (Sigma P).HasRightCalculusOfFractions := inferInstance
theorem localization : (q P).IsLocalization (Sigma P) := inferInstance
theorem triangulated : IsTriangulated (Q P) := inferInstance

public instance s_inverted : IsIso ((q P).map (s P)) :=
  inferInstanceAs (IsIso ((cones P).q.map (cones P).first.mor₁))
public instance s'_inverted : IsIso ((q P).map (s' P)) :=
  inferInstanceAs (IsIso ((cones P).q.map (cones P).second.mor₁))

theorem zero_fraction {X Y : K P} (f : X ⟶ Y) (hf : (q P).map f = 0) :
    ∃ (Z : K P) (v : Z ⟶ X), Sigma P v ∧ v ≫ f = 0 :=
  (cones P).zero_fraction f hf

end LittleFinitistic.SourceVerdier

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SourceLinear ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SourceVerdier
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)

open scoped ModuleCat.Algebra in
public instance linearProj : Linear k (Proj P) := inferInstance
public instance linearK : Linear k (K P) := inferInstance
public instance linearQ : Linear k (Q P) := inferInstance
public instance linearQuotient : (q P).Linear k := inferInstance

end LittleFinitistic.SourceVerdier

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.ConcreteChainRepresentatives ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ConcreteChainRepresentatives
open SourceVerdier
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)

public abbrev representative (X : K P) : CochainComplex (Proj P) ℤ := X.obj.as

theorem representative_bounded (X : K P) :
    BoundedHomotopy.boundedComplex (Proj P) (representative P X) :=
  (BoundedHomotopy.bounded_quotient_obj_iff _ _).1 X.property

/-- The lifted source diagram has genuine bounded projective chain representatives
and a specified null-homotopy for every relation; no chain representatives are assumed. -/
theorem quadratic_representatives (na nb nr : ℕ) (X₀ X₁ X₂ : K P)
    (a : Fin na → (X₀ ⟶ X₁)) (b : Fin nb → (X₁ ⟶ X₂))
    (c : Fin nr → Fin na → Fin nb → k)
    (hc : ∀ r, ∑ i, ∑ j, c r i j • (a i ≫ b j) = 0) :
    ∃ (f : Fin na → (representative P X₀ ⟶ representative P X₁))
      (g : Fin nb → (representative P X₁ ⟶ representative P X₂)),
      (∀ i, (HomotopyCategory.quotient (Proj P) (.up ℤ)).map (f i) = (a i).hom) ∧
      (∀ j, (HomotopyCategory.quotient (Proj P) (.up ℤ)).map (g j) = (b j).hom) ∧
      Nonempty (∀ r, Homotopy (∑ i, ∑ j, c r i j • (f i ≫ g j)) 0) := by
  let I := (BoundedHomotopy.bounded (Proj P)).ι
  apply ChainRepresentatives.quadratic_chain_representatives na nb nr
    (representative P X₀) (representative P X₁) (representative P X₂)
    (fun i => I.map (a i)) (fun j => I.map (b j)) c
  intro r
  have h := congrArg I.map (hc r)
  simp only [Functor.map_sum,Functor.map_smul,Functor.map_comp,Functor.map_zero] at h
  exact h
end LittleFinitistic.ConcreteChainRepresentatives

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SourceShiftLinear ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SourceVerdier
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)

/-- Scalar action commutes with shifts on bounded projective homotopy complexes. -/
public instance shiftLinearK (n : ℤ) : (shiftFunctor (K P) n).Linear k := by
  let I := (BoundedHomotopy.bounded (Proj P)).ι
  have : (shiftFunctor (K P) n ⋙ I).Linear k :=
    Functor.linear_of_iso k (I.commShiftIso n).symm
  constructor
  intro X Y f a
  apply I.map_injective
  rw [I.map_smul]
  exact (shiftFunctor (K P) n ⋙ I).map_smul a f

/-- Scalar action commutes with shifts on the actual source Verdier quotient. -/
public instance shiftLinearQ (n : ℤ) : (shiftFunctor (Q P) n).Linear k := by
  let : Localization.Lifting (q P) (Sigma P)
      (shiftFunctor (K P) n ⋙ q P) (shiftFunctor (Q P) n) :=
    ⟨((q P).commShiftIso n).symm⟩
  exact (Localization.functor_linear_iff (q P) (Sigma P) k
    (shiftFunctor (K P) n ⋙ q P) (shiftFunctor (Q P) n)).mp inferInstance

end LittleFinitistic.SourceVerdier

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.EvaluationModule ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.QuadraticEncoding
universe u v
variable {k : Type u} [Field k] {d t : ℕ}
variable {Y : Type v} [AddCommGroup Y] [Module k Y]

/-- An arbitrary vector-space representation of the presented quadratic algebra. -/
public structure Representation (P : Relations k d t) (Y : Type v)
    [AddCommGroup Y] [Module k Y] where
  generator : Fin d → Module.End k Y
  relation : ∀ j, (∑ h, ∑ l, P.quadratic j h l • (generator h * generator l)) +
    (∑ h, P.linear j h • generator h) + P.constant j • (1 : Module.End k Y) = 0

namespace Representation
variable {P : Relations k d t} (X : Representation P Y)

public def arrowAction : Arrows k d →ₗ[k] Module.End k Y :=
  ∑ i, (LinearMap.proj i).smulRight (Fin.cases 1 X.generator i)

@[simp] theorem arrowAction_basis (i : Fin (d+1)) :
    X.arrowAction (basis i) = Fin.cases 1 X.generator i := by
  classical
  simp [arrowAction, basis, Pi.single_apply]

public def rawPathAction : Paths k d →ₗ[k] Module.End k Y :=
  TensorProduct.lift ((LinearMap.mul k (Module.End k Y)).compl₁₂ X.arrowAction X.arrowAction)

@[simp] theorem rawPathAction_tmul (w v : Arrows k d) :
    X.rawPathAction (w ⊗ₜ[k] v) = X.arrowAction w * X.arrowAction v := rfl

 theorem relations_killed : relationSpace P ≤ X.rawPathAction.ker := by
  rw [relationSpace, Submodule.span_le]
  rintro z (⟨h, rfl⟩ | ⟨j, rfl⟩)
  · simp [LinearMap.mem_ker, commutation]
  · simpa [LinearMap.mem_ker, homogenized] using X.relation j

/-- The actual descended length-two action, using the proved relation ideal. -/
public def pathAction : (Paths k d ⧸ relationSpace P) →ₗ[k] Module.End k Y :=
  (relationSpace P).liftQ X.rawPathAction X.relations_killed

@[simp] theorem pathAction_mk (z : Paths k d) :
    X.pathAction ((relationSpace P).mkQ z) = X.rawPathAction z := rfl

@[simp] theorem pathAction_composition (w v : Arrows k d) :
    X.pathAction (composition P w v) = X.arrowAction w * X.arrowAction v := rfl

/-- Three copies of Y, with its representation kept in the type. -/
public def Evaluation (_X : Representation P Y) := Y × Y × Y
public instance : AddCommGroup X.Evaluation := inferInstanceAs (AddCommGroup (Y × Y × Y))
public instance : Module k X.Evaluation := inferInstanceAs (Module k (Y × Y × Y))

@[simp] theorem evaluation_add (y z : X.Evaluation) :
    y + z = (y.1+z.1,y.2.1+z.2.1,y.2.2+z.2.2) := rfl
@[simp] theorem evaluation_zero : (0 : X.Evaluation) = (0,0,0) := rfl
@[simp] theorem evaluation_smul (c : k) (y : X.Evaluation) :
    c • y = (c • y.1,c • y.2.1,c • y.2.2) := rfl

public def act (a : B P) (y : X.Evaluation) : X.Evaluation :=
  (a.1 • y.1,
   X.arrowAction a.2.2.2.1 y.1 + a.2.1 • y.2.1,
   X.pathAction a.2.2.2.2.2 y.1 + X.arrowAction a.2.2.2.2.1 y.2.1 + a.2.2.1 • y.2.2)

public instance evaluationModule : Module (B P) X.Evaluation where
  smul := X.act
  one_smul y := by
    change X.act (ThreeVertexAlgebra.unit (composition P)) y = y
    rcases y with ⟨a,b,c⟩
    simp [act, ThreeVertexAlgebra.unit]; rfl
  mul_smul a b y := by
    change X.act (ThreeVertexAlgebra.mul (composition P) a b) y = X.act a (X.act b y)
    apply Prod.ext
    · simp [act, ThreeVertexAlgebra.mul, mul_smul]
    apply Prod.ext
    · simp [act, ThreeVertexAlgebra.mul, map_add, map_smul, smul_add, smul_smul]
      module
    · simp [act, ThreeVertexAlgebra.mul, map_add, map_smul, smul_add, smul_smul,
        Module.End.mul_apply]
      module
  smul_zero a := by
    change X.act a (0,0,0) = (0,0,0)
    simp [act]; rfl
  smul_add a y z := by
    change X.act a (y.1+z.1,y.2.1+z.2.1,y.2.2+z.2.2) =
      ((X.act a y).1+(X.act a z).1,(X.act a y).2.1+(X.act a z).2.1,
       (X.act a y).2.2+(X.act a z).2.2)
    apply Prod.ext
    · simp [act, smul_add]
    apply Prod.ext <;> simp [act, smul_add, map_add] <;> abel
  add_smul a b y := by
    change X.act (a+b) y =
      ((X.act a y).1+(X.act b y).1,(X.act a y).2.1+(X.act b y).2.1,
       (X.act a y).2.2+(X.act b y).2.2)
    rw [ThreeVertexAlgebra.add_eq]
    apply Prod.ext
    · simp [act, add_smul]
    apply Prod.ext <;> simp [act, add_smul, map_add] <;> abel
  zero_smul y := by
    change X.act (0,0,0,0,0,0) y = (0,0,0)
    simp [act]; rfl

theorem smul_eq (a : B P) (y : X.Evaluation) : a • y = X.act a y := rfl


public instance : IsScalarTower k (B P) X.Evaluation where
  smul_assoc c a y := by
    change X.act (c • a) y = c • X.act a y
    rw [ThreeVertexAlgebra.smul_eq, evaluation_smul]
    apply Prod.ext
    · simp [act, mul_smul]
    apply Prod.ext <;> simp [act, smul_add, smul_smul]

public instance : SMulCommClass k (B P) X.Evaluation where
  smul_comm c a y := by
    change c • X.act a y = X.act a (c • y)
    rw [evaluation_smul, evaluation_smul]
    apply Prod.ext
    · simp [act, smul_comm c a.1]
    apply Prod.ext <;> simp [act, smul_add, smul_smul, mul_comm]

public instance [FiniteDimensional k Y] : FiniteDimensional k X.Evaluation :=
  inferInstanceAs (FiniteDimensional k (Y × Y × Y))

@[simp] theorem vertex0_smul (y : X.Evaluation) :
    ThreeVertexAlgebra.vertex (composition P) 0 • y = (y.1,0,0) := by
  simp [smul_eq, act, ThreeVertexAlgebra.vertex]; rfl
@[simp] theorem vertex1_smul (y : X.Evaluation) :
    ThreeVertexAlgebra.vertex (composition P) 1 • y = (0,y.2.1,0) := by
  simp [smul_eq, act, ThreeVertexAlgebra.vertex]; rfl
@[simp] theorem vertex2_smul (y : X.Evaluation) :
    ThreeVertexAlgebra.vertex (composition P) 2 • y = (0,0,y.2.2) := by
  simp [smul_eq, act, ThreeVertexAlgebra.vertex]; rfl

@[simp] theorem arrow01_smul (i : Fin (d+1)) (y : X.Evaluation) :
    arrow01 P i • y = (0, (Fin.cases (motive := fun _ => Module.End k Y) 1 X.generator i) y.1, 0) := by
  simp [smul_eq, act, arrow01]; rfl
@[simp] theorem arrow12_smul (i : Fin (d+1)) (y : X.Evaluation) :
    arrow12 P i • y = (0, 0, (Fin.cases (motive := fun _ => Module.End k Y) 1 X.generator i) y.2.1) := by
  simp [smul_eq, act, arrow12]; rfl

@[simp] theorem s_smul (y : X.Evaluation) : arrow01 P 0 • y = (0,y.1,0) := by
  simp; rfl
@[simp] theorem s'_smul (y : X.Evaluation) : arrow12 P 0 • y = (0,0,y.2.1) := by
  simp; rfl
@[simp] theorem generator01_smul (h : Fin d) (y : X.Evaluation) :
    arrow01 P h.succ • y = (0,X.generator h y.1,0) := by simp; rfl
@[simp] theorem generator12_smul (h : Fin d) (y : X.Evaluation) :
    arrow12 P h.succ • y = (0,0,X.generator h y.2.1) := by simp; rfl

@[simp] theorem pathMap_smul (z : Paths k d) (y : X.Evaluation) :
    pathMap P z • y = (0,0,X.rawPathAction z y.1) := by
  simp [smul_eq, act, pathMap, lengthTwo, pathAction]; rfl

/-- Inclusion of the copy of Y at each vertex. -/
public def inclusion (i : Fin 3) : Y →ₗ[k] X.Evaluation where
  toFun y := match i with
    | 0 => (y,0,0)
    | 1 => (0,y,0)
    | 2 => (0,0,y)
  map_add' y z := by fin_cases i <;> rw [evaluation_add] <;> simp <;> rfl
  map_smul' c y := by fin_cases i <;> rw [evaluation_smul] <;> simp <;> rfl

public def projection (i : Fin 3) : X.Evaluation →ₗ[k] Y where
  toFun y := match i with
    | 0 => y.1
    | 1 => y.2.1
    | 2 => y.2.2
  map_add' y z := by fin_cases i <;> rfl
  map_smul' c y := by fin_cases i <;> rfl

@[simp] theorem projection_inclusion (i : Fin 3) (y : Y) :
    X.projection i (X.inclusion i y) = y := by fin_cases i <;> rfl

theorem vertex_smul (i : Fin 3) (y : X.Evaluation) :
    ThreeVertexAlgebra.vertex (composition P) i • y = X.inclusion i (X.projection i y) := by
  fin_cases i <;> simp [inclusion, projection] <;> rfl

/-- The vertex space e_i M(Y), as an actual k-subspace of the constructed module. -/
public def vertexSpace (i : Fin 3) : Submodule k X.Evaluation := (X.inclusion i).range

public def vertexEquiv (i : Fin 3) : Y ≃ₗ[k] X.vertexSpace i :=
  LinearEquiv.ofInjective (X.inclusion i) (Function.LeftInverse.injective
    (X.projection_inclusion i))
end Representation
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Tensor.IdempotentTensorMaps ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.IdempotentTensor
universe u v w
variable {A : Type v} [Ring A] {e e' : A}

/-- An element of e'Ae acts by left multiplication on the right projectives. -/
public def leftMultiply (b : A) (hb : e'*b=b) : rightIdeal e →ₗ[Aᵐᵒᵖ] rightIdeal e' where
  toFun m := ⟨b*m.val, by change e'*(b*m.val)=b*m.val; rw [← mul_assoc,hb]⟩
  map_add' m n := Subtype.ext (mul_add b m.val n.val)
  map_smul' a m := by apply Subtype.ext; exact (mul_assoc b m.val a.unop).symm

@[simp] theorem leftMultiply_apply (b : A) (hb : e'*b=b) (m : rightIdeal e) :
    (leftMultiply b hb m).val = b*m.val := rfl

/-- eA is a retract of the rank-one free right A-module. -/
public def splitProjection (he : e*e=e) : Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] rightIdeal e where
  toFun a := ⟨e*a.unop, by change e*(e*a.unop)=e*a.unop; rw [← mul_assoc,he]⟩
  map_add' a b := Subtype.ext (mul_add e a.unop b.unop)
  map_smul' a b := by apply Subtype.ext; exact (mul_assoc e b.unop a.unop).symm

public def splitInclusion : rightIdeal e →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ where
  toFun a := MulOpposite.op a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rightIdeal_projective (he : e*e=e) : Module.Projective Aᵐᵒᵖ (rightIdeal e) := by
  apply Module.Projective.of_split splitInclusion (splitProjection he)
  ext a
  exact a.property
end LittleFinitistic.IdempotentTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexTensorEvaluation ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.QuadraticEncoding.Representation
open IdempotentTensor BalancedTensor
universe u v
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y]
variable (X : Representation P Y)

public abbrev vertexId (i : Fin 3) : B P := ThreeVertexAlgebra.vertex (composition P) i

/-- Identify the actual fixed-point vertex part of M(Y) with Y. -/
public def vertexFixedEquiv (i : Fin 3) : leftSpace (k := k) (vertexId (P := P) i) X.Evaluation ≃ₗ[k] Y where
  __ := (X.projection i).comp (leftSpace (k := k) (vertexId (P := P) i) X.Evaluation).subtype
  invFun y := ⟨X.inclusion i y, by
    change vertexId (P := P) i • X.inclusion i y = X.inclusion i y
    rw [X.vertex_smul, X.projection_inclusion]⟩
  left_inv m := by
    apply Subtype.ext
    exact (X.vertex_smul i m.val).symm.trans m.property
  right_inv y := X.projection_inclusion i y

/-- The manuscript's E_i tensor_B M(Y) ≃ Y, for the actual right ideal E_i=e_iB. -/
public def vertexTensorEquiv (i : Fin 3) :
    Tensor k (B P) (rightIdeal (vertexId (P := P) i)) X.Evaluation ≃ₗ[k] Y :=
  (tensorEquiv (k := k) (vertexId (P := P) i) X.Evaluation
    ((ThreeVertexAlgebra.directedSystem (composition P)).idem i)).trans (X.vertexFixedEquiv i)

@[simp] theorem vertexTensorEquiv_mk (i : Fin 3)
    (m : rightIdeal (vertexId (P := P) i)) (y : X.Evaluation) :
    X.vertexTensorEquiv i (BalancedTensor.mk k (B P) (rightIdeal (vertexId (P := P) i)) X.Evaluation m y) =
      X.projection i (m.val • y) := rfl

@[simp] theorem vertexTensorEquiv_symm (i : Fin 3) (y : Y) :
    (X.vertexTensorEquiv i).symm y =
      BalancedTensor.mk k (B P) (rightIdeal (vertexId (P := P) i)) X.Evaluation
        ⟨vertexId (P := P) i,(ThreeVertexAlgebra.directedSystem (composition P)).idem i⟩
        (X.inclusion i y) := rfl

/-- Under the natural tensor identifications, an arrow map evaluates to its module action. -/
theorem tensor_leftMultiply (i j : Fin 3) (b : B P)
    (ht : vertexId (P := P) j*b=b) (hs : b*vertexId (P := P) i=b) (y : Y) :
    X.vertexTensorEquiv j
      (mapLeft (k := k) X.Evaluation (leftMultiply (e := vertexId (P := P) i) b ht)
        ((X.vertexTensorEquiv i).symm y)) = X.projection j (b • X.inclusion i y) := by
  rw [vertexTensorEquiv_symm, mapLeft_mk, vertexTensorEquiv_mk]
  simp only [leftMultiply_apply, hs]

lemma arrow01_target (h : Fin (d+1)) : vertexId (P := P) 1 * arrow01 P h = arrow01 P h := by
  change ThreeVertexAlgebra.mul (composition P) _ _ = _
  simp [vertexId,ThreeVertexAlgebra.vertex,ThreeVertexAlgebra.mul,arrow01]
lemma arrow01_source (h : Fin (d+1)) : arrow01 P h * vertexId (P := P) 0 = arrow01 P h := by
  change ThreeVertexAlgebra.mul (composition P) _ _ = _
  simp [vertexId,ThreeVertexAlgebra.vertex,ThreeVertexAlgebra.mul,arrow01]
lemma arrow12_target (h : Fin (d+1)) : vertexId (P := P) 2 * arrow12 P h = arrow12 P h := by
  change ThreeVertexAlgebra.mul (composition P) _ _ = _
  simp [vertexId,ThreeVertexAlgebra.vertex,ThreeVertexAlgebra.mul,arrow12]
lemma arrow12_source (h : Fin (d+1)) : arrow12 P h * vertexId (P := P) 1 = arrow12 P h := by
  change ThreeVertexAlgebra.mul (composition P) _ _ = _
  simp [vertexId,ThreeVertexAlgebra.vertex,ThreeVertexAlgebra.mul,arrow12]

theorem tensor_arrow01 (h : Fin (d+1)) (y : Y) :
    X.vertexTensorEquiv 1
      (mapLeft (k := k) X.Evaluation
        (leftMultiply (e := vertexId (P := P) 0) (arrow01 P h) (arrow01_target h))
        ((X.vertexTensorEquiv 0).symm y)) =
      (Fin.cases (motive := fun _ => Module.End k Y) 1 X.generator h) y := by
  rw [tensor_leftMultiply X 0 1 _ _ (arrow01_source h)]
  erw [X.arrow01_smul]
  rfl

theorem tensor_arrow12 (h : Fin (d+1)) (y : Y) :
    X.vertexTensorEquiv 2
      (mapLeft (k := k) X.Evaluation
        (leftMultiply (e := vertexId (P := P) 1) (arrow12 P h) (arrow12_target h))
        ((X.vertexTensorEquiv 1).symm y)) =
      (Fin.cases (motive := fun _ => Module.End k Y) 1 X.generator h) y := by
  rw [tensor_leftMultiply X 1 2 _ _ (arrow12_source h)]
  erw [X.arrow12_smul]
  rfl
end LittleFinitistic.QuadraticEncoding.Representation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.ConcreteTensorEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits Category
namespace LittleFinitistic.ConcreteTensorEvaluation
open QuadraticEncoding
universe u
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type u} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

/-- Match the opposite-regular presentation of eB to the fixed-point presentation. -/
public def idealEquiv (e : B P) (he : e*e=e) :
    VertexProjectives.ideal e ≃ₗ[(B P)ᵐᵒᵖ] IdempotentTensor.rightIdeal e where
  toFun x := ⟨x.val.unop, by
    exact congrArg MulOpposite.unop (VertexProjectives.fixed e he x)⟩
  invFun x := ⟨MulOpposite.op x.val, ⟨MulOpposite.op x.val, by
    change MulOpposite.op x.val * MulOpposite.op e = MulOpposite.op x.val
    exact congrArg MulOpposite.op x.property⟩⟩
  left_inv x := by rfl
  right_inv x := by rfl
  map_add' x y := rfl
  map_smul' a x := rfl

section TensorCongr
variable {A : Type u} [Ring A] [Algebra k A]
variable {M M' N : Type u} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N]
variable [Module k M] [Module k M'] [Module k N]
variable [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ M'] [Module A N]
variable [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M']

/-- Balanced tensor respects actual right-module equivalences. -/
public def tensorCongr (e : M ≃ₗ[Aᵐᵒᵖ] M') :
    BalancedTensor.Tensor k A M N ≃ₗ[k] BalancedTensor.Tensor k A M' N where
  __ := BalancedTensor.mapLeft (k := k) N e.toLinearMap
  invFun := BalancedTensor.mapLeft (k := k) N e.symm.toLinearMap
  left_inv z := by
    change BalancedTensor.mapLeft (k := k) N e.symm.toLinearMap
      (BalancedTensor.mapLeft (k := k) N e.toLinearMap z) = z
    induction z using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => simp
    | ha a b ha hb =>
      simp only [map_add]
      exact congrArg₂ (· + ·) ha hb
  right_inv z := by
    change BalancedTensor.mapLeft (k := k) N e.toLinearMap
      (BalancedTensor.mapLeft (k := k) N e.symm.toLinearMap z) = z
    induction z using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => simp
    | ha a b ha hb =>
      simp only [map_add]
      exact congrArg₂ (· + ·) ha hb
end TensorCongr

/-- Actual tensor evaluation on projectives. -/
public abbrev moduleEvaluation : SourceVerdier.Proj P ⥤ ModuleCat.{u} k :=
  (ProjectiveComplexes.finiteProjective (B P)).ι ⋙
    BalancedTensor.tensorFunctor k (B P) X.Evaluation

public instance vertexScalarTower (i : Fin 3) :
    IsScalarTower k (B P)ᵐᵒᵖ (BalancedTensor.ScalarModule k (B P) (SourceVerdier.E P i).obj) :=
  BalancedTensor.scalarModuleTower k (B P) (SourceVerdier.E P i).obj

/-- The exact natural vertex identification E_i tensor_B M(Y) = Y. -/
public def vertexIso (i : Fin 3) : (moduleEvaluation X).obj (SourceVerdier.E P i) ≅ ModuleCat.of k Y :=
  ((@tensorCongr k _ (B P) _ _
    (BalancedTensor.ScalarModule k (B P) (SourceVerdier.E P i).obj)
    (IdempotentTensor.rightIdeal (SourceVerdier.vertex P i)) X.Evaluation
    _ _ _ (BalancedTensor.ScalarModule k (B P) (SourceVerdier.E P i).obj).isModule _ _
    _ _ _ (vertexScalarTower (P := P) i) inferInstance
    (idealEquiv (SourceVerdier.vertex P i) (SourceVerdier.vertex_idem P i))).trans
      (X.vertexTensorEquiv i)).toModuleIso

@[simp] theorem vertexIso_mk (i : Fin 3)
    (m : BalancedTensor.ScalarModule k (B P) (SourceVerdier.E P i).obj) (y : X.Evaluation) :
    (vertexIso X i).hom.hom
      (BalancedTensor.mk k (B P) _ X.Evaluation m y) = X.projection i (m.val.unop • y) := rfl

/-- The two actual identity-arrow tensor maps become identities on Y. -/
theorem s_naturality :
    (moduleEvaluation X).map (SourceVerdier.arrow01 P 0) ≫ (vertexIso X 1).hom =
      (vertexIso X 0).hom := by
  apply ModuleCat.hom_ext
  apply BalancedTensor.ext
  intro m y
  change X.projection 1 ((m.val * MulOpposite.op (QuadraticEncoding.arrow01 P 0)).unop • y) =
    X.projection 0 (m.val.unop • y)
  rw [MulOpposite.unop_mul, MulOpposite.unop_op, mul_smul, X.arrow01_smul]
  simp [Representation.projection]

theorem s'_naturality :
    (moduleEvaluation X).map (SourceVerdier.arrow12 P 0) ≫ (vertexIso X 2).hom =
      (vertexIso X 1).hom := by
  apply ModuleCat.hom_ext
  apply BalancedTensor.ext
  intro m y
  change X.projection 2 ((m.val * MulOpposite.op (QuadraticEncoding.arrow12 P 0)).unop • y) =
    X.projection 1 (m.val.unop • y)
  rw [MulOpposite.unop_mul, MulOpposite.unop_op, mul_smul, X.arrow12_smul]
  simp [Representation.projection]

public instance s_inverted : IsIso ((moduleEvaluation X).map (SourceVerdier.arrow01 P 0)) := by
  have : IsIso ((moduleEvaluation X).map (SourceVerdier.arrow01 P 0) ≫ (vertexIso X 1).hom) := by
    rw [s_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (vertexIso X 1).hom

public instance s'_inverted : IsIso ((moduleEvaluation X).map (SourceVerdier.arrow12 P 0)) := by
  have : IsIso ((moduleEvaluation X).map (SourceVerdier.arrow12 P 0) ≫ (vertexIso X 2).hom) := by
    rw [s'_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (vertexIso X 2).hom

end LittleFinitistic.ConcreteTensorEvaluation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.FiniteProjectiveHomotopy ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ZeroObject
namespace LittleFinitistic.FiniteProjectiveHomotopy
universe u v
variable (R : Type u) [Ring R]

/-- Actual bounded complexes of finitely generated projective right/left modules,
according to the chosen scalar ring R. -/
public def ComplexProperty (K : CochainComplex (ModuleCat.{v} R) ℤ) : Prop :=
  (∃ a b : ℤ, ∀ i, i < a ∨ b < i → IsZero (K.X i)) ∧
  ∀ i, Module.Finite R (K.X i) ∧ Projective (K.X i)

public def objects : ObjectProperty (HomotopyCategory (ModuleCat.{v} R) (.up ℤ)) :=
  fun T => ComplexProperty R T.as

@[simp] theorem objects_quotient (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    objects R ((HomotopyCategory.quotient _ _).obj K) ↔ ComplexProperty R K := Iff.rfl

lemma finite_of_iso {M N : ModuleCat.{v} R} (e : M ≅ N) [Module.Finite R M] : Module.Finite R N :=
  Module.Finite.of_surjective e.toLinearEquiv.toLinearMap e.toLinearEquiv.surjective

lemma finite_biprod (M N : ModuleCat.{v} R) [Module.Finite R M] [Module.Finite R N] :
    Module.Finite R ((M ⊞ N) : ModuleCat R) :=
  finite_of_iso R (ModuleCat.biprodIsoProd M N).symm

lemma mappingCone_property {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L)
    (hK : ComplexProperty R K) (hL : ComplexProperty R L) :
    ComplexProperty R (CochainComplex.mappingCone f) := by
  obtain ⟨⟨a,b,hbK⟩,hpK⟩ := hK
  obtain ⟨⟨c,d,hbL⟩,hpL⟩ := hL
  constructor
  · refine ⟨min a c - 1,max b d,fun i hi => ?_⟩
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨hbK (i+1) (by omega),hbL i (by omega)⟩
  · intro i
    have := (hpK (i+1)).1
    have := (hpK (i+1)).2
    have := (hpL i).1
    have := (hpL i).2
    let e := HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i+1) rfl
    have := finite_biprod R (K.X (i+1)) (L.X i)
    exact ⟨finite_of_iso R e.symm, Projective.of_iso e.symm inferInstance⟩

lemma finite_projective_of_isZero (M : ModuleCat.{v} R) (h : IsZero M) :
    Module.Finite R M ∧ Projective M := by
  have := ModuleCat.subsingleton_of_isZero h
  exact ⟨inferInstance,h.projective⟩

public instance objectsZero : (objects.{u,v} R).ContainsZero where
  exists_zero := ⟨(HomotopyCategory.quotient _ _).obj 0,
    (HomotopyCategory.quotient _ _).map_isZero (isZero_zero _), by
      have hz (i : ℤ) : IsZero ((0 : CochainComplex (ModuleCat.{v} R) ℤ).X i) :=
        (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)
      exact ⟨⟨0,0,fun i _ => hz i⟩,fun i => finite_projective_of_isZero R _ (hz i)⟩⟩

public instance objectsShift : (objects.{u,v} R).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift T hT := by
        obtain ⟨K,rfl⟩ := T.quotient_obj_surjective
        rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj]
        change ComplexProperty R (K⟦n⟧)
        obtain ⟨⟨a,b,hb⟩,hp⟩ := hT
        constructor
        · refine ⟨a-n,b-n,fun i hi => ?_⟩
          change IsZero (K.X (i+n))
          exact hb (i+n) (by omega)
        · intro i
          exact hp (i+n) }

public instance objectsClosed₃ : (objects.{u,v} R).IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    obtain ⟨f : T.obj₁.as ⟶ T.obj₂.as,hf⟩ := (HomotopyCategory.quotient _ _).map_surjective T.mor₁
    refine ⟨(HomotopyCategory.quotient _ _).obj (CochainComplex.mappingCone f),
      mappingCone_property R f h₁ h₂, ⟨?_⟩⟩
    exact Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T _ hT
      (HomotopyCategory.mappingCone_triangleh_distinguished f)
      (Iso.refl _) (Iso.refl _) (by
        change T.mor₁ ≫ 𝟙 _ = 𝟙 _ ≫ (HomotopyCategory.quotient _ _).map f
        rw [Category.comp_id,Category.id_comp,hf]))

public instance objectsTriangulated : (objects.{u,v} R).IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

/-- K^b(proj-R), as a full subcategory with actual bounded f.g. projective representatives. -/
public abbrev K := (objects.{u,v} R).FullSubcategory

/-- Its full and faithful inclusion into the ambient homotopy category. -/
public abbrev inclusion : K.{u,v} R ⥤ HomotopyCategory (ModuleCat.{v} R) (.up ℤ) := (objects R).ι
end LittleFinitistic.FiniteProjectiveHomotopy

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.TensorEvaluationComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BalancedTensor
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
variable (M : Type w) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k Aᵐᵒᵖ M]
variable (N : Type z) [AddCommGroup N] [Module k N] [Module A N]

public def fromScalarModule : ScalarModule k A (ModuleCat.of Aᵐᵒᵖ M) →ₗ[Aᵐᵒᵖ] M where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public def toScalarModule : M →ₗ[Aᵐᵒᵖ] ScalarModule k A (ModuleCat.of Aᵐᵒᵖ M) where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Compare the functor's canonical scalar restriction with an existing compatible k-action. -/
public def tensorFunctorEquiv :
    (tensorFunctor k A N).obj (ModuleCat.of Aᵐᵒᵖ M) ≃ₗ[k] Tensor k A M N where
  __ := mapLeft (k := k) N (fromScalarModule (k := k) M)
  invFun := mapLeft (k := k) N (toScalarModule (k := k) M)
  left_inv z := by
    change mapLeft (k := k) N (toScalarModule (k := k) M)
      (mapLeft (k := k) N (fromScalarModule (k := k) M) z) = z
    induction z using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => rfl
    | ha a b h₁ h₂ =>
      simp only [map_add]
      exact congrArg₂ (fun a b => a+b) h₁ h₂
  right_inv z := by
    change mapLeft (k := k) N (fromScalarModule (k := k) M)
      (mapLeft (k := k) N (toScalarModule (k := k) M) z) = z
    induction z using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => rfl
    | ha a b h₁ h₂ =>
      simp only [map_add]
      exact congrArg₂ (fun a b => a+b) h₁ h₂

@[simp] theorem tensorFunctorEquiv_mk (m : ScalarModule k A (ModuleCat.of Aᵐᵒᵖ M)) (n : N) :
    tensorFunctorEquiv M N (mk k A (ScalarModule k A (ModuleCat.of Aᵐᵒᵖ M)) N m n) =
      mk k A M N m n := rfl
end LittleFinitistic.BalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedVertexTensorEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.QuadraticEncoding
open IdempotentTensor BalancedTensor Representation
universe u v
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

/-- The manuscript's actual right vertex projectives. -/
public def vertexModule (i : Fin 3) : ModuleCat.{u} (B P)ᵐᵒᵖ :=
  ModuleCat.of (B P)ᵐᵒᵖ (rightIdeal (vertexId (P := P) i))

public def arrowModule01 (h : Fin (d+1)) : vertexModule P 0 ⟶ vertexModule P 1 :=
  ModuleCat.ofHom (leftMultiply (arrow01 P h) (arrow01_target h))
public def arrowModule12 (h : Fin (d+1)) : vertexModule P 1 ⟶ vertexModule P 2 :=
  ModuleCat.ofHom (leftMultiply (arrow12 P h) (arrow12_target h))

variable {P} {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

/-- The natural identifications for the actual tensor functor. -/
public def evaluationVertexEquiv (i : Fin 3) :
    (tensorFunctor k (B P) X.Evaluation).obj (vertexModule P i) ≃ₗ[k] Y :=
  (tensorFunctorEquiv (rightIdeal (vertexId (P := P) i)) X.Evaluation).trans (X.vertexTensorEquiv i)

theorem evaluation_arrow01 (h : Fin (d+1)) (y : Y) :
    evaluationVertexEquiv X 1
      ((tensorFunctor k (B P) X.Evaluation).map (arrowModule01 P h)
        ((evaluationVertexEquiv X 0).symm y)) =
      (Fin.cases (motive := fun _ => Module.End k Y) 1 X.generator h) y := by
  change X.projection 1 ((arrow01 P h * vertexId (P := P) 0) • X.inclusion 0 y) = _
  rw [arrow01_source]
  erw [X.arrow01_smul]
  rfl

theorem evaluation_arrow12 (h : Fin (d+1)) (y : Y) :
    evaluationVertexEquiv X 2
      ((tensorFunctor k (B P) X.Evaluation).map (arrowModule12 P h)
        ((evaluationVertexEquiv X 1).symm y)) =
      (Fin.cases (motive := fun _ => Module.End k Y) 1 X.generator h) y := by
  change X.projection 2 ((arrow12 P h * vertexId (P := P) 1) • X.inclusion 1 y) = _
  rw [arrow12_source]
  erw [X.arrow12_smul]
  rfl

/-- Tensor evaluation sends s to an actual isomorphism, conjugate to id_Y. -/
theorem evaluation_s_isIso : IsIso ((tensorFunctor k (B P) X.Evaluation).map (arrowModule01 P 0)) := by
  let e := (evaluationVertexEquiv X 0).trans (evaluationVertexEquiv X 1).symm
  have he : (tensorFunctor k (B P) X.Evaluation).map (arrowModule01 P 0) = e.toModuleIso.hom := by
    ext z
    apply (evaluationVertexEquiv X 1).injective
    have h := evaluation_arrow01 X 0 (evaluationVertexEquiv X 0 z)
    simpa [e] using h
  rw [he]
  infer_instance

theorem evaluation_s'_isIso : IsIso ((tensorFunctor k (B P) X.Evaluation).map (arrowModule12 P 0)) := by
  let e := (evaluationVertexEquiv X 1).trans (evaluationVertexEquiv X 2).symm
  have he : (tensorFunctor k (B P) X.Evaluation).map (arrowModule12 P 0) = e.toModuleIso.hom := by
    ext z
    apply (evaluationVertexEquiv X 2).injective
    have h := evaluation_arrow12 X 0 (evaluationVertexEquiv X 1 z)
    simpa [e] using h
  rw [he]
  infer_instance
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.HomotopyEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BalancedTensor
universe u v w z
variable (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A]
variable (N : Type z) [AddCommGroup N] [Module k N] [Module A N]

/-- Termwise tensor evaluation on actual complexes, descended through chain homotopies. -/
public def homotopyEvaluation :
    HomotopyCategory (ModuleCat.{w} Aᵐᵒᵖ) (ComplexShape.up ℤ) ⥤
      HomotopyCategory (ModuleCat.{max w z} k) (ComplexShape.up ℤ) :=
  (tensorFunctor k A N).mapHomotopyCategory (ComplexShape.up ℤ)

public instance homotopyEvaluationShift : (homotopyEvaluation.{u,v,w,z} k A N).CommShift ℤ :=
  inferInstanceAs (((tensorFunctor.{u,v,w,z} k A N).mapHomotopyCategory (ComplexShape.up ℤ)).CommShift ℤ)

public instance homotopyEvaluationTriangulated : (homotopyEvaluation.{u,v,w,z} k A N).IsTriangulated :=
  inferInstanceAs (((tensorFunctor.{u,v,w,z} k A N).mapHomotopyCategory (ComplexShape.up ℤ)).IsTriangulated)
end LittleFinitistic.BalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.ThickEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ZeroObject
namespace LittleFinitistic.ThickEvaluation
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The actual thick closure: zero, isomorphisms, shifts, extensions, and retracts. -/
public inductive Thick (S : ObjectProperty C) : C → Prop
  | generator {X : C} : S X → Thick S X
  | zero : Thick S 0
  | iso {X Y : C} : (X ≅ Y) → Thick S X → Thick S Y
  | shift {X : C} (n : ℤ) : Thick S X → Thick S (X⟦n⟧)
  | extension (T : Triangle C) : T ∈ distTriang C → Thick S T.obj₁ → Thick S T.obj₃ → Thick S T.obj₂
  | retract {X Y : C} : Retract X Y → Thick S Y → Thick S X

variable (S : ObjectProperty C)

public instance thickRetracts : ObjectProperty.IsStableUnderRetracts (Thick S) where
  of_retract r h := Thick.retract r h

public instance thickZero : ObjectProperty.ContainsZero (Thick S) where
  exists_zero := ⟨0,isZero_zero C,Thick.zero⟩

public instance thickShift : ObjectProperty.IsStableUnderShift (Thick S) ℤ where
  isStableUnderShiftBy n := ⟨fun _ h => Thick.shift n h⟩

public instance thickTriangulated : ObjectProperty.IsTriangulated (Thick S) where
  toIsTriangulatedClosed₂ := .mk' (fun T hT h₁ h₃ => Thick.extension T hT h₁ h₃)

/-- Minimality proves that this is the thick subcategory generated by S. -/
theorem thick_minimal (P : ObjectProperty C) [P.IsTriangulated] [P.IsStableUnderRetracts]
    (h : S ≤ P) : Thick S ≤ P := by
  intro X hX
  induction hX with
  | generator hX => exact h _ hX
  | zero => exact P.prop_zero
  | iso e _ ih => exact P.prop_of_iso e ih
  | shift n _ ih => exact P.le_shift n _ ih
  | extension T hT _ _ ih₁ ih₃ => exact P.ext_of_isTriangulatedClosed₂ T hT ih₁ ih₃
  | retract r _ ih => exact P.prop_of_retract r ih

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]

omit [F.Additive] in
/-- Exact evaluation kills the whole thick closure once it kills the generators. -/
theorem kills_thick (hS : ∀ X, S X → IsZero (F.obj X)) :
    ∀ X, Thick S X → IsZero (F.obj X) := by
  intro X hX
  induction hX with
  | generator hX => exact hS _ hX
  | zero => exact F.map_isZero (isZero_zero C)
  | iso e _ ih => exact ih.of_iso (F.mapIso e).symm
  | shift n _ ih =>
    exact ((shiftFunctor D n).map_isZero ih).of_iso ((F.commShiftIso n).app _)
  | extension T hT _ _ ih₁ ih₃ =>
    exact Triangle.isZero₂_of_isZero₁₃ _ (F.map_distinguished T hT) ih₁ ih₃
  | retract r _ ih =>
    apply (IsZero.iff_id_eq_zero _).2
    rw [← (r.map F).retract]
    change F.map r.i ≫ F.map r.r = 0
    rw [ih.eq_of_src (F.map r.r) 0, comp_zero]

omit [F.Additive] in
/-- Every morphism whose cone lies in the generated thick subcategory evaluates to an isomorphism. -/
theorem inverts_thick (hS : ∀ X, S X → IsZero (F.obj X)) :
    (ObjectProperty.trW (Thick S)).IsInvertedBy F := by
  rintro X Y f ⟨Z,g,h,hT,hZ⟩
  exact (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hT)).mp
    (kills_thick S F hS Z hZ)

/-- Evaluation on the actual localization at cones in the thick closure. -/
public def quotientEvaluation (hS : ∀ X, S X → IsZero (F.obj X)) :
    (ObjectProperty.trW (Thick S)).Localization ⥤ D :=
  Localization.lift F (inverts_thick S F hS) (ObjectProperty.trW (Thick S)).Q

public def quotientEvaluationFactors (hS : ∀ X, S X → IsZero (F.obj X)) :
    (ObjectProperty.trW (Thick S)).Q ⋙ quotientEvaluation S F hS ≅ F :=
  Localization.fac F (inverts_thick S F hS) (ObjectProperty.trW (Thick S)).Q
end LittleFinitistic.ThickEvaluation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.AmbientQuotientEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace LittleFinitistic
open BalancedTensor ThickEvaluation
universe u v
namespace QuadraticEncoding
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

/-- The ambient homotopy category; no bounded-projective identification is asserted here. -/
public abbrev Ambient := HomotopyCategory (ModuleCat.{u} (B P)ᵐᵒᵖ) (ComplexShape.up ℤ)

public def degreeZero := HomologicalComplex.single (ModuleCat.{u} (B P)ᵐᵒᵖ) (ComplexShape.up ℤ) (0 : ℤ)
public def coneS : Ambient P := (HomotopyCategory.quotient _ _).obj
  (CochainComplex.mappingCone ((degreeZero P).map (arrowModule01 P 0)))
public def coneS' : Ambient P := (HomotopyCategory.quotient _ _).obj
  (CochainComplex.mappingCone ((degreeZero P).map (arrowModule12 P 0)))

public def coneGenerators : ObjectProperty (Ambient P) := fun T => T = coneS P ∨ T = coneS' P

public def ambientDenominators : MorphismProperty (Ambient P) :=
  ObjectProperty.trW (Thick (coneGenerators P))

/-- A quotient fixed before Y is chosen, for the ambient homotopy category. -/
public abbrev AmbientQuotient := (ambientDenominators P).Localization

variable {P} {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

lemma eval_single_isIso {M M' : ModuleCat.{u} (B P)ᵐᵒᵖ} (f : M ⟶ M')
    [IsIso ((tensorFunctor k (B P) X.Evaluation).map f)] :
    IsIso ((homotopyEvaluation k (B P) X.Evaluation).map
      ((HomotopyCategory.quotient _ _).map ((degreeZero P).map f))) := by
  let F := tensorFunctor k (B P) X.Evaluation
  have h : IsIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ((degreeZero P).map f)) := by
    exact (NatIso.isIso_map_iff
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) (0 : ℤ)) f).mpr
      (by
        change IsIso ((HomologicalComplex.single _ (ComplexShape.up ℤ) (0 : ℤ)).map
          ((tensorFunctor k (B P) X.Evaluation).map f))
        infer_instance)
  change IsIso ((HomotopyCategory.quotient _ _).map
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ((degreeZero P).map f)))
  infer_instance

lemma evaluation_coneS_zero : IsZero ((homotopyEvaluation k (B P) X.Evaluation).obj (coneS P)) := by
  have := evaluation_s_isIso X
  have := eval_single_isIso X (arrowModule01 P 0)
  exact Triangle.isZero₃_of_isIso₁ _
    ((homotopyEvaluation k (B P) X.Evaluation).map_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished ((degreeZero P).map (arrowModule01 P 0))))
    (inferInstanceAs (IsIso ((homotopyEvaluation k (B P) X.Evaluation).map
      ((HomotopyCategory.quotient _ _).map ((degreeZero P).map (arrowModule01 P 0))))))

lemma evaluation_coneS'_zero : IsZero ((homotopyEvaluation k (B P) X.Evaluation).obj (coneS' P)) := by
  have := evaluation_s'_isIso X
  have := eval_single_isIso X (arrowModule12 P 0)
  exact Triangle.isZero₃_of_isIso₁ _
    ((homotopyEvaluation k (B P) X.Evaluation).map_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished ((degreeZero P).map (arrowModule12 P 0))))
    (inferInstanceAs (IsIso ((homotopyEvaluation k (B P) X.Evaluation).map
      ((HomotopyCategory.quotient _ _).map ((degreeZero P).map (arrowModule12 P 0))))))

lemma kills_coneGenerators : ∀ T, coneGenerators P T →
    IsZero ((homotopyEvaluation k (B P) X.Evaluation).obj T) := by
  rintro T (rfl | rfl)
  · exact evaluation_coneS_zero X
  · exact evaluation_coneS'_zero X

/-- Actual tensor evaluation on the ambient quotient, with the generator hypotheses proved. -/
public def ambientQuotientEvaluation : AmbientQuotient P ⥤
    HomotopyCategory (ModuleCat.{max u v} k) (ComplexShape.up ℤ) :=
  quotientEvaluation (coneGenerators P) (homotopyEvaluation k (B P) X.Evaluation)
    (kills_coneGenerators X)

public def ambientQuotientEvaluationFactors :
    (ambientDenominators P).Q ⋙ ambientQuotientEvaluation X ≅
      homotopyEvaluation k (B P) X.Evaluation :=
  quotientEvaluationFactors (coneGenerators P) (homotopyEvaluation k (B P) X.Evaluation)
    (kills_coneGenerators X)
end QuadraticEncoding
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedFiniteTensorEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BalancedTensor
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
variable (N : Type z) [AddCommGroup N] [Module k N] [Module A N]

public instance tensorFinite (M : Type w) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [FiniteDimensional k M] [FiniteDimensional k N] : FiniteDimensional k (Tensor k A M N) := by
  unfold Tensor
  infer_instance

theorem tensorFunctor_finite [FiniteDimensional k Aᵐᵒᵖ] [FiniteDimensional k N]
    (M : ModuleCat.{w} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ M] :
    FiniteDimensional k ((tensorFunctor k A N).obj M) := by
  let : Module.Finite Aᵐᵒᵖ (ScalarModule k A M) := inferInstanceAs (Module.Finite Aᵐᵒᵖ M)
  let : Module.Finite k (ScalarModule k A M) := Module.Finite.trans Aᵐᵒᵖ (ScalarModule k A M)
  exact inferInstanceAs (FiniteDimensional k (Tensor k A (ScalarModule k A M) N))

/-- The termwise evaluation preserves every actual zero term, hence bounded support. -/
theorem complex_zero (K : CochainComplex (ModuleCat.{w} Aᵐᵒᵖ) ℤ) (i : ℤ)
    (h : IsZero (K.X i)) :
    IsZero (((tensorFunctor k A N).mapHomologicalComplex (ComplexShape.up ℤ)).obj K |>.X i) :=
  (tensorFunctor k A N).map_isZero h

/-- A bounded input has a bounded output with the same interval of possible nonzero terms. -/
theorem bounded_support (K : CochainComplex (ModuleCat.{w} Aᵐᵒᵖ) ℤ) (a b : ℤ)
    (h : ∀ i, i < a ∨ b < i → IsZero (K.X i)) :
    ∀ i, i < a ∨ b < i →
      IsZero (((tensorFunctor k A N).mapHomologicalComplex (ComplexShape.up ℤ)).obj K |>.X i) :=
  fun i hi => complex_zero N K i (h i hi)
end LittleFinitistic.BalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.BoundedQuotientEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic
open BalancedTensor ThickEvaluation FiniteProjectiveHomotopy IdempotentTensor
universe u v

namespace FiniteProjectiveHomotopy
variable {R : Type u} [Ring R]

lemma single_property (M : ModuleCat.{v} R) [Module.Finite R M] [Projective M] (n : ℤ) :
    ComplexProperty R ((HomologicalComplex.single _ (.up ℤ) n).obj M) := by
  constructor
  · exact ⟨n,n,fun i hi => HomologicalComplex.isZero_single_obj_X (.up ℤ) n M i (by omega)⟩
  · intro i
    by_cases h : i=n
    · subst i
      let e := HomologicalComplex.singleObjXSelf (.up ℤ) n M
      exact ⟨finite_of_iso R e.symm,Projective.of_iso e.symm inferInstance⟩
    · exact finite_projective_of_isZero R _
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) n M i h)
end FiniteProjectiveHomotopy

namespace QuadraticEncoding
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

public instance vertexModuleFinite (i : Fin 3) : Module.Finite (B P)ᵐᵒᵖ (vertexModule P i) := by
  let e := Representation.vertexId (P := P) i
  have he : e*e=e := (ThreeVertexAlgebra.directedSystem (composition P)).idem i
  apply Module.Finite.of_surjective (splitProjection he)
  intro m
  exact ⟨MulOpposite.op m.val,Subtype.ext m.property⟩

public instance vertexModuleProjective (i : Fin 3) : Projective (vertexModule P i) := by
  have : Module.Projective (B P)ᵐᵒᵖ (vertexModule P i) :=
    rightIdeal_projective ((ThreeVertexAlgebra.directedSystem (composition P)).idem i)
  exact ModuleCat.projective_of_categoryTheory_projective (vertexModule P i)

/-- The exact bounded-projective source category used in Section 3. -/
public abbrev BoundedK := K.{u,u} (B P)ᵐᵒᵖ

public def boundedConeS : BoundedK P := ⟨coneS P,
  mappingCone_property _ _ (single_property (vertexModule P 0) 0) (single_property (vertexModule P 1) 0)⟩
public def boundedConeS' : BoundedK P := ⟨coneS' P,
  mappingCone_property _ _ (single_property (vertexModule P 1) 0) (single_property (vertexModule P 2) 0)⟩

public def boundedConeGenerators : ObjectProperty (BoundedK P) :=
  fun T => T = boundedConeS P ∨ T = boundedConeS' P

public abbrev boundedDenominators : MorphismProperty (BoundedK P) :=
  ObjectProperty.trW (Thick (boundedConeGenerators P))

/-- The actual localization of K^b(proj-B) by the thick subcategory generated by the two cones. -/
public abbrev BoundedQ := (boundedDenominators P).Localization

variable {P} {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

public def boundedEvaluation : BoundedK P ⥤ HomotopyCategory (ModuleCat.{max u v} k) (.up ℤ) :=
  inclusion (B P)ᵐᵒᵖ ⋙ homotopyEvaluation k (B P) X.Evaluation

public instance boundedEvaluationAdditive : (boundedEvaluation X).Additive :=
  inferInstanceAs (inclusion (B P)ᵐᵒᵖ ⋙ homotopyEvaluation k (B P) X.Evaluation).Additive
public instance boundedEvaluationShift : (boundedEvaluation X).CommShift ℤ :=
  inferInstanceAs ((inclusion (B P)ᵐᵒᵖ ⋙ homotopyEvaluation k (B P) X.Evaluation).CommShift ℤ)
public instance boundedEvaluationTriangulated : (boundedEvaluation X).IsTriangulated :=
  inferInstanceAs (inclusion (B P)ᵐᵒᵖ ⋙ homotopyEvaluation k (B P) X.Evaluation).IsTriangulated

lemma boundedEvaluation_kills_generators : ∀ T, boundedConeGenerators P T →
    IsZero ((boundedEvaluation X).obj T) := by
  rintro T (rfl | rfl)
  · exact evaluation_coneS_zero X
  · exact evaluation_coneS'_zero X

/-- Tensor evaluation on the manuscript's fixed quotient; no generator-vanishing assumption remains. -/
public def boundedQuotientEvaluation : BoundedQ P ⥤ HomotopyCategory (ModuleCat.{max u v} k) (.up ℤ) :=
  quotientEvaluation (boundedConeGenerators P) (boundedEvaluation X)
    (boundedEvaluation_kills_generators X)

public def boundedQuotientEvaluationFactors :
    (boundedDenominators P).Q ⋙ boundedQuotientEvaluation X ≅ boundedEvaluation X :=
  quotientEvaluationFactors (boundedConeGenerators P) (boundedEvaluation X)
    (boundedEvaluation_kills_generators X)

/-- Evaluation of every bounded-projective representative has bounded finite-dimensional terms. -/
theorem boundedEvaluation_finite [FiniteDimensional k Y] (T : BoundedK P) :
    (∃ a b : ℤ, ∀ i, i < a ∨ b < i → IsZero (((boundedEvaluation X).obj T).as.X i)) ∧
    ∀ i, FiniteDimensional k (((boundedEvaluation X).obj T).as.X i) := by
  obtain ⟨⟨a,b,hb⟩,hp⟩ := T.property
  constructor
  · exact ⟨a,b,bounded_support X.Evaluation T.obj.as a b hb⟩
  · intro i
    have := (hp i).1
    have : FiniteDimensional k (B P) := finiteDimensional P
    exact tensorFunctor_finite X.Evaluation (T.obj.as.X i)
end QuadraticEncoding
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.LocalizedEvaluationStructure ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.QuadraticEncoding
open ThickEvaluation
universe u v
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

/-- The constructed quotient carries its canonical triangulated structure. -/
theorem boundedQ_triangulated : IsTriangulated (BoundedQ P) := inferInstance

variable {P} {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

public instance quotientEvaluationAdditive : (boundedQuotientEvaluation X).Additive := by
  rw [Localization.functor_additive_iff (boundedDenominators P).Q (boundedDenominators P)]
  exact Functor.additive_of_iso (boundedQuotientEvaluationFactors X).symm

public instance quotientEvaluationLifting : Localization.Lifting
    (boundedDenominators P).Q (boundedDenominators P)
    (boundedEvaluation X) (boundedQuotientEvaluation X) :=
  ⟨boundedQuotientEvaluationFactors X⟩

public instance quotientEvaluationShift : (boundedQuotientEvaluation X).CommShift ℤ :=
  Functor.commShiftOfLocalization (boundedDenominators P).Q (boundedDenominators P) ℤ
    (boundedEvaluation X) (boundedQuotientEvaluation X)

public instance quotientEvaluationFactorsShift :
    NatTrans.CommShift (boundedQuotientEvaluationFactors X).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (Localization.Lifting.iso (boundedDenominators P).Q (boundedDenominators P)
      (boundedEvaluation X) (boundedQuotientEvaluation X)).hom ℤ)

public instance quotientEvaluationTriangulated : (boundedQuotientEvaluation X).IsTriangulated := by
  have : (boundedDenominators P).Q.mapArrow.EssSurj :=
    Localization.essSurj_mapArrow (boundedDenominators P).Q (boundedDenominators P)
  exact Functor.isTriangulated_of_precomp_iso (boundedQuotientEvaluationFactors X)
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.BoundedQuotientGenerators ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace LittleFinitistic.QuadraticEncoding
open FiniteProjectiveHomotopy ThickEvaluation
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

/-- The actual degree-zero right vertex projective in K. -/
public def vertexK (i : Fin 3) : BoundedK P :=
  ⟨(HomotopyCategory.quotient _ _).obj ((degreeZero P).obj (vertexModule P i)),
    single_property (vertexModule P i) 0⟩

public def arrowK01 (h : Fin (d+1)) : vertexK P 0 ⟶ vertexK P 1 :=
  (inclusion (B P)ᵐᵒᵖ).preimage
    ((HomotopyCategory.quotient _ _).map ((degreeZero P).map (arrowModule01 P h)))
public def arrowK12 (h : Fin (d+1)) : vertexK P 1 ⟶ vertexK P 2 :=
  (inclusion (B P)ᵐᵒᵖ).preimage
    ((HomotopyCategory.quotient _ _).map ((degreeZero P).map (arrowModule12 P h)))

theorem s_denominator : boundedDenominators P (arrowK01 P 0) := by
  obtain ⟨Z,g,h,hT⟩ := distinguished_cocone_triangle (arrowK01 P 0)
  let I := inclusion (B P)ᵐᵒᵖ
  have e : I.obj Z ≅ I.obj (boundedConeS P) :=
    Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (I.map_distinguished _ hT)
      (HomotopyCategory.mappingCone_triangleh_distinguished
        ((degreeZero P).map (arrowModule01 P 0))) (Iso.refl _) (Iso.refl _) (by
          change I.map (arrowK01 P 0) ≫ 𝟙 _ = 𝟙 _ ≫
            (HomotopyCategory.quotient _ _).map ((degreeZero P).map (arrowModule01 P 0))
          unfold arrowK01
          erw [Functor.map_preimage]
          simp
          exact Category.comp_id _))
  have eK : Z ≅ boundedConeS P := I.preimageIso e
  exact ⟨Z,g,h,hT,Thick.iso eK.symm (Thick.generator (Or.inl rfl))⟩

public instance quotient_s_isIso : IsIso ((boundedDenominators P).Q.map (arrowK01 P 0)) :=
  Localization.inverts (boundedDenominators P).Q (boundedDenominators P) _ (s_denominator P)

theorem s'_denominator : boundedDenominators P (arrowK12 P 0) := by
  obtain ⟨Z,g,h,hT⟩ := distinguished_cocone_triangle (arrowK12 P 0)
  let I := inclusion (B P)ᵐᵒᵖ
  have e : I.obj Z ≅ I.obj (boundedConeS' P) :=
    Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (I.map_distinguished _ hT)
      (HomotopyCategory.mappingCone_triangleh_distinguished
        ((degreeZero P).map (arrowModule12 P 0))) (Iso.refl _) (Iso.refl _) (by
          change I.map (arrowK12 P 0) ≫ 𝟙 _ = 𝟙 _ ≫
            (HomotopyCategory.quotient _ _).map ((degreeZero P).map (arrowModule12 P 0))
          unfold arrowK12
          erw [Functor.map_preimage]
          simp
          exact Category.comp_id _))
  have eK : Z ≅ boundedConeS' P := I.preimageIso e
  exact ⟨Z,g,h,hT,Thick.iso eK.symm (Thick.generator (Or.inr rfl))⟩

public instance quotient_s'_isIso : IsIso ((boundedDenominators P).Q.map (arrowK12 P 0)) :=
  Localization.inverts (boundedDenominators P).Q (boundedDenominators P) _ (s'_denominator P)

/-- The three actual images in the fixed quotient. -/
public def vertexQ (i : Fin 3) : BoundedQ P := (boundedDenominators P).Q.obj (vertexK P i)
public def arrowQ01 (h : Fin (d+1)) : vertexQ P 0 ⟶ vertexQ P 1 :=
  (boundedDenominators P).Q.map (arrowK01 P h)
public def arrowQ12 (h : Fin (d+1)) : vertexQ P 1 ⟶ vertexQ P 2 :=
  (boundedDenominators P).Q.map (arrowK12 P h)

public instance arrowQ01_zero_isIso : IsIso (arrowQ01 P 0) := quotient_s_isIso P
public instance arrowQ12_zero_isIso : IsIso (arrowQ12 P 0) := quotient_s'_isIso P

/-- The normalized generator s^{-1} a_h on L=E_0 in Q. -/
public def normalizedGenerator (h : Fin d) : End (vertexQ P 0) :=
  arrowQ01 P h.succ ≫ inv (arrowQ01 P 0)
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.EvaluationFromAlgebra ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.QuadraticEncoding
universe u v w
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable {R : Type v} [Ring R] [Algebra k R]

/-- The displayed finite list of quadratic equations, in an arbitrary k-algebra. -/
public def Relations.Satisfies (x : Fin d → R) : Prop := ∀ j,
  (∑ h, ∑ l, P.quadratic j h l • (x h * x l)) +
    (∑ h, P.linear j h • x h) + P.constant j • (1 : R) = 0

namespace Representation
variable {P} {Y : Type w} [AddCommGroup Y] [Module k Y]

/-- Evaluate the quadratic presentation in any actual algebra action. -/
public def ofAction (x : Fin d → R) (hx : P.Satisfies x) (ρ : R →ₐ[k] Module.End k Y) :
    Representation P Y where
  generator h := ρ (x h)
  relation j := by
    have h := congrArg ρ (hx j)
    simpa only [map_add, map_sum, map_smul, map_mul, map_one, map_zero] using h

/-- In particular, every R-module supplies the required representation. -/
public def ofModule (x : Fin d → R) (hx : P.Satisfies x)
    [Module R Y] [IsScalarTower k R Y] : Representation P Y :=
  ofAction x hx (Algebra.lsmul k k Y)

@[simp] theorem ofModule_generator (x : Fin d → R) (hx : P.Satisfies x)
    [Module R Y] [IsScalarTower k R Y] (h : Fin d) (y : Y) :
    (ofModule (Y := Y) x hx).generator h y = x h • y := rfl
end Representation
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.QuotientRelations ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.QuadraticEncoding
open Representation IdempotentTensor FiniteProjectiveHomotopy
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

public instance boundedKLinear : Linear k (BoundedK P) := inferInstance
public instance boundedQLinear : Linear k (BoundedQ P) := inferInstance

lemma pathMap_target (z : Paths k d) : vertexId (P := P) 2 * pathMap P z = pathMap P z := by
  change ThreeVertexAlgebra.mul (composition P) (0,0,1,0,0,0)
    (0,0,0,0,0,(relationSpace P).mkQ z) = _
  simp [ThreeVertexAlgebra.mul, pathMap, lengthTwo]

/-- Left multiplication by a length-two path, as a linear family of module maps. -/
public def pathModuleMap : Paths k d →ₗ[k] (vertexModule P 0 ⟶ vertexModule P 2) where
  toFun z := ModuleCat.ofHom (leftMultiply (pathMap P z) (pathMap_target P z))
  map_add' z w := by
    ext m : 2
    apply Subtype.ext
    change pathMap P (z+w) * m.val = pathMap P z * m.val + pathMap P w * m.val
    rw [map_add, add_mul]
  map_smul' c z := by
    ext m : 2
    apply Subtype.ext
    change pathMap P (c • z) * m.val = (pathMap P z * m.val) * algebraMap k (B P) c
    rw [map_smul, smul_mul_assoc, Algebra.smul_def, Algebra.commutes]

lemma pathModuleMap_basis (h l : Fin (d+1)) :
    pathModuleMap P (basis h ⊗ₜ[k] basis l) = arrowModule01 P l ≫ arrowModule12 P h := by
  ext m : 2
  apply Subtype.ext
  change pathMap P (basis h ⊗ₜ[k] basis l) * m.val = arrow12 P h * (arrow01 P l * m.val)
  rw [← arrow_product, mul_assoc]

public instance degreeZeroAdditive : (degreeZero P).Additive := by
  dsimp [degreeZero]
  infer_instance
public instance degreeZeroLinear : (degreeZero P).Linear k :=
  inferInstanceAs ((CochainComplex.singleFunctor (ModuleCat.{u} (B P)ᵐᵒᵖ) 0).Linear k)

public def vertexHomEquiv (i j : Fin 3) : (vertexK P i ⟶ vertexK P j) ≃ₗ[k]
    ((inclusion (B P)ᵐᵒᵖ).obj (vertexK P i) ⟶ (inclusion (B P)ᵐᵒᵖ).obj (vertexK P j)) :=
  LinearEquiv.ofBijective ((inclusion (B P)ᵐᵒᵖ).mapLinearMap k)
    ⟨(inclusion (B P)ᵐᵒᵖ).map_injective, (inclusion (B P)ᵐᵒᵖ).map_surjective⟩

/-- Transport module maps to the concrete degree-zero objects of K. -/
public def vertexHomMap (i j : Fin 3) :
    (vertexModule P i ⟶ vertexModule P j) →ₗ[k] (vertexK P i ⟶ vertexK P j) :=
  (vertexHomEquiv P i j).symm.toLinearMap.comp
      (((HomotopyCategory.quotient _ _).mapLinearMap k).comp ((degreeZero P).mapLinearMap k))

lemma vertexHomMap_eq (i j : Fin 3) (f : vertexModule P i ⟶ vertexModule P j) :
    vertexHomMap P i j f = (inclusion (B P)ᵐᵒᵖ).preimage
      ((HomotopyCategory.quotient _ _).map ((degreeZero P).map f)) := by
  apply (inclusion (B P)ᵐᵒᵖ).map_injective
  erw [Functor.map_preimage]
  exact (vertexHomEquiv P i j).apply_symm_apply _

lemma vertexHomMap_comp {i j l : Fin 3} (f : vertexModule P i ⟶ vertexModule P j)
    (g : vertexModule P j ⟶ vertexModule P l) :
    vertexHomMap P i l (f ≫ g) = vertexHomMap P i j f ≫ vertexHomMap P j l g := by
  rw [vertexHomMap_eq,vertexHomMap_eq,vertexHomMap_eq]
  apply (inclusion (B P)ᵐᵒᵖ).map_injective
  erw [(inclusion (B P)ᵐᵒᵖ).map_comp]
  erw [Functor.map_preimage,Functor.map_preimage,Functor.map_preimage]
  rw [(degreeZero P).map_comp]
  exact (HomotopyCategory.quotient _ _).map_comp _ _

public def pathQMap : Paths k d →ₗ[k] (vertexQ P 0 ⟶ vertexQ P 2) :=
  ((boundedDenominators P).Q.mapLinearMap k).comp
    ((vertexHomMap P 0 2).comp (pathModuleMap P))

lemma pathQMap_basis (h l : Fin (d+1)) :
    pathQMap P (basis h ⊗ₜ[k] basis l) = arrowQ01 P l ≫ arrowQ12 P h := by
  change (boundedDenominators P).Q.map
    (vertexHomMap P 0 2 (pathModuleMap P (basis h ⊗ₜ[k] basis l))) = _
  rw [pathModuleMap_basis,vertexHomMap_comp,Functor.map_comp,vertexHomMap_eq,vertexHomMap_eq]
  rfl

lemma pathModuleMap_kills (z : Paths k d) (hz : z ∈ relationSpace P) : pathModuleMap P z = 0 := by
  ext m : 2
  apply Subtype.ext
  change pathMap P z * m.val = 0
  rw [(pathMap_eq_zero_iff P z).mpr hz,zero_mul]

lemma pathQMap_kills (z : Paths k d) (hz : z ∈ relationSpace P) : pathQMap P z = 0 := by
  change (boundedDenominators P).Q.map (vertexHomMap P 0 2 (pathModuleMap P z)) = 0
  rw [pathModuleMap_kills P z hz,map_zero,Functor.map_zero]

lemma quotient_commutation (h : Fin d) :
    arrowQ01 P 0 ≫ arrowQ12 P h.succ = arrowQ01 P h.succ ≫ arrowQ12 P 0 := by
  have hz := pathQMap_kills P (commutation h)
    (Submodule.subset_span (Or.inl ⟨h,rfl⟩))
  simpa only [commutation,map_sub,pathQMap_basis,sub_eq_zero] using hz

lemma quotient_homogenized (j : Fin t) :
    (∑ h, ∑ l, P.quadratic j h l • (arrowQ01 P l.succ ≫ arrowQ12 P h.succ)) +
    (∑ h, P.linear j h • (arrowQ01 P h.succ ≫ arrowQ12 P 0)) +
    P.constant j • (arrowQ01 P 0 ≫ arrowQ12 P 0) = 0 := by
  have hz := pathQMap_kills P (homogenized P j)
    (Submodule.subset_span (Or.inr ⟨j,rfl⟩))
  simpa only [homogenized,map_add,map_sum,map_smul,pathQMap_basis] using hz
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selection.GroupAlgebraPresentation ===
section
namespace OAI
/-! Section 2 bridge. All algebras here are associative, unital, and may be
noncommutative. The defining congruence is generated by finitely many equations
in a free associative algebra; no commutative finite-presentation API is used. -/
noncomputable section
namespace LittleFinitistic.GroupAlgebraPresentation

variable (R : Type*) [CommRing R] (α : Type*)

/-- A representative word, chosen only to turn a group relator into a polynomial. -/
public def word (g : FreeGroup α) : List (α × Bool) :=
  Classical.choose (Quot.exists_rep g)

theorem word_spec (g : FreeGroup α) : FreeGroup.mk (word α g) = g :=
  Classical.choose_spec (Quot.exists_rep g)

public def polynomial (g : FreeGroup α) : FreeAlgebra R (α × Bool) :=
  ((word α g).map (FreeAlgebra.ι R)).prod

variable {α R}

theorem eval_polynomial {A : Type*} [Ring A] [Algebra R A]
    (f : α → Aˣ) (F : FreeAlgebra R (α × Bool) →ₐ[R] A)
    (hf : ∀ a b, F (FreeAlgebra.ι R (a,b)) =
      ↑(if b then f a else (f a)⁻¹)) (g : FreeGroup α) :
    F (polynomial R α g) = ↑(FreeGroup.lift f g) := by
  conv_rhs => rw [← word_spec α g]
  simp only [polynomial, map_list_prod, List.map_map, FreeGroup.lift_mk]
  induction word α g with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨a,b⟩
    simp only [List.map_cons, List.prod_cons, Function.comp_apply, Units.val_mul]
    rw [hf, ih]
    cases b <;> rfl

variable (R α) (rels : Set (FreeGroup α))

public abbrev Letter := α × Bool
public abbrev EquationIndex := (α × Bool) ⊕ rels

/-- Two inverse equations per generator, and one polynomial per group relator. -/
public def equation : EquationIndex α rels → FreeAlgebra R (Letter α)
  | .inl (a,b) => FreeAlgebra.ι R (a,b) * FreeAlgebra.ι R (a,!b)
  | .inr r => polynomial R α r

public def relations : RingCon (FreeAlgebra R (Letter α)) :=
  ringConGen (fun x y => ∃ i : EquationIndex α rels, x = equation R α rels i ∧ y = 1)

public abbrev PresentedAlgebra := (relations R α rels).Quotient

public def quotientMap : FreeAlgebra R (Letter α) →ₐ[R] PresentedAlgebra R α rels :=
  (relations R α rels).mkₐ R

theorem equation_holds (i : EquationIndex α rels) :
    quotientMap R α rels (equation R α rels i) = 1 := by
  exact (relations R α rels).eq.mpr (RingConGen.Rel.of _ _ ⟨i,rfl,rfl⟩)

public def generatorUnit (a : α) : (PresentedAlgebra R α rels)ˣ where
  val := quotientMap R α rels (FreeAlgebra.ι R (a,true))
  inv := quotientMap R α rels (FreeAlgebra.ι R (a,false))
  val_inv := by simpa [equation, map_mul] using equation_holds R α rels (.inl (a,true))
  inv_val := by simpa [equation, map_mul] using equation_holds R α rels (.inl (a,false))

theorem quotient_letter (a : α) (b : Bool) :
    quotientMap R α rels (FreeAlgebra.ι R (a,b)) =
      ↑(if b then generatorUnit R α rels a else (generatorUnit R α rels a)⁻¹) := by
  cases b <;> rfl

theorem unit_relator (r : FreeGroup α) (hr : r ∈ rels) :
    FreeGroup.lift (generatorUnit R α rels) r = 1 := by
  apply Units.ext
  rw [← eval_polynomial _ _ (quotient_letter R α rels)]
  exact equation_holds R α rels (.inr ⟨r,hr⟩)

public def groupToUnits : PresentedGroup rels →* (PresentedAlgebra R α rels)ˣ :=
  PresentedGroup.toGroup (unit_relator R α rels)

public def fromGroupAlgebra : MonoidAlgebra R (PresentedGroup rels) →ₐ[R] PresentedAlgebra R α rels :=
  MonoidAlgebra.lift R _ _ ((Units.coeHom _).comp (groupToUnits R α rels))

public def groupAlgebraUnit (a : α) : (MonoidAlgebra R (PresentedGroup rels))ˣ :=
  (MonoidAlgebra.of R (PresentedGroup rels)).toHomUnits (PresentedGroup.of a)

public def evaluation : FreeAlgebra R (Letter α) →ₐ[R] MonoidAlgebra R (PresentedGroup rels) :=
  FreeAlgebra.lift R (fun (a,b) =>
    ↑(if b then groupAlgebraUnit R α rels a else (groupAlgebraUnit R α rels a)⁻¹))

theorem evaluation_polynomial (r : FreeGroup α) :
    evaluation R α rels (polynomial R α r) =
      MonoidAlgebra.of R _ (PresentedGroup.mk rels r) := by
  rw [eval_polynomial (groupAlgebraUnit R α rels) _ (by intros; simp [evaluation])]
  have h : FreeGroup.lift (groupAlgebraUnit R α rels) =
      (MonoidAlgebra.of R (PresentedGroup rels)).toHomUnits.comp (PresentedGroup.mk rels) := by
    apply FreeGroup.ext_hom
    intro a
    simp [groupAlgebraUnit, PresentedGroup.of]
  rw [h]
  rfl

theorem evaluation_equation (i : EquationIndex α rels) :
    evaluation R α rels (equation R α rels i) = 1 := by
  rcases i with ⟨a,b⟩ | ⟨r,hr⟩
  · cases b <;> simp [equation, evaluation]
  · rw [equation, evaluation_polynomial]
    have h : PresentedGroup.mk rels r = 1 := by
      exact PresentedGroup.one_of_mem hr
    rw [h, map_one]

public def toGroupAlgebra : PresentedAlgebra R α rels →ₐ[R] MonoidAlgebra R (PresentedGroup rels) :=
  (relations R α rels).liftₐ (evaluation R α rels)
    (RingCon.ringConGen_le.mpr (by
      rintro x y ⟨i,rfl,rfl⟩
      exact (evaluation_equation R α rels i).trans (map_one _).symm))

@[simp] theorem toGroupAlgebra_quotient (x : FreeAlgebra R (Letter α)) :
    toGroupAlgebra R α rels (quotientMap R α rels x) = evaluation R α rels x := rfl

@[simp] theorem fromGroupAlgebra_of (a : α) :
    fromGroupAlgebra R α rels (MonoidAlgebra.of R _ (PresentedGroup.of a)) =
      quotientMap R α rels (FreeAlgebra.ι R (a,true)) := by
  simp [fromGroupAlgebra, groupToUnits, generatorUnit]

@[simp] theorem fromGroupAlgebra_inv_of (a : α) :
    fromGroupAlgebra R α rels (MonoidAlgebra.of R _ (PresentedGroup.of a)⁻¹) =
      quotientMap R α rels (FreeAlgebra.ι R (a,false)) := by
  simp [fromGroupAlgebra, groupToUnits, generatorUnit]

@[simp] theorem from_to_letter (a : α) (b : Bool) :
    fromGroupAlgebra R α rels (evaluation R α rels (FreeAlgebra.ι R (a,b))) =
      quotientMap R α rels (FreeAlgebra.ι R (a,b)) := by
  cases b
  · simpa only [evaluation, FreeAlgebra.lift_ι_apply, Bool.false_eq_true, ite_false, groupAlgebraUnit, ← map_inv, MonoidHom.coe_toHomUnits]
      using fromGroupAlgebra_inv_of R α rels a
  · simpa only [evaluation, FreeAlgebra.lift_ι_apply, ite_true, groupAlgebraUnit, MonoidHom.coe_toHomUnits]
      using fromGroupAlgebra_of R α rels a

theorem from_to : (fromGroupAlgebra R α rels).comp (toGroupAlgebra R α rels) =
    AlgHom.id R (PresentedAlgebra R α rels) := by
  have h : ((fromGroupAlgebra R α rels).comp (toGroupAlgebra R α rels)).comp
      (quotientMap R α rels) = quotientMap R α rels := by
    apply FreeAlgebra.hom_ext
    funext ⟨a,b⟩
    exact from_to_letter R α rels a b
  apply AlgHom.ext
  intro x
  obtain ⟨p,rfl⟩ := (relations R α rels).mkₐ_surjective (α := R) x
  exact DFunLike.congr_fun h p

theorem to_from : (toGroupAlgebra R α rels).comp (fromGroupAlgebra R α rels) =
    AlgHom.id R (MonoidAlgebra R (PresentedGroup rels)) := by
  apply (MonoidAlgebra.lift R _ _).symm.injective
  have hext (f g : PresentedGroup rels →* MonoidAlgebra R (PresentedGroup rels))
      (h : ∀ a, f (PresentedGroup.of a) = g (PresentedGroup.of a)) : f = g := by
    have hh : f.comp (PresentedGroup.mk rels) = g.comp (PresentedGroup.mk rels) :=
      FreeGroup.ext_hom _ _ h
    apply MonoidHom.ext
    intro x
    obtain ⟨r,rfl⟩ := PresentedGroup.mk_surjective rels x
    exact DFunLike.congr_fun hh r
  apply hext
  intro a
  change toGroupAlgebra R α rels
    (fromGroupAlgebra R α rels (MonoidAlgebra.of R _ (PresentedGroup.of a))) = _
  rw [fromGroupAlgebra_of, toGroupAlgebra_quotient]
  simp [evaluation, groupAlgebraUnit]

/-- Explicit free associative algebra quotient presenting the group algebra. -/
public def quotientEquiv : PresentedAlgebra R α rels ≃ₐ[R] MonoidAlgebra R (PresentedGroup rels) :=
  AlgEquiv.ofAlgHom (toGroupAlgebra R α rels) (fromGroupAlgebra R α rels)
    (to_from R α rels) (from_to R α rels)


/-- A finite presentation in the category of associative unital R-algebras.
The finite generating set is not required to commute. A ring congruence is
closed under multiplication on either side; these are two-sided equations. -/
public def HasFinitePresentation (A : Type*) [Ring A] [Algebra R A] : Prop :=
  ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ)
    (lhs rhs : κ → FreeAlgebra R ι),
    Nonempty ((ringConGen (fun x y => ∃ i, x = lhs i ∧ y = rhs i)).Quotient ≃ₐ[R] A)

variable {R} in
/-- Transport of a finite noncommutative presentation along an algebra equivalence. -/
theorem HasFinitePresentation.of_equiv {A B : Type*} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (h : HasFinitePresentation R A) (e : A ≃ₐ[R] B) :
    HasFinitePresentation R B := by
  obtain ⟨ι,κ,hι,hκ,lhs,rhs,⟨q⟩⟩ := h
  exact ⟨ι,κ,hι,hκ,lhs,rhs,⟨q.trans e⟩⟩

/-- Finitely many group generators and relators give finitely many algebra
letters and equations, and the explicit quotient is the group algebra. -/
theorem presentedGroup_hasFinitePresentation (ι : Type) [Finite ι]
    (s : Set (FreeGroup ι)) [Finite s] :
    HasFinitePresentation R (MonoidAlgebra R (PresentedGroup s)) := by
  exact ⟨Letter ι, EquationIndex ι s, inferInstance, inferInstance,
    equation R ι s, fun _ => 1, ⟨quotientEquiv R ι s⟩⟩

/-- General Section 2 bridge, with no commutativity assumption on the group
or its group algebra and no finite-presentation assumption on the algebra. -/
theorem groupAlgebra_hasFinitePresentation (G : Type*) [Group G]
    [Group.IsFinitelyPresented G] : HasFinitePresentation R (MonoidAlgebra R G) := by
  obtain ⟨n,s,hs,⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  let : Finite s := hs
  exact (presentedGroup_hasFinitePresentation R (Fin n) s).of_equiv
    (MonoidAlgebra.domCongr R R e.symm)


/-- Polynomial zero relations for the same explicit presentation. -/
public def zeroRelations : RingCon (FreeAlgebra R (Letter α)) :=
  ringConGen (fun x y => ∃ i : EquationIndex α rels,
    x = equation R α rels i - 1 ∧ y = 0)

/-- Writing each equation p = 1 as p - 1 = 0 does not change the quotient.
This matches the manuscript notation k⟨x₁,...,x_d⟩/(p₁,...,p_t). -/
theorem relations_eq_zeroRelations : relations R α rels = zeroRelations R α rels := by
  apply le_antisymm
  · apply RingCon.ringConGen_le.mpr
    rintro x y ⟨i,rfl,rfl⟩
    have h : zeroRelations R α rels (equation R α rels i - 1) 0 :=
      RingConGen.Rel.of _ _ ⟨i,rfl,rfl⟩
    have hh := (zeroRelations R α rels).add h ((zeroRelations R α rels).refl 1)
    simpa only [sub_add_cancel, zero_add] using hh
  · apply RingCon.ringConGen_le.mpr
    rintro x y ⟨i,rfl,rfl⟩
    have h : relations R α rels (equation R α rels i) 1 :=
      RingConGen.Rel.of _ _ ⟨i,rfl,rfl⟩
    have hh := (relations R α rels).add h ((relations R α rels).refl (-1))
    simpa only [← sub_eq_add_neg, sub_self] using hh

/-- The explicit presentation is also a quotient by finitely many polynomial
zero relations, in the exact form used by Section 3 of the manuscript. -/
public def zeroQuotientEquiv : (zeroRelations R α rels).Quotient ≃ₐ[R]
    MonoidAlgebra R (PresentedGroup rels) :=
  relations_eq_zeroRelations R α rels ▸ quotientEquiv R α rels

end LittleFinitistic.GroupAlgebraPresentation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.QuadraticPresentation ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.QuadraticPresentation

variable (R : Type*) [CommRing R] (α : Type*)

public def word (w : List α) : FreeAlgebra R α := (w.map (FreeAlgebra.ι R)).prod

@[simp] theorem word_nil : word R α [] = 1 := rfl
@[simp] theorem word_append (u v : List α) :
    word R α (u ++ v) = word R α u * word R α v := by
  simp [word]
@[simp] theorem word_singleton (a : α) : word R α [a] = FreeAlgebra.ι R a := by
  simp [word]

public def coefficients (p : FreeAlgebra R α) : FreeMonoid α →₀ R :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff

theorem expansion (p : FreeAlgebra R α) :
    (coefficients R α p).sum (fun w c => c • word R α w.toList) = p := by
  have h := FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm_apply_apply p
  change MonoidAlgebra.lift R (FreeAlgebra R α) (FreeMonoid α)
    (FreeMonoid.lift (FreeAlgebra.ι R))
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid p) = p at h
  simpa only [MonoidAlgebra.lift_apply, FreeMonoid.lift_apply, coefficients, word] using h

/-- Degree at most n means an R-linear combination of words of length at most n.
This definition includes zero, constants, and linear terms. -/
public def degreeLE (n : ℕ) : Submodule R (FreeAlgebra R α) :=
  Submodule.span R {p | ∃ w : List α, w.length ≤ n ∧ p = word R α w}

variable {R α}
theorem word_mem_degreeLE (w : List α) (n : ℕ) (h : w.length ≤ n) :
    word R α w ∈ degreeLE R α n :=
  Submodule.subset_span ⟨w,h,rfl⟩

theorem one_mem_degreeLE (n : ℕ) : (1 : FreeAlgebra R α) ∈ degreeLE R α n := by
  simpa using word_mem_degreeLE (R := R) ([] : List α) n (Nat.zero_le n)

theorem generator_mem_degreeLE (a : α) : FreeAlgebra.ι R a ∈ degreeLE R α 2 := by
  simpa using word_mem_degreeLE (R := R) [a] 2 (by simp)

theorem product_mem_degreeLE (a b : α) :
    FreeAlgebra.ι R a * FreeAlgebra.ι R b ∈ degreeLE R α 2 := by
  simpa [word] using word_mem_degreeLE (R := R) [a,b] 2 (by simp)

variable (R α)
/-- A single common bound for every monomial in finitely many relations. -/
theorem exists_word_bound {κ : Type*} [Finite κ] (p : κ → FreeAlgebra R α) :
    ∃ N : ℕ, ∀ i w, w ∈ (coefficients R α (p i)).support → w.toList.length ≤ N := by
  let := Fintype.ofFinite κ
  classical
  refine ⟨Finset.univ.sup (fun i => (coefficients R α (p i)).support.sup
    (fun w => w.toList.length)), ?_⟩
  intro i w hw
  exact (Finset.le_sup (f := fun w : FreeMonoid α => w.toList.length) hw).trans
    (Finset.le_sup (f := fun i => (coefficients R α (p i)).support.sup
      (fun w => w.toList.length)) (Finset.mem_univ i))



public abbrev Word (N : ℕ) := {w : List α // w.length ≤ N}
public abbrev Letter (N : ℕ) := α ⊕ Word α N
public abbrev Step (N : ℕ) := {s : List α × α // (s.1 ++ [s.2]).length ≤ N}

public instance word_finite [Finite α] (N : ℕ) : Finite (Word α N) :=
  List.finite_length_le α N

public instance step_finite [Finite α] (N : ℕ) : Finite (Step α N) := by
  apply Finite.of_injective (fun s : Step α N =>
    ((⟨s.val.1, by have := s.property; simp only [List.length_append,
      List.length_singleton] at this; omega⟩ : Word α N), s.val.2))
  intro a b h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun x => x.1.val) h) (congrArg (fun x : Word α N × α => x.2) h)

public def wordPrefix {N : ℕ} (s : Step α N) : Word α N :=
  ⟨s.val.1, by have := s.property; simp only [List.length_append,
    List.length_singleton] at this; omega⟩
public def extended {N : ℕ} (s : Step α N) : Word α N := ⟨s.val.1 ++ [s.val.2], s.property⟩

public def inclusion (N : ℕ) : FreeAlgebra R α →ₐ[R] FreeAlgebra R (Letter α N) :=
  FreeAlgebra.lift R (fun a => FreeAlgebra.ι R (.inl a))

public def eliminate (N : ℕ) : FreeAlgebra R (Letter α N) →ₐ[R] FreeAlgebra R α :=
  FreeAlgebra.lift R (Sum.elim (FreeAlgebra.ι R) (fun w => word R α w.val))

public def encodeWord (N : ℕ) (w : FreeMonoid α) : FreeAlgebra R (Letter α N) :=
  if h : w.toList.length ≤ N then FreeAlgebra.ι R (.inr ⟨w.toList,h⟩) else 0

public def linearize (N : ℕ) (p : FreeAlgebra R α) : FreeAlgebra R (Letter α N) :=
  (coefficients R α p).sum (fun w c => c • encodeWord R α N w)

theorem eliminate_linearize (N : ℕ) (p : FreeAlgebra R α)
    (h : ∀ w ∈ (coefficients R α p).support, w.toList.length ≤ N) :
    eliminate R α N (linearize R α N p) = p := by
  apply Eq.trans (b := (coefficients R α p).sum (fun w c => c • word R α w.toList)) _ (expansion R α p)
  simp only [linearize, Finsupp.sum, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro w hw
  simp [encodeWord, h w hw, eliminate]

theorem linearize_degree (N : ℕ) (p : FreeAlgebra R α) :
    linearize R α N p ∈ degreeLE R (Letter α N) 2 := by
  classical
  apply Submodule.sum_mem
  intro w hw
  apply Submodule.smul_mem
  unfold encodeWord
  split
  · apply generator_mem_degreeLE
  · apply Submodule.zero_mem

variable {κ : Type*} (p : κ → FreeAlgebra R α) (N : ℕ)
public abbrev EquationIndex := κ ⊕ (Unit ⊕ Step α N)

public def relation : EquationIndex α N (κ := κ) → FreeAlgebra R (Letter α N)
  | .inl i => linearize R α N (p i)
  | .inr (.inl _) => FreeAlgebra.ι R (.inr ⟨[], Nat.zero_le N⟩) - 1
  | .inr (.inr s) => FreeAlgebra.ι R (.inr (extended α s)) -
      FreeAlgebra.ι R (.inr (wordPrefix α s)) * FreeAlgebra.ι R (.inl s.val.2)

theorem relation_degree (i : EquationIndex α N (κ := κ)) :
    relation R α p N i ∈ degreeLE R (Letter α N) 2 := by
  rcases i with i | (u | s)
  · exact linearize_degree R α N (p i)
  · exact Submodule.sub_mem _ (generator_mem_degreeLE _) (one_mem_degreeLE _)
  · exact Submodule.sub_mem _ (generator_mem_degreeLE _) (product_mem_degreeLE _ _)

public def original : RingCon (FreeAlgebra R α) :=
  ringConGen (fun x y => ∃ i, x = p i ∧ y = 0)

public def quadratic : RingCon (FreeAlgebra R (Letter α N)) :=
  ringConGen (fun x y => ∃ i, x = relation R α p N i ∧ y = 0)

public abbrev Original := (original R α p).Quotient
public abbrev Quadratic := (quadratic R α p N).Quotient

public def originalMap : FreeAlgebra R α →ₐ[R] Original R α p := (original R α p).mkₐ R

public def quadraticMap : FreeAlgebra R (Letter α N) →ₐ[R] Quadratic R α p N :=
  (quadratic R α p N).mkₐ R

theorem original_relation (i : κ) : originalMap R α p (p i) = 0 :=
  (original R α p).eq.mpr (RingConGen.Rel.of _ _ ⟨i,rfl,rfl⟩)

theorem quadratic_relation (i : EquationIndex α N (κ := κ)) :
    quadraticMap R α p N (relation R α p N i) = 0 :=
  (quadratic R α p N).eq.mpr (RingConGen.Rel.of _ _ ⟨i,rfl,rfl⟩)



public def oldInNew : FreeAlgebra R α →ₐ[R] Quadratic R α p N :=
  (quadraticMap R α p N).comp (inclusion R α N)

/-- Every auxiliary prefix generator equals its original word in the quotient. -/
theorem auxiliary_eq_word (w : List α) (h : w.length ≤ N) :
    quadraticMap R α p N (FreeAlgebra.ι R (.inr ⟨w,h⟩)) =
      oldInNew R α p N (word R α w) := by
  induction w using List.reverseRecOn with
  | nil =>
    have hh := quadratic_relation R α p N (.inr (.inl ()))
    simpa only [relation, map_sub, map_one, sub_eq_zero, word_nil] using hh
  | append_singleton w a ih =>
    have hw : w.length ≤ N := by simp only [List.length_append, List.length_singleton] at h; omega
    have hh := quadratic_relation R α p N (.inr (.inr ⟨(w,a),h⟩))
    simp only [relation, map_sub, map_mul, sub_eq_zero] at hh
    change quadraticMap R α p N (FreeAlgebra.ι R (.inr ⟨w ++ [a],h⟩)) =
      quadraticMap R α p N (FreeAlgebra.ι R (.inr ⟨w,hw⟩)) *
      quadraticMap R α p N (FreeAlgebra.ι R (.inl a)) at hh
    rw [ih hw] at hh
    simpa [word_append, word_singleton, map_mul, oldInNew, inclusion] using hh

theorem linearize_in_quotient (f : FreeAlgebra R α)
    (h : ∀ w ∈ (coefficients R α f).support, w.toList.length ≤ N) :
    quadraticMap R α p N (linearize R α N f) = oldInNew R α p N f := by
  conv_rhs => rw [← expansion R α f]
  simp only [linearize, Finsupp.sum, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [encodeWord, dif_pos (h w hw)]
  rw [auxiliary_eq_word]

variable (bound : ∀ i w, w ∈ (coefficients R α (p i)).support → w.toList.length ≤ N)

include bound in
theorem eliminate_relation (i : EquationIndex α N (κ := κ)) :
    originalMap R α p (eliminate R α N (relation R α p N i)) = 0 := by
  rcases i with i | (u | s)
  · rw [relation, eliminate_linearize R α N (p i) (bound i)]
    exact original_relation R α p i
  · simp [relation, eliminate]
  · simp [relation, eliminate, extended, wordPrefix]

public def toOriginal : Quadratic R α p N →ₐ[R] Original R α p :=
  (quadratic R α p N).liftₐ ((originalMap R α p).comp (eliminate R α N))
    (RingCon.ringConGen_le.mpr (by
      rintro x y ⟨i,rfl,rfl⟩
      exact (eliminate_relation R α p N bound i).trans (map_zero _).symm))

public def toQuadratic : Original R α p →ₐ[R] Quadratic R α p N :=
  (original R α p).liftₐ (oldInNew R α p N)
    (RingCon.ringConGen_le.mpr (by
      rintro x y ⟨i,rfl,rfl⟩
      change oldInNew R α p N (p i) = oldInNew R α p N 0
      rw [map_zero, ← linearize_in_quotient R α p N (p i) (bound i)]
      exact quadratic_relation R α p N (.inl i)))

@[simp] theorem toOriginal_quotient (f : FreeAlgebra R (Letter α N)) :
    toOriginal R α p N bound (quadraticMap R α p N f) =
      originalMap R α p (eliminate R α N f) := rfl

@[simp] theorem toQuadratic_quotient (f : FreeAlgebra R α) :
    toQuadratic R α p N bound (originalMap R α p f) = oldInNew R α p N f := rfl

/-- Eliminating auxiliaries after including the old generators fixes the old algebra. -/
theorem original_roundtrip :
    (toOriginal R α p N bound).comp (toQuadratic R α p N bound) =
      AlgHom.id R (Original R α p) := by
  have h : ((toOriginal R α p N bound).comp (toQuadratic R α p N bound)).comp
      (originalMap R α p) = originalMap R α p := by
    apply FreeAlgebra.hom_ext
    funext a
    simp [oldInNew, inclusion, eliminate, AlgHom.comp_apply,
      toQuadratic_quotient, toOriginal_quotient]
  apply AlgHom.ext
  intro x
  obtain ⟨f,rfl⟩ := (original R α p).mkₐ_surjective (α := R) x
  exact DFunLike.congr_fun h f

/-- Prefix equations prove that the other composite fixes every new generator too. -/
theorem quadratic_roundtrip :
    (toQuadratic R α p N bound).comp (toOriginal R α p N bound) =
      AlgHom.id R (Quadratic R α p N) := by
  have h : ((toQuadratic R α p N bound).comp (toOriginal R α p N bound)).comp
      (quadraticMap R α p N) = quadraticMap R α p N := by
    apply FreeAlgebra.hom_ext
    funext a
    rcases a with a | ⟨w,hw⟩
    · simp [oldInNew, inclusion, eliminate, AlgHom.comp_apply,
        toQuadratic_quotient, toOriginal_quotient]
    · change toQuadratic R α p N bound
        (toOriginal R α p N bound (quadraticMap R α p N
          (FreeAlgebra.ι R (.inr ⟨w,hw⟩)))) = _
      rw [toOriginal_quotient]
      simp only [eliminate, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
      rw [toQuadratic_quotient]
      exact (auxiliary_eq_word R α p N w hw).symm
  apply AlgHom.ext
  intro x
  obtain ⟨f,rfl⟩ := (quadratic R α p N).mkₐ_surjective (α := R) x
  exact DFunLike.congr_fun h f

/-- An algebra equivalence with mutually inverse composites. -/
public def quadraticEquiv : Quadratic R α p N ≃ₐ[R] Original R α p :=
  AlgEquiv.ofAlgHom (toOriginal R α p N bound) (toQuadratic R α p N bound)
    (original_roundtrip R α p N bound) (quadratic_roundtrip R α p N bound)



/-- Converting arbitrary equations to zero relations changes no quotient. -/
theorem equations_eq_zero (lhs rhs : κ → FreeAlgebra R α) :
    ringConGen (fun x y => ∃ i, x = lhs i ∧ y = rhs i) =
      original R α (fun i => lhs i - rhs i) := by
  apply le_antisymm
  · apply RingCon.ringConGen_le.mpr
    rintro x y ⟨i,rfl,rfl⟩
    have h : original R α (fun i => lhs i - rhs i) (lhs i - rhs i) 0 :=
      RingConGen.Rel.of _ _ ⟨i,rfl,rfl⟩
    have hh := (original R α (fun i => lhs i - rhs i)).add h
      ((original R α (fun i => lhs i - rhs i)).refl (rhs i))
    simpa only [sub_add_cancel, zero_add] using hh
  · apply RingCon.ringConGen_le.mpr
    rintro x y ⟨i,rfl,rfl⟩
    let c := ringConGen (fun x y => ∃ i, x = lhs i ∧ y = rhs i)
    have h : c (lhs i) (rhs i) := RingConGen.Rel.of _ _ ⟨i,rfl,rfl⟩
    have hh := c.add h (c.refl (-rhs i))
    simpa only [← sub_eq_add_neg, sub_self] using hh

/-- A finite noncommutative presentation whose zero relations have degree ≤ 2. -/
public def HasFiniteQuadraticPresentation (A : Type*) [Ring A] [Algebra R A] : Prop :=
  ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (p : κ → FreeAlgebra R ι),
    (∀ i, p i ∈ degreeLE R ι 2) ∧ Nonempty (Original R ι p ≃ₐ[R] A)

/-- Finite prefix conversion of any finite family of polynomial zero relations. -/
theorem finite_zero_presentation_to_quadratic (ι κ : Type) [Finite ι] [Finite κ]
    (p : κ → FreeAlgebra R ι) :
    HasFiniteQuadraticPresentation R (Original R ι p) := by
  obtain ⟨N,hN⟩ := exists_word_bound R ι p
  exact ⟨Letter ι N, EquationIndex ι N (κ := κ), inferInstance, inferInstance,
    relation R ι p N, relation_degree R ι p N, ⟨quadraticEquiv R ι p N hN⟩⟩

variable {R} in
/-- Transport preserves every generator, relation, and degree bound. -/
theorem HasFiniteQuadraticPresentation.of_equiv {A B : Type*} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (h : HasFiniteQuadraticPresentation R A)
    (e : A ≃ₐ[R] B) : HasFiniteQuadraticPresentation R B := by
  obtain ⟨ι,κ,hι,hκ,p,hd,⟨q⟩⟩ := h
  exact ⟨ι,κ,hι,hκ,p,hd,⟨q.trans e⟩⟩

/-- Equality of generated congruences gives an algebra equivalence of quotients. -/
public def quotientCongr {B : Type*} [Ring B] [Algebra R B]
    (c d : RingCon B) (h : c = d) : c.Quotient ≃ₐ[R] d.Quotient := by
  subst d
  exact AlgEquiv.refl

/-- Section 3, lines 22–31: every finitely presented associative unital algebra
has a finite quadratic presentation, allowing linear and constant terms.
Only the coefficient ring is commutative. The algebra itself need not be. -/
theorem finite_presentation_to_quadratic {A : Type*} [Ring A] [Algebra R A]
    (h : GroupAlgebraPresentation.HasFinitePresentation R A) :
    HasFiniteQuadraticPresentation R A := by
  obtain ⟨ι,κ,hι,hκ,lhs,rhs,⟨e⟩⟩ := h
  let : Finite ι := hι
  let : Finite κ := hκ
  have e' : Original R ι (fun i => lhs i - rhs i) ≃ₐ[R] A :=
    (quotientCongr R _ _ (equations_eq_zero R ι lhs rhs).symm).trans e
  exact (finite_zero_presentation_to_quadratic R ι κ (fun i => lhs i - rhs i)).of_equiv e'

/-- The conversion also characterizes finite presentation: forgetting a degree
bound yields the original finite noncommutative notion. -/
theorem finite_presentation_iff_quadratic {A : Type*} [Ring A] [Algebra R A] :
    GroupAlgebraPresentation.HasFinitePresentation R A ↔
      HasFiniteQuadraticPresentation R A := by
  refine ⟨finite_presentation_to_quadratic R, ?_⟩
  rintro ⟨ι,κ,hι,hκ,p,_,⟨e⟩⟩
  exact ⟨ι,κ,hι,hκ,p,fun _ => 0,⟨e⟩⟩

end LittleFinitistic.QuadraticPresentation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.QuotientAction ===
section
namespace OAI

namespace LittleFinitistic.QuotientAction
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open QuadraticEncoding

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
variable {X₀ X₁ X₂ : C} {d t : ℕ} (P : Relations k d t)
  (s : X₀ ⟶ X₁) (s' : X₁ ⟶ X₂) [IsIso s] [IsIso s']
  (a : Fin d → (X₀ ⟶ X₁)) (b : Fin d → (X₁ ⟶ X₂))
  (hc : ∀ h, s ≫ b h = a h ≫ s')

public noncomputable def normalized (h : Fin d) : End X₀ := a h ≫ inv s

include hc in
omit [Preadditive C] [IsIso s'] in
lemma normalized_product_comp (h l : Fin d) :
    (normalized s a h * normalized s a l) ≫ s ≫ s' = a l ≫ b h := by
  simp only [normalized,End.mul_def,assoc,IsIso.inv_hom_id_assoc]
  rw [← hc h]
  simp only [IsIso.inv_hom_id_assoc]

omit [Preadditive C] [IsIso s'] in
lemma normalized_comp (h : Fin d) : normalized s a h ≫ s ≫ s' = a h ≫ s' := by
  simp [normalized]

variable (hr : ∀ j,
    (∑ h, ∑ l, P.quadratic j h l • (a l ≫ b h)) +
    (∑ h, P.linear j h • (a h ≫ s')) + P.constant j • (s ≫ s') = 0)

include hc hr in
/-- Normalizing the invertible arrows recovers the original quadratic equations. -/
theorem normalized_relations (j : Fin t) :
    (∑ h, ∑ l, P.quadratic j h l • (normalized s a h * normalized s a l)) +
    (∑ h, P.linear j h • normalized s a h) + P.constant j • (1 : End X₀) = 0 := by
  apply (cancel_mono (s ≫ s')).mp
  dsimp only [End]
  simp only [Preadditive.add_comp,Preadditive.sum_comp,Linear.smul_comp,End.one_def,id_comp,zero_comp]
  simpa only [← End.mul_def,normalized_product_comp s s' a b hc,normalized_comp] using hr j

/-- The degree-at-most-two defining polynomial with the displayed coefficients. -/
public def polynomial (j : Fin t) : FreeAlgebra k (Fin d) :=
  (∑ h, ∑ l, P.quadratic j h l • (FreeAlgebra.ι k h * FreeAlgebra.ι k l)) +
  (∑ h, P.linear j h • FreeAlgebra.ι k h) + P.constant j • 1

public noncomputable def freeAction : FreeAlgebra k (Fin d) →ₐ[k] End X₀ :=
  FreeAlgebra.lift k (normalized s a)

include hc hr in
lemma freeAction_polynomial (j : Fin t) : freeAction s a (polynomial P j) = 0 := by
  simpa only [freeAction,polynomial,map_add,map_sum,map_smul,map_mul,map_one,
    FreeAlgebra.lift_ι_apply] using normalized_relations P s s' a b hc hr j

/-- The genuine quotient action theta, obtained by descending the free action. -/
public noncomputable def quotientAction :
    QuadraticPresentation.Original k (Fin d) (polynomial P) →ₐ[k] End X₀ :=
  (QuadraticPresentation.original k (Fin d) (polynomial P)).liftₐ (freeAction s a)
    (RingCon.ringConGen_le.mpr (by
      rintro x y ⟨j,rfl,rfl⟩
      change freeAction s a (polynomial P j) = freeAction s a 0
      rw [map_zero,freeAction_polynomial P s s' a b hc hr]))

@[simp] theorem quotientAction_generator (h : Fin d) :
    quotientAction P s s' a b hc hr
      (QuadraticPresentation.originalMap k (Fin d) (polynomial P) (FreeAlgebra.ι k h)) =
      normalized s a h := by
  simp [quotientAction,QuadraticPresentation.originalMap,freeAction]

/-- Transport the descended action through the actual presentation equivalence. -/
public noncomputable def presentedAction {R : Type*} [Ring R] [Algebra k R]
    (E : QuadraticPresentation.Original k (Fin d) (polynomial P) ≃ₐ[k] R) :
    R →ₐ[k] End X₀ := (quotientAction P s s' a b hc hr).comp E.symm.toAlgHom

omit [Preadditive C] in
/-- Evaluation of normalized generators, with the natural vertex identifications. -/
theorem normalized_evaluation {D : Type*} [Category D] (F : C ⥤ D)
    {Y : D} (e₀ : F.obj X₀ ≅ Y) (e₁ : F.obj X₁ ≅ Y)
    (x : Fin d → (Y ⟶ Y))
    (hs : F.map s ≫ e₁.hom = e₀.hom)
    (ha : ∀ h, F.map (a h) ≫ e₁.hom = e₀.hom ≫ x h) (h : Fin d) :
    F.map (normalized s a h) ≫ e₀.hom = e₀.hom ≫ x h := by
  have hsi : F.map (inv s) ≫ e₀.hom = e₁.hom := by
    apply (cancel_epi (F.map s)).mp
    rw [← assoc,← F.map_comp,IsIso.hom_inv_id,F.map_id,id_comp,hs]
  change F.map (a h ≫ inv s) ≫ e₀.hom = _
  rw [F.map_comp,assoc,hsi,ha]
end LittleFinitistic.QuotientAction

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.QuadraticCoefficients ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.QuadraticPresentation

variable (R : Type*) [CommRing R] (α : Type*)

public abbrev Term := Unit ⊕ (α ⊕ (α × α))

public def term : Term α → FreeAlgebra R α
  | .inl _ => 1
  | .inr (.inl a) => FreeAlgebra.ι R a
  | .inr (.inr (a,b)) => FreeAlgebra.ι R a * FreeAlgebra.ι R b

/-- The degree bound is exactly the span of constants, generators, and ordered
products of two generators. The two factors are never commuted. -/
theorem degreeLE_two_eq_span :
    degreeLE R α 2 = Submodule.span R (Set.range (term R α)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨w,hw,rfl⟩
    apply Submodule.subset_span
    cases w with
    | nil => exact ⟨.inl (), rfl⟩
    | cons a w =>
      cases w with
      | nil => exact ⟨.inr (.inl a), by simp [term, word]⟩
      | cons b w =>
        cases w with
        | nil => exact ⟨.inr (.inr (a,b)), by simp [term, word]⟩
        | cons c w => simp only [List.length_cons] at hw; omega
  · apply Submodule.span_le.mpr
    rintro f ⟨i,rfl⟩
    rcases i with u | (a | ⟨a,b⟩)
    · exact one_mem_degreeLE 2
    · exact generator_mem_degreeLE a
    · exact product_mem_degreeLE a b

/-- Finite coefficient form, suitable for the source's homogenization rule. -/
public def coefficientPolynomial [Fintype α] (c : R) (l : α → R) (q : α → α → R) :
    FreeAlgebra R α :=
  algebraMap R (FreeAlgebra R α) c +
    ∑ a, l a • FreeAlgebra.ι R a +
    ∑ a, ∑ b, q a b • (FreeAlgebra.ι R a * FreeAlgebra.ι R b)

theorem exists_coefficients [Fintype α] (p : FreeAlgebra R α)
    (h : p ∈ degreeLE R α 2) :
    ∃ (c : R) (l : α → R) (q : α → α → R), coefficientPolynomial R α c l q = p := by
  rw [degreeLE_two_eq_span] at h
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp h
  refine ⟨f (.inl ()), fun a => f (.inr (.inl a)),
    fun a b => f (.inr (.inr (a,b))), ?_⟩
  simpa [coefficientPolynomial, Fintype.sum_sum_type, Fintype.sum_prod_type,
    term, Algebra.smul_def, add_assoc] using hf

theorem coefficientPolynomial_degree [Fintype α] (c : R) (l : α → R) (q : α → α → R) :
    coefficientPolynomial R α c l q ∈ degreeLE R α 2 := by
  unfold coefficientPolynomial
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · simpa only [Algebra.smul_def, mul_one] using
        (degreeLE R α 2).smul_mem c (one_mem_degreeLE (R := R) (α := α) 2)
    · exact Submodule.sum_mem _ (fun a _ =>
        (degreeLE R α 2).smul_mem (l a) (generator_mem_degreeLE a))
  · exact Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ (fun b _ =>
      (degreeLE R α 2).smul_mem (q a b) (product_mem_degreeLE a b)))

/-- An exact characterization; the degree predicate hides no higher terms. -/
theorem degreeLE_two_iff_coefficients [Fintype α] (p : FreeAlgebra R α) :
    p ∈ degreeLE R α 2 ↔
      ∃ (c : R) (l : α → R) (q : α → α → R), coefficientPolynomial R α c l q = p := by
  refine ⟨exists_coefficients R α p, ?_⟩
  rintro ⟨c,l,q,rfl⟩
  exact coefficientPolynomial_degree R α c l q

/-- Every new quadratic relation has explicit constant, linear, and ordered
quadratic coefficients, with a simultaneous choice for the whole finite family. -/
theorem relation_coefficients [Finite α] {κ : Type*} (p : κ → FreeAlgebra R α) (N : ℕ) :
    letI := Fintype.ofFinite (Letter α N)
    ∃ (c : EquationIndex α N (κ := κ) → R)
      (l : EquationIndex α N (κ := κ) → Letter α N → R)
      (q : EquationIndex α N (κ := κ) → Letter α N → Letter α N → R),
      ∀ i, coefficientPolynomial R (Letter α N) (c i) (l i) (q i) = relation R α p N i := by
  let := Fintype.ofFinite (Letter α N)
  have h := fun i => exists_coefficients R (Letter α N) (relation R α p N i)
    (relation_degree R α p N i)
  choose c l q h using h
  exact ⟨c,l,q,h⟩

end LittleFinitistic.QuadraticPresentation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selection.GroupSelection ===
section
namespace OAI

open scoped commutatorElement

namespace LittleFinitistic

section GroupTransfer

variable {G : Type*} [Group G]

/-- The commutator transfer identity establishing independence of the
internal index in the paper's central involutions. -/
theorem commutator_transfer (x y v u w : G)
    (hu : x*y = u*y*x) (hw : y*v = w*v*y)
    (hxv : Commute x v) (hwu : Commute w u) (hwv : Commute w v) :
    ⁅x,w⁆ = ⁅u,v⁆ := by
  have hconj : y*x*y⁻¹ = u⁻¹*x := by
    apply (mul_left_cancel_iff (a := u)).mp
    calc
      u*(y*x*y⁻¹) = (u*y*x)*y⁻¹ := by group
      _ = (x*y)*y⁻¹ := by rw [← hu]
      _ = u*(u⁻¹*x) := by group
  have hmove : x*w*v*y = u*w*v*y*x := by
    calc
      x*w*v*y = x*(y*v) := by rw [hw]; group
      _ = (x*y)*v := by group
      _ = (u*y*x)*v := by rw [hu]
      _ = u*y*(v*x) := by simp only [mul_assoc, hxv.eq]
      _ = u*(y*v)*x := by group
      _ = u*w*v*y*x := by rw [hw]; group
  have hxw : x*w = u*w*v*u⁻¹*v⁻¹*x := by
    calc
      x*w = (x*w*v*y)*y⁻¹*v⁻¹ := by group
      _ = (u*w*v*y*x)*y⁻¹*v⁻¹ := by rw [hmove]
      _ = u*w*v*(y*x*y⁻¹)*v⁻¹ := by group
      _ = u*w*v*(u⁻¹*x)*v⁻¹ := by rw [hconj]
      _ = u*w*v*u⁻¹*(v⁻¹*x) := by simp only [mul_assoc]; rw [hxv.inv_right.eq]
      _ = u*w*v*u⁻¹*v⁻¹*x := by group
  have hwc : Commute w (v*u⁻¹*v⁻¹) := by
    simpa only [mul_assoc] using hwv.mul_right (hwu.inv_right.mul_right hwv.inv_right)
  calc
    ⁅x,w⁆ = x*w*x⁻¹*w⁻¹ := rfl
    _ = u*w*v*u⁻¹*v⁻¹*w⁻¹ := by rw [hxw]; group
    _ = u*(w*(v*u⁻¹*v⁻¹))*w⁻¹ := by group
    _ = u*((v*u⁻¹*v⁻¹)*w)*w⁻¹ := by rw [hwc.eq]
    _ = ⁅u,v⁆ := by simp only [commutatorElement_def]; group

/-- A central commutator of an involution has order dividing two. -/
theorem central_commutator_involution (x y : G) (hx : x*x = 1)
    (hc : Commute x ⁅x,y⁆) : ⁅x,y⁆ * ⁅x,y⁆ = 1 := by
  calc
    ⁅x,y⁆ * ⁅x,y⁆ = x * ⁅x,y⁆ * x⁻¹ * ⁅x,y⁆ := by rw [hc.eq]; group
    _ = ⁅x*x,y⁆ := (commutatorElement_mul_left_eq_conj_mul x x y).symm
    _ = 1 := by rw [hx]; exact commutatorElement_one_left y

end GroupTransfer

/-- The relators used for the off-diagonal generators in Section 2. The
presentation and its finite-presentation reduction are separate obligations. -/
public structure SelectionGroupData (G : Type*) [Group G] where
  T : Fin 3 → G
  U : Fin 3 → ℤ → G
  V : Fin 3 → ℤ → G
  W : Fin 3 → Fin 3 → ℤ → G
  square_U : ∀ i a, U i a * U i a = 1
  commute_UU : ∀ i j a b, i ≠ j → Commute (U i a) (U j b)
  commute_VV : ∀ i j a b, i ≠ j → Commute (V i a) (V j b)
  commute_UV : ∀ i j a b, i ≠ j → Commute (U i a) (V j b)
  commute_WU : ∀ i j h a b, h ≠ i → Commute (W i j a) (U h b)
  commute_WV : ∀ i j h a b, h ≠ j → Commute (W i j a) (V h b)
  commutator_UW : ∀ i j a b, i ≠ j → ⁅U i a, W i j b⁆ = U j (a+b)
  commutator_WV : ∀ i j a b, i ≠ j → ⁅W i j a, V j b⁆ = V i (a+b)
  commute_TT : ∀ i j, Commute (T i) (T j)
  conj_TU : ∀ l i a, T l * U i a * (T l)⁻¹ = U i (a - if l=i then 1 else 0)
  conj_TV : ∀ l i a, T l * V i a * (T l)⁻¹ = V i (a + if l=i then 1 else 0)
  conj_TW : ∀ l i j a, T l * W i j a * (T l)⁻¹ =
    W i j (a + (if l=i then 1 else 0) - if l=j then 1 else 0)
  diagonal_W : ∀ i a, W i i a = 1

namespace SelectionGroupData

variable {G : Type*} [Group G] (D : SelectionGroupData G)

theorem split_transfer (i j : Fin 3) (a b c d : ℤ)
    (hij : i ≠ j) (hsum : a+b = c+d) :
    ⁅D.U i a, D.V i b⁆ = ⁅D.U j c, D.V j d⁆ := by
  have hU : D.U i a * D.W i j (c-a) =
      D.U j c * D.W i j (c-a) * D.U i a := by
    have h := D.commutator_UW i j a (c-a) hij
    have hc : a + (c-a) = c := by omega
    rw [hc] at h
    rw [← h]
    simp [commutatorElement_def, mul_assoc]
  have hV : D.W i j (c-a) * D.V j d =
      D.V i b * D.V j d * D.W i j (c-a) := by
    have h := D.commutator_WV i j (c-a) d hij
    have hb : c-a+d = b := by omega
    rw [hb] at h
    rw [← h]
    simp [commutatorElement_def, mul_assoc]
  exact commutator_transfer (D.U i a) (D.W i j (c-a)) (D.V j d)
    (D.U j c) (D.V i b) hU hV (D.commute_UV i j a d hij)
    (D.commute_UV j i c b hij.symm).symm (D.commute_VV i j b d hij)

theorem splitting_independent (i j : Fin 3) (a b c d : ℤ)
    (hsum : a+b = c+d) : ⁅D.U i a,D.V i b⁆ = ⁅D.U j c,D.V j d⁆ := by
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  calc
    ⁅D.U i a,D.V i b⁆ = ⁅D.U k 0,D.V k (a+b)⁆ :=
      D.split_transfer i k a b 0 (a+b) hki.symm (by omega)
    _ = ⁅D.U j c,D.V j d⁆ :=
      D.split_transfer k j 0 (a+b) c d hkj (by omega)

public def centralZ (N : ℤ) : G := ⁅D.U 0 0,D.V 0 N⁆

theorem centralZ_eq (N : ℤ) (i : Fin 3) (a b : ℤ) (h : a+b=N) :
    D.centralZ N = ⁅D.U i a,D.V i b⁆ := by
  exact D.splitting_independent 0 i 0 N a b (by omega)

theorem centralZ_commute_U (N : ℤ) (h : Fin 3) (a : ℤ) :
    Commute (D.centralZ N) (D.U h a) := by
  obtain ⟨i, hih, _⟩ := Fin.exists_ne_and_ne_of_two_lt h h (by decide)
  rw [D.centralZ_eq N i 0 N (by omega), commutatorElement_def]
  have hU := D.commute_UU i h 0 a hih
  have hV := (D.commute_UV h i a N hih.symm).symm
  exact ((hU.mul_left hV).mul_left hU.inv_left).mul_left hV.inv_left

theorem centralZ_commute_V (N : ℤ) (h : Fin 3) (a : ℤ) :
    Commute (D.centralZ N) (D.V h a) := by
  obtain ⟨i, hih, _⟩ := Fin.exists_ne_and_ne_of_two_lt h h (by decide)
  rw [D.centralZ_eq N i 0 N (by omega), commutatorElement_def]
  have hU := D.commute_UV i h 0 a hih
  have hV := D.commute_VV i h N a hih
  exact ((hU.mul_left hV).mul_left hU.inv_left).mul_left hV.inv_left

theorem centralZ_commute_W (N : ℤ) (i j : Fin 3) (a : ℤ) :
    Commute (D.centralZ N) (D.W i j a) := by
  obtain ⟨h, hhi, hhj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  rw [D.centralZ_eq N h 0 N (by omega), commutatorElement_def]
  have hU := (D.commute_WU i j h a 0 hhi).symm
  have hV := (D.commute_WV i j h a N hhj).symm
  exact ((hU.mul_left hV).mul_left hU.inv_left).mul_left hV.inv_left

theorem centralZ_involution (N : ℤ) : D.centralZ N * D.centralZ N = 1 := by
  apply central_commutator_involution (D.U 0 0) (D.V 0 N) (D.square_U 0 0)
  exact (D.centralZ_commute_U N 0 0).symm

theorem centralZ_commute_T (N : ℤ) (l : Fin 3) : Commute (D.centralZ N) (D.T l) := by
  have hconj : D.T l * D.centralZ N * (D.T l)⁻¹ = D.centralZ N := by
    rw [centralZ, conjugate_commutatorElement, D.conj_TU, D.conj_TV]
    exact (D.centralZ_eq N 0 _ _ (by omega)).symm
  show D.centralZ N * D.T l = D.T l * D.centralZ N
  calc
    D.centralZ N * D.T l = (D.T l * D.centralZ N * (D.T l)⁻¹) * D.T l := by rw [hconj]
    _ = D.T l * D.centralZ N := by group

end SelectionGroupData

namespace Presentation

public inductive Generator where
  | T : Fin 3 → Generator
  | U : Fin 3 → ℤ → Generator
  | V : Fin 3 → ℤ → Generator
  | W : Fin 3 → Fin 3 → ℤ → Generator

private abbrev t (i : Fin 3) := FreeGroup.of (Generator.T i)
private abbrev u (i : Fin 3) (a : ℤ) := FreeGroup.of (Generator.U i a)
private abbrev v (i : Fin 3) (a : ℤ) := FreeGroup.of (Generator.V i a)
private abbrev w (i j : Fin 3) (a : ℤ) := FreeGroup.of (Generator.W i j a)

/-- Explicit equation patterns of the paper's infinite presentation.
Diagonal W generators are set to one, so the total-index notation introduces
no additional group generators compared with the manuscript. -/
public inductive Equation : FreeGroup Generator → FreeGroup Generator → Prop where
  | squareU (i a) : Equation (u i a * u i a) 1
  | commuteUU (i j a b) (h : i ≠ j) : Equation (u i a * u j b) (u j b * u i a)
  | commuteVV (i j a b) (h : i ≠ j) : Equation (v i a * v j b) (v j b * v i a)
  | commuteUV (i j a b) (h : i ≠ j) : Equation (u i a * v j b) (v j b * u i a)
  | commuteWU (i j h a b) (hhi : h ≠ i) : Equation (w i j a * u h b) (u h b * w i j a)
  | commuteWV (i j h a b) (hhj : h ≠ j) : Equation (w i j a * v h b) (v h b * w i j a)
  | commutatorUW (i j a b) (h : i ≠ j) : Equation ⁅u i a,w i j b⁆ (u j (a+b))
  | commutatorWV (i j a b) (h : i ≠ j) : Equation ⁅w i j a,v j b⁆ (v i (a+b))
  | commuteTT (i j) : Equation (t i * t j) (t j * t i)
  | conjTU (l i a) : Equation (t l * u i a * (t l)⁻¹) (u i (a-if l=i then 1 else 0))
  | conjTV (l i a) : Equation (t l * v i a * (t l)⁻¹) (v i (a+if l=i then 1 else 0))
  | conjTW (l i j a) : Equation (t l * w i j a * (t l)⁻¹)
      (w i j (a+(if l=i then 1 else 0)-if l=j then 1 else 0))
  | diagonalW (i a) : Equation (w i i a) 1

public def relators : Set (FreeGroup Generator) := {r | ∃ a b, Equation a b ∧ r=a*b⁻¹}
public abbrev AuxiliaryGroup := PresentedGroup relators

private theorem equation_holds {a b : FreeGroup Generator} (h : Equation a b) :
    PresentedGroup.mk relators a = PresentedGroup.mk relators b :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨a,b,h,rfl⟩

public def data : SelectionGroupData AuxiliaryGroup where
  T i := PresentedGroup.of (.T i)
  U i a := PresentedGroup.of (.U i a)
  V i a := PresentedGroup.of (.V i a)
  W i j a := PresentedGroup.of (.W i j a)
  square_U i a := by simpa [u, PresentedGroup.of] using equation_holds (.squareU i a)
  commute_UU i j a b h := by
    simpa [u, PresentedGroup.of, Commute, SemiconjBy] using equation_holds (.commuteUU i j a b h)
  commute_VV i j a b h := by
    simpa [v, PresentedGroup.of, Commute, SemiconjBy] using equation_holds (.commuteVV i j a b h)
  commute_UV i j a b h := by
    simpa [u,v, PresentedGroup.of, Commute, SemiconjBy] using equation_holds (.commuteUV i j a b h)
  commute_WU i j h a b hhi := by
    simpa [w,u, PresentedGroup.of, Commute, SemiconjBy] using equation_holds (.commuteWU i j h a b hhi)
  commute_WV i j h a b hhj := by
    simpa [w,v, PresentedGroup.of, Commute, SemiconjBy] using equation_holds (.commuteWV i j h a b hhj)
  commutator_UW i j a b h := by
    simpa [u,w, PresentedGroup.of] using equation_holds (.commutatorUW i j a b h)
  commutator_WV i j a b h := by
    simpa [w,v, PresentedGroup.of] using equation_holds (.commutatorWV i j a b h)
  commute_TT i j := by
    simpa [t, PresentedGroup.of, Commute, SemiconjBy] using equation_holds (.commuteTT i j)
  conj_TU l i a := by simpa [t,u,PresentedGroup.of] using equation_holds (.conjTU l i a)
  conj_TV l i a := by simpa [t,v,PresentedGroup.of] using equation_holds (.conjTV l i a)
  conj_TW l i j a := by simpa [t,w,PresentedGroup.of] using equation_holds (.conjTW l i j a)
  diagonal_W i a := by simpa [w,PresentedGroup.of] using equation_holds (.diagonalW i a)

public def z (N : ℤ) : AuxiliaryGroup := data.centralZ N

theorem z_involution (N : ℤ) : z N * z N = 1 := data.centralZ_involution N

theorem z_central (N : ℤ) (g : AuxiliaryGroup) : Commute (z N) g := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : Generator → AuxiliaryGroup)) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
      obtain ⟨s,rfl⟩ := hg
      cases s with
      | T i => exact data.centralZ_commute_T N i
      | U i a => exact data.centralZ_commute_U N i a
      | V i a => exact data.centralZ_commute_V N i a
      | W i j a => exact data.centralZ_commute_W N i j a
  | one => exact Commute.one_right _
  | mul a b ha hb ia ib => exact ia.mul_right ib
  | inv a ha ia => exact ia.inv_right

public def evaluate {G : Type*} [Group G] (D : SelectionGroupData G) : Generator → G
  | .T i => D.T i
  | .U i a => D.U i a
  | .V i a => D.V i a
  | .W i j a => D.W i j a

theorem evaluate_equation {G : Type*} [Group G] (D : SelectionGroupData G)
    {a b : FreeGroup Generator} (h : Equation a b) :
    FreeGroup.lift (evaluate D) a = FreeGroup.lift (evaluate D) b := by
  cases h with
  | squareU i a => simpa [u,evaluate] using D.square_U i a
  | commuteUU i j a b h => simpa [u,evaluate] using (D.commute_UU i j a b h).eq
  | commuteVV i j a b h => simpa [v,evaluate] using (D.commute_VV i j a b h).eq
  | commuteUV i j a b h => simpa [u,v,evaluate] using (D.commute_UV i j a b h).eq
  | commuteWU i j h a b hh => simpa [w,u,evaluate] using (D.commute_WU i j h a b hh).eq
  | commuteWV i j h a b hh => simpa [w,v,evaluate] using (D.commute_WV i j h a b hh).eq
  | commutatorUW i j a b h => simpa [u,w,evaluate] using D.commutator_UW i j a b h
  | commutatorWV i j a b h => simpa [w,v,evaluate] using D.commutator_WV i j a b h
  | commuteTT i j => simpa [t,evaluate] using (D.commute_TT i j).eq
  | conjTU l i a => simpa [t,u,evaluate] using D.conj_TU l i a
  | conjTV l i a => simpa [t,v,evaluate] using D.conj_TV l i a
  | conjTW l i j a => simpa [t,w,evaluate] using D.conj_TW l i j a
  | diagonalW i a => simpa [w,evaluate] using D.diagonal_W i a

public def ofData {G : Type*} [Group G] (D : SelectionGroupData G) : AuxiliaryGroup →* G :=
  PresentedGroup.toGroup (f := evaluate D) (by
    intro r hr
    obtain ⟨a,b,h,rfl⟩ := hr
    rw [map_mul,map_inv,evaluate_equation D h,mul_inv_cancel])

@[simp] theorem ofData_of {G : Type*} [Group G] (D : SelectionGroupData G) (s : Generator) :
    ofData D (PresentedGroup.of s) = evaluate D s := PresentedGroup.toGroup.of _

public def shiftData {G : Type*} [Group G] (D : SelectionGroupData G) (k : ℤ) :
    SelectionGroupData G where
  T := D.T
  U i a := D.U i (a+k)
  V := D.V
  W := D.W
  square_U i a := D.square_U i (a+k)
  commute_UU i j a b h := D.commute_UU i j (a+k) (b+k) h
  commute_VV := D.commute_VV
  commute_UV i j a b h := D.commute_UV i j (a+k) b h
  commute_WU i j h a b hh := D.commute_WU i j h a (b+k) hh
  commute_WV := D.commute_WV
  commutator_UW i j a b h := by
    simpa only [add_assoc,add_comm k b] using D.commutator_UW i j (a+k) b h
  commutator_WV := D.commutator_WV
  commute_TT := D.commute_TT
  conj_TU l i a := by
    simpa only [add_sub_assoc,sub_add_eq_add_sub] using D.conj_TU l i (a+k)
  conj_TV := D.conj_TV
  conj_TW := D.conj_TW
  diagonal_W := D.diagonal_W

public def shiftHom (k : ℤ) : AuxiliaryGroup →* AuxiliaryGroup := ofData (shiftData data k)

@[simp] theorem shiftHom_T (k : ℤ) (i : Fin 3) : shiftHom k (data.T i) = data.T i := by
  simp [shiftHom,data,shiftData,evaluate]

@[simp] theorem shiftHom_U (k : ℤ) (i : Fin 3) (a : ℤ) :
    shiftHom k (data.U i a) = data.U i (a+k) := by
  simp [shiftHom,data,shiftData,evaluate]

@[simp] theorem shiftHom_V (k : ℤ) (i : Fin 3) (a : ℤ) :
    shiftHom k (data.V i a) = data.V i a := by
  simp [shiftHom,data,shiftData,evaluate]

@[simp] theorem shiftHom_W (k : ℤ) (i j : Fin 3) (a : ℤ) :
    shiftHom k (data.W i j a) = data.W i j a := by
  simp [shiftHom,data,shiftData,evaluate]

theorem shiftHom_comp (k l : ℤ) : (shiftHom k).comp (shiftHom l) = shiftHom (l+k) := by
  apply PresentedGroup.ext
  intro s
  cases s <;> simp [MonoidHom.comp_apply,shiftHom,shiftData,data,evaluate,add_assoc]

theorem shiftHom_zero : shiftHom 0 = MonoidHom.id AuxiliaryGroup := by
  apply PresentedGroup.ext
  intro s
  cases s <;> simp [shiftHom,shiftData,data,evaluate]

public def shiftAut (k : ℤ) : AuxiliaryGroup ≃* AuxiliaryGroup where
  toFun := shiftHom k
  invFun := shiftHom (-k)
  left_inv a := by
    have h := DFunLike.congr_fun (shiftHom_comp (-k) k) a
    simpa only [add_neg_cancel,shiftHom_zero,MonoidHom.id_apply,MonoidHom.comp_apply] using h
  right_inv a := by
    have h := DFunLike.congr_fun (shiftHom_comp k (-k)) a
    simpa only [neg_add_cancel,shiftHom_zero,MonoidHom.id_apply,MonoidHom.comp_apply] using h
  map_mul' := (shiftHom k).map_mul

theorem shiftAut_z (k N : ℤ) : shiftAut k (z N) = z (N+k) := by
  change shiftHom k ⁅data.U 0 0,data.V 0 N⁆ = data.centralZ (N+k)
  rw [map_commutatorElement,shiftHom_U,shiftHom_V,zero_add]
  exact (data.centralZ_eq (N+k) 0 k N (by omega)).symm

end Presentation

end LittleFinitistic

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selection.FinitePresentation ===
section
namespace OAI
open scoped commutatorElement
namespace LittleFinitistic.FinitePresentation

/-! Target: Group.IsFinitelyPresented Presentation.AuxiliaryGroup.
Section 2, Lemma group-finite-presentation. No finite-presentation hypothesis
is permitted on the target group. Diagonal W generators are redundant.
-/

section Orbit
variable {G : Type*} [Group G]

public def orbit (t x : G) (r : ℤ) : G := t ^ r * x * (t ^ r)⁻¹

@[simp] theorem orbit_zero (t x : G) : orbit t x 0 = x := by simp [orbit]

theorem orbit_add (t x : G) (a b : ℤ) :
    orbit t (orbit t x b) a = orbit t x (a+b) := by
  simp only [orbit, zpow_add, mul_inv_rev]
  group

theorem orbit_commute (t q x : G) (h : Commute t q) (a : ℤ) :
    t * orbit q x a * t⁻¹ = orbit q (t*x*t⁻¹) a := by
  have hc := h.zpow_right a
  simp only [orbit]
  calc
    t * (q^a*x*(q^a)⁻¹) * t⁻¹ = (t*q^a)*x*(q^a)⁻¹*t⁻¹ := by group
    _ = (q^a*t)*x*(q^a)⁻¹*t⁻¹ := by rw [hc.eq]
    _ = q^a*(t*x)*((q^a)⁻¹*t⁻¹) := by group
    _ = q^a*(t*x)*(t⁻¹*(q^a)⁻¹) := by rw [hc.inv_inv.eq]
    _ = q^a*(t*x*t⁻¹)*(q^a)⁻¹ := by group

theorem orbit_covariance (t q x : G) (h : Commute t q) (d : ℤ)
    (hx : t*x*t⁻¹ = orbit q x d) (a : ℤ) :
    t * orbit q x a * t⁻¹ = orbit q x (a+d) := by
  rw [orbit_commute t q x h a, hx, orbit_add]

theorem family_zpow (t : G) (f : ℤ → G) (d : ℤ)
    (h : ∀ r, t*f r*t⁻¹ = f (r+d)) (n r : ℤ) :
    orbit t (f r) n = f (r+n*d) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have he : (↑n + 1 : ℤ) = 1 + ↑n := by omega
      rw [he, ← orbit_add, ih]
      change t^ (1:ℤ) * _ * (t^(1:ℤ))⁻¹ = _
      simp only [zpow_one, h]
      congr 1
      ring
  | pred n ih =>
      have hi := h (r + (-↑n - 1)*d)
      have he : r + (-↑n - 1)*d+d = r+(-↑n)*d := by ring
      rw [he] at hi
      have he' : (-↑n - 1 : ℤ) = -1 + -↑n := by omega
      rw [he', ← orbit_add, ih, ← hi]
      simp only [orbit, zpow_neg_one, inv_inv]
      group

end Orbit

public abbrev Lattice := Fin 3 → ℤ

public def coord (i : Fin 3) (r : ℤ) : Lattice := fun h => if h=i then r else 0

public def wtU (i : Fin 3) (n : Lattice) := -n i

public def wtV (i : Fin 3) (n : Lattice) := n i

public def wtW (i j : Fin 3) (n : Lattice) := n i-n j

/- Each theorem supplies the integral preimage in the corresponding table row. -/
theorem table_UU (i j : Fin 3) (hij : i ≠ j) (r s : ℤ) :
    ∃ n : Lattice, wtU i n = r ∧ wtU j n = s := by
  refine ⟨coord i (-r) + coord j (-s), ?_⟩
  simp [wtU, coord, hij, hij.symm]

theorem table_VV (i j : Fin 3) (hij : i ≠ j) (r s : ℤ) :
    ∃ n : Lattice, wtV i n = r ∧ wtV j n = s := by
  refine ⟨coord i r + coord j s, ?_⟩
  simp [wtV, coord, hij, hij.symm]

theorem table_UV (i j : Fin 3) (hij : i ≠ j) (r s : ℤ) :
    ∃ n : Lattice, wtU i n = r ∧ wtV j n = s := by
  refine ⟨coord i (-r) + coord j s, ?_⟩
  simp [wtU, wtV, coord, hij, hij.symm]

theorem table_WU (i j h : Fin 3) (hij : i ≠ j) (hhi : h ≠ i) (r s : ℤ) :
    ∃ n : Lattice, wtW i j n = r ∧ wtU h n = s := by
  by_cases hhj : h=j
  · subst h
    refine ⟨coord i (r-s) + coord j (-s), ?_⟩
    simp [wtW, wtU, coord, hij, hij.symm]
  · refine ⟨coord i r + coord h (-s), ?_⟩
    simp [wtW, wtU, coord, hij.symm, hhi, (Ne.symm hhi), (Ne.symm hhj)]

theorem table_WV (i j h : Fin 3) (hij : i ≠ j) (hhj : h ≠ j) (r s : ℤ) :
    ∃ n : Lattice, wtW i j n = r ∧ wtV h n = s := by
  by_cases hhi : h=i
  · subst h
    refine ⟨coord i s + coord j (s-r), ?_⟩
    simp [wtW, wtV, coord, hij, hij.symm]
  · refine ⟨coord i r + coord h s, ?_⟩
    simp [wtW, wtV, coord, hij.symm, hhi, (Ne.symm hhi), (Ne.symm hhj)]

theorem table_UW (i j : Fin 3) (hij : i ≠ j) (r s : ℤ) :
    ∃ n : Lattice, wtU i n = r ∧ wtW i j n = s := by
  refine ⟨coord i (-r) + coord j (-r-s), ?_⟩
  simp [wtU, wtW, coord, hij, hij.symm]

theorem table_WV_output (i j : Fin 3) (hij : i ≠ j) (r s : ℤ) :
    ∃ n : Lattice, wtW i j n = r ∧ wtV j n = s := by
  refine ⟨coord i (r+s) + coord j s, ?_⟩
  simp [wtW, wtV, coord, hij, hij.symm]


section Torus
variable {G : Type*} [Group G]

public def torus (T : Fin 3 → G) (n : Lattice) : G := T 0 ^ n 0 * T 1 ^ n 1 * T 2 ^ n 2

theorem family_torus (T : Fin 3 → G) (f : ℤ → G) (d : Fin 3 → ℤ)
    (hf : ∀ l r, T l * f r * (T l)⁻¹ = f (r+d l)) (n : Lattice) (r : ℤ) :
    torus T n * f r * (torus T n)⁻¹ =
      f (r + n 0*d 0 + n 1*d 1 + n 2*d 2) := by
  have he : torus T n * f r * (torus T n)⁻¹ =
      orbit (T 0) (orbit (T 1) (orbit (T 2) (f r) (n 2)) (n 1)) (n 0) := by
    simp only [torus, orbit]
    group
  rw [he, family_zpow _ _ _ (hf 2), family_zpow _ _ _ (hf 1),
    family_zpow _ _ _ (hf 0)]
  congr 1
  ring

theorem torus_U (T : Fin 3 → G) (U : Fin 3 → ℤ → G)
    (hf : ∀ l i r, T l * U i r * (T l)⁻¹ = U i (r-if l=i then 1 else 0))
    (n : Lattice) (i : Fin 3) (r : ℤ) :
    torus T n * U i r * (torus T n)⁻¹ = U i (r+wtU i n) := by
  have h := family_torus T (U i) (fun l => -(if l=i then 1 else 0))
    (fun l r => by simpa only [sub_eq_add_neg] using hf l i r) n r
  convert h using 2; fin_cases i <;> simp [wtU]

theorem torus_V (T : Fin 3 → G) (V : Fin 3 → ℤ → G)
    (hf : ∀ l i r, T l * V i r * (T l)⁻¹ = V i (r+if l=i then 1 else 0))
    (n : Lattice) (i : Fin 3) (r : ℤ) :
    torus T n * V i r * (torus T n)⁻¹ = V i (r+wtV i n) := by
  have h := family_torus T (V i) (fun l => if l=i then 1 else 0)
    (fun l r => hf l i r) n r
  convert h using 2; fin_cases i <;> simp [wtV]

theorem torus_W (T : Fin 3 → G) (W : Fin 3 → Fin 3 → ℤ → G)
    (hf : ∀ l i j r, T l * W i j r * (T l)⁻¹ =
      W i j (r+(if l=i then 1 else 0)-if l=j then 1 else 0))
    (n : Lattice) (i j : Fin 3) (r : ℤ) :
    torus T n * W i j r * (torus T n)⁻¹ = W i j (r+wtW i j n) := by
  have h := family_torus T (W i j) (fun l => (if l=i then 1 else 0)-(if l=j then 1 else 0))
    (fun l r => by simpa only [add_sub_assoc] using hf l i j r) n r
  convert h using 2; fin_cases i <;> fin_cases j <;> simp [wtW] <;> ring
end Torus


/-- Intermediate data: covariance plus only zero-argument algebraic relations.
This is constructed below from a finite presented group, not postulated for it. -/
public structure CovariantData (G : Type*) [Group G] where
  T : Fin 3 → G
  U : Fin 3 → ℤ → G
  V : Fin 3 → ℤ → G
  W : Fin 3 → Fin 3 → ℤ → G
  TT : ∀ i j, Commute (T i) (T j)
  TU : ∀ l i a, T l * U i a * (T l)⁻¹ = U i (a-if l=i then 1 else 0)
  TV : ∀ l i a, T l * V i a * (T l)⁻¹ = V i (a+if l=i then 1 else 0)
  TW : ∀ l i j a, T l * W i j a * (T l)⁻¹ =
    W i j (a+(if l=i then 1 else 0)-if l=j then 1 else 0)
  diagonal : ∀ i a, W i i a = 1
  square : ∀ i, U i 0 * U i 0 = 1
  UU : ∀ i j, i ≠ j → Commute (U i 0) (U j 0)
  VV : ∀ i j, i ≠ j → Commute (V i 0) (V j 0)
  UV : ∀ i j, i ≠ j → Commute (U i 0) (V j 0)
  WU : ∀ i j h, h ≠ i → Commute (W i j 0) (U h 0)
  WV : ∀ i j h, h ≠ j → Commute (W i j 0) (V h 0)
  UWout : ∀ i j, i ≠ j → ⁅U i 0,W i j 0⁆ = U j 0
  WVout : ∀ i j, i ≠ j → ⁅W i j 0,V j 0⁆ = V i 0

namespace CovariantData
variable {G : Type*} [Group G] (D : CovariantData G)

public def act (n : Lattice) : G ≃* G := MulAut.conj (torus D.T n)

@[simp] theorem act_U (n : Lattice) (i : Fin 3) (a : ℤ) :
    D.act n (D.U i a) = D.U i (a+wtU i n) := torus_U D.T D.U D.TU n i a
@[simp] theorem act_V (n : Lattice) (i : Fin 3) (a : ℤ) :
    D.act n (D.V i a) = D.V i (a+wtV i n) := torus_V D.T D.V D.TV n i a
@[simp] theorem act_W (n : Lattice) (i j : Fin 3) (a : ℤ) :
    D.act n (D.W i j a) = D.W i j (a+wtW i j n) := torus_W D.T D.W D.TW n i j a

/-- All infinite relators follow from the finite zero-argument patterns. -/
public def toSelection : SelectionGroupData G where
  T := D.T
  U := D.U
  V := D.V
  W := D.W
  commute_TT := D.TT
  conj_TU := D.TU
  conj_TV := D.TV
  conj_TW := D.TW
  diagonal_W := D.diagonal
  square_U i a := by
    have ha : wtU i (coord i (-a)) = a := by simp [wtU, coord]
    have h := congrArg (D.act (coord i (-a))) (D.square i)
    simpa only [map_mul, map_one, act_U, zero_add, ha] using h
  commute_UU i j a b hij := by
    obtain ⟨n, ha, hb⟩ := table_UU i j hij a b
    have h := (D.UU i j hij).map (D.act n)
    simpa only [act_U, zero_add, ha, hb] using h
  commute_VV i j a b hij := by
    obtain ⟨n, ha, hb⟩ := table_VV i j hij a b
    have h := (D.VV i j hij).map (D.act n)
    simpa only [act_V, zero_add, ha, hb] using h
  commute_UV i j a b hij := by
    obtain ⟨n, ha, hb⟩ := table_UV i j hij a b
    have h := (D.UV i j hij).map (D.act n)
    simpa only [act_U, act_V, zero_add, ha, hb] using h
  commute_WU i j h a b hhi := by
    by_cases hij : i=j
    · subst j
      rw [D.diagonal]
      exact Commute.one_left _
    · obtain ⟨n, ha, hb⟩ := table_WU i j h hij hhi a b
      have hh := (D.WU i j h hhi).map (D.act n)
      simpa only [act_U, act_W, zero_add, ha, hb] using hh
  commute_WV i j h a b hhj := by
    by_cases hij : i=j
    · subst j
      rw [D.diagonal]
      exact Commute.one_left _
    · obtain ⟨n, ha, hb⟩ := table_WV i j h hij hhj a b
      have hh := (D.WV i j h hhj).map (D.act n)
      simpa only [act_V, act_W, zero_add, ha, hb] using hh
  commutator_UW i j a b hij := by
    obtain ⟨n, ha, hb⟩ := table_UW i j hij a b
    have hout : wtU j n = a+b := by dsimp [wtU, wtW] at *; omega
    have h := congrArg (D.act n) (D.UWout i j hij)
    simpa only [map_commutatorElement, act_U, act_W, zero_add, ha, hb, hout] using h
  commutator_WV i j a b hij := by
    obtain ⟨n, ha, hb⟩ := table_WV_output i j hij a b
    have hout : wtV i n = a+b := by dsimp [wtV, wtW] at *; omega
    have h := congrArg (D.act n) (D.WVout i j hij)
    simpa only [map_commutatorElement, act_V, act_W, zero_add, ha, hb, hout] using h
end CovariantData

/-- Finitely many seed values. Diagonal W seeds will be killed. -/
public structure SeedValues (G : Type*) where
  T : Fin 3 → G
  u : Fin 3 → G
  v : Fin 3 → G
  w : Fin 3 → Fin 3 → G

public structure SeedData (G : Type*) [Group G] extends SeedValues G where
  TT : ∀ i j, Commute (T i) (T j)
  Tu : ∀ l i, T l*u i*(T l)⁻¹ = orbit (T i) (u i) (if l=i then 1 else 0)
  Tv : ∀ l i, T l*v i*(T l)⁻¹ = orbit (T i) (v i) (if l=i then 1 else 0)
  Tw : ∀ l i j, T l*w i j*(T l)⁻¹ =
    orbit (T i) (w i j) ((if l=i then 1 else 0)-(if l=j then 1 else 0))
  diagonal : ∀ i, w i i = 1
  square : ∀ i, u i*u i = 1
  UU : ∀ i j, i ≠ j → Commute (u i) (u j)
  VV : ∀ i j, i ≠ j → Commute (v i) (v j)
  UV : ∀ i j, i ≠ j → Commute (u i) (v j)
  WU : ∀ i j h, h ≠ i → Commute (w i j) (u h)
  WV : ∀ i j h, h ≠ j → Commute (w i j) (v h)
  UWout : ∀ i j, i ≠ j → ⁅u i,w i j⁆ = u j
  WVout : ∀ i j, i ≠ j → ⁅w i j,v j⁆ = v i

namespace SeedData
variable {G : Type*} [Group G] (D : SeedData G)

public def toCovariant : CovariantData G where
  T := D.T
  U i r := orbit (D.T i) (D.u i) (-r)
  V i r := orbit (D.T i) (D.v i) r
  W i j r := orbit (D.T i) (D.w i j) r
  TT := D.TT
  TU l i a := by
    rw [orbit_covariance _ _ _ (D.TT l i) _ (D.Tu l i)]
    congr 1
    omega
  TV l i a := orbit_covariance _ _ _ (D.TT l i) _ (D.Tv l i) a
  TW l i j a := by
    rw [orbit_covariance _ _ _ (D.TT l i) _ (D.Tw l i j)]
    congr 1
    omega
  diagonal i a := by simp [orbit, D.diagonal]
  square i := by simpa using D.square i
  UU i j h := by simpa using D.UU i j h
  VV i j h := by simpa using D.VV i j h
  UV i j h := by simpa using D.UV i j h
  WU i j h hh := by simpa using D.WU i j h hh
  WV i j h hh := by simpa using D.WV i j h hh
  UWout i j h := by simpa using D.UWout i j h
  WVout i j h := by simpa using D.WVout i j h

public def toSelection : SelectionGroupData G := D.toCovariant.toSelection
end SeedData


public inductive SeedGenerator where
  | T : Fin 3 → SeedGenerator
  | U : Fin 3 → SeedGenerator
  | V : Fin 3 → SeedGenerator
  | W : Fin 3 → Fin 3 → SeedGenerator
  deriving DecidableEq, Fintype

public inductive Rule where
  | TT : Fin 3 → Fin 3 → Rule
  | Tu : Fin 3 → Fin 3 → Rule
  | Tv : Fin 3 → Fin 3 → Rule
  | Tw : Fin 3 → Fin 3 → Fin 3 → Rule
  | diagonal : Fin 3 → Rule
  | square : Fin 3 → Rule
  | UU : Fin 3 → Fin 3 → Rule
  | VV : Fin 3 → Fin 3 → Rule
  | UV : Fin 3 → Fin 3 → Rule
  | WU : Fin 3 → Fin 3 → Fin 3 → Rule
  | WV : Fin 3 → Fin 3 → Fin 3 → Rule
  | UWout : Fin 3 → Fin 3 → Rule
  | WVout : Fin 3 → Fin 3 → Rule
  deriving DecidableEq, Fintype

/-- Finite seed equation patterns. Vacuous index combinations give 1=1. -/
public def equation {G : Type*} [Group G] (D : SeedValues G) : Rule → G × G
  | .TT i j => (D.T i*D.T j, D.T j*D.T i)
  | .Tu l i => (D.T l*D.u i*(D.T l)⁻¹, orbit (D.T i) (D.u i) (if l=i then 1 else 0))
  | .Tv l i => (D.T l*D.v i*(D.T l)⁻¹, orbit (D.T i) (D.v i) (if l=i then 1 else 0))
  | .Tw l i j => (D.T l*D.w i j*(D.T l)⁻¹,
      orbit (D.T i) (D.w i j) ((if l=i then 1 else 0)-(if l=j then 1 else 0)))
  | .diagonal i => (D.w i i, 1)
  | .square i => (D.u i*D.u i, 1)
  | .UU i j => if i≠j then (D.u i*D.u j, D.u j*D.u i) else (1,1)
  | .VV i j => if i≠j then (D.v i*D.v j, D.v j*D.v i) else (1,1)
  | .UV i j => if i≠j then (D.u i*D.v j, D.v j*D.u i) else (1,1)
  | .WU i j h => if h≠i then (D.w i j*D.u h, D.u h*D.w i j) else (1,1)
  | .WV i j h => if h≠j then (D.w i j*D.v h, D.v h*D.w i j) else (1,1)
  | .UWout i j => if i≠j then (⁅D.u i,D.w i j⁆, D.u j) else (1,1)
  | .WVout i j => if i≠j then (⁅D.w i j,D.v j⁆, D.v i) else (1,1)

public def freeSeeds : SeedValues (FreeGroup SeedGenerator) where
  T i := FreeGroup.of (.T i)
  u i := FreeGroup.of (.U i)
  v i := FreeGroup.of (.V i)
  w i j := FreeGroup.of (.W i j)

public def evalSeeds {G : Type*} (D : SeedValues G) : SeedGenerator → G
  | .T i => D.T i
  | .U i => D.u i
  | .V i => D.v i
  | .W i j => D.w i j

theorem equation_evaluate {G : Type*} [Group G] (D : SeedValues G) (r : Rule) :
    FreeGroup.lift (evalSeeds D) (equation freeSeeds r).1 = (equation D r).1 ∧
    FreeGroup.lift (evalSeeds D) (equation freeSeeds r).2 = (equation D r).2 := by
  cases r <;> dsimp only [equation] <;> (try split_ifs) <;> simp [orbit, freeSeeds, evalSeeds]

public def relator (r : Rule) : FreeGroup SeedGenerator :=
  (equation freeSeeds r).1 * (equation freeSeeds r).2⁻¹

public def finiteRelators : Set (FreeGroup SeedGenerator) := Set.range relator
public abbrev Model := PresentedGroup finiteRelators

public instance : Finite finiteRelators := Set.finite_range relator
public instance : Group.IsFinitelyPresented Model := inferInstance

public def modelValues : SeedValues Model where
  T i := PresentedGroup.of (.T i)
  u i := PresentedGroup.of (.U i)
  v i := PresentedGroup.of (.V i)
  w i j := PresentedGroup.of (.W i j)

theorem model_equation (r : Rule) :
    (equation modelValues r).1 = (equation modelValues r).2 := by
  have hm : FreeGroup.lift (evalSeeds modelValues) = PresentedGroup.mk finiteRelators := by
    apply FreeGroup.ext_hom
    intro s
    cases s <;> rfl
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := finiteRelators)
    (x := (equation freeSeeds r).1) (y := (equation freeSeeds r).2) ⟨r,rfl⟩
  obtain ⟨h₁,h₂⟩ := equation_evaluate modelValues r
  rw [hm] at h₁ h₂
  exact h₁.symm.trans (h.trans h₂)

public def modelSeedData : SeedData Model where
  toSeedValues := modelValues
  TT i j := by simpa [equation, Commute, SemiconjBy] using model_equation (.TT i j)
  Tu l i := model_equation (.Tu l i)
  Tv l i := model_equation (.Tv l i)
  Tw l i j := model_equation (.Tw l i j)
  diagonal i := model_equation (.diagonal i)
  square i := model_equation (.square i)
  UU i j h := by simpa [equation, h, Commute, SemiconjBy] using model_equation (.UU i j)
  VV i j h := by simpa [equation, h, Commute, SemiconjBy] using model_equation (.VV i j)
  UV i j h := by simpa [equation, h, Commute, SemiconjBy] using model_equation (.UV i j)
  WU i j h hh := by simpa [equation, hh, Commute, SemiconjBy] using model_equation (.WU i j h)
  WV i j h hh := by simpa [equation, hh, Commute, SemiconjBy] using model_equation (.WV i j h)
  UWout i j h := by simpa [equation, h] using model_equation (.UWout i j)
  WVout i j h := by simpa [equation, h] using model_equation (.WVout i j)

/-- The homomorphism from the supplied infinite presentation to the finite model. -/
public def toModel : Presentation.AuxiliaryGroup →* Model :=
  Presentation.ofData modelSeedData.toSelection


section OriginalSeeds
variable {G : Type*} [Group G] (D : SelectionGroupData G)

@[simp] theorem selection_U_orbit (i : Fin 3) (a : ℤ) :
    orbit (D.T i) (D.U i 0) (-a) = D.U i a := by
  have h := family_zpow (D.T i) (D.U i) (-1)
    (fun r => by simpa only [ite_true, sub_eq_add_neg] using D.conj_TU i i r) (-a) 0
  simpa using h

@[simp] theorem selection_V_orbit (i : Fin 3) (a : ℤ) :
    orbit (D.T i) (D.V i 0) a = D.V i a := by
  have h := family_zpow (D.T i) (D.V i) 1
    (fun r => by simpa only [ite_true] using D.conj_TV i i r) a 0
  simpa using h

@[simp] theorem selection_W_orbit (i j : Fin 3) (a : ℤ) :
    orbit (D.T i) (D.W i j 0) a = D.W i j a := by
  by_cases hij : i=j
  · subst j
    simp [orbit, D.diagonal_W]
  · have h := family_zpow (D.T i) (D.W i j) 1
      (fun r => by simpa [hij] using D.conj_TW i i j r) a 0
    simpa using h

/-- The original presentation satisfies each of the finite seed equations. -/
public def originalSeeds : SeedData G where
  T := D.T
  u i := D.U i 0
  v i := D.V i 0
  w i j := D.W i j 0
  TT := D.commute_TT
  Tu l i := by
    have h := D.conj_TU l i 0
    have hh := selection_U_orbit D i (-(if l=i then 1 else 0))
    simp only [neg_neg] at hh
    rw [hh]
    simpa using h
  Tv l i := by
    rw [selection_V_orbit]
    simpa using D.conj_TV l i 0
  Tw l i j := by
    rw [selection_W_orbit]
    simpa using D.conj_TW l i j 0
  diagonal i := D.diagonal_W i 0
  square i := D.square_U i 0
  UU i j h := D.commute_UU i j 0 0 h
  VV i j h := D.commute_VV i j 0 0 h
  UV i j h := D.commute_UV i j 0 0 h
  WU i j h hh := D.commute_WU i j h 0 0 hh
  WV i j h hh := D.commute_WV i j h 0 0 hh
  UWout i j h := by simpa using D.commutator_UW i j 0 0 h
  WVout i j h := by simpa using D.commutator_WV i j 0 0 h
end OriginalSeeds

theorem seed_equation {G : Type*} [Group G] (D : SeedData G) (r : Rule) :
    (equation D.toSeedValues r).1 = (equation D.toSeedValues r).2 := by
  cases r with
  | TT i j => exact (D.TT i j).eq
  | Tu l i => exact D.Tu l i
  | Tv l i => exact D.Tv l i
  | Tw l i j => exact D.Tw l i j
  | diagonal i => exact D.diagonal i
  | square i => exact D.square i
  | UU i j =>
      by_cases h : i≠j
      · simpa only [equation, if_pos h] using (D.UU i j h).eq
      · simp [equation, h]
  | VV i j =>
      by_cases h : i≠j
      · simpa only [equation, if_pos h] using (D.VV i j h).eq
      · simp [equation, h]
  | UV i j =>
      by_cases h : i≠j
      · simpa only [equation, if_pos h] using (D.UV i j h).eq
      · simp [equation, h]
  | WU i j k =>
      by_cases h : k≠i
      · simpa only [equation, if_pos h] using (D.WU i j k h).eq
      · simp [equation, h]
  | WV i j k =>
      by_cases h : k≠j
      · simpa only [equation, if_pos h] using (D.WV i j k h).eq
      · simp [equation, h]
  | UWout i j => by_cases h : i≠j <;> simp [equation, h, (D.UWout i j)]
  | WVout i j => by_cases h : i≠j <;> simp [equation, h, (D.WVout i j)]

/-- Universal evaluation of the finite presentation in any proved seed data. -/
public def modelLift {G : Type*} [Group G] (D : SeedData G) : Model →* G :=
  PresentedGroup.toGroup (f := evalSeeds D.toSeedValues) (by
    intro r hr
    obtain ⟨s,rfl⟩ := hr
    dsimp only [relator]
    rw [map_mul, map_inv, (equation_evaluate D.toSeedValues s).1,
      (equation_evaluate D.toSeedValues s).2, seed_equation D s, mul_inv_cancel])

@[simp] theorem modelLift_of {G : Type*} [Group G] (D : SeedData G) (s : SeedGenerator) :
    modelLift D (PresentedGroup.of s) = evalSeeds D.toSeedValues s := PresentedGroup.toGroup.of _

public def fromModel : Model →* Presentation.AuxiliaryGroup :=
  modelLift (originalSeeds Presentation.data)


@[simp] theorem map_orbit {G H : Type*} [Group G] [Group H] (f : G →* H)
    (t x : G) (a : ℤ) : f (orbit t x a) = orbit (f t) (f x) a := by simp [orbit]

@[simp] theorem toModel_T (i : Fin 3) :
    toModel (Presentation.data.T i) = modelValues.T i :=
  Presentation.ofData_of modelSeedData.toSelection (.T i)
@[simp] theorem toModel_U (i : Fin 3) (a : ℤ) :
    toModel (Presentation.data.U i a) = orbit (modelValues.T i) (modelValues.u i) (-a) :=
  Presentation.ofData_of modelSeedData.toSelection (.U i a)
@[simp] theorem toModel_V (i : Fin 3) (a : ℤ) :
    toModel (Presentation.data.V i a) = orbit (modelValues.T i) (modelValues.v i) a :=
  Presentation.ofData_of modelSeedData.toSelection (.V i a)
@[simp] theorem toModel_W (i j : Fin 3) (a : ℤ) :
    toModel (Presentation.data.W i j a) = orbit (modelValues.T i) (modelValues.w i j) a :=
  Presentation.ofData_of modelSeedData.toSelection (.W i j a)

@[simp] theorem fromModel_T (i : Fin 3) :
    fromModel (modelValues.T i) = Presentation.data.T i :=
  modelLift_of (originalSeeds Presentation.data) (.T i)
@[simp] theorem fromModel_u (i : Fin 3) :
    fromModel (modelValues.u i) = Presentation.data.U i 0 :=
  modelLift_of (originalSeeds Presentation.data) (.U i)
@[simp] theorem fromModel_v (i : Fin 3) :
    fromModel (modelValues.v i) = Presentation.data.V i 0 :=
  modelLift_of (originalSeeds Presentation.data) (.V i)
@[simp] theorem fromModel_w (i j : Fin 3) :
    fromModel (modelValues.w i j) = Presentation.data.W i j 0 :=
  modelLift_of (originalSeeds Presentation.data) (.W i j)

theorem fromModel_toModel : fromModel.comp toModel = MonoidHom.id Presentation.AuxiliaryGroup := by
  apply PresentedGroup.ext
  intro s
  cases s with
  | T i =>
      change fromModel (toModel (Presentation.data.T i)) = Presentation.data.T i
      simp
  | U i a =>
      change fromModel (toModel (Presentation.data.U i a)) = Presentation.data.U i a
      simp
  | V i a =>
      change fromModel (toModel (Presentation.data.V i a)) = Presentation.data.V i a
      simp
  | W i j a =>
      change fromModel (toModel (Presentation.data.W i j a)) = Presentation.data.W i j a
      simp

theorem toModel_fromModel : toModel.comp fromModel = MonoidHom.id Model := by
  apply PresentedGroup.ext
  intro s
  cases s with
  | T i =>
      change toModel (fromModel (modelValues.T i)) = modelValues.T i
      simp
  | U i =>
      change toModel (fromModel (modelValues.u i)) = modelValues.u i
      simp
  | V i =>
      change toModel (fromModel (modelValues.v i)) = modelValues.v i
      simp
  | W i j =>
      change toModel (fromModel (modelValues.w i j)) = modelValues.w i j
      simp

/-- Equivalence of the explicit finite presentation and the supplied infinite presentation. -/
public def presentationEquiv : Model ≃* Presentation.AuxiliaryGroup where
  toFun := fromModel
  invFun := toModel
  left_inv x := DFunLike.congr_fun toModel_fromModel x
  right_inv x := DFunLike.congr_fun fromModel_toModel x
  map_mul' := fromModel.map_mul

/-- Section 2, Lemma group-finite-presentation, for the exact supplied AuxiliaryGroup. -/
theorem auxiliaryGroup_isFinitelyPresented :
    Group.IsFinitelyPresented Presentation.AuxiliaryGroup :=
  Group.IsFinitelyPresented.equiv presentationEquiv

/-- The finite model retains the three redundant diagonal W generators. -/
theorem seedGenerator_card : Fintype.card SeedGenerator = 18 := by decide
/-- Number of indexed finite equation patterns, including tautological cases. -/
theorem rule_card : Fintype.card Rule = 159 := by decide +kernel

theorem model_isFinitelyPresented : Group.IsFinitelyPresented Model := inferInstance
end LittleFinitistic.FinitePresentation

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selection.AuxiliaryGroupAlgebraPresentation ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.GroupAlgebraPresentation

/-- Section 2's complex group algebra, for the exact auxiliary group supplied
by the manuscript. The stable finite model has 18 generators, including the
three redundant diagonal W generators killed by its relations. -/
public def auxiliaryGroupAlgebraEquiv :
    PresentedAlgebra ℂ FinitePresentation.SeedGenerator FinitePresentation.finiteRelators ≃ₐ[ℂ]
      MonoidAlgebra ℂ Presentation.AuxiliaryGroup :=
  (quotientEquiv ℂ FinitePresentation.SeedGenerator FinitePresentation.finiteRelators).trans
    (MonoidAlgebra.domCongr ℂ ℂ FinitePresentation.presentationEquiv)

/-- Same explicit presentation expressed as polynomial zero relations. -/
public def auxiliaryGroupAlgebraZeroEquiv :
    (zeroRelations ℂ FinitePresentation.SeedGenerator FinitePresentation.finiteRelators).Quotient ≃ₐ[ℂ]
      MonoidAlgebra ℂ Presentation.AuxiliaryGroup :=
  (zeroQuotientEquiv ℂ FinitePresentation.SeedGenerator FinitePresentation.finiteRelators).trans
    (MonoidAlgebra.domCongr ℂ ℂ FinitePresentation.presentationEquiv)

/-- The finite-presentation assertion for R = ℂ[G] in Section 2's proof of
Proposition selection. This is a NONCOMMUTATIVE unital algebra presentation. -/
theorem auxiliaryGroupAlgebra_hasFinitePresentation :
    HasFinitePresentation ℂ (MonoidAlgebra ℂ Presentation.AuxiliaryGroup) := by
  let := FinitePresentation.auxiliaryGroup_isFinitelyPresented
  exact groupAlgebra_hasFinitePresentation ℂ Presentation.AuxiliaryGroup

/-- Positive and negative letters for the stable finite model: 36 algebra generators. -/
theorem auxiliary_algebra_generator_count :
    Fintype.card (Letter FinitePresentation.SeedGenerator) = 36 := by
  simp [Letter, Fintype.card_prod, FinitePresentation.seedGenerator_card]
end LittleFinitistic.GroupAlgebraPresentation

end

end OAI
end

namespace OAI.Finitistic
noncomputable section
open scoped TensorProduct
open CategoryTheory
public def _milestoneProp_4 : Prop := Fintype.card (OAI.LittleFinitistic.GroupAlgebraPresentation.Letter OAI.LittleFinitistic.FinitePresentation.SeedGenerator) = 36
end
end OAI.Finitistic

namespace OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.Finitistic._milestoneProp_4
def H2 : Prop := OAI.Finitistic._milestoneProp_1 → OAI.Finitistic._milestoneProp_2 → OAI.Finitistic._milestoneProp_3 → OAI.Finitistic._milestoneProp_4 → ∃ (K : Type) (_ : CommRing K) (A : Type) (_ : Ring A) (_ : Algebra K A), IsNoetherianRing K ∧ ringKrullDim K < ⊤ ∧ Module.Finite K A ∧ OMA.S_mo_438166.littleFinitisticDimension A = ⊤
theorem main : H1 → H2 → OMA.R_mo_438166_R2_H2_R1_H2_R1.H2 :=
  fun hk h hm1 hm2 hm3 => h hm1 hm2 hm3 hk
end OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1
