import OMAReductions.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

universe omaU omaV

-- === MOD: OAI.Algebra.Finitistic.Localization.AdditiveSplitImage ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.AdditiveSplitImage
universe u v
variable {C : Type*} [Category C]
variable {R : Type u} [Ring R]
variable (F : C ⥤ ModuleCat.{v} R)
variable {V M : C} (i : V ⟶ M) (p : M ⟶ V) (hip : i ≫ p = 𝟙 V)

public def fixed : Submodule R (F.obj M) := ((F.map (p ≫ i)).hom - LinearMap.id).ker

@[simp] theorem mem_fixed (x : F.obj M) : x ∈ fixed F i p ↔ (F.map (p ≫ i)).hom x = x := by
  simp [fixed,sub_eq_zero]

public def forward : F.obj V →ₗ[R] fixed F i p :=
  (F.map i).hom.codRestrict _ (by
    intro x
    rw [mem_fixed]
    have he : F.map i ≫ F.map (p ≫ i) = F.map i := by
      rw [← F.map_comp,← Category.assoc,hip,Category.id_comp]
    exact congrArg (fun a : F.obj V ⟶ F.obj M => a.hom x) he)

public def inverse : fixed F i p →ₗ[R] F.obj V :=
  (F.map p).hom.comp (fixed F i p).subtype

/-- Any additive module-valued functor preserves the actual image of a split idempotent. -/
public def equiv : F.obj V ≃ₗ[R] fixed F i p where
  __ := forward F i p hip
  invFun := inverse F i p
  left_inv x := by
    have he : F.map i ≫ F.map p = 𝟙 (F.obj V) := by rw [← F.map_comp,hip,F.map_id]
    exact congrArg (fun a : F.obj V ⟶ F.obj V => a.hom x) he
  right_inv x := by
    apply Subtype.ext
    change (F.map i).hom ((F.map p).hom x.val) = x.val
    rw [show (F.map i).hom ((F.map p).hom x.val) = (F.map (p ≫ i)).hom x.val from
      congrArg (fun a : F.obj M ⟶ F.obj M => a.hom x.val) (F.map_comp p i).symm]
    exact (mem_fixed F i p x.val).1 x.property

@[simp] theorem equiv_apply_val (x : F.obj V) : (equiv F i p hip x).val = (F.map i).hom x := rfl
@[simp] theorem equiv_symm_apply (x : fixed F i p) : (equiv F i p hip).symm x = (F.map p).hom x.val := rfl
end LittleFinitistic.AdditiveSplitImage

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Tensor.BalancedVertexImage ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.BalancedVertexImage
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (M : ModuleCat.{u} (Enveloping k B)) (e : B) (he : e*e=e)
variable (N : Type u) [AddCommGroup N] [Module k N] [Module B N]

local instance originalRightModule : Module Bᵐᵒᵖ M :=
  Module.compHom M (BimoduleVertex.restriction k B)

public abbrev V := (BimoduleVertex.functor k B e).obj M
public abbrev W := (forgetRight k B).obj M
public abbrev F := BalancedTensor.tensorFunctor k B N

public def inclusion : V k B M e ⟶ W k B M := ModuleCat.ofHom
  (VertexFunctor.inclusion (BimoduleVertex.restriction k B) (BimoduleVertex.vertex k B e)
    (BimoduleVertex.vertex_commute k B e) M)
public def projection : W k B M ⟶ V k B M e := ModuleCat.ofHom
  (VertexFunctor.projection (BimoduleVertex.restriction k B) (BimoduleVertex.vertex k B e)
    (BimoduleVertex.vertex_idempotent k B e he) (BimoduleVertex.vertex_commute k B e) M)

theorem split : inclusion k B M e ≫ projection k B M e he = 𝟙 _ :=
  ModuleCat.hom_ext (VertexFunctor.projection_inclusion (BimoduleVertex.restriction k B)
    (BimoduleVertex.vertex k B e) (BimoduleVertex.vertex_idempotent k B e he)
    (BimoduleVertex.vertex_commute k B e) M)

theorem projector : ((F k B N).map (projection k B M e he ≫ inclusion k B M e)).hom =
    BimoduleBalancedTensor.action k B M N e := by
  apply BalancedTensor.ext
  intro m n
  rfl

/-- The image of the original vertex projector after tensoring is the actual left vertex. -/
public def fixedEquiv :
    AdditiveSplitImage.fixed (F k B N) (inclusion k B M e) (projection k B M e he) ≃ₗ[k]
      IdempotentTensor.leftSpace (k := k) e (BimoduleBalancedTensor.Tensor k B M N) where
  toFun x := ⟨x.val,by
    change BimoduleBalancedTensor.action k B M N e x.val = x.val
    rw [← projector k B M e he N]
    exact (AdditiveSplitImage.mem_fixed _ _ _ x.val).1 x.property⟩
  invFun x := ⟨x.val,by
    exact (AdditiveSplitImage.mem_fixed (F k B N) (inclusion k B M e)
      (projection k B M e he) x.val).2
        ((LinearMap.congr_fun (projector k B M e he N) x.val).trans x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Vertex extraction commutes with actual balanced tensoring, without a flatness assumption. -/
public def equiv : (F k B N).obj (V k B M e) ≃ₗ[k]
    IdempotentTensor.leftSpace (k := k) e (BimoduleBalancedTensor.Tensor k B M N) :=
  (AdditiveSplitImage.equiv (F k B N) (inclusion k B M e) (projection k B M e he)
    (split k B M e he)).trans (fixedEquiv k B M e he N)

@[simp] theorem equiv_apply_val (x : (F k B N).obj (V k B M e)) :
    (equiv k B M e he N x).val = ((F k B N).map (inclusion k B M e)).hom x := rfl
end LittleFinitistic.BalancedVertexImage

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Tensor.BalancedVertexFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.BalancedVertexFunctor
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (e : B) (he : e*e=e)
variable (N : Type u) [AddCommGroup N] [Module k N] [Module B N]

public abbrev Space (M : ModuleCat.{u} (Enveloping k B)) :=
  IdempotentTensor.leftSpace (k := k) e (BimoduleBalancedTensor.Tensor k B M N)

public def spaceMap {M M' : ModuleCat.{u} (Enveloping k B)} (f : M ⟶ M') :
    Space k B e N M →ₗ[k] Space k B e N M' :=
  (((BimoduleBalancedTensor.map k B N f).restrictScalars k).comp
    (Space k B e N M).subtype).codRestrict _ (by
      intro x
      change e • (BimoduleBalancedTensor.map k B N f x.val) =
        BimoduleBalancedTensor.map k B N f x.val
      rw [← (BimoduleBalancedTensor.map k B N f).map_smul,x.property])

/-- The actual left vertex of the balanced tensor, with its original induced maps. -/
public def functor : ModuleCat.{u} (Enveloping k B) ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k (Space k B e N M)
  map f := ModuleCat.ofHom (spaceMap k B e N f)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : (BimoduleBalancedTensor.functor k B N).obj M ⟶
        (BimoduleBalancedTensor.functor k B N).obj M => f.hom x.val)
      ((BimoduleBalancedTensor.functor k B N).map_id M)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => ModuleCat.Hom.hom f x.val)
      ((BimoduleBalancedTensor.functor k B N).map_comp f g)

public instance additive : (functor k B e N).Additive where
  map_add := by
    intros M M' f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun a : (BimoduleBalancedTensor.functor k B N).obj M ⟶
      (BimoduleBalancedTensor.functor k B N).obj M' => a.hom x.val)
      ((BimoduleBalancedTensor.functor k B N).map_add (f := f) (g := g))

/-- Vertex extraction commutes naturally with the original balanced tensor functor. -/
public def comparison : BimoduleVertex.functor k B e ⋙ BalancedTensor.tensorFunctor k B N ≅
    functor k B e N :=
  NatIso.ofComponents (fun M => (BalancedVertexImage.equiv k B M e he N).toModuleIso) (by
    intro M M' f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hn : (BimoduleVertex.functor k B e).map f ≫ BalancedVertexImage.inclusion k B M' e =
        BalancedVertexImage.inclusion k B M e ≫ (forgetRight k B).map f := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      rfl
    have hF := congrArg (fun a => (BalancedTensor.tensorFunctor k B N).map a) hn
    simp only [Functor.map_comp] at hF
    exact congrArg (fun a => ModuleCat.Hom.hom a x) hF)

/-- The natural comparison gives an actual chain isomorphism on every bimodule complex. -/
public def complexIso (P : BiComplex k B) :
    ((BimoduleVertex.functor k B e ⋙ BalancedTensor.tensorFunctor k B N).mapHomologicalComplex (.up ℤ)).obj P ≅
      ((functor k B e N).mapHomologicalComplex (.up ℤ)).obj P :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (comparison k B e he N).app (P.X n))
    (fun n m _ => ((comparison k B e he N).hom.naturality (P.d n m)).symm)
end LittleFinitistic.BalancedVertexFunctor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTensorVertexBridge ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleTensorVertexBridge
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (N : Type u) [AddCommGroup N] [Module k N] [Module B N]

/-- The full B-valued tensor functor has exactly the previously constructed
vertex spaces, with scalar restriction accounted for explicitly. -/
public def equiv (e : B) (M : ModuleCat.{u} (Enveloping k B)) :
    (LeftVertexHomology.vertex k B e).obj ((BimoduleBalancedTensor.functor k B N).obj M) ≃ₗ[k]
      BalancedVertexFunctor.Space k B e N M where
  toFun x := ⟨x.val, (VertexFunctor.mem_fixed (algebraMap k B) e (LeftVertexHomology.scalar_commute k B e)
      ((BimoduleBalancedTensor.functor k B N).obj M) x.val).1 x.property⟩
  invFun x := ⟨x.val, (VertexFunctor.mem_fixed (algebraMap k B) e (LeftVertexHomology.scalar_commute k B e)
      ((BimoduleBalancedTensor.functor k B N).obj M) x.val).2 x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := Subtype.ext (BimoduleBalancedTensor.algebraMap_smul k B M N c x.val)

/-- All induced differential and module maps are retained by the comparison. -/
public def comparison (e : B) : BimoduleBalancedTensor.functor k B N ⋙
    LeftVertexHomology.vertex k B e ≅ BalancedVertexFunctor.functor k B e N :=
  NatIso.ofComponents (fun M => (equiv k B N e M).toModuleIso) (by
    intro M M' f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl)

/-- An actual chain comparison with the vertex of the full B-module tensor complex. -/
public def complexIso (e : B) (P : BiComplex k B) :
    (((LeftVertexHomology.vertex k B e).mapHomologicalComplex (.up ℤ)).obj
      (((BimoduleBalancedTensor.functor k B N).mapHomologicalComplex (.up ℤ)).obj P)) ≅
      (((BalancedVertexFunctor.functor k B e N).mapHomologicalComplex (.up ℤ)).obj P) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (comparison k B N e).app (P.X n))
    (fun n m _ => ((comparison k B N e).hom.naturality (P.d n m)).symm)
end LittleFinitistic.BimoduleTensorVertexBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.TensorArrowComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.TensorArrowComparison
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (N : Type u) [AddCommGroup N] [Module k N] [Module B N]

/-- Tensor the actual right vertex, then identify it with the vertex of the full
left B-module tensor, preserving the original balanced tensor classes. -/
public def component (e : B) (he : e*e=e) (M : ModuleCat.{u} (Enveloping k B)) :
    (BalancedTensor.tensorFunctor k B N).obj ((BimoduleVertex.functor k B e).obj M) ≅
      (LeftVertexHomology.vertex k B e).obj ((BimoduleBalancedTensor.functor k B N).obj M) :=
  (BalancedVertexImage.equiv k B M e he N).toModuleIso ≪≫
    (BimoduleTensorVertexBridge.equiv k B N e M).symm.toModuleIso

/-- The tensor/vertex comparison retains left multiplication by every original
supported arrow, and does not require the evaluation module to be flat. -/
theorem arrow_square (ei ej a : B) (hi : ei*ei=ei) (hj : ej*ej=ej) (ha : ej*a=a)
    (M : ModuleCat.{u} (Enveloping k B)) :
    (BalancedTensor.tensorFunctor k B N).map
        ((ArrowVertex.arrow k B ei ej a ha).app M) ≫ (component k B N ej hj M).hom =
      (component k B N ei hi M).hom ≫
        (LeftVertexHomology.arrow k B ei ej a ha).app ((BimoduleBalancedTensor.functor k B N).obj M) := by
  let l := ((BalancedTensor.tensorFunctor k B N).map
    ((ArrowVertex.arrow k B ei ej a ha).app M) ≫ (component k B N ej hj M).hom).hom
  let r := ((component k B N ei hi M).hom ≫
    (LeftVertexHomology.arrow k B ei ej a ha).app
      ((BimoduleBalancedTensor.functor k B N).obj M)).hom
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change l x = r x
  induction x using BalancedTensor.induction_on with
  | hz => exact l.map_zero.trans r.map_zero.symm
  | ht m n => rfl
  | ha x y hx hy =>
    exact (l.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (r.map_add x y).symm)

/-- Natural comparison for the full B-valued tensor functor. -/
public def comparison (e : B) (he : e*e=e) :
    BimoduleVertex.functor k B e ⋙ BalancedTensor.tensorFunctor k B N ≅
      BimoduleBalancedTensor.functor k B N ⋙ LeftVertexHomology.vertex k B e :=
  BalancedVertexFunctor.comparison k B e he N ≪≫
    (BimoduleTensorVertexBridge.comparison k B N e).symm

public def complexIso (e : B) (he : e*e=e) (P : BiComplex k B) :
    (((BalancedTensor.tensorFunctor k B N).mapHomologicalComplex (.up ℤ)).obj
      (((BimoduleVertex.functor k B e).mapHomologicalComplex (.up ℤ)).obj P)) ≅
    (((LeftVertexHomology.vertex k B e).mapHomologicalComplex (.up ℤ)).obj
      (((BimoduleBalancedTensor.functor k B N).mapHomologicalComplex (.up ℤ)).obj P)) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => component k B N e he (P.X n))
    (fun n m _ => ((comparison k B N e he).hom.naturality (P.d n m)).symm)

/-- The full chain comparison respects the original left multiplication arrows. -/
theorem complex_arrow_square (ei ej a : B) (hi : ei*ei=ei) (hj : ej*ej=ej) (ha : ej*a=a)
    (P : BiComplex k B) :
    ((BalancedTensor.tensorFunctor k B N).mapHomologicalComplex (.up ℤ)).map
        (ArrowVertex.arrowComplex k B ei ej a ha P) ≫ (complexIso k B N ej hj P).hom =
      (complexIso k B N ei hi P).hom ≫
        ((LeftVertexHomology.arrow k B ei ej a ha).mapHomologicalComplex (.up ℤ)).app
          (((BimoduleBalancedTensor.functor k B N).mapHomologicalComplex (.up ℤ)).obj P) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact arrow_square k B N ei ej a hi hj ha (P.X n)
end LittleFinitistic.TensorArrowComparison

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.FullTensorRectification ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.FullTensorRectification
open ExternalTensor.Section4 QuadraticEncoding
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable (D₀ D₁ D₂ : RightComplex (B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g r) 0)
variable (N : Type u) [AddCommGroup N] [Module k N] [Module (B P) N]

/-- The actual left B-module complex P tensor_B N. -/
public abbrev tensor := ((BimoduleBalancedTensor.functor k (B P) N).mapHomologicalComplex (.up ℤ)).obj
  (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)

public abbrev source (v : Fin 3) :=
  ((BalancedTensor.tensorFunctor k (B P) N).mapHomologicalComplex (.up ℤ)).obj
    (VertexHomotopyEquivalence.source P D₀ D₁ D₂ v)
public abbrev target (v : Fin 3) :=
  ((LeftVertexHomology.vertex k (B P) (ThreeVertexAlgebra.vertex (composition P) v)).mapHomologicalComplex
    (.up ℤ)).obj (tensor P D₀ D₁ D₂ f g H N)

/-- The original vertex insertion after balanced tensoring and the canonical comparison. -/
public def iota (v : Fin 3) : source P D₀ D₁ D₂ N v ⟶ target P D₀ D₁ D₂ f g H N v :=
  ((BalancedTensor.tensorFunctor k (B P) N).mapHomologicalComplex (.up ℤ)).map
    (VertexHomotopyEquivalence.iota P D₀ D₁ D₂ f g H v) ≫
  (TensorArrowComparison.complexIso k (B P) N (ThreeVertexAlgebra.vertex (composition P) v)
    ((ThreeVertexAlgebra.directedSystem (composition P)).idem v)
    (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)).hom

/-- The equivalences retain the full left B-valued tensor target and the exact original maps. -/
theorem equivalence (v : Fin 3) (lo hi : ℤ)
    (b₀ : ∀ n, n < lo ∨ hi < n → IsZero (D₀.X n))
    (b₁ : ∀ n, n < lo ∨ hi < n → IsZero (D₁.X n))
    (b₂ : ∀ n, n < lo ∨ hi < n → IsZero (D₂.X n))
    (p₀ : ∀ n, Module.Projective (B P)ᵐᵒᵖ (D₀.X n))
    (p₁ : ∀ n, Module.Projective (B P)ᵐᵒᵖ (D₁.X n))
    (p₂ : ∀ n, Module.Projective (B P)ᵐᵒᵖ (D₂.X n)) :
    ∃ E : HomotopyEquiv (source P D₀ D₁ D₂ N v) (target P D₀ D₁ D₂ f g H N v),
      E.hom = iota P D₀ D₁ D₂ f g H N v := by
  obtain ⟨j,⟨h₁⟩,⟨h₂⟩⟩ := VertexHomotopyEquivalence.homotopy_inverse P D₀ D₁ D₂ f g H
    v lo hi b₀ b₁ b₂ p₀ p₁ p₂
  let E : HomotopyEquiv (VertexHomotopyEquivalence.source P D₀ D₁ D₂ v)
      (VertexHomotopyEquivalence.target P D₀ D₁ D₂ f g H v) :=
    ⟨VertexHomotopyEquivalence.iota P D₀ D₁ D₂ f g H v,j,h₁,h₂⟩
  exact ⟨((BalancedTensor.tensorFunctor k (B P) N).mapHomotopyEquiv E).trans
    (HomotopyEquiv.ofIso (TensorArrowComparison.complexIso k (B P) N
      (ThreeVertexAlgebra.vertex (composition P) v)
      ((ThreeVertexAlgebra.directedSystem (composition P)).idem v)
      (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H))),rfl⟩

public abbrev arrow01Map (a : Fin (d+1)) :=
  ((LeftVertexHomology.arrow k (B P) (ThreeVertexAlgebra.vertex (composition P) 0)
    (ThreeVertexAlgebra.vertex (composition P) 1) (arrow01 P a)
    (CanonicalArrowCompatibility.arrow01_target P a)).mapHomologicalComplex (.up ℤ)).app
      (tensor P D₀ D₁ D₂ f g H N)
public abbrev arrow12Map (b : Fin (d+1)) :=
  ((LeftVertexHomology.arrow k (B P) (ThreeVertexAlgebra.vertex (composition P) 1)
    (ThreeVertexAlgebra.vertex (composition P) 2) (arrow12 P b)
    (CanonicalArrowCompatibility.arrow12_target P b)).mapHomologicalComplex (.up ℤ)).app
      (tensor P D₀ D₁ D₂ f g H N)

lemma original_iota0 : VertexHomotopyEquivalence.iota P D₀ D₁ D₂ f g H 0 =
    FirstVertex.iota P D₀ D₁ D₂ f g H := by rfl
lemma original_iota1 : VertexHomotopyEquivalence.iota P D₀ D₁ D₂ f g H 1 =
    SecondVertex.iota P D₀ D₁ D₂ f g H := by rfl
lemma original_iota2 : VertexHomotopyEquivalence.iota P D₀ D₁ D₂ f g H 2 =
    ThirdVertex.iota P D₀ D₁ D₂ f g H := by rfl

/-- Actual arrow compatibility on the vertex diagram of the full B-valued tensor. -/
public def compatibility01 (a : Fin (d+1)) : Homotopy
    (iota P D₀ D₁ D₂ f g H N 0 ≫ arrow01Map P D₀ D₁ D₂ f g H N a)
    (((BalancedTensor.tensorFunctor k (B P) N).mapHomologicalComplex (.up ℤ)).map (f a) ≫
      iota P D₀ D₁ D₂ f g H N 1) := by
  have h := ((BalancedTensor.tensorFunctor k (B P) N).mapHomotopy
    (CanonicalArrowCompatibility.compatibility01 P D₀ D₁ D₂ f g H a)).compRight
      (TensorArrowComparison.complexIso k (B P) N (ThreeVertexAlgebra.vertex (composition P) 1)
        ((ThreeVertexAlgebra.directedSystem (composition P)).idem 1)
        (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)).hom
  erw [Functor.map_comp_assoc _ (FirstVertex.iota P D₀ D₁ D₂ f g H)
      (CanonicalArrowCompatibility.arrow01Map P D₀ D₁ D₂ f g H a),
    Functor.map_comp_assoc _ (f a) (SecondVertex.iota P D₀ D₁ D₂ f g H)] at h
  have hs := TensorArrowComparison.complex_arrow_square k (B P) N
    (ThreeVertexAlgebra.vertex (composition P) 0) (ThreeVertexAlgebra.vertex (composition P) 1)
    (arrow01 P a) ((ThreeVertexAlgebra.directedSystem (composition P)).idem 0)
    ((ThreeVertexAlgebra.directedSystem (composition P)).idem 1)
    (CanonicalArrowCompatibility.arrow01_target P a)
    (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)
  erw [hs] at h
  dsimp only [iota]
  erw [original_iota0, original_iota1, Category.assoc]
  exact h

/-- The second arrow family retains its original maps as well. -/
public def compatibility12 (b : Fin (d+1)) : Homotopy
    (iota P D₀ D₁ D₂ f g H N 1 ≫ arrow12Map P D₀ D₁ D₂ f g H N b)
    (((BalancedTensor.tensorFunctor k (B P) N).mapHomologicalComplex (.up ℤ)).map (g b) ≫
      iota P D₀ D₁ D₂ f g H N 2) := by
  have h := ((BalancedTensor.tensorFunctor k (B P) N).mapHomotopy
    (CanonicalArrowCompatibility.compatibility12 P D₀ D₁ D₂ f g H b)).compRight
      (TensorArrowComparison.complexIso k (B P) N (ThreeVertexAlgebra.vertex (composition P) 2)
        ((ThreeVertexAlgebra.directedSystem (composition P)).idem 2)
        (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)).hom
  erw [Functor.map_comp_assoc _ (SecondVertex.iota P D₀ D₁ D₂ f g H)
      (CanonicalArrowCompatibility.arrow12Map P D₀ D₁ D₂ f g H b),
    Functor.map_comp_assoc _ (g b) (ThirdVertex.iota P D₀ D₁ D₂ f g H)] at h
  have hs := TensorArrowComparison.complex_arrow_square k (B P) N
    (ThreeVertexAlgebra.vertex (composition P) 1) (ThreeVertexAlgebra.vertex (composition P) 2)
    (arrow12 P b) ((ThreeVertexAlgebra.directedSystem (composition P)).idem 1)
    ((ThreeVertexAlgebra.directedSystem (composition P)).idem 2)
    (CanonicalArrowCompatibility.arrow12_target P b)
    (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)
  erw [hs] at h
  dsimp only [iota]
  erw [original_iota1, original_iota2, Category.assoc]
  exact h
end LittleFinitistic.FullTensorRectification

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.TensorCohomologyDiagram ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.TensorCohomologyDiagram
open ExternalTensor.Section4 QuadraticEncoding FullTensorRectification
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable (D₀ D₁ D₂ : RightComplex (B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g r) 0)
variable (N : Type u) [AddCommGroup N] [Module k N] [Module (B P) N]

/-- From cohomology of an evaluated representative to the actual vertex of
cohomology of the full B-module tensor complex. -/
public def comparison (v : Fin 3) (n : ℤ) : (source P D₀ D₁ D₂ N v).homology n ⟶
    (LeftVertexHomology.vertex k (B P) (ThreeVertexAlgebra.vertex (composition P) v)).obj
      ((tensor P D₀ D₁ D₂ f g H N).homology n) :=
  homologyMap (iota P D₀ D₁ D₂ f g H N v) n ≫
    (VertexHomology.iso (algebraMap k (B P)) (ThreeVertexAlgebra.vertex (composition P) v)
      ((ThreeVertexAlgebra.directedSystem (composition P)).idem v)
      (LeftVertexHomology.scalar_commute k (B P) _) (tensor P D₀ D₁ D₂ f g H N) n).hom

/-- The canonical cohomology comparison is invertible under the proved input hypotheses. -/
theorem comparison_isIso (v : Fin 3) (n lo hi : ℤ)
    (b₀ : ∀ n, n < lo ∨ hi < n → IsZero (D₀.X n))
    (b₁ : ∀ n, n < lo ∨ hi < n → IsZero (D₁.X n))
    (b₂ : ∀ n, n < lo ∨ hi < n → IsZero (D₂.X n))
    (p₀ : ∀ n, Module.Projective (B P)ᵐᵒᵖ (D₀.X n))
    (p₁ : ∀ n, Module.Projective (B P)ᵐᵒᵖ (D₁.X n))
    (p₂ : ∀ n, Module.Projective (B P)ᵐᵒᵖ (D₂.X n)) :
    IsIso (comparison P D₀ D₁ D₂ f g H N v n) := by
  obtain ⟨E,hE⟩ := FullTensorRectification.equivalence P D₀ D₁ D₂ f g H N
    v lo hi b₀ b₁ b₂ p₀ p₁ p₂
  have : IsIso (homologyMap (iota P D₀ D₁ D₂ f g H N v) n) := by
    rw [← hE]
    exact (E.toHomologyIso n).isIso_hom
  unfold comparison
  infer_instance

/-- The first-family cohomology square retains the full original arrow action. -/
theorem arrow01_square (a : Fin (d+1)) (n : ℤ) :
    homologyMap (((BalancedTensor.tensorFunctor k (B P) N).mapHomologicalComplex (.up ℤ)).map (f a)) n ≫
      comparison P D₀ D₁ D₂ f g H N 1 n =
    comparison P D₀ D₁ D₂ f g H N 0 n ≫
      (LeftVertexHomology.arrow k (B P) (ThreeVertexAlgebra.vertex (composition P) 0)
        (ThreeVertexAlgebra.vertex (composition P) 1) (arrow01 P a)
        (CanonicalArrowCompatibility.arrow01_target P a)).app
          ((tensor P D₀ D₁ D₂ f g H N).homology n) := by
  have h := (FullTensorRectification.compatibility01 P D₀ D₁ D₂ f g H N a).homologyMap_eq n
  erw [homologyMap_comp (iota P D₀ D₁ D₂ f g H N 0)
      (arrow01Map P D₀ D₁ D₂ f g H N a) n,
    homologyMap_comp (((BalancedTensor.tensorFunctor k (B P) N).mapHomologicalComplex (.up ℤ)).map (f a))
      (iota P D₀ D₁ D₂ f g H N 1) n] at h
  dsimp only [comparison]
  erw [← Category.assoc, ← h, Category.assoc]
  erw [LeftVertexHomology.arrow_homology]
  exact (Category.assoc _ _ _).symm

/-- The second-family cohomology square retains the full original arrow action. -/
theorem arrow12_square (b : Fin (d+1)) (n : ℤ) :
    homologyMap (((BalancedTensor.tensorFunctor k (B P) N).mapHomologicalComplex (.up ℤ)).map (g b)) n ≫
      comparison P D₀ D₁ D₂ f g H N 2 n =
    comparison P D₀ D₁ D₂ f g H N 1 n ≫
      (LeftVertexHomology.arrow k (B P) (ThreeVertexAlgebra.vertex (composition P) 1)
        (ThreeVertexAlgebra.vertex (composition P) 2) (arrow12 P b)
        (CanonicalArrowCompatibility.arrow12_target P b)).app
          ((tensor P D₀ D₁ D₂ f g H N).homology n) := by
  have h := (FullTensorRectification.compatibility12 P D₀ D₁ D₂ f g H N b).homologyMap_eq n
  erw [homologyMap_comp (iota P D₀ D₁ D₂ f g H N 1)
      (arrow12Map P D₀ D₁ D₂ f g H N b) n,
    homologyMap_comp (((BalancedTensor.tensorFunctor k (B P) N).mapHomologicalComplex (.up ℤ)).map (g b))
      (iota P D₀ D₁ D₂ f g H N 2) n] at h
  dsimp only [comparison]
  erw [← Category.assoc, ← h, Category.assoc]
  erw [LeftVertexHomology.arrow_homology]
  exact (Category.assoc _ _ _).symm
end LittleFinitistic.TensorCohomologyDiagram

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.FullTensorProperties ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.FullTensorProperties
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

/-- The tensor input's scalar structure agrees with the original bimodule's
scalar restriction through the two algebra homomorphisms. -/
public def inputEquiv (M : ModuleCat.{u} (Enveloping k B)) :
    (forgetK k B).obj M ≃ₗ[k] BimoduleBalancedTensor.Input k B M where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    change (algebraMap k (Enveloping k B) c) • (show M from x) =
      (BimoduleVertex.restriction k B (algebraMap k Bᵐᵒᵖ c)) • (show M from x)
    have h : BimoduleVertex.restriction k B (algebraMap k Bᵐᵒᵖ c) =
        algebraMap k (Enveloping k B) c := Algebra.TensorProduct.includeRight.commutes c
    rw [h]

variable (N : Type u) [AddCommGroup N] [Module k N] [Module B N]

theorem finite (M : ModuleCat.{u} (Enveloping k B))
    [FiniteDimensional k ((forgetK k B).obj M)] [FiniteDimensional k N] :
    FiniteDimensional k ((ModuleCat.restrictScalars (algebraMap k B)).obj
      ((BimoduleBalancedTensor.functor k B N).obj M)) := by
  have : FiniteDimensional k (BimoduleBalancedTensor.Input k B M) :=
    Module.Finite.of_surjective (inputEquiv k B M).toLinearMap (inputEquiv k B M).surjective
  have : FiniteDimensional k ((BalancedTensor.tensorFunctor k B N).obj ((forgetRight k B).obj M)) :=
    inferInstanceAs (FiniteDimensional k (BimoduleBalancedTensor.Tensor k B M N))
  apply Module.Finite.of_surjective (BimoduleBalancedTensor.underlyingEquiv k B N M).symm.toLinearMap
    (BimoduleBalancedTensor.underlyingEquiv k B N M).symm.surjective

theorem bounded (P : BiComplex k B) (lo hi : ℤ)
    (h : ∀ n, n < lo ∨ hi < n → IsZero (P.X n)) :
    ∀ n, n < lo ∨ hi < n → IsZero
      ((((BimoduleBalancedTensor.functor k B N).mapHomologicalComplex (.up ℤ)).obj P).X n) := by
  intro n hn
  exact (BimoduleBalancedTensor.functor k B N).map_isZero (h n hn)
end LittleFinitistic.FullTensorProperties

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedTensor ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.SelectedTensor
open SelectedFixedDiagram SelectedRectification QuadraticEncoding
variable (N : Type) [AddCommGroup N] [Module ℂ N] [Module (B P) N]

/-- Evaluate the one fixed selecting bimodule, retaining its full left action. -/
public abbrev complex := FullTensorRectification.tensor P D0 D1 D2 f g relations N
public abbrev source (v : Fin 3) := FullTensorRectification.source P D0 D1 D2 N v
public abbrev comparison (v : Fin 3) (n : ℤ) :=
  TensorCohomologyDiagram.comparison P D0 D1 D2 f g relations N v n

/-- Every cohomology comparison is invertible for the fixed selected representatives. -/
public instance comparison_isIso (v : Fin 3) (n : ℤ) : IsIso (comparison N v n) := by
  obtain ⟨l₀,h₀,b₀⟩ := UnderlyingRepresentatives.bounded P fixed.D0
  obtain ⟨l₁,h₁,b₁⟩ := UnderlyingRepresentatives.bounded P fixed.D1
  obtain ⟨l₂,h₂,b₂⟩ := UnderlyingRepresentatives.bounded P fixed.D2
  let lo := min l₀ (min l₁ l₂)
  let hi := max h₀ (max h₁ h₂)
  refine TensorCohomologyDiagram.comparison_isIso P D0 D1 D2 f g relations N v n lo hi
    (fun n hn => b₀ n ?_) (fun n hn => b₁ n ?_) (fun n hn => b₂ n ?_)
    (UnderlyingRepresentatives.projective P fixed.D0)
    (UnderlyingRepresentatives.projective P fixed.D1)
    (UnderlyingRepresentatives.projective P fixed.D2)
  all_goals dsimp [lo,hi] at hn; omega

public def comparisonIso (v : Fin 3) (n : ℤ) := asIso (comparison N v n)

/-- The actual tensor complex has bounded support. -/
theorem bounded : ∃ lo hi : ℤ, ∀ n, n < lo ∨ hi < n → IsZero ((complex N).X n) := by
  obtain ⟨lo,hi,h⟩ := SelectedRectification.verified
  exact ⟨lo-2,hi,FullTensorProperties.bounded ℂ (B P) N bimodule (lo-2) hi h.bounded⟩

/-- Every actual evaluated term is finite-dimensional. -/
theorem finite [FiniteDimensional ℂ N] (n : ℤ) :
    FiniteDimensional ℂ ((ModuleCat.restrictScalars (algebraMap ℂ (B P))).obj ((complex N).X n)) := by
  obtain ⟨lo,hi,h⟩ := SelectedRectification.verified
  have : FiniteDimensional ℂ ((ExternalTensor.Section4.forgetK ℂ (B P)).obj (bimodule.X n)) := h.finite n
  exact FullTensorProperties.finite ℂ (B P) N (bimodule.X n)
end LittleFinitistic.SelectedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexModuleAssembly ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.VertexModuleAssembly
open VertexDecomposition
universe u v w
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] {n : ℕ}
variable (D : DirectedBound.DirectedSystem k A n)
variable {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module A N]
  [IsScalarTower k A M] [IsScalarTower k A N]
variable (E : ∀ i, Space D M i ≃ₗ[k] Space D N i)

/-- Assemble specified vertex isomorphisms into a vector-space isomorphism. -/
public def assembled : M ≃ₗ[k] N :=
  (equiv D M).trans ((LinearEquiv.piCongrRight E).trans (equiv D N).symm)

lemma project_assembled (i : Fin n) (x : M) :
    project D N i (assembled D E x) = E i (project D M i x) := by
  exact congrFun ((equiv D N).apply_symm_apply
    ((LinearEquiv.piCongrRight E) (equiv D M x))) i

lemma assembled_vertex (i : Fin n) (x : Space D M i) :
    assembled D E x.val = (E i x).val := by
  apply (equiv D N).injective
  funext j
  rw [equiv_apply, project_assembled, equiv_apply]
  by_cases h : j = i
  · subst j
    rw [project_self, project_self]
  · rw [project_other D M j i h, project_other D N j i h, map_zero]

/-- The assembled map commutes with every vertex idempotent. -/
theorem vertex_smul (i : Fin n) (x : M) :
    assembled D E (D.e i • x) = D.e i • assembled D E x := by
  have h := assembled_vertex D E i (project D M i x)
  have hp := congrArg Subtype.val (project_assembled D E i x)
  exact h.trans hp.symm

/-- A supported arrow acts between its actual source and target subspaces. -/
public def arrow {i j : Fin n} (a : A) (ha : D.e j * a = a) :
    Space D M i →ₗ[k] Space D M j where
  toFun x := ⟨a • x.val, by
    change D.e j • (a • x.val) = a • x.val
    rw [← mul_smul, ha]⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' c x := Subtype.ext (smul_comm _ _ _)

/-- Vertexwise compatibility with an actual arrow gives compatibility of the
assembled map on every element of the full module. -/
theorem arrow_smul {i j : Fin n} (a : A) (hl : D.e j * a = a) (hr : a * D.e i = a)
    (hE : ∀ x : Space D M i, E j (arrow D a hl x) = arrow D a hl (E i x))
    (x : M) : assembled D E (a • x) = a • assembled D E x := by
  have hax : a • (project D M i x).val = a • x := by
    change a • (D.e i • x) = a • x
    rw [← mul_smul, hr]
  have h := assembled_vertex D E j (arrow D a hl (project D M i x))
  change assembled D E (a • (project D M i x).val) =
    (E j (arrow D a hl (project D M i x))).val at h
  rw [hax, hE] at h
  have hp := congrArg Subtype.val (project_assembled D E i x)
  change D.e i • assembled D E x = (E i (project D M i x)).val at hp
  change assembled D E (a • x) = a • (E i (project D M i x)).val at h
  rw [← hp, ← mul_smul, hr] at h
  exact h
end LittleFinitistic.VertexModuleAssembly

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.EncodingGenerators ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.EncodingGenerators
open QuadraticEncoding
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

/-- The entire first arrow space inside the encoding algebra. -/
public def first : Arrows k d →ₗ[k] B P where
  toFun x := (0,0,0,x,0,0)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

/-- The entire second arrow space inside the encoding algebra. -/
public def second : Arrows k d →ₗ[k] B P where
  toFun x := (0,0,0,0,x,0)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

lemma first_mem (S : Subalgebra k (B P)) (h : ∀ a, arrow01 P a ∈ S)
    (x : Arrows k d) : first P x ∈ S := by
  have hx := congrArg (first P) ((Pi.basisFun k (Fin (d+1))).sum_repr x)
  rw [map_sum] at hx
  rw [← hx]
  exact S.sum_mem fun a _ => by
    simpa only [map_smul, Pi.basisFun_apply, first, LinearMap.coe_mk,
      AddHom.coe_mk, arrow01, basis] using S.smul_mem (h a) (((Pi.basisFun k (Fin (d+1))).repr x) a)

lemma second_mem (S : Subalgebra k (B P)) (h : ∀ a, arrow12 P a ∈ S)
    (x : Arrows k d) : second P x ∈ S := by
  have hx := congrArg (second P) ((Pi.basisFun k (Fin (d+1))).sum_repr x)
  rw [map_sum] at hx
  rw [← hx]
  exact S.sum_mem fun a _ => by
    simpa only [map_smul, Pi.basisFun_apply, second, LinearMap.coe_mk,
      AddHom.coe_mk, arrow12, basis] using S.smul_mem (h a) (((Pi.basisFun k (Fin (d+1))).repr x) a)

lemma path_mem (S : Subalgebra k (B P))
    (h01 : ∀ a, arrow01 P a ∈ S) (h12 : ∀ a, arrow12 P a ∈ S)
    (x : Paths k d) : pathMap P x ∈ S := by
  have hx := congrArg (pathMap P)
    ((RelationBasisCoefficients.pathBasis (k := k) (d := d)).sum_repr x)
  rw [map_sum] at hx
  rw [← hx]
  apply S.sum_mem
  intro ⟨b,a⟩ _
  rw [map_smul]
  apply S.smul_mem
  simp only [RelationBasisCoefficients.pathBasis, Module.Basis.tensorProduct_apply,
    Pi.basisFun_apply]
  change pathMap P (basis b ⊗ₜ[k] basis a) ∈ S
  rw [← arrow_product]
  exact S.mul_mem (h12 b) (h01 a)

/-- Vertices and the specified finite arrow list generate the full encoding,
including the quotient length-two path component. -/
theorem eq_top (S : Subalgebra k (B P))
    (hv : ∀ i, ThreeVertexAlgebra.vertex (composition P) i ∈ S)
    (h01 : ∀ a, arrow01 P a ∈ S) (h12 : ∀ a, arrow12 P a ∈ S) : S = ⊤ := by
  apply top_unique
  intro x _
  rcases x with ⟨c0,c1,c2,v,w,z⟩
  obtain ⟨r,hr⟩ := Submodule.Quotient.mk_surjective (relationSpace P) z
  have hz : lengthTwo P z ∈ S := by
    rw [← hr]
    exact path_mem P S h01 h12 r
  have h := S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
    (S.smul_mem (hv 0) c0) (S.smul_mem (hv 1) c1)) (S.smul_mem (hv 2) c2))
    (first_mem P S h01 v)) (second_mem P S h12 w)) hz
  simpa [ThreeVertexAlgebra.vertex, ThreeVertexAlgebra.add_eq,
    ThreeVertexAlgebra.smul_eq, first, second, lengthTwo] using h
end LittleFinitistic.EncodingGenerators

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.EncodingLinearity ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.EncodingLinearity
open QuadraticEncoding
universe u v w
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module (B P) M] [Module (B P) N]
  [IsScalarTower k (B P) M] [IsScalarTower k (B P) N]

/-- Elements whose action commutes with a specified linear map form a subalgebra. -/
public def intertwining (f : M →ₗ[k] N) : Subalgebra k (B P) where
  carrier := {b | ∀ x, f (b • x) = b • f x}
  zero_mem' := by intro x; simp only [zero_smul, map_zero]
  one_mem' := by intro x; simp only [one_smul]
  add_mem' := by
    intro a b ha hb x
    simp only [add_smul, map_add]
    rw [ha x, hb x]
  mul_mem' := by
    intro a b ha hb x
    simp only [mul_smul]
    rw [ha (b • x), hb x]
  algebraMap_mem' := by intro c x; simp only [IsScalarTower.algebraMap_smul, map_smul]

/-- Full B-linearity follows from the actual three vertex and two finite arrow lists.
Length-two actions require no additional hypothesis. -/
theorem map_smul (f : M →ₗ[k] N)
    (hv : ∀ i x, f (ThreeVertexAlgebra.vertex (composition P) i • x) =
      ThreeVertexAlgebra.vertex (composition P) i • f x)
    (h01 : ∀ a x, f (arrow01 P a • x) = arrow01 P a • f x)
    (h12 : ∀ a x, f (arrow12 P a • x) = arrow12 P a • f x)
    (b : B P) (x : M) : f (b • x) = b • f x := by
  have h := EncodingGenerators.eq_top P (intertwining P f) hv h01 h12
  have hb : b ∈ intertwining P f := by rw [h]; trivial
  exact hb x

/-- The original k-linear map, upgraded without changing its values. -/
public def linearMap (f : M →ₗ[k] N)
    (hv : ∀ i x, f (ThreeVertexAlgebra.vertex (composition P) i • x) =
      ThreeVertexAlgebra.vertex (composition P) i • f x)
    (h01 : ∀ a x, f (arrow01 P a • x) = arrow01 P a • f x)
    (h12 : ∀ a x, f (arrow12 P a • x) = arrow12 P a • f x) : M →ₗ[B P] N where
  toFun := f
  map_add' := f.map_add
  map_smul' := map_smul P f hv h01 h12

/-- A vector-space isomorphism respecting the finite generating actions is a
B-module isomorphism with exactly the original forward and inverse functions. -/
public def linearEquiv (f : M ≃ₗ[k] N)
    (hv : ∀ i x, f (ThreeVertexAlgebra.vertex (composition P) i • x) =
      ThreeVertexAlgebra.vertex (composition P) i • f x)
    (h01 : ∀ a x, f (arrow01 P a • x) = arrow01 P a • f x)
    (h12 : ∀ a x, f (arrow12 P a • x) = arrow12 P a • f x) : M ≃ₗ[B P] N :=
  { linearMap P f.toLinearMap hv h01 h12, f.toEquiv with }
end LittleFinitistic.EncodingLinearity

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.EncodingModuleAssembly ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.EncodingModuleAssembly
open QuadraticEncoding VertexDecomposition VertexModuleAssembly
universe u v w
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module (B P) M] [Module (B P) N]
  [IsScalarTower k (B P) M] [IsScalarTower k (B P) N]

public abbrev system := ThreeVertexAlgebra.directedSystem (composition P)

/-- Reconstruct a full module isomorphism from the three actual vertex-space
isomorphisms and the two finite arrow families. Its underlying vector-space map
is precisely the direct-sum assembly of the supplied vertex isomorphisms. -/
public def equiv (E : ∀ i, Space (system P) M i ≃ₗ[k] Space (system P) N i)
    (h01 : ∀ a x, E 1 (arrow (system P) (i := 0) (j := 1) (arrow01 P a)
      (CanonicalArrowCompatibility.arrow01_target P a) x) =
      arrow (system P) (i := 0) (j := 1) (arrow01 P a)
        (CanonicalArrowCompatibility.arrow01_target P a) (E 0 x))
    (h12 : ∀ b x, E 2 (arrow (system P) (i := 1) (j := 2) (arrow12 P b)
      (CanonicalArrowCompatibility.arrow12_target P b) x) =
      arrow (system P) (i := 1) (j := 2) (arrow12 P b)
        (CanonicalArrowCompatibility.arrow12_target P b) (E 1 x)) : M ≃ₗ[B P] N :=
  EncodingLinearity.linearEquiv P (assembled (system P) E)
    (vertex_smul (system P) E)
    (fun a => arrow_smul (system P) E (arrow01 P a)
      (CanonicalArrowCompatibility.arrow01_target P a)
      ((ConcreteQuadraticDiagram.quadratic P).ha a) (h01 a))
    (fun b => arrow_smul (system P) E (arrow12 P b)
      (CanonicalArrowCompatibility.arrow12_target P b)
      ((ConcreteQuadraticDiagram.quadratic P).hb b) (h12 b))
end LittleFinitistic.EncodingModuleAssembly

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexCategoricalAssembly ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.VertexCategoricalAssembly
open QuadraticEncoding
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable (M N : ModuleCat.{u} (B P))
variable (E : ∀ i : Fin 3,
  (LeftVertexHomology.vertex k (B P) (ThreeVertexAlgebra.vertex (composition P) i)).obj M ≅
    (LeftVertexHomology.vertex k (B P) (ThreeVertexAlgebra.vertex (composition P) i)).obj N)

public abbrev scalar (M : ModuleCat.{u} (B P)) := (ModuleCat.restrictScalars (algebraMap k (B P))).obj M

public def vertexEquiv (i : Fin 3) :
    VertexDecomposition.Space (EncodingModuleAssembly.system P) (scalar P M) i ≃ₗ[k]
      VertexDecomposition.Space (EncodingModuleAssembly.system P) (scalar P N) i :=
  (LeftVertexHomology.spaceEquiv k (B P) (ThreeVertexAlgebra.vertex (composition P) i) M).symm.trans
    ((E i).toLinearEquiv.trans
      (LeftVertexHomology.spaceEquiv k (B P) (ThreeVertexAlgebra.vertex (composition P) i) N))

/-- Compatible categorical vertex isomorphisms determine a full B-module isomorphism.
The hypotheses are exactly the two finite arrow squares; length-two actions follow. -/
public def iso
    (h01 : ∀ a,
      (LeftVertexHomology.arrow k (B P) (ThreeVertexAlgebra.vertex (composition P) 0)
        (ThreeVertexAlgebra.vertex (composition P) 1) (arrow01 P a)
        (CanonicalArrowCompatibility.arrow01_target P a)).app M ≫ (E 1).hom =
      (E 0).hom ≫ (LeftVertexHomology.arrow k (B P) (ThreeVertexAlgebra.vertex (composition P) 0)
        (ThreeVertexAlgebra.vertex (composition P) 1) (arrow01 P a)
        (CanonicalArrowCompatibility.arrow01_target P a)).app N)
    (h12 : ∀ b,
      (LeftVertexHomology.arrow k (B P) (ThreeVertexAlgebra.vertex (composition P) 1)
        (ThreeVertexAlgebra.vertex (composition P) 2) (arrow12 P b)
        (CanonicalArrowCompatibility.arrow12_target P b)).app M ≫ (E 2).hom =
      (E 1).hom ≫ (LeftVertexHomology.arrow k (B P) (ThreeVertexAlgebra.vertex (composition P) 1)
        (ThreeVertexAlgebra.vertex (composition P) 2) (arrow12 P b)
        (CanonicalArrowCompatibility.arrow12_target P b)).app N) : M ≅ N := by
  let e := EncodingModuleAssembly.equiv P (vertexEquiv P M N E)
    (fun a x => ?_) (fun b x => ?_)
  · exact e.toModuleIso
  · apply Subtype.ext
    have hh := congrArg (fun f => ModuleCat.Hom.hom f
      ((LeftVertexHomology.spaceEquiv k (B P) (ThreeVertexAlgebra.vertex (composition P) 0) M).symm x)) (h01 a)
    have hh' := congrArg Subtype.val hh
    exact hh'
  · apply Subtype.ext
    have hh := congrArg (fun f => ModuleCat.Hom.hom f
      ((LeftVertexHomology.spaceEquiv k (B P) (ThreeVertexAlgebra.vertex (composition P) 1) M).symm x)) (h12 b)
    have hh' := congrArg Subtype.val hh
    exact hh'
end LittleFinitistic.VertexCategoricalAssembly

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedCohomologyAssembly ===
section
namespace OAI
noncomputable section
open CategoryTheory HomologicalComplex
namespace LittleFinitistic.SelectedCohomologyAssembly
open SelectedFixedDiagram SelectedRectification QuadraticEncoding
section General
variable {C : Type*} [Category C]
variable {X0 X1 M0 M1 N0 N1 : C}
lemma transfer_square (f : X0 ⟶ X1) (m : M0 ⟶ M1) (n : N0 ⟶ N1)
    (c0 : X0 ≅ M0) (c1 : X1 ≅ M1) (e0 : X0 ≅ N0) (e1 : X1 ≅ N1)
    (hc : f ≫ c1.hom = c0.hom ≫ m) (he : f ≫ e1.hom = e0.hom ≫ n) :
    m ≫ (c1.symm ≪≫ e1).hom = (c0.symm ≪≫ e0).hom ≫ n := by
  apply (cancel_epi c0.hom).1
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  calc
    c0.hom ≫ m ≫ c1.inv ≫ e1.hom = (c0.hom ≫ m) ≫ c1.inv ≫ e1.hom := by simp only [Category.assoc]
    _ = (f ≫ c1.hom) ≫ c1.inv ≫ e1.hom := by rw [← hc]
    _ = f ≫ e1.hom := by simp
    _ = e0.hom ≫ n := he
    _ = c0.hom ≫ (c0.inv ≫ e0.hom) ≫ n := by simp
end General

variable (N : Type) [AddCommGroup N] [Module ℂ N] [Module (B P) N]
variable (n : ℤ) (R : ModuleCat (B P))
variable (E : ∀ v : Fin 3, (SelectedTensor.source N v).homology n ≅
  (LeftVertexHomology.vertex ℂ (B P) (ThreeVertexAlgebra.vertex (composition P) v)).obj R)

/-- Convert an identified evaluated-representative cohomology diagram into the
full cohomology B-module of the one fixed selecting tensor. Only the reference
diagram identification is an input; the tensor vertex comparisons are proved. -/
public def iso
    (h01 : ∀ a,
      homologyMap (((BalancedTensor.tensorFunctor ℂ (B P) N).mapHomologicalComplex (.up ℤ)).map (f a)) n ≫
        (E 1).hom = (E 0).hom ≫
        (LeftVertexHomology.arrow ℂ (B P) (ThreeVertexAlgebra.vertex (composition P) 0)
          (ThreeVertexAlgebra.vertex (composition P) 1) (arrow01 P a)
          (CanonicalArrowCompatibility.arrow01_target P a)).app R)
    (h12 : ∀ b,
      homologyMap (((BalancedTensor.tensorFunctor ℂ (B P) N).mapHomologicalComplex (.up ℤ)).map (g b)) n ≫
        (E 2).hom = (E 1).hom ≫
        (LeftVertexHomology.arrow ℂ (B P) (ThreeVertexAlgebra.vertex (composition P) 1)
          (ThreeVertexAlgebra.vertex (composition P) 2) (arrow12 P b)
          (CanonicalArrowCompatibility.arrow12_target P b)).app R) :
    (SelectedTensor.complex N).homology n ≅ R :=
  VertexCategoricalAssembly.iso P _ R
    (fun v => (SelectedTensor.comparisonIso N v n).symm ≪≫ E v)
    (fun a => transfer_square _ _ _ (SelectedTensor.comparisonIso N 0 n)
      (SelectedTensor.comparisonIso N 1 n) (E 0) (E 1)
      (TensorCohomologyDiagram.arrow01_square P D0 D1 D2 f g relations N a n) (h01 a))
    (fun b => transfer_square _ _ _ (SelectedTensor.comparisonIso N 1 n)
      (SelectedTensor.comparisonIso N 2 n) (E 1) (E 2)
      (TensorCohomologyDiagram.arrow12_square P D0 D1 D2 f g relations N b n) (h12 b))
end LittleFinitistic.SelectedCohomologyAssembly

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.EvaluationVertexDiagram ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.EvaluationVertexDiagram
open QuadraticEncoding
universe u
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type u} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

public abbrev module := ModuleCat.of (B P) X.Evaluation

/-- The vertex of the actual evaluation module is exactly the original vector space. -/
public def equiv (i : Fin 3) :
    (LeftVertexHomology.vertex k (B P) (ThreeVertexAlgebra.vertex (composition P) i)).obj (module X) ≃ₗ[k] Y where
  toFun z := X.projection i z.val
  invFun y := ⟨X.inclusion i y, by
    erw [VertexFunctor.mem_fixed, X.vertex_smul, X.projection_inclusion]⟩
  left_inv z := by
    apply Subtype.ext
    have hz := (VertexFunctor.mem_fixed _ _ _ _ z.val).1 z.property
    exact (X.vertex_smul i (show X.Evaluation from z.val)).symm.trans hz
  right_inv y := X.projection_inclusion i y
  map_add' x y := (X.projection i).map_add x.val y.val
  map_smul' c z := by
    change X.projection i (algebraMap k (B P) c • z.val) = c • X.projection i z.val
    calc
      X.projection i (algebraMap k (B P) c • (show X.Evaluation from z.val)) =
          X.projection i (c • (show X.Evaluation from z.val)) :=
        congrArg (X.projection i) (IsScalarTower.algebraMap_smul (B P) c (show X.Evaluation from z.val))
      _ = c • X.projection i z.val := (X.projection i).map_smul c (show X.Evaluation from z.val)

public def vertexIso (i : Fin 3) := (equiv X i).toModuleIso

public def action (a : Fin (d+1)) : ModuleCat.of k Y ⟶ ModuleCat.of k Y :=
  ModuleCat.ofHom (Fin.cases (motive := fun _ => Module.End k Y) (1 : Module.End k Y) X.generator a)

/-- The first arrow family acts by the given representation, including the identity arrow. -/
theorem arrow01_square (a : Fin (d+1))
    (ha : ThreeVertexAlgebra.vertex (composition P) 1 * arrow01 P a = arrow01 P a) :
    (LeftVertexHomology.arrow k (B P) (ThreeVertexAlgebra.vertex (composition P) 0)
      (ThreeVertexAlgebra.vertex (composition P) 1) (arrow01 P a) ha).app (module X) ≫
      (vertexIso X 1).hom = (vertexIso X 0).hom ≫ action X a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change X.projection 1 (arrow01 P a • z.val) =
    (Fin.cases (motive := fun _ => Module.End k Y) (1 : Module.End k Y) X.generator a) (X.projection 0 z.val)
  exact congrArg (X.projection 1) (X.arrow01_smul a (show X.Evaluation from z.val))

/-- The second arrow family has the same specified representation action. -/
theorem arrow12_square (b : Fin (d+1))
    (hb : ThreeVertexAlgebra.vertex (composition P) 2 * arrow12 P b = arrow12 P b) :
    (LeftVertexHomology.arrow k (B P) (ThreeVertexAlgebra.vertex (composition P) 1)
      (ThreeVertexAlgebra.vertex (composition P) 2) (arrow12 P b) hb).app (module X) ≫
      (vertexIso X 2).hom = (vertexIso X 1).hom ≫ action X b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change X.projection 2 (arrow12 P b • z.val) =
    (Fin.cases (motive := fun _ => Module.End k Y) (1 : Module.End k Y) X.generator b) (X.projection 1 z.val)
  exact congrArg (X.projection 2) (X.arrow12_smul b (show X.Evaluation from z.val))
end LittleFinitistic.EvaluationVertexDiagram

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedReferenceCohomology ===
section
namespace OAI
noncomputable section
open CategoryTheory HomologicalComplex
namespace LittleFinitistic.SelectedReferenceCohomology
open SelectedFixedDiagram SelectedRectification QuadraticEncoding

private lemma transfer_to_vertices {C : Type*} [Category C]
    {A₀ A₁ B₀ B₁ Y₀ Y₁ : C} (f : A₀ ⟶ A₁) (g : B₀ ⟶ B₁) (h : Y₀ ⟶ Y₁)
    (e₀ : A₀ ≅ Y₀) (e₁ : A₁ ≅ Y₁) (v₀ : B₀ ≅ Y₀) (v₁ : B₁ ≅ Y₁)
    (hf : f ≫ e₁.hom = e₀.hom ≫ h) (hg : g ≫ v₁.hom = v₀.hom ≫ h) :
    f ≫ (e₁ ≪≫ v₁.symm).hom = (e₀ ≪≫ v₀.symm).hom ≫ g := by
  apply (cancel_mono v₁.hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [hg, Iso.inv_hom_id_assoc]
  exact hf

variable (N : Type) [AddCommGroup N] [Module ℂ N] [Module (B P) N]
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] (X : Representation P Y)
variable (n : ℤ) (E : ∀ v : Fin 3,
  (SelectedTensor.source N v).homology n ≅ ModuleCat.of ℂ Y)

/-- Identify the full tensor cohomology with the actual evaluation module from
three coordinate models and their generator actions. -/
public def iso
    (h01 : ∀ a,
      homologyMap (((BalancedTensor.tensorFunctor ℂ (B P) N).mapHomologicalComplex (.up ℤ)).map (f a)) n ≫
        (E 1).hom = (E 0).hom ≫ EvaluationVertexDiagram.action X a)
    (h12 : ∀ b,
      homologyMap (((BalancedTensor.tensorFunctor ℂ (B P) N).mapHomologicalComplex (.up ℤ)).map (g b)) n ≫
        (E 2).hom = (E 1).hom ≫ EvaluationVertexDiagram.action X b) :
    (SelectedTensor.complex N).homology n ≅ EvaluationVertexDiagram.module X := by
  apply SelectedCohomologyAssembly.iso N n (EvaluationVertexDiagram.module X)
    (fun v => E v ≪≫ (EvaluationVertexDiagram.vertexIso X v).symm)
  · intro a
    exact transfer_to_vertices _ _ _ (E 0) (E 1)
      (EvaluationVertexDiagram.vertexIso X 0) (EvaluationVertexDiagram.vertexIso X 1)
      (h01 a) (EvaluationVertexDiagram.arrow01_square X a (CanonicalArrowCompatibility.arrow01_target P a))
  · intro b
    exact transfer_to_vertices _ _ _ (E 1) (E 2)
      (EvaluationVertexDiagram.vertexIso X 1) (EvaluationVertexDiagram.vertexIso X 2)
      (h12 b) (EvaluationVertexDiagram.arrow12_square X b (CanonicalArrowCompatibility.arrow12_target P b))
end LittleFinitistic.SelectedReferenceCohomology

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedCohomologyVanishing ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedCohomologyVanishing
open QuadraticEncoding
section General
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

/-- The three actual vertex functors jointly detect a zero module. -/
theorem module_isZero (M : ModuleCat.{u} (B P))
    (h : ∀ i : Fin 3, IsZero
      ((LeftVertexHomology.vertex k (B P) (ThreeVertexAlgebra.vertex (composition P) i)).obj M)) :
    IsZero M := by
  let M' := (ModuleCat.restrictScalars (algebraMap k (B P))).obj M
  have (i : Fin 3) : Subsingleton
      (VertexDecomposition.Space (EncodingModuleAssembly.system P) M' i) := by
    let := ModuleCat.subsingleton_of_isZero (h i)
    exact (LeftVertexHomology.spaceEquiv k (B P) (ThreeVertexAlgebra.vertex (composition P) i) M).symm.injective.subsingleton
  have : Subsingleton M' := (VertexDecomposition.equiv (EncodingModuleAssembly.system P) M').injective.subsingleton
  have : Subsingleton M := inferInstanceAs (Subsingleton M')
  exact ModuleCat.isZero_of_subsingleton M
end General

open SelectedFixedDiagram
variable (N : Type) [AddCommGroup N] [Module ℂ N] [Module (B P) N]

/-- Vanishing on all three evaluated representatives gives actual cohomology
vanishing of the fixed selecting tensor as a B-module. -/
theorem cohomology_isZero (n : ℤ)
    (h : ∀ v : Fin 3, IsZero ((SelectedTensor.source N v).homology n)) :
    IsZero ((SelectedTensor.complex N).homology n) := by
  apply module_isZero P
  intro v
  exact (SelectedTensor.comparisonIso N v n).isZero_iff.mp (h v)
end LittleFinitistic.SelectedCohomologyVanishing

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.TwoDegreeExtVanishing ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Abelian
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
local instance {C : Type omaU} [CategoryTheory.Category.{omaV} C] [CategoryTheory.Abelian C] : HasExt.{max omaU omaV} C := HasExt.standard C
namespace LittleFinitistic.TwoDegreeFormality
open QuadraticEncoding
universe u v
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

lemma pd_lt_three (X : ModuleCat.{max u v} (B P)) : HasProjectiveDimensionLT X 3 := by
  have h : projectiveDimension X ≤ (2 : ℕ) :=
    le_trans (le_iSup (fun N : ModuleCat.{max u v} (B P) => projectiveDimension N) X)
      (globalDimension_le_two P).1
  exact (projectiveDimension_le_iff X 2).mp h

/-- Actual higher Ext vanishing from the proved global-dimension bound for B. -/
theorem ext_eq_zero (X Y : ModuleCat.{max u v} (B P)) (n : ℕ) (hn : 3 ≤ n)
    (x : Ext X Y n) : x = 0 := by
  have := pd_lt_three P X
  exact x.eq_zero_of_hasProjectiveDimensionLT 3 hn

/-- In particular every possible degree-four connecting morphism is zero. -/
theorem shifted_hom_eq_zero (X Y : ModuleCat.{max u v} (B P)) (n : ℕ) (hn : 3 ≤ n)
    (f : (DerivedCategory.singleFunctor _ 0).obj X ⟶
      ((DerivedCategory.singleFunctor _ 0).obj Y)⟦(n : ℤ)⟧) : f = 0 := by
  let x : Ext X Y n := Ext.homEquiv.symm f
  have h := ext_eq_zero P X Y n hn x
  have h' := congrArg (fun x : Ext X Y n => x.hom) h
  simpa only [x,Equiv.apply_symm_apply,Ext.zero_hom] using h'
end LittleFinitistic.TwoDegreeFormality

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.DerivedTruncationCohomology ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace LittleFinitistic.DerivedTruncation
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
open DerivedCategory

public abbrev t := (DerivedCategory.TStructure.t : CategoryTheory.Triangulated.TStructure (DerivedCategory C))
public abbrev lower (X : DerivedCategory C) := (t.truncLT 0).obj X
public abbrev upper (X : DerivedCategory C) := (t.truncGE 0).obj X
public abbrev inclusion (X : DerivedCategory C) := (t.truncLTι 0).app X
public abbrev projection (X : DerivedCategory C) := (t.truncGEπ 0).app X
public abbrev triangle (X : DerivedCategory C) := (t.triangleLTGE 0).obj X
public instance lower_isLE_minus_one (X : DerivedCategory C) : (lower X).IsLE (-1) :=
  t.isLE_truncLT_obj X 0 (-1) (by omega)
lemma distinguished (X : DerivedCategory C) : triangle X ∈ distTriang _ :=
  t.triangleLTGE_distinguished 0 X

lemma lower_homology_isIso (X : DerivedCategory C) (n : ℤ) (hn : n < 0) :
    IsIso ((homologyFunctor C n).map (inclusion X)) := by
  have h₀ := DerivedCategory.isZero_of_isGE (upper X) 0 n hn
  have h₁ := DerivedCategory.isZero_of_isGE (upper X) 0 (n-1) (by omega)
  have : Mono ((homologyFunctor C n).map (inclusion X)) :=
    (HomologySequence.exact₁ (triangle X) (distinguished X) (n-1) n (by omega)).mono_g
      (h₁.eq_of_src _ _)
  have : Epi ((homologyFunctor C n).map (inclusion X)) :=
    (HomologySequence.exact₂ (triangle X) (distinguished X) n).epi_f (h₀.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

lemma upper_homology_isIso (X : DerivedCategory C) (n : ℤ) (hn : 0 ≤ n) :
    IsIso ((homologyFunctor C n).map (projection X)) := by
  have h₀ := DerivedCategory.isZero_of_isLE (lower X) (-1) n (by omega)
  have h₁ := DerivedCategory.isZero_of_isLE (lower X) (-1) (n+1) (by omega)
  have : Mono ((homologyFunctor C n).map (projection X)) :=
    (HomologySequence.exact₂ (triangle X) (distinguished X) n).mono_g (h₀.eq_of_src _ _)
  have : Epi ((homologyFunctor C n).map (projection X)) :=
    (HomologySequence.exact₃ (triangle X) (distinguished X) n (n+1) rfl).epi_f
      (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

public def lowerHomologyIso (X : DerivedCategory C) (n : ℤ) (hn : n < 0) :
    (homologyFunctor C n).obj (lower X) ≅ (homologyFunctor C n).obj X := by
  haveI := lower_homology_isIso X n hn
  exact asIso ((homologyFunctor C n).map (inclusion X))

public def upperHomologyIso (X : DerivedCategory C) (n : ℤ) (hn : 0 ≤ n) :
    (homologyFunctor C n).obj X ≅ (homologyFunctor C n).obj (upper X) := by
  haveI := upper_homology_isIso X n hn
  exact asIso ((homologyFunctor C n).map (projection X))

/-- The exact cohomological support hypothesis in Section 4. -/
public def TwoDegrees (X : DerivedCategory C) : Prop :=
  ∀ n : ℤ, n ≠ 0 → n ≠ -3 → IsZero ((homologyFunctor C n).obj X)

lemma isLE_zero (X : DerivedCategory C) (hX : TwoDegrees X) : X.IsLE 0 := by
  rw [DerivedCategory.isLE_iff]
  intro n hn
  exact hX n (by omega) (by omega)
lemma isGE_neg_three (X : DerivedCategory C) (hX : TwoDegrees X) : X.IsGE (-3) := by
  rw [DerivedCategory.isGE_iff]
  intro n hn
  exact hX n (by omega) (by omega)
lemma lower_isGE (X : DerivedCategory C) (hX : TwoDegrees X) : (lower X).IsGE (-3) := by
  have := isGE_neg_three X hX
  infer_instance
lemma lower_isLE (X : DerivedCategory C) (hX : TwoDegrees X) : (lower X).IsLE (-3) := by
  rw [DerivedCategory.isLE_iff]
  intro n hn
  by_cases hn₀ : n < 0
  · exact (lowerHomologyIso X n hn₀).isZero_iff.mpr (hX n (by omega) (by omega))
  · exact DerivedCategory.isZero_of_isLE (lower X) (-1) n (by omega)
lemma upper_isLE (X : DerivedCategory C) (hX : TwoDegrees X) : (upper X).IsLE 0 := by
  have := isLE_zero X hX
  infer_instance

/-- An object concentrated in one degree is the stalk of its actual cohomology. -/
public def singleIso (X : DerivedCategory C) (n : ℤ) [X.IsGE n] [X.IsLE n] :
    X ≅ (singleFunctor C n).obj ((homologyFunctor C n).obj X) := Classical.choice (by
  obtain ⟨Y,⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X n
  let h : (homologyFunctor C n).obj X ≅ Y :=
    (homologyFunctor C n).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso C n).app Y
  exact ⟨e ≪≫ (singleFunctor C n).mapIso h.symm⟩)
end LittleFinitistic.DerivedTruncation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SingleDegreeNaturality ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.DerivedTruncation
open DerivedCategory
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable (n : ℤ)

lemma single_homology_injective {A B : C}
    (f g : (singleFunctor C n).obj A ⟶ (singleFunctor C n).obj B)
    (h : (homologyFunctor C n).map f = (homologyFunctor C n).map g) : f = g := by
  obtain ⟨a,rfl⟩ := (singleFunctor C n).map_surjective f
  obtain ⟨b,rfl⟩ := (singleFunctor C n).map_surjective g
  congr 1
  let e := singleFunctorCompHomologyFunctorIso C n
  apply (cancel_epi (e.app A).hom).mp
  have ha : (homologyFunctor C n).map ((singleFunctor C n).map a) ≫ (e.app B).hom =
      (e.app A).hom ≫ a := e.hom.naturality a
  have hb : (homologyFunctor C n).map ((singleFunctor C n).map b) ≫ (e.app B).hom =
      (e.app A).hom ≫ b := e.hom.naturality b
  rw [← ha,← hb,h]

lemma homology_injective {X Y : DerivedCategory C}
    [X.IsGE n] [X.IsLE n] [Y.IsGE n] [Y.IsLE n]
    (f g : X ⟶ Y) (h : (homologyFunctor C n).map f = (homologyFunctor C n).map g) : f = g := by
  apply (cancel_epi (singleIso X n).inv).mp
  apply (cancel_mono (singleIso Y n).hom).mp
  apply single_homology_injective n
  simp only [Functor.map_comp,h]

variable (X : DerivedCategory C) [X.IsGE n] [X.IsLE n]

public def cohomologyAutomorphism : (homologyFunctor C n).obj X ≅ (homologyFunctor C n).obj X :=
  (homologyFunctor C n).mapIso (singleIso X n) ≪≫
    (singleFunctorCompHomologyFunctorIso C n).app ((homologyFunctor C n).obj X)

/-- Normalize a single-degree identification to induce the identity on its actual cohomology. -/
public def canonicalIso : X ≅ (singleFunctor C n).obj ((homologyFunctor C n).obj X) :=
  singleIso X n ≪≫ (singleFunctor C n).mapIso (cohomologyAutomorphism n X).symm

lemma canonicalIso_homology :
    (homologyFunctor C n).map (canonicalIso n X).hom ≫
      ((singleFunctorCompHomologyFunctorIso C n).app ((homologyFunctor C n).obj X)).hom = 𝟙 _ := by
  let e := singleFunctorCompHomologyFunctorIso C n
  have hn : (homologyFunctor C n).map ((singleFunctor C n).map (cohomologyAutomorphism n X).inv) ≫
      ((singleFunctorCompHomologyFunctorIso C n).app ((homologyFunctor C n).obj X)).hom =
    ((singleFunctorCompHomologyFunctorIso C n).app ((homologyFunctor C n).obj X)).hom ≫
      (cohomologyAutomorphism n X).inv := e.hom.naturality _
  dsimp only [canonicalIso,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom]
  rw [Functor.map_comp,Category.assoc,hn]
  rw [← Category.assoc]
  change (cohomologyAutomorphism n X).hom ≫ (cohomologyAutomorphism n X).inv = 𝟙 _
  exact Iso.hom_inv_id _

variable {X} {Y : DerivedCategory C} [Y.IsGE n] [Y.IsLE n]

/-- The normalized single-degree identification commutes with every derived morphism. -/
theorem canonicalIso_naturality (f : X ⟶ Y) :
    f ≫ (canonicalIso n Y).hom =
      (canonicalIso n X).hom ≫ (singleFunctor C n).map ((homologyFunctor C n).map f) := by
  apply homology_injective n
  apply (cancel_mono
    ((singleFunctorCompHomologyFunctorIso C n).app ((homologyFunctor C n).obj Y)).hom).mp
  simp only [Functor.map_comp,Category.assoc,canonicalIso_homology,Category.comp_id]
  have hn : (homologyFunctor C n).map ((singleFunctor C n).map ((homologyFunctor C n).map f)) ≫
      ((singleFunctorCompHomologyFunctorIso C n).app ((homologyFunctor C n).obj Y)).hom =
    ((singleFunctorCompHomologyFunctorIso C n).app ((homologyFunctor C n).obj X)).hom ≫
      (homologyFunctor C n).map f :=
    (singleFunctorCompHomologyFunctorIso C n).hom.naturality _
  rw [hn,← Category.assoc,canonicalIso_homology,Category.id_comp]
end LittleFinitistic.DerivedTruncation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.TwoDegreeSplitting ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
local instance {C : Type omaU} [CategoryTheory.Category.{omaV} C] [CategoryTheory.Abelian C] : HasExt.{max omaU omaV} C := HasExt.standard C
namespace LittleFinitistic.TwoDegreeFormality
open QuadraticEncoding DerivedTruncation DerivedCategory
universe u v
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
public abbrev C := ModuleCat.{max u v} (B P)
public abbrev D := DerivedCategory (C.{u,v} P)
public abbrev H (n : ℤ) (X : D.{u,v} P) := (homologyFunctor (C P) n).obj X
public abbrev stalk (M : C.{u,v} P) := (singleFunctor (C P) 0).obj M
variable (X : D.{u,v} P) (hX : TwoDegrees X)

public def upperIso : upper X ≅ stalk P (H P 0 X) := by
  haveI := upper_isLE X hX
  exact canonicalIso 0 (upper X) ≪≫ (singleFunctor (C P) 0).mapIso
    (upperHomologyIso X 0 (by omega)).symm

public def lowerIso : lower X ≅ (stalk P (H P (-3) X))⟦(3 : ℤ)⟧ := by
  haveI := lower_isLE X hX
  haveI := lower_isGE X hX
  exact canonicalIso (-3) (lower X) ≪≫
    (singleFunctor (C P) (-3)).mapIso (lowerHomologyIso X (-3) (by omega)) ≪≫
      ((singleFunctors (C P)).shiftIso 3 (-3) 0 (by omega)).symm.app (H P (-3) X)

public def lowerShiftIso : (lower X)⟦(1 : ℤ)⟧ ≅ (stalk P (H P (-3) X))⟦(4 : ℤ)⟧ :=
  (shiftFunctor (D P) (1 : ℤ)).mapIso (lowerIso P X hX) ≪≫
    (shiftFunctorAdd (D P) (3 : ℤ) (1 : ℤ)).symm.app (stalk P (H P (-3) X))

include hX in
/-- The connecting map of the actual truncation triangle vanishes by Ext^4=0. -/
theorem connecting_eq_zero : (triangle X).mor₃ = 0 := by
  have hz := shifted_hom_eq_zero P (H P 0 X) (H P (-3) X) 4 (by omega)
    ((upperIso P X hX).inv ≫ (triangle X).mor₃ ≫ (lowerShiftIso P X hX).hom)
  apply (cancel_epi (upperIso P X hX).inv).mp
  apply (cancel_mono (lowerShiftIso P X hX).hom).mp
  erw [Category.assoc, comp_zero, zero_comp]
  exact hz

/-- A splitting of the actual truncation triangle, retaining its inclusion and projection. -/
public structure TruncationSplit where
  iso : X ≅ lower X ⊞ upper X
  inclusion : DerivedTruncation.inclusion X ≫ iso.hom = biprod.inl
  projection : DerivedTruncation.projection X = iso.hom ≫ biprod.snd

public def truncationSplit : TruncationSplit P X := Classical.choice (by
  obtain ⟨e,hi,hp⟩ := exists_iso_binaryBiproduct_of_distTriang
    (triangle X) (distinguished X) (connecting_eq_zero P X hX)
  exact ⟨⟨e,hi,hp⟩⟩)

/-- Actual B-linear two-degree formality, with the manuscript's shift by three. -/
public def splitIso : X ≅ stalk P (H P 0 X) ⊞ (stalk P (H P (-3) X))⟦(3 : ℤ)⟧ :=
  (truncationSplit P X hX).iso ≪≫ biprod.mapIso (lowerIso P X hX) (upperIso P X hX) ≪≫
    biprod.braiding _ _
end LittleFinitistic.TwoDegreeFormality

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.TruncationSplitNaturality ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
local instance {C : Type omaU} [CategoryTheory.Category.{omaV} C] [CategoryTheory.Abelian C] : HasExt.{max omaU omaV} C := HasExt.standard C
namespace LittleFinitistic.TwoDegreeFormality
open QuadraticEncoding DerivedTruncation DerivedCategory
universe u v
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable (X Y : D.{u,v} P) (hX : TwoDegrees X) (hY : TwoDegrees Y)

include hX hY in
/-- Ext^3 kills the only possible off-diagonal ambiguity in a truncation splitting. -/
theorem upper_to_lower_eq_zero (f : upper X ⟶ lower Y) : f = 0 := by
  have hz := shifted_hom_eq_zero P (H P 0 X) (H P (-3) Y) 3 (by omega)
    ((upperIso P X hX).inv ≫ f ≫ (lowerIso P Y hY).hom)
  apply (cancel_epi (upperIso P X hX).inv).mp
  apply (cancel_mono (lowerIso P Y hY).hom).mp
  simpa only [Category.assoc,zero_comp,comp_zero] using hz

include hX hY in
lemma truncation_split_square (sX : TruncationSplit P X) (sY : TruncationSplit P Y) (f : X ⟶ Y) :
    f ≫ sY.iso.hom = sX.iso.hom ≫ biprod.map
      ((DerivedTruncation.t.truncLT 0).map f) ((DerivedTruncation.t.truncGE 0).map f) := by
  have hix : biprod.inl ≫ sX.iso.inv = DerivedTruncation.inclusion X := by
    rw [← sX.inclusion,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hnat : (DerivedTruncation.t.truncLT 0).map f ≫ DerivedTruncation.inclusion Y =
      DerivedTruncation.inclusion X ≫ f := (DerivedTruncation.t.truncLTι 0).naturality f
  have hpnat : f ≫ DerivedTruncation.projection Y =
      DerivedTruncation.projection X ≫ (DerivedTruncation.t.truncGE 0).map f :=
    (DerivedTruncation.t.truncGEπ 0).naturality f
  have hxy : DerivedTruncation.inclusion X ≫ f ≫ sY.iso.hom =
      (DerivedTruncation.t.truncLT 0).map f ≫ biprod.inl := by
    rw [← Category.assoc,← hnat,Category.assoc,sY.inclusion]
  apply (cancel_epi sX.iso.inv).mp
  simp only [Iso.inv_hom_id_assoc]
  apply biprod.hom_ext
  · apply biprod.hom_ext'
    · simp only [← Category.assoc,hix]
      simpa only [Category.assoc,biprod.map_fst,biprod.inl_fst_assoc,biprod.inl_fst,Category.comp_id]
        using congrArg (fun a => a ≫ biprod.fst) hxy
    · simp only [Category.assoc,biprod.map_fst,biprod.inr_fst_assoc,zero_comp]
      exact upper_to_lower_eq_zero P X Y hX hY _
  · simp only [Category.assoc,biprod.map_snd]
    rw [← sY.projection,hpnat,sX.projection]
    simp only [Category.assoc,Iso.inv_hom_id_assoc]

/-- The chosen actual splitting commutes with every morphism of two-degree objects. -/
theorem truncationSplit_naturality (f : X ⟶ Y) :
    f ≫ (truncationSplit P Y hY).iso.hom = (truncationSplit P X hX).iso.hom ≫ biprod.map
      ((DerivedTruncation.t.truncLT 0).map f) ((DerivedTruncation.t.truncGE 0).map f) :=
  truncation_split_square P X Y hX hY (truncationSplit P X hX) (truncationSplit P Y hY) f
end LittleFinitistic.TwoDegreeFormality

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.TruncationStalkNaturality ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
local instance {C : Type omaU} [CategoryTheory.Category.{omaV} C] [CategoryTheory.Abelian C] : HasExt.{max omaU omaV} C := HasExt.standard C
namespace LittleFinitistic.TwoDegreeFormality
open QuadraticEncoding DerivedTruncation DerivedCategory
universe u v
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable (X Y : D.{u,v} P) (hX : TwoDegrees X) (hY : TwoDegrees Y) (f : X ⟶ Y)

lemma upperIso_naturality :
    (DerivedTruncation.t.truncGE 0).map f ≫ (upperIso P Y hY).hom =
      (upperIso P X hX).hom ≫ (singleFunctor (C P) 0).map ((homologyFunctor (C P) 0).map f) := by
  have := upper_isLE X hX
  have := upper_isLE Y hY
  let px := upperHomologyIso X 0 (by omega)
  let py := upperHomologyIso Y 0 (by omega)
  have hp : (homologyFunctor (C P) 0).map f ≫ py.hom =
      px.hom ≫ (homologyFunctor (C P) 0).map ((DerivedTruncation.t.truncGE 0).map f) := by
    have h₀ : f ≫ DerivedTruncation.projection Y = DerivedTruncation.projection X ≫
        (DerivedTruncation.t.truncGE 0).map f := (DerivedTruncation.t.truncGEπ 0).naturality f
    have h := congrArg (homologyFunctor (C P) 0).map h₀
    dsimp only [px,py,upperHomologyIso,asIso]
    simpa only [Functor.map_comp] using h
  have hn : (homologyFunctor (C P) 0).map ((DerivedTruncation.t.truncGE 0).map f) ≫ py.inv =
      px.inv ≫ (homologyFunctor (C P) 0).map f := by
    apply (cancel_epi px.hom).mp
    rw [← Category.assoc,← hp,Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]
  have hs := congrArg (singleFunctor (C P) 0).map hn
  simp only [Functor.map_comp] at hs
  exact DiagramEvaluationSquares.compose _ _ _
    (canonicalIso 0 (upper X)) (canonicalIso 0 (upper Y))
    ((singleFunctor (C P) 0).mapIso px.symm) ((singleFunctor (C P) 0).mapIso py.symm)
    (canonicalIso_naturality 0 _) hs

lemma lowerIso_naturality :
    (DerivedTruncation.t.truncLT 0).map f ≫ (lowerIso P Y hY).hom =
      (lowerIso P X hX).hom ≫
        ((singleFunctor (C P) 0).map ((homologyFunctor (C P) (-3)).map f))⟦(3 : ℤ)⟧' := by
  have := lower_isLE X hX
  have := lower_isGE X hX
  have := lower_isLE Y hY
  have := lower_isGE Y hY
  let ix := lowerHomologyIso X (-3) (by omega)
  let iy := lowerHomologyIso Y (-3) (by omega)
  have hn : (homologyFunctor (C P) (-3)).map ((DerivedTruncation.t.truncLT 0).map f) ≫ iy.hom =
      ix.hom ≫ (homologyFunctor (C P) (-3)).map f := by
    have h₀ : (DerivedTruncation.t.truncLT 0).map f ≫ DerivedTruncation.inclusion Y =
        DerivedTruncation.inclusion X ≫ f := (DerivedTruncation.t.truncLTι 0).naturality f
    have h := congrArg (homologyFunctor (C P) (-3)).map h₀
    dsimp only [ix,iy,lowerHomologyIso,asIso]
    simpa only [Functor.map_comp] using h
  have hs := congrArg (singleFunctor (C P) (-3)).map hn
  simp only [Functor.map_comp] at hs
  let sh := ((singleFunctors (C P)).shiftIso 3 (-3) 0 (by omega)).symm
  have ht : (singleFunctor (C P) (-3)).map ((homologyFunctor (C P) (-3)).map f) ≫
      (sh.app (H P (-3) Y)).hom = (sh.app (H P (-3) X)).hom ≫
        ((singleFunctor (C P) 0).map ((homologyFunctor (C P) (-3)).map f))⟦(3 : ℤ)⟧' :=
    sh.hom.naturality _
  have hm := DiagramEvaluationSquares.compose _ _ _
    (canonicalIso (-3) (lower X)) (canonicalIso (-3) (lower Y))
    ((singleFunctor (C P) (-3)).mapIso ix) ((singleFunctor (C P) (-3)).mapIso iy)
    (canonicalIso_naturality (-3) ((DerivedTruncation.t.truncLT 0).map f)) hs
  have hh := DiagramEvaluationSquares.compose _ _ _
    (canonicalIso (-3) (lower X) ≪≫ (singleFunctor (C P) (-3)).mapIso ix)
    (canonicalIso (-3) (lower Y) ≪≫ (singleFunctor (C P) (-3)).mapIso iy)
    (sh.app (H P (-3) X)) (sh.app (H P (-3) Y)) hm ht
  dsimp only [Iso.trans] at hh
  dsimp only [lowerIso,Iso.trans]
  simpa only [ix,iy,sh,Category.assoc] using hh
end LittleFinitistic.TwoDegreeFormality

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.TwoDegreeFormalityNaturality ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
local instance {C : Type omaU} [CategoryTheory.Category.{omaV} C] [CategoryTheory.Abelian C] : HasExt.{max omaU omaV} C := HasExt.standard C
namespace LittleFinitistic.TwoDegreeFormality
open QuadraticEncoding DerivedTruncation DerivedCategory
universe u v w
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable {X Y : D.{u,v} P}

public abbrev modelMap (f : X ⟶ Y) :=
  biprod.map ((singleFunctor (C P) 0).map ((homologyFunctor (C P) 0).map f))
    (((singleFunctor (C P) 0).map ((homologyFunctor (C P) (-3)).map f))⟦(3 : ℤ)⟧')

lemma braiding_square {A B A' B' : D.{u,v} P} (f : A ⟶ A') (g : B ⟶ B') :
    biprod.map f g ≫ (biprod.braiding A' B').hom =
      (biprod.braiding A B).hom ≫ biprod.map g f := by
  apply biprod.hom_ext <;> simp [biprod.braiding,Category.assoc]

variable (X Y) (hX : TwoDegrees X) (hY : TwoDegrees Y) (f : X ⟶ Y)

lemma stalk_diagonal_square :
    biprod.map ((DerivedTruncation.t.truncLT 0).map f) ((DerivedTruncation.t.truncGE 0).map f) ≫
      (biprod.mapIso (lowerIso P Y hY) (upperIso P Y hY)).hom =
    (biprod.mapIso (lowerIso P X hX) (upperIso P X hX)).hom ≫
      biprod.map (((singleFunctor (C P) 0).map ((homologyFunctor (C P) (-3)).map f))⟦(3 : ℤ)⟧')
        ((singleFunctor (C P) 0).map ((homologyFunctor (C P) 0).map f)) := by
  apply biprod.hom_ext
  · simp only [biprod.mapIso_hom,Category.assoc,biprod.map_fst,biprod.map_fst_assoc,
      lowerIso_naturality P X Y hX hY f]
  · simp only [biprod.mapIso_hom,Category.assoc,biprod.map_snd,biprod.map_snd_assoc,
      upperIso_naturality P X Y hX hY f]

/-- The actual two-degree formality isomorphism is natural for all derived B-morphisms. -/
theorem splitIso_naturality :
    f ≫ (splitIso P Y hY).hom = (splitIso P X hX).hom ≫ modelMap P f := by
  have hm := DiagramEvaluationSquares.compose _ _ _
    (truncationSplit P X hX).iso (truncationSplit P Y hY).iso
    (biprod.mapIso (lowerIso P X hX) (upperIso P X hX))
    (biprod.mapIso (lowerIso P Y hY) (upperIso P Y hY))
    (truncationSplit_naturality P X Y hX hY f) (stalk_diagonal_square P X Y hX hY f)
  have hh := DiagramEvaluationSquares.compose _ _ _
      ((truncationSplit P X hX).iso ≪≫ biprod.mapIso (lowerIso P X hX) (upperIso P X hX))
      ((truncationSplit P Y hY).iso ≪≫ biprod.mapIso (lowerIso P Y hY) (upperIso P Y hY))
      (biprod.braiding _ _) (biprod.braiding _ _) hm (braiding_square P _ _)
  dsimp only [Iso.trans] at hh
  dsimp only [splitIso,Iso.trans]
  simp only [Category.assoc] at hh ⊢
  exact hh

/-- In particular every endomorphism acts diagonally by its two actual cohomology maps. -/
theorem splitIso_endomorphism (a : End X) :
    a ≫ (splitIso P X hX).hom = (splitIso P X hX).hom ≫ modelMap P a :=
  splitIso_naturality P X X hX hX a

/-- The splitting retains any specified action by derived B-linear endomorphisms. -/
theorem splitIso_action (S : Type w) [Monoid S] (rho : S →* End X) (r : S) :
    rho r ≫ (splitIso P X hX).hom = (splitIso P X hX).hom ≫ modelMap P (rho r) :=
  splitIso_endomorphism P X hX (rho r)

/-- Substitute actual B-module identifications of the two cohomology modules. -/
public def splitIsoWithModels (M N : C.{u,v} P) (e0 : H P 0 X ≅ M) (em : H P (-3) X ≅ N) :
    X ≅ stalk P M ⊞ (stalk P N)⟦(3 : ℤ)⟧ :=
  splitIso P X hX ≪≫ biprod.mapIso ((singleFunctor (C P) 0).mapIso e0)
    ((shiftFunctor (D P) (3 : ℤ)).mapIso ((singleFunctor (C P) 0).mapIso em))
end LittleFinitistic.TwoDegreeFormality

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedTensorSplitting ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
local instance {C : Type omaU} [CategoryTheory.Category.{omaV} C] [CategoryTheory.Abelian C] : HasExt.{max omaU omaV} C := HasExt.standard C
namespace LittleFinitistic.SelectedTensorSplitting
open SelectedFixedDiagram QuadraticEncoding
variable (N : Type) [AddCommGroup N] [Module ℂ N] [Module (B P) N]

/-- The actual derived object represented by the full B-valued fixed tensor complex. -/
public abbrev object : DerivedCategory (ModuleCat (B P)) := DerivedCategory.Q.obj (SelectedTensor.complex N)

public def homologyIso (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat (B P)) n).obj (object N) ≅
      (SelectedTensor.complex N).homology n :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat (B P)) n).app (SelectedTensor.complex N)

/-- Support of the evaluated representative diagram implies actual derived
cohomological support of the full tensor object. -/
theorem twoDegrees
    (h : ∀ n : ℤ, n ≠ 0 → n ≠ -3 → ∀ v : Fin 3,
      IsZero ((SelectedTensor.source N v).homology n)) :
    DerivedTruncation.TwoDegrees (object N) := by
  intro n hn0 hn3
  exact (homologyIso N n).isZero_iff.mpr
    (SelectedCohomologyVanishing.cohomology_isZero N n (h n hn0 hn3))

/-- Apply the proved B-linear truncation splitting to the actual fixed tensor,
using full module cohomology models and source-diagram support. -/
public def split (R : ModuleCat (B P))
    (h0 : (SelectedTensor.complex N).homology 0 ≅ R)
    (h3 : (SelectedTensor.complex N).homology (-3) ≅ R)
    (hz : ∀ n : ℤ, n ≠ 0 → n ≠ -3 → ∀ v : Fin 3,
      IsZero ((SelectedTensor.source N v).homology n)) :
    object N ≅ (DerivedCategory.singleFunctor (ModuleCat (B P)) 0).obj R ⊞
      ((DerivedCategory.singleFunctor (ModuleCat (B P)) 0).obj R)⟦(3 : ℤ)⟧ :=
  TwoDegreeFormality.splitIsoWithModels P (object N) (twoDegrees N hz) R R
    (homologyIso N 0 ≪≫ h0) (homologyIso N (-3) ≪≫ h3)
end LittleFinitistic.SelectedTensorSplitting

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedTensorComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SelectedTensorComparison
open QuadraticEncoding FiniteProjectiveHomotopy
universe u v
variable {k : Type u} [Field k] {d t : ℕ} {P : Relations k d t}
variable {Y : Type v} [AddCommGroup Y] [Module k Y] (X : Representation P Y)

public abbrev tensor (D : SourceVerdier.K P) :=
  ((BalancedTensor.tensorFunctor k (B P) X.Evaluation).mapHomologicalComplex (.up ℤ)).obj
    (UnderlyingRepresentatives.complex P D)

/-- The chosen representative's actual tensor is the source evaluation object. -/
public def homotopyIso (D : SourceVerdier.K P) :
    (HomotopyCategory.quotient _ _).obj (tensor X D) ≅ (SourceEvaluation.evaluation X).obj D :=
  Iso.refl _

variable [FiniteDimensional k Y]
public def finiteIso (D : SourceVerdier.K P) :
    (HomotopyCategory.quotient _ _).obj (tensor X D) ≅
      (inclusion k).obj ((SourceEvaluation.finite X).obj D) := Iso.refl _

public abbrev tensorMap {D E : SourceVerdier.K P}
    (f : ConcreteChainRepresentatives.representative P D ⟶
      ConcreteChainRepresentatives.representative P E) :=
  ((BalancedTensor.tensorFunctor k (B P) X.Evaluation).mapHomologicalComplex (.up ℤ)).map
    (((UnderlyingRepresentatives.forget P).mapHomologicalComplex (.up ℤ)).map f)

lemma map_comparison {D E : SourceVerdier.K P}
    (f : ConcreteChainRepresentatives.representative P D ⟶
      ConcreteChainRepresentatives.representative P E)
    (a : D ⟶ E)
    (ha : (HomotopyCategory.quotient _ _).map f = a.hom) :
    (HomotopyCategory.quotient _ _).map (tensorMap X f) ≫ (finiteIso X E).hom =
      (finiteIso X D).hom ≫ (inclusion k).map ((SourceEvaluation.finite X).map a) := by
  dsimp only [finiteIso,Iso.refl_hom]
  erw [Category.comp_id,Category.id_comp]
  change _ = ((BalancedTensor.tensorFunctor k (B P) X.Evaluation).mapHomotopyCategory (.up ℤ)).map
    (((UnderlyingRepresentatives.forget P).mapHomotopyCategory (.up ℤ)).map a.hom)
  erw [← ha,Functor.mapHomotopyCategory_map,Functor.mapHomotopyCategory_map]
end LittleFinitistic.SelectedTensorComparison

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedTargetHomology ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SelectedTargetHomology
open QuadraticEncoding SelectedNativeEvaluation FiniteProjectiveHomotopy
universe v
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  [Module SelectionRing Y] [IsScalarTower ℂ SelectionRing Y]
public abbrev C := ModuleCat.{v} ℂ
public abbrev I := derivedTargetInclusion.{0,v} (k := ℂ)
public abbrev cohomology (n : ℤ) := I ⋙ DerivedCategory.homologyFunctor C n
public instance (n : ℤ) : (cohomology.{v} n).Additive := by dsimp [cohomology]; infer_instance
public instance (n : ℤ) : PreservesBinaryBiproducts (cohomology.{v} n) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

public def stalkIso : I.obj (HDerived (Y := Y)) ≅
    (DerivedCategory.singleFunctor C 0).obj (H (Y := Y)) := Iso.refl _
public def shiftedIso : I.obj ((HDerived (Y := Y))⟦(3 : ℤ)⟧) ≅
    (DerivedCategory.singleFunctor C (-3)).obj (H (Y := Y)) :=
  (I.commShiftIso (3 : ℤ)).app _ ≪≫
    (shiftFunctor _ (3 : ℤ)).mapIso (stalkIso (Y := Y)) ≪≫
      ((DerivedCategory.singleFunctors C).shiftIso 3 (-3) 0 (by norm_num)).app _

public def stalkHomologyIso : (cohomology 0).obj (HDerived (Y := Y)) ≅ H (Y := Y) :=
  (DerivedCategory.homologyFunctor C 0).mapIso stalkIso ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app _
public def shiftedHomologyIso : (cohomology (-3)).obj ((HDerived (Y := Y))⟦(3 : ℤ)⟧) ≅ H (Y := Y) :=
  (DerivedCategory.homologyFunctor C (-3)).mapIso shiftedIso ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C (-3)).app _

lemma single_zero (M : C) (i n : ℤ) (hn : n ≠ i) :
    IsZero ((DerivedCategory.homologyFunctor C n).obj
      ((DerivedCategory.singleFunctor C i).obj M)) := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact DerivedCategory.isZero_of_isGE _ i n h
  · exact DerivedCategory.isZero_of_isLE _ i n h
lemma stalk_zero (n : ℤ) (hn : n ≠ 0) :
    IsZero ((cohomology n).obj (HDerived (Y := Y))) :=
  ((DerivedCategory.homologyFunctor C n).mapIso (stalkIso (Y := Y))).isZero_iff.mpr
    (single_zero _ _ _ hn)
lemma shifted_zero (n : ℤ) (hn : n ≠ -3) :
    IsZero ((cohomology n).obj ((HDerived (Y := Y))⟦(3 : ℤ)⟧)) :=
  ((DerivedCategory.homologyFunctor C n).mapIso (shiftedIso (Y := Y))).isZero_iff.mpr
    (single_zero _ _ _ hn)

public def targetH0 : (cohomology 0).obj (target (Y := Y)) ≅ H (Y := Y) :=
  (cohomology 0).mapBiprod _ _ ≪≫
    (isoBiprodZero (shifted_zero (Y := Y) 0 (by norm_num))).symm ≪≫ stalkHomologyIso

public def targetHm3 : (cohomology (-3)).obj (target (Y := Y)) ≅ H (Y := Y) :=
  (cohomology (-3)).mapBiprod _ _ ≪≫
    (isoZeroBiprod (stalk_zero (Y := Y) (-3) (by norm_num))).symm ≪≫ shiftedHomologyIso

lemma target_zero (n : ℤ) (h0 : n ≠ 0) (hm : n ≠ -3) :
    IsZero ((cohomology n).obj (target (Y := Y))) :=
  ((cohomology n).mapBiprod _ _).isZero_iff.mpr
    ((biprod_isZero_iff _ _).mpr ⟨stalk_zero n h0,shifted_zero n hm⟩)

lemma stalkHomologyIso_hom : (stalkHomologyIso (Y := Y)).hom =
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app (H (Y := Y))).hom := by
  change (DerivedCategory.homologyFunctor C 0).map
    (𝟙 ((DerivedCategory.singleFunctor C 0).obj (H (Y := Y)))) ≫ _ = _
  rw [CategoryTheory.Functor.map_id,Category.id_comp]

lemma stalk_action (r : SelectionRing) :
    (cohomology 0).map (HDerivedAction (Y := Y) r) ≫ (stalkHomologyIso (Y := Y)).hom =
      (stalkHomologyIso (Y := Y)).hom ≫ HAction (Y := Y) r := by
  rw [stalkHomologyIso_hom]
  change (DerivedCategory.homologyFunctor C 0).map
    (DerivedCategory.Qh.map ((inclusion ℂ).map (HKAction (Y := Y) r))) ≫ _ = _
  dsimp only [HKAction]
  erw [Functor.map_preimage]
  change (DerivedCategory.homologyFunctor C 0).map
    ((DerivedCategory.singleFunctor C 0).map (HAction (Y := Y) r)) ≫ _ = _
  exact (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).hom.naturality
    (HAction (Y := Y) r)

lemma shifted_action (r : SelectionRing) :
    (cohomology (-3)).map ((HDerivedAction (Y := Y) r)⟦(3 : ℤ)⟧') ≫
      (shiftedHomologyIso (Y := Y)).hom =
        (shiftedHomologyIso (Y := Y)).hom ≫ HAction (Y := Y) r := by
  have hst : I.map (HDerivedAction (Y := Y) r) =
      (DerivedCategory.singleFunctor C 0).map (HAction (Y := Y) r) := by
    change DerivedCategory.Qh.map ((inclusion ℂ).map (HKAction (Y := Y) r)) = _
    dsimp only [HKAction]
    erw [Functor.map_preimage]
    rfl
  have hshift : I.map ((HDerivedAction (Y := Y) r)⟦(3 : ℤ)⟧') ≫ (shiftedIso (Y := Y)).hom =
      (shiftedIso (Y := Y)).hom ≫
        (DerivedCategory.singleFunctor C (-3)).map (HAction (Y := Y) r) := by
    have h1 := (I.commShiftIso (3 : ℤ)).hom.naturality (HDerivedAction (Y := Y) r)
    have h2 := ((DerivedCategory.singleFunctors C).shiftIso 3 (-3) 0 (by norm_num)).hom.naturality
      (HAction (Y := Y) r)
    dsimp only [Functor.comp_map] at h1 h2
    rw [hst] at h1
    have hh := (congrArg (fun f => f ≫
      (((DerivedCategory.singleFunctors C).shiftIso 3 (-3) 0 (by norm_num)).app
        (H (Y := Y))).hom) h1).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun g => (I.commShiftIso (3 : ℤ)).hom.app (HDerived (Y := Y)) ≫ g) h2))
    dsimp only [shiftedIso, stalkIso, Iso.trans_hom, Functor.mapIso_hom, Iso.refl_hom]
    erw [CategoryTheory.Functor.mapIso_hom, Iso.refl_hom,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.assoc _ _ _).symm.trans (hh.trans (Category.assoc _ _ _).symm)

  have h := congrArg (DerivedCategory.homologyFunctor C (-3)).map hshift
  simp only [Functor.map_comp] at h
  have hn := (DerivedCategory.singleFunctorCompHomologyFunctorIso C (-3)).hom.naturality
    (HAction (Y := Y) r)
  dsimp only [Functor.comp_map,Functor.id_map] at hn
  dsimp only [shiftedHomologyIso,Iso.trans_hom,Functor.mapIso_hom,cohomology,Functor.comp_map]
  rw [← Category.assoc,h,Category.assoc]
  exact (congrArg (fun g => (DerivedCategory.homologyFunctor C (-3)).map
    (shiftedIso (Y := Y)).hom ≫ g) hn).trans (Category.assoc _ _ _).symm

lemma targetH0_hom : (targetH0 (Y := Y)).hom =
    (cohomology 0).map biprod.fst ≫ (stalkHomologyIso (Y := Y)).hom := by
  simp [targetH0,isoBiprodZero]
  erw [biprod.lift_fst_assoc]
lemma targetHm3_hom : (targetHm3 (Y := Y)).hom =
    (cohomology (-3)).map biprod.snd ≫ (shiftedHomologyIso (Y := Y)).hom := by
  simp [targetHm3,isoZeroBiprod]
  erw [biprod.lift_snd_assoc]

lemma targetH0_action (r : SelectionRing) :
    (cohomology 0).map (targetAction (Y := Y) r) ≫ (targetH0 (Y := Y)).hom =
      (targetH0 (Y := Y)).hom ≫ HAction (Y := Y) r := by
  rw [targetH0_hom,← Category.assoc,← Functor.map_comp]
  simp only [targetAction,biprod.map_fst,Functor.map_comp,Category.assoc,stalk_action]
lemma targetHm3_action (r : SelectionRing) :
    (cohomology (-3)).map (targetAction (Y := Y) r) ≫ (targetHm3 (Y := Y)).hom =
      (targetHm3 (Y := Y)).hom ≫ HAction (Y := Y) r := by
  rw [targetHm3_hom,← Category.assoc,← Functor.map_comp]
  simp only [targetAction,biprod.map_snd,Functor.map_comp,Category.assoc,shifted_action]
end LittleFinitistic.SelectedTargetHomology

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedChainHomology ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SelectedChainHomology
open QuadraticEncoding SelectedFixedDiagram SelectedNativeEvaluation SelectedTensorComparison
open SelectedTargetHomology
universe v
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  [Module SelectionRing Y] [IsScalarTower ℂ SelectionRing Y]
public abbrev representation := SourceActionEvaluation.representation (Y := Y) encoding
public abbrev complex (D : SourceVerdier.K P) := tensor (representation (Y := Y)) D
public abbrev source := SelectedDiagramEvaluation.sourceEvaluation (Y := Y)

public def derivedIso (D : SourceVerdier.K P) :
    DerivedCategory.Q.obj (complex (Y := Y) D) ≅ I.obj ((source (Y := Y)).obj D) :=
  (DerivedCategory.quotientCompQhIso C).symm.app _ ≪≫
    DerivedCategory.Qh.mapIso (finiteIso (representation (Y := Y)) D)

public def comparison (D : SourceVerdier.K P) (n : ℤ) :
    (complex (Y := Y) D).homology n ≅ (cohomology n).obj ((source (Y := Y)).obj D) :=
  (DerivedCategory.homologyFunctorFactors C n).symm.app _ ≪≫
    (DerivedCategory.homologyFunctor C n).mapIso (derivedIso (Y := Y) D)

lemma derived_map {D E : SourceVerdier.K P}
    (f : ConcreteChainRepresentatives.representative P D ⟶
      ConcreteChainRepresentatives.representative P E) (a : D ⟶ E)
    (ha : (HomotopyCategory.quotient _ _).map f = a.hom) :
    DerivedCategory.Q.map (tensorMap (representation (Y := Y)) f) ≫
      (derivedIso (Y := Y) E).hom =
        (derivedIso (Y := Y) D).hom ≫ I.map ((source (Y := Y)).map a) := by
  have h := congrArg DerivedCategory.Qh.map (map_comparison (representation (Y := Y)) f a ha)
  simp only [Functor.map_comp] at h
  have hn := (DerivedCategory.quotientCompQhIso C).inv.naturality
    (tensorMap (representation (Y := Y)) f)
  exact DiagramEvaluationSquares.compose _ _ _
    ((DerivedCategory.quotientCompQhIso C).symm.app (complex (Y := Y) D))
    ((DerivedCategory.quotientCompQhIso C).symm.app (complex (Y := Y) E))
    (DerivedCategory.Qh.mapIso (finiteIso (representation (Y := Y)) D))
    (DerivedCategory.Qh.mapIso (finiteIso (representation (Y := Y)) E)) hn h

lemma comparison_map {D E : SourceVerdier.K P}
    (f : ConcreteChainRepresentatives.representative P D ⟶
      ConcreteChainRepresentatives.representative P E) (a : D ⟶ E)
    (ha : (HomotopyCategory.quotient _ _).map f = a.hom) (n : ℤ) :
    HomologicalComplex.homologyMap (tensorMap (representation (Y := Y)) f) n ≫
      (comparison (Y := Y) E n).hom =
        (comparison (Y := Y) D n).hom ≫ (cohomology n).map ((source (Y := Y)).map a) := by
  have h := congrArg (DerivedCategory.homologyFunctor C n).map (derived_map (Y := Y) f a ha)
  simp only [Functor.map_comp] at h
  have hn := (DerivedCategory.homologyFunctorFactors C n).inv.naturality
    (tensorMap (representation (Y := Y)) f)
  exact DiagramEvaluationSquares.compose _ _ _
    ((DerivedCategory.homologyFunctorFactors C n).symm.app (complex (Y := Y) D))
    ((DerivedCategory.homologyFunctorFactors C n).symm.app (complex (Y := Y) E))
    ((DerivedCategory.homologyFunctor C n).mapIso (derivedIso (Y := Y) D))
    ((DerivedCategory.homologyFunctor C n).mapIso (derivedIso (Y := Y) E)) hn h

public def modelIso (n : ℤ) (hn : n = 0 ∨ n = -3) :
    (cohomology n).obj (target (Y := Y)) ≅ H (Y := Y) := by
  by_cases h : n = 0
  · subst n; exact targetH0
  · have hm : n = -3 := hn.resolve_left h
    subst n; exact targetHm3

lemma model_action (n : ℤ) (hn : n = 0 ∨ n = -3) (r : SelectionRing) :
    (cohomology n).map (targetAction (Y := Y) r) ≫ (modelIso (Y := Y) n hn).hom =
      (modelIso (Y := Y) n hn).hom ≫ HAction (Y := Y) r := by
  rcases hn with rfl | rfl
  · exact targetH0_action r
  · exact targetHm3_action r

/-- Actual homology of a selected chain tensor, with its chosen target identification. -/
public def homologyIso (D : SourceVerdier.K P)
    (e : (source (Y := Y)).obj D ≅ target (Y := Y))
    (n : ℤ) (hn : n = 0 ∨ n = -3) : (complex (Y := Y) D).homology n ≅ H (Y := Y) :=
  comparison D n ≪≫ (cohomology n).mapIso e ≪≫ modelIso n hn

lemma homology_zero (D : SourceVerdier.K P)
    (e : (source (Y := Y)).obj D ≅ target (Y := Y))
    (n : ℤ) (h0 : n ≠ 0) (hm : n ≠ -3) : IsZero ((complex (Y := Y) D).homology n) :=
  (comparison D n ≪≫ (cohomology n).mapIso e).isZero_iff.mpr (target_zero n h0 hm)

lemma homology_arrow {D E : SourceVerdier.K P}
    (f : ConcreteChainRepresentatives.representative P D ⟶
      ConcreteChainRepresentatives.representative P E) (a : D ⟶ E)
    (ha : (HomotopyCategory.quotient _ _).map f = a.hom)
    (eD : (source (Y := Y)).obj D ≅ target (Y := Y))
    (eE : (source (Y := Y)).obj E ≅ target (Y := Y)) (r : SelectionRing)
    (hs : (source (Y := Y)).map a ≫ eE.hom = eD.hom ≫ targetAction (Y := Y) r)
    (n : ℤ) (hn : n = 0 ∨ n = -3) :
    HomologicalComplex.homologyMap (tensorMap (representation (Y := Y)) f) n ≫
      (homologyIso E eE n hn).hom =
        (homologyIso D eD n hn).hom ≫ HAction (Y := Y) r := by
  have h := congrArg (cohomology n).map hs
  simp only [Functor.map_comp] at h
  exact DiagramEvaluationSquares.compose _ _ _
    (comparison D n) (comparison E n)
    ((cohomology n).mapIso eD ≪≫ modelIso n hn)
    ((cohomology n).mapIso eE ≪≫ modelIso n hn)
    (comparison_map f a ha n)
    (DiagramEvaluationSquares.compose _ _ _ ((cohomology n).mapIso eD)
      ((cohomology n).mapIso eE) (modelIso n hn) (modelIso n hn) h (model_action n hn r))

/-- All three actual tensors have the primary H(Y) as homology in both selected degrees. -/
public def D0Iso (n : ℤ) (hn : n = 0 ∨ n = -3) :
    (complex (Y := Y) fixed.D0).homology n ≅ H (Y := Y) :=
  homologyIso _ SelectedNativeEvaluation.D0Iso n hn
public def D1Iso (n : ℤ) (hn : n = 0 ∨ n = -3) :
    (complex (Y := Y) fixed.D1).homology n ≅ H (Y := Y) :=
  homologyIso _ SelectedNativeEvaluation.D1Iso n hn
public def D2Iso (n : ℤ) (hn : n = 0 ∨ n = -3) :
    (complex (Y := Y) fixed.D2).homology n ≅ H (Y := Y) :=
  homologyIso _ SelectedNativeEvaluation.D2Iso n hn

lemma D0_zero (n : ℤ) (h0 : n ≠ 0) (hm : n ≠ -3) :
    IsZero ((complex (Y := Y) fixed.D0).homology n) :=
  homology_zero _ SelectedNativeEvaluation.D0Iso n h0 hm
lemma D1_zero (n : ℤ) (h0 : n ≠ 0) (hm : n ≠ -3) :
    IsZero ((complex (Y := Y) fixed.D1).homology n) :=
  homology_zero _ SelectedNativeEvaluation.D1Iso n h0 hm
lemma D2_zero (n : ℤ) (h0 : n ≠ 0) (hm : n ≠ -3) :
    IsZero ((complex (Y := Y) fixed.D2).homology n) :=
  homology_zero _ SelectedNativeEvaluation.D2Iso n h0 hm

/-- This applies to any chain representative of the same fixed first arrow. -/
lemma arrow01 (a : Fin (encoding.generators+1))
    (f : SelectedChainDiagram.D0 ⟶ SelectedChainDiagram.D1)
    (hf : (HomotopyCategory.quotient _ _).map f = (fixed.f a).hom)
    (n : ℤ) (hn : n = 0 ∨ n = -3) :
    HomologicalComplex.homologyMap (tensorMap (representation (Y := Y)) f) n ≫ (D1Iso n hn).hom =
      (D0Iso n hn).hom ≫ HAction (Y := Y)
        (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) :=
  homology_arrow f (fixed.f a) hf SelectedNativeEvaluation.D0Iso SelectedNativeEvaluation.D1Iso _
    (SelectedNativeEvaluation.D_arrow01 a) n hn

lemma arrow12 (a : Fin (encoding.generators+1))
    (g : SelectedChainDiagram.D1 ⟶ SelectedChainDiagram.D2)
    (hg : (HomotopyCategory.quotient _ _).map g = (fixed.g a).hom)
    (n : ℤ) (hn : n = 0 ∨ n = -3) :
    HomologicalComplex.homologyMap (tensorMap (representation (Y := Y)) g) n ≫ (D2Iso n hn).hom =
      (D1Iso n hn).hom ≫ HAction (Y := Y)
        (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) :=
  homology_arrow g (fixed.g a) hg SelectedNativeEvaluation.D1Iso SelectedNativeEvaluation.D2Iso _
    (SelectedNativeEvaluation.D_arrow12 a) n hn

lemma fixed_arrow01 (a : Fin (encoding.generators+1)) (n : ℤ) (hn : n = 0 ∨ n = -3) :
    HomologicalComplex.homologyMap
      (tensorMap (representation (Y := Y)) (SelectedChainDiagram.fixedChain.f a)) n ≫ (D1Iso n hn).hom =
      (D0Iso n hn).hom ≫ HAction (Y := Y)
        (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) :=
  arrow01 a _ (SelectedChainDiagram.fixedChain.f_quotient a) n hn
lemma fixed_arrow12 (a : Fin (encoding.generators+1)) (n : ℤ) (hn : n = 0 ∨ n = -3) :
    HomologicalComplex.homologyMap
      (tensorMap (representation (Y := Y)) (SelectedChainDiagram.fixedChain.g a)) n ≫ (D2Iso n hn).hom =
      (D1Iso n hn).hom ≫ HAction (Y := Y)
        (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) :=
  arrow12 a _ (SelectedChainDiagram.fixedChain.g_quotient a) n hn
end LittleFinitistic.SelectedChainHomology

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedUnderlyingHomology ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SelectedUnderlyingHomology
open QuadraticEncoding SelectedFixedDiagram SelectedNativeEvaluation SelectedTargetHomology
open SelectedChainHomology
universe v
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  [Module SelectionRing Y] [IsScalarTower ℂ SelectionRing Y]

/-- Tensor an actual map of the underlying right-module complexes. -/
public abbrev tensorMap {D E : SourceVerdier.K P}
    (f : UnderlyingRepresentatives.complex P D ⟶ UnderlyingRepresentatives.complex P E) :=
  ((BalancedTensor.tensorFunctor ℂ (B P) (representation (Y := Y)).Evaluation).mapHomologicalComplex
    (.up ℤ)).map f

lemma derived_map {D E : SourceVerdier.K P}
    (f : UnderlyingRepresentatives.complex P D ⟶ UnderlyingRepresentatives.complex P E)
    (a : D ⟶ E)
    (ha : (HomotopyCategory.quotient _ _).map f = (SourceModelBridge.ambient P).map a) :
    DerivedCategory.Q.map (tensorMap (Y := Y) f) ≫ (derivedIso (Y := Y) E).hom =
      (derivedIso (Y := Y) D).hom ≫ I.map ((source (Y := Y)).map a) := by
  have hq : (HomotopyCategory.quotient _ _).map (tensorMap (Y := Y) f) =
      (FiniteProjectiveHomotopy.inclusion ℂ).map
        ((SourceEvaluation.finite (representation (Y := Y))).map a) := by
    change _ = ((BalancedTensor.tensorFunctor ℂ (B P)
      (representation (Y := Y)).Evaluation).mapHomotopyCategory (.up ℤ)).map
        ((SourceModelBridge.ambient P).map a)
    rw [← ha]; erw [Functor.mapHomotopyCategory_map]
  have h : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map (tensorMap (Y := Y) f)) ≫
      DerivedCategory.Qh.map (SelectedTensorComparison.finiteIso (representation (Y := Y)) E).hom =
    DerivedCategory.Qh.map (SelectedTensorComparison.finiteIso (representation (Y := Y)) D).hom ≫
      I.map ((source (Y := Y)).map a) := by
    dsimp only [SelectedTensorComparison.finiteIso,Iso.refl_hom]
    erw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp,hq]
    rfl
  exact DiagramEvaluationSquares.compose _ _ _
    ((DerivedCategory.quotientCompQhIso C).symm.app (complex (Y := Y) D))
    ((DerivedCategory.quotientCompQhIso C).symm.app (complex (Y := Y) E))
    (DerivedCategory.Qh.mapIso (SelectedTensorComparison.finiteIso (representation (Y := Y)) D))
    (DerivedCategory.Qh.mapIso (SelectedTensorComparison.finiteIso (representation (Y := Y)) E))
    ((DerivedCategory.quotientCompQhIso C).inv.naturality (tensorMap (Y := Y) f)) h

lemma comparison_map {D E : SourceVerdier.K P}
    (f : UnderlyingRepresentatives.complex P D ⟶ UnderlyingRepresentatives.complex P E)
    (a : D ⟶ E)
    (ha : (HomotopyCategory.quotient _ _).map f = (SourceModelBridge.ambient P).map a) (n : ℤ) :
    HomologicalComplex.homologyMap (tensorMap (Y := Y) f) n ≫ (comparison (Y := Y) E n).hom =
      (comparison (Y := Y) D n).hom ≫ (cohomology n).map ((source (Y := Y)).map a) := by
  have h := congrArg (DerivedCategory.homologyFunctor C n).map (derived_map (Y := Y) f a ha)
  simp only [Functor.map_comp] at h
  exact DiagramEvaluationSquares.compose _ _ _
    ((DerivedCategory.homologyFunctorFactors C n).symm.app (complex (Y := Y) D))
    ((DerivedCategory.homologyFunctorFactors C n).symm.app (complex (Y := Y) E))
    ((DerivedCategory.homologyFunctor C n).mapIso (derivedIso (Y := Y) D))
    ((DerivedCategory.homologyFunctor C n).mapIso (derivedIso (Y := Y) E))
    ((DerivedCategory.homologyFunctorFactors C n).inv.naturality (tensorMap (Y := Y) f)) h

lemma homology_arrow {D E : SourceVerdier.K P}
    (f : UnderlyingRepresentatives.complex P D ⟶ UnderlyingRepresentatives.complex P E)
    (a : D ⟶ E)
    (ha : (HomotopyCategory.quotient _ _).map f = (SourceModelBridge.ambient P).map a)
    (eD : (source (Y := Y)).obj D ≅ target (Y := Y))
    (eE : (source (Y := Y)).obj E ≅ target (Y := Y)) (r : SelectionRing)
    (hs : (source (Y := Y)).map a ≫ eE.hom = eD.hom ≫ targetAction (Y := Y) r)
    (n : ℤ) (hn : n = 0 ∨ n = -3) :
    HomologicalComplex.homologyMap (tensorMap (Y := Y) f) n ≫ (homologyIso E eE n hn).hom =
      (homologyIso D eD n hn).hom ≫ HAction (Y := Y) r := by
  have h := congrArg (cohomology n).map hs
  simp only [Functor.map_comp] at h
  exact DiagramEvaluationSquares.compose _ _ _
    (comparison D n) (comparison E n)
    ((cohomology n).mapIso eD ≪≫ modelIso n hn)
    ((cohomology n).mapIso eE ≪≫ modelIso n hn)
    (comparison_map f a ha n)
    (DiagramEvaluationSquares.compose _ _ _ ((cohomology n).mapIso eD)
      ((cohomology n).mapIso eE) (modelIso n hn) (modelIso n hn) h (model_action n hn r))

lemma arrow01 (a : Fin (encoding.generators+1))
    (f : UnderlyingRepresentatives.complex P fixed.D0 ⟶ UnderlyingRepresentatives.complex P fixed.D1)
    (hf : (HomotopyCategory.quotient _ _).map f = (SourceModelBridge.ambient P).map (fixed.f a))
    (n : ℤ) (hn : n = 0 ∨ n = -3) :
    HomologicalComplex.homologyMap (tensorMap (Y := Y) f) n ≫ (SelectedChainHomology.D1Iso n hn).hom =
      (SelectedChainHomology.D0Iso n hn).hom ≫ HAction (Y := Y)
        (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) :=
  homology_arrow f (fixed.f a) hf SelectedNativeEvaluation.D0Iso SelectedNativeEvaluation.D1Iso _
    (SelectedNativeEvaluation.D_arrow01 a) n hn
lemma arrow12 (a : Fin (encoding.generators+1))
    (g : UnderlyingRepresentatives.complex P fixed.D1 ⟶ UnderlyingRepresentatives.complex P fixed.D2)
    (hg : (HomotopyCategory.quotient _ _).map g = (SourceModelBridge.ambient P).map (fixed.g a))
    (n : ℤ) (hn : n = 0 ∨ n = -3) :
    HomologicalComplex.homologyMap (tensorMap (Y := Y) g) n ≫ (SelectedChainHomology.D2Iso n hn).hom =
      (SelectedChainHomology.D1Iso n hn).hom ≫ HAction (Y := Y)
        (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) :=
  homology_arrow g (fixed.g a) hg SelectedNativeEvaluation.D1Iso SelectedNativeEvaluation.D2Iso _
    (SelectedNativeEvaluation.D_arrow12 a) n hn
end LittleFinitistic.SelectedUnderlyingHomology

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedChainAction ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SelectedChainAction
open QuadraticEncoding SelectedFixedDiagram SelectedNativeEvaluation SelectedChainHomology
universe v
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y]
  [Module SelectionRing Y] [IsScalarTower ℂ SelectionRing Y]

lemma HAction_one : HAction (Y := Y) 1 = 𝟙 _ := by
  apply ModuleCat.hom_ext
  ext x
  rw [HAction_apply]
  apply Subtype.ext
  change selectionAutomorphism 1 (1 : SelectionRing) • x.val = x.val
  rw [map_one,one_smul]

/-- In the underlying Y, the selected action is exactly restriction of alpha(r). -/
lemma HAction_val (r : SelectionRing) (x : H (Y := Y)) :
    ((HAction (Y := Y) r).hom x).val = alpha r • x.val := by
  rw [HAction_apply]
  rfl

variable [FiniteDimensional ℂ Y]

lemma distinguished01 (n : ℤ) (hn : n = 0 ∨ n = -3) :
    HomologicalComplex.homologyMap
      (SelectedTensorComparison.tensorMap (representation (Y := Y)) (SelectedChainDiagram.fixedChain.f 0)) n ≫
        (SelectedChainHomology.D1Iso n hn).hom = (SelectedChainHomology.D0Iso n hn).hom := by
  simpa only [RelationBasisAction.arrow,Fin.cases_zero,HAction_one,Category.comp_id] using
    (fixed_arrow01 (Y := Y) 0 n hn)
lemma distinguished12 (n : ℤ) (hn : n = 0 ∨ n = -3) :
    HomologicalComplex.homologyMap
      (SelectedTensorComparison.tensorMap (representation (Y := Y)) (SelectedChainDiagram.fixedChain.g 0)) n ≫
        (SelectedChainHomology.D2Iso n hn).hom = (SelectedChainHomology.D1Iso n hn).hom := by
  simpa only [RelationBasisAction.arrow,Fin.cases_zero,HAction_one,Category.comp_id] using
    (fixed_arrow12 (Y := Y) 0 n hn)

/-- Every actual first arrow, on every homology class in either selected degree. -/
lemma arrow01_val (a : Fin (encoding.generators+1))
    (f : UnderlyingRepresentatives.complex P fixed.D0 ⟶ UnderlyingRepresentatives.complex P fixed.D1)
    (hf : (HomotopyCategory.quotient _ _).map f = (SourceModelBridge.ambient P).map (fixed.f a))
    (n : ℤ) (hn : n = 0 ∨ n = -3) (x : (complex (Y := Y) fixed.D0).homology n) :
    ((SelectedChainHomology.D1Iso n hn).hom.hom
      ((HomologicalComplex.homologyMap (SelectedUnderlyingHomology.tensorMap (Y := Y) f) n).hom x)).val =
      alpha (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) •
        ((SelectedChainHomology.D0Iso n hn).hom.hom x).val := by
  have h := congrArg (fun q => q.hom x) (SelectedUnderlyingHomology.arrow01 (Y := Y) a f hf n hn)
  change (SelectedChainHomology.D1Iso n hn).hom.hom
      ((HomologicalComplex.homologyMap (SelectedUnderlyingHomology.tensorMap (Y := Y) f) n).hom x) =
    (HAction (Y := Y) (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a)).hom
      ((SelectedChainHomology.D0Iso n hn).hom.hom x) at h
  exact (congrArg Subtype.val h).trans (HAction_val _ _)

lemma arrow12_val (a : Fin (encoding.generators+1))
    (g : UnderlyingRepresentatives.complex P fixed.D1 ⟶ UnderlyingRepresentatives.complex P fixed.D2)
    (hg : (HomotopyCategory.quotient _ _).map g = (SourceModelBridge.ambient P).map (fixed.g a))
    (n : ℤ) (hn : n = 0 ∨ n = -3) (x : (complex (Y := Y) fixed.D1).homology n) :
    ((SelectedChainHomology.D2Iso n hn).hom.hom
      ((HomologicalComplex.homologyMap (SelectedUnderlyingHomology.tensorMap (Y := Y) g) n).hom x)).val =
      alpha (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) •
        ((SelectedChainHomology.D1Iso n hn).hom.hom x).val := by
  have h := congrArg (fun q => q.hom x) (SelectedUnderlyingHomology.arrow12 (Y := Y) a g hg n hn)
  change (SelectedChainHomology.D2Iso n hn).hom.hom
      ((HomologicalComplex.homologyMap (SelectedUnderlyingHomology.tensorMap (Y := Y) g) n).hom x) =
    (HAction (Y := Y) (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a)).hom
      ((SelectedChainHomology.D1Iso n hn).hom.hom x) at h
  exact (congrArg Subtype.val h).trans (HAction_val _ _)
end LittleFinitistic.SelectedChainAction

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedRealization ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
local instance {C : Type omaU} [CategoryTheory.Category.{omaV} C] [CategoryTheory.Abelian C] : HasExt.{max omaU omaV} C := HasExt.standard C
namespace LittleFinitistic.SelectedRealization
open SelectedFixedDiagram QuadraticEncoding SelectedNativeEvaluation
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  [Module SelectionRing Y] [IsScalarTower ℂ SelectionRing Y]

local instance selectedModule : Module SelectionRing (H (Y := Y)) :=
  inferInstanceAs (Module SelectionRing (selectionStep (ModuleCat.of SelectionRing Y)))
local instance selectedTower : IsScalarTower ℂ SelectionRing (H (Y := Y)) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

public abbrev input := (SelectedChainHomology.representation (Y := Y)).Evaluation
public abbrev selectedRepresentation := SourceActionEvaluation.representation (Y := H (Y := Y)) encoding
public abbrev reference := EvaluationVertexDiagram.module (selectedRepresentation (Y := Y))

omit [FiniteDimensional ℂ Y] in
lemma selected_action (a : Fin (encoding.generators+1)) :
    EvaluationVertexDiagram.action (Y := H (Y := Y)) (selectedRepresentation (Y := Y)) a =
      HAction (Y := Y) (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [HAction_apply]
  refine Fin.cases ?_ (fun j => ?_) a
  · change x = (1 : SelectionRing) • x
    rw [one_smul]
  · rfl

public def coordinates (n : ℤ) (hn : n = 0 ∨ n = -3) :
    ∀ v : Fin 3, (SelectedTensor.source (input (Y := Y)) v).homology n ≅ H (Y := Y) :=
  Fin.cases (SelectedChainHomology.D0Iso n hn)
    (Fin.cases (SelectedChainHomology.D1Iso n hn)
      (fun _ => SelectedChainHomology.D2Iso n hn))

lemma coordinates01 (a : Fin (encoding.generators+1)) (n : ℤ) (hn : n = 0 ∨ n = -3) :
    homologyMap (((BalancedTensor.tensorFunctor ℂ (B P) (input (Y := Y))).mapHomologicalComplex (.up ℤ)).map
      (SelectedRectification.f a)) n ≫ (coordinates (Y := Y) n hn 1).hom =
      (coordinates (Y := Y) n hn 0).hom ≫ EvaluationVertexDiagram.action (Y := H (Y := Y)) (selectedRepresentation (Y := Y)) a := by
  erw [selected_action (Y := Y)]
  exact SelectedChainHomology.fixed_arrow01 a n hn

lemma coordinates12 (a : Fin (encoding.generators+1)) (n : ℤ) (hn : n = 0 ∨ n = -3) :
    homologyMap (((BalancedTensor.tensorFunctor ℂ (B P) (input (Y := Y))).mapHomologicalComplex (.up ℤ)).map
      (SelectedRectification.g a)) n ≫ (coordinates (Y := Y) n hn 2).hom =
      (coordinates (Y := Y) n hn 1).hom ≫ EvaluationVertexDiagram.action (Y := H (Y := Y)) (selectedRepresentation (Y := Y)) a := by
  erw [selected_action (Y := Y)]
  exact SelectedChainHomology.fixed_arrow12 a n hn

/-- The entire cohomology B-module is the manuscript's M(H(Y)), in both degrees. -/
public def cohomology (n : ℤ) (hn : n = 0 ∨ n = -3) :
    (SelectedTensor.complex (input (Y := Y))).homology n ≅ reference (Y := Y) :=
  SelectedReferenceCohomology.iso _ (selectedRepresentation (Y := Y)) n (coordinates (Y := Y) n hn)
    (fun a => coordinates01 a n hn) (fun a => coordinates12 a n hn)

lemma source_zero (n : ℤ) (hn0 : n ≠ 0) (hn3 : n ≠ -3) (v : Fin 3) :
    IsZero ((SelectedTensor.source (input (Y := Y)) v).homology n) := by
  fin_cases v
  · exact SelectedChainHomology.D0_zero n hn0 hn3
  · exact SelectedChainHomology.D1_zero n hn0 hn3
  · exact SelectedChainHomology.D2_zero n hn0 hn3

/-- The one fixed selecting bimodule realizes H on every finite-dimensional Y.
This is an isomorphism in the full B-module derived category. -/
public def realization :
    SelectedTensorSplitting.object (input (Y := Y)) ≅
      (DerivedCategory.singleFunctor (ModuleCat (B P)) 0).obj (reference (Y := Y)) ⊞
        ((DerivedCategory.singleFunctor (ModuleCat (B P)) 0).obj (reference (Y := Y)))⟦(3 : ℤ)⟧ :=
  SelectedTensorSplitting.split _ _ (cohomology 0 (Or.inl rfl))
    (cohomology (-3) (Or.inr rfl)) source_zero
end LittleFinitistic.SelectedRealization

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selection.FiniteSelectionFamily ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
local instance {C : Type omaU} [CategoryTheory.Category.{omaV} C] [CategoryTheory.Abelian C] : HasExt.{max omaU omaV} C := HasExt.standard C
namespace LittleFinitistic.FiniteSelectionFamily
open SelectedFixedDiagram QuadraticEncoding

/-- Actual finite-dimensional modules over the fixed selecting algebra. -/
public def S := {M : ModuleCat SelectionRing // FiniteDimensional ℂ (complexObject M)}
public abbrev vector (Y : S) := complexObject Y.val
public instance (Y : S) : FiniteDimensional ℂ (vector Y) := Y.property
public instance ringModule (Y : S) : Module SelectionRing (vector Y) :=
  inferInstanceAs (Module SelectionRing Y.val)
public instance tower (Y : S) : IsScalarTower ℂ SelectionRing (vector Y) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- H preserves this actual finite-dimensional family. -/
public def H (Y : S) : S := ⟨selectionStep Y.val, by
  let : FiniteDimensional ℂ (complexObject Y.val) := Y.property
  exact selectionStep_finiteDimensional Y.val⟩

public abbrev representation (Y : S) := SourceActionEvaluation.representation (Y := vector Y) encoding
public abbrev module (Y : S) := EvaluationVertexDiagram.module (representation Y)
public abbrev derived (Y : S) := (DerivedCategory.singleFunctor (ModuleCat (B P)) 0).obj (module Y)

/-- The proved one-step realization uses the actual endomap of the finite family. -/
public def realization (Y : S) :
    SelectedTensorSplitting.object (representation Y).Evaluation ≅
      derived (H Y) ⊞ (derived (H Y))⟦(3 : ℤ)⟧ :=
  SelectedRealization.realization (Y := vector Y)

/-- Evaluation on three copies preserves and reflects the zero module. -/
theorem module_zero (Y : S) : IsZero (module Y) ↔ Subsingleton Y.val := by
  constructor
  · intro h
    let := ModuleCat.subsingleton_of_isZero h
    have inj : Function.Injective ((representation Y).inclusion 0) := by
      intro x y hxy
      have := congrArg ((representation Y).projection 0) hxy
      simpa only [Representation.projection_inclusion] using this
    exact inj.subsingleton
  · intro h
    let := h
    have : Subsingleton (representation Y).Evaluation :=
      inferInstanceAs (Subsingleton (Y.val × Y.val × Y.val))
    exact ModuleCat.isZero_of_subsingleton _

/-- The same exact zero criterion after embedding in the actual derived category. -/
theorem derived_zero (Y : S) : IsZero (derived Y) ↔ Subsingleton Y.val := by
  rw [← module_zero Y]
  constructor
  · intro h
    exact ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat (B P)) 0).app
      (module Y)).isZero_iff.mp ((DerivedCategory.homologyFunctor (ModuleCat (B P)) 0).map_isZero h)
  · exact (DerivedCategory.singleFunctor (ModuleCat (B P)) 0).map_isZero

/-- Iteration is literally the Section 2 selection operation. -/
theorem iterate_val (j : ℕ) (Y : S) : ((H^[j]) Y).val = selectionIterate Y.val j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change selectionStep ((H^[j]) Y).val = selectionStep (selectionIterate Y.val j)
    exact congrArg selectionStep ih

public def test (m : ℕ) [NeZero m] : S := ⟨testObject m, testObject_finiteDimensional m⟩

/-- Exact finite extinction is retained by the actual derived evaluation family. -/
theorem extinction (m : ℕ) [NeZero m] :
    (∀ j < m, ¬ IsZero (derived ((H^[j]) (test m)))) ∧
      IsZero (derived ((H^[m]) (test m))) := by
  constructor
  · intro j hj hz
    have hs := (derived_zero _).mp hz
    rw [iterate_val] at hs
    have hn := selectionIterate_test_nontrivial m j hj
    exact @not_subsingleton _ hn hs
  · apply (derived_zero _).mpr
    rw [iterate_val]
    exact selectionIterate_test_subsingleton m
end LittleFinitistic.FiniteSelectionFamily

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Iteration.BinomialIndex ===
section
namespace OAI
noncomputable section
namespace ExternalTensor.Binomial

/-- A branch records the choices of the two summands during iteration. -/
public def Branch : ℕ → Type
  | 0 => Unit
  | n + 1 => Branch n ⊕ Branch n

public instance branchFintype : (n : ℕ) → Fintype (Branch n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => letI := branchFintype n; inferInstanceAs (Fintype (Branch n ⊕ Branch n))

public def weight : {n : ℕ} → Branch n → ℕ
  | 0, _ => 0
  | _ + 1, .inl x => weight x
  | _ + 1, .inr x => weight x + 1

theorem weight_le : ∀ {n : ℕ} (x : Branch n), weight x ≤ n
  | 0, _ => Nat.le_refl _
  | _n + 1, .inl x => Nat.le_succ_of_le (weight_le x)
  | _n + 1, .inr x => Nat.succ_le_succ (weight_le x)

/-- The left branch has weight zero exactly when the old branch does. -/
public def zeroFiber (n : ℕ) : {x : Branch (n+1) // weight x = 0} ≃
    {x : Branch n // weight x = 0} where
  toFun x := match x with
    | ⟨.inl x, h⟩ => ⟨x, h⟩
    | ⟨.inr x, h⟩ => False.elim (Nat.noConfusion h)
  invFun x := ⟨.inl x.val, x.property⟩
  left_inv x := by
    rcases x with ⟨x | x, h⟩
    · rfl
    · exact False.elim (Nat.noConfusion h)
  right_inv x := rfl

/-- The two disjoint ways to achieve weight q+1 give Pascal's recurrence. -/
public def succFiber (n q : ℕ) : {x : Branch (n+1) // weight x = q+1} ≃
    ({x : Branch n // weight x = q+1} ⊕ {x : Branch n // weight x = q}) where
  toFun x := match x with
    | ⟨.inl x, h⟩ => .inl ⟨x, h⟩
    | ⟨.inr x, h⟩ => .inr ⟨x, Nat.succ.inj h⟩
  invFun x := match x with
    | .inl x => ⟨.inl x.val, x.property⟩
    | .inr x => ⟨.inr x.val, congrArg Nat.succ x.property⟩
  left_inv x := by rcases x with ⟨x | x, h⟩ <;> rfl
  right_inv x := by cases x <;> rfl

theorem card_weight (n q : ℕ) :
    Fintype.card {x : Branch n // weight x = q} = Nat.choose n q := by
  classical
  induction n generalizing q with
  | zero =>
    cases q with
    | zero =>
      let : Unique {x : Branch 0 // weight x = 0} :=
        ⟨⟨⟨(), rfl⟩⟩, fun x => by rcases x with ⟨⟨⟩, h⟩; rfl⟩
      simp
    | succ q =>
      let : IsEmpty {x : Branch 0 // weight x = q+1} :=
        ⟨fun x => Nat.noConfusion x.property⟩
      simp
  | succ n ih =>
    cases q with
    | zero => rw [Fintype.card_congr (zeroFiber n), ih]; simp
    | succ q => rw [Fintype.card_congr (succFiber n q), Fintype.card_sum, ih, ih,
        Nat.choose_succ_succ, Nat.add_comm]

public def degree {n : ℕ} (x : Branch n) : Fin (n+1) := ⟨weight x, Nat.lt_succ_of_le (weight_le x)⟩

public def degreeFiber (n : ℕ) (q : Fin (n+1)) :
    {x : Branch n // degree x = q} ≃ {x : Branch n // weight x = q.val} :=
  Equiv.subtypeEquivRight (fun _ => Fin.ext_iff)

public def fiberFin (n : ℕ) (q : Fin (n+1)) :
    {x : Branch n // degree x = q} ≃ Fin (Nat.choose n q.val) := by
  classical
  exact Fintype.equivFinOfCardEq ((Fintype.card_congr (degreeFiber n q)).trans (card_weight n q))

/-- Group branches by their weight, with the binomial coefficient as the exact fiber size. -/
public def groupEquiv (n : ℕ) : Branch n ≃ Σ q : Fin (n+1), Fin (Nat.choose n q.val) :=
  (Equiv.sigmaFiberEquiv (@degree n)).symm.trans (Equiv.sigmaCongrRight (fiberFin n))

@[simp] theorem groupEquiv_fst (n : ℕ) (x : Branch n) :
    (groupEquiv n x).1 = degree x := rfl
end ExternalTensor.Binomial

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Iteration.BinomialBiproduct ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ExternalTensor.Binomial
local instance {C D} [CategoryTheory.Category C] [CategoryTheory.Category D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (F : CategoryTheory.Functor C D) [CategoryTheory.Functor.PreservesZeroMorphisms F] [CategoryTheory.Limits.PreservesBiproductsOfShape CategoryTheory.Limits.WalkingPair F] : CategoryTheory.Limits.PreservesBinaryBiproducts F := CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBiproducts F
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]

/-- Distribute a finite biproduct of binary biproducts and retain the two branch labels. -/
public def biproductBiprod {I : Type} [Fintype I] (f g : I → C) :
    (⨁ fun i => f i ⊞ g i) ≅ ⨁ (Sum.elim f g) where
  hom := biproduct.desc fun i => biprod.desc
    (biproduct.ι (Sum.elim f g) (Sum.inl i)) (biproduct.ι (Sum.elim f g) (Sum.inr i))
  inv := biproduct.desc fun x => match x with
    | .inl i => biprod.inl ≫ biproduct.ι (fun i => f i ⊞ g i) i
    | .inr i => biprod.inr ≫ biproduct.ι (fun i => f i ⊞ g i) i
  hom_inv_id := by
    apply biproduct.hom_ext'
    intro i
    apply biprod.hom_ext'
    · simp only [biproduct.ι_desc_assoc, Category.comp_id]
      erw [biprod.inl_desc_assoc, biproduct.ι_desc]
      rfl
    · simp only [biproduct.ι_desc_assoc, Category.comp_id]
      erw [biprod.inr_desc_assoc, biproduct.ι_desc]
      rfl
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro x
    cases x <;> erw [biproduct.ι_desc_assoc]
    · erw [Category.assoc, biproduct.ι_desc]
      erw [biprod.inl_desc, Category.comp_id]
    · erw [Category.assoc, biproduct.ι_desc]
      erw [biprod.inr_desc, Category.comp_id]

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Shift a binary splitting, using the actual shift functors and their addition isomorphism. -/
public def splitShift (Phi : C ⥤ C) [Phi.Additive] [Phi.CommShift ℤ]
    (X Z : C) (b d t : ℤ) (split : Phi.obj X ≅ Z⟦b⟧ ⊞ Z⟦b+d⟧) :
    Phi.obj (X⟦t⟧) ≅ Z⟦b+t⟧ ⊞ Z⟦b+d+t⟧ :=
  (Phi.commShiftIso t).app X ≪≫ (shiftFunctor C t).mapIso split ≪≫
    (shiftFunctor C t).mapBiprod _ _ ≪≫
    biprod.mapIso (shiftAdd Z b t).symm (shiftAdd Z (b+d) t).symm
end ExternalTensor.Binomial

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Iteration.BinomialIteration ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ExternalTensor.Binomial
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
variable {S : Type w} (Phi : C ⥤ C) [Phi.Additive] [Phi.CommShift ℤ]
variable (M : S → C) (H : S → S) (b d : ℤ)

/-- Apply the splitting independently at each object; no naturality in S is present. -/
public def branchIteration (split : ∀ Y, Phi.obj (M Y) ≅ (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+d⟧)
    (j : ℕ) (Y : S) :
    (Phi.obj^[j]) (M Y) ≅
      ⨁ fun x : Branch j => (M ((H^[j]) Y))⟦(j : ℤ)*b + d*(weight x : ℤ)⟧ := by
  induction j with
  | zero =>
    letI : Unique (Branch 0) := inferInstanceAs (Unique Unit)
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, mul_zero, zero_add, weight] using
      (shiftZero ℤ (M Y)).symm ≪≫
        (biproductUniqueIso (fun _ : Branch 0 => (M Y)⟦(0 : ℤ)⟧)).symm
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine Phi.mapIso ih ≪≫ Phi.mapBiproduct _ ≪≫ ?_
    let X := M ((H^[j+1]) Y)
    let f : Branch j → C := fun x => X⟦((j+1 : ℕ) : ℤ)*b + d*(weight x : ℤ)⟧
    let g : Branch j → C := fun x => X⟦((j+1 : ℕ) : ℤ)*b + d*((weight x+1 : ℕ) : ℤ)⟧
    have step (x : Branch j) :
        Phi.obj ((M ((H^[j]) Y))⟦(j : ℤ)*b+d*(weight x : ℤ)⟧) ≅ f x ⊞ g x := by
      simpa only [f, g, X, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one,
        add_mul, mul_add, mul_one, one_mul, add_assoc, add_left_comm, add_comm] using
        splitShift Phi (M ((H^[j]) Y)) (M (H ((H^[j]) Y))) b d
          ((j : ℤ)*b+d*(weight x : ℤ)) (split ((H^[j]) Y))
    refine biproduct.mapIso step ≪≫ biproductBiprod f g ≪≫ biproduct.mapIso (J := Branch j ⊕ Branch j)
      (f := Sum.elim f g)
      (g := fun x : Branch j ⊕ Branch j =>
        (M ((H^[j+1]) Y))⟦((j+1 : ℕ) : ℤ)*b + d*(weight (n := j+1) x : ℤ)⟧) ?_
    intro x
    cases x with
    | inl x => exact Iso.refl _
    | inr x => exact Iso.refl _

/-- The manuscript's repeated finite biproduct, including the multiplicity index. -/
public def binomialObject (j : ℕ) (X : C) : C :=
  ⨁ fun q : Fin (j+1) => ⨁ fun _ : Fin (Nat.choose j q.val) =>
    X⟦(j : ℤ)*b + d*(q.val : ℤ)⟧

/-- Regroup by weight using the proved fiber cardinality, not an assumed decomposition. -/
public def groupBiproduct (j : ℕ) (X : C) :
    (⨁ fun x : Branch j => X⟦(j : ℤ)*b + d*(weight x : ℤ)⟧) ≅
      binomialObject b d j X :=
  biproduct.whiskerEquiv
    (f := fun x : Branch j => X⟦(j : ℤ)*b + d*(weight x : ℤ)⟧)
    (g := fun p : Σ q : Fin (j+1), Fin (Nat.choose j q.val) =>
      X⟦(j : ℤ)*b + d*(p.1.val : ℤ)⟧)
    (groupEquiv j) (fun _ => Iso.refl _) ≪≫
    (biproductBiproductIso (fun q : Fin (j+1) => Fin (Nat.choose j q.val))
      (fun q _ => X⟦(j : ℤ)*b + d*(q.val : ℤ)⟧)).symm

/-- Categorical binomial iteration with a common shift offset. -/
public def binomialIteration (split : ∀ Y, Phi.obj (M Y) ≅ (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+d⟧)
    (j : ℕ) (Y : S) :
    (Phi.obj^[j]) (M Y) ≅ binomialObject b d j (M ((H^[j]) Y)) :=
  branchIteration Phi M H b d split j Y ≪≫ groupBiproduct b d j _

/-- Section 4, final corollary, with only objectwise splitting isomorphisms. -/
public def section4Iteration (split : ∀ Y, Phi.obj (M Y) ≅ M (H Y) ⊞ (M (H Y))⟦(3 : ℤ)⟧)
    (j : ℕ) (Y : S) :
    (Phi.obj^[j]) (M Y) ≅
      ⨁ fun q : Fin (j+1) => ⨁ fun _ : Fin (Nat.choose j q.val) =>
        (M ((H^[j]) Y))⟦(3 : ℤ)*(q.val : ℤ)⟧ := by
  have h (Y : S) : Phi.obj (M Y) ≅ (M (H Y))⟦(0 : ℤ)⟧ ⊞ (M (H Y))⟦(0+3 : ℤ)⟧ :=
    split Y ≪≫ biprod.mapIso (shiftZero ℤ (M (H Y))).symm (Iso.refl _)
  simpa only [binomialObject, mul_zero, zero_add] using binomialIteration Phi M H 0 3 h j Y
end ExternalTensor.Binomial

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Iteration.BinomialVanishing ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ExternalTensor.Binomial
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A finite biproduct is zero exactly when all its summands are zero. -/
theorem isZero_biproduct_iff [HasFiniteBiproducts C] {I : Type} [Fintype I] (f : I → C) :
    IsZero (⨁ f) ↔ ∀ i, IsZero (f i) := by
  constructor
  · intro h i
    exact IsZero.of_mono (biproduct.ι f i) h
  · intro h
    apply (IsZero.iff_id_eq_zero _).mpr
    apply biproduct.hom_ext
    intro i
    exact (h i).eq_of_tgt _ _

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Integer shifts preserve and reflect the zero object. -/
theorem isZero_shift_iff (X : C) (n : ℤ) : IsZero (X⟦n⟧) ↔ IsZero X := by
  constructor
  · exact IsZero.of_full_of_faithful_of_isZero (shiftFunctor C n) X
  · intro h
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← (shiftFunctor C n).map_id, h.eq_zero_of_src (𝟙 X), Functor.map_zero]

variable [HasFiniteBiproducts C]

/-- The q=0 summand always occurs once, so the binomial expansion detects zero. -/
theorem binomialObject_isZero_iff (b d : ℤ) (j : ℕ) (X : C) :
    IsZero (binomialObject b d j X) ↔ IsZero X := by
  unfold binomialObject
  rw [isZero_biproduct_iff]
  simp only [isZero_biproduct_iff, isZero_shift_iff]
  constructor
  · intro h
    exact h ⟨0, Nat.succ_pos j⟩ ⟨0, by simp⟩
  · intro h _ _
    exact h

variable [HasBinaryBiproducts C]
variable {S : Type w} (Phi : C ⥤ C) [Phi.Additive] [Phi.CommShift ℤ]
  (M : S → C) (H : S → S) (b d : ℤ)

/-- Exact zero detection for the iterates; no faithfulness of M is silently assumed. -/
theorem iteration_isZero_iff
    (split : ∀ Y, Phi.obj (M Y) ≅ (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+d⟧)
    (j : ℕ) (Y : S) :
    IsZero ((Phi.obj^[j]) (M Y)) ↔ IsZero (M ((H^[j]) Y)) :=
  (binomialIteration Phi M H b d split j Y).isZero_iff.trans
    (binomialObject_isZero_iff b d j _)

theorem iteration_nonzero_iff
    (split : ∀ Y, Phi.obj (M Y) ≅ (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+d⟧)
    (j : ℕ) (Y : S) :
    ¬ IsZero ((Phi.obj^[j]) (M Y)) ↔ ¬ IsZero (M ((H^[j]) Y)) :=
  not_congr (iteration_isZero_iff Phi M H b d split j Y)
end ExternalTensor.Binomial

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Iteration.BinomialEvenIteration ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ExternalTensor.Binomial
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
variable {S : Type w} (F : C ⥤ C) [F.Additive] [F.CommShift ℤ]
  (M : S → C) (H : S → S) (b : ℤ)

/-- Section 6's even-iterate formula, for an actual endofunctor and an objectwise two-step split. -/
public def evenIteration
    (split : ∀ Y, F.obj (F.obj (M Y)) ≅ (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+3⟧)
    (j : ℕ) (Y : S) :
    (F.obj^[2*j]) (M Y) ≅
      ⨁ fun q : Fin (j+1) => ⨁ fun _ : Fin (Nat.choose j q.val) =>
        (M ((H^[j]) Y))⟦(j : ℤ)*b + 3*(q.val : ℤ)⟧ := by
  have he : (F ⋙ F).obj = F.obj ∘ F.obj := rfl
  simpa only [he, binomialObject, Function.iterate_mul, Function.iterate_succ,
    Function.iterate_zero, Function.id_comp, Functor.comp_obj] using
      binomialIteration (F ⋙ F) M H b 3 split j Y

/-- The precise vanishing equivalence behind the main proof's extinction step. -/
theorem evenIteration_isZero_iff
    (split : ∀ Y, F.obj (F.obj (M Y)) ≅ (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+3⟧)
    (j : ℕ) (Y : S) :
    IsZero ((F.obj^[2*j]) (M Y)) ↔ IsZero (M ((H^[j]) Y)) :=
  (evenIteration F M H b split j Y).isZero_iff.trans
    (binomialObject_isZero_iff b 3 j _)

/-- Transfer a concrete zero/nonzero pair without assuming M preserves or reflects zero. -/
theorem even_extinction_pair
    (split : ∀ Y, F.obj (F.obj (M Y)) ≅ (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+3⟧)
    (m : ℕ) (Y : S)
    (vanishes : IsZero (M ((H^[m+1]) Y)))
    (survives : ¬ IsZero (M ((H^[m]) Y))) :
    IsZero ((F.obj^[2*(m+1)]) (M Y)) ∧ ¬ IsZero ((F.obj^[2*m]) (M Y)) :=
  ⟨(evenIteration_isZero_iff F M H b split (m+1) Y).mpr vanishes,
    fun h => survives ((evenIteration_isZero_iff F M H b split m Y).mp h)⟩
end ExternalTensor.Binomial

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Iteration.ObjectwiseSplitting ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ExternalTensor.Binomial.Objectwise
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
variable {S : Type w}

/-- Exact generic Section 4 statement, assuming only existence of each objectwise split. -/
theorem section4_objectwise (Phi : C ⥤ C) [Phi.Additive] [Phi.CommShift ℤ]
    (M : S → C) (H : S → S)
    (split : ∀ Y, Nonempty (Phi.obj (M Y) ≅ M (H Y) ⊞ (M (H Y))⟦(3 : ℤ)⟧))
    (j : ℕ) (Y : S) :
    Nonempty ((Phi.obj^[j]) (M Y) ≅
      ⨁ fun q : Fin (j+1) => ⨁ fun _ : Fin (Nat.choose j q.val) =>
        (M ((H^[j]) Y))⟦(3 : ℤ)*(q.val : ℤ)⟧) :=
  ⟨section4Iteration Phi M H (fun Y => Classical.choice (split Y)) j Y⟩

/-- Exact generic Section 6 formula, assuming only existence of each two-step split. -/
theorem section6_objectwise (F : C ⥤ C) [F.Additive] [F.CommShift ℤ]
    (M : S → C) (H : S → S) (b : ℤ)
    (split : ∀ Y, Nonempty (F.obj (F.obj (M Y)) ≅
      (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+3⟧))
    (j : ℕ) (Y : S) :
    Nonempty ((F.obj^[2*j]) (M Y) ≅
      ⨁ fun q : Fin (j+1) => ⨁ fun _ : Fin (Nat.choose j q.val) =>
        (M ((H^[j]) Y))⟦(j : ℤ)*b + 3*(q.val : ℤ)⟧) :=
  ⟨evenIteration F M H b (fun Y => Classical.choice (split Y)) j Y⟩

/-- Exact generic zero detection for the two-step formula, with all hypotheses exposed. -/
theorem section6_zero_detection (F : C ⥤ C) [F.Additive] [F.CommShift ℤ]
    (M : S → C) (H : S → S) (b : ℤ)
    (split : ∀ Y, Nonempty (F.obj (F.obj (M Y)) ≅
      (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+3⟧))
    (j : ℕ) (Y : S) :
    IsZero ((F.obj^[2*j]) (M Y)) ↔ IsZero (M ((H^[j]) Y)) :=
  evenIteration_isZero_iff F M H b (fun Y => Classical.choice (split Y)) j Y
end ExternalTensor.Binomial.Objectwise

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedIteration ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
local instance {C : Type omaU} [CategoryTheory.Category.{omaV} C] [CategoryTheory.Abelian C] : HasExt.{max omaU omaV} C := HasExt.standard C
namespace LittleFinitistic.SelectedIteration
open SelectedFixedDiagram QuadraticEncoding FiniteSelectionFamily

variable (Phi : DerivedCategory (ModuleCat (B P)) ⥤ DerivedCategory (ModuleCat (B P)))
  [Phi.Additive] [Phi.CommShift ℤ]
/- This is solely the remaining derived-tensor/stalk comparison. The realization
and exact reference cohomology have already been proved independently. -/
variable (comparison : ∀ Y : S, Phi.obj (derived Y) ≅
  SelectedTensorSplitting.object (representation Y).Evaluation)
include comparison

public def split (Y : S) : Phi.obj (derived Y) ≅ derived (H Y) ⊞ (derived (H Y))⟦(3 : ℤ)⟧ :=
  comparison Y ≪≫ FiniteSelectionFamily.realization Y

/-- The exact binomial formula, instantiated with the actual finite module family. -/
public def iteration (j : ℕ) (Y : S) :
    (Phi.obj^[j]) (derived Y) ≅
      ⨁ fun q : Fin (j+1) => ⨁ fun _ : Fin (Nat.choose j q.val) =>
        (derived ((H^[j]) Y))⟦(3 : ℤ)*(q.val : ℤ)⟧ :=
  ExternalTensor.Binomial.section4Iteration Phi derived H (split Phi comparison) j Y

private def shiftedSplit (Y : S) :
    Phi.obj (derived Y) ≅ (derived (H Y))⟦(0 : ℤ)⟧ ⊞ (derived (H Y))⟦(0+3 : ℤ)⟧ :=
  split Phi comparison Y ≪≫ biprod.mapIso (shiftZero ℤ (derived (H Y))).symm (Iso.refl _)

theorem isZero_iff (j : ℕ) (Y : S) :
    IsZero ((Phi.obj^[j]) (derived Y)) ↔ Subsingleton (selectionIterate Y.val j) := by
  rw [ExternalTensor.Binomial.iteration_isZero_iff Phi derived H 0 3 (shiftedSplit Phi comparison)]
  rw [derived_zero, iterate_val]

/-- Actual Section 2 tests give arbitrarily long finite extinction for this tensor
functor, once its stated stalk comparison is instantiated. -/
theorem extinction (m : ℕ) [NeZero m] :
    (∀ j < m, ¬ IsZero ((Phi.obj^[j]) (derived (test m)))) ∧
      IsZero ((Phi.obj^[m]) (derived (test m))) := by
  constructor
  · intro j hj hz
    have hs := (isZero_iff Phi comparison j (test m)).mp hz
    have hn := selectionIterate_test_nontrivial m j hj
    exact @not_subsingleton _ hn hs
  · exact (isZero_iff Phi comparison m (test m)).mpr (selectionIterate_test_subsingleton m)
end LittleFinitistic.SelectedIteration

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedDerivedFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
local instance {C : Type omaU} [CategoryTheory.Category.{omaV} C] [CategoryTheory.Abelian C] : HasExt.{max omaU omaV} C := HasExt.standard C
namespace LittleFinitistic.SelectedDerivedFunctor
open SelectedFixedDiagram QuadraticEncoding FiniteSelectionFamily

/-- One fixed genuine derived tensor functor, chosen before any test module. -/
public def model : BimoduleTotal.BoundedProjective ℂ (B P) SelectedRectification.bimodule :=
  BimoduleTotal.nativeProjectiveModel SelectedRectification.bimodule
    (SelectedWindow.lo-2) SelectedWindow.hi SelectedWindow.bounded SelectedWindow.verified.projective

public abbrev Phi := model.derived

/-- The previously explicit stalk-comparison premise is now discharged for the
actual fixed selecting bimodule and its actual derived tensor endofunctor. -/
public def comparison (Y : S.{0}) : Phi.obj (derived Y) ≅
    SelectedTensorSplitting.object (representation Y).Evaluation :=
  model.nativeSingleEvaluation (representation Y).Evaluation

/-- The actual full B-linear binomial formula for the genuine tensor functor. -/
public def iteration (j : ℕ) (Y : S.{0}) :
    (Phi.obj^[j]) (derived Y) ≅
      ⨁ fun q : Fin (j+1) => ⨁ fun _ : Fin (Nat.choose j q.val) =>
        (derived ((H^[j]) Y))⟦(3 : ℤ)*(q.val : ℤ)⟧ :=
  SelectedIteration.iteration Phi comparison j Y

theorem isZero_iff (j : ℕ) (Y : S.{0}) :
    IsZero ((Phi.obj^[j]) (derived Y)) ↔ Subsingleton (selectionIterate Y.val j) :=
  SelectedIteration.isZero_iff Phi comparison j Y

/-- Exact arbitrarily long finite extinction for one fixed actual tensor functor. -/
theorem extinction (m : ℕ) [NeZero m] :
    (∀ j < m, ¬ IsZero ((Phi.obj^[j]) (derived (test m)))) ∧
      IsZero ((Phi.obj^[m]) (derived (test m))) :=
  SelectedIteration.extinction Phi comparison m
end LittleFinitistic.SelectedDerivedFunctor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedShiftedRealization ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
local instance {C : Type omaU} [CategoryTheory.Category.{omaV} C] [CategoryTheory.Abelian C] : HasExt.{max omaU omaV} C := HasExt.standard C
namespace LittleFinitistic.SelectedShiftedRealization
open SelectedFixedDiagram QuadraticEncoding SelectedOrdinaryAlgebra
local instance {C D} [CategoryTheory.Category C] [CategoryTheory.Category D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (F : CategoryTheory.Functor C D) [CategoryTheory.Functor.PreservesZeroMorphisms F] [CategoryTheory.Limits.PreservesBiproductsOfShape CategoryTheory.Limits.WalkingPair F] : CategoryTheory.Limits.PreservesBinaryBiproducts F := CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBiproducts F

/-- The actual shifted selecting bimodule, with its full B actions. -/
public abbrev shifted := SelectedRectification.bimodule⟦b⟧

public def model : BimoduleTotal.BoundedProjective ℂ (B P) shifted where
  lower := -(length : ℤ)
  upper := 0
  bounded := OrdinarySimulation.shifted_support _ b length a endpoints support
  projective n := by
    exact SelectedOrdinaryAlgebra.term_projective (n+b)

public abbrev G := model.derived

/-- Tensoring a selected stalk by the shifted fixed bimodule shifts the already
verified full B-linear tensor complex. -/
public def comparison (Y : FiniteSelectionFamily.S.{0}) :
    G.obj (FiniteSelectionFamily.derived Y) ≅
      (SelectedTensorSplitting.object (FiniteSelectionFamily.representation Y).Evaluation)⟦b⟧ :=
  model.nativeSingleEvaluation (FiniteSelectionFamily.representation Y).Evaluation ≪≫
    DerivedCategory.Q.mapIso
      ((((BimoduleBalancedTensor.functor ℂ (B P)
        (FiniteSelectionFamily.representation Y).Evaluation).mapHomologicalComplex (.up ℤ)).commShiftIso b).app
          SelectedRectification.bimodule) ≪≫
    (DerivedCategory.Q.commShiftIso b).app _

/-- The concrete two summands for one application of the actual shifted tensor. -/
public def realizationNested (Y : FiniteSelectionFamily.S.{0}) :
    G.obj (FiniteSelectionFamily.derived Y) ≅
      (FiniteSelectionFamily.derived (FiniteSelectionFamily.H Y))⟦b⟧ ⊞
        ((FiniteSelectionFamily.derived (FiniteSelectionFamily.H Y))⟦(3 : ℤ)⟧)⟦b⟧ :=
  comparison Y ≪≫ (shiftFunctor _ b).mapIso (FiniteSelectionFamily.realization Y) ≪≫
    (shiftFunctor _ b).mapBiprod _ _

/-- The source convention places the two summands in shifts b and b+3. -/
public def realization (Y : FiniteSelectionFamily.S.{0}) :
    G.obj (FiniteSelectionFamily.derived Y) ≅
      (FiniteSelectionFamily.derived (FiniteSelectionFamily.H Y))⟦b⟧ ⊞
        (FiniteSelectionFamily.derived (FiniteSelectionFamily.H Y))⟦b+3⟧ :=
  realizationNested Y ≪≫ biprod.mapIso (Iso.refl _)
    ((shiftAdd _ (3 : ℤ) b).symm ≪≫ eqToIso (by rw [add_comm (3 : ℤ) b]))

public def iteration (j : ℕ) (Y : FiniteSelectionFamily.S.{0}) :
    (G.obj^[j]) (FiniteSelectionFamily.derived Y) ≅
      ExternalTensor.Binomial.binomialObject b 3 j
        (FiniteSelectionFamily.derived ((FiniteSelectionFamily.H^[j]) Y)) :=
  ExternalTensor.Binomial.binomialIteration G FiniteSelectionFamily.derived
    FiniteSelectionFamily.H b 3 realization j Y

theorem isZero_iff (j : ℕ) (Y : FiniteSelectionFamily.S.{0}) :
    IsZero ((G.obj^[j]) (FiniteSelectionFamily.derived Y)) ↔
      Subsingleton (selectionIterate Y.val j) :=
  (ExternalTensor.Binomial.iteration_isZero_iff G FiniteSelectionFamily.derived
    FiniteSelectionFamily.H b 3 realization j Y).trans
    ((FiniteSelectionFamily.derived_zero _).trans
      (by rw [FiniteSelectionFamily.iterate_val]))

theorem extinction (m : ℕ) [NeZero m] :
    (∀ j < m, ¬ IsZero ((G.obj^[j]) (FiniteSelectionFamily.derived (FiniteSelectionFamily.test m)))) ∧
      IsZero ((G.obj^[m]) (FiniteSelectionFamily.derived (FiniteSelectionFamily.test m))) := by
  constructor
  · intro j hj hz
    have hs := (isZero_iff j (FiniteSelectionFamily.test m)).mp hz
    exact @not_subsingleton _ (selectionIterate_test_nontrivial m j hj) hs
  · exact (isZero_iff m (FiniteSelectionFamily.test m)).mpr (selectionIterate_test_subsingleton m)
end LittleFinitistic.SelectedShiftedRealization

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedOrdinaryResolution ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedOrdinaryResolution
open SelectedOrdinaryAlgebra

/-- The one fixed genuine D-bimodule resolution Q_X used by the source. -/
public abbrev complex := OrdinarySimulation.XResolution.complex SelectedRectification.bimodule a length
public abbrev target := OrdinarySimulation.XResolution.ordinaryXObject SelectedRectification.bimodule a length
public abbrev augmentation := OrdinarySimulation.XResolution.augmentationToX
  SelectedRectification.bimodule a length

theorem augmentation_quasiIso : QuasiIso augmentation :=
  OrdinarySimulation.XResolution.augmentationToX_quasiIso SelectedRectification.bimodule a length

theorem right_projective (n : ℤ) : Module.Projective Dᵐᵒᵖ
    (BimoduleCoefficients ℂ D D (complex.X n)) :=
  OrdinarySimulation.XResolution.right_projective SelectedRectification.bimodule a length n

theorem bounded (n : ℤ) (hn : n < -(length : ℤ) ∨ 0 < n) : IsZero (complex.X n) :=
  OrdinarySimulation.XResolution.vanishes SelectedRectification.bimodule a length n hn

local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- Tensor via the actual bounded right-projective Q_X, with the left D-action retained. -/
public abbrev derived := OrdinarySimulation.XResolution.derivedTensor SelectedRectification.bimodule a length
public abbrev comparison := OrdinarySimulation.XResolution.derivedTensorComparison
  SelectedRectification.bimodule a length
end LittleFinitistic.SelectedOrdinaryResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.Bar ===
section
namespace OAI

open scoped TensorProduct
open TensorProduct
noncomputable section
namespace DerivedBar
universe u
variable (k A N : Type u) [Field k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- The augmented bar terms: term 0 is N; term (n+1) is A ⊗ term n. -/
public abbrev term : ℕ → ModuleCat k
  | 0 => ModuleCat.of k N
  | n+1 => ModuleCat.of k (A ⊗[k] term n)

public instance termModule : (n : ℕ) → Module A (term k A N n)
  | 0 => inferInstanceAs (Module A N)
  | n+1 => inferInstanceAs (Module A (A ⊗[k] term k A N n))

public instance termTower : (n : ℕ) → IsScalarTower k A (term k A N n)
  | 0 => inferInstanceAs (IsScalarTower k A N)
  | n+1 => inferInstanceAs (IsScalarTower k A (A ⊗[k] term k A N n))


/-- Multiplication/action on the first two positions of an augmented bar word. -/
public def action (M : Type u) [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] : A ⊗[k] M →ₗ[A] M :=
  { (TensorProduct.lift (Algebra.lsmul k k M).toLinearMap).toAddHom with
    map_smul' := by
      intro a z
      induction z using _oai_tp_inductionOn with
      | tmul b m => simp [TensorProduct.smul_tmul']
      | add x y hx hy => simp_all [smul_add] }

@[simp] theorem action_tmul (M : Type u) [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] (a : A) (m : M) :
    action k A M (a ⊗ₜ[k] m) = a • m := rfl

/-- Recursive alternating face differential. No A-flatness of N is required. -/
public def differential : (n : ℕ) → term k A N (n+1) →ₗ[A] term k A N n
  | 0 => action k A N
  | n+1 => action k A (term k A N (n+1)) -
      AlgebraTensorModule.lTensor A A ((differential n).restrictScalars k)

@[simp] theorem differential_zero_tmul (a : A) (z : N) :
    differential k A N 0 (a ⊗ₜ[k] z) = a • z := rfl

@[simp] theorem differential_succ_tmul (n : ℕ) (a : A) (z : term k A N (n+1)) :
    differential k A N (n+1) (a ⊗ₜ[k] z) =
      a • z - a ⊗ₜ[k] differential k A N n z := rfl

/-- The actual bar differential squares to zero in every degree. -/
theorem differential_sq (n : ℕ) :
    (differential k A N n).comp (differential k A N (n+1)) = 0 := by
  induction n with
  | zero =>
    apply AlgebraTensorModule.ext
    intro a z
    change differential k A N 0 (differential k A N 1 (a ⊗ₜ[k] z)) = 0
    rw [differential_succ_tmul k A N 0 a z, map_sub, map_smul,
      differential_zero_tmul k A N a (differential k A N 0 z), sub_self]
  | succ n ih =>
    apply AlgebraTensorModule.ext
    intro a z
    have hz := LinearMap.congr_fun ih z
    change differential k A N n (differential k A N (n+1) z) = 0 at hz
    change differential k A N (n+1) (differential k A N (n+2) (a ⊗ₜ[k] z)) = 0
    rw [differential_succ_tmul k A N (n+1) a z, map_sub, map_smul,
      differential_succ_tmul k A N n a (differential k A N (n+1) z), hz,
      TensorProduct.tmul_zero, sub_zero, sub_self]

/-- Unit insertion; this is k-linear, generally not A-linear. -/
public def contraction (n : ℕ) : term k A N n →ₗ[k] term k A N (n+1) :=
  TensorProduct.mk k A (term k A N n) 1

omit [Module A N] [IsScalarTower k A N] in
@[simp] theorem contraction_apply (n : ℕ) (z : term k A N n) :
    contraction k A N n z = 1 ⊗ₜ[k] z := rfl

/-- The augmented degree-zero contraction identity. -/
theorem contraction_zero (z : N) :
    differential k A N 0 (contraction k A N 0 z) = z := by
  change (1 : A) • z = z
  exact one_smul A z

/-- Contracting homotopy in every positive augmented degree. -/
theorem contraction_identity (n : ℕ) (z : term k A N (n+1)) :
    differential k A N (n+1) (contraction k A N (n+1) z) +
      contraction k A N n (differential k A N n z) = z := by
  change differential k A N (n+1) (1 ⊗ₜ[k] z) + 1 ⊗ₜ[k] differential k A N n z = z
  rw [differential_succ_tmul k A N n 1 z, one_smul, sub_add_cancel]

/-- Exactness of the augmented absolute bar complex as actual A-linear maps. -/
theorem differential_exact (n : ℕ) :
    LinearMap.range (differential k A N (n+1)) =
      LinearMap.ker (differential k A N n) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact LinearMap.congr_fun (differential_sq k A N n) z
  · intro z hz
    refine ⟨contraction k A N (n+1) z, ?_⟩
    have h := contraction_identity k A N n z
    have hz' : differential k A N n z = 0 := hz
    simpa [hz'] using h

/-- The augmented chain complex, including N at homological degree zero. -/
public def augmentedComplex : ChainComplex (ModuleCat A) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of A (term k A N n))
    (fun n => ModuleCat.ofHom (differential k A N n))
    (fun n => by exact ModuleCat.hom_ext (differential_sq k A N n))

/-- The unaugmented absolute bar complex, degree n = A ⊗ A^⊗n ⊗ N. -/
public def complex : ChainComplex (ModuleCat A) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of A (term k A N (n+1)))
    (fun n => ModuleCat.ofHom (differential k A N (n+1)))
    (fun n => by exact ModuleCat.hom_ext (differential_sq k A N (n+1)))


open CategoryTheory CategoryTheory.Limits

/-- Every unaugmented bar term is free as a left A-module, even for noncommutative A. -/
public instance term_free (n : ℕ) : Module.Free A (term k A N (n+1)) :=
  Module.Free.of_basis (Algebra.TensorProduct.basis A (Module.Free.chooseBasis k (term k A N n)))

public instance complex_projective (n : ℕ) : Projective ((complex k A N).X n) := by
  change Projective (ModuleCat.of A (term k A N (n+1)))
  exact inferInstance

/-- Surjectivity of the bar augmentation, witnessed by insertion of 1. -/
theorem augmentation_surjective : Function.Surjective (differential k A N 0) := by
  intro z
  exact ⟨contraction k A N 0 z, contraction_zero k A N z⟩

/-- The bar augmentation as a chain map to N concentrated in degree zero. -/
public def augmentation : complex k A N ⟶ (ChainComplex.single₀ (ModuleCat A)).obj (ModuleCat.of A N) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom (differential k A N 0), by
      change ModuleCat.ofHom (differential k A N 1) ≫
        ModuleCat.ofHom (differential k A N 0) = 0
      exact ModuleCat.hom_ext (differential_sq k A N 0)⟩

/-- All positive-degree homology of the unaugmented bar complex vanishes. -/
theorem complex_exactAt_succ (n : ℕ) : (complex k A N).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+1+1) (n+1) n (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  simpa only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
    complex, ChainComplex.of_d, ModuleCat.hom_ofHom] using! differential_exact k A N (n+1)

/-- Exactness at the augmentation term, stated in the abelian category of A-modules. -/
theorem augmentation_exact :
    (ShortComplex.mk ((complex k A N).d 1 0) (ModuleCat.ofHom (differential k A N 0))
      (ModuleCat.hom_ext (differential_sq k A N 0))).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  exact differential_exact k A N 0

public instance augmentation_epi : Epi (ModuleCat.ofHom (differential k A N 0)) :=
  (ModuleCat.epi_iff_surjective _).mpr (augmentation_surjective k A N)

/-- The absolute algebra bar augmentation is a genuine quasi-isomorphism. -/
public instance augmentation_quasiIso : QuasiIso (augmentation k A N) := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · dsimp [augmentation]
      exact ⟨augmentation_exact k A N, augmentation_epi k A N⟩
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · exact complex_exactAt_succ k A N n
    · apply ChainComplex.exactAt_succ_single_obj

/-- Explicit free absolute bar resolution, packaged for derived functor computations. -/
public def projectiveResolution : ProjectiveResolution (ModuleCat.of A N) where
  complex := complex k A N
  π := augmentation k A N
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TwoSided ===
section
namespace OAI
open scoped TensorProduct
open TensorProduct CategoryTheory
noncomputable section

namespace DerivedBar
namespace FreeBaseChange
universe u
variable {k A D : Type u} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
variable (f : A →ₐ[k] D)
variable (V W U : Type u) [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

/-- Replace only the free leading algebra coefficient along f. -/
public def coefficient : A ⊗[k] V →ₗ[k] D ⊗[k] V :=
  TensorProduct.map f.toLinearMap LinearMap.id

@[simp] theorem coefficient_tmul (a : A) (v : V) :
    coefficient f V (a ⊗ₜ[k] v) = f a ⊗ₜ[k] v := rfl

/-- Coefficient change intertwines the two regular left actions. -/
theorem coefficient_smul (a : A) (z : A ⊗[k] V) :
    coefficient f V (a • z) = f a • coefficient f V z := by
  induction z using _oai_tp_inductionOn with
  | tmul b v => simp [TensorProduct.smul_tmul', map_mul]
  | add x y hx hy => simp_all [smul_add]

/-- Scalar extension of a morphism between explicitly free A-modules. -/
public def map (h : A ⊗[k] V →ₗ[A] A ⊗[k] W) : D ⊗[k] V →ₗ[D] D ⊗[k] W :=
  (action k D (D ⊗[k] W)).comp
    (AlgebraTensorModule.lTensor D D
      ((coefficient f W).comp ((h.restrictScalars k).comp (TensorProduct.mk k A V 1))))

@[simp] theorem map_tmul (h : A ⊗[k] V →ₗ[A] A ⊗[k] W) (d : D) (v : V) :
    map f V W h (d ⊗ₜ[k] v) = d • coefficient f W (h (1 ⊗ₜ[k] v)) := rfl

/-- Extension commutes with the map on arbitrary free tensors, not just generators. -/
theorem map_coefficient (h : A ⊗[k] V →ₗ[A] A ⊗[k] W) (z : A ⊗[k] V) :
    map f V W h (coefficient f V z) = coefficient f W (h z) := by
  induction z using _oai_tp_inductionOn with
  | tmul a v =>
    rw [coefficient_tmul, map_tmul]
    have hz : a ⊗ₜ[k] v = a • ((1 : A) ⊗ₜ[k] v) := by
      simp [TensorProduct.smul_tmul']
    rw [hz, h.map_smul, coefficient_smul]
  | add x y hx hy => simp_all

/-- Composition of actual free-module maps is preserved by extension. -/
theorem map_comp (h : A ⊗[k] V →ₗ[A] A ⊗[k] W)
    (g : A ⊗[k] W →ₗ[A] A ⊗[k] U) :
    map f V U (g.comp h) = (map f W U g).comp (map f V W h) := by
  apply AlgebraTensorModule.ext
  intro d v
  change d • coefficient f U (g (h (1 ⊗ₜ[k] v))) =
    map f W U g (d • coefficient f W (h (1 ⊗ₜ[k] v)))
  rw [LinearMap.map_smul, map_coefficient]

@[simp] theorem map_zero : map f V W 0 = 0 := by
  apply AlgebraTensorModule.ext
  intro d v
  simp only [map_tmul, LinearMap.zero_apply, _root_.map_zero, smul_zero]

@[simp] theorem map_id : map f V V LinearMap.id = LinearMap.id := by
  apply AlgebraTensorModule.ext
  intro d v
  simp [map_tmul, TensorProduct.smul_tmul']

end FreeBaseChange

universe u
variable (k A D N : Type u) [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable (f : A →ₐ[k] D)

/-- The two-sided absolute bar differential after changing the free coefficient A to D. -/
public def twoSidedDifferential (n : ℕ) :
    D ⊗[k] term k A N (n+1) →ₗ[D] D ⊗[k] term k A N n :=
  FreeBaseChange.map f _ _ (differential k A N (n+1))

/-- The endpoint face minus the remaining absolute bar faces, with their actual signs. -/
theorem twoSidedDifferential_tmul (n : ℕ) (d : D) (z : term k A N (n+1)) :
    twoSidedDifferential k A D N f n (d ⊗ₜ[k] z) =
      d • FreeBaseChange.coefficient f (term k A N n) z -
        d ⊗ₜ[k] differential k A N n z := by
  unfold twoSidedDifferential
  rw [FreeBaseChange.map_tmul, differential_succ_tmul k A N n 1 z,
    one_smul, map_sub, FreeBaseChange.coefficient_tmul, map_one, smul_sub,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem twoSidedDifferential_sq (n : ℕ) :
    (twoSidedDifferential k A D N f n).comp
      (twoSidedDifferential k A D N f (n+1)) = 0 := by
  unfold twoSidedDifferential
  rw [← FreeBaseChange.map_comp, differential_sq, FreeBaseChange.map_zero]

/-- Actual D-linear two-sided bar complex with degree-n term D ⊗_k A^⊗n ⊗_k N. -/
public def twoSidedComplex : ChainComplex (ModuleCat D) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of D (D ⊗[k] term k A N n))
    (fun n => ModuleCat.ofHom (twoSidedDifferential k A D N f n))
    (fun n => ModuleCat.hom_ext (twoSidedDifferential_sq k A D N f n))
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.Balanced ===
section
namespace OAI
open scoped TensorProduct
open TensorProduct CategoryTheory
noncomputable section

namespace DerivedBar.Balanced
universe u
variable {k A D : Type u} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
variable (f : A →ₐ[k] D)
variable (V : Type u) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- The balancing relations for the right A-action d·a = d*f(a). -/
public def relations : Submodule D (D ⊗[k] V) :=
  Submodule.span D {z | ∃ (d : D) (a : A) (v : V),
    z = (d * f a) ⊗ₜ[k] v - d ⊗ₜ[k] (a • v)}

/-- Noncommutative balanced tensor D ⊗_A V, presented using tensors over the field. -/
public abbrev tensor := (D ⊗[k] V) ⧸ relations f V

/-- Its canonical D-linear quotient map. -/
public def quotient : D ⊗[k] V →ₗ[D] tensor f V := (relations f V).mkQ

omit [IsScalarTower k A V] in
/-- The defining balanced relation, as an equality in the actual quotient module. -/
theorem balanced (d : D) (a : A) (v : V) :
    quotient f V ((d*f a) ⊗ₜ[k] v) = quotient f V (d ⊗ₜ[k] (a • v)) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨d, a, v, rfl⟩)

section Maps
variable (W U : Type u) [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  [AddCommGroup U] [Module k U] [Module A U] [IsScalarTower k A U]

/-- Balanced tensor acts on all A-linear maps. -/
theorem map_relations (h : V →ₗ[A] W) : relations f V ≤
    ((quotient f W).comp (AlgebraTensorModule.lTensor D D (h.restrictScalars k))).ker := by
  apply Submodule.span_le.mpr
  rintro z ⟨d, a, v, rfl⟩
  change quotient f W ((AlgebraTensorModule.lTensor D D (h.restrictScalars k))
    ((d*f a) ⊗ₜ[k] v - d ⊗ₜ[k] (a • v))) = 0
  simp only [map_sub, AlgebraTensorModule.lTensor_tmul, LinearMap.coe_restrictScalars,
    LinearMap.map_smul]
  rw [balanced, sub_self]

public def map (h : V →ₗ[A] W) : tensor f V →ₗ[D] tensor f W :=
  (relations f V).liftQ
    ((quotient f W).comp (AlgebraTensorModule.lTensor D D (h.restrictScalars k)))
    (map_relations f V W h)

@[simp] theorem map_quotient_tmul (h : V →ₗ[A] W) (d : D) (v : V) :
    map f V W h (quotient f V (d ⊗ₜ[k] v)) = quotient f W (d ⊗ₜ[k] h v) := rfl

/-- Composition preservation for the actual balanced tensor, proved from its quotient presentation. -/
theorem map_comp (h : V →ₗ[A] W) (g : W →ₗ[A] U) :
    map f V U (g.comp h) = (map f W U g).comp (map f V W h) := by
  apply (relations f V).linearMap_qext
  apply AlgebraTensorModule.ext
  intro d v
  rfl

@[simp] theorem map_zero : map f V W 0 = 0 := by
  apply (relations f V).linearMap_qext
  apply AlgebraTensorModule.ext
  intro d v
  change quotient f W (d ⊗ₜ[k] (0 : W)) = 0
  rw [TensorProduct.tmul_zero, _root_.map_zero]

@[simp] theorem map_id : map f V V LinearMap.id = LinearMap.id := by
  apply (relations f V).linearMap_qext
  apply AlgebraTensorModule.ext
  intro d v
  rfl
end Maps

variable (W : Type u) [AddCommGroup W] [Module k W]

/-- Evaluation of D ⊗_k (A ⊗_k W) on the two leading coefficients. -/
public def collapse : D ⊗[k] (A ⊗[k] W) →ₗ[D] D ⊗[k] W :=
  (DerivedBar.action k D (D ⊗[k] W)).comp
    (AlgebraTensorModule.lTensor D D (FreeBaseChange.coefficient f W))

@[simp] theorem collapse_tmul (d : D) (z : A ⊗[k] W) :
    collapse f W (d ⊗ₜ[k] z) = d • FreeBaseChange.coefficient f W z := rfl

/-- The evaluation kills all balancing relations, without commutativity of A or D. -/
theorem relations_le_ker_collapse : relations f (A ⊗[k] W) ≤ (collapse f W).ker := by
  apply Submodule.span_le.mpr
  rintro z ⟨d, a, v, rfl⟩
  change collapse f W ((d*f a) ⊗ₜ[k] v - d ⊗ₜ[k] (a • v)) = 0
  rw [map_sub, collapse_tmul, collapse_tmul, FreeBaseChange.coefficient_smul,
    mul_smul, sub_self]

/-- Descent of coefficient evaluation to the balanced tensor. -/
public def descend : tensor f (A ⊗[k] W) →ₗ[D] D ⊗[k] W :=
  (relations f (A ⊗[k] W)).liftQ (collapse f W) (relations_le_ker_collapse f W)

/-- The inverse inserts a unit A coefficient before taking the balanced quotient. -/
public def insert : D ⊗[k] W →ₗ[D] tensor f (A ⊗[k] W) :=
  (quotient f (A ⊗[k] W)).comp
    (AlgebraTensorModule.lTensor D D (TensorProduct.mk k A W 1))

@[simp] theorem descend_quotient (z : D ⊗[k] (A ⊗[k] W)) :
    descend f W (quotient f (A ⊗[k] W) z) = collapse f W z := rfl

@[simp] theorem insert_tmul (d : D) (w : W) :
    insert f W (d ⊗ₜ[k] w) = quotient f (A ⊗[k] W) (d ⊗ₜ[k] (1 ⊗ₜ[k] w)) := rfl

/-- One inverse identity of the actual balanced free-module tensor equivalence. -/
theorem descend_insert : (descend f W).comp (insert f W) = LinearMap.id := by
  apply AlgebraTensorModule.ext
  intro d w
  simp [LinearMap.comp_apply, TensorProduct.smul_tmul']

/-- The other inverse identity follows from balancing, not from flatness. -/
theorem insert_descend : (insert f W).comp (descend f W) = LinearMap.id := by
  apply (relations f (A ⊗[k] W)).linearMap_qext
  apply AlgebraTensorModule.ext
  intro d z
  induction z using _oai_tp_inductionOn with
  | add x y hx hy => simp_all [TensorProduct.tmul_add]
  | tmul a w =>
    change insert f W (collapse f W (d ⊗ₜ[k] (a ⊗ₜ[k] w))) =
      quotient f (A ⊗[k] W) (d ⊗ₜ[k] (a ⊗ₜ[k] w))
    rw [collapse_tmul, FreeBaseChange.coefficient_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, insert_tmul, balanced]
    simp [TensorProduct.smul_tmul']

/-- The standard identification D ⊗_A (A ⊗_k W) ≅ D ⊗_k W for arbitrary algebras. -/
public def freeEquiv : tensor f (A ⊗[k] W) ≃ₗ[D] D ⊗[k] W :=
  LinearEquiv.ofLinearMap (descend f W) (insert f W) (descend_insert f W) (insert_descend f W)

end DerivedBar.Balanced

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTensor ===
section
namespace OAI
open scoped TensorProduct
open TensorProduct
noncomputable section

namespace DerivedBar.BimoduleTensor
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [IsScalarTower k D X]
variable (V : Type u) [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]

/-- Noncommutative balancing relations for an arbitrary (D,D)-bimodule X. -/
public def relations : Submodule D (X ⊗[k] V) :=
  Submodule.span D {z | ∃ (x : X) (d : D) (v : V),
    z = (MulOpposite.op d • x) ⊗ₜ[k] v - x ⊗ₜ[k] (d • v)}

/-- Genuine balanced X ⊗_D V, with its exterior left D-action. -/
public abbrev tensor := (X ⊗[k] V) ⧸ relations k D X V

public def quotient : X ⊗[k] V →ₗ[D] tensor k D X V := (relations k D X V).mkQ

omit [IsScalarTower k D V] in
theorem balanced (x : X) (d : D) (v : V) :
    quotient k D X V ((MulOpposite.op d • x) ⊗ₜ[k] v) =
      quotient k D X V (x ⊗ₜ[k] (d • v)) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨x, d, v, rfl⟩)

section Maps
variable (W U : Type u) [AddCommGroup W] [Module k W] [Module D W] [IsScalarTower k D W]
  [AddCommGroup U] [Module k U] [Module D U] [IsScalarTower k D U]

theorem map_relations (h : V →ₗ[D] W) : relations k D X V ≤
    ((quotient k D X W).comp (AlgebraTensorModule.lTensor D X (h.restrictScalars k))).ker := by
  apply Submodule.span_le.mpr
  rintro z ⟨x, d, v, rfl⟩
  change quotient k D X W ((AlgebraTensorModule.lTensor D X (h.restrictScalars k))
    ((MulOpposite.op d • x) ⊗ₜ[k] v - x ⊗ₜ[k] (d • v))) = 0
  simp only [map_sub, AlgebraTensorModule.lTensor_tmul, LinearMap.coe_restrictScalars,
    LinearMap.map_smul]
  rw [balanced, sub_self]

public def map (h : V →ₗ[D] W) : tensor k D X V →ₗ[D] tensor k D X W :=
  (relations k D X V).liftQ
    ((quotient k D X W).comp (AlgebraTensorModule.lTensor D X (h.restrictScalars k)))
    (map_relations k D X V W h)

@[simp] theorem map_quotient (h : V →ₗ[D] W) (x : X) (v : V) :
    map k D X V W h (quotient k D X V (x ⊗ₜ[k] v)) =
      quotient k D X W (x ⊗ₜ[k] h v) := rfl

theorem map_comp (h : V →ₗ[D] W) (g : W →ₗ[D] U) :
    map k D X V U (g.comp h) = (map k D X W U g).comp (map k D X V W h) := by
  apply (relations k D X V).linearMap_qext
  apply AlgebraTensorModule.ext
  intro x v
  rfl

@[simp] theorem map_zero : map k D X V W 0 = 0 := by
  apply (relations k D X V).linearMap_qext
  apply AlgebraTensorModule.ext
  intro x v
  change quotient k D X W (x ⊗ₜ[k] (0 : W)) = 0
  rw [TensorProduct.tmul_zero, _root_.map_zero]

@[simp] theorem map_id : map k D X V V LinearMap.id = LinearMap.id := by
  apply (relations k D X V).linearMap_qext
  apply AlgebraTensorModule.ext
  intro x v
  rfl

theorem map_add (h g : V →ₗ[D] W) :
    map k D X V W (h+g) = map k D X V W h + map k D X V W g := by
  apply (relations k D X V).linearMap_qext
  apply AlgebraTensorModule.ext
  intro x v
  change quotient k D X W (x ⊗ₜ[k] (h v + g v)) =
    quotient k D X W (x ⊗ₜ[k] h v) + quotient k D X W (x ⊗ₜ[k] g v)
  rw [TensorProduct.tmul_add, _root_.map_add]
end Maps

variable [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k Dᵐᵒᵖ X]

/-- The bimodule right action, bilinear over the field. -/
public def rightMul : X →ₗ[k] D →ₗ[k] X where
  toFun x :=
    { toFun := fun d => MulOpposite.op d • x
      map_add' := by intro a b; simp [add_smul]
      map_smul' := by intro c d; simp [MulOpposite.op_smul, smul_assoc] }
  map_add' := by intro x y; ext d; simp [smul_add]
  map_smul' := by intro c x; ext d; simp [smul_comm (MulOpposite.op d) c]

/-- Multiplication X ⊗_k D → X respects the arbitrary exterior D-action. -/
public def rightAction : X ⊗[k] D →ₗ[D] X :=
  { (TensorProduct.lift (rightMul k D X)).toAddHom with
    map_smul' := by
      intro a z
      induction z using _oai_tp_inductionOn with
      | tmul x d =>
        change (TensorProduct.lift (rightMul k D X)) (a • (x ⊗ₜ[k] d)) =
          a • ((TensorProduct.lift (rightMul k D X)) (x ⊗ₜ[k] d))
        rw [TensorProduct.smul_tmul']
        exact (smul_comm a (MulOpposite.op d) x).symm
      | add v w hv hw => simp_all [smul_add] }

@[simp] theorem rightAction_tmul (x : X) (d : D) :
    rightAction k D X (x ⊗ₜ[k] d) = MulOpposite.op d • x := rfl

variable (W : Type u) [AddCommGroup W] [Module k W]

/-- Collapse the first two slots using the right D-action on X. -/
public def collapse : X ⊗[k] (D ⊗[k] W) →ₗ[D] X ⊗[k] W :=
  { ((TensorProduct.map ((rightAction k D X).restrictScalars k) LinearMap.id).comp
      (TensorProduct.assoc k X D W).symm.toLinearMap).toAddHom with
    map_smul' := by
      intro a z
      induction z using _oai_tp_inductionOn with
      | tmul x v =>
        induction v using _oai_tp_inductionOn with
        | tmul d w =>
          rw [TensorProduct.smul_tmul']
          change (MulOpposite.op d • (a • x)) ⊗ₜ[k] w =
            a • ((MulOpposite.op d • x) ⊗ₜ[k] w)
          rw [TensorProduct.smul_tmul', ← smul_comm a (MulOpposite.op d) x]
        | add v w hv hw => simp_all [TensorProduct.tmul_add, smul_add]
      | add v w hv hw => simp_all [smul_add] }

@[simp] theorem collapse_tmul (x : X) (d : D) (w : W) :
    collapse k D X W (x ⊗ₜ[k] (d ⊗ₜ[k] w)) = (MulOpposite.op d • x) ⊗ₜ[k] w := rfl

/-- The collapse descends through the actual balancing relations. -/
theorem relations_le_ker_collapse : relations k D X (D ⊗[k] W) ≤ (collapse k D X W).ker := by
  apply Submodule.span_le.mpr
  rintro z ⟨x, d, v, rfl⟩
  change collapse k D X W ((MulOpposite.op d • x) ⊗ₜ[k] v - x ⊗ₜ[k] (d • v)) = 0
  induction v using _oai_tp_inductionOn with
  | tmul a w =>
    rw [_root_.map_sub, collapse_tmul, TensorProduct.smul_tmul', smul_eq_mul, collapse_tmul]
    simp [← mul_smul, ← MulOpposite.op_mul]
  | add v w hv hw =>
    simp only [TensorProduct.tmul_add, smul_add, _root_.map_sub, _root_.map_add] at *
    rw [sub_eq_zero.mp hv, sub_eq_zero.mp hw, sub_self]

public def descend : tensor k D X (D ⊗[k] W) →ₗ[D] X ⊗[k] W :=
  (relations k D X (D ⊗[k] W)).liftQ (collapse k D X W) (relations_le_ker_collapse k D X W)

public def insert : X ⊗[k] W →ₗ[D] tensor k D X (D ⊗[k] W) :=
  (quotient k D X (D ⊗[k] W)).comp
    (AlgebraTensorModule.lTensor D X (TensorProduct.mk k D W 1))

@[simp] theorem descend_quotient (z : X ⊗[k] (D ⊗[k] W)) :
    descend k D X W (quotient k D X (D ⊗[k] W) z) = collapse k D X W z := rfl

omit [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k Dᵐᵒᵖ X] in
@[simp] theorem insert_tmul (x : X) (w : W) :
    insert k D X W (x ⊗ₜ[k] w) = quotient k D X (D ⊗[k] W) (x ⊗ₜ[k] (1 ⊗ₜ[k] w)) := rfl

theorem descend_insert : (descend k D X W).comp (insert k D X W) = LinearMap.id := by
  apply AlgebraTensorModule.ext
  intro x w
  simp only [LinearMap.comp_apply, insert_tmul, descend_quotient, collapse_tmul,
    MulOpposite.op_one, one_smul, LinearMap.id_apply]

theorem insert_descend : (insert k D X W).comp (descend k D X W) = LinearMap.id := by
  apply (relations k D X (D ⊗[k] W)).linearMap_qext
  apply AlgebraTensorModule.ext
  intro x v
  induction v using _oai_tp_inductionOn with
  | tmul d w =>
    change insert k D X W (collapse k D X W (x ⊗ₜ[k] (d ⊗ₜ[k] w))) =
      quotient k D X (D ⊗[k] W) (x ⊗ₜ[k] (d ⊗ₜ[k] w))
    rw [collapse_tmul, insert_tmul, balanced]
    simp [TensorProduct.smul_tmul']
  | add v w hv hw => simp_all [TensorProduct.tmul_add]

/-- Genuine X ⊗_D (D ⊗_k W) ≅ X ⊗_k W, with no flatness of X. -/
public def freeEquiv : tensor k D X (D ⊗[k] W) ≃ₗ[D] X ⊗[k] W :=
  LinearEquiv.ofLinearMap (descend k D X W) (insert k D X W)
    (descend_insert k D X W) (insert_descend k D X W)
end DerivedBar.BimoduleTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleDerived ===
section
namespace OAI
open CategoryTheory
noncomputable section

namespace DerivedBar.BimoduleTensor
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]

/-- The canonical field action on a left D-module. -/
public abbrev scalarModule (V : ModuleCat.{u} D) : Module k V := Module.compHom V (algebraMap k D)

local instance (V : ModuleCat.{u} D) : Module k V := scalarModule k D V
local instance (V : ModuleCat.{u} D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- Actual balanced tensor by the arbitrary bimodule X, as an additive endofunctor. -/
public def tensorFunctor : ModuleCat.{u} D ⥤ ModuleCat.{u} D where
  obj V := ModuleCat.of D (tensor k D X V)
  map h := ModuleCat.ofHom (map k D X _ _ h.hom)
  map_id V := ModuleCat.hom_ext (map_id k D X V)
  map_comp h g := ModuleCat.hom_ext (map_comp k D X _ _ _ h.hom g.hom)

public instance tensorFunctor_additive : (tensorFunctor k D X).Additive where
  map_add := by
    intro V W h g
    exact ModuleCat.hom_ext (map_add k D X _ _ h.hom g.hom)

/-- Tensor of X with the verified absolute bar projective resolution.
This construction applies the genuine balanced functor to every differential. -/
public def resolvedTensor (N : ModuleCat.{u} D) : ChainComplex (ModuleCat.{u} D) ℕ :=
  ((tensorFunctor k D X).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (DerivedBar.projectiveResolution k D N).complex

/-- The explicit projective bar resolution computes actual derived tensor on modules,
via mathlib's left derived functor to the homotopy category.
Extension to bounded-above complexes and repeated totalization remains separate. -/
public def barComputesDerivedTensor (N : ModuleCat.{u} D) :
    (tensorFunctor k D X).leftDerivedToHomotopyCategory.obj N ≅
      (HomotopyCategory.quotient (ModuleCat.{u} D) (ComplexShape.down ℕ)).obj
        (resolvedTensor k D X N) :=
  (DerivedBar.projectiveResolution k D N).isoLeftDerivedToHomotopyCategoryObj
    (tensorFunctor k D X)
end DerivedBar.BimoduleTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleBarTensorComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleBarComparison
open ExternalTensor.Section4 BimoduleTotal
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (M : ModuleCat.{u} (Enveloping k B))

public abbrev Actions := BimoduleBalancedTensor.Input k B M
local instance {k B} [Field k] [Ring B] [Algebra k B] (M : ModuleCat (OAI.LittleFinitistic.OrdinarySimulation.Enveloping k B)) : Module (OAI.LittleFinitistic.OrdinarySimulation.Enveloping k B) (OAI.LittleFinitistic.BimoduleBalancedTensor.Input k B M) := inferInstanceAs (Module (OAI.LittleFinitistic.OrdinarySimulation.Enveloping k B) M)

public instance outsideModule : Module B (Actions k B M) :=
  Module.compHom (Actions k B M) (Algebra.TensorProduct.includeLeft : B →ₐ[k] Enveloping k B).toRingHom

public instance outsideComm : SMulCommClass B Bᵐᵒᵖ (Actions k B M) where
  smul_comm b r x := by
    change ((b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (((1 : B) ⊗ₜ[k] r) • (x : M))) =
      (((1 : B) ⊗ₜ[k] r) • ((b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (x : M)))
    rw [← mul_smul,← mul_smul]
    congr 1
    simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

public instance outsideTower : IsScalarTower k B (Actions k B M) :=
  IsScalarTower.of_algebraMap_smul (by
    intro c x
    change (Algebra.TensorProduct.includeLeft : B →ₐ[k] Enveloping k B) (algebraMap k B c) • (x : M) =
      (Algebra.TensorProduct.includeRight : Bᵐᵒᵖ →ₐ[k] Enveloping k B) (algebraMap k Bᵐᵒᵖ c) • (x : M)
    rw [AlgHom.commutes,AlgHom.commutes])

variable (N : ModuleCat.{u} B)
local instance (N : ModuleCat.{u} B) : Module k N := DerivedBar.BimoduleTensor.scalarModule k B N
local instance (N : ModuleCat.{u} B) : IsScalarTower k B N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

public abbrev BarTensor := DerivedBar.BimoduleTensor.tensor k B (Actions k B M) N

/-- The field-linear balanced universal map to the bar worker's B-linear quotient. -/
public def toBarLinear : InputTensor k B M N →ₗ[k] BarTensor k B M N :=
  BalancedTensor.lift
    ((TensorProduct.mk k (Actions k B M) (BalancedTensor.ScalarLeftModule k B N)).compr₂
      ((DerivedBar.BimoduleTensor.quotient k B (Actions k B M) N).restrictScalars k))
    (by intro b m n; exact DerivedBar.BimoduleTensor.balanced k B (Actions k B M) N m b n)

/-- This comparison retains the actual outside B-action. -/
public def toBar : InputTensor k B M N →ₗ[B] BarTensor k B M N where
  __ := (toBarLinear k B M N).toAddMonoidHom
  map_smul' b x := by
    induction x using BalancedTensor.induction_on with
    | hz => simp
    | ht m n =>
      change DerivedBar.BimoduleTensor.quotient k B (Actions k B M) N ((b • m) ⊗ₜ[k] n) =
        b • DerivedBar.BimoduleTensor.quotient k B (Actions k B M) N (m ⊗ₜ[k] n)
      exact (DerivedBar.BimoduleTensor.quotient k B (Actions k B M) N).map_smul b
        ((m : Actions k B M) ⊗ₜ[k] (n : N))
    | ha x y hx hy => simp_all [smul_add]

/-- The reverse unbalanced tensor map is B-linear before passing to the quotient. -/
public def fromBarUnbalanced : Actions k B M ⊗[k] (BalancedTensor.ScalarLeftModule k B N) →ₗ[B]
    InputTensor k B M N where
  __ := (TensorProduct.lift (BalancedTensor.mk k B (Actions k B M)
    (BalancedTensor.ScalarLeftModule k B N))).toAddMonoidHom
  map_smul' b x := by
    induction x using _oai_tp_inductionOn with
    | tmul m n => rfl
    | add x y hx hy => simp_all [smul_add]

public def fromBar : BarTensor k B M N →ₗ[B] InputTensor k B M N :=
  (DerivedBar.BimoduleTensor.relations k B (Actions k B M) N).liftQ
    (fromBarUnbalanced k B M N) (by
      apply Submodule.span_le.mpr
      rintro z ⟨m,b,n,rfl⟩
      change fromBarUnbalanced k B M N ((MulOpposite.op b • m) ⊗ₜ[k] n - m ⊗ₜ[k] (b • n)) = 0
      exact ((fromBarUnbalanced k B M N).map_sub _ _).trans
        (sub_eq_zero.mpr (BalancedTensor.balance b m n)))

/-- The two independently defined balanced quotients are naturally B-linearly isomorphic. -/
public def tensorEquiv : InputTensor k B M N ≃ₗ[B] BarTensor k B M N where
  __ := toBar k B M N
  invFun := fromBar k B M N
  left_inv x := by
    change fromBar k B M N (toBar k B M N x) = x
    induction x using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => rfl
    | ha x y hx hy => simp only [map_add,hx,hy]
  right_inv x := by
    change toBar k B M N (fromBar k B M N x) = x
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      change toBar k B M N (fromBar k B M N
        (DerivedBar.BimoduleTensor.quotient k B (Actions k B M) N x)) =
          DerivedBar.BimoduleTensor.quotient k B (Actions k B M) N x
      induction x using _oai_tp_inductionOn with
      | tmul m n => rfl
      | add x y hx hy =>
        exact (((toBar k B M N).comp ((fromBar k B M N).comp
          (DerivedBar.BimoduleTensor.quotient k B (Actions k B M) N))).map_add x y).trans
          ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

/-- Agreement with the exact ordinary bimodule functor used by DerivedBar. -/
public def tensorFunctorIso : inputFunctor k B M ≅
    DerivedBar.BimoduleTensor.tensorFunctor k B (Actions k B M) :=
  NatIso.ofComponents (fun N => (tensorEquiv k B M N).toModuleIso) (by
    intro N N' f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using BalancedTensor.induction_on with
    | hz => exact (map_zero _).trans (map_zero _).symm
    | ht m n => rfl
    | ha x y hx hy =>
      exact (map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm))
end LittleFinitistic.BimoduleBarComparison

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedBarBimodule ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SelectedBarBimodule
open SelectedOrdinaryAlgebra

/-- The action presentation of X used by the generic native/bar comparison. -/
public abbrev comparisonX := BimoduleBarComparison.Actions ℂ D SelectedOrdinaryResolution.target

/-- Recover exactly the original right action of the constructed ordinary X. -/
public def rightEquiv : comparisonX ≃ₗ[Dᵐᵒᵖ] X :=
  RetainedBimodule.rightEquiv ℂ D D X

/-- The same identification preserves the original outside left D-action. -/
theorem left_action (d : D) (x : comparisonX) : rightEquiv (d • x) = d • rightEquiv x :=
  RetainedBimodule.rightEquiv_left ℂ D D X d x

public def leftEquiv : comparisonX ≃ₗ[D] X where
  toFun := rightEquiv
  invFun := rightEquiv.symm
  left_inv := rightEquiv.left_inv
  right_inv := rightEquiv.right_inv
  map_add' := rightEquiv.map_add
  map_smul' := left_action

theorem right_action (d : Dᵐᵒᵖ) (x : comparisonX) :
    leftEquiv (d • x) = d • leftEquiv x := rightEquiv.map_smul d x
end LittleFinitistic.SelectedBarBimodule

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.ResolutionDerived ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
noncomputable section
namespace DerivedBar
variable {C E H : Type*} [Category* C] [Category* E] [Category* H]
variable (W : MorphismProperty C) (L : C ⥤ E) [L.IsLocalization W]
variable (R : C ⥤ C) (ε : R ⟶ 𝟭 C) (hε : ∀ X, W (ε.app X))
variable (F : C ⥤ H) (LF : E ⥤ H) (e : L ⋙ LF ≅ R ⋙ F)
variable (α : L ⋙ LF ⟶ F) (hα : α = e.hom ≫ whiskerRight ε F)
variable (hres : ∀ X, IsIso (α.app (R.obj X)))

include hε in
lemma resolution_map_isIso (X : C) : IsIso (L.map (ε.app X)) :=
  Localization.inverts L W _ (hε X)

/-- A candidate map into the resolved model, before descending the localization. -/
public def resolutionLiftUp (G : E ⥤ H) (β : L ⋙ G ⟶ F) : L ⋙ G ⟶ L ⋙ LF := by
  have : IsIso (whiskerRight ε (L ⋙ G)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    have := resolution_map_isIso W L R ε hε X
    exact inferInstanceAs (IsIso (G.map (L.map (ε.app X))))
  exact inv (whiskerRight ε (L ⋙ G)) ≫ whiskerLeft R β ≫ e.inv

/-- Full faithfulness of precomposition by the localization descends that map. -/
public def resolutionLift (G : E ⥤ H) (β : L ⋙ G ⟶ F) : G ⟶ LF :=
  (Localization.fullyFaithfulWhiskeringLeft L W H).preimage
    (resolutionLiftUp W L R ε hε F LF e G β)

lemma whisker_resolutionLift (G : E ⥤ H) (β : L ⋙ G ⟶ F) :
    whiskerLeft L (resolutionLift W L R ε hε F LF e G β) =
      resolutionLiftUp W L R ε hε F LF e G β :=
  (Localization.fullyFaithfulWhiskeringLeft L W H).map_preimage _

include hα in
lemma resolutionLift_fac (G : E ⥤ H) (β : L ⋙ G ⟶ F) :
    whiskerLeft L (resolutionLift W L R ε hε F LF e G β) ≫ α = β := by
  rw [whisker_resolutionLift, hα]
  ext X
  have := resolution_map_isIso W L R ε hε X
  simp only [resolutionLiftUp, NatTrans.comp_app, NatIso.isIso_inv_app, whiskerLeft_app,
    whiskerRight_app, Category.assoc, Iso.inv_hom_id_app_assoc]
  change inv (G.map (L.map (ε.app X))) ≫ β.app (R.obj X) ≫ F.map (ε.app X) = β.app X
  rw [← β.naturality (ε.app X)]
  simp

include hres hε in
lemma resolutionLift_unique (G : E ⥤ H) (γ₁ γ₂ : G ⟶ LF)
    (h : whiskerLeft L γ₁ ≫ α = whiskerLeft L γ₂ ≫ α) : γ₁ = γ₂ := by
  apply Localization.natTrans_ext L W
  intro X
  have := resolution_map_isIso W L R ε hε X
  have := hres X
  have heq : γ₁.app (L.obj (R.obj X)) = γ₂.app (L.obj (R.obj X)) := by
    apply (cancel_mono (α.app (R.obj X))).mp
    exact congrArg (fun τ => τ.app (R.obj X)) h
  rw [← cancel_epi (G.map (L.map (ε.app X)))]
  have hn₁ := γ₁.naturality (L.map (ε.app X))
  have hn₂ := γ₂.naturality (L.map (ε.app X))
  dsimp only [Functor.id_obj] at hn₁ hn₂
  rw [heq] at hn₁
  exact hn₁.trans hn₂.symm

include hε hα hres in
/-- A functorial resolution computes the genuine left derived functor.
The criterion is a right Kan extension universal property; its hypotheses are
checked on the actual bar resolution in the application. -/
theorem isLeftDerivedFunctor_of_resolution : LF.IsLeftDerivedFunctor α W where
  isRightKanExtension := by
    refine ⟨⟨IsTerminal.ofUniqueHom (fun y =>
      CostructuredArrow.homMk (resolutionLift W L R ε hε F LF e y.left y.hom)
        (resolutionLift_fac W L R ε hε F LF e α hα y.left y.hom)) ?_⟩⟩
    intro y m
    apply CostructuredArrow.hom_ext
    apply resolutionLift_unique W L R ε hε F LF α hres y.left
    have hm : whiskerLeft L m.left ≫ α = y.hom := by simpa using m.w
    exact hm.trans (resolutionLift_fac W L R ε hε F LF e α hα y.left y.hom).symm
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.BarFunctor ===
section
namespace OAI
open scoped TensorProduct
open TensorProduct CategoryTheory
noncomputable section

namespace DerivedBar
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (V W U : Type u) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  [AddCommGroup U] [Module k U] [Module A U] [IsScalarTower k A U]

/-- Functorial map on every augmented bar term. -/
public def termMap (h : V →ₗ[A] W) : (n : ℕ) → term k A V n →ₗ[A] term k A W n
  | 0 => h
  | n+1 => AlgebraTensorModule.lTensor A A ((termMap h n).restrictScalars k)

@[simp] theorem termMap_tmul (h : V →ₗ[A] W) (n : ℕ) (a : A) (v : term k A V n) :
    termMap k A V W h (n+1) (a ⊗ₜ[k] v) = a ⊗ₜ[k] termMap k A V W h n v := rfl

theorem termMap_comp (h : V →ₗ[A] W) (g : W →ₗ[A] U) (n : ℕ) :
    termMap k A V U (g.comp h) n = (termMap k A W U g n).comp (termMap k A V W h n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply AlgebraTensorModule.ext
    intro a v
    change a ⊗ₜ[k] termMap k A V U (g.comp h) n v =
      a ⊗ₜ[k] termMap k A W U g n (termMap k A V W h n v)
    rw [ih]
    rfl

theorem termMap_id (n : ℕ) : termMap k A V V LinearMap.id n = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply AlgebraTensorModule.ext
    intro a v
    change a ⊗ₜ[k] termMap k A V V LinearMap.id n v = a ⊗ₜ[k] v
    rw [ih]
    rfl

theorem termMap_zero (n : ℕ) : termMap k A V W 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply AlgebraTensorModule.ext
    intro a v
    change a ⊗ₜ[k] termMap k A V W 0 n v = 0
    rw [ih, LinearMap.zero_apply, TensorProduct.tmul_zero]

/-- The bar differential is natural for all module maps. -/
theorem differential_natural (h : V →ₗ[A] W) (n : ℕ) :
    (differential k A W n).comp (termMap k A V W h (n+1)) =
      (termMap k A V W h n).comp (differential k A V n) := by
  induction n with
  | zero =>
    apply AlgebraTensorModule.ext
    intro a v
    exact (h.map_smul a v).symm
  | succ n ih =>
    apply AlgebraTensorModule.ext
    intro a v
    have hn : differential k A W n (termMap k A V W h (n+1) v) =
        termMap k A V W h n (differential k A V n v) := LinearMap.congr_fun ih v
    change a • termMap k A V W h (n+1) v -
        a ⊗ₜ[k] differential k A W n (termMap k A V W h (n+1) v) =
      termMap k A V W h (n+1) (a • v - a ⊗ₜ[k] differential k A V n v)
    rw [map_sub, map_smul]
    change a • termMap k A V W h (n+1) v -
        a ⊗ₜ[k] differential k A W n (termMap k A V W h (n+1) v) =
      a • termMap k A V W h (n+1) v -
        a ⊗ₜ[k] termMap k A V W h n (differential k A V n v)
    rw [hn]

/-- Unit insertion is natural over k, the key homotopy for the total bar augmentation. -/
theorem contraction_natural (h : V →ₗ[A] W) (n : ℕ) (v : term k A V n) :
    termMap k A V W h (n+1) (contraction k A V n v) =
      contraction k A W n (termMap k A V W h n v) := rfl

/-- An actual chain map between unaugmented free bar resolutions. -/
public def complexMap (h : V →ₗ[A] W) : complex k A V ⟶ complex k A W where
  f n := ModuleCat.ofHom (termMap k A V W h (n+1))
  comm' i j hij := by
    change j+1 = i at hij
    subst i
    apply ModuleCat.hom_ext
    simpa only [complex, ChainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom] using!
      differential_natural k A V W h (j+1)

local instance (N : ModuleCat.{u} A) : Module k N := Module.compHom N (algebraMap k A)
local instance (N : ModuleCat.{u} A) : IsScalarTower k A N :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- The explicit free bar resolution is functorial, not just an objectwise choice. -/
public def barFunctor : ModuleCat.{u} A ⥤ ChainComplex (ModuleCat.{u} A) ℕ where
  obj N := complex k A N
  map h := complexMap k A _ _ h.hom
  map_id N := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    exact termMap_id k A N (n+1)
  map_comp h g := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    exact termMap_comp k A _ _ _ h.hom g.hom (n+1)

public instance barFunctor_preservesZero : (barFunctor k A).PreservesZeroMorphisms where
  map_zero V W := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    exact termMap_zero k A V W (n+1)

/-- The bicomplex for the left-module bar resolution of a nonnegative chain complex.
Outer degree is the bar length; inner degree is the input complex degree.
The two differentials commute by the proved naturality of the absolute bar differential. -/
public def barBicomplex (Z : ChainComplex (ModuleCat.{u} A) ℕ) :
    HomologicalComplex₂ (ModuleCat.{u} A) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  HomologicalComplex₂.flip (((barFunctor k A).mapHomologicalComplex (ComplexShape.down ℕ)).obj Z)

/-- Each entry in the bar bicomplex is genuinely projective over A. -/
public instance barBicomplex_projective (Z : ChainComplex (ModuleCat.{u} A) ℕ) (i q : ℕ) :
    Projective (((barBicomplex k A Z).X i).X q) := by
  change Projective ((complex k A (Z.X q)).X i)
  exact complex_projective k A (Z.X q) i

/-- The ordinary direct-sum total bar complex, with standard totalization signs.
The total augmentation quasi-isomorphism must still be proved. -/
public def barTotal (Z : ChainComplex (ModuleCat.{u} A) ℕ) :
    ChainComplex (ModuleCat.{u} A) ℕ :=
  (barBicomplex k A Z).total (ComplexShape.down ℕ)

end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bar.TotalMap ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
noncomputable section
namespace DerivedBar
universe u
variable {D : Type u} [Ring D]

/-- Each diagonal of a first-quadrant total complex is finite. -/
public instance finiteTotalDiagonal (n : ℕ) : Finite ((ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) ⁻¹' {n}) := by
  apply Finite.of_injective (fun p => (⟨p.val.1, show p.val.1 < n+1 by
    have := p.property; change p.val.1+p.val.2=n at this; omega⟩ : Fin (n+1)))
  intro a b h
  apply Subtype.ext
  have hab := congrArg Fin.val h
  change a.val.1=b.val.1 at hab
  have ha := a.property
  have hb := b.property
  change a.val.1+a.val.2=n at ha
  change b.val.1+b.val.2=n at hb
  exact Prod.ext hab (by omega)

public noncomputable instance fintypeTotalDiagonal (n : ℕ) :
    Fintype ((ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) ⁻¹' {n}) := Fintype.ofFinite _

variable (G : ModuleCat.{u} D ⥤ ModuleCat.{u} D) [G.Additive]
variable (K : HomologicalComplex₂ (ModuleCat.{u} D) (ComplexShape.down ℕ) (ComplexShape.down ℕ))

public abbrev mapBicomplex : HomologicalComplex₂ (ModuleCat.{u} D) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ((G.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj K

/-- Maps out of the image of a total term, using only a finite coproduct. -/
public def totalMapDesc {n : ℕ} {Y : ModuleCat.{u} D}
    (f : ∀ i q (_ : i+q=n), G.obj ((K.X i).X q) ⟶ Y) :
    G.obj ((K.total (ComplexShape.down ℕ)).X n) ⟶ Y :=
  (isColimitOfPreserves G (K.toGradedObject.isColimitCofanMapObj
    (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) n)).desc
    { pt := Y
      ι := Discrete.natTrans (fun j => f j.as.val.1 j.as.val.2 j.as.property) }

@[simp]
theorem ι_totalMapDesc {n : ℕ} {Y : ModuleCat.{u} D}
    (f : ∀ i q (_ : i+q=n), G.obj ((K.X i).X q) ⟶ Y)
    (i q : ℕ) (h : i+q=n) :
    G.map (K.ιTotal (ComplexShape.down ℕ) i q n h) ≫ totalMapDesc G K f = f i q h := by
  exact (isColimitOfPreserves G (K.toGradedObject.isColimitCofanMapObj
    (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) n)).fac _ ⟨⟨⟨i,q⟩,h⟩⟩

theorem totalMap_hom_ext {n : ℕ} {Y : ModuleCat.{u} D}
    {f g : G.obj ((K.total (ComplexShape.down ℕ)).X n) ⟶ Y}
    (h : ∀ i q (hi : i+q=n),
      G.map (K.ιTotal (ComplexShape.down ℕ) i q n hi) ≫ f = G.map (K.ιTotal (ComplexShape.down ℕ) i q n hi) ≫ g) : f=g := by
  apply IsColimit.hom_ext
    (isColimitOfPreserves G (K.toGradedObject.isColimitCofanMapObj
      (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) n))
  rintro ⟨⟨⟨i,q⟩,hi⟩⟩
  exact h i q hi

/-- Additive functors commute with each finite diagonal sum. -/
public def totalMapIsoX (n : ℕ) :
    G.obj ((K.total (ComplexShape.down ℕ)).X n) ≅ ((mapBicomplex G K).total (ComplexShape.down ℕ)).X n where
  hom := totalMapDesc G K (fun i q h => (mapBicomplex G K).ιTotal (ComplexShape.down ℕ) i q n h)
  inv := (mapBicomplex G K).totalDesc (fun i q h => G.map (K.ιTotal (ComplexShape.down ℕ) i q n h))
  hom_inv_id := by
    apply totalMap_hom_ext G K
    intro i q hi
    erw [Category.comp_id, ← Category.assoc, ι_totalMapDesc, HomologicalComplex₂.ι_totalDesc]
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro i q hi
    erw [Category.comp_id, ← Category.assoc, HomologicalComplex₂.ι_totalDesc, ι_totalMapDesc]

@[simp]
theorem ι_totalMapIsoX_inv (i q n : ℕ) (h : i+q=n) :
    (mapBicomplex G K).ιTotal (ComplexShape.down ℕ) i q n h ≫ (totalMapIsoX G K n).inv =
      G.map (K.ιTotal (ComplexShape.down ℕ) i q n h) := by
  dsimp only [totalMapIsoX]; erw [HomologicalComplex₂.ι_totalDesc]

theorem ι_totalMapIsoX_inv_assoc (i q n : ℕ) (h : i+q=n) {Z : ModuleCat.{u} D}
    (g : G.obj ((K.total (ComplexShape.down ℕ)).X n) ⟶ Z) :
    (mapBicomplex G K).ιTotal (ComplexShape.down ℕ) i q n h ≫ (totalMapIsoX G K n).inv ≫ g =
      G.map (K.ιTotal (ComplexShape.down ℕ) i q n h) ≫ g := by
  erw [← Category.assoc, ι_totalMapIsoX_inv]; rfl

theorem ιTotalOrZero_totalMapIsoX_inv (i q n : ℕ) :
    (mapBicomplex G K).ιTotalOrZero (ComplexShape.down ℕ) i q n ≫ (totalMapIsoX G K n).inv =
      G.map (K.ιTotalOrZero (ComplexShape.down ℕ) i q n) := by
  by_cases h : i+q=n
  · rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h,
      HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h, ι_totalMapIsoX_inv]
  · rw [HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h,
      HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h, zero_comp, G.map_zero]
    rfl

theorem d₁_totalMapIsoX_inv (i q n : ℕ) :
    (mapBicomplex G K).d₁ (ComplexShape.down ℕ) i q n ≫ (totalMapIsoX G K n).inv =
      G.map (K.d₁ (ComplexShape.down ℕ) i q n) := by
  by_cases h : ((ComplexShape.down ℕ)).Rel i (((ComplexShape.down ℕ)).next i)
  · rw [HomologicalComplex₂.d₁_eq' _ _ h, HomologicalComplex₂.d₁_eq' _ _ h]
    simp only [Units.smul_def, zsmul_comp, Category.assoc,
      ιTotalOrZero_totalMapIsoX_inv, Units.smul_def, G.map_zsmul, G.map_comp]
    rfl
  · rw [HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ h,
      HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ h, zero_comp, G.map_zero]
    rfl

theorem d₂_totalMapIsoX_inv (i q n : ℕ) :
    (mapBicomplex G K).d₂ (ComplexShape.down ℕ) i q n ≫ (totalMapIsoX G K n).inv =
      G.map (K.d₂ (ComplexShape.down ℕ) i q n) := by
  by_cases h : ((ComplexShape.down ℕ)).Rel q (((ComplexShape.down ℕ)).next q)
  · rw [HomologicalComplex₂.d₂_eq' _ _ _ h, HomologicalComplex₂.d₂_eq' _ _ _ h]
    simp only [Units.smul_def, zsmul_comp, Category.assoc,
      ιTotalOrZero_totalMapIsoX_inv, Units.smul_def, G.map_zsmul, G.map_comp]
    rfl
  · rw [HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ h,
      HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ h, zero_comp, G.map_zero]
    rfl

/-- Additive functors commute with first-quadrant totalization as chain complexes,
with the actual horizontal and signed vertical differential. -/
public def totalMapIso : (G.mapHomologicalComplex (ComplexShape.down ℕ)).obj (K.total (ComplexShape.down ℕ)) ≅
    (mapBicomplex G K).total (ComplexShape.down ℕ) :=
  (HomologicalComplex.Hom.isoOfComponents (fun n => (totalMapIsoX G K n).symm)
    (by
      intro i j hij
      apply HomologicalComplex₂.total.hom_ext
      intro a b h
      change (mapBicomplex G K).ιTotal (ComplexShape.down ℕ) a b i h ≫ (totalMapIsoX G K i).inv ≫
          G.map ((K.total (ComplexShape.down ℕ)).d i j) =
        (mapBicomplex G K).ιTotal (ComplexShape.down ℕ) a b i h ≫
          ((mapBicomplex G K).total (ComplexShape.down ℕ)).d i j ≫ (totalMapIsoX G K j).inv
      rw [ι_totalMapIsoX_inv_assoc, ← G.map_comp]
      simp only [HomologicalComplex₂.total_d, comp_add, add_comp,
        HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
        HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
        G.map_add, d₁_totalMapIsoX_inv, d₂_totalMapIsoX_inv]; rfl)).symm
end DerivedBar

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleBar ===
section
namespace OAI
open scoped TensorProduct
open TensorProduct CategoryTheory
noncomputable section

namespace DerivedBar.BimoduleTensor
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]

section FreeMaps
variable (V W U : Type u) [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

/-- Balanced tensor on a map of free modules, in the explicit field-tensor coordinates. -/
public def freeMap (h : D ⊗[k] V →ₗ[D] D ⊗[k] W) : X ⊗[k] V →ₗ[D] X ⊗[k] W :=
  (descend k D X W).comp ((map k D X _ _ h).comp (insert k D X V))

/-- Coordinate change commutes with every free-module differential. -/
theorem freeMap_descend (h : D ⊗[k] V →ₗ[D] D ⊗[k] W)
    (z : tensor k D X (D ⊗[k] V)) :
    freeMap k D X V W h (descend k D X V z) =
      descend k D X W (map k D X _ _ h z) := by
  change descend k D X W (map k D X _ _ h (insert k D X V (descend k D X V z))) = _
  rw [show insert k D X V (descend k D X V z) = z from
    LinearMap.congr_fun (insert_descend k D X V) z]

theorem freeMap_comp (h : D ⊗[k] V →ₗ[D] D ⊗[k] W)
    (g : D ⊗[k] W →ₗ[D] D ⊗[k] U) :
    freeMap k D X V U (g.comp h) =
      (freeMap k D X W U g).comp (freeMap k D X V W h) := by
  apply LinearMap.ext
  intro z
  change descend k D X U (map k D X _ _ (g.comp h) (insert k D X V z)) =
    freeMap k D X W U g (descend k D X W (map k D X _ _ h (insert k D X V z)))
  rw [freeMap_descend, map_comp]
  rfl

@[simp] theorem freeMap_zero : freeMap k D X V W 0 = 0 := by
  apply LinearMap.ext
  intro z
  simp only [freeMap, LinearMap.comp_apply, map_zero, LinearMap.zero_apply, _root_.map_zero]
end FreeMaps

variable (N : Type u) [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]

/-- The two-sided bar differential for arbitrary bimodule coefficients X. -/
public def barDifferential (n : ℕ) : X ⊗[k] DerivedBar.term k D N (n+1) →ₗ[D]
    X ⊗[k] DerivedBar.term k D N n :=
  freeMap k D X _ _ (DerivedBar.differential k D N (n+1))

/-- Independent endpoint-minus-tail formula, including the noncommutative right action. -/
theorem barDifferential_tmul (n : ℕ) (x : X) (z : DerivedBar.term k D N (n+1)) :
    barDifferential k D X N n (x ⊗ₜ[k] z) =
      collapse k D X (DerivedBar.term k D N n) (x ⊗ₜ[k] z) -
        x ⊗ₜ[k] DerivedBar.differential k D N n z := by
  change descend k D X (DerivedBar.term k D N n)
    (map k D X _ _ (DerivedBar.differential k D N (n+1))
      (insert k D X (DerivedBar.term k D N (n+1)) (x ⊗ₜ[k] z))) = _
  rw [insert_tmul, map_quotient, DerivedBar.differential_succ_tmul, one_smul,
    TensorProduct.tmul_sub, _root_.map_sub, _root_.map_sub,
    descend_quotient, descend_quotient, collapse_tmul, MulOpposite.op_one, one_smul]

theorem barDifferential_sq (n : ℕ) :
    (barDifferential k D X N n).comp (barDifferential k D X N (n+1)) = 0 := by
  unfold barDifferential
  rw [← freeMap_comp, DerivedBar.differential_sq, freeMap_zero]

/-- Balanced X tensor of the actual free projective resolution of N. -/
public def tensorResolution : ChainComplex (ModuleCat D) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of D (tensor k D X (DerivedBar.term k D N (n+1))))
    (fun n => ModuleCat.ofHom (map k D X _ _ (DerivedBar.differential k D N (n+1))))
    (fun n => by
      apply ModuleCat.hom_ext
      change (map k D X _ _ (DerivedBar.differential k D N (n+1))).comp
        (map k D X _ _ (DerivedBar.differential k D N (n+1+1))) = 0
      rw [← map_comp, DerivedBar.differential_sq, map_zero])

/-- The explicit two-sided X,D,N bar complex, with no D-flatness assumption. -/
public def barComplex : ChainComplex (ModuleCat D) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of D (X ⊗[k] DerivedBar.term k D N n))
    (fun n => ModuleCat.ofHom (barDifferential k D X N n))
    (fun n => ModuleCat.hom_ext (barDifferential_sq k D X N n))

/-- The explicit two-sided bar is isomorphic to genuine balanced tensor of the free resolution. -/
public def tensorResolutionIso : tensorResolution k D X N ≅ barComplex k D X N :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (freeEquiv k D X (DerivedBar.term k D N n)).toModuleIso)
    (by
      intro i j hij
      change j+1 = i at hij
      subst i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      simp only [tensorResolution, barComplex, ChainComplex.of_d,
        ModuleCat.hom_comp, ModuleCat.hom_ofHom,
        LinearEquiv.toModuleIso_hom]
      exact freeMap_descend k D X (DerivedBar.term k D N (j+1))
        (DerivedBar.term k D N j) (DerivedBar.differential k D N (j+1)) z)
end DerivedBar.BimoduleTensor

end

end OAI
end

namespace OAI.Finitistic
noncomputable section
open scoped TensorProduct
open CategoryTheory
public def _milestoneProp_7 : Prop := ∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] [CategoryTheory.HasShift C ℤ] (S : Type) (F : CategoryTheory.Functor C C) [F.Additive] [F.CommShift ℤ] (M : S → C) (H : S → S) (b : ℤ), (∀ Y, Nonempty (F.obj (F.obj (M Y)) ≅ CategoryTheory.Limits.biprod ((CategoryTheory.shiftFunctor C b).obj (M (H Y))) ((CategoryTheory.shiftFunctor C (b + 3)).obj (M (H Y))))) → ∀ (j : ℕ) (Y : S), CategoryTheory.Limits.IsZero ((F.obj^[2 * j]) (M Y)) ↔ CategoryTheory.Limits.IsZero (M ((H^[j]) Y))
end
end OAI.Finitistic

namespace OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.Finitistic._milestoneProp_7
def H2 : Prop := OAI.Finitistic._milestoneProp_1 → OAI.Finitistic._milestoneProp_2 → OAI.Finitistic._milestoneProp_3 → OAI.Finitistic._milestoneProp_4 → OAI.Finitistic._milestoneProp_5 → OAI.Finitistic._milestoneProp_6 → OAI.Finitistic._milestoneProp_7 → ∃ (K : Type) (_ : CommRing K) (A : Type) (_ : Ring A) (_ : Algebra K A), IsNoetherianRing K ∧ ringKrullDim K < ⊤ ∧ Module.Finite K A ∧ OMA.S_mo_438166.littleFinitisticDimension A = ⊤
theorem main : H1 → H2 → OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h hm1 hm2 hm3 hm4 hm5 hm6 => h hm1 hm2 hm3 hm4 hm5 hm6 hk
end OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
