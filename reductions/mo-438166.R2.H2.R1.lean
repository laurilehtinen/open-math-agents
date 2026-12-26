import OMAReductions.R_mo_438166_R2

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

-- === MOD: OAI.Algebra.Finitistic.Rectification.ExternalTensor ===
section
namespace OAI
open scoped TensorProduct


noncomputable section
namespace ExternalTensor

variable (k B M N : Type*) [Field k] [Ring B] [Algebra k B]
  [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
  [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N]

public def leftAction : B →ₐ[k] Module.End k (M ⊗[k] N) :=
  (Module.End.rTensorAlgHom k M N).comp (Algebra.lsmul k k M)

public def rightAction : Bᵐᵒᵖ →ₐ[k] Module.End k (M ⊗[k] N) :=
  (Module.End.lTensorAlgHom k N M).comp (Algebra.lsmul k k N)

omit [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] in
@[simp] theorem leftAction_tmul (b : B) (m : M) (n : N) :
    leftAction k B M N b (m ⊗ₜ[k] n) = (b • m) ⊗ₜ[k] n := rfl

omit [Module B M] [IsScalarTower k B M] in
@[simp] theorem rightAction_tmul (b : Bᵐᵒᵖ) (m : M) (n : N) :
    rightAction k B M N b (m ⊗ₜ[k] n) = m ⊗ₜ[k] (b • n) := rfl

theorem actions_commute (b : B) (c : Bᵐᵒᵖ) :
    Commute (leftAction k B M N b) (rightAction k B M N c) := by
  apply TensorProduct.ext
  ext m n
  rfl

/-- The genuine enveloping algebra representation; the right action is encoded by Bᵐᵒᵖ. -/
public def action : (B ⊗[k] Bᵐᵒᵖ) →ₐ[k] Module.End k (M ⊗[k] N) :=
  Algebra.TensorProduct.lift (leftAction k B M N) (rightAction k B M N)
    (actions_commute k B M N)

public abbrev bimodule : Module (B ⊗[k] Bᵐᵒᵖ) (M ⊗[k] N) :=
  Module.compHom (M ⊗[k] N) (action k B M N).toRingHom

public abbrev rightModule : Module Bᵐᵒᵖ (M ⊗[k] N) :=
  Module.compHom (M ⊗[k] N) (rightAction k B M N).toRingHom

local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module (TensorProduct k B Bᵐᵒᵖ) (TensorProduct k M N) := OAI.ExternalTensor.bimodule k B M N
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom

@[simp] theorem smul_tmul (b : B) (c : Bᵐᵒᵖ) (m : M) (n : N) :
    (b ⊗ₜ[k] c) • (m ⊗ₜ[k] n) = (b • m) ⊗ₜ[k] (c • n) := rfl

omit [Module B M] [IsScalarTower k B M] in
@[simp] theorem right_smul_tmul (c : Bᵐᵒᵖ) (m : M) (n : N) :
    c • (m ⊗ₜ[k] n) = m ⊗ₜ[k] (c • n) := rfl


/-- Factor swap, with the external right action on the source. -/
public def rightSwap : (M ⊗[k] N) ≃ₗ[Bᵐᵒᵖ] (N ⊗[k] M) where
  __ := (TensorProduct.comm k M N).toAddEquiv
  map_smul' c x := by
    induction x using _oai_tp_inductionOn with
    | tmul m n => simp [right_smul_tmul, TensorProduct.smul_tmul']
    | add x y hx hy => simp_all [smul_add]

omit [Module B M] [IsScalarTower k B M] in
/-- In fact no dimension restriction on M is needed for right projectivity. -/
theorem projective_right [Module.Projective Bᵐᵒᵖ N] :
    Module.Projective Bᵐᵒᵖ (M ⊗[k] N) :=
  Module.Projective.of_equiv (rightSwap k B M N).symm

theorem finiteDimensional [FiniteDimensional k M] [FiniteDimensional k N] :
    FiniteDimensional k (M ⊗[k] N) :=
  Module.Finite.equiv
    (TensorProduct.equivFinsuppOfBasisLeft (Module.finBasis k M)).symm


/-- A k-basis of the left factor gives an actual right-module direct-sum decomposition. -/
public def rightBasisEquiv {ι : Type*} [DecidableEq ι] (v : Module.Basis ι k M) :
    (M ⊗[k] N) ≃ₗ[Bᵐᵒᵖ] (ι →₀ N) where
  __ := (TensorProduct.equivFinsuppOfBasisLeft v).toAddEquiv
  map_smul' c x := by
    induction x using _oai_tp_inductionOn with
    | tmul m n =>
      ext i
      change (TensorProduct.equivFinsuppOfBasisLeft v)
        (c • (m ⊗ₜ[k] n)) i = c • (TensorProduct.equivFinsuppOfBasisLeft v) (m ⊗ₜ[k] n) i
      rw [right_smul_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
      exact smul_comm (v.repr m i) c n
    | add x y hx hy => simp_all [smul_add]

omit [Module B M] [IsScalarTower k B M] in
@[simp] theorem rightBasisEquiv_tmul {ι : Type*} [DecidableEq ι]
    (v : Module.Basis ι k M) (m : M) (n : N) (i : ι) :
    rightBasisEquiv k B M N v (m ⊗ₜ[k] n) i = v.repr m i • n :=
  TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply v m n i

omit [Module B M] [IsScalarTower k B M] in
theorem finite_right [FiniteDimensional k M] [Module.Finite Bᵐᵒᵖ N] :
    Module.Finite Bᵐᵒᵖ (M ⊗[k] N) :=
  Module.Finite.equiv (rightBasisEquiv k B M N (Module.finBasis k M)).symm


/-- The chosen right action is the restriction of the enveloping action. -/
theorem right_eq_enveloping (c : Bᵐᵒᵖ) (x : M ⊗[k] N) :
    c • x = (1 ⊗ₜ[k] c : B ⊗[k] Bᵐᵒᵖ) • x := by
  induction x using _oai_tp_inductionOn with
  | tmul m n => simp
  | add x y hx hy => simp_all [smul_add]

/-- The usual left action on the first tensor factor is the other restriction. -/
theorem left_eq_enveloping (b : B) (x : M ⊗[k] N) :
    b • x = (b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x := by
  induction x using _oai_tp_inductionOn with
  | tmul m n => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp_all [smul_add]

public instance commutingActions : SMulCommClass B Bᵐᵒᵖ (M ⊗[k] N) where
  smul_comm b c x := by
    induction x using _oai_tp_inductionOn with
    | tmul m n => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp_all [smul_add]

public instance rightScalarTower : IsScalarTower k Bᵐᵒᵖ (M ⊗[k] N) where
  smul_assoc r c x := by
    change rightAction k B M N (r • c) x = r • rightAction k B M N c x
    rw [map_smul]
    rfl

public instance envelopingScalarTower : IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) (M ⊗[k] N) where
  smul_assoc r a x := by
    change action k B M N (r • a) x = r • action k B M N a x
    rw [map_smul]
    rfl

variable {k B M N}
variable {M' N' : Type*}
  [AddCommGroup M'] [Module k M'] [Module B M'] [IsScalarTower k B M']
  [AddCommGroup N'] [Module k N'] [Module Bᵐᵒᵖ N'] [IsScalarTower k Bᵐᵒᵖ N']

/-- Tensor of a left-module map and a right-module map is enveloping-linear. -/
public def map (f : M →ₗ[B] M') (g : N →ₗ[Bᵐᵒᵖ] N') :
    (M ⊗[k] N) →ₗ[B ⊗[k] Bᵐᵒᵖ] (M' ⊗[k] N') where
  __ := (TensorProduct.map (f.restrictScalars k) (g.restrictScalars k)).toAddMonoidHom
  map_smul' a x := by
    induction a using _oai_tp_inductionOn with
    | tmul b c =>
      induction x using _oai_tp_inductionOn with
      | tmul m n => simp [smul_tmul]
      | add x y hx hy => simp_all [smul_add]
    | add a b ha hb => simp_all [add_smul]

@[simp] theorem map_tmul (f : M →ₗ[B] M') (g : N →ₗ[Bᵐᵒᵖ] N') (m : M) (n : N) :
    map (k := k) f g (m ⊗ₜ[k] n) = f m ⊗ₜ[k] g n := rfl

@[simp] theorem map_id :
    map (k := k) (LinearMap.id : M →ₗ[B] M) (LinearMap.id : N →ₗ[Bᵐᵒᵖ] N) =
      LinearMap.id := by
  ext x
  induction x using _oai_tp_inductionOn with
  | tmul m n => rfl
  | add x y hx hy => simp_all

variable {M'' N'' : Type*}
  [AddCommGroup M''] [Module k M''] [Module B M''] [IsScalarTower k B M'']
  [AddCommGroup N''] [Module k N''] [Module Bᵐᵒᵖ N''] [IsScalarTower k Bᵐᵒᵖ N'']

theorem map_comp (f : M →ₗ[B] M') (f' : M' →ₗ[B] M'')
    (g : N →ₗ[Bᵐᵒᵖ] N') (g' : N' →ₗ[Bᵐᵒᵖ] N'') :
    map (k := k) (f'.comp f) (g'.comp g) = (map (k := k) f' g').comp (map (k := k) f g) := by
  ext x
  induction x using _oai_tp_inductionOn with
  | tmul m n => rfl
  | add x y hx hy => simp_all


theorem map_add_left (f f' : M →ₗ[B] M') (g : N →ₗ[Bᵐᵒᵖ] N') :
    map (k := k) (f + f') g = map (k := k) f g + map (k := k) f' g := by
  ext x
  induction x using _oai_tp_inductionOn with
  | tmul m n => simp [TensorProduct.add_tmul]
  | add x y hx hy => simp_all [add_add_add_comm]

theorem map_add_right (f : M →ₗ[B] M') (g g' : N →ₗ[Bᵐᵒᵖ] N') :
    map (k := k) f (g + g') = map (k := k) f g + map (k := k) f g' := by
  ext x
  induction x using _oai_tp_inductionOn with
  | tmul m n => simp [TensorProduct.tmul_add]
  | add x y hx hy => simp_all [add_add_add_comm]


theorem map_smul_left (r : k) (f : M →ₗ[B] M') (g : N →ₗ[Bᵐᵒᵖ] N') :
    map (k := k) (r • f) g = r • map (k := k) f g := by
  ext x
  induction x using _oai_tp_inductionOn with
  | tmul m n => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp_all [smul_add]

theorem map_smul_right (r : k) (f : M →ₗ[B] M') (g : N →ₗ[Bᵐᵒᵖ] N') :
    map (k := k) f (r • g) = r • map (k := k) f g := by
  ext x
  induction x using _oai_tp_inductionOn with
  | tmul m n => simp [TensorProduct.tmul_smul]
  | add x y hx hy => simp_all [smul_add]

/-- The same tensor map as a map of right B-modules. -/
public def rightMap (f : M →ₗ[B] M') (g : N →ₗ[Bᵐᵒᵖ] N') :
    (M ⊗[k] N) →ₗ[Bᵐᵒᵖ] (M' ⊗[k] N') where
  __ := (map (k := k) f g).toAddMonoidHom
  map_smul' c x := by
    change map (k := k) f g (c • x) = c • map (k := k) f g x
    rw [right_eq_enveloping, right_eq_enveloping, LinearMap.map_smul]

@[simp] theorem rightMap_tmul (f : M →ₗ[B] M') (g : N →ₗ[Bᵐᵒᵖ] N') (m : M) (n : N) :
    rightMap (k := k) f g (m ⊗ₜ[k] n) = f m ⊗ₜ[k] g n := rfl
end ExternalTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.InducedColumns ===
section
namespace OAI
open scoped TensorProduct
noncomputable section

namespace ExternalTensor

local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module (TensorProduct k B Bᵐᵒᵖ) (TensorProduct k M N) := OAI.ExternalTensor.bimodule k B M N
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom

variable (k B : Type*) [Field k] [Ring B] [Algebra k B]

/-- The actual principal left ideal B e, the image of right multiplication by e. -/
public def leftIdeal (e : B) : Submodule B B := (LinearMap.mulRight B e).range

@[simp] theorem mem_leftIdeal (e x : B) : x ∈ leftIdeal B e ↔ ∃ b : B, b * e = x :=
  Iff.rfl

theorem leftIdeal_finiteDimensional [FiniteDimensional k B] (e : B) :
    FiniteDimensional k (leftIdeal B e) :=
  FiniteDimensional.of_injective ((leftIdeal B e).subtype.restrictScalars k)
    Subtype.val_injective

local instance {k B} [Field k] [Ring B] [Algebra k B] [FiniteDimensional k B] (e : B) : FiniteDimensional k (OAI.ExternalTensor.leftIdeal B e) := OAI.ExternalTensor.leftIdeal_finiteDimensional k B e

variable (N : Type*) [AddCommGroup N] [Module k N]
  [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N]

/-- The induced column in Section 4, with its external actions. -/
public abbrev Column (e : B) := (leftIdeal B e) ⊗[k] N

theorem column_projective (e : B) [Module.Projective Bᵐᵒᵖ N] :
    Module.Projective Bᵐᵒᵖ (Column k B N e) :=
  projective_right k B (leftIdeal B e) N

theorem column_finite_right [FiniteDimensional k B] (e : B)
    [Module.Finite Bᵐᵒᵖ N] : Module.Finite Bᵐᵒᵖ (Column k B N e) :=
  finite_right k B (leftIdeal B e) N

theorem column_finiteDimensional [FiniteDimensional k B] (e : B)
    [Module.Finite Bᵐᵒᵖ N] : FiniteDimensional k (Column k B N e) := by
  let : Module.Finite k N := Module.Finite.trans Bᵐᵒᵖ N
  exact finiteDimensional k (leftIdeal B e) N

/-- The full induced-column assertion required for each summand of L'_0,L'_1,L'_2. -/
theorem induced_column [FiniteDimensional k B] (e : B)
    [Module.Finite Bᵐᵒᵖ N] [Module.Projective Bᵐᵒᵖ N] :
    FiniteDimensional k (Column k B N e) ∧
      Module.Finite Bᵐᵒᵖ (Column k B N e) ∧
      Module.Projective Bᵐᵒᵖ (Column k B N e) :=
  ⟨column_finiteDimensional k B N e, column_finite_right k B N e,
    column_projective k B N e⟩


/-- The distinguished generator e of the principal left ideal. -/
public def generator (e : B) : leftIdeal B e := ⟨e, ⟨1, one_mul e⟩⟩

/-- The right-linear insertion used in the vertex maps iota_i. -/
public def columnInclusion (e : B) : N →ₗ[Bᵐᵒᵖ] Column k B N e where
  toFun n := generator B e ⊗ₜ[k] n
  map_add' first second := TensorProduct.tmul_add _ first second
  map_smul' c n := (right_smul_tmul k B (leftIdeal B e) N c (generator B e) n).symm

@[simp] theorem columnInclusion_apply (e : B) (n : N) :
    columnInclusion k B N e n = generator B e ⊗ₜ[k] n := rfl

variable {B}
/-- Right multiplication by a path a: i→j maps B e_j to B e_i.
Only the relation a e_i = a is needed for membership in the target ideal. -/
public def pathMap (ei ej a : B) (ha : a * ei = a) :
    leftIdeal B ej →ₗ[B] leftIdeal B ei where
  toFun c := ⟨c.val * a, ⟨c.val * a, by simp [LinearMap.mulRight_apply, mul_assoc, ha]⟩⟩
  map_add' c d := Subtype.ext (add_mul c.val d.val a)
  map_smul' b c := Subtype.ext (mul_assoc b c.val a)

@[simp] theorem pathMap_apply (ei ej a : B) (ha : a * ei = a) (c : leftIdeal B ej) :
    (pathMap ei ej a ha c : B) = (c : B) * a := rfl

variable {N}
/-- The path-multiplication component c tensor n ↦ ca tensor n of the rectification maps. -/
public def columnPath (ei ej a : B) (ha : a * ei = a) :
    Column k B N ej →ₗ[B ⊗[k] Bᵐᵒᵖ] Column k B N ei :=
  map (k := k) (pathMap ei ej a ha) LinearMap.id

@[simp] theorem columnPath_tmul (ei ej a : B) (ha : a * ei = a)
    (c : leftIdeal B ej) (n : N) :
    columnPath k ei ej a ha (c ⊗ₜ[k] n) = (pathMap ei ej a ha c) ⊗ₜ[k] n := rfl

variable {N' : Type*} [AddCommGroup N'] [Module k N']
  [Module Bᵐᵒᵖ N'] [IsScalarTower k Bᵐᵒᵖ N']

/-- The differential or relation-homotopy component c tensor n ↦ c tensor f(n). -/
public def columnMap (e : B) (f : N →ₗ[Bᵐᵒᵖ] N') :
    Column k B N e →ₗ[B ⊗[k] Bᵐᵒᵖ] Column k B N' e :=
  map (k := k) LinearMap.id f

@[simp] theorem columnMap_tmul (e : B) (f : N →ₗ[Bᵐᵒᵖ] N')
    (c : leftIdeal B e) (n : N) :
    columnMap k e f (c ⊗ₜ[k] n) = c ⊗ₜ[k] f n := rfl
end ExternalTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.CornerProjection ===
section
namespace OAI
noncomputable section

namespace LittleFinitistic.CornerProjection
open ThreeVertexAlgebra CornerSpaces
universe u
variable {k V W U : Type u} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]
variable (μ : W →ₗ[k] V →ₗ[k] U)

private theorem videm (i : Fin 3) : vertex μ i * vertex μ i = vertex μ i :=
  (directedSystem μ).idem i

theorem corner_left_fixed (i j : Fin 3) (x : corner μ i j) : vertex μ i * x.val = x.val := by
  have hx := x.property
  change vertex μ i * x.val * vertex μ j = x.val at hx
  calc
    vertex μ i * x.val = vertex μ i * (vertex μ i * x.val * vertex μ j) := congrArg (fun a : ThreeVertexAlgebra μ => vertex μ i * a) hx.symm
    _ = vertex μ i * x.val * vertex μ j := by simp only [← mul_assoc,videm]
    _ = x.val := hx

theorem corner_right_fixed (i j : Fin 3) (x : corner μ i j) : x.val * vertex μ j = x.val := by
  have hx := x.property
  change vertex μ i * x.val * vertex μ j = x.val at hx
  calc
    x.val * vertex μ j = (vertex μ i * x.val * vertex μ j) * vertex μ j := congrArg (fun a : ThreeVertexAlgebra μ => a * vertex μ j) hx.symm
    _ = vertex μ i * x.val * vertex μ j := by rw [mul_assoc,videm]
    _ = x.val := hx

theorem ideal_right_fixed (j : Fin 3)
    (x : ExternalTensor.leftIdeal (ThreeVertexAlgebra μ) (vertex μ j)) :
    x.val * vertex μ j = x.val := by
  obtain ⟨b,hb⟩ := x.property
  change b * vertex μ j = x.val at hb
  rw [← hb,mul_assoc,videm]

/-- Left multiplication by e_i on the actual induced-column first factor B e_j. -/
public def projection (i j : Fin 3) :
    ExternalTensor.leftIdeal (ThreeVertexAlgebra μ) (vertex μ j) →ₗ[k]
    ExternalTensor.leftIdeal (ThreeVertexAlgebra μ) (vertex μ j) where
  toFun x := ⟨vertex μ i * x.val,⟨vertex μ i * x.val,by
    change (vertex μ i * x.val) * vertex μ j = vertex μ i * x.val
    rw [mul_assoc,ideal_right_fixed]⟩⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' c x := Subtype.ext (mul_smul_comm _ _ _)

@[simp] theorem projection_apply (i j : Fin 3) (x) :
    ((projection μ i j) x).val = vertex μ i * x.val := rfl

theorem projection_idempotent (i j : Fin 3) :
    (projection μ i j).comp (projection μ i j) = projection μ i j := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change vertex μ i * (vertex μ i * x.val) = vertex μ i * x.val
  rw [← mul_assoc,videm]

/-- The image of the actual column projector is the concrete two-sided path corner. -/
public def rangeEquiv (i j : Fin 3) : (projection μ i j).range ≃ₗ[k] corner μ i j where
  toFun x := ⟨x.val.val,by
    obtain ⟨y,hy⟩ := x.property
    have h := congrArg Subtype.val hy
    change vertex μ i * y.val = x.val.val at h
    change vertex μ i * x.val.val * vertex μ j = x.val.val
    rw [← h,← mul_assoc,videm,mul_assoc,ideal_right_fixed]⟩
  invFun x := ⟨⟨x.val,⟨x.val,corner_right_fixed μ i j x⟩⟩,by
    refine ⟨⟨x.val,⟨x.val,corner_right_fixed μ i j x⟩⟩,?_⟩
    apply Subtype.ext
    exact corner_left_fixed μ i j x⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := rfl
  map_add' x y := rfl
  map_smul' c x := rfl
end LittleFinitistic.CornerProjection

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.TensorProjection ===
section
namespace OAI

noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.TensorProjection
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom
variable {k B M M' N : Type*} [Field k] [Ring B] [Algebra k B]
  [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
  [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N]

/-- Tensor a k-linear map with the identity while retaining the actual right B-action. -/
public def rightMap (f : M →ₗ[k] M') : (M ⊗[k] N) →ₗ[Bᵐᵒᵖ] (M' ⊗[k] N) where
  __ := (TensorProduct.map f LinearMap.id).toAddMonoidHom
  map_smul' c x := by
    induction x using _oai_tp_inductionOn with
    | tmul m n => simp [ExternalTensor.right_smul_tmul]
    | add x y hx hy => simp_all [smul_add]

@[simp] theorem rightMap_tmul (f : M →ₗ[k] M') (m : M) (n : N) :
    rightMap (B := B) f (m ⊗ₜ[k] n) = f m ⊗ₜ[k] n := rfl

/-- Transport a first-factor vector-space equivalence as an actual right-module equivalence. -/
public def rightCongr (e : M ≃ₗ[k] M') : (M ⊗[k] N) ≃ₗ[Bᵐᵒᵖ] (M' ⊗[k] N) where
  __ := rightMap (B := B) (N := N) e.toLinearMap
  invFun := rightMap (B := B) (N := N) e.symm.toLinearMap
  left_inv x := by
    induction x using _oai_tp_inductionOn with
    | tmul m n => simp
    | add x y hx hy => simp_all
  right_inv x := by
    induction x using _oai_tp_inductionOn with
    | tmul m n => simp
    | add x y hx hy => simp_all

variable (p : M →ₗ[k] M)

/-- The actual fixed submodule for a projector on the first tensor factor. -/
public def fixed : Submodule Bᵐᵒᵖ (M ⊗[k] N) := (rightMap (B := B) p - LinearMap.id).ker

@[simp] theorem mem_fixed (x : M ⊗[k] N) : x ∈ fixed (B := B) p ↔ rightMap (B := B) p x = x := by
  simp [fixed,sub_eq_zero]

theorem range_fixed (hp : p.comp p = p) (x : p.range) : p x.val = x.val := by
  obtain ⟨m,hm⟩ := x.property
  have h := LinearMap.congr_fun hp m
  simpa only [LinearMap.comp_apply,hm] using h

/-- The eigenspace e(M tensor N) is exactly (eM) tensor N as a right module. -/
public def imageTensorEquiv (hp : p.comp p = p) : (p.range ⊗[k] N) ≃ₗ[Bᵐᵒᵖ] fixed (B := B) (N := N) p where
  toFun x := ⟨rightMap (B := B) (N := N) p.range.subtype x,by
    rw [mem_fixed]
    induction x using _oai_tp_inductionOn with
    | tmul m n => simp [range_fixed p hp m]
    | add x y hx hy => simp_all⟩
  invFun x := rightMap (B := B) (N := N) p.rangeRestrict x.val
  left_inv x := by
    induction x using _oai_tp_inductionOn with
    | tmul m n =>
      simp only [rightMap_tmul]
      congr 1
      apply Subtype.ext
      exact range_fixed p hp m
    | add x y hx hy => simp_all
  right_inv x := by
    apply Subtype.ext
    have h : rightMap (B := B) p.range.subtype (rightMap (B := B) (N := N) p.rangeRestrict x.val) =
        rightMap (B := B) p x.val := by
      generalize x.val = y
      induction y using _oai_tp_inductionOn with
      | tmul m n => rfl
      | add a b ha hb => simp_all
    exact h.trans ((mem_fixed p x.val).1 x.property)
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' c x := Subtype.ext (map_smul _ c x)
end LittleFinitistic.TensorProjection

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.CornerTensor ===
section
namespace OAI
noncomputable section
open scoped TensorProduct

namespace LittleFinitistic.CornerTensor
open ThreeVertexAlgebra CornerSpaces CornerProjection TensorProjection
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module (TensorProduct k B Bᵐᵒᵖ) (TensorProduct k M N) := OAI.ExternalTensor.bimodule k B M N
universe u v
variable {k V W U : Type u} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]
variable (μ : W →ₗ[k] V →ₗ[k] U)
variable (N : Type v) [AddCommGroup N] [Module k N]
  [Module (ThreeVertexAlgebra μ)ᵐᵒᵖ N] [IsScalarTower k (ThreeVertexAlgebra μ)ᵐᵒᵖ N]

/-- The concrete corner tensor is the fixed submodule of the induced column. -/
public def cornerTensorEquiv (i j : Fin 3) :
    (corner μ i j ⊗[k] N) ≃ₗ[(ThreeVertexAlgebra μ)ᵐᵒᵖ]
    TensorProjection.fixed (B := ThreeVertexAlgebra μ) (N := N) (projection μ i j) :=
  (rightCongr (B := ThreeVertexAlgebra μ) (N := N) (rangeEquiv μ i j).symm).trans
    (imageTensorEquiv (B := ThreeVertexAlgebra μ) (N := N)
      (projection μ i j) (projection_idempotent μ i j))

/-- This fixed-space definition uses the original left vertex action on the column. -/
theorem fixed_iff_left_action (i j : Fin 3)
    (x : ExternalTensor.Column k (ThreeVertexAlgebra μ) N (vertex μ j)) :
    x ∈ TensorProjection.fixed (B := ThreeVertexAlgebra μ) (projection μ i j) ↔
      vertex μ i • x = x := by
  rw [TensorProjection.mem_fixed]
  have h : rightMap (B := ThreeVertexAlgebra μ) (projection μ i j) x = vertex μ i • x := by
    induction x using _oai_tp_inductionOn with
    | tmul m n => rfl
    | add x y hx hy => simp_all [smul_add]
  rw [h]

/-- Scalar tensor multiplication is right B-linear with the actual external action. -/
public def scalarTensorEquiv : (k ⊗[k] N) ≃ₗ[(ThreeVertexAlgebra μ)ᵐᵒᵖ] N where
  __ := (TensorProduct.lid k N).toAddEquiv
  map_smul' c x := by
    induction x using _oai_tp_inductionOn with
    | tmul r n =>
      change r • (c • n) = c • (r • n)
      exact smul_comm r c n
    | add x y hx hy => simp_all [smul_add]

/-- The diagonal vertex component of its own induced column is exactly N. -/
public def diagonalColumnEquiv (i : Fin 3) :
    TensorProjection.fixed (B := ThreeVertexAlgebra μ) (N := N) (projection μ i i)
      ≃ₗ[(ThreeVertexAlgebra μ)ᵐᵒᵖ] N :=
  (cornerTensorEquiv μ N i i).symm.trans
    ((rightCongr (B := ThreeVertexAlgebra μ) (N := N) (diagonalEquiv μ i)).trans
      (scalarTensorEquiv μ N))
end LittleFinitistic.CornerTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.ColumnComplex ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct ModuleCat.Algebra
noncomputable section
namespace ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

public instance rightModuleK (N : ModuleCat.{u} Bᵐᵒᵖ) : Module k N :=
  Module.compHom N (algebraMap k Bᵐᵒᵖ)
public instance rightModuleTower (N : ModuleCat.{u} Bᵐᵒᵖ) : IsScalarTower k Bᵐᵒᵖ N where
  smul_assoc r b n := by
    change (r • b) • n = (algebraMap k Bᵐᵒᵖ r) • (b • n)
    rw [Algebra.smul_def, mul_smul]
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module (TensorProduct k B Bᵐᵒᵖ) (TensorProduct k M N) := OAI.ExternalTensor.bimodule k B M N
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom

public abbrev Enveloping := B ⊗[k] Bᵐᵒᵖ
public abbrev RightComplex := CochainComplex (ModuleCat.{u} Bᵐᵒᵖ) ℤ
public abbrev BiComplex := CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ

/-- Induction by the actual left ideal Be, on right modules and maps. -/
public def columnFunctor (e : B) : ModuleCat.{u} Bᵐᵒᵖ ⥤ ModuleCat.{u} (Enveloping k B) where
  obj N := ModuleCat.of _ (Column k B N e)
  map f := ModuleCat.ofHom (columnMap k e f.hom)
  map_id N := by apply ModuleCat.hom_ext; exact map_id
  map_comp f g := by
    apply ModuleCat.hom_ext
    simpa [columnMap] using (map_comp (k := k) (LinearMap.id) (LinearMap.id) f.hom g.hom)
public instance columnFunctor_additive (e : B) : (columnFunctor k B e).Additive where
  map_add := by intros; apply ModuleCat.hom_ext; exact map_add_right _ _ _

public instance columnFunctor_linear (e : B) : (columnFunctor k B e).Linear k where
  map_smul f r := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ExternalTensor.map (k := k) LinearMap.id (r • f.hom) x =
      (algebraMap k (Enveloping k B) r) • (columnMap k e f.hom x)
    rw [map_smul_right]
    exact (IsScalarTower.algebraMap_smul (Enveloping k B) r _).symm

public abbrev columnComplex (e : B) : RightComplex B ⥤ BiComplex k B :=
  (columnFunctor k B e).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Right multiplication on the left tensor factor, natural in the right module. -/
public def pathNat (ei ej a : B) (ha : a * ei = a) :
    columnFunctor k B ej ⟶ columnFunctor k B ei where
  app N := ModuleCat.ofHom (columnPath k ei ej a ha)
  naturality {N N'} f := by
    apply ModuleCat.hom_ext
    ext x
    induction x using _oai_tp_inductionOn with
    | tmul c n => rfl
    | add x y hx hy =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

public abbrev path (ei ej a : B) (ha : a * ei = a) (D : RightComplex B) :
    (columnComplex k B ej).obj D ⟶ (columnComplex k B ei).obj D :=
  ((pathNat k B ei ej a ha).mapHomologicalComplex (ComplexShape.up ℤ)).app D

theorem path_naturality (ei ej a : B) (ha : a * ei = a)
    {D E : RightComplex B} (f : D ⟶ E) :
    (columnComplex k B ej).map f ≫ path k B ei ej a ha E =
      path k B ei ej a ha D ≫ (columnComplex k B ei).map f :=
  ((pathNat k B ei ej a ha).mapHomologicalComplex (ComplexShape.up ℤ)).naturality f

@[simp] theorem sum_f {C D : BiComplex k B} {I : Type} (s : Finset I)
    (f : I → (C ⟶ D)) (n : ℤ) : (∑ i ∈ s, f i).f n = ∑ i ∈ s, (f i).f n :=
  map_sum (Hom.fAddMonoidHom n) f s

@[simp] theorem sum_hom {S : Type*} [Ring S] {X Y : ModuleCat S}
    {I : Type} (s : Finset I) (f : I → (X ⟶ Y)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  map_sum ModuleCat.homAddEquiv f s

private theorem sum_smul_component_apply {R : Type u} [Ring R] [Algebra k R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} {I J : Type} [Fintype I] [Fintype J]
    (r : I → J → k) (f : I → J → (K ⟶ L)) (n : ℤ) (x : K.X n) :
    ((∑ i, ∑ j, r i j • f i j).f n).hom x =
      ∑ i, ∑ j, algebraMap k R (r i j) • ((f i j).f n).hom x := by
  have eval_sum {I : Type} (s : Finset I) (g : I → (K ⟶ L)) :
      (∑ i ∈ s, g i).f n = ∑ i ∈ s, (g i).f n :=
    map_sum (Hom.fAddMonoidHom n) g s
  simp only [eval_sum, smul_f_apply, ModuleCat.hom_sum,
    ModuleCat.hom_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

/-- The vertex-zero component vanishes by the actual quadratic relation in B. -/
theorem paths_relation {A J : Type} [Fintype A] [Fintype J]
    (e₀ e₁ e₂ : B) (a : A → B) (b : J → B)
    (ha : ∀ i, a i * e₀ = a i) (hb : ∀ j, b j * e₁ = b j)
    (r : A → J → k) (hr : ∑ i, ∑ j, r i j • (b j * a i) = 0)
    (D : RightComplex B) :
    ∑ i, ∑ j, r i j • (path k B e₁ e₂ (b j) (hb j) D ≫
      path k B e₀ e₁ (a i) (ha i) D) = 0 := by
  apply Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using _oai_tp_inductionOn with
  | add x y hx hy =>
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  | tmul c v =>
    erw [sum_smul_component_apply]
    change (∑ i, ∑ j, (algebraMap k (Enveloping k B) (r i j)) •
      ((pathMap e₀ e₁ (a i) (ha i) (pathMap e₁ e₂ (b j) (hb j) c)) ⊗ₜ[k] v)) = 0
    simp only [IsScalarTower.algebraMap_smul, TensorProduct.smul_tmul',
      ← TensorProduct.sum_tmul]
    have hz : (∑ i, ∑ j, r i j •
        pathMap e₀ e₁ (a i) (ha i) (pathMap e₁ e₂ (b j) (hb j) c)) = 0 := by
      apply Subtype.ext
      change ((leftIdeal B e₀).subtype.restrictScalars k)
        (∑ i, ∑ j, r i j • pathMap e₀ e₁ (a i) (ha i)
          (pathMap e₁ e₂ (b j) (hb j) c)) = 0
      simp only [map_sum, map_smul, LinearMap.restrictScalars_apply,
        Submodule.subtype_apply, pathMap_apply]
      calc
        _ = (c : B) * (∑ i, ∑ j, r i j • (b j * a i)) := by
          simp only [Finset.mul_sum, Algebra.mul_smul_comm, mul_assoc]
        _ = 0 := by rw [hr, mul_zero]
    rw [hz, TensorProduct.zero_tmul]
end ExternalTensor.Section4

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleVertex ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.BimoduleVertex

section
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

public abbrev restriction : Bᵐᵒᵖ →+* B ⊗[k] Bᵐᵒᵖ :=
  Algebra.TensorProduct.includeRight.toRingHom
public abbrev vertex (e : B) : B ⊗[k] Bᵐᵒᵖ := e ⊗ₜ[k] 1

theorem vertex_idempotent (e : B) (he : e*e=e) :
    vertex k B e * vertex k B e = vertex k B e := by
  simp [vertex,Algebra.TensorProduct.tmul_mul_tmul,he]

theorem vertex_commute (e : B) (b : Bᵐᵒᵖ) :
    vertex k B e * restriction k B b = restriction k B b * vertex k B e := by
  simp [vertex,restriction,Algebra.TensorProduct.tmul_mul_tmul]

/-- The original left vertex action, with the right B-module structure retained. -/
public abbrev functor (e : B) : ModuleCat.{u} (B ⊗[k] Bᵐᵒᵖ) ⥤ ModuleCat.{u} Bᵐᵒᵖ :=
  VertexFunctor.functor (restriction k B) (vertex k B e) (vertex_commute k B e)

theorem map_shortExact (e : B) (he : e*e=e)
    (S : ShortComplex (ModuleCat.{u} (B ⊗[k] Bᵐᵒᵖ))) (hS : S.ShortExact) :
    (S.map (functor k B e)).ShortExact :=
  VertexFunctor.map_shortExact _ _ (vertex_idempotent k B e he) _ S hS

end
universe u
variable {k : Type u} [Field k]
variable {V W U : Type u} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
variable (μ : W →ₗ[k] V →ₗ[k] U)
variable (N : ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ)
local instance {k B} [Field k] [Ring B] [Algebra k B] (N : ModuleCat Bᵐᵒᵖ) : Module k N := OAI.ExternalTensor.Section4.rightModuleK k B N
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module (TensorProduct k B Bᵐᵒᵖ) (TensorProduct k M N) := OAI.ExternalTensor.bimodule k B M N

public abbrev columnObj (j : Fin 3) : ModuleCat.{u} ((ThreeVertexAlgebra μ) ⊗[k] (ThreeVertexAlgebra μ)ᵐᵒᵖ) :=
  ModuleCat.of _ (ExternalTensor.Column k (ThreeVertexAlgebra μ) N (ThreeVertexAlgebra.vertex μ j))
public abbrev columnFixed (i j : Fin 3) :=
  VertexFunctor.fixed (restriction k (ThreeVertexAlgebra μ)) (vertex k (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ i))
    (vertex_commute k (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ i)) (columnObj μ N j)

/-- Identifies the original enveloping vertex action with its corner projector. -/
public def columnFixedEquiv (i j : Fin 3) :
    columnFixed μ N i j ≃ₗ[(ThreeVertexAlgebra μ)ᵐᵒᵖ]
    TensorProjection.fixed (B := (ThreeVertexAlgebra μ)) (N := N) (CornerProjection.projection μ i j) := by
  refine
    { toFun := fun x => ⟨x.val, ?_⟩
      invFun := fun x => ⟨x.val, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun b x => ?_ }
  · apply (CornerTensor.fixed_iff_left_action μ N i j _).2
    have hx := (VertexFunctor.mem_fixed _ _ _ _ x.val).1 x.property
    change (ThreeVertexAlgebra.vertex μ i ⊗ₜ[k] (1 : (ThreeVertexAlgebra μ)ᵐᵒᵖ)) • x.val = x.val at hx
    exact (ExternalTensor.left_eq_enveloping k (ThreeVertexAlgebra μ)
      (ExternalTensor.leftIdeal (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ j)) N
      (ThreeVertexAlgebra.vertex μ i) x.val).trans hx
  · apply Subtype.ext
    exact (ExternalTensor.right_eq_enveloping k (ThreeVertexAlgebra μ)
      (ExternalTensor.leftIdeal (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ j)) N b x.val).symm

  · apply (VertexFunctor.mem_fixed _ _ _ _ _).2
    have hx := (CornerTensor.fixed_iff_left_action μ N i j x.val).1 x.property
    exact (ExternalTensor.left_eq_enveloping k (ThreeVertexAlgebra μ)
      (ExternalTensor.leftIdeal (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ j)) N
      (ThreeVertexAlgebra.vertex μ i) x.val).symm.trans hx
/-- A column's own vertex is its original right module, with no replacement action. -/
public def diagonalEquiv (i : Fin 3) :
    (functor k (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ i)).obj
      ((ExternalTensor.Section4.columnFunctor k (ThreeVertexAlgebra μ)
        (ThreeVertexAlgebra.vertex μ i)).obj N) ≃ₗ[(ThreeVertexAlgebra μ)ᵐᵒᵖ] N :=
  (columnFixedEquiv μ N i i).trans (CornerTensor.diagonalColumnEquiv μ N i)
end LittleFinitistic.BimoduleVertex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexColumnModels ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.VertexColumnModels
universe u
variable {k V W U : Type u} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
variable (μ : W →ₗ[k] V →ₗ[k] U)
variable (N : ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ)
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module (TensorProduct k B Bᵐᵒᵖ) (TensorProduct k M N) := OAI.ExternalTensor.bimodule k B M N

/-- The actual vertex of an induced column is its path-corner tensor. -/
public def cornerEquiv (i j : Fin 3) :
    BimoduleVertex.columnFixed μ N i j ≃ₗ[(ThreeVertexAlgebra μ)ᵐᵒᵖ] (CornerSpaces.corner μ i j ⊗[k] N) :=
  (BimoduleVertex.columnFixedEquiv μ N i j).trans
    (CornerTensor.cornerTensorEquiv μ N i j).symm

/-- Vertices below the directed support have zero actual column component. -/
theorem reverse_zero (i j : Fin 3) (hij : i < j) :
    Subsingleton (BimoduleVertex.columnFixed μ N i j) := by
  have hc : Subsingleton (CornerSpaces.corner μ i j) :=
    ⟨fun x y => (CornerSpaces.corner_zero_of_lt μ i j hij x).trans
      (CornerSpaces.corner_zero_of_lt μ i j hij y).symm⟩
  let := hc
  have ht : ∀ x : CornerSpaces.corner μ i j ⊗[k] N, x = 0 := by
    intro x
    induction x using _oai_tp_inductionOn with
    | tmul x n => simp [Subsingleton.elim x 0]
    | add x y hx hy => simp [hx,hy]
  refine ⟨fun x y => (cornerEquiv μ N i j).injective ?_⟩
  exact (ht _).trans (ht _).symm

/-- The inverse diagonal equivalence is the manuscript's original insertion e_i tensor n. -/
theorem diagonal_symm_val (i : Fin 3) (n : N) :
    ((BimoduleVertex.diagonalEquiv μ N i).symm n).val =
      ExternalTensor.columnInclusion k (ThreeVertexAlgebra μ) N (ThreeVertexAlgebra.vertex μ i) n := by
  change (⟨(1 : k) • ThreeVertexAlgebra.vertex μ i, _⟩ :
    ExternalTensor.leftIdeal (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ i)) ⊗ₜ[k] n =
      ExternalTensor.generator (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ i) ⊗ₜ[k] n
  congr 1
  apply Subtype.ext
  exact one_smul k _

end LittleFinitistic.VertexColumnModels

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexColumnComplex ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.VertexColumnComplex
universe u
variable {k V W U : Type u} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
variable (μ : W →ₗ[k] V →ₗ[k] U)
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module (TensorProduct k B Bᵐᵒᵖ) (TensorProduct k M N) := OAI.ExternalTensor.bimodule k B M N

public abbrev vertexColumn (i j : Fin 3) : ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ ⥤ ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ :=
  ExternalTensor.Section4.columnFunctor k (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ j) ⋙
    BimoduleVertex.functor k (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ i)

/-- The diagonal insertion is natural in the original right module. -/
public def diagonalNatIso (i : Fin 3) : 𝟭 (ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ) ≅ vertexColumn μ i i :=
  NatIso.ofComponents (fun N => (BimoduleVertex.diagonalEquiv μ N i).symm.toModuleIso) (by
    intro M N f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro n
    apply Subtype.ext
    change ((BimoduleVertex.diagonalEquiv μ N i).symm (f.hom n)).val =
      ExternalTensor.columnMap k (ThreeVertexAlgebra.vertex μ i) f.hom
        (((BimoduleVertex.diagonalEquiv μ M i).symm n).val)
    rw [VertexColumnModels.diagonal_symm_val,VertexColumnModels.diagonal_symm_val]
    rfl)

/-- On actual complexes, the diagonal vertex is the original complex via its specified insertion. -/
public def diagonalComplexIso (i : Fin 3) (D : CochainComplex (ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ) ℤ) :
    D ≅ ((vertexColumn μ i i).mapHomologicalComplex (.up ℤ)).obj D :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (diagonalNatIso μ i).app (D.X n))
    (fun n m _ => ((diagonalNatIso μ i).hom.naturality (D.d n m)).symm)

/-- Every term of a reverse vertex column is zero, hence the actual complex is zero. -/
theorem reverse_isZero (i j : Fin 3) (hij : i < j)
    (D : CochainComplex (ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ) ℤ) :
    IsZero (((vertexColumn μ i j).mapHomologicalComplex (.up ℤ)).obj D) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (VertexColumnModels.reverse_zero μ (D.X n) i j hij).elim _ _
end LittleFinitistic.VertexColumnComplex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.ChainRepresentatives ===
section
namespace OAI

namespace LittleFinitistic.ChainRepresentatives
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex

variable {k : Type*} [CommRing k]
variable {V : Type*} [Category V] [Preadditive V] [Linear k V]
variable {ι : Type*} {s : ComplexShape ι}

/-- Choosing chain representatives of a finite quadratic diagram supplies actual,
specified null-homotopies for all its relations. -/
theorem quadratic_chain_representatives (na nb nr : ℕ)
    (D₀ D₁ D₂ : HomologicalComplex V s)
    (a : Fin na → ((HomotopyCategory.quotient V s).obj D₀ ⟶
      (HomotopyCategory.quotient V s).obj D₁))
    (b : Fin nb → ((HomotopyCategory.quotient V s).obj D₁ ⟶
      (HomotopyCategory.quotient V s).obj D₂))
    (c : Fin nr → Fin na → Fin nb → k)
    (hc : ∀ t, ∑ i, ∑ j, c t i j • (a i ≫ b j) = 0) :
    ∃ (f : Fin na → (D₀ ⟶ D₁)) (g : Fin nb → (D₁ ⟶ D₂)),
      (∀ i, (HomotopyCategory.quotient V s).map (f i) = a i) ∧
      (∀ j, (HomotopyCategory.quotient V s).map (g j) = b j) ∧
      Nonempty (∀ t, Homotopy (∑ i, ∑ j, c t i j • (f i ≫ g j)) 0) := by
  classical
  let q := HomotopyCategory.quotient V s
  let f := fun i => q.preimage (a i)
  let g := fun j => q.preimage (b j)
  have hf (i) : q.map (f i) = a i := q.map_preimage _
  have hg (j) : q.map (g j) = b j := q.map_preimage _
  refine ⟨f,g,hf,hg,⟨fun t => ?_⟩⟩
  apply HomotopyCategory.homotopyOfEq
  change q.map (∑ i, ∑ j, c t i j • (f i ≫ g j)) = q.map 0
  simp only [Functor.map_sum,Functor.map_smul,Functor.map_comp,hf,hg,Functor.map_zero,hc]

/-- In cochain conventions the chosen homotopy has degree minus one, with the
exact differential equation used in the tensor construction. -/
theorem cochain_null_homotopy_equation {D E : CochainComplex V ℤ}
    (f : D ⟶ E) (h : Homotopy f 0) (i : ℤ) :
    f.f i = D.d i (i+1) ≫ h.hom (i+1) i + h.hom i (i-1) ≫ E.d (i-1) i := by
  have hi := h.comm i
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel i (i+1) by simp),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (i-1) i by simp)] at hi
  simpa only [zero_f,add_zero] using hi
end LittleFinitistic.ChainRepresentatives

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.RectificationTotal ===
section
namespace OAI

namespace LittleFinitistic.RectificationTotal
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex HomComplex

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
variable {L₀ L₁ L₂ : CochainComplex C ℤ} (p : L₁ ⟶ L₀) (q : L₂ ⟶ L₁)
  (h : Homotopy (q ≫ p) 0)

/-- The relation null-homotopy extends p over the first cone. -/
public noncomputable def rectifyingMap : mappingCone q ⟶ L₀ :=
  mappingCone.desc q (Cochain.ofHomotopy h) p (by simp [δ_ofHomotopy])

/-- A genuine cochain complex rectifying a three-column homotopy diagram.
The cone convention fixes all differential signs; the three-column term
isomorphism is given below. -/
public noncomputable def total : CochainComplex C ℤ := mappingCone (rectifyingMap p q h)

/-- The total complex has exactly the three finite columns. -/
public noncomputable def termIso (i : ℤ) :
    (total p q h).X i ≅ (L₂.X (i+2) ⊞ L₁.X (i+1)) ⊞ L₀.X i :=
  homotopyCofiber.XIsoBiprod (rectifyingMap p q h) i (i+1) (by simp) ≪≫
    biprod.mapIso (homotopyCofiber.XIsoBiprod q (i+1) (i+2) (by simp; omega)) (Iso.refl _)

@[simp] theorem total_isZero (i : ℤ) :
    IsZero ((total p q h).X i) ↔
      (IsZero (L₂.X (i+2)) ∧ IsZero (L₁.X (i+1))) ∧ IsZero (L₀.X i) := by
  rw [(termIso p q h i).isZero_iff,biprod_isZero_iff,biprod_isZero_iff]

/-- Bounded columns give a bounded actual total complex. -/
theorem total_bounded (lo hi : ℤ)
    (h₀ : ∀ i, i < lo ∨ hi < i → IsZero (L₀.X i))
    (h₁ : ∀ i, i < lo ∨ hi < i → IsZero (L₁.X i))
    (h₂ : ∀ i, i < lo ∨ hi < i → IsZero (L₂.X i)) :
    ∀ i, i < lo-2 ∨ hi < i → IsZero ((total p q h).X i) := by
  intro i hi'
  rw [total_isZero]
  exact ⟨⟨h₂ _ (by omega),h₁ _ (by omega)⟩,h₀ _ (by omega)⟩

/-- Termwise projectivity is preserved by the concrete three-column construction. -/
theorem total_projective (h₀ : ∀ i, Projective (L₀.X i))
    (h₁ : ∀ i, Projective (L₁.X i)) (h₂ : ∀ i, Projective (L₂.X i)) :
    ∀ i, Projective ((total p q h).X i) := by
  intro i
  let := h₀ i
  let := h₁ (i+1)
  let := h₂ (i+2)
  apply Projective.of_iso (termIso p q h i).symm
  infer_instance

/-- The original zero column includes by an actual chain map. -/
public noncomputable def inclusion : L₀ ⟶ total p q h := mappingCone.inr (rectifyingMap p q h)

/-- The first-column boundary vanishes by a specified chain homotopy in the total.
For the induced B-arrow columns this is exactly the arrow compatibility homotopy. -/
public noncomputable def boundaryHomotopy : Homotopy (p ≫ inclusion p q h) 0 := by
  let f := rectifyingMap p q h
  let H : Homotopy (f ≫ mappingCone.inr f) 0 :=
    (Cochain.equivHomotopy _ _).symm ⟨mappingCone.inl f,by simp⟩
  have H' := H.compLeft (mappingCone.inr q)
  have heq : mappingCone.inr q ≫ f = p := mappingCone.inr_desc _ _ _ _
  rw [← Category.assoc,heq,CategoryTheory.Limits.comp_zero] at H'
  exact H'

variable {D : Type*} [Category D] [Preadditive D] [HasBinaryBiproducts D]

/-- Projectivity after an additive forgetful functor, needed for right projectivity
of a total built in the category of bimodules. -/
theorem total_projective_after (F : C ⥤ D) [F.Additive]
    (h₀ : ∀ i, Projective (F.obj (L₀.X i)))
    (h₁ : ∀ i, Projective (F.obj (L₁.X i)))
    (h₂ : ∀ i, Projective (F.obj (L₂.X i))) :
    ∀ i, Projective (F.obj ((total p q h).X i)) := by
  intro i
  let := h₀ i
  let := h₁ (i+1)
  let := h₂ (i+2)
  let := preservesBinaryBiproducts_of_preservesBiproducts F
  let e := F.mapIso (termIso p q h i) ≪≫ F.mapBiprod _ _ ≪≫
    biprod.mapIso (F.mapBiprod _ _) (Iso.refl _)
  apply Projective.of_iso e.symm
  infer_instance
end LittleFinitistic.RectificationTotal

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.RectificationAcyclic ===
section
namespace OAI

namespace LittleFinitistic.RectificationAcyclic
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

variable {C : Type*} [Category C] [Abelian C]

/-- The ordinary cone of a quasi-isomorphism is acyclic. -/
theorem cone_acyclic {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] :
    (mappingCone f).Acyclic := by
  let P := HomotopyCategory.subcategoryAcyclic C
  have hf : P.trW ((HomotopyCategory.quotient C (.up ℤ)).map f) := by
    rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic,
      HomotopyCategory.quotient_map_mem_quasiIso_iff,HomologicalComplex.mem_quasiIso_iff]
    infer_instance
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  have hz := (P.trW_iff_of_distinguished (mappingCone.triangleh f) hT).1 hf
  exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).1 hz

/-- The total of a strict short exact sequence of complexes is acyclic. This is
applied to the associated graded source-index pieces in rectification. -/
theorem short_exact_total_acyclic (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact) :
    (RectificationTotal.total S.g S.f (Homotopy.ofEq S.zero)).Acyclic := by
  have he : RectificationTotal.rectifyingMap S.g S.f (Homotopy.ofEq S.zero) =
      mappingCone.descShortComplex S := by
    simp only [RectificationTotal.rectifyingMap,CochainComplex.HomComplex.Cochain.ofHomotopy_ofEq,
      mappingCone.descShortComplex]
  change (mappingCone (RectificationTotal.rectifyingMap S.g S.f (Homotopy.ofEq S.zero))).Acyclic
  rw [he]
  let := mappingCone.quasiIso_descShortComplex hS
  exact cone_acyclic _

/-- Bounded-above acyclic complexes of projectives admit an actual contraction. -/
public noncomputable def contractBoundedProjective (K : CochainComplex C ℤ) (hi : ℤ)
    [K.IsStrictlyLE hi] [∀ i, Projective (K.X i)] (hK : K.Acyclic) :
    Homotopy (𝟙 K) 0 := by
  letI := CochainComplex.isKProjective_of_projective K hi
  exact CochainComplex.IsKProjective.homotopyZero (𝟙 K) hK

/-- A quasi-isomorphism between bounded-above projective complexes has an actual
chain-map inverse up to specified homotopies, retaining the given forward map. -/
theorem bounded_projective_homotopy_inverse {K L : CochainComplex C ℤ}
    (f : K ⟶ L) [QuasiIso f] (hi : ℤ) [K.IsStrictlyLE hi] [L.IsStrictlyLE hi]
    [∀ i, Projective (K.X i)] [∀ i, Projective (L.X i)] :
    ∃ g : L ⟶ K, Nonempty (Homotopy (f ≫ g) (𝟙 K)) ∧
      Nonempty (Homotopy (g ≫ f) (𝟙 L)) := by
  classical
  have : (mappingCone f).IsStrictlyLE hi := by
    rw [isStrictlyLE_iff]
    intro i hi'
    rw [mappingCone.isZero_X_iff]
    exact ⟨K.isZero_of_isStrictlyLE hi _ (by omega),L.isZero_of_isStrictlyLE hi _ hi'⟩
  have (degree : ℤ) : Projective ((mappingCone f).X degree) := by
    apply Projective.of_iso (homotopyCofiber.XIsoBiprod f degree (degree+1) (by simp)).symm
    infer_instance
  let q := HomotopyCategory.quotient C (.up ℤ)
  have hzero : IsZero (q.obj (mappingCone f)) :=
    (HomotopyCategory.isZero_quotient_obj_iff _).2
      ⟨contractBoundedProjective _ hi (cone_acyclic f)⟩
  have : IsIso (q.map f) :=
    ((mappingCone.triangleh f).isZero₃_iff_isIso₁
      (HomotopyCategory.mappingCone_triangleh_distinguished f)).1 hzero
  let g := q.preimage (inv (q.map f))
  have hg : q.map g = inv (q.map f) := q.map_preimage _
  refine ⟨g,⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩,
    ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  · change q.map (f ≫ g) = q.map (𝟙 K)
    rw [Functor.map_comp,hg,IsIso.hom_inv_id,q.map_id]
  · change q.map (g ≫ f) = q.map (𝟙 L)
    rw [Functor.map_comp,hg,IsIso.inv_hom_id,q.map_id]

/-- A finite decreasing filtration with acyclic successive quotients is acyclic.
The hypotheses are actual short exact sequences of complexes. -/
theorem finite_exact_filtration_acyclic (n : ℕ)
    (F G : ℕ → CochainComplex C ℤ)
    (u : ∀ i, F (i+1) ⟶ F i) (v : ∀ i, F i ⟶ G i)
    (huv : ∀ i, u i ≫ v i = 0)
    (hseq : ∀ i, i < n → (ShortComplex.mk (u i) (v i) (huv i)).ShortExact)
    (hG : ∀ i, i < n → (G i).Acyclic) (hn : (F n).Acyclic) :
    (F 0).Acyclic := by
  apply Nat.decreasingInduction (motive := fun i _ => (F i).Acyclic) ?_ hn (Nat.zero_le n)
  intro i hi hnext
  exact (hseq i hi).acyclic_X₂ hnext (hG i hi)

/-- A short exact inclusion with acyclic quotient is a quasi-isomorphism. -/
theorem quasiIso_of_acyclic_quotient (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact) (hQ : S.X₃.Acyclic) : QuasiIso S.f := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (HomologicalComplex.homologyMap S.f i) :=
    (hS.homology_exact₁ (i-1) i (by change i-1+1=i; omega)).mono_g
      ((hQ (i-1)).isZero_homology.eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap S.f i) :=
    (hS.homology_exact₂ i).epi_f ((hQ i).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The given inclusion, rather than an unspecified replacement, has an actual
homotopy inverse once its quotient is proved acyclic by the finite filtration. -/
theorem inclusion_homotopy_inverse (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact) (hQ : S.X₃.Acyclic) (hi : ℤ)
    [S.X₁.IsStrictlyLE hi] [S.X₂.IsStrictlyLE hi]
    [∀ i, Projective (S.X₁.X i)] [∀ i, Projective (S.X₂.X i)] :
    ∃ g : S.X₂ ⟶ S.X₁, Nonempty (Homotopy (S.f ≫ g) (𝟙 S.X₁)) ∧
      Nonempty (Homotopy (g ≫ S.f) (𝟙 S.X₂)) := by
  let := quasiIso_of_acyclic_quotient S hS hQ
  exact bounded_projective_homotopy_inverse S.f hi
end LittleFinitistic.RectificationAcyclic

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.RelationSequence ===
section
namespace OAI

namespace LittleFinitistic.RelationSequence
open CategoryTheory CategoryTheory.Limits
open QuadraticEncoding

variable {k : Type*} [Field k] {d t : ℕ} (P : Relations k d t)

/-- The actual length-two relation subspace, all paths, and their quotient. -/
public noncomputable def sequence : ShortComplex (ModuleCat k) where
  X₁ := ModuleCat.of k (relationSpace P)
  X₂ := ModuleCat.of k (Paths k d)
  X₃ := ModuleCat.of k (Paths k d ⧸ relationSpace P)
  f := ModuleCat.ofHom
    { toFun := fun x => x.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  g := ModuleCat.ofHom
    { toFun := (relationSpace P).mkQ
      map_add' := (relationSpace P).mkQ.map_add
      map_smul' := (relationSpace P).mkQ.map_smul }
  zero := by ext x; exact (Submodule.Quotient.mk_eq_zero _).2 x.property

/-- No additional relation appears: the path quotient sequence is genuinely exact. -/
theorem sequence_shortExact : (sequence P).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change (relationSpace P).mkQ x = 0 ↔ ∃ y : relationSpace P, (y : Paths k d) = x
    constructor
    · intro hx
      exact ⟨⟨x,(Submodule.Quotient.mk_eq_zero _).1 hx⟩,rfl⟩
    · rintro ⟨y,hy⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 (hy ▸ y.property)
  · exact (relationSpace P).injective_subtype
  · exact (relationSpace P).mkQ_surjective

/-- Over the base field this exact sequence has an actual splitting. -/
public noncomputable def sequenceSplitting : (sequence P).Splitting :=
  (sequence_shortExact P).splittingOfProjective

/-- The finite relation basis used by the manuscript exists for this exact subspace. -/
public noncomputable def relationBasis : Module.Basis (Fin (Module.finrank k (relationSpace P))) k
    (relationSpace P) := by
  letI : Module.Free k (relationSpace P) := Module.Free.of_divisionRing k (relationSpace P)
  exact Module.finBasis k (relationSpace P)

/-- Tensoring the split path sequence with a complex, or applying any additive
realization functor, gives a short exact sequence of actual complexes. -/
theorem realized_sequence_shortExact {C : Type*} [Category C] [Abelian C]
    (F : ModuleCat k ⥤ CochainComplex C ℤ) [F.Additive] :
    ((sequence P).map F).ShortExact :=
  ((sequenceSplitting P).map F).shortExact

/-- The (0,2) associated graded total is acyclic after such a realization. -/
theorem realized_sequence_total_acyclic {C : Type*} [Category C] [Abelian C]
    (F : ModuleCat k ⥤ CochainComplex C ℤ) [F.Additive] :
    (RectificationTotal.total ((sequence P).map F).g ((sequence P).map F).f
      (Homotopy.ofEq ((sequence P).map F).zero)).Acyclic :=
  RectificationAcyclic.short_exact_total_acyclic _ (realized_sequence_shortExact P F)
end LittleFinitistic.RelationSequence

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.TensorComplex ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
open CategoryTheory
namespace LittleFinitistic.TensorComplex
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

public abbrev ScalarModule (N : ModuleCat.{u} Bᵐᵒᵖ) :=
  (ModuleCat.restrictScalars (algebraMap k Bᵐᵒᵖ)).obj N

public instance scalarTower (N : ModuleCat.{u} Bᵐᵒᵖ) :
    IsScalarTower k Bᵐᵒᵖ (ScalarModule k B N) where
  smul_assoc c b n := by
    change (c • b) • (n : N) = algebraMap k Bᵐᵒᵖ c • (b • (n : N))
    rw [Algebra.smul_def,mul_smul]

variable {k B}
/-- The actual tensor differential, with the original right B-action. -/
public def mapRight (M : ModuleCat.{u} k) {N N' : ModuleCat.{u} Bᵐᵒᵖ} (g : N ⟶ N') :
    (M ⊗[k] ScalarModule k B N) →ₗ[Bᵐᵒᵖ] (M ⊗[k] ScalarModule k B N') where
  __ := (TensorProduct.map LinearMap.id
    ((ModuleCat.restrictScalars (algebraMap k Bᵐᵒᵖ)).map g).hom).toAddMonoidHom
  map_smul' c x := by
    induction x using _oai_tp_inductionOn with
    | tmul m n =>
      change TensorProduct.mk k M (ScalarModule k B N') m (g.hom (c • (n : N))) = TensorProduct.mk k M (ScalarModule k B N') m (c • g.hom n)
      exact congrArg (TensorProduct.mk k M (ScalarModule k B N') m) (g.hom.map_smul c (n : N))
    | add x y hx hy => simp_all [smul_add]

@[simp] theorem mapRight_tmul (M : ModuleCat.{u} k) {N N' : ModuleCat.{u} Bᵐᵒᵖ}
    (g : N ⟶ N') (m : M) (n : ScalarModule k B N) :
    mapRight M g (m ⊗ₜ[k] n) = TensorProduct.mk k M (ScalarModule k B N') m (g.hom n) := rfl

variable (D : CochainComplex (ModuleCat.{u} Bᵐᵒᵖ) ℤ)
/-- Tensor a vector space with every term and differential of the given right-module complex. -/
public def complex (M : ModuleCat.{u} k) : CochainComplex (ModuleCat.{u} Bᵐᵒᵖ) ℤ where
  X i := ModuleCat.of Bᵐᵒᵖ (M ⊗[k] ScalarModule k B (D.X i))
  d i j := ModuleCat.ofHom (mapRight M (D.d i j))
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using _oai_tp_inductionOn with
    | tmul m n =>
      have h : (D.d i j).hom (n : D.X i) = 0 := by rw [D.shape i j hij]; rfl
      exact (congrArg (TensorProduct.mk k M (ScalarModule k B (D.X j)) m) h).trans
        (map_zero (TensorProduct.mk k M (ScalarModule k B (D.X j)) m))
    | add x y hx hy =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  d_comp_d' i j l hij hjl := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using _oai_tp_inductionOn with
    | tmul m n =>
      change TensorProduct.mk k M (ScalarModule k B (D.X l)) m ((D.d j l).hom ((D.d i j).hom n)) = 0
      have h := congrArg (fun f : D.X i ⟶ D.X l => f.hom n) (D.d_comp_d i j l)
      change (D.d j l).hom ((D.d i j).hom n) = 0 at h
      exact (congrArg (TensorProduct.mk k M (ScalarModule k B (D.X l)) m) h).trans
        (map_zero (TensorProduct.mk k M (ScalarModule k B (D.X l)) m))
    | add x y hx hy =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

/-- The first-factor tensor map is a chain map. -/
public def complexMap {M M' : ModuleCat.{u} k} (f : M ⟶ M') : complex D M ⟶ complex D M' where
  f i := ModuleCat.ofHom (TensorProjection.rightMap (B := B)
    (N := ScalarModule k B (D.X i)) f.hom)
  comm' i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using _oai_tp_inductionOn with
    | tmul m n => rfl
    | add x y hx hy =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

/-- The genuine additive tensor-with-D functor required by the path exact sequence. -/
public def tensorFunctor : ModuleCat.{u} k ⥤ CochainComplex (ModuleCat.{u} Bᵐᵒᵖ) ℤ where
  obj := complex D
  map := complexMap D
  map_id M := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using _oai_tp_inductionOn with
    | tmul m n => rfl
    | add x y hx hy =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  map_comp f g := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using _oai_tp_inductionOn with
    | tmul m n => rfl
    | add x y hx hy =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

public instance tensorFunctor_additive : (tensorFunctor (k := k) D).Additive where
  map_add {M M'} {f g} := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using _oai_tp_inductionOn with
    | tmul m n => exact TensorProduct.add_tmul _ _ _
    | add x y hx hy =>
      change TensorProjection.rightMap (B := B) (f.hom + g.hom) (x+y) =
        TensorProjection.rightMap (B := B) f.hom (x+y) + TensorProjection.rightMap (B := B) g.hom (x+y)
      simp only [map_add]
      change TensorProjection.rightMap (B := B) (f.hom + g.hom) x =
        TensorProjection.rightMap (B := B) f.hom x + TensorProjection.rightMap (B := B) g.hom x at hx
      change TensorProjection.rightMap (B := B) (f.hom + g.hom) y =
        TensorProjection.rightMap (B := B) f.hom y + TensorProjection.rightMap (B := B) g.hom y at hy
      rw [hx,hy]
      abel

/-- The adjacent-vertex graded piece is the cone of the path-space identity. -/
theorem adjacent_total_acyclic (M : ModuleCat.{u} k) :
    (CochainComplex.mappingCone (𝟙 (complex D M))).Acyclic :=
  RectificationAcyclic.cone_acyclic _

/-- The source-0 path-relation graded piece is acyclic for the actual tensor functor. -/
theorem relation_total_acyclic {d t : ℕ} (P : QuadraticEncoding.Relations k d t) :
    (RectificationTotal.total ((RelationSequence.sequence P).map (tensorFunctor (k := k) D)).g
      ((RelationSequence.sequence P).map (tensorFunctor (k := k) D)).f
      (Homotopy.ofEq ((RelationSequence.sequence P).map (tensorFunctor (k := k) D)).zero)).Acyclic :=
  RelationSequence.realized_sequence_total_acyclic P (tensorFunctor (k := k) D)
end LittleFinitistic.TensorComplex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.CornerColumnComplex ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.CornerColumnComplex
universe u
variable {k V W U : Type u} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
variable (μ : W →ₗ[k] V →ₗ[k] U)
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module (TensorProduct k B Bᵐᵒᵖ) (TensorProduct k M N) := OAI.ExternalTensor.bimodule k B M N

/-- Embed an actual corner into the principal left ideal of its source vertex. -/
public def cornerToIdeal (i j : Fin 3) : CornerSpaces.corner μ i j →ₗ[k]
    ExternalTensor.leftIdeal (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ j) where
  toFun x := ⟨x.val,⟨x.val,CornerProjection.corner_right_fixed μ i j x⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The corner equivalence retains the actual tensor insertion on pure tensors. -/
theorem corner_symm_tmul_val (N : ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ)
    (i j : Fin 3) (x : CornerSpaces.corner μ i j) (n : N) :
    ((VertexColumnModels.cornerEquiv μ N i j).symm (x ⊗ₜ[k] n)).val =
      cornerToIdeal μ i j x ⊗ₜ[k] n := by
  rfl

/-- Every actual vertex column is its concrete corner-tensor complex. -/
public def complexIso (i j : Fin 3)
    (D : CochainComplex (ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ) ℤ) :
    TensorComplex.complex D (ModuleCat.of k (CornerSpaces.corner μ i j)) ≅
      ((VertexColumnComplex.vertexColumn μ i j).mapHomologicalComplex (.up ℤ)).obj D :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (VertexColumnModels.cornerEquiv μ (D.X n) i j).symm.toModuleIso) (by
      intro n m hnm
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      induction x using _oai_tp_inductionOn with
      | tmul c v => rfl
      | add x y hx hy =>
        exact (map_add _ _ _).trans
          ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm))
end LittleFinitistic.CornerColumnComplex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.CornerColumnPaths ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.CornerColumnPaths
universe u
variable {k V W U : Type u} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
variable (μ : W →ₗ[k] V →ₗ[k] U)
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module (TensorProduct k B Bᵐᵒᵖ) (TensorProduct k M N) := OAI.ExternalTensor.bimodule k B M N

/-- Right multiplication by the original path on the actual vertex corner. -/
public def cornerMap (v i j : Fin 3) (a : ThreeVertexAlgebra μ)
    (ha : a * ThreeVertexAlgebra.vertex μ i = a) :
    CornerSpaces.corner μ v j →ₗ[k] CornerSpaces.corner μ v i where
  toFun x := ⟨x.val*a,by
    change ThreeVertexAlgebra.vertex μ v * (x.val*a) * ThreeVertexAlgebra.vertex μ i = x.val*a
    calc
      _ = (ThreeVertexAlgebra.vertex μ v * x.val) *
        (a * ThreeVertexAlgebra.vertex μ i) := by simp only [mul_assoc]
      _ = x.val*a := by rw [CornerProjection.corner_left_fixed,ha]⟩
  map_add' x y := Subtype.ext (add_mul _ _ _)
  map_smul' c x := Subtype.ext (smul_mul_assoc _ _ _)

/-- The corner-tensor identification carries the actual induced path map to right multiplication. -/
theorem path_naturality (v i j : Fin 3) (a : ThreeVertexAlgebra μ)
    (ha : a * ThreeVertexAlgebra.vertex μ i = a)
    (D : CochainComplex (ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ) ℤ) :
    TensorComplex.complexMap D (ModuleCat.ofHom (cornerMap μ v i j a ha)) ≫
        (CornerColumnComplex.complexIso μ v i D).hom =
      (CornerColumnComplex.complexIso μ v j D).hom ≫
        ((BimoduleVertex.functor k (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ v)).mapHomologicalComplex (.up ℤ)).map
          (ExternalTensor.Section4.path k (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ i)
            (ThreeVertexAlgebra.vertex μ j) a ha D) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using _oai_tp_inductionOn with
  | tmul c z => rfl
  | add x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

end LittleFinitistic.CornerColumnPaths

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.RelationBasisCoefficients ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.RelationBasisCoefficients
open QuadraticEncoding
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

/-- The actual ordered length-two path basis, with the later arrow first. -/
public def pathBasis : Module.Basis (Fin (d+1) × Fin (d+1)) k (Paths k d) :=
  (Pi.basisFun k (Fin (d+1))).tensorProduct (Pi.basisFun k (Fin (d+1)))

/-- Coefficient of the path b a in a vector of the actual relation subspace. -/
public def coefficient (r : relationSpace P) (a b : Fin (d+1)) : k :=
  (pathBasis (k := k) (d := d)).repr r.val (b,a)

theorem expansion (r : relationSpace P) :
    (∑ a, ∑ b, coefficient P r a b • (basis b ⊗ₜ[k] basis a)) = r.val := by
  rw [Finset.sum_comm]
  simpa only [coefficient,pathBasis,Fintype.sum_prod_type,
    Module.Basis.tensorProduct_apply,Pi.basisFun_apply,basis] using
    (pathBasis (k := k) (d := d)).sum_repr r.val

/-- Every vector in the chosen relation basis gives the genuine algebra equation. -/
theorem algebra_relation (r : relationSpace P) :
    (∑ a, ∑ b, coefficient P r a b • (arrow12 P b * arrow01 P a)) = 0 := by
  have h := (pathMap_eq_zero_iff P r.val).2 r.property
  rw [← expansion P r] at h
  simpa only [map_sum,map_smul,← arrow_product] using h

public abbrev RelationIndex := Fin (Module.finrank k (relationSpace P))

public def basisCoefficient (r : RelationIndex P) (a b : Fin (d+1)) : k :=
  coefficient P (RelationSequence.relationBasis P r) a b

theorem basis_relation (r : RelationIndex P) :
    (∑ a, ∑ b, basisCoefficient P r a b • (arrow12 P b * arrow01 P a)) = 0 :=
  algebra_relation P (RelationSequence.relationBasis P r)
end LittleFinitistic.RelationBasisCoefficients

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.DiagramAssembly ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
namespace ExternalTensor.Section4
universe u
variable {k : Type u} [Field k]
variable {C : Type u} [Category C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]

/-- The concrete column/map interface. No composite or null-homotopy is assumed.
The three equations are path naturality, the algebra relations, and the chosen
relation homotopies after column induction. -/
public structure AssemblyData where
  V₀ : C
  V₁ : C
  V₂ : C
  U : A → C
  V : J → C
  W : R → C
  pa₀ : ∀ a, U a ⟶ V₀
  pa₁ : ∀ a, U a ⟶ V₁
  pb₁ : ∀ b, V b ⟶ V₁
  pb₂ : ∀ b, V b ⟶ V₂
  qa : ∀ relation arrow, J → (W relation ⟶ U arrow)
  qb : ∀ relation, A → ∀ arrow, W relation ⟶ V arrow
  rel : ∀ r, W r ⟶ V₂
  middle : ∀ r a b, qa r a b ≫ pa₁ a = qb r a b ≫ pb₁ b
  first : ∀ r, ∑ a, ∑ b, qa r a b ≫ pa₀ a = 0
  last : ∀ r, ∑ a, ∑ b, qb r a b ≫ pb₂ b = rel r

namespace AssemblyData
variable (s : AssemblyData (C := C) (A := A) (J := J) (R := R))
public abbrev L₀ := s.V₀ ⊞ (s.V₁ ⊞ s.V₂)
public abbrev L₁ := (⨁ s.U) ⊞ (⨁ s.V)
public abbrev L₂ := ⨁ s.W
public abbrev in₀ : s.V₀ ⟶ s.L₀ := biprod.inl
public abbrev in₁ : s.V₁ ⟶ s.L₀ := biprod.inl ≫ biprod.inr
public abbrev in₂ : s.V₂ ⟶ s.L₀ := biprod.inr ≫ biprod.inr

public def p : s.L₁ ⟶ s.L₀ :=
  biprod.desc
    (biproduct.desc fun a => s.pa₀ a ≫ s.in₀ - s.pa₁ a ≫ s.in₁)
    (biproduct.desc fun b => s.pb₁ b ≫ s.in₁ - s.pb₂ b ≫ s.in₂)

public def q : s.L₂ ⟶ s.L₁ :=
  biproduct.desc fun r => ∑ a, ∑ b,
    (s.qa r a b ≫ biproduct.ι s.U a ≫ biprod.inl +
     s.qb r a b ≫ biproduct.ι s.V b ≫ biprod.inr)

/-- The complete cancellation in Section 4, including the minus sign. -/
theorem composite : s.q ≫ s.p =
    -(biproduct.desc fun r => s.rel r ≫ s.in₂) := by
  apply biproduct.hom_ext'
  intro r
  simp only [q, biproduct.ι_desc_assoc, Preadditive.comp_neg,
    biproduct.ι_desc]
  simp only [Preadditive.sum_comp, Preadditive.add_comp, Category.assoc, p,
    biprod.inl_desc, biprod.inr_desc, biproduct.ι_desc, Preadditive.comp_sub,
    ]
  simp only [← Category.assoc, s.middle]
  simp only [Category.assoc]
  have cancel (a : A) (b : J) :
      s.qa r a b ≫ s.pa₀ a ≫ s.in₀ - s.qb r a b ≫ s.pb₁ b ≫ s.in₁ +
      (s.qb r a b ≫ s.pb₁ b ≫ s.in₁ - s.qb r a b ≫ s.pb₂ b ≫ s.in₂) =
      s.qa r a b ≫ s.pa₀ a ≫ s.in₀ - s.qb r a b ≫ s.pb₂ b ≫ s.in₂ := by abel
  simp_rw [cancel, Finset.sum_sub_distrib]
  have hf := congrArg (fun z => z ≫ s.in₀) (s.first r)
  have hl := congrArg (fun z => z ≫ s.in₂) (s.last r)
  simp only [Preadditive.sum_comp, Category.assoc, zero_comp] at hf hl
  rw [hf, hl]
  simp

/-- A componentwise specified finite sum of homotopies. -/
public def sumHomotopy {E : Type*} [Category E] [Preadditive E]
    {X Y : CochainComplex E ℤ} {I : Type} [Fintype I]
    (f : I → (X ⟶ Y)) (H : ∀ i, Homotopy (f i) 0) :
    Homotopy (∑ i, f i) 0 where
  hom n m := ∑ i, (H i).hom n m
  zero n m h := by simp [fun i => (H i).zero n m h]
  comm n := by
    change Hom.fAddMonoidHom n (∑ i, f i) = _
    rw [map_sum]
    change (∑ i, (f i).f n) = _
    calc
      _ = ∑ i, (dNext n (H i).hom + prevD n (H i).hom + (0 : X ⟶ Y).f n) :=
        Finset.sum_congr rfl (fun i _ => (H i).comm n)
      _ = _ := by
        simp [dNext, prevD, Preadditive.comp_sum, Preadditive.sum_comp,
          Finset.sum_add_distrib]
end AssemblyData
end ExternalTensor.Section4

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.InducedDiagram ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct ModuleCat.Algebra
noncomputable section
namespace ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
public instance biFiniteBiproducts : HasFiniteBiproducts (BiComplex k B) :=
  HasFiniteBiproducts.of_hasFiniteProducts
public instance biBinaryBiproducts : HasBinaryBiproducts (BiComplex k B) :=
  HasBinaryBiproducts.of_hasBinaryProducts

private theorem smul_comp_add {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {X Y₁ Y₂ Z : C} (c : k) (f₁ : X ⟶ Y₁) (f₂ : Y₁ ⟶ Z)
    (g₁ : X ⟶ Y₂) (g₂ : Y₂ ⟶ Z) :
    (c • f₁) ≫ f₂ + (c • g₁) ≫ g₂ = c • (f₁ ≫ f₂ + g₁ ≫ g₂) := by
  simp only [Linear.smul_comp, smul_add]

private def framedMapHomotopy {C E : Type*} [Category C] [Preadditive C]
    [Category E] [Preadditive E] (G : C ⥤ E) [G.Additive]
    {X Y : CochainComplex C ℤ} {P Q : CochainComplex E ℤ}
    (f : X ⟶ Y) (H : Homotopy f 0)
    (a : P ⟶ (G.mapHomologicalComplex (.up ℤ)).obj X)
    (b : (G.mapHomologicalComplex (.up ℤ)).obj Y ⟶ Q) :
    Homotopy (a ≫ (G.mapHomologicalComplex (.up ℤ)).map f ≫ b) 0 := by
  let h := ((G.mapHomotopy H).compLeft a).compRight b
  exact { hom := h.hom, zero := h.zero, comm := fun i => by simpa only [Category.assoc, Functor.map_zero, Limits.comp_zero, Limits.zero_comp] using h.comm i }

variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]

/-- Only the finite quadratic diagram data used in the column calculation.
These equations hold for Section 3's arrows in e_j B e_i and relation basis.
No independence of relations is needed for the stronger assembly statement. -/
public structure Quadratic where
  e₀ : B
  e₁ : B
  e₂ : B
  a : A → B
  b : J → B
  ha : ∀ i, a i * e₀ = a i
  hb : ∀ j, b j * e₁ = b j
  coeff : R → A → J → k
  relation : ∀ r, ∑ i, ∑ j, coeff r i j • (b j * a i) = 0

variable {k B}
variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))

/-- The actual finite relation evaluated on the chosen chain maps. -/
public def relationMap (r : R) : D₀ ⟶ D₂ := ∑ a, ∑ b, s.coeff r a b • (f a ≫ g b)

/-- All columns and components are induced from actual modules, paths and maps. -/
public def inducedData : AssemblyData (C := BiComplex k B) (A := A) (J := J) (R := R) where
  V₀ := (columnComplex k B s.e₀).obj D₀
  V₁ := (columnComplex k B s.e₁).obj D₁
  V₂ := (columnComplex k B s.e₂).obj D₂
  U _ := (columnComplex k B s.e₁).obj D₀
  V _ := (columnComplex k B s.e₂).obj D₁
  W _ := (columnComplex k B s.e₂).obj D₀
  pa₀ a := path k B s.e₀ s.e₁ (s.a a) (s.ha a) D₀
  pa₁ a := (columnComplex k B s.e₁).map (f a)
  pb₁ b := path k B s.e₁ s.e₂ (s.b b) (s.hb b) D₁
  pb₂ b := (columnComplex k B s.e₂).map (g b)
  qa r a b := s.coeff r a b • path k B s.e₁ s.e₂ (s.b b) (s.hb b) D₀
  qb r a b := s.coeff r a b • (columnComplex k B s.e₂).map (f a)
  rel r := (columnComplex k B s.e₂).map (relationMap s D₀ D₁ D₂ f g r)
  middle r a b := by simp [Linear.smul_comp]
  first r := by
    simpa only [Linear.smul_comp] using
      paths_relation k B s.e₀ s.e₁ s.e₂ s.a s.b s.ha s.hb (s.coeff r) (s.relation r) D₀
  last r := by
    simp only [Linear.smul_comp, relationMap, Functor.map_sum, Functor.map_smul,
      Functor.map_comp]

public abbrev L0Prime := (inducedData s D₀ D₁ D₂ f g).L₀
public abbrev L1Prime := (inducedData s D₀ D₁ D₂ f g).L₁
public abbrev L2Prime := (inducedData s D₀ D₁ D₂ f g).L₂
public abbrev p := (inducedData s D₀ D₁ D₂ f g).p
public abbrev q := (inducedData s D₀ D₁ D₂ f g).q

omit [Fintype R] in
theorem p_arrow01 (a : A) :
    biproduct.ι (inducedData s D₀ D₁ D₂ f g).U a ≫ biprod.inl ≫
      p s D₀ D₁ D₂ f g =
    path k B s.e₀ s.e₁ (s.a a) (s.ha a) D₀ ≫ (inducedData s D₀ D₁ D₂ f g).in₀ -
      (columnComplex k B s.e₁).map (f a) ≫ (inducedData s D₀ D₁ D₂ f g).in₁ := by
  simp only [p, AssemblyData.p, biprod.inl_desc, biproduct.ι_desc]
  rfl

omit [Fintype R] in
theorem p_arrow12 (b : J) :
    biproduct.ι (inducedData s D₀ D₁ D₂ f g).V b ≫ biprod.inr ≫
      p s D₀ D₁ D₂ f g =
    path k B s.e₁ s.e₂ (s.b b) (s.hb b) D₁ ≫ (inducedData s D₀ D₁ D₂ f g).in₁ -
      (columnComplex k B s.e₂).map (g b) ≫ (inducedData s D₀ D₁ D₂ f g).in₂ := by
  simp only [p, AssemblyData.p, biprod.inr_desc, biproduct.ι_desc]
  rfl

theorem q_relation (r : R) :
    biproduct.ι (inducedData s D₀ D₁ D₂ f g).W r ≫ q s D₀ D₁ D₂ f g =
    ∑ a, ∑ b, s.coeff r a b •
      (path k B s.e₁ s.e₂ (s.b b) (s.hb b) D₀ ≫
        biproduct.ι (inducedData s D₀ D₁ D₂ f g).U a ≫ biprod.inl +
       (columnComplex k B s.e₂).map (f a) ≫
        biproduct.ι (inducedData s D₀ D₁ D₂ f g).V b ≫ biprod.inr) := by
  simp only [q, AssemblyData.q, biproduct.ι_desc]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact smul_comp_add k (s.coeff r a b) _ _ _ _

variable (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)

/-- Positive degree-minus-one h of the manuscript, packaged with its equation. -/
public def positiveHomotopy :
    Homotopy (biproduct.desc fun r =>
      (inducedData s D₀ D₁ D₂ f g).rel r ≫ (inducedData s D₀ D₁ D₂ f g).in₂) 0 := by
  classical
  let t := inducedData s D₀ D₁ D₂ f g
  let F (r : R) := biproduct.π t.W r ≫ t.rel r ≫ t.in₂
  let hh (r : R) : Homotopy (F r) 0 :=
    framedMapHomotopy (columnFunctor k B s.e₂) (relationMap s D₀ D₁ D₂ f g r)
      (H r) (biproduct.π t.W r) t.in₂
  have hs := AssemblyData.sumHomotopy F hh
  have heq : (∑ r, F r) = biproduct.desc (fun r => t.rel r ≫ t.in₂) := by
    exact biproduct.desc_eq.symm
  refine { hom := hs.hom, zero := hs.zero, comm := ?_ }
  intro i
  rw [← heq]
  exact hs.comm i

/-- The sign-correct null-homotopy required by RectificationTotal.total. -/
public def nullHomotopy : Homotopy (q s D₀ D₁ D₂ f g ≫ p s D₀ D₁ D₂ f g) 0 := by
  rw [AssemblyData.composite]
  simpa using (positiveHomotopy s D₀ D₁ D₂ f g H).smul (-1 : k)

/-- The manuscript h, with zero components away from degree minus one. -/
public def h (i j : ℤ) := (positiveHomotopy s D₀ D₁ D₂ f g H).hom i j

theorem h_formula (i j : ℤ) : h s D₀ D₁ D₂ f g H i j =
    ∑ r, (biproduct.π (inducedData s D₀ D₁ D₂ f g).W r).f i ≫
      (columnFunctor k B s.e₂).map ((H r).hom i j) ≫
      (inducedData s D₀ D₁ D₂ f g).in₂.f j := rfl

theorem h_relation (r : R) (i j : ℤ) :
    (biproduct.ι (inducedData s D₀ D₁ D₂ f g).W r).f i ≫ h s D₀ D₁ D₂ f g H i j =
    (columnFunctor k B s.e₂).map ((H r).hom i j) ≫
      (inducedData s D₀ D₁ D₂ f g).in₂.f j := by
  classical
  simp only [h_formula, Preadditive.comp_sum, ← Category.assoc, ← comp_f]
  simp only [biproduct.ι_π]
  rw [Finset.sum_eq_single r]
  · simp
    rfl
  · intro x _ hxr
    simp [Ne.symm hxr]
  · simp

theorem h_shape (i j : ℤ) (hij : j + 1 ≠ i) : h s D₀ D₁ D₂ f g H i j = 0 :=
  (positiveHomotopy s D₀ D₁ D₂ f g H).zero i j hij

/-- Precisely the remaining off-diagonal entry in the manuscript's d_P squared. -/
theorem square (n : ℤ) :
    h s D₀ D₁ D₂ f g H n (n-1) ≫ (L0Prime s D₀ D₁ D₂ f g).d (n-1) n +
    (q s D₀ D₁ D₂ f g ≫ p s D₀ D₁ D₂ f g).f n +
    (L2Prime s D₀ D₁ D₂ f g).d n (n+1) ≫ h s D₀ D₁ D₂ f g H (n+1) n = 0 := by
  have hh := (positiveHomotopy s D₀ D₁ D₂ f g H).comm n
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n+1) by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (n-1) n by simp)] at hh
  rw [AssemblyData.composite, neg_f_apply, hh]
  dsimp [h, L0Prime, L2Prime]
  abel
end ExternalTensor.Section4

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.ConcreteQuadraticDiagram ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.ConcreteQuadraticDiagram
open QuadraticEncoding RelationBasisCoefficients ThreeVertexAlgebra
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

/-- The exact three-vertex algebra and its actual independent relation basis,
packaged for the induced-column construction. -/
public def quadratic : ExternalTensor.Section4.Quadratic k (B P)
    (A := Fin (d+1)) (J := Fin (d+1)) (R := RelationIndex P) where
  e₀ := vertex (composition P) 0
  e₁ := vertex (composition P) 1
  e₂ := vertex (composition P) 2
  a := arrow01 P
  b := arrow12 P
  ha i := by
    change mul (composition P) (0,0,0,basis i,0,0) (vertex (composition P) 0) = _
    simp [vertex,mul,arrow01]
  hb j := by
    change mul (composition P) (0,0,0,0,basis j,0) (vertex (composition P) 1) = _
    simp [vertex,mul,arrow12]
  coeff := basisCoefficient P
  relation := basis_relation P
end LittleFinitistic.ConcreteQuadraticDiagram

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.CornerArrowCoordinates ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.CornerArrowCoordinates
open QuadraticEncoding CornerColumnPaths
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

/-- On the adjacent 1,0 corner, the original a-arrow inserts its actual basis vector. -/
theorem arrow01_coordinate (a : Fin (d+1)) (c : k) :
    CornerSpaces.corner10Equiv (composition P)
      (cornerMap (composition P) 1 0 1 (arrow01 P a)
        ((ConcreteQuadraticDiagram.quadratic P).ha a)
        ((CornerSpaces.diagonalEquiv (composition P) 1).symm c)) = c • basis a := by
  simp [CornerSpaces.corner10Equiv,cornerMap,CornerSpaces.diagonalEquiv,
    arrow01,ThreeVertexAlgebra.mul,ThreeVertexAlgebra.vertex]

/-- On the adjacent 2,1 corner, the original b-arrow inserts its actual basis vector. -/
theorem arrow12_coordinate (b : Fin (d+1)) (c : k) :
    CornerSpaces.corner21Equiv (composition P)
      (cornerMap (composition P) 2 1 2 (arrow12 P b)
        ((ConcreteQuadraticDiagram.quadratic P).hb b)
        ((CornerSpaces.diagonalEquiv (composition P) 2).symm c)) = c • basis b := by
  simp [CornerSpaces.corner21Equiv,cornerMap,CornerSpaces.diagonalEquiv,
    arrow12,ThreeVertexAlgebra.mul,ThreeVertexAlgebra.vertex]

/-- Length-two multiplication is exactly the quotient of the original tensor path. -/
theorem lengthTwo_coordinate (a : Fin (d+1)) (w : Arrows k d) :
    CornerSpaces.corner20Equiv (composition P)
      (cornerMap (composition P) 2 0 1 (arrow01 P a)
        ((ConcreteQuadraticDiagram.quadratic P).ha a)
        ((CornerSpaces.corner21Equiv (composition P)).symm w)) =
      (relationSpace P).mkQ (w ⊗ₜ[k] basis a) := by
  change (0 : k) • (0 : Paths k d ⧸ relationSpace P) +
    (relationSpace P).mkQ (w ⊗ₜ[k] basis a) + (0 : k) • 0 = _
  simp only [zero_smul, zero_add, add_zero]

end LittleFinitistic.CornerArrowCoordinates

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.ArrowBasisIso ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.ArrowBasisIso
universe u
variable (k : Type u) [Field k] (d : ℕ)

public abbrev family : Fin (d+1) → ModuleCat.{u} k := fun _ => ModuleCat.of k k

/-- The adjacent arrow space is precisely the direct sum of its scalar arrow columns. -/
public def iso : (⨁ family k d) ≅ ModuleCat.of k (QuadraticEncoding.Arrows k d) :=
  ModuleCat.biproductIsoPi (family k d)

theorem hom_proj (j : Fin (d+1)) :
    (iso k d).hom ≫ ModuleCat.ofHom (LinearMap.proj j) = biproduct.π (family k d) j := by
  rw [← ModuleCat.biproductIsoPi_inv_comp_π (family k d) j]
  simp only [iso,Iso.hom_inv_id_assoc]

/-- The coproduct injection sends a scalar to that scalar times its original arrow basis. -/
theorem injection_apply (i : Fin (d+1)) (c : k) :
    ((biproduct.ι (family k d) i ≫ (iso k d).hom).hom) c =
      c • QuadraticEncoding.basis i := by
  funext j
  have h := congrArg (fun f : (family k d i) ⟶ ModuleCat.of k k => f.hom c)
    (congrArg (fun f => biproduct.ι (family k d) i ≫ f) (hom_proj k d j))
  have h' : ((biproduct.ι (family k d) i ≫ (iso k d).hom).hom c) j =
      (biproduct.ι (family k d) i ≫ biproduct.π (family k d) j).hom c := h
  rw [h']
  classical
  by_cases hij : i=j
  · subst j
    simp [QuadraticEncoding.basis]
  · simp [hij,QuadraticEncoding.basis,Ne.symm hij]
end LittleFinitistic.ArrowBasisIso

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.TensorArrowSum ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.TensorArrowSum
universe u
variable (k : Type u) [Field k] (d : ℕ)

public def insertion (a : Fin (d+1)) : ModuleCat.of k k ⟶ ModuleCat.of k (QuadraticEncoding.Arrows k d) :=
  biproduct.ι (ArrowBasisIso.family k d) a ≫ (ArrowBasisIso.iso k d).hom

@[simp] theorem insertion_apply (a : Fin (d+1)) (c : k) :
    (insertion k d a).hom c = c • QuadraticEncoding.basis a :=
  ArrowBasisIso.injection_apply k d a c

/-- An additive realization of the actual arrow-basis sum is an isomorphism. -/
theorem desc_isIso {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    (F : ModuleCat.{u} k ⥤ C) [F.Additive] :
    IsIso (biproduct.desc (fun a : Fin (d+1) => F.map (insertion k d a))) := by
  have he : biproduct.desc (fun a : Fin (d+1) => F.map (insertion k d a)) =
      (F.mapBiproduct (ArrowBasisIso.family k d)).inv ≫ F.map (ArrowBasisIso.iso k d).hom := by
    apply biproduct.hom_ext'
    intro a
    simp only [insertion, Functor.map_comp, Functor.mapBiproduct_inv]
    erw [biproduct.ι_desc, biproduct.ι_desc_assoc]
  rw [he]
  infer_instance

/-- Coordinate isomorphisms identify an actual arrow family with the realized basis. -/
theorem desc_isIso_of_coordinates {C : Type*} [Category C] [Preadditive C]
    [HasFiniteBiproducts C] (F : ModuleCat.{u} k ⥤ C) [F.Additive]
    (X : Fin (d+1) → C) (Y : C) (α : ∀ a, X a ≅ F.obj (ModuleCat.of k k))
    (β : Y ≅ F.obj (ModuleCat.of k (QuadraticEncoding.Arrows k d)))
    (f : ∀ a, X a ⟶ Y)
    (hf : ∀ a, (α a).hom ≫ F.map (insertion k d a) = f a ≫ β.hom) :
    IsIso (biproduct.desc f) := by
  have he : biproduct.desc f ≫ β.hom =
      (biproduct.mapIso α).hom ≫ biproduct.desc (fun a => F.map (insertion k d a)) := by
    apply biproduct.hom_ext'
    intro a
    simp only [biproduct.mapIso_hom,biproduct.ι_desc_assoc,biproduct.ι_map_assoc,biproduct.ι_desc]
    exact (hf a).symm
  let := desc_isIso k d F
  rw [← isIso_comp_right_iff _ β.hom,he]
  infer_instance
end LittleFinitistic.TensorArrowSum

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.AdjacentArrowSum ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.AdjacentArrowSum
universe u
variable {k V W U : Type u} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
variable (μ : W →ₗ[k] V →ₗ[k] U)
variable (D : CochainComplex (ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ) ℤ)
local instance : HasFiniteBiproducts (CochainComplex (ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ) ℤ) :=
  HasFiniteBiproducts.of_hasFiniteProducts
public abbrev vertexComplex (v : Fin 3) :=
  (BimoduleVertex.functor k (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ v)).mapHomologicalComplex (.up ℤ)

public def sourceIso (v : Fin 3) :
    (vertexComplex μ v).obj ((ExternalTensor.Section4.columnComplex k (ThreeVertexAlgebra μ)
      (ThreeVertexAlgebra.vertex μ v)).obj D) ≅
      (TensorComplex.tensorFunctor (k := k) D).obj (ModuleCat.of k k) :=
  (CornerColumnComplex.complexIso μ v v D).symm ≪≫
    (TensorComplex.tensorFunctor (k := k) D).mapIso (CornerSpaces.diagonalEquiv μ v).toModuleIso

public def targetIso (v i : Fin 3) (d : ℕ)
    (ξ : CornerSpaces.corner μ v i ≃ₗ[k] QuadraticEncoding.Arrows k d) :
    (vertexComplex μ v).obj ((ExternalTensor.Section4.columnComplex k (ThreeVertexAlgebra μ)
      (ThreeVertexAlgebra.vertex μ i)).obj D) ≅
      (TensorComplex.tensorFunctor (k := k) D).obj (ModuleCat.of k (QuadraticEncoding.Arrows k d)) :=
  (CornerColumnComplex.complexIso μ v i D).symm ≪≫
    (TensorComplex.tensorFunctor (k := k) D).mapIso ξ.toModuleIso

/-- An actual adjacent path family becomes the full arrow basis under corner coordinates. -/
theorem desc_isIso (v i : Fin 3) (d : ℕ)
    (ξ : CornerSpaces.corner μ v i ≃ₗ[k] QuadraticEncoding.Arrows k d)
    (a : Fin (d+1) → ThreeVertexAlgebra μ)
    (ha : ∀ j, a j * ThreeVertexAlgebra.vertex μ i = a j)
    (hc : ∀ j c, ξ (CornerColumnPaths.cornerMap μ v i v (a j) (ha j)
      ((CornerSpaces.diagonalEquiv μ v).symm c)) = c • QuadraticEncoding.basis j) :
    IsIso (biproduct.desc (fun j => (vertexComplex μ v).map
      (ExternalTensor.Section4.path k (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ i)
        (ThreeVertexAlgebra.vertex μ v) (a j) (ha j) D))) := by
  let F := TensorComplex.tensorFunctor (k := k) D
  apply TensorArrowSum.desc_isIso_of_coordinates k d F _ _
    (fun _ => sourceIso μ D v) (targetIso μ D v i d ξ)
  intro j
  have hm : ModuleCat.ofHom (CornerSpaces.diagonalEquiv μ v).toLinearMap ≫
      TensorArrowSum.insertion k d j =
      ModuleCat.ofHom (CornerColumnPaths.cornerMap μ v i v (a j) (ha j)) ≫
        ModuleCat.ofHom ξ.toLinearMap := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (TensorArrowSum.insertion k d j).hom ((CornerSpaces.diagonalEquiv μ v) x) =
      ξ (CornerColumnPaths.cornerMap μ v i v (a j) (ha j) x)
    rw [TensorArrowSum.insertion_apply]
    simpa only [LinearEquiv.symm_apply_apply]
      using (hc j ((CornerSpaces.diagonalEquiv μ v) x)).symm
  have hF := congrArg F.map hm
  simp only [Functor.map_comp] at hF
  apply (cancel_epi (CornerColumnComplex.complexIso μ v v D).hom).1
  calc
    _ = F.map (ModuleCat.ofHom (CornerSpaces.diagonalEquiv μ v).toLinearMap) ≫
        F.map (TensorArrowSum.insertion k d j) := by
      change (CornerColumnComplex.complexIso μ v v D).hom ≫
        ((CornerColumnComplex.complexIso μ v v D).inv ≫
          F.map (ModuleCat.ofHom (CornerSpaces.diagonalEquiv μ v).toLinearMap)) ≫
        F.map (TensorArrowSum.insertion k d j) = _
      erw [Category.assoc]
      exact (CornerColumnComplex.complexIso μ v v D).hom_inv_id_assoc _
    _ = F.map (ModuleCat.ofHom (CornerColumnPaths.cornerMap μ v i v (a j) (ha j))) ≫
        F.map (ModuleCat.ofHom ξ.toLinearMap) := hF
    _ = (F.map (ModuleCat.ofHom
          (CornerColumnPaths.cornerMap μ v i v (a j) (ha j))) ≫
        (CornerColumnComplex.complexIso μ v i D).hom) ≫
          (targetIso μ D v i d ξ).hom := by dsimp [targetIso, F, TensorComplex.tensorFunctor]; erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]; rfl
    _ = _ := by
      erw [CornerColumnPaths.path_naturality]
      exact Category.assoc _ _ _
end LittleFinitistic.AdjacentArrowSum

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.FiniteBasisIso ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.FiniteBasisIso
universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
variable {I : Type} [Fintype I] (b : Module.Basis I k V)
public abbrev family : I → ModuleCat.{u} k := fun _ => ModuleCat.of k k

/-- An actual finite basis gives the scalar-column isomorphism, including the empty basis. -/
public def iso : (⨁ (family (k := k) : I → _)) ≅ ModuleCat.of k V :=
  ModuleCat.biproductIsoPi _ ≪≫ b.equivFun.symm.toModuleIso

theorem pi_hom_proj (j : I) :
    (ModuleCat.biproductIsoPi (family (k := k) : I → _)).hom ≫
      ModuleCat.ofHom (LinearMap.proj j) = biproduct.π _ j := by
  rw [← ModuleCat.biproductIsoPi_inv_comp_π (family (k := k) : I → _) j]
  simp only [Iso.hom_inv_id_assoc]

theorem injection_apply (i : I) (c : k) :
    (biproduct.ι (family (k := k) : I → _) i ≫ (iso b).hom).hom c = c • b i := by
  apply b.equivFun.injective
  change b.equivFun (b.equivFun.symm ((ModuleCat.Hom.hom
    (biproduct.ι (family (k := k) : I → _) i ≫ (ModuleCat.biproductIsoPi _).hom)) c)) =
      b.equivFun (c • b i)
  rw [LinearEquiv.apply_symm_apply]
  funext j
  have h := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom c)
    (congrArg (fun f => biproduct.ι (family (k := k) : I → _) i ≫ f)
      (pi_hom_proj (k := k) j))
  rw [show ((biproduct.ι (family (k := k) : I → _) i ≫
      (ModuleCat.biproductIsoPi _).hom).hom c) j =
      (biproduct.ι (family (k := k) : I → _) i ≫ biproduct.π _ j).hom c from h]
  classical
  by_cases hij : i=j
  · subst j; simp
  · simp [hij,Ne.symm hij]
end LittleFinitistic.FiniteBasisIso

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.PathBasisIso ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace LittleFinitistic.PathBasisIso
universe u
variable (k : Type u) [Field k] (d : ℕ)
public abbrev family : Fin (d+1) → ModuleCat.{u} k := fun _ => ModuleCat.of k (QuadraticEncoding.Arrows k d)

/-- Group paths by their first traversed arrow; the later arrow is the first tensor factor. -/
public def iso : (⨁ family k d) ≅ ModuleCat.of k (QuadraticEncoding.Paths k d) :=
  ModuleCat.biproductIsoPi (family k d) ≪≫
    (TensorProduct.piScalarRight k k (QuadraticEncoding.Arrows k d) (Fin (d+1))).symm.toModuleIso

theorem pi_hom_proj (j : Fin (d+1)) :
    (ModuleCat.biproductIsoPi (family k d)).hom ≫ ModuleCat.ofHom (LinearMap.proj j) =
      biproduct.π (family k d) j := by
  rw [← ModuleCat.biproductIsoPi_inv_comp_π (family k d) j]
  simp only [Iso.hom_inv_id_assoc]

theorem pi_injection_apply (a : Fin (d+1)) (w : QuadraticEncoding.Arrows k d) :
    (biproduct.ι (family k d) a ≫ (ModuleCat.biproductIsoPi (family k d)).hom).hom w = Pi.single a w := by
  funext j
  have h := congrArg (fun f : (family k d a) ⟶ family k d j => f.hom w)
    (congrArg (fun f => biproduct.ι (family k d) a ≫ f) (pi_hom_proj k d j))
  change ((biproduct.ι (family k d) a ≫ (ModuleCat.biproductIsoPi (family k d)).hom).hom w) j = _
  rw [show ((biproduct.ι (family k d) a ≫ (ModuleCat.biproductIsoPi (family k d)).hom).hom w) j =
      (biproduct.ι (family k d) a ≫ biproduct.π (family k d) j).hom w from h]
  classical
  by_cases haj : a=j
  · subst j; simp
  · simp [haj,Ne.symm haj]

/-- A summand w at a maps to the actual tensor path w tensor a. -/
theorem injection_apply (a : Fin (d+1)) (w : QuadraticEncoding.Arrows k d) :
    (biproduct.ι (family k d) a ≫ (iso k d).hom).hom w = w ⊗ₜ[k] QuadraticEncoding.basis a := by
  change (TensorProduct.piScalarRight k k (QuadraticEncoding.Arrows k d) (Fin (d+1))).symm
    ((biproduct.ι (family k d) a ≫ (ModuleCat.biproductIsoPi (family k d)).hom).hom w) = _
  rw [pi_injection_apply,TensorProduct.piScalarRight_symm_single]
  rfl
end LittleFinitistic.PathBasisIso

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.RelationPathCoordinates ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.RelationPathCoordinates
open QuadraticEncoding RelationBasisCoefficients
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

public abbrev coordinates : Paths k d ≃ₗ[k] (Fin (d+1) → Arrows k d) :=
  TensorProduct.piScalarRight k k (Arrows k d) (Fin (d+1))

/-- The coefficient matrix of an actual relation, grouped by its first traversed arrow. -/
theorem relation_coordinate (r : relationSpace P) (a : Fin (d+1)) :
    coordinates (r : Paths k d) a = ∑ b, coefficient P r a b • basis b := by
  have h := congrArg (fun z : Paths k d => coordinates z a) (expansion P r)
  simpa [coordinates,TensorProduct.piScalarRightHom_tmul,Finset.sum_apply,
    basis,Pi.single_apply] using h.symm

/-- The actual independent relation basis has precisely the manuscript's q coefficients. -/
theorem basis_coordinate (r : RelationIndex P) (a : Fin (d+1)) :
    coordinates ((RelationSequence.relationBasis P r : relationSpace P) : Paths k d) a =
      ∑ b, basisCoefficient P r a b • basis b :=
  relation_coordinate P (RelationSequence.relationBasis P r) a
end LittleFinitistic.RelationPathCoordinates

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.RelationMatrixSequence ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace LittleFinitistic.RelationMatrixSequence
open QuadraticEncoding RelationBasisCoefficients
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

public abbrev relationIso := FiniteBasisIso.iso (k := k) (V := relationSpace P) (RelationSequence.relationBasis P)
public abbrev pathIso := PathBasisIso.iso k d

public def inclusion := (relationIso P).hom ≫ (RelationSequence.sequence P).f ≫ (pathIso (k := k) (d := d)).inv

public def quotient := (pathIso (k := k) (d := d)).hom ≫ (RelationSequence.sequence P).g

private theorem transported_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    {X₁ X₂ X₃ Y₁ Y₂ : C} (e₁ : Y₁ ≅ X₁) (e₂ : Y₂ ≅ X₂)
    (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (h : f ≫ g = 0) :
    (e₁.hom ≫ f ≫ e₂.inv) ≫ (e₂.hom ≫ g) = 0 := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h, comp_zero]

private theorem transported_comp_hom {C : Type*} [Category C]
    {X₁ X₂ Y₁ Y₂ : C} (e₁ : Y₁ ≅ X₁) (e₂ : Y₂ ≅ X₂) (f : X₁ ⟶ X₂) :
    e₁.hom ≫ f = (e₁.hom ≫ f ≫ e₂.inv) ≫ e₂.hom := by
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

public def sequence : ShortComplex (ModuleCat.{u} k) :=
  .mk (inclusion P) (quotient P)
    (transported_zero (relationIso P) pathIso _ _ (RelationSequence.sequence P).zero)

/-- The actual independent relation columns and first-arrow path columns are the canonical exact sequence. -/
public def sequenceIso : sequence P ≅ RelationSequence.sequence P :=
  ShortComplex.isoMk (relationIso P) (pathIso (k := k) (d := d)) (Iso.refl _)
    (transported_comp_hom (relationIso P) pathIso _) (by simp [sequence,quotient]; rfl)

theorem shortExact : (sequence P).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso (sequenceIso P)).2 (RelationSequence.sequence_shortExact P)

/-- The concrete matrix sequence splits over the base field. -/
public def splitting : (sequence P).Splitting := (shortExact P).splittingOfProjective

theorem realized_total_acyclic {C : Type*} [Category C] [Abelian C]
    (F : ModuleCat.{u} k ⥤ CochainComplex C ℤ) [F.Additive] :
    (RectificationTotal.total ((sequence P).map F).g ((sequence P).map F).f
      (Homotopy.ofEq ((sequence P).map F).zero)).Acyclic :=
  RectificationAcyclic.short_exact_total_acyclic _ ((splitting P).map F).shortExact

/-- Each middle column maps by the original length-two path quotient. -/
theorem quotient_injection (a : Fin (d+1)) (w : Arrows k d) :
    (biproduct.ι (PathBasisIso.family k d) a ≫ quotient P).hom w =
      (relationSpace P).mkQ (w ⊗ₜ[k] basis a) := by
  change (relationSpace P).mkQ ((biproduct.ι (PathBasisIso.family k d) a ≫
    (PathBasisIso.iso k d).hom).hom w) = _
  rw [PathBasisIso.injection_apply]

/-- An independent relation column has exactly the source coefficient matrix. -/
theorem inclusion_coordinate (r : RelationIndex P) (a : Fin (d+1)) (c : k) :
    (biproduct.ι (FiniteBasisIso.family (k := k) : RelationIndex P → _) r ≫
      inclusion P ≫ biproduct.π (PathBasisIso.family k d) a).hom c =
        c • ∑ b, basisCoefficient P r a b • basis b := by
  have hp : (pathIso (k := k) (d := d)).inv ≫ biproduct.π (PathBasisIso.family k d) a =
      ModuleCat.ofHom ((LinearMap.proj a).comp RelationPathCoordinates.coordinates.toLinearMap) := by
    simp only [pathIso,PathBasisIso.iso,Iso.trans_inv,Category.assoc,
      ModuleCat.biproductIsoPi_inv_comp_π]
    rfl
  simp only [inclusion, Category.assoc]
  erw [Category.assoc (RelationSequence.sequence P).f, hp]
  change RelationPathCoordinates.coordinates
    (((biproduct.ι (FiniteBasisIso.family (k := k) : RelationIndex P → _) r ≫
      (relationIso P).hom).hom c : relationSpace P) : Paths k d) a = _
  rw [FiniteBasisIso.injection_apply]
  change RelationPathCoordinates.coordinates
    (c • ((RelationSequence.relationBasis P r : relationSpace P) : Paths k d)) a = _
  rw [map_smul]
  exact congrArg (c • ·) (RelationPathCoordinates.basis_coordinate P r a)
end LittleFinitistic.RelationMatrixSequence

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.CornerPathTransport ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.CornerPathTransport
universe u
variable {k V W U : Type u} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
variable (μ : W →ₗ[k] V →ₗ[k] U)
variable (D : CochainComplex (ModuleCat.{u} (ThreeVertexAlgebra μ)ᵐᵒᵖ) ℤ)

public def coordinateIso (v i : Fin 3) {M : Type u} [AddCommGroup M] [Module k M]
    (ξ : CornerSpaces.corner μ v i ≃ₗ[k] M) :
    (AdjacentArrowSum.vertexComplex μ v).obj ((ExternalTensor.Section4.columnComplex k (ThreeVertexAlgebra μ)
      (ThreeVertexAlgebra.vertex μ i)).obj D) ≅
      (TensorComplex.tensorFunctor (k := k) D).obj (ModuleCat.of k M) :=
  (CornerColumnComplex.complexIso μ v i D).symm ≪≫
    (TensorComplex.tensorFunctor (k := k) D).mapIso ξ.toModuleIso

/-- Coordinate transport preserves each actual path map, before taking any finite sum. -/
theorem path_square (v i j : Fin 3) {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ξ : CornerSpaces.corner μ v j ≃ₗ[k] M)
    (η : CornerSpaces.corner μ v i ≃ₗ[k] N)
    (a : (ThreeVertexAlgebra μ)) (ha : a * ThreeVertexAlgebra.vertex μ i = a)
    (f : M →ₗ[k] N)
    (hc : ∀ x, η (CornerColumnPaths.cornerMap μ v i j a ha x) = f (ξ x)) :
    (coordinateIso μ D v j ξ).hom ≫ (TensorComplex.tensorFunctor (k := k) D).map
      (ModuleCat.ofHom f) =
    (AdjacentArrowSum.vertexComplex μ v).map
      (ExternalTensor.Section4.path k (ThreeVertexAlgebra μ) (ThreeVertexAlgebra.vertex μ i)
        (ThreeVertexAlgebra.vertex μ j) a ha D) ≫ (coordinateIso μ D v i η).hom := by
  let F := TensorComplex.tensorFunctor (k := k) D
  have hm : ModuleCat.ofHom ξ.toLinearMap ≫ ModuleCat.ofHom f =
      ModuleCat.ofHom (CornerColumnPaths.cornerMap μ v i j a ha) ≫
        ModuleCat.ofHom η.toLinearMap := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun x => (hc x).symm)
  have hF := congrArg F.map hm
  simp only [Functor.map_comp] at hF
  apply (cancel_epi (CornerColumnComplex.complexIso μ v j D).hom).1
  calc
    _ = F.map (ModuleCat.ofHom ξ.toLinearMap) ≫ F.map (ModuleCat.ofHom f) := by
      change (CornerColumnComplex.complexIso μ v j D).hom ≫
        ((CornerColumnComplex.complexIso μ v j D).inv ≫
          F.map (ModuleCat.ofHom ξ.toLinearMap)) ≫ F.map (ModuleCat.ofHom f) = _
      erw [Category.assoc]
      exact (CornerColumnComplex.complexIso μ v j D).hom_inv_id_assoc _
    _ = F.map (ModuleCat.ofHom (CornerColumnPaths.cornerMap μ v i j a ha)) ≫
        F.map (ModuleCat.ofHom η.toLinearMap) := hF
    _ = (F.map (ModuleCat.ofHom
          (CornerColumnPaths.cornerMap μ v i j a ha)) ≫
        (CornerColumnComplex.complexIso μ v i D).hom) ≫
          (coordinateIso μ D v i η).hom := by dsimp [coordinateIso, F, TensorComplex.tensorFunctor]; erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]; rfl
    _ = _ := by
      erw [CornerColumnPaths.path_naturality]
      exact Category.assoc _ _ _
end LittleFinitistic.CornerPathTransport

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexTensorLinear ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.BimoduleVertex
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

public instance linear (e : B) : (functor k B e).Linear k where
  map_smul := by
    intro M N f c
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change algebraMap k (B ⊗[k] Bᵐᵒᵖ) c • (f.hom x.val) =
      restriction k B (algebraMap k Bᵐᵒᵖ c) • (f.hom x.val)
    rw [show restriction k B (algebraMap k Bᵐᵒᵖ c) =
      algebraMap k (B ⊗[k] Bᵐᵒᵖ) c from
      (Algebra.TensorProduct.includeRight : Bᵐᵒᵖ →ₐ[k] B ⊗[k] Bᵐᵒᵖ).commutes c]
end LittleFinitistic.BimoduleVertex

namespace LittleFinitistic.TensorComplex
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (D : CochainComplex (ModuleCat.{u} Bᵐᵒᵖ) ℤ)
public instance linear : (tensorFunctor (k := k) D).Linear k where
  map_smul := by
    intro M N f c
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using _oai_tp_inductionOn with
    | tmul m y =>
      change (c • f.hom m) ⊗ₜ[k] y = f.hom m ⊗ₜ[k]
        ((algebraMap k Bᵐᵒᵖ c) • (y : D.X n))
      exact TensorProduct.smul_tmul (R := k) c (f.hom m) (y : ScalarModule k B (D.X n))
    | add x y hx hy =>
      exact (map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
end LittleFinitistic.TensorComplex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.TensorEvaluationFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BalancedTensor
universe u v w z
variable (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A]

public abbrev ScalarModule (M : ModuleCat.{w} Aᵐᵒᵖ) :=
  (ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)).obj M

public instance scalarModuleTower (M : ModuleCat.{w} Aᵐᵒᵖ) :
    IsScalarTower k Aᵐᵒᵖ (ScalarModule k A M) where
  smul_assoc c a m := by
    change (c • a) • (m : M) = algebraMap k Aᵐᵒᵖ c • (a • (m : M))
    rw [Algebra.smul_def, mul_smul]

variable (N : Type z) [AddCommGroup N] [Module k N] [Module A N]

/-- The actual tensor evaluation functor on all right A-modules. -/
public def tensorFunctor : ModuleCat.{w} Aᵐᵒᵖ ⥤ ModuleCat.{max w z} k where
  obj M := ModuleCat.of k (Tensor k A (ScalarModule k A M) N)
  map {M M'} f := ModuleCat.ofHom
    (mapLeft (k := k) (M := ScalarModule k A M) (M' := ScalarModule k A M') N f.hom)
  map_id M := ModuleCat.hom_ext (mapLeft_id (k := k) N)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply BalancedTensor.ext
    intro m n
    rfl

public instance tensorFunctorAdditive : (tensorFunctor k A N).Additive where
  map_add {M M'} {f g} := by
    apply ModuleCat.hom_ext
    apply BalancedTensor.ext
    intro m n
    change mk k A (ScalarModule k A M') N (f.hom m + g.hom m) n =
      mk k A (ScalarModule k A M') N (f.hom m) n + mk k A (ScalarModule k A M') N (g.hom m) n
    exact LinearMap.congr_fun ((mk k A (ScalarModule k A M') N).map_add (f.hom m) (g.hom m)) n
end LittleFinitistic.BalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.ColumnProperties ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct ModuleCat.Algebra
noncomputable section
namespace ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module (TensorProduct k B Bᵐᵒᵖ) (TensorProduct k M N) := OAI.ExternalTensor.bimodule k B M N
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom

/-- Restrict genuine bimodules to right B-modules. -/
public def forgetRight : ModuleCat.{u} (Enveloping k B) ⥤ ModuleCat.{u} Bᵐᵒᵖ :=
  ModuleCat.restrictScalars (Algebra.TensorProduct.includeRight :
    Bᵐᵒᵖ →ₐ[k] Enveloping k B).toRingHom

public instance forgetRight_additive : (forgetRight k B).Additive := by
  dsimp [forgetRight]
  infer_instance

/-- The restricted action is the right action already verified for the actual tensor. -/
public def columnRightIso (e : B) (N : ModuleCat.{u} Bᵐᵒᵖ) :
    (forgetRight k B).obj ((columnFunctor k B e).obj N) ≅
      ModuleCat.of Bᵐᵒᵖ (Column k B N e) :=
  (show ((forgetRight k B).obj ((columnFunctor k B e).obj N)) ≃ₗ[Bᵐᵒᵖ]
      (ModuleCat.of Bᵐᵒᵖ (Column k B N e)) from
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        change ((1 ⊗ₜ[k] c : Enveloping k B) • (show Column k B N e from x)) =
          c • (show Column k B N e from x)
        exact (right_eq_enveloping k B (leftIdeal B e) N c x).symm }).toModuleIso

theorem column_right_projective (e : B) (N : ModuleCat.{u} Bᵐᵒᵖ)
    [Module.Projective Bᵐᵒᵖ N] :
    Projective ((forgetRight k B).obj ((columnFunctor k B e).obj N)) := by
  let := column_projective k B N e
  exact Projective.of_iso (columnRightIso k B e N).symm (by infer_instance)

/-- Exact boundedness transfer for each induced column. -/
theorem column_isZero (e : B) (D : RightComplex B) (i : ℤ)
    (hi : IsZero (D.X i)) : IsZero (((columnComplex k B e).obj D).X i) :=
  (columnFunctor k B e).map_isZero hi

public instance rightFiniteBiproducts : HasFiniteBiproducts (ModuleCat.{u} Bᵐᵒᵖ) :=
  HasFiniteBiproducts.of_hasFiniteProducts
public instance rightBinaryBiproducts : HasBinaryBiproducts (ModuleCat.{u} Bᵐᵒᵖ) :=
  HasBinaryBiproducts.of_hasBinaryProducts

public abbrev termRight (n : ℤ) : BiComplex k B ⥤ ModuleCat.{u} Bᵐᵒᵖ :=
  eval _ _ n ⋙ forgetRight k B

theorem sum_right_projective {I : Type} [Fintype I] (K : I → BiComplex k B)
    (n : ℤ) (hK : ∀ i, Projective ((termRight k B n).obj (K i))) :
    Projective ((termRight k B n).obj (⨁ K)) := by
  let (i : I) : Projective ((termRight k B n).obj (K i)) := hK i
  apply Projective.of_iso ((termRight k B n).mapBiproduct K).symm
  refine ⟨fun f e _ => ⟨biproduct.desc (fun i => by
    letI : Projective (((termRight k B n).obj ∘ K) i) := hK i
    exact Projective.factorThru (biproduct.ι ((termRight k B n).obj ∘ K) i ≫ f) e), ?_⟩⟩
  apply biproduct.hom_ext'
  intro i
  let : Projective (((termRight k B n).obj ∘ K) i) := hK i
  simp only [biproduct.ι_desc_assoc, Projective.factorThru_comp]

theorem biprod_right_projective (K L : BiComplex k B) (n : ℤ)
    (hK : Projective ((termRight k B n).obj K))
    (hL : Projective ((termRight k B n).obj L)) :
    Projective ((termRight k B n).obj (K ⊞ L)) := by
  let := hK
  let := hL
  let := preservesBinaryBiproducts_of_preservesBiproducts (termRight k B n)
  exact Projective.of_iso ((termRight k B n).mapBiprod K L).symm (by infer_instance)

theorem sum_isZero {C : Type*} [Category C] [HasZeroMorphisms C]
    {I : Type} (K : I → C) [HasBiproduct K] (hK : ∀ i, IsZero (K i)) :
    IsZero (⨁ K) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply biproduct.hom_ext
  intro i
  simp only [Category.id_comp, zero_comp]
  exact (hK i).eq_zero_of_tgt _

theorem sum_term_isZero {I : Type} [Fintype I] (K : I → BiComplex k B)
    (n : ℤ) (hK : ∀ i, IsZero ((K i).X n)) : IsZero ((⨁ K).X n) := by
  apply ((HomologicalComplex.eval _ _ n).mapBiproduct K).isZero_iff.mpr
  exact sum_isZero _ hK

theorem biprod_term_isZero (K L : BiComplex k B) (n : ℤ)
    (hK : IsZero (K.X n)) (hL : IsZero (L.X n)) : IsZero ((K ⊞ L).X n) := by
  let := preservesBinaryBiproducts_of_preservesBiproducts (HomologicalComplex.eval (ModuleCat.{u} (Enveloping k B)) (ComplexShape.up ℤ) n)
  apply ((HomologicalComplex.eval _ _ n).mapBiprod K L).isZero_iff.mpr
  exact (biprod_isZero_iff _ _).mpr ⟨hK, hL⟩

variable {k B}
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))

/-- Exactly the three right-projectivity inputs to RectificationTotal.total_projective_after. -/
theorem columns_right_projective
    (h₀ : ∀ n, Module.Projective Bᵐᵒᵖ (D₀.X n))
    (h₁ : ∀ n, Module.Projective Bᵐᵒᵖ (D₁.X n))
    (h₂ : ∀ n, Module.Projective Bᵐᵒᵖ (D₂.X n)) (n : ℤ) :
    Projective ((forgetRight k B).obj ((L0Prime s D₀ D₁ D₂ f g).X n)) ∧
    Projective ((forgetRight k B).obj ((L1Prime s D₀ D₁ D₂ f g).X n)) ∧
    Projective ((forgetRight k B).obj ((L2Prime s D₀ D₁ D₂ f g).X n)) := by
  let := h₀ n
  let := h₁ n
  let := h₂ n
  refine ⟨?_, ?_, ?_⟩
  · apply biprod_right_projective
    · exact column_right_projective k B s.e₀ (D₀.X n)
    · apply biprod_right_projective
      · exact column_right_projective k B s.e₁ (D₁.X n)
      · exact column_right_projective k B s.e₂ (D₂.X n)
  · apply biprod_right_projective
    · apply sum_right_projective
      intro a
      exact column_right_projective k B s.e₁ (D₀.X n)
    · apply sum_right_projective
      intro b
      exact column_right_projective k B s.e₂ (D₁.X n)
  · apply sum_right_projective
    intro r
    exact column_right_projective k B s.e₂ (D₀.X n)

theorem columns_isZero (n : ℤ) (h₀ : IsZero (D₀.X n))
    (h₁ : IsZero (D₁.X n)) (h₂ : IsZero (D₂.X n)) :
    IsZero ((L0Prime s D₀ D₁ D₂ f g).X n) ∧
    IsZero ((L1Prime s D₀ D₁ D₂ f g).X n) ∧
    IsZero ((L2Prime s D₀ D₁ D₂ f g).X n) := by
  refine ⟨?_, ?_, ?_⟩
  · apply biprod_term_isZero
    · exact column_isZero k B s.e₀ D₀ n h₀
    · apply biprod_term_isZero
      · exact column_isZero k B s.e₁ D₁ n h₁
      · exact column_isZero k B s.e₂ D₂ n h₂
  · apply biprod_term_isZero
    · apply sum_term_isZero
      intro a
      exact column_isZero k B s.e₁ D₀ n h₀
    · apply sum_term_isZero
      intro b
      exact column_isZero k B s.e₂ D₁ n h₁
  · apply sum_term_isZero
    intro r
    exact column_isZero k B s.e₂ D₀ n h₀

/-- Uniform bounds on the input complexes give the same bounds on all three columns. -/
theorem columns_bounded (lo hi : ℤ)
    (h₀ : ∀ n, n < lo ∨ hi < n → IsZero (D₀.X n))
    (h₁ : ∀ n, n < lo ∨ hi < n → IsZero (D₁.X n))
    (h₂ : ∀ n, n < lo ∨ hi < n → IsZero (D₂.X n)) :
    ∀ n, n < lo ∨ hi < n →
      IsZero ((L0Prime s D₀ D₁ D₂ f g).X n) ∧
      IsZero ((L1Prime s D₀ D₁ D₂ f g).X n) ∧
      IsZero ((L2Prime s D₀ D₁ D₂ f g).X n) :=
  fun n hn => columns_isZero s D₀ D₁ D₂ f g n (h₀ n hn) (h₁ n hn) (h₂ n hn)
end ExternalTensor.Section4

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleBalancedTensor ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.BimoduleBalancedTensor
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (M : ModuleCat.{u} (Enveloping k B))
variable (N : Type u) [AddCommGroup N] [Module k N] [Module B N]

public abbrev Input := BalancedTensor.ScalarModule k B ((forgetRight k B).obj M)
local instance inputEnveloping : Module (Enveloping k B) (Input k B M) :=
  inferInstanceAs (Module (Enveloping k B) M)

public abbrev Tensor := BalancedTensor.Tensor k B (Input k B M) N

public def inputAction (b : B) : Input k B M →ₗ[Bᵐᵒᵖ] Input k B M :=
  VertexFunctor.action (BimoduleVertex.restriction k B) (BimoduleVertex.vertex k B b)
    (BimoduleVertex.vertex_commute k B b) M

/-- The original left B action on a genuine bimodule descends through balancing over B. -/
public def action : B →+* Module.End k (Tensor k B M N) where
  toFun b := BalancedTensor.mapLeft (k := k) N (inputAction k B M b)
  map_zero' := by
    apply BalancedTensor.ext
    intro m n
    change BalancedTensor.mk k B (Input k B M) N (((0 : B) ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (m : M)) n = 0
    rw [TensorProduct.zero_tmul]
    have hz : (0 : Enveloping k B) • (m : M) = 0 := Module.zero_smul (R := Enveloping k B) m
    rw [hz]
    simp
  map_one' := by
    apply BalancedTensor.ext
    intro m n
    change BalancedTensor.mk k B (Input k B M) N (((1 : B) ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (m : M)) n =
      BalancedTensor.mk k B (Input k B M) N m n
    rw [← Algebra.TensorProduct.one_def,one_smul]
  map_add' a b := by
    apply BalancedTensor.ext
    intro m n
    change BalancedTensor.mk k B (Input k B M) N (((a+b) ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (m : M)) n =
      BalancedTensor.mk k B (Input k B M) N ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (m : M)) n +
      BalancedTensor.mk k B (Input k B M) N ((b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (m : M)) n
    rw [TensorProduct.add_tmul,add_smul]
    exact LinearMap.congr_fun ((BalancedTensor.mk k B (Input k B M) N).map_add _ _) n
  map_mul' a b := by
    apply BalancedTensor.ext
    intro m n
    change BalancedTensor.mk k B (Input k B M) N (((a*b) ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (m : M)) n =
      BalancedTensor.mk k B (Input k B M) N
        ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • ((b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (m : M))) n
    rw [← mul_smul,Algebra.TensorProduct.tmul_mul_tmul,one_mul]

public instance leftModule : Module B (Tensor k B M N) :=
  Module.compHom (Tensor k B M N) (action k B M N)

@[simp] theorem smul_mk (b : B) (m : Input k B M) (n : N) :
    b • BalancedTensor.mk k B (Input k B M) N m n =
      BalancedTensor.mk k B (Input k B M) N
        ((b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (m : M)) n := rfl
end LittleFinitistic.BimoduleBalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTensorFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.BimoduleBalancedTensor
open ExternalTensor.Section4
local instance {k B} [Field k] [Ring B] [Algebra k B] (M : ModuleCat (OAI.LittleFinitistic.OrdinarySimulation.Enveloping k B)) : Module (OAI.LittleFinitistic.OrdinarySimulation.Enveloping k B) (OAI.LittleFinitistic.BimoduleBalancedTensor.Input k B M) := inferInstanceAs (Module (OAI.LittleFinitistic.OrdinarySimulation.Enveloping k B) M)
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (M : ModuleCat.{u} (Enveloping k B))
variable (N : Type u) [AddCommGroup N] [Module k N] [Module B N]

theorem algebraMap_smul (c : k) (x : Tensor k B M N) :
    algebraMap k B c • x = c • x := by
  induction x using BalancedTensor.induction_on with
  | hz => simp
  | ht m n =>
    rw [smul_mk]
    have he : (algebraMap k B c ⊗ₜ[k] (1 : Bᵐᵒᵖ)) =
        algebraMap k (Enveloping k B) c :=
      (Algebra.TensorProduct.includeLeft : B →ₐ[k] Enveloping k B).commutes c
    rw [he]
    have hm : algebraMap k (Enveloping k B) c • (m : M) = (c • m : Input k B M) := by
      change algebraMap k (Enveloping k B) c • (m : M) =
        BimoduleVertex.restriction k B (algebraMap k Bᵐᵒᵖ c) • (m : M)
      rw [show BimoduleVertex.restriction k B (algebraMap k Bᵐᵒᵖ c) =
        algebraMap k (Enveloping k B) c from
        (Algebra.TensorProduct.includeRight : Bᵐᵒᵖ →ₐ[k] Enveloping k B).commutes c]
    erw [hm]
    exact LinearMap.congr_fun ((BalancedTensor.mk k B (Input k B M) N).map_smul c m) n
  | ha x y hx hy => simp_all [smul_add]

public instance scalarTower : IsScalarTower k B (Tensor k B M N) :=
  IsScalarTower.of_algebraMap_smul (algebraMap_smul k B M N)

variable {M} {M' : ModuleCat.{u} (Enveloping k B)}
/-- A genuine bimodule map induces a map preserving the full left B action after tensoring. -/
public def map (f : M ⟶ M') : Tensor k B M N →ₗ[B] Tensor k B M' N where
  __ := (BalancedTensor.mapLeft (k := k) N ((forgetRight k B).map f).hom).toAddMonoidHom
  map_smul' b x := by
    induction x using BalancedTensor.induction_on with
    | hz =>
      rw [smul_zero]
      exact (map_zero _).trans
        ((congrArg (b • ·) (map_zero _)).trans (smul_zero b)).symm
    | ht m n =>
      change BalancedTensor.mk k B (Input k B M') N (f.hom
        ((b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (m : M))) n =
        BalancedTensor.mk k B (Input k B M') N
          ((b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • f.hom m) n
      exact congrArg (fun m' => BalancedTensor.mk k B (Input k B M') N m' n)
        (f.hom.map_smul (b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) (m : M))
    | ha x y hx hy =>
      rw [smul_add]
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        ((smul_add b _ _).symm.trans (congrArg (b • ·) (map_add _ _ _).symm)))

/-- The actual balanced tensor functor from bimodules to left modules. -/
public def functor : ModuleCat.{u} (Enveloping k B) ⥤ ModuleCat.{u} B where
  obj M := ModuleCat.of B (Tensor k B M N)
  map f := ModuleCat.ofHom (map k B N f)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => rfl
    | ha x y hx hy =>
      exact (map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => rfl
    | ha x y hx hy =>
      exact (map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

public instance additive : (functor k B N).Additive where
  map_add := by
    intros M M' f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using BalancedTensor.induction_on with
    | hz =>
      exact (map_zero _).trans (map_zero _).symm
    | ht m n =>
      change BalancedTensor.mk k B (Input k B M') N (f.hom m + g.hom m) n = _
      exact LinearMap.congr_fun ((BalancedTensor.mk k B (Input k B M') N).map_add _ _) n
    | ha x y hx hy =>
      exact (map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
end LittleFinitistic.BimoduleBalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTensorUnderlying ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.BimoduleBalancedTensor
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (N : Type u) [AddCommGroup N] [Module k N] [Module B N]

/-- Forgetting the actual left B action gives exactly the original balanced tensor vector space. -/
public def underlyingEquiv (M : ModuleCat.{u} (Enveloping k B)) :
    (ModuleCat.restrictScalars (algebraMap k B)).obj ((functor k B N).obj M) ≃ₗ[k]
      (BalancedTensor.tensorFunctor k B N).obj ((forgetRight k B).obj M) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := algebraMap_smul k B M N c x

/-- The comparison is natural, retaining the actual underlying maps and differentials. -/
public def underlyingComparison : functor k B N ⋙ ModuleCat.restrictScalars (algebraMap k B) ≅
    forgetRight k B ⋙ BalancedTensor.tensorFunctor k B N :=
  NatIso.ofComponents (fun M => (underlyingEquiv k B N M).toModuleIso) (by
    intros M M' f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)

/-- Finite input vector spaces give finite balanced tensor spaces. -/
public instance finite (M : ModuleCat.{u} (Enveloping k B))
    [FiniteDimensional k (Input k B M)] [FiniteDimensional k N] :
    FiniteDimensional k (Tensor k B M N) := by
  dsimp [Tensor]
  infer_instance
end LittleFinitistic.BimoduleBalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTotalTerms ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
local instance {k B} [Field k] [Ring B] [Algebra k B] (M : ModuleCat (OAI.LittleFinitistic.OrdinarySimulation.Enveloping k B)) : Module (OAI.LittleFinitistic.OrdinarySimulation.Enveloping k B) (OAI.LittleFinitistic.BimoduleBalancedTensor.Input k B M) := inferInstanceAs (Module (OAI.LittleFinitistic.OrdinarySimulation.Enveloping k B) M)
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

public abbrev right (P : BiComplex k B) : RightComplex B :=
  ((forgetRight k B).mapHomologicalComplex (.up ℤ)).obj P

public abbrev Term (P : BiComplex k B) (Z : CochainComplex (ModuleCat.{u} B) ℤ) (p q : ℤ) :=
  BimoduleBalancedTensor.Tensor k B (P.X p) (ComplexTensor.leftTerm k B Z q)

variable {k B}
variable {P : BiComplex k B} {Z Z' : CochainComplex (ModuleCat.{u} B) ℤ}
variable {p p' q q' : ℤ}

/-- Balanced tensor maps retain the original outside left B action. -/
theorem bimap_smul (f : P.X p ⟶ P.X p') (g : Z.X q ⟶ Z'.X q')
    (b : B) (x : Term k B P Z p q) :
    @BalancedTensor.bimap k B
      (ComplexTensor.rightTerm k B (right k B P) p)
      (ComplexTensor.rightTerm k B (right k B P) p')
      (ComplexTensor.leftTerm k B Z q) (ComplexTensor.leftTerm k B Z' q') _ _ _
      _ _ _ (BalancedTensor.scalarLeftTower k Bᵐᵒᵖ ((right k B P).X p))
      _ _ _ (BalancedTensor.scalarLeftTower k Bᵐᵒᵖ ((right k B P).X p'))
      _ _ _ (BalancedTensor.scalarLeftTower k B (Z.X q))
      _ _ _ (BalancedTensor.scalarLeftTower k B (Z'.X q'))
      ((forgetRight k B).map f).hom g.hom (b • x) =
    b • (show Term k B P Z' p' q' from @BalancedTensor.bimap k B
      (ComplexTensor.rightTerm k B (right k B P) p)
      (ComplexTensor.rightTerm k B (right k B P) p')
      (ComplexTensor.leftTerm k B Z q) (ComplexTensor.leftTerm k B Z' q') _ _ _
      _ _ _ (BalancedTensor.scalarLeftTower k Bᵐᵒᵖ ((right k B P).X p))
      _ _ _ (BalancedTensor.scalarLeftTower k Bᵐᵒᵖ ((right k B P).X p'))
      _ _ _ (BalancedTensor.scalarLeftTower k B (Z.X q))
      _ _ _ (BalancedTensor.scalarLeftTower k B (Z'.X q'))
      ((forgetRight k B).map f).hom g.hom x) := by
  induction x using BalancedTensor.induction_on with
  | hz =>
    rw [smul_zero]
    exact (map_zero _).trans
      ((congrArg (fun y : Term k B P Z' p' q' => b • y) (map_zero _)).trans
        (smul_zero b : b • (0 : Term k B P Z' p' q') = 0)).symm
  | ht m n =>
    change BalancedTensor.mk k B (BimoduleBalancedTensor.Input k B (P.X p'))
      (ComplexTensor.leftTerm k B Z' q') (f.hom ((b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (m : P.X p))) (g.hom n) =
      BalancedTensor.mk k B (BimoduleBalancedTensor.Input k B (P.X p'))
        (ComplexTensor.leftTerm k B Z' q') ((b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (f.hom m : P.X p')) (g.hom n)
    exact congrArg (fun m' => BalancedTensor.mk k B (BimoduleBalancedTensor.Input k B (P.X p'))
      (ComplexTensor.leftTerm k B Z' q') m' (g.hom n))
      (f.hom.map_smul (b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) (m : P.X p))
  | ha x y hx hy =>
    rw [smul_add]
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
      ((smul_add b (show Term k B P Z' p' q' from _)
        (show Term k B P Z' p' q' from _)).symm.trans
          (congrArg (fun y : Term k B P Z' p' q' => b • y) (map_add _ _ _).symm)))

variable (k B P Z)

theorem horizontal_smul (n p p' : ℤ) (h : p+1=p') (b : B)
    (x : Term k B P Z p (n + -p)) :
    ComplexTensor.horizontal k B (right k B P) Z n p p' h (b • x) =
      b • (show Term k B P Z p' ((n+1) + -p') from
        ComplexTensor.horizontal k B (right k B P) Z n p p' h x) :=
  bimap_smul (P.d p p') (eqToHom (congrArg Z.X (show n + -p = (n+1) + -p' by omega))) b x

theorem column_d_smul (p n m : ℤ) (b : B)
    (x : Term k B P Z p (n + -p)) :
    ((ComplexTensor.column k B (right k B P) Z p).d n m).hom (b • x) =
      b • (show Term k B P Z p (m + -p) from
        ((ComplexTensor.column k B (right k B P) Z p).d n m).hom x) := by
  rw [ComplexTensor.column_d]
  change (-p).negOnePow • (ComplexTensor.map k B (right k B P) Z (𝟙 _) (Z.d _ _) (b • x)) =
    b • ((-p).negOnePow • (show Term k B P Z p (m + -p) from
      ComplexTensor.map k B (right k B P) Z (𝟙 _) (Z.d _ _) x))
  rw [show ComplexTensor.map k B (right k B P) Z (𝟙 _) (Z.d _ _) (b • x) =
    b • (show Term k B P Z p (m + -p) from
      ComplexTensor.map k B (right k B P) Z (𝟙 _) (Z.d _ _) x) from
      bimap_smul (𝟙 (P.X p)) (Z.d _ _) b x]
  have : ∀ (u : ℤˣ) (y : Term k B P Z p (m + -p)), u • (b • y) = b • (u • y) := by intro u y; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  exact this _ _

variable {Z}
theorem inputMap_smul (f : Z ⟶ Z') (p q : ℤ) (b : B) (x : Term k B P Z p q) :
    ComplexTensor.inputMap k B (right k B P) f p q (b • x) =
      b • (show Term k B P Z' p q from ComplexTensor.inputMap k B (right k B P) f p q x) :=
  bimap_smul (𝟙 (P.X p)) (f.f q) b x
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTotalFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
variable (Z : CochainComplex (ModuleCat.{u} B) ℤ)

public abbrev TotalTerm (n : ℤ) := ∀ i : Fin l, Term k B P Z (p i) (n + -(p i))
public abbrev vectorTotal := ComplexTensor.finiteTotal k B (right k B P) Z p hp

theorem matrix_smul (n : ℤ) (b : B) (x : TotalTerm k B P p Z n) :
    ComplexTensor.matrix k B (right k B P) Z p n (b • x) =
      b • (show TotalTerm k B P p Z (n+1) from
        ComplexTensor.matrix k B (right k B P) Z p n x) := by
  funext j
  change ComplexTensor.matrix k B (right k B P) Z p n (b • x) j =
    b • (show Term k B P Z (p j) ((n+1) + -(p j)) from
      ComplexTensor.matrix k B (right k B P) Z p n x j)
  erw [ComplexTensor.matrix_apply, ComplexTensor.matrix_apply]
  dsimp only
  have hss : ∀ (t : Finset (Fin l)) (g : Fin l → Term k B P Z (p j) (n + 1 + -p j)),
      ∑ i ∈ t, b • g i = b • ∑ i ∈ t, g i := fun t g => by
    induction t using Finset.cons_induction with
    | empty => simp [smul_zero]
    | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, smul_add]
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (hss Finset.univ _)
  unfold ComplexTensor.entry
  split_ifs with h
  · exact horizontal_smul k B P Z n (p i) (p j) h b (x i)
  · simp
    rfl

theorem differential_smul (n m : ℤ) (b : B) (x : TotalTerm k B P p Z n) :
    ((vectorTotal k B P p hp Z).d n m).hom (b • x) =
      b • (show TotalTerm k B P p Z m from ((vectorTotal k B P p hp Z).d n m).hom x) := by
  by_cases h : n+1=m
  · subst m
    simp only [vectorTotal, ComplexTensor.finiteTotal, FiniteColumnComplex.total,
      FiniteColumnComplex.complex_d_hom]
    change (FiniteColumnComplex.diagonal _ n (b • x) +
      ComplexTensor.matrix k B (right k B P) Z p n (b • x)) =
      b • (show TotalTerm k B P p Z (n+1) from
        FiniteColumnComplex.diagonal _ n x + ComplexTensor.matrix k B (right k B P) Z p n x)
    funext i
    exact (congrArg₂ HAdd.hAdd
      (column_d_smul k B P Z (p i) n (n+1) b (x i))
      (congrFun (matrix_smul k B P p Z n b x) i)).trans
      (smul_add b
        (show Term k B P Z (p i) ((n+1) + -(p i)) from
          ((ComplexTensor.column k B (right k B P) Z (p i)).d n (n+1)).hom (x i))
        (show Term k B P Z (p i) ((n+1) + -(p i)) from
          ComplexTensor.matrix k B (right k B P) Z p n x i)).symm
  · have hz := (vectorTotal k B P p hp Z).shape n m h
    rw [hz]
    change (0 : TotalTerm k B P p Z m) = b • (0 : TotalTerm k B P p Z m)
    funext i
    exact (smul_zero b : b • (0 : Term k B P Z (p i) (m + -(p i))) = 0).symm

/-- The same signed finite tensor total, retaining the full left B action. -/
public def total : CochainComplex (ModuleCat.{u} B) ℤ where
  X n := ModuleCat.of B (TotalTerm k B P p Z n)
  d n m := ModuleCat.ofHom
    { __ := ((vectorTotal k B P p hp Z).d n m).hom.toAddMonoidHom
      map_smul' := differential_smul k B P p hp Z n m }
  shape n m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun f => f.hom x) ((vectorTotal k B P p hp Z).shape n m h)
  d_comp_d' n m t _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun f => f.hom x) ((vectorTotal k B P p hp Z).d_comp_d n m t)

variable {Z} {Z' Z'' : CochainComplex (ModuleCat.{u} B) ℤ}

/-- The original input tensor map is B-linear in every degree. -/
public def totalMap (f : Z ⟶ Z') : total k B P p hp Z ⟶ total k B P p hp Z' where
  f n := ModuleCat.ofHom
    { __ := ((ComplexTensor.finiteTotalMap k B (right k B P) p hp f).f n).hom.toAddMonoidHom
      map_smul' := by
        intro b x
        funext i
        change ((ComplexTensor.finiteTotalMap k B (right k B P) p hp f).f n).hom (b • x) i =
          b • (show Term k B P Z' (p i) (n + -(p i)) from
            ((ComplexTensor.finiteTotalMap k B (right k B P) p hp f).f n).hom x i)
        erw [ComplexTensor.finiteTotalMap_apply,ComplexTensor.finiteTotalMap_apply]
        exact inputMap_smul k B P f (p i) (n + -(p i)) b (x i) }
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun g => g.hom x)
      ((ComplexTensor.finiteTotalMap k B (right k B P) p hp f).comm n m)

/-- Tensoring with the fixed bimodule complex acts on every left-module complex. -/
public def functor : CochainComplex (ModuleCat.{u} B) ℤ ⥤ CochainComplex (ModuleCat.{u} B) ℤ where
  obj Z := total k B P p hp Z
  map f := totalMap k B P p hp f
  map_id Z := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun f => (f.f n).hom x)
      ((ComplexTensor.finiteTotalFunctor k B (right k B P) p hp).map_id Z)
  map_comp f g := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun f => (f.f n).hom x)
      ((ComplexTensor.finiteTotalFunctor k B (right k B P) p hp).map_comp f g)

public instance additive : (functor k B P p hp).Additive where
  map_add {Z Z'} {f g} := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    change ((ComplexTensor.finiteTotalMap k B (right k B P) p hp (f+g)).f n).hom x i =
      ((ComplexTensor.finiteTotalMap k B (right k B P) p hp f).f n).hom x i +
      ((ComplexTensor.finiteTotalMap k B (right k B P) p hp g).f n).hom x i
    erw [ComplexTensor.finiteTotalMap_apply, ComplexTensor.finiteTotalMap_apply, ComplexTensor.finiteTotalMap_apply]
    induction x i using BalancedTensor.induction_on with
    | hz =>
      change (ComplexTensor.inputMap k B (right k B P) (f + g) (p i) (n + -p i)) 0 = (ComplexTensor.inputMap k B (right k B P) f (p i) (n + -p i)) 0 + (ComplexTensor.inputMap k B (right k B P) g (p i) (n + -p i)) 0
      erw [map_zero]; exact (zero_add _).symm
    | ht a b => exact (BalancedTensor.mk k B _ _ a).map_add _ _
    | ha a b ha hb => erw [map_add, map_add, map_add, ha, hb]; abel
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTotalUnderlying ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

public abbrev forget := (ModuleCat.restrictScalars (algebraMap k B)).mapHomologicalComplex (.up ℤ)

variable (Z : CochainComplex (ModuleCat.{u} B) ℤ)

public def underlyingTerm (n : ℤ) :
    ((forget k B).obj (total k B P p hp Z)).X n ≃ₗ[k]
      (vectorTotal k B P p hp Z).X n where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    funext i
    exact BimoduleBalancedTensor.algebraMap_smul k B (P.X (p i))
      (ComplexTensor.leftTerm k B Z (n + -(p i))) c (x i)

/-- Forgetting the full left action recovers the frozen signed tensor total with its actual differential. -/
public def underlyingIso : (forget k B).obj (total k B P p hp Z) ≅ vectorTotal k B P p hp Z :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (underlyingTerm k B P p hp Z n).toModuleIso)
    (by intros n m h; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)

/-- The comparison preserves the original maps in the arbitrary input complex. -/
public def underlyingComparison :
    functor k B P p hp ⋙ forget k B ≅ ComplexTensor.finiteTotalFunctor k B (right k B P) p hp :=
  NatIso.ofComponents (underlyingIso k B P p hp) (by
    intros Z Z' f
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)

public instance restrictPreservesHomology :
    (ModuleCat.restrictScalars (algebraMap k B)).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (fun S hS => by
    rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
    exact hS)

/-- The frozen K-flatness proof applies to the total with its complete B action. -/
theorem totalMap_quasiIso
    [∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) (p i))]
    {Z Z' : CochainComplex (ModuleCat.{u} B) ℤ} (f : Z ⟶ Z') [QuasiIso f] :
    QuasiIso (totalMap k B P p hp f) := by
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    (totalMap k B P p hp f) (ModuleCat.restrictScalars (algebraMap k B))).mp
  let e : Arrow.mk ((forget k B).map (totalMap k B P p hp f)) ≅
      Arrow.mk (ComplexTensor.finiteTotalMap k B (right k B P) p hp f) := Arrow.isoMk (underlyingIso k B P p hp Z) (underlyingIso k B P p hp Z')
    ((underlyingComparison k B P p hp).hom.naturality f).symm
  apply (quasiIso_iff_of_arrow_mk_iso _ _ e).mpr
  exact ComplexTensor.finiteTotalMap_quasiIso k B (right k B P) f p hp
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTotalPresentation ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotalPresentation
open ExternalTensor.Section4
universe u
private theorem addHom_smul_zero {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (f : M →+ N) (r : R) : f (r • 0) = r • f 0 := by simp

private theorem addHom_smul_add {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (f : M →+ N) (r : R) (x y : M)
    (hx : f (r • x) = r • f x) (hy : f (r • y) = r • f y) :
    f (r • (x + y)) = r • f (x + y) := by
  simp only [smul_add, map_add, hx, hy]

variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) (Z : CochainComplex (ModuleCat.{u} B) ℤ)

/-- The canonical balanced quotient comparison retains the outside B action. -/
public def termEquiv (r q : ℤ) :
    BimoduleComplexTensor.term k B B P Z r q ≃ₗ[B] BimoduleTotal.Term k B P Z r q :=
  { (BimoduleComplexTensor.forgetEquiv k B B P Z r q).toAddEquiv with
    map_smul' := by
      intro b x
      change BimoduleComplexTensor.forgetEquiv k B B P Z r q (b • x) =
        b • (show BimoduleTotal.Term k B P Z r q from
          BimoduleComplexTensor.forgetEquiv k B B P Z r q x)
      let F : BimoduleComplexTensor.term k B B P Z r q →+ BimoduleTotal.Term k B P Z r q :=
        (BimoduleComplexTensor.forgetEquiv k B B P Z r q).toAddEquiv.toAddMonoidHom
      induction x using BalancedTensor.induction_on with
      | hz => exact addHom_smul_zero F b
      | ht m n => rfl
      | ha x y hx hy => exact addHom_smul_add F b x y hx hy }

variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

public def totalTermEquiv (n : ℤ) :
    BimoduleComplexTensor.totalTerm k B B P Z p n ≃ₗ[B]
      BimoduleTotal.TotalTerm k B P p Z n :=
  LinearEquiv.piCongrRight (fun i => termEquiv k B P Z (p i) (n + -(p i)))

/-- The two signed totals coincide through their actual tensor-summand equivalences. -/
public def totalIso : BimoduleComplexTensor.total k B B P Z p hp ≅
    BimoduleTotal.total k B P p hp Z :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (totalTermEquiv k B P Z p n).toModuleIso) (by
    intro n m h
    change n + 1 = m at h
    subst m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := congrArg (fun f => f.hom x)
      ((BimoduleComplexTensor.forgetTotalIso k B B P Z p hp).hom.comm n (n+1))
    exact h)

variable {Z} {Z' : CochainComplex (ModuleCat.{u} B) ℤ}
theorem totalIso_natural (f : Z ⟶ Z') :
    BimoduleComplexTensor.totalMap k B B P f p hp ≫ (totalIso k B P Z' p hp).hom =
      (totalIso k B P Z p hp).hom ≫ BimoduleTotal.totalMap k B P p hp f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact BimoduleComplexTensor.forget_totalInputMap k B B P f p hp n x

/-- Natural comparison on all input complexes, with the complete outside action. -/
public def totalFunctorIso : BimoduleComplexTensor.totalFunctor k B B P p hp ≅
    BimoduleTotal.functor k B P p hp :=
  NatIso.ofComponents (fun Z => totalIso k B P Z p hp)
    (fun f => totalIso_natural k B P p hp f)
end LittleFinitistic.BimoduleTotalPresentation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryRetainedBimodule ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic
universe u
/-- An ordinary bimodule packaged as a module over its actual tensor algebra. -/
public def RetainedBimodule (_k _S _A M : Type u) := M
namespace RetainedBimodule
variable (k S A M : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable [AddCommGroup M] [Module k M] [Module S M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k S M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass S Aᵐᵒᵖ M]
public instance : AddCommGroup (RetainedBimodule k S A M) := inferInstanceAs (AddCommGroup M)
public instance : Module k (RetainedBimodule k S A M) := inferInstanceAs (Module k M)
public instance : Module S (RetainedBimodule k S A M) := inferInstanceAs (Module S M)
public instance : Module Aᵐᵒᵖ (RetainedBimodule k S A M) := inferInstanceAs (Module Aᵐᵒᵖ M)
public instance : IsScalarTower k S (RetainedBimodule k S A M) := inferInstanceAs (IsScalarTower k S M)
public instance : IsScalarTower k Aᵐᵒᵖ (RetainedBimodule k S A M) := inferInstanceAs (IsScalarTower k Aᵐᵒᵖ M)
public instance : SMulCommClass S Aᵐᵒᵖ (RetainedBimodule k S A M) := inferInstanceAs (SMulCommClass S Aᵐᵒᵖ M)


public def action : (S ⊗[k] Aᵐᵒᵖ) →ₐ[k] Module.End k (RetainedBimodule k S A M) :=
  show (S ⊗[k] Aᵐᵒᵖ) →ₐ[k] Module.End k M from
  Algebra.TensorProduct.lift (Algebra.lsmul k k M) (Algebra.lsmul k k M) (by
    intro s a
    ext m
    exact smul_comm s a (m : M))
public instance : Module (S ⊗[k] Aᵐᵒᵖ) (RetainedBimodule k S A M) := Module.compHom _ (action k S A M).toRingHom
public instance tower : IsScalarTower k (S ⊗[k] Aᵐᵒᵖ) (RetainedBimodule k S A M) where
  smul_assoc r x m := by
    change action k S A M (r • x) m = r • action k S A M x m
    rw [map_smul]
    rfl

variable {k S A M} {M' : Type u}
variable [AddCommGroup M'] [Module k M'] [Module S M'] [Module Aᵐᵒᵖ M']
  [IsScalarTower k S M'] [IsScalarTower k Aᵐᵒᵖ M'] [SMulCommClass S Aᵐᵒᵖ M']

public def map (f : M →ₗ[Aᵐᵒᵖ] M') (hf : ∀ (s : S) m, f (s • m) = s • f m) :
    RetainedBimodule k S A M →ₗ[S ⊗[k] Aᵐᵒᵖ] RetainedBimodule k S A M' where
  __ := f.toAddHom
  map_smul' x m := by
    change f (action k S A M x m) = action k S A M' x (f m)
    induction x using _oai_tp_inductionOn with
    | tmul s a =>
      change f (s • (a • (m : M))) = s • (a • f (m : M))
      exact (hf s (a • (m : M))).trans (congrArg (s • ·) (f.map_smul a (m : M)))
    | add x y hx hy =>
      rw [map_add, map_add]
      exact (f.map_add _ _).trans (congrArg₂ (· + ·) hx hy)
end RetainedBimodule
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinarySupportedExtension ===
section
namespace OAI
noncomputable section
open scoped Classical
open CategoryTheory Limits
namespace LittleFinitistic.OrdinarySimulation.SupportedExtension
universe u v w w'
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
variable {I : Type w} {J : Type w'} {c : ComplexShape I} {c' : ComplexShape J}
variable (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff] [K.IsStrictlySupported e]

/-- The supported complex's restriction and extension have its actual components. -/
public def component (j : J) : (K.stupidTrunc e).X j ≅ K.X j :=
  if hj : ∃ i, e.f i = j then K.stupidTruncXIso e hj.choose_spec
  else (K.isZero_stupidTrunc_X e j (by simpa using hj)).iso
    (K.isZero_X_of_isStrictlySupported e j (by simpa using hj))

omit [K.IsStrictlySupported e] in
theorem component_iso_unique {i j : I} {n : J} (hi : e.f i = n) (hj : e.f j = n) :
    K.stupidTruncXIso e hi = K.stupidTruncXIso e hj := by
  have h : i = j := e.injective_f (hi.trans hj.symm)
  subst j
  rfl

theorem component_at (i : I) : component K e (e.f i) = K.stupidTruncXIso e rfl := by
  unfold component
  rw [dif_pos (show ∃ j, e.f j = e.f i from ⟨i,rfl⟩)]
  exact component_iso_unique K e _ _

/-- An actual chain isomorphism, with support supplied by proved zero objects. -/
public def iso : K.stupidTrunc e ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (component K e) (by
    intro i' j' _
    by_cases hi : ∃ i, e.f i = i'
    · obtain ⟨i,rfl⟩ := hi
      by_cases hj : ∃ j, e.f j = j'
      · obtain ⟨j,rfl⟩ := hj
        rw [component_at,component_at]
        change (((K.restriction e).extendXIso e rfl).hom ≫ 𝟙 _) ≫ K.d (e.f i) (e.f j) =
          ((K.restriction e).extend e).d (e.f i) (e.f j) ≫
            (((K.restriction e).extendXIso e rfl).hom ≫ 𝟙 _)
        rw [Category.comp_id, Category.comp_id]
        rw [HomologicalComplex.extend_d_eq _ _ rfl rfl]
        simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
        rfl
      · exact IsZero.eq_of_tgt (K.isZero_X_of_isStrictlySupported e j' (by simpa using hj)) _ _
    · exact IsZero.eq_of_src (K.isZero_stupidTrunc_X e i' (by simpa using hi)) _ _)
end LittleFinitistic.OrdinarySimulation.SupportedExtension

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFunctorExtension ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
namespace LittleFinitistic.FunctorExtension
universe u v u' v' w w'
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
variable {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [HasZeroObject D]
variable (F : C ⥤ D) [F.PreservesZeroMorphisms]
variable {I : Type w} {J : Type w'} {c : ComplexShape I} {c' : ComplexShape J}
variable (K : HomologicalComplex C c) (e : c.Embedding c') [e.IsRelIff]

omit [HasZeroObject D] [e.IsRelIff] in
/-- Mapping an extended complex retains its proved zero terms outside the embedded degrees. -/
theorem mappedSupport : ((F.mapHomologicalComplex c').obj (K.extend e)).IsStrictlySupported e where
  isZero j hj := F.map_isZero (K.isZero_extend_X e j hj)

/-- On the actual supported degrees, mapping and extension have the same original terms. -/
public def restrictionIso : ((F.mapHomologicalComplex c').obj (K.extend e)).restriction e ≅
    (F.mapHomologicalComplex c).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun i => F.mapIso (K.extendXIso e (i := i) rfl)) (by
    intro i j _
    change F.map (K.extendXIso e (i := i) rfl).hom ≫ F.map (K.d i j) =
      F.map ((K.extend e).d (e.f i) (e.f j)) ≫ F.map (K.extendXIso e (i := j) rfl).hom
    rw [← F.map_comp,← F.map_comp]
    congr 1
    rw [HomologicalComplex.extend_d_eq _ _ rfl rfl]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id])

/-- An actual chain isomorphism commuting a zero-preserving functor with extension by zero. -/
public def iso : (F.mapHomologicalComplex c').obj (K.extend e) ≅
    ((F.mapHomologicalComplex c).obj K).extend e := by
  letI := mappedSupport F K e
  exact (OrdinarySimulation.SupportedExtension.iso ((F.mapHomologicalComplex c').obj (K.extend e)) e).symm ≪≫
    (e.extendFunctor D).mapIso (restrictionIso F K e)
end LittleFinitistic.FunctorExtension

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorBimoduleResolution ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.TensorResolution
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)

public abbrev bimoduleTerm (n : ℕ) := RetainedBimodule k B (B ⊗[k] ChainAlgebra k l) (term k B l n)

public def bimoduleDifferential (n : ℕ) :=
  RetainedBimodule.map (k := k) (S := B) (A := B ⊗[k] ChainAlgebra k l) (differential k B l n) (differential_left k B l n)

theorem bimoduleDifferential_square (n : ℕ) :
    (bimoduleDifferential k B l (n+1)).comp (bimoduleDifferential k B l n) = 0 := by
  apply LinearMap.ext
  intro x
  exact congrArg (fun f => f x) (differential_square k B l n)

/-- The actual finite resolution retains the left B-action as a genuine tensor-algebra complex. -/
public def bimoduleComplex : CochainComplex (ModuleCat.{u} (B ⊗[k] (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ)) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of _ (bimoduleTerm k B l n))
    (fun n => ModuleCat.ofHom (bimoduleDifferential k B l n))
    (fun n => ModuleCat.hom_ext (bimoduleDifferential_square k B l n))

/-- The genuine bimodule resolution in exactly the source interval [-l,0]. -/
public def integerBimoduleComplex : CochainComplex (ModuleCat.{u} (B ⊗[k] (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ)) ℤ :=
  (bimoduleComplex k B l).extend (degreeEmbedding l)

public abbrev forgetBimodule : ModuleCat.{u} (B ⊗[k] (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ) ⥤
    ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ :=
  ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight (R := k) (A := B) (B := (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ)).toRingHom

public def forgetBimoduleTerm (n : ℕ) :
    (forgetBimodule k B l).obj (ModuleCat.of _ (bimoduleTerm k B l n)) ≅ termObject k B l n := by
  let e : (forgetBimodule k B l).obj (ModuleCat.of _ (bimoduleTerm k B l n)) ≃ₗ[(B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ]
      term k B l n :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        apply Subtype.ext
        change TensorIdeal.coefficient (1:B) * (x.val * r.unop) = x.val * r.unop
        rw [map_one,one_mul] }
  exact e.toModuleIso

/-- Forgetting the retained left action recovers the verified ordinary finite resolution. -/
public def forgetBimoduleComplex :
    ((forgetBimodule k B l).mapHomologicalComplex (.up ℕ)).obj (bimoduleComplex k B l) ≅ complex k B l :=
  HomologicalComplex.Hom.isoOfComponents (forgetBimoduleTerm k B l) (by
    intro n m h
    change n+1=m at h
    subst m
    change (forgetBimoduleTerm k B l n).hom ≫ (complex k B l).d n (n+1) =
      (forgetBimodule k B l).map ((bimoduleComplex k B l).d n (n+1)) ≫ (forgetBimoduleTerm k B l (n+1)).hom
    have h₁ : (complex k B l).d n (n+1) = ModuleCat.ofHom (differential k B l n) :=
      CochainComplex.of_d (termObject k B l) (fun n => ModuleCat.ofHom (differential k B l n)) n
    have h₂ : (bimoduleComplex k B l).d n (n+1) = ModuleCat.ofHom (bimoduleDifferential k B l n) :=
      CochainComplex.of_d (fun n => ModuleCat.of (B ⊗[k] (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ) (bimoduleTerm k B l n))
        (fun n => ModuleCat.ofHom (bimoduleDifferential k B l n)) n
    rw [h₁,h₂]
    rfl)

/-- Every integer term and differential agrees after forgetting the left action. -/
public def forgetIntegerBimoduleComplex :
    ((forgetBimodule k B l).mapHomologicalComplex (.up ℤ)).obj (integerBimoduleComplex k B l) ≅
      integerComplex k B l :=
  FunctorExtension.iso (forgetBimodule k B l) (bimoduleComplex k B l) (degreeEmbedding l) ≪≫
    ((degreeEmbedding l).extendFunctor _).mapIso (forgetBimoduleComplex k B l)
end LittleFinitistic.OrdinarySimulation.TensorResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleResolutionProjective ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.TensorResolution
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)

/-- The actual genuine bimodule resolution is right-projective in every integer degree. -/
public instance integerBimoduleRight_projective (n : ℤ) :
    Module.Projective (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ
      (ComplexTensor.rightTerm k (B ⊗[k] ChainAlgebra k l)
        (BimoduleComplexTensor.rightComplex k B (B ⊗[k] ChainAlgebra k l) (integerBimoduleComplex k B l)) n) := by
  let e := (HomologicalComplex.eval _ _ n).mapIso (forgetIntegerBimoduleComplex k B l)
  let : Projective ((((forgetBimodule k B l).mapHomologicalComplex (.up ℤ)).obj
      (integerBimoduleComplex k B l)).X n) := Projective.of_iso e.symm (integerTerm_projective k B l n)
  exact ModuleCat.projective_of_module_projective
    ((((forgetBimodule k B l).mapHomologicalComplex (.up ℤ)).obj (integerBimoduleComplex k B l)).X n)

theorem integerBimodule_lower (n : ℤ) (hn : n < -(l:ℤ)) : IsZero ((integerBimoduleComplex k B l).X n) := by
  apply (bimoduleComplex k B l).isZero_extend_X (degreeEmbedding l) n
  intro j hj
  simp only [degreeEmbedding_apply] at hj
  omega

theorem integerBimodule_upper (n : ℤ) (hn : 0 < n) : IsZero ((integerBimoduleComplex k B l).X n) := by
  have h := (integerTerm_upper k B l n hn).of_iso
    ((HomologicalComplex.eval _ _ n).mapIso (forgetIntegerBimoduleComplex k B l))
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hs := ModuleCat.isZero_iff_subsingleton.mp h
  exact hs
end LittleFinitistic.OrdinarySimulation.TensorResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleDerivedTensor ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleComplexTensor
universe u
variable (k S A : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} A)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} S)]
variable [∀ i, Module.Projective Aᵐᵒᵖ (ComplexTensor.rightTerm k A (rightComplex k S A Q) (p i))]

omit [HasDerivedCategory.{u+1} (ModuleCat.{u} A)] in
theorem total_inverts : (HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ)).IsInvertedBy
    (totalFunctor k S A Q p hp ⋙ DerivedCategory.Q) := by
  intro Z Z' f hf
  let : QuasiIso f := hf
  let := totalFunctor_quasiIso k S A Q p hp f
  exact (inferInstance : IsIso (DerivedCategory.Q.map ((totalFunctor k S A Q p hp).map f)))

/-- Localization of the actual tensor total, retaining the outside action. -/
public def derivedTotal : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} S) :=
  Localization.lift (totalFunctor k S A Q p hp ⋙ DerivedCategory.Q)
    (total_inverts k S A Q p hp) DerivedCategory.Q

public def derivedTotalComparison :
    DerivedCategory.Q ⋙ derivedTotal k S A Q p hp ≅ totalFunctor k S A Q p hp ⋙ DerivedCategory.Q :=
  Localization.fac (totalFunctor k S A Q p hp ⋙ DerivedCategory.Q)
    (total_inverts k S A Q p hp) DerivedCategory.Q
end LittleFinitistic.BimoduleComplexTensor
namespace LittleFinitistic.OrdinarySimulation.TensorResolution
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l))]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]

/-- The actual Q_T tensor lift with the source's left B-action retained. -/
public def derivedBimoduleTensor : DerivedCategory (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)) ⥤
    DerivedCategory (ModuleCat.{u} B) :=
  BimoduleComplexTensor.derivedTotal k B (B ⊗[k] ChainAlgebra k l) (integerBimoduleComplex k B l)
    (finiteDegrees l) (finiteDegrees_strictMono l)

public def derivedBimoduleTensorComparison :
    DerivedCategory.Q ⋙ derivedBimoduleTensor k B l ≅
      BimoduleComplexTensor.totalFunctor k B (B ⊗[k] ChainAlgebra k l) (integerBimoduleComplex k B l)
        (finiteDegrees l) (finiteDegrees_strictMono l) ⋙ DerivedCategory.Q :=
  BimoduleComplexTensor.derivedTotalComparison k B (B ⊗[k] ChainAlgebra k l) (integerBimoduleComplex k B l)
    (finiteDegrees l) (finiteDegrees_strictMono l)
end LittleFinitistic.OrdinarySimulation.TensorResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleInputFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (M : ModuleCat.{u} (Enveloping k B))

public abbrev InputTensor (N : ModuleCat.{u} B) :=
  BimoduleBalancedTensor.Tensor k B M (BalancedTensor.ScalarLeftModule k B N)

public def inputModuleMap {N N' : ModuleCat.{u} B} (f : N ⟶ N') :
    InputTensor k B M N →ₗ[B] InputTensor k B M N' where
  __ := (@BalancedTensor.mapRightTo k B (BimoduleBalancedTensor.Input k B M)
    (BalancedTensor.ScalarLeftModule k B N) (BalancedTensor.ScalarLeftModule k B N')
    _ _ _ _ _ _ _ _ _ (BalancedTensor.scalarLeftTower k B N)
    _ _ _ (BalancedTensor.scalarLeftTower k B N') f.hom).toAddMonoidHom
  map_smul' b x := by
    induction x using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => rfl
    | ha x y hx hy => simp_all [smul_add]

/-- Tensor by one genuine bimodule, varying the left-module input and retaining the outside action. -/
public def inputFunctor : ModuleCat.{u} B ⥤ ModuleCat.{u} B where
  obj N := ModuleCat.of B (InputTensor k B M N)
  map f := ModuleCat.ofHom (inputModuleMap k B M f)
  map_id N := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => rfl
    | ha x y hx hy =>
      exact (map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => rfl
    | ha x y hx hy =>
      exact (map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

public instance inputFunctor_additive : (inputFunctor k B M).Additive where
  map_add {N N'} {f g} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using BalancedTensor.induction_on with
    | hz => exact (map_zero _).trans (map_zero _).symm
    | ht m n => exact (BalancedTensor.mk k B _ _ m).map_add _ _
    | ha x y hx hy =>
      exact (map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

public abbrev columnFunctor (P : BiComplex k B) (p : ℤ) :
    CochainComplex (ModuleCat.{u} B) ℤ ⥤ CochainComplex (ModuleCat.{u} B) ℤ :=
  (inputFunctor k B (P.X p)).mapHomologicalComplex (.up ℤ) ⋙ shiftFunctor _ (-p)

public instance columnFunctor_additive (P : BiComplex k B) (p : ℤ) :
    (columnFunctor k B P p).Additive := by unfold columnFunctor; infer_instance

end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleSingleTerms ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) (N : ModuleCat.{u} B)

public abbrev singleInput := (HomologicalComplex.single (ModuleCat.{u} B) (.up ℤ) 0).obj N

/-- The native degree-zero-module evaluation, retaining its original B action and differential. -/
public abbrev moduleEvaluation :=
  ((BimoduleBalancedTensor.functor k B (BalancedTensor.ScalarLeftModule k B N)).mapHomologicalComplex
    (.up ℤ)).obj P

public def singleTermIso (n a : ℤ) (h : a=n) :
    ModuleCat.of B (Term k B P (singleInput B N) a (n + -a)) ≅ (moduleEvaluation k B P N).X n :=
  (inputFunctor k B (P.X a)).mapIso
      (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 N (n + -a) (by omega)) ≪≫
    (BimoduleBalancedTensor.functor k B (BalancedTensor.ScalarLeftModule k B N)).mapIso (P.XIsoOfEq h)

theorem singleTerm_isZero (n a : ℤ) (h : a ≠ n) :
    IsZero (ModuleCat.of B (Term k B P (singleInput B N) a (n + -a))) :=
  (inputFunctor k B (P.X a)).map_isZero
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 N (n + -a) (by omega))

variable {k B}
/-- A finite product with only one possibly nonzero factor is that actual factor. -/
public def piSingleEquiv {l : ℕ} (V : Fin l → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module B (V i)]
    (i : Fin l) (hz : ∀ j, j ≠ i → Subsingleton (V j)) : (∀ j, V j) ≃ₗ[B] V i where
  toFun x := x i
  invFun x := Pi.single i x
  left_inv x := by
    funext j
    by_cases h : j=i
    · subst j; simp
    · let := hz j h
      exact Subsingleton.elim _ _
  right_inv x := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k B) {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

public def evaluationAtIndex (i : Fin l) :
    ModuleCat.of B (TotalTerm k B P p (singleInput B N) (p i)) ≅
      (moduleEvaluation k B P N).X (p i) :=
  (piSingleEquiv (fun j => Term k B P (singleInput B N) (p j) (p i + -(p j))) i
    (fun j h => ModuleCat.subsingleton_of_isZero
      (singleTerm_isZero k B P N (p i) (p j) (fun hji => h (hp.injective hji))))).toModuleIso ≪≫
    singleTermIso k B P N (p i) (p i) rfl

theorem totalSingle_isZero (n : ℤ) (hn : ∀ i, p i ≠ n) :
    IsZero (ModuleCat.of B (TotalTerm k B P p (singleInput B N) n)) := by
  let (i : Fin l) := ModuleCat.subsingleton_of_isZero (singleTerm_isZero k B P N n (p i) (hn i))
  exact ModuleCat.isZero_of_subsingleton _

/-- The finite total and the native module evaluation agree in every degree, provided every nonzero P-degree is included. -/
public def evaluationTermIso
    (hP : ∀ n, (∀ i, p i ≠ n) → IsZero (P.X n)) (n : ℤ) :
    ModuleCat.of B (TotalTerm k B P p (singleInput B N) n) ≅ (moduleEvaluation k B P N).X n := by
  classical
  by_cases h : ∃ i, p i=n
  · let i := h.choose
    have hi : p i=n := h.choose_spec
    exact eqToIso (congrArg (fun n => ModuleCat.of B (TotalTerm k B P p (singleInput B N) n)) hi.symm) ≪≫
      evaluationAtIndex k B P N p hp i ≪≫ (moduleEvaluation k B P N).XIsoOfEq hi
  · have hn : ∀ i, p i ≠ n := by simpa only [not_exists] using h
    exact (totalSingle_isZero k B P N p n hn).iso
      ((BimoduleBalancedTensor.functor k B (BalancedTensor.ScalarLeftModule k B N)).map_isZero (hP n hn))
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTotalTermMaps ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {P : BiComplex k B} {Z Z' Z'' : CochainComplex (ModuleCat.{u} B) ℤ}
variable {p p' p'' q q' q'' : ℤ}

public def termMap (f : P.X p ⟶ P.X p') (g : Z.X q ⟶ Z'.X q') :
    Term k B P Z p q →ₗ[B] Term k B P Z' p' q' where
  __ := (@BalancedTensor.bimap k B
    (ComplexTensor.rightTerm k B (right k B P) p)
    (ComplexTensor.rightTerm k B (right k B P) p')
    (ComplexTensor.leftTerm k B Z q) (ComplexTensor.leftTerm k B Z' q') _ _ _
    _ _ _ (BalancedTensor.scalarLeftTower k Bᵐᵒᵖ ((right k B P).X p))
    _ _ _ (BalancedTensor.scalarLeftTower k Bᵐᵒᵖ ((right k B P).X p'))
    _ _ _ (BalancedTensor.scalarLeftTower k B (Z.X q))
    _ _ _ (BalancedTensor.scalarLeftTower k B (Z'.X q'))
    ((forgetRight k B).map f).hom g.hom).toAddMonoidHom
  map_smul' := bimap_smul f g

@[simp] theorem termMap_comp
    (f : P.X p ⟶ P.X p') (f' : P.X p' ⟶ P.X p'')
    (g : Z.X q ⟶ Z'.X q') (g' : Z'.X q' ⟶ Z''.X q'') :
    (termMap f' g').comp (termMap f g) = termMap (f ≫ f') (g ≫ g') := by
  apply LinearMap.ext
  intro x
  induction x using BalancedTensor.induction_on with
  | hz => simp
  | ht m n => rfl
  | ha x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)


@[simp] theorem termMap_id : termMap (𝟙 (P.X p)) (𝟙 (Z.X q)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using BalancedTensor.induction_on with
  | hz => simp
  | ht m n => rfl
  | ha x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

/-- Right-degree transport keeps the actual balanced tensor and the full left action. -/
public def rightDegreeIso (P : BiComplex k B) (Z : CochainComplex (ModuleCat.{u} B) ℤ)
    (p q q' : ℤ) (h : q=q') :
    ModuleCat.of B (Term k B P Z p q) ≅ ModuleCat.of B (Term k B P Z p q') :=
  eqToIso (congrArg (fun q => ModuleCat.of B (Term k B P Z p q)) h)
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleInputNaturality ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

/-- The canonical maps in the two tensor variables commute, preserving the full outside action. -/
theorem input_tensor_square {M M' : ModuleCat.{u} (Enveloping k B)}
    {N N' : ModuleCat.{u} B} (f : M ⟶ M') (g : N ⟶ N') :
    (inputFunctor k B M).map g ≫
      (BimoduleBalancedTensor.functor k B (BalancedTensor.ScalarLeftModule k B N')).map f =
    (BimoduleBalancedTensor.functor k B (BalancedTensor.ScalarLeftModule k B N)).map f ≫
      (inputFunctor k B M').map g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using BalancedTensor.induction_on with
  | hz => exact (map_zero _).trans (map_zero _).symm
  | ht m n => rfl
  | ha x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

variable {P : BiComplex k B} {Z Z' : CochainComplex (ModuleCat.{u} B) ℤ}
variable {a b q r : ℤ}

theorem termMap_decompose (f : P.X a ⟶ P.X b) (g : Z.X q ⟶ Z'.X r) :
    ModuleCat.ofHom (termMap f g) =
      (inputFunctor k B (P.X a)).map g ≫
        (BimoduleBalancedTensor.functor k B (ComplexTensor.leftTerm k B Z' r)).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using BalancedTensor.induction_on with
  | hz => exact (map_zero _).trans (map_zero _).symm
  | ht m n => rfl
  | ha x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleTotalDifferential ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) (Z : CochainComplex (ModuleCat.{u} B) ℤ)

public def horizontalBetween (n m a b : ℤ) (h : n+1=m) (hab : a+1=b) :
    Term k B P Z a (n + -a) →ₗ[B] Term k B P Z b (m + -b) :=
  termMap (P.d a b) (eqToHom (congrArg Z.X (show n + -a = m + -b by omega)))

public def entryBetween (n m a b : ℤ) (h : n+1=m) :
    Term k B P Z a (n + -a) →ₗ[B] Term k B P Z b (m + -b) :=
  if hab : a+1=b then horizontalBetween k B P Z n m a b h hab else 0

variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

/-- The exact differential of the B-valued total, in arbitrary consecutive total degrees. -/
theorem total_d_apply (n m : ℤ) (h : n+1=m) (x : TotalTerm k B P p Z n) (j : Fin l) :
    ((total k B P p hp Z).d n m).hom x j =
      (show Term k B P Z (p j) (m + -(p j)) from
        ((ComplexTensor.column k B (right k B P) Z (p j)).d n m).hom (x j)) +
      ∑ i : Fin l, entryBetween k B P Z n m (p i) (p j) h (x i) := by
  subst m
  change ((ComplexTensor.finiteTotal k B (right k B P) Z p hp).d n (n+1)).hom x j = _
  simp only [ComplexTensor.finiteTotal, FiniteColumnComplex.total,
    FiniteColumnComplex.complex_d_hom]
  change (show Term k B P Z (p j) ((n+1) + -(p j)) from
      ((ComplexTensor.column k B (right k B P) Z (p j)).d n (n+1)).hom (x j)) +
    (show Term k B P Z (p j) ((n+1) + -(p j)) from
      ComplexTensor.matrix k B (right k B P) Z p n x j) = _
  erw [ComplexTensor.matrix_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold entryBetween ComplexTensor.entry
  split_ifs with h
  · rfl
  · rfl
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleSingleDifferential ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) (N : ModuleCat.{u} B)

/-- On the unique nonzero summands, the total differential becomes the original native tensor differential. -/
theorem single_horizontal (n m : ℤ) (h : n+1=m) :
    ModuleCat.ofHom (horizontalBetween k B P (singleInput B N) n m n m h h) ≫
      (singleTermIso k B P N m m rfl).hom =
    (singleTermIso k B P N n n rfl).hom ≫ (moduleEvaluation k B P N).d n m := by
  let φn := (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 N (n + -n) (by omega)).hom
  let φm := (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 N (m + -m) (by omega)).hom
  let e := eqToHom (congrArg (singleInput B N).X (show n + -n = m + -m by omega))
  have he : e ≫ φm = φn := by
    simp only [e,φn,φm,HomologicalComplex.singleObjXIsoOfEq,eqToIso.hom,eqToHom_trans]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using BalancedTensor.induction_on with
  | hz => simp
  | ht a b =>
    change BalancedTensor.mk k B (BimoduleBalancedTensor.Input k B (P.X m))
        (BalancedTensor.ScalarLeftModule k B N) ((P.d n m).hom a) (φm.hom (e.hom b)) =
      BalancedTensor.mk k B (BimoduleBalancedTensor.Input k B (P.X m))
        (BalancedTensor.ScalarLeftModule k B N) ((P.d n m).hom a) (φn.hom b)
    exact congrArg (fun t => BalancedTensor.mk k B (BimoduleBalancedTensor.Input k B (P.X m))
      (BalancedTensor.ScalarLeftModule k B N) ((P.d n m).hom a) t)
      (congrArg (fun f => f.hom b) he)
  | ha x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

theorem single_total_d (i j : Fin l) (h : p i+1=p j)
    (x : TotalTerm k B P p (singleInput B N) (p i)) :
    ((total k B P p hp (singleInput B N)).d (p i) (p j)).hom x j =
      horizontalBetween k B P (singleInput B N) (p i) (p j) (p i) (p j) h h (x i) := by
  rw [total_d_apply k B P (singleInput B N) p hp (p i) (p j) h]
  have hv : ((ComplexTensor.column k B (right k B P) (singleInput B N) (p j)).d (p i) (p j)).hom (x j) = 0 := by
    rw [ComplexTensor.column_d]
    simp only [singleInput,HomologicalComplex.single_obj_d,ComplexTensor.map_zero_right,
       smul_zero]
    rfl
  erw [hv,zero_add]
  classical
  rw [Finset.sum_eq_single i]
  · simp only [entryBetween,dif_pos h]
  · intro t _ ht
    let := ModuleCat.subsingleton_of_isZero
      (singleTerm_isZero k B P N (p i) (p t) (fun he => ht (hp.injective he)))
    have hx : x t=0 := Subsingleton.elim _ _
    rw [hx,map_zero]
  · simp

/-- The degreewise comparison intertwines the full native differential at every pair of included consecutive degrees. -/
theorem evaluationAtIndex_comm (i j : Fin l) (h : p i+1=p j) :
    (evaluationAtIndex k B P N p hp i).hom ≫ (moduleEvaluation k B P N).d (p i) (p j) =
      (total k B P p hp (singleInput B N)).d (p i) (p j) ≫
        (evaluationAtIndex k B P N p hp j).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((moduleEvaluation k B P N).d (p i) (p j)).hom
      ((singleTermIso k B P N (p i) (p i) rfl).hom.hom (x i)) =
    (singleTermIso k B P N (p j) (p j) rfl).hom.hom
      (((total k B P p hp (singleInput B N)).d (p i) (p j)).hom x j)
  rw [single_total_d k B P N p hp i j h]
  exact (congrArg (fun f => f.hom (x i)) (single_horizontal k B P N (p i) (p j) h)).symm
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleDerivedFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable [∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) (p i))]

/-- Every quasi-isomorphism becomes invertible after applying the actual B-valued total. -/
theorem inverts : (HomologicalComplex.quasiIso (ModuleCat.{u} B) (.up ℤ)).IsInvertedBy
    (functor k B P p hp ⋙ DerivedCategory.Q) := by
  intro Z Z' f hf
  let : QuasiIso f := hf
  let := totalMap_quasiIso k B P p hp f
  exact (inferInstance : IsIso (DerivedCategory.Q.map (totalMap k B P p hp f)))

/-- The actual fixed bimodule tensor total descends to the native derived category of B-modules. -/
public def derived : DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} B) :=
  Localization.lift (functor k B P p hp ⋙ DerivedCategory.Q)
    (inverts k B P p hp) DerivedCategory.Q

/-- This derived endofunctor is computed by the signed tensor total on every input complex. -/
public def derivedComparison : DerivedCategory.Q ⋙ derived k B P p hp ≅
    functor k B P p hp ⋙ DerivedCategory.Q :=
  Localization.fac (functor k B P p hp ⋙ DerivedCategory.Q)
    (inverts k B P p hp) DerivedCategory.Q

public instance derived_additive : (derived k B P p hp).Additive := by
  rw [Localization.functor_additive_iff DerivedCategory.Qh
    (HomotopyCategory.subcategoryAcyclic (ModuleCat.{u} B)).trW]
  let e : HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ) ⋙
      (DerivedCategory.Qh ⋙ derived k B P p hp) ≅
      functor k B P p hp ⋙ DerivedCategory.Q :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (ModuleCat.{u} B)) _ ≪≫
        derivedComparison k B P p hp
  let := Functor.additive_of_iso e.symm
  exact Functor.additive_of_full_essSurj_comp
    (HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)) _
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleSingleEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) (N : ModuleCat.{u} B)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
variable (hP : ∀ n, (∀ i, p i ≠ n) → IsZero (P.X n))

theorem evaluationAtIndex_transport (i j : Fin l) (h : i=j) :
    eqToIso (congrArg (fun n => ModuleCat.of B (TotalTerm k B P p (singleInput B N) n))
      (congrArg p h).symm) ≪≫ evaluationAtIndex k B P N p hp i ≪≫
      (moduleEvaluation k B P N).XIsoOfEq (congrArg p h) = evaluationAtIndex k B P N p hp j := by
  subst j
  simp [HomologicalComplex.XIsoOfEq]

theorem evaluationTermIso_at (i : Fin l) :
    evaluationTermIso k B P N p hp hP (p i) = evaluationAtIndex k B P N p hp i := by
  classical
  unfold evaluationTermIso
  split_ifs with h
  · have hi : h.choose=i := hp.injective h.choose_spec
    exact evaluationAtIndex_transport k B P N p hp h.choose i hi
  · exact False.elim (h ⟨i,rfl⟩)

/-- The ordinary signed total on an input module in degree zero is the exact native P tensor_B N complex. -/
public def singleEvaluationIso : total k B P p hp (singleInput B N) ≅ moduleEvaluation k B P N :=
  HomologicalComplex.Hom.isoOfComponents (evaluationTermIso k B P N p hp hP) (by
    intro n m h
    classical
    by_cases hn : ∃ i, p i=n
    · obtain ⟨i,rfl⟩ := hn
      by_cases hm : ∃ j, p j=m
      · obtain ⟨j,rfl⟩ := hm
        rw [evaluationTermIso_at,evaluationTermIso_at]
        exact evaluationAtIndex_comm k B P N p hp i j h
      · exact ((BimoduleBalancedTensor.functor k B (BalancedTensor.ScalarLeftModule k B N)).map_isZero
          (hP m (by simpa only [not_exists] using hm))).eq_of_tgt _ _
    · exact (totalSingle_isZero k B P N p n (by simpa only [not_exists] using hn)).eq_of_src _ _)

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable [∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) (p i))]

/-- Evaluation of the actual derived endofunctor on a degree-zero module is the native tensor complex in D(B-Mod). -/
public def derivedSingleEvaluation :
    (derived k B P p hp).obj (DerivedCategory.Q.obj (singleInput B N)) ≅
      DerivedCategory.Q.obj (moduleEvaluation k B P N) :=
  (derivedComparison k B P p hp).app (singleInput B N) ≪≫
    DerivedCategory.Q.mapIso (singleEvaluationIso k B P N p hp hP)
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.InducedRectification ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.InducedRectification
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)

/-- The actual three-column induced bimodule complex of Section 4. -/
public def total : BiComplex k B :=
  RectificationTotal.total (p s D₀ D₁ D₂ f g) (q s D₀ D₁ D₂ f g)
    (nullHomotopy s D₀ D₁ D₂ f g H)

/-- Its right-module restriction, retaining the original bimodule construction. -/
public def rightTotal : RightComplex B :=
  ((forgetRight k B).mapHomologicalComplex (.up ℤ)).obj (total s D₀ D₁ D₂ f g H)

theorem total_bounded (lo hi : ℤ)
    (h₀ : ∀ n, n < lo ∨ hi < n → IsZero (D₀.X n))
    (h₁ : ∀ n, n < lo ∨ hi < n → IsZero (D₁.X n))
    (h₂ : ∀ n, n < lo ∨ hi < n → IsZero (D₂.X n)) :
    ∀ n, n < lo-2 ∨ hi < n → IsZero ((total s D₀ D₁ D₂ f g H).X n) := by
  have hc := columns_bounded s D₀ D₁ D₂ f g lo hi h₀ h₁ h₂
  exact RectificationTotal.total_bounded _ _ _ lo hi
    (fun n hn => (hc n hn).1) (fun n hn => (hc n hn).2.1)
    (fun n hn => (hc n hn).2.2)

/-- Termwise projectivity holds for the actual right restriction of the total. -/
theorem rightTotal_projective
    (h₀ : ∀ n, Module.Projective Bᵐᵒᵖ (D₀.X n))
    (h₁ : ∀ n, Module.Projective Bᵐᵒᵖ (D₁.X n))
    (h₂ : ∀ n, Module.Projective Bᵐᵒᵖ (D₂.X n)) :
    ∀ n, Projective ((rightTotal s D₀ D₁ D₂ f g H).X n) := by
  have hc := columns_right_projective s D₀ D₁ D₂ f g h₀ h₁ h₂
  exact RectificationTotal.total_projective_after _ _ _ (forgetRight k B)
    (fun n => (hc n).1) (fun n => (hc n).2.1) (fun n => (hc n).2.2)

/-- The entire zero column has its original chain inclusion. -/
public def inclusion : L0Prime s D₀ D₁ D₂ f g ⟶ total s D₀ D₁ D₂ f g H :=
  RectificationTotal.inclusion _ _ _

/-- The prescribed first boundary becomes null-homotopic in the actual total. -/
public def boundaryHomotopy : Homotopy
    (p s D₀ D₁ D₂ f g ≫ inclusion s D₀ D₁ D₂ f g H) 0 :=
  RectificationTotal.boundaryHomotopy _ _ _
end LittleFinitistic.InducedRectification

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleDerivedInterval ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u

/-- A finite interval of actual right-complex degrees, including both endpoints. -/
public def intervalDegrees (lo hi : ℤ) (i : Fin ((hi-lo).toNat+1)) : ℤ := lo + i.val

theorem intervalDegrees_strictMono (lo hi : ℤ) : StrictMono (intervalDegrees lo hi) := by
  intro i j hij
  change lo + (i.val : ℤ) < lo + (j.val : ℤ)
  change i.val < j.val at hij
  omega

/-- Every degree in the support interval really occurs in the finite total. -/
theorem intervalDegrees_covers (lo hi n : ℤ) (hn : lo ≤ n ∧ n ≤ hi) :
    ∃ i, intervalDegrees lo hi i = n := by
  refine ⟨⟨(n-lo).toNat,by omega⟩,?_⟩
  dsimp [intervalDegrees]
  omega

variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable (P : BiComplex k B)
variable [∀ n, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) n)]

/-- The native B-valued derived tensor total on a chosen support interval. -/
public abbrev derivedInterval (lo hi : ℤ) :=
  derived k B P (intervalDegrees lo hi) (intervalDegrees_strictMono lo hi)

omit [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
  [∀ n, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) n)] in
/-- Boundedness ensures this finite total contains every nonzero right degree. -/
theorem outside_interval_isZero (lo hi : ℤ)
    (hP : ∀ n, n < lo ∨ hi < n → IsZero (P.X n)) (n : ℤ)
    (hn : ∀ i, intervalDegrees lo hi i ≠ n) : IsZero (P.X n) := by
  apply hP n
  by_contra h
  have hbounds : lo ≤ n ∧ n ≤ hi := by omega
  obtain ⟨i,hi⟩ := intervalDegrees_covers lo hi n hbounds
  exact hn i hi
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.InducedDerivedFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)
variable (h₀ : ∀ n, Module.Projective Bᵐᵒᵖ (D₀.X n))
variable (h₁ : ∀ n, Module.Projective Bᵐᵒᵖ (D₁.X n))
variable (h₂ : ∀ n, Module.Projective Bᵐᵒᵖ (D₂.X n))

include h₀ h₁ h₂ in
/-- The fixed native rectification supplies the precise projectivity required by the frozen total theorem. -/
theorem induced_term_projective (n : ℤ) : Module.Projective Bᵐᵒᵖ
    (ComplexTensor.rightTerm k B (right k B
      (InducedRectification.total s D₀ D₁ D₂ f g H)) n) := by
  let := InducedRectification.rightTotal_projective s D₀ D₁ D₂ f g H h₀ h₁ h₂ n
  exact inferInstanceAs (Module.Projective Bᵐᵒᵖ
    ((InducedRectification.rightTotal s D₀ D₁ D₂ f g H).X n))

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]

/-- Native P is fixed before the arbitrary derived input is supplied. -/
public def inducedDerived (lo hi : ℤ) :
    DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} B) := by
  letI : ∀ n, Module.Projective Bᵐᵒᵖ
      (ComplexTensor.rightTerm k B (right k B (InducedRectification.total s D₀ D₁ D₂ f g H)) n) :=
    fun n => induced_term_projective s D₀ D₁ D₂ f g H h₀ h₁ h₂ n
  exact derivedInterval k B (InducedRectification.total s D₀ D₁ D₂ f g H) (lo-2) hi

omit [HasDerivedCategory.{u+1} (ModuleCat.{u} B)] in
/-- The selected interval contains the complete actual native P whenever the source complexes have these bounds. -/
theorem induced_complete (lo hi : ℤ)
    (b₀ : ∀ n, n < lo ∨ hi < n → IsZero (D₀.X n))
    (b₁ : ∀ n, n < lo ∨ hi < n → IsZero (D₁.X n))
    (b₂ : ∀ n, n < lo ∨ hi < n → IsZero (D₂.X n))
    (n : ℤ) (hn : ∀ i, intervalDegrees (lo-2) hi i ≠ n) :
    IsZero ((InducedRectification.total s D₀ D₁ D₂ f g H).X n) :=
  outside_interval_isZero k B _ (lo-2) hi
    (InducedRectification.total_bounded s D₀ D₁ D₂ f g H lo hi b₀ b₁ b₂) n hn
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BoundedBimoduleDerived ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

/-- Exactly the bounded-right-projective data needed to compute tensor on every complex. -/
public structure BoundedProjective (P : BiComplex k B) where
  lower : ℤ
  upper : ℤ
  bounded : ∀ n, n < lower ∨ upper < n → IsZero (P.X n)
  projective : ∀ n, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) n)

namespace BoundedProjective
variable {k B} {P : BiComplex k B} (data : BoundedProjective k B P)

public abbrev degrees := intervalDegrees data.lower data.upper

theorem complete (n : ℤ) (hn : ∀ i, data.degrees i ≠ n) : IsZero (P.X n) :=
  outside_interval_isZero k B P data.lower data.upper data.bounded n hn

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]

/-- The native derived tensor endofunctor of this one fixed bounded projective bimodule complex. -/
public def derived : DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} B) := by
  letI : ∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) (data.degrees i)) :=
    fun i => data.projective (data.degrees i)
  exact BimoduleTotal.derived k B P data.degrees (intervalDegrees_strictMono data.lower data.upper)

public instance additive : data.derived.Additive := by
  let : ∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) (data.degrees i)) :=
    fun i => data.projective (data.degrees i)
  exact BimoduleTotal.derived_additive k B P data.degrees (intervalDegrees_strictMono data.lower data.upper)

public def comparison : DerivedCategory.Q ⋙ data.derived ≅
    BimoduleTotal.functor k B P data.degrees (intervalDegrees_strictMono data.lower data.upper) ⋙ DerivedCategory.Q := by
  letI : ∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) (data.degrees i)) :=
    fun i => data.projective (data.degrees i)
  exact derivedComparison k B P data.degrees (intervalDegrees_strictMono data.lower data.upper)

/-- Agreement with the canonical native degree-zero evaluation, including its full B action. -/
public def singleEvaluation (N : ModuleCat.{u} B) :
    data.derived.obj (DerivedCategory.Q.obj (singleInput B N)) ≅
      DerivedCategory.Q.obj (moduleEvaluation k B P N) := by
  letI : ∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) (data.degrees i)) :=
    fun i => data.projective (data.degrees i)
  exact derivedSingleEvaluation k B P N data.degrees
    (intervalDegrees_strictMono data.lower data.upper) data.complete
end BoundedProjective
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleDerivedPresentation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace LittleFinitistic.BimoduleTotalPresentation

section
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable [∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (BimoduleTotal.right k B P) (p i))]

/-- The coefficient presentations have exactly the same right module structure. -/
public instance ordinaryProjective : ∀ i, Module.Projective Bᵐᵒᵖ
    (ComplexTensor.rightTerm k B (BimoduleComplexTensor.rightComplex k B B P) (p i)) :=
  fun i => inferInstanceAs (Module.Projective Bᵐᵒᵖ
    (ComplexTensor.rightTerm k B (BimoduleTotal.right k B P) (p i)))

/-- The already proved chain comparison descends through the actual localization. -/
public def derivedIso : BimoduleComplexTensor.derivedTotal k B B P p hp ≅
    BimoduleTotal.derived k B P p hp :=
  (Localization.fullyFaithfulWhiskeringLeft (DerivedCategory.Q (C := ModuleCat.{u} B))
    (HomologicalComplex.quasiIso (ModuleCat.{u} B) (.up ℤ))
    (DerivedCategory (ModuleCat.{u} B))).preimageIso
      (BimoduleComplexTensor.derivedTotalComparison k B B P p hp ≪≫
        Functor.isoWhiskerRight (totalFunctorIso k B P p hp) DerivedCategory.Q ≪≫
          (BimoduleTotal.derivedComparison k B P p hp).symm)

/-- Exact compatibility with the two localization comparison maps. -/
theorem derivedIso_comparison :
    whiskerLeft DerivedCategory.Q (derivedIso k B P p hp).hom ≫
      (BimoduleTotal.derivedComparison k B P p hp).hom =
    (BimoduleComplexTensor.derivedTotalComparison k B B P p hp).hom ≫
      whiskerRight (totalFunctorIso k B P p hp).hom DerivedCategory.Q := by
  have h := (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q (C := ModuleCat.{u} B))
    (HomologicalComplex.quasiIso (ModuleCat.{u} B) (.up ℤ))
    (DerivedCategory (ModuleCat.{u} B))).map_preimage
      ((BimoduleComplexTensor.derivedTotalComparison k B B P p hp ≪≫
        Functor.isoWhiskerRight (totalFunctorIso k B P p hp) DerivedCategory.Q ≪≫
          (BimoduleTotal.derivedComparison k B P p hp).symm).hom)
  change whiskerLeft DerivedCategory.Q (derivedIso k B P p hp).hom = _ at h
  rw [h]
  simp
end

open CategoryTheory ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B)

/-- Transport only the finite indexing type; every degree and both signed maps are unchanged. -/
public def enumerationIso {l l' : ℕ} (p : Fin l → ℤ) (q : Fin l' → ℤ)
    (hp : StrictMono p) (hq : StrictMono q) (hl : l = l')
    (he : ∀ i, p i = q (Fin.cast hl i)) :
    BimoduleTotal.functor k B P p hp ≅ BimoduleTotal.functor k B P q hq := by
  subst l'
  have h : p = q := by funext i; exact he i
  subst q
  exact Iso.refl _

/-- Exact comparison of the ordinary resolution's finite list with the native interval. -/
public def nonpositiveTotalFunctorIso (length : ℕ) :
    BimoduleComplexTensor.totalFunctor k B B P
      (OrdinarySimulation.TensorResolution.finiteDegrees length)
      (OrdinarySimulation.TensorResolution.finiteDegrees_strictMono length) ≅
    BimoduleTotal.functor k B P (BimoduleTotal.intervalDegrees (-(length : ℤ)) 0)
      (BimoduleTotal.intervalDegrees_strictMono (-(length : ℤ)) 0) :=
  totalFunctorIso k B P _ _ ≪≫ enumerationIso k B P _ _ _ _ (by omega) (by intro i; rfl)

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable (data : BimoduleTotal.BoundedProjective k B P)

/-- The comparison for exactly the same bounded Q and its chosen interval. -/
public def boundedDerivedIso :
    (letI : ∀ i, Module.Projective Bᵐᵒᵖ
        (ComplexTensor.rightTerm k B (BimoduleTotal.right k B P) (data.degrees i)) :=
      fun i => data.projective (data.degrees i)
     BimoduleComplexTensor.derivedTotal k B B P data.degrees
       (BimoduleTotal.intervalDegrees_strictMono data.lower data.upper)) ≅ data.derived := by
  letI : ∀ i, Module.Projective Bᵐᵒᵖ
      (ComplexTensor.rightTerm k B (BimoduleTotal.right k B P) (data.degrees i)) :=
    fun i => data.projective (data.degrees i)
  exact derivedIso k B P data.degrees _
end LittleFinitistic.BimoduleTotalPresentation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleBoundedPresentation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace LittleFinitistic.BimoduleTotalPresentation
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B)

public instance projectiveDegrees {l : ℕ} (p : Fin l → ℤ)
    [hproj : ∀ n, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (BimoduleTotal.right k B P) n)] :
    ∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (BimoduleTotal.right k B P) (p i)) :=
  fun i => hproj (p i)

variable (data : BimoduleTotal.BoundedProjective k B P) (length : ℕ)

/-- Any native bounded model with these endpoints uses exactly the ordinary finite degree list. -/
public def boundedNonpositiveTotalIso (hlo : data.lower = -(length : ℤ)) (hhi : data.upper = 0) :
    BimoduleComplexTensor.totalFunctor k B B P (OrdinarySimulation.TensorResolution.finiteDegrees length) (OrdinarySimulation.TensorResolution.finiteDegrees_strictMono length) ≅
      BimoduleTotal.functor k B P data.degrees
        (BimoduleTotal.intervalDegrees_strictMono data.lower data.upper) := by
  dsimp only [BimoduleTotal.BoundedProjective.degrees]
  rw [hlo, hhi]
  exact nonpositiveTotalFunctorIso k B P length

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable [hproj : ∀ n, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (BimoduleTotal.right k B P) n)]

/-- Generic bridge for a shifted P as well as Q_X. No augmentation or target module
is needed to compare two presentations of the very same bounded complex. -/
public def boundedNonpositiveDerivedIso (hlo : data.lower = -(length : ℤ)) (hhi : data.upper = 0) :
    BimoduleComplexTensor.derivedTotal k B B P (OrdinarySimulation.TensorResolution.finiteDegrees length) (OrdinarySimulation.TensorResolution.finiteDegrees_strictMono length) ≅ data.derived :=
  (Localization.fullyFaithfulWhiskeringLeft (DerivedCategory.Q (C := ModuleCat.{u} B))
    (HomologicalComplex.quasiIso (ModuleCat.{u} B) (.up ℤ))
    (DerivedCategory (ModuleCat.{u} B))).preimageIso
      (BimoduleComplexTensor.derivedTotalComparison k B B P (OrdinarySimulation.TensorResolution.finiteDegrees length) (OrdinarySimulation.TensorResolution.finiteDegrees_strictMono length) ≪≫
        isoWhiskerRight (boundedNonpositiveTotalIso k B P data length hlo hhi) DerivedCategory.Q ≪≫
          data.comparison.symm)

/-- Exact localization compatibility for the generic bounded model. -/
theorem boundedNonpositiveDerivedIso_comparison (hlo : data.lower = -(length : ℤ)) (hhi : data.upper = 0) :
    whiskerLeft DerivedCategory.Q (boundedNonpositiveDerivedIso k B P data length hlo hhi).hom ≫
      data.comparison.hom =
    (BimoduleComplexTensor.derivedTotalComparison k B B P (OrdinarySimulation.TensorResolution.finiteDegrees length) (OrdinarySimulation.TensorResolution.finiteDegrees_strictMono length)).hom ≫
      whiskerRight (boundedNonpositiveTotalIso k B P data length hlo hhi).hom DerivedCategory.Q := by
  have h := (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q (C := ModuleCat.{u} B))
    (HomologicalComplex.quasiIso (ModuleCat.{u} B) (.up ℤ))
    (DerivedCategory (ModuleCat.{u} B))).map_preimage
      ((BimoduleComplexTensor.derivedTotalComparison k B B P (OrdinarySimulation.TensorResolution.finiteDegrees length) (OrdinarySimulation.TensorResolution.finiteDegrees_strictMono length) ≪≫
        isoWhiskerRight (boundedNonpositiveTotalIso k B P data length hlo hhi) DerivedCategory.Q ≪≫
          data.comparison.symm).hom)
  change whiskerLeft DerivedCategory.Q
    (boundedNonpositiveDerivedIso k B P data length hlo hhi).hom = _ at h
  rw [h]
  simp

/-- A natural endofunctor comparison identifies every actual object-function iterate. -/
public def powerObjIso {C : Type*} [Category C] {F G : C ⥤ C} (e : F ≅ G) :
    (r : ℕ) → (Y : C) → (F.obj^[r]) Y ≅ (G.obj^[r]) Y
  | 0, Y => Iso.refl Y
  | r+1, Y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact e.app _ ≪≫ G.mapIso (powerObjIso e r Y)

/-- Direct iterate transport for any same-complex bounded model on [-length,0]. -/
public def boundedNonpositivePowerIso (hlo : data.lower = -(length : ℤ)) (hhi : data.upper = 0)
    (r : ℕ) (Y : DerivedCategory (ModuleCat.{u} B)) :
    ((BimoduleComplexTensor.derivedTotal k B B P (OrdinarySimulation.TensorResolution.finiteDegrees length) (OrdinarySimulation.TensorResolution.finiteDegrees_strictMono length)).obj^[r]) Y ≅
      (data.derived.obj^[r]) Y :=
  powerObjIso (boundedNonpositiveDerivedIso k B P data length hlo hhi) r Y
end LittleFinitistic.BimoduleTotalPresentation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryRightProjective ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.OrdinarySimulation
universe u v w

/-- The finite direct sum of actual projective terms is projective. -/
theorem finitePi_projective {R : Type u} [Ring R] {ι : Type v} [Fintype ι]
    (V : ι → Type w) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, Module.Projective R (V i)] : Module.Projective R (∀ i, V i) :=
  Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := V))

open CategoryTheory
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- The actual underlying right-B complex of the genuine dg bimodule. -/
public abbrev underlyingRightComplex (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) :
    CochainComplex (ModuleCat.{u} Bᵐᵒᵖ) ℤ :=
  ((ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight (R := k) (A := B) (B := Bᵐᵒᵖ)).toRingHom).mapHomologicalComplex (.up ℤ)).obj P

theorem ordinaryO_right_projective (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ)
    (a : ℤ) (l : ℕ)
    [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)] :
    Module.Projective Bᵐᵒᵖ (BimoduleO P a l) := by
  let V : Fin (l+1) → Type u := fun i => (underlyingRightComplex P).X (a+(i.val:ℤ))
  have : Module.Projective Bᵐᵒᵖ (∀ i, V i) := finitePi_projective V
  exact Module.Projective.of_equiv (show (∀ i, V i) ≃ₗ[Bᵐᵒᵖ] BimoduleO P a l from LinearEquiv.refl _ _)
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryShiftDerivedTensor ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (b : ℤ) (l : ℕ)
variable [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)]

public instance shifted_right_projective (n : ℤ) : Module.Projective Bᵐᵒᵖ
    (ComplexTensor.rightTerm k B (BimoduleComplexTensor.rightComplex k B B (P⟦b⟧)) n) :=
  inferInstanceAs (Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X (n+b)))

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]

/-- The native derived tensor functor computed by the source's actual bounded P[b]. -/
public def shiftedDerivedTensor : DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} B) :=
  BimoduleComplexTensor.derivedTotal k B B (P⟦b⟧)
    (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l)

public def shiftedDerivedTensorComparison : DerivedCategory.Q ⋙ shiftedDerivedTensor P b l ≅
    BimoduleComplexTensor.totalFunctor k B B (P⟦b⟧)
      (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l) ⋙ DerivedCategory.Q :=
  BimoduleComplexTensor.derivedTotalComparison k B B (P⟦b⟧)
    (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l)

omit [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)]
  [HasDerivedCategory.{u+1} (ModuleCat.{u} B)] in
theorem shifted_support (a : ℤ) (hb : a+(l:ℤ)=b)
    (hP : ∀ n : ℤ, n < a ∨ b < n → IsZero (P.X n)) (n : ℤ) (hn : n < -(l:ℤ) ∨ 0 < n) :
    IsZero ((P⟦b⟧).X n) := by
  change IsZero (P.X (n+b))
  apply hP
  omega
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleShiftedPresentation ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotalPresentation
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) (b : ℤ) (length : ℕ)
variable [∀ n, Module.Projective Bᵐᵒᵖ ((OrdinarySimulation.underlyingRightComplex P).X n)]

local instance : ∀ n, Module.Projective Bᵐᵒᵖ
    (ComplexTensor.rightTerm k B (BimoduleTotal.right k B (P⟦b⟧)) n) :=
  fun n => inferInstanceAs (Module.Projective Bᵐᵒᵖ
    ((OrdinarySimulation.underlyingRightComplex P).X (n+b)))

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable (data : BimoduleTotal.BoundedProjective k B (P⟦b⟧))

/-- The ordinary shifted-derived API agrees with any native model of the identical
shifted complex on [-length,0]. No shift-left tensor theorem is reproved or assumed. -/
public def shiftedDerivedIso (hlo : data.lower = -(length : ℤ)) (hhi : data.upper = 0) :
    OrdinarySimulation.shiftedDerivedTensor P b length ≅ data.derived :=
  boundedNonpositiveDerivedIso k B (P⟦b⟧) data length hlo hhi

/-- The same comparison on every actual shifted-derived iterate. -/
public def shiftedPowerIso (hlo : data.lower = -(length : ℤ)) (hhi : data.upper = 0)
    (r : ℕ) (Y : DerivedCategory (ModuleCat.{u} B)) :
    ((OrdinarySimulation.shiftedDerivedTensor P b length).obj^[r]) Y ≅
      (data.derived.obj^[r]) Y :=
  powerObjIso (shiftedDerivedIso P b length data hlo hhi) r Y
end LittleFinitistic.BimoduleTotalPresentation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBlockBimodule ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k L R O T : Type u} [Field k] [Ring L] [Ring R]
  [AddCommGroup O] [AddCommGroup T]

/-- The off-diagonal ordinary bimodule O ⊕ T over L × R. -/
public def OffDiagonal (O T : Type u) := O × T
namespace OffDiagonal
public instance : AddCommGroup (OffDiagonal O T) := inferInstanceAs (AddCommGroup (O × T))
public instance [Module k O] [Module k T] : Module k (OffDiagonal O T) :=
  inferInstanceAs (Module k (O × T))

public instance leftModule [Module R O] [Module L T] : Module (L × R) (OffDiagonal O T) := by
  let : Module (L × R) O := Module.compHom O (RingHom.snd L R)
  let : Module (L × R) T := Module.compHom T (RingHom.fst L R)
  exact inferInstanceAs (Module (L × R) (O × T))

public instance rightModule [Module Lᵐᵒᵖ O] [Module Rᵐᵒᵖ T] :
    Module (L × R)ᵐᵒᵖ (OffDiagonal O T) := by
  let : Module (L × R)ᵐᵒᵖ O := Module.compHom O (RingHom.fst L R).op
  let : Module (L × R)ᵐᵒᵖ T := Module.compHom T (RingHom.snd L R).op
  exact inferInstanceAs (Module (L × R)ᵐᵒᵖ (O × T))

public instance commuteActions [Module R O] [Module L T] [Module Lᵐᵒᵖ O] [Module Rᵐᵒᵖ T]
    [SMulCommClass R Lᵐᵒᵖ O] [SMulCommClass L Rᵐᵒᵖ T] :
    SMulCommClass (L × R) (L × R)ᵐᵒᵖ (OffDiagonal O T) where
  smul_comm x y z := by
    apply Prod.ext
    · change x.2 • (MulOpposite.op y.unop.1 • z.1) = MulOpposite.op y.unop.1 • (x.2 • z.1)
      exact smul_comm _ _ _
    · change x.1 • (MulOpposite.op y.unop.2 • z.2) = MulOpposite.op y.unop.2 • (x.1 • z.2)
      exact smul_comm _ _ _

public instance towerLeft [Algebra k L] [Algebra k R] [Module k O] [Module k T]
    [Module R O] [Module L T] [IsScalarTower k R O] [IsScalarTower k L T] :
    IsScalarTower k (L × R) (OffDiagonal O T) where
  smul_assoc c x z := Prod.ext (smul_assoc c x.2 z.1) (smul_assoc c x.1 z.2)

public instance towerRight [Algebra k L] [Algebra k R] [Module k O] [Module k T]
    [Module Lᵐᵒᵖ O] [Module Rᵐᵒᵖ T] [IsScalarTower k Lᵐᵒᵖ O] [IsScalarTower k Rᵐᵒᵖ T] :
    IsScalarTower k (L × R)ᵐᵒᵖ (OffDiagonal O T) where
  smul_assoc c x z := Prod.ext (smul_assoc c (MulOpposite.op x.unop.1) z.1)
    (smul_assoc c (MulOpposite.op x.unop.2) z.2)

public instance finiteDimensional [Module k O] [Module k T]
    [FiniteDimensional k O] [FiniteDimensional k T] : FiniteDimensional k (OffDiagonal O T) :=
  inferInstanceAs (FiniteDimensional k (O × T))

/-- The first left block selects precisely T. -/
theorem first_left [Module R O] [Module L T] (x : OffDiagonal O T) :
    ((1,0) : L × R) • x = (0,x.2) := by
  apply Prod.ext
  · exact zero_smul _ _
  · exact one_smul _ _

/-- The first right block selects precisely O. -/
theorem first_right [Module Lᵐᵒᵖ O] [Module Rᵐᵒᵖ T] (x : OffDiagonal O T) :
    MulOpposite.op ((1,0) : L × R) • x = (x.1,0) := by
  apply Prod.ext
  · exact one_smul _ _
  · exact zero_smul _ _
end OffDiagonal

open CategoryTheory
open scoped TensorProduct
variable {B : Type u} [Ring B] [Algebra k B]

/-- The actual ordinary Section 5 bimodule X over D=B×(B tensor C). -/
public abbrev BimoduleX (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ) :=
  OffDiagonal (BimoduleO P a l) (TerminalTensor B)

theorem ordinary_bimodule (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ)
    (a : ℤ) (l : ℕ) :
    SMulCommClass (AlgebraD k l B) (AlgebraD k l B)ᵐᵒᵖ (BimoduleX P a l) := inferInstance

theorem ordinary_finite (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ)
    (a : ℤ) (l : ℕ) [FiniteDimensional k B]
    [∀ n, FiniteDimensional k ((underlyingComplex (k := k) P).X n)] :
    FiniteDimensional k (BimoduleX P a l) := inferInstance
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBlockModules ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.BlockModule
universe u
/-- A module supported on the first factor of the actual product algebra. -/
public def First (_k _L _R Z : Type u) := Z
/-- A module supported on the second factor of the actual product algebra. -/
public def Second (_k _L _R Z : Type u) := Z
variable (k L R Z : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]
  [AddCommGroup Z] [Module k Z]
namespace First
public instance : AddCommGroup (First k L R Z) := inferInstanceAs (AddCommGroup Z)
public instance : Module k (First k L R Z) := inferInstanceAs (Module k Z)
public instance [Module L Z] : Module (L × R) (First k L R Z) := Module.compHom Z (RingHom.fst L R)
public instance [Module L Z] [IsScalarTower k L Z] : IsScalarTower k (L × R) (First k L R Z) where
  smul_assoc c d z := smul_assoc c d.1 (show Z from z)
end First
namespace Second
public instance : AddCommGroup (Second k L R Z) := inferInstanceAs (AddCommGroup Z)
public instance : Module k (Second k L R Z) := inferInstanceAs (Module k Z)
public instance [Module R Z] : Module (L × R) (Second k L R Z) := Module.compHom Z (RingHom.snd L R)
public instance [Module R Z] [IsScalarTower k R Z] : IsScalarTower k (L × R) (Second k L R Z) where
  smul_assoc c d z := smul_assoc c d.2 (show Z from z)
end Second
end LittleFinitistic.BlockModule

end

end OAI
end

namespace OAI.Finitistic
noncomputable section
open scoped TensorProduct
open CategoryTheory
public def _milestoneProp_2 : Prop := ∀ (B : Type) [Ring B] [Algebra ℂ B] (P : CochainComplex (ModuleCat.{0} (OAI.LittleFinitistic.OrdinarySimulation.Enveloping ℂ B)) ℤ) (a : ℤ) (l : ℕ), SMulCommClass (OAI.LittleFinitistic.OrdinarySimulation.AlgebraD ℂ l B) (OAI.LittleFinitistic.OrdinarySimulation.AlgebraD ℂ l B)ᵐᵒᵖ (OAI.LittleFinitistic.OrdinarySimulation.BimoduleX P a l)
end
end OAI.Finitistic

namespace OMA.R_mo_438166_R2_H2_R1
def H1 : Prop := OAI.Finitistic._milestoneProp_2
def H2 : Prop := OAI.Finitistic._milestoneProp_1 → OAI.Finitistic._milestoneProp_2 → ∃ (K : Type) (_ : CommRing K) (A : Type) (_ : Ring A) (_ : Algebra K A), IsNoetherianRing K ∧ ringKrullDim K < ⊤ ∧ Module.Finite K A ∧ OMA.S_mo_438166.littleFinitisticDimension A = ⊤
theorem main : H1 → H2 → OMA.R_mo_438166_R2.H2 :=
  fun hk h hm1 => h hm1 hk
end OMA.R_mo_438166_R2_H2_R1
