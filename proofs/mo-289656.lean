import OMAStatements.S_mo_289656
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Proof of `mo-289656`

-- Statement: @deepqntm
-- Uses: #2579750
-- Credit: @laurilehtinen

Formalizes the argument of Cruz and Marczinzik (`arXiv:2404.02274`, Theorems 3.1 and 2.1)
together with Müller's theorem (left dominant dimension equals right dominant dimension for
finite-dimensional algebras) and Auslander–Reiten sequence existence/construction over a
universe-reduced copy `K₀ := (algebraMap K A).range : Subring A` (in `Type u`).
-/

namespace MO289656

section Duality

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656

universe u v

/-! ### Left/right `K₀`-linear duals -/

/-- `K₀`-linear dual of a left `A`-module, carrying the right `A`-action `(φ • a)(x) = φ(a • x)`. -/
def DualL (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M] : Type u :=
  M →ₗ[K₀] K₀

instance (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M] :
    FunLike (DualL K₀ A M) M K₀ :=
  inferInstanceAs (FunLike (M →ₗ[K₀] K₀) M K₀)

instance (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M] :
    LinearMapClass (DualL K₀ A M) K₀ M K₀ :=
  inferInstanceAs (LinearMapClass (M →ₗ[K₀] K₀) K₀ M K₀)

instance (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M] :
    AddCommGroup (DualL K₀ A M) :=
  inferInstanceAs (AddCommGroup (M →ₗ[K₀] K₀))

instance (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M] :
    Module K₀ (DualL K₀ A M) :=
  inferInstanceAs (Module K₀ (M →ₗ[K₀] K₀))

instance (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M] :
    Module Aᵐᵒᵖ (DualL K₀ A M) where
  smul a φ :=
    { toFun := fun m => φ (a.unop • m)
      map_add' := fun x y => by rw [smul_add, map_add]
      map_smul' := fun c m => by
        change φ (a.unop • (c • m)) = c • φ (a.unop • m)
        rw [smul_comm, map_smul] }
  one_smul φ := LinearMap.ext fun m => by change φ ((1 : A) • m) = φ m; rw [one_smul]
  mul_smul a b φ := LinearMap.ext fun m => by
    change φ ((b.unop * a.unop) • m) = φ (b.unop • (a.unop • m))
    rw [mul_smul]
  smul_zero _ := LinearMap.ext fun _ => rfl
  smul_add _ _ _ := LinearMap.ext fun _ => rfl
  add_smul a b φ := LinearMap.ext fun m => by
    change φ ((a.unop + b.unop) • m) = φ (a.unop • m) + φ (b.unop • m)
    rw [add_smul, map_add]
  zero_smul φ := LinearMap.ext fun m => by
    change φ ((0 : A) • m) = 0; rw [zero_smul, map_zero]

instance (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M] :
    IsScalarTower K₀ Aᵐᵒᵖ (DualL K₀ A M) where
  smul_assoc c a φ := LinearMap.ext fun m => by
    change φ ((c • a.unop) • m) = c • φ (a.unop • m)
    rw [smul_assoc, map_smul]

/-- `K₀`-linear dual of a right `A`-module (i.e. `Aᵐᵒᵖ`-module), carrying the left `A`-action `(a • φ)(x) = φ(op a • x)`. -/
def DualR (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N] : Type u :=
  N →ₗ[K₀] K₀

instance (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N] :
    FunLike (DualR K₀ A N) N K₀ :=
  inferInstanceAs (FunLike (N →ₗ[K₀] K₀) N K₀)

instance (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N] :
    LinearMapClass (DualR K₀ A N) K₀ N K₀ :=
  inferInstanceAs (LinearMapClass (N →ₗ[K₀] K₀) K₀ N K₀)

instance (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N] :
    AddCommGroup (DualR K₀ A N) :=
  inferInstanceAs (AddCommGroup (N →ₗ[K₀] K₀))

instance (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N] :
    Module K₀ (DualR K₀ A N) :=
  inferInstanceAs (Module K₀ (N →ₗ[K₀] K₀))

instance (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N] :
    Module A (DualR K₀ A N) where
  smul a φ :=
    { toFun := fun n => φ (MulOpposite.op a • n)
      map_add' := fun x y => by rw [smul_add, map_add]
      map_smul' := fun c n => by
        change φ (MulOpposite.op a • (c • n)) = c • φ (MulOpposite.op a • n)
        rw [smul_comm, map_smul] }
  one_smul φ := LinearMap.ext fun n => by change φ ((1 : Aᵐᵒᵖ) • n) = φ n; rw [one_smul]
  mul_smul a b φ := LinearMap.ext fun n => by
    change φ (MulOpposite.op (a * b) • n) = φ (MulOpposite.op b • (MulOpposite.op a • n))
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero _ := LinearMap.ext fun _ => rfl
  smul_add _ _ _ := LinearMap.ext fun _ => rfl
  add_smul a b φ := LinearMap.ext fun n => by
    change φ (MulOpposite.op (a + b) • n) = φ (MulOpposite.op a • n) + φ (MulOpposite.op b • n)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul φ := LinearMap.ext fun n => by
    change φ ((0 : Aᵐᵒᵖ) • n) = 0; rw [zero_smul, map_zero]

instance (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N] :
    IsScalarTower K₀ A (DualR K₀ A N) where
  smul_assoc c a φ := LinearMap.ext fun n => by
    change φ (MulOpposite.op (c • a) • n) = c • φ (MulOpposite.op a • n)
    rw [MulOpposite.op_smul, smul_assoc, map_smul]

/-- For a left `A`-module `M`, equip `M` with the restricted `K₀`-module structure. -/
def kModL (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] : Module K₀ M :=
  Module.compHom M (algebraMap K₀ A)

lemma kModL_tower (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] :
    @IsScalarTower K₀ A M _ _ (kModL K₀ A M).toSMul :=
  letI := kModL K₀ A M
  ⟨fun c a m => by
    change (c • a) • m = algebraMap K₀ A c • (a • m)
    rw [Algebra.smul_def, mul_smul]⟩

/-- For a right `A`-module `N`, equip `N` with the restricted `K₀`-module structure. -/
def kModR (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] : Module K₀ N :=
  Module.compHom N (algebraMap K₀ Aᵐᵒᵖ)

lemma kModR_tower (K₀ A : Type u) [Field K₀] [Ring A] [Algebra K₀ A]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] :
    @IsScalarTower K₀ Aᵐᵒᵖ N _ _ (kModR K₀ A N).toSMul :=
  letI := kModR K₀ A N
  ⟨fun c a n => by
    change (c • a) • n = algebraMap K₀ Aᵐᵒᵖ c • (a • n)
    rw [Algebra.smul_def, mul_smul]⟩

/-- Every `A`-linear map is `K₀`-linear for the restricted scalar actions. -/
def linToKL {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A]
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) :
    @LinearMap K₀ K₀ _ _ (RingHom.id K₀) M N _ _ (kModL K₀ A M) (kModL K₀ A N) :=
  letI := kModL K₀ A M
  letI := kModL K₀ A N
  { toFun := f
    map_add' := map_add f
    map_smul' := fun c m => f.map_smul (algebraMap K₀ A c) m }

/-- `K₀`-module finite iff `A`-module finite when `A` is finite-dimensional over `K₀`. -/
lemma finite_k_iff_finite_A {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A] [FiniteDimensional K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] :
    @Module.Finite K₀ M _ _ (kModL K₀ A M) ↔ Module.Finite A M := by
  letI := kModL K₀ A M
  haveI := kModL_tower K₀ A M
  constructor
  · intro h; exact Module.Finite.of_restrictScalars_finite K₀ A M
  · intro h; exact Module.Finite.trans A M

lemma finite_k_iff_finite_Aop {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A] [FiniteDimensional K₀ A]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] :
    @Module.Finite K₀ N _ _ (kModR K₀ A N) ↔ Module.Finite Aᵐᵒᵖ N := by
  letI := kModR K₀ A N
  haveI := kModR_tower K₀ A N
  constructor
  · intro h; exact Module.Finite.of_restrictScalars_finite K₀ Aᵐᵒᵖ N
  · intro h; exact Module.Finite.trans Aᵐᵒᵖ N

/-- Hom duality: `Hom_A(M, DualR N) ≃ₗ[K₀] Hom_{Aᵐᵒᵖ}(N, DualL M)`. -/
def homDualEquiv {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A]
    (M N : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M]
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N] :
    (M →ₗ[A] DualR K₀ A N) ≃ (N →ₗ[Aᵐᵒᵖ] DualL K₀ A M) where
  toFun f :=
    { toFun := fun n =>
        { toFun := fun m => f m n
          map_add' := fun x y => by rw [map_add]; rfl
          map_smul' := fun c m => by
            have h := f.map_smul (algebraMap K₀ A c) m
            have h1 : f (c • m) = c • f m := by
              rw [show c • m = algebraMap K₀ A c • m from (algebraMap_smul A c m).symm, h]
              exact LinearMap.ext fun n' => by
                change (f m) (MulOpposite.op (algebraMap K₀ A c) • n') = c • (f m) n'
                rw [show MulOpposite.op (algebraMap K₀ A c) = algebraMap K₀ Aᵐᵒᵖ c from rfl,
                    algebraMap_smul, map_smul]
            exact congrArg (fun φ : DualR K₀ A N => φ n) h1 }
      map_add' := fun x y => LinearMap.ext fun m => map_add (f m) x y
      map_smul' := fun a n => LinearMap.ext fun m => by
        change f m (MulOpposite.op a.unop • n) = (f (a.unop • m)) n
        rw [f.map_smul a.unop m]; rfl }
  invFun g :=
    { toFun := fun m =>
        { toFun := fun n => g n m
          map_add' := fun x y => by rw [map_add]; rfl
          map_smul' := fun c n => by
            have h := g.map_smul (algebraMap K₀ Aᵐᵒᵖ c) n
            have h1 : g (c • n) = c • g n := by
              rw [show c • n = algebraMap K₀ Aᵐᵒᵖ c • n from (algebraMap_smul Aᵐᵒᵖ c n).symm, h]
              exact LinearMap.ext fun m' => by
                change (g n) (algebraMap K₀ A c • m') = c • (g n) m'
                rw [algebraMap_smul, map_smul]
            exact congrArg (fun φ : DualL K₀ A M => φ m) h1 }
      map_add' := fun x y => LinearMap.ext fun n => map_add (g n) x y
      map_smul' := fun a m => LinearMap.ext fun n => by
        change g n (a • m) = (g (MulOpposite.op a • n)) m
        rw [g.map_smul (MulOpposite.op a) n]; rfl }
  left_inv _ := rfl
  right_inv _ := rfl

/-- `DualR` of `Aᵐᵒᵖ` as a left `A`-module represents `D`: `Hom_A(M, DualR Aᵐᵒᵖ) ≃ DualL M`. -/
def homDualRegEquiv {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M] :
    (M →ₗ[A] DualR K₀ A Aᵐᵒᵖ) ≃ DualL K₀ A M where
  toFun f :=
    { toFun := fun m => f m 1
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c m => by
        have h := f.map_smul (algebraMap K₀ A c) m
        have h1 : f (c • m) 1 = (algebraMap K₀ A c • f m) 1 := by
          rw [show c • m = algebraMap K₀ A c • m from (algebraMap_smul A c m).symm, h]
        change f (c • m) 1 = c • f m 1
        rw [h1]
        change f m (MulOpposite.op (algebraMap K₀ A c) • (1 : Aᵐᵒᵖ)) = c • f m 1
        rw [show MulOpposite.op (algebraMap K₀ A c) • (1 : Aᵐᵒᵖ) = c • (1 : Aᵐᵒᵖ) from by
          rw [← algebraMap_smul Aᵐᵒᵖ c (1 : Aᵐᵒᵖ)]; rfl, map_smul] }
  invFun ℓ :=
    { toFun := fun m =>
        { toFun := fun x => ℓ (x.unop • m)
          map_add' := fun x y => by change ℓ ((x.unop + y.unop) • m) = _; rw [add_smul, map_add]
          map_smul' := fun c x => by
            change ℓ ((c • x.unop) • m) = c • ℓ (x.unop • m)
            rw [smul_assoc, map_smul] }
      map_add' := fun x y => LinearMap.ext fun b => by
        change ℓ (b.unop • (x + y)) = ℓ (b.unop • x) + ℓ (b.unop • y)
        rw [smul_add, map_add]
      map_smul' := fun a m => LinearMap.ext fun b => by
        change ℓ (b.unop • (a • m)) = ℓ ((MulOpposite.op a * b).unop • m)
        rw [MulOpposite.unop_mul, MulOpposite.unop_op, mul_smul] }
  left_inv f := LinearMap.ext fun m => LinearMap.ext fun b => by
    change f (b.unop • m) 1 = f m b
    rw [f.map_smul b.unop m]
    change f m (MulOpposite.op b.unop • (1 : Aᵐᵒᵖ)) = f m b
    simp
  right_inv ℓ := LinearMap.ext fun m => by change ℓ ((1 : A) • m) = ℓ m; rw [one_smul]

/-- `DualR K₀ A Aᵐᵒᵖ` is an injective left `A`-module (in `ModuleCat.{u} A`). -/
lemma dualReg_injective {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A] :
    Module.Injective A (DualR K₀ A Aᵐᵒᵖ) where
  out X Y _ _ _ _ f hf g := by
    letI := kModL K₀ A X
    letI := kModL K₀ A Y
    haveI := kModL_tower K₀ A X
    haveI := kModL_tower K₀ A Y
    let ℓ : X →ₗ[K₀] K₀ := homDualRegEquiv X g
    let fk : X →ₗ[K₀] Y := linToKL f
    have hfk : Function.Injective fk := hf
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective fk (LinearMap.ker_eq_bot.mpr hfk)
    let μ : DualL K₀ A Y := ℓ.comp r
    refine ⟨(homDualRegEquiv Y).symm μ, fun x => LinearMap.ext fun b => ?_⟩
    change ℓ (r (b.unop • f x)) = g x b
    have h1 : b.unop • f x = f (b.unop • x) := (f.map_smul b.unop x).symm
    rw [h1, show r (f (b.unop • x)) = b.unop • x from LinearMap.congr_fun hr (b.unop • x)]
    have hback := LinearMap.congr_fun ((homDualRegEquiv X).left_inv g) x
    exact LinearMap.congr_fun hback b

/-- Dual of a left `A`-linear map is a right `A`-linear map. -/
def dualLMap {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A]
    {M N : Type u} [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M]
    [AddCommGroup N] [Module A N] [Module K₀ N] [IsScalarTower K₀ A N]
    (f : M →ₗ[A] N) : DualL K₀ A N →ₗ[Aᵐᵒᵖ] DualL K₀ A M where
  toFun φ :=
    { toFun := fun m => φ (f m)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c m => by
        change φ (f (c • m)) = c • φ (f m)
        rw [show c • m = algebraMap K₀ A c • m from (algebraMap_smul A c m).symm,
            f.map_smul, algebraMap_smul, map_smul] }
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' a φ := LinearMap.ext fun m => by
    change φ (a.unop • f m) = φ (f (a.unop • m))
    rw [f.map_smul]

/-- Dual of a right `A`-linear map is a left `A`-linear map. -/
def dualRMap {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A]
    {M N : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module K₀ M] [IsScalarTower K₀ Aᵐᵒᵖ M]
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N]
    (f : M →ₗ[Aᵐᵒᵖ] N) : DualR K₀ A N →ₗ[A] DualR K₀ A M where
  toFun φ :=
    { toFun := fun m => φ (f m)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c m => by
        change φ (f (c • m)) = c • φ (f m)
        rw [show c • m = algebraMap K₀ Aᵐᵒᵖ c • m from (algebraMap_smul Aᵐᵒᵖ c m).symm,
            f.map_smul, algebraMap_smul, map_smul] }
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' a φ := LinearMap.ext fun m => by
    change φ (MulOpposite.op a • f m) = φ (f (MulOpposite.op a • m))
    rw [f.map_smul]

/-- Double-dual evaluation `M ≃ₗ[A] DualR (DualL M)` for finite-dimensional left `A`-modules. -/
noncomputable def evalDualLEquiv {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M]
    [Module.Finite K₀ M] :
    M ≃ₗ[A] DualR K₀ A (DualL K₀ A M) :=
  let e : M ≃ₗ[K₀] (DualL K₀ A M →ₗ[K₀] K₀) := Module.evalEquiv K₀ M
  { toFun := fun m => e m
    invFun := fun ψ => e.symm ψ
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add'
    map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }

/-- Double-dual evaluation `N ≃ₗ[Aᵐᵒᵖ] DualL (DualR N)` for finite-dimensional right `A`-modules. -/
noncomputable def evalDualREquiv {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N]
    [Module.Finite K₀ N] :
    N ≃ₗ[Aᵐᵒᵖ] DualL K₀ A (DualR K₀ A N) :=
  let e : N ≃ₗ[K₀] (DualR K₀ A N →ₗ[K₀] K₀) := Module.evalEquiv K₀ N
  { toFun := fun n => e n
    invFun := fun ψ => e.symm ψ
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add'
    map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }

/-- Every finite-dimensional left `A`-module embeds into a finite power of `DualR K₀ A Aᵐᵒᵖ`. -/
lemma exists_embed_dualReg_pow {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A] [FiniteDimensional K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ (r : ℕ) (ι : M →ₗ[A] (Fin r → DualR K₀ A Aᵐᵒᵖ)), Function.Injective ι := by
  letI := kModL K₀ A M
  haveI := kModL_tower K₀ A M
  haveI : Module.Finite K₀ M := (finite_k_iff_finite_A (K₀ := K₀) M).mpr inferInstance
  haveI : Module.Finite K₀ (DualL K₀ A M) := inferInstanceAs (Module.Finite K₀ (M →ₗ[K₀] K₀))
  haveI : Module.Finite Aᵐᵒᵖ (DualL K₀ A M) := by
    have : Module.Finite K₀ (DualL K₀ A M) := inferInstance
    exact @Module.Finite.of_restrictScalars_finite K₀ Aᵐᵒᵖ (DualL K₀ A M) _ _ _ _ _ _ _ this
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ (DualL K₀ A M)
  let dp : DualR K₀ A (DualL K₀ A M) →ₗ[A] DualR K₀ A (Fin r → Aᵐᵒᵖ) := dualRMap p
  let iso : DualR K₀ A (Fin r → Aᵐᵒᵖ) ≃ₗ[A] (Fin r → DualR K₀ A Aᵐᵒᵖ) :=
    { toFun := fun φ j =>
        { toFun := fun x => φ (Pi.single j x)
          map_add' := fun x y => by rw [Pi.single_add, map_add]
          map_smul' := fun c x => by rw [Pi.single_smul, map_smul]; rfl }
      invFun := fun ψ =>
        { toFun := fun v => ∑ j : Fin r, ψ j (v j)
          map_add' := fun u v => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => map_add (ψ j) (u j) (v j)
          map_smul' := fun c v => by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ => map_smul (ψ j) c (v j) }
      left_inv := fun φ => LinearMap.ext fun v => by
        have hv : v = ∑ j : Fin r, Pi.single j (v j) := funext fun k => by
          rw [Finset.sum_apply, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        change ∑ j : Fin r, φ (Pi.single j (v j)) = φ v
        conv_rhs => rw [hv, map_sum]
      right_inv := fun ψ => funext fun j => LinearMap.ext fun x => by
        change ∑ k : Fin r, ψ k (Pi.single (M := fun _ => Aᵐᵒᵖ) j x k) = ψ j x
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      map_add' := fun _ _ => funext fun _ => LinearMap.ext fun _ => rfl
      map_smul' := fun a φ => funext fun j => LinearMap.ext fun x => by
        change φ (MulOpposite.op a • Pi.single j x) = φ (Pi.single j (MulOpposite.op a • x))
        rw [Pi.single_smul] }
  refine ⟨r, iso.toLinearMap.comp (dp.comp (evalDualLEquiv M).toLinearMap), ?_⟩
  intro m1 m2 h
  have hdp : dp (evalDualLEquiv M m1) = dp (evalDualLEquiv M m2) := iso.injective h
  have hev : evalDualLEquiv (K₀ := K₀) (A := A) M m1 = evalDualLEquiv (K₀ := K₀) (A := A) M m2 := by
    apply LinearMap.ext; intro y
    obtain ⟨x, rfl⟩ := hp y
    exact LinearMap.congr_fun hdp x
  exact (evalDualLEquiv M).injective hev

/-- Existence of a finite-dimensional injective hull in `ModuleCat.{u} A` (no Zorn's lemma). -/
lemma exists_finite_injectiveHull {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A] [FiniteDimensional K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ (I : Type u) (_ : AddCommGroup I) (_ : Module A I) (_ : Module.Finite A I)
      (_ : Module.Injective A I) (f : M →ₗ[A] I),
      Function.Injective f ∧
      (∀ (S : Submodule A I), S ⊓ LinearMap.range f = ⊥ → S = ⊥) := by
  obtain ⟨r, ι, hι⟩ := exists_embed_dualReg_pow (K₀ := K₀) (A := A) M
  let E := Fin r → DualR K₀ A Aᵐᵒᵖ
  haveI : Module.Finite K₀ (DualR K₀ A Aᵐᵒᵖ) := inferInstanceAs (Module.Finite K₀ (Aᵐᵒᵖ →ₗ[K₀] K₀))
  haveI : Module.Finite K₀ E := inferInstance
  have hE_inj : Module.Injective A E :=
    @Module.Injective.pi A _ (Fin r) (fun _ => DualR K₀ A Aᵐᵒᵖ) _ _ _ (fun _ => dualReg_injective)
  let ess (I : Submodule A E) : Prop :=
    LinearMap.range ι ≤ I ∧ ∀ S : Submodule A E, S ≤ I → S ⊓ LinearMap.range ι = ⊥ → S = ⊥
  let fdim (I : Submodule A E) : ℕ :=
    @Module.finrank K₀ (I.restrictScalars K₀) _ _ _
  have hd_le_raw : ∀ I : Submodule A E, fdim I ≤ Module.finrank K₀ E := fun I =>
    Submodule.finrank_le (I.restrictScalars K₀)
  have hnonempty : ∃ d : ℕ, ∃ I : Submodule A E, ess I ∧ fdim I = d :=
    ⟨fdim (LinearMap.range ι), LinearMap.range ι,
      ⟨le_rfl, fun S hS hdisj => by rwa [inf_eq_left.mpr hS] at hdisj⟩, rfl⟩
  classical
  let dmax := Nat.findGreatest (fun d => ∃ I : Submodule A E, ess I ∧ fdim I = d) (Module.finrank K₀ E)
  have hd_le : ∀ d, (∃ I : Submodule A E, ess I ∧ fdim I = d) → d ≤ Module.finrank K₀ E := by
    rintro d ⟨I, _, rfl⟩; exact hd_le_raw I
  obtain ⟨d0, I0, hI0, hd0⟩ := hnonempty
  obtain ⟨I, hI_ess, hI_dim⟩ := Nat.findGreatest_spec (P := fun d => ∃ I : Submodule A E, ess I ∧ fdim I = d)
    (hd_le d0 ⟨I0, hI0, hd0⟩) ⟨I0, hI0, hd0⟩
  have hI_max : ∀ J : Submodule A E, ess J → I ≤ J → J = I := fun J hJ hIJ => by
    have hle : fdim J ≤ dmax :=
      Nat.le_findGreatest (hd_le _ ⟨J, hJ, rfl⟩) ⟨J, hJ, rfl⟩
    have hle' : fdim I ≤ fdim J := Submodule.finrank_mono (R := K₀) hIJ
    have hsub : I.restrictScalars K₀ = J.restrictScalars K₀ :=
      Submodule.eq_of_le_of_finrank_eq hIJ (by change fdim I = fdim J; omega)
    ext x; exact (congrArg (x ∈ ·) hsub.symm).to_iff
  -- Choose `T ≤ E` maximal with `T ⊓ I = ⊥`.
  let disj (T : Submodule A E) : Prop := T ⊓ I = ⊥
  have hdT_le : ∀ d, (∃ T : Submodule A E, disj T ∧ fdim T = d) → d ≤ Module.finrank K₀ E := by
    rintro d ⟨T, _, rfl⟩; exact hd_le_raw T
  have hT0 : ∃ T : Submodule A E, disj T ∧ fdim T = 0 :=
    ⟨⊥, by simp [disj], finrank_bot K₀ E⟩
  obtain ⟨T, hT_disj, hT_dim⟩ := Nat.findGreatest_spec (P := fun d => ∃ T : Submodule A E, disj T ∧ fdim T = d)
    (hdT_le 0 hT0) hT0
  have hT_max : ∀ U : Submodule A E, disj U → T ≤ U → U = T := fun U hU hTU => by
    have hle : fdim U ≤ Nat.findGreatest (fun d => ∃ T : Submodule A E, disj T ∧ fdim T = d) (Module.finrank K₀ E) :=
      Nat.le_findGreatest (hdT_le _ ⟨U, hU, rfl⟩) ⟨U, hU, rfl⟩
    have hle' : fdim T ≤ fdim U := Submodule.finrank_mono (R := K₀) hTU
    have hsub : T.restrictScalars K₀ = U.restrictScalars K₀ :=
      Submodule.eq_of_le_of_finrank_eq hTU (by change fdim T = fdim U; omega)
    ext x; exact (congrArg (x ∈ ·) hsub.symm).to_iff
  -- `p : I →ₗ[A] E ⧸ T` is injective and essential.
  let p : I →ₗ[A] E ⧸ T := T.mkQ.comp I.subtype
  have hp_inj : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ h0
    have hxT : x ∈ T := (Submodule.Quotient.mk_eq_zero T).mp h0
    have : x ∈ T ⊓ I := ⟨hxT, hx⟩
    rw [hT_disj] at this; exact Subtype.ext this
  obtain ⟨q, hq⟩ := hE_inj.out p hp_inj I.subtype
  have hq_inj : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    by_contra hne
    obtain ⟨e, rfl⟩ := T.mkQ_surjective y
    have heT : e ∉ T := fun h => hne ((Submodule.Quotient.mk_eq_zero T).mpr h)
    let U := T ⊔ Submodule.span A {e}
    have hTU : T < U := lt_of_le_of_ne le_sup_left fun h => heT (h ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
    have hnd : ¬ disj U := fun hd => ne_of_gt hTU (hT_max U hd (le_of_lt hTU))
    obtain ⟨z, ⟨hzU, hzI⟩, hz0⟩ : ∃ z ∈ U ⊓ I, z ≠ 0 := by
      by_contra h; push Not at h
      exact hnd ((Submodule.eq_bot_iff _).mpr fun x hx => h x hx)
    obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.mp hzU
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
    have hq0 : q (T.mkQ (t + a • e)) = 0 := by
      rw [map_add, map_smul, show T.mkQ t = 0 from (Submodule.Quotient.mk_eq_zero T).mpr ht,
        zero_add, map_smul, hy, smul_zero]
    have hqp : q (T.mkQ (t + a • e)) = t + a • e := hq ⟨t + a • e, hzI⟩
    exact hz0 (hqp.symm.trans hq0)
  let J := LinearMap.range q
  have hIJ : I ≤ J := fun x hx => ⟨p ⟨x, hx⟩, hq ⟨x, hx⟩⟩
  have hJ_ess : ess J := by
    refine ⟨hI_ess.1.trans hIJ, fun S hSJ hSdisj => ?_⟩
    have hSI : S ⊓ I = ⊥ := hI_ess.2 (S ⊓ I) inf_le_right
      (by rw [inf_assoc, inf_eq_right.mpr hI_ess.1]; exact hSdisj)
    let S' : Submodule A (E ⧸ T) := S.comap q
    let U : Submodule A E := S'.comap T.mkQ
    have hTU : T ≤ U := fun t ht => by
      change q (T.mkQ t) ∈ S
      rw [show T.mkQ t = 0 from (Submodule.Quotient.mk_eq_zero T).mpr ht, map_zero]
      exact S.zero_mem
    have hU_disj : disj U := by
      refine (Submodule.eq_bot_iff _).mpr fun x ⟨hxU, hxI⟩ => ?_
      have hxS : x ∈ S := by
        have h1 : q (T.mkQ x) ∈ S := hxU
        have h2 : q (T.mkQ x) = x := hq ⟨x, hxI⟩
        rwa [h2] at h1
      have : x ∈ S ⊓ I := ⟨hxS, hxI⟩
      rwa [hSI] at this
    have hUT : U = T := hT_max U hU_disj hTU
    refine (Submodule.eq_bot_iff _).mpr fun x hxS => ?_
    obtain ⟨y, rfl⟩ := hSJ hxS
    obtain ⟨e, rfl⟩ := T.mkQ_surjective y
    have heU : e ∈ U := hxS
    rw [hUT] at heU
    rw [show T.mkQ e = 0 from (Submodule.Quotient.mk_eq_zero T).mpr heU, map_zero]
  have hJI : J = I := hI_max J hJ_ess hIJ
  let ret : E →ₗ[A] I :=
    (q.comp T.mkQ).codRestrict I fun e => hJI ▸ ⟨T.mkQ e, rfl⟩
  have hret : ∀ x : I, ret x.1 = x := fun ⟨x, hx⟩ => Subtype.ext (hq ⟨x, hx⟩)
  have hI_inj : Module.Injective A I :=
    { out := fun X Y _ _ _ _ f hf g => by
        obtain ⟨h, hh⟩ := hE_inj.out f hf (I.subtype.comp g)
        refine ⟨ret.comp h, fun x => ?_⟩
        change ret (h (f x)) = g x
        rw [hh x]
        exact hret (g x) }
  haveI : Module.Finite K₀ I := inferInstanceAs (Module.Finite K₀ (I.restrictScalars K₀))
  haveI : Module.Finite A I :=
    Module.Finite.of_restrictScalars_finite K₀ A I
  let fM : M →ₗ[A] I := ι.codRestrict I fun m => hI_ess.1 ⟨m, rfl⟩
  refine ⟨I, inferInstance, inferInstance, inferInstance, hI_inj, fM,
    fun x y h => hι (congrArg Subtype.val h), fun S hS => ?_⟩
  have h0 : S.map I.subtype = ⊥ := hI_ess.2 (S.map I.subtype) (Submodule.map_subtype_le I S)
    ((Submodule.eq_bot_iff _).mpr fun x ⟨hxS, hxR⟩ => by
      obtain ⟨⟨y, hy⟩, hyS, rfl⟩ := hxS
      obtain ⟨m, hm⟩ := hxR
      have : (⟨y, hy⟩ : I) ∈ S ⊓ LinearMap.range fM := ⟨hyS, m, Subtype.ext hm⟩
      rw [hS] at this; exact congrArg Subtype.val this)
  exact (Submodule.eq_bot_iff _).mpr fun ⟨y, hy⟩ hyS => by
    have : y ∈ S.map I.subtype := ⟨⟨y, hy⟩, hyS, rfl⟩
    rw [h0] at this; exact Subtype.ext this

/-- Helper: `f` is a split mono in `ModuleCat` if it has a left inverse `r`. -/
lemma isSplitMono_of_retraction {R : Type u} [Ring R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (r : N →ₗ[R] M) (hr : r.comp f = LinearMap.id) :
    IsSplitMono (ModuleCat.ofHom f) :=
  IsSplitMono.mk' {
    retraction := ModuleCat.ofHom r
    id := by apply ModuleCat.hom_ext; exact hr }

end Duality

section Torsionfree

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656

universe u

variable {A : Type u} [Ring A]

/-! ### Short exact sequences and `Ext` helpers in `ModuleCat.{u} R` -/

lemma moduleCat_shortExact_of {R : Type u} [Ring R] {X Y Z : Type u}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact hex.apply_apply_eq_zero x)).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((ShortComplex.moduleCat_exact_iff _).mpr fun y hy => (hex y).mp hy)
    ((ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mpr hf)
    ((ModuleCat.epi_iff_surjective (ModuleCat.ofHom g)).mpr hg)

lemma ext_subsingleton_of_iso_left {R : Type u} [Ring R] {X X' Y : ModuleCat.{u} R}
    (e : X ≅ X') {n : ℕ} (h : Subsingleton (Abelian.Ext.{u} X' Y n)) :
    Subsingleton (Abelian.Ext.{u} X Y n) := by
  refine ⟨fun a b => ?_⟩
  have h1 : (Abelian.Ext.mk₀ e.inv).comp a (zero_add n) =
      (Abelian.Ext.mk₀ e.inv).comp b (zero_add n) := @Subsingleton.elim _ h _ _
  have h2 := congrArg (fun x => (Abelian.Ext.mk₀ e.hom).comp x (zero_add n)) h1
  simpa [Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀] using h2

lemma ext_subsingleton_of_ses_left {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (Y : ModuleCat.{u} R) {n : ℕ}
    (h1 : Subsingleton (Abelian.Ext.{u} S.X₁ Y n))
    (h3 : Subsingleton (Abelian.Ext.{u} S.X₃ Y n)) :
    Subsingleton (Abelian.Ext.{u} S.X₂ Y n) := by
  refine ⟨fun a b => ?_⟩
  suffices hz : a - b = 0 from sub_eq_zero.mp hz
  have hcomp : (Abelian.Ext.mk₀ S.f).comp (a - b) (zero_add n) = 0 := @Subsingleton.elim _ h1 _ _
  obtain ⟨x3, hx3⟩ := Abelian.Ext.contravariant_sequence_exact₂ hS Y (a - b) hcomp
  have hx3z : x3 = 0 := @Subsingleton.elim _ h3 _ _
  rw [hx3z, Abelian.Ext.comp_zero] at hx3
  exact hx3.symm

lemma ext_subsingleton_of_proj_left {R : Type u} [Ring R] {P Y : ModuleCat.{u} R}
    [Projective P] {n : ℕ} (hn : 1 ≤ n) : Subsingleton (Abelian.Ext.{u} P Y n) := by
  cases n with
  | zero => omega
  | succ k =>
    exact Abelian.Ext.subsingleton_of_projective (P := P) (Y := Y) k

lemma ext_subsingleton_shift_proj_left {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₂]
    (Y : ModuleCat.{u} R) {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (Abelian.Ext.{u} S.X₃ Y (n + 1)) ↔ Subsingleton (Abelian.Ext.{u} S.X₁ Y n) := by
  constructor
  · intro h3
    refine ⟨fun a b => ?_⟩
    suffices a - b = 0 from sub_eq_zero.mp this
    have hcomp : hS.extClass.comp (a - b) (show 1 + n = n + 1 by omega) = 0 := @Subsingleton.elim _ h3 _ _
    obtain ⟨x2, hx2⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y (a - b) (show 1 + n = n + 1 by omega) hcomp
    have hx2z : x2 = 0 := @Subsingleton.elim _ (ext_subsingleton_of_proj_left hn) _ _
    rw [hx2z, Abelian.Ext.comp_zero] at hx2
    exact hx2.symm
  · intro h1
    refine ⟨fun a b => ?_⟩
    suffices a - b = 0 from sub_eq_zero.mp this
    have hcomp : (Abelian.Ext.mk₀ S.g).comp (a - b) (zero_add (n + 1)) = 0 :=
      @Subsingleton.elim _ (ext_subsingleton_of_proj_left (by omega : 1 ≤ n + 1)) _ _
    obtain ⟨x1, hx1⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Y (a - b) hcomp (show 1 + n = n + 1 by omega)
    have hx1z : x1 = 0 := @Subsingleton.elim _ h1 _ _
    rw [hx1z, Abelian.Ext.comp_zero] at hx1
    exact hx1.symm

lemma ext_subsingleton_shift_proj_one {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₂]
    (Y : ModuleCat.{u} R) :
    Subsingleton (Abelian.Ext.{u} S.X₃ Y 1) ↔
      ∀ f : S.X₁ ⟶ Y, ∃ g : S.X₂ ⟶ Y, S.f ≫ g = f := by
  constructor
  · intro h3 f
    have hcomp : hS.extClass.comp (Abelian.Ext.mk₀ f) (add_zero 1) = 0 := @Subsingleton.elim _ h3 _ _
    obtain ⟨x2, hx2⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y (Abelian.Ext.mk₀ f) (add_zero 1) hcomp
    refine ⟨Abelian.Ext.homEquiv₀ x2, ?_⟩
    apply Abelian.Ext.homEquiv₀.symm.injective
    have hx : (Abelian.Ext.mk₀ S.f).comp (Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ x2)) (zero_add 0) =
        Abelian.Ext.mk₀ f := by
      rw [Abelian.Ext.mk₀_homEquiv₀_apply]; exact hx2
    rw [Abelian.Ext.mk₀_comp_mk₀] at hx
    exact hx
  · intro hsurj
    refine ⟨fun a b => ?_⟩
    suffices a - b = 0 from sub_eq_zero.mp this
    have hcomp : (Abelian.Ext.mk₀ S.g).comp (a - b) (zero_add 1) = 0 :=
      @Subsingleton.elim _ (ext_subsingleton_of_proj_left (le_refl 1)) _ _
    obtain ⟨x1, hx1⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Y (a - b) hcomp (add_zero 1)
    obtain ⟨g, hg⟩ := hsurj (Abelian.Ext.homEquiv₀ x1)
    have hx1' : x1 = (Abelian.Ext.mk₀ S.f).comp (Abelian.Ext.mk₀ g) (zero_add 0) := by
      rw [Abelian.Ext.mk₀_comp_mk₀, hg]
      exact (Abelian.Ext.mk₀_homEquiv₀_apply x1).symm
    rw [hx1', ← Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1),
        hS.extClass_comp, Abelian.Ext.zero_comp] at hx1
    exact hx1.symm

lemma ext_subsingleton_of_summand_left {R : Type u} [Ring R] {M N Y : ModuleCat.{u} R}
    (i : M ⟶ N) (r : N ⟶ M) (hir : i ≫ r = 𝟙 M) {n : ℕ}
    (h : Subsingleton (Abelian.Ext.{u} N Y n)) :
    Subsingleton (Abelian.Ext.{u} M Y n) := by
  refine ⟨fun a b => ?_⟩
  have h1 : (Abelian.Ext.mk₀ r).comp a (zero_add n) =
      (Abelian.Ext.mk₀ r).comp b (zero_add n) := @Subsingleton.elim _ h _ _
  have h2 := congrArg (fun x => (Abelian.Ext.mk₀ i).comp x (zero_add n)) h1
  simpa [Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀, hir] using h2

/-! ### `rightDual` functoriality and double-dual reflexivity of finite projectives -/

def rightDualProdEquiv (M N : Type u) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] :
    ((M × N) →ₗ[A] A) ≃ₗ[Aᵐᵒᵖ] ((M →ₗ[A] A) × (N →ₗ[A] A)) where
  toFun f := (f.comp (LinearMap.inl A M N), f.comp (LinearMap.inr A M N))
  invFun p := p.1.coprod p.2
  left_inv f := LinearMap.ext fun ⟨m, n⟩ => by
    change f (m, 0) + f (0, n) = f (m, n)
    rw [← map_add]; congr 1; exact Prod.ext (add_zero m) (zero_add n)
  right_inv := fun ⟨_, _⟩ => Prod.ext (LinearMap.ext fun _ => by simp) (LinearMap.ext fun _ => by simp)
  map_add' _ _ := Prod.ext rfl rfl
  map_smul' _ _ := Prod.ext rfl rfl

def rightDualFinEquiv (r : ℕ) :
    ((Fin r → A) →ₗ[A] A) ≃ₗ[Aᵐᵒᵖ] (Fin r → Aᵐᵒᵖ) where
  toFun f j := MulOpposite.op (f (Pi.single j 1))
  invFun v :=
    { toFun := fun x => ∑ j : Fin r, x j * (v j).unop
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => add_mul (x j) (y j) _
      map_smul' := fun a x => by
        change ∑ j : Fin r, (a * x j) * (v j).unop = a * ∑ j : Fin r, x j * (v j).unop
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc a (x j) _ }
  left_inv f := LinearMap.ext fun x => by
    have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : A) := funext fun k => by
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    change ∑ j : Fin r, x j * f (Pi.single j 1) = f x
    conv_rhs => rw [hx, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  right_inv v := funext fun j => MulOpposite.unop_injective (by
    change ∑ k : Fin r, (Pi.single (M := fun _ => A) j (1 : A) k) * (v k).unop = (v j).unop
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj)
  map_add' _ _ := funext fun _ => rfl
  map_smul' a f := funext fun j => by
    change MulOpposite.op (f (Pi.single j 1) * a.unop) = a * MulOpposite.op (f (Pi.single j 1))
    rw [MulOpposite.op_mul]; rfl

def leftDualFinEquiv (r : ℕ) :
    ((Fin r → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) ≃ₗ[A] (Fin r → A) where
  toFun f j := (f (Pi.single j 1)).unop
  invFun v :=
    { toFun := fun x => ∑ j : Fin r, x j * MulOpposite.op (v j)
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => add_mul (x j) (y j) _
      map_smul' := fun a x => by
        change ∑ j : Fin r, (a * x j) * MulOpposite.op (v j) = a * ∑ j : Fin r, x j * MulOpposite.op (v j)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc a (x j) _ }
  left_inv f := LinearMap.ext fun x => by
    have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : Aᵐᵒᵖ) := funext fun k => by
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    change ∑ j : Fin r, x j * f (Pi.single j 1) = f x
    conv_rhs => rw [hx, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  right_inv v := funext fun j => by
    change (∑ k : Fin r, (Pi.single (M := fun _ => Aᵐᵒᵖ) j (1 : Aᵐᵒᵖ) k) * MulOpposite.op (v k)).unop = v j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  map_add' _ _ := funext fun _ => rfl
  map_smul' a f := funext fun j => by
    change (f (Pi.single j 1) * MulOpposite.op a).unop = a * (f (Pi.single j 1)).unop
    rw [MulOpposite.unop_mul, MulOpposite.unop_op]

lemma rightDual_proj_finite_and_proj (P : ModuleCat.{u} A) [Module.Finite A P] [Projective P] :
    Module.Finite Aᵐᵒᵖ (P →ₗ[A] A) ∧ Module.Projective Aᵐᵒᵖ (P →ₗ[A] A) := by
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let e := (rightDualFinEquiv (A := A) r).symm
  let incl : (P →ₗ[A] A) →ₗ[Aᵐᵒᵖ] (Fin r → Aᵐᵒᵖ) :=
    { toFun := fun φ => e.symm (φ.comp p)
      map_add' := fun _ _ => by rw [LinearMap.add_comp, map_add]
      map_smul' := fun a φ => by
        have h : (a • φ).comp p = a • (φ.comp p) := rfl
        rw [h, map_smul]; rfl }
  let ret : (Fin r → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] (P →ₗ[A] A) :=
    { toFun := fun v => (e v).comp s
      map_add' := fun _ _ => by rw [map_add, LinearMap.add_comp]
      map_smul' := fun a v => by rw [map_smul]; rfl }
  have hri : ret.comp incl = LinearMap.id := LinearMap.ext fun φ => LinearMap.ext fun x => by
    have he : e (e.symm (φ.comp p)) = φ.comp p := e.apply_symm_apply _
    change (e (e.symm (φ.comp p))) (s x) = φ x
    rw [he]; exact congrArg φ (LinearMap.congr_fun hs x)
  have hsurj : Function.Surjective ret := Function.RightInverse.surjective (fun φ => LinearMap.congr_fun hri φ)
  exact ⟨Module.Finite.of_surjective ret hsurj, Module.Projective.of_split incl ret hri⟩

/-- Canonical evaluation `M →ₗ[A] ((M →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ)`. -/
def evalLRLin (M : Type u) [AddCommGroup M] [Module A M] :
    M →ₗ[A] ((M →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) where
  toFun m :=
    { toFun := fun φ => MulOpposite.op (φ m)
      map_add' := fun _ _ => rfl
      map_smul' := fun a φ => by
        change MulOpposite.op (φ m * a.unop) = a * MulOpposite.op (φ m)
        rw [MulOpposite.op_mul]; rfl }
  map_add' x y := LinearMap.ext fun φ => by
    change MulOpposite.op (φ (x + y)) = MulOpposite.op (φ x) + MulOpposite.op (φ y)
    rw [map_add, MulOpposite.op_add]
  map_smul' a m := LinearMap.ext fun φ => by
    change MulOpposite.op (φ (a • m)) = MulOpposite.op (φ m) * MulOpposite.op a
    rw [map_smul, smul_eq_mul, MulOpposite.op_mul]

lemma evalLRLin_bijective_of_proj (P : Type u) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] :
    Function.Bijective (evalLRLin (A := A) P) := by
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let eR := rightDualFinEquiv (A := A) r
  have hfin : Function.Bijective (evalLRLin (A := A) (Fin r → A)) := by
    constructor
    · intro x y h
      funext j
      exact congrArg MulOpposite.unop (LinearMap.congr_fun h (LinearMap.proj j))
    · intro ψ
      let v : Fin r → A := fun j => (ψ (eR.symm (Pi.single j 1))).unop
      refine ⟨v, LinearMap.ext fun φ => MulOpposite.unop_injective ?_⟩
      have hφ : eR φ = ∑ j : Fin r, (eR φ j) • Pi.single j (1 : Aᵐᵒᵖ) := funext fun k => by
        rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hφ' : φ = ∑ j : Fin r, (eR φ j) • eR.symm (Pi.single j (1 : Aᵐᵒᵖ)) := by
        apply eR.injective; rw [map_sum]; simp_rw [map_smul, eR.apply_symm_apply]; exact hφ
      change φ v = (ψ φ).unop
      conv_rhs => rw [hφ', map_sum]
      have hsum : (∑ j : Fin r, ψ ((eR φ j) • eR.symm (Pi.single j (1 : Aᵐᵒᵖ)))).unop =
          ∑ j : Fin r, (ψ (eR.symm (Pi.single j (1 : Aᵐᵒᵖ)))).unop * (eR φ j).unop := by
        have hstep : ∀ s : Finset (Fin r),
            (∑ j ∈ s, ψ ((eR φ j) • eR.symm (Pi.single j (1 : Aᵐᵒᵖ)))).unop =
            ∑ j ∈ s, (ψ (eR.symm (Pi.single j (1 : Aᵐᵒᵖ)))).unop * (eR φ j).unop := fun st => by
          induction st using Finset.cons_induction with
          | empty => simp
          | cons a t ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, MulOpposite.unop_add, ih, map_smul]
            congr 1
        exact hstep Finset.univ
      rw [hsum]
      have hfv : φ v = (eR.symm (eR φ)) v := by rw [eR.symm_apply_apply]
      rw [hfv]
      change ∑ j : Fin r, v j * (eR φ j).unop = ∑ j : Fin r, (ψ (eR.symm (Pi.single j 1))).unop * (eR φ j).unop
      rfl
  constructor
  · intro x y h
    have h1 : evalLRLin (Fin r → A) (s x) = evalLRLin (Fin r → A) (s y) :=
      LinearMap.ext fun φ => LinearMap.congr_fun h (φ.comp s)
    have h2 : s x = s y := hfin.1 h1
    calc x = p (s x) := (LinearMap.congr_fun hs x).symm
      _ = p (s y) := congrArg p h2
      _ = y := LinearMap.congr_fun hs y
  · intro ψ
    let ψ' : ((Fin r → A) →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ :=
      { toFun := fun φ => ψ (φ.comp s)
        map_add' := fun _ _ => by rw [LinearMap.add_comp, map_add]
        map_smul' := fun a φ => by
          have : (a • φ).comp s = a • (φ.comp s) := rfl
          rw [this, map_smul]; rfl }
    obtain ⟨v, hv⟩ := hfin.2 ψ'
    refine ⟨p v, LinearMap.ext fun φ => ?_⟩
    have h1 := LinearMap.congr_fun hv (φ.comp p)
    change MulOpposite.op (φ (p v)) = ψ φ
    change MulOpposite.op (φ (p v)) = ψ ((φ.comp p).comp s) at h1
    rwa [show (φ.comp p).comp s = φ from LinearMap.ext fun x =>
      congrArg φ (LinearMap.congr_fun hs x)] at h1

/-! ### Independence of `IsNTorsionfree` from the chosen finite projective presentation -/

/-- Canonical `Aᵐᵒᵖ`-linear isomorphism between `ModuleCat.of Aᵐᵒᵖ A` and `Aᵐᵒᵖ`. -/
def regOpEquiv : A ≃ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    change MulOpposite.op (x * a.unop) = a * MulOpposite.op x
    rw [MulOpposite.op_mul]; rfl

/-- Right dual of a left `A`-linear map as a bare `Aᵐᵒᵖ`-linear map. -/
def dualMapL {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (t : X →ₗ[A] Y) : (Y →ₗ[A] A) →ₗ[Aᵐᵒᵖ] (X →ₗ[A] A) where
  toFun g := g.comp t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left dual of a right `A`-linear map as a bare `A`-linear map. -/
def dualMapR {X Y : Type u} [AddCommGroup X] [Module Aᵐᵒᵖ X] [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
    (t : X →ₗ[Aᵐᵒᵖ] Y) : (Y →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] (X →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) where
  toFun g := g.comp t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma quotCokEquiv {X1 Y1 X2 Y2 : Type u}
    [AddCommGroup X1] [Module A X1] [AddCommGroup Y1] [Module A Y1]
    [AddCommGroup X2] [Module A X2] [AddCommGroup Y2] [Module A Y2]
    (t1 : X1 →ₗ[A] Y1) (t2 : X2 →ₗ[A] Y2)
    (eX : X1 ≃ₗ[A] X2) (eY : Y1 ≃ₗ[A] Y2)
    (hc : eY.toLinearMap.comp t1 = t2.comp eX.toLinearMap) :
    Nonempty (((X1 →ₗ[A] A) ⧸ LinearMap.range (dualMapL t1)) ≃ₗ[Aᵐᵒᵖ]
      ((X2 →ₗ[A] A) ⧸ LinearMap.range (dualMapL t2))) := by
  let eHom : (X1 →ₗ[A] A) ≃ₗ[Aᵐᵒᵖ] (X2 →ₗ[A] A) :=
    { toFun := fun φ => φ.comp eX.symm.toLinearMap
      invFun := fun ψ => ψ.comp eX.toLinearMap
      left_inv := fun φ => LinearMap.ext fun x => by simp
      right_inv := fun ψ => LinearMap.ext fun x => by simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨Submodule.Quotient.equiv _ _ eHom ?_⟩
  ext ψ; constructor
  · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
    refine ⟨γ.comp eY.symm.toLinearMap, LinearMap.ext fun x => ?_⟩
    change γ (eY.symm (t2 x)) = γ (t1 (eX.symm x))
    congr 1; apply eY.injective; rw [eY.apply_symm_apply]
    simpa using (LinearMap.congr_fun hc (eX.symm x)).symm
  · rintro ⟨γ, rfl⟩
    refine ⟨(γ.comp eY.toLinearMap).comp t1, ⟨γ.comp eY.toLinearMap, rfl⟩, LinearMap.ext fun x => ?_⟩
    change γ (eY (t1 (eX.symm x))) = γ (t2 x)
    congr 1; simpa using LinearMap.congr_fun hc (eX.symm x)

lemma cokCoprodZeroEquiv {X Y Z : Type u}
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]
    (t : X →ₗ[A] Z) :
    Nonempty ((((X × Y) →ₗ[A] A) ⧸ LinearMap.range (dualMapL (t.coprod (0 : Y →ₗ[A] Z)))) ≃ₗ[Aᵐᵒᵖ]
      (((X →ₗ[A] A) ⧸ LinearMap.range (dualMapL t)) × (Y →ₗ[A] A))) := by
  let ePQ := rightDualProdEquiv (A := A) X Y
  let rT := LinearMap.range (dualMapL t)
  refine ⟨{
    toFun := Quotient.lift (fun φ => (Submodule.Quotient.mk (ePQ φ).1, (ePQ φ).2)) fun φ ψ h => by
      obtain ⟨γ, hγ⟩ := (Submodule.quotientRel_def _).mp h
      have h1 : (ePQ (φ - ψ)).1 ∈ rT := ⟨γ, LinearMap.ext fun x => by
        have hx := LinearMap.congr_fun hγ (x, 0)
        change γ (t x + 0) = φ (x, 0) - ψ (x, 0) at hx
        simpa [ePQ, rightDualProdEquiv, dualMapL] using hx⟩
      have h2 : (ePQ (φ - ψ)).2 = 0 := LinearMap.ext fun y => by
        have hy := LinearMap.congr_fun hγ (0, y)
        change γ (t 0 + 0) = φ (0, y) - ψ (0, y) at hy
        rw [map_zero, add_zero, map_zero] at hy
        change φ (0, y) - ψ (0, y) = 0
        exact hy.symm
      refine Prod.ext ((Submodule.Quotient.eq rT).mpr (by rwa [map_sub] at h1)) ?_
      change (ePQ φ).2 = (ePQ ψ).2
      rw [← sub_eq_zero]
      exact h2
    invFun := fun ⟨q, η⟩ => Quotient.liftOn' q (fun ξ => Submodule.Quotient.mk (ePQ.symm (ξ, η))) fun ξ1 ξ2 h => by
      obtain ⟨γ, hγ⟩ := (Submodule.quotientRel_def _).mp h
      refine (Submodule.Quotient.eq _).mpr ⟨γ, LinearMap.ext fun ⟨x, y⟩ => ?_⟩
      have hx := LinearMap.congr_fun hγ x
      change γ (t x) = ξ1 x - ξ2 x at hx
      change γ (t x + 0) = (ξ1 x + η y) - (ξ2 x + η y)
      rw [add_zero, hx]; abel
    left_inv := fun q => Quotient.inductionOn' q fun φ => by
      change Submodule.Quotient.mk (ePQ.symm (ePQ φ)) = Submodule.Quotient.mk φ
      rw [ePQ.symm_apply_apply]
    right_inv := fun ⟨q, η⟩ => Quotient.inductionOn' q fun ξ => by
      change (Submodule.Quotient.mk (ePQ (ePQ.symm (ξ, η))).1, (ePQ (ePQ.symm (ξ, η))).2) =
        (Submodule.Quotient.mk ξ, η)
      rw [ePQ.apply_symm_apply]
    map_add' := fun a b => Quotient.inductionOn₂' a b fun _ _ => rfl
    map_smul' := fun c a => Quotient.inductionOn' a fun _ => rfl }⟩

lemma cokProdIdEquiv {X1 X2 Y : Type u}
    [AddCommGroup X1] [Module A X1] [AddCommGroup X2] [Module A X2] [AddCommGroup Y] [Module A Y]
    (t : X1 →ₗ[A] X2) :
    Nonempty ((((X1 × Y) →ₗ[A] A) ⧸ LinearMap.range (dualMapL (t.prodMap (LinearMap.id : Y →ₗ[A] Y)))) ≃ₗ[Aᵐᵒᵖ]
      ((X1 →ₗ[A] A) ⧸ LinearMap.range (dualMapL t))) := by
  let ePQ := rightDualProdEquiv (A := A) X1 Y
  let rT := LinearMap.range (dualMapL t)
  refine ⟨{
    toFun := Quotient.lift (fun φ => Submodule.Quotient.mk (ePQ φ).1) fun φ ψ h => by
      obtain ⟨γ, hγ⟩ := (Submodule.quotientRel_def _).mp h
      refine (Submodule.Quotient.eq rT).mpr ⟨γ.comp (LinearMap.inl A X2 Y), LinearMap.ext fun x => ?_⟩
      have hx := LinearMap.congr_fun hγ (x, 0)
      change γ (t x, 0) = φ (x, 0) - ψ (x, 0) at hx
      exact hx
    invFun := Quotient.lift (fun ξ => Submodule.Quotient.mk (ePQ.symm (ξ, 0))) fun ξ1 ξ2 h => by
      obtain ⟨γ, hγ⟩ := (Submodule.quotientRel_def _).mp h
      refine (Submodule.Quotient.eq _).mpr ⟨γ.comp (LinearMap.fst A X2 Y), LinearMap.ext fun ⟨x, y⟩ => ?_⟩
      have hx := LinearMap.congr_fun hγ x
      change γ (t x) = ξ1 x - ξ2 x at hx
      change γ (t x) = (ξ1 x + 0) - (ξ2 x + 0)
      simpa using hx
    left_inv := fun q => Quotient.inductionOn' q fun φ => by
      change Submodule.Quotient.mk (ePQ.symm ((ePQ φ).1, 0)) = Submodule.Quotient.mk φ
      refine (Submodule.Quotient.eq _).mpr ⟨-(ePQ φ).2.comp (LinearMap.snd A X2 Y), LinearMap.ext fun ⟨x, y⟩ => ?_⟩
      change -φ (0, y) = (φ (x, 0) + 0) - φ (x, y)
      have : φ (x, y) = φ (x, 0) + φ (0, y) := by
        rw [← map_add]; congr 1; exact Prod.ext (add_zero x).symm (zero_add y).symm
      rw [this]; abel
    right_inv := fun q => Quotient.inductionOn' q fun ξ => by
      change Submodule.Quotient.mk (ePQ (ePQ.symm (ξ, 0))).1 = Submodule.Quotient.mk ξ
      rw [ePQ.apply_symm_apply]
    map_add' := fun a b => Quotient.inductionOn₂' a b fun _ _ => rfl
    map_smul' := fun c a => Quotient.inductionOn' a fun _ => rfl }⟩

lemma projective_prod_mod {R M N : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Projective R M] [Module.Projective R N] :
    Module.Projective R (M × N) :=
  Module.Projective.of_lifting_property' fun p q hp => by
    obtain ⟨h1, hh1⟩ := Module.projective_lifting_property p (q.comp (LinearMap.inl R M N)) hp
    obtain ⟨h2, hh2⟩ := Module.projective_lifting_property p (q.comp (LinearMap.inr R M N)) hp
    refine ⟨h1.coprod h2, LinearMap.ext fun ⟨x, y⟩ => ?_⟩
    change p (h1 x + h2 y) = q (x, y)
    rw [map_add, show p (h1 x) = q (x, 0) from LinearMap.congr_fun hh1 x,
        show p (h2 y) = q (0, y) from LinearMap.congr_fun hh2 y, ← map_add]
    congr 1; exact Prod.ext (add_zero x) (zero_add y)

lemma cokernel_rightDual_stable_iso {M P₁ P₀ Q₁ Q₀ : ModuleCat.{u} A}
    (f : P₁ ⟶ P₀) (g : P₀ ⟶ M) (hf : f ≫ g = 0)
    (f' : Q₁ ⟶ Q₀) (g' : Q₀ ⟶ M) (hf' : f' ≫ g' = 0)
    [Module.Finite A P₁] [Module.Finite A P₀] [Module.Finite A Q₁] [Module.Finite A Q₀]
    [Projective P₁] [Projective P₀] [Projective Q₁] [Projective Q₀]
    [Epi g] [Epi g'] (hex : (ShortComplex.mk f g hf).Exact) (hex' : (ShortComplex.mk f' g' hf').Exact) :
    ∃ (R₁ R₂ : Type u) (_ : AddCommGroup R₁) (_ : Module Aᵐᵒᵖ R₁)
      (_ : Module.Finite Aᵐᵒᵖ R₁) (_ : Module.Projective Aᵐᵒᵖ R₁)
      (_ : AddCommGroup R₂) (_ : Module Aᵐᵒᵖ R₂)
      (_ : Module.Finite Aᵐᵒᵖ R₂) (_ : Module.Projective Aᵐᵒᵖ R₂),
      Nonempty ((((P₁ →ₗ[A] A) ⧸ LinearMap.range (dualMapL f.hom)) × R₁) ≃ₗ[Aᵐᵒᵖ]
        (((Q₁ →ₗ[A] A) ⧸ LinearMap.range (dualMapL f'.hom)) × R₂)) := by
  have hg_surj : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).mp inferInstance
  have hg'_surj : Function.Surjective g'.hom := (ModuleCat.epi_iff_surjective g').mp inferInstance
  have hex_l := (ShortComplex.moduleCat_exact_iff _).mp hex
  have hex'_l := (ShortComplex.moduleCat_exact_iff _).mp hex'
  obtain ⟨u, hu⟩ := Module.projective_lifting_property g'.hom g.hom hg'_surj
  obtain ⟨v, hv⟩ := Module.projective_lifting_property g.hom g'.hom hg_surj
  let R := P₀ × Q₀
  let P := P₁ × Q₀
  let Q := P₀ × Q₁
  let α : R ≃ₗ[A] R :=
    { toFun := fun p => (p.1 - v p.2, p.2)
      invFun := fun p => (p.1 + v p.2, p.2)
      left_inv := fun ⟨p, q⟩ => Prod.ext (sub_add_cancel p (v q)) rfl
      right_inv := fun ⟨p, q⟩ => Prod.ext (add_sub_cancel_right p (v q)) rfl
      map_add' := fun ⟨p1, q1⟩ ⟨p2, q2⟩ => Prod.ext (by
        change (p1 + p2) - v (q1 + q2) = (p1 - v q1) + (p2 - v q2); rw [map_add]; abel) rfl
      map_smul' := fun a ⟨p, q⟩ => Prod.ext (by
        change a • p - v (a • q) = a • (p - v q); rw [map_smul, smul_sub]) rfl }
  let β : R ≃ₗ[A] R :=
    { toFun := fun p => (p.1, p.2 - u p.1)
      invFun := fun p => (p.1, p.2 + u p.1)
      left_inv := fun ⟨p, q⟩ => Prod.ext rfl (sub_add_cancel q (u p))
      right_inv := fun ⟨p, q⟩ => Prod.ext rfl (add_sub_cancel_right q (u p))
      map_add' := fun ⟨p1, q1⟩ ⟨p2, q2⟩ => Prod.ext rfl (by
        change (q1 + q2) - u (p1 + p2) = (q1 - u p1) + (q2 - u p2); rw [map_add]; abel)
      map_smul' := fun a ⟨p, q⟩ => Prod.ext rfl (by
        change a • q - u (a • p) = a • (q - u p); rw [map_smul, smul_sub]) }
  let Φ : P →ₗ[A] R := α.toLinearMap.comp (f.hom.prodMap LinearMap.id)
  let Ψ : Q →ₗ[A] R := β.toLinearMap.comp (LinearMap.id.prodMap f'.hom)
  let gtot : R →ₗ[A] M := g.hom.coprod g'.hom
  have hΦ_range : LinearMap.range Φ = LinearMap.ker gtot := by
    ext ⟨p, q⟩; constructor
    · rintro ⟨⟨p1, q0⟩, h⟩
      have hp : p = f.hom p1 - v q0 := (congrArg Prod.fst h).symm
      have hq : q = q0 := (congrArg Prod.snd h).symm
      change g.hom p + g'.hom q = 0
      rw [hp, hq, map_sub, show g.hom (v q0) = g'.hom q0 from LinearMap.congr_fun hv q0,
          show g.hom (f.hom p1) = 0 from LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf) p1]
      abel
    · intro h
      have h0 : g.hom (p + v q) = 0 := by
        rw [map_add, show g.hom (v q) = g'.hom q from LinearMap.congr_fun hv q]; exact h
      obtain ⟨p1, hp1⟩ := hex_l (p + v q) h0
      exact ⟨(p1, q), Prod.ext (by change f.hom p1 - v q = p; rw [hp1]; abel) rfl⟩
  have hΨ_range : LinearMap.range Ψ = LinearMap.ker gtot := by
    ext ⟨p, q⟩; constructor
    · rintro ⟨⟨p0, q1⟩, h⟩
      have hp : p = p0 := (congrArg Prod.fst h).symm
      have hq : q = f'.hom q1 - u p0 := (congrArg Prod.snd h).symm
      change g.hom p + g'.hom q = 0
      rw [hp, hq, map_sub, show g'.hom (u p0) = g.hom p0 from LinearMap.congr_fun hu p0,
          show g'.hom (f'.hom q1) = 0 from LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf') q1]
      abel
    · intro h
      have h0 : g'.hom (q + u p) = 0 := by
        rw [map_add, show g'.hom (u p) = g.hom p from LinearMap.congr_fun hu p, add_comm]; exact h
      obtain ⟨q1, hq1⟩ := hex'_l (q + u p) h0
      exact ⟨(p, q1), Prod.ext rfl (by change f'.hom q1 - u p = q; rw [hq1]; abel)⟩
  let W := LinearMap.ker gtot
  let Φw : P →ₗ[A] W := Φ.codRestrict W fun x => by
    change Φ x ∈ LinearMap.ker gtot; rw [← hΦ_range]; exact ⟨x, rfl⟩
  let Ψw : Q →ₗ[A] W := Ψ.codRestrict W fun x => by
    change Ψ x ∈ LinearMap.ker gtot; rw [← hΨ_range]; exact ⟨x, rfl⟩
  have hΦw : Function.Surjective Φw := fun ⟨w, hw⟩ => by
    change w ∈ LinearMap.ker gtot at hw; rw [← hΦ_range] at hw
    obtain ⟨x, hx⟩ := hw; exact ⟨x, Subtype.ext hx⟩
  have hΨw : Function.Surjective Ψw := fun ⟨w, hw⟩ => by
    change w ∈ LinearMap.ker gtot at hw; rw [← hΨ_range] at hw
    obtain ⟨x, hx⟩ := hw; exact ⟨x, Subtype.ext hx⟩
  have : Module.Projective A P := projective_prod_mod
  have : Module.Projective A Q := projective_prod_mod
  obtain ⟨h, hh⟩ := Module.projective_lifting_property Ψw Φw hΨw
  obtain ⟨k, hk⟩ := Module.projective_lifting_property Φw Ψw hΦw
  have hΨh : Ψ.comp h = Φ := LinearMap.ext fun p => congrArg Subtype.val (LinearMap.congr_fun hh p)
  have hΦk : Φ.comp k = Ψ := LinearMap.ext fun q => congrArg Subtype.val (LinearMap.congr_fun hk q)
  let S : (P × Q) →ₗ[A] R := Φ.coprod Ψ
  let e1 : (P × Q) ≃ₗ[A] (P × Q) :=
    { toFun := fun p => (p.1 - k p.2, p.2)
      invFun := fun p => (p.1 + k p.2, p.2)
      left_inv := fun ⟨p, q⟩ => Prod.ext (sub_add_cancel p (k q)) rfl
      right_inv := fun ⟨p, q⟩ => Prod.ext (add_sub_cancel_right p (k q)) rfl
      map_add' := fun ⟨p1, q1⟩ ⟨p2, q2⟩ => Prod.ext (by
        change (p1 + p2) - k (q1 + q2) = (p1 - k q1) + (p2 - k q2); rw [map_add]; abel) rfl
      map_smul' := fun a ⟨p, q⟩ => Prod.ext (by
        change a • p - k (a • q) = a • (p - k q); rw [map_smul, smul_sub]) rfl }
  let e2 : (P × Q) ≃ₗ[A] (P × Q) :=
    { toFun := fun p => (p.1, p.2 - h p.1)
      invFun := fun p => (p.1, p.2 + h p.1)
      left_inv := fun ⟨p, q⟩ => Prod.ext rfl (sub_add_cancel q (h p))
      right_inv := fun ⟨p, q⟩ => Prod.ext rfl (add_sub_cancel_right q (h p))
      map_add' := fun ⟨p1, q1⟩ ⟨p2, q2⟩ => Prod.ext rfl (by
        change (q1 + q2) - h (p1 + p2) = (q1 - h p1) + (q2 - h p2); rw [map_add]; abel)
      map_smul' := fun a ⟨p, q⟩ => Prod.ext rfl (by
        change a • q - h (a • p) = a • (q - h p); rw [map_smul, smul_sub]) }
  have hS1 : S.comp e1.toLinearMap = Φ.coprod 0 := LinearMap.ext fun ⟨p, q⟩ => by
    change Φ (p - k q) + Ψ q = Φ p + 0
    rw [map_sub, show Φ (k q) = Ψ q from LinearMap.congr_fun hΦk q]; abel
  have hS2 : S.comp e2.toLinearMap = (0 : P →ₗ[A] R).coprod Ψ := LinearMap.ext fun ⟨p, q⟩ => by
    change Φ p + Ψ (q - h p) = 0 + Ψ q
    rw [map_sub, show Ψ (h p) = Φ p from LinearMap.congr_fun hΨh p]; abel
  obtain ⟨eΦ1⟩ := quotCokEquiv Φ (f.hom.prodMap (LinearMap.id : Q₀ →ₗ[A] Q₀)) (LinearEquiv.refl A P) α.symm
    (LinearMap.ext fun x => α.symm_apply_apply _)
  obtain ⟨eΦ2⟩ := cokProdIdEquiv (Y := Q₀) f.hom
  obtain ⟨eΨ1⟩ := quotCokEquiv Ψ ((LinearMap.id : P₀ →ₗ[A] P₀).prodMap f'.hom) (LinearEquiv.refl A Q) β.symm
    (LinearMap.ext fun x => β.symm_apply_apply _)
  obtain ⟨eΨ2⟩ := quotCokEquiv ((LinearMap.id : P₀ →ₗ[A] P₀).prodMap f'.hom) (f'.hom.prodMap (LinearMap.id : P₀ →ₗ[A] P₀))
    (LinearEquiv.prodComm A P₀ Q₁) (LinearEquiv.prodComm A P₀ Q₀) (LinearMap.ext fun ⟨_, _⟩ => rfl)
  obtain ⟨eΨ3⟩ := cokProdIdEquiv (X1 := Q₁) (X2 := Q₀) (Y := P₀) f'.hom
  obtain ⟨eL1⟩ := quotCokEquiv S (Φ.coprod 0) e1.symm (LinearEquiv.refl A R)
    (LinearMap.ext fun x => by simpa using LinearMap.congr_fun hS1 (e1.symm x))
  obtain ⟨eL2⟩ := cokCoprodZeroEquiv (X := P) (Y := Q) (Z := R) Φ
  obtain ⟨eR1⟩ := quotCokEquiv S ((0 : P →ₗ[A] R).coprod Ψ) e2.symm (LinearEquiv.refl A R)
    (LinearMap.ext fun x => by simpa using LinearMap.congr_fun hS2 (e2.symm x))
  obtain ⟨eR2⟩ := quotCokEquiv ((0 : P →ₗ[A] R).coprod Ψ) (Ψ.coprod 0)
    (LinearEquiv.prodComm A P Q) (LinearEquiv.refl A R) (LinearMap.ext fun ⟨p, q⟩ => add_comm (0 : R) (Ψ q))
  obtain ⟨eR3⟩ := cokCoprodZeroEquiv (X := Q) (Y := P) (Z := R) Ψ
  let eL := eL1.trans (eL2.trans ((eΦ1.trans eΦ2).prodCongr (LinearEquiv.refl Aᵐᵒᵖ (Q →ₗ[A] A))))
  let eR := eR1.trans (eR2.trans (eR3.trans ((eΨ1.trans (eΨ2.trans eΨ3)).prodCongr (LinearEquiv.refl Aᵐᵒᵖ (P →ₗ[A] A)))))
  have finite_prod_mod {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      [Module.Finite A M] [Module.Finite A N] : Module.Finite A (M × N) := by
    obtain ⟨r1, f1, hf1⟩ := Module.Finite.exists_fin' A M
    obtain ⟨r2, f2, hf2⟩ := Module.Finite.exists_fin' A N
    refine Module.Finite.of_surjective
      ((f1.prodMap f2).comp (LinearEquiv.sumArrowLequivProdArrow (Fin r1) (Fin r2) A A).toLinearMap) ?_
    rintro ⟨m, n⟩
    obtain ⟨x, rfl⟩ := hf1 m
    obtain ⟨y, rfl⟩ := hf2 n
    exact ⟨Sum.elim x y, rfl⟩
  have hQ_fp : Module.Finite Aᵐᵒᵖ (Q →ₗ[A] A) ∧ Module.Projective Aᵐᵒᵖ (Q →ₗ[A] A) := by
    have : Module.Finite A Q := finite_prod_mod
    have : Projective (ModuleCat.of A Q) := inferInstance
    exact rightDual_proj_finite_and_proj (ModuleCat.of A Q)
  have hP_fp : Module.Finite Aᵐᵒᵖ (P →ₗ[A] A) ∧ Module.Projective Aᵐᵒᵖ (P →ₗ[A] A) := by
    have : Module.Finite A P := finite_prod_mod
    have : Projective (ModuleCat.of A P) := inferInstance
    exact rightDual_proj_finite_and_proj (ModuleCat.of A P)
  exact ⟨Q →ₗ[A] A, P →ₗ[A] A, inferInstance, inferInstance, hQ_fp.1, hQ_fp.2,
    inferInstance, inferInstance, hP_fp.1, hP_fp.2, ⟨eL.symm.trans eR⟩⟩

lemma isNTorsionfree_iff_of_presentation {n : ℕ} {M P₁ P₀ : ModuleCat.{u} A}
    (f : P₁ ⟶ P₀) (g : P₀ ⟶ M) (hf : f ≫ g = 0)
    [Module.Finite A P₁] [Module.Finite A P₀] [Projective P₁] [Projective P₀]
    [Epi g] (hex : (ShortComplex.mk f g hf).Exact) :
    IsNTorsionfree n M ↔
      ∀ i : ℕ, 0 < i → i ≤ n →
        Subsingleton (Abelian.Ext.{u}
          (ModuleCat.of Aᵐᵒᵖ ((P₁ →ₗ[A] A) ⧸ LinearMap.range (dualMapL f.hom)))
          (ModuleCat.of Aᵐᵒᵖ A) i) := by
  let cIso {X Y : ModuleCat.{u} A} (t : X ⟶ Y) :
      cokernel (rightDualMap t) ≅
        ModuleCat.of Aᵐᵒᵖ ((X →ₗ[A] A) ⧸ LinearMap.range (dualMapL t.hom)) :=
    ModuleCat.cokernelIsoRangeQuotient (rightDualMap t)
  constructor
  · rintro ⟨Q₁, Q₀, f', g', hf', hQ1f, hQ0f, hQ1p, hQ0p, hg'e, hex', hExt'⟩ i hi hin
    have := hQ1f; have := hQ0f; have := hQ1p; have := hQ0p; have := hg'e
    obtain ⟨R₁, R₂, _, _, _, hR1p, _, _, _, hR2p, ⟨e⟩⟩ :=
      cokernel_rightDual_stable_iso f g hf f' g' hf' hex hex'
    have hQ' : Subsingleton (Abelian.Ext.{u}
        (ModuleCat.of Aᵐᵒᵖ ((Q₁ →ₗ[A] A) ⧸ LinearMap.range (dualMapL f'.hom)))
        (ModuleCat.of Aᵐᵒᵖ A) i) :=
      ext_subsingleton_of_iso_left (cIso f').symm (hExt' i hi hin)
    let C' := (Q₁ →ₗ[A] A) ⧸ LinearMap.range (dualMapL f'.hom)
    let bS := ShortComplex.mk (ModuleCat.ofHom (LinearMap.inl Aᵐᵒᵖ C' R₂))
      (ModuleCat.ofHom (LinearMap.snd Aᵐᵒᵖ C' R₂))
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl)
    have hbS : bS.ShortExact := moduleCat_shortExact_of
      (LinearMap.inl Aᵐᵒᵖ C' R₂) (LinearMap.snd Aᵐᵒᵖ C' R₂)
      (fun _ _ h => congrArg Prod.fst h) (fun y => ⟨(0, y), rfl⟩)
      (fun ⟨x, y⟩ => ⟨fun hy => ⟨x, Prod.ext rfl hy.symm⟩, by rintro ⟨a, h⟩; exact (congrArg Prod.snd h).symm⟩)
    have hprod := ext_subsingleton_of_ses_left hbS (ModuleCat.of Aᵐᵒᵖ A) hQ'
      (ext_subsingleton_of_proj_left (by omega))
    let C := (P₁ →ₗ[A] A) ⧸ LinearMap.range (dualMapL f.hom)
    exact ext_subsingleton_of_summand_left
      (ModuleCat.ofHom (LinearMap.inl Aᵐᵒᵖ C R₁)) (ModuleCat.ofHom (LinearMap.fst Aᵐᵒᵖ C R₁))
      (by apply ModuleCat.hom_ext; rfl) (ext_subsingleton_of_iso_left e.toModuleIso hprod)
  · intro hExt
    exact ⟨P₁, P₀, f, g, hf, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hex,
      fun i hi hin => ext_subsingleton_of_iso_left (cIso f) (hExt i hi hin)⟩

lemma exists_finite_free_presentation (M : ModuleCat.{u} A) [Module.Finite A M] [IsNoetherianRing A] :
    ∃ (r₁ r₀ : ℕ) (f : (Fin r₁ → A) →ₗ[A] (Fin r₀ → A)) (g : (Fin r₀ → A) →ₗ[A] M),
      Function.Surjective g ∧ Function.Exact f g := by
  obtain ⟨r₀, g, hg⟩ := Module.Finite.exists_fin' A M
  have : Module.Finite A (LinearMap.ker g) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  obtain ⟨r₁, p, hp⟩ := Module.Finite.exists_fin' A (LinearMap.ker g)
  refine ⟨r₁, r₀, (LinearMap.ker g).subtype.comp p, g, hg, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := hp ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, rfl⟩; exact (p y).2

lemma isNTorsionfree_of_iso {n : ℕ} {M N : ModuleCat.{u} A} (e : M ≅ N)
    (h : IsNTorsionfree n M) : IsNTorsionfree n N := by
  obtain ⟨P₁, P₀, f, g, hf, h1, h0, hp1, hp0, hge, hex, hExt⟩ := h
  have := h1; have := h0; have := hp1; have := hp0; have := hge
  refine ⟨P₁, P₀, f, g ≫ e.hom, by rw [← Category.assoc, hf, zero_comp], h1, h0, hp1, hp0, inferInstance, ?_, hExt⟩
  exact (ShortComplex.moduleCat_exact_iff _).mpr fun y hy => by
    have h0' : g.hom y = 0 := (ModuleCat.mono_iff_injective e.hom).mp inferInstance (by
      change (g ≫ e.hom).hom y = e.hom 0; rw [hy, map_zero])
    exact (ShortComplex.moduleCat_exact_iff _).mp hex y h0'

/-- Any finitely generated left `A`-module embedding into a finite free module is `1`-torsionfree. -/
lemma isNTorsionfree_one_of_embed_free [IsNoetherianRing A]
    (M : ModuleCat.{u} A) [Module.Finite A M]
    {k : ℕ} (ι : M →ₗ[A] (Fin k → A)) (hι : Function.Injective ι) :
    IsNTorsionfree 1 M := by
  obtain ⟨r₁, r₀, f, g, hg, hex⟩ := exists_finite_free_presentation M
  let P₁ := ModuleCat.of A (Fin r₁ → A)
  let P₀ := ModuleCat.of A (Fin r₀ → A)
  have hf0 : ModuleCat.ofHom f ≫ ModuleCat.ofHom g = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact hex.apply_apply_eq_zero x
  have hS : (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) hf0).Exact :=
    (ShortComplex.moduleCat_exact_iff _).mpr fun y hy => (hex y).mp hy
  have : Epi (ModuleCat.ofHom g) := (ModuleCat.epi_iff_surjective _).mpr hg
  refine (isNTorsionfree_iff_of_presentation (ModuleCat.ofHom f) (ModuleCat.ofHom g) hf0 hS).mpr ?_
  intro i hi hi1
  have hi_eq : i = 1 := by omega
  subst hi_eq
  let K := LinearMap.range (dualMapL f)
  let Tr := ((Fin r₁ → A) →ₗ[A] A) ⧸ K
  have hcS : (ShortComplex.mk
      (X₁ := ModuleCat.of Aᵐᵒᵖ K)
      (X₂ := ModuleCat.of Aᵐᵒᵖ ((Fin r₁ → A) →ₗ[A] A))
      (X₃ := ModuleCat.of Aᵐᵒᵖ Tr)
      (ModuleCat.ofHom K.subtype)
      (ModuleCat.ofHom K.mkQ)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact (Submodule.Quotient.mk_eq_zero K).mpr x.2)).ShortExact :=
    moduleCat_shortExact_of (X := K) (Y := (Fin r₁ → A) →ₗ[A] A) (Z := Tr)
      K.subtype K.mkQ Subtype.val_injective K.mkQ_surjective
      (fun y => ⟨fun hy => ⟨⟨y, (Submodule.Quotient.mk_eq_zero K).mp hy⟩, rfl⟩,
        by rintro ⟨⟨x, hx⟩, rfl⟩; exact (Submodule.Quotient.mk_eq_zero K).mpr hx⟩)
  have : Module.Projective Aᵐᵒᵖ ((Fin r₁ → A) →ₗ[A] A) := (rightDual_proj_finite_and_proj P₁).2
  have : Projective (ModuleCat.of Aᵐᵒᵖ ((Fin r₁ → A) →ₗ[A] A)) := inferInstance
  refine (ext_subsingleton_shift_proj_one hcS (ModuleCat.of Aᵐᵒᵖ A)).mpr fun ψ => ?_
  -- Compose `regOpEquiv ∘ ψ.hom : K →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ` with `dualMapL f : P₀* → K`.
  let dK : ((Fin r₀ → A) →ₗ[A] A) →ₗ[Aᵐᵒᵖ] K := (dualMapL f).rangeRestrict
  let ψ' : ((Fin r₀ → A) →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := regOpEquiv.toLinearMap.comp (ψ.hom.comp dK)
  obtain ⟨p₀, hp₀⟩ := (evalLRLin_bijective_of_proj (Fin r₀ → A)).2 ψ'
  have hgp₀ : g p₀ = 0 := by
    apply hι; rw [map_zero]; funext j
    let η : M →ₗ[A] A := (LinearMap.proj j).comp ι
    have h0 : dK (dualMapL g η) = 0 := Subtype.ext (LinearMap.ext fun x => by
      change η (g (f x)) = 0; rw [hex.apply_apply_eq_zero x, map_zero])
    have hval : evalLRLin (Fin r₀ → A) p₀ (dualMapL g η) = 0 := by
      rw [hp₀]; change MulOpposite.op (ψ.hom (dK (dualMapL g η))) = 0; rw [h0, map_zero]; rfl
    exact congrArg MulOpposite.unop hval
  obtain ⟨p₁, hp₁⟩ := (hex p₀).mp hgp₀
  refine ⟨ModuleCat.ofHom (regOpEquiv.symm.toLinearMap.comp (evalLRLin (Fin r₁ → A) p₁)), ?_⟩
  apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, ⟨α, rfl⟩⟩
  apply regOpEquiv.injective
  change evalLRLin (Fin r₁ → A) p₁ (dualMapL f α) = ψ' α
  change MulOpposite.op (α (f p₁)) = ψ' α
  rw [hp₁, ← hp₀]; rfl

/-- For `n ≥ 1`, `IsNTorsionfree n M` yields an exact sequence `0 → M → F₀ → F₁ → ⋯ → F_{n-1}`
    of finite free left `A`-modules. -/
lemma isNTorsionfree_exists_free_coresol [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]
    (n : ℕ) (hn : 1 ≤ n) (M : ModuleCat.{u} A) (hM : IsNTorsionfree n M) :
    ∃ (F : Fin n → ℕ)
      (ι : M →ₗ[A] (Fin (F ⟨0, by omega⟩) → A))
      (d : ∀ j : Fin (n - 1), (Fin (F ⟨j.1, by omega⟩) → A) →ₗ[A] (Fin (F ⟨j.1 + 1, by omega⟩) → A)),
      Function.Injective ι ∧
      (∀ (h2 : 2 ≤ n), Function.Exact ι (d ⟨0, by omega⟩)) ∧
      (∀ (j : ℕ) (hj : j + 2 < n), Function.Exact (d ⟨j, by omega⟩) (d ⟨j + 1, by omega⟩)) := by
  obtain ⟨P₁, P₀, f, g, hf, hP1f, hP0f, hP1p, hP0p, hge, hex, hExt⟩ := hM
  have := hP1f; have := hP0f; have := hP1p; have := hP0p; have := hge
  -- `0 → M* → P₀* → K → 0`, `0 → K → P₁* → Tr → 0`
  have hf_r : Module.Finite Aᵐᵒᵖ (P₁ →ₗ[A] A) := (rightDual_proj_finite_and_proj P₁).1
  have hp_r : Module.Projective Aᵐᵒᵖ (P₁ →ₗ[A] A) := (rightDual_proj_finite_and_proj P₁).2
  have hf0_r : Module.Finite Aᵐᵒᵖ (P₀ →ₗ[A] A) := (rightDual_proj_finite_and_proj P₀).1
  have hp0_r : Module.Projective Aᵐᵒᵖ (P₀ →ₗ[A] A) := (rightDual_proj_finite_and_proj P₀).2
  let K : Submodule Aᵐᵒᵖ (P₁ →ₗ[A] A) := LinearMap.range (dualMapL f.hom)
  let Tr := (P₁ →ₗ[A] A) ⧸ K
  have hExtQ : ∀ i : ℕ, 0 < i → i ≤ n →
      Subsingleton (Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ Tr) (ModuleCat.of Aᵐᵒᵖ A) i) :=
    fun i hi hin => ext_subsingleton_of_iso_left
      (ModuleCat.cokernelIsoRangeQuotient (rightDualMap f)).symm (hExt i hi hin)
  -- Helper: from `Ext^1(S, A) = 0` and `0 → S' → P → S → 0` with `P` finite free, `P* → S'*` is surj.
  have dual_step : ∀ (S : Type u) [AddCommGroup S] [Module Aᵐᵒᵖ S] [Module.Finite Aᵐᵒᵖ S]
      (Q : Type u) [AddCommGroup Q] [Module Aᵐᵒᵖ Q] [Module.Projective Aᵐᵒᵖ Q]
      (p : Q →ₗ[Aᵐᵒᵖ] S), Function.Surjective p →
      Subsingleton (Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ S) (ModuleCat.of Aᵐᵒᵖ A) 1) →
      ∀ (ψ : LinearMap.ker p →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ), ∃ φ : Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ, φ.comp (LinearMap.ker p).subtype = ψ := by
    intro S _ _ _ Q _ _ _ p hp hsub ψ
    let cS := ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker p).subtype) (ModuleCat.ofHom p)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact x.2)
    have hcS : cS.ShortExact := moduleCat_shortExact_of _ _ Subtype.val_injective hp
      (fun y => ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx⟩)
    obtain ⟨φ, hφ⟩ := (ext_subsingleton_shift_proj_one hcS (ModuleCat.of Aᵐᵒᵖ A)).mp hsub
      (ModuleCat.ofHom (regOpEquiv.symm.toLinearMap.comp ψ))
    refine ⟨regOpEquiv.toLinearMap.comp φ.hom, LinearMap.ext fun x => ?_⟩
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hφ) x
    exact congrArg MulOpposite.op h1
  -- Clean recursive construction of exact dual chain `Q* --d0*--> G₀* --d₁*--> ... --d_{m-1}*--> G_{m-1}*`
  -- starting from ANY finite `Aᵐᵒᵖ`-module `S`, finite projective surjection `p : Q ↠ S`,
  -- with `Ext^i(S, A) = 0` for `1 ≤ i ≤ m - 1`.
  have hstep_free : ∀ (m : ℕ) (S : Type u) [AddCommGroup S] [Module Aᵐᵒᵖ S] [Module.Finite Aᵐᵒᵖ S]
      (Q : Type u) [AddCommGroup Q] [Module Aᵐᵒᵖ Q] [Module.Finite Aᵐᵒᵖ Q] [Module.Projective Aᵐᵒᵖ Q]
      (p : Q →ₗ[Aᵐᵒᵖ] S), Function.Surjective p →
      (∀ i : ℕ, 1 ≤ i → i < m →
        Subsingleton (Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ S) (ModuleCat.of Aᵐᵒᵖ A) i)) →
      ∀ (hm : 1 ≤ m),
      ∃ (F : Fin m → ℕ)
        (d0 : (Fin (F ⟨0, by omega⟩) → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] Q)
        (d : ∀ j : Fin (m - 1), (Fin (F ⟨j.1 + 1, by omega⟩) → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] (Fin (F ⟨j.1, by omega⟩) → Aᵐᵒᵖ)),
        Function.Exact (dualMapR p) (dualMapR d0) ∧
        (∀ (h2 : 2 ≤ m), Function.Exact (dualMapR d0) (dualMapR (d ⟨0, by omega⟩))) ∧
        (∀ (j : ℕ) (hj : j + 2 < m), Function.Exact (dualMapR (d ⟨j, by omega⟩)) (dualMapR (d ⟨j + 1, by omega⟩))) ∧
        (∀ (y : Fin (F ⟨0, by omega⟩) → Aᵐᵒᵖ), p (d0 y) = 0) := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ hm; omega
    | succ m ih =>
      intro S _ _ _ Q _ _ _ _ p hp hExtS _
      have : Module.Finite Aᵐᵒᵖ (LinearMap.ker p) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      obtain ⟨r0, q0, hq0⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ (LinearMap.ker p)
      let d0 : (Fin r0 → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] Q := (LinearMap.ker p).subtype.comp q0
      have hd0_p : ∀ y, p (d0 y) = 0 := fun y => (q0 y).2
      have hex0 : Function.Exact (dualMapR p) (dualMapR d0) := fun φ => by
        constructor
        · intro hφ
          have hker : ∀ x : LinearMap.ker p, φ x.1 = 0 := fun x => by
            obtain ⟨y, hy⟩ := hq0 x
            have h0 := LinearMap.congr_fun hφ y
            change φ (q0 y).1 = 0 at h0
            rwa [hy] at h0
          let ψ : (Q ⧸ LinearMap.ker p) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := (LinearMap.ker p).liftQ φ fun x hx => hker ⟨x, hx⟩
          let eS : (Q ⧸ LinearMap.ker p) ≃ₗ[Aᵐᵒᵖ] S := p.quotKerEquivOfSurjective hp
          refine ⟨ψ.comp eS.symm.toLinearMap, LinearMap.ext fun y => ?_⟩
          have : eS.symm (p y) = (LinearMap.ker p).mkQ y := eS.injective (by simp [eS])
          change ψ (eS.symm (p y)) = φ y
          rw [this]; rfl
        · rintro ⟨η, rfl⟩
          apply LinearMap.ext; intro y
          change η (p (q0 y).1) = 0; rw [(q0 y).2, map_zero]
      cases m with
      | zero =>
        exact ⟨fun _ => r0, d0, fun j => absurd j.2 (by omega),
          hex0, fun h2 => absurd h2 (by omega), fun j hj => absurd hj (by omega), hd0_p⟩
      | succ m' =>
        have hExtK : ∀ i : ℕ, 1 ≤ i → i < m' + 1 →
            Subsingleton (Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ (LinearMap.ker p)) (ModuleCat.of Aᵐᵒᵖ A) i) := by
          intro i hi him
          let cS := ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker p).subtype) (ModuleCat.ofHom p)
            (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact x.2)
          have hcS : cS.ShortExact := moduleCat_shortExact_of _ _ Subtype.val_injective hp
            (fun y => ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx⟩)
          exact (ext_subsingleton_shift_proj_left hcS (ModuleCat.of Aᵐᵒᵖ A) hi).mp (hExtS (i + 1) (by omega) (by omega))
        obtain ⟨F', d0', d', hexK0, hexK1, hexK2, hd0'_q0⟩ :=
          ih (LinearMap.ker p) (Fin r0 → Aᵐᵒᵖ) q0 hq0 hExtK (by omega)
        let F : Fin (m' + 2) → ℕ := fun idx =>
          if _ : idx.1 = 0 then r0 else F' ⟨idx.1 - 1, by omega⟩
        let d : ∀ j : Fin (m' + 1), (Fin (F ⟨j.1 + 1, by omega⟩) → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] (Fin (F ⟨j.1, by omega⟩) → Aᵐᵒᵖ) :=
          fun j =>
            if hj : j.1 = 0 then
              by
                have hL : F ⟨j.1 + 1, by omega⟩ = F' ⟨0, by omega⟩ := by simp [F, hj]
                have hR : F ⟨j.1, by omega⟩ = r0 := by simp [F, hj]
                exact (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr hR)).toLinearMap.comp
                  (d0'.comp (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr hL.symm)).toLinearMap)
            else
              by
                have hL : F ⟨j.1 + 1, by omega⟩ = F' ⟨j.1, by omega⟩ := by simp [F]
                have hR : F ⟨j.1, by omega⟩ = F' ⟨j.1 - 1, by omega⟩ := by simp [F, hj]
                have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin (m' + 1)) = ⟨j.1, by omega⟩ :=
                  Fin.ext (show j.1 - 1 + 1 = j.1 by omega)
                exact (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr hR)).toLinearMap.comp
                  ((d' ⟨j.1 - 1, by omega⟩).comp
                    (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr (hL.trans (congrArg F' hidx.symm)).symm)).toLinearMap)
        have hex_G0 : Function.Exact (dualMapR d0) (dualMapR d0') := fun α => by
          constructor
          · intro hα
            obtain ⟨β, hβ⟩ := (hexK0 α).mp hα
            obtain ⟨φ, hφ⟩ := dual_step S Q p hp (hExtS 1 (le_refl 1) (by omega)) β
            refine ⟨φ, LinearMap.ext fun y => ?_⟩
            change φ (q0 y).1 = α y
            exact (LinearMap.congr_fun hφ (q0 y)).trans (LinearMap.congr_fun hβ y)
          · rintro ⟨φ, rfl⟩
            apply LinearMap.ext; intro y
            change φ (q0 (d0' y)).1 = 0
            rw [hd0'_q0 y, ZeroMemClass.coe_zero, map_zero]
        have hex_cong : ∀ {a1 b1 c1 a2 b2 c2 : ℕ} (ea : a1 = a2) (eb : b1 = b2) (ec : c1 = c2)
            (f1 : (Fin b2 → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] (Fin a2 → Aᵐᵒᵖ))
            (g1 : (Fin c2 → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] (Fin b2 → Aᵐᵒᵖ)),
            Function.Exact (dualMapR f1) (dualMapR g1) →
            Function.Exact
              (dualMapR ((LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr ea)).toLinearMap.comp
                (f1.comp (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr eb.symm)).toLinearMap)))
              (dualMapR ((LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr eb)).toLinearMap.comp
                (g1.comp (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr ec.symm)).toLinearMap))) := by
          intro a1 b1 c1 a2 b2 c2 ea eb ec f1 g1 hex; subst ea eb ec; exact hex
        have hd_zero : d ⟨0, by omega⟩ =
            (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr (by simp [F] : F ⟨0, by omega⟩ = r0))).toLinearMap.comp
            (d0'.comp (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr (by simp [F] : F' ⟨0, by omega⟩ = F ⟨1, by omega⟩))).toLinearMap) := rfl
        refine ⟨F, d0, d, hex0, fun _ => ?_, fun j hj => ?_, hd0_p⟩
        · rw [hd_zero]; intro α
          have h := hex_G0 α
          have hF0 : F ⟨1, by omega⟩ = F' ⟨0, by omega⟩ := by simp [F]
          have : dualMapR d0' α = 0 ↔ dualMapR ((LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr (by simp [F] : F ⟨0, by omega⟩ = r0))).toLinearMap.comp
              (d0'.comp (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr (by simp [F] : F' ⟨0, by omega⟩ = F ⟨1, by omega⟩))).toLinearMap)) α = 0 :=
            ⟨fun h0 => LinearMap.ext fun y => by
              change α (d0' (y ∘ finCongr hF0.symm)) = 0
              exact LinearMap.congr_fun h0 _,
              fun h0 => LinearMap.ext fun y => by
              have := LinearMap.congr_fun h0 (y ∘ finCongr hF0)
              exact this⟩
          exact this.symm.trans h
        · cases j with
          | zero =>
            have hL0 : F ⟨0, by omega⟩ = r0 := by simp [F]
            have hL1 : F ⟨1, by omega⟩ = F' ⟨0, by omega⟩ := by simp [F]
            have hL2 : F ⟨2, by omega⟩ = F' ⟨1, by omega⟩ := by simp [F]
            have hd0e : d ⟨0, by omega⟩ =
                (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr hL0)).toLinearMap.comp
                (d0'.comp (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr hL1.symm)).toLinearMap) := rfl
            have hd1e : d ⟨1, by omega⟩ =
                (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr hL1)).toLinearMap.comp
                ((d' ⟨0, by omega⟩).comp (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr hL2.symm)).toLinearMap) := rfl
            rw [hd0e, hd1e]
            exact hex_cong hL0 hL1 hL2 d0' (d' ⟨0, by omega⟩) (hexK1 (by omega))
          | succ k =>
            have hL0 : F ⟨k + 1, by omega⟩ = F' ⟨k, by omega⟩ := by simp [F]
            have hL1 : F ⟨k + 2, by omega⟩ = F' ⟨k + 1, by omega⟩ := by simp [F]
            have hL2 : F ⟨k + 3, by omega⟩ = F' ⟨k + 2, by omega⟩ := by simp [F]
            have hd0e : d ⟨k + 1, by omega⟩ =
                (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr hL0)).toLinearMap.comp
                ((d' ⟨k, by omega⟩).comp (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr hL1.symm)).toLinearMap) := by
              dsimp [d]
            have hd1e : d ⟨k + 2, by omega⟩ =
                (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr hL1)).toLinearMap.comp
                ((d' ⟨k + 1, by omega⟩).comp (LinearEquiv.funCongrLeft Aᵐᵒᵖ Aᵐᵒᵖ (finCongr hL2.symm)).toLinearMap) := by
              dsimp [d]
            rw [hd0e, hd1e]
            exact hex_cong hL0 hL1 hL2 (d' ⟨k, by omega⟩) (d' ⟨k + 1, by omega⟩) (hexK2 k (by omega))
  let pK : (P₀ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] K := (dualMapL f.hom).rangeRestrict
  have hpK_surj : Function.Surjective pK := fun ⟨y, hy⟩ => by
    obtain ⟨x, hx⟩ := hy; exact ⟨x, Subtype.ext hx⟩
  have hcTr_se : (ShortComplex.mk
      (X₁ := ModuleCat.of Aᵐᵒᵖ K)
      (X₂ := ModuleCat.of Aᵐᵒᵖ (P₁ →ₗ[A] A))
      (X₃ := ModuleCat.of Aᵐᵒᵖ Tr)
      (ModuleCat.ofHom K.subtype)
      (ModuleCat.ofHom K.mkQ)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact (Submodule.Quotient.mk_eq_zero K).mpr x.2)).ShortExact :=
    moduleCat_shortExact_of (X := K) (Y := P₁ →ₗ[A] A) (Z := Tr)
      K.subtype K.mkQ Subtype.val_injective K.mkQ_surjective
      (fun y => ⟨fun hy => ⟨⟨y, (Submodule.Quotient.mk_eq_zero K).mp hy⟩, rfl⟩,
        by rintro ⟨⟨x, hx⟩, rfl⟩; exact (Submodule.Quotient.mk_eq_zero K).mpr hx⟩)
  have hExtK : ∀ i : ℕ, 1 ≤ i → i < n →
      Subsingleton (Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ K) (ModuleCat.of Aᵐᵒᵖ A) i) := by
    intro i hi hin
    have : Projective (ModuleCat.of Aᵐᵒᵖ (P₁ →ₗ[A] A)) := inferInstance
    exact (ext_subsingleton_shift_proj_left hcTr_se (ModuleCat.of Aᵐᵒᵖ A) hi).mp (hExtQ (i + 1) (by omega) (by omega))
  obtain ⟨F, d0, d, hex0, hex1, hex2, hd0_pK⟩ :=
    hstep_free n K (P₀ →ₗ[A] A) pK hpK_surj hExtK hn
  let ev0 : P₀ →ₗ[A] ((P₀ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) := evalLRLin P₀
  let ev1 : P₁ →ₗ[A] ((P₁ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) := evalLRLin P₁
  have hev0 := evalLRLin_bijective_of_proj (A := A) P₀
  have hev1 := evalLRLin_bijective_of_proj (A := A) P₁
  let eF : ∀ idx : Fin n, ((Fin (F idx) → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) ≃ₗ[A] (Fin (F idx) → A) :=
    fun idx => leftDualFinEquiv (F idx)
  let δ0 : P₀ →ₗ[A] (Fin (F ⟨0, by omega⟩) → A) := (eF ⟨0, by omega⟩).toLinearMap.comp ((dualMapR d0).comp ev0)
  have hg_surj : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).mp inferInstance
  have hex_fg : Function.Exact f.hom g.hom := fun x =>
    ⟨(ShortComplex.moduleCat_exact_iff _).mp hex x,
     fun ⟨y, hy⟩ => by rw [← hy]; exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf) y⟩
  have hker_δ0 : ∀ p₀ : P₀, δ0 p₀ = 0 ↔ g.hom p₀ = 0 := fun p₀ => by
    constructor
    · intro h0
      have hd : dualMapR d0 (ev0 p₀) = 0 := (eF ⟨0, by omega⟩).injective (by simpa [δ0] using h0)
      obtain ⟨η, hη⟩ := (hex0 (ev0 p₀)).mp hd
      have : Projective (ModuleCat.of Aᵐᵒᵖ (P₁ →ₗ[A] A)) := inferInstance
      obtain ⟨ξ, hξ⟩ := (ext_subsingleton_shift_proj_one hcTr_se (ModuleCat.of Aᵐᵒᵖ A)).mp
        (hExtQ 1 (le_refl 1) hn) (ModuleCat.ofHom (regOpEquiv.symm.toLinearMap.comp η))
      obtain ⟨p₁, hp₁⟩ := hev1.2 (regOpEquiv.toLinearMap.comp ξ.hom)
      have hp0_eq : p₀ = f.hom p₁ := hev0.1 (LinearMap.ext fun α => by
        have h1 := LinearMap.congr_fun hη α
        change η (pK α) = ev0 p₀ α at h1
        have h2 := congrArg MulOpposite.op (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hξ) (pK α))
        change MulOpposite.op (ξ.hom (dualMapL f.hom α)) = η (pK α) at h2
        have h3 := LinearMap.congr_fun hp₁ (dualMapL f.hom α)
        change MulOpposite.op (α (f.hom p₁)) = MulOpposite.op (ξ.hom (dualMapL f.hom α)) at h3
        exact h1.symm.trans (h2.symm.trans h3.symm))
      rw [hp0_eq]; exact hex_fg.apply_apply_eq_zero p₁
    · intro h0
      obtain ⟨p₁, rfl⟩ := (hex_fg p₀).mp h0
      have hd : dualMapR d0 (ev0 (f.hom p₁)) = 0 := LinearMap.ext fun y => by
        change MulOpposite.op ((d0 y) (f.hom p₁)) = 0
        have hky : dualMapL f.hom (d0 y) = 0 := congrArg Subtype.val (hd0_pK y)
        change MulOpposite.op (dualMapL f.hom (d0 y) p₁) = 0
        rw [hky]; rfl
      change eF ⟨0, by omega⟩ (dualMapR d0 (ev0 (f.hom p₁))) = 0
      rw [hd, map_zero]
  let eM : (P₀ ⧸ LinearMap.ker g.hom) ≃ₗ[A] M := g.hom.quotKerEquivOfSurjective hg_surj
  let ι : M →ₗ[A] (Fin (F ⟨0, by omega⟩) → A) :=
    ((LinearMap.ker g.hom).liftQ δ0 fun p₀ hp₀ => (hker_δ0 p₀).mpr hp₀).comp eM.symm.toLinearMap
  have hι_g : ∀ p₀ : P₀, ι (g.hom p₀) = δ0 p₀ := fun p₀ => by
    have he : eM.symm (g.hom p₀) = (LinearMap.ker g.hom).mkQ p₀ := eM.injective (by simp [eM])
    dsimp [ι]
    rw [he]
    rfl
  let dd : ∀ j : Fin (n - 1), (Fin (F ⟨j.1, by omega⟩) → A) →ₗ[A] (Fin (F ⟨j.1 + 1, by omega⟩) → A) :=
    fun j => (eF ⟨j.1 + 1, by omega⟩).toLinearMap.comp
      ((dualMapR (d j)).comp (eF ⟨j.1, by omega⟩).symm.toLinearMap)
  refine ⟨F, ι, dd, ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    obtain ⟨p₀, rfl⟩ := hg_surj m
    have h0 : δ0 p₀ = 0 := (hι_g p₀).symm.trans hm
    exact (hker_δ0 p₀).mp h0
  · intro h2 x
    constructor
    · intro hx
      have h0 : dualMapR (d ⟨0, by omega⟩) ((eF ⟨0, by omega⟩).symm x) = 0 :=
        (eF ⟨1, by omega⟩).injective (by simpa [dd] using hx)
      obtain ⟨ψ, hψ⟩ := (hex1 h2 ((eF ⟨0, by omega⟩).symm x)).mp h0
      obtain ⟨p₀, hp₀⟩ := hev0.2 ψ
      refine ⟨g.hom p₀, ?_⟩
      rw [hι_g p₀]
      change eF ⟨0, by omega⟩ (dualMapR d0 (ev0 p₀)) = x
      rw [hp₀, hψ, (eF ⟨0, by omega⟩).apply_symm_apply]
    · rintro ⟨m, rfl⟩
      obtain ⟨p₀, rfl⟩ := hg_surj m
      rw [hι_g p₀]
      change eF ⟨1, by omega⟩ (dualMapR (d ⟨0, by omega⟩) ((eF ⟨0, by omega⟩).symm (eF ⟨0, by omega⟩ (dualMapR d0 (ev0 p₀))))) = 0
      rw [(eF ⟨0, by omega⟩).symm_apply_apply]
      have h0 := (hex1 h2).apply_apply_eq_zero (ev0 p₀)
      change dualMapR (d ⟨0, by omega⟩) (dualMapR d0 (ev0 p₀)) = 0 at h0
      rw [h0, map_zero]
  · intro j hj x
    constructor
    · intro hx
      have h0 : dualMapR (d ⟨j + 1, by omega⟩) ((eF ⟨j + 1, by omega⟩).symm x) = 0 :=
        (eF ⟨j + 2, by omega⟩).injective (by simpa [dd] using hx)
      obtain ⟨ψ, hψ⟩ := (hex2 j hj ((eF ⟨j + 1, by omega⟩).symm x)).mp h0
      refine ⟨eF ⟨j, by omega⟩ ψ, ?_⟩
      change eF ⟨j + 1, by omega⟩ (dualMapR (d ⟨j, by omega⟩) ((eF ⟨j, by omega⟩).symm (eF ⟨j, by omega⟩ ψ))) = x
      rw [(eF ⟨j, by omega⟩).symm_apply_apply, hψ, (eF ⟨j + 1, by omega⟩).apply_symm_apply]
    · rintro ⟨y, rfl⟩
      change eF ⟨j + 2, by omega⟩ (dualMapR (d ⟨j + 1, by omega⟩) ((eF ⟨j + 1, by omega⟩).symm
        (eF ⟨j + 1, by omega⟩ (dualMapR (d ⟨j, by omega⟩) ((eF ⟨j, by omega⟩).symm y))))) = 0
      rw [(eF ⟨j + 1, by omega⟩).symm_apply_apply, (hex2 j hj).apply_apply_eq_zero, map_zero]

end Torsionfree

section ARExist

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656

universe u

variable {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A]

/-! ### Helper for powers of `linToKL` and finite-dimensional annihilators -/

lemma linToKL_pow {M : Type u} [AddCommGroup M] [Module A M]
    (f : M →ₗ[A] M) (n : ℕ) (x : M) :
    (linToKL (K₀ := K₀) f ^ n) x = (f ^ n) x := by
  letI := kModL K₀ A M
  haveI := kModL_tower K₀ A M
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ih]; rfl

/-- Finite-dimensional annihilator lemma: a linear functional vanishing on `ker T` factors
    through `T`. -/
lemma exists_factor_of_ker_annih {V W : Type u}
    [AddCommGroup V] [Module K₀ V] [AddCommGroup W] [Module K₀ W]
    (T : W →ₗ[K₀] V) (ψ : W →ₗ[K₀] K₀)
    (hψ : ∀ w : W, T w = 0 → ψ w = 0) :
    ∃ φ : V →ₗ[K₀] K₀, ψ = φ.comp T := by
  let ψq : (W ⧸ LinearMap.ker T) →ₗ[K₀] K₀ :=
    Submodule.liftQ (LinearMap.ker T) ψ fun w hw => hψ w hw
  let φ0 : LinearMap.range T →ₗ[K₀] K₀ := ψq.comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨s, hs⟩ := Submodule.exists_isCompl (LinearMap.range T)
  let p : V →ₗ[K₀] LinearMap.range T := Submodule.projectionOnto _ _ hs
  refine ⟨φ0.comp p, LinearMap.ext fun w => ?_⟩
  have hp : p (T w) = ⟨T w, ⟨w, rfl⟩⟩ := Submodule.projectionOnto_apply_left hs ⟨T w, ⟨w, rfl⟩⟩
  have hq : T.quotKerEquivRange.symm ⟨T w, ⟨w, rfl⟩⟩ = Submodule.Quotient.mk w :=
    T.quotKerEquivRange.injective (by
      rw [T.quotKerEquivRange.apply_symm_apply]
      exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk T w).symm)
  change ψ w = ψq (T.quotKerEquivRange.symm (p (T w)))
  rw [hp, hq]; rfl

/-- Finite-dimensional linear functional separating a vector from a subspace not containing it. -/
lemma exists_functional_eq_one_of_not_mem {V : Type u}
    [AddCommGroup V] [Module K₀ V] (W : Submodule K₀ V) (v : V) (hv : v ∉ W) :
    ∃ β : V →ₗ[K₀] K₀, (∀ w ∈ W, β w = 0) ∧ β v = 1 := by
  let q : V →ₗ[K₀] V ⧸ W := W.mkQ
  have hqv : q v ≠ 0 := fun h => hv ((Submodule.Quotient.mk_eq_zero W).mp h)
  let L : Submodule K₀ (V ⧸ W) := K₀ ∙ q v
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
  let p : (V ⧸ W) →ₗ[K₀] L := Submodule.projectionOnto L C hC
  let e : K₀ ≃ₗ[K₀] L := LinearEquiv.ofBijective
    { toFun := fun c => ⟨c • q v, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (add_smul a b (q v))
      map_smul' := fun a b => Subtype.ext (mul_smul a b (q v)) }
    ⟨fun a b h => smul_left_injective K₀ hqv (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by
       obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
       exact ⟨c, rfl⟩⟩
  refine ⟨e.symm.toLinearMap.comp (p.comp q), fun w hw => ?_, ?_⟩
  · have hqw : q w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    change e.symm (p (q w)) = 0
    rw [hqw, map_zero, map_zero]
  · change e.symm (p (q v)) = 1
    have h1 : p (q v) = e 1 := by
      have hmem : q v ∈ L := Submodule.mem_span_singleton.mpr ⟨1, one_smul K₀ (q v)⟩
      have := Submodule.projectionOnto_apply_left hC ⟨q v, hmem⟩
      exact this.trans (Subtype.ext (one_smul K₀ (q v)).symm)
    rw [h1, e.symm_apply_apply]

/-! ### Indecomposability and Fitting's lemma -/

def IsIndecMod (M : Type u) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ e : M →ₗ[A] M, e.comp e = e → e = 0 ∨ e = LinearMap.id

/-- Fitting decomposition for any endomorphism of a finite-dimensional left `A`-module. -/
lemma fitting_decomp [FiniteDimensional K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (f : M →ₗ[A] M) :
    let _ := kModL K₀ A M
    have _ := kModL_tower K₀ A M
    let k := Module.finrank K₀ M
    (f ^ k).range ⊓ (f ^ k).ker = ⊥ ∧
    (f ^ k).range ⊔ (f ^ k).ker = ⊤ ∧
    ∀ x : M, ∃! p : (f ^ k).range × (f ^ k).ker, p.1.1 + p.2.1 = x := by
  letI := kModL K₀ A M
  haveI := kModL_tower K₀ A M
  haveI : Module.Finite K₀ M := (finite_k_iff_finite_A (K₀ := K₀) M).mpr inferInstance
  let fk : M →ₗ[K₀] M := linToKL (K₀ := K₀) f
  let k := Module.finrank K₀ M
  have hker_stab : ∀ m : ℕ, k ≤ m → LinearMap.ker (fk ^ m) = LinearMap.ker (fk ^ k) := by
    have hmono : Monotone (fun n : ℕ => LinearMap.ker (fk ^ n)) := fun a b hab x hx => by
      change (fk ^ b) x = 0
      rw [show b = (b - a) + a by omega, pow_add, Module.End.mul_apply,
        show (fk ^ a) x = 0 from hx, map_zero]
    have hstep : ∀ n : ℕ, LinearMap.ker (fk ^ (n + 1)) = LinearMap.ker (fk ^ n) →
        ∀ m : ℕ, n ≤ m → LinearMap.ker (fk ^ m) = LinearMap.ker (fk ^ n) := fun n hn m hm => by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        apply le_antisymm ?_ (hmono (by omega))
        intro x hx
        have h1 : fk x ∈ LinearMap.ker (fk ^ m) := by
          change (fk ^ m) (fk x) = 0
          rw [← Module.End.mul_apply, ← pow_succ]; exact hx
        rw [ih] at h1
        have h2 : x ∈ LinearMap.ker (fk ^ (n + 1)) := by
          change (fk ^ (n + 1)) x = 0
          rw [pow_succ, Module.End.mul_apply]; exact h1
        rwa [hn] at h2
    by_contra h
    push Not at h
    obtain ⟨m, hm, hne⟩ := h
    have hstrict : ∀ j : ℕ, j ≤ k → LinearMap.ker (fk ^ j) < LinearMap.ker (fk ^ (j + 1)) := fun j hj => by
      refine lt_of_le_of_ne (hmono (by omega)) fun heq => ?_
      exact hne (hstep j heq.symm m (by omega) |>.trans (hstep j heq.symm k hj).symm)
    have hdim_ge : ∀ j : ℕ, j ≤ k + 1 → j ≤ Module.finrank K₀ (LinearMap.ker (fk ^ j)) := fun j hj => by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict j (by omega))
        have := ih (by omega); omega
    have h1 := hdim_ge (k + 1) le_rfl
    have h2 := Submodule.finrank_le (LinearMap.ker (fk ^ (k + 1)))
    omega
  have hK_eq : LinearMap.ker (fk ^ (k + k)) = LinearMap.ker (fk ^ k) := hker_stab (k + k) (by omega)
  let Im : Submodule A M := (f ^ k).range
  let Ker : Submodule A M := (f ^ k).ker
  have hdisj : Im ⊓ Ker = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨⟨y, hy⟩, hxK⟩ => by
    have hy2 : y ∈ LinearMap.ker (fk ^ (k + k)) := by
      change (fk ^ (k + k)) y = 0
      rw [pow_add, Module.End.mul_apply, linToKL_pow (K₀ := K₀) f k, linToKL_pow (K₀ := K₀) f k, hy]
      exact hxK
    rw [hK_eq] at hy2
    have hfy : (f ^ k) y = 0 := by rw [← linToKL_pow (K₀ := K₀) f k]; exact hy2
    exact hy.symm.trans hfy
  have hIm_eq : Im.restrictScalars K₀ = (fk ^ k).range := by
    ext x; constructor
    · rintro ⟨y, hy⟩; exact ⟨y, by rw [linToKL_pow (K₀ := K₀) f k]; exact hy⟩
    · rintro ⟨y, hy⟩; exact ⟨y, by rw [← linToKL_pow (K₀ := K₀) f k]; exact hy⟩
  have hKer_eq : Ker.restrictScalars K₀ = (fk ^ k).ker := by
    ext x; change (f ^ k) x = 0 ↔ (fk ^ k) x = 0
    rw [linToKL_pow (K₀ := K₀) f k]
  have hsup : Im ⊔ Ker = ⊤ := by
    have hdim_sum : Module.finrank K₀ (Im.restrictScalars K₀) +
        Module.finrank K₀ (Ker.restrictScalars K₀) = Module.finrank K₀ M := by
      rw [hIm_eq, hKer_eq]
      exact LinearMap.finrank_range_add_finrank_ker (fk ^ k)
    have hdim_inf : Module.finrank K₀ (Im.restrictScalars K₀ ⊓ Ker.restrictScalars K₀ : Submodule K₀ M) = 0 := by
      have hsub : Im.restrictScalars K₀ ⊓ Ker.restrictScalars K₀ = ⊥ := by
        ext x; change x ∈ Im ⊓ Ker ↔ x = 0; rw [hdisj]; rfl
      rw [hsub]; exact finrank_bot K₀ M
    have hdim_sup : Module.finrank K₀ (Im.restrictScalars K₀ ⊔ Ker.restrictScalars K₀ : Submodule K₀ M) +
        Module.finrank K₀ (Im.restrictScalars K₀ ⊓ Ker.restrictScalars K₀ : Submodule K₀ M) =
        Module.finrank K₀ (Im.restrictScalars K₀) + Module.finrank K₀ (Ker.restrictScalars K₀) :=
      Submodule.finrank_sup_add_finrank_inf_eq (Im.restrictScalars K₀) (Ker.restrictScalars K₀)
    have htop : Im.restrictScalars K₀ ⊔ Ker.restrictScalars K₀ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by omega)
    ext x; exact ⟨fun _ => trivial, fun _ => by
      have hx : x ∈ Im.restrictScalars K₀ ⊔ Ker.restrictScalars K₀ := htop ▸ trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
      exact Submodule.mem_sup.mpr ⟨a, ha, b, hb, hab⟩⟩
  refine ⟨hdisj, hsup, fun x => ?_⟩
  have hx : x ∈ Im ⊔ Ker := hsup ▸ trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab, fun ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab' => ?_⟩
  change a' + b' = x at hab'
  have hd : a' - a ∈ Im ⊓ Ker := ⟨Im.sub_mem ha' ha, by
    have heq : a' - a = b - b' := by
      have h1 : a' + b' = a + b := hab'.trans hab.symm
      calc a' - a = (a' + b') - a - b' := by abel
        _ = (a + b) - a - b' := by rw [h1]
        _ = b - b' := by abel
    rw [heq]; exact Ker.sub_mem hb hb'⟩
  rw [hdisj] at hd
  have hae : a' = a := sub_eq_zero.mp hd
  have hbe : b' = b := by
    rw [hae] at hab'; exact add_left_cancel (hab'.trans hab.symm)
  exact Prod.ext (Subtype.ext hae) (Subtype.ext hbe)

/-- Fitting's lemma: the endomorphism ring of a finite-dimensional indecomposable module is local. -/
lemma fitting_local [FiniteDimensional K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hM : IsIndecMod (A := A) M) :
    (∀ f : M →ₗ[A] M, Function.Bijective f ∨ ∃ k : ℕ, f ^ k = 0) ∧
    (∀ f g : M →ₗ[A] M, ¬ Function.Bijective f → ¬ Function.Bijective g →
      ¬ Function.Bijective (f + g)) := by
  let _ := kModL K₀ A M
  have _ := kModL_tower K₀ A M
  have _ : Module.Finite K₀ M := (finite_k_iff_finite_A (K₀ := K₀) M).mpr inferInstance
  have hbij_or_nil : ∀ f : M →ₗ[A] M, Function.Bijective f ∨ ∃ k : ℕ, f ^ k = 0 := fun f => by
    let k := Module.finrank K₀ M
    obtain ⟨_, _, hdec⟩ := fitting_decomp (K₀ := K₀) M f
    choose pr hpr_eq hpr_uniq using hdec
    let e : M →ₗ[A] M :=
      { toFun := fun x => (pr x).1.1
        map_add' := fun x y => by
          have := hpr_uniq (x + y) ((pr x).1 + (pr y).1, (pr x).2 + (pr y).2) (by
            have hx : (pr x).1.1 + (pr x).2.1 = x := hpr_eq x
            have hy : (pr y).1.1 + (pr y).2.1 = y := hpr_eq y
            change ((pr x).1.1 + (pr y).1.1) + ((pr x).2.1 + (pr y).2.1) = x + y
            conv_rhs => rw [← hx, ← hy]
            abel)
          exact congrArg (fun p => p.1.1) this.symm
        map_smul' := fun r x => by
          have := hpr_uniq (r • x) (r • (pr x).1, r • (pr x).2) (by
            change r • (pr x).1.1 + r • (pr x).2.1 = r • x
            rw [← smul_add, hpr_eq x])
          exact congrArg (fun p => p.1.1) this.symm }
    have he_idem : e.comp e = e := LinearMap.ext fun x => by
      have := hpr_uniq (pr x).1.1 ((pr x).1, 0) (add_zero _)
      exact congrArg (fun p => p.1.1) this.symm
    rcases hM.2 e he_idem with he0 | heid
    · right; refine ⟨k, LinearMap.ext fun x => ?_⟩
      have h1 : (pr ((f ^ k) x)).1.1 = 0 := LinearMap.congr_fun he0 ((f ^ k) x)
      have h2 := hpr_uniq ((f ^ k) x) (⟨(f ^ k) x, ⟨x, rfl⟩⟩, 0) (add_zero _)
      have : (f ^ k) x = (pr ((f ^ k) x)).1.1 := congrArg (fun p => p.1.1) h2
      exact this.trans h1
    · left
      let fk : M →ₗ[K₀] M := linToKL (K₀ := K₀) (A := A) f
      have hinj : Function.Injective fk := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        have hxk : x ∈ (f ^ k).ker := by
          change (f ^ k) x = 0
          cases hk : k with
          | zero =>
            have hsub : Subsingleton M := Module.finrank_zero_iff.mp hk
            exact absurd hsub (not_subsingleton_iff_nontrivial.mpr hM.1)
          | succ k' =>
            rw [← linToKL_pow (K₀ := K₀) f (k' + 1), pow_succ, Module.End.mul_apply, hx, map_zero]
        have h1 : (pr x).1.1 = x := LinearMap.congr_fun heid x
        have h2 := hpr_uniq x (0, ⟨x, hxk⟩) (zero_add _)
        exact h1.symm.trans (congrArg (fun p => p.1.1) h2.symm)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨hbij_or_nil, fun f g hf hg hfg => ?_⟩
  let u : M ≃ₗ[A] M := LinearEquiv.ofBijective (f + g) hfg
  let f' : M →ₗ[A] M := u.symm.toLinearMap.comp f
  let g' : M →ₗ[A] M := u.symm.toLinearMap.comp g
  have hnf' : ¬ Function.Bijective f' := fun h => hf (by
    have : f = u.toLinearMap.comp f' := LinearMap.ext fun x => (u.apply_symm_apply (f x)).symm
    rw [this]; exact u.bijective.comp h)
  have hng' : ¬ Function.Bijective g' := fun h => hg (by
    have : g = u.toLinearMap.comp g' := LinearMap.ext fun x => (u.apply_symm_apply (g x)).symm
    rw [this]; exact u.bijective.comp h)
  obtain ⟨k, hk⟩ := (hbij_or_nil f').resolve_left hnf'
  have hsum_id : f' + g' = LinearMap.id := LinearMap.ext fun x => by
    change u.symm (f x) + u.symm (g x) = x
    rw [← map_add]; exact u.symm_apply_apply x
  have hge : g' = 1 - f' := eq_sub_of_add_eq' hsum_id
  let invG : M →ₗ[A] M := ∑ i ∈ Finset.range k, f' ^ i
  have hL : g' * invG = 1 := by
    rw [hge]
    have htel : (f' - 1) * invG = f' ^ k - 1 := mul_geom_sum f' k
    have : (1 - f') * invG = 1 - f' ^ k := by
      rw [show (1 - f') = -(f' - 1) by abel, neg_mul, htel, neg_sub]
    rw [this, show f' ^ k = 0 from hk, sub_zero]
  have hR : invG * g' = 1 := by
    rw [hge]
    have htel : invG * (f' - 1) = f' ^ k - 1 := geom_sum_mul f' k
    have : invG * (1 - f') = 1 - f' ^ k := by
      rw [show (1 - f') = -(f' - 1) by abel, mul_neg, htel, neg_sub]
    rw [this, show f' ^ k = 0 from hk, sub_zero]
  exact hng' ⟨fun x y h => by
    have := congrArg invG h
    change (invG * g') x = (invG * g') y at this
    simpa [hR] using this,
    fun y => ⟨invG y, by change (g' * invG) y = y; simp [hL]⟩⟩

/-! ### Direct-summand cancellation for finite-dimensional modules -/

private def idempSplitEquiv {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    (e : M →ₗ[R] M) (he : e.comp e = e) :
    M ≃ₗ[R] (e.range × e.ker) where
  toFun x := (⟨e x, ⟨x, rfl⟩⟩, ⟨x - e x, by
    change e (x - e x) = 0; rw [map_sub]
    have : e (e x) = e x := LinearMap.congr_fun he x
    rw [this, sub_self]⟩)
  invFun p := p.1.1 + p.2.1
  left_inv x := add_sub_cancel (e x) x
  right_inv := fun ⟨⟨_, ⟨y, rfl⟩⟩, ⟨z, hz⟩⟩ => by
    have hey : e (e y) = e y := LinearMap.congr_fun he y
    have h1 : e (e y + z) = e y := by rw [map_add, hey, show e z = 0 from hz, add_zero]
    refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
    change (e y + z) - e (e y + z) = z
    rw [h1]; abel
  map_add' x y := Prod.ext (Subtype.ext (map_add e x y)) (Subtype.ext (by
    change (x + y) - e (x + y) = (x - e x) + (y - e y); rw [map_add]; abel))
  map_smul' r x := Prod.ext (Subtype.ext (map_smul e r x)) (Subtype.ext (by
    change r • x - e (r • x) = r • (x - e x); rw [map_smul, smul_sub]))

private noncomputable def schurCancel {R M X Y : Type u} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (φ : (M × X) ≃ₗ[R] (M × Y))
    (ha : Function.Bijective (fun m : M => (φ (m, 0)).1)) :
    X ≃ₗ[R] Y :=
  let a : M →ₗ[R] M := (LinearMap.fst R M Y).comp (φ.toLinearMap.comp (LinearMap.inl R M X))
  let u : M ≃ₗ[R] M := LinearEquiv.ofBijective a ha
  { toFun := fun x => (φ (-u.symm (φ (0, x)).1, x)).2
    invFun := fun y => (φ.symm (0, y)).2
    left_inv := fun x => by
      have hfst : (φ (-u.symm (φ (0, x)).1, x)).1 = 0 := by
        have hsp : (-u.symm (φ (0, x)).1, x) = (-u.symm (φ (0, x)).1, (0 : X)) + (0, x) := by
          ext <;> simp
        rw [hsp, map_add, Prod.fst_add,
          show φ (-u.symm (φ (0, x)).1, (0 : X)) = -φ (u.symm (φ (0, x)).1, (0 : X)) from
            (congrArg φ (show (-u.symm (φ (0, x)).1, (0 : X)) = -(u.symm (φ (0, x)).1, (0 : X)) from
              Prod.ext rfl neg_zero.symm)).trans (map_neg φ _),
          Prod.fst_neg]
        change -(u (u.symm (φ (0, x)).1)) + (φ (0, x)).1 = 0
        rw [u.apply_symm_apply, neg_add_cancel]
      have heq : (0, (φ (-u.symm (φ (0, x)).1, x)).2) = φ (-u.symm (φ (0, x)).1, x) :=
        Prod.ext hfst.symm rfl
      change (φ.symm (0, (φ (-u.symm (φ (0, x)).1, x)).2)).2 = x
      rw [heq, φ.symm_apply_apply]
    right_inv := fun y => by
      let m := (φ.symm (0, y)).1
      let x := (φ.symm (0, y)).2
      have hφ : φ (m, x) = (0, y) := φ.apply_symm_apply (0, y)
      have hm : m = -u.symm (φ (0, x)).1 := by
        have hsp : (m, x) = (m, (0 : X)) + (0, x) := by ext <;> simp
        have h1 : u m + (φ (0, x)).1 = 0 := by
          have := congrArg Prod.fst hφ
          rw [hsp, map_add, Prod.fst_add] at this; exact this
        have h2 : u m = -(φ (0, x)).1 := eq_neg_of_add_eq_zero_left h1
        apply u.injective; rw [h2, map_neg, u.apply_symm_apply]
      change (φ (-u.symm (φ (0, x)).1, x)).2 = y
      rw [← hm, hφ]
    map_add' := fun x1 x2 => by
      have harg : (-u.symm (φ (0, x1 + x2)).1, x1 + x2) =
          (-u.symm (φ (0, x1)).1, x1) + (-u.symm (φ (0, x2)).1, x2) := by
        refine Prod.ext ?_ rfl
        have h0 : ((0 : M), x1 + x2) = (0, x1) + (0, x2) := by ext <;> simp
        change -u.symm (φ (0, x1 + x2)).1 = -u.symm (φ (0, x1)).1 + -u.symm (φ (0, x2)).1
        rw [h0, map_add, Prod.fst_add, map_add]; abel
      rw [harg, map_add]; rfl
    map_smul' := fun r x => by
      have harg : (-u.symm (φ (0, r • x)).1, r • x) = r • (-u.symm (φ (0, x)).1, x) := by
        refine Prod.ext ?_ rfl
        have h0 : ((0 : M), r • x) = r • (0, x) := by ext <;> simp
        change -u.symm (φ (0, r • x)).1 = r • (-u.symm (φ (0, x)).1)
        rw [h0, map_smul, Prod.smul_fst, map_smul, smul_neg]
      rw [harg, map_smul]; rfl }

/-- Cancellation of finite-dimensional direct summands over a finite-dimensional algebra. -/
lemma cancel_direct_summand [FiniteDimensional K₀ A] :
    ∀ (d : ℕ) (M X Y : Type u)
      [AddCommGroup M] [Module A M] [Module.Finite A M]
      [AddCommGroup X] [Module A X] [Module.Finite A X]
      [AddCommGroup Y] [Module A Y] [Module.Finite A Y],
      @Module.finrank K₀ M _ _ (kModL K₀ A M) ≤ d →
      Nonempty ((M × X) ≃ₗ[A] (M × Y)) →
      Nonempty (X ≃ₗ[A] Y) := by
  intro d
  induction d with
  | zero =>
    intro M X Y _ _ _ _ _ _ _ _ _ hd ⟨f⟩
    let _ := kModL K₀ A M
    have _ := kModL_tower K₀ A M
    have _ : Module.Finite K₀ M := (finite_k_iff_finite_A (K₀ := K₀) M).mpr inferInstance
    have hsub : Subsingleton M := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    exact ⟨{
      toFun := fun x => (f (0, x)).2
      invFun := fun y => (f.symm (0, y)).2
      left_inv := fun x => by
        have : (0, (f (0, x)).2) = f (0, x) := Prod.ext (Subsingleton.elim _ _) rfl
        change (f.symm (0, (f (0, x)).2)).2 = x
        rw [this, f.symm_apply_apply]
      right_inv := fun y => by
        have : (0, (f.symm (0, y)).2) = f.symm (0, y) := Prod.ext (Subsingleton.elim _ _) rfl
        change (f (0, (f.symm (0, y)).2)).2 = y
        rw [this, f.apply_symm_apply]
      map_add' := fun x1 x2 => by
        have : ((0 : M), x1 + x2) = (0, x1) + (0, x2) := by ext <;> simp
        rw [this, map_add]; rfl
      map_smul' := fun r x => by
        have : ((0 : M), r • x) = r • (0, x) := by ext <;> simp
        rw [this, map_smul]; rfl }⟩
  | succ d ih =>
    intro M X Y _ _ _ _ _ _ _ _ _ hd ⟨f⟩
    let _ := kModL K₀ A M
    have _ := kModL_tower K₀ A M
    have _ : Module.Finite K₀ M := (finite_k_iff_finite_A (K₀ := K₀) M).mpr inferInstance
    by_cases hsub : Subsingleton M
    · exact ih M X Y (by rw [Module.finrank_zero_of_subsingleton]; omega) ⟨f⟩
    have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
    by_cases hind : IsIndecMod (A := A) M
    · let α : M →ₗ[A] M := (LinearMap.fst A M Y).comp (f.toLinearMap.comp (LinearMap.inl A M X))
      let γ : M →ₗ[A] Y := (LinearMap.snd A M Y).comp (f.toLinearMap.comp (LinearMap.inl A M X))
      let α' : M →ₗ[A] M := (LinearMap.fst A M X).comp (f.symm.toLinearMap.comp (LinearMap.inl A M Y))
      let β' : Y →ₗ[A] M := (LinearMap.fst A M X).comp (f.symm.toLinearMap.comp (LinearMap.inr A M Y))
      have hsum : α'.comp α + β'.comp γ = LinearMap.id := LinearMap.ext fun m => by
        have hsp : f (m, 0) = (α m, 0) + (0, γ m) := by ext <;> simp [α, γ]
        have h1 : f.symm (f (m, 0)) = (m, 0) := f.symm_apply_apply (m, 0)
        rw [hsp, map_add] at h1
        exact congrArg Prod.fst h1
      have hfit := (fitting_local (K₀ := K₀) M hind).2
      have hor : Function.Bijective (α'.comp α) ∨ Function.Bijective (β'.comp γ) := by
        by_contra h
        push Not at h
        have := hfit _ _ h.1 h.2
        rw [hsum] at this
        exact this Function.bijective_id
      rcases hor with hα | hγ
      · have hα_inj : Function.Injective (linToKL (K₀ := K₀) α) := fun m1 m2 h =>
          hα.1 (congrArg α' h)
        have hα_bij : Function.Bijective α :=
          ⟨hα_inj, LinearMap.injective_iff_surjective.mp hα_inj⟩
        exact ⟨schurCancel f hα_bij⟩
      · let u : M ≃ₗ[A] M := LinearEquiv.ofBijective (β'.comp γ) hγ
        let r : Y →ₗ[A] M := u.symm.toLinearMap.comp β'
        have hrγ : ∀ m : M, r (γ m) = m := fun m => u.symm_apply_apply m
        let eY : Y ≃ₗ[A] (M × r.ker) :=
          { toFun := fun y => (r y, ⟨y - γ (r y), by
              change r (y - γ (r y)) = 0; rw [map_sub, hrγ, sub_self]⟩)
            invFun := fun p => γ p.1 + p.2.1
            left_inv := fun y => add_sub_cancel (γ (r y)) y
            right_inv := fun ⟨m, ⟨z, hz⟩⟩ => by
              have h1 : r (γ m + z) = m := by rw [map_add, hrγ, show r z = 0 from hz, add_zero]
              refine Prod.ext h1 (Subtype.ext ?_)
              change (γ m + z) - γ (r (γ m + z)) = z
              rw [h1]; abel
            map_add' := fun y1 y2 => Prod.ext (map_add r y1 y2) (Subtype.ext (by
              change (y1 + y2) - γ (r (y1 + y2)) = (y1 - γ (r y1)) + (y2 - γ (r y2))
              rw [map_add, map_add]; abel))
            map_smul' := fun c y => Prod.ext (map_smul r c y) (Subtype.ext (by
              change c • y - γ (r (c • y)) = c • (y - γ (r y))
              rw [map_smul, map_smul, smul_sub])) }
        let swapMY : (M × (M × r.ker)) ≃ₗ[A] (M × (M × r.ker)) :=
          { toFun := fun p => (p.2.1, (p.1, p.2.2))
            invFun := fun p => (p.2.1, (p.1, p.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let φ : (M × X) ≃ₗ[A] (M × (M × r.ker)) :=
          f.trans (((LinearEquiv.refl A M).prodCongr eY).trans swapMY)
        have ha : Function.Bijective (fun m : M => (φ (m, 0)).1) := by
          have : (fun m : M => (φ (m, 0)).1) = id := funext fun m => hrγ m
          rw [this]; exact Function.bijective_id
        exact ⟨(schurCancel φ ha).trans eY.symm⟩
    · simp only [IsIndecMod, hnt, true_and, not_forall, not_or] at hind
      obtain ⟨e, he, he0, he1⟩ := hind
      let eM := idempSplitEquiv e he
      haveI : Module.Finite A e.range := Module.Finite.of_surjective e.rangeRestrict e.surjective_rangeRestrict
      let qker : M →ₗ[A] e.ker := (LinearMap.id - e).codRestrict e.ker fun m => by
        change e (m - e m) = 0; rw [map_sub, show e (e m) = e m from LinearMap.congr_fun he m, sub_self]
      haveI : Module.Finite A e.ker :=
        Module.Finite.of_surjective qker
          (fun ⟨z, hz⟩ => ⟨z, Subtype.ext (by change z - e z = z; rw [show e z = 0 from hz, sub_zero])⟩)
      have hdim_sum : @Module.finrank K₀ e.range _ _ (kModL K₀ A e.range) +
          @Module.finrank K₀ e.ker _ _ (kModL K₀ A e.ker) =
          @Module.finrank K₀ M _ _ (kModL K₀ A M) :=
        LinearMap.finrank_range_add_finrank_ker (linToKL (K₀ := K₀) e)
      have hpos_r : 0 < @Module.finrank K₀ e.range _ _ (kModL K₀ A e.range) := by
        by_contra h0
        have hs : Subsingleton e.range := by
          letI := kModL K₀ A e.range; haveI := kModL_tower K₀ A e.range
          haveI : Module.Finite K₀ e.range := (finite_k_iff_finite_A (K₀ := K₀) e.range).mpr inferInstance
          exact Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
        exact he0 (LinearMap.ext fun m => congrArg Subtype.val (Subsingleton.elim (⟨e m, ⟨m, rfl⟩⟩ : e.range) 0))
      have hpos_k : 0 < @Module.finrank K₀ e.ker _ _ (kModL K₀ A e.ker) := by
        by_contra h0
        have hs : Subsingleton e.ker := by
          letI := kModL K₀ A e.ker; haveI := kModL_tower K₀ A e.ker
          haveI : Module.Finite K₀ e.ker := (finite_k_iff_finite_A (K₀ := K₀) e.ker).mpr inferInstance
          exact Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
        exact he1 (LinearMap.ext fun m => by
          have hmem : m - e m ∈ e.ker := by
            change e (m - e m) = 0; rw [map_sub, show e (e m) = e m from LinearMap.congr_fun he m, sub_self]
          have := congrArg Subtype.val (Subsingleton.elim (⟨m - e m, hmem⟩ : e.ker) 0)
          exact (sub_eq_zero.mp this).symm)
      have hfin_prod : ∀ {U V : Type u} [AddCommGroup U] [Module A U] [Module.Finite A U]
          [AddCommGroup V] [Module A V] [Module.Finite A V], Module.Finite A (U × V) := by
        intro U V _ _ _ _ _ _
        obtain ⟨nu, pu, hpu⟩ := Module.Finite.exists_fin' A U
        obtain ⟨nv, pv, hpv⟩ := Module.Finite.exists_fin' A V
        let q : (Fin (nu + nv) → A) →ₗ[A] (U × V) :=
          { toFun := fun w => (pu (fun i => w (Fin.castAdd nv i)), pv (fun j => w (Fin.natAdd nu j)))
            map_add' := fun w1 w2 => Prod.ext (map_add pu _ _) (map_add pv _ _)
            map_smul' := fun r w => Prod.ext (map_smul pu r _) (map_smul pv r _) }
        refine Module.Finite.of_surjective q fun ⟨u, v⟩ => ?_
        obtain ⟨a, rfl⟩ := hpu u; obtain ⟨b, rfl⟩ := hpv v
        refine ⟨Fin.addCases a b, Prod.ext ?_ ?_⟩
        · change pu (fun i => Fin.addCases a b (Fin.castAdd nv i)) = pu a
          simp [Fin.addCases_left]
        · change pv (fun j => Fin.addCases a b (Fin.natAdd nu j)) = pv b
          simp [Fin.addCases_right]
      haveI : Module.Finite A (e.ker × X) := hfin_prod
      haveI : Module.Finite A (e.ker × Y) := hfin_prod
      let f' : (e.range × (e.ker × X)) ≃ₗ[A] (e.range × (e.ker × Y)) :=
        ((LinearEquiv.prodAssoc A e.range e.ker X).symm).trans
          ((eM.symm.prodCongr (LinearEquiv.refl A X)).trans
            (f.trans ((eM.prodCongr (LinearEquiv.refl A Y)).trans
              (LinearEquiv.prodAssoc A e.range e.ker Y))))
      have ⟨g⟩ := ih e.range (e.ker × X) (e.ker × Y) (by omega) ⟨f'⟩
      exact ih e.ker X Y (by omega) ⟨g⟩

/-! ### Duality preservation between projective and injective finite-dimensional modules -/

lemma finite_dualL {M : Type u} [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M]
    [Module.Finite K₀ M] : Module.Finite K₀ (DualL K₀ A M) :=
  let e : DualL K₀ A M ≃ₗ[K₀] (M →ₗ[K₀] K₀) :=
    { toFun := fun φ => ⟨⟨φ, φ.map_add'⟩, φ.map_smul'⟩
      invFun := fun φ => ⟨⟨φ, φ.map_add'⟩, φ.map_smul'⟩
      left_inv := fun _ => LinearMap.ext fun _ => rfl
      right_inv := fun _ => LinearMap.ext fun _ => rfl
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  Module.Finite.equiv e.symm

lemma finite_dualR {N : Type u} [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N]
    [Module.Finite K₀ N] : Module.Finite K₀ (DualR K₀ A N) :=
  let e : DualR K₀ A N ≃ₗ[K₀] (N →ₗ[K₀] K₀) :=
    { toFun := fun φ => ⟨⟨φ, φ.map_add'⟩, φ.map_smul'⟩
      invFun := fun φ => ⟨⟨φ, φ.map_add'⟩, φ.map_smul'⟩
      left_inv := fun _ => LinearMap.ext fun _ => rfl
      right_inv := fun _ => LinearMap.ext fun _ => rfl
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  Module.Finite.equiv e.symm

lemma finite_k_of_tower_A [FiniteDimensional K₀ A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M]
    [Module.Finite A M] : Module.Finite K₀ M :=
  Module.Finite.trans A M

lemma finite_k_of_tower_Aop [FiniteDimensional K₀ A]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N] : Module.Finite K₀ N := by
  haveI : Module.Finite K₀ Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K₀)
  exact Module.Finite.trans Aᵐᵒᵖ N

/-- The `K₀`-dual of a finite injective left `A`-module is a projective right `A`-module. -/
lemma dualL_proj_of_inj [FiniteDimensional K₀ A]
    (I : Type u) [AddCommGroup I] [Module A I] [Module K₀ I] [IsScalarTower K₀ A I]
    [Module.Finite A I] [hI : Module.Injective A I] :
    Module.Projective Aᵐᵒᵖ (DualL K₀ A I) := by
  haveI : Module.Finite K₀ I := finite_k_of_tower_A (K₀ := K₀) (A := A) I
  obtain ⟨r, ι, hι⟩ := exists_embed_dualReg_pow (K₀ := K₀) (A := A) I
  obtain ⟨ret, hret⟩ := hI.out ι hι LinearMap.id
  let p : (Fin r → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] DualL K₀ A I :=
    { toFun := fun v =>
        { toFun := fun x => ∑ i : Fin r, (ι x i) (v i)
          map_add' := fun x y => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [map_add]; rfl
          map_smul' := fun c x => by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => by
              have h1 := (ι.map_smul (algebraMap K₀ A c) x)
              change (ι (c • x) i) (v i) = c • (ι x i) (v i)
              rw [show c • x = algebraMap K₀ A c • x from (algebraMap_smul A c x).symm, h1]
              change (ι x i) (MulOpposite.op (algebraMap K₀ A c) • v i) = c • (ι x i) (v i)
              rw [show MulOpposite.op (algebraMap K₀ A c) = algebraMap K₀ Aᵐᵒᵖ c from rfl,
                  algebraMap_smul, map_smul] }
      map_add' := fun v1 v2 => LinearMap.ext fun x => by
        change ∑ i : Fin r, (ι x i) (v1 i + v2 i) = _
        simp_rw [map_add]; rw [Finset.sum_add_distrib]; rfl
      map_smul' := fun a v => LinearMap.ext fun x => by
        change ∑ i : Fin r, (ι x i) (a • v i) = (∑ i : Fin r, (ι (a.unop • x) i) (v i))
        exact Finset.sum_congr rfl fun i _ => by
          rw [ι.map_smul a.unop x]; rfl }
  let gi (i : Fin r) : DualR K₀ A Aᵐᵒᵖ →ₗ[A] I :=
    ret.comp (LinearMap.single A (fun _ : Fin r => DualR K₀ A Aᵐᵒᵖ) i)
  let s : DualL K₀ A I →ₗ[Aᵐᵒᵖ] (Fin r → Aᵐᵒᵖ) :=
    { toFun := fun φ i => (evalDualREquiv (K₀ := K₀) Aᵐᵒᵖ).symm (dualLMap (gi i) φ)
      map_add' := fun φ1 φ2 => funext fun i => by
        change (evalDualREquiv (K₀ := K₀) Aᵐᵒᵖ).symm (dualLMap (gi i) (φ1 + φ2)) = _
        rw [map_add, map_add]; rfl
      map_smul' := fun a φ => funext fun i => by
        change (evalDualREquiv (K₀ := K₀) Aᵐᵒᵖ).symm (dualLMap (gi i) (a • φ)) = _
        rw [map_smul, map_smul]; rfl }
  have hps : p.comp s = LinearMap.id := LinearMap.ext fun φ => LinearMap.ext fun x => by
    change ∑ i : Fin r, (ι x i) ((evalDualREquiv (K₀ := K₀) Aᵐᵒᵖ).symm (dualLMap (gi i) φ)) = φ x
    have hterm : ∀ i : Fin r,
        (ι x i) ((evalDualREquiv (K₀ := K₀) Aᵐᵒᵖ).symm (dualLMap (gi i) φ)) =
        φ (ret (LinearMap.single A (fun _ : Fin r => DualR K₀ A Aᵐᵒᵖ) i (ι x i))) := fun i => by
      have hev := (evalDualREquiv (K₀ := K₀) Aᵐᵒᵖ).apply_symm_apply (dualLMap (gi i) φ)
      exact LinearMap.congr_fun hev (ι x i)
    simp_rw [hterm]
    rw [← map_sum, ← map_sum]
    have hsum : ∑ i : Fin r, LinearMap.single A (fun _ : Fin r => DualR K₀ A Aᵐᵒᵖ) i (ι x i) = ι x :=
      funext fun j => by
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp [LinearMap.single_apply]
        · intro i _ hi; simp [LinearMap.single_apply, Pi.single_eq_of_ne hi.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum]; exact congrArg φ (hret x)
  exact Module.Projective.of_split s p hps

/-- The dual of a finite projective right `A`-module is an injective left `A`-module. -/
lemma dualR_inj_of_proj [FiniteDimensional K₀ A]
    (Q : Type u) [AddCommGroup Q] [Module Aᵐᵒᵖ Q] [Module K₀ Q] [IsScalarTower K₀ Aᵐᵒᵖ Q]
    [Module.Finite Aᵐᵒᵖ Q] [Module.Projective Aᵐᵒᵖ Q] :
    Module.Injective A (DualR K₀ A Q) := by
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ Q
  obtain ⟨s, hps⟩ := Module.projective_lifting_property p LinearMap.id hp
  let gi (i : Fin r) : Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] Q :=
    p.comp (LinearMap.single Aᵐᵒᵖ (fun _ : Fin r => Aᵐᵒᵖ) i)
  let ι : DualR K₀ A Q →ₗ[A] (Fin r → DualR K₀ A Aᵐᵒᵖ) :=
    { toFun := fun φ i => dualRMap (gi i) φ
      map_add' := fun φ1 φ2 => funext fun i => map_add (dualRMap (gi i)) φ1 φ2
      map_smul' := fun a φ => funext fun i => map_smul (dualRMap (gi i)) a φ }
  let ret : (Fin r → DualR K₀ A Aᵐᵒᵖ) →ₗ[A] DualR K₀ A Q :=
    { toFun := fun ψ =>
        { toFun := fun q => ∑ i : Fin r, ψ i (s q i)
          map_add' := fun q1 q2 => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [map_add, Pi.add_apply, map_add]
          map_smul' := fun c q => by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => by
              have h1 := s.map_smul (algebraMap K₀ Aᵐᵒᵖ c) q
              change ψ i (s (c • q) i) = c • ψ i (s q i)
              rw [show c • q = algebraMap K₀ Aᵐᵒᵖ c • q from (algebraMap_smul Aᵐᵒᵖ c q).symm, h1]
              change ψ i (algebraMap K₀ Aᵐᵒᵖ c • s q i) = c • ψ i (s q i)
              rw [algebraMap_smul, map_smul] }
      map_add' := fun ψ1 ψ2 => LinearMap.ext fun q => by
        change ∑ i : Fin r, (ψ1 i + ψ2 i) (s q i) =
          (∑ i : Fin r, ψ1 i (s q i)) + (∑ i : Fin r, ψ2 i (s q i))
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => rfl
      map_smul' := fun a ψ => LinearMap.ext fun q => by
        change ∑ i : Fin r, (ψ i) (MulOpposite.op a • s q i) =
          ∑ i : Fin r, (ψ i) (s (MulOpposite.op a • q) i)
        exact Finset.sum_congr rfl fun i _ => by rw [s.map_smul]; rfl }
  have hret : ret.comp ι = LinearMap.id := LinearMap.ext fun φ => LinearMap.ext fun q => by
    change ∑ i : Fin r, φ (p (LinearMap.single Aᵐᵒᵖ (fun _ : Fin r => Aᵐᵒᵖ) i (s q i))) = φ q
    rw [← map_sum, ← map_sum]
    have hsum : ∑ i : Fin r, LinearMap.single Aᵐᵒᵖ (fun _ : Fin r => Aᵐᵒᵖ) i (s q i) = s q :=
      funext fun j => by
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp [LinearMap.single_apply]
        · intro i _ hi; simp [LinearMap.single_apply, Pi.single_eq_of_ne hi.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum]; exact congrArg φ (LinearMap.congr_fun hps q)
  have hE_inj : Module.Injective A (Fin r → DualR K₀ A Aᵐᵒᵖ) :=
    @Module.Injective.pi A _ (Fin r) (fun _ => DualR K₀ A Aᵐᵒᵖ) _ _ _ (fun _ => dualReg_injective)
  exact ⟨fun {X Y} _ _ _ _ f hf g => by
    obtain ⟨h, hh⟩ := hE_inj.out f hf (ι.comp g)
    refine ⟨ret.comp h, fun x => ?_⟩
    change ret (h (f x)) = g x
    rw [hh x]; exact LinearMap.congr_fun hret (g x)⟩

/-- If `DualR T` is an injective left `A`-module, then the finite right `A`-module `T` is projective. -/
lemma proj_of_dualR_inj [FiniteDimensional K₀ A]
    (T : Type u) [AddCommGroup T] [Module Aᵐᵒᵖ T] [Module K₀ T] [IsScalarTower K₀ Aᵐᵒᵖ T]
    [Module.Finite Aᵐᵒᵖ T]
    (hI : Module.Injective A (DualR K₀ A T)) :
    Module.Projective Aᵐᵒᵖ T := by
  haveI : Module.Finite K₀ T := finite_k_of_tower_Aop (K₀ := K₀) (A := A) T
  haveI : Module.Finite K₀ (DualR K₀ A T) := finite_dualR (K₀ := K₀) (A := A) (N := T)
  haveI : Module.Finite A (DualR K₀ A T) := by
    obtain ⟨s, hs⟩ := (finite_dualR (K₀ := K₀) (A := A) (N := T)).fg_top
    refine ⟨⟨s, eq_top_iff.mpr fun φ _ => ?_⟩⟩
    have hmem : φ ∈ Submodule.span K₀ (s : Set (DualR K₀ A T)) := hs ▸ trivial
    refine Submodule.span_induction (fun x hx => Submodule.subset_span hx)
      (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) (fun c x _ hx => ?_) hmem
    have : c • x = algebraMap K₀ A c • x := LinearMap.ext fun n => by
      change c • x n = x (MulOpposite.op (algebraMap K₀ A c) • n)
      rw [show MulOpposite.op (algebraMap K₀ A c) = algebraMap K₀ Aᵐᵒᵖ c from rfl,
          algebraMap_smul, map_smul]
    rw [this]; exact Submodule.smul_mem _ _ hx
  haveI : Module.Projective Aᵐᵒᵖ (DualL K₀ A (DualR K₀ A T)) :=
    dualL_proj_of_inj (K₀ := K₀) (DualR K₀ A T)
  exact Module.Projective.of_equiv (evalDualREquiv (K₀ := K₀) T).symm

/-- If `DualL I` is a projective right `A`-module, then the finite left `A`-module `I` is injective. -/
lemma inj_of_dualL_proj [FiniteDimensional K₀ A]
    (I : Type u) [AddCommGroup I] [Module A I] [Module K₀ I] [IsScalarTower K₀ A I]
    [Module.Finite A I]
    (hP : Module.Projective Aᵐᵒᵖ (DualL K₀ A I)) :
    Module.Injective A I := by
  haveI : Module.Finite K₀ I := finite_k_of_tower_A (K₀ := K₀) (A := A) I
  haveI : Module.Finite K₀ (DualL K₀ A I) := finite_dualL (K₀ := K₀) (A := A) (M := I)
  haveI : Module.Finite Aᵐᵒᵖ (DualL K₀ A I) := by
    obtain ⟨s, hs⟩ := (finite_dualL (K₀ := K₀) (A := A) (M := I)).fg_top
    refine ⟨⟨s, eq_top_iff.mpr fun φ _ => ?_⟩⟩
    have hmem : φ ∈ Submodule.span K₀ (s : Set (DualL K₀ A I)) := hs ▸ trivial
    refine Submodule.span_induction (fun x hx => Submodule.subset_span hx)
      (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) (fun c x _ hx => ?_) hmem
    have : c • x = algebraMap K₀ Aᵐᵒᵖ c • x := LinearMap.ext fun m => by
      change c • x m = x (algebraMap K₀ A c • m)
      rw [algebraMap_smul, map_smul]
    rw [this]; exact Submodule.smul_mem _ _ hx
  have hI : Module.Injective A (DualR K₀ A (DualL K₀ A I)) :=
    dualR_inj_of_proj (K₀ := K₀) (DualL K₀ A I)
  let e := (evalDualLEquiv (K₀ := K₀) (A := A) I).symm
  exact ⟨fun {X Y} _ _ _ _ f hf g => by
    obtain ⟨h, hh⟩ := hI.out f hf (e.symm.toLinearMap.comp g)
    refine ⟨e.toLinearMap.comp h, fun x => ?_⟩
    change e (h (f x)) = g x
    rw [hh x]; exact e.apply_symm_apply (g x)⟩

/-! ### Left-dual of finite projective left modules -/

/-- Canonical evaluation `R ≃ₗ[A] ((R →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ)` for finite projective left `A`-modules. -/
def evalRLLin (R : Type u) [AddCommGroup R] [Module A R] :
    R →ₗ[A] ((R →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) where
  toFun r :=
    { toFun := fun φ => MulOpposite.op (φ r)
      map_add' := fun _ _ => rfl
      map_smul' := fun a φ => by
        change MulOpposite.op (φ r * a.unop) = a * MulOpposite.op (φ r)
        rfl }
  map_add' _ _ := LinearMap.ext fun φ => congrArg MulOpposite.op (map_add φ _ _)
  map_smul' a r := LinearMap.ext fun φ => by
    change MulOpposite.op (φ (a • r)) = MulOpposite.op (φ r) * MulOpposite.op a
    rw [map_smul]; rfl

lemma evalRLLin_bijective_of_proj (R : Type u) [AddCommGroup R] [Module A R]
    [Module.Finite A R] [Module.Projective A R] :
    Function.Bijective (evalRLLin (A := A) R) := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A R
  obtain ⟨s, hps⟩ := Module.projective_lifting_property p LinearMap.id hp
  let e (i : Fin n) : R := p (Pi.single i 1)
  let f (i : Fin n) : R →ₗ[A] A := (LinearMap.proj i).comp s
  have hdb : ∀ r : R, ∑ i : Fin n, f i r • e i = r := fun r => by
    have hs_eq : s r = ∑ i : Fin n, s r i • Pi.single i (1 : A) := funext fun j => by
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have := congrArg p hs_eq
    rw [map_sum] at this; simp_rw [map_smul] at this
    exact this.symm.trans (LinearMap.congr_fun hps r)
  have hdb_f : ∀ φ : R →ₗ[A] A, ∑ i : Fin n, MulOpposite.op (φ (e i)) • f i = φ := fun φ =>
    LinearMap.ext fun r => by
      change (∑ i : Fin n, MulOpposite.op (φ (e i)) • f i) r = φ r
      rw [LinearMap.sum_apply]
      conv_rhs => rw [← hdb r, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  refine ⟨fun r1 r2 h => ?_, fun Ψ => ?_⟩
  · have : ∀ i : Fin n, f i r1 = f i r2 := fun i =>
      MulOpposite.op_injective (LinearMap.congr_fun h (f i))
    rw [← hdb r1, ← hdb r2]; exact Finset.sum_congr rfl fun i _ => by rw [this i]
  · refine ⟨∑ i : Fin n, (Ψ (f i)).unop • e i, LinearMap.ext fun φ => ?_⟩
    conv_rhs => rw [← hdb_f φ, map_sum]
    change MulOpposite.op (φ (∑ i : Fin n, (Ψ (f i)).unop • e i)) =
      ∑ i : Fin n, Ψ (MulOpposite.op (φ (e i)) • f i)
    rw [map_sum, show MulOpposite.op (∑ i : Fin n, φ ((Ψ (f i)).unop • e i)) =
      ∑ i : Fin n, MulOpposite.op (φ ((Ψ (f i)).unop • e i)) from map_sum MulOpposite.opAddEquiv _ _]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, map_smul]; rfl

/-- If a finite projective presentation `R₁ → R₀ → M → 0` has projective transpose
    `coker(R₀* → R₁*)`, then `M` is projective. -/
lemma proj_of_proj_Tr {R₁ R₀ M : Type u}
    [AddCommGroup R₁] [Module A R₁] [Module.Finite A R₁] [Module.Projective A R₁]
    [AddCommGroup R₀] [Module A R₀] [Module.Finite A R₀] [Module.Projective A R₀]
    [AddCommGroup M] [Module A M]
    (f : R₁ →ₗ[A] R₀) (g : R₀ →ₗ[A] M)
    (hg : Function.Surjective g) (hex : f.range = g.ker)
    (hTr : Module.Projective Aᵐᵒᵖ ((R₁ →ₗ[A] A) ⧸ (dualMapL f).range)) :
    Module.Projective A M := by
  let fstar : (R₀ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] (R₁ →ₗ[A] A) := dualMapL f
  let q := fstar.range.mkQ
  obtain ⟨sq, hsq⟩ := Module.projective_lifting_property q LinearMap.id (Submodule.mkQ_surjective _)
  let r1 : (R₁ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] fstar.range :=
    { toFun := fun φ => ⟨φ - sq (q φ), by
        rw [← Submodule.Quotient.mk_eq_zero fstar.range]
        change q (φ - sq (q φ)) = 0
        rw [map_sub, show q (sq (q φ)) = q φ from LinearMap.congr_fun hsq (q φ), sub_self]⟩
      map_add' := fun x y => Subtype.ext (by
        change (x + y) - sq (q (x + y)) = (x - sq (q x)) + (y - sq (q y))
        rw [map_add, map_add]; abel)
      map_smul' := fun a x => Subtype.ext (by
        change a • x - sq (q (a • x)) = a • (x - sq (q x))
        rw [map_smul, map_smul, smul_sub]) }
  have hr1_inc : ∀ y : fstar.range, r1 y.1 = y := fun ⟨y, hy⟩ => Subtype.ext (by
    change y - sq (q y) = y
    have : q y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
    rw [this, map_zero, sub_zero])
  haveI : Projective (ModuleCat.of A R₁) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A R₁)
  haveI : Module.Projective Aᵐᵒᵖ (R₁ →ₗ[A] A) :=
    (rightDual_proj_finite_and_proj (ModuleCat.of A R₁)).2
  haveI : Module.Projective Aᵐᵒᵖ fstar.range :=
    Module.Projective.of_split fstar.range.subtype r1 (LinearMap.ext hr1_inc)
  obtain ⟨s0, hs0⟩ := Module.projective_lifting_property fstar.rangeRestrict LinearMap.id
    fstar.surjective_rangeRestrict
  let ev0 : R₀ ≃ₗ[A] ((R₀ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) :=
    LinearEquiv.ofBijective (evalRLLin R₀) (evalRLLin_bijective_of_proj R₀)
  let ev1 : R₁ ≃ₗ[A] ((R₁ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) :=
    LinearEquiv.ofBijective (evalRLLin R₁) (evalRLLin_bijective_of_proj R₁)
  -- `K := (fstar.ker)*` is a direct summand of `R₀** ≃ R₀`, and `M ≃ K`.
  let K := fstar.ker →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ
  let pK : R₀ →ₗ[A] K :=
    { toFun := fun r0 => (ev0 r0).comp fstar.ker.subtype
      map_add' := fun x y => LinearMap.ext fun φ => congrArg MulOpposite.op (map_add φ.1 x y)
      map_smul' := fun a x => LinearMap.ext fun φ => by
        change MulOpposite.op (φ.1 (a • x)) = MulOpposite.op (φ.1 x) * MulOpposite.op a
        rw [map_smul]; rfl }
  let prK : (R₀ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] fstar.ker :=
    { toFun := fun φ => ⟨φ - s0 (fstar.rangeRestrict φ), by
        change fstar (φ - s0 (fstar.rangeRestrict φ)) = 0
        rw [map_sub]
        have : fstar.rangeRestrict (s0 (fstar.rangeRestrict φ)) = fstar.rangeRestrict φ :=
          LinearMap.congr_fun hs0 (fstar.rangeRestrict φ)
        exact sub_eq_zero.mpr (congrArg Subtype.val this).symm⟩
      map_add' := fun x y => Subtype.ext (by
        change (x + y) - s0 (fstar.rangeRestrict (x + y)) =
          (x - s0 (fstar.rangeRestrict x)) + (y - s0 (fstar.rangeRestrict y))
        rw [map_add, map_add]; abel)
      map_smul' := fun a x => Subtype.ext (by
        change a • x - s0 (fstar.rangeRestrict (a • x)) =
          a • (x - s0 (fstar.rangeRestrict x))
        rw [map_smul, map_smul, smul_sub]) }
  have hpK_surj : Function.Surjective pK := fun ψ => by
    let ψext : (R₀ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := ψ.comp prK
    refine ⟨ev0.symm ψext, LinearMap.ext fun ⟨φ, hφ⟩ => ?_⟩
    have hev : ev0 (ev0.symm ψext) = ψext := ev0.apply_symm_apply ψext
    change (ev0 (ev0.symm ψext)) φ = ψ ⟨φ, hφ⟩
    rw [hev]
    change ψ (prK φ) = ψ ⟨φ, hφ⟩
    congr 1; apply Subtype.ext; change φ - s0 (fstar.rangeRestrict φ) = φ
    have h0 : fstar.rangeRestrict φ = 0 := Subtype.ext hφ
    rw [h0, map_zero, sub_zero]
  have hpK_ker : pK.ker = f.range := by
    ext r0; constructor
    · intro hr0
      let α : fstar.range →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ :=
        { toFun := fun y => MulOpposite.op (s0 y r0)
          map_add' := fun y1 y2 => by rw [map_add]; rfl
          map_smul' := fun a y => by rw [map_smul]; rfl }
      let β : (R₁ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := α.comp r1
      let r1' : R₁ := ev1.symm β
      refine ⟨r1', ev0.injective (LinearMap.ext fun φ => ?_)⟩
      have h0 : MulOpposite.op ((prK φ).1 r0) = 0 := LinearMap.congr_fun hr0 (prK φ)
      have h1 : φ r0 = s0 (fstar.rangeRestrict φ) r0 :=
        sub_eq_zero.mp (MulOpposite.op_injective h0)
      change MulOpposite.op (φ (f r1')) = MulOpposite.op (φ r0)
      rw [h1]
      have h2 : MulOpposite.op (φ (f r1')) = (ev1 r1') (fstar φ) := rfl
      have hev1 : ev1 r1' = β := ev1.apply_symm_apply β
      rw [h2, hev1]
      change MulOpposite.op (s0 (r1 (fstar.rangeRestrict φ).1) r0) =
        MulOpposite.op (s0 (fstar.rangeRestrict φ) r0)
      rw [hr1_inc (fstar.rangeRestrict φ)]
    · rintro ⟨r1', rfl⟩
      refine LinearMap.ext fun ⟨φ, hφ⟩ => ?_
      change MulOpposite.op (φ (f r1')) = 0
      have : (fstar φ) r1' = 0 := LinearMap.congr_fun hφ r1'
      exact congrArg MulOpposite.op this
  let eMK : M ≃ₗ[A] K :=
    (LinearMap.quotKerEquivOfSurjective g hg).symm.trans
      ((Submodule.quotEquivOfEq g.ker pK.ker (hex.symm.trans hpK_ker.symm)).trans
        (LinearMap.quotKerEquivOfSurjective pK hpK_surj))
  let liftK : K →ₗ[A] ((R₀ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) :=
    { toFun := fun ψ => ψ.comp prK
      map_add' := fun ψ1 ψ2 => LinearMap.ext fun φ => rfl
      map_smul' := fun a ψ => LinearMap.ext fun φ => rfl }
  let sK : K →ₗ[A] R₀ := ev0.symm.toLinearMap.comp liftK
  have hpKs : pK.comp sK = LinearMap.id := LinearMap.ext fun ψ => LinearMap.ext fun ⟨φ, hφ⟩ => by
    have hev : ev0 (sK ψ) = ψ.comp prK := ev0.apply_symm_apply (ψ.comp prK)
    change (ev0 (sK ψ)) φ = ψ ⟨φ, hφ⟩
    rw [hev]
    change ψ (prK φ) = ψ ⟨φ, hφ⟩
    congr 1; apply Subtype.ext; change φ - s0 (fstar.rangeRestrict φ) = φ
    have h0 : fstar.rangeRestrict φ = 0 := Subtype.ext hφ
    rw [h0, map_zero, sub_zero]
  haveI : Module.Projective A K := Module.Projective.of_split sK pK hpKs
  exact Module.Projective.of_equiv eMK.symm

/-! ### Dual-basis Auslander–Reiten duality -/

/-- Dual-basis pairing for a finite projective right `A`-module `Q` and a right `A`-module `X`:
    `Hom_A(Q*, DualR X) ≃ₗ[K₀] DualR_K₀(Hom_{Aᵐᵒᵖ}(Q, X))` (natural in `Q` and `X`). -/
noncomputable def arDualEquiv
    (Q : Type u) [AddCommGroup Q] [Module Aᵐᵒᵖ Q] [Module.Finite Aᵐᵒᵖ Q] [Module.Projective Aᵐᵒᵖ Q]
    (X : Type u) [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module K₀ X] [IsScalarTower K₀ Aᵐᵒᵖ X] :
    ((Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] DualR K₀ A X) ≃ₗ[K₀] ((Q →ₗ[Aᵐᵒᵖ] X) →ₗ[K₀] K₀) :=
  let h := Module.Finite.exists_fin' Aᵐᵒᵖ Q
  let r := Classical.choose h
  let p := Classical.choose (Classical.choose_spec h)
  let hp := Classical.choose_spec (Classical.choose_spec h)
  let hs := Module.projective_lifting_property p LinearMap.id hp
  let s := Classical.choose hs
  let hps : p.comp s = LinearMap.id := Classical.choose_spec hs
  let e (i : Fin r) : Q := p (Pi.single i 1)
  let f (i : Fin r) : Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := (LinearMap.proj i).comp s
  have hdb : ∀ q : Q, ∑ i : Fin r, f i q • e i = q := fun q => by
    have hs_eq : s q = ∑ i : Fin r, s q i • Pi.single i (1 : Aᵐᵒᵖ) := funext fun j => by
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have := congrArg p hs_eq
    rw [map_sum] at this
    simp_rw [map_smul] at this
    exact this.symm.trans (LinearMap.congr_fun hps q)
  have hdb_f : ∀ φ : Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ, ∑ i : Fin r, (φ (e i)).unop • f i = φ := fun φ =>
    LinearMap.ext fun q => by
      rw [LinearMap.sum_apply]
      conv_rhs => rw [← hdb q, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  { toFun := fun α =>
      { toFun := fun β => ∑ i : Fin r, α (f i) (β (e i))
        map_add' := fun β1 β2 => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => map_add (α (f i)) (β1 (e i)) (β2 (e i))
        map_smul' := fun c β => by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => map_smul (α (f i)) c (β (e i)) }
    invFun := fun Λ =>
      { toFun := fun φ =>
          { toFun := fun x => Λ
              { toFun := fun q => φ q • x
                map_add' := fun q1 q2 => by rw [map_add, add_smul]
                map_smul' := fun a q => by rw [map_smul, smul_eq_mul, mul_smul]; rfl }
            map_add' := fun x1 x2 => by
              change Λ _ = Λ _ + Λ _; rw [← map_add]; congr 1
              exact LinearMap.ext fun q => smul_add (φ q) x1 x2
            map_smul' := fun c x => by
              change Λ _ = c • Λ _; rw [← map_smul]; congr 1
              exact LinearMap.ext fun q => smul_comm (φ q) c x }
        map_add' := fun φ1 φ2 => LinearMap.ext fun x => by
          change Λ _ = Λ _ + Λ _; rw [← map_add]; congr 1
          exact LinearMap.ext fun q => add_smul (φ1 q) (φ2 q) x
        map_smul' := fun a φ => LinearMap.ext fun x => by
          change Λ _ = Λ _; congr 1
          exact LinearMap.ext fun q => by
            change (φ q * MulOpposite.op a) • x = φ q • (MulOpposite.op a • x)
            rw [mul_smul] }
    left_inv := fun α => LinearMap.ext fun φ => LinearMap.ext fun x => by
      have hsum : ∀ (s : Finset (Fin r)) (g : Fin r → DualR K₀ A X),
          (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := fun s g => by
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
      change ∑ i : Fin r, α (f i) (φ (e i) • x) = α φ x
      conv_rhs => rw [← hdb_f φ, map_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans
        (hsum Finset.univ (fun i => α (MulOpposite.unop (φ (e i)) • f i))).symm
      rw [α.map_smul]; rfl
    right_inv := fun Λ => LinearMap.ext fun β => by
      change ∑ i : Fin r, Λ _ = Λ β
      rw [← map_sum]; congr 1
      apply LinearMap.ext; intro q
      rw [LinearMap.sum_apply]
      conv_rhs => rw [← hdb q, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul β (f i q) (e i)).symm
    map_add' := fun α1 α2 => LinearMap.ext fun β => by
      change ∑ i : Fin r, (α1 (f i) + α2 (f i)) (β (e i)) =
        (∑ i : Fin r, α1 (f i) (β (e i))) + (∑ i : Fin r, α2 (f i) (β (e i)))
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => rfl
    map_smul' := fun c α => LinearMap.ext fun β => by
      change ∑ i : Fin r, (c • α (f i)) (β (e i)) = c • ∑ i : Fin r, α (f i) (β (e i))
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => rfl }

lemma arDualEquiv_natural_right
    (Q : Type u) [AddCommGroup Q] [Module Aᵐᵒᵖ Q] [Module.Finite Aᵐᵒᵖ Q] [Module.Projective Aᵐᵒᵖ Q]
    {X₁ X₂ : Type u} [AddCommGroup X₁] [Module Aᵐᵒᵖ X₁] [Module K₀ X₁] [IsScalarTower K₀ Aᵐᵒᵖ X₁]
    [AddCommGroup X₂] [Module Aᵐᵒᵖ X₂] [Module K₀ X₂] [IsScalarTower K₀ Aᵐᵒᵖ X₂]
    (t : X₁ →ₗ[Aᵐᵒᵖ] X₂)
    (α : (Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] DualR K₀ A X₂)
    (β : Q →ₗ[Aᵐᵒᵖ] X₁) :
    arDualEquiv (K₀ := K₀) Q X₁ ((dualRMap t).comp α) β =
      arDualEquiv (K₀ := K₀) Q X₂ α (t.comp β) := rfl

lemma arDualEquiv_symm_natural_left
    {Q₁ Q₂ : Type u} [AddCommGroup Q₁] [Module Aᵐᵒᵖ Q₁] [Module.Finite Aᵐᵒᵖ Q₁] [Module.Projective Aᵐᵒᵖ Q₁]
    [AddCommGroup Q₂] [Module Aᵐᵒᵖ Q₂] [Module.Finite Aᵐᵒᵖ Q₂] [Module.Projective Aᵐᵒᵖ Q₂]
    (X : Type u) [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module K₀ X] [IsScalarTower K₀ Aᵐᵒᵖ X]
    (t : Q₁ →ₗ[Aᵐᵒᵖ] Q₂)
    (Λ₁ : (Q₁ →ₗ[Aᵐᵒᵖ] X) →ₗ[K₀] K₀)
    (φ₂ : Q₂ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) (x : X) :
    ((arDualEquiv (K₀ := K₀) Q₁ X).symm Λ₁) (dualMapR t φ₂) x =
      ((arDualEquiv (K₀ := K₀) Q₂ X).symm
        { toFun := fun β₂ => Λ₁ (β₂.comp t)
          map_add' := fun β₁ β₂ => map_add Λ₁ (β₁.comp t) (β₂.comp t)
          map_smul' := fun c β => map_smul Λ₁ c (β.comp t) }) φ₂ x := rfl

lemma arDualEquiv_natural_left
    {Q₁ Q₂ : Type u} [AddCommGroup Q₁] [Module Aᵐᵒᵖ Q₁] [Module.Finite Aᵐᵒᵖ Q₁] [Module.Projective Aᵐᵒᵖ Q₁]
    [AddCommGroup Q₂] [Module Aᵐᵒᵖ Q₂] [Module.Finite Aᵐᵒᵖ Q₂] [Module.Projective Aᵐᵒᵖ Q₂]
    (X : Type u) [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module K₀ X] [IsScalarTower K₀ Aᵐᵒᵖ X]
    (t : Q₁ →ₗ[Aᵐᵒᵖ] Q₂)
    (α₁ : (Q₁ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] DualR K₀ A X)
    (β₂ : Q₂ →ₗ[Aᵐᵒᵖ] X) :
    arDualEquiv (K₀ := K₀) Q₂ X (α₁.comp (dualMapR t)) β₂ =
      arDualEquiv (K₀ := K₀) Q₁ X α₁ (β₂.comp t) := by
  let Λ₂ : (Q₂ →ₗ[Aᵐᵒᵖ] X) →ₗ[K₀] K₀ :=
    { toFun := fun β => arDualEquiv (K₀ := K₀) Q₁ X α₁ (β.comp t)
      map_add' := fun β₁ β₂ => by
        show arDualEquiv (K₀ := K₀) Q₁ X α₁ ((β₁ + β₂).comp t) = _
        rw [show (β₁ + β₂).comp t = β₁.comp t + β₂.comp t from LinearMap.ext fun _ => rfl, map_add]
      map_smul' := fun c β => by
        show arDualEquiv (K₀ := K₀) Q₁ X α₁ ((c • β).comp t) = _
        rw [show (c • β).comp t = c • (β.comp t) from LinearMap.ext fun _ => rfl, map_smul]; rfl }
  have h1 : α₁.comp (dualMapR t) = (arDualEquiv (K₀ := K₀) Q₂ X).symm Λ₂ := by
    apply LinearMap.ext; intro φ₂; apply LinearMap.ext; intro x
    have hL := (arDualEquiv (K₀ := K₀) (A := A) Q₁ X).symm_apply_apply α₁
    calc α₁ (dualMapR t φ₂) x
        = ((arDualEquiv (K₀ := K₀) Q₁ X).symm (arDualEquiv (K₀ := K₀) Q₁ X α₁)) (dualMapR t φ₂) x := by
            rw [hL]
      _ = _ := arDualEquiv_symm_natural_left X t (arDualEquiv (K₀ := K₀) Q₁ X α₁) φ₂ x
  rw [h1, LinearEquiv.apply_symm_apply]
  rfl

/-- Auslander–Reiten pairing `(M →ₗ[A] DualR Q) × (Q* →ₗ[A] M) → K₀` for finite projective right
    `A`-module `Q` and finite left `A`-module `M`. -/
noncomputable def arPair [FiniteDimensional K₀ A]
    (Q : Type u) [AddCommGroup Q] [Module Aᵐᵒᵖ Q] [Module K₀ Q] [IsScalarTower K₀ Aᵐᵒᵖ Q]
    [Module.Finite Aᵐᵒᵖ Q] [Module.Projective Aᵐᵒᵖ Q]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M]
    [Module.Finite A M]
    (u : M →ₗ[A] DualR K₀ A Q) (h : (Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] M) : K₀ :=
  haveI : Module.Finite K₀ M := finite_k_of_tower_A (K₀ := K₀) (A := A) M
  arDualEquiv (K₀ := K₀) Q (DualL K₀ A M)
    ((evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp h)
    (homDualEquiv (K₀ := K₀) M Q u)

lemma arPair_natural_M [FiniteDimensional K₀ A]
    (Q : Type u) [AddCommGroup Q] [Module Aᵐᵒᵖ Q] [Module K₀ Q] [IsScalarTower K₀ Aᵐᵒᵖ Q]
    [Module.Finite Aᵐᵒᵖ Q] [Module.Projective Aᵐᵒᵖ Q]
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module A M₁] [Module K₀ M₁] [IsScalarTower K₀ A M₁]
    [Module.Finite A M₁]
    [AddCommGroup M₂] [Module A M₂] [Module K₀ M₂] [IsScalarTower K₀ A M₂] [Module.Finite A M₂]
    (u : M₂ →ₗ[A] DualR K₀ A Q) (g : M₁ →ₗ[A] M₂)
    (h : (Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] M₁) :
    arPair (K₀ := K₀) Q M₁ (u.comp g) h =
      arPair (K₀ := K₀) Q M₂ u (g.comp h) := by
  haveI : Module.Finite K₀ M₁ := finite_k_of_tower_A (K₀ := K₀) (A := A) M₁
  haveI : Module.Finite K₀ M₂ := finite_k_of_tower_A (K₀ := K₀) (A := A) M₂
  have h1 : (evalDualLEquiv (K₀ := K₀) M₂).toLinearMap.comp (g.comp h) =
      (dualRMap (dualLMap g)).comp ((evalDualLEquiv (K₀ := K₀) M₁).toLinearMap.comp h) :=
    LinearMap.ext fun φ => LinearMap.ext fun ψ => rfl
  have h2 : homDualEquiv (K₀ := K₀) M₁ Q (u.comp g) =
      (dualLMap g).comp (homDualEquiv (K₀ := K₀) M₂ Q u) :=
    LinearMap.ext fun q => LinearMap.ext fun m => rfl
  unfold arPair
  rw [h1, h2]
  exact (arDualEquiv_natural_right Q (dualLMap g)
    ((evalDualLEquiv (K₀ := K₀) M₁).toLinearMap.comp h)
    (homDualEquiv (K₀ := K₀) M₂ Q u)).symm

lemma arPair_natural_Q [FiniteDimensional K₀ A]
    {Q₁ Q₂ : Type u} [AddCommGroup Q₁] [Module Aᵐᵒᵖ Q₁] [Module K₀ Q₁] [IsScalarTower K₀ Aᵐᵒᵖ Q₁]
    [Module.Finite Aᵐᵒᵖ Q₁] [Module.Projective Aᵐᵒᵖ Q₁]
    [AddCommGroup Q₂] [Module Aᵐᵒᵖ Q₂] [Module K₀ Q₂] [IsScalarTower K₀ Aᵐᵒᵖ Q₂]
    [Module.Finite Aᵐᵒᵖ Q₂] [Module.Projective Aᵐᵒᵖ Q₂]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M]
    [Module.Finite A M]
    (t : Q₁ →ₗ[Aᵐᵒᵖ] Q₂)
    (u : M →ₗ[A] DualR K₀ A Q₂) (h : (Q₁ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] M) :
    arPair (K₀ := K₀) Q₂ M u (h.comp (dualMapR t)) =
      arPair (K₀ := K₀) Q₁ M ((dualRMap t).comp u) h := by
  haveI : Module.Finite K₀ M := finite_k_of_tower_A (K₀ := K₀) (A := A) M
  have h1 : (evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp (h.comp (dualMapR t)) =
      ((evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp h).comp (dualMapR t) := rfl
  have h2 : homDualEquiv (K₀ := K₀) M Q₁ ((dualRMap t).comp u) =
      (homDualEquiv (K₀ := K₀) M Q₂ u).comp t := rfl
  unfold arPair
  rw [h1, h2]
  exact arDualEquiv_natural_left (DualL K₀ A M) t
    ((evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp h)
    (homDualEquiv (K₀ := K₀) M Q₂ u)

/-- `arPair` induces a `K₀`-linear isomorphism `(M →ₗ[A] DualR Q) ≃ₗ[K₀] Dual((Q* →ₗ[A] M))`. -/
lemma arPair_bijective [FiniteDimensional K₀ A]
    (Q : Type u) [AddCommGroup Q] [Module Aᵐᵒᵖ Q] [Module K₀ Q] [IsScalarTower K₀ Aᵐᵒᵖ Q]
    [Module.Finite Aᵐᵒᵖ Q] [Module.Projective Aᵐᵒᵖ Q]
    (M : Type u) [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M]
    [Module.Finite A M] :
    haveI : SMulCommClass A K₀ M :=
      ⟨fun a c m => by
        rw [← algebraMap_smul A c m, ← algebraMap_smul A c (a • m),
            ← mul_smul, ← mul_smul, Algebra.commutes]⟩
    Function.Bijective (fun u : M →ₗ[A] DualR K₀ A Q =>
      ({ toFun := fun h : (Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] M => arPair (K₀ := K₀) Q M u h
         map_add' := fun h1 h2 => by
           haveI : Module.Finite K₀ M := finite_k_of_tower_A (K₀ := K₀) (A := A) M
           unfold arPair
           have : (evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp (h1 + h2) =
               (evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp h1 +
               (evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp h2 :=
             LinearMap.ext fun φ => LinearMap.ext fun ψ => map_add ψ (h1 φ) (h2 φ)
           rw [this, map_add]; rfl
         map_smul' := fun c h => by
           haveI : Module.Finite K₀ M := finite_k_of_tower_A (K₀ := K₀) (A := A) M
           unfold arPair
           have hsm : ((evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp (c • h) :
               (Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] DualR K₀ A (DualL K₀ A M)) =
               c • ((evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp h) :=
             LinearMap.ext fun φ => LinearMap.ext fun ψ => map_smul ψ c (h φ)
           rw [hsm, map_smul]; rfl } : ((Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] M) →ₗ[K₀] K₀)) := by
  haveI : SMulCommClass A K₀ M :=
    ⟨fun a c m => by
      rw [← algebraMap_smul A c m, ← algebraMap_smul A c (a • m),
          ← mul_smul, ← mul_smul, Algebra.commutes]⟩
  haveI : Module.Finite K₀ M := finite_k_of_tower_A (K₀ := K₀) (A := A) M
  haveI : Module.Finite K₀ Q := finite_k_of_tower_Aop (K₀ := K₀) (A := A) Q
  haveI : Module.Finite K₀ (DualL K₀ A M) := finite_dualL
  letI : Module K₀ (M →ₗ[A] DualR K₀ A Q) :=
    { smul := fun c u =>
        { toFun := fun m => c • u m
          map_add' := fun x y => by rw [map_add, smul_add]
          map_smul' := fun a m => by
            rw [map_smul]; exact LinearMap.ext fun q => rfl }
      one_smul := fun u => LinearMap.ext fun m => one_smul K₀ (u m)
      mul_smul := fun a b u => LinearMap.ext fun m => mul_smul a b (u m)
      smul_zero := fun _ => LinearMap.ext fun _ => smul_zero _
      smul_add := fun _ _ _ => LinearMap.ext fun _ => smul_add _ _ _
      add_smul := fun a b u => LinearMap.ext fun m => add_smul a b (u m)
      zero_smul := fun u => LinearMap.ext fun m => zero_smul K₀ (u m) }
  letI : Module K₀ (Q →ₗ[Aᵐᵒᵖ] DualL K₀ A M) :=
    { smul := fun c g =>
        { toFun := fun q => c • g q
          map_add' := fun x y => by rw [map_add, smul_add]
          map_smul' := fun a q => by rw [map_smul]; exact LinearMap.ext fun m => rfl }
      one_smul := fun g => LinearMap.ext fun q => one_smul K₀ (g q)
      mul_smul := fun a b g => LinearMap.ext fun q => mul_smul a b (g q)
      smul_zero := fun _ => LinearMap.ext fun _ => smul_zero _
      smul_add := fun _ _ _ => LinearMap.ext fun _ => smul_add _ _ _
      add_smul := fun a b g => LinearMap.ext fun q => add_smul a b (g q)
      zero_smul := fun g => LinearMap.ext fun q => zero_smul K₀ (g q) }
  let e1 : (M →ₗ[A] DualR K₀ A Q) ≃ₗ[K₀] (Q →ₗ[Aᵐᵒᵖ] DualL K₀ A M) :=
    { toFun := homDualEquiv M Q
      invFun := (homDualEquiv M Q).symm
      left_inv := (homDualEquiv M Q).left_inv
      right_inv := (homDualEquiv M Q).right_inv
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl }
  let e2 : ((Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] M) ≃ₗ[K₀] ((Q →ₗ[Aᵐᵒᵖ] DualL K₀ A M) →ₗ[K₀] K₀) :=
    ({ toFun := fun h => (evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp h
       invFun := fun α => (evalDualLEquiv (K₀ := K₀) M).symm.toLinearMap.comp α
       left_inv := fun h => LinearMap.ext fun φ => (evalDualLEquiv (K₀ := K₀) M).symm_apply_apply (h φ)
       right_inv := fun α => LinearMap.ext fun φ => (evalDualLEquiv (K₀ := K₀) M).apply_symm_apply (α φ)
       map_add' := fun h1 h2 => LinearMap.ext fun φ => LinearMap.ext fun ψ => map_add ψ (h1 φ) (h2 φ)
       map_smul' := fun c h => LinearMap.ext fun φ => LinearMap.ext fun ψ => map_smul ψ c (h φ) } :
      ((Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] M) ≃ₗ[K₀]
        ((Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] DualR K₀ A (DualL K₀ A M))).trans
    (arDualEquiv (K₀ := K₀) Q (DualL K₀ A M))
  haveI : Module.Finite K₀ (Q →ₗ[K₀] DualL K₀ A M) := inferInstance
  haveI : Module.Finite K₀ (Q →ₗ[Aᵐᵒᵖ] DualL K₀ A M) :=
    Module.Finite.of_injective
      ({ toFun := fun g =>
           { toFun := fun q => g q
             map_add' := g.map_add'
             map_smul' := fun c q => by
               change g (c • q) = c • g q
               rw [show c • q = algebraMap K₀ Aᵐᵒᵖ c • q from (algebraMap_smul Aᵐᵒᵖ c q).symm, g.map_smul]
               exact LinearMap.ext fun m => by
                 change g q (algebraMap K₀ A c • m) = c • g q m
                 rw [algebraMap_smul, map_smul] }
         map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
         map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl } :
        (Q →ₗ[Aᵐᵒᵖ] DualL K₀ A M) →ₗ[K₀] (Q →ₗ[K₀] DualL K₀ A M))
      (fun _ _ h => LinearMap.ext fun q => LinearMap.congr_fun h q)
  let ev := Module.evalEquiv K₀ (Q →ₗ[Aᵐᵒᵖ] DualL K₀ A M)
  refine ⟨fun u1 u2 h => e1.injective (ev.injective (LinearMap.ext fun Λ => ?_)), fun Ψ => ?_⟩
  · have := LinearMap.congr_fun h (e2.symm Λ)
    have h2 : e2 (e2.symm Λ) = Λ := e2.apply_symm_apply Λ
    change (e2 (e2.symm Λ)) (e1 u1) = (e2 (e2.symm Λ)) (e1 u2) at this
    rwa [h2] at this
  · let Φ : ((Q →ₗ[Aᵐᵒᵖ] DualL K₀ A M) →ₗ[K₀] K₀) →ₗ[K₀] K₀ :=
      Ψ.comp e2.symm.toLinearMap
    refine ⟨e1.symm (ev.symm Φ), LinearMap.ext fun h => ?_⟩
    change (e2 h) (e1 (e1.symm (ev.symm Φ))) = Ψ h
    rw [e1.apply_symm_apply]
    have : (ev (ev.symm Φ)) (e2 h) = Φ (e2 h) :=
      LinearMap.congr_fun (ev.apply_symm_apply Φ) (e2 h)
    exact this.trans (by change Ψ (e2.symm (e2 h)) = Ψ h; rw [e2.symm_apply_apply])

end ARExist

section ARConstruct

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656

universe u

variable {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A]

/-! ### Small helper lemmas for finite-dimensional modules and duals -/

lemma isNoetherianRing_of_fd [FiniteDimensional K₀ A] : IsNoetherianRing A :=
  isNoetherianRing_iff.mpr (isNoetherian_of_tower K₀ (inferInstance : IsNoetherian K₀ A))

lemma finite_prod_A {U V : Type u}
    [AddCommGroup U] [Module A U] [Module.Finite A U]
    [AddCommGroup V] [Module A V] [Module.Finite A V] :
    Module.Finite A (U × V) := by
  obtain ⟨nu, pu, hpu⟩ := Module.Finite.exists_fin' A U
  obtain ⟨nv, pv, hpv⟩ := Module.Finite.exists_fin' A V
  let q : (Fin (nu + nv) → A) →ₗ[A] (U × V) :=
    { toFun := fun w => (pu (fun i => w (Fin.castAdd nv i)), pv (fun j => w (Fin.natAdd nu j)))
      map_add' := fun _ _ => Prod.ext (map_add pu _ _) (map_add pv _ _)
      map_smul' := fun r _ => Prod.ext (map_smul pu r _) (map_smul pv r _) }
  refine Module.Finite.of_surjective q fun ⟨u, v⟩ => ?_
  obtain ⟨a, rfl⟩ := hpu u; obtain ⟨b, rfl⟩ := hpv v
  refine ⟨Fin.addCases a b, Prod.ext ?_ ?_⟩
  · change pu (fun i => Fin.addCases a b (Fin.castAdd nv i)) = pu a; simp [Fin.addCases_left]
  · change pv (fun j => Fin.addCases a b (Fin.natAdd nu j)) = pv b; simp [Fin.addCases_right]

lemma finite_A_of_finite_k {M : Type u} [AddCommGroup M] [Module A M]
    [Module K₀ M] [IsScalarTower K₀ A M] [h : Module.Finite K₀ M] :
    Module.Finite A M := by
  obtain ⟨s, hs⟩ := h.fg_top
  refine ⟨⟨s, eq_top_iff.mpr fun m _ => ?_⟩⟩
  have hmem : m ∈ Submodule.span K₀ (s : Set M) := hs ▸ trivial
  refine Submodule.span_induction (fun _ hx => Submodule.subset_span hx)
    (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) (fun c x _ hx => ?_) hmem
  rw [← algebraMap_smul A c x]; exact Submodule.smul_mem _ _ hx

lemma finite_Aop_of_finite_k {N : Type u} [AddCommGroup N] [Module Aᵐᵒᵖ N]
    [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N] [h : Module.Finite K₀ N] :
    Module.Finite Aᵐᵒᵖ N := by
  obtain ⟨s, hs⟩ := h.fg_top
  refine ⟨⟨s, eq_top_iff.mpr fun n _ => ?_⟩⟩
  have hmem : n ∈ Submodule.span K₀ (s : Set N) := hs ▸ trivial
  refine Submodule.span_induction (fun _ hx => Submodule.subset_span hx)
    (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) (fun c x _ hx => ?_) hmem
  rw [← algebraMap_smul Aᵐᵒᵖ c x]; exact Submodule.smul_mem _ _ hx

lemma finite_A_dualR [FiniteDimensional K₀ A] (N : Type u)
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K₀ N] [IsScalarTower K₀ Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N] : Module.Finite A (DualR K₀ A N) := by
  haveI : Module.Finite K₀ N := finite_k_of_tower_Aop (K₀ := K₀) (A := A) N
  haveI : Module.Finite K₀ (DualR K₀ A N) := finite_dualR (K₀ := K₀) (A := A) (N := N)
  exact finite_A_of_finite_k (K₀ := K₀) (A := A)

lemma finite_Aop_dualL [FiniteDimensional K₀ A] (M : Type u)
    [AddCommGroup M] [Module A M] [Module K₀ M] [IsScalarTower K₀ A M]
    [Module.Finite A M] : Module.Finite Aᵐᵒᵖ (DualL K₀ A M) := by
  haveI : Module.Finite K₀ M := finite_k_of_tower_A (K₀ := K₀) (A := A) M
  haveI : Module.Finite K₀ (DualL K₀ A M) := finite_dualL (K₀ := K₀) (A := A) (M := M)
  exact finite_Aop_of_finite_k (K₀ := K₀) (A := A)

/-- Canonical `A`-linear isomorphism `(Q* →ₗ[A] A) ≃ₗ[Aᵐᵒᵖ] Q` for finite projective right `A`-modules. -/
def evalOpRLLin (Q : Type u) [AddCommGroup Q] [Module Aᵐᵒᵖ Q] :
    Q →ₗ[Aᵐᵒᵖ] ((Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] A) where
  toFun q :=
    { toFun := fun φ => (φ q).unop
      map_add' := fun _ _ => rfl
      map_smul' := fun a φ => by
        change (φ q * MulOpposite.op a).unop = a * (φ q).unop
        rfl }
  map_add' _ _ := LinearMap.ext fun φ => congrArg MulOpposite.unop (map_add φ _ _)
  map_smul' a q := LinearMap.ext fun φ => by
    change (φ (a • q)).unop = (φ q).unop * a.unop
    rw [map_smul]; rfl

lemma evalOpRLLin_bijective_of_proj (Q : Type u) [AddCommGroup Q] [Module Aᵐᵒᵖ Q]
    [Module.Finite Aᵐᵒᵖ Q] [Module.Projective Aᵐᵒᵖ Q] :
    Function.Bijective (evalOpRLLin (A := A) Q) := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ Q
  obtain ⟨s, hps⟩ := Module.projective_lifting_property p LinearMap.id hp
  let e (i : Fin n) : Q := p (Pi.single i 1)
  let f (i : Fin n) : Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := (LinearMap.proj i).comp s
  have hdb : ∀ q : Q, ∑ i : Fin n, f i q • e i = q := fun q => by
    have hs_eq : s q = ∑ i : Fin n, s q i • Pi.single i (1 : Aᵐᵒᵖ) := funext fun j => by
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have := congrArg p hs_eq
    rw [map_sum] at this; simp_rw [map_smul] at this
    exact this.symm.trans (LinearMap.congr_fun hps q)
  have hdb_f : ∀ φ : Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ, ∑ i : Fin n, (φ (e i)).unop • f i = φ := fun φ =>
    LinearMap.ext fun q => by
      rw [LinearMap.sum_apply]
      conv_rhs => rw [← hdb q, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  refine ⟨fun q1 q2 h => ?_, fun Ψ => ?_⟩
  · have : ∀ i : Fin n, f i q1 = f i q2 := fun i =>
      MulOpposite.unop_injective (LinearMap.congr_fun h (f i))
    rw [← hdb q1, ← hdb q2]; exact Finset.sum_congr rfl fun i _ => by rw [this i]
  · refine ⟨∑ i : Fin n, MulOpposite.op (Ψ (f i)) • e i, LinearMap.ext fun φ => ?_⟩
    conv_rhs => rw [← hdb_f φ, map_sum]
    change (φ (∑ i : Fin n, MulOpposite.op (Ψ (f i)) • e i)).unop =
      ∑ i : Fin n, Ψ ((φ (e i)).unop • f i)
    rw [map_sum, show (∑ i : Fin n, φ (MulOpposite.op (Ψ (f i)) • e i)).unop =
      ∑ i : Fin n, (φ (MulOpposite.op (Ψ (f i)) • e i)).unop from
        map_sum (MulOpposite.opAddEquiv.symm) _ _]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, Ψ.map_smul]; rfl

/-- Left dual of a finite projective right `A`-module is finite and projective over `A`. -/
lemma leftDual_proj_finite_and_proj (Q : Type u) [AddCommGroup Q] [Module Aᵐᵒᵖ Q]
    [Module.Finite Aᵐᵒᵖ Q] [Module.Projective Aᵐᵒᵖ Q] :
    Module.Finite A (Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) ∧ Module.Projective A (Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) := by
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ Q
  obtain ⟨s, hps⟩ := Module.projective_lifting_property p LinearMap.id hp
  let pstar : (Fin r → A) →ₗ[A] (Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) :=
    { toFun := fun v =>
        { toFun := fun q => ∑ i : Fin r, s q i * MulOpposite.op (v i)
          map_add' := fun q1 q2 => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [map_add, Pi.add_apply, add_mul]
          map_smul' := fun a q => by
            change ∑ i : Fin r, s (a • q) i * MulOpposite.op (v i) =
              a * ∑ i : Fin r, s q i * MulOpposite.op (v i)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc] }
      map_add' := fun v1 v2 => LinearMap.ext fun q => by
        change ∑ i : Fin r, s q i * MulOpposite.op (v1 i + v2 i) =
          (∑ i : Fin r, s q i * MulOpposite.op (v1 i)) + (∑ i : Fin r, s q i * MulOpposite.op (v2 i))
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [MulOpposite.op_add, mul_add]
      map_smul' := fun a v => LinearMap.ext fun q => by
        change ∑ i : Fin r, s q i * MulOpposite.op (a * v i) =
          (∑ i : Fin r, s q i * MulOpposite.op (v i)) * MulOpposite.op a
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [MulOpposite.op_mul, mul_assoc] }
  let sstar : (Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] (Fin r → A) :=
    { toFun := fun φ i => (φ (p (Pi.single i 1))).unop
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun a φ => funext fun i => by
        change (φ (p (Pi.single i 1)) * MulOpposite.op a).unop = a * (φ (p (Pi.single i 1))).unop
        rfl }
  have hcomp : pstar.comp sstar = LinearMap.id := LinearMap.ext fun φ => LinearMap.ext fun q => by
    change ∑ i : Fin r, s q i * φ (p (Pi.single i 1)) = φ q
    have hs_eq : s q = ∑ i : Fin r, s q i • Pi.single i (1 : Aᵐᵒᵖ) := funext fun j => by
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h1 : p (s q) = q := LinearMap.congr_fun hps q
    change ∑ i : Fin r, s q i * φ (p (Pi.single i 1)) = φ q
    conv_rhs => rw [← h1, hs_eq, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]; rfl
  exact ⟨Module.Finite.of_surjective pstar (fun φ => ⟨sstar φ, LinearMap.congr_fun hcomp φ⟩),
    Module.Projective.of_split sstar pstar hcomp⟩

/-- Dual of a finite-dimensional product is the product of the duals. -/
def dualRProdEquiv {X Y : Type u}
    [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module K₀ X] [IsScalarTower K₀ Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y] [Module K₀ Y] [IsScalarTower K₀ Aᵐᵒᵖ Y] :
    DualR K₀ A (X × Y) ≃ₗ[A] (DualR K₀ A X × DualR K₀ A Y) where
  toFun φ :=
    (dualRMap (LinearMap.inl Aᵐᵒᵖ X Y) φ, dualRMap (LinearMap.inr Aᵐᵒᵖ X Y) φ)
  invFun p :=
    { toFun := fun xy => p.1 xy.1 + p.2 xy.2
      map_add' := fun x y => by rw [Prod.fst_add, Prod.snd_add, map_add, map_add]; abel
      map_smul' := fun c xy => by
        change p.1 (c • xy.1) + p.2 (c • xy.2) = c • (p.1 xy.1 + p.2 xy.2)
        rw [map_smul, map_smul, smul_add] }
  left_inv φ := LinearMap.ext fun ⟨x, y⟩ => by
    change φ (x, 0) + φ (0, y) = φ (x, y)
    rw [← map_add]; congr 1; exact Prod.ext (add_zero x) (zero_add y)
  right_inv := fun ⟨φ1, φ2⟩ => Prod.ext
    (LinearMap.ext fun x => by change φ1 x + φ2 0 = φ1 x; rw [map_zero, add_zero])
    (LinearMap.ext fun y => by change φ1 0 + φ2 y = φ2 y; rw [map_zero, zero_add])
  map_add' _ _ := rfl
  map_smul' a φ := Prod.ext
    (LinearMap.ext fun x => by
      change φ (MulOpposite.op a • (x, (0 : Y))) = φ (MulOpposite.op a • x, (0 : Y))
      congr 1; exact Prod.ext rfl (smul_zero (MulOpposite.op a)))
    (LinearMap.ext fun y => by
      change φ (MulOpposite.op a • ((0 : X), y)) = φ ((0 : X), MulOpposite.op a • y)
      congr 1; exact Prod.ext (smul_zero (MulOpposite.op a)) rfl)

/-- Exactness of `DualL` on a right-exact sequence `Q₁ → Q₀ → C → 0` coming from `0 → C → I₀ → I₁`. -/
lemma dualL_coker_equiv [FiniteDimensional K₀ A]
    {C I₀ I₁ : Type u}
    [AddCommGroup C] [Module A C] [Module K₀ C] [IsScalarTower K₀ A C] [Module.Finite A C]
    [AddCommGroup I₀] [Module A I₀] [Module K₀ I₀] [IsScalarTower K₀ A I₀] [Module.Finite A I₀]
    [AddCommGroup I₁] [Module A I₁] [Module K₀ I₁] [IsScalarTower K₀ A I₁] [Module.Finite A I₁]
    (ι₀ : C →ₗ[A] I₀) (d₀' : I₀ →ₗ[A] I₁)
    (hι₀ : Function.Injective ι₀) (hex : ι₀.range = d₀'.ker) :
    Nonempty ((DualL K₀ A I₀ ⧸ (dualLMap d₀').range) ≃ₗ[Aᵐᵒᵖ] DualL K₀ A C) := by
  haveI : Module.Finite K₀ C := finite_k_of_tower_A (K₀ := K₀) (A := A) C
  haveI : Module.Finite K₀ I₀ := finite_k_of_tower_A (K₀ := K₀) (A := A) I₀
  haveI : Module.Finite K₀ I₁ := finite_k_of_tower_A (K₀ := K₀) (A := A) I₁
  let p : DualL K₀ A I₀ →ₗ[Aᵐᵒᵖ] DualL K₀ A C := dualLMap ι₀
  have hp_surj : Function.Surjective p := fun ψ => by
    let e : C ≃ₗ[K₀] (ι₀.range.restrictScalars K₀) := LinearEquiv.ofBijective
      ({ toFun := fun c => ⟨ι₀ c, ⟨c, rfl⟩⟩
         map_add' := fun x y => Subtype.ext (map_add ι₀ x y)
         map_smul' := fun c x => Subtype.ext (by
           show ι₀ (c • x) = c • ι₀ x
           have h1 : c • x = algebraMap K₀ A c • x := (algebraMap_smul A c x).symm
           have h2 : c • ι₀ x = algebraMap K₀ A c • ι₀ x := (algebraMap_smul A c (ι₀ x)).symm
           rw [h1, h2, ι₀.map_smul]) } : C →ₗ[K₀] (ι₀.range.restrictScalars K₀))
      ⟨fun x y h => hι₀ (congrArg Subtype.val h), fun ⟨_, ⟨c, hc⟩⟩ => ⟨c, Subtype.ext hc⟩⟩
    obtain ⟨S, hS⟩ := Submodule.exists_isCompl (ι₀.range.restrictScalars K₀)
    let pr : I₀ →ₗ[K₀] (ι₀.range.restrictScalars K₀) := Submodule.projectionOnto _ S hS
    let ψk : C →ₗ[K₀] K₀ := ⟨⟨ψ, ψ.map_add'⟩, ψ.map_smul'⟩
    let φk : I₀ →ₗ[K₀] K₀ := (ψk.comp e.symm.toLinearMap).comp pr
    refine ⟨⟨⟨φk, φk.map_add'⟩, φk.map_smul'⟩, LinearMap.ext fun c => ?_⟩
    change ψk (e.symm (pr (ι₀ c))) = ψ c
    have hpr : pr (ι₀ c) = e c :=
      Submodule.projectionOnto_apply_left hS ⟨ι₀ c, ⟨c, rfl⟩⟩
    rw [hpr, e.symm_apply_apply]; rfl
  have hp_ker : p.ker = (dualLMap d₀').range := by
    ext φ; constructor
    · intro hφ
      let d₀k : I₀ →ₗ[K₀] I₁ :=
        { toFun := d₀'
          map_add' := d₀'.map_add'
          map_smul' := fun c x => by
            show d₀' (c • x) = c • d₀' x
            have h1 : c • x = algebraMap K₀ A c • x := (algebraMap_smul A c x).symm
            have h2 : c • d₀' x = algebraMap K₀ A c • d₀' x := (algebraMap_smul A c (d₀' x)).symm
            rw [h1, h2, d₀'.map_smul] }
      let φk : I₀ →ₗ[K₀] K₀ := ⟨⟨φ, φ.map_add'⟩, φ.map_smul'⟩
      obtain ⟨χk, hχk⟩ := exists_factor_of_ker_annih d₀k φk fun x hx => by
        have hx' : x ∈ ι₀.range := hex.symm ▸ (hx : x ∈ d₀'.ker)
        obtain ⟨c, rfl⟩ := hx'
        exact LinearMap.congr_fun hφ c
      refine ⟨⟨⟨χk, χk.map_add'⟩, χk.map_smul'⟩, LinearMap.ext fun x => ?_⟩
      exact (LinearMap.congr_fun hχk x).symm
    · rintro ⟨χ, rfl⟩; exact LinearMap.ext fun c => by
        change χ (d₀' (ι₀ c)) = 0
        have : ι₀ c ∈ d₀'.ker := hex ▸ ⟨c, rfl⟩
        rw [show d₀' (ι₀ c) = 0 from this, map_zero]
  exact ⟨(Submodule.quotEquivOfEq (dualLMap d₀').range p.ker hp_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective p hp_surj)⟩

/-- Helper: concrete pushout of `ι : C →ₗ[A] Y` and `f : C →ₗ[A] M`, forming `E = (M × Y) ⧸ {(f c, -ι c)}`. -/
lemma pushout_left_almost_split {C Y Z M : Type u}
    [AddCommGroup C] [Module A C] [AddCommGroup Y] [Module A Y]
    [AddCommGroup Z] [Module A Z] [AddCommGroup M] [Module A M]
    (ι : C →ₗ[A] Y) (π : Y →ₗ[A] Z)
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : ι.range = π.ker)
    (hRAS : ∀ (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N]
      (g : N →ₗ[A] Z), (¬ ∃ s : Z →ₗ[A] N, g.comp s = LinearMap.id) →
      ∃ k : N →ₗ[A] Y, π.comp k = g)
    (hRMin : ∀ h : Y →ₗ[A] Y, π.comp h = π → Function.Bijective h)
    [Module.Finite A Y] [Module.Finite A M] [Module.Finite A Z]
    (f : C →ₗ[A] M) (hf_nosplit : ¬ ∃ r : M →ₗ[A] C, r.comp f = LinearMap.id) :
    ∃ k : Y →ₗ[A] M, k.comp ι = f := by
  let incl : C →ₗ[A] (M × Y) :=
    { toFun := fun c => (f c, -ι c)
      map_add' := fun x y => Prod.ext (map_add f x y) (by
        change -ι (x + y) = -ι x + -ι y; rw [map_add, neg_add])
      map_smul' := fun r c => Prod.ext (map_smul f r c) (by
        change -ι (r • c) = r • (-ι c); rw [map_smul, smul_neg]) }
  let E := (M × Y) ⧸ incl.range
  let qE : (M × Y) →ₗ[A] E := incl.range.mkQ
  let ι' : M →ₗ[A] E := qE.comp (LinearMap.inl A M Y)
  let f' : Y →ₗ[A] E := qE.comp (LinearMap.inr A M Y)
  let π0 : (M × Y) →ₗ[A] Z := π.comp (LinearMap.snd A M Y)
  have hπ0_van : incl.range ≤ π0.ker := by
    rintro _ ⟨c, rfl⟩
    change π (-ι c) = 0
    have h0 : π (ι c) = 0 := by change ι c ∈ π.ker; rw [← hex]; exact ⟨c, rfl⟩
    rw [map_neg, h0, neg_zero]
  let π' : E →ₗ[A] Z := Submodule.liftQ incl.range π0 hπ0_van
  have hπ'f' : π'.comp f' = π := LinearMap.ext fun _ => rfl
  have hπ'ι' : π'.comp ι' = 0 := LinearMap.ext fun m => map_zero π
  have hf'ι : f'.comp ι = ι'.comp f := LinearMap.ext fun c => by
    change qE (0, ι c) = qE (f c, 0)
    have hmem : (f c, -ι c) ∈ incl.range := ⟨c, rfl⟩
    have h0 : qE (f c, -ι c) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem
    have hsub : (f c, (0 : Y)) - (0, ι c) = (f c, -ι c) := Prod.ext (sub_zero _) (zero_sub _)
    exact (sub_eq_zero.mp (by rw [← map_sub, hsub, h0])).symm
  have hι'_inj : Function.Injective ι' := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    have hmem : (m, (0 : Y)) ∈ incl.range := (Submodule.Quotient.mk_eq_zero _).mp hm
    obtain ⟨c, hc⟩ := hmem
    have hc1 : f c = m := congrArg Prod.fst hc
    have hc2 : -ι c = 0 := congrArg Prod.snd hc
    have hc0 : c = 0 := hι (by rw [neg_eq_zero.mp hc2, map_zero])
    rw [← hc1, hc0, map_zero]
  have hπ'_ker : ι'.range = π'.ker := by
    ext e; constructor
    · rintro ⟨m, rfl⟩; exact LinearMap.congr_fun hπ'ι' m
    · intro he
      obtain ⟨⟨m, y⟩, rfl⟩ := Submodule.mkQ_surjective incl.range e
      have hpy : π y = 0 := he
      obtain ⟨c, hc⟩ : y ∈ ι.range := hex.symm ▸ hpy
      refine ⟨m + f c, ?_⟩
      change qE (m + f c, 0) = qE (m, y)
      have hmem : (f c, -ι c) ∈ incl.range := ⟨c, rfl⟩
      have h0 : qE (f c, -ι c) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem
      have : (m + f c, (0 : Y)) - (m, y) = (f c, -ι c) :=
        Prod.ext (by change (m + f c) - m = f c; abel) (by change (0 : Y) - y = -ι c; rw [hc]; abel)
      exact sub_eq_zero.mp (by rw [← map_sub, this, h0])
  haveI : Module.Finite A Y → Module.Finite A E := fun _ => by
    haveI : Module.Finite A (M × Y) := finite_prod_A
    exact Module.Finite.of_surjective qE (Submodule.mkQ_surjective _)
  haveI : Module.Finite A E := by
    haveI : Module.Finite A (M × Y) := finite_prod_A
    exact Module.Finite.of_surjective qE (Submodule.mkQ_surjective _)
  have hsplit : ∃ s' : Z →ₗ[A] E, π'.comp s' = LinearMap.id := by
    by_contra hns
    obtain ⟨t, ht⟩ := hRAS E π' hns
    have hbij : Function.Bijective (t.comp f') :=
      hRMin (t.comp f') (LinearMap.ext fun y => by
        change π (t (f' y)) = π y
        have h1 : π (t (f' y)) = π' (f' y) := LinearMap.congr_fun ht (f' y)
        exact h1.trans (LinearMap.congr_fun hπ'f' y))
    let uE : Y ≃ₗ[A] Y := LinearEquiv.ofBijective (t.comp f') hbij
    let u : E →ₗ[A] Y := uE.symm.toLinearMap.comp t
    have huf' : ∀ y : Y, u (f' y) = y := fun y => uE.symm_apply_apply y
    have hland : ∀ m : M, u (ι' m) ∈ ι.range := fun m => by
      rw [hex]
      change π (uE.symm (t (ι' m))) = 0
      have hπu : ∀ y : Y, π (uE y) = π y := fun y => by
        change π (t (f' y)) = π y
        exact (LinearMap.congr_fun ht (f' y)).trans (LinearMap.congr_fun hπ'f' y)
      calc π (uE.symm (t (ι' m)))
          = π (uE (uE.symm (t (ι' m)))) := (hπu _).symm
        _ = π (t (ι' m)) := by rw [uE.apply_symm_apply]
        _ = π' (ι' m) := LinearMap.congr_fun ht (ι' m)
        _ = 0 := LinearMap.congr_fun hπ'ι' m
    let eCI : C ≃ₗ[A] ι.range := LinearEquiv.ofInjective ι hι
    let r : M →ₗ[A] C :=
      eCI.symm.toLinearMap.comp ((u.comp ι').codRestrict ι.range hland)
    refine hf_nosplit ⟨r, LinearMap.ext fun c => ?_⟩
    apply eCI.injective
    have hr : eCI (r (f c)) = ⟨u (ι' (f c)), hland (f c)⟩ := eCI.apply_symm_apply _
    change eCI (r (f c)) = eCI c
    rw [hr]; apply Subtype.ext
    change u (ι' (f c)) = ι c
    have hf'ιc : f' (ι c) = ι' (f c) := LinearMap.congr_fun hf'ι c
    rw [← hf'ιc]
    exact huf' (ι c)
  obtain ⟨s', hs'⟩ := hsplit
  have hret_land : ∀ e : E, e - s' (π' e) ∈ ι'.range := fun e => by
    rw [hπ'_ker]; change π' (e - s' (π' e)) = 0
    rw [map_sub, show π' (s' (π' e)) = π' e from LinearMap.congr_fun hs' (π' e), sub_self]
  let eME : M ≃ₗ[A] ι'.range := LinearEquiv.ofInjective ι' hι'_inj
  let retM : E →ₗ[A] ι'.range :=
    { toFun := fun e => ⟨e - s' (π' e), hret_land e⟩
      map_add' := fun x y => Subtype.ext (by
        change (x + y) - s' (π' (x + y)) = (x - s' (π' x)) + (y - s' (π' y))
        rw [map_add, map_add]; abel)
      map_smul' := fun r x => Subtype.ext (by
        change r • x - s' (π' (r • x)) = r • (x - s' (π' x))
        rw [map_smul, map_smul, smul_sub]) }
  let s : E →ₗ[A] M := eME.symm.toLinearMap.comp retM
  refine ⟨s.comp f', LinearMap.ext fun c => ?_⟩
  apply eME.injective
  have h1 : eME (s (f' (ι c))) = retM (f' (ι c)) := eME.apply_symm_apply _
  change eME (s (f' (ι c))) = eME (f c)
  rw [h1]; apply Subtype.ext
  change f' (ι c) - s' (π' (f' (ι c))) = ι' (f c)
  have hf'ιc : f' (ι c) = ι' (f c) := LinearMap.congr_fun hf'ι c
  rw [hf'ιc]
  have hπ'0 : π' (ι' (f c)) = 0 := LinearMap.congr_fun hπ'ι' (f c)
  rw [hπ'0, map_zero, sub_zero]

/-! ### Main existence theorem -/

/-- Extracted Step 4: indecomposability of `Z = Q₁* ⧸ d₀*.range` from indecomposability of
    non-injective `C`, via `cokernel_rightDual_stable_iso` and `cancel_direct_summand`. -/
private lemma isIndecMod_coker_of_copres [FiniteDimensional K₀ A]
    (C : Type u) [AddCommGroup C] [Module A C] [Module.Finite A C]
    [Module K₀ C] [IsScalarTower K₀ A C] [Module.Finite K₀ C]
    (hC_ind : IsIndecMod (A := A) C) (hC_noninj : ¬ Module.Injective A C)
    (I₀ I₁ : Type u) [AddCommGroup I₀] [Module A I₀] [AddCommGroup I₁] [Module A I₁]
    [Module.Finite A I₀] [Module.Finite A I₁] [Module.Injective A I₀] [Module.Injective A I₁]
    (ι₀ : C →ₗ[A] I₀) (d₀' : I₀ →ₗ[A] I₁)
    (hι₀_inj : Function.Injective ι₀) (hd₀'_ker : ι₀.range = d₀'.ker)
    (Q₀ Q₁ : Type u) [AddCommGroup Q₀] [Module Aᵐᵒᵖ Q₀] [AddCommGroup Q₁] [Module Aᵐᵒᵖ Q₁]
    [Module.Finite Aᵐᵒᵖ Q₀] [Module.Finite Aᵐᵒᵖ Q₁]
    [Module.Projective Aᵐᵒᵖ Q₀] [Module.Projective Aᵐᵒᵖ Q₁]
    (d₀ : Q₁ →ₗ[Aᵐᵒᵖ] Q₀)
    (evQ₀ : Q₀ ≃ₗ[Aᵐᵒᵖ] ((Q₀ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] A))
    (evQ₁ : Q₁ ≃ₗ[Aᵐᵒᵖ] ((Q₁ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] A))
    (hevd : ∀ q₁ φ₀, (evQ₀ (d₀ q₁)) φ₀ = (evQ₁ q₁) (dualMapR d₀ φ₀))
    (heDC : Nonempty ((Q₀ ⧸ LinearMap.range d₀) ≃ₗ[Aᵐᵒᵖ] DualL K₀ A C))
    (h_no_split_Q1 : ∀ e : (Q₁ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] (Q₁ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ),
      e.comp e = e → e.comp (dualMapR d₀) = 0 → e = 0)
    (hZ_nonproj : ¬ Module.Projective A ((Q₁ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) ⧸ (dualMapR d₀).range)) :
    IsIndecMod (A := A) ((Q₁ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) ⧸ (dualMapR d₀).range) := by
  let Q₀s := Q₀ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ
  let Q₁s := Q₁ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ
  have hQ₀s_fp := leftDual_proj_finite_and_proj (A := A) Q₀
  have hQ₁s_fp := leftDual_proj_finite_and_proj (A := A) Q₁
  haveI : Module.Finite A Q₀s := hQ₀s_fp.1
  haveI : Module.Projective A Q₀s := hQ₀s_fp.2
  haveI : Module.Finite A Q₁s := hQ₁s_fp.1
  haveI : Module.Projective A Q₁s := hQ₁s_fp.2
  let d₀s : Q₀s →ₗ[A] Q₁s := dualMapR d₀
  let Z := Q₁s ⧸ d₀s.range
  let πZ : Q₁s →ₗ[A] Z := d₀s.range.mkQ
  have hπZ_surj : Function.Surjective πZ := Submodule.mkQ_surjective _
  refine ⟨by
    by_contra hnt
    have hsub : Subsingleton Z := not_nontrivial_iff_subsingleton.mp hnt
    exact hZ_nonproj (Module.Projective.of_split (0 : Z →ₗ[A] (Fin 0 → A)) 0
      (LinearMap.ext fun z => Subsingleton.elim _ _)), fun eZ heZ => ?_⟩
  let Z₁ := eZ.range
  let Z₂ := eZ.ker
  let eSplit : Z ≃ₗ[A] (Z₁ × Z₂) :=
    { toFun := fun z => (⟨eZ z, ⟨z, rfl⟩⟩, ⟨z - eZ z, by
        change eZ (z - eZ z) = 0; rw [map_sub, show eZ (eZ z) = eZ z from LinearMap.congr_fun heZ z, sub_self]⟩)
      invFun := fun p => p.1.1 + p.2.1
      left_inv := fun z => add_sub_cancel (eZ z) z
      right_inv := fun ⟨⟨_, ⟨y, rfl⟩⟩, ⟨z, hz⟩⟩ => by
        have h1 : eZ (eZ y + z) = eZ y := by
          rw [map_add, show eZ (eZ y) = eZ y from LinearMap.congr_fun heZ y, show eZ z = 0 from hz, add_zero]
        refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
        change (eZ y + z) - eZ (eZ y + z) = z; rw [h1]; abel
      map_add' := fun x y => Prod.ext (Subtype.ext (map_add eZ x y)) (Subtype.ext (by
        change (x + y) - eZ (x + y) = (x - eZ x) + (y - eZ y); rw [map_add]; abel))
      map_smul' := fun r x => Prod.ext (Subtype.ext (map_smul eZ r x)) (Subtype.ext (by
        change r • x - eZ (r • x) = r • (x - eZ x); rw [map_smul, smul_sub])) }
  haveI : Module.Finite A Z := Module.Finite.of_surjective πZ hπZ_surj
  haveI : Module.Finite A Z₁ := Module.Finite.of_surjective eZ.rangeRestrict eZ.surjective_rangeRestrict
  let qker : Z →ₗ[A] Z₂ := (LinearMap.id - eZ).codRestrict Z₂ fun z => by
    change eZ (z - eZ z) = 0; rw [map_sub, show eZ (eZ z) = eZ z from LinearMap.congr_fun heZ z, sub_self]
  haveI : Module.Finite A Z₂ := Module.Finite.of_surjective qker
    (fun ⟨z, hz⟩ => ⟨z, Subtype.ext (by change z - eZ z = z; rw [show eZ z = 0 from hz, sub_zero])⟩)
  haveI : IsNoetherianRing A := isNoetherianRing_of_fd (K₀ := K₀)
  obtain ⟨nr1, nr0, f₁l, g₁l, hg₁s, hex₁l⟩ :=
    exists_finite_free_presentation (ModuleCat.of A Z₁)
  obtain ⟨ns1, ns0, f₂l, g₂l, hg₂s, hex₂l⟩ :=
    exists_finite_free_presentation (ModuleCat.of A Z₂)
  let R₁ := ModuleCat.of A (Fin nr1 → A)
  let R₀ := ModuleCat.of A (Fin nr0 → A)
  let S₁ := ModuleCat.of A (Fin ns1 → A)
  let S₀ := ModuleCat.of A (Fin ns0 → A)
  let f₁ : R₁ ⟶ R₀ := ModuleCat.ofHom f₁l
  let g₁ : R₀ ⟶ ModuleCat.of A Z₁ := ModuleCat.ofHom g₁l
  let f₂ : S₁ ⟶ S₀ := ModuleCat.ofHom f₂l
  let g₂ : S₀ ⟶ ModuleCat.of A Z₂ := ModuleCat.ofHom g₂l
  have hfg₁ : f₁ ≫ g₁ = 0 := by
    apply ModuleCat.hom_ext; exact LinearMap.ext fun r => (hex₁l (f₁l r)).mpr ⟨r, rfl⟩
  have hfg₂ : f₂ ≫ g₂ = 0 := by
    apply ModuleCat.hom_ext; exact LinearMap.ext fun s => (hex₂l (f₂l s)).mpr ⟨s, rfl⟩
  have hg₁_s : Function.Surjective g₁.hom := hg₁s
  have hg₂_s : Function.Surjective g₂.hom := hg₂s
  have hex₁ : (ShortComplex.mk f₁ g₁ hfg₁).Exact :=
    (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => (hex₁l x).mp hx
  have hex₂ : (ShortComplex.mk f₂ g₂ hfg₂).Exact :=
    (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => (hex₂l x).mp hx
  haveI : Module.Finite A R₁ := inferInstanceAs (Module.Finite A (Fin nr1 → A))
  haveI : Module.Finite A R₀ := inferInstanceAs (Module.Finite A (Fin nr0 → A))
  haveI : Module.Finite A S₁ := inferInstanceAs (Module.Finite A (Fin ns1 → A))
  haveI : Module.Finite A S₀ := inferInstanceAs (Module.Finite A (Fin ns0 → A))
  haveI : Module.Projective A R₁ := inferInstanceAs (Module.Projective A (Fin nr1 → A))
  haveI : Module.Projective A R₀ := inferInstanceAs (Module.Projective A (Fin nr0 → A))
  haveI : Module.Projective A S₁ := inferInstanceAs (Module.Projective A (Fin ns1 → A))
  haveI : Module.Projective A S₀ := inferInstanceAs (Module.Projective A (Fin ns0 → A))
  haveI : Projective R₁ := ModuleCat.projective_of_categoryTheory_projective R₁
  haveI : Projective R₀ := ModuleCat.projective_of_categoryTheory_projective R₀
  haveI : Projective S₁ := ModuleCat.projective_of_categoryTheory_projective S₁
  haveI : Projective S₀ := ModuleCat.projective_of_categoryTheory_projective S₀
  let fP : ModuleCat.of A (R₁ × S₁) ⟶ ModuleCat.of A (R₀ × S₀) :=
    ModuleCat.ofHom (f₁.hom.prodMap f₂.hom)
  let gP : ModuleCat.of A (R₀ × S₀) ⟶ ModuleCat.of A Z :=
    ModuleCat.ofHom (eSplit.symm.toLinearMap.comp (g₁.hom.prodMap g₂.hom))
  have hfgP : fP ≫ gP = 0 := by
    apply ModuleCat.hom_ext; refine LinearMap.ext fun ⟨r, s⟩ => ?_
    change eSplit.symm ((f₁ ≫ g₁) r, (f₂ ≫ g₂) s) = 0
    rw [hfg₁, hfg₂]; exact map_zero eSplit.symm
  haveI : Module.Finite A (R₁ × S₁) := finite_prod_A
  haveI : Module.Finite A (R₀ × S₀) := finite_prod_A
  haveI : Module.Projective A (R₁ × S₁) := projective_prod_mod
  haveI : Module.Projective A (R₀ × S₀) := projective_prod_mod
  haveI : Projective (ModuleCat.of A (R₁ × S₁)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  haveI : Projective (ModuleCat.of A (R₀ × S₀)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  haveI : Projective (ModuleCat.of A Q₀s) := ModuleCat.projective_of_categoryTheory_projective _
  haveI : Projective (ModuleCat.of A Q₁s) := ModuleCat.projective_of_categoryTheory_projective _
  haveI : Epi (ModuleCat.ofHom πZ : ModuleCat.of A Q₁s ⟶ ModuleCat.of A Z) :=
    (ModuleCat.epi_iff_surjective _).mpr hπZ_surj
  haveI : Epi gP := (ModuleCat.epi_iff_surjective _).mpr fun z => by
    obtain ⟨r, hr⟩ := hg₁_s (eSplit z).1
    obtain ⟨s, hs⟩ := hg₂_s (eSplit z).2
    exact ⟨(r, s), by change eSplit.symm (g₁.hom r, g₂.hom s) = z; rw [hr, hs, eSplit.symm_apply_apply]⟩
  have hex_Q : (ShortComplex.mk (ModuleCat.ofHom d₀s : ModuleCat.of A Q₀s ⟶ ModuleCat.of A Q₁s)
      (ModuleCat.ofHom πZ) (by apply ModuleCat.hom_ext; exact LinearMap.ext fun φ =>
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ, rfl⟩)).Exact :=
    (ShortComplex.moduleCat_exact_iff _).mpr fun φ hφ => (Submodule.Quotient.mk_eq_zero _).mp hφ
  have hex_P : (ShortComplex.mk fP gP hfgP).Exact :=
    (ShortComplex.moduleCat_exact_iff _).mpr fun p hp => by
      obtain ⟨r, s⟩ := p
      have h0 : (g₁l r, g₂l s) = 0 := eSplit.symm.injective (hp.trans (map_zero eSplit.symm).symm)
      obtain ⟨r1, hr1⟩ := (hex₁l r).mp (congrArg Prod.fst h0)
      obtain ⟨s1, hs1⟩ := (hex₂l s).mp (congrArg Prod.snd h0)
      exact ⟨(r1, s1), Prod.ext hr1 hs1⟩
  obtain ⟨W₁, W₂, _, _, hW₁f, hW₁p, _, _, hW₂f, hW₂p, ⟨eStab⟩⟩ :=
    cokernel_rightDual_stable_iso (ModuleCat.ofHom d₀s) (ModuleCat.ofHom πZ) _ fP gP hfgP hex_Q hex_P
  let eTrQ : ((Q₀s →ₗ[A] A) ⧸ LinearMap.range (dualMapL d₀s)) ≃ₗ[Aᵐᵒᵖ]
      (Q₀ ⧸ LinearMap.range d₀) :=
    { toFun := Submodule.liftQ _ (d₀.range.mkQ.comp evQ₀.symm.toLinearMap) (by
        rintro _ ⟨ψ, rfl⟩
        change d₀.range.mkQ (evQ₀.symm (ψ.comp d₀s)) = 0
        have heq : evQ₀.symm (ψ.comp d₀s) = d₀ (evQ₁.symm ψ) := evQ₀.injective (LinearMap.ext fun φ₀ => by
          have h0 := evQ₀.apply_symm_apply (ψ.comp d₀s)
          have h1 := evQ₁.apply_symm_apply ψ
          have h2 := hevd (evQ₁.symm ψ) φ₀
          rw [h2]
          change (evQ₀ (evQ₀.symm (ψ.comp d₀s))) φ₀ = (evQ₁ (evQ₁.symm ψ)) (d₀s φ₀)
          rw [h0, h1]; rfl)
        rw [heq]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩)
      invFun := Submodule.liftQ _ ((dualMapL d₀s).range.mkQ.comp evQ₀.toLinearMap) (by
        rintro _ ⟨q₁, rfl⟩
        change (dualMapL d₀s).range.mkQ (evQ₀ (d₀ q₁)) = 0
        have heq : evQ₀ (d₀ q₁) = dualMapL d₀s (evQ₁ q₁) := LinearMap.ext fun φ₀ => hevd q₁ φ₀
        rw [heq]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩)
      left_inv := fun x => by
        obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ x
        change (dualMapL d₀s).range.mkQ (evQ₀ (evQ₀.symm ψ)) = (dualMapL d₀s).range.mkQ ψ
        rw [evQ₀.apply_symm_apply]
      right_inv := fun y => by
        obtain ⟨q₀, rfl⟩ := Submodule.mkQ_surjective _ y
        change d₀.range.mkQ (evQ₀.symm (evQ₀ q₀)) = d₀.range.mkQ q₀
        rw [evQ₀.symm_apply_apply]
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun _ _ => map_smul _ _ _ }
  obtain ⟨eDC⟩ := heDC
  let Tr₁ := (R₁ →ₗ[A] A) ⧸ LinearMap.range (dualMapL f₁.hom)
  let Tr₂ := (S₁ →ₗ[A] A) ⧸ LinearMap.range (dualMapL f₂.hom)
  let eTrP : (((R₁ × S₁) →ₗ[A] A) ⧸ LinearMap.range (dualMapL fP.hom)) ≃ₗ[Aᵐᵒᵖ] (Tr₁ × Tr₂) :=
    let pr : ((R₁ × S₁) →ₗ[A] A) →ₗ[Aᵐᵒᵖ] (Tr₁ × Tr₂) :=
      { toFun := fun φ =>
          ((dualMapL f₁.hom).range.mkQ (φ.comp (LinearMap.inl A R₁ S₁)),
           (dualMapL f₂.hom).range.mkQ (φ.comp (LinearMap.inr A R₁ S₁)))
        map_add' := fun φ1 φ2 => Prod.ext
          (map_add (dualMapL f₁.hom).range.mkQ (φ1.comp (LinearMap.inl A R₁ S₁)) (φ2.comp (LinearMap.inl A R₁ S₁)))
          (map_add (dualMapL f₂.hom).range.mkQ (φ1.comp (LinearMap.inr A R₁ S₁)) (φ2.comp (LinearMap.inr A R₁ S₁)))
        map_smul' := fun a φ => Prod.ext
          (by change (dualMapL f₁.hom).range.mkQ ((a • φ).comp (LinearMap.inl A R₁ S₁)) =
                a • (dualMapL f₁.hom).range.mkQ (φ.comp (LinearMap.inl A R₁ S₁))
              rw [← map_smul]; rfl)
          (by change (dualMapL f₂.hom).range.mkQ ((a • φ).comp (LinearMap.inr A R₁ S₁)) =
                a • (dualMapL f₂.hom).range.mkQ (φ.comp (LinearMap.inr A R₁ S₁))
              rw [← map_smul]; rfl) }
    let hker : pr.ker = LinearMap.range (dualMapL fP.hom) := by
      ext φ; constructor
      · intro hφ
        have h1 : φ.comp (LinearMap.inl A R₁ S₁) ∈ (dualMapL f₁.hom).range :=
          (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hφ)
        have h2 : φ.comp (LinearMap.inr A R₁ S₁) ∈ (dualMapL f₂.hom).range :=
          (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hφ)
        obtain ⟨ψ1, hψ1⟩ := h1; obtain ⟨ψ2, hψ2⟩ := h2
        let ψtot : (R₀ × S₀) →ₗ[A] A :=
          { toFun := fun rs => ψ1 rs.1 + ψ2 rs.2
            map_add' := fun x y => by
              change ψ1 (x.1 + y.1) + ψ2 (x.2 + y.2) = (ψ1 x.1 + ψ2 x.2) + (ψ1 y.1 + ψ2 y.2)
              rw [map_add, map_add]; abel
            map_smul' := fun a x => by
              change ψ1 (a • x.1) + ψ2 (a • x.2) = a • (ψ1 x.1 + ψ2 x.2)
              rw [map_smul, map_smul, smul_add] }
        refine ⟨ψtot, LinearMap.ext fun ⟨r, s⟩ => ?_⟩
        change ψ1 (f₁.hom r) + ψ2 (f₂.hom s) = φ (r, s)
        rw [show ψ1 (f₁.hom r) = φ (r, 0) from LinearMap.congr_fun hψ1 r,
            show ψ2 (f₂.hom s) = φ (0, s) from LinearMap.congr_fun hψ2 s,
            ← map_add]; congr 1; exact Prod.ext (add_zero r) (zero_add s)
      · rintro ⟨ψ, rfl⟩
        exact Prod.ext
          ((Submodule.Quotient.mk_eq_zero _).mpr ⟨ψ.comp (LinearMap.inl A R₀ S₀),
            LinearMap.ext fun r => by change ψ (f₁.hom r, 0) = ψ (f₁.hom r, f₂.hom 0); rw [map_zero]⟩)
          ((Submodule.Quotient.mk_eq_zero _).mpr ⟨ψ.comp (LinearMap.inr A R₀ S₀),
            LinearMap.ext fun s => by change ψ (0, f₂.hom s) = ψ (f₁.hom 0, f₂.hom s); rw [map_zero]⟩)
    have hsurj : Function.Surjective pr := fun ⟨a, b⟩ => by
      obtain ⟨φ1, rfl⟩ := Submodule.mkQ_surjective _ a
      obtain ⟨φ2, rfl⟩ := Submodule.mkQ_surjective _ b
      let φtot : (R₁ × S₁) →ₗ[A] A :=
        { toFun := fun rs => φ1 rs.1 + φ2 rs.2
          map_add' := fun x y => by
            change φ1 (x.1 + y.1) + φ2 (x.2 + y.2) = (φ1 x.1 + φ2 x.2) + (φ1 y.1 + φ2 y.2)
            rw [map_add, map_add]; abel
          map_smul' := fun r x => by
            change φ1 (r • x.1) + φ2 (r • x.2) = r • (φ1 x.1 + φ2 x.2)
            rw [map_smul, map_smul, smul_add] }
      refine ⟨φtot, Prod.ext
        (by change (dualMapL f₁.hom).range.mkQ _ = (dualMapL f₁.hom).range.mkQ φ1
            congr 1; exact LinearMap.ext fun r => by change φ1 r + φ2 0 = φ1 r; rw [map_zero, add_zero])
        (by change (dualMapL f₂.hom).range.mkQ _ = (dualMapL f₂.hom).range.mkQ φ2
            congr 1; exact LinearMap.ext fun s => by change φ1 0 + φ2 s = φ2 s; rw [map_zero, zero_add])⟩
    (Submodule.quotEquivOfEq _ pr.ker hker.symm).trans (LinearMap.quotKerEquivOfSurjective pr hsurj)
  letI := kModR K₀ A Tr₁; haveI := kModR_tower K₀ A Tr₁
  letI := kModR K₀ A Tr₂; haveI := kModR_tower K₀ A Tr₂
  letI := kModR K₀ A W₁; haveI := kModR_tower K₀ A W₁
  letI := kModR K₀ A W₂; haveI := kModR_tower K₀ A W₂
  haveI : Module.Finite Aᵐᵒᵖ Tr₁ := by
    haveI := (rightDual_proj_finite_and_proj R₁).1
    exact Module.Finite.of_surjective (dualMapL f₁.hom).range.mkQ (Submodule.mkQ_surjective _)
  haveI : Module.Finite Aᵐᵒᵖ Tr₂ := by
    haveI := (rightDual_proj_finite_and_proj S₁).1
    exact Module.Finite.of_surjective (dualMapL f₂.hom).range.mkQ (Submodule.mkQ_surjective _)
  haveI : Module.Finite A (DualR K₀ A Tr₁) := finite_A_dualR (K₀ := K₀) Tr₁
  haveI : Module.Finite A (DualR K₀ A Tr₂) := finite_A_dualR (K₀ := K₀) Tr₂
  haveI : Module.Finite A (DualR K₀ A W₁) := finite_A_dualR (K₀ := K₀) W₁
  haveI : Module.Finite A (DualR K₀ A W₂) := finite_A_dualR (K₀ := K₀) W₂
  have hD1_inj : Module.Injective A (DualR K₀ A W₁) := dualR_inj_of_proj (K₀ := K₀) W₁
  have hD2_inj : Module.Injective A (DualR K₀ A W₂) := dualR_inj_of_proj (K₀ := K₀) W₂
  let eR_tot : (DualL K₀ A C × W₁) ≃ₗ[Aᵐᵒᵖ] ((Tr₁ × Tr₂) × W₂) :=
    (((eTrQ.trans eDC).symm.prodCongr (LinearEquiv.refl Aᵐᵒᵖ W₁)).trans eStab).trans
      (eTrP.prodCongr (LinearEquiv.refl Aᵐᵒᵖ W₂))
  let eD_raw : DualR K₀ A ((Tr₁ × Tr₂) × W₂) ≃ₗ[A] DualR K₀ A (DualL K₀ A C × W₁) :=
    { toFun := fun φ => dualRMap eR_tot.toLinearMap φ
      invFun := fun ψ => dualRMap eR_tot.symm.toLinearMap ψ
      left_inv := fun φ => LinearMap.ext fun x => congrArg φ (eR_tot.apply_symm_apply x)
      right_inv := fun ψ => LinearMap.ext fun y => congrArg ψ (eR_tot.symm_apply_apply y)
      map_add' := fun φ ψ => map_add (dualRMap eR_tot.toLinearMap) φ ψ
      map_smul' := fun a φ => map_smul (dualRMap eR_tot.toLinearMap) a φ }
  let eD : (C × DualR K₀ A W₁) ≃ₗ[A] ((DualR K₀ A Tr₁ × DualR K₀ A Tr₂) × DualR K₀ A W₂) :=
    ((evalDualLEquiv (K₀ := K₀) C).prodCongr (LinearEquiv.refl A (DualR K₀ A W₁))).trans
      ((dualRProdEquiv (K₀ := K₀) (A := A)).symm.trans
        (eD_raw.symm.trans
          ((dualRProdEquiv (K₀ := K₀) (A := A)).trans
            ((dualRProdEquiv (K₀ := K₀) (A := A)).prodCongr (LinearEquiv.refl A _)))))
  let D₁ := DualR K₀ A Tr₁
  let D₂ := DualR K₀ A Tr₂
  let J₁ := DualR K₀ A W₁
  let J₂ := DualR K₀ A W₂
  let pC : ((D₁ × D₂) × J₂) →ₗ[A] C := (LinearMap.fst A C J₁).comp eD.symm.toLinearMap
  let iC : C →ₗ[A] ((D₁ × D₂) × J₂) := eD.toLinearMap.comp (LinearMap.inl A C J₁)
  let a1 : C →ₗ[A] C := pC.comp (({ toFun := fun p => ((p.1.1, 0), 0)
                                    map_add' := fun _ _ => Prod.ext (Prod.ext rfl (add_zero 0).symm) (add_zero 0).symm
                                    map_smul' := fun r _ => Prod.ext (Prod.ext rfl (smul_zero r).symm) (smul_zero r).symm } :
                                    ((D₁ × D₂) × J₂) →ₗ[A] ((D₁ × D₂) × J₂)).comp iC)
  let a2 : C →ₗ[A] C := pC.comp (({ toFun := fun p => ((0, p.1.2), 0)
                                    map_add' := fun _ _ => Prod.ext (Prod.ext (add_zero 0).symm rfl) (add_zero 0).symm
                                    map_smul' := fun r _ => Prod.ext (Prod.ext (smul_zero r).symm rfl) (smul_zero r).symm } :
                                    ((D₁ × D₂) × J₂) →ₗ[A] ((D₁ × D₂) × J₂)).comp iC)
  let a3 : C →ₗ[A] C := pC.comp (({ toFun := fun p => ((0, 0), p.2)
                                    map_add' := fun _ _ => Prod.ext (Prod.ext (add_zero 0).symm (add_zero 0).symm) rfl
                                    map_smul' := fun r _ => Prod.ext (Prod.ext (smul_zero r).symm (smul_zero r).symm) rfl } :
                                    ((D₁ × D₂) × J₂) →ₗ[A] ((D₁ × D₂) × J₂)).comp iC)
  have hsum3 : a1 + a2 + a3 = LinearMap.id := LinearMap.ext fun c => by
    change pC (((iC c).1.1, 0), 0) + pC ((0, (iC c).1.2), 0) + pC ((0, 0), (iC c).2) = c
    rw [← map_add, ← map_add]
    have : (((iC c).1.1, (0 : D₂)), (0 : J₂)) + (((0 : D₁), (iC c).1.2), (0 : J₂)) +
        (((0 : D₁), (0 : D₂)), (iC c).2) = iC c :=
      Prod.ext (Prod.ext (by simp) (by simp)) (by simp)
    rw [this]; exact congrArg Prod.fst (eD.symm_apply_apply (c, 0))
  have hna3 : ¬ Function.Bijective a3 := fun hb => by
    let u := LinearEquiv.ofBijective a3 hb
    let ιC : C →ₗ[A] J₂ := (LinearMap.snd A (D₁ × D₂) J₂).comp iC
    let rC : J₂ →ₗ[A] C := u.symm.toLinearMap.comp (pC.comp (LinearMap.inr A (D₁ × D₂) J₂))
    have hrι : ∀ c, rC (ιC c) = c := fun c => u.symm_apply_apply c
    exact hC_noninj ⟨fun {X Y} _ _ _ _ f hf g => by
      obtain ⟨h, hh⟩ := hD2_inj.out f hf (ιC.comp g)
      refine ⟨rC.comp h, fun x => ?_⟩
      change rC (h (f x)) = g x; rw [hh x]; exact hrι (g x)⟩
  have hfitC := (fitting_local (K₀ := K₀) C hC_ind).2
  have h12 : Function.Bijective a1 ∨ Function.Bijective a2 := by
    by_contra h; push Not at h
    have h12n := hfitC a1 a2 h.1 h.2
    have h123n := hfitC (a1 + a2) a3 h12n hna3
    rw [hsum3] at h123n; exact h123n Function.bijective_id
  have h_zero_of_split : ∀ {U : Type u} [AddCommGroup U] [Module A U] [Module.Finite A U]
      (pU : Z →ₗ[A] U) (hpU : Function.Surjective pU) (hUp : Module.Projective A U),
      Subsingleton U := fun {U} _ _ _ pU hpU hUp => by
    obtain ⟨sU, hsU⟩ := Module.projective_lifting_property (pU.comp πZ) LinearMap.id (hpU.comp hπZ_surj)
    let eU : Q₁s →ₗ[A] Q₁s := sU.comp (pU.comp πZ)
    have heU_idem : eU.comp eU = eU := LinearMap.ext fun φ => by
      change sU ((pU.comp πZ) (sU ((pU.comp πZ) φ))) = sU ((pU.comp πZ) φ)
      rw [show (pU.comp πZ) (sU ((pU.comp πZ) φ)) = (pU.comp πZ) φ from LinearMap.congr_fun hsU _]
    have heU_d0 : eU.comp d₀s = 0 := LinearMap.ext fun φ => by
      change sU (pU (πZ (d₀s φ))) = 0
      have : πZ (d₀s φ) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ, rfl⟩
      rw [this, map_zero, map_zero]
    have heU0 : eU = 0 := h_no_split_Q1 eU heU_idem heU_d0
    refine subsingleton_iff.mpr fun u1 u2 => ?_
    have h0 : ∀ u : U, u = 0 := fun u => by
      have hs : (pU.comp πZ) (sU u) = u := LinearMap.congr_fun hsU u
      have he0 : eU (sU u) = 0 := by rw [heU0]; rfl
      calc u = (pU.comp πZ) (sU u) := hs.symm
        _ = (pU.comp πZ) (sU ((pU.comp πZ) (sU u))) := congrArg (fun x => (pU.comp πZ) (sU x)) hs.symm
        _ = (pU.comp πZ) (eU (sU u)) := rfl
        _ = 0 := by rw [he0, map_zero]
    rw [h0 u1, h0 u2]
  have hsplit_cancel : ∀ {D D' : Type u} [AddCommGroup D] [Module A D] [Module.Finite A D]
      [AddCommGroup D'] [Module A D'] [Module.Finite A D']
      (eDD : (C × J₁) ≃ₗ[A] ((D × D') × J₂))
      (ιD : C →ₗ[A] D) (rD : D →ₗ[A] C),
      (∀ c, rD (ιD c) = c) → Module.Injective A D' := fun {D D'} _ _ _ _ _ _ eDD ιD rD hrD => by
    let eD0 : D ≃ₗ[A] (C × rD.ker) :=
      { toFun := fun d => (rD d, ⟨d - ιD (rD d), by
          change rD (d - ιD (rD d)) = 0; rw [map_sub, hrD, sub_self]⟩)
        invFun := fun p => ιD p.1 + p.2.1
        left_inv := fun d => add_sub_cancel _ _
        right_inv := fun ⟨c, ⟨z, hz⟩⟩ => by
          have h1 : rD (ιD c + z) = c := by rw [map_add, hrD, show rD z = 0 from hz, add_zero]
          refine Prod.ext h1 (Subtype.ext ?_)
          change (ιD c + z) - ιD (rD (ιD c + z)) = z; rw [h1]; abel
        map_add' := fun x y => Prod.ext (map_add rD x y) (Subtype.ext (by
          change (x + y) - ιD (rD (x + y)) = (x - ιD (rD x)) + (y - ιD (rD y))
          rw [map_add, map_add]; abel))
        map_smul' := fun r x => Prod.ext (map_smul rD r x) (Subtype.ext (by
          change r • x - ιD (rD (r • x)) = r • (x - ιD (rD x))
          rw [map_smul, map_smul, smul_sub])) }
    haveI : Module.Finite A rD.ker := Module.Finite.of_surjective
      ((LinearMap.id - ιD.comp rD).codRestrict rD.ker fun d => by
        change rD (d - ιD (rD d)) = 0; rw [map_sub, hrD, sub_self])
      (fun ⟨z, hz⟩ => ⟨z, Subtype.ext (by change z - ιD (rD z) = z; rw [show rD z = 0 from hz, map_zero, sub_zero])⟩)
    let eD_re : (C × J₁) ≃ₗ[A] (C × (rD.ker × (D' × J₂))) :=
      eDD.trans
        { toFun := fun p => ((eD0 p.1.1).1, ((eD0 p.1.1).2, (p.1.2, p.2)))
          invFun := fun q => ((eD0.symm (q.1, q.2.1), q.2.2.1), q.2.2.2)
          left_inv := fun p => Prod.ext (Prod.ext (eD0.symm_apply_apply p.1.1) rfl) rfl
          right_inv := fun q => by
            have h : eD0 (eD0.symm (q.1, q.2.1)) = (q.1, q.2.1) := eD0.apply_symm_apply (q.1, q.2.1)
            change ((eD0 (eD0.symm (q.1, q.2.1))).1, ((eD0 (eD0.symm (q.1, q.2.1))).2, (q.2.2.1, q.2.2.2))) = q
            rw [h]
          map_add' := fun x y => by
            have h : eD0 (x.1.1 + y.1.1) = eD0 x.1.1 + eD0 y.1.1 := map_add eD0 x.1.1 y.1.1
            change ((eD0 (x.1.1 + y.1.1)).1, ((eD0 (x.1.1 + y.1.1)).2, (x.1.2 + y.1.2, x.2 + y.2))) = _
            rw [h]; rfl
          map_smul' := fun r x => by
            have h : eD0 (r • x.1.1) = r • eD0 x.1.1 := map_smul eD0 r x.1.1
            change ((eD0 (r • x.1.1)).1, ((eD0 (r • x.1.1)).2, (r • x.1.2, r • x.2))) = _
            rw [h]; rfl }
    haveI : Module.Finite A (rD.ker × (D' × J₂)) := @finite_prod_A A _ rD.ker _ _ _ _ _ _ finite_prod_A
    obtain ⟨eJ1⟩ := cancel_direct_summand (K₀ := K₀) (A := A) _ C J₁ (rD.ker × (D' × J₂)) le_rfl ⟨eD_re⟩
    exact ⟨fun {X Y} _ _ _ _ f hf g => by
      let iD' : D' →ₗ[A] J₁ := eJ1.symm.toLinearMap.comp
        ((LinearMap.inr A rD.ker (D' × J₂)).comp (LinearMap.inl A D' J₂))
      let rD' : J₁ →ₗ[A] D' := (LinearMap.fst A D' J₂).comp
        ((LinearMap.snd A rD.ker (D' × J₂)).comp eJ1.toLinearMap)
      obtain ⟨h, hh⟩ := hD1_inj.out f hf (iD'.comp g)
      refine ⟨rD'.comp h, fun x => ?_⟩
      change rD' (h (f x)) = g x; rw [hh x]
      change ((eJ1 (eJ1.symm (0, (g x, 0)))).2).1 = g x; rw [eJ1.apply_symm_apply]⟩
  rcases h12 with hb1 | hb2
  · let u1 := LinearEquiv.ofBijective a1 hb1
    let ι1 : C →ₗ[A] D₁ := (LinearMap.fst A D₁ D₂).comp ((LinearMap.fst A (D₁ × D₂) J₂).comp iC)
    let r1 : D₁ →ₗ[A] C := u1.symm.toLinearMap.comp (pC.comp ((LinearMap.inl A (D₁ × D₂) J₂).comp (LinearMap.inl A D₁ D₂)))
    have hD2_inj' : Module.Injective A D₂ := hsplit_cancel eD ι1 r1 (fun c => u1.symm_apply_apply c)
    have hTr2_proj : Module.Projective Aᵐᵒᵖ Tr₂ := proj_of_dualR_inj (K₀ := K₀) Tr₂ hD2_inj'
    have hZ2_proj : Module.Projective A Z₂ :=
      proj_of_proj_Tr f₂.hom g₂.hom hg₂_s
        (SetLike.ext fun s => (ShortComplex.moduleCat_exact_iff _).mp hex₂ s |> fun h =>
          ⟨fun ⟨s1, hs1⟩ => by rw [← hs1]; exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfg₂) s1, h⟩)
        hTr2_proj
    have hZ2_sub : Subsingleton Z₂ := h_zero_of_split
      ((LinearMap.snd A Z₁ Z₂).comp eSplit.toLinearMap)
      (Prod.snd_surjective.comp eSplit.surjective) hZ2_proj
    right; refine LinearMap.ext fun z => ?_
    have hmem : z - eZ z ∈ Z₂ := by
      change eZ (z - eZ z) = 0; rw [map_sub, show eZ (eZ z) = eZ z from LinearMap.congr_fun heZ z, sub_self]
    have : (⟨z - eZ z, hmem⟩ : Z₂) = 0 := Subsingleton.elim _ _
    exact sub_eq_zero.mp (congrArg Subtype.val this) |>.symm
  · let u2 := LinearEquiv.ofBijective a2 hb2
    let ι2 : C →ₗ[A] D₂ := (LinearMap.snd A D₁ D₂).comp ((LinearMap.fst A (D₁ × D₂) J₂).comp iC)
    let r2 : D₂ →ₗ[A] C := u2.symm.toLinearMap.comp (pC.comp ((LinearMap.inl A (D₁ × D₂) J₂).comp (LinearMap.inr A D₁ D₂)))
    let eSwap : (C × J₁) ≃ₗ[A] ((D₂ × D₁) × J₂) :=
      eD.trans ((LinearEquiv.prodComm A D₁ D₂).prodCongr (LinearEquiv.refl A J₂))
    have hD1_inj' : Module.Injective A D₁ := hsplit_cancel eSwap ι2 r2 (fun c => u2.symm_apply_apply c)
    have hTr1_proj : Module.Projective Aᵐᵒᵖ Tr₁ := proj_of_dualR_inj (K₀ := K₀) Tr₁ hD1_inj'
    have hZ1_proj : Module.Projective A Z₁ :=
      proj_of_proj_Tr f₁.hom g₁.hom hg₁_s
        (SetLike.ext fun r => (ShortComplex.moduleCat_exact_iff _).mp hex₁ r |> fun h =>
          ⟨fun ⟨r1, hr1⟩ => by rw [← hr1]; exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfg₁) r1, h⟩)
        hTr1_proj
    have hZ1_sub : Subsingleton Z₁ := h_zero_of_split
      ((LinearMap.fst A Z₁ Z₂).comp eSplit.toLinearMap)
      (Prod.fst_surjective.comp eSplit.surjective) hZ1_proj
    left; refine LinearMap.ext fun z => ?_
    have : (⟨eZ z, ⟨z, rfl⟩⟩ : Z₁) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val this

/-- Extracted right-minimality lemma: for a non-split SES `0 → C → Y → Z → 0` with `C`
    indecomposable and `Y` finite-dimensional, any `h : End_A(Y)` over `Z` is bijective. -/
private lemma right_min_of_indec_ker [FiniteDimensional K₀ A]
    {C Y Z : Type u} [AddCommGroup C] [Module A C] [AddCommGroup Y] [Module A Y]
    [AddCommGroup Z] [Module A Z] [Module.Finite A Y]
    (hC_ind : IsIndecMod (A := A) C)
    (ι : C →ₗ[A] Y) (π : Y →ₗ[A] Z)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π)
    (hιπ_ker : ι.range = π.ker) (hno_split_π : ¬ ∃ s : Z →ₗ[A] Y, π.comp s = LinearMap.id)
    (h : Y →ₗ[A] Y) (hπh : π.comp h = π) : Function.Bijective h := by
  letI := kModL K₀ A Y; haveI := kModL_tower K₀ A Y
  haveI : Module.Finite K₀ Y := finite_k_of_tower_A (K₀ := K₀) (A := A) Y
  let k := Module.finrank K₀ Y
  obtain ⟨hdisj, _, hdec⟩ := fitting_decomp (K₀ := K₀) Y h
  have hπhk : ∀ m : ℕ, π.comp (h ^ m) = π := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, LinearMap.ext_iff]; intro y
      change π ((h ^ m) (h y)) = π y
      exact (LinearMap.congr_fun ih (h y)).trans (LinearMap.congr_fun hπh y)
  have hker_in_C : (h ^ k).ker ≤ ι.range := fun y hy => by
    rw [hιπ_ker]; change π y = 0
    rw [← LinearMap.congr_fun (hπhk k) y]; change π ((h ^ k) y) = 0
    rw [show (h ^ k) y = 0 from hy, map_zero]
  choose pr hpr_eq hpr_uniq using hdec
  let eCI : C ≃ₗ[A] ι.range := LinearEquiv.ofInjective ι hι_inj
  let retY : C →ₗ[A] (h ^ k).ker :=
    { toFun := fun c => (pr (ι c)).2
      map_add' := fun x y => by
        have hu := hpr_uniq (ι (x + y)) ((pr (ι x)).1 + (pr (ι y)).1, (pr (ι x)).2 + (pr (ι y)).2) (by
          have hx : (pr (ι x)).1.1 + (pr (ι x)).2.1 = ι x := hpr_eq (ι x)
          have hy : (pr (ι y)).1.1 + (pr (ι y)).2.1 = ι y := hpr_eq (ι y)
          calc ((pr (ι x)).1.1 + (pr (ι y)).1.1) + ((pr (ι x)).2.1 + (pr (ι y)).2.1)
              = ((pr (ι x)).1.1 + (pr (ι x)).2.1) + ((pr (ι y)).1.1 + (pr (ι y)).2.1) := by abel
            _ = ι x + ι y := by rw [hx, hy]
            _ = ι (x + y) := (map_add ι x y).symm)
        exact congrArg Prod.snd hu.symm
      map_smul' := fun r x => by
        have hu := hpr_uniq (ι (r • x)) (r • (pr (ι x)).1, r • (pr (ι x)).2) (by
          have hx : (pr (ι x)).1.1 + (pr (ι x)).2.1 = ι x := hpr_eq (ι x)
          calc r • (pr (ι x)).1.1 + r • (pr (ι x)).2.1
              = r • ((pr (ι x)).1.1 + (pr (ι x)).2.1) := (smul_add r _ _).symm
            _ = r • ι x := by rw [hx]
            _ = ι (r • x) := (map_smul ι r x).symm)
        exact congrArg Prod.snd hu.symm }
  let retC : C →ₗ[A] ι.range :=
    { toFun := fun c => ⟨(retY c).1, hker_in_C (retY c).2⟩
      map_add' := fun x y => Subtype.ext (by
        change (retY (x + y)).1 = (retY x).1 + (retY y).1
        exact congrArg Subtype.val (map_add retY x y))
      map_smul' := fun r x => Subtype.ext (by
        change (retY (r • x)).1 = r • (retY x).1
        exact congrArg Subtype.val (map_smul retY r x)) }
  let eC : C →ₗ[A] C := eCI.symm.toLinearMap.comp retC
  have heC_val : ∀ c' : C, ι (eC c') = (pr (ι c')).2.1 := fun c' =>
    congrArg Subtype.val (eCI.apply_symm_apply (retC c'))
  have heC_idem : eC.comp eC = eC := LinearMap.ext fun c => by
    apply hι_inj
    change ι (eC (eC c)) = ι (eC c); rw [heC_val, heC_val]
    have hu := hpr_uniq (pr (ι c)).2.1 (0, (pr (ι c)).2) (zero_add _)
    exact congrArg (fun p => p.2.1) hu.symm
  rcases hC_ind.2 eC heC_idem with heC0 | heC1
  · have hker0 : (h ^ k).ker = ⊥ := (Submodule.eq_bot_iff _).mpr fun y hy => by
      obtain ⟨c, rfl⟩ := hker_in_C hy
      have h2 := hpr_uniq (ι c) (0, ⟨ι c, hy⟩) (zero_add _)
      have : ι c = (pr (ι c)).2.1 := congrArg (fun p => p.2.1) h2
      rw [this, ← heC_val c, show eC c = 0 from LinearMap.congr_fun heC0 c, map_zero]
    have hhk_inj : Function.Injective (linToKL (K₀ := K₀) h ^ k) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      have : y ∈ (h ^ k).ker := by change (h ^ k) y = 0; rw [← linToKL_pow (K₀ := K₀) h k]; exact hy
      rw [hker0] at this; exact this
    have hinj : Function.Injective (linToKL (K₀ := K₀) h) := fun x y hxy => by
      cases hk : k with
      | zero =>
        haveI : Subsingleton Y := Module.finrank_zero_iff.mp hk
        exact Subsingleton.elim x y
      | succ k' =>
        apply hhk_inj; rw [hk, pow_succ, Module.End.mul_apply, Module.End.mul_apply]
        exact congrArg (linToKL (K₀ := K₀) h ^ k') hxy
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · exfalso; apply hno_split_π
    have hIm_disj : ι.range ⊓ (h ^ k).range = ⊥ := (Submodule.eq_bot_iff _).mpr fun y ⟨⟨c, hc⟩, hyIm⟩ => by
      have h2 : ι c = (pr (ι c)).2.1 := by
        rw [← heC_val c, show eC c = c from LinearMap.congr_fun heC1 c]
      have h3 := hpr_uniq (ι c) (⟨ι c, hc.symm ▸ hyIm⟩, 0) (add_zero _)
      have h4 : (pr (ι c)).2.1 = 0 := congrArg (fun p => p.2.1) h3.symm
      exact hc.symm.trans (h2.trans h4)
    have hπ_inj : Function.Injective (π.comp (h ^ k).range.subtype) := fun y1 y2 h12 => Subtype.ext <| by
      have hπ12 : π y1.1 = π y2.1 := h12
      have hsub : y1.1 - y2.1 ∈ ι.range ⊓ (h ^ k).range :=
        ⟨hιπ_ker.symm ▸ (by change π (y1.1 - y2.1) = 0; rw [map_sub, hπ12, sub_self]),
         (h ^ k).range.sub_mem y1.2 y2.2⟩
      rw [hIm_disj] at hsub; exact sub_eq_zero.mp hsub
    have hπ_surj' : Function.Surjective (π.comp (h ^ k).range.subtype) := fun z => by
      obtain ⟨y, rfl⟩ := hπ_surj z
      refine ⟨(pr y).1, ?_⟩
      have hy := hpr_eq y
      have h0 : π (pr y).2.1 = 0 := by
        have hm : (pr y).2.1 ∈ π.ker := hιπ_ker ▸ hker_in_C (pr y).2.2
        exact hm
      change π (pr y).1.1 = π y
      calc π (pr y).1.1 = π (pr y).1.1 + π (pr y).2.1 := by rw [h0, add_zero]
        _ = π ((pr y).1.1 + (pr y).2.1) := (map_add π _ _).symm
        _ = π y := congrArg π hy
    let eImZ : (h ^ k).range ≃ₗ[A] Z := LinearEquiv.ofBijective (π.comp (h ^ k).range.subtype)
      ⟨hπ_inj, hπ_surj'⟩
    exact ⟨(h ^ k).range.subtype.comp eImZ.symm.toLinearMap, LinearMap.ext fun z => eImZ.apply_symm_apply z⟩

/-- Every finite-dimensional indecomposable non-injective left `A`-module starts an almost split
    sequence `0 → C → Y → Z → 0`. -/
theorem exists_almostSplit_of_indec_noninj [FiniteDimensional K₀ A]
    (C : Type u) [AddCommGroup C] [Module A C] [Module.Finite A C]
    (hC_ind : IsIndecMod (A := A) C)
    (hC_noninj : ¬ Module.Injective A C) :
    ∃ (S : ShortComplex (ModuleCat.{u} A)),
      Nonempty (S.X₁ ≅ ModuleCat.of A C) ∧ IsAlmostSplit S := by
  letI := kModL K₀ A C; haveI := kModL_tower K₀ A C
  haveI : Module.Finite K₀ C := finite_k_of_tower_A (K₀ := K₀) (A := A) C
  -- Step 1: Minimal injective copresentation `0 → C → I₀ → L → 0`, `L ↪ I₁`, `I₁ ⧸ L ↪ I₂`.
  obtain ⟨I₀, _, _, _, hI₀_inj, ι₀, hι₀_inj, hι₀_ess⟩ := exists_finite_injectiveHull (K₀ := K₀) (A := A) C
  let L := I₀ ⧸ ι₀.range
  let p₀ : I₀ →ₗ[A] L := ι₀.range.mkQ
  have hp₀_surj : Function.Surjective p₀ := Submodule.mkQ_surjective _
  have hp₀_ker : p₀.ker = ι₀.range := Submodule.ker_mkQ _
  haveI : Module.Finite A L := Module.Finite.of_surjective p₀ hp₀_surj
  obtain ⟨I₁, _, _, _, hI₁_inj, ι₁, hι₁_inj, hι₁_ess⟩ := exists_finite_injectiveHull (K₀ := K₀) (A := A) L
  let d₀' : I₀ →ₗ[A] I₁ := ι₁.comp p₀
  have hd₀'_ker : d₀'.ker = ι₀.range := by
    ext x
    have h1 : ι₁ (p₀ x) = 0 ↔ p₀ x = 0 :=
      ⟨fun h => hι₁_inj (h.trans (map_zero ι₁).symm), fun h => by rw [h, map_zero]⟩
    exact h1.trans (Submodule.Quotient.mk_eq_zero ι₀.range)
  let L₂ := I₁ ⧸ ι₁.range
  haveI : Module.Finite A L₂ := Module.Finite.of_surjective ι₁.range.mkQ (Submodule.mkQ_surjective _)
  obtain ⟨I₂, _, _, _, hI₂_inj, ι₂, hι₂_inj, _⟩ := exists_finite_injectiveHull (K₀ := K₀) (A := A) L₂
  let d₁' : I₁ →ₗ[A] I₂ := ι₂.comp ι₁.range.mkQ
  have hd₁'_ker : d₁'.ker = ι₁.range := by
    ext x; change ι₂ (ι₁.range.mkQ x) = 0 ↔ x ∈ ι₁.range
    rw [show ι₂ (ι₁.range.mkQ x) = 0 ↔ ι₁.range.mkQ x = 0 from
      ⟨fun h => hι₂_inj (h.trans (map_zero ι₂).symm), fun h => by rw [h, map_zero]⟩]
    exact Submodule.Quotient.mk_eq_zero _
  have hd₁₀' : d₁'.comp d₀' = 0 := LinearMap.ext fun x => by
    change d₁' (ι₁ (p₀ x)) = 0
    have : ι₁ (p₀ x) ∈ d₁'.ker := hd₁'_ker.symm ▸ ⟨p₀ x, rfl⟩
    exact this
  -- Give `I₀, I₁, I₂, L` their canonical `K₀`-module structures.
  letI := kModL K₀ A I₀; haveI := kModL_tower K₀ A I₀
  letI := kModL K₀ A I₁; haveI := kModL_tower K₀ A I₁
  letI := kModL K₀ A I₂; haveI := kModL_tower K₀ A I₂
  letI := kModL K₀ A L; haveI := kModL_tower K₀ A L
  haveI : Module.Finite K₀ I₀ := finite_k_of_tower_A (K₀ := K₀) (A := A) I₀
  haveI : Module.Finite K₀ I₁ := finite_k_of_tower_A (K₀ := K₀) (A := A) I₁
  haveI : Module.Finite K₀ I₂ := finite_k_of_tower_A (K₀ := K₀) (A := A) I₂
  -- Step 2: Duals `Q_j := DualL I_j` (finite projective right `A`-modules) and `Z := coker(d₀*)`.
  let Q₀ := DualL K₀ A I₀
  let Q₁ := DualL K₀ A I₁
  let Q₂ := DualL K₀ A I₂
  haveI : Module.Finite Aᵐᵒᵖ Q₀ := finite_Aop_dualL (K₀ := K₀) (A := A) I₀
  haveI : Module.Finite Aᵐᵒᵖ Q₁ := finite_Aop_dualL (K₀ := K₀) (A := A) I₁
  haveI : Module.Finite Aᵐᵒᵖ Q₂ := finite_Aop_dualL (K₀ := K₀) (A := A) I₂
  haveI : Module.Projective Aᵐᵒᵖ Q₀ := dualL_proj_of_inj (K₀ := K₀) I₀
  haveI : Module.Projective Aᵐᵒᵖ Q₁ := dualL_proj_of_inj (K₀ := K₀) I₁
  haveI : Module.Projective Aᵐᵒᵖ Q₂ := dualL_proj_of_inj (K₀ := K₀) I₂
  let d₀ : Q₁ →ₗ[Aᵐᵒᵖ] Q₀ := dualLMap d₀'
  let d₁ : Q₂ →ₗ[Aᵐᵒᵖ] Q₁ := dualLMap d₁'
  have hd₀₁ : d₀.comp d₁ = 0 := LinearMap.ext fun φ => LinearMap.ext fun x => by
    change φ (d₁' (d₀' x)) = 0
    have h0 : d₁' (d₀' x) = 0 := LinearMap.congr_fun hd₁₀' x
    rw [h0, map_zero]
  let Q₀s := Q₀ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ
  let Q₁s := Q₁ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ
  let Q₂s := Q₂ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ
  have hQ₀s_fp := leftDual_proj_finite_and_proj (A := A) Q₀
  have hQ₁s_fp := leftDual_proj_finite_and_proj (A := A) Q₁
  have hQ₂s_fp := leftDual_proj_finite_and_proj (A := A) Q₂
  haveI : Module.Finite A Q₀s := hQ₀s_fp.1
  haveI : Module.Projective A Q₀s := hQ₀s_fp.2
  haveI : Module.Finite A Q₁s := hQ₁s_fp.1
  haveI : Module.Projective A Q₁s := hQ₁s_fp.2
  haveI : Module.Finite A Q₂s := hQ₂s_fp.1
  haveI : Module.Projective A Q₂s := hQ₂s_fp.2
  let d₀s : Q₀s →ₗ[A] Q₁s := dualMapR d₀
  let d₁s : Q₁s →ₗ[A] Q₂s := dualMapR d₁
  have hd₁₀s : d₁s.comp d₀s = 0 := LinearMap.ext fun φ => LinearMap.ext fun x => by
    change φ (d₀ (d₁ x)) = 0
    have h0 : d₀ (d₁ x) = 0 := LinearMap.congr_fun hd₀₁ x
    rw [h0, map_zero]
  let Z := Q₁s ⧸ d₀s.range
  let πZ : Q₁s →ₗ[A] Z := d₀s.range.mkQ
  have hπZ_surj : Function.Surjective πZ := Submodule.mkQ_surjective _
  have hπZ_ker : πZ.ker = d₀s.range := Submodule.ker_mkQ _
  haveI : Module.Finite A Z := Module.Finite.of_surjective πZ hπZ_surj
  haveI : Module.Finite K₀ Z := finite_k_of_tower_A (K₀ := K₀) (A := A) Z
  let qZ : Z →ₗ[A] Q₂s := Submodule.liftQ d₀s.range d₁s (by rintro _ ⟨φ, rfl⟩; exact LinearMap.congr_fun hd₁₀s φ)
  -- Helper: no nonzero idempotent on `Q₁s` kills `d₀s`.
  let evQ₀ : Q₀ ≃ₗ[Aᵐᵒᵖ] (Q₀s →ₗ[A] A) := LinearEquiv.ofBijective (evalOpRLLin Q₀) (evalOpRLLin_bijective_of_proj Q₀)
  let evQ₁ : Q₁ ≃ₗ[Aᵐᵒᵖ] (Q₁s →ₗ[A] A) := LinearEquiv.ofBijective (evalOpRLLin Q₁) (evalOpRLLin_bijective_of_proj Q₁)
  let evI₀ : I₀ ≃ₗ[A] DualR K₀ A Q₀ := evalDualLEquiv (K₀ := K₀) I₀
  let evI₁ : I₁ ≃ₗ[A] DualR K₀ A Q₁ := evalDualLEquiv (K₀ := K₀) I₁
  let evI₂ : I₂ ≃ₗ[A] DualR K₀ A Q₂ := evalDualLEquiv (K₀ := K₀) I₂
  have h_no_split_Q1 : ∀ e : Q₁s →ₗ[A] Q₁s, e.comp e = e → e.comp d₀s = 0 → e = 0 := by
    intro e he hed
    let es : Q₁ →ₗ[Aᵐᵒᵖ] Q₁ := evQ₁.symm.toLinearMap.comp ((dualMapL e).comp evQ₁.toLinearMap)
    have hstepQ : ∀ q φ₁, (evQ₁ (es q)) φ₁ = (evQ₁ q) (e φ₁) := fun q φ₁ => by
      have h := evQ₁.apply_symm_apply (dualMapL e (evQ₁ q))
      exact LinearMap.congr_fun h φ₁
    have hde : d₀.comp es = 0 := LinearMap.ext fun q₁ => evQ₀.injective (LinearMap.ext fun φ₀ => by
      rw [LinearMap.zero_apply, map_zero]
      change (evQ₀ (d₀ (es q₁))) φ₀ = 0
      have h1 : (evQ₀ (d₀ (es q₁))) φ₀ = (evQ₁ (es q₁)) (d₀s φ₀) := rfl
      rw [h1, hstepQ]
      have h0 : e (d₀s φ₀) = 0 := LinearMap.congr_fun hed φ₀
      rw [h0, map_zero])
    let ed : I₁ →ₗ[A] I₁ := evI₁.symm.toLinearMap.comp ((dualRMap es).comp evI₁.toLinearMap)
    have hstepI : ∀ y q₁, (evI₁ (ed y)) q₁ = (evI₁ y) (es q₁) := fun y q₁ => by
      have h := evI₁.apply_symm_apply (dualRMap es (evI₁ y))
      exact LinearMap.congr_fun h q₁
    have hes_idem : ∀ q₁, es (es q₁) = es q₁ := fun q₁ => evQ₁.injective (LinearMap.ext fun φ₁ => by
      change (evQ₁ (es (es q₁))) φ₁ = (evQ₁ (es q₁)) φ₁
      rw [hstepQ, hstepQ, hstepQ]
      have h0 : e (e φ₁) = e φ₁ := LinearMap.congr_fun he φ₁
      rw [h0])
    have hed_idem : ed.comp ed = ed := LinearMap.ext fun x => evI₁.injective (LinearMap.ext fun q₁ => by
      change (evI₁ (ed (ed x))) q₁ = (evI₁ (ed x)) q₁
      rw [hstepI, hstepI, hstepI, hes_idem])
    have hed_d0 : ed.comp d₀' = 0 := LinearMap.ext fun x => evI₁.injective (LinearMap.ext fun q₁ => by
      rw [LinearMap.zero_apply, map_zero]
      change (evI₁ (ed (d₀' x))) q₁ = 0
      rw [hstepI]
      change (d₀ (es q₁)) x = 0
      have h0 : d₀ (es q₁) = 0 := LinearMap.congr_fun hde q₁
      rw [h0]; rfl)
    have hker_disj : ed.range ⊓ ι₁.range = ⊥ := (Submodule.eq_bot_iff _).mpr fun y ⟨⟨x, hx⟩, ⟨l, hl⟩⟩ => by
      obtain ⟨x₀, rfl⟩ := hp₀_surj l
      have h0 : ed (d₀' x₀) = 0 := LinearMap.congr_fun hed_d0 x₀
      have hy0 : ed y = 0 := by rw [← hl]; exact h0
      have hid : ed (ed x) = ed x := LinearMap.congr_fun hed_idem x
      rw [← hx, hid] at hy0
      exact hx.symm.trans hy0
    have hed0 : ed = 0 := LinearMap.ext fun x => by
      have : ed x ∈ ed.range := ⟨x, rfl⟩
      rw [hι₁_ess ed.range hker_disj] at this; exact this
    have hes0 : es = 0 := LinearMap.ext fun q₁ => LinearMap.ext fun x => by
      have h : ed x = 0 := LinearMap.congr_fun hed0 x
      have h1 : (evI₁ (ed x)) q₁ = 0 := by rw [h, map_zero]; rfl
      rw [hstepI] at h1; exact h1
    exact LinearMap.ext fun φ₁ => LinearMap.ext fun q₁ => by
      have h : es q₁ = 0 := LinearMap.congr_fun hes0 q₁
      have h1 : (evQ₁ (es q₁)) φ₁ = 0 := by rw [h, map_zero]; rfl
      rw [hstepQ] at h1; exact MulOpposite.unop_injective h1
  -- Step 3: `Z` is non-projective (hence nontrivial).
  have hZ_nonproj : ¬ Module.Projective A Z := fun hZp => by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property πZ LinearMap.id hπZ_surj
    let e : Q₁s →ₗ[A] Q₁s := s.comp πZ
    have hπs : ∀ z : Z, πZ (s z) = z := fun z => LinearMap.congr_fun hs z
    have he_idem : e.comp e = e := LinearMap.ext fun φ => by
      change s (πZ (s (πZ φ))) = s (πZ φ); rw [hπs (πZ φ)]
    have he_d0 : e.comp d₀s = 0 := LinearMap.ext fun φ => by
      change s (πZ (d₀s φ)) = 0
      have : πZ (d₀s φ) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ, rfl⟩
      rw [this, map_zero]
    have he0 : e = 0 := h_no_split_Q1 e he_idem he_d0
    have hZ_zero : ∀ z : Z, z = 0 := fun z => by
      have h1 : πZ (e (s z)) = 0 := by rw [he0]; simp
      change πZ (s (πZ (s z))) = 0 at h1
      rw [hπs z, hπs z] at h1; exact h1
    have hd₀s_surj : Function.Surjective d₀s := fun φ =>
      (Submodule.Quotient.mk_eq_zero d₀s.range).mp (hZ_zero (πZ φ))
    obtain ⟨t, ht⟩ := Module.projective_lifting_property d₀s LinearMap.id hd₀s_surj
    let ts' : Q₀ →ₗ[Aᵐᵒᵖ] Q₁ := evQ₁.symm.toLinearMap.comp ((dualMapL t).comp evQ₀.toLinearMap)
    have hts' : ts'.comp d₀ = LinearMap.id := LinearMap.ext fun q₁ => evQ₁.injective (LinearMap.ext fun φ₁ => by
      have hstep := evQ₁.apply_symm_apply (dualMapL t (evQ₀ (d₀ q₁)))
      change (evQ₁ (evQ₁.symm (dualMapL t (evQ₀ (d₀ q₁))))) φ₁ = (evQ₁ q₁) φ₁
      rw [hstep]
      have hdt : d₀s (t φ₁) = φ₁ := LinearMap.congr_fun ht φ₁
      change ((d₀s (t φ₁)) q₁).unop = (φ₁ q₁).unop
      rw [hdt])
    let td : I₁ →ₗ[A] I₀ := evI₀.symm.toLinearMap.comp ((dualRMap ts').comp evI₁.toLinearMap)
    have htd : d₀'.comp td = LinearMap.id := LinearMap.ext fun y => evI₁.injective (LinearMap.ext fun q₁ => by
      have hstep := evI₀.apply_symm_apply (dualRMap ts' (evI₁ y))
      change (evI₀ (evI₀.symm (dualRMap ts' (evI₁ y)))) (d₀ q₁) = (evI₁ y) q₁
      rw [hstep]
      have hts_eq : ts' (d₀ q₁) = q₁ := LinearMap.congr_fun hts' q₁
      change (evI₁ y) (ts' (d₀ q₁)) = (evI₁ y) q₁
      rw [hts_eq])
    have hretC : ∃ r : I₀ →ₗ[A] C, r.comp ι₀ = LinearMap.id := by
      let eCI : C ≃ₗ[A] ι₀.range := LinearEquiv.ofInjective ι₀ hι₀_inj
      have hland : ∀ x : I₀, x - td (d₀' x) ∈ ι₀.range := fun x => by
        rw [← hd₀'_ker]; change d₀' (x - td (d₀' x)) = 0
        have hdt : d₀' (td (d₀' x)) = d₀' x := LinearMap.congr_fun htd (d₀' x)
        rw [map_sub, hdt, sub_self]
      let retI : I₀ →ₗ[A] ι₀.range :=
        { toFun := fun x => ⟨x - td (d₀' x), hland x⟩
          map_add' := fun x y => Subtype.ext (by
            change (x + y) - td (d₀' (x + y)) = (x - td (d₀' x)) + (y - td (d₀' y))
            rw [map_add, map_add]; abel)
          map_smul' := fun r x => Subtype.ext (by
            change r • x - td (d₀' (r • x)) = r • (x - td (d₀' x))
            rw [map_smul, map_smul, smul_sub]) }
      refine ⟨eCI.symm.toLinearMap.comp retI, LinearMap.ext fun c => ?_⟩
      apply eCI.injective
      have h1 := eCI.apply_symm_apply (retI (ι₀ c))
      change eCI (eCI.symm (retI (ι₀ c))) = eCI c
      rw [h1]; apply Subtype.ext
      have h0 : d₀' (ι₀ c) = 0 := by
        change ι₀ c ∈ d₀'.ker; rw [hd₀'_ker]; exact ⟨c, rfl⟩
      change ι₀ c - td (d₀' (ι₀ c)) = ι₀ c; rw [h0, map_zero, sub_zero]
    obtain ⟨r, hr⟩ := hretC
    exact hC_noninj ⟨fun {X Y} _ _ _ _ f hf g => by
      obtain ⟨h, hh⟩ := hI₀_inj.out f hf (ι₀.comp g)
      refine ⟨r.comp h, fun x => ?_⟩
      change r (h (f x)) = g x
      rw [hh x]; exact LinearMap.congr_fun hr (g x)⟩
  -- Step 4: `Z` is indecomposable (via `cokernel_rightDual_stable_iso` + `cancel_direct_summand`).
  have hZ_ind : IsIndecMod (A := A) Z :=
    isIndecMod_coker_of_copres (K₀ := K₀) C hC_ind hC_noninj I₀ I₁ ι₀ d₀' hι₀_inj hd₀'_ker.symm
      Q₀ Q₁ d₀ evQ₀ evQ₁ (fun _ _ => rfl)
      (dualL_coker_equiv (K₀ := K₀) (A := A) ι₀ d₀' hι₀_inj hd₀'_ker.symm)
      h_no_split_Q1 hZ_nonproj
  -- Step 5: Pick `β₀ : End_A(Z) →ₗ[K₀] K₀` vanishing on non-bijective maps with `β₀ id = 1`.
  haveI : SMulCommClass A K₀ Z := ⟨fun a c z => by
    rw [← algebraMap_smul A c z, ← algebraMap_smul A c (a • z), ← mul_smul, ← mul_smul, Algebra.commutes]⟩
  let hfitZ := fitting_local (K₀ := K₀) Z hZ_ind
  let J : Submodule K₀ (Z →ₗ[A] Z) :=
    { carrier := {g | ¬ Function.Bijective g}
      zero_mem' := fun h => by
        obtain ⟨z1, z2, hne⟩ := hZ_ind.1
        exact hne (h.1 rfl)
      add_mem' := fun {f g} hf hg => hfitZ.2 f g hf hg
      smul_mem' := fun c {g} hg hb => hg (by
        by_cases hc : c = 0
        · exfalso; subst hc; obtain ⟨z1, z2, hne⟩ := hZ_ind.1
          exact hne (hb.1 (by simp))
        · have heqg : ∀ z : Z, c⁻¹ • (c • g z) = g z := fun z => by
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          refine ⟨fun x y h => hb.1 ?_, fun y => ?_⟩
          · rw [LinearMap.smul_apply, LinearMap.smul_apply, h]
          · obtain ⟨x, hx⟩ := hb.2 (c • y)
            refine ⟨x, ?_⟩
            have hcx : c • g x = c • y := by rwa [← LinearMap.smul_apply]
            have := congrArg (c⁻¹ • ·) hcx
            rw [heqg x, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
            exact this) }
  have hid_not_J : (LinearMap.id : Z →ₗ[A] Z) ∉ J := fun h => h Function.bijective_id
  obtain ⟨β₀, hβ₀_van, hβ₀_id⟩ := exists_functional_eq_one_of_not_mem J LinearMap.id hid_not_J
  -- Extend `β₀` along the injection `(- ∘ πZ) : (Z →ₗ[A] Z) ↪ (Q₁s →ₗ[A] Z)`.
  let embZ : (Z →ₗ[A] Z) →ₗ[K₀] (Q₁s →ₗ[A] Z) :=
    { toFun := fun g => g.comp πZ
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hembZ_inj : Function.Injective embZ := fun g1 g2 h => LinearMap.ext fun z => by
    obtain ⟨φ, rfl⟩ := hπZ_surj z; exact LinearMap.congr_fun h φ
  let eEmb := LinearEquiv.ofInjective embZ hembZ_inj
  obtain ⟨Cext, hCext⟩ := Submodule.exists_isCompl embZ.range
  let Λ : (Q₁s →ₗ[A] Z) →ₗ[K₀] K₀ :=
    (β₀.comp eEmb.symm.toLinearMap).comp (Submodule.projectionOnto embZ.range Cext hCext)
  have hΛ_eq : ∀ g : Z →ₗ[A] Z, Λ (g.comp πZ) = β₀ g := fun g => by
    change β₀ (eEmb.symm (Submodule.projectionOnto embZ.range Cext hCext (embZ g))) = β₀ g
    have hp : Submodule.projectionOnto embZ.range Cext hCext (embZ g) = eEmb g :=
      Submodule.projectionOnto_apply_left hCext ⟨embZ g, ⟨g, rfl⟩⟩
    rw [hp, eEmb.symm_apply_apply]
  -- Step 6: Convert `Λ` via `arPair` to `α₁ : Z →ₗ[A] DualR Q₁`, factor through `L ↪ I₁` as `α : Z →ₗ[A] L`.
  obtain ⟨α₁, hα₁⟩ := (arPair_bijective (K₀ := K₀) Q₁ Z).2 Λ
  have hα₁_spec : ∀ h : Q₁s →ₗ[A] Z, arPair (K₀ := K₀) Q₁ Z α₁ h = Λ h := fun h =>
    LinearMap.congr_fun hα₁ h
  have hd1_α1 : (dualRMap d₁).comp α₁ = 0 := by
    refine (arPair_bijective (K₀ := K₀) Q₂ Z).1 (LinearMap.ext fun h₂ => ?_)
    change arPair (K₀ := K₀) Q₂ Z ((dualRMap d₁).comp α₁) h₂ = arPair (K₀ := K₀) Q₂ Z 0 h₂
    rw [← arPair_natural_Q (K₀ := K₀) Z d₁ α₁ h₂, hα₁_spec]
    have hfac : h₂.comp d₁s = (h₂.comp qZ).comp πZ := LinearMap.ext fun φ => rfl
    rw [hfac, hΛ_eq]
    refine (hβ₀_van (h₂.comp qZ) ?_).trans (by
      change (0 : K₀) = arPair (K₀ := K₀) Q₂ Z 0 h₂; unfold arPair
      have h0 : homDualEquiv (K₀ := K₀) (A := A) Z Q₂ 0 = 0 := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      rw [h0, map_zero])
    intro hb
    let u := LinearEquiv.ofBijective (h₂.comp qZ) hb
    exact hZ_nonproj (Module.Projective.of_split qZ (u.symm.toLinearMap.comp h₂)
      (LinearMap.ext fun z => u.symm_apply_apply z))
  -- Factor `evI₁.symm ∘ α₁ : Z →ₗ[A] I₁` through `ι₁ : L ↪ I₁`!
  let αI : Z →ₗ[A] I₁ := evI₁.symm.toLinearMap.comp α₁
  have hαI_land : ∀ z : Z, αI z ∈ ι₁.range := fun z => by
    rw [← hd₁'_ker]
    apply evI₂.injective
    apply LinearMap.ext; intro q₂
    rw [map_zero]
    change (evI₁ (αI z)) (d₁ q₂) = 0
    have h2 : evI₁ (αI z) = α₁ z := evI₁.apply_symm_apply (α₁ z)
    rw [h2]
    exact LinearMap.congr_fun (LinearMap.congr_fun hd1_α1 z) q₂
  let eLI : L ≃ₗ[A] ι₁.range := LinearEquiv.ofInjective ι₁ hι₁_inj
  let α : Z →ₗ[A] L := eLI.symm.toLinearMap.comp (αI.codRestrict ι₁.range hαI_land)
  have hια : ι₁.comp α = αI := LinearMap.ext fun z =>
    congrArg Subtype.val (eLI.apply_symm_apply ⟨αI z, hαI_land z⟩)
  -- Check `α` does NOT factor through `p₀ : I₀ →ₗ[A] L`.
  have hα_nolift : ¬ ∃ k : Z →ₗ[A] I₀, p₀.comp k = α := fun ⟨k, hk⟩ => by
    have h1 : α₁ = (dualRMap d₀).comp (evI₀.toLinearMap.comp k) := LinearMap.ext fun z => by
      apply LinearMap.ext; intro q₁
      have h2 : evI₁ (αI z) = α₁ z := evI₁.apply_symm_apply (α₁ z)
      have h3 : ι₁ (α z) = αI z := LinearMap.congr_fun hια z
      have h4 : p₀ (k z) = α z := LinearMap.congr_fun hk z
      calc α₁ z q₁ = (evI₁ (αI z)) q₁ := (LinearMap.congr_fun h2 q₁).symm
        _ = (evI₁ (ι₁ (α z))) q₁ := by rw [h3]
        _ = (evI₁ (ι₁ (p₀ (k z)))) q₁ := by rw [h4]
        _ = ((dualRMap d₀) (evI₀ (k z))) q₁ := rfl
    have h0 : β₀ LinearMap.id = 0 := by
      rw [← hΛ_eq LinearMap.id, ← hα₁_spec, h1, ← arPair_natural_Q (K₀ := K₀) (A := A) Z d₀]
      have hzero : (LinearMap.id.comp πZ).comp d₀s = 0 := LinearMap.ext fun φ =>
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ, rfl⟩
      rw [hzero]
      have : ∀ (u : Z →ₗ[A] DualR K₀ A Q₀) (h : Q₀s →ₗ[A] Z),
          h = 0 → arPair (K₀ := K₀) (A := A) Q₀ Z u h = 0 := by
        rintro u _ rfl; unfold arPair; simp
      exact this _ _ rfl
    exact one_ne_zero (hβ₀_id.symm.trans h0)
  -- Check `α.comp g` factors through `p₀` for every finite `M` and non-split epi `g : M →ₗ[A] Z`.
  have hα_lift : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
      (g : M →ₗ[A] Z), (¬ ∃ s : Z →ₗ[A] M, g.comp s = LinearMap.id) →
      ∃ k : M →ₗ[A] I₀, p₀.comp k = α.comp g := by
    intro M _ _ _ g hg_ns
    letI := kModL K₀ A M; haveI := kModL_tower K₀ A M
    haveI : Module.Finite K₀ M := finite_k_of_tower_A (K₀ := K₀) (A := A) M
    haveI : SMulCommClass A K₀ M := ⟨fun a c m => by
      rw [← algebraMap_smul A c m, ← algebraMap_smul A c (a • m), ← mul_smul, ← mul_smul, Algebra.commutes]⟩
    let T : (Q₁s →ₗ[A] M) →ₗ[K₀] (Q₀s →ₗ[A] M) :=
      { toFun := fun h => h.comp d₀s
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
    let ψ : (Q₁s →ₗ[A] M) →ₗ[K₀] K₀ :=
      { toFun := fun h => arPair (K₀ := K₀) Q₁ M (α₁.comp g) h
        map_add' := fun h1 h2 => by
          unfold arPair
          have : (evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp (h1 + h2) =
              (evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp h1 +
              (evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp h2 :=
            LinearMap.ext fun φ => LinearMap.ext fun χ => map_add χ (h1 φ) (h2 φ)
          rw [this, map_add]; rfl
        map_smul' := fun c h => by
          unfold arPair
          have hsm : ((evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp (c • h) :
              Q₁s →ₗ[A] DualR K₀ A (DualL K₀ A M)) =
              c • ((evalDualLEquiv (K₀ := K₀) M).toLinearMap.comp h) :=
            LinearMap.ext fun φ => LinearMap.ext fun χ => map_smul χ c (h φ)
          rw [hsm, map_smul]; rfl }
    obtain ⟨φ, hφ⟩ := exists_factor_of_ker_annih T ψ fun h hh => by
      let h' : Z →ₗ[A] M := Submodule.liftQ d₀s.range h (by rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun hh x)
      have hfac : h = h'.comp πZ := LinearMap.ext fun _ => rfl
      change arPair (K₀ := K₀) Q₁ M (α₁.comp g) h = 0
      rw [arPair_natural_M (K₀ := K₀) Q₁ α₁ g h, hα₁_spec, hfac]
      change Λ ((g.comp h').comp πZ) = 0
      rw [hΛ_eq]
      apply hβ₀_van; change ¬ Function.Bijective (g.comp h')
      intro hb
      let u := LinearEquiv.ofBijective (g.comp h') hb
      exact hg_ns ⟨h'.comp u.symm.toLinearMap, LinearMap.ext fun z => u.apply_symm_apply z⟩
    obtain ⟨kR, hkR⟩ := (arPair_bijective (K₀ := K₀) Q₀ M).2 φ
    have heq : α₁.comp g = (dualRMap d₀).comp kR :=
      (arPair_bijective (K₀ := K₀) Q₁ M).1 (LinearMap.ext fun h => by
        change ψ h = arPair (K₀ := K₀) Q₁ M ((dualRMap d₀).comp kR) h
        rw [LinearMap.congr_fun hφ h, ← arPair_natural_Q (K₀ := K₀) M d₀ kR h]
        exact (LinearMap.congr_fun hkR (h.comp d₀s)).symm)
    refine ⟨evI₀.symm.toLinearMap.comp kR, LinearMap.ext fun m => hι₁_inj ?_⟩
    apply evI₁.injective; apply LinearMap.ext; intro q₁
    have hL : (evI₁ (ι₁ (p₀ (evI₀.symm (kR m))))) q₁ = (kR m) (d₀ q₁) :=
      LinearMap.congr_fun (evI₀.apply_symm_apply (kR m)) (d₀ q₁)
    have hR : (evI₁ (ι₁ (α (g m)))) q₁ = (α₁ (g m)) q₁ := by
      have h1 : ι₁ (α (g m)) = αI (g m) := LinearMap.congr_fun hια (g m)
      have h2 : evI₁ (αI (g m)) = α₁ (g m) := evI₁.apply_symm_apply (α₁ (g m))
      rw [h1, h2]
    change (evI₁ (ι₁ (p₀ (evI₀.symm (kR m))))) q₁ = (evI₁ (ι₁ (α (g m)))) q₁
    rw [hL, hR]
    exact (LinearMap.congr_fun (LinearMap.congr_fun heq m) q₁).symm
  -- Step 7: Form pullback `Y := {(x, z) ∈ I₀ × Z | p₀ x = α z}` and verify `IsAlmostSplit`!
  let Y : Submodule A (I₀ × Z) :=
    (p₀.comp (LinearMap.fst A I₀ Z) - α.comp (LinearMap.snd A I₀ Z)).ker
  let ι : C →ₗ[A] Y :=
    { toFun := fun c => ⟨(ι₀ c, 0), by
        change p₀ (ι₀ c) - α 0 = 0
        rw [map_zero, sub_zero]
        exact (hp₀_ker.symm ▸ ⟨c, rfl⟩ : ι₀ c ∈ p₀.ker)⟩
      map_add' := fun x y => Subtype.ext (Prod.ext (map_add ι₀ x y) (add_zero 0).symm)
      map_smul' := fun r c => Subtype.ext (Prod.ext (map_smul ι₀ r c) (smul_zero r).symm) }
  let π : Y →ₗ[A] Z :=
    { toFun := fun p => p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι_inj : Function.Injective ι := fun x y h => hι₀_inj (congrArg (fun p : Y => p.1.1) h)
  have hπ_surj : Function.Surjective π := fun z => by
    obtain ⟨x, hx⟩ := hp₀_surj (α z); exact ⟨⟨(x, z), sub_eq_zero.mpr hx⟩, rfl⟩
  have hιπ_ker : ι.range = π.ker := by
    ext ⟨⟨x, z⟩, hxz⟩; constructor
    · rintro ⟨c, hc⟩; exact (congrArg (fun p : Y => p.1.2) hc).symm
    · intro hz; change z = 0 at hz; subst hz
      have hx0 : p₀ x = 0 := by
        have h1 : p₀ x - α 0 = 0 := hxz
        rwa [map_zero, sub_zero] at h1
      obtain ⟨c, hc⟩ : x ∈ ι₀.range := by change p₀ x = 0 at hx0; exact (Submodule.Quotient.mk_eq_zero ι₀.range).mp hx0
      exact ⟨c, Subtype.ext (Prod.ext hc rfl)⟩
  let S : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom π)
      (by apply ModuleCat.hom_ext; exact LinearMap.ext fun c => rfl)
  have hSES : S.ShortExact := moduleCat_shortExact_of ι π hι_inj hπ_surj
    (fun y => by change y ∈ π.ker ↔ y ∈ ι.range; rw [hιπ_ker])
  haveI : Module.Finite A Y := by
    haveI : Module.Finite A (I₀ × Z) := finite_prod_A
    haveI : IsNoetherianRing A := isNoetherianRing_of_fd (K₀ := K₀)
    exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hno_split_π : ¬ ∃ s : Z →ₗ[A] Y, π.comp s = LinearMap.id := fun ⟨s, hs⟩ =>
    hα_nolift ⟨{ toFun := fun z => (s z).1.1
                 map_add' := fun x y => congrArg (fun p : Y => p.1.1) (map_add s x y)
                 map_smul' := fun r z => congrArg (fun p : Y => p.1.1) (map_smul s r z) },
      LinearMap.ext fun z => by
        have h1 : p₀ (s z).1.1 = α (s z).1.2 := sub_eq_zero.mp (s z).2
        have h2 : (s z).1.2 = z := LinearMap.congr_fun hs z
        rw [h2] at h1; exact h1⟩
  have hRAS : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
      (g : M →ₗ[A] Z), (¬ ∃ s : Z →ₗ[A] M, g.comp s = LinearMap.id) →
      ∃ k : M →ₗ[A] Y, π.comp k = g := fun M _ _ _ g hg => by
    obtain ⟨k0, hk0⟩ := hα_lift M g hg
    exact ⟨{ toFun := fun m => ⟨(k0 m, g m), sub_eq_zero.mpr (LinearMap.congr_fun hk0 m)⟩
             map_add' := fun x y => Subtype.ext (Prod.ext (map_add k0 x y) (map_add g x y))
             map_smul' := fun r m => Subtype.ext (Prod.ext (map_smul k0 r m) (map_smul g r m)) },
      LinearMap.ext fun _ => rfl⟩
  -- Right-minimality follows in 6 lines from `fitting_decomp` on `Y` + `IsIndecMod C`!
  have hRMin : ∀ h : Y →ₗ[A] Y, π.comp h = π → Function.Bijective h := fun h hπh =>
    right_min_of_indec_ker (K₀ := K₀) hC_ind ι π hι_inj hπ_surj hιπ_ker hno_split_π h hπh
  -- Wrap into `IsAlmostSplit S`.
  refine ⟨S, ⟨Iso.refl _⟩, inferInstance, inferInstance, inferInstance, hSES, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨r, hr⟩⟩
    exact hno_split_π (by
      have hret_r : r.hom.comp ι = LinearMap.id := congrArg ModuleCat.Hom.hom hr
      let s_ker : Y →ₗ[A] C := r.hom
      have hland : ∀ y : Y, y - ι (s_ker y) ∈ ι.range → True := fun _ _ => trivial
      -- If `ι` splits, then `π` splits too!
      let p_eq : Y →ₗ[A] Y := LinearMap.id - ι.comp s_ker
      have hsurj : Function.Surjective (π.comp p_eq) := fun z => by
        obtain ⟨y, rfl⟩ := hπ_surj z
        exact ⟨y, by change π (y - ι (s_ker y)) = π y; rw [map_sub, show π (ι (s_ker y)) = 0 from rfl, sub_zero]⟩
      have hker : (π.comp p_eq).ker = ι.range := by
        ext y; constructor
        · intro hy; change π (y - ι (s_ker y)) = 0 at hy
          rw [map_sub, show π (ι (s_ker y)) = 0 from rfl, sub_zero] at hy
          exact hιπ_ker.symm ▸ hy
        · rintro ⟨c, rfl⟩; change π (ι c - ι (s_ker (ι c))) = 0
          rw [show s_ker (ι c) = c from LinearMap.congr_fun hret_r c, sub_self, map_zero]
      let eZ_q : (Y ⧸ π.ker) ≃ₗ[A] Z := LinearMap.quotKerEquivOfSurjective π hπ_surj
      let lift_q : (Y ⧸ π.ker) →ₗ[A] Y := Submodule.liftQ π.ker p_eq (by
        intro y hy; rw [hιπ_ker.symm] at hy; obtain ⟨c, rfl⟩ := hy
        change ι c - ι (s_ker (ι c)) = 0
        rw [show s_ker (ι c) = c from LinearMap.congr_fun hret_r c, sub_self])
      exact ⟨lift_q.comp eZ_q.symm.toLinearMap, LinearMap.ext fun z => by
        obtain ⟨y, rfl⟩ := hπ_surj z
        change π (lift_q (eZ_q.symm (eZ_q (Submodule.Quotient.mk y)))) = π y
        rw [eZ_q.symm_apply_apply]
        change π (y - ι (s_ker y)) = π y
        rw [map_sub, show π (ι (s_ker y)) = 0 from rfl, sub_zero]⟩)
  · rintro ⟨⟨s, hs⟩⟩
    exact hno_split_π ⟨s.hom, congrArg ModuleCat.Hom.hom hs⟩
  · intro M hMf f hf_ns
    have hf' : ¬ ∃ r : M →ₗ[A] C, r.comp f.hom = LinearMap.id := by
      rintro ⟨r, hr⟩
      exact hf_ns (isSplitMono_of_retraction f.hom r hr)
    obtain ⟨k, hk⟩ := @pushout_left_almost_split A _ C Y Z M _ _ _ _ _ _ _ _ ι π hι_inj hπ_surj hιπ_ker hRAS hRMin inferInstance hMf inferInstance f.hom hf'
    exact ⟨ModuleCat.ofHom k, ModuleCat.hom_ext hk⟩
  · intro M hMf g hg_ns
    have hg' : ¬ ∃ s : Z →ₗ[A] M, g.hom.comp s = LinearMap.id := by
      rintro ⟨s, hs⟩
      exact hg_ns (IsSplitEpi.mk' { section_ := ModuleCat.ofHom s, id := ModuleCat.hom_ext hs })
    obtain ⟨k, hk⟩ := @hRAS M _ _ hMf g.hom hg'
    exact ⟨ModuleCat.ofHom k, ModuleCat.hom_ext hk⟩

end ARConstruct

section Idem

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656

universe u

variable {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A]

/-! ### Primitive idempotent decomposition -/

def IsPrimIdem (e : A) : Prop :=
  e * e = e ∧ e ≠ 0 ∧ ∀ x : A, x * x = x → e * x = x → x * e = x → x = 0 ∨ x = e

private lemma exists_prim_idem_decomp_aux [FiniteDimensional K₀ A] :
    ∀ (d : ℕ) (e : A), e * e = e →
      Module.finrank K₀ (Submodule.span K₀ {a : A | e * a = a ∧ a * e = a}) ≤ d →
      ∃ (m : ℕ) (es : Fin m → A),
        (∀ i, IsPrimIdem (es i)) ∧
        (∀ i, e * es i = es i ∧ es i * e = es i) ∧
        (∀ i j, i ≠ j → es i * es j = 0) ∧
        ∑ i, es i = e := by
  intro d
  induction d with
  | zero =>
    intro e he hd
    have hsub : Subsingleton (Submodule.span K₀ {a : A | e * a = a ∧ a * e = a}) :=
      Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    have hmem : e ∈ Submodule.span K₀ {a : A | e * a = a ∧ a * e = a} :=
      Submodule.subset_span ⟨he, he⟩
    have he0 : e = 0 := congrArg Subtype.val (Subsingleton.elim ⟨e, hmem⟩ 0)
    exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp [he0]⟩
  | succ d ih =>
    intro e he hd
    by_cases he0 : e = 0
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp [he0]⟩
    by_cases hp : ∀ x : A, x * x = x → e * x = x → x * e = x → x = 0 ∨ x = e
    · exact ⟨1, fun _ => e, fun _ => ⟨he, he0, hp⟩, fun _ => ⟨he, he⟩,
        fun i j hij => absurd (Subsingleton.elim i j) hij, by simp⟩
    push Not at hp
    obtain ⟨x, hx2, hex, hxe, hx0, hxne⟩ := hp
    let y : A := e - x
    have hy2 : y * y = y := by
      show (e - x) * (e - x) = e - x
      rw [mul_sub, sub_mul, sub_mul, he, hxe, hex, hx2]; abel
    have hey : e * y = y := by show e * (e - x) = e - x; rw [mul_sub, he, hex]
    have hye : y * e = y := by show (e - x) * e = e - x; rw [sub_mul, he, hxe]
    have hy0 : y ≠ 0 := fun h => hxne (sub_eq_zero.mp h).symm
    have hxy : x * y = 0 := by show x * (e - x) = 0; rw [mul_sub, hxe, hx2, sub_self]
    have hyx : y * x = 0 := by show (e - x) * x = 0; rw [sub_mul, hex, hx2, sub_self]
    let Ce : Submodule K₀ A :=
      { carrier := {a : A | e * a = a ∧ a * e = a}
        zero_mem' := ⟨mul_zero e, zero_mul e⟩
        add_mem' := fun ha hb => ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
        smul_mem' := fun c a ha => ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩ }
    let Cx : Submodule K₀ A :=
      { carrier := {a : A | x * a = a ∧ a * x = a}
        zero_mem' := ⟨mul_zero x, zero_mul x⟩
        add_mem' := fun ha hb => ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
        smul_mem' := fun c a ha => ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩ }
    let Cy : Submodule K₀ A :=
      { carrier := {a : A | y * a = a ∧ a * y = a}
        zero_mem' := ⟨mul_zero y, zero_mul y⟩
        add_mem' := fun ha hb => ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
        smul_mem' := fun c a ha => ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩ }
    have hCx_le : Cx ≤ Ce := fun a ha =>
      ⟨by rw [← ha.1, ← mul_assoc, hex], by rw [← ha.2, mul_assoc, hxe]⟩
    have hCy_le : Cy ≤ Ce := fun a ha =>
      ⟨by rw [← ha.1, ← mul_assoc, hey], by rw [← ha.2, mul_assoc, hye]⟩
    have hlt_x : Cx < Ce := lt_of_le_of_ne hCx_le fun heq => by
      have hym : y ∈ Cx := heq ▸ ⟨hey, hye⟩
      exact hy0 (by rw [← hym.1, hxy])
    have hlt_y : Cy < Ce := lt_of_le_of_ne hCy_le fun heq => by
      have hxm : x ∈ Cy := heq ▸ ⟨hex, hxe⟩
      exact hx0 (by rw [← hxm.1, hyx])
    have hspan_e : Submodule.span K₀ {a : A | e * a = a ∧ a * e = a} = Ce := Submodule.span_eq Ce
    have hspan_x : Submodule.span K₀ {a : A | x * a = a ∧ a * x = a} = Cx := Submodule.span_eq Cx
    have hspan_y : Submodule.span K₀ {a : A | y * a = a ∧ a * y = a} = Cy := Submodule.span_eq Cy
    have hfx_lt : Module.finrank K₀ Cx < Module.finrank K₀ Ce := Submodule.finrank_lt_finrank_of_lt hlt_x
    have hfy_lt : Module.finrank K₀ Cy < Module.finrank K₀ Ce := Submodule.finrank_lt_finrank_of_lt hlt_y
    rw [hspan_e] at hd
    obtain ⟨mx, ex, hex_p, hex_b, hex_o, hex_s⟩ := ih x hx2 (by rw [hspan_x]; omega)
    obtain ⟨my, ey, hey_p, hey_b, hey_o, hey_s⟩ := ih y hy2 (by rw [hspan_y]; omega)
    let es : Fin (mx + my) → A := Fin.addCases ex ey
    refine ⟨mx + my, es, ?_, ?_, ?_, ?_⟩
    · intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa [es] using hex_p i
      · simpa [es] using hey_p j
    · intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · have hb := hex_b i
        simp only [es, Fin.addCases_left]
        exact ⟨by rw [← hb.1, ← mul_assoc, hex], by rw [← hb.2, mul_assoc, hxe]⟩
      · have hb := hey_b j
        simp only [es, Fin.addCases_right]
        exact ⟨by rw [← hb.1, ← mul_assoc, hey], by rw [← hb.2, mul_assoc, hye]⟩
    · intro k1 k2 hne
      induction k1 using Fin.addCases with
      | left i1 =>
        induction k2 using Fin.addCases with
        | left i2 =>
          simp only [es, Fin.addCases_left]
          exact hex_o i1 i2 (fun h => hne (by rw [h]))
        | right j2 =>
          simp only [es, Fin.addCases_left, Fin.addCases_right]
          rw [← (hex_b i1).2, ← (hey_b j2).1, mul_assoc, ← mul_assoc x y, hxy, zero_mul, mul_zero]
      | right j1 =>
        induction k2 using Fin.addCases with
        | left i2 =>
          simp only [es, Fin.addCases_right, Fin.addCases_left]
          rw [← (hey_b j1).2, ← (hex_b i2).1, mul_assoc, ← mul_assoc y x, hyx, zero_mul, mul_zero]
        | right j2 =>
          simp only [es, Fin.addCases_right]
          exact hey_o j1 j2 (fun h => hne (by rw [h]))
    · rw [Fin.sum_univ_add]
      simp only [es, Fin.addCases_left, Fin.addCases_right, hex_s, hey_s]
      exact add_sub_cancel x e

/-- Every finite-dimensional algebra admits a decomposition `1 = ∑ e_i` into nonzero orthogonal
    primitive idempotents. -/
lemma exists_prim_idem_decomp [FiniteDimensional K₀ A] :
    ∃ (m : ℕ) (es : Fin m → A),
      (∀ i, IsPrimIdem (es i)) ∧
      (∀ i j, i ≠ j → es i * es j = 0) ∧
      ∑ i, es i = 1 := by
  obtain ⟨m, es, hp, _, ho, hs⟩ := exists_prim_idem_decomp_aux (K₀ := K₀) (A := A)
    (Module.finrank K₀ (Submodule.span K₀ {a : A | (1 : A) * a = a ∧ a * 1 = a})) 1 (mul_one 1) le_rfl
  exact ⟨m, es, hp, ho, hs⟩

/-! ### Indecomposable projective left and right ideals `A e` and `e A` -/

def leftProj (e : A) : Submodule A A where
  carrier := {a : A | a * e = a}
  zero_mem' := zero_mul e
  add_mem' ha hb := by change (_ + _) * e = _; rw [add_mul, ha, hb]
  smul_mem' r a ha := by change (r * a) * e = r * a; rw [mul_assoc, ha]

def rightProj (e : A) : Submodule Aᵐᵒᵖ Aᵐᵒᵖ where
  carrier := {a : Aᵐᵒᵖ | a * MulOpposite.op e = a}
  zero_mem' := zero_mul _
  add_mem' ha hb := by change (_ + _) * MulOpposite.op e = _; rw [add_mul, ha, hb]
  smul_mem' r a ha := by
    change (r * a) * MulOpposite.op e = r * a
    rw [mul_assoc, ha]

lemma leftProj_finite_and_proj {e : A} (he : e * e = e) :
    Module.Finite A (leftProj e) ∧ Module.Projective A (leftProj e) := by
  let p : A →ₗ[A] leftProj e :=
    { toFun := fun a => ⟨a * e, by change (a * e) * e = a * e; rw [mul_assoc, he]⟩
      map_add' := fun x y => Subtype.ext (add_mul x y e)
      map_smul' := fun r a => Subtype.ext (mul_assoc r a e) }
  have hps : p.comp (leftProj e).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨a, ha⟩ => Subtype.ext ha
  exact ⟨Module.Finite.of_surjective p (fun x => ⟨x.1, LinearMap.congr_fun hps x⟩),
    Module.Projective.of_split (leftProj e).subtype p hps⟩

lemma rightProj_finite_and_proj {e : A} (he : e * e = e) :
    Module.Finite Aᵐᵒᵖ (rightProj e) ∧ Module.Projective Aᵐᵒᵖ (rightProj e) := by
  let p : Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] rightProj e :=
    { toFun := fun a => ⟨a * MulOpposite.op e, by
        change (a * MulOpposite.op e) * MulOpposite.op e = a * MulOpposite.op e
        rw [mul_assoc, ← MulOpposite.op_mul, he]⟩
      map_add' := fun x y => Subtype.ext (add_mul x y _)
      map_smul' := fun r a => Subtype.ext (mul_assoc r a _) }
  have hps : p.comp (rightProj e).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨a, ha⟩ => Subtype.ext ha
  exact ⟨Module.Finite.of_surjective p (fun x => ⟨x.1, LinearMap.congr_fun hps x⟩),
    Module.Projective.of_split (rightProj e).subtype p hps⟩

lemma isIndecMod_leftProj {e : A} (he : IsPrimIdem e) : IsIndecMod (A := A) (leftProj e) := by
  refine ⟨⟨⟨e, he.1⟩, 0, fun h => he.2.1 (congrArg Subtype.val h)⟩, fun φ hφ => ?_⟩
  let x : A := (φ ⟨e, he.1⟩).1
  have hxe : x * e = x := (φ ⟨e, he.1⟩).2
  have hex : e * x = x := by
    have h1 : φ ⟨e * e, by change (e * e) * e = e * e; rw [he.1, he.1]⟩ = e • φ ⟨e, he.1⟩ :=
      φ.map_smul e ⟨e, he.1⟩
    have h2 : (⟨e * e, by change (e * e) * e = e * e; rw [he.1, he.1]⟩ : leftProj e) = ⟨e, he.1⟩ :=
      Subtype.ext he.1
    rw [h2] at h1
    exact (congrArg Subtype.val h1).symm
  have hx2 : x * x = x := by
    have h1 : φ (x • ⟨e, he.1⟩) = x • φ ⟨e, he.1⟩ := φ.map_smul x ⟨e, he.1⟩
    have h2 : x • (⟨e, he.1⟩ : leftProj e) = ⟨x, hxe⟩ := Subtype.ext hxe
    rw [h2] at h1
    have h3 : φ ⟨x, hxe⟩ = ⟨x, hxe⟩ := LinearMap.congr_fun hφ ⟨e, he.1⟩
    rw [h3] at h1
    exact (congrArg Subtype.val h1).symm
  rcases he.2.2 x hx2 hex hxe with hx0 | hxe_eq
  · left; refine LinearMap.ext fun ⟨a, ha⟩ => Subtype.ext ?_
    have h1 : φ (a • ⟨e, he.1⟩) = a • φ ⟨e, he.1⟩ := φ.map_smul a ⟨e, he.1⟩
    have h2 : a • (⟨e, he.1⟩ : leftProj e) = ⟨a, ha⟩ := Subtype.ext ha
    rw [h2] at h1
    have h3 : (φ ⟨a, ha⟩).1 = a * x := congrArg Subtype.val h1
    change (φ ⟨a, ha⟩).1 = 0
    rw [h3, hx0, mul_zero]
  · right; refine LinearMap.ext fun ⟨a, ha⟩ => Subtype.ext ?_
    have h1 : φ (a • ⟨e, he.1⟩) = a • φ ⟨e, he.1⟩ := φ.map_smul a ⟨e, he.1⟩
    have h2 : a • (⟨e, he.1⟩ : leftProj e) = ⟨a, ha⟩ := Subtype.ext ha
    rw [h2] at h1
    have h3 : (φ ⟨a, ha⟩).1 = a * x := congrArg Subtype.val h1
    change (φ ⟨a, ha⟩).1 = a
    rw [h3, hxe_eq, ha]

lemma isIndecMod_rightProj {e : A} (he : IsPrimIdem e) : IsIndecMod (A := Aᵐᵒᵖ) (rightProj e) := by
  have he_op : MulOpposite.op e * MulOpposite.op e = MulOpposite.op e := by
    rw [← MulOpposite.op_mul, he.1]
  refine ⟨⟨⟨MulOpposite.op e, he_op⟩, 0, fun h => he.2.1 (MulOpposite.op_injective (congrArg Subtype.val h))⟩,
    fun φ hφ => ?_⟩
  let x : A := (φ ⟨MulOpposite.op e, he_op⟩).1.unop
  have hex : e * x = x := by
    have h1 : (φ ⟨MulOpposite.op e, he_op⟩).1 * MulOpposite.op e = (φ ⟨MulOpposite.op e, he_op⟩).1 :=
      (φ ⟨MulOpposite.op e, he_op⟩).2
    exact congrArg MulOpposite.unop h1
  have hxe : x * e = x := by
    have h1 : φ (MulOpposite.op e • ⟨MulOpposite.op e, he_op⟩) = MulOpposite.op e • φ ⟨MulOpposite.op e, he_op⟩ :=
      φ.map_smul (MulOpposite.op e) ⟨MulOpposite.op e, he_op⟩
    have h2 : MulOpposite.op e • (⟨MulOpposite.op e, he_op⟩ : rightProj e) = ⟨MulOpposite.op e, he_op⟩ :=
      Subtype.ext he_op
    rw [h2] at h1
    exact (congrArg (fun p : rightProj e => p.1.unop) h1).symm
  have hx2 : x * x = x := by
    have h1 : φ (MulOpposite.op x • ⟨MulOpposite.op e, he_op⟩) = MulOpposite.op x • φ ⟨MulOpposite.op e, he_op⟩ :=
      φ.map_smul (MulOpposite.op x) ⟨MulOpposite.op e, he_op⟩
    have h2 : MulOpposite.op x • (⟨MulOpposite.op e, he_op⟩ : rightProj e) = ⟨MulOpposite.op x,
        by change MulOpposite.op x * MulOpposite.op e = MulOpposite.op x; rw [← MulOpposite.op_mul, hex]⟩ :=
      Subtype.ext (by change MulOpposite.op x * MulOpposite.op e = MulOpposite.op x; rw [← MulOpposite.op_mul, hex])
    rw [h2] at h1
    have h3 : φ ⟨MulOpposite.op x, _⟩ = ⟨MulOpposite.op x, _⟩ := LinearMap.congr_fun hφ ⟨MulOpposite.op e, he_op⟩
    rw [h3] at h1
    exact (congrArg (fun p : rightProj e => p.1.unop) h1).symm
  rcases he.2.2 x hx2 hex hxe with hx0 | hxe_eq
  · left; refine LinearMap.ext fun ⟨a, ha⟩ => Subtype.ext (MulOpposite.unop_injective ?_)
    have h1 : φ (a • ⟨MulOpposite.op e, he_op⟩) = a • φ ⟨MulOpposite.op e, he_op⟩ :=
      φ.map_smul a ⟨MulOpposite.op e, he_op⟩
    have h2 : a • (⟨MulOpposite.op e, he_op⟩ : rightProj e) = ⟨a, ha⟩ := Subtype.ext ha
    rw [h2] at h1
    have h3 : (φ ⟨a, ha⟩).1.unop = x * a.unop := congrArg (fun p : rightProj e => p.1.unop) h1
    rw [h3, hx0, zero_mul]; rfl
  · right; refine LinearMap.ext fun ⟨a, ha⟩ => Subtype.ext (MulOpposite.unop_injective ?_)
    have h1 : φ (a • ⟨MulOpposite.op e, he_op⟩) = a • φ ⟨MulOpposite.op e, he_op⟩ :=
      φ.map_smul a ⟨MulOpposite.op e, he_op⟩
    have h2 : a • (⟨MulOpposite.op e, he_op⟩ : rightProj e) = ⟨a, ha⟩ := Subtype.ext ha
    rw [h2] at h1
    have h3 : (φ ⟨a, ha⟩).1.unop = x * a.unop := congrArg (fun p : rightProj e => p.1.unop) h1
    rw [h3, hxe_eq]; exact congrArg MulOpposite.unop ha

/-- Canonical isomorphism `Hom_A(A e, A) ≃ₗ[Aᵐᵒᵖ] e A`. -/
def homLeftProjEquiv {e : A} (he : e * e = e) :
    (leftProj e →ₗ[A] A) ≃ₗ[Aᵐᵒᵖ] rightProj e where
  toFun φ := ⟨MulOpposite.op (φ ⟨e, he⟩), by
    change MulOpposite.op (φ ⟨e, he⟩) * MulOpposite.op e = MulOpposite.op (φ ⟨e, he⟩)
    rw [← MulOpposite.op_mul]
    congr 1
    have h1 : φ (e • ⟨e, he⟩) = e • φ ⟨e, he⟩ := φ.map_smul e ⟨e, he⟩
    have h2 : e • (⟨e, he⟩ : leftProj e) = ⟨e, he⟩ := Subtype.ext he
    rw [h2] at h1; exact h1.symm⟩
  invFun y :=
    { toFun := fun x => x.1 * y.1.unop
      map_add' := fun x1 x2 => add_mul x1.1 x2.1 y.1.unop
      map_smul' := fun r x => mul_assoc r x.1 y.1.unop }
  left_inv φ := LinearMap.ext fun ⟨a, ha⟩ => by
    change a * φ ⟨e, he⟩ = φ ⟨a, ha⟩
    have h1 : φ (a • ⟨e, he⟩) = a • φ ⟨e, he⟩ := φ.map_smul a ⟨e, he⟩
    have h2 : a • (⟨e, he⟩ : leftProj e) = ⟨a, ha⟩ := Subtype.ext ha
    rw [h2] at h1; exact h1.symm
  right_inv y := Subtype.ext (MulOpposite.unop_injective (by
    change e * y.1.unop = y.1.unop
    exact congrArg MulOpposite.unop y.2))
  map_add' _ _ := Subtype.ext rfl
  map_smul' a φ := Subtype.ext (by
    change MulOpposite.op (φ ⟨e, he⟩ * a.unop) = a * MulOpposite.op (φ ⟨e, he⟩)
    rw [MulOpposite.op_mul]; rfl)

/-! ### Unique maximal submodules `maxSubmodL e` and `maxSubmodR e` and simple `topR e` -/

lemma prim_corner_unit_of_left_inv [FiniteDimensional K₀ A] {e : A} (he : IsPrimIdem e)
    {u v : A} (hu1 : e * u = u) (hu2 : u * e = u) (hv1 : e * v = v) (hv2 : v * e = v)
    (huv : v * u = e) : u * v = e := by
  let f : leftProj e →ₗ[A] leftProj e :=
    { toFun := fun x => ⟨x.1 * u, by change (x.1 * u) * e = x.1 * u; rw [mul_assoc, hu2]⟩
      map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 u)
      map_smul' := fun r x => Subtype.ext (mul_assoc r x.1 u) }
  let g : leftProj e →ₗ[A] leftProj e :=
    { toFun := fun x => ⟨x.1 * v, by change (x.1 * v) * e = x.1 * v; rw [mul_assoc, hv2]⟩
      map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 v)
      map_smul' := fun r x => Subtype.ext (mul_assoc r x.1 v) }
  have hfg : f.comp g = LinearMap.id := LinearMap.ext fun ⟨a, ha⟩ => Subtype.ext (by
    change (a * v) * u = a; rw [mul_assoc, huv, ha])
  haveI : Module.Finite A (leftProj e) := (leftProj_finite_and_proj he.1).1
  letI := kModL K₀ A (leftProj e); haveI := kModL_tower K₀ A (leftProj e)
  haveI : Module.Finite K₀ (leftProj e) := finite_k_of_tower_A (K₀ := K₀) (A := A) (leftProj e)
  have hf_surj : Function.Surjective (linToKL (K₀ := K₀) f) := fun y => ⟨g y, LinearMap.congr_fun hfg y⟩
  have hf_inj : Function.Injective (linToKL (K₀ := K₀) f) :=
    LinearMap.injective_iff_surjective.mpr hf_surj
  have h1 : f (g ⟨e, he.1⟩) = ⟨e, he.1⟩ := LinearMap.congr_fun hfg ⟨e, he.1⟩
  have h2 : f (⟨u * v, by change (u * v) * e = u * v; rw [mul_assoc, hv2]⟩) = f ⟨e, he.1⟩ := by
    apply Subtype.ext; change (u * v) * u = e * u; rw [mul_assoc, huv, hu2, hu1]
  have h3 : (⟨u * v, _⟩ : leftProj e) = ⟨e, he.1⟩ := hf_inj h2
  exact congrArg Subtype.val h3

def maxSubmodR [FiniteDimensional K₀ A] {e : A} (he : IsPrimIdem e) : Submodule Aᵐᵒᵖ (rightProj e) where
  carrier := {y | ¬ ∃ b : A, y.1.unop * b = e}
  zero_mem' := by rintro ⟨b, hb⟩; rw [show (0 : rightProj e).1.unop = 0 from rfl, zero_mul] at hb; exact he.2.1 hb.symm
  add_mem' := fun {y1 y2} hy1 hy2 ⟨b, hb⟩ => by
    haveI : Module.Finite Aᵐᵒᵖ (rightProj e) := (rightProj_finite_and_proj he.1).1
    have hfit := (fitting_local (K₀ := K₀) (A := Aᵐᵒᵖ) (rightProj e) (isIndecMod_rightProj he)).2
    have hey1 : e * y1.1.unop = y1.1.unop := congrArg MulOpposite.unop y1.2
    have hey2 : e * y2.1.unop = y2.1.unop := congrArg MulOpposite.unop y2.2
    let g1 : rightProj e →ₗ[Aᵐᵒᵖ] rightProj e :=
      { toFun := fun r => ⟨r.1 * MulOpposite.op (y1.1.unop * b), by
          change (r.1 * MulOpposite.op (y1.1.unop * b)) * MulOpposite.op e = _
          rw [mul_assoc, ← MulOpposite.op_mul, ← mul_assoc, hey1]⟩
        map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 _)
        map_smul' := fun a r => Subtype.ext (mul_assoc a r.1 _) }
    let g2 : rightProj e →ₗ[Aᵐᵒᵖ] rightProj e :=
      { toFun := fun r => ⟨r.1 * MulOpposite.op (y2.1.unop * b), by
          change (r.1 * MulOpposite.op (y2.1.unop * b)) * MulOpposite.op e = _
          rw [mul_assoc, ← MulOpposite.op_mul, ← mul_assoc, hey2]⟩
        map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 _)
        map_smul' := fun a r => Subtype.ext (mul_assoc a r.1 _) }
    have hng1 : ¬ Function.Bijective g1 := fun h => by
      obtain ⟨c, hc⟩ := h.2 ⟨MulOpposite.op e, by
        change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e; rw [← MulOpposite.op_mul, he.1]⟩
      have h1 : (y1.1.unop * b) * c.1.unop = e := congrArg (fun p : rightProj e => p.1.unop) hc
      exact hy1 ⟨b * c.1.unop, by rw [← mul_assoc]; exact h1⟩
    have hng2 : ¬ Function.Bijective g2 := fun h => by
      obtain ⟨c, hc⟩ := h.2 ⟨MulOpposite.op e, by
        change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e; rw [← MulOpposite.op_mul, he.1]⟩
      have h1 : (y2.1.unop * b) * c.1.unop = e := congrArg (fun p : rightProj e => p.1.unop) hc
      exact hy2 ⟨b * c.1.unop, by rw [← mul_assoc]; exact h1⟩
    have hsum : g1 + g2 = LinearMap.id := LinearMap.ext fun r => Subtype.ext (by
      change r.1 * MulOpposite.op (y1.1.unop * b) + r.1 * MulOpposite.op (y2.1.unop * b) = r.1
      rw [← mul_add, ← MulOpposite.op_add, ← add_mul, show y1.1.unop + y2.1.unop = (y1 + y2).1.unop from rfl,
          hb, r.2])
    have := hfit g1 g2 hng1 hng2; rw [hsum] at this; exact this Function.bijective_id
  smul_mem' := fun a {y} hy ⟨b, hb⟩ => hy ⟨a.unop * b, by
    change y.1.unop * (a.unop * b) = e; rw [← mul_assoc]; exact hb⟩

def maxSubmodL [FiniteDimensional K₀ A] {e : A} (he : IsPrimIdem e) : Submodule A (leftProj e) where
  carrier := {x | ¬ ∃ b : A, b * x.1 = e}
  zero_mem' := by rintro ⟨b, hb⟩; rw [show (0 : leftProj e).1 = 0 from rfl, mul_zero] at hb; exact he.2.1 hb.symm
  add_mem' := fun {x1 x2} hx1 hx2 ⟨b, hb⟩ => by
    haveI : Module.Finite A (leftProj e) := (leftProj_finite_and_proj he.1).1
    have hfit := (fitting_local (K₀ := K₀) (A := A) (leftProj e) (isIndecMod_leftProj he)).2
    have hx1e : x1.1 * e = x1.1 := x1.2
    have hx2e : x2.1 * e = x2.1 := x2.2
    let f1 : leftProj e →ₗ[A] leftProj e :=
      { toFun := fun r => ⟨r.1 * (b * x1.1), by
          change (r.1 * (b * x1.1)) * e = _; rw [mul_assoc, mul_assoc, hx1e]⟩
        map_add' := fun u v => Subtype.ext (add_mul u.1 v.1 _)
        map_smul' := fun a r => Subtype.ext (mul_assoc a r.1 _) }
    let f2 : leftProj e →ₗ[A] leftProj e :=
      { toFun := fun r => ⟨r.1 * (b * x2.1), by
          change (r.1 * (b * x2.1)) * e = _; rw [mul_assoc, mul_assoc, hx2e]⟩
        map_add' := fun u v => Subtype.ext (add_mul u.1 v.1 _)
        map_smul' := fun a r => Subtype.ext (mul_assoc a r.1 _) }
    have hnf1 : ¬ Function.Bijective f1 := fun h => by
      obtain ⟨c, hc⟩ := h.2 ⟨e, he.1⟩
      have h1 : c.1 * (b * x1.1) = e := congrArg Subtype.val hc
      exact hx1 ⟨c.1 * b, by rw [mul_assoc]; exact h1⟩
    have hnf2 : ¬ Function.Bijective f2 := fun h => by
      obtain ⟨c, hc⟩ := h.2 ⟨e, he.1⟩
      have h1 : c.1 * (b * x2.1) = e := congrArg Subtype.val hc
      exact hx2 ⟨c.1 * b, by rw [mul_assoc]; exact h1⟩
    have hsum : f1 + f2 = LinearMap.id := LinearMap.ext fun r => Subtype.ext (by
      change r.1 * (b * x1.1) + r.1 * (b * x2.1) = r.1
      rw [← mul_add, ← mul_add, show x1.1 + x2.1 = (x1 + x2).1 from rfl, hb, r.2])
    have := hfit f1 f2 hnf1 hnf2; rw [hsum] at this; exact this Function.bijective_id
  smul_mem' := fun a {x} hx ⟨b, hb⟩ => hx ⟨b * a, by
    change (b * a) * x.1 = e; rw [mul_assoc]; exact hb⟩

lemma maxSubmodR_maximal [FiniteDimensional K₀ A] {e : A} (he : IsPrimIdem e)
    (y : rightProj e) (hy : y ∉ maxSubmodR (K₀ := K₀) he) :
    ∀ z : rightProj e, ∃ a : Aᵐᵒᵖ, a • y = z := by
  change ¬ ¬ ∃ b : A, y.1.unop * b = e at hy
  push Not at hy
  obtain ⟨b, hb⟩ := hy
  intro z
  refine ⟨MulOpposite.op (b * z.1.unop), Subtype.ext (MulOpposite.unop_injective ?_)⟩
  change y.1.unop * (b * z.1.unop) = z.1.unop
  rw [← mul_assoc, hb]
  exact congrArg MulOpposite.unop z.2

lemma maxSubmodR_eq_nonSplit [FiniteDimensional K₀ A] {e : A} (he : IsPrimIdem e)
    (φ : leftProj e →ₗ[A] A) :
    homLeftProjEquiv he.1 φ ∈ maxSubmodR (K₀ := K₀) he ↔
      ¬ ∃ r : A →ₗ[A] leftProj e, r.comp φ = LinearMap.id := by
  constructor
  · rintro hmem ⟨r, hr⟩
    apply hmem
    refine ⟨(r 1).1, ?_⟩
    have h1 : r (φ ⟨e, he.1⟩) = ⟨e, he.1⟩ := LinearMap.congr_fun hr ⟨e, he.1⟩
    have h2 : r (φ ⟨e, he.1⟩ * 1) = φ ⟨e, he.1⟩ • r 1 := r.map_smul (φ ⟨e, he.1⟩) 1
    rw [mul_one] at h2
    have := h2.symm.trans h1
    exact congrArg Subtype.val this
  · intro hns ⟨b, hb⟩
    apply hns
    refine ⟨{ toFun := fun a => ⟨a * b * e, by change (a * b * e) * e = a * b * e; rw [mul_assoc, he.1]⟩
              map_add' := fun x y => Subtype.ext (by change (x + y) * b * e = x * b * e + y * b * e; rw [add_mul, add_mul])
              map_smul' := fun r a => Subtype.ext (by change (r * a) * b * e = r * (a * b * e); rw [mul_assoc r a, mul_assoc r (a * b)]) },
      LinearMap.ext fun ⟨a, ha⟩ => Subtype.ext ?_⟩
    change φ ⟨a, ha⟩ * b * e = a
    have h1 : φ ⟨a, ha⟩ = a * φ ⟨e, he.1⟩ := by
      have := φ.map_smul a ⟨e, he.1⟩
      have heq : a • (⟨e, he.1⟩ : leftProj e) = ⟨a, ha⟩ := Subtype.ext ha
      rw [heq] at this; exact this
    have hb' : φ ⟨e, he.1⟩ * b = e := hb
    rw [h1, mul_assoc a (φ ⟨e, he.1⟩) b, hb', mul_assoc, he.1]
    exact ha

abbrev topR [FiniteDimensional K₀ A] {e : A} (he : IsPrimIdem e) :=
  rightProj e ⧸ maxSubmodR (K₀ := K₀) he

lemma topR_simple [FiniteDimensional K₀ A] {e : A} (he : IsPrimIdem e) :
    Nontrivial (topR (K₀ := K₀) he) ∧
    ∀ x : topR (K₀ := K₀) he, x ≠ 0 → ∀ y : topR (K₀ := K₀) he, ∃ a : Aᵐᵒᵖ, a • x = y := by
  have he_op : MulOpposite.op e * MulOpposite.op e = MulOpposite.op e := by
    rw [← MulOpposite.op_mul, he.1]
  have hne : (⟨MulOpposite.op e, he_op⟩ : rightProj e) ∉ maxSubmodR (K₀ := K₀) he :=
    fun h => h ⟨e, he.1⟩
  refine ⟨⟨Submodule.Quotient.mk ⟨MulOpposite.op e, he_op⟩, 0,
    fun h => hne ((Submodule.Quotient.mk_eq_zero _).mp h)⟩, fun x hx y => ?_⟩
  obtain ⟨vx, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨vy, rfl⟩ := Submodule.mkQ_surjective _ y
  have hvx : vx ∉ maxSubmodR (K₀ := K₀) he := fun h => hx ((Submodule.Quotient.mk_eq_zero _).mpr h)
  obtain ⟨a, ha⟩ := maxSubmodR_maximal (K₀ := K₀) he vx hvx vy
  exact ⟨a, by rw [← map_smul, ha]⟩

/-- Essential embedding `topR e ↪ DualL K₀ A (leftProj e)`. -/
lemma topR_ess_embed_dualL [FiniteDimensional K₀ A] {e : A} (he : IsPrimIdem e) :
    ∃ φ : topR (K₀ := K₀) he →ₗ[Aᵐᵒᵖ] DualL K₀ A (leftProj e),
      Function.Injective φ ∧
      ∀ S : Submodule Aᵐᵒᵖ (DualL K₀ A (leftProj e)), S ⊓ φ.range = ⊥ → S = ⊥ := by
  haveI : Module.Finite A (leftProj e) := (leftProj_finite_and_proj he.1).1
  haveI : Module.Finite K₀ (leftProj e) := finite_k_of_tower_A (K₀ := K₀) (A := A) (leftProj e)
  let W : Submodule K₀ (leftProj e) :=
    (maxSubmodL (K₀ := K₀) he).restrictScalars K₀ ⊔
      { carrier := {x | e * x.1 = 0}
        zero_mem' := mul_zero e
        add_mem' := fun ha hb => by change e * (_ + _) = 0; rw [mul_add, ha, hb, add_zero]
        smul_mem' := fun c x hx => by
          show e * (c • x.1) = 0
          rw [mul_smul_comm, hx, smul_zero] }
  have hneL : (⟨e, he.1⟩ : leftProj e) ∉ W := fun h => by
    obtain ⟨m, hm, u, hu, hmu⟩ := Submodule.mem_sup.mp h
    have hem : e • m = ⟨e, he.1⟩ := Subtype.ext (by
      have h1 : e * (m.1 + u.1) = e * e := congrArg (e * ·) (congrArg Subtype.val hmu)
      rw [mul_add, show e * u.1 = 0 from hu, add_zero, he.1] at h1; exact h1)
    have : (⟨e, he.1⟩ : leftProj e) ∈ maxSubmodL (K₀ := K₀) he :=
      hem ▸ (maxSubmodL (K₀ := K₀) he).smul_mem e hm
    exact this ⟨e, he.1⟩
  obtain ⟨lam0k, hlam0_W, hlam0_e⟩ := exists_functional_eq_one_of_not_mem W ⟨e, he.1⟩ hneL
  have hlam0_van : ∀ w ∈ maxSubmodL (K₀ := K₀) he, lam0k w = 0 := fun w hw =>
    hlam0_W w (Submodule.mem_sup_left hw)
  have hlam0_ker : ∀ u : leftProj e, e * u.1 = 0 → lam0k u = 0 := fun u hu =>
    hlam0_W u (Submodule.mem_sup_right hu)
  let lam0 : DualL K₀ A (leftProj e) := ⟨⟨lam0k, lam0k.map_add'⟩, lam0k.map_smul'⟩
  let φ0 : rightProj e →ₗ[Aᵐᵒᵖ] DualL K₀ A (leftProj e) :=
    { toFun := fun y =>
        { toFun := fun x => lam0 ⟨y.1.unop * x.1, by change (y.1.unop * x.1) * e = _; rw [mul_assoc, x.2]⟩
          map_add' := fun x1 x2 => by
            have hmem1 : (y.1.unop * x1.1) * e = y.1.unop * x1.1 := by rw [mul_assoc, x1.2]
            have hmem2 : (y.1.unop * x2.1) * e = y.1.unop * x2.1 := by rw [mul_assoc, x2.2]
            have hmem12 : (y.1.unop * (x1.1 + x2.1)) * e = y.1.unop * (x1.1 + x2.1) := by
              rw [mul_assoc, show (x1.1 + x2.1) * e = x1.1 + x2.1 from (x1 + x2).2]
            have heq : (⟨y.1.unop * (x1.1 + x2.1), hmem12⟩ : leftProj e) =
                ⟨y.1.unop * x1.1, hmem1⟩ + ⟨y.1.unop * x2.1, hmem2⟩ :=
              Subtype.ext (mul_add _ _ _)
            exact (congrArg lam0 heq).trans (map_add lam0 _ _)
          map_smul' := fun c x => by
            have hmem : (y.1.unop * x.1) * e = y.1.unop * x.1 := by rw [mul_assoc, x.2]
            have hmemc : (y.1.unop * (c • x).1) * e = y.1.unop * (c • x).1 := by rw [mul_assoc, (c • x).2]
            have heq : (⟨y.1.unop * (c • x).1, hmemc⟩ : leftProj e) = c • ⟨y.1.unop * x.1, hmem⟩ :=
              Subtype.ext (by
                show y.1.unop * (c • x.1) = c • (y.1.unop * x.1)
                rw [mul_smul_comm])
            exact (congrArg lam0 heq).trans (map_smul lam0 c _) }
      map_add' := fun y1 y2 => LinearMap.ext fun x => by
        have hmem1 : (y1.1.unop * x.1) * e = y1.1.unop * x.1 := by rw [mul_assoc, x.2]
        have hmem2 : (y2.1.unop * x.1) * e = y2.1.unop * x.1 := by rw [mul_assoc, x.2]
        have hmem12 : ((y1 + y2).1.unop * x.1) * e = (y1 + y2).1.unop * x.1 := by rw [mul_assoc, x.2]
        have heq : (⟨(y1 + y2).1.unop * x.1, hmem12⟩ : leftProj e) =
            ⟨y1.1.unop * x.1, hmem1⟩ + ⟨y2.1.unop * x.1, hmem2⟩ :=
          Subtype.ext (add_mul _ _ _)
        exact (congrArg lam0 heq).trans (map_add lam0 _ _)
      map_smul' := fun a y => LinearMap.ext fun x => by
        change lam0 ⟨(y.1.unop * a.unop) * x.1, _⟩ = lam0 ⟨y.1.unop * (a.unop * x.1), _⟩
        congr 1; exact Subtype.ext (mul_assoc _ _ _) }
  have hvan : maxSubmodR (K₀ := K₀) he ≤ φ0.ker := fun y hy => LinearMap.ext fun x => by
    apply hlam0_van
    rintro ⟨b, hb⟩
    have hey : e * y.1.unop = y.1.unop := congrArg MulOpposite.unop y.2
    have hv1 : e * (e * b * e) = e * b * e := by rw [← mul_assoc, ← mul_assoc, he.1]
    have hv2 : (e * b * e) * e = e * b * e := by rw [mul_assoc, he.1]
    have hu1 : e * (y.1.unop * x.1) = y.1.unop * x.1 := by rw [← mul_assoc, hey]
    have hu2 : (y.1.unop * x.1) * e = y.1.unop * x.1 := by rw [mul_assoc, x.2]
    have hvu : (e * b * e) * (y.1.unop * x.1) = e := by
      rw [mul_assoc (e * b) e, ← mul_assoc e y.1.unop, hey, mul_assoc e b, hb, he.1]
    have huv : (y.1.unop * x.1) * (e * b * e) = e :=
      prim_corner_unit_of_left_inv (K₀ := K₀) he hu1 hu2 hv1 hv2 hvu
    exact hy ⟨x.1 * (e * b * e), by rw [← mul_assoc]; exact huv⟩
  let φ : topR (K₀ := K₀) he →ₗ[Aᵐᵒᵖ] DualL K₀ A (leftProj e) :=
    Submodule.liftQ (maxSubmodR (K₀ := K₀) he) φ0 hvan
  have he_op : MulOpposite.op e * MulOpposite.op e = MulOpposite.op e := by
    rw [← MulOpposite.op_mul, he.1]
  have hφe : φ (Submodule.Quotient.mk ⟨MulOpposite.op e, he_op⟩) = lam0 := LinearMap.ext fun x => by
    change lam0 ⟨e * x.1, _⟩ = lam0 x
    have hdiff : e * (x.1 - e * x.1) = 0 := by rw [mul_sub, ← mul_assoc, he.1, sub_self]
    have h0 : lam0 (x - ⟨e * x.1, by change (e * x.1) * e = e * x.1; rw [mul_assoc, x.2]⟩) = 0 :=
      hlam0_ker _ hdiff
    rw [map_sub] at h0
    exact (sub_eq_zero.mp h0).symm
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    obtain ⟨a, ha⟩ := (topR_simple (K₀ := K₀) he).2 x hne (Submodule.Quotient.mk ⟨MulOpposite.op e, he_op⟩)
    have h0 : φ (Submodule.Quotient.mk ⟨MulOpposite.op e, he_op⟩) = 0 := by
      rw [← ha, map_smul, show φ x = 0 from hx, smul_zero]
    rw [hφe] at h0
    exact one_ne_zero (hlam0_e.symm.trans (LinearMap.congr_fun h0 ⟨e, he.1⟩))
  refine ⟨φ, hφ_inj, fun S hS => ?_⟩
  by_contra hS0
  haveI : Module.Finite K₀ (DualL K₀ A (leftProj e)) := finite_dualL (K₀ := K₀) (A := A) (M := leftProj e)
  let K : Submodule A (leftProj e) :=
    { carrier := {x | ∀ α ∈ S, α x = 0}
      zero_mem' := fun α _ => map_zero α
      add_mem' := fun hx hy α hα => by rw [map_add, hx α hα, hy α hα, add_zero]
      smul_mem' := fun a x hx α hα => by
        change α (a • x) = 0
        exact hx (MulOpposite.op a • α) (S.smul_mem (MulOpposite.op a) hα) }
  have hK_ne_top : K ≠ ⊤ := fun htop => hS0 <| (Submodule.eq_bot_iff _).mpr fun α hα =>
    LinearMap.ext fun x => (htop ▸ trivial : x ∈ K) α hα
  have hK_le : K ≤ maxSubmodL (K₀ := K₀) he := fun x hx hnot => hK_ne_top <| eq_top_iff.mpr fun z _ => by
    obtain ⟨b, hb⟩ := hnot
    have hz : z = (z.1 * b) • x := Subtype.ext (by
      change z.1 = (z.1 * b) * x.1; rw [mul_assoc, hb, z.2])
    rw [hz]; exact K.smul_mem _ hx
  have hlam0_mem : lam0 ∈ S := by
    by_contra hnot
    obtain ⟨β, hβ_van, hβ_one⟩ := exists_functional_eq_one_of_not_mem (S.restrictScalars K₀) lam0 hnot
    let x₀ : leftProj e := (evalDualLEquiv (K₀ := K₀) (leftProj e)).symm ⟨⟨β, β.map_add'⟩, β.map_smul'⟩
    have hx₀_K : x₀ ∈ K := fun α hα => by
      have hev := (evalDualLEquiv (K₀ := K₀) (leftProj e)).apply_symm_apply
        ⟨⟨β, β.map_add'⟩, β.map_smul'⟩
      exact (LinearMap.congr_fun hev α).trans (hβ_van α hα)
    have h0 : lam0 x₀ = 0 := hlam0_van x₀ (hK_le hx₀_K)
    have h1 : lam0 x₀ = 1 := by
      have hev := (evalDualLEquiv (K₀ := K₀) (leftProj e)).apply_symm_apply
        ⟨⟨β, β.map_add'⟩, β.map_smul'⟩
      exact (LinearMap.congr_fun hev lam0).trans hβ_one
    exact one_ne_zero (h1.symm.trans h0)
  have hmem : lam0 ∈ S ⊓ φ.range := ⟨hlam0_mem, ⟨Submodule.Quotient.mk ⟨MulOpposite.op e, he_op⟩, hφe⟩⟩
  rw [hS] at hmem
  exact one_ne_zero (hlam0_e.symm.trans (LinearMap.congr_fun hmem ⟨e, he.1⟩))

/-! ### Projectivity of finite injectives avoiding `topR e` for non-injective `leftProj e` -/

lemma proj_of_no_noninj_topR [FiniteDimensional K₀ A] :
    ∀ (d : ℕ) (I : Type u) [AddCommGroup I] [Module Aᵐᵒᵖ I] [Module.Finite Aᵐᵒᵖ I]
      [Module.Injective Aᵐᵒᵖ I],
      @Module.finrank K₀ I _ _ (kModR K₀ A I) ≤ d →
      (∀ (e : A) (he : IsPrimIdem e), ¬ Module.Injective A (leftProj e) →
        IsEmpty {f : topR (K₀ := K₀) he →ₗ[Aᵐᵒᵖ] I // f ≠ 0}) →
      Module.Projective Aᵐᵒᵖ I := by
  intro d
  induction d with
  | zero =>
    intro I _ _ _ _ hd _
    letI := kModR K₀ A I; haveI := kModR_tower K₀ A I
    haveI : Module.Finite K₀ I := finite_k_of_tower_Aop (K₀ := K₀) (A := A) I
    haveI : Subsingleton I := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    exact Module.Projective.of_split (0 : I →ₗ[Aᵐᵒᵖ] (Fin 0 → Aᵐᵒᵖ)) 0
      (LinearMap.ext fun _ => Subsingleton.elim _ _)
  | succ d ih =>
    intro I _ _ _ hI_inj hd hno
    letI := kModR K₀ A I; haveI := kModR_tower K₀ A I
    haveI : Module.Finite K₀ I := finite_k_of_tower_Aop (K₀ := K₀) (A := A) I
    by_cases hsub : Subsingleton I
    · exact ih I (by rw [Module.finrank_zero_of_subsingleton]; omega) hno
    have hnt : Nontrivial I := not_subsingleton_iff_nontrivial.mp hsub
    -- Pick a nonzero submodule `S ≤ I` of minimal positive `K₀`-dimension.
    have hex_pos : ∃ k : ℕ, 0 < k ∧ ∃ S : Submodule Aᵐᵒᵖ I, Module.finrank K₀ (S.restrictScalars K₀) = k :=
      ⟨Module.finrank K₀ ((⊤ : Submodule Aᵐᵒᵖ I).restrictScalars K₀), by
        rw [Submodule.restrictScalars_top, finrank_top]
        exact Module.finrank_pos_iff.mpr hnt, ⊤, rfl⟩
    classical
    let kmin := Nat.find hex_pos
    obtain ⟨hkpos, S, hSdim⟩ := Nat.find_spec hex_pos
    have hS_simple : ∀ T : Submodule Aᵐᵒᵖ I, T ≤ S → T = ⊥ ∨ T = S := fun T hTS => by
      by_cases hT0 : T = ⊥
      · left; exact hT0
      · right
        have hTpos : 0 < Module.finrank K₀ (T.restrictScalars K₀) := by
          obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT0
          exact Module.finrank_pos_iff.mpr ⟨⟨t, ht⟩, 0, fun h => ht0 (congrArg Subtype.val h)⟩
        have hle : kmin ≤ Module.finrank K₀ (T.restrictScalars K₀) := Nat.find_min' hex_pos ⟨hTpos, T, rfl⟩
        have hge : Module.finrank K₀ (T.restrictScalars K₀) ≤ Module.finrank K₀ (S.restrictScalars K₀) :=
          Submodule.finrank_mono hTS
        have heq : T.restrictScalars K₀ = S.restrictScalars K₀ :=
          Submodule.eq_of_le_of_finrank_eq hTS (by omega)
        exact Submodule.ext fun x => (SetLike.ext_iff.mp heq x)
    have hSne : S ≠ ⊥ := fun h => by
      rw [h, Submodule.restrictScalars_bot, finrank_bot] at hSdim; omega
    obtain ⟨y, hyS, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
    -- Decompose `1 = ∑ es i` and find `i` with `op (es i) • y ≠ 0`.
    obtain ⟨m, es, hes_p, _, hes_s⟩ := exists_prim_idem_decomp (K₀ := K₀) (A := A)
    have hsome : ∃ i : Fin m, MulOpposite.op (es i) • y ≠ 0 := by
      by_contra h; push Not at h
      have h1 : y = (∑ i : Fin m, MulOpposite.op (es i)) • y := by
        have : ∑ i : Fin m, MulOpposite.op (es i) = 1 := by
          change ∑ i : Fin m, MulOpposite.opAddEquiv (es i) = 1
          rw [← map_sum, hes_s]; rfl
        rw [this, one_smul]
      rw [Finset.sum_smul] at h1
      exact hy0 (h1.trans (Finset.sum_eq_zero fun i _ => h i))
    obtain ⟨i, hi⟩ := hsome
    let e := es i; have he := hes_p i
    let gi : rightProj e →ₗ[Aᵐᵒᵖ] I :=
      { toFun := fun a => a.1 • y
        map_add' := fun a b => add_smul a.1 b.1 y
        map_smul' := fun a b => mul_smul a b.1 y }
    have hgi_range_le : gi.range ≤ S := by rintro _ ⟨a, rfl⟩; exact S.smul_mem a.1 hyS
    have hgi_range_ne : gi.range ≠ ⊥ := fun h => by
      have he_op : MulOpposite.op e * MulOpposite.op e = MulOpposite.op e := by
        rw [← MulOpposite.op_mul, he.1]
      have : gi ⟨MulOpposite.op e, he_op⟩ ∈ gi.range := ⟨_, rfl⟩
      rw [h] at this; exact hi this
    have hgi_range_eq : gi.range = S := (hS_simple gi.range hgi_range_le).resolve_left hgi_range_ne
    have hgi_ker_le : gi.ker ≤ maxSubmodR (K₀ := K₀) he := fun a ha => by
      by_contra hnot
      apply hgi_range_ne; rw [Submodule.eq_bot_iff]; rintro _ ⟨z, rfl⟩
      obtain ⟨c, hc⟩ := maxSubmodR_maximal (K₀ := K₀) he a hnot z
      rw [← hc, map_smul, show gi a = 0 from ha, smul_zero]
    have hmax_le_ker : maxSubmodR (K₀ := K₀) he ≤ gi.ker := by
      -- Since `S` is simple, `gi.ker` is maximal proper!
      by_contra hnot
      have hlt : gi.ker < maxSubmodR (K₀ := K₀) he := lt_of_le_of_ne hgi_ker_le (fun h => hnot h.ge)
      let T : Submodule Aᵐᵒᵖ I := (maxSubmodR (K₀ := K₀) he).map gi
      have hT_le : T ≤ S := by rintro _ ⟨a, _, rfl⟩; exact hgi_range_le ⟨a, rfl⟩
      rcases hS_simple T hT_le with hT0 | hTS
      · exact hnot fun a ha => by
          have : gi a ∈ T := ⟨a, ha, rfl⟩; rw [hT0] at this; exact this
      · have he_op : MulOpposite.op e * MulOpposite.op e = MulOpposite.op e := by
          rw [← MulOpposite.op_mul, he.1]
        obtain ⟨a, haM, hga⟩ : gi ⟨MulOpposite.op e, he_op⟩ ∈ T :=
          hTS.symm ▸ hgi_range_le ⟨⟨MulOpposite.op e, he_op⟩, rfl⟩
        have hdiff : (⟨MulOpposite.op e, he_op⟩ : rightProj e) - a ∈ gi.ker := by
          show gi (⟨MulOpposite.op e, he_op⟩ - a) = 0
          rw [map_sub, hga, sub_self]
        have hmem : (⟨MulOpposite.op e, he_op⟩ : rightProj e) ∈ maxSubmodR (K₀ := K₀) he := by
          have := (maxSubmodR (K₀ := K₀) he).add_mem (hgi_ker_le hdiff) haM
          rwa [sub_add_cancel] at this
        exact hmem ⟨e, he.1⟩
    have hker_eq : gi.ker = maxSubmodR (K₀ := K₀) he := le_antisymm hgi_ker_le hmax_le_ker
    let fTop : topR (K₀ := K₀) he →ₗ[Aᵐᵒᵖ] I := Submodule.liftQ (maxSubmodR (K₀ := K₀) he) gi hmax_le_ker
    have hfTop_inj : Function.Injective fTop := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hker_eq ▸ hx)
    have hfTop_ne : fTop ≠ 0 := fun h0 => by
      have he_op : MulOpposite.op e * MulOpposite.op e = MulOpposite.op e := by
        rw [← MulOpposite.op_mul, he.1]
      have := LinearMap.congr_fun h0 (Submodule.Quotient.mk ⟨MulOpposite.op e, he_op⟩)
      exact hi this
    -- By hypothesis `hno`, `leftProj e` MUST be injective!
    have hAe_inj : Module.Injective A (leftProj e) := by
      by_contra hni; exact (hno e he hni).false ⟨fTop, hfTop_ne⟩
    -- Therefore `D := DualL (leftProj e)` is finite projective-injective right `A`-module!
    haveI : Module.Finite A (leftProj e) := (leftProj_finite_and_proj he.1).1
    haveI : Module.Projective A (leftProj e) := (leftProj_finite_and_proj he.1).2
    let D := DualL K₀ A (leftProj e)
    haveI : Module.Finite Aᵐᵒᵖ D := finite_Aop_dualL (K₀ := K₀) (A := A) (leftProj e)
    haveI : Module.Projective Aᵐᵒᵖ D := dualL_proj_of_inj (K₀ := K₀) (leftProj e)
    have hD_inj : Module.Injective Aᵐᵒᵖ D := by
      obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A (leftProj e)
      obtain ⟨s, hps⟩ := Module.projective_lifting_property p LinearMap.id hp
      let ιD : D →ₗ[Aᵐᵒᵖ] (Fin r → DualL K₀ A A) :=
        { toFun := fun φ j => dualLMap (p.comp (LinearMap.single A (fun _ : Fin r => A) j)) φ
          map_add' := fun _ _ => funext fun _ => LinearMap.ext fun _ => rfl
          map_smul' := fun a φ => funext fun j =>
            map_smul (dualLMap (p.comp (LinearMap.single A (fun _ : Fin r => A) j))) a φ }
      let retD : (Fin r → DualL K₀ A A) →ₗ[Aᵐᵒᵖ] D :=
        { toFun := fun ψ =>
            { toFun := fun x => ∑ j : Fin r, ψ j (s x j)
              map_add' := fun x1 x2 => by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => by rw [map_add, Pi.add_apply, map_add]
              map_smul' := fun c x => by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun j _ => by
                  change ψ j (s (c • x) j) = c • ψ j (s x j)
                  rw [show c • x = algebraMap K₀ A c • x from (algebraMap_smul A c x).symm,
                    s.map_smul, Pi.smul_apply, algebraMap_smul, map_smul] }
          map_add' := fun ψ1 ψ2 => LinearMap.ext fun x => by
            change ∑ j : Fin r, (ψ1 j + ψ2 j) (s x j) =
              (∑ j : Fin r, ψ1 j (s x j)) + (∑ j : Fin r, ψ2 j (s x j))
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => rfl
          map_smul' := fun a ψ => LinearMap.ext fun x => by
            change ∑ j : Fin r, (ψ j) (a.unop • s x j) = ∑ j : Fin r, (ψ j) (s (a.unop • x) j)
            exact Finset.sum_congr rfl fun j _ => by rw [s.map_smul]; rfl }
      have hretD : retD.comp ιD = LinearMap.id := LinearMap.ext fun φ => LinearMap.ext fun x => by
        change ∑ j : Fin r, φ (p (LinearMap.single A (fun _ : Fin r => A) j (s x j))) = φ x
        rw [← map_sum, ← map_sum]
        have hsum : ∑ j : Fin r, LinearMap.single A (fun _ : Fin r => A) j (s x j) = s x :=
          funext fun k => by
            rw [Finset.sum_apply, Finset.sum_eq_single k]
            · simp [LinearMap.single_apply]
            · intro j _ hj; simp [LinearMap.single_apply, Pi.single_eq_of_ne hj.symm]
            · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hsum]; exact congrArg φ (LinearMap.congr_fun hps x)
      have hDA_inj : Module.Injective Aᵐᵒᵖ (DualL K₀ A A) := by
        -- `DualL A` is injective right `A`-module via `homDualEquiv` (same 5 lines as `dualReg_injective`).
        have hE : ∀ {X Y : Type u} [AddCommGroup X] [Module Aᵐᵒᵖ X] [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
            (f : X →ₗ[Aᵐᵒᵖ] Y), Function.Injective f → ∀ g : X →ₗ[Aᵐᵒᵖ] DualL K₀ A A,
            ∃ h : Y →ₗ[Aᵐᵒᵖ] DualL K₀ A A, ∀ x, h (f x) = g x := fun {X Y} _ _ _ _ f hf g => by
          letI := kModR K₀ A X; haveI := kModR_tower K₀ A X
          letI := kModR K₀ A Y; haveI := kModR_tower K₀ A Y
          let fk : X →ₗ[K₀] Y :=
            { toFun := f, map_add' := f.map_add'
              map_smul' := fun c x => f.map_smul (algebraMap K₀ Aᵐᵒᵖ c) x }
          let gk : X →ₗ[K₀] K₀ :=
            { toFun := fun x => g x 1
              map_add' := fun x y => by rw [map_add]; rfl
              map_smul' := fun c x => by
                have h1 := g.map_smul (algebraMap K₀ Aᵐᵒᵖ c) x
                change g (c • x) 1 = c • g x 1
                rw [show c • x = algebraMap K₀ Aᵐᵒᵖ c • x from (algebraMap_smul Aᵐᵒᵖ c x).symm, h1]
                change g x (algebraMap K₀ A c • 1) = c • g x 1
                rw [algebraMap_smul, map_smul] }
          obtain ⟨C, hC⟩ := Submodule.exists_isCompl fk.range
          let eX : X ≃ₗ[K₀] fk.range := LinearEquiv.ofInjective fk hf
          let hk : Y →ₗ[K₀] K₀ := (gk.comp eX.symm.toLinearMap).comp (Submodule.projectionOnto fk.range C hC)
          refine ⟨{ toFun := fun y =>
                      { toFun := fun a => hk (MulOpposite.op a • y)
                        map_add' := fun a1 a2 => by rw [MulOpposite.op_add, add_smul, map_add]
                        map_smul' := fun c a => by
                          change hk (MulOpposite.op (c • a) • y) = c • hk (MulOpposite.op a • y)
                          have hsm : MulOpposite.op (c • a) • y = algebraMap K₀ Aᵐᵒᵖ c • (MulOpposite.op a • y) := by
                            rw [← mul_smul]; congr 1
                            rw [Algebra.smul_def, MulOpposite.op_mul, Algebra.commutes]
                            rfl
                          rw [hsm]
                          exact map_smul hk c (MulOpposite.op a • y) }
                    map_add' := fun y1 y2 => LinearMap.ext fun a => by
                      change hk (MulOpposite.op a • (y1 + y2)) = _; rw [smul_add, map_add]; rfl
                    map_smul' := fun a y => LinearMap.ext fun b => by
                      change hk (MulOpposite.op b • (a • y)) = hk (MulOpposite.op (a.unop * b) • y)
                      rw [← mul_smul]; rfl },
            fun x => LinearMap.ext fun a => by
              change hk (MulOpposite.op a • f x) = g x a
              rw [← f.map_smul]
              have hp : Submodule.projectionOnto fk.range C hC (fk (MulOpposite.op a • x)) =
                  eX (MulOpposite.op a • x) :=
                Submodule.projectionOnto_apply_left hC ⟨_, ⟨_, rfl⟩⟩
              change gk (eX.symm (Submodule.projectionOnto fk.range C hC (fk (MulOpposite.op a • x)))) = g x a
              rw [hp, eX.symm_apply_apply]
              change g (MulOpposite.op a • x) 1 = g x a
              rw [g.map_smul]; change g x (a * 1) = g x a; rw [mul_one]⟩
        exact ⟨fun {X Y} _ _ _ _ f hf g => hE f hf g⟩
      have hpi : Module.Injective Aᵐᵒᵖ (Fin r → DualL K₀ A A) :=
        @Module.Injective.pi Aᵐᵒᵖ _ (Fin r) (fun _ => DualL K₀ A A) _ _ _ (fun _ => hDA_inj)
      exact ⟨fun {X Y} _ _ _ _ f hf g => by
        obtain ⟨h, hh⟩ := hpi.out f hf (ιD.comp g)
        refine ⟨retD.comp h, fun x => ?_⟩
        change retD (h (f x)) = g x; rw [hh x]; exact LinearMap.congr_fun hretD (g x)⟩
    -- Extend `fTop : topR e ↪ I` along the essential mono `φ : topR e ↪ D` to `ψ : D ↪ I`.
    obtain ⟨φ, hφ_inj, hφ_ess⟩ := topR_ess_embed_dualL (K₀ := K₀) he
    obtain ⟨ψ, hψ⟩ := hI_inj.out φ hφ_inj fTop
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot]
      apply hφ_ess
      rw [Submodule.eq_bot_iff]; rintro _ ⟨hker, ⟨t, rfl⟩⟩
      have : fTop t = 0 := (hψ t).symm.trans hker
      have ht0 : t = 0 := hfTop_inj (this.trans (map_zero fTop).symm)
      rw [ht0, map_zero]
    -- Since `D` is injective, `ψ` splits: `I ≃ D × ret.ker`.
    obtain ⟨ret, hret'⟩ := hD_inj.out ψ hψ_inj LinearMap.id
    have hret : ∀ x, ret (ψ x) = x := hret'
    let eI : I ≃ₗ[Aᵐᵒᵖ] (D × ret.ker) :=
      { toFun := fun x => (ret x, ⟨x - ψ (ret x), by
          change ret (x - ψ (ret x)) = 0; rw [map_sub, hret (ret x), sub_self]⟩)
        invFun := fun p => ψ p.1 + p.2.1
        left_inv := fun x => add_sub_cancel _ _
        right_inv := fun ⟨a, ⟨z, hz⟩⟩ => by
          have h1 : ret (ψ a + z) = a := by rw [map_add, hret a, show ret z = 0 from hz, add_zero]
          exact Prod.ext h1 (Subtype.ext (by change (ψ a + z) - ψ (ret (ψ a + z)) = z; rw [h1]; abel))
        map_add' := fun x y => Prod.ext (map_add ret x y) (Subtype.ext (by
          change (x + y) - ψ (ret (x + y)) = (x - ψ (ret x)) + (y - ψ (ret y)); rw [map_add, map_add]; abel))
        map_smul' := fun r x => Prod.ext (map_smul ret r x) (Subtype.ext (by
          change r • x - ψ (ret (r • x)) = r • (x - ψ (ret x)); rw [map_smul, map_smul, smul_sub])) }
    haveI : Module.Finite Aᵐᵒᵖ ret.ker := Module.Finite.of_surjective
      ((LinearMap.id - ψ.comp ret).codRestrict ret.ker fun x => by
        change ret (x - ψ (ret x)) = 0; rw [map_sub, hret (ret x), sub_self])
      (fun ⟨z, hz⟩ => ⟨z, Subtype.ext (by change z - ψ (ret z) = z; rw [show ret z = 0 from hz, map_zero, sub_zero])⟩)
    have hker_inj : Module.Injective Aᵐᵒᵖ ret.ker := ⟨fun {X Y} _ _ _ _ f hf g => by
      let iK : ret.ker →ₗ[Aᵐᵒᵖ] I := ret.ker.subtype
      let rK : I →ₗ[Aᵐᵒᵖ] ret.ker := (LinearMap.snd Aᵐᵒᵖ D ret.ker).comp eI.toLinearMap
      obtain ⟨h, hh⟩ := hI_inj.out f hf (iK.comp g)
      refine ⟨rK.comp h, fun x => ?_⟩
      change rK (h (f x)) = g x; rw [hh x]
      exact Subtype.ext (by change (g x).1 - ψ (ret (g x).1) = (g x).1; rw [show ret (g x).1 = 0 from (g x).2, map_zero, sub_zero])⟩
    have hD_smul_eq : ∀ (c : K₀) (α : D),
        @HSMul.hSMul K₀ D D (@instHSMul K₀ D (kModR K₀ A D).toSMul) c α = c • α := fun c α =>
      LinearMap.ext fun x => by
        change α (algebraMap K₀ A c • x) = c • α x
        rw [algebraMap_smul, map_smul]
    have hD_pos : 0 < Module.finrank K₀ D := by
      haveI : Module.Finite K₀ D := finite_dualL (K₀ := K₀) (A := A) (M := leftProj e)
      have he_op : MulOpposite.op e * MulOpposite.op e = MulOpposite.op e := by
        rw [← MulOpposite.op_mul, he.1]
      have hntD : Nontrivial D :=
        ⟨φ (Submodule.Quotient.mk ⟨MulOpposite.op e, he_op⟩), 0, fun h => by
          have := hφ_inj (h.trans (map_zero φ).symm)
          have hne : (⟨MulOpposite.op e, he_op⟩ : rightProj e) ∉ maxSubmodR (K₀ := K₀) he :=
            fun hm => hm ⟨e, he.1⟩
          exact hne ((Submodule.Quotient.mk_eq_zero _).mp this)⟩
      exact Module.finrank_pos_iff.mpr hntD
    have hdim_sum : Module.finrank K₀ D +
        @Module.finrank K₀ ret.ker _ _ (kModR K₀ A ret.ker) =
        @Module.finrank K₀ I _ _ (kModR K₀ A I) := by
      let rkl : I →ₗ[K₀] D :=
        { toFun := ret, map_add' := ret.map_add'
          map_smul' := fun c x => (ret.map_smul (algebraMap K₀ Aᵐᵒᵖ c) x).trans (hD_smul_eq c (ret x)) }
      have hsurj : Function.Surjective rkl := fun a => ⟨ψ a, hret a⟩
      have hfe := LinearMap.finrank_range_add_finrank_ker rkl
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hfe
      exact hfe
    have hker_no : ∀ (e' : A) (he' : IsPrimIdem e'), ¬ Module.Injective A (leftProj e') →
        IsEmpty {f : topR (K₀ := K₀) he' →ₗ[Aᵐᵒᵖ] ret.ker // f ≠ 0} := fun e' he' hni =>
      ⟨fun ⟨f, hf⟩ => (hno e' he' hni).false ⟨ret.ker.subtype.comp f, fun h0 => hf <|
        LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h0 x)⟩⟩
    haveI : Module.Projective Aᵐᵒᵖ ret.ker :=
      @ih ret.ker _ _ _ hker_inj (by omega) hker_no
    haveI : Module.Projective Aᵐᵒᵖ (D × ret.ker) := by
      obtain ⟨n1, p1, hp1⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ D
      obtain ⟨s1, hs1⟩ := Module.projective_lifting_property p1 LinearMap.id hp1
      obtain ⟨n2, p2, hp2⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ ret.ker
      obtain ⟨s2, hs2⟩ := Module.projective_lifting_property p2 LinearMap.id hp2
      let p : (Fin (n1 + n2) → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] (D × ret.ker) :=
        { toFun := fun w => (p1 (fun j => w (Fin.castAdd n2 j)), p2 (fun j => w (Fin.natAdd n1 j)))
          map_add' := fun _ _ => Prod.ext (map_add p1 _ _) (map_add p2 _ _)
          map_smul' := fun r _ => Prod.ext (map_smul p1 r _) (map_smul p2 r _) }
      let s : (D × ret.ker) →ₗ[Aᵐᵒᵖ] (Fin (n1 + n2) → Aᵐᵒᵖ) :=
        { toFun := fun ⟨x, y⟩ => Fin.addCases (s1 x) (s2 y)
          map_add' := fun _ _ => funext fun k => Fin.addCases
            (fun j => by simp [Fin.addCases_left]) (fun j => by simp [Fin.addCases_right]) k
          map_smul' := fun r _ => funext fun k => Fin.addCases
            (fun j => by simp [Fin.addCases_left]) (fun j => by simp [Fin.addCases_right]) k }
      refine Module.Projective.of_split s p (LinearMap.ext fun ⟨x, y⟩ => Prod.ext ?_ ?_)
      · change p1 (fun j => Fin.addCases (s1 x) (s2 y) (Fin.castAdd n2 j)) = x
        simp [Fin.addCases_left]; exact LinearMap.congr_fun hs1 x
      · change p2 (fun j => Fin.addCases (s1 x) (s2 y) (Fin.natAdd n1 j)) = y
        simp [Fin.addCases_right]; exact LinearMap.congr_fun hs2 y
    exact Module.Projective.of_equiv eI.symm

end Idem

section DomDimCore

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656

universe u

variable {A : Type u} [Ring A]

/-! ### Left dominant dimension coresolutions -/

/-- `HasLeftDomCoresol n M`: `M` starts an exact sequence `0 → M → E₀ → ⋯ → E_{n-1}` with each
    `E_j` a finite projective-injective left `A`-module. -/
def HasLeftDomCoresol : ℕ → (M : Type u) → [AddCommGroup M] → [Module A M] → Prop
  | 0, _, _, _ => True
  | n + 1, M, _, _ =>
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module A E)
      (_ : Module.Finite A E) (_ : Module.Projective A E) (_ : Module.Injective A E)
      (u : M →ₗ[A] E),
      Function.Injective u ∧ HasLeftDomCoresol n (E ⧸ u.range)

/-- `HasDomCoresol k M`: `M` starts an exact sequence `0 → M → E₀ → ⋯ → E_{k-1} → P` with
    `E_0, ..., E_{k-1}` finite projective-injective and `P` finite projective. -/
def HasDomCoresol : ℕ → (M : Type u) → [AddCommGroup M] → [Module A M] → Prop
  | 0, M, _, _ =>
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P)
      (_ : Module.Finite A P) (_ : Module.Projective A P) (u : M →ₗ[A] P),
      Function.Injective u
  | k + 1, M, _, _ =>
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module A E)
      (_ : Module.Finite A E) (_ : Module.Projective A E) (_ : Module.Injective A E)
      (u : M →ₗ[A] E),
      Function.Injective u ∧ HasDomCoresol k (E ⧸ u.range)

lemma hasDomCoresol_of_leftDomCoresol :
    ∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module A M],
      HasLeftDomCoresol (A := A) (k + 1) M → HasDomCoresol (A := A) k M := by
  intro k
  induction k with
  | zero =>
    intro M _ _ ⟨E, _, _, hEf, hEp, _, u, hu, _⟩
    exact ⟨E, inferInstance, inferInstance, hEf, hEp, u, hu⟩
  | succ k ih =>
    intro M _ _ ⟨E, _, _, hEf, hEp, hEi, u, hu, hrest⟩
    exact ⟨E, inferInstance, inferInstance, hEf, hEp, hEi, u, hu, ih (E ⧸ u.range) hrest⟩

lemma finite_prod_mod_gen {U V : Type u}
    [AddCommGroup U] [Module A U] [Module.Finite A U]
    [AddCommGroup V] [Module A V] [Module.Finite A V] :
    Module.Finite A (U × V) := by
  obtain ⟨nu, pu, hpu⟩ := Module.Finite.exists_fin' A U
  obtain ⟨nv, pv, hpv⟩ := Module.Finite.exists_fin' A V
  let q : (Fin (nu + nv) → A) →ₗ[A] (U × V) :=
    { toFun := fun w => (pu (fun i => w (Fin.castAdd nv i)), pv (fun j => w (Fin.natAdd nu j)))
      map_add' := fun _ _ => Prod.ext (map_add pu _ _) (map_add pv _ _)
      map_smul' := fun r _ => Prod.ext (map_smul pu r _) (map_smul pv r _) }
  refine Module.Finite.of_surjective q fun ⟨u, v⟩ => ?_
  obtain ⟨a, rfl⟩ := hpu u; obtain ⟨b, rfl⟩ := hpv v
  refine ⟨Fin.addCases a b, Prod.ext ?_ ?_⟩
  · change pu (fun i => Fin.addCases a b (Fin.castAdd nv i)) = pu a; simp [Fin.addCases_left]
  · change pv (fun j => Fin.addCases a b (Fin.natAdd nu j)) = pv b; simp [Fin.addCases_right]

lemma projective_prod_mod_gen {U V : Type u}
    [AddCommGroup U] [Module A U] [Module.Projective A U]
    [AddCommGroup V] [Module A V] [Module.Projective A V] :
    Module.Projective A (U × V) :=
  projective_prod_mod

lemma injective_prod_mod_gen {U V : Type u}
    [AddCommGroup U] [Module A U] [hU : Module.Injective A U]
    [AddCommGroup V] [Module A V] [hV : Module.Injective A V] :
    Module.Injective A (U × V) :=
  ⟨fun {X Y} _ _ _ _ f hf g => by
    obtain ⟨h1, hh1⟩ := hU.out f hf ((LinearMap.fst A U V).comp g)
    obtain ⟨h2, hh2⟩ := hV.out f hf ((LinearMap.snd A U V).comp g)
    exact ⟨h1.prod h2, fun x => Prod.ext (hh1 x) (hh2 x)⟩⟩

lemma hasDomCoresol_equiv :
    ∀ {k : ℕ} {M N : Type u}
      [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N],
      (M ≃ₗ[A] N) → HasDomCoresol (A := A) k M → HasDomCoresol (A := A) k N
  | 0, _, _, _, _, _, _, e, ⟨P, _, _, hPf, hPp, u, hu⟩ =>
    ⟨P, inferInstance, inferInstance, hPf, hPp, u.comp e.symm.toLinearMap, hu.comp e.symm.injective⟩
  | k + 1, _, _, _, _, _, _, e, ⟨E, _, _, hEf, hEp, hEi, u, hu, hrest⟩ =>
    let hrange : (u.comp e.symm.toLinearMap).range = u.range := by
      ext y; constructor
      · rintro ⟨n, rfl⟩; exact ⟨e.symm n, rfl⟩
      · rintro ⟨m, rfl⟩; exact ⟨e m, by change u (e.symm (e m)) = u m; rw [e.symm_apply_apply]⟩
    ⟨E, inferInstance, inferInstance, hEf, hEp, hEi, u.comp e.symm.toLinearMap,
      hu.comp e.symm.injective,
      hasDomCoresol_equiv (Submodule.quotEquivOfEq _ _ hrange.symm) hrest⟩

/-- Helper: every finite projective module embeds into a finite projective-injective module when
    `HasLeftDomCoresol 1 A`. -/
lemma embed_proj_inj_of_proj (hA1 : HasLeftDomCoresol (A := A) 1 A)
    {P : Type u} [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P] :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module A E)
      (_ : Module.Finite A E) (_ : Module.Projective A E) (_ : Module.Injective A E)
      (u : P →ₗ[A] E), Function.Injective u := by
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  have hs_inj : Function.Injective s := fun x y h => by
    have := congrArg p h
    exact (LinearMap.congr_fun hs x).symm.trans (this.trans (LinearMap.congr_fun hs y))
  obtain ⟨E₀, _, _, hE₀f, hE₀p, hE₀i, ι₀, hι₀, _⟩ := hA1
  let ιR : (Fin r → A) →ₗ[A] (Fin r → E₀) :=
    { toFun := fun v i => ι₀ (v i)
      map_add' := fun _ _ => funext fun i => map_add ι₀ _ _
      map_smul' := fun a _ => funext fun i => map_smul ι₀ a _ }
  have hιR : Function.Injective ιR := fun x y h => funext fun i => hι₀ (congrFun h i)
  haveI : Module.Finite A (Fin r → E₀) := by
    obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' A E₀
    refine Module.Finite.of_surjective
      ({ toFun := fun w i => q (fun j => w (finProdFinEquiv (i, j)))
         map_add' := fun _ _ => funext fun i => map_add q _ _
         map_smul' := fun a _ => funext fun i => map_smul q a _ } :
        (Fin (r * m) → A) →ₗ[A] (Fin r → E₀)) fun f => by
      choose g hg using fun i => hq (f i)
      refine ⟨fun k => g (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, funext fun i => ?_⟩
      change q (fun j => g (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = f i
      simp [hg]
  haveI : Module.Projective A (Fin r → E₀) := by
    obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' A E₀
    obtain ⟨t, ht⟩ := Module.projective_lifting_property q LinearMap.id hq
    let eF : (Fin (r * m) → A) ≃ₗ[A] (Fin r → Fin m → A) :=
      { toFun := fun w i j => w (finProdFinEquiv (i, j))
        invFun := fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
        left_inv := fun w => funext fun k => congrArg w (finProdFinEquiv.apply_symm_apply k)
        right_inv := fun w => funext fun i => funext fun j => by
          change w (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
            (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = w i j
          rw [finProdFinEquiv.symm_apply_apply]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    haveI : Module.Projective A (Fin r → Fin m → A) := Module.Projective.of_equiv eF
    let qR : (Fin r → Fin m → A) →ₗ[A] (Fin r → E₀) :=
      { toFun := fun w i => q (w i)
        map_add' := fun _ _ => funext fun i => map_add q _ _
        map_smul' := fun a _ => funext fun i => map_smul q a _ }
    let tR : (Fin r → E₀) →ₗ[A] (Fin r → Fin m → A) :=
      { toFun := fun f i => t (f i)
        map_add' := fun _ _ => funext fun i => map_add t _ _
        map_smul' := fun a _ => funext fun i => map_smul t a _ }
    exact Module.Projective.of_split tR qR (LinearMap.ext fun f => funext fun i =>
      LinearMap.congr_fun ht (f i))
  haveI : Module.Injective A (Fin r → E₀) :=
    @Module.Injective.pi A _ (Fin r) (fun _ => E₀) _ _ _ (fun _ => hE₀i)
  exact ⟨Fin r → E₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ιR.comp s, hιR.comp hs_inj⟩

/-- Horseshoe lemma for `HasDomCoresol`. -/
lemma hasDomCoresol_horseshoe (hA1 : HasLeftDomCoresol (A := A) 1 A) :
    ∀ (k : ℕ) {K L C : Type u}
      [AddCommGroup K] [Module A K]
      [AddCommGroup L] [Module A L]
      [AddCommGroup C] [Module A C]
      (f : K →ₗ[A] L) (g : L →ₗ[A] C),
      Function.Injective f → Function.Surjective g → f.range = g.ker →
      HasDomCoresol (A := A) k K → HasDomCoresol (A := A) k C →
      HasDomCoresol (A := A) k L := by
  intro k
  induction k with
  | zero =>
    intro K L C _ _ _ _ _ _ f g hf hg hex hK hC
    obtain ⟨PK, _, _, hPKf, hPKp, uK, huK⟩ := hK
    obtain ⟨PC, _, _, hPCf, hPCp, uC, huC⟩ := hC
    obtain ⟨EK, _, _, hEKf, hEKp, hEKi, vK, hvK⟩ := embed_proj_inj_of_proj hA1 (P := PK)
    obtain ⟨α, hα⟩ := hEKi.out f hf (vK.comp uK)
    let β : L →ₗ[A] PC := uC.comp g
    refine ⟨EK × PC, inferInstance, inferInstance, finite_prod_mod_gen, projective_prod_mod_gen,
      α.prod β, fun x y hxy => ?_⟩
    have hdiff_ker : x - y ∈ g.ker := by
      change g (x - y) = 0; apply huC
      rw [map_zero, map_sub, map_sub]
      have hsnd : uC (g x) = uC (g y) := congrArg Prod.snd hxy
      exact sub_eq_zero.mpr hsnd
    obtain ⟨z, hz⟩ : x - y ∈ f.range := hex.symm ▸ hdiff_ker
    have hαz : α (f z) = 0 := by
      rw [hz, map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
    rw [hα z] at hαz
    have hz0 : z = 0 := huK (hvK (hαz.trans (map_zero (vK.comp uK)).symm))
    exact sub_eq_zero.mp (by rw [← hz, hz0, map_zero])
  | succ k ih =>
    intro K L C _ _ _ _ _ _ f g hf hg hex hK hC
    obtain ⟨EK, _, _, hEKf, hEKp, hEKi, uK, huK, hK'⟩ := hK
    obtain ⟨EC, _, _, hECf, hECp, hECi, uC, huC, hC'⟩ := hC
    obtain ⟨α, hα⟩ := hEKi.out f hf uK
    let β : L →ₗ[A] EC := uC.comp g
    let uL : L →ₗ[A] (EK × EC) := α.prod β
    have huL : Function.Injective uL := fun x y hxy => by
      have hdiff_ker : x - y ∈ g.ker := by
        change g (x - y) = 0; apply huC
        rw [map_zero, map_sub, map_sub]
        have hsnd : uC (g x) = uC (g y) := congrArg Prod.snd hxy
        exact sub_eq_zero.mpr hsnd
      obtain ⟨z, hz⟩ : x - y ∈ f.range := hex.symm ▸ hdiff_ker
      have hαz : α (f z) = 0 := by rw [hz, map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
      rw [hα z] at hαz
      have hz0 : z = 0 := huK (hαz.trans (map_zero uK).symm)
      exact sub_eq_zero.mp (by rw [← hz, hz0, map_zero])
    let f' : (EK ⧸ uK.range) →ₗ[A] ((EK × EC) ⧸ uL.range) :=
      Submodule.liftQ uK.range (uL.range.mkQ.comp (LinearMap.inl A EK EC)) (by
        rintro _ ⟨z, rfl⟩
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨f z, Prod.ext (hα z) ?_⟩
        change uC (g (f z)) = 0
        have hgf : g (f z) = 0 := by
          have : f z ∈ g.ker := hex ▸ ⟨z, rfl⟩
          exact this
        rw [hgf, map_zero])
    let g' : ((EK × EC) ⧸ uL.range) →ₗ[A] (EC ⧸ uC.range) :=
      Submodule.liftQ uL.range (uC.range.mkQ.comp (LinearMap.snd A EK EC)) (by
        rintro _ ⟨l, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨g l, rfl⟩)
    have hf' : Function.Injective f' := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨l, hl⟩ : (x, (0 : EC)) ∈ uL.range := (Submodule.Quotient.mk_eq_zero _).mp hq
      have hgl : g l = 0 := huC ((congrArg Prod.snd hl).trans (map_zero uC).symm)
      obtain ⟨z, rfl⟩ : l ∈ f.range := hex.symm ▸ hgl
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, ?_⟩
      exact (hα z).symm.trans (congrArg Prod.fst hl)
    have hg' : Function.Surjective g' := fun q => by
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
      exact ⟨uL.range.mkQ (0, y), rfl⟩
    have hex' : f'.range = g'.ker := by
      ext q; constructor
      · rintro ⟨qK, rfl⟩
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ qK
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨0, (map_zero uC)⟩
      · intro hq
        obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.mkQ_surjective _ q
        obtain ⟨c, hc⟩ : y ∈ uC.range := (Submodule.Quotient.mk_eq_zero _).mp hq
        obtain ⟨l, rfl⟩ := hg c
        refine ⟨uK.range.mkQ (x - α l), ?_⟩
        change uL.range.mkQ (x - α l, 0) = uL.range.mkQ (x, y)
        have hsub : (x - α l, (0 : EC)) - (x, y) = -uL l :=
          Prod.ext (by change (x - α l) - x = -α l; abel)
                   (by change (0 : EC) - y = -uC (g l); rw [hc]; abel)
        exact sub_eq_zero.mp (by rw [← map_sub, hsub, map_neg, neg_eq_zero]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨l, rfl⟩)
    exact ⟨EK × EC, inferInstance, inferInstance, finite_prod_mod_gen, projective_prod_mod_gen,
      injective_prod_mod_gen, uL, huL, ih f' g' hf' hg' hex' hK' hC'⟩

/-- `HasLeftDomCoresol` for a finite free module (direct statement using `hasDomCoresol_horseshoe`). -/
lemma hasDomCoresol_fin_free (hA1 : HasLeftDomCoresol (A := A) 1 A) :
    ∀ (k r : ℕ), HasLeftDomCoresol (A := A) (k + 1) A → HasDomCoresol (A := A) k (Fin r → A) := by
  intro k r
  induction r generalizing k with
  | zero =>
    intro _
    have hsub : Subsingleton (Fin 0 → A) := inferInstance
    cases k with
    | zero =>
      exact ⟨Fin 0 → A, inferInstance, inferInstance, inferInstance, inferInstance, LinearMap.id,
        fun _ _ h => h⟩
    | succ k' =>
      obtain ⟨E, _, _, hEf, hEp, hEi, _, _, _⟩ := hA1
      exact ⟨Fin 0 → A, inferInstance, inferInstance, inferInstance, inferInstance,
        ⟨fun {X Y} _ _ _ _ _ _ g => ⟨0, fun x => Subsingleton.elim _ _⟩⟩, LinearMap.id, fun _ _ h => h,
        by
          have : Subsingleton ((Fin 0 → A) ⧸ (LinearMap.id : (Fin 0 → A) →ₗ[A] (Fin 0 → A)).range) :=
            ⟨fun a b => by
              obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
              obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
              exact congrArg _ (Subsingleton.elim x y)⟩
          have hsub0 : ∀ (j : ℕ) (X : Type u) [AddCommGroup X] [Module A X] [Subsingleton X],
              HasDomCoresol (A := A) j X := by
            intro j; induction j with
            | zero => intro X _ _ _; exact ⟨Fin 0 → A, inferInstance, inferInstance, inferInstance, inferInstance, 0,
                fun _ _ _ => Subsingleton.elim _ _⟩
            | succ j' ihj =>
              intro X _ _ _
              refine ⟨Fin 0 → A, inferInstance, inferInstance, inferInstance, inferInstance,
                ⟨fun {U V} _ _ _ _ _ _ g => ⟨0, fun x => Subsingleton.elim _ _⟩⟩, 0,
                fun _ _ _ => Subsingleton.elim _ _, ?_⟩
              haveI : Subsingleton ((Fin 0 → A) ⧸ (0 : X →ₗ[A] (Fin 0 → A)).range) :=
                ⟨fun a b => by
                  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
                  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
                  exact congrArg _ (Subsingleton.elim x y)⟩
              exact ihj _
          exact hsub0 k' _⟩
  | succ r ih =>
    intro hA
    let e : (Fin (r + 1) → A) ≃ₗ[A] (A × (Fin r → A)) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => Fin.cons_self_tail v
        right_inv := fun ⟨a, f⟩ => Prod.ext rfl rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hK : HasDomCoresol (A := A) k A := hasDomCoresol_of_leftDomCoresol k A hA
    have hC : HasDomCoresol (A := A) k (Fin r → A) := ih k hA
    have hprod : HasDomCoresol (A := A) k (A × (Fin r → A)) :=
      hasDomCoresol_horseshoe hA1 k (LinearMap.inl A A (Fin r → A)) (LinearMap.snd A A (Fin r → A))
        (fun _ _ h => congrArg Prod.fst h) Prod.snd_surjective
        (by ext ⟨a, b⟩; exact ⟨by rintro ⟨a', h⟩; exact (congrArg Prod.snd h).symm,
          fun hb => ⟨a, Prod.ext rfl hb.symm⟩⟩)
        hK hC
    exact hasDomCoresol_equiv e.symm hprod

/-- Direct proof: if `HasLeftDomCoresol (k + 1) A` and `M` has an exact free coresolution of
    length `k + 1`, then `HasDomCoresol k M`. -/
def HasFreeCoresol : ℕ → (M : Type u) → [AddCommGroup M] → [Module A M] → Prop
  | 0, M, _, _ => ∃ (r : ℕ) (u : M →ₗ[A] (Fin r → A)), Function.Injective u
  | k + 1, M, _, _ =>
    ∃ (r : ℕ) (u : M →ₗ[A] (Fin r → A)),
      Function.Injective u ∧ HasFreeCoresol k ((Fin r → A) ⧸ u.range)

lemma hasDomCoresol_of_hasFreeCoresol (hA1 : HasLeftDomCoresol (A := A) 1 A) :
    ∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module A M],
      HasLeftDomCoresol (A := A) (k + 1) A →
      HasFreeCoresol (A := A) k M →
      HasDomCoresol (A := A) k M := by
  intro k
  induction k with
  | zero =>
    intro M _ _ _ ⟨r, u, hu⟩
    exact ⟨Fin r → A, inferInstance, inferInstance, inferInstance, inferInstance, u, hu⟩
  | succ k ih =>
    intro M _ _ hA ⟨r, u, hu, hrest⟩
    have hA_prev : HasLeftDomCoresol (A := A) (k + 1) A := by
      -- Drop the last term from `HasLeftDomCoresol (k + 2) A`.
      have hdrop : ∀ (m : ℕ) (X : Type u) [AddCommGroup X] [Module A X],
          HasLeftDomCoresol (A := A) (m + 1) X → HasLeftDomCoresol (A := A) m X := by
        intro m; induction m with
        | zero => intros; trivial
        | succ m' ihm =>
          intro X _ _ ⟨E, _, _, hEf, hEp, hEi, v, hv, hr⟩
          exact ⟨E, inferInstance, inferInstance, hEf, hEp, hEi, v, hv, ihm _ hr⟩
      exact hdrop (k + 1) A hA
    have hK : HasDomCoresol (A := A) k ((Fin r → A) ⧸ u.range) := ih _ hA_prev hrest
    have hFr : HasDomCoresol (A := A) (k + 1) (Fin r → A) := hasDomCoresol_fin_free hA1 (k + 1) r hA
    obtain ⟨E, _, _, hEf, hEp, hEi, v, hv, hC⟩ := hFr
    let f : ((Fin r → A) ⧸ u.range) →ₗ[A] (E ⧸ (v.comp u).range) :=
      Submodule.liftQ u.range ((v.comp u).range.mkQ.comp v) (by
        rintro _ ⟨m, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩)
    let g : (E ⧸ (v.comp u).range) →ₗ[A] (E ⧸ v.range) :=
      Submodule.liftQ (v.comp u).range v.range.mkQ (by
        rintro _ ⟨m, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u m, rfl⟩)
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨m, hm⟩ : v w ∈ (v.comp u).range := (Submodule.Quotient.mk_eq_zero _).mp hq
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, hv hm⟩
    have hg : Function.Surjective g := fun q => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      exact ⟨(v.comp u).range.mkQ x, rfl⟩
    have hex : f.range = g.ker := by
      ext q; constructor
      · rintro ⟨qK, rfl⟩
        obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ qK
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩
      · intro hq
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        obtain ⟨w, rfl⟩ : x ∈ v.range := (Submodule.Quotient.mk_eq_zero _).mp hq
        exact ⟨u.range.mkQ w, rfl⟩
    exact ⟨E, inferInstance, inferInstance, hEf, hEp, hEi, v.comp u, hv.comp hu,
      hasDomCoresol_horseshoe hA1 k f g hf hg hex hK hC⟩

/-- Cancellation of an injective summand from `HasDomCoresol`: if `M × I'` has `HasDomCoresol k`
    and `I'` is injective, then `M` has `HasDomCoresol k`. -/
lemma hasDomCoresol_of_prod_inj :
    ∀ (k : ℕ) (M I' : Type u) [AddCommGroup M] [Module A M]
      [AddCommGroup I'] [Module A I'] [Module.Injective A I'],
      HasDomCoresol (A := A) k (M × I') → HasDomCoresol (A := A) k M := by
  intro k
  induction k with
  | zero =>
    intro M I' _ _ _ _ _ ⟨P, _, _, hPf, hPp, u, hu⟩
    exact ⟨P, inferInstance, inferInstance, hPf, hPp, u.comp (LinearMap.inl A M I'),
      hu.comp (fun _ _ h => congrArg Prod.fst h)⟩
  | succ k ih =>
    intro M I' _ _ _ _ hI' ⟨E, _, _, hEf, hEp, hEi, u, hu, hrest⟩
    let uI : I' →ₗ[A] E := u.comp (LinearMap.inr A M I')
    have huI : Function.Injective uI := hu.comp (fun _ _ h => congrArg Prod.snd h)
    obtain ⟨ret, hret'⟩ := hI'.out uI huI LinearMap.id
    have hret : ∀ x, ret (uI x) = x := hret'
    let E' := ret.ker
    let eE : E ≃ₗ[A] (I' × E') :=
      { toFun := fun x => (ret x, ⟨x - uI (ret x), by
          change ret (x - uI (ret x)) = 0; rw [map_sub, hret (ret x), sub_self]⟩)
        invFun := fun p => uI p.1 + p.2.1
        left_inv := fun x => add_sub_cancel _ _
        right_inv := fun ⟨a, ⟨z, hz⟩⟩ => by
          have h1 : ret (uI a + z) = a := by rw [map_add, hret a, show ret z = 0 from hz, add_zero]
          exact Prod.ext h1 (Subtype.ext (by change (uI a + z) - uI (ret (uI a + z)) = z; rw [h1]; abel))
        map_add' := fun x y => Prod.ext (map_add ret x y) (Subtype.ext (by
          change (x + y) - uI (ret (x + y)) = (x - uI (ret x)) + (y - uI (ret y))
          rw [map_add, map_add]; abel))
        map_smul' := fun r x => Prod.ext (map_smul ret r x) (Subtype.ext (by
          change r • x - uI (ret (r • x)) = r • (x - uI (ret x))
          rw [map_smul, map_smul, smul_sub])) }
    haveI : Module.Finite A E' := Module.Finite.of_surjective
      ((LinearMap.snd A I' E').comp eE.toLinearMap) (Prod.snd_surjective.comp eE.surjective)
    haveI : Module.Projective A E' :=
      Module.Projective.of_split
        (eE.symm.toLinearMap.comp (LinearMap.inr A I' E'))
        ((LinearMap.snd A I' E').comp eE.toLinearMap)
        (LinearMap.ext fun z => congrArg Prod.snd (eE.apply_symm_apply (0, z)))
    haveI : Module.Injective A E' := ⟨fun {X Y} _ _ _ _ f hf g => by
      obtain ⟨h, hh⟩ := hEi.out f hf ((eE.symm.toLinearMap.comp (LinearMap.inr A I' E')).comp g)
      refine ⟨((LinearMap.snd A I' E').comp eE.toLinearMap).comp h, fun x => ?_⟩
      change (eE (h (f x))).2 = g x; rw [hh x]
      exact congrArg Prod.snd (eE.apply_symm_apply (0, g x))⟩
    let uM : M →ₗ[A] E' := ((LinearMap.snd A I' E').comp eE.toLinearMap).comp (u.comp (LinearMap.inl A M I'))
    have huM : Function.Injective uM := fun m1 m2 h => by
      have h1 : (eE (u (m1 - m2, 0))).2 = 0 := by
        change uM (m1 - m2) = 0; rw [map_sub]; exact sub_eq_zero.mpr h
      have h2 : u (m1 - m2, 0) = uI (ret (u (m1 - m2, 0))) :=
        sub_eq_zero.mp (congrArg Subtype.val h1)
      exact sub_eq_zero.mp (congrArg Prod.fst (hu h2))
    let eQ : (E ⧸ u.range) ≃ₗ[A] (E' ⧸ uM.range) :=
      let pr : E →ₗ[A] (E' ⧸ uM.range) := uM.range.mkQ.comp ((LinearMap.snd A I' E').comp eE.toLinearMap)
      have hsurj : Function.Surjective pr := (Submodule.mkQ_surjective _).comp (Prod.snd_surjective.comp eE.surjective)
      have hker : pr.ker = u.range := by
        ext x; constructor
        · intro hx
          obtain ⟨m, hm⟩ : (eE x).2 ∈ uM.range := (Submodule.Quotient.mk_eq_zero _).mp hx
          refine ⟨(m, ret (x - u (m, 0))), ?_⟩
          have hpair : u (m, ret (x - u (m, 0))) = u (m, 0) + uI (ret (x - u (m, 0))) := by
            change u (m, ret (x - u (m, 0))) = u (m, 0) + u (0, ret (x - u (m, 0)))
            rw [← map_add]; congr 1; exact Prod.ext (add_zero m).symm (zero_add _).symm
          rw [hpair]
          have hsub : x - u (m, 0) = uI (ret (x - u (m, 0))) := by
            apply sub_eq_zero.mp
            have h2 : (eE (x - u (m, 0))).2.1 = 0 := by
              rw [map_sub]
              change (eE x).2.1 - (uM m).1 = 0; rw [congrArg Subtype.val hm, sub_self]
            exact h2
          rw [← hsub]; abel
        · rintro ⟨⟨m, a⟩, rfl⟩
          refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, ?_⟩
          have : (eE (u (m, a))).2 = (eE (u (m, 0))).2 + (eE (uI a)).2 := by
            have hsp : ((m : M), a) = (m, 0) + (0, a) := Prod.ext (add_zero m).symm (zero_add a).symm
            rw [hsp, map_add, map_add]; rfl
          have h0 : (eE (uI a)).2 = 0 := Subtype.ext (by
            change uI a - uI (ret (uI a)) = 0; rw [hret a, sub_self])
          have hgoal : uM m = (eE (u (m, 0))).2 := rfl
          exact hgoal.trans (this.trans (by rw [h0, add_zero])).symm
      (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective pr hsurj)
    exact ⟨E', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, uM, huM,
      hasDomCoresol_equiv eQ hrest⟩

/-- If `HasDomCoresol k M` and `IsCosyzygy k M Q`, then `Q` embeds into a finite projective
    module (hence into a finite free module). -/
lemma embed_proj_of_hasDomCoresol_cosyzygy :
    ∀ (k : ℕ) (M Q : ModuleCat.{u} A),
      HasDomCoresol (A := A) k M →
      IsCosyzygy k M Q →
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P)
        (_ : Module.Finite A P) (_ : Module.Projective A P) (u : Q →ₗ[A] P),
        Function.Injective u := by
  intro k
  induction k with
  | zero =>
    intro M Q hM hQ
    obtain ⟨e⟩ := hQ
    obtain ⟨P, _, _, hPf, hPp, u, hu⟩ := hM
    exact ⟨P, inferInstance, inferInstance, hPf, hPp, u.comp e.inv.hom,
      hu.comp ((ModuleCat.mono_iff_injective e.inv).mp inferInstance)⟩
  | succ k ih =>
    intro M Q hM hQ
    obtain ⟨I, N, f, g, hfg, hIf, hIi, hSES, hess, hrest⟩ := hQ
    obtain ⟨E, _, _, hEf, hEp, hEi, u, hu, hM'⟩ := hM
    have hI_inj : Module.Injective A I := ⟨fun {X Y} _ _ _ _ a ha b => by
      haveI : Mono (ModuleCat.ofHom a) := (ModuleCat.mono_iff_injective _).mpr ha
      obtain ⟨h, hh⟩ := hIi.factors (ModuleCat.ofHom b) (ModuleCat.ofHom a)
      exact ⟨h.hom, fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) x⟩⟩
    have hf_inj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hSES.mono_f
    have hg_surj : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).mp hSES.epi_g
    have hfg_ker : f.hom.range = g.hom.ker := SetLike.ext fun y =>
      (ShortComplex.moduleCat_exact_iff _).mp hSES.exact y |> fun h =>
        ⟨fun ⟨x, hx⟩ => by rw [← hx]; exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfg) x, h⟩
    obtain ⟨ψ, hψ⟩ := hEi.out f.hom hf_inj u
    have hψ_inj : Function.Injective ψ := by
      have hm : Mono (f ≫ ModuleCat.ofHom ψ) := (ModuleCat.mono_iff_injective _).mpr (by
        intro x y h; exact hu ((hψ x).symm.trans (h.trans (hψ y))))
      exact (ModuleCat.mono_iff_injective _).mp (hess (ModuleCat.of A E) (ModuleCat.ofHom ψ) hm)
    obtain ⟨ret, hret'⟩ := hI_inj.out ψ hψ_inj LinearMap.id
    have hret : ∀ x, ret (ψ x) = x := hret'
    let I' := ret.ker
    let eE : E ≃ₗ[A] (I × I') :=
      { toFun := fun x => (ret x, ⟨x - ψ (ret x), by
          change ret (x - ψ (ret x)) = 0; rw [map_sub, hret (ret x), sub_self]⟩)
        invFun := fun p => ψ p.1 + p.2.1
        left_inv := fun x => add_sub_cancel _ _
        right_inv := fun ⟨a, ⟨z, hz⟩⟩ => by
          have h1 : ret (ψ a + z) = a := by rw [map_add, hret a, show ret z = 0 from hz, add_zero]
          exact Prod.ext h1 (Subtype.ext (by change (ψ a + z) - ψ (ret (ψ a + z)) = z; rw [h1]; abel))
        map_add' := fun x y => Prod.ext (map_add ret x y) (Subtype.ext (by
          change (x + y) - ψ (ret (x + y)) = (x - ψ (ret x)) + (y - ψ (ret y))
          rw [map_add, map_add]; abel))
        map_smul' := fun r x => Prod.ext (map_smul ret r x) (Subtype.ext (by
          change r • x - ψ (ret (r • x)) = r • (x - ψ (ret x))
          rw [map_smul, map_smul, smul_sub])) }
    haveI : Module.Injective A I' := ⟨fun {X Y} _ _ _ _ a ha b => by
      obtain ⟨h, hh⟩ := hEi.out a ha ((eE.symm.toLinearMap.comp (LinearMap.inr A I I')).comp b)
      refine ⟨((LinearMap.snd A I I').comp eE.toLinearMap).comp h, fun x => ?_⟩
      change (eE (h (a x))).2 = b x; rw [hh x]
      exact congrArg Prod.snd (eE.apply_symm_apply (0, b x))⟩
    -- `(E ⧸ u.range) ≃ₗ[A] (N × I')`
    let pr : E →ₗ[A] (N × I') := (g.hom.prodMap LinearMap.id).comp eE.toLinearMap
    have hpr_surj : Function.Surjective pr := (hg_surj.prodMap Function.bijective_id.2).comp eE.surjective
    have hpr_ker : pr.ker = u.range := by
      ext x; constructor
      · intro hx
        have h1 : g.hom (eE x).1 = 0 := congrArg Prod.fst hx
        have h2 : (eE x).2 = 0 := congrArg Prod.snd hx
        obtain ⟨m, hm⟩ : (eE x).1 ∈ f.hom.range := hfg_ker.symm ▸ h1
        refine ⟨m, ?_⟩
        rw [← hψ m, ← eE.symm_apply_apply x]
        change ψ (f.hom m) = ψ (eE x).1 + (eE x).2.1
        rw [hm, h2]; exact (add_zero _).symm
      · rintro ⟨m, rfl⟩
        have h1 : eE (u m) = (f.hom m, 0) := by
          rw [← hψ m]
          exact Prod.ext (hret (f.hom m)) (Subtype.ext (by
            change ψ (f.hom m) - ψ (ret (ψ (f.hom m))) = 0; rw [hret (f.hom m), sub_self]))
        change (g.hom (eE (u m)).1, (eE (u m)).2) = 0
        rw [h1]
        exact Prod.ext (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfg) m) rfl
    let eQ : (E ⧸ u.range) ≃ₗ[A] (N × I') :=
      (Submodule.quotEquivOfEq _ _ hpr_ker.symm).trans (LinearMap.quotKerEquivOfSurjective pr hpr_surj)
    have hN : HasDomCoresol (A := A) k N :=
      hasDomCoresol_of_prod_inj k N I' (hasDomCoresol_equiv eQ hM')
    exact ih N Q hN hrest

/-- Easy direction of Cruz–Marczinzik Theorem 2.1: if `HasLeftDomCoresol n A` (`n ≥ 1`),
    `M` is `n`-torsionfree, and `IsCosyzygy (n - 1) M Q`, then `IsNTorsionfree 1 Q`. -/
theorem isNTorsionfree_one_of_domdim [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]
    {n : ℕ} (hn : 0 < n) (hA : HasLeftDomCoresol (A := A) n A)
    {M Q : ModuleCat.{u} A} (hM : IsNTorsionfree n M) (hQ : IsCosyzygy (n - 1) M Q) :
    IsNTorsionfree 1 Q := by
  have hFree : HasFreeCoresol (A := A) (n - 1) M := by
    have hbuild : ∀ (k : ℕ) (X : Type u) [AddCommGroup X] [Module A X]
        (F : Fin (k + 1) → ℕ)
        (ι : X →ₗ[A] (Fin (F ⟨0, by omega⟩) → A))
        (d : ∀ j : Fin k, (Fin (F ⟨j.1, by omega⟩) → A) →ₗ[A] (Fin (F ⟨j.1 + 1, by omega⟩) → A)),
        Function.Injective ι →
        (∀ (h1 : 0 < k), Function.Exact ι (d ⟨0, h1⟩)) →
        (∀ (j : ℕ) (hj : j + 1 < k), Function.Exact (d ⟨j, by omega⟩) (d ⟨j + 1, hj⟩)) →
        HasFreeCoresol (A := A) k X := by
      intro k; induction k with
      | zero => intro X _ _ F ι _ hι _ _; exact ⟨F ⟨0, by omega⟩, ι, hι⟩
      | succ k ih =>
        intro X _ _ F ι d hι hex0 hex
        let u' : ((Fin (F 0) → A) ⧸ ι.range) →ₗ[A] (Fin (F 1) → A) :=
          Submodule.liftQ ι.range (d ⟨0, Nat.zero_lt_succ k⟩) (by
            rintro _ ⟨m, rfl⟩; exact (hex0 (Nat.zero_lt_succ k)).apply_apply_eq_zero m)
        have hu' : Function.Injective u' := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
          exact (Submodule.Quotient.mk_eq_zero _).mpr ((hex0 (by omega) v).mp hq)
        refine ⟨F ⟨0, by omega⟩, ι, hι, ih _ (fun i => F ⟨i.1 + 1, by omega⟩) u'
          (fun j => d ⟨j.1 + 1, by omega⟩) hu' ?_ ?_⟩
        · intro h1 v
          constructor
          · intro hv
            obtain ⟨w, hw⟩ := (hex 0 (by omega) v).mp hv
            exact ⟨ι.range.mkQ w, hw⟩
          · rintro ⟨q, rfl⟩
            obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q
            exact (hex 0 (by omega)).apply_apply_eq_zero w
        · intro j hj; exact hex (j + 1) (by omega)
    obtain ⟨F, ι, d, hι, hex0, hex⟩ := isNTorsionfree_exists_free_coresol n hn M hM
    exact hbuild (n - 1) M (fun i => F ⟨i.1, by omega⟩) ι
      (fun j => d ⟨j.1, by omega⟩) hι
      (fun h1 => hex0 (by omega))
      (fun j hj => hex j (by omega))
  have hA1 : HasLeftDomCoresol (A := A) 1 A := by
    have hdrop : ∀ (m : ℕ), HasLeftDomCoresol (A := A) (m + 1) A → HasLeftDomCoresol (A := A) 1 A := by
      intro m; induction m with
      | zero => exact id
      | succ m ih =>
        intro ⟨E, _, _, hEf, hEp, hEi, v, hv, hr⟩
        exact ih ⟨E, inferInstance, inferInstance, hEf, hEp, hEi, v, hv, by
          have : ∀ j (X : Type u) [AddCommGroup X] [Module A X],
              HasLeftDomCoresol (A := A) (j + 1) X → HasLeftDomCoresol (A := A) j X := by
            intro j; induction j with
            | zero => intros; trivial
            | succ j' ihj =>
              intro X _ _ ⟨E', _, _, hE'f, hE'p, hE'i, w, hw, hr'⟩
              exact ⟨E', inferInstance, inferInstance, hE'f, hE'p, hE'i, w, hw, ihj _ hr'⟩
          exact this m _ hr⟩
    exact hdrop (n - 1) (by rwa [show n - 1 + 1 = n by omega])
  have hDom : HasDomCoresol (A := A) (n - 1) M :=
    hasDomCoresol_of_hasFreeCoresol hA1 (n - 1) M (by rwa [show n - 1 + 1 = n by omega]) hFree
  obtain ⟨P, _, _, hPf, hPp, u, hu⟩ := embed_proj_of_hasDomCoresol_cosyzygy (n - 1) M Q hDom hQ
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  have hs_inj : Function.Injective s := fun x y h =>
    (LinearMap.congr_fun hs x).symm.trans ((congrArg p h).trans (LinearMap.congr_fun hs y))
  haveI : Module.Finite A Q := Module.Finite.of_injective (s.comp u) (hs_inj.comp hu)
  exact isNTorsionfree_one_of_embed_free Q (s.comp u) (hs_inj.comp hu)

end DomDimCore

section DomDimRight

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656

universe u

variable {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A]

/-! ### Right dominant dimension and `Ext` helpers -/

/-- `HasRightDomCoresol n M`: `M` starts an exact sequence `0 → M → J₀ → ⋯ → J_{n-1}` of finite
    projective-injective right `A`-modules. -/
def HasRightDomCoresol : ℕ → (M : Type u) → [AddCommGroup M] → [Module Aᵐᵒᵖ M] → Prop
  | 0, _, _, _ => True
  | n + 1, M, _, _ =>
    ∃ (J : Type u) (_ : AddCommGroup J) (_ : Module Aᵐᵒᵖ J)
      (_ : Module.Finite Aᵐᵒᵖ J) (_ : Module.Projective Aᵐᵒᵖ J) (_ : Module.Injective Aᵐᵒᵖ J)
      (u : M →ₗ[Aᵐᵒᵖ] J),
      Function.Injective u ∧ HasRightDomCoresol n (J ⧸ u.range)

lemma module_injective_of_cat {R : Type u} [Ring R] (I : ModuleCat.{u} R) [hI : Injective I] :
    Module.Injective R I :=
  ⟨fun {X Y} _ _ _ _ f hf g => by
    haveI : Mono (ModuleCat.ofHom f) := (ModuleCat.mono_iff_injective _).mpr hf
    obtain ⟨h, hh⟩ := hI.factors (ModuleCat.ofHom g) (ModuleCat.ofHom f)
    exact ⟨h.hom, fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) x⟩⟩

lemma module_projective_of_cat {R : Type u} [Ring R] (P : ModuleCat.{u} R)
    [Module.Finite R P] [hP : Projective P] : Module.Projective R P := by
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' R P
  haveI : Epi (ModuleCat.ofHom p) := (ModuleCat.epi_iff_surjective _).mpr hp
  obtain ⟨s, hs⟩ := hP.factors (𝟙 P) (ModuleCat.ofHom p)
  exact Module.Projective.of_split s.hom p (congrArg ModuleCat.Hom.hom hs)

lemma cat_injective_of_module {R : Type u} [Ring R] (I : Type u) [AddCommGroup I] [Module R I]
    [hI : Module.Injective R I] : Injective (ModuleCat.of R I) :=
  ⟨fun {X Y} g f hf => by
    obtain ⟨h, hh⟩ := hI.out f.hom ((ModuleCat.mono_iff_injective f).mp hf) g.hom
    exact ⟨ModuleCat.ofHom h, ModuleCat.hom_ext (LinearMap.ext hh)⟩⟩

lemma ext_subsingleton_of_iso_right {R : Type u} [Ring R] {X Y Y' : ModuleCat.{u} R}
    (e : Y ≅ Y') {n : ℕ} (h : Subsingleton (Abelian.Ext.{u} X Y n)) :
    Subsingleton (Abelian.Ext.{u} X Y' n) := by
  refine ⟨fun a b => ?_⟩
  have h1 : a.comp (Abelian.Ext.mk₀ e.inv) (add_zero n) =
      b.comp (Abelian.Ext.mk₀ e.inv) (add_zero n) := @Subsingleton.elim _ h _ _
  have h2 := congrArg (fun t => t.comp (Abelian.Ext.mk₀ e.hom) (add_zero n)) h1
  simpa [Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀] using h2

lemma ext_subsingleton_of_inj_right {R : Type u} [Ring R] {X I : ModuleCat.{u} R}
    [Injective I] {n : ℕ} (hn : 1 ≤ n) : Subsingleton (Abelian.Ext.{u} X I n) := by
  cases n with
  | zero => omega
  | succ k => exact Abelian.Ext.subsingleton_of_injective X I k

lemma ext_subsingleton_shift_inj_right {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Injective S.X₂]
    (X : ModuleCat.{u} R) {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (Abelian.Ext.{u} X S.X₁ (n + 1)) ↔ Subsingleton (Abelian.Ext.{u} X S.X₃ n) := by
  constructor
  · intro h1
    refine ⟨fun a b => ?_⟩
    suffices a - b = 0 from sub_eq_zero.mp this
    have hcomp : (a - b).comp hS.extClass (show n + 1 = n + 1 from rfl) = 0 :=
      @Subsingleton.elim _ h1 _ _
    obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ X hS (a - b) rfl hcomp
    have hx2z : x2 = 0 := @Subsingleton.elim _ (ext_subsingleton_of_inj_right hn) _ _
    rw [hx2z, Abelian.Ext.zero_comp] at hx2
    exact hx2.symm
  · intro h3
    refine ⟨fun a b => ?_⟩
    suffices a - b = 0 from sub_eq_zero.mp this
    have hcomp : (a - b).comp (Abelian.Ext.mk₀ S.f) (add_zero (n + 1)) = 0 :=
      @Subsingleton.elim _ (ext_subsingleton_of_inj_right (by omega : 1 ≤ n + 1)) _ _
    obtain ⟨x3, hx3⟩ := Abelian.Ext.covariant_sequence_exact₁ X hS (a - b) hcomp rfl
    have hx3z : x3 = 0 := @Subsingleton.elim _ h3 _ _
    rw [hx3z, Abelian.Ext.zero_comp] at hx3
    exact hx3.symm

lemma ext_subsingleton_shift_inj_one {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Injective S.X₂]
    (X : ModuleCat.{u} R) :
    Subsingleton (Abelian.Ext.{u} X S.X₁ 1) ↔
      ∀ f : X ⟶ S.X₃, ∃ g : X ⟶ S.X₂, g ≫ S.g = f := by
  constructor
  · intro h1 f
    have hcomp : (Abelian.Ext.mk₀ f).comp hS.extClass (zero_add 1) = 0 :=
      @Subsingleton.elim _ h1 _ _
    obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ X hS (Abelian.Ext.mk₀ f) (zero_add 1) hcomp
    refine ⟨Abelian.Ext.homEquiv₀ x2, ?_⟩
    apply Abelian.Ext.homEquiv₀.symm.injective
    have hx : (Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ x2)).comp (Abelian.Ext.mk₀ S.g) (zero_add 0) =
        Abelian.Ext.mk₀ f := by
      rw [Abelian.Ext.mk₀_homEquiv₀_apply]; exact hx2
    rw [Abelian.Ext.mk₀_comp_mk₀] at hx
    exact hx
  · intro hsurj
    refine ⟨fun a b => ?_⟩
    suffices a - b = 0 from sub_eq_zero.mp this
    have hcomp : (a - b).comp (Abelian.Ext.mk₀ S.f) (add_zero 1) = 0 :=
      @Subsingleton.elim _ (ext_subsingleton_of_inj_right (le_refl 1)) _ _
    obtain ⟨x3, hx3⟩ := Abelian.Ext.covariant_sequence_exact₁ X hS (a - b) hcomp (zero_add 1)
    obtain ⟨g, hg⟩ := hsurj (Abelian.Ext.homEquiv₀ x3)
    have hx3' : x3 = (Abelian.Ext.mk₀ g).comp (Abelian.Ext.mk₀ S.g) (zero_add 0) := by
      rw [Abelian.Ext.mk₀_comp_mk₀, hg]
      exact (Abelian.Ext.mk₀_homEquiv₀_apply x3).symm
    rw [hx3', Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
        hS.comp_extClass, Abelian.Ext.comp_zero] at hx3
    exact hx3.symm

lemma ext0_subsingleton_iff {R : Type u} [Ring R] (X Y : ModuleCat.{u} R) :
    Subsingleton (Abelian.Ext.{u} X Y 0) ↔ Subsingleton (X →ₗ[R] Y) := by
  constructor
  · intro h
    refine ⟨fun f g => ?_⟩
    have := @Subsingleton.elim _ h (Abelian.Ext.mk₀ (ModuleCat.ofHom f)) (Abelian.Ext.mk₀ (ModuleCat.ofHom g))
    exact congrArg ModuleCat.Hom.hom (Abelian.Ext.homEquiv₀.symm.injective this)
  · intro h
    refine ⟨fun a b => ?_⟩
    apply Abelian.Ext.homEquiv₀.injective
    apply ModuleCat.hom_ext
    exact @Subsingleton.elim _ h _ _

/-! ### Consequence of `IsNTorsionfree n M` (`n ≥ 2`): biduality and `Ext^i(M*, A) = 0` -/

/-- If `M` is `n`-torsionfree (`n ≥ 2`) over a finite-dimensional algebra, then `M → M**` is
    bijective and `Ext^i_{Aᵐᵒᵖ}(M*, Aᵐᵒᵖ) = 0` for `1 ≤ i ≤ n - 2`. -/
lemma n_torsionfree_bidual_and_ext [FiniteDimensional K₀ A]
    {n : ℕ} (hn : 2 ≤ n) (M : ModuleCat.{u} A) (hM : IsNTorsionfree n M) :
    Function.Bijective (evalLRLin (A := A) M) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ n - 2 →
      Subsingleton (Abelian.Ext.{u} (rightDual M) (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) i) := by
  obtain ⟨P₁, P₀, f, g, hfg, hP₁f, hP₀f, hP₁p, hP₀p, hge, hex, hExt⟩ := hM
  haveI : Module.Finite A P₁ := hP₁f
  haveI : Module.Finite A P₀ := hP₀f
  haveI : Projective P₁ := hP₁p
  haveI : Projective P₀ := hP₀p
  haveI : Module.Projective A P₁ := module_projective_of_cat P₁
  haveI : Module.Projective A P₀ := module_projective_of_cat P₀
  have hP₁s_fp := rightDual_proj_finite_and_proj P₁
  have hP₀s_fp := rightDual_proj_finite_and_proj P₀
  haveI : Module.Finite Aᵐᵒᵖ (P₁ →ₗ[A] A) := hP₁s_fp.1
  haveI : Module.Projective Aᵐᵒᵖ (P₁ →ₗ[A] A) := hP₁s_fp.2
  haveI : Module.Finite Aᵐᵒᵖ (P₀ →ₗ[A] A) := hP₀s_fp.1
  haveI : Module.Projective Aᵐᵒᵖ (P₀ →ₗ[A] A) := hP₀s_fp.2
  haveI : Projective (ModuleCat.of Aᵐᵒᵖ (P₁ →ₗ[A] A)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  haveI : Projective (ModuleCat.of Aᵐᵒᵖ (P₀ →ₗ[A] A)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  haveI : IsNoetherianRing Aᵐᵒᵖ := by
    haveI : FiniteDimensional K₀ Aᵐᵒᵖ :=
      Module.Finite.equiv (MulOpposite.opLinearEquiv K₀)
    exact isNoetherianRing_iff.mpr (isNoetherian_of_tower K₀ (inferInstance : IsNoetherian K₀ Aᵐᵒᵖ))
  let fd : (P₀ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] (P₁ →ₗ[A] A) := dualMapL f.hom
  let gd : (M →ₗ[A] A) →ₗ[Aᵐᵒᵖ] (P₀ →ₗ[A] A) := dualMapL g.hom
  have hg_surj : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).mp hge
  have hfg_ker : f.hom.range = g.hom.ker := SetLike.ext fun y =>
    (ShortComplex.moduleCat_exact_iff _).mp hex y |> fun h =>
      ⟨fun ⟨x, hx⟩ => by rw [← hx]; exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfg) x, h⟩
  have hgd_inj : Function.Injective gd := fun α₁ α₂ h => LinearMap.ext fun m => by
    obtain ⟨x, rfl⟩ := hg_surj m; exact LinearMap.congr_fun h x
  have hgd_fd : gd.range = fd.ker := by
    ext ψ; constructor
    · rintro ⟨α, rfl⟩; exact LinearMap.ext fun x => by
        change α (g.hom (f.hom x)) = 0
        rw [show g.hom (f.hom x) = 0 from LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfg) x, map_zero]
    · intro hψ
      have hvan : g.hom.ker ≤ ψ.ker := fun y hy => by
        obtain ⟨x, rfl⟩ : y ∈ f.hom.range := hfg_ker.symm ▸ hy
        exact LinearMap.congr_fun hψ x
      let eM : (P₀ ⧸ g.hom.ker) ≃ₗ[A] M := LinearMap.quotKerEquivOfSurjective g.hom hg_surj
      refine ⟨(Submodule.liftQ g.hom.ker ψ hvan).comp eM.symm.toLinearMap, LinearMap.ext fun x => ?_⟩
      change Submodule.liftQ g.hom.ker ψ hvan (eM.symm (eM (Submodule.Quotient.mk x))) = ψ x
      rw [eM.symm_apply_apply]; rfl
  let K := fd.range
  let Tr := (P₁ →ₗ[A] A) ⧸ fd.range
  let eCok : cokernel (rightDualMap f) ≅ ModuleCat.of Aᵐᵒᵖ Tr :=
    ModuleCat.cokernelIsoRangeQuotient (rightDualMap f)
  have hExt_Tr : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      Subsingleton (Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ Tr) (ModuleCat.of Aᵐᵒᵖ A) j) := fun j h1 h2 =>
    ext_subsingleton_of_iso_left eCok.symm (hExt j h1 h2)
  -- Two short exact sequences: `0 → K → P₁* → Tr → 0` and `0 → M* → P₀* → K → 0`.
  let ιK : K →ₗ[Aᵐᵒᵖ] (P₁ →ₗ[A] A) := K.subtype
  let πTr : (P₁ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Tr := K.mkQ
  have hS1 : (ShortComplex.mk (ModuleCat.ofHom ιK) (ModuleCat.ofHom πTr)
      (ModuleCat.hom_ext (LinearMap.ext fun (k : K) => (Submodule.Quotient.mk_eq_zero K).mpr k.2))).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (ShortComplex.moduleCat_exact_iff _).mpr fun ψ hψ =>
        ⟨⟨ψ, (Submodule.Quotient.mk_eq_zero K).mp hψ⟩, rfl⟩
    · exact (ModuleCat.mono_iff_injective _).mpr fun _ _ h => Subtype.ext h
    · exact (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective K)
  let πK : (P₀ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] K := fd.rangeRestrict
  let πK_hom : ModuleCat.of Aᵐᵒᵖ (P₀ →ₗ[A] A) ⟶ ModuleCat.of Aᵐᵒᵖ K :=
    ModuleCat.ofHom { toFun := πK, map_add' := πK.map_add', map_smul' := πK.map_smul' }
  have hS2_zero : ModuleCat.ofHom gd ≫ πK_hom = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun α => by
      change πK (gd α) = 0
      apply Subtype.ext
      change fd (gd α) = 0
      have hm : gd α ∈ fd.ker := hgd_fd ▸ ⟨α, rfl⟩
      exact hm)
  have hS2 : (ShortComplex.mk (ModuleCat.ofHom gd) πK_hom hS2_zero).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (ShortComplex.moduleCat_exact_iff _).mpr fun ψ hψ => by
        have hmem : ψ ∈ fd.ker := congrArg Subtype.val hψ
        obtain ⟨α, hα⟩ : ψ ∈ gd.range := hgd_fd.symm ▸ hmem
        exact ⟨α, hα⟩
    · exact (ModuleCat.mono_iff_injective _).mpr hgd_inj
    · exact (ModuleCat.epi_iff_surjective _).mpr fd.surjective_rangeRestrict
  -- Vanishing of `Ext^1(Tr, A)` and `Ext^2(Tr, A)` gives surjectivity of `P₁** → K*` and `P₀** → M**`.
  have hsurj1 : ∀ α : K →ₗ[Aᵐᵒᵖ] A, ∃ β : (P₁ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A, β.comp ιK = α := by
    intro α
    obtain ⟨β, hβ⟩ := (ext_subsingleton_shift_proj_one hS1 (ModuleCat.of Aᵐᵒᵖ A)).mp
      (hExt_Tr 1 le_rfl (by omega)) (ModuleCat.ofHom α)
    exact ⟨β.hom, congrArg ModuleCat.Hom.hom hβ⟩
  have hExt1_K : Subsingleton (Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ K) (ModuleCat.of Aᵐᵒᵖ A) 1) :=
    (ext_subsingleton_shift_proj_left hS1 (ModuleCat.of Aᵐᵒᵖ A) le_rfl).mp
      (hExt_Tr 2 (by omega) hn)
  have hsurj2 : ∀ α : (M →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A, ∃ β : (P₀ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A, β.comp gd = α := by
    intro α
    obtain ⟨β, hβ⟩ := (ext_subsingleton_shift_proj_one hS2 (ModuleCat.of Aᵐᵒᵖ A)).mp
      hExt1_K (ModuleCat.ofHom α)
    exact ⟨β.hom, congrArg ModuleCat.Hom.hom hβ⟩
  have hev0 := evalLRLin_bijective_of_proj (A := A) P₀
  have hev1 := evalLRLin_bijective_of_proj (A := A) P₁
  -- Note `evalLRLin X : X →ₗ[A] ((X →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ)`. Convert `regOpEquiv : A ≃ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ`.
  have hsurj1' : ∀ α : K →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ, ∃ β : (P₁ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ, β.comp ιK = α := fun α => by
    obtain ⟨β, hβ⟩ := hsurj1 ((regOpEquiv (A := A)).symm.toLinearMap.comp α)
    exact ⟨(regOpEquiv (A := A)).toLinearMap.comp β, LinearMap.ext fun k => by
      change regOpEquiv (β (ιK k)) = α k
      rw [show β (ιK k) = (regOpEquiv (A := A)).symm (α k) from LinearMap.congr_fun hβ k,
          (regOpEquiv (A := A)).apply_symm_apply]⟩
  have hsurj2' : ∀ α : (M →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ, ∃ β : (P₀ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ, β.comp gd = α := fun α => by
    obtain ⟨β, hβ⟩ := hsurj2 ((regOpEquiv (A := A)).symm.toLinearMap.comp α)
    exact ⟨(regOpEquiv (A := A)).toLinearMap.comp β, LinearMap.ext fun k => by
      change regOpEquiv (β (gd k)) = α k
      rw [show β (gd k) = (regOpEquiv (A := A)).symm (α k) from LinearMap.congr_fun hβ k,
          (regOpEquiv (A := A)).apply_symm_apply]⟩
  have hnat : ∀ {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
      (u : X →ₗ[A] Y) (x : X),
      evalLRLin Y (u x) = (dualMapR (dualMapL u)) (evalLRLin X x) := fun _ _ =>
    LinearMap.ext fun _ => rfl
  constructor
  · constructor
    · -- Injectivity of `evalLRLin M`: chase `x₀ ∈ P₀` with `g x₀ = m`.
      intro m1 m2 h12
      suffices hz : m1 - m2 = 0 from sub_eq_zero.mp hz
      have hm0 : evalLRLin (A := A) M (m1 - m2) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h12
      obtain ⟨x0, hx0⟩ := hg_surj (m1 - m2)
      have hcomp0 : (dualMapR gd) (evalLRLin (A := A) P₀ x0) = 0 := by
        rw [← hnat g.hom x0, hx0, hm0]
      -- `evalLRLin P₀ x0` vanishes on `gd.range = fd.ker = πK.ker`, so factors through `πK`.
      have hvan : πK.ker ≤ (evalLRLin (A := A) P₀ x0).ker := fun ψ hψ => by
        obtain ⟨α, rfl⟩ : ψ ∈ gd.range := hgd_fd.symm ▸ congrArg Subtype.val hψ
        exact LinearMap.congr_fun hcomp0 α
      have hαK_ex : ∃ αK : K →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ, αK.comp πK = evalLRLin (A := A) P₀ x0 := by
        let ev0 := evalLRLin (A := A) P₀ x0
        have heq_of_pi : ∀ ψ₁ ψ₂, πK ψ₁ = πK ψ₂ → ev0 ψ₁ = ev0 ψ₂ := fun ψ₁ ψ₂ h =>
          sub_eq_zero.mp (by rw [← map_sub]; exact hvan (by change πK (ψ₁ - ψ₂) = 0; rw [map_sub, h, sub_self]))
        choose sec hsec using fd.surjective_rangeRestrict
        refine ⟨{ toFun := fun k => ev0 (sec k)
                  map_add' := fun k1 k2 => (heq_of_pi _ _ (by rw [map_add, hsec, hsec, hsec])).trans (map_add ev0 _ _)
                  map_smul' := fun r k => (heq_of_pi _ _ (by rw [map_smul, hsec, hsec])).trans (map_smul ev0 r _) },
          LinearMap.ext fun ψ => heq_of_pi _ _ (hsec (πK ψ))⟩
      obtain ⟨αK, hαK⟩ := hαK_ex
      obtain ⟨β, hβ⟩ := hsurj1' αK
      obtain ⟨x1, hx1⟩ := hev1.2 β
      have heq_P0 : evalLRLin (A := A) P₀ (f.hom x1) = evalLRLin (A := A) P₀ x0 := by
        rw [hnat f.hom x1, hx1]
        apply LinearMap.ext; intro ψ
        change β (ιK (πK ψ)) = evalLRLin (A := A) P₀ x0 ψ
        rw [show β (ιK (πK ψ)) = αK (πK ψ) from LinearMap.congr_fun hβ (πK ψ)]
        exact LinearMap.congr_fun hαK ψ
      have hx_eq : f.hom x1 = x0 := hev0.1 heq_P0
      rw [← hx0, ← hx_eq]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfg) x1
    · -- Surjectivity of `evalLRLin M`: lift along `gd : M* ↪ P₀*`.
      intro φ
      obtain ⟨β, hβ⟩ := hsurj2' φ
      obtain ⟨x0, hx0⟩ := hev0.2 β
      refine ⟨g.hom x0, LinearMap.ext fun α => ?_⟩
      change (dualMapR gd (evalLRLin (A := A) P₀ x0)) α = φ α
      rw [hx0]; exact LinearMap.congr_fun hβ α
  · -- Vanishing of `Ext^i(M*, Aᵐᵒᵖ)` for `1 ≤ i ≤ n - 2`:
    intro i h1 h2
    have hA_iso : ModuleCat.of Aᵐᵒᵖ A ≅ ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ :=
      (regOpEquiv (A := A)).toModuleIso
    have hTr_i2 : Subsingleton (Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ Tr) (ModuleCat.of Aᵐᵒᵖ A) (i + 2)) :=
      hExt_Tr (i + 2) (by omega) (by omega)
    have hK_i1 : Subsingleton (Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ K) (ModuleCat.of Aᵐᵒᵖ A) (i + 1)) :=
      (ext_subsingleton_shift_proj_left hS1 (ModuleCat.of Aᵐᵒᵖ A) (by omega : 1 ≤ i + 1)).mp hTr_i2
    have hM_i : Subsingleton (Abelian.Ext.{u} (rightDual M) (ModuleCat.of Aᵐᵒᵖ A) i) :=
      (ext_subsingleton_shift_proj_left hS2 (ModuleCat.of Aᵐᵒᵖ A) h1).mp hK_i1
    exact ext_subsingleton_of_iso_right hA_iso hM_i

/-! ### Vanishing of `Ext^i_{Aᵐᵒᵖ}(topR e, Aᵐᵒᵖ)` for `0 ≤ i ≤ n - 1` -/

/-- For every primitive idempotent `e` with `A e` non-injective, `Ext^i_{Aᵐᵒᵖ}(topR e, Aᵐᵒᵖ) = 0`
    for `0 ≤ i ≤ n - 1`. -/
lemma ext_topR_subsingleton_of_AR [FiniteDimensional K₀ A]
    {n : ℕ} (hn : 2 ≤ n)
    (hAR : ∀ S : ShortComplex (ModuleCat.{u} A), Projective S.X₁ → IsAlmostSplit S →
      IsNTorsionfree n S.X₂ ∧ IsNTorsionfree n S.X₃)
    {e : A} (he : IsPrimIdem e) (hni : ¬ Module.Injective A (leftProj e))
    (i : ℕ) (hi : i < n) :
    Subsingleton (Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ (topR (K₀ := K₀) he))
      (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) i) := by
  haveI : Module.Finite A (leftProj e) := (leftProj_finite_and_proj he.1).1
  haveI : Module.Projective A (leftProj e) := (leftProj_finite_and_proj he.1).2
  haveI : Projective (ModuleCat.of A (leftProj e)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  haveI : Module.Finite Aᵐᵒᵖ (rightProj e) := (rightProj_finite_and_proj he.1).1
  haveI : Module.Projective Aᵐᵒᵖ (rightProj e) := (rightProj_finite_and_proj he.1).2
  haveI : Projective (ModuleCat.of Aᵐᵒᵖ (rightProj e)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  obtain ⟨S, ⟨eX1⟩, hS_AR⟩ := exists_almostSplit_of_indec_noninj (K₀ := K₀) (leftProj e)
    (isIndecMod_leftProj he) hni
  have hP1 : Projective S.X₁ := Projective.of_iso eX1.symm inferInstance
  obtain ⟨hX2_tf, hX3_tf⟩ := hAR S hP1 hS_AR
  obtain ⟨hX2_bi, hX2_ext⟩ := n_torsionfree_bidual_and_ext (K₀ := K₀) hn S.X₂ hX2_tf
  obtain ⟨hX3_bi, hX3_ext⟩ := n_torsionfree_bidual_and_ext (K₀ := K₀) hn S.X₃ hX3_tf
  let f₀ : leftProj e →ₗ[A] S.X₂ := (eX1.inv ≫ S.f).hom
  let g₀ : S.X₂ →ₗ[A] S.X₃ := S.g.hom
  haveI : Module.Finite A S.X₂ := hS_AR.2.1
  haveI : Module.Finite A S.X₃ := hS_AR.2.2.1
  have hSES := hS_AR.2.2.2.1
  haveI : Mono S.f := hSES.mono_f
  have hf₀_inj : Function.Injective f₀ :=
    (ModuleCat.mono_iff_injective (eX1.inv ≫ S.f)).mp inferInstance
  have hg₀_surj : Function.Surjective g₀ :=
    (ModuleCat.epi_iff_surjective S.g).mp hSES.epi_g
  have hfg₀_ker : f₀.range = g₀.ker := by
    ext y; constructor
    · rintro ⟨x, rfl⟩
      change (eX1.inv ≫ S.f ≫ S.g) x = 0
      rw [S.zero, Limits.comp_zero]; rfl
    · intro hy
      obtain ⟨x1, hx1⟩ := (ShortComplex.moduleCat_exact_iff _).mp hSES.exact y hy
      refine ⟨eX1.hom x1, ?_⟩
      change S.f (eX1.inv (eX1.hom x1)) = y
      have : eX1.inv (eX1.hom x1) = x1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eX1.hom_inv_id) x1
      rw [this, hx1]
  have hf₀_ns : ¬ ∃ r : S.X₂ →ₗ[A] leftProj e, r.comp f₀ = LinearMap.id := fun ⟨r, hr⟩ =>
    hS_AR.2.2.2.2.1 (isSplitMono_of_retraction S.f.hom (eX1.inv.hom.comp r) (LinearMap.ext fun x1 => by
      have h1 : r (S.f (eX1.inv (eX1.hom x1))) = eX1.hom x1 := LinearMap.congr_fun hr (eX1.hom x1)
      have h2 : eX1.inv (eX1.hom x1) = x1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eX1.hom_inv_id) x1
      rw [h2] at h1
      change eX1.inv (r (S.f x1)) = x1
      rw [h1, h2]))
  have hf₀_las : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
      (φ : leftProj e →ₗ[A] M), (¬ ∃ r : M →ₗ[A] leftProj e, r.comp φ = LinearMap.id) →
      ∃ k : S.X₂ →ₗ[A] M, k.comp f₀ = φ := fun M _ _ _ φ hφ => by
    have hns' : ¬ IsSplitMono (eX1.hom ≫ ModuleCat.ofHom φ) := fun hs => by
      obtain ⟨⟨r, hr⟩⟩ := hs
      refine hφ ⟨eX1.hom.hom.comp r.hom, LinearMap.ext fun x => ?_⟩
      have h1 : r.hom (φ (eX1.hom (eX1.inv x))) = eX1.inv x :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hr) (eX1.inv x)
      have h2 : eX1.hom (eX1.inv x) = x :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eX1.inv_hom_id) x
      rw [h2] at h1
      change eX1.hom (r.hom (φ x)) = x; rw [h1, h2]
    obtain ⟨k, hk⟩ := hS_AR.2.2.2.2.2.2.1 (ModuleCat.of A M) inferInstance (eX1.hom ≫ ModuleCat.ofHom φ) hns'
    exact ⟨k.hom, LinearMap.ext fun x => by
      have h1 : k.hom (S.f (eX1.inv x)) = φ (eX1.hom (eX1.inv x)) :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hk) (eX1.inv x)
      have h2 : eX1.hom (eX1.inv x) = x :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eX1.inv_hom_id) x
      rwa [h2] at h1⟩
  -- Identify `im(f₀* : S.X₂* → (leftProj e)*)` with `maxSubmodR he`!
  let homE := homLeftProjEquiv he.1
  let f₀d : (S.X₂ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] rightProj e := homE.toLinearMap.comp (dualMapL f₀)
  let g₀d : (S.X₃ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] (S.X₂ →ₗ[A] A) := dualMapL g₀
  have hg₀d_inj : Function.Injective g₀d := fun α₁ α₂ h => LinearMap.ext fun z => by
    obtain ⟨y, rfl⟩ := hg₀_surj z; exact LinearMap.congr_fun h y
  have hf₀d_range : f₀d.range = maxSubmodR (K₀ := K₀) he := by
    ext y; constructor
    · rintro ⟨ψ, rfl⟩
      rw [show f₀d ψ = homLeftProjEquiv he.1 (dualMapL f₀ ψ) from rfl,
          maxSubmodR_eq_nonSplit (K₀ := K₀) he (dualMapL f₀ ψ)]
      intro ⟨r, hr⟩
      exact hf₀_ns ⟨r.comp ψ, LinearMap.ext fun x => LinearMap.congr_fun hr x⟩
    · intro hy
      let φ : leftProj e →ₗ[A] A := homE.symm y
      have hφ_ns : ¬ ∃ r : A →ₗ[A] leftProj e, r.comp φ = LinearMap.id :=
        (maxSubmodR_eq_nonSplit (K₀ := K₀) he φ).mp (by
          change homE φ ∈ maxSubmodR (K₀ := K₀) he
          rwa [homE.apply_symm_apply])
      obtain ⟨k, hk⟩ := hf₀_las A φ hφ_ns
      refine ⟨k, ?_⟩
      change homE (k.comp f₀) = y
      rw [hk]; exact homE.apply_symm_apply y
  have hfg₀d_ker : g₀d.range = f₀d.ker := by
    ext ψ; constructor
    · rintro ⟨α, rfl⟩
      change homE (dualMapL f₀ (g₀d α)) = 0
      rw [show dualMapL f₀ (g₀d α) = 0 from LinearMap.ext fun x => by
        change α (g₀ (f₀ x)) = 0
        have : g₀ (f₀ x) = 0 := by
          have hm : f₀ x ∈ g₀.ker := hfg₀_ker ▸ ⟨x, rfl⟩
          exact hm
        rw [this, map_zero], map_zero]
    · intro hψ
      have h0 : dualMapL f₀ ψ = 0 := homE.injective (hψ.trans (map_zero homE).symm)
      have hvan : g₀.ker ≤ ψ.ker := fun y hy => by
        obtain ⟨x, rfl⟩ : y ∈ f₀.range := hfg₀_ker.symm ▸ hy
        exact LinearMap.congr_fun h0 x
      let eX3 : (S.X₂ ⧸ g₀.ker) ≃ₗ[A] S.X₃ := LinearMap.quotKerEquivOfSurjective g₀ hg₀_surj
      refine ⟨(Submodule.liftQ g₀.ker ψ hvan).comp eX3.symm.toLinearMap, LinearMap.ext fun y => ?_⟩
      change Submodule.liftQ g₀.ker ψ hvan (eX3.symm (eX3 (Submodule.Quotient.mk y))) = ψ y
      rw [eX3.symm_apply_apply]; rfl
  -- Two short exact sequences of right `A`-modules:
  -- `S_max : 0 → maxSubmodR he → rightProj e → topR he → 0`
  -- `S_tr  : 0 → S.X₃* → S.X₂* → maxSubmodR he → 0`
  let ιM : maxSubmodR (K₀ := K₀) he →ₗ[Aᵐᵒᵖ] rightProj e := (maxSubmodR (K₀ := K₀) he).subtype
  let πT : rightProj e →ₗ[Aᵐᵒᵖ] topR (K₀ := K₀) he := (maxSubmodR (K₀ := K₀) he).mkQ
  have hS_max : (ShortComplex.mk (ModuleCat.ofHom ιM) (ModuleCat.ofHom πT)
      (ModuleCat.hom_ext (LinearMap.ext fun (m : maxSubmodR (K₀ := K₀) he) =>
        (Submodule.Quotient.mk_eq_zero (maxSubmodR (K₀ := K₀) he)).mpr m.2))).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (ShortComplex.moduleCat_exact_iff _).mpr fun y hy =>
        ⟨⟨y, (Submodule.Quotient.mk_eq_zero (maxSubmodR (K₀ := K₀) he)).mp hy⟩, rfl⟩
    · exact (ModuleCat.mono_iff_injective _).mpr fun _ _ h => Subtype.ext h
    · exact (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  let qM : (S.X₂ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] maxSubmodR (K₀ := K₀) he :=
    f₀d.codRestrict (maxSubmodR (K₀ := K₀) he) fun ψ => hf₀d_range ▸ ⟨ψ, rfl⟩
  have hqM_surj : Function.Surjective qM := fun ⟨y, hy⟩ => by
    obtain ⟨ψ, hψ⟩ : y ∈ f₀d.range := hf₀d_range.symm ▸ hy
    exact ⟨ψ, Subtype.ext hψ⟩
  let qM_hom : ModuleCat.of Aᵐᵒᵖ (S.X₂ →ₗ[A] A) ⟶ ModuleCat.of Aᵐᵒᵖ (maxSubmodR (K₀ := K₀) he) :=
    ModuleCat.ofHom { toFun := qM, map_add' := qM.map_add', map_smul' := qM.map_smul' }
  have hS_tr_zero : ModuleCat.ofHom g₀d ≫ qM_hom = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun α => by
      change qM (g₀d α) = 0
      apply Subtype.ext
      change f₀d (g₀d α) = 0
      have hm : g₀d α ∈ f₀d.ker := hfg₀d_ker ▸ ⟨α, rfl⟩
      exact hm)
  have hS_tr : (ShortComplex.mk (ModuleCat.ofHom g₀d) qM_hom hS_tr_zero).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (ShortComplex.moduleCat_exact_iff _).mpr fun ψ hψ => by
        have hmem : ψ ∈ f₀d.ker := congrArg Subtype.val hψ
        obtain ⟨α, hα⟩ : ψ ∈ g₀d.range := hfg₀d_ker.symm ▸ hmem
        exact ⟨α, hα⟩
    · exact (ModuleCat.mono_iff_injective _).mpr hg₀d_inj
    · exact (ModuleCat.epi_iff_surjective _).mpr hqM_surj
  -- Key bijection: `ιM* : (rightProj e)* → (maxSubmodR he)*` is bijective!
  -- Identify `(rightProj e)* ≃ leftProj e` via `evP₀ x y = y * op x`.
  let evP₀ : leftProj e →ₗ[A] (rightProj e →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) :=
    { toFun := fun x =>
        { toFun := fun y => y.1 * MulOpposite.op x.1
          map_add' := fun y1 y2 => add_mul y1.1 y2.1 _
          map_smul' := fun a y => mul_assoc a y.1 _ }
      map_add' := fun x1 x2 => LinearMap.ext fun y => by
        change y.1 * MulOpposite.op (x1.1 + x2.1) = y.1 * MulOpposite.op x1.1 + y.1 * MulOpposite.op x2.1
        rw [MulOpposite.op_add, mul_add]
      map_smul' := fun a x => LinearMap.ext fun y => by
        change y.1 * MulOpposite.op (a * x.1) = (y.1 * MulOpposite.op x.1) * MulOpposite.op a
        rw [MulOpposite.op_mul, mul_assoc] }
  have hevP₀_bi : Function.Bijective evP₀ := by
    have he_op : MulOpposite.op e * MulOpposite.op e = MulOpposite.op e := by
      rw [← MulOpposite.op_mul, he.1]
    constructor
    · intro x1 x2 h
      have h1 := LinearMap.congr_fun h ⟨MulOpposite.op e, he_op⟩
      have hu : x1.1 * e = x2.1 * e := congrArg MulOpposite.unop h1
      exact Subtype.ext (x1.2.symm.trans (hu.trans x2.2))
    · intro φ
      let z : A := (φ ⟨MulOpposite.op e, he_op⟩).unop
      have hz : z * e = z := by
        have h1 : φ (MulOpposite.op e • ⟨MulOpposite.op e, he_op⟩) =
            MulOpposite.op e * φ ⟨MulOpposite.op e, he_op⟩ := φ.map_smul _ _
        have h2 : MulOpposite.op e • (⟨MulOpposite.op e, he_op⟩ : rightProj e) = ⟨MulOpposite.op e, he_op⟩ :=
          Subtype.ext he_op
        rw [h2] at h1
        exact (congrArg MulOpposite.unop h1).symm
      refine ⟨⟨z, hz⟩, LinearMap.ext fun y => ?_⟩
      change y.1 * φ ⟨MulOpposite.op e, he_op⟩ = φ y
      have hy : y.1 • (⟨MulOpposite.op e, he_op⟩ : rightProj e) = y := Subtype.ext y.2
      have hsm := φ.map_smul y.1 ⟨MulOpposite.op e, he_op⟩
      change φ (y.1 • ⟨MulOpposite.op e, he_op⟩) = y.1 * φ ⟨MulOpposite.op e, he_op⟩ at hsm
      rw [hy] at hsm; exact hsm.symm
  -- Now prove `dualM : (rightProj e →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) → (maxSubmodR he →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ)` is bijective!
  let dualM : (rightProj e →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] (maxSubmodR (K₀ := K₀) he →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) :=
    { toFun := fun φ => φ.comp ιM
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  let dualQ : (maxSubmodR (K₀ := K₀) he →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[A] ((S.X₂ →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) :=
    { toFun := fun α => α.comp qM
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hιM_dual_bi : Function.Bijective dualM := by
    have hcomp_eq : ∀ x : leftProj e,
        dualQ (dualM (evP₀ x)) = evalLRLin S.X₂ (f₀ x) := fun x =>
      LinearMap.ext fun ψ => by
        change (homE (ψ.comp f₀)).1 * MulOpposite.op x.1 = MulOpposite.op (ψ (f₀ x))
        have hval : (homE (ψ.comp f₀)).1 = MulOpposite.op (ψ (f₀ ⟨e, he.1⟩)) := rfl
        rw [hval, ← MulOpposite.op_mul]
        congr 1
        have hsm := ψ.map_smul x.1 (f₀ ⟨e, he.1⟩)
        have hx1 : x.1 • (⟨e, he.1⟩ : leftProj e) = x := Subtype.ext x.2
        have hfx : x.1 • f₀ ⟨e, he.1⟩ = f₀ x := by rw [← f₀.map_smul, hx1]
        rw [← hfx]; exact hsm.symm
    have hqM_inj : Function.Injective dualQ := fun α₁ α₂ h => LinearMap.ext fun m => by
      obtain ⟨ψ, rfl⟩ := hqM_surj m; exact LinearMap.congr_fun h ψ
    constructor
    · intro φ₁ φ₂ h12
      obtain ⟨x1, rfl⟩ := hevP₀_bi.2 φ₁
      obtain ⟨x2, rfl⟩ := hevP₀_bi.2 φ₂
      have h2 : evalLRLin (A := A) S.X₂ (f₀ x1) = evalLRLin (A := A) S.X₂ (f₀ x2) := by
        rw [← hcomp_eq x1, ← hcomp_eq x2, h12]
      exact congrArg evP₀ (hf₀_inj (hX2_bi.1 h2))
    · intro α
      obtain ⟨y, hy⟩ := hX2_bi.2 (dualQ α)
      have hg₀y : g₀ y = 0 := hX3_bi.1 <| (LinearMap.ext fun β => by
        have hnat : evalLRLin (A := A) S.X₃ (g₀ y) β = evalLRLin (A := A) S.X₂ y (g₀d β) := rfl
        rw [hnat, hy]
        have h0 : qM (g₀d β) = 0 := Subtype.ext (by
          change f₀d (g₀d β) = 0
          have hm : g₀d β ∈ f₀d.ker := hfg₀d_ker ▸ ⟨β, rfl⟩
          exact hm)
        calc dualQ α (g₀d β) = α (qM (g₀d β)) := rfl
          _ = α 0 := by rw [h0]
          _ = 0 := map_zero α
          _ = evalLRLin (A := A) S.X₃ 0 β := (LinearMap.congr_fun (map_zero _) β).symm)
      obtain ⟨x, rfl⟩ : y ∈ f₀.range := hfg₀_ker.symm ▸ hg₀y
      refine ⟨evP₀ x, hqM_inj ((hcomp_eq x).trans hy)⟩
  -- Deduce `i = 0`, `i = 1`, `i = 2`, and `3 ≤ i ≤ n - 1`!
  match i with
  | 0 =>
    refine (ext0_subsingleton_iff _ _).mpr ⟨fun u1 u2 => ?_⟩
    suffices hu : u1 - u2 = 0 from sub_eq_zero.mp hu
    have hcomp : dualM ((u1 - u2).comp πT) = 0 := LinearMap.ext fun m => by
      change (u1 - u2) (πT (ιM m)) = 0
      rw [show πT (ιM m) = 0 from (Submodule.Quotient.mk_eq_zero (maxSubmodR (K₀ := K₀) he)).mpr m.2, map_zero]
    have h0 : (u1 - u2).comp πT = 0 := hιM_dual_bi.1 (hcomp.trans (map_zero _).symm)
    exact LinearMap.ext fun t => by
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ t; exact LinearMap.congr_fun h0 y
  | 1 =>
    refine (ext_subsingleton_shift_proj_one hS_max (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)).mpr fun α => ?_
    obtain ⟨β, hβ⟩ := hιM_dual_bi.2 α.hom
    exact ⟨ModuleCat.ofHom β, ModuleCat.hom_ext hβ⟩
  | 2 =>
    refine (ext_subsingleton_shift_proj_left hS_max (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) le_rfl).mpr ?_
    refine ⟨fun a b => ?_⟩
    suffices hz : a - b = 0 from sub_eq_zero.mp hz
    have hcomp2 : (Abelian.Ext.mk₀ qM_hom).comp (a - b) (zero_add 1) = 0 :=
      @Subsingleton.elim _ (hX2_ext 1 le_rfl (by omega)) _ _
    -- Use `contravariant_sequence_exact₃` on `hS_tr`!
    obtain ⟨x3, hx3⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS_tr (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) (a - b) hcomp2 (add_zero 1)
    -- `x3 : Ext^0(S.X₃*, Aᵐᵒᵖ)` lifts to `S.X₂* → Aᵐᵒᵖ` because `g₀ : S.X₂ → S.X₃` is surjective!
    obtain ⟨y, hy⟩ := hX3_bi.2 (Abelian.Ext.homEquiv₀ x3).hom
    obtain ⟨w, rfl⟩ := hg₀_surj y
    let x2 : Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ (S.X₂ →ₗ[A] A)) (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) 0 :=
      Abelian.Ext.mk₀ (ModuleCat.ofHom (evalLRLin (A := A) S.X₂ w))
    have hx3_eq : x3 = (Abelian.Ext.mk₀ (ModuleCat.ofHom g₀d)).comp x2 (zero_add 0) := by
      apply Abelian.Ext.homEquiv₀.injective
      apply ModuleCat.hom_ext
      have hmul : (Abelian.Ext.mk₀ (ModuleCat.ofHom g₀d)).comp x2 (zero_add 0) =
          Abelian.Ext.mk₀ (ModuleCat.ofHom g₀d ≫ ModuleCat.ofHom (evalLRLin (A := A) S.X₂ w)) :=
        Abelian.Ext.mk₀_comp_mk₀ _ _
      rw [hmul, show Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀ (ModuleCat.ofHom g₀d ≫ ModuleCat.ofHom (evalLRLin (A := A) S.X₂ w))) =
          ModuleCat.ofHom g₀d ≫ ModuleCat.ofHom (evalLRLin (A := A) S.X₂ w) from
          Abelian.Ext.homEquiv₀.apply_symm_apply _]
      exact hy.symm
    rw [hx3_eq, ← Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1),
        hS_tr.extClass_comp, Abelian.Ext.zero_comp] at hx3
    exact hx3.symm
  | k + 3 =>
    refine (ext_subsingleton_shift_proj_left hS_max (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) (by omega : 1 ≤ k + 2)).mpr ?_
    refine ⟨fun a b => ?_⟩
    suffices hz : a - b = 0 from sub_eq_zero.mp hz
    have hcomp : (Abelian.Ext.mk₀ qM_hom).comp (a - b) (zero_add (k + 2)) = 0 :=
      @Subsingleton.elim _ (hX2_ext (k + 2) (by omega) (by omega)) _ _
    obtain ⟨x3, hx3⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS_tr (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)
      (a - b) hcomp (show 1 + (k + 1) = k + 2 by omega)
    have hx3z : x3 = 0 := @Subsingleton.elim _ (hX3_ext (k + 1) (by omega) (by omega)) _ _
    rw [hx3z, Abelian.Ext.comp_zero] at hx3
    exact hx3.symm

/-! ### Minimal injective coresolution of `Aᵐᵒᵖ` gives `HasRightDomCoresol n Aᵐᵒᵖ` -/

/-- Cruz–Marczinzik Theorem 3.1: under the AR hypothesis for `n ≥ 2`, `A` has right dominant
    dimension at least `n`. -/
theorem hasRightDomCoresol_of_AR [FiniteDimensional K₀ A]
    {n : ℕ} (hn : 2 ≤ n)
    (hAR : ∀ S : ShortComplex (ModuleCat.{u} A), Projective S.X₁ → IsAlmostSplit S →
      IsNTorsionfree n S.X₂ ∧ IsNTorsionfree n S.X₃) :
    HasRightDomCoresol (A := A) n Aᵐᵒᵖ := by
  haveI : FiniteDimensional K₀ Aᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv K₀)
  -- Build a minimal injective coresolution `0 → C_0 → J_0 → C_1 → ⋯` and prove by induction on `j`:
  -- `Ext^i(topR e, C_j) = 0` for all `i + j < n`, hence `Hom(topR e, J_j) = 0` for `j < n`,
  -- hence `J_j` is projective by `proj_of_no_noninj_topR`.
  have hbuild : ∀ (m : ℕ) (C : Type u) [AddCommGroup C] [Module Aᵐᵒᵖ C] [Module.Finite Aᵐᵒᵖ C],
      (∀ (e : A) (he : IsPrimIdem e), ¬ Module.Injective A (leftProj e) →
        ∀ i : ℕ, i < m →
          Subsingleton (Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ (topR (K₀ := K₀) he))
            (ModuleCat.of Aᵐᵒᵖ C) i)) →
      HasRightDomCoresol (A := A) m C := by
    intro m
    induction m with
    | zero => intros; trivial
    | succ m ih =>
      intro C _ _ _ hC
      letI := kModR K₀ A C; haveI := kModR_tower K₀ A C
      haveI : Module.Finite K₀ C := finite_k_of_tower_Aop (K₀ := K₀) (A := A) C
      obtain ⟨J, _, _, hJf, hJi, ι, hι_inj, hι_ess⟩ :=
        exists_finite_injectiveHull (K₀ := K₀) (A := Aᵐᵒᵖ) C
      -- Wait: `J` is a left `Aᵐᵒᵖ`-module, i.e., a right `A`-module!
      have hJ_no : ∀ (e : A) (he : IsPrimIdem e), ¬ Module.Injective A (leftProj e) →
          IsEmpty {f : topR (K₀ := K₀) he →ₗ[Aᵐᵒᵖ] J // f ≠ 0} := fun e he hni =>
        ⟨fun ⟨f, hf⟩ => by
          have hnonzero : f.range ⊓ ι.range ≠ ⊥ := fun hbot => by
            have hbot' : f.range = ⊥ := hι_ess f.range hbot
            apply hf; exact LinearMap.ext fun t => by
              have hm : f t ∈ f.range := ⟨t, rfl⟩
              rw [hbot'] at hm; exact hm
          -- Since `topR e` is simple and `f ≠ 0`, `f.range ≃ topR e` is simple, so `f.range ≤ ι.range`!
          obtain ⟨y, ⟨⟨t, rfl⟩, hyι⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnonzero
          have ht0 : t ≠ 0 := fun h => hy0 (by rw [h, map_zero])
          have hland : ∀ s : topR (K₀ := K₀) he, f s ∈ ι.range := fun s => by
            obtain ⟨a, ha⟩ := (topR_simple (K₀ := K₀) he).2 t ht0 s
            rw [← ha, map_smul]; exact ι.range.smul_mem a hyι
          let eCI : C ≃ₗ[Aᵐᵒᵖ] ι.range := LinearEquiv.ofInjective ι hι_inj
          let f₀ : topR (K₀ := K₀) he →ₗ[Aᵐᵒᵖ] C :=
            eCI.symm.toLinearMap.comp (f.codRestrict ι.range hland)
          have hsub0 : Subsingleton (topR (K₀ := K₀) he →ₗ[Aᵐᵒᵖ] C) :=
            (ext0_subsingleton_iff _ _).mp (hC e he hni 0 (Nat.zero_lt_succ m))
          have hf₀0 : f₀ = 0 := @Subsingleton.elim _ hsub0 f₀ 0
          apply hf; apply LinearMap.ext; intro s
          have h1 : ι (f₀ s) = f s := congrArg Subtype.val (eCI.apply_symm_apply ⟨f s, hland s⟩)
          rw [← h1, hf₀0]; exact map_zero ι⟩
      letI := kModR K₀ A J; haveI := kModR_tower K₀ A J
      haveI : Module.Finite K₀ J := finite_k_of_tower_Aop (K₀ := K₀) (A := A) J
      have hJ_proj : Module.Projective Aᵐᵒᵖ J :=
        proj_of_no_noninj_topR (K₀ := K₀) (Module.finrank K₀ J) J le_rfl hJ_no
      -- Shift `Ext` to `J ⧸ ι.range`.
      let C' := J ⧸ ι.range
      let π : J →ₗ[Aᵐᵒᵖ] C' := ι.range.mkQ
      haveI : Module.Finite Aᵐᵒᵖ C' := Module.Finite.of_surjective π (Submodule.mkQ_surjective _)
      haveI : Injective (ModuleCat.of Aᵐᵒᵖ J) := cat_injective_of_module J
      have hSES : (ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom π)
          (ModuleCat.hom_ext (LinearMap.ext fun c => (Submodule.Quotient.mk_eq_zero _).mpr ⟨c, rfl⟩))).ShortExact :=
        moduleCat_shortExact_of ι π hι_inj (Submodule.mkQ_surjective _)
          (fun y => by change y ∈ ι.range.mkQ.ker ↔ y ∈ ι.range; rw [Submodule.ker_mkQ])
      refine ⟨J, inferInstance, inferInstance, hJf, hJ_proj, hJi, ι, hι_inj,
        ih C' fun e he hni i hi => ?_⟩
      cases i with
      | zero =>
        -- `Hom(topR e, C')` embeds into `Ext^1(topR e, C) = 0` because `Hom(topR e, J) = 0`!
        refine (ext0_subsingleton_iff _ _).mpr ⟨fun f1 f2 => ?_⟩
        suffices hz : f1 - f2 = 0 from sub_eq_zero.mp hz
        obtain ⟨g, hg⟩ := (ext_subsingleton_shift_inj_one hSES
          (ModuleCat.of Aᵐᵒᵖ (topR (K₀ := K₀) he))).mp (hC e he hni 1 (by omega))
          (ModuleCat.ofHom (f1 - f2))
        have hg0 : g.hom = 0 := by
          by_contra hne; exact (hJ_no e he hni).false ⟨g.hom, hne⟩
        have hcomp : (f1 - f2) = π.comp g.hom := (congrArg ModuleCat.Hom.hom hg).symm
        rw [hcomp, hg0, LinearMap.comp_zero]
      | succ i' =>
        exact (ext_subsingleton_shift_inj_right hSES
          (ModuleCat.of Aᵐᵒᵖ (topR (K₀ := K₀) he)) (Nat.succ_pos i')).mp
          (hC e he hni (i' + 2) (by omega))
  exact hbuild n Aᵐᵒᵖ fun e he hni i hi =>
    ext_topR_subsingleton_of_AR (K₀ := K₀) hn hAR he hni i hi

end DomDimRight

section DomDimMueller

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656

universe u

variable {K₀ A : Type u} [Field K₀] [Ring A] [Algebra K₀ A]

/-! ### General algebra and duality helpers -/

lemma dualLReg_injective {B : Type u} [Ring B] [Algebra K₀ B] :
    Module.Injective Bᵐᵒᵖ (DualL K₀ B B) where
  out X Y _ _ _ _ f hf g := by
    letI := kModR K₀ B X; haveI := kModR_tower K₀ B X
    letI := kModR K₀ B Y; haveI := kModR_tower K₀ B Y
    let fk : X →ₗ[K₀] Y :=
      { toFun := f, map_add' := f.map_add'
        map_smul' := fun c x => f.map_smul (algebraMap K₀ Bᵐᵒᵖ c) x }
    let gk : X →ₗ[K₀] K₀ :=
      { toFun := fun x => g x 1
        map_add' := fun x y => by rw [map_add]; rfl
        map_smul' := fun c x => by
          have h1 := g.map_smul (algebraMap K₀ Bᵐᵒᵖ c) x
          change g (c • x) 1 = c • g x 1
          rw [show c • x = algebraMap K₀ Bᵐᵒᵖ c • x from (algebraMap_smul Bᵐᵒᵖ c x).symm, h1]
          change g x (algebraMap K₀ B c • 1) = c • g x 1
          rw [algebraMap_smul, map_smul] }
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl fk.range
    let eX : X ≃ₗ[K₀] fk.range := LinearEquiv.ofInjective fk hf
    let hk : Y →ₗ[K₀] K₀ := (gk.comp eX.symm.toLinearMap).comp (Submodule.projectionOnto fk.range C hC)
    refine ⟨{ toFun := fun y =>
                { toFun := fun b => hk (MulOpposite.op b • y)
                  map_add' := fun b1 b2 => by rw [MulOpposite.op_add, add_smul, map_add]
                  map_smul' := fun c b => by
                    change hk (MulOpposite.op (c • b) • y) = c • hk (MulOpposite.op b • y)
                    have hsm : MulOpposite.op (c • b) • y =
                        algebraMap K₀ Bᵐᵒᵖ c • (MulOpposite.op b • y) := by
                      rw [← mul_smul]; congr 1
                      rw [Algebra.smul_def, MulOpposite.op_mul, Algebra.commutes]; rfl
                    rw [hsm]; exact map_smul hk c (MulOpposite.op b • y) }
              map_add' := fun y1 y2 => LinearMap.ext fun b => by
                change hk (MulOpposite.op b • (y1 + y2)) = _; rw [smul_add, map_add]; rfl
              map_smul' := fun b y => LinearMap.ext fun c => by
                change hk (MulOpposite.op c • (b • y)) = hk (MulOpposite.op (b.unop * c) • y)
                rw [← mul_smul]; rfl },
      fun x => LinearMap.ext fun b => by
        change hk (MulOpposite.op b • f x) = g x b
        rw [← f.map_smul]
        have hp : Submodule.projectionOnto fk.range C hC (fk (MulOpposite.op b • x)) =
            eX (MulOpposite.op b • x) :=
          Submodule.projectionOnto_apply_left hC ⟨_, ⟨_, rfl⟩⟩
        change gk (eX.symm (Submodule.projectionOnto fk.range C hC (fk (MulOpposite.op b • x)))) =
          g x b
        rw [hp, eX.symm_apply_apply]
        change g (MulOpposite.op b • x) 1 = g x b
        rw [g.map_smul]; change g x (b * 1) = g x b; rw [mul_one]⟩

lemma isNoetherianRing_of_fd_gen {R : Type u} [Ring R] [Algebra K₀ R] [FiniteDimensional K₀ R] :
    IsNoetherianRing R := by
  refine ⟨fun I => ?_⟩
  let Ik : Submodule K₀ R := I.restrictScalars K₀
  have hfg : Ik.FG := IsNoetherian.noetherian Ik
  obtain ⟨s, hs⟩ := hfg
  refine ⟨s, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]; intro x hx; exact show x ∈ Ik from hs ▸ Submodule.subset_span hx
  · intro x hx
    have h1 : x ∈ Submodule.span K₀ (s : Set R) := hs.symm ▸ hx
    refine Submodule.span_induction (p := fun y _ => y ∈ Ideal.span (s : Set R))
      (fun y hy => Ideal.subset_span hy) (Ideal.zero_mem _)
      (fun _ _ _ _ ha hb => Ideal.add_mem _ ha hb)
      (fun c y _ hy => by
        rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ (algebraMap K₀ R c) hy) h1

lemma injective_of_retract {R : Type u} [Ring R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [hN : Module.Injective R N]
    (i : M →ₗ[R] N) (r : N →ₗ[R] M) (hr : ∀ x, r (i x) = x) :
    Module.Injective R M :=
  ⟨fun {X Y} _ _ _ _ f hf g => by
    obtain ⟨h, hh⟩ := hN.out f hf (i.comp g)
    exact ⟨r.comp h, fun x => by change r (h (f x)) = g x; rw [hh x]; exact hr (g x)⟩⟩

lemma finite_pi_mod {R : Type u} [Ring R] {n : ℕ} (J : Fin n → Type u)
    [∀ j, AddCommGroup (J j)] [∀ j, Module R (J j)] [∀ j, Module.Finite R (J j)] :
    Module.Finite R (∀ j : Fin n, J j) := by
  induction n with
  | zero =>
    let f0 : (Fin 0 → R) →ₗ[R] (∀ j : Fin 0, J j) := 0
    exact Module.Finite.of_surjective f0 fun f => ⟨0, funext fun j => j.elim0⟩
  | succ n ih =>
    haveI := ih (fun j => J j.succ)
    haveI := finite_prod_mod_gen (A := R) (U := J 0) (V := ∀ j : Fin n, J j.succ)
    let e : (J 0 × (∀ j : Fin n, J j.succ)) ≃ₗ[R] (∀ j : Fin (n + 1), J j) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl rfl
        right_inv := fun f => Fin.cons_self_tail f
        map_add' := fun _ _ => funext fun j => Fin.cases rfl (fun _ => rfl) j
        map_smul' := fun _ _ => funext fun j => Fin.cases rfl (fun _ => rfl) j }
    exact Module.Finite.equiv e

lemma projective_pi_mod {R : Type u} [Ring R] {n : ℕ} (J : Fin n → Type u)
    [∀ j, AddCommGroup (J j)] [∀ j, Module R (J j)] [∀ j, Module.Finite R (J j)]
    [∀ j, Module.Projective R (J j)] :
    Module.Projective R (∀ j : Fin n, J j) := by
  induction n with
  | zero =>
    exact Module.Projective.of_split (0 : (∀ j : Fin 0, J j) →ₗ[R] (Fin 0 → R)) 0
      (LinearMap.ext fun _ => funext fun j => j.elim0)
  | succ n ih =>
    haveI := ih (fun j => J j.succ)
    haveI := projective_prod_mod_gen (A := R) (U := J 0) (V := ∀ j : Fin n, J j.succ)
    let e : (J 0 × (∀ j : Fin n, J j.succ)) ≃ₗ[R] (∀ j : Fin (n + 1), J j) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl rfl
        right_inv := fun f => Fin.cons_self_tail f
        map_add' := fun _ _ => funext fun j => Fin.cases rfl (fun _ => rfl) j
        map_smul' := fun _ _ => funext fun j => Fin.cases rfl (fun _ => rfl) j }
    exact Module.Projective.of_equiv e

lemma dual_exact_of_exact {X Y Z : Type u}
    [AddCommGroup X] [Module K₀ X]
    [AddCommGroup Y] [Module K₀ Y]
    [AddCommGroup Z] [Module K₀ Z]
    (f : X →ₗ[K₀] Y) (g : Y →ₗ[K₀] Z) (hex : Function.Exact f g) :
    Function.Exact
      ({ toFun := fun ψ : Z →ₗ[K₀] K₀ => ψ.comp g
         map_add' := fun _ _ => LinearMap.ext fun _ => rfl
         map_smul' := fun _ _ => LinearMap.ext fun _ => rfl } :
        (Z →ₗ[K₀] K₀) →ₗ[K₀] (Y →ₗ[K₀] K₀))
      ({ toFun := fun φ : Y →ₗ[K₀] K₀ => φ.comp f
         map_add' := fun _ _ => LinearMap.ext fun _ => rfl
         map_smul' := fun _ _ => LinearMap.ext fun _ => rfl } :
        (Y →ₗ[K₀] K₀) →ₗ[K₀] (X →ₗ[K₀] K₀)) := by
  intro φ; constructor
  · intro hφ
    have hker : ∀ y, g y = 0 → φ y = 0 := fun y hy => by
      obtain ⟨x, rfl⟩ := (hex y).mp hy
      exact LinearMap.congr_fun hφ x
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl g.range
    let ψ₀ : g.range →ₗ[K₀] K₀ :=
      { toFun := fun ⟨z, hz⟩ => φ hz.choose
        map_add' := fun ⟨z1, hz1⟩ ⟨z2, hz2⟩ => by
          have hsub : (⟨z1 + z2, g.range.add_mem hz1 hz2⟩ : g.range).2.choose -
              (hz1.choose + hz2.choose) ∈ g.ker := by
            change g _ = 0
            rw [map_sub, map_add, hz1.choose_spec, hz2.choose_spec,
              (g.range.add_mem hz1 hz2).choose_spec, sub_self]
          have := hker _ hsub
          rw [map_sub, map_add] at this; exact sub_eq_zero.mp this
        map_smul' := fun c ⟨z, hz⟩ => by
          have hsub : (⟨c • z, g.range.smul_mem c hz⟩ : g.range).2.choose -
              c • hz.choose ∈ g.ker := by
            change g _ = 0
            rw [map_sub, map_smul, hz.choose_spec,
              (g.range.smul_mem c hz).choose_spec, sub_self]
          have := hker _ hsub
          rw [map_sub, map_smul] at this; exact sub_eq_zero.mp this }
    refine ⟨ψ₀.comp (Submodule.projectionOnto g.range C hC), LinearMap.ext fun y => ?_⟩
    have hp : Submodule.projectionOnto g.range C hC (g y) = ⟨g y, ⟨y, rfl⟩⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨g y, ⟨y, rfl⟩⟩
    change ψ₀ (Submodule.projectionOnto g.range C hC (g y)) = φ y
    rw [hp]
    have hsub : (⟨g y, ⟨y, rfl⟩⟩ : g.range).2.choose - y ∈ g.ker := by
      change g _ = 0; rw [map_sub, (⟨y, rfl⟩ : g y ∈ g.range).choose_spec, sub_self]
    have := hker _ hsub; rw [map_sub] at this; exact sub_eq_zero.mp this
  · rintro ⟨ψ, rfl⟩; exact LinearMap.ext fun x => by
      change ψ (g (f x)) = 0; rw [hex.apply_apply_eq_zero x, map_zero]

/-! ### Unpacking `HasRightDomCoresol` and packing `HasLeftDomCoresol` -/

lemma unpack_rightDomCoresol :
    ∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M],
      HasRightDomCoresol (A := A) (k + 1) M →
      ∃ (J : Fin (k + 1) → Type u) (iAG : ∀ j, AddCommGroup (J j))
        (iM : ∀ j, @Module Aᵐᵒᵖ (J j) _ (iAG j).toAddCommMonoid),
        (∀ j, @Module.Finite Aᵐᵒᵖ (J j) _ (iAG j).toAddCommMonoid (iM j)) ∧
        (∀ j, @Module.Projective Aᵐᵒᵖ _ (J j) (iAG j).toAddCommMonoid (iM j)) ∧
        (∀ j, @Module.Injective Aᵐᵒᵖ _ (J j) (iAG j) (iM j)) ∧
        ∃ (ι : @LinearMap Aᵐᵒᵖ Aᵐᵒᵖ _ _ (RingHom.id Aᵐᵒᵖ) M (J 0) _ (iAG 0).toAddCommMonoid _ (iM 0))
          (d : ∀ j : Fin k, @LinearMap Aᵐᵒᵖ Aᵐᵒᵖ _ _ (RingHom.id Aᵐᵒᵖ) (J j.castSucc) (J j.succ)
            (iAG j.castSucc).toAddCommMonoid (iAG j.succ).toAddCommMonoid (iM j.castSucc) (iM j.succ)),
          Function.Injective ι ∧
          (∀ hk : 0 < k, Function.Exact ι (d ⟨0, hk⟩)) ∧
          (∀ (j : ℕ) (hj : j + 1 < k),
            Function.Exact (d ⟨j, by omega⟩) (d ⟨j + 1, hj⟩)) := by
  intro k
  induction k with
  | zero =>
    intro M _ _ ⟨J₀, ag0, m0, hf0, hp0, hi0, ι, hι, _⟩
    refine ⟨fun _ => J₀, fun _ => ag0, fun _ => m0, fun _ => hf0, fun _ => hp0, fun _ => hi0,
      ι, fun j => j.elim0, hι, fun hk => absurd hk (Nat.not_lt_zero 0),
      fun j hj => absurd hj (by omega)⟩
  | succ k ih =>
    intro M _ _ ⟨J₀, ag0, m0, hf0, hp0, hi0, ι, hι, hrest⟩
    letI : AddCommGroup J₀ := ag0; letI : Module Aᵐᵒᵖ J₀ := m0
    obtain ⟨J', ag', m', hf', hp', hi', ι', d', hι', hex0', hex'⟩ := ih (J₀ ⧸ ι.range) hrest
    let J : Fin (k + 2) → Type u := Fin.cons J₀ J'
    let iAG : ∀ j, AddCommGroup (J j) := fun j => Fin.cases ag0 ag' j
    let iM : ∀ j, @Module Aᵐᵒᵖ (J j) _ (iAG j).toAddCommMonoid := fun j => Fin.cases m0 m' j
    refine ⟨J, iAG, iM,
      fun j => Fin.cases hf0 hf' j,
      fun j => Fin.cases hp0 hp' j,
      fun j => Fin.cases hi0 hi' j,
      ι,
      fun j => by
        refine Fin.cases (motive := fun j : Fin (k + 1) =>
            @LinearMap Aᵐᵒᵖ Aᵐᵒᵖ _ _ (RingHom.id Aᵐᵒᵖ) (J j.castSucc) (J j.succ)
              (iAG j.castSucc).toAddCommMonoid (iAG j.succ).toAddCommMonoid (iM j.castSucc) (iM j.succ))
          (ι'.comp ι.range.mkQ) (fun j' => d' j') j,
      hι, ?_, ?_⟩
    · intro _ y
      change ι' (ι.range.mkQ y) = 0 ↔ y ∈ ι.range
      constructor
      · intro hy
        have h0 : ι.range.mkQ y = 0 := hι' (hy.trans (map_zero ι').symm)
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
      · rintro ⟨m, rfl⟩
        rw [show ι.range.mkQ (ι m) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩,
            map_zero]
    · intro j hj
      cases j with
      | zero =>
        intro y
        change d' ⟨0, by omega⟩ y = 0 ↔ ∃ x : J₀, ι' (ι.range.mkQ x) = y
        constructor
        · intro hy
          obtain ⟨q, hq⟩ := (hex0' (by omega) y).mp hy
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
          exact ⟨x, hq⟩
        · rintro ⟨x, rfl⟩; exact (hex0' (by omega)).apply_apply_eq_zero (ι.range.mkQ x)
      | succ j' => exact hex' j' (by omega)

lemma pack_leftDomCoresol :
    ∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module A M]
      (E : Fin (k + 1) → Type u) [∀ j, AddCommGroup (E j)] [∀ j, Module A (E j)]
      [∀ j, Module.Finite A (E j)] [∀ j, Module.Projective A (E j)]
      [∀ j, Module.Injective A (E j)]
      (ι : M →ₗ[A] E 0) (d : ∀ j : Fin k, E j.castSucc →ₗ[A] E j.succ),
      Function.Injective ι →
      (∀ hk : 0 < k, Function.Exact ι (d ⟨0, hk⟩)) →
      (∀ (j : ℕ) (hj : j + 1 < k), Function.Exact (d ⟨j, by omega⟩) (d ⟨j + 1, hj⟩)) →
      HasLeftDomCoresol (A := A) (k + 1) M := by
  intro k
  induction k with
  | zero =>
    intro M _ _ E _ _ _ _ _ ι _ hι _ _
    exact ⟨E 0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, hι,
      trivial⟩
  | succ k ih =>
    intro M _ _ E _ _ _ _ _ ι d hι hex0 hex
    let u' : (E 0 ⧸ ι.range) →ₗ[A] E 1 :=
      Submodule.liftQ ι.range (d ⟨0, Nat.zero_lt_succ k⟩) (by
        rintro _ ⟨m, rfl⟩; exact (hex0 (Nat.zero_lt_succ k)).apply_apply_eq_zero m)
    have hu' : Function.Injective u' := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((hex0 (Nat.zero_lt_succ k) x).mp hq)
    refine ⟨E 0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, hι,
      ih (E 0 ⧸ ι.range) (fun j => E j.succ) u' (fun j => d j.succ) hu' ?_ ?_⟩
    · intro hk y; constructor
      · intro hy
        obtain ⟨x, hx⟩ := (hex 0 (by omega) y).mp hy
        exact ⟨ι.range.mkQ x, hx⟩
      · rintro ⟨q, rfl⟩
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        exact (hex 0 (by omega)).apply_apply_eq_zero x
    · intro j hj; exact hex (j + 1) (by omega)

/-! ### Covariant dimension shifting for `Ext^i(X, C_0)` -/

lemma ext_vanish_of_inj_coresol {R : Type u} [Ring R] (X : ModuleCat.{u} R) :
    ∀ (m : ℕ) (E : Fin (m + 2) → Type u) [∀ j, AddCommGroup (E j)] [∀ j, Module R (E j)]
      [∀ j, Module.Injective R (E j)]
      (C : Type u) [AddCommGroup C] [Module R C]
      (ι : C →ₗ[R] E 0) (d : ∀ j : Fin (m + 1), E j.castSucc →ₗ[R] E j.succ),
      Function.Injective ι →
      Function.Exact ι (d 0) →
      (∀ (j : ℕ) (hj : j + 1 < m + 1), Function.Exact (d ⟨j, by omega⟩) (d ⟨j + 1, hj⟩)) →
      (∀ (j : ℕ) (hj : j + 1 < m + 1),
        Function.Exact
          (fun α : X →ₗ[R] E ⟨j, by omega⟩ => (d ⟨j, by omega⟩).comp α)
          (fun β : X →ₗ[R] E ⟨j + 1, by omega⟩ => (d ⟨j + 1, hj⟩).comp β)) →
      ∀ (i : ℕ), 1 ≤ i → i ≤ m →
        Subsingleton (Abelian.Ext.{u} X (ModuleCat.of R C) i) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ i hi1 hi0; omega
  | succ m ih =>
    intro E _ _ _ C _ _ ι d hι hex0 hex hHom i hi1 him
    let C1 := E 0 ⧸ ι.range
    let π : E 0 →ₗ[R] C1 := ι.range.mkQ
    let ι1 : C1 →ₗ[R] E 1 := Submodule.liftQ ι.range (d 0) (by
      rintro _ ⟨c, rfl⟩; exact hex0.apply_apply_eq_zero c)
    have hι1 : Function.Injective ι1 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((hex0 x).mp hq)
    haveI : Injective (ModuleCat.of R (E 0)) := cat_injective_of_module (E 0)
    have hSES : (ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom π)
        (ModuleCat.hom_ext (LinearMap.ext fun c =>
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨c, rfl⟩))).ShortExact :=
      moduleCat_shortExact_of ι π hι (Submodule.mkQ_surjective _)
        (fun y => by change y ∈ ι.range.mkQ.ker ↔ y ∈ ι.range; rw [Submodule.ker_mkQ])
    cases i with
    | zero => omega
    | succ i' =>
      cases i' with
      | zero =>
        -- `i = 1`: show every `f : X →ₗ[R] C1` lifts to `E 0` using `hHom 0`.
        refine (ext_subsingleton_shift_inj_one hSES X).mpr fun f => ?_
        have hcomp0 : (d ⟨1, by omega⟩).comp (ι1.comp f.hom) = 0 := by
          ext x
          obtain ⟨e, he⟩ := Submodule.mkQ_surjective _ (f.hom x)
          change d ⟨1, by omega⟩ (ι1 (f.hom x)) = 0
          rw [← he]
          exact (hex 0 (by omega)).apply_apply_eq_zero e
        obtain ⟨g, hg⟩ := (hHom 0 (by omega) (ι1.comp f.hom)).mp hcomp0
        refine ⟨ModuleCat.ofHom g, ModuleCat.hom_ext (LinearMap.ext fun x => hι1 ?_)⟩
        exact LinearMap.congr_fun hg x
      | succ i'' =>
        have hsubC1 : Subsingleton (Abelian.Ext.{u} X (ModuleCat.of R C1) (i'' + 1)) := by
          refine ih (fun j => E j.succ) C1 ι1 (fun j => d j.succ) hι1 ?_ ?_ ?_ (i'' + 1)
            (Nat.succ_pos i'') (by omega)
          · intro y; constructor
            · intro hy
              obtain ⟨x, hx⟩ := (hex 0 (by omega) y).mp hy
              exact ⟨π x, hx⟩
            · rintro ⟨q, rfl⟩
              obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
              exact (hex 0 (by omega)).apply_apply_eq_zero x
          · intro j hj; exact hex (j + 1) (by omega)
          · intro j hj; exact hHom (j + 1) (by omega)
        exact (ext_subsingleton_shift_inj_right hSES X (Nat.succ_pos i'')).mpr hsubC1

/-! ### Clean wrapper types for `End_{Aᵐᵒᵖ}(Jtot)` and `Hom_{Aᵐᵒᵖ}(J j, Jtot)` -/

/-- Wrapper for `J →ₗ[R] J` avoiding `LinearMap.module` vs `Algebra.toModule` diamonds. -/
structure EndOp (R : Type u) [Ring R] (J : Type u) [AddCommGroup J] [Module R J] : Type u where
  val : J →ₗ[R] J

instance {R J : Type u} [Ring R] [AddCommGroup J] [Module R J] : AddCommGroup (EndOp R J) where
  zero := ⟨0⟩
  neg f := ⟨-f.val⟩
  add f g := ⟨f.val + g.val⟩
  sub f g := ⟨f.val - g.val⟩
  nsmul k f := ⟨k • f.val⟩
  zsmul k f := ⟨k • f.val⟩
  add_assoc _ _ _ := congrArg EndOp.mk (add_assoc _ _ _)
  zero_add _ := congrArg EndOp.mk (zero_add _)
  add_zero _ := congrArg EndOp.mk (add_zero _)
  neg_add_cancel _ := congrArg EndOp.mk (neg_add_cancel _)
  add_comm _ _ := congrArg EndOp.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg EndOp.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg EndOp.mk (zero_nsmul _)
  nsmul_succ k f := congrArg EndOp.mk (succ_nsmul f.val k)
  zsmul_zero' _ := congrArg EndOp.mk (zero_zsmul _)
  zsmul_succ' k f := congrArg EndOp.mk (SubNegMonoid.zsmul_succ' k f.val)
  zsmul_neg' k f := congrArg EndOp.mk (SubNegMonoid.zsmul_neg' k f.val)

instance {R J : Type u} [Ring R] [AddCommGroup J] [Module R J] : Ring (EndOp R J) where
  one := ⟨LinearMap.id⟩
  mul f g := ⟨f.val.comp g.val⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  zero_mul _ := congrArg EndOp.mk (LinearMap.zero_comp _)
  mul_zero _ := congrArg EndOp.mk (LinearMap.comp_zero _)
  left_distrib a b c := congrArg EndOp.mk (LinearMap.ext fun x => map_add a.val (b.val x) (c.val x))
  right_distrib _ _ _ := congrArg EndOp.mk (LinearMap.ext fun _ => rfl)

instance {R J : Type u} [Ring R] [AddCommGroup J] [Module R J] : Module (EndOp R J) J where
  smul b x := b.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero b := map_zero b.val
  smul_add b x y := map_add b.val x y
  add_smul _ _ _ := rfl
  zero_smul x := by change (0 : J →ₗ[R] J) x = 0; rfl

instance {K₀ R J : Type u} [Field K₀] [Ring R] [Algebra K₀ R]
    [AddCommGroup J] [Module R J] : Algebra K₀ (EndOp R J) where
  smul := fun c b =>
    ⟨{ toFun := fun x => algebraMap K₀ R c • b.val x
       map_add' := fun x y => by rw [map_add, smul_add]
       map_smul' := fun r x => by
         change algebraMap K₀ R c • b.val (r • x) = r • (algebraMap K₀ R c • b.val x)
         rw [b.val.map_smul, ← mul_smul, ← mul_smul, Algebra.commutes] }⟩
  algebraMap :=
    { toFun := fun c =>
        ⟨{ toFun := fun x => algebraMap K₀ R c • x
           map_add' := fun x y => smul_add _ x y
           map_smul' := fun r x => by
             change algebraMap K₀ R c • (r • x) = r • (algebraMap K₀ R c • x)
             rw [← mul_smul, ← mul_smul, Algebra.commutes] }⟩
      map_one' := congrArg EndOp.mk (LinearMap.ext fun x => by
        change algebraMap K₀ R 1 • x = x; rw [map_one, one_smul])
      map_mul' := fun c1 c2 => congrArg EndOp.mk (LinearMap.ext fun x => by
        change algebraMap K₀ R (c1 * c2) • x = algebraMap K₀ R c1 • (algebraMap K₀ R c2 • x)
        rw [map_mul, mul_smul])
      map_zero' := congrArg EndOp.mk (LinearMap.ext fun x => by
        change algebraMap K₀ R 0 • x = 0; rw [map_zero, zero_smul])
      map_add' := fun c1 c2 => congrArg EndOp.mk (LinearMap.ext fun x => by
        change algebraMap K₀ R (c1 + c2) • x = algebraMap K₀ R c1 • x + algebraMap K₀ R c2 • x
        rw [map_add, add_smul]) }
  commutes' c b := congrArg EndOp.mk (LinearMap.ext fun x => by
    change algebraMap K₀ R c • b.val x = b.val (algebraMap K₀ R c • x)
    exact (b.val.map_smul (algebraMap K₀ R c) x).symm)
  smul_def' _ _ := rfl

/-- Wrapper for `X →ₗ[R] J` with left `EndOp R J`-action, free of TC diamonds. -/
structure QMod (R : Type u) [Ring R] (J X : Type u) [AddCommGroup J] [Module R J]
    [AddCommGroup X] [Module R X] : Type u where
  val : X →ₗ[R] J

instance {R J X : Type u} [Ring R] [AddCommGroup J] [Module R J] [AddCommGroup X] [Module R X] :
    AddCommGroup (QMod R J X) where
  zero := ⟨0⟩
  neg f := ⟨-f.val⟩
  add f g := ⟨f.val + g.val⟩
  sub f g := ⟨f.val - g.val⟩
  nsmul k f := ⟨k • f.val⟩
  zsmul k f := ⟨k • f.val⟩
  add_assoc _ _ _ := congrArg QMod.mk (add_assoc _ _ _)
  zero_add _ := congrArg QMod.mk (zero_add _)
  add_zero _ := congrArg QMod.mk (add_zero _)
  neg_add_cancel _ := congrArg QMod.mk (neg_add_cancel _)
  add_comm _ _ := congrArg QMod.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg QMod.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg QMod.mk (zero_nsmul _)
  nsmul_succ k f := congrArg QMod.mk (succ_nsmul f.val k)
  zsmul_zero' _ := congrArg QMod.mk (zero_zsmul _)
  zsmul_succ' k f := congrArg QMod.mk (SubNegMonoid.zsmul_succ' k f.val)
  zsmul_neg' k f := congrArg QMod.mk (SubNegMonoid.zsmul_neg' k f.val)

instance {R J X : Type u} [Ring R] [AddCommGroup J] [Module R J] [AddCommGroup X] [Module R X] :
    Module (EndOp R J) (QMod R J X) where
  smul b φ := ⟨b.val.comp φ.val⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero b := congrArg QMod.mk (LinearMap.comp_zero b.val)
  smul_add b φ ψ := congrArg QMod.mk (LinearMap.ext fun x => map_add b.val (φ.val x) (ψ.val x))
  add_smul _ _ _ := rfl
  zero_smul φ := congrArg QMod.mk (LinearMap.zero_comp φ.val)

instance {K₀ R J X : Type u} [Field K₀] [Ring R] [Algebra K₀ R]
    [AddCommGroup J] [Module R J] [AddCommGroup X] [Module R X] :
    Module K₀ (QMod R J X) :=
  kModL K₀ (EndOp R J) (QMod R J X)

instance {K₀ R J X : Type u} [Field K₀] [Ring R] [Algebra K₀ R]
    [AddCommGroup J] [Module R J] [AddCommGroup X] [Module R X] :
    IsScalarTower K₀ (EndOp R J) (QMod R J X) :=
  kModL_tower K₀ (EndOp R J) (QMod R J X)

/-! ### Main theorem: Müller's theorem -/

theorem hasLeftDomCoresol_of_right [FiniteDimensional K₀ A] {n : ℕ} (hn : 2 ≤ n)
    (hR : HasRightDomCoresol (A := A) n Aᵐᵒᵖ) :
    HasLeftDomCoresol (A := A) n A := by
  let m := n - 2
  have hnm : n = m + 2 := by omega
  rw [hnm] at hR ⊢
  obtain ⟨J, iAG, iM, hJf, hJp, hJi, ι, d, hι, hex0, hex⟩ := unpack_rightDomCoresol (m + 1) Aᵐᵒᵖ hR
  letI := iAG; letI := iM; letI := hJf; letI := hJp; letI := hJi
  let Jtot : Type u := ∀ j : Fin (m + 2), J j
  haveI : Module.Finite Aᵐᵒᵖ Jtot := finite_pi_mod J
  haveI : Module.Projective Aᵐᵒᵖ Jtot := projective_pi_mod J
  haveI : Module.Injective Aᵐᵒᵖ Jtot :=
    @Module.Injective.pi Aᵐᵒᵖ _ (Fin (m + 2)) J _ _ _ hJi
  letI := kModR K₀ A Jtot; haveI := kModR_tower K₀ A Jtot
  haveI : Module.Finite K₀ Jtot := (finite_k_iff_finite_Aop (K₀ := K₀) Jtot).mpr inferInstance
  -- Define `B = EndOp Aᵐᵒᵖ Jtot`.
  let B : Type u := EndOp Aᵐᵒᵖ Jtot
  haveI : FiniteDimensional K₀ B := by
    let incl : B →ₗ[K₀] (Jtot →ₗ[K₀] Jtot) :=
      { toFun := fun b =>
          { toFun := b.val, map_add' := b.val.map_add'
            map_smul' := fun c x => b.val.map_smul (algebraMap K₀ Aᵐᵒᵖ c) x }
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
    have hinj : Function.Injective incl := fun b1 b2 h =>
      congrArg EndOp.mk (LinearMap.ext fun x => LinearMap.congr_fun h x)
    exact Module.Finite.of_injective incl hinj
  haveI : FiniteDimensional K₀ Bᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K₀)
  haveI : IsNoetherianRing Bᵐᵒᵖ := isNoetherianRing_of_fd_gen (K₀ := K₀)
  haveI : IsScalarTower K₀ B Jtot := ⟨fun _ _ _ => rfl⟩
  haveI : SMulCommClass Aᵐᵒᵖ B Jtot := ⟨fun a b x => (b.val.map_smul a x).symm⟩
  -- Define `Q j := QMod Aᵐᵒᵖ Jtot (J j)` with left `B`-action.
  let Q : Fin (m + 2) → Type u := fun j => QMod Aᵐᵒᵖ Jtot (J j)
  let πj : ∀ j : Fin (m + 2), Jtot →ₗ[Aᵐᵒᵖ] J j := fun j => LinearMap.proj j
  let ιj : ∀ j : Fin (m + 2), J j →ₗ[Aᵐᵒᵖ] Jtot := fun j => LinearMap.single Aᵐᵒᵖ J j
  -- Each `Q j` is a direct summand of `B` as a left `B`-module.
  let embQ : ∀ j : Fin (m + 2), Q j →ₗ[B] B := fun j =>
    { toFun := fun φ => ⟨φ.val.comp (πj j)⟩
      map_add' := fun _ _ => congrArg EndOp.mk (LinearMap.ext fun _ => rfl)
      map_smul' := fun _ _ => rfl }
  let retQ : ∀ j : Fin (m + 2), B →ₗ[B] Q j := fun j =>
    { toFun := fun b => ⟨b.val.comp (ιj j)⟩
      map_add' := fun _ _ => congrArg QMod.mk (LinearMap.ext fun _ => rfl)
      map_smul' := fun _ _ => rfl }
  have hretQ : ∀ (j : Fin (m + 2)) (φ : Q j), retQ j (embQ j φ) = φ := fun j φ =>
    congrArg QMod.mk (LinearMap.ext fun x => congrArg φ.val (Pi.single_eq_same j x))
  -- `DualL K₀ B (Q j)` is a finite injective right `B`-module (retract of `DualL K₀ B B`).
  haveI : ∀ j, Module.Finite K₀ (Q j) := fun j =>
    let retQk : B →ₗ[K₀] Q j :=
      { toFun := retQ j
        map_add' := (retQ j).map_add'
        map_smul' := fun c b => (retQ j).map_smul (algebraMap K₀ B c) b }
    Module.Finite.of_surjective retQk (fun φ => ⟨embQ j φ, hretQ j φ⟩)
  haveI : ∀ j, Module.Finite Bᵐᵒᵖ (DualL K₀ B (Q j)) := fun j => by
    haveI : Module.Finite K₀ (DualL K₀ B (Q j)) := finite_dualL (K₀ := K₀) (A := B) (M := Q j)
    exact Module.Finite.of_restrictScalars_finite K₀ Bᵐᵒᵖ (DualL K₀ B (Q j))
  haveI : ∀ j, Module.Injective Bᵐᵒᵖ (DualL K₀ B (Q j)) := fun j =>
    injective_of_retract (dualLMap (retQ j)) (dualLMap (embQ j))
      (fun ψ => LinearMap.ext fun φ => congrArg ψ (hretQ j φ))
    (hN := dualLReg_injective (K₀ := K₀) (B := B))
  -- Maps `ε : Q 0 →ₗ[B] Jtot` and `dq j : Q j.succ →ₗ[B] Q j.castSucc`.
  let ε : Q 0 →ₗ[B] Jtot :=
    { toFun := fun φ => φ.val (ι 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let dq : ∀ j : Fin (m + 1), Q j.succ →ₗ[B] Q j.castSucc := fun j =>
    { toFun := fun φ => ⟨φ.val.comp (d j)⟩
      map_add' := fun _ _ => congrArg QMod.mk (LinearMap.ext fun _ => rfl)
      map_smul' := fun _ _ => rfl }
  have hε_surj : Function.Surjective ε := fun y => by
    let ψ : Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] Jtot :=
      { toFun := fun a => a • y
        map_add' := fun a1 a2 => add_smul a1 a2 y
        map_smul' := fun a1 a2 => mul_smul a1 a2 y }
    obtain ⟨φ, hφ⟩ := (inferInstance : Module.Injective Aᵐᵒᵖ Jtot).out ι hι ψ
    exact ⟨⟨φ⟩, by change φ (ι 1) = y; rw [hφ 1]; exact one_smul Aᵐᵒᵖ y⟩
  have hq_ex0 : Function.Exact (dq 0) ε := fun φ => by
    constructor
    · intro hφ0
      have hvan : ∀ a : Aᵐᵒᵖ, φ.val (ι a) = 0 := fun a => by
        have ha : ι a = a • ι 1 := by rw [← ι.map_smul, smul_eq_mul, mul_one]
        rw [ha, show φ.val (a • ι 1) = a • φ.val (ι 1) from φ.val.map_smul a (ι 1),
            show φ.val (ι 1) = 0 from hφ0, smul_zero]
      let eD : (J 0 ⧸ (d 0).ker) ≃ₗ[Aᵐᵒᵖ] (d 0).range := (d 0).quotKerEquivRange
      let φbar : (J 0 ⧸ (d 0).ker) →ₗ[Aᵐᵒᵖ] Jtot :=
        Submodule.liftQ (d 0).ker φ.val fun x hx => by
          obtain ⟨a, rfl⟩ := (hex0 (Nat.succ_pos m) x).mp hx; exact hvan a
      obtain ⟨ψ, hψ⟩ := (inferInstance : Module.Injective Aᵐᵒᵖ Jtot).out (d 0).range.subtype
        Subtype.val_injective (φbar.comp eD.symm.toLinearMap)
      refine ⟨⟨ψ⟩, congrArg QMod.mk (LinearMap.ext fun x => ?_)⟩
      change ψ (d 0 x) = φ.val x
      have h1 := hψ ⟨d 0 x, ⟨x, rfl⟩⟩
      change ψ (d 0 x) = φbar (eD.symm ⟨d 0 x, ⟨x, rfl⟩⟩) at h1
      rw [show eD.symm ⟨d 0 x, ⟨x, rfl⟩⟩ = (d 0).ker.mkQ x from
        eD.symm_apply_eq.mpr rfl] at h1
      exact h1
    · rintro ⟨ψ, rfl⟩
      change ψ.val (d 0 (ι 1)) = 0
      rw [show d 0 (ι 1) = 0 from (hex0 (Nat.succ_pos m)).apply_apply_eq_zero 1, map_zero]
  have hq_ex : ∀ (j : ℕ) (hj : j + 1 < m + 1),
      Function.Exact (dq ⟨j + 1, hj⟩) (dq ⟨j, by omega⟩) := fun j hj φ => by
    constructor
    · intro hφ0
      let dj1 := d ⟨j + 1, hj⟩
      let eD : (J ⟨j + 1, Nat.lt_succ_of_lt hj⟩ ⧸ dj1.ker) ≃ₗ[Aᵐᵒᵖ] dj1.range := dj1.quotKerEquivRange
      let φbar : (J ⟨j + 1, Nat.lt_succ_of_lt hj⟩ ⧸ dj1.ker) →ₗ[Aᵐᵒᵖ] Jtot :=
        Submodule.liftQ dj1.ker φ.val fun x hx => by
          obtain ⟨z, rfl⟩ := (hex j hj x).mp hx
          exact LinearMap.congr_fun (congrArg QMod.val hφ0) z
      obtain ⟨ψ, hψ⟩ := (inferInstance : Module.Injective Aᵐᵒᵖ Jtot).out dj1.range.subtype
        Subtype.val_injective (φbar.comp eD.symm.toLinearMap)
      refine ⟨⟨ψ⟩, congrArg QMod.mk (LinearMap.ext fun x => ?_)⟩
      change ψ (dj1 x) = φ.val x
      have h1 := hψ ⟨dj1 x, ⟨x, rfl⟩⟩
      change ψ (dj1 x) = φbar (eD.symm ⟨dj1 x, ⟨x, rfl⟩⟩) at h1
      rw [show eD.symm ⟨dj1 x, ⟨x, rfl⟩⟩ = dj1.ker.mkQ x from
        eD.symm_apply_eq.mpr rfl] at h1
      exact h1
    · rintro ⟨ψ, rfl⟩; exact congrArg QMod.mk (LinearMap.ext fun x => by
        change ψ.val (d ⟨j + 1, hj⟩ (d ⟨j, by omega⟩ x)) = 0
        rw [(hex j hj).apply_apply_eq_zero x, map_zero])
  -- Define `T := DualL K₀ B Jtot` with commuting left `A`-action `(a • φ)(x) = φ(op a • x)`.
  let T : Type u := DualL K₀ B Jtot
  letI : Module A T :=
    { smul := fun a φ =>
        { toFun := fun x => φ (MulOpposite.op a • x)
          map_add' := fun x y => by rw [smul_add, map_add]
          map_smul' := fun c x => by
            change φ (MulOpposite.op a • (algebraMap K₀ Aᵐᵒᵖ c • x)) =
              c • φ (MulOpposite.op a • x)
            rw [← mul_smul, ← Algebra.commutes, mul_smul,
                show algebraMap K₀ Aᵐᵒᵖ c • (MulOpposite.op a • x) = c • (MulOpposite.op a • x) from
                  algebraMap_smul Aᵐᵒᵖ c (MulOpposite.op a • x)]
            exact map_smul φ c (MulOpposite.op a • x) }
      one_smul := fun φ => LinearMap.ext fun x => by
        change φ ((1 : Aᵐᵒᵖ) • x) = φ x; rw [one_smul]
      mul_smul := fun a1 a2 φ => LinearMap.ext fun x => by
        change φ (MulOpposite.op (a1 * a2) • x) = φ (MulOpposite.op a2 • (MulOpposite.op a1 • x))
        rw [MulOpposite.op_mul, mul_smul]
      smul_zero := fun _ => LinearMap.ext fun _ => rfl
      smul_add := fun _ _ _ => LinearMap.ext fun _ => rfl
      add_smul := fun a1 a2 φ => LinearMap.ext fun x => by
        change φ (MulOpposite.op (a1 + a2) • x) =
          φ (MulOpposite.op a1 • x) + φ (MulOpposite.op a2 • x)
        rw [MulOpposite.op_add, add_smul, map_add]
      zero_smul := fun φ => LinearMap.ext fun x => by
        change φ ((0 : Aᵐᵒᵖ) • x) = 0; rw [zero_smul, map_zero] }
  haveI : SMulCommClass A Bᵐᵒᵖ T := ⟨fun a b φ => LinearMap.ext fun x => by
    change φ (b.unop.val (MulOpposite.op a • x)) = φ (MulOpposite.op a • b.unop.val x)
    rw [b.unop.val.map_smul]⟩
  haveI : SMulCommClass Bᵐᵒᵖ A T := SMulCommClass.symm A Bᵐᵒᵖ T
  haveI : Module.Finite K₀ T := finite_dualL (K₀ := K₀) (A := B) (M := Jtot)
  haveI : Module.Finite Bᵐᵒᵖ T :=
    Module.Finite.of_restrictScalars_finite K₀ Bᵐᵒᵖ T
  -- `T` is a finite projective-injective left `A`-module (since `T ≃ₗ[A] DualR K₀ A Jtot`).
  let eTR : T ≃ₗ[A] DualR K₀ A Jtot :=
    { toFun := fun φ => φ, invFun := fun φ => φ
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  haveI : Module.Finite A T := by
    haveI : Module.Finite K₀ (DualR K₀ A Jtot) := finite_dualR (K₀ := K₀) (A := A) (N := Jtot)
    haveI : Module.Finite A (DualR K₀ A Jtot) :=
      Module.Finite.of_restrictScalars_finite K₀ A (DualR K₀ A Jtot)
    exact Module.Finite.equiv eTR.symm
  haveI : Module.Injective A T := by
    obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ Jtot
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
    have hDR : Module.Injective A (DualR K₀ A (Fin r → Aᵐᵒᵖ)) := by
      let iso : DualR K₀ A (Fin r → Aᵐᵒᵖ) ≃ₗ[A] (Fin r → DualR K₀ A Aᵐᵒᵖ) :=
        { toFun := fun φ j =>
            { toFun := fun x => φ (Pi.single j x)
              map_add' := fun x y => by rw [Pi.single_add, map_add]
              map_smul' := fun c x => by rw [Pi.single_smul, map_smul]; rfl }
          invFun := fun ψ =>
            { toFun := fun v => ∑ j : Fin r, ψ j (v j)
              map_add' := fun u v => by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => map_add (ψ j) (u j) (v j)
              map_smul' := fun c v => by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun j _ => map_smul (ψ j) c (v j) }
          left_inv := fun φ => LinearMap.ext fun v => by
            have hv : v = ∑ j : Fin r, Pi.single j (v j) := funext fun k => by
              rw [Finset.sum_apply, Finset.sum_eq_single k]
              · simp
              · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            change ∑ j : Fin r, φ (Pi.single j (v j)) = φ v
            conv_rhs => rw [hv, map_sum]
          right_inv := fun ψ => funext fun j => LinearMap.ext fun x => by
            change ∑ k : Fin r, ψ k (Pi.single (M := fun _ => Aᵐᵒᵖ) j x k) = ψ j x
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hk; rw [Pi.single_eq_of_ne hk]; exact map_zero (ψ k)
            · intro hj; exact absurd (Finset.mem_univ j) hj
          map_add' := fun _ _ => funext fun _ => LinearMap.ext fun _ => rfl
          map_smul' := fun a φ => funext fun j => LinearMap.ext fun x => by
            change φ (MulOpposite.op a • Pi.single j x) = φ (Pi.single j (MulOpposite.op a • x))
            rw [Pi.single_smul] }
      haveI := @Module.Injective.pi A _ (Fin r) (fun _ => DualR K₀ A Aᵐᵒᵖ) _ _ _
        (fun _ => dualReg_injective (K₀ := K₀) (A := A))
      exact injective_of_retract iso.toLinearMap iso.symm.toLinearMap (iso.left_inv)
    have hDR_Jtot : Module.Injective A (DualR K₀ A Jtot) :=
      @injective_of_retract A _ (DualR K₀ A Jtot) (DualR K₀ A (Fin r → Aᵐᵒᵖ)) _ _ _ _ hDR
        (dualRMap p) (dualRMap s)
        (fun φ => LinearMap.ext fun x => congrArg φ (LinearMap.congr_fun hs x))
    exact @injective_of_retract A _ T (DualR K₀ A Jtot) _ _ _ _ hDR_Jtot
      eTR.toLinearMap eTR.symm.toLinearMap eTR.left_inv
  haveI : Module.Projective A T := by
    haveI : FiniteDimensional K₀ Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K₀)
    obtain ⟨s, ιD, hιD⟩ := exists_embed_dualReg_pow (K₀ := K₀) (A := Aᵐᵒᵖ) Jtot
    let eDAA : DualR K₀ Aᵐᵒᵖ (Aᵐᵒᵖ)ᵐᵒᵖ ≃ₗ[Aᵐᵒᵖ] DualL K₀ A A :=
      { toFun := fun φ =>
          { toFun := fun a => φ (MulOpposite.op (MulOpposite.op a))
            map_add' := fun _ _ => by simp [map_add]
            map_smul' := fun _ _ => by simp [map_smul] }
        invFun := fun ψ =>
          { toFun := fun x => ψ x.unop.unop
            map_add' := fun _ _ => by simp [map_add]
            map_smul' := fun _ _ => by simp [map_smul] }
        left_inv := fun _ => LinearMap.ext fun _ => rfl
        right_inv := fun _ => LinearMap.ext fun _ => rfl
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
    let emb : Jtot →ₗ[Aᵐᵒᵖ] (Fin s → DualL K₀ A A) :=
      { toFun := fun x i => eDAA (ιD x i)
        map_add' := fun x y => funext fun i => by
          rw [map_add]; exact map_add eDAA (ιD x i) (ιD y i)
        map_smul' := fun a x => funext fun i => by
          rw [map_smul]; exact map_smul eDAA a (ιD x i) }
    have hemb : Function.Injective emb := fun x y h =>
      hιD (funext fun i => eDAA.injective (congrFun h i))
    obtain ⟨ret, hret'⟩ := (inferInstance : Module.Injective Aᵐᵒᵖ Jtot).out emb hemb LinearMap.id
    have hret : ∀ x, ret (emb x) = x := hret'
    let mkEv : DualR K₀ A (Fin s → DualL K₀ A A) → Fin s → (DualL K₀ A A →ₗ[K₀] K₀) :=
      fun φ i =>
        { toFun := fun ψ => φ (Pi.single i ψ)
          map_add' := fun x y => by rw [Pi.single_add, map_add]
          map_smul' := fun c x => by rw [Pi.single_smul, map_smul]; rfl }
    let evA := evalDualLEquiv (K₀ := K₀) (A := A) A
    let eDFin : DualR K₀ A (Fin s → DualL K₀ A A) ≃ₗ[A] (Fin s → A) :=
      { toFun := fun φ i => evA.symm (mkEv φ i)
        invFun := fun v =>
          { toFun := fun f => ∑ i : Fin s, f i (v i)
            map_add' := fun f g => by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => rfl
            map_smul' := fun c f => by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => rfl }
        left_inv := fun φ => LinearMap.ext fun f => by
          have hf : f = ∑ i : Fin s, Pi.single i (f i) := funext fun k => by
            rw [Finset.sum_apply, Finset.sum_eq_single k]
            · simp
            · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          change ∑ i : Fin s, f i (evA.symm (mkEv φ i)) = φ f
          have hterm : ∀ i : Fin s, f i (evA.symm (mkEv φ i)) = φ (Pi.single i (f i)) := fun i =>
            LinearMap.congr_fun (evA.apply_symm_apply (mkEv φ i)) (f i)
          rw [Finset.sum_congr rfl fun i _ => hterm i]
          conv_rhs => rw [hf, map_sum]
        right_inv := fun v => funext fun i => by
          apply evA.injective
          refine LinearMap.ext fun ψ => ?_
          let fv : DualR K₀ A (Fin s → DualL K₀ A A) :=
            { toFun := fun f => ∑ j : Fin s, f j (v j)
              map_add' := fun f g => by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => rfl
              map_smul' := fun c f => by
                rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => rfl }
          have h1 : evA (evA.symm (mkEv fv i)) ψ = mkEv fv i ψ :=
            congrArg (fun f : DualR K₀ A (DualL K₀ A A) => f ψ) (evA.apply_symm_apply (mkEv fv i))
          refine h1.trans ?_
          change ∑ k : Fin s, Pi.single (M := fun _ => DualL K₀ A A) i ψ k (v k) = ψ (v i)
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; rw [Pi.single_eq_of_ne hk]; rfl
          · intro hi; exact absurd (Finset.mem_univ i) hi
        map_add' := fun φ1 φ2 => funext fun i => by
          apply evA.injective
          refine LinearMap.ext fun ψ => ?_
          have h1 : evA (evA.symm (mkEv (φ1 + φ2) i)) ψ = mkEv (φ1 + φ2) i ψ :=
            congrArg (fun f : DualR K₀ A (DualL K₀ A A) => f ψ) (evA.apply_symm_apply _)
          have h2 : evA (evA.symm (mkEv φ1 i)) ψ = mkEv φ1 i ψ :=
            congrArg (fun f : DualR K₀ A (DualL K₀ A A) => f ψ) (evA.apply_symm_apply _)
          have h3 : evA (evA.symm (mkEv φ2 i)) ψ = mkEv φ2 i ψ :=
            congrArg (fun f : DualR K₀ A (DualL K₀ A A) => f ψ) (evA.apply_symm_apply _)
          change evA (evA.symm (mkEv (φ1 + φ2) i)) ψ =
            evA (evA.symm (mkEv φ1 i) + evA.symm (mkEv φ2 i)) ψ
          rw [h1, map_add]
          change mkEv (φ1 + φ2) i ψ = evA (evA.symm (mkEv φ1 i)) ψ + evA (evA.symm (mkEv φ2 i)) ψ
          rw [h2, h3]; rfl
        map_smul' := fun a φ => funext fun i => by
          apply evA.injective
          refine LinearMap.ext fun ψ => ?_
          have h1 : evA (evA.symm (mkEv (a • φ) i)) ψ = mkEv (a • φ) i ψ :=
            congrArg (fun f : DualR K₀ A (DualL K₀ A A) => f ψ) (evA.apply_symm_apply _)
          have h2 : evA (evA.symm (mkEv φ i)) (MulOpposite.op a • ψ) =
              mkEv φ i (MulOpposite.op a • ψ) :=
            congrArg (fun f : DualR K₀ A (DualL K₀ A A) => f (MulOpposite.op a • ψ))
              (evA.apply_symm_apply _)
          change evA (evA.symm (mkEv (a • φ) i)) ψ = evA (a • evA.symm (mkEv φ i)) ψ
          rw [h1, map_smul]
          change φ (MulOpposite.op a • Pi.single i ψ) =
            evA (evA.symm (mkEv φ i)) (MulOpposite.op a • ψ)
          have hps : MulOpposite.op a • Pi.single (M := fun _ => DualL K₀ A A) i ψ =
              Pi.single (M := fun _ => DualL K₀ A A) i (MulOpposite.op a • ψ) :=
            funext fun k => by
              by_cases hk : k = i
              · subst hk; simp
              · simp [Pi.single_eq_of_ne hk]
          rw [hps, h2]; rfl }
    exact Module.Projective.of_split
      (eDFin.toLinearMap.comp ((dualRMap ret).comp eTR.toLinearMap))
      (eTR.symm.toLinearMap.comp ((dualRMap emb).comp eDFin.symm.toLinearMap))
      (LinearMap.ext fun φ => LinearMap.ext fun x => by
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
        rw [eDFin.symm_apply_apply]
        change φ (ret (emb x)) = φ x; rw [hret x])
  -- Helper equivalence `Hom_{Bᵐᵒᵖ}(T, DualL K₀ B (Q j)) ≃ₗ[K₀] J j`.
  let mkEval : ∀ {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M],
      (T →ₗ[Bᵐᵒᵖ] DualL K₀ B (QMod Aᵐᵒᵖ Jtot M)) → (M →ₗ[Aᵐᵒᵖ] Jtot) → (DualL K₀ B Jtot →ₗ[K₀] K₀) :=
    fun α ψ =>
      { toFun := fun φ => α φ ⟨ψ⟩
        map_add' := fun φ1 φ2 => by rw [map_add]; rfl
        map_smul' := fun c φ => by
          have h1 := α.map_smul (algebraMap K₀ Bᵐᵒᵖ c) φ
          change α (c • φ) ⟨ψ⟩ = c • α φ ⟨ψ⟩
          rw [show c • φ = algebraMap K₀ Bᵐᵒᵖ c • φ from (algebraMap_smul Bᵐᵒᵖ c φ).symm, h1]
          change α φ (algebraMap K₀ B c • ⟨ψ⟩) = c • α φ ⟨ψ⟩
          rw [algebraMap_smul, map_smul] }
  letI : ∀ j, Module K₀ (J j) := fun j => kModR K₀ A (J j)
  let evJ := evalDualLEquiv (K₀ := K₀) (A := B) Jtot
  let evQ : ∀ j : Fin (m + 2), (T →ₗ[Bᵐᵒᵖ] DualL K₀ B (Q j)) ≃ₗ[K₀] J j := fun j =>
    let toJ : (T →ₗ[Bᵐᵒᵖ] DualL K₀ B (Q j)) → J j := fun α =>
      πj j (evJ.symm (mkEval α (ιj j)))
    let fromJ : J j → (T →ₗ[Bᵐᵒᵖ] DualL K₀ B (Q j)) := fun y =>
      { toFun := fun φ =>
          { toFun := fun ψ => φ (ψ.val y)
            map_add' := fun ψ1 ψ2 => map_add φ (ψ1.val y) (ψ2.val y)
            map_smul' := fun c ψ => by
              change φ (algebraMap K₀ Aᵐᵒᵖ c • ψ.val y) = c • φ (ψ.val y)
              rw [algebraMap_smul Aᵐᵒᵖ c (ψ.val y)]; exact map_smul φ c (ψ.val y) }
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
    { toFun := toJ
      invFun := fromJ
      left_inv := fun α => LinearMap.ext fun φ => LinearMap.ext fun ψ => by
        let b : B := embQ j ψ
        have hb : b • (⟨ιj j⟩ : Q j) = ψ :=
          congrArg QMod.mk (LinearMap.ext fun x => congrArg ψ.val (Pi.single_eq_same j x))
        have h1 : α φ ψ = α (MulOpposite.op b • φ) ⟨ιj j⟩ := by
          rw [α.map_smul (MulOpposite.op b) φ]
          change α φ ψ = α φ (b • ⟨ιj j⟩); rw [hb]
        change (MulOpposite.op b • φ) (evJ.symm (mkEval α (ιj j))) = α φ ψ
        rw [h1]
        exact congrArg (fun f : DualR K₀ B (DualL K₀ B Jtot) => f (MulOpposite.op b • φ))
          (evJ.apply_symm_apply (mkEval α (ιj j)))
      right_inv := fun y => by
        change πj j (evJ.symm (evJ (ιj j y))) = y
        rw [evJ.symm_apply_apply]
        exact Pi.single_eq_same j y
      map_add' := fun α1 α2 => by
        change πj j (evJ.symm (mkEval (α1 + α2) (ιj j))) =
          πj j (evJ.symm (mkEval α1 (ιj j))) + πj j (evJ.symm (mkEval α2 (ιj j)))
        have hsum : evJ.symm (mkEval (α1 + α2) (ιj j)) =
            evJ.symm (mkEval α1 (ιj j)) + evJ.symm (mkEval α2 (ιj j)) := by
          apply evJ.injective
          refine LinearMap.ext fun φ => ?_
          have h1 := congrArg (fun f : DualR K₀ B (DualL K₀ B Jtot) => f φ)
            (evJ.apply_symm_apply (mkEval (α1 + α2) (ιj j)))
          have h2 := congrArg (fun f : DualR K₀ B (DualL K₀ B Jtot) => f φ)
            (evJ.apply_symm_apply (mkEval α1 (ιj j)))
          have h3 := congrArg (fun f : DualR K₀ B (DualL K₀ B Jtot) => f φ)
            (evJ.apply_symm_apply (mkEval α2 (ιj j)))
          exact h1.trans (by rw [map_add]; exact congrArg₂ (· + ·) h2.symm h3.symm)
        rw [hsum, (πj j).map_add]
      map_smul' := fun c α => by
        change πj j (evJ.symm (mkEval (c • α) (ιj j))) = c • πj j (evJ.symm (mkEval α (ιj j)))
        have hsm : evJ.symm (mkEval (c • α) (ιj j)) =
            algebraMap K₀ Aᵐᵒᵖ c • evJ.symm (mkEval α (ιj j)) := by
          apply evJ.injective
          refine LinearMap.ext fun φ => ?_
          have h1 := congrArg (fun f : DualR K₀ B (DualL K₀ B Jtot) => f φ)
            (evJ.apply_symm_apply (mkEval (c • α) (ιj j)))
          have h2 := congrArg (fun f : DualR K₀ B (DualL K₀ B Jtot) => f φ)
            (evJ.apply_symm_apply (mkEval α (ιj j)))
          have h3 : (evJ (algebraMap K₀ Aᵐᵒᵖ c • evJ.symm (mkEval α (ιj j)))) φ =
              c • (evJ (evJ.symm (mkEval α (ιj j)))) φ := by
            change φ (algebraMap K₀ Aᵐᵒᵖ c • evJ.symm (mkEval α (ιj j))) =
              c • φ (evJ.symm (mkEval α (ιj j)))
            rw [algebraMap_smul]; exact map_smul φ c _
          exact h1.trans (Eq.trans (by
            change c • mkEval α (ιj j) φ = c • evJ (evJ.symm (mkEval α (ιj j))) φ
            exact congrArg (c • ·) h2.symm) h3.symm)
        rw [hsm]; exact (πj j).map_smul (algebraMap K₀ Aᵐᵒᵖ c) _ }
  -- Naturality of `evQ` with `dualLMap (dq j)`.
  have hevQ_nat : ∀ (j : Fin (m + 1)) (α : T →ₗ[Bᵐᵒᵖ] DualL K₀ B (Q j.castSucc)),
      evQ j.succ ((dualLMap (dq j)).comp α) = d j (evQ j.castSucc α) := fun j α => by
    let x : Jtot := evJ.symm (mkEval α (ιj j.castSucc))
    have hx_eq : ∀ φ : T, φ x = α φ ⟨ιj j.castSucc⟩ := fun φ =>
      congrArg (fun f : DualR K₀ B (DualL K₀ B Jtot) => f φ) (evJ.apply_symm_apply _)
    let b : B := ⟨(ιj j.succ).comp ((d j).comp (πj j.castSucc))⟩
    have hb : b • (⟨ιj j.castSucc⟩ : Q j.castSucc) = ⟨(ιj j.succ).comp (d j)⟩ :=
      congrArg QMod.mk (LinearMap.ext fun z => by
        change ιj j.succ (d j (πj j.castSucc (ιj j.castSucc z))) = ιj j.succ (d j z)
        rw [show πj j.castSucc (ιj j.castSucc z) = z from Pi.single_eq_same j.castSucc z])
    have hRHS : evJ.symm (mkEval α ((ιj j.succ).comp (d j))) = b.val x := by
      apply evJ.injective
      refine LinearMap.ext fun φ => ?_
      have h1 : evJ (evJ.symm (mkEval α ((ιj j.succ).comp (d j)))) φ =
          mkEval α ((ιj j.succ).comp (d j)) φ :=
        congrArg (fun f : DualR K₀ B (DualL K₀ B Jtot) => f φ) (evJ.apply_symm_apply _)
      refine h1.trans ?_
      change α φ ⟨(ιj j.succ).comp (d j)⟩ = φ (b.val x)
      rw [← hb, show α φ (b • ⟨ιj j.castSucc⟩) = (MulOpposite.op b • α φ) ⟨ιj j.castSucc⟩ from rfl,
          ← α.map_smul (MulOpposite.op b) φ, ← hx_eq (MulOpposite.op b • φ)]
      rfl
    change πj j.succ (evJ.symm (mkEval α ((ιj j.succ).comp (d j)))) = d j (πj j.castSucc x)
    rw [hRHS]
    exact Pi.single_eq_same j.succ (d j (πj j.castSucc x))
  -- Exactness of `0 → T → DualL Q₀ → ⋯ → DualL Q_{m+1}` and `Ext^i_{Bᵐᵒᵖ}(T, T) = 0` for `1 ≤ i ≤ m`.
  let dLε : DualL K₀ B Jtot →ₗ[Bᵐᵒᵖ] DualL K₀ B (QMod Aᵐᵒᵖ Jtot (J (Fin.castSucc 0))) :=
    @dualLMap K₀ B _ _ _ (QMod Aᵐᵒᵖ Jtot (J (Fin.castSucc 0))) Jtot _ _ _ _ _ _ _ _ ε
  let dLdq : ∀ j : Fin (m + 1),
      DualL K₀ B (QMod Aᵐᵒᵖ Jtot (J j.castSucc)) →ₗ[Bᵐᵒᵖ] DualL K₀ B (QMod Aᵐᵒᵖ Jtot (J j.succ)) :=
    fun j => @dualLMap K₀ B _ _ _ (QMod Aᵐᵒᵖ Jtot (J j.succ)) (QMod Aᵐᵒᵖ Jtot (J j.castSucc))
      _ _ _ _ _ _ _ _ (dq j)
  have hεd_inj : Function.Injective dLε := fun φ1 φ2 h => LinearMap.ext fun y => by
    obtain ⟨ψ, rfl⟩ := hε_surj y
    exact congrArg (fun f : DualL K₀ B (QMod Aᵐᵒᵖ Jtot (J (Fin.castSucc 0))) => f ψ) h
  have hdual_ex0 : Function.Exact dLε (dLdq 0) := fun φ => by
    have h := dual_exact_of_exact
      ({ toFun := dq 0, map_add' := (dq 0).map_add'
         map_smul' := fun c x => (dq 0).map_smul (algebraMap K₀ B c) x } :
        QMod Aᵐᵒᵖ Jtot (J (Fin.succ 0)) →ₗ[K₀] QMod Aᵐᵒᵖ Jtot (J (Fin.castSucc 0)))
      ({ toFun := ε, map_add' := ε.map_add'
         map_smul' := fun c x => ε.map_smul (algebraMap K₀ B c) x } :
        QMod Aᵐᵒᵖ Jtot (J (Fin.castSucc 0)) →ₗ[K₀] Jtot)
      hq_ex0 φ
    constructor
    · intro hφ
      obtain ⟨ψ, hψ⟩ := h.mp (LinearMap.ext fun x =>
        congrArg (fun f : DualL K₀ B (QMod Aᵐᵒᵖ Jtot (J (Fin.succ 0))) => f x) hφ)
      exact ⟨ψ, LinearMap.ext fun x =>
        congrArg (fun f : QMod Aᵐᵒᵖ Jtot (J (Fin.castSucc 0)) →ₗ[K₀] K₀ => f x) hψ⟩
    · rintro ⟨ψ, rfl⟩
      exact LinearMap.ext fun x =>
        congrArg (fun f : QMod Aᵐᵒᵖ Jtot (J (Fin.succ 0)) →ₗ[K₀] K₀ => f x) (h.mpr ⟨ψ, rfl⟩)
  have hdual_ex : ∀ (j : ℕ) (hj : j + 1 < m + 1),
      Function.Exact (dLdq ⟨j, by omega⟩) (dLdq ⟨j + 1, hj⟩) := fun j hj φ => by
    have h := dual_exact_of_exact
      ({ toFun := dq ⟨j + 1, hj⟩, map_add' := (dq ⟨j + 1, hj⟩).map_add'
         map_smul' := fun c x => (dq ⟨j + 1, hj⟩).map_smul (algebraMap K₀ B c) x } :
        QMod Aᵐᵒᵖ Jtot (J ⟨j + 2, by omega⟩) →ₗ[K₀] QMod Aᵐᵒᵖ Jtot (J ⟨j + 1, by omega⟩))
      ({ toFun := dq ⟨j, by omega⟩, map_add' := (dq ⟨j, by omega⟩).map_add'
         map_smul' := fun c x => (dq ⟨j, by omega⟩).map_smul (algebraMap K₀ B c) x } :
        QMod Aᵐᵒᵖ Jtot (J ⟨j + 1, by omega⟩) →ₗ[K₀] QMod Aᵐᵒᵖ Jtot (J ⟨j, by omega⟩))
      (hq_ex j hj) φ
    constructor
    · intro hφ
      obtain ⟨ψ, hψ⟩ := h.mp (LinearMap.ext fun x =>
        congrArg (fun f : DualL K₀ B (QMod Aᵐᵒᵖ Jtot (J ⟨j + 2, by omega⟩)) => f x) hφ)
      exact ⟨ψ, LinearMap.ext fun x =>
        congrArg (fun f : QMod Aᵐᵒᵖ Jtot (J ⟨j + 1, by omega⟩) →ₗ[K₀] K₀ => f x) hψ⟩
    · rintro ⟨ψ, rfl⟩
      exact LinearMap.ext fun x =>
        congrArg (fun f : QMod Aᵐᵒᵖ Jtot (J ⟨j + 2, by omega⟩) →ₗ[K₀] K₀ => f x) (h.mpr ⟨ψ, rfl⟩)
  have hT_ext : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      Subsingleton (Abelian.Ext.{u} (ModuleCat.of Bᵐᵒᵖ T) (ModuleCat.of Bᵐᵒᵖ T) i) := by
    refine ext_vanish_of_inj_coresol (ModuleCat.of Bᵐᵒᵖ T) m (fun j => DualL K₀ B (Q j)) T
      dLε dLdq hεd_inj hdual_ex0 hdual_ex ?_
    intro j hj β
    let j0 : Fin (m + 1) := ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩
    let j1 : Fin (m + 1) := ⟨j + 1, hj⟩
    constructor
    · intro hβ
      have hβ' : (dLdq j1).comp β = 0 := hβ
      have hnat1 := hevQ_nat j1 β
      have h0 : d j1 (evQ j1.castSucc β) = 0 :=
        hnat1.symm.trans (by rw [hβ', LinearEquiv.map_zero])
      obtain ⟨y, hy⟩ := (hex j hj (evQ j1.castSucc β)).mp h0
      refine ⟨(evQ j0.castSucc).symm y, (evQ j0.succ).injective ?_⟩
      have hnat0 := hevQ_nat j0 ((evQ j0.castSucc).symm y)
      exact hnat0.trans ((congrArg (d j0) ((evQ j0.castSucc).apply_symm_apply y)).trans hy)
    · rintro ⟨α, rfl⟩
      apply (evQ j1.succ).injective
      have hnat1 := hevQ_nat j1 ((dLdq j0).comp α)
      have hnat0 := hevQ_nat j0 α
      exact (hnat1.trans (by
        change d j1 (evQ j0.succ ((dLdq j0).comp α)) = 0
        rw [hnat0]; exact (hex j hj).apply_apply_eq_zero _)).trans
        (LinearEquiv.map_zero _).symm
  -- `A ≃ₗ[A] (T →ₗ[Bᵐᵒᵖ] T)` via `a ↦ (φ ↦ a • φ)`.
  let toEndT : A →ₗ[A] (T →ₗ[Bᵐᵒᵖ] T) :=
    { toFun := fun a =>
        { toFun := fun φ => a • φ
          map_add' := fun φ1 φ2 => smul_add a φ1 φ2
          map_smul' := fun b φ => smul_comm a b φ }
      map_add' := fun a1 a2 => LinearMap.ext fun φ => add_smul a1 a2 φ
      map_smul' := fun a1 a2 => LinearMap.ext fun φ => mul_smul a1 a2 φ }
  have htoEndT_bij : Function.Bijective toEndT := by
    let g : (T →ₗ[Bᵐᵒᵖ] T) → J 0 := fun β => evQ (Fin.castSucc 0) (dLε.comp β)
    have hg_eq : ∀ a : A, g (toEndT a) = ι (MulOpposite.op a) := fun a => by
      have hx : evJ.symm (mkEval (dLε.comp (toEndT a)) (ιj 0)) =
          MulOpposite.op a • ιj 0 (ι 1) := by
        apply evJ.injective
        refine LinearMap.ext fun φ => ?_
        exact congrArg (fun f : DualR K₀ B (DualL K₀ B Jtot) => f φ)
          (evJ.apply_symm_apply (mkEval (dLε.comp (toEndT a)) (ιj 0)))
      change πj 0 (evJ.symm (mkEval (dLε.comp (toEndT a)) (ιj 0))) =
        ι (MulOpposite.op a)
      rw [hx]
      have h1 : MulOpposite.op a • ιj 0 (ι 1) = ιj 0 (ι (MulOpposite.op a)) := by
        rw [← (ιj 0).map_smul, ← ι.map_smul, smul_eq_mul, mul_one]
      rw [h1]; exact Pi.single_eq_same 0 (ι (MulOpposite.op a))
    have hg_inj : Function.Injective g := fun β1 β2 h => by
      have hd0 : dLε.comp (β1 - β2) = 0 := by
        apply (evQ (Fin.castSucc 0)).injective
        have hsub : dLε.comp (β1 - β2) = dLε.comp β1 - dLε.comp β2 :=
          LinearMap.ext fun _ => rfl
        have h0 : evQ (Fin.castSucc 0) (dLε.comp β1 - dLε.comp β2) = 0 := by
          rw [map_sub (evQ (Fin.castSucc 0))]; exact sub_eq_zero.mpr h
        exact hsub ▸ h0.trans (map_zero (evQ (Fin.castSucc 0))).symm
      exact sub_eq_zero.mp (LinearMap.ext fun φ => hεd_inj (by
        have h0 : dLε ((β1 - β2) φ) = 0 :=
          congrArg (fun f : T →ₗ[Bᵐᵒᵖ] DualL K₀ B (QMod Aᵐᵒᵖ Jtot (J (Fin.castSucc 0))) => f φ) hd0
        exact h0.trans dLε.map_zero.symm))
    constructor
    · intro a1 a2 h
      have h1 : ι (MulOpposite.op a1) = ι (MulOpposite.op a2) := by
        rw [← hg_eq a1, ← hg_eq a2, h]
      exact MulOpposite.op_injective (hι h1)
    · intro β
      have hd0 : d 0 (g β) = 0 := by
        have hnat := hevQ_nat 0 (dLε.comp β)
        have hcomp : (dLdq 0).comp (dLε.comp β) = 0 :=
          LinearMap.ext fun φ => hdual_ex0.apply_apply_eq_zero (β φ)
        exact hnat.symm.trans (by rw [hcomp, map_zero (evQ (Fin.succ 0))])
      obtain ⟨a, ha⟩ := (hex0 (Nat.succ_pos m) (g β)).mp hd0
      exact ⟨a.unop, hg_inj (by rw [hg_eq a.unop, MulOpposite.op_unop, ha])⟩
  let eA : A ≃ₗ[A] (T →ₗ[Bᵐᵒᵖ] T) := LinearEquiv.ofBijective toEndT htoEndT_bij
  -- Build a finite free resolution of `T` as a right `B`-module (`Bᵐᵒᵖ`-module) and apply `Hom_{Bᵐᵒᵖ}(-, T)`.
  have hbuild_res : ∀ (k : ℕ) (K : Type u) [AddCommGroup K] [Module Bᵐᵒᵖ K] [Module.Finite Bᵐᵒᵖ K],
      (∀ i : ℕ, 1 ≤ i → i ≤ k →
        Subsingleton (Abelian.Ext.{u} (ModuleCat.of Bᵐᵒᵖ K) (ModuleCat.of Bᵐᵒᵖ T) i)) →
      ∃ (r : Fin (k + 2) → ℕ)
        (p0 : (Fin (r 0) → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] K)
        (δ : ∀ j : Fin (k + 1), (Fin (r j.succ) → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] (Fin (r j.castSucc) → Bᵐᵒᵖ)),
        Function.Surjective p0 ∧
        (∀ x : Fin (r 0) → Bᵐᵒᵖ, p0 x = 0 ↔ x ∈ (δ 0).range) ∧
        (∀ (j : ℕ) (hj : j + 1 < k + 1),
          Function.Exact (δ ⟨j + 1, hj⟩) (δ ⟨j, by omega⟩)) ∧
        (∀ (j : ℕ) (hj : j + 1 < k + 1) (α : (Fin (r ⟨j + 1, by omega⟩) → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] T),
          α.comp (δ ⟨j + 1, hj⟩) = 0 →
          ∃ β : (Fin (r ⟨j, by omega⟩) → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] T,
            β.comp (δ ⟨j, by omega⟩) = α) := by
    intro k
    induction k with
    | zero =>
      intro K _ _ _ _
      obtain ⟨r0, p0, hp0⟩ := Module.Finite.exists_fin' Bᵐᵒᵖ K
      haveI : Module.Finite Bᵐᵒᵖ p0.ker := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      obtain ⟨r1, p1, hp1⟩ := Module.Finite.exists_fin' Bᵐᵒᵖ p0.ker
      let r : Fin 2 → ℕ := Fin.cases r0 (fun _ => r1)
      let δ0 : ∀ j : Fin 1, (Fin (r j.succ) → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] (Fin (r j.castSucc) → Bᵐᵒᵖ) :=
        fun j => Fin.cases (p0.ker.subtype.comp p1) (fun j' => j'.elim0) j
      refine ⟨r, p0, δ0, hp0,
        fun x => ⟨fun hx => ?_, ?_⟩,
        fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
      · obtain ⟨y, hy⟩ := hp1 ⟨x, hx⟩; exact ⟨y, congrArg Subtype.val hy⟩
      · rintro ⟨y, rfl⟩; exact (p1 y).2
    | succ k ih =>
      intro K _ _ _ hKExt
      obtain ⟨r0, p0, hp0⟩ := Module.Finite.exists_fin' Bᵐᵒᵖ K
      haveI : Module.Finite Bᵐᵒᵖ p0.ker := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      have hSES : (ShortComplex.mk (ModuleCat.ofHom p0.ker.subtype) (ModuleCat.ofHom p0)
          (ModuleCat.hom_ext (LinearMap.ext fun z => z.2))).ShortExact :=
        moduleCat_shortExact_of p0.ker.subtype p0 Subtype.val_injective hp0 (fun x => by simp)
      have hK'Ext : ∀ i : ℕ, 1 ≤ i → i ≤ k →
          Subsingleton (Abelian.Ext.{u} (ModuleCat.of Bᵐᵒᵖ p0.ker) (ModuleCat.of Bᵐᵒᵖ T) i) :=
        fun i hi hik => (ext_subsingleton_shift_proj_left hSES (ModuleCat.of Bᵐᵒᵖ T) hi).mp
          (hKExt (i + 1) (by omega) (by omega))
      obtain ⟨r', p1, δ', hp1, hker', hex', hlift'⟩ := ih p0.ker hK'Ext
      let r : Fin (k + 3) → ℕ := Fin.cons r0 r'
      let δ : ∀ j : Fin (k + 2), (Fin (r j.succ) → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] (Fin (r j.castSucc) → Bᵐᵒᵖ) :=
        Fin.cases (p0.ker.subtype.comp p1) (fun j => δ' j)
      refine ⟨r, p0, δ, hp0, ?_, ?_, ?_⟩
      · intro x; constructor
        · intro hx; obtain ⟨y, hy⟩ := hp1 ⟨x, hx⟩; exact ⟨y, congrArg Subtype.val hy⟩
        · rintro ⟨y, rfl⟩; exact (p1 y).2
      · intro j hj
        cases j with
        | zero =>
          intro x; constructor
          · intro hx; exact (hker' x).mp (Subtype.ext hx)
          · rintro ⟨z, rfl⟩; exact congrArg Subtype.val ((hker' (δ' 0 z)).mpr ⟨z, rfl⟩)
        | succ j' => exact hex' j' (by omega)
      · intro j hj α hα
        cases j with
        | zero =>
          have hvan : ∀ z : Fin (r' 0) → Bᵐᵒᵖ, p1 z = 0 → α z = 0 := fun z hz => by
            obtain ⟨w, rfl⟩ := (hker' z).mp hz
            exact LinearMap.congr_fun hα w
          let eP : ((Fin (r' 0) → Bᵐᵒᵖ) ⧸ p1.ker) ≃ₗ[Bᵐᵒᵖ] p0.ker :=
            LinearMap.quotKerEquivOfSurjective p1 hp1
          let γ : p0.ker →ₗ[Bᵐᵒᵖ] T :=
            (Submodule.liftQ p1.ker α (fun z hz => hvan z hz)).comp eP.symm.toLinearMap
          obtain ⟨β, hβ⟩ := (ext_subsingleton_shift_proj_one hSES (ModuleCat.of Bᵐᵒᵖ T)).mp
            (hKExt 1 (le_refl 1) (by omega)) (ModuleCat.ofHom γ)
          refine ⟨β.hom, LinearMap.ext fun z => ?_⟩
          change β.hom (p1 z).1 = α z
          have h1 : β.hom (p1 z).1 = γ (p1 z) :=
            LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hβ) (p1 z)
          rw [h1]
          change Submodule.liftQ p1.ker α (fun z hz => hvan z hz) (eP.symm (p1 z)) = α z
          rw [show eP.symm (p1 z) = p1.ker.mkQ z from eP.symm_apply_eq.mpr rfl]; rfl
        | succ j' => exact hlift' j' (by omega) α hα
  obtain ⟨r, p0, δ, hp0, hker0, hexδ, hliftδ⟩ := hbuild_res m T hT_ext
  -- Convert `0 → A → (Fin (r 0) → T) → ⋯ → (Fin (r (m+1)) → T)` into `HasLeftDomCoresol (m+2) A`.
  let E : Fin (m + 2) → Type u := fun j => Fin (r j) → T
  let eHom : ∀ j : Fin (m + 2), ((Fin (r j) → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] T) ≃ₗ[A] E j := fun j =>
    { toFun := fun α i => α (Pi.single i 1)
      invFun := fun v =>
        { toFun := fun w => ∑ i : Fin (r j), w i • v i
          map_add' := fun w1 w2 => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => add_smul (w1 i) (w2 i) (v i)
          map_smul' := fun b w => by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => mul_smul b (w i) (v i) }
      left_inv := fun α => LinearMap.ext fun w => by
        have hw : w = ∑ i : Fin (r j), w i • Pi.single i (1 : Bᵐᵒᵖ) := funext fun k => by
          rw [Finset.sum_apply, Finset.sum_eq_single k]
          · simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        change ∑ i : Fin (r j), w i • α (Pi.single i 1) = α w
        conv_rhs => rw [hw, map_sum]
        exact Finset.sum_congr rfl fun i _ => (map_smul α (w i) _).symm
      right_inv := fun v => funext fun i => by
        change ∑ k : Fin (r j), Pi.single (M := fun _ => Bᵐᵒᵖ) i 1 k • v k = v i
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  haveI : ∀ j : Fin (m + 2), Module.Finite A (E j) := fun j => finite_pi_mod (fun _ => T)
  haveI : ∀ j : Fin (m + 2), Module.Projective A (E j) := fun j => projective_pi_mod (fun _ => T)
  haveI : ∀ j : Fin (m + 2), Module.Injective A (E j) := fun j =>
    @Module.Injective.pi A _ (Fin (r j)) (fun _ => T) _ _ _ (fun _ => inferInstance)
  let preP0 : (T →ₗ[Bᵐᵒᵖ] T) →ₗ[A] ((Fin (r 0) → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] T) :=
    { toFun := fun β => β.comp p0
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  let ιE : A →ₗ[A] E 0 := ((eHom 0).toLinearMap.comp preP0).comp eA.toLinearMap
  let dE : ∀ j : Fin (m + 1), E j.castSucc →ₗ[A] E j.succ := fun j =>
    let preδ : ((Fin (r j.castSucc) → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] T) →ₗ[A]
        ((Fin (r j.succ) → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] T) :=
      { toFun := fun α => α.comp (δ j)
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
    ((eHom j.succ).toLinearMap.comp preδ).comp (eHom j.castSucc).symm.toLinearMap
  refine pack_leftDomCoresol (m + 1) A E ιE dE ?_ ?_ ?_
  · intro a1 a2 h
    have h1 : (eA a1).comp p0 = (eA a2).comp p0 := (eHom 0).injective h
    exact eA.injective (LinearMap.ext fun t => by
      obtain ⟨x, rfl⟩ := hp0 t; exact LinearMap.congr_fun h1 x)
  · intro _ v; constructor
    · intro hv
      let α := (eHom 0).symm v
      have hα0 : α.comp (δ 0) = 0 := by
        have h1 : (eHom 1) (α.comp (δ 0)) = 0 := hv
        exact (eHom 1).injective (h1.trans (map_zero _).symm)
      let hvan : ∀ x, p0 x = 0 → α x = 0 := fun x hx => by
        obtain ⟨y, rfl⟩ := (hker0 x).mp hx; exact LinearMap.congr_fun hα0 y
      choose sec hsec using hp0
      let β : T →ₗ[Bᵐᵒᵖ] T :=
        { toFun := fun t => α (sec t)
          map_add' := fun t1 t2 => sub_eq_zero.mp (by
            rw [← map_add, ← map_sub]
            exact hvan _ (by rw [map_sub, map_add, hsec, hsec, hsec, sub_self]))
          map_smul' := fun b t => sub_eq_zero.mp (by
            change α (sec (b • t)) - b • α (sec t) = 0
            rw [← α.map_smul b (sec t), ← map_sub]
            exact hvan _ (by rw [map_sub, map_smul, hsec, hsec, sub_self])) }
      refine ⟨eA.symm β, (eHom 0).symm.injective ?_⟩
      have hι_eq : (eHom 0).symm (ιE (eA.symm β)) = (eA (eA.symm β)).comp p0 :=
        (eHom 0).symm_apply_apply ((eA (eA.symm β)).comp p0)
      refine hι_eq.trans ?_
      rw [eA.apply_symm_apply]
      refine LinearMap.ext fun x => sub_eq_zero.mp ?_
      change α (sec (p0 x)) - α x = 0
      rw [← map_sub]; exact hvan _ (by rw [map_sub, hsec, sub_self])
    · rintro ⟨a, rfl⟩
      have hstep : dE ⟨0, by omega⟩ (ιE a) = (eHom 1) (((eA a).comp p0).comp (δ 0)) := by
        change (eHom 1) (((eHom 0).symm ((eHom 0) ((eA a).comp p0))).comp (δ 0)) = _
        rw [(eHom 0).symm_apply_apply]
      have h0 : ((eA a).comp p0).comp (δ 0) = 0 := LinearMap.ext fun y => by
        change (eA a) (p0 (δ 0 y)) = 0
        rw [(hker0 (δ 0 y)).mpr ⟨y, rfl⟩, map_zero]
      exact hstep.trans ((congrArg (eHom 1) h0).trans (map_zero (eHom 1)))
  · intro j hj v; constructor
    · intro hv
      let α := (eHom ⟨j + 1, by omega⟩).symm v
      have hα0 : α.comp (δ ⟨j + 1, hj⟩) = 0 :=
        (eHom ⟨j + 2, Nat.succ_lt_succ hj⟩).injective (hv.trans (map_zero _).symm)
      obtain ⟨β, hβ⟩ := hliftδ j hj α hα0
      refine ⟨eHom ⟨j, by omega⟩ β, ?_⟩
      change eHom ⟨j + 1, by omega⟩ (((eHom ⟨j, by omega⟩).symm (eHom ⟨j, by omega⟩ β)).comp
        (δ ⟨j, by omega⟩)) = v
      rw [(eHom ⟨j, by omega⟩).symm_apply_apply, hβ, (eHom ⟨j + 1, by omega⟩).apply_symm_apply]
    · rintro ⟨w, rfl⟩
      have hstep : dE ⟨j + 1, hj⟩ (dE ⟨j, by omega⟩ w) =
          eHom ⟨j + 2, Nat.succ_lt_succ hj⟩
            ((((eHom ⟨j, by omega⟩).symm w).comp (δ ⟨j, by omega⟩)).comp (δ ⟨j + 1, hj⟩)) := by
        change eHom ⟨j + 2, Nat.succ_lt_succ hj⟩
          (((eHom ⟨j + 1, Nat.lt_succ_of_lt hj⟩).symm
            (eHom ⟨j + 1, Nat.lt_succ_of_lt hj⟩
              (((eHom ⟨j, by omega⟩).symm w).comp (δ ⟨j, by omega⟩)))).comp (δ ⟨j + 1, hj⟩)) = _
        rw [(eHom ⟨j + 1, Nat.lt_succ_of_lt hj⟩).symm_apply_apply]
      have h0 : (((eHom ⟨j, by omega⟩).symm w).comp (δ ⟨j, by omega⟩)).comp (δ ⟨j + 1, hj⟩) = 0 :=
        LinearMap.ext fun z => by
          change ((eHom ⟨j, by omega⟩).symm w) (δ ⟨j, by omega⟩ (δ ⟨j + 1, hj⟩ z)) = 0
          rw [(hexδ j hj).apply_apply_eq_zero z, map_zero]
      exact hstep.trans ((congrArg (eHom ⟨j + 2, Nat.succ_lt_succ hj⟩) h0).trans
        (map_zero (eHom ⟨j + 2, Nat.succ_lt_succ hj⟩)))

end DomDimMueller

section DomDim

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656

universe u v

lemma main_proof :
    ∀ (K : Type v) [Field K] (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A]
      (n : ℕ), 0 < n →
      (∀ S : ShortComplex (ModuleCat.{u} A), Projective S.X₁ → IsAlmostSplit S →
        IsNTorsionfree n S.X₂ ∧ IsNTorsionfree n S.X₃) →
      ∀ S : ShortComplex (ModuleCat.{u} A), Projective S.X₁ → IsAlmostSplit S →
        ∀ Q : ModuleCat.{u} A, IsCosyzygy (n - 1) S.X₂ Q → IsNTorsionfree 1 Q := by
  intro K _ A _ _ _ n hn hAR S hP hS Q hQ
  by_cases hnt : Nontrivial A
  · -- Universe reduction: replace `K : Type v` with `K₀ := (algebraMap K A).range : Subring A` in `Type u`.
    haveI : Nontrivial A := hnt
    have hinj : Function.Injective (algebraMap K A) := RingHom.injective (algebraMap K A)
    let K₀ : Subring A := (algebraMap K A).range
    let eK : K ≃+* K₀ := RingEquiv.ofBijective (algebraMap K A).rangeRestrict
      ⟨fun x y h => hinj (congrArg Subtype.val h), fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
    letI : Field K₀ :=
      { (inferInstance : Ring K₀) with
        mul_comm := fun a b => eK.symm.injective (by rw [map_mul, map_mul, mul_comm])
        exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (by
          have := congrArg eK.symm h; rwa [map_zero, map_one] at this)⟩
        inv := fun a => eK (eK.symm a)⁻¹
        inv_zero := by change eK (eK.symm 0)⁻¹ = 0; rw [map_zero, inv_zero, map_zero]
        mul_inv_cancel := fun a ha => eK.symm.injective (by
          change eK.symm (a * eK (eK.symm a)⁻¹) = eK.symm 1
          rw [map_mul, eK.symm_apply_apply, map_one]
          exact mul_inv_cancel₀ fun h => ha (eK.symm.injective (by rw [h, map_zero])))
        nnqsmul := _
        qsmul := _ }
    letI : Algebra K₀ A :=
      { smul := fun c a => c.1 * a
        algebraMap :=
          { toFun := Subtype.val
            map_one' := rfl
            map_mul' := fun _ _ => rfl
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        commutes' := by rintro ⟨_, k, rfl⟩ a; exact Algebra.commutes k a
        smul_def' := fun _ _ => rfl }
    haveI : FiniteDimensional K₀ A := by
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := A)
      refine ⟨⟨s, eq_top_iff.mpr fun a _ => ?_⟩⟩
      have ha : a ∈ Submodule.span K (s : Set A) := hs.symm ▸ Submodule.mem_top
      exact Submodule.span_induction (p := fun y _ => y ∈ Submodule.span K₀ (s : Set A))
        (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
        (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2)
        (fun k y _ hy => by
          have hk : algebraMap K A k ∈ K₀ := ⟨k, rfl⟩
          rw [Algebra.smul_def]
          exact Submodule.smul_mem _ (⟨algebraMap K A k, hk⟩ : K₀) hy) ha
    haveI : FiniteDimensional K₀ Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K₀)
    haveI : IsNoetherianRing A := isNoetherianRing_of_fd_gen (K₀ := K₀)
    haveI : IsNoetherianRing Aᵐᵒᵖ := isNoetherianRing_of_fd_gen (K₀ := K₀)
    by_cases hn2 : 2 ≤ n
    · have hR : HasRightDomCoresol (A := A) n Aᵐᵒᵖ :=
        hasRightDomCoresol_of_AR (K₀ := K₀) hn2 hAR
      have hL : HasLeftDomCoresol (A := A) n A :=
        hasLeftDomCoresol_of_right (K₀ := K₀) hn2 hR
      exact isNTorsionfree_one_of_domdim hn hL (hAR S hP hS).1 hQ
    · have hn1 : n = 1 := by omega
      subst hn1
      obtain ⟨e⟩ := hQ
      exact isNTorsionfree_of_iso e (hAR S hP hS).1
  · -- Trivial case `Subsingleton A`: every module is `Subsingleton`.
    haveI : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    haveI : Subsingleton Q := ⟨fun x y => by
      have h10 : (1 : A) = 0 := Subsingleton.elim 1 0
      rw [← one_smul A x, ← one_smul A y, h10, zero_smul, zero_smul]⟩
    haveI : Module.Finite A Q := Module.Finite.of_surjective (0 : (Fin 0 → A) →ₗ[A] Q)
      (fun q => ⟨0, Subsingleton.elim _ _⟩)
    haveI : IsNoetherianRing A := ⟨fun I => ⟨∅, by
      ext a; exact ⟨fun _ => by
        rw [show a = 0 from Subsingleton.elim a 0]; exact Ideal.zero_mem _,
        fun _ => by rw [show a = 0 from Subsingleton.elim a 0]; exact Ideal.zero_mem _⟩⟩⟩
    exact isNTorsionfree_one_of_embed_free Q (0 : Q →ₗ[A] (Fin 0 → A))
      (fun x y _ => Subsingleton.elim x y)

end DomDim

end MO289656

theorem OMA.solution : type_of% @OMA.S_mo_289656.main :=
  @MO289656.main_proof
