import OMAReductions.R_mo_438166_R2_H2_R1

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

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryProductComponent ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ProductModules
universe u v
variable (L R : Type u) [Ring L] [Ring R]
variable (M : ModuleCat.{v} (L × R))

/-- The actual first central-idempotent summand of an arbitrary product-ring module. -/
public def firstSpace : Submodule (L × R) M where
  carrier := {m | ((1,0) : L × R) • m = m}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := by
    change ((1,0) : L × R) • (x+y) = x+y
    rw [smul_add,hx,hy]
  smul_mem' d x hx := by
    change ((1,0) : L × R) • (d • x) = d • x
    have he : ((1,0) : L × R) * d = d * (1,0) := by ext <;> simp
    rw [← mul_smul,he,mul_smul,hx]

public def firstScalar (r : L) : firstSpace L R M →ₗ[ℤ] firstSpace L R M where
  toFun x := ⟨(r,(0:R)) • x.val, by
    change ((1,0) : L × R) • ((r,(0:R)) • x.val) = (r,(0:R)) • x.val
    rw [← mul_smul]
    have h : ((1,0) : L × R) * (r,(0:R)) = (r,(0:R)) := by ext <;> simp
    rw [h]⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' n x := by
    apply Subtype.ext
    exact smul_comm ((r,(0:R)) : L × R) n x.val

public def firstAction : L →+* Module.End ℤ (firstSpace L R M) where
  toFun := firstScalar L R M
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((1,0) : L × R) • x.val = x.val
    exact x.property
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (0 : L × R) • x.val = 0
    exact zero_smul (L × R) x.val
  map_add' r s := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((r+s,(0:R)) : L × R) • x.val = (r,(0:R)) • x.val + (s,(0:R)) • x.val
    simpa only [Prod.mk_add_mk,add_zero] using add_smul ((r,(0:R)) : L × R) (s,(0:R)) x.val
  map_mul' r s := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((r*s,(0:R)) : L × R) • x.val = (r,(0:R)) • ((s,(0:R)) • x.val)
    rw [← mul_smul]
    have h : ((r,(0:R)) : L × R) * (s,0) = (r*s,0) := by ext <;> simp
    rw [h]

public instance firstModule : Module L (firstSpace L R M) := Module.compHom _ (firstAction L R M)

public abbrev firstObject : ModuleCat.{v} L := ModuleCat.of L (firstSpace L R M)

variable {M} {N : ModuleCat.{v} (L × R)}

public def firstMap (f : M ⟶ N) : firstSpace L R M →ₗ[L] firstSpace L R N where
  toFun x := ⟨f.hom x.val, by
    change ((1,0) : L × R) • f.hom x.val = f.hom x.val
    rw [← f.hom.map_smul,x.property]⟩
  map_add' x y := Subtype.ext (f.hom.map_add _ _)
  map_smul' r x := Subtype.ext (f.hom.map_smul ((r,(0:R)) : L × R) x.val)

/-- The actual component functor, constructed on every module and map. -/
public def firstFunctor : ModuleCat.{v} (L × R) ⥤ ModuleCat.{v} L where
  obj M := firstObject L R M
  map f := ModuleCat.ofHom (firstMap L R f)
  map_id M := by rfl
  map_comp f g := by rfl

/-- Surjections remain surjections on the selected component, by projecting a preimage. -/
theorem firstMap_surjective (f : M ⟶ N) (hf : Function.Surjective f.hom) :
    Function.Surjective (firstMap L R f) := by
  intro y
  obtain ⟨x,hx⟩ := hf y.val
  refine ⟨⟨((1,0) : L × R) • x,?_⟩,?_⟩
  · change ((1,0) : L × R) • (((1,0) : L × R) • x) = ((1,0) : L × R) • x
    rw [← mul_smul]
    have h : ((1,0) : L × R) * (1,0) = (1,0) := by ext <;> simp
    rw [h]
  · apply Subtype.ext
    change f.hom (((1,0) : L × R) • x) = y.val
    rw [f.hom.map_smul,hx,y.property]
end LittleFinitistic.ProductModules

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryProductProjective ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ProductModules
universe u v
variable (L R : Type u) [Ring L] [Ring R]

public abbrev firstInflation : ModuleCat.{v} L ⥤ ModuleCat.{v} (L × R) :=
  ModuleCat.restrictScalars (RingHom.fst L R)

variable {P : ModuleCat.{v} L} {M : ModuleCat.{v} (L × R)}

public def intoFirst (g : (firstInflation L R).obj P ⟶ M) : P ⟶ firstObject L R M :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨g.hom x, by
        have h := g.hom.map_smul ((1,0) : L × R) x
        change g.hom ((1:L) • x) = ((1,0) : L × R) • g.hom x at h
        rw [one_smul] at h
        exact h.symm⟩
      map_add' := fun x y => Subtype.ext (g.hom.map_add x y)
      map_smul' := fun r x => Subtype.ext (g.hom.map_smul ((r,0) : L × R) x) }

theorem firstSpace_product_smul (d : L × R) (x : firstSpace L R M) :
    d • x.val = ((d.1,0) : L × R) • x.val := by
  have he : d * ((1,0) : L × R) = (d.1,0) := by ext <;> simp
  calc
    d • x.val = d • (((1,0) : L × R) • x.val) := by rw [x.property]
    _ = (d * ((1,0) : L × R)) • x.val := (mul_smul _ _ _).symm
    _ = _ := by rw [he]

public def outOfFirst (g : P ⟶ firstObject L R M) : (firstInflation L R).obj P ⟶ M := by
  letI : Module (L × R) P := Module.compHom P (RingHom.fst L R)
  exact ModuleCat.ofHom (show (firstInflation L R).obj P →ₗ[L × R] M from
    { toFun := fun x => (g.hom x).val
      map_add' := fun x y => congrArg Subtype.val (g.hom.map_add x y)
      map_smul' := fun d x => by
        have h := congrArg Subtype.val (g.hom.map_smul d.1 x)
        exact h.trans (firstSpace_product_smul L R d (g.hom x)).symm })

/-- Inflation from one factor preserves actual projective objects. -/
theorem firstInflation_projective (P : ModuleCat.{v} L) [Projective P] :
    Projective ((firstInflation L R).obj P) := by
  refine ⟨fun g E he => ?_⟩
  let e : firstObject L R _ ⟶ firstObject L R _ := (firstFunctor L R).map E
  let g' := intoFirst L R g
  let : Epi e := (ModuleCat.epi_iff_surjective e).mpr
    (firstMap_surjective L R E ((ModuleCat.epi_iff_surjective E).mp he))
  let h := Projective.factorThru g' e
  refine ⟨outOfFirst L R h,?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hh := congrArg (fun f => f.hom x) (Projective.factorThru_comp g' e)
  exact congrArg Subtype.val hh
end LittleFinitistic.ProductModules

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryProductSplitting ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ProductModules
universe u v
variable (L R : Type u) [Ring L] [Ring R]

public abbrev secondInflation : ModuleCat.{v} R ⥤ ModuleCat.{v} (L × R) :=
  ModuleCat.restrictScalars (RingHom.snd L R)

public abbrev swapModule (M : ModuleCat.{v} (L × R)) : ModuleCat.{v} (R × L) :=
  (ModuleCat.restrictScalars (RingEquiv.prodComm : R × L ≃+* L × R).toRingHom).obj M

public abbrev secondObject (M : ModuleCat.{v} (L × R)) : ModuleCat.{v} R :=
  firstObject R L (swapModule L R M)

public abbrev pairObject (M : ModuleCat.{v} (L × R)) : ModuleCat.{v} (L × R) := ModuleCat.of (L × R)
  (((firstInflation L R).obj (firstObject L R M)) × ((secondInflation L R).obj (secondObject L R M)))

variable (M : ModuleCat.{v} (L × R))

public def splitTo : M →ₗ[L × R] pairObject L R M where
  toFun m := (⟨((1,0) : L × R) • m, by
    change ((1,0) : L × R) • (((1,0) : L × R) • m) = ((1,0) : L × R) • m
    rw [← mul_smul]
    have h : ((1,0) : L × R) * (1,0) = (1,0) := by ext <;> simp
    rw [h]⟩, ⟨((0,1) : L × R) • m, by
    change ((0,1) : L × R) • (((0,1) : L × R) • m) = ((0,1) : L × R) • m
    rw [← mul_smul]
    have h : ((0,1) : L × R) * (0,1) = (0,1) := by ext <;> simp
    rw [h]⟩)
  map_add' x y := Prod.ext (Subtype.ext (smul_add _ _ _)) (Subtype.ext (smul_add _ _ _))
  map_smul' d m := by
    apply Prod.ext
    · apply Subtype.ext
      change ((1,0) : L × R) • (d • m) = ((d.1,0) : L × R) • (((1,0) : L × R) • m)
      rw [← mul_smul,← mul_smul]
      congr 1
      ext <;> simp
    · apply Subtype.ext
      change ((0,1) : L × R) • (d • m) = ((0,d.2) : L × R) • (((0,1) : L × R) • m)
      rw [← mul_smul,← mul_smul]
      congr 1
      ext <;> simp

public def joinTo : pairObject L R M →ₗ[L × R] M where
  toFun x := x.1.val + (show M from x.2.val)
  map_add' x y := by
    change (x.1.val+y.1.val) + ((show M from x.2.val)+(show M from y.2.val)) =
      (x.1.val+(show M from x.2.val)) + (y.1.val+(show M from y.2.val))
    abel
  map_smul' d x := by
    have h₁ := firstSpace_product_smul L R d x.1
    have h₂ := firstSpace_product_smul R L (M := swapModule L R M) (d.2,d.1) x.2
    change ((d.1,0) : L × R) • x.1.val + ((0,d.2) : L × R) • (show M from x.2.val) = d • (x.1.val + (show M from x.2.val))
    rw [smul_add,← h₁]
    exact congrArg (fun y : swapModule L R M => d • x.1.val + (show M from y)) h₂.symm

/-- Every module over a product ring splits into its two actual central-idempotent components. -/
public def splitting : M ≃ₗ[L × R] pairObject L R M where
  __ := splitTo L R M
  invFun := joinTo L R M
  left_inv m := by
    change ((1,0) : L × R) • m + ((0,1) : L × R) • m = m
    rw [← add_smul]
    have h : ((1,0) : L × R) + (0,1) = 1 := by ext <;> simp
    rw [h,one_smul]
  right_inv x := by
    have h₁ : ((1,0) : L × R) • x.1.val = x.1.val := x.1.property
    have h₂ : ((0,1) : L × R) • (show M from x.2.val) = (show M from x.2.val) := x.2.property
    have hz₁ : ((0,1) : L × R) • x.1.val = 0 := by
      calc
        _ = ((0,1) : L × R) • (((1,0) : L × R) • x.1.val) := by rw [h₁]
        _ = 0 := by
          rw [← mul_smul]
          have h : ((0,1) : L × R) * (1,0) = 0 := by ext <;> simp
          rw [h,zero_smul]
    have hz₂ : ((1,0) : L × R) • (show M from x.2.val) = 0 := by
      calc
        _ = ((1,0) : L × R) • (((0,1) : L × R) • (show M from x.2.val)) := by rw [h₂]
        _ = 0 := by
          rw [← mul_smul]
          have h : ((1,0) : L × R) * (0,1) = 0 := by ext <;> simp
          rw [h,zero_smul]
    apply Prod.ext
    · apply Subtype.ext
      change ((1,0) : L × R) • (x.1.val + (show M from x.2.val)) = x.1.val
      rw [smul_add,h₁,hz₂,add_zero]
    · apply Subtype.ext
      change ((0,1) : L × R) • (x.1.val + (show M from x.2.val)) = (show M from x.2.val)
      rw [smul_add,hz₁,h₂,zero_add]
end LittleFinitistic.ProductModules

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryOffDiagonalMaps ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.OrdinarySimulation.OffDiagonal
universe u
variable {L R O O' T T' : Type u} [Ring L] [Ring R]
variable [AddCommGroup O] [AddCommGroup O'] [AddCommGroup T] [AddCommGroup T']
variable [Module R O] [Module R O'] [Module L T] [Module L T']
variable [Module Lᵐᵒᵖ O] [Module Lᵐᵒᵖ O'] [Module Rᵐᵒᵖ T] [Module Rᵐᵒᵖ T']

/-- Actual component maps of the off-diagonal right product-ring module. -/
public def map (f : O →ₗ[Lᵐᵒᵖ] O') (g : T →ₗ[Rᵐᵒᵖ] T') :
    OffDiagonal O T →ₗ[(L × R)ᵐᵒᵖ] OffDiagonal O' T' where
  toFun x := (f x.1,g x.2)
  map_add' left right := Prod.ext (f.map_add left.1 right.1) (g.map_add left.2 right.2)
  map_smul' d x := Prod.ext (f.map_smul (MulOpposite.op d.unop.1) x.1)
    (g.map_smul (MulOpposite.op d.unop.2) x.2)

/-- The same map retains the two prescribed left product-ring actions. -/
theorem map_left (f : O →ₗ[Lᵐᵒᵖ] O') (hf : ∀ (r : R) x, f (r • x) = r • f x)
    (g : T →ₗ[Rᵐᵒᵖ] T') (hg : ∀ (s : L) x, g (s • x) = s • g x)
    (d : L × R) (x : OffDiagonal O T) :
    map f g (d • x) = d • map f g x :=
  Prod.ext (hf d.2 x.1) (hg d.1 x.2)
end LittleFinitistic.OrdinarySimulation.OffDiagonal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryOffDiagonalComplex ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.OffDiagonal
universe u
variable (k L R : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]
variable (O : CochainComplex (ModuleCat.{u} (R ⊗[k] Lᵐᵒᵖ)) ℤ)
variable (T : CochainComplex (ModuleCat.{u} (L ⊗[k] Rᵐᵒᵖ)) ℤ)

public abbrev complexTerm (n : ℤ) := RetainedBimodule k (L × R) (L × R)
  (OffDiagonal (BimoduleCoefficients k R L (O.X n)) (BimoduleCoefficients k L R (T.X n)))

public def complexDifferential (n : ℤ) :=
  RetainedBimodule.map (k := k) (S := L × R) (A := L × R)
    (map (BimoduleCoefficients.map k R L (O.d n (n+1)))
      (BimoduleCoefficients.map k L R (T.d n (n+1))))
    (map_left (BimoduleCoefficients.map k R L (O.d n (n+1)))
      (BimoduleCoefficients.map_left k R L (O.d n (n+1)))
      (BimoduleCoefficients.map k L R (T.d n (n+1)))
      (BimoduleCoefficients.map_left k L R (T.d n (n+1))))

theorem complexDifferential_square (n : ℤ) :
    (complexDifferential k L R O T (n+1)).comp (complexDifferential k L R O T n) = 0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · exact congrArg (fun f => f.hom x.1) (O.d_comp_d n (n+1) ((n+1)+1))
  · exact congrArg (fun f => f.hom x.2) (T.d_comp_d n (n+1) ((n+1)+1))

/-- Actual off-diagonal complex with both actions of the product algebra retained. -/
public def complex : CochainComplex (ModuleCat.{u} ((L × R) ⊗[k] (L × R)ᵐᵒᵖ)) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of _ (complexTerm k L R O T n))
    (fun n => ModuleCat.ofHom (complexDifferential k L R O T n))
    (fun n => ModuleCat.hom_ext (complexDifferential_square k L R O T n))
end LittleFinitistic.OrdinarySimulation.OffDiagonal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryOffDiagonalComplexMaps ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.OffDiagonal
universe u
variable (k L R : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]
variable {O O' : CochainComplex (ModuleCat.{u} (R ⊗[k] Lᵐᵒᵖ)) ℤ}
variable {T T' : CochainComplex (ModuleCat.{u} (L ⊗[k] Rᵐᵒᵖ)) ℤ}

public def complexTermMap (f : O ⟶ O') (g : T ⟶ T') (n : ℤ) :=
  RetainedBimodule.map (k := k) (S := L × R) (A := L × R)
    (map (BimoduleCoefficients.map k R L (f.f n)) (BimoduleCoefficients.map k L R (g.f n)))
    (map_left (BimoduleCoefficients.map k R L (f.f n))
      (BimoduleCoefficients.map_left k R L (f.f n))
      (BimoduleCoefficients.map k L R (g.f n))
      (BimoduleCoefficients.map_left k L R (g.f n)))

theorem complex_d (n : ℤ) : (complex k L R O T).d n (n+1) =
    ModuleCat.ofHom (complexDifferential k L R O T n) :=
  CochainComplex.of_d (fun n => ModuleCat.of _ (complexTerm k L R O T n))
    (fun n => ModuleCat.ofHom (complexDifferential k L R O T n)) n

/-- An actual map of off-diagonal complexes retaining both product-ring actions. -/
public def complexMap (f : O ⟶ O') (g : T ⟶ T') : complex k L R O T ⟶ complex k L R O' T' where
  f n := ModuleCat.ofHom (complexTermMap k L R f g n)
  comm' n m h := by
    change n+1=m at h
    subst m
    rw [complex_d,complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · exact congrArg (fun h => h.hom x.1) (f.comm n (n+1))
    · exact congrArg (fun h => h.hom x.2) (g.comm n (n+1))
end LittleFinitistic.OrdinarySimulation.OffDiagonal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryRetainedRestriction ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.RetainedBimodule
universe u
variable (k S A M : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable [AddCommGroup M] [Module k M] [Module S M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k S M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass S Aᵐᵒᵖ M]

public abbrev object : ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ) := ModuleCat.of _ (RetainedBimodule k S A M)

/-- Recover the exact original right action after packaging the ordinary bimodule. -/
public def rightEquiv : BimoduleCoefficients k S A (object k S A M) ≃ₗ[Aᵐᵒᵖ] M where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change action k S A M ((1:S) ⊗ₜ[k] r) x = _
    unfold action
    erw [Algebra.TensorProduct.lift_tmul]
    change (1:S) • (r • (show M from x)) = r • (show M from x)
    exact one_smul _ _

theorem rightEquiv_left (s : S) (x : BimoduleCoefficients k S A (object k S A M)) :
    rightEquiv k S A M (s • x) = s • rightEquiv k S A M x := by
  change action k S A M (s ⊗ₜ[k] (1:Aᵐᵒᵖ)) x = _
  unfold action
  erw [Algebra.TensorProduct.lift_tmul]
  change s • ((1:Aᵐᵒᵖ) • (show M from x)) = s • (show M from x)
  rw [one_smul]

/-- Recover the exact original scalar module after retaining both actions. -/
public def scalarEquiv : (ModuleCat.restrictScalars (algebraMap k (S ⊗[k] Aᵐᵒᵖ))).obj
    (object k S A M) ≃ₗ[k] M where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    have h (y : RetainedBimodule k S A M) :
        (algebraMap k (S ⊗[k] Aᵐᵒᵖ) r) • y = r • y := algebraMap_smul _ r y
    exact h x
end LittleFinitistic.RetainedBimodule

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryOffDiagonalObjects ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.OffDiagonal
universe u
variable (k L R : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]
variable (O : ModuleCat.{u} (R ⊗[k] Lᵐᵒᵖ)) (T : ModuleCat.{u} (L ⊗[k] Rᵐᵒᵖ))

public abbrev object : ModuleCat.{u} ((L × R) ⊗[k] (L × R)ᵐᵒᵖ) :=
  RetainedBimodule.object k (L × R) (L × R)
    (OffDiagonal (BimoduleCoefficients k R L O) (BimoduleCoefficients k L R T))

variable {O T} {O' : ModuleCat.{u} (R ⊗[k] Lᵐᵒᵖ)} {T' : ModuleCat.{u} (L ⊗[k] Rᵐᵒᵖ)}

public def objectMap (f : O ⟶ O') (g : T ⟶ T') : object k L R O T ⟶ object k L R O' T' :=
  ModuleCat.ofHom (RetainedBimodule.map (k := k) (S := L × R) (A := L × R)
    (map (BimoduleCoefficients.map k R L f) (BimoduleCoefficients.map k L R g))
    (map_left (BimoduleCoefficients.map k R L f) (BimoduleCoefficients.map_left k R L f)
      (BimoduleCoefficients.map k L R g) (BimoduleCoefficients.map_left k L R g)))

public def objectIso (f : O ≅ O') (g : T ≅ T') : object k L R O T ≅ object k L R O' T' where
  hom := objectMap k L R f.hom g.hom
  inv := objectMap k L R f.inv g.inv
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (congrArg (fun h => h.hom x.1) f.hom_inv_id)
      (congrArg (fun h => h.hom x.2) g.hom_inv_id)
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (congrArg (fun h => h.hom x.1) f.inv_hom_id)
      (congrArg (fun h => h.hom x.2) g.inv_hom_id)

theorem object_isZero (hO : IsZero O) (hT : IsZero T) : IsZero (object k L R O T) := by
  have := ModuleCat.isZero_iff_subsingleton.mp hO
  have := ModuleCat.isZero_iff_subsingleton.mp hT
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact inferInstanceAs (Subsingleton (O × T))
end LittleFinitistic.OrdinarySimulation.OffDiagonal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBlockComplexes ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BlockModule
universe u
variable (k L R : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]

public abbrev firstComplex (Z : CochainComplex (ModuleCat.{u} L) ℤ) :=
  ((ProductModules.firstInflation L R).mapHomologicalComplex (.up ℤ)).obj Z
public abbrev secondComplex (Z : CochainComplex (ModuleCat.{u} R) ℤ) :=
  ((ProductModules.secondInflation L R).mapHomologicalComplex (.up ℤ)).obj Z

variable {U V : Type u} [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]

public def firstMap [Module L U] [Module L V] (f : U →ₗ[L] V) : First k L R U →ₗ[L × R] First k L R V where
  __ := f.toAddHom
  map_smul' d x := f.map_smul d.1 x

public def secondMap [Module R U] [Module R V] (f : U →ₗ[R] V) : Second k L R U →ₗ[L × R] Second k L R V where
  __ := f.toAddHom
  map_smul' d x := f.map_smul d.2 x
end LittleFinitistic.BlockModule
namespace LittleFinitistic.OrdinarySimulation.OffDiagonal
universe u
variable (k L R : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]
variable (O : CochainComplex (ModuleCat.{u} (R ⊗[k] Lᵐᵒᵖ)) ℤ)
variable (T : CochainComplex (ModuleCat.{u} (L ⊗[k] Rᵐᵒᵖ)) ℤ)

theorem complex_d_all (n m : ℤ) : (complex k L R O T).d n m = objectMap k L R (O.d n m) (T.d n m) := by
  by_cases h : n+1=m
  · subst m
    rw [complex_d]
    rfl
  · have hh : ¬ (ComplexShape.up ℤ).Rel n m := h
    rw [(complex k L R O T).shape n m hh,O.shape n m hh,T.shape n m hh]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
end LittleFinitistic.OrdinarySimulation.OffDiagonal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBlockDerived ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BlockModule
universe u
variable (L R : Type u) [Ring L] [Ring R]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} L)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (L × R))]

public abbrev firstComplexFunctor := (ProductModules.firstInflation L R).mapHomologicalComplex (.up ℤ)

omit [HasDerivedCategory.{u+1} (ModuleCat.{u} L)] in
theorem first_inverts : (HomologicalComplex.quasiIso (ModuleCat.{u} L) (.up ℤ)).IsInvertedBy
    (firstComplexFunctor L R ⋙ DerivedCategory.Q) := by
  intro Z Z' f hf
  let : QuasiIso f := hf
  have : QuasiIso ((firstComplexFunctor L R).map f) :=
    (RestrictionHomology.quasiIso_iff (RingHom.fst L R) f).mpr inferInstance
  exact (inferInstance : IsIso (DerivedCategory.Q.map ((firstComplexFunctor L R).map f)))

/-- Native derived inflation on the first block of the product algebra. -/
public def derivedFirst : DerivedCategory (ModuleCat.{u} L) ⥤ DerivedCategory (ModuleCat.{u} (L × R)) :=
  Localization.lift (firstComplexFunctor L R ⋙ DerivedCategory.Q) (first_inverts L R) DerivedCategory.Q

public def derivedFirstComparison : DerivedCategory.Q ⋙ derivedFirst L R ≅ firstComplexFunctor L R ⋙ DerivedCategory.Q :=
  Localization.fac (firstComplexFunctor L R ⋙ DerivedCategory.Q) (first_inverts L R) DerivedCategory.Q
end LittleFinitistic.BlockModule

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFirstDerivedCompatibility ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BlockModule
universe u
variable (L R : Type u) [Ring L] [Ring R]

/-- First-block inflation is exact for arbitrary, possibly noncommutative rings. -/
public instance firstInflation_preservesFiniteLimits :
    PreservesFiniteLimits (ProductModules.firstInflation.{u,u} L R) := by
  let := RestrictionHomology.preservesHomology (RingHom.fst L R)
  exact Functor.preservesFiniteLimits_of_preservesHomology _

public instance firstInflation_preservesFiniteColimits :
    PreservesFiniteColimits (ProductModules.firstInflation.{u,u} L R) := by
  let := RestrictionHomology.preservesHomology (RingHom.fst L R)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} L)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (L × R))]

public instance derivedFirst_lifting : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} L) (.up ℤ))
    (firstComplexFunctor L R ⋙ DerivedCategory.Q) (derivedFirst L R) :=
  ⟨derivedFirstComparison L R⟩

/-- The ordinary localization model is naturally the exact derived inflation. -/
public def derivedFirstIso : derivedFirst L R ≅ (ProductModules.firstInflation L R).mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} L) (.up ℤ))
    (firstComplexFunctor L R ⋙ DerivedCategory.Q)
    (firstComplexFunctor L R ⋙ DerivedCategory.Q)
    (derivedFirst L R) (ProductModules.firstInflation L R).mapDerivedCategory (Iso.refl _)

/-- The comparison agrees with both specified localization comparison maps. -/
@[simp]
theorem derivedFirstIso_hom_app_Q (Z : CochainComplex (ModuleCat.{u} L) ℤ) :
    (derivedFirstIso L R).hom.app (DerivedCategory.Q.obj Z) ≫
      (ProductModules.firstInflation L R).mapDerivedCategoryFactors.hom.app Z =
    (derivedFirstComparison L R).hom.app Z := by
  simp only [derivedFirstIso, Localization.liftNatIso_hom,
    Localization.liftNatTrans_app, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  change ((derivedFirstComparison L R).hom.app Z ≫
    (ProductModules.firstInflation L R).mapDerivedCategoryFactors.inv.app Z) ≫
    (ProductModules.firstInflation L R).mapDerivedCategoryFactors.hom.app Z = _
  simp

/-- Transport the coherent integer shift structure of the exact derived functor. -/
public instance derivedFirst_commShift : (derivedFirst L R).CommShift ℤ :=
  Functor.CommShift.ofIso (derivedFirstIso L R).symm ℤ

public instance derivedFirstIso_inv_commShift : NatTrans.CommShift (derivedFirstIso L R).inv ℤ :=
  Functor.CommShift.ofIso_compatibility (derivedFirstIso L R).symm ℤ

public instance derivedFirstIso_hom_commShift : NatTrans.CommShift (derivedFirstIso L R).hom ℤ := by
  let : NatTrans.CommShift (derivedFirstIso L R).symm.hom ℤ :=
    derivedFirstIso_inv_commShift L R
  exact NatTrans.CommShift.of_iso_inv (derivedFirstIso L R).symm ℤ

public instance derivedFirst_isTriangulated : (derivedFirst L R).IsTriangulated :=
  Functor.isTriangulated_of_iso (derivedFirstIso L R).symm
end LittleFinitistic.BlockModule

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFirstComponentExact ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.ProductModules
universe u
variable (L R : Type u) [Ring L] [Ring R]

public instance firstFunctor_additive : (firstFunctor.{u,u} L R).Additive where
  map_add := by intros; rfl

/-- Exactness on the first central-idempotent component follows by projecting a preimage. -/
theorem firstFunctor_mapsExact (K : ShortComplex (ModuleCat.{u} (L × R))) (hK : K.Exact) :
    (K.map (firstFunctor L R)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  intro y hy
  obtain ⟨x,hx⟩ := hK y.val (congrArg Subtype.val hy)
  refine ⟨⟨((1,0) : L × R) • x,?_⟩,?_⟩
  · change ((1,0) : L × R) • (((1,0) : L × R) • x) = ((1,0) : L × R) • x
    rw [← mul_smul]
    have h : ((1,0) : L × R) * (1,0) = (1,0) := by ext <;> simp
    rw [h]
  · apply Subtype.ext
    change K.f.hom (((1,0) : L × R) • x) = y.val
    rw [K.f.hom.map_smul,hx,y.property]

public instance firstFunctor_preservesHomology : (firstFunctor.{u,u} L R).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (firstFunctor_mapsExact L R)

public instance firstFunctor_preservesFiniteLimits : PreservesFiniteLimits (firstFunctor.{u,u} L R) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

public instance firstFunctor_preservesFiniteColimits : PreservesFiniteColimits (firstFunctor.{u,u} L R) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- Taking the first component of an inflated module recovers the original module. -/
public def firstInflationComponentEquiv (M : ModuleCat.{u} L) :
    firstObject L R ((firstInflation L R).obj M) ≃ₗ[L] M where
  toFun x := x.val
  invFun x := ⟨x, one_smul L x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- This recovery is natural in every module and linear map. -/
public def firstInflationComponentIso : firstInflation.{u,u} L R ⋙ firstFunctor L R ≅ 𝟭 (ModuleCat.{u} L) :=
  NatIso.ofComponents (fun M => (firstInflationComponentEquiv L R M).toModuleIso)
    (by intros; rfl)
end LittleFinitistic.ProductModules

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFirstDerivedRetraction ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BlockModule
universe u
variable (L R : Type u) [Ring L] [Ring R]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} L)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (L × R))]

/-- The exact derived first-component functor on the whole product-ring derived category. -/
public abbrev derivedFirstComponent := (ProductModules.firstFunctor.{u,u} L R).mapDerivedCategory

public def firstComplexComponentIso : firstComplexFunctor L R ⋙
    (ProductModules.firstFunctor L R).mapHomologicalComplex (.up ℤ) ≅
      𝟭 (CochainComplex (ModuleCat.{u} L) ℤ) :=
  Functor.mapHomologicalComplexCompIso (ProductModules.firstInflationComponentIso L R) (.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso (ModuleCat.{u} L) (.up ℤ)

/-- On chain representatives, the composite is the identity localization. -/
public def derivedFirstComponentFactors : DerivedCategory.Q ⋙ derivedFirst L R ⋙
    derivedFirstComponent L R ≅ (DerivedCategory.Q : CochainComplex (ModuleCat.{u} L) ℤ ⥤ _) :=
  (Functor.associator ..).symm ≪≫
    Functor.isoWhiskerRight (derivedFirstComparison L R) _ ≪≫
    Functor.associator .. ≪≫
    Functor.isoWhiskerLeft _ (ProductModules.firstFunctor L R).mapDerivedCategoryFactors ≪≫
    (Functor.associator ..).symm ≪≫
    Functor.isoWhiskerRight (firstComplexComponentIso L R) _ ≪≫ Functor.leftUnitor _

/-- Taking the first component recovers every derived object, naturally. -/
public def derivedFirstRetraction : derivedFirst L R ⋙ derivedFirstComponent L R ≅
    𝟭 (DerivedCategory (ModuleCat.{u} L)) := by
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} L) (.up ℤ)) DerivedCategory.Q
      (derivedFirst L R ⋙ derivedFirstComponent L R) := ⟨derivedFirstComponentFactors L R⟩
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} L) (.up ℤ))
    DerivedCategory.Q DerivedCategory.Q _ _ (Iso.refl _)

/-- The same retraction for mathlib's exact derived inflation. -/
public def exactFirstRetraction : (ProductModules.firstInflation L R).mapDerivedCategory ⋙
    derivedFirstComponent L R ≅ 𝟭 (DerivedCategory (ModuleCat.{u} L)) :=
  Functor.isoWhiskerRight (derivedFirstIso L R).symm _ ≪≫ derivedFirstRetraction L R

public instance derivedFirst_additive : (derivedFirst L R).Additive :=
  Functor.additive_of_iso (derivedFirstIso L R).symm

/-- No derived object becomes zero merely by putting it in the first block. -/
theorem derivedFirst_isZero_iff (Y : DerivedCategory (ModuleCat.{u} L)) :
    IsZero ((derivedFirst L R).obj Y) ↔ IsZero Y := by
  constructor
  · intro h
    exact ((derivedFirstRetraction L R).app Y).isZero_iff.mp
      ((derivedFirstComponent L R).map_isZero h)
  · exact (derivedFirst L R).map_isZero

theorem exactFirst_isZero_iff (Y : DerivedCategory (ModuleCat.{u} L)) :
    IsZero ((ProductModules.firstInflation L R).mapDerivedCategory.obj Y) ↔ IsZero Y :=
  ((derivedFirstIso L R).app Y).isZero_iff.symm.trans (derivedFirst_isZero_iff L R Y)
end LittleFinitistic.BlockModule

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTwoSidedTensor ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic
universe u
/-- Balanced tensor with its two outside coefficient algebras recorded in the type. -/
public def TwoSidedTensor (k A _S _T M N : Type u) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module A N] := BalancedTensor.Tensor k A M N

variable (k A S T M N : Type u) [Field k] [Ring A] [Algebra k A] [Ring S] [Algebra k S]
  [Ring T] [Algebra k T]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module S M] [IsScalarTower k S M] [SMulCommClass S Aᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [Module T N] [IsScalarTower k T N] [SMulCommClass T A N]

namespace TwoSidedTensor
public instance : AddCommGroup (TwoSidedTensor k A S T M N) := inferInstanceAs (AddCommGroup (BalancedTensor.Tensor k A M N))
public instance : Module k (TwoSidedTensor k A S T M N) := inferInstanceAs (Module k (BalancedTensor.Tensor k A M N))

public def action : (S ⊗[k] T) →ₐ[k] Module.End k (TwoSidedTensor k A S T M N) :=
  BalancedTensor.bimoduleAction
public instance : Module (S ⊗[k] T) (TwoSidedTensor k A S T M N) := Module.compHom _ (action k A S T M N).toRingHom
public instance : IsScalarTower k (S ⊗[k] T) (TwoSidedTensor k A S T M N) where
  smul_assoc r x z := by
    change action k A S T M N (r • x) z = r • action k A S T M N x z
    rw [map_smul]
    rfl

public def mk : M →ₗ[k] N →ₗ[k] TwoSidedTensor k A S T M N := BalancedTensor.mk k A M N

@[simp] theorem tmul_smul_mk (s : S) (t : T) (m : M) (n : N) :
    (s ⊗ₜ[k] t) • mk k A S T M N m n = mk k A S T M N (s • m) (t • n) := rfl

variable {k A S T M N}
variable {M' : Type u} [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M'] [IsScalarTower k Aᵐᵒᵖ M']
  [Module S M'] [IsScalarTower k S M'] [SMulCommClass S Aᵐᵒᵖ M']

/-- Functoriality of the actual tensor with both outside actions retained. -/
public def map (f : M →ₗ[Aᵐᵒᵖ] M') (hf : ∀ (s : S) m, f (s • m) = s • f m) :
    TwoSidedTensor k A S T M N →ₗ[S ⊗[k] T] TwoSidedTensor k A S T M' N where
  __ := (BalancedTensor.mapLeft (k := k) N f).toAddHom
  map_smul' x z := by
    let F : TwoSidedTensor k A S T M N →ₗ[k] TwoSidedTensor k A S T M' N :=
      BalancedTensor.mapLeft (k := k) N f
    have h : F.comp (action k A S T M N x) = (action k A S T M' N x).comp F := by
      induction x using _oai_tp_inductionOn with
      | tmul s t =>
        apply BalancedTensor.ext
        intro m n
        change BalancedTensor.mk k A M' N (f (s • m)) (t • n) =
          BalancedTensor.mk k A M' N (s • f m) (t • n)
        rw [hf]
      | add x y hx hy =>
        simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    exact congrArg (fun g => g z) h

@[simp] theorem map_mk (f : M →ₗ[Aᵐᵒᵖ] M') (hf : ∀ (s : S) m, f (s • m) = s • f m) (m : M) (n : N) :
    map (T := T) (N := N) f hf (mk k A S T M N m n) = mk k A S T M' N (f m) n := rfl

/-- Actual equivalences of the right factor on the left preserve the outside bimodule. -/
public def congrLeft (e : M ≃ₗ[Aᵐᵒᵖ] M') (he : ∀ (s : S) m, e (s • m) = s • e m) :
    TwoSidedTensor k A S T M N ≃ₗ[S ⊗[k] T] TwoSidedTensor k A S T M' N where
  __ := map (T := T) (N := N) e.toLinearMap he
  invFun := map (T := T) (N := N) e.symm.toLinearMap (fun s m => by
    apply e.injective
    change e (e.symm (s • m)) = e (s • e.symm m)
    rw [LinearEquiv.apply_symm_apply,he,LinearEquiv.apply_symm_apply])
  left_inv z := by
    change BalancedTensor.mapLeft (k := k) N e.symm.toLinearMap
      (BalancedTensor.mapLeft (k := k) N e.toLinearMap z) = z
    induction z using BalancedTensor.induction_on with
    | hz => simp only [map_zero]
    | ht m n =>
      change mk k A S T M N (e.symm (e m)) n = mk k A S T M N m n
      rw [LinearEquiv.symm_apply_apply]
    | ha x y hx hy => simp only [map_add,hx,hy]
  right_inv z := by
    change BalancedTensor.mapLeft (k := k) N e.toLinearMap
      (BalancedTensor.mapLeft (k := k) N e.symm.toLinearMap z) = z
    induction z using BalancedTensor.induction_on with
    | hz => simp only [map_zero]
    | ht m n =>
      change mk k A S T M' N (e (e.symm m)) n = mk k A S T M' N m n
      rw [LinearEquiv.apply_symm_apply]
    | ha x y hx hy => simp only [map_add,hx,hy]
end TwoSidedTensor
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleTensorFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic
universe u
variable (k S A T N : Type u) [Field k] [Ring S] [Ring A] [Ring T]
  [Algebra k S] [Algebra k A] [Algebra k T]
variable [AddCommGroup N] [Module k N] [Module A N] [Module T N]
  [IsScalarTower k A N] [IsScalarTower k T N] [SMulCommClass T A N]

/-- Actual ordinary tensor with a fixed bimodule, preserving both outside actions. -/
public def bimoduleTensorFunctor : ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ) ⥤ ModuleCat.{u} (S ⊗[k] T) where
  obj M := ModuleCat.of _ (TwoSidedTensor k A S T (BimoduleCoefficients k S A M) N)
  map f := ModuleCat.ofHom (TwoSidedTensor.map (T := T) (N := N)
    (BimoduleCoefficients.map k S A f) (BimoduleCoefficients.map_left k S A f))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.restrictScalars_injective k
    apply BalancedTensor.ext
    intro m n
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.restrictScalars_injective k
    apply BalancedTensor.ext
    intro m n
    rfl

public instance bimoduleTensorFunctor_additive : (bimoduleTensorFunctor k S A T N).Additive where
  map_add {M M'} {f g} := by
    dsimp only [bimoduleTensorFunctor]
    apply ModuleCat.hom_ext
    apply LinearMap.restrictScalars_injective k
    apply BalancedTensor.ext
    intro m n
    exact congrArg (fun h => h n)
      ((BalancedTensor.mk k A (BimoduleCoefficients k S A M') N).map_add (f.hom m) (g.hom m))
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryResolutionModels ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic
universe u

/-- A finite model for tensoring a genuine bimodule complex, with its support and right projectivity proved. -/
public structure FiniteProjectiveBimoduleComplex (k S A : Type u) [Field k] [Ring S] [Ring A]
    [Algebra k S] [Algebra k A] where
  complex : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ
  size : ℕ
  degrees : Fin size → ℤ
  strictMono : StrictMono degrees
  support : ∀ n, n ∉ Set.range degrees → IsZero (complex.X n)
  rightProjective : ∀ n, Module.Projective Aᵐᵒᵖ (BimoduleCoefficients k S A (complex.X n))

namespace FiniteProjectiveBimoduleComplex
variable {k S A : Type u} [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable (Q : FiniteProjectiveBimoduleComplex k S A)

public instance rightTerm_projective (n : ℤ) : Module.Projective Aᵐᵒᵖ
    (ComplexTensor.rightTerm k A (BimoduleComplexTensor.rightComplex k S A Q.complex) n) := Q.rightProjective n

public abbrev tensorFunctor := BimoduleComplexTensor.totalFunctor k S A Q.complex Q.degrees Q.strictMono

/-- The certified model inverts every input quasi-isomorphism; no condition is placed on the input complex. -/
theorem tensorFunctor_quasiIso {Z Z' : CochainComplex (ModuleCat.{u} A) ℤ} (f : Z ⟶ Z') [QuasiIso f] :
    QuasiIso (Q.tensorFunctor.map f) :=
  BimoduleComplexTensor.totalFunctor_quasiIso k S A Q.complex Q.degrees Q.strictMono f

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} A)] [HasDerivedCategory.{u+1} (ModuleCat.{u} S)]

public def derivedTensor : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} S) :=
  BimoduleComplexTensor.derivedTotal k S A Q.complex Q.degrees Q.strictMono

public def comparison : DerivedCategory.Q ⋙ Q.derivedTensor ≅ Q.tensorFunctor ⋙ DerivedCategory.Q :=
  BimoduleComplexTensor.derivedTotalComparison k S A Q.complex Q.degrees Q.strictMono
end FiniteProjectiveBimoduleComplex

/-- A genuine ordinary bimodule supplied with an actual bounded right-projective resolution. -/
public structure BoundedBimoduleResolution (k S A : Type u) [Field k] [Ring S] [Ring A]
    [Algebra k S] [Algebra k A] (M : ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) extends FiniteProjectiveBimoduleComplex k S A where
  augmentation : complex ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj M
  augmentation_quasiIso : QuasiIso augmentation

namespace BoundedBimoduleResolution
variable {k S A : Type u} [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable {M : ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)} (Q : BoundedBimoduleResolution k S A M)
variable (B N : Type u) [Ring B] [Algebra k B]
variable [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
local instance : SMulCommClass Bᵐᵒᵖ A N := ⟨fun b a n => (smul_comm a b n).symm⟩
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (S ⊗[k] Bᵐᵒᵖ))]

/-- The resolved ordinary tensor object, in the native derived category retaining both outside actions.
The resolution, its quasi-isomorphism, finite support and right projectivity are fields of Q. -/
public def tensorOrdinary : DerivedCategory (ModuleCat.{u} (S ⊗[k] Bᵐᵒᵖ)) :=
  DerivedCategory.Q.obj (((bimoduleTensorFunctor k S A Bᵐᵒᵖ N).mapHomologicalComplex (.up ℤ)).obj Q.complex)
end BoundedBimoduleResolution
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryProductDimension ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ProductModules
universe u v
variable (L R : Type u) [Ring L] [Ring R] [Small.{v} L] [Small.{v} R]

omit [Small.{v} L] [Small.{v} R] in
/-- Exactness of actual inflation, with the module universe independent of the ring universe. -/
theorem firstInflation_preservesHomology :
    (firstInflation.{u,v} L R).PreservesHomology :=
  CategoryTheory.Functor.preservesHomology_of_map_exact _ (fun K hK => by
    rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
    exact hK)

omit [Small.{v} R] in
/-- Inflation from a factor preserves finite projective-dimension bounds, via actual projective covers. -/
theorem firstInflation_dimensionLE (n : ℕ) (M : ModuleCat.{v} L) [HasProjectiveDimensionLE M n] :
    HasProjectiveDimensionLE ((firstInflation L R).obj M) n := by
  induction n generalizing M with
  | zero =>
    have : Projective M := (projective_iff_hasProjectiveDimensionLT_one (X := M)).mpr inferInstance
    have := firstInflation_projective L R M
    infer_instance
  | succ n ih =>
    let S := M.projectiveShortComplex
    have hS := M.shortExact_projectiveShortComplex
    have : HasProjectiveDimensionLT S.X₁ (n+1) :=
      (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp inferInstance
    have hk := ih S.X₁
    have hp := firstInflation_projective L R S.X₂
    have := firstInflation_preservesHomology.{u,v} L R
    have : Mono ((firstInflation L R).map S.f) :=
      (ModuleCat.mono_iff_injective _).mpr ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f)
    have : Epi ((firstInflation L R).map S.g) :=
      (ModuleCat.epi_iff_surjective _).mpr ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)
    have hs : (S.map (firstInflation L R)).ShortExact := hS.map (firstInflation L R)
    exact (hs.hasProjectiveDimensionLT_X₃_iff n hp).mpr hk
end LittleFinitistic.ProductModules

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryProductSecondDimension ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ProductModules
universe u v
variable (L R : Type u) [Ring L] [Ring R]

local instance {R₁ R₂} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) : RingHomInvPair (↑e : R₁ →+* R₂) ↑e.symm := RingHomInvPair.of_ringEquiv e

/-- Swapping product factors identifies the two actual inflation constructions. -/
public def swapInflationEquiv (P : ModuleCat.{v} R) :
    (firstInflation R L).obj P ≃ₛₗ[RingHomClass.toRingHom (RingEquiv.prodComm : R × L ≃+* L × R)]
      (secondInflation L R).obj P where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Small.{v} L] [Small.{v} R]

theorem secondInflation_dimensionLE (n : ℕ) (P : ModuleCat.{v} R) [HasProjectiveDimensionLE P n] :
    HasProjectiveDimensionLE ((secondInflation L R).obj P) n := by
  have := firstInflation_dimensionLE R L n P
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv
    (RingEquiv.prodComm : R × L ≃+* L × R) (swapInflationEquiv L R P) n

/-- Each module over the product has the same finite bound as its two factors. -/
theorem product_module_bound (n : ℕ)
    (hL : ∀ M : ModuleCat.{v} L, projectiveDimension M ≤ (n : ℕ))
    (hR : ∀ M : ModuleCat.{v} R, projectiveDimension M ≤ (n : ℕ))
    (M : ModuleCat.{v} (L × R)) : projectiveDimension M ≤ (n : ℕ) := by
  have : HasProjectiveDimensionLE (firstObject L R M) n := (projectiveDimension_le_iff _ n).mp (hL _)
  have : HasProjectiveDimensionLE (secondObject L R M) n := (projectiveDimension_le_iff _ n).mp (hR _)
  have := firstInflation_dimensionLE L R n (firstObject L R M)
  have := secondInflation_dimensionLE L R n (secondObject L R M)
  let e := ModuleCat.biprodIsoProd ((firstInflation L R).obj (firstObject L R M))
    ((secondInflation L R).obj (secondObject L R M))
  have : HasProjectiveDimensionLT (pairObject L R M) (n+1) := hasProjectiveDimensionLT_of_iso e (n+1)
  have : HasProjectiveDimensionLT M (n+1) :=
    hasProjectiveDimensionLT_of_iso (splitting L R M).toModuleIso.symm (n+1)
  exact (projectiveDimension_le_iff _ n).mpr inferInstance
end LittleFinitistic.ProductModules

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryProductOpposite ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ProductModules
universe u v
variable (L R : Type u) [Ring L] [Ring R]

/-- The opposite of the actual product ring is the product of the two opposite rings. -/
public def oppositeEquiv : (L × R)ᵐᵒᵖ ≃+* Lᵐᵒᵖ × Rᵐᵒᵖ where
  toFun x := (MulOpposite.op x.unop.1,MulOpposite.op x.unop.2)
  invFun x := MulOpposite.op (x.1.unop,x.2.unop)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

public abbrev oppositeModule (M : ModuleCat.{v} (L × R)ᵐᵒᵖ) : ModuleCat.{v} (Lᵐᵒᵖ × Rᵐᵒᵖ) :=
  (ModuleCat.restrictScalars (oppositeEquiv L R).symm.toRingHom).obj M

local instance {R₁ R₂} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) : RingHomInvPair (↑e : R₁ →+* R₂) ↑e.symm := RingHomInvPair.of_ringEquiv e

public def oppositeModuleEquiv (M : ModuleCat.{v} (L × R)ᵐᵒᵖ) :
    M ≃ₛₗ[RingHomClass.toRingHom (oppositeEquiv L R)] oppositeModule L R M where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Small.{v} L] [Small.{v} R]

theorem opposite_product_module_bound (n : ℕ)
    (hL : ∀ M : ModuleCat.{v} Lᵐᵒᵖ, projectiveDimension M ≤ (n : ℕ))
    (hR : ∀ M : ModuleCat.{v} Rᵐᵒᵖ, projectiveDimension M ≤ (n : ℕ))
    (M : ModuleCat.{v} (L × R)ᵐᵒᵖ) : projectiveDimension M ≤ (n : ℕ) := by
  let : Small.{v} Lᵐᵒᵖ := small_of_injective (@MulOpposite.unop_injective L)
  let : Small.{v} Rᵐᵒᵖ := small_of_injective (@MulOpposite.unop_injective R)
  let : Small.{v} (L × R)ᵐᵒᵖ := small_of_injective (@MulOpposite.unop_injective (L × R))
  rw [ModuleCat.projectiveDimension_eq_of_semiLinearEquiv (oppositeEquiv L R) (oppositeModuleEquiv L R M)]
  exact product_module_bound Lᵐᵒᵖ Rᵐᵒᵖ n hL hR (oppositeModule L R M)
end LittleFinitistic.ProductModules

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryOffDiagonalProjective ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.OrdinarySimulation.OffDiagonal
universe u
variable (L R O T : Type u) [Ring L] [Ring R]
variable [AddCommGroup O] [AddCommGroup T] [Module Lᵐᵒᵖ O] [Module Rᵐᵒᵖ T]
open ProductModules

public abbrev inflatedPair : ModuleCat.{u} (Lᵐᵒᵖ × Rᵐᵒᵖ) := ModuleCat.of _
  (((firstInflation Lᵐᵒᵖ Rᵐᵒᵖ).obj (ModuleCat.of Lᵐᵒᵖ O)) ×
    ((secondInflation Lᵐᵒᵖ Rᵐᵒᵖ).obj (ModuleCat.of Rᵐᵒᵖ T)))

local instance {R₁ R₂} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) : RingHomInvPair (↑e : R₁ →+* R₂) ↑e.symm := RingHomInvPair.of_ringEquiv e

public def rightPairEquiv : OffDiagonal O T ≃ₛₗ[RingHomClass.toRingHom (oppositeEquiv L R)]
    inflatedPair L R O T where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Off-diagonal right projectivity follows from the actual two product-factor modules. -/
theorem right_projective [Module.Projective Lᵐᵒᵖ O] [Module.Projective Rᵐᵒᵖ T] :
    Module.Projective (L × R)ᵐᵒᵖ (OffDiagonal O T) := by
  let P := ModuleCat.of Lᵐᵒᵖ O
  let Q := ModuleCat.of Rᵐᵒᵖ T
  have : Projective P := ModuleCat.projective_of_categoryTheory_projective P
  have : Projective Q := ModuleCat.projective_of_categoryTheory_projective Q
  have : HasProjectiveDimensionLE P 0 := (projective_iff_hasProjectiveDimensionLT_one (X := P)).mp inferInstance
  have : HasProjectiveDimensionLE Q 0 := (projective_iff_hasProjectiveDimensionLT_one (X := Q)).mp inferInstance
  have := firstInflation_dimensionLE Lᵐᵒᵖ Rᵐᵒᵖ 0 P
  have := secondInflation_dimensionLE Lᵐᵒᵖ Rᵐᵒᵖ 0 Q
  let e := ModuleCat.biprodIsoProd ((firstInflation Lᵐᵒᵖ Rᵐᵒᵖ).obj P)
    ((secondInflation Lᵐᵒᵖ Rᵐᵒᵖ).obj Q)
  have : HasProjectiveDimensionLT (inflatedPair L R O T) 1 := hasProjectiveDimensionLT_of_iso e 1
  have : HasProjectiveDimensionLE (ModuleCat.of (L × R)ᵐᵒᵖ (OffDiagonal O T)) 0 :=
    ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv (oppositeEquiv L R).symm
      (rightPairEquiv L R O T).symm 0
  have : Projective (ModuleCat.of (L × R)ᵐᵒᵖ (OffDiagonal O T)) :=
    (projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of (L × R)ᵐᵒᵖ (OffDiagonal O T))).mpr inferInstance
  exact ModuleCat.projective_of_module_projective (ModuleCat.of (L × R)ᵐᵒᵖ (OffDiagonal O T))
end LittleFinitistic.OrdinarySimulation.OffDiagonal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleAugmentation ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.TensorResolution
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)

public abbrev bimoduleTerminal := RetainedBimodule k B (B ⊗[k] ChainAlgebra k l) (TerminalTensor B)
public abbrev bimoduleTerminalObject : ModuleCat.{u} (B ⊗[k] (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ) :=
  ModuleCat.of _ (bimoduleTerminal k B l)

public def bimoduleAugmentationHom : (bimoduleComplex k B l).X l ⟶ bimoduleTerminalObject k B l :=
  ModuleCat.ofHom (RetainedBimodule.map (k := k) (S := B) (A := B ⊗[k] ChainAlgebra k l)
    (augmentation k B l) (augmentation_left k B l))

/-- The actual augmentation of the genuine finite bimodule resolution. -/
public def bimoduleAugmentationMap : bimoduleComplex k B l ⟶
    (HomologicalComplex.single _ (.up ℕ) l).obj (bimoduleTerminalObject k B l) :=
  HomologicalComplex.mkHomToSingle (bimoduleAugmentationHom k B l) (by
    intro i hi
    change i+1=l at hi
    subst l
    change CochainComplex.of.d _ _ i (i+1) ≫ bimoduleAugmentationHom k B (i+1) = 0
    erw [CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun f => f x) (augmentation_comp k B i))

public def forgetBimoduleTerminal : (forgetBimodule k B l).obj (bimoduleTerminalObject k B l) ≅
    ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B) := by
  let e : (forgetBimodule k B l).obj (bimoduleTerminalObject k B l) ≃ₗ[(B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ]
      TerminalTensor B :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change (1:B) * (TerminalTensor.value B x * terminalAugmentation k B l r.unop) =
          TerminalTensor.value B x * terminalAugmentation k B l r.unop
        exact one_mul _ }
  exact e.toModuleIso

public def forgetAugmentationTargetIso :
    ((forgetBimodule k B l).mapHomologicalComplex (.up ℕ)).obj
      ((HomologicalComplex.single _ (.up ℕ) l).obj (bimoduleTerminalObject k B l)) ≅
    (HomologicalComplex.single _ (.up ℕ) l).obj
      (ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B)) :=
  (HomologicalComplex.singleMapHomologicalComplex (forgetBimodule k B l) (.up ℕ) l).app
      (bimoduleTerminalObject k B l) ≪≫
    (HomologicalComplex.single _ (.up ℕ) l).mapIso (forgetBimoduleTerminal k B l)
end LittleFinitistic.OrdinarySimulation.TensorResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleAugmentationQuasiIso ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.TensorResolution
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)

/-- The genuine augmentation becomes exactly the already verified right-module augmentation. -/
theorem forget_bimoduleAugmentation :
    (forgetBimoduleComplex k B l).hom ≫ augmentationMap k B l =
      ((forgetBimodule k B l).mapHomologicalComplex (.up ℕ)).map (bimoduleAugmentationMap k B l) ≫
        (forgetAugmentationTargetIso k B l).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : n = l
  · subst n
    change (forgetBimoduleTerm k B l l).hom ≫ (augmentationMap k B l).f l =
      (forgetBimodule k B l).map ((bimoduleAugmentationMap k B l).f l) ≫
        (forgetAugmentationTargetIso k B l).hom.f l
    have h₁ : (augmentationMap k B l).f l = augmentationHom k B l ≫
        (HomologicalComplex.singleObjXSelf (.up ℕ) l
          (ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B))).inv := by
      unfold augmentationMap
      apply HomologicalComplex.mkHomToSingle_f
    have h₂ : (bimoduleAugmentationMap k B l).f l = bimoduleAugmentationHom k B l ≫
        (HomologicalComplex.singleObjXSelf (.up ℕ) l (bimoduleTerminalObject k B l)).inv := by
      unfold bimoduleAugmentationMap
      apply HomologicalComplex.mkHomToSingle_f
    rw [h₁,h₂]
    change (forgetBimoduleTerm k B l l).hom ≫ augmentationHom k B l ≫
        (HomologicalComplex.singleObjXSelf (.up ℕ) l
          (ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B))).inv =
      (forgetBimodule k B l).map (bimoduleAugmentationHom k B l ≫
        (HomologicalComplex.singleObjXSelf (.up ℕ) l (bimoduleTerminalObject k B l)).inv) ≫
      ((HomologicalComplex.singleMapHomologicalComplex (forgetBimodule k B l) (.up ℕ) l).hom.app
        (bimoduleTerminalObject k B l)).f l ≫
      ((HomologicalComplex.single _ (.up ℕ) l).map (forgetBimoduleTerminal k B l).hom).f l
    rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.single_map_f_self]
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    rw [(forgetBimodule k B l).map_comp]
    have hc := ((forgetBimodule k B l).mapIso
      (HomologicalComplex.singleObjXSelf (.up ℕ) l (bimoduleTerminalObject k B l))).inv_hom_id_assoc
        ((forgetBimoduleTerminal k B l).hom ≫
          (HomologicalComplex.singleObjXSelf (.up ℕ) l
            (ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B))).inv)
    rw [Category.assoc]
    refine Eq.trans ?_ (congrArg (fun t => (forgetBimodule k B l).map (bimoduleAugmentationHom k B l) ≫ t) hc).symm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) l
      (ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B)) n hn).eq_of_tgt _ _

/-- Actual augmentation quasi-isomorphism with its outside left B-action retained. -/
theorem bimoduleAugmentationMap_quasiIso : QuasiIso (bimoduleAugmentationMap k B l) := by
  apply (RestrictionHomology.quasiIso_iff
    (Algebra.TensorProduct.includeRight (R := k) (A := B) (B := (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ)).toRingHom _).mp
  let g := ((forgetBimodule k B l).mapHomologicalComplex (.up ℕ)).map (bimoduleAugmentationMap k B l)
  let := augmentationMap_quasiIso k B l
  have h : QuasiIso (g ≫ (forgetAugmentationTargetIso k B l).hom) := by
    dsimp only [g]
    rw [← forget_bimoduleAugmentation]
    infer_instance
  exact (quasiIso_iff_comp_right g (forgetAugmentationTargetIso k B l).hom).mp h

/-- The source's augmentation in degrees [-l,0], as a genuine bimodule map. -/
public def integerBimoduleAugmentation : integerBimoduleComplex k B l ⟶
    (HomologicalComplex.single _ (.up ℤ) 0).obj (bimoduleTerminalObject k B l) :=
  HomologicalComplex.extendMap (bimoduleAugmentationMap k B l) (degreeEmbedding l) ≫
    (HomologicalComplex.extendSingleIso (e := degreeEmbedding l)
      (X := bimoduleTerminalObject k B l) l 0 (by simp)).hom

theorem integerBimoduleAugmentation_quasiIso : QuasiIso (integerBimoduleAugmentation k B l) := by
  have := bimoduleAugmentationMap_quasiIso k B l
  exact inferInstanceAs (QuasiIso
    (HomologicalComplex.extendMap (bimoduleAugmentationMap k B l) (degreeEmbedding l) ≫
      (HomologicalComplex.extendSingleIso (e := degreeEmbedding l)
        (X := bimoduleTerminalObject k B l) l 0 (by simp)).hom))
end LittleFinitistic.OrdinarySimulation.TensorResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryXResolution ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.XResolution
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)

public abbrev ordinaryOObject : ModuleCat.{u} ((B ⊗[k] ChainAlgebra k l) ⊗[k] Bᵐᵒᵖ) :=
  RetainedBimodule.object k (B ⊗[k] ChainAlgebra k l) B (BimoduleO P a l)

public abbrev ordinaryOComplex : CochainComplex (ModuleCat.{u} ((B ⊗[k] ChainAlgebra k l) ⊗[k] Bᵐᵒᵖ)) ℤ :=
  (HomologicalComplex.single _ (.up ℤ) 0).obj (ordinaryOObject P a l)

/-- The manuscript's actual Q_X = O[0] ⊕ Q_T, with both D-actions retained. -/
public def complex := OffDiagonal.complex k B (B ⊗[k] ChainAlgebra k l)
  (ordinaryOComplex P a l) (TensorResolution.integerBimoduleComplex k B l)

public abbrev target := OffDiagonal.complex k B (B ⊗[k] ChainAlgebra k l)
  (ordinaryOComplex P a l)
  ((HomologicalComplex.single _ (.up ℤ) 0).obj (TensorResolution.bimoduleTerminalObject k B l))

/-- The identity on O and the genuine terminal augmentation give a D-bimodule chain map. -/
public def augmentation : complex P a l ⟶ target P a l :=
  OffDiagonal.complexMap k B (B ⊗[k] ChainAlgebra k l) (𝟙 _)
    (TensorResolution.integerBimoduleAugmentation k B l)

theorem ordinaryOComplex_right_projective
    [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)] (n : ℤ) :
    Module.Projective Bᵐᵒᵖ (BimoduleCoefficients k (B ⊗[k] ChainAlgebra k l) B
      ((ordinaryOComplex P a l).X n)) := by
  let F : ModuleCat.{u} ((B ⊗[k] ChainAlgebra k l) ⊗[k] Bᵐᵒᵖ) ⥤ ModuleCat.{u} Bᵐᵒᵖ := ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight (R := k) (A := B ⊗[k] ChainAlgebra k l) (B := Bᵐᵒᵖ)).toRingHom
  by_cases hn : n = 0
  · subst n
    have := ordinaryO_right_projective P a l
    have : Module.Projective Bᵐᵒᵖ (F.obj (ordinaryOObject P a l)) :=
      Module.Projective.of_equiv (RetainedBimodule.rightEquiv k (B ⊗[k] ChainAlgebra k l) B (BimoduleO P a l)).symm
    have : Projective (F.obj (ordinaryOObject P a l)) := ModuleCat.projective_of_categoryTheory_projective _
    have : Projective (F.obj ((ordinaryOComplex P a l).X 0)) := Projective.of_iso
      (F.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ordinaryOObject P a l))).symm inferInstance
    exact ModuleCat.projective_of_module_projective (F.obj ((ordinaryOComplex P a l).X 0))
  · have hz := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ordinaryOObject P a l) n hn
    have : Projective (F.obj ((ordinaryOComplex P a l).X n)) := (F.map_isZero hz).projective
    exact ModuleCat.projective_of_module_projective (F.obj ((ordinaryOComplex P a l).X n))

/-- Every actual term of Q_X is right-D-projective; no left projectivity is assumed. -/
theorem right_projective
    [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)] (n : ℤ) :
    Module.Projective (AlgebraD k l B)ᵐᵒᵖ
      (BimoduleCoefficients k (AlgebraD k l B) (AlgebraD k l B) ((complex P a l).X n)) := by
  have := ordinaryOComplex_right_projective P a l n
  have : Module.Projective (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ
      (BimoduleCoefficients k B (B ⊗[k] ChainAlgebra k l)
        ((TensorResolution.integerBimoduleComplex k B l).X n)) :=
    TensorResolution.integerBimoduleRight_projective k B l n
  have := OffDiagonal.right_projective B (B ⊗[k] ChainAlgebra k l)
    (BimoduleCoefficients k (B ⊗[k] ChainAlgebra k l) B ((ordinaryOComplex P a l).X n))
    (BimoduleCoefficients k B (B ⊗[k] ChainAlgebra k l) ((TensorResolution.integerBimoduleComplex k B l).X n))
  exact Module.Projective.of_equiv (RetainedBimodule.rightEquiv k (AlgebraD k l B) (AlgebraD k l B) _).symm

/-- The support of the genuine resolution is exactly bounded by [-l,0]. -/
theorem vanishes (n : ℤ) (hn : n < -(l:ℤ) ∨ 0 < n) : IsZero ((complex P a l).X n) := by
  have hn0 : n ≠ 0 := by omega
  have hO := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ordinaryOObject P a l) n hn0
  have hT : IsZero ((TensorResolution.integerBimoduleComplex k B l).X n) := hn.elim
    (TensorResolution.integerBimodule_lower k B l n) (TensorResolution.integerBimodule_upper k B l n)
  have := ModuleCat.isZero_iff_subsingleton.mp hO
  have := ModuleCat.isZero_iff_subsingleton.mp hT
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact inferInstanceAs (Subsingleton (((ordinaryOComplex P a l).X n) ×
    ((TensorResolution.integerBimoduleComplex k B l).X n)))
end LittleFinitistic.OrdinarySimulation.XResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryPairComplex ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
namespace LittleFinitistic.PairComplex
universe u
variable {k : Type u} [Ring k]
variable (O T : CochainComplex (ModuleCat.{u} k) ℤ)

public def complex : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of k (O.X n × T.X n))
    (fun n => ModuleCat.ofHom ((O.d n (n+1)).hom.prodMap (T.d n (n+1)).hom)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Prod.ext (congrArg (fun h => h.hom x.1) (O.d_comp_d n (n+1) ((n+1)+1)))
        (congrArg (fun h => h.hom x.2) (T.d_comp_d n (n+1) ((n+1)+1))))

theorem complex_d (n : ℤ) : (complex O T).d n (n+1) =
    ModuleCat.ofHom ((O.d n (n+1)).hom.prodMap (T.d n (n+1)).hom) :=
  CochainComplex.of_d (fun n => ModuleCat.of k (O.X n × T.X n))
    (fun n => ModuleCat.ofHom ((O.d n (n+1)).hom.prodMap (T.d n (n+1)).hom)) n

public def fst : complex O T ⟶ O where
  f n := ModuleCat.ofHom (LinearMap.fst k (O.X n) (T.X n))
  comm' n m h := by
    change n+1=m at h
    subst m
    rw [complex_d]
    rfl

public def snd : complex O T ⟶ T where
  f n := ModuleCat.ofHom (LinearMap.snd k (O.X n) (T.X n))
  comm' n m h := by
    change n+1=m at h
    subst m
    rw [complex_d]
    rfl

public def inl : O ⟶ complex O T where
  f n := ModuleCat.ofHom (LinearMap.inl k (O.X n) (T.X n))
  comm' n m h := by
    change n+1=m at h
    subst m
    rw [complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl ((T.d n (n+1)).hom.map_zero)

public def inr : T ⟶ complex O T where
  f n := ModuleCat.ofHom (LinearMap.inr k (O.X n) (T.X n))
  comm' n m h := by
    change n+1=m at h
    subst m
    rw [complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext ((O.d n (n+1)).hom.map_zero) rfl

@[simp] theorem inl_fst : inl O T ≫ fst O T = 𝟙 O := by ext degree element; rfl
@[simp] theorem inl_snd : inl O T ≫ snd O T = 0 := by ext degree element; rfl
@[simp] theorem inr_fst : inr O T ≫ fst O T = 0 := by ext degree element; rfl
@[simp] theorem inr_snd : inr O T ≫ snd O T = 𝟙 T := by ext degree element; rfl

/-- The actual coordinate complex is the native binary biproduct. -/
public def biprodIso : complex O T ≅ O ⊞ T where
  hom := biprod.lift (fst O T) (snd O T)
  inv := biprod.desc (inl O T) (inr O T)
  hom_inv_id := by
    rw [biprod.lift_desc]
    ext n x
    exact Prod.ext (add_zero _) (zero_add _)
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [Category.assoc]
end LittleFinitistic.PairComplex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryPairQuasiIso ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
namespace LittleFinitistic.PairComplex
universe u
variable {k : Type u} [Ring k]
variable {O O' T T' : CochainComplex (ModuleCat.{u} k) ℤ}

public def map (f : O ⟶ O') (g : T ⟶ T') : complex O T ⟶ complex O' T' where
  f n := ModuleCat.ofHom ((f.f n).hom.prodMap (g.f n).hom)
  comm' n m h := by
    change n+1=m at h
    subst m
    rw [complex_d,complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (congrArg (fun h => h.hom x.1) (f.comm n (n+1)))
      (congrArg (fun h => h.hom x.2) (g.comm n (n+1)))

theorem biprodIso_natural (f : O ⟶ O') (g : T ⟶ T') :
    map f g ≫ (biprodIso O' T').hom = (biprodIso O T).hom ≫ biprod.map f g := by
  apply biprod.hom_ext
  · simp only [biprodIso,Category.assoc,biprod.lift_fst,biprod.map_fst,biprod.lift_fst_assoc]
    ext n x
    rfl
  · simp only [biprodIso,Category.assoc,biprod.lift_snd,biprod.map_snd,biprod.lift_snd_assoc]
    ext n x
    rfl

/-- Native binary biproducts preserve actual quasi-isomorphisms. -/
theorem biprodMap_quasiIso (f : O ⟶ O') (g : T ⟶ T') [QuasiIso f] [QuasiIso g] :
    QuasiIso (biprod.map f g) := by
  constructor
  intro i
  apply (quasiIsoAt_iff_isIso_homologyMap _ i).mpr
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) i
  let : H.Additive := inferInstanceAs ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) i).Additive)
  let : PreservesFiniteBiproducts H := Functor.preservesFiniteBiproductsOfAdditive H
  let : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBiproducts H
  have : IsIso (H.map f) := (quasiIsoAt_iff_isIso_homologyMap f i).mp inferInstance
  have : IsIso (H.map g) := (quasiIsoAt_iff_isIso_homologyMap g i).mp inferInstance
  change IsIso (H.map (biprod.map f g))
  have he : H.map (biprod.map f g) ≫ (H.mapBiprod O' T').hom =
      (H.mapBiprod O T).hom ≫ biprod.map (H.map f) (H.map g) := by
    apply biprod.hom_ext
    · simp only [Functor.mapBiprod_hom,Category.assoc,biprod.lift_fst,biprod.map_fst,biprod.lift_fst_assoc,← H.map_comp]
    · simp only [Functor.mapBiprod_hom,Category.assoc,biprod.lift_snd,biprod.map_snd,biprod.lift_snd_assoc,← H.map_comp]
  have : IsIso (biprod.map (H.map f) (H.map g)) := by
    refine ⟨⟨biprod.map (inv (H.map f)) (inv (H.map g)), ?_, ?_⟩⟩
    · apply biprod.hom_ext <;> simp [Category.assoc]
    · apply biprod.hom_ext <;> simp [Category.assoc]
  have h : IsIso (H.map (biprod.map f g) ≫ (H.mapBiprod O' T').hom) := by
    rw [he]
    infer_instance
  exact (isIso_comp_right_iff _ (H.mapBiprod O' T').hom).mp h

/-- Coordinatewise quasi-isomorphisms give a quasi-isomorphism of the actual direct sum. -/
theorem map_quasiIso (f : O ⟶ O') (g : T ⟶ T') [QuasiIso f] [QuasiIso g] :
    QuasiIso (map f g) := by
  have := biprodMap_quasiIso f g
  have h : QuasiIso (map f g ≫ (biprodIso O' T').hom) := by
    rw [biprodIso_natural]
    infer_instance
  exact (quasiIso_iff_comp_right (map f g) (biprodIso O' T').hom).mp h
end LittleFinitistic.PairComplex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryOffDiagonalForget ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.OffDiagonal
universe u
variable (k L R : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]
variable (O : CochainComplex (ModuleCat.{u} (R ⊗[k] Lᵐᵒᵖ)) ℤ)
variable (T : CochainComplex (ModuleCat.{u} (L ⊗[k] Rᵐᵒᵖ)) ℤ)

public def forgetTermIso (n : ℤ) : (underlyingComplex (k := k) (complex k L R O T)).X n ≅
    (PairComplex.complex (underlyingComplex (k := k) O) (underlyingComplex (k := k) T)).X n :=
  (RetainedBimodule.scalarEquiv k (L × R) (L × R)
    (OffDiagonal (BimoduleCoefficients k R L (O.X n)) (BimoduleCoefficients k L R (T.X n)))).toModuleIso

/-- Forgetting the two outside actions gives the actual coordinate direct-sum complex. -/
public def forgetIso : underlyingComplex (k := k) (complex k L R O T) ≅
    PairComplex.complex (underlyingComplex (k := k) O) (underlyingComplex (k := k) T) :=
  HomologicalComplex.Hom.isoOfComponents (forgetTermIso k L R O T) (by
    intro n m h
    change n+1=m at h
    subst m
    change (forgetTermIso k L R O T n).hom ≫ _ =
      (ModuleCat.restrictScalars (algebraMap k ((L × R) ⊗[k] (L × R)ᵐᵒᵖ))).map
        ((complex k L R O T).d n (n+1)) ≫ (forgetTermIso k L R O T (n+1)).hom
    rw [complex_d,PairComplex.complex_d]
    rfl)

variable {O T} {O' : CochainComplex (ModuleCat.{u} (R ⊗[k] Lᵐᵒᵖ)) ℤ}
variable {T' : CochainComplex (ModuleCat.{u} (L ⊗[k] Rᵐᵒᵖ)) ℤ}

theorem forgetIso_natural (f : O ⟶ O') (g : T ⟶ T') :
    ((ModuleCat.restrictScalars (algebraMap k ((L × R) ⊗[k] (L × R)ᵐᵒᵖ))).mapHomologicalComplex (.up ℤ)).map
      (complexMap k L R f g) ≫ (forgetIso k L R O' T').hom =
    (forgetIso k L R O T).hom ≫ PairComplex.map
      (((ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Lᵐᵒᵖ))).mapHomologicalComplex (.up ℤ)).map f)
      (((ModuleCat.restrictScalars (algebraMap k (L ⊗[k] Rᵐᵒᵖ))).mapHomologicalComplex (.up ℤ)).map g) := by
  ext n x
  rfl

/-- The actual off-diagonal map is a quasi-isomorphism when its two components are. -/
theorem complexMap_quasiIso (f : O ⟶ O') (g : T ⟶ T') [QuasiIso f] [QuasiIso g] :
    QuasiIso (complexMap k L R f g) := by
  apply (RestrictionHomology.quasiIso_iff (algebraMap k ((L × R) ⊗[k] (L × R)ᵐᵒᵖ)) _).mp
  let f' := ((ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Lᵐᵒᵖ))).mapHomologicalComplex (.up ℤ)).map f
  let g' := ((ModuleCat.restrictScalars (algebraMap k (L ⊗[k] Rᵐᵒᵖ))).mapHomologicalComplex (.up ℤ)).map g
  have : QuasiIso f' := (RestrictionHomology.quasiIso_iff (algebraMap k (R ⊗[k] Lᵐᵒᵖ)) f).mpr inferInstance
  have : QuasiIso g' := (RestrictionHomology.quasiIso_iff (algebraMap k (L ⊗[k] Rᵐᵒᵖ)) g).mpr inferInstance
  have := PairComplex.map_quasiIso f' g'
  let h := ((ModuleCat.restrictScalars (algebraMap k ((L × R) ⊗[k] (L × R)ᵐᵒᵖ))).mapHomologicalComplex (.up ℤ)).map
    (complexMap k L R f g)
  have hh : QuasiIso (h ≫ (forgetIso k L R O' T').hom) := by
    dsimp only [h]
    rw [forgetIso_natural]
    exact inferInstanceAs (QuasiIso ((forgetIso k L R O T).hom ≫ PairComplex.map f' g'))
  exact (quasiIso_iff_comp_right h (forgetIso k L R O' T').hom).mp hh
end LittleFinitistic.OrdinarySimulation.OffDiagonal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryOffDiagonalSingle ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.OffDiagonal
universe u
variable (k L R : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]
variable (O : ModuleCat.{u} (R ⊗[k] Lᵐᵒᵖ)) (T : ModuleCat.{u} (L ⊗[k] Rᵐᵒᵖ))

public abbrev singles : CochainComplex (ModuleCat.{u} ((L × R) ⊗[k] (L × R)ᵐᵒᵖ)) ℤ :=
  complex k L R ((HomologicalComplex.single _ (.up ℤ) 0).obj O)
    ((HomologicalComplex.single _ (.up ℤ) 0).obj T)

theorem singles_isZero (n : ℤ) (hn : n ≠ 0) : IsZero ((singles k L R O T).X n) :=
  object_isZero k L R (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 O n hn)
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 T n hn)

public def singleTermIso (n : ℤ) : (singles k L R O T).X n ≅
    ((HomologicalComplex.single _ (.up ℤ) 0).obj (object k L R O T)).X n := by
  by_cases hn : n = 0
  · subst n
    exact objectIso k L R (HomologicalComplex.singleObjXSelf (.up ℤ) 0 O)
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 T) ≪≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (object k L R O T)).symm
  · exact (singles_isZero k L R O T n hn).iso
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (object k L R O T) n hn)

/-- The off-diagonal direct sum of two ordinary modules is their ordinary bimodule in degree zero. -/
public def singleIso : singles k L R O T ≅
    (HomologicalComplex.single _ (.up ℤ) 0).obj (object k L R O T) :=
  HomologicalComplex.Hom.isoOfComponents (singleTermIso k L R O T) (by
    intro n m h
    change n+1=m at h
    by_cases hn : n = 0
    · have hm : m ≠ 0 := by omega
      exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (object k L R O T) m hm).eq_of_tgt _ _
    · exact (singles_isZero k L R O T n hn).eq_of_src _ _)
end LittleFinitistic.OrdinarySimulation.OffDiagonal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryRetainedCongruence ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.RetainedBimodule
universe u
variable {k S A M N : Type u} [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable [AddCommGroup M] [Module k M] [Module S M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k S M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass S Aᵐᵒᵖ M]
variable [AddCommGroup N] [Module k N] [Module S N] [Module Aᵐᵒᵖ N]
  [IsScalarTower k S N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass S Aᵐᵒᵖ N]

/-- An actual right-linear, left-equivariant equivalence retains both actions. -/
public def congr (f : M ≃ₗ[Aᵐᵒᵖ] N) (hf : ∀ (s : S) x, f (s • x) = s • f x) :
    RetainedBimodule k S A M ≃ₗ[S ⊗[k] Aᵐᵒᵖ] RetainedBimodule k S A N where
  __ := map (k := k) f.toLinearMap hf
  invFun := f.symm
  left_inv := f.left_inv
  right_inv := f.right_inv
end LittleFinitistic.RetainedBimodule
namespace LittleFinitistic.OrdinarySimulation.OffDiagonal
universe u
variable {L R O O' T T' : Type u} [Ring L] [Ring R]
variable [AddCommGroup O] [AddCommGroup O'] [AddCommGroup T] [AddCommGroup T']
variable [Module Lᵐᵒᵖ O] [Module Lᵐᵒᵖ O'] [Module Rᵐᵒᵖ T] [Module Rᵐᵒᵖ T']

public def congr (f : O ≃ₗ[Lᵐᵒᵖ] O') (g : T ≃ₗ[Rᵐᵒᵖ] T') :
    OffDiagonal O T ≃ₗ[(L × R)ᵐᵒᵖ] OffDiagonal O' T' where
  toFun x := (f x.1,g x.2)
  invFun x := (f.symm x.1,g.symm x.2)
  left_inv x := Prod.ext (f.left_inv x.1) (g.left_inv x.2)
  right_inv x := Prod.ext (f.right_inv x.1) (g.right_inv x.2)
  map_add' left right := Prod.ext (f.map_add left.1 right.1) (g.map_add left.2 right.2)
  map_smul' d x := Prod.ext (f.map_smul (MulOpposite.op d.unop.1) x.1)
    (g.map_smul (MulOpposite.op d.unop.2) x.2)
end LittleFinitistic.OrdinarySimulation.OffDiagonal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryXAugmentation ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.XResolution
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)

/-- The actual ordinary X, represented as a genuine D-bimodule. -/
public abbrev ordinaryXObject : ModuleCat.{u} ((AlgebraD k l B) ⊗[k] (AlgebraD k l B)ᵐᵒᵖ) :=
  RetainedBimodule.object k (AlgebraD k l B) (AlgebraD k l B) (BimoduleX P a l)

public def recoveredObjectIso : OffDiagonal.object k B (B ⊗[k] ChainAlgebra k l)
    (ordinaryOObject P a l) (TensorResolution.bimoduleTerminalObject k B l) ≅ ordinaryXObject P a l := by
  let eO := RetainedBimodule.rightEquiv k (B ⊗[k] ChainAlgebra k l) B (BimoduleO P a l)
  let eT := RetainedBimodule.rightEquiv k B (B ⊗[k] ChainAlgebra k l) (TerminalTensor B)
  let e := OffDiagonal.congr eO eT
  have he (d : AlgebraD k l B) x : e (d • x) = d • e x := by
    apply Prod.ext
    · exact RetainedBimodule.rightEquiv_left k (B ⊗[k] ChainAlgebra k l) B (BimoduleO P a l) d.2 x.1
    · exact RetainedBimodule.rightEquiv_left k B (B ⊗[k] ChainAlgebra k l) (TerminalTensor B) d.1 x.2
  exact (RetainedBimodule.congr (k := k) e he).toModuleIso

/-- The previous component target is exactly X in degree zero, with both D-actions. -/
public def targetIso : target P a l ≅ (HomologicalComplex.single _ (.up ℤ) 0).obj (ordinaryXObject P a l) :=
  OffDiagonal.singleIso k B (B ⊗[k] ChainAlgebra k l) (ordinaryOObject P a l)
    (TensorResolution.bimoduleTerminalObject k B l) ≪≫
    (HomologicalComplex.single _ (.up ℤ) 0).mapIso (recoveredObjectIso P a l)

public def augmentationToX : complex P a l ⟶
    (HomologicalComplex.single _ (.up ℤ) 0).obj (ordinaryXObject P a l) :=
  augmentation P a l ≫ (targetIso P a l).hom

/-- The actual bounded right-projective complex augments quasi-isomorphically to X. -/
theorem augmentationToX_quasiIso : QuasiIso (augmentationToX P a l) := by
  have := TensorResolution.integerBimoduleAugmentation_quasiIso k B l
  have : QuasiIso (augmentation P a l) := OffDiagonal.complexMap_quasiIso k B (B ⊗[k] ChainAlgebra k l)
    (𝟙 (ordinaryOComplex P a l)) (TensorResolution.integerBimoduleAugmentation k B l)
  unfold augmentationToX
  infer_instance
end LittleFinitistic.OrdinarySimulation.XResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinarySourceResolutionModels ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

namespace TensorResolution

theorem finiteDegrees_range (l : ℕ) (n : ℤ) : n ∈ Set.range (finiteDegrees l) ↔ -(l:ℤ) ≤ n ∧ n ≤ 0 := by
  constructor
  · rintro ⟨i,rfl⟩
    dsimp [finiteDegrees]
    have hi := i.isLt
    omega
  · rintro ⟨hlo,hhi⟩
    let j := (n+(l:ℤ)).toNat
    have hj : (j:ℤ) = n+(l:ℤ) := Int.toNat_of_nonneg (by omega)
    refine ⟨⟨j,by omega⟩,?_⟩
    dsimp [finiteDegrees]
    omega

/-- The actual Q_T augmentation with all source resolution obligations proved. -/
public def resolutionModel (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ) :
    BoundedBimoduleResolution k B (B ⊗[k] ChainAlgebra k l) (bimoduleTerminalObject k B l) where
  complex := integerBimoduleComplex k B l
  size := l+1
  degrees := finiteDegrees l
  strictMono := finiteDegrees_strictMono l
  support n hn := by
    have h : n < -(l:ℤ) ∨ 0 < n := by
      have := (finiteDegrees_range l n).not.mp hn
      omega
    exact h.elim (integerBimodule_lower k B l n) (integerBimodule_upper k B l n)
  rightProjective n := integerBimoduleRight_projective k B l n
  augmentation := integerBimoduleAugmentation k B l
  augmentation_quasiIso := integerBimoduleAugmentation_quasiIso k B l
end TensorResolution

variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)
variable [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)]

/-- The actual Q_X resolution with no assumed augmentation, projectivity, or support theorem. -/
public def XResolution.resolutionModel :
    BoundedBimoduleResolution k (AlgebraD k l B) (AlgebraD k l B) (XResolution.ordinaryXObject P a l) where
  complex := XResolution.complex P a l
  size := l+1
  degrees := TensorResolution.finiteDegrees l
  strictMono := TensorResolution.finiteDegrees_strictMono l
  support n hn := by
    apply XResolution.vanishes P a l n
    have := (TensorResolution.finiteDegrees_range l n).not.mp hn
    omega
  rightProjective n := XResolution.right_projective P a l n
  augmentation := XResolution.augmentationToX P a l
  augmentation_quasiIso := XResolution.augmentationToX_quasiIso P a l

/-- The actual P[b] itself is a finite right-projective tensor model with exactly the source support. -/
public def shiftedResolutionModel (b : ℤ) (hb : a+(l:ℤ)=b)
    (hP : ∀ n : ℤ, n < a ∨ b < n → IsZero (P.X n)) : FiniteProjectiveBimoduleComplex k B B where
  complex := P⟦b⟧
  size := l+1
  degrees := TensorResolution.finiteDegrees l
  strictMono := TensorResolution.finiteDegrees_strictMono l
  support n hn := by
    change IsZero (P.X (n+b))
    apply hP
    have := (TensorResolution.finiteDegrees_range l n).not.mp hn
    omega
  rightProjective n := shifted_right_projective P b n
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryXDerivedTensor ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.OrdinarySimulation.XResolution
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)
variable [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)]

public instance rightTerm_projective (n : ℤ) : Module.Projective (AlgebraD k l B)ᵐᵒᵖ
    (ComplexTensor.rightTerm k (AlgebraD k l B)
      (BimoduleComplexTensor.rightComplex k (AlgebraD k l B) (AlgebraD k l B) (complex P a l)) n) :=
  right_projective P a l n

/-- Tensor with the actual right-projective Q_X on arbitrary input complexes of D-modules. -/
public abbrev tensorFunctor := BimoduleComplexTensor.totalFunctor k (AlgebraD k l B) (AlgebraD k l B)
  (complex P a l) (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l)

theorem tensorFunctor_quasiIso {Z Z' : CochainComplex (ModuleCat.{u} (AlgebraD k l B)) ℤ}
    (f : Z ⟶ Z') [QuasiIso f] : QuasiIso ((tensorFunctor P a l).map f) :=
  BimoduleComplexTensor.totalFunctor_quasiIso k (AlgebraD k l B) (AlgebraD k l B)
    (complex P a l) (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l) f

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (AlgebraD k l B))]

/-- The derived endofunctor obtained from the actual bounded resolution of X. -/
public def derivedTensor : DerivedCategory (ModuleCat.{u} (AlgebraD k l B)) ⥤
    DerivedCategory (ModuleCat.{u} (AlgebraD k l B)) :=
  BimoduleComplexTensor.derivedTotal k (AlgebraD k l B) (AlgebraD k l B) (complex P a l)
    (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l)

public def derivedTensorComparison : DerivedCategory.Q ⋙ derivedTensor P a l ≅
    tensorFunctor P a l ⋙ DerivedCategory.Q :=
  BimoduleComplexTensor.derivedTotalComparison k (AlgebraD k l B) (AlgebraD k l B) (complex P a l)
    (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l)
end LittleFinitistic.OrdinarySimulation.XResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFirstBlockTensor ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.OrdinarySimulation.FirstBlockTensor
universe u
variable (k L R O T Z : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]
variable [AddCommGroup O] [Module k O] [Module R O] [Module Lᵐᵒᵖ O]
  [IsScalarTower k R O] [IsScalarTower k Lᵐᵒᵖ O] [SMulCommClass R Lᵐᵒᵖ O]
variable [AddCommGroup T] [Module k T] [Module L T] [Module Rᵐᵒᵖ T]
  [IsScalarTower k L T] [IsScalarTower k Rᵐᵒᵖ T] [SMulCommClass L Rᵐᵒᵖ T]
variable [AddCommGroup Z] [Module k Z] [Module L Z] [IsScalarTower k L Z]

public abbrev source := LeftTensor k (L × R) (L × R) (OffDiagonal O T) (BlockModule.First k L R Z)
public abbrev target := BlockModule.Second k L R (LeftTensor k L R O Z)

public def forward : source k L R O T Z →ₗ[k] target k L R O Z :=
  BalancedTensor.lift ((BalancedTensor.mk k L O Z).compl₁₂
    (show OffDiagonal O T →ₗ[k] O from LinearMap.fst k O T)
    (show BlockModule.First k L R Z →ₗ[k] Z from LinearMap.id)) (by
      intro d x z
      exact BalancedTensor.balance (k := k) (A := L) (M := O) (N := Z) d.1 x.1 (show Z from z))

public def inverse : target k L R O Z →ₗ[k] source k L R O T Z :=
  BalancedTensor.lift ((BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.First k L R Z)).compl₁₂
    (show O →ₗ[k] OffDiagonal O T from LinearMap.inl k O T)
    (show Z →ₗ[k] BlockModule.First k L R Z from LinearMap.id)) (by
      intro a o z
      have h := BalancedTensor.balance (k := k) (A := L × R) (M := OffDiagonal O T)
        (N := BlockModule.First k L R Z) (a,0) (o,0) z
      change BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.First k L R Z)
          (MulOpposite.op a • o,(0:Rᵐᵒᵖ) • (0:T)) (show BlockModule.First k L R Z from z) =
        BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.First k L R Z) (o,0)
          (show BlockModule.First k L R Z from a • z) at h
      rw [smul_zero] at h
      exact h)

omit [Algebra k L] [Algebra k R] [Module R O] [IsScalarTower k R O]
  [IsScalarTower k Lᵐᵒᵖ O] [SMulCommClass R Lᵐᵒᵖ O] [Module L T]
  [IsScalarTower k L T] [IsScalarTower k Rᵐᵒᵖ T] [SMulCommClass L Rᵐᵒᵖ T]
  [IsScalarTower k L Z] in
theorem other_block_zero (t : T) (z : BlockModule.First k L R Z) :
    BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.First k L R Z) (0,t) z = 0 := by
  have h := BalancedTensor.balance (k := k) (A := L × R) (M := OffDiagonal O T)
    (N := BlockModule.First k L R Z) (0,1) (0,t) z
  change BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.First k L R Z)
      ((0:Lᵐᵒᵖ) • (0:O),(1:Rᵐᵒᵖ) • t) z =
    BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.First k L R Z) (0,t) ((0:L) • (show Z from z)) at h
  erw [zero_smul, one_smul, zero_smul, map_zero] at h
  exact h

omit [Module R O] [IsScalarTower k R O] [IsScalarTower k Lᵐᵒᵖ O]
  [SMulCommClass R Lᵐᵒᵖ O] [Module L T] [IsScalarTower k L T]
  [IsScalarTower k Rᵐᵒᵖ T] [SMulCommClass L Rᵐᵒᵖ T] [IsScalarTower k L Z] in
theorem inverse_forward (x : source k L R O T Z) :
    inverse k L R O T Z (forward k L R O T Z x) = x := by
  let F := (inverse k L R O T Z).comp (forward k L R O T Z)
  have h : F = LinearMap.id := by
    apply BalancedTensor.ext
    intro x z
    change BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.First k L R Z) (x.1,0) z =
      BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.First k L R Z) x z
    let q := (BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.First k L R Z)).flip z
    have hx : x = (x.1,0) + (0,x.2) := Prod.ext (add_zero _).symm (zero_add _).symm
    exact ((congrArg q hx).trans ((q.map_add _ _).trans
      ((congrArg (q (x.1,0) + ·) (other_block_zero k L R O T Z x.2 z)).trans (add_zero _)))).symm
  exact congrArg (fun f => f x) h

omit [Module R O] [IsScalarTower k R O] [IsScalarTower k Lᵐᵒᵖ O]
  [SMulCommClass R Lᵐᵒᵖ O] [Module L T] [IsScalarTower k L T]
  [IsScalarTower k Rᵐᵒᵖ T] [SMulCommClass L Rᵐᵒᵖ T] [IsScalarTower k L Z] in
theorem forward_inverse (x : target k L R O Z) :
    forward k L R O T Z (inverse k L R O T Z x) = x := by
  have h : (forward k L R O T Z).comp (inverse k L R O T Z) = LinearMap.id := by
    apply BalancedTensor.ext
    intro o z
    rfl
  exact congrArg (fun f => f x) h

/-- Tensor on the first block selects O and has its actual output on the second block. -/
public def equivalence : source k L R O T Z ≃ₗ[L × R] target k L R O Z where
  toFun := forward k L R O T Z
  invFun := inverse k L R O T Z
  left_inv := inverse_forward k L R O T Z
  right_inv := forward_inverse k L R O T Z
  map_add' := (forward k L R O T Z).map_add
  map_smul' d x := by
    let F := forward k L R O T Z
    have h : F.comp (LeftTensor.action k (L × R) (L × R) (OffDiagonal O T)
        (BlockModule.First k L R Z) d) =
        (Algebra.lsmul k k (target k L R O Z) d).comp F := by
      apply BalancedTensor.ext
      intro x z
      rfl
    exact congrArg (fun f => f x) h

end LittleFinitistic.OrdinarySimulation.FirstBlockTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinarySecondBlockTensor ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.OrdinarySimulation.SecondBlockTensor
universe u
variable (k L R O T Z : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]
variable [AddCommGroup O] [Module k O] [Module R O] [Module Lᵐᵒᵖ O]
  [IsScalarTower k R O] [IsScalarTower k Lᵐᵒᵖ O] [SMulCommClass R Lᵐᵒᵖ O]
variable [AddCommGroup T] [Module k T] [Module L T] [Module Rᵐᵒᵖ T]
  [IsScalarTower k L T] [IsScalarTower k Rᵐᵒᵖ T] [SMulCommClass L Rᵐᵒᵖ T]
variable [AddCommGroup Z] [Module k Z] [Module R Z] [IsScalarTower k R Z]

public abbrev source := LeftTensor k (L × R) (L × R) (OffDiagonal O T) (BlockModule.Second k L R Z)
public abbrev target := BlockModule.First k L R (LeftTensor k R L T Z)

public def forward : source k L R O T Z →ₗ[k] target k L R T Z :=
  BalancedTensor.lift ((BalancedTensor.mk k R T Z).compl₁₂
    (show OffDiagonal O T →ₗ[k] T from LinearMap.snd k O T)
    (show BlockModule.Second k L R Z →ₗ[k] Z from LinearMap.id)) (by
      intro d x z
      exact BalancedTensor.balance (k := k) (A := R) (M := T) (N := Z) d.2 x.2 (show Z from z))

public def inverse : target k L R T Z →ₗ[k] source k L R O T Z :=
  BalancedTensor.lift ((BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.Second k L R Z)).compl₁₂
    (show T →ₗ[k] OffDiagonal O T from LinearMap.inr k O T)
    (show Z →ₗ[k] BlockModule.Second k L R Z from LinearMap.id)) (by
      intro a t z
      have h := BalancedTensor.balance (k := k) (A := L × R) (M := OffDiagonal O T)
        (N := BlockModule.Second k L R Z) (0,a) (0,t) z
      change BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.Second k L R Z)
          ((0:Lᵐᵒᵖ) • (0:O),MulOpposite.op a • t) (show BlockModule.Second k L R Z from z) =
        BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.Second k L R Z) (0,t)
          (show BlockModule.Second k L R Z from a • z) at h
      rw [smul_zero] at h
      exact h)

omit [Algebra k L] [Algebra k R] [Module R O] [IsScalarTower k R O]
  [IsScalarTower k Lᵐᵒᵖ O] [SMulCommClass R Lᵐᵒᵖ O] [Module L T]
  [IsScalarTower k L T] [IsScalarTower k Rᵐᵒᵖ T] [SMulCommClass L Rᵐᵒᵖ T]
  [IsScalarTower k R Z] in
theorem other_block_zero (o : O) (z : BlockModule.Second k L R Z) :
    BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.Second k L R Z) (o,0) z = 0 := by
  have h := BalancedTensor.balance (k := k) (A := L × R) (M := OffDiagonal O T)
    (N := BlockModule.Second k L R Z) (1,0) (o,0) z
  change BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.Second k L R Z)
      ((1:Lᵐᵒᵖ) • o,(0:Rᵐᵒᵖ) • (0:T)) z =
    BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.Second k L R Z) (o,0) ((0:R) • (show Z from z)) at h
  erw [one_smul, zero_smul, zero_smul, map_zero] at h
  exact h

omit [Module R O] [IsScalarTower k R O] [IsScalarTower k Lᵐᵒᵖ O]
  [SMulCommClass R Lᵐᵒᵖ O] [Module L T] [IsScalarTower k L T]
  [IsScalarTower k Rᵐᵒᵖ T] [SMulCommClass L Rᵐᵒᵖ T] [IsScalarTower k R Z] in
theorem inverse_forward (x : source k L R O T Z) :
    inverse k L R O T Z (forward k L R O T Z x) = x := by
  let F := (inverse k L R O T Z).comp (forward k L R O T Z)
  have h : F = LinearMap.id := by
    apply BalancedTensor.ext
    intro x z
    change BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.Second k L R Z) (0,x.2) z =
      BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.Second k L R Z) x z
    let q := (BalancedTensor.mk k (L × R) (OffDiagonal O T) (BlockModule.Second k L R Z)).flip z
    have hx : x = (x.1,0) + (0,x.2) := Prod.ext (add_zero _).symm (zero_add _).symm
    exact ((congrArg q hx).trans ((q.map_add _ _).trans
      ((congrArg (· + q (0,x.2)) (other_block_zero k L R O T Z x.1 z)).trans (zero_add _)))).symm
  exact congrArg (fun f => f x) h

omit [Module R O] [IsScalarTower k R O] [IsScalarTower k Lᵐᵒᵖ O]
  [SMulCommClass R Lᵐᵒᵖ O] [Module L T] [IsScalarTower k L T]
  [IsScalarTower k Rᵐᵒᵖ T] [SMulCommClass L Rᵐᵒᵖ T] [IsScalarTower k R Z] in
theorem forward_inverse (x : target k L R T Z) :
    forward k L R O T Z (inverse k L R O T Z x) = x := by
  have h : (forward k L R O T Z).comp (inverse k L R O T Z) = LinearMap.id := by
    apply BalancedTensor.ext
    intro t z
    rfl
  exact congrArg (fun f => f x) h

/-- Tensor on the second block selects T and has its actual output on the first block. -/
public def equivalence : source k L R O T Z ≃ₗ[L × R] target k L R T Z where
  toFun := forward k L R O T Z
  invFun := inverse k L R O T Z
  left_inv := inverse_forward k L R O T Z
  right_inv := forward_inverse k L R O T Z
  map_add' := (forward k L R O T Z).map_add
  map_smul' d x := by
    let F := forward k L R O T Z
    have h : F.comp (LeftTensor.action k (L × R) (L × R) (OffDiagonal O T)
        (BlockModule.Second k L R Z) d) =
        (Algebra.lsmul k k (target k L R T Z) d).comp F := by
      apply BalancedTensor.ext
      intro x z
      rfl
    exact congrArg (fun f => f x) h

end LittleFinitistic.OrdinarySimulation.SecondBlockTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryLeftTensorCongruence ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.LeftTensor
universe u
variable {k A S M M' N N' : Type u} [Field k] [Ring A] [Ring S] [Algebra k A] [Algebra k S]
variable [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module S M] [IsScalarTower k S M] [SMulCommClass S Aᵐᵒᵖ M]
variable [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M'] [IsScalarTower k Aᵐᵒᵖ M']
  [Module S M'] [IsScalarTower k S M'] [SMulCommClass S Aᵐᵒᵖ M']
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']

/-- Actual balanced tensor congruence retaining the outside left action. -/
public def congr (f : M ≃ₗ[Aᵐᵒᵖ] M') (hf : ∀ (s : S) m, f (s • m) = s • f m)
    (g : N ≃ₗ[A] N') : LeftTensor k A S M N ≃ₗ[S] LeftTensor k A S M' N' where
  __ := bimap f.toLinearMap hf g.toLinearMap
  invFun := (BalancedTensor.congr (k := k) f g).symm
  left_inv := (BalancedTensor.congr (k := k) f g).left_inv
  right_inv := (BalancedTensor.congr (k := k) f g).right_inv
end LittleFinitistic.LeftTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBlockTensorTerms ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.BlockTensor
universe u
variable (k L R : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]
variable (O : CochainComplex (ModuleCat.{u} (R ⊗[k] Lᵐᵒᵖ)) ℤ)
variable (T : CochainComplex (ModuleCat.{u} (L ⊗[k] Rᵐᵒᵖ)) ℤ)

open BimoduleComplexTensor

public def firstTermEquiv (Z : CochainComplex (ModuleCat.{u} L) ℤ) (p q : ℤ) :
    term k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) p q ≃ₗ[L × R]
      BlockModule.Second k L R (term k R L O Z p q) := by
  let M := OffDiagonal (BimoduleCoefficients k R L (O.X p)) (BimoduleCoefficients k L R (T.X p))
  let eM := RetainedBimodule.rightEquiv k (L × R) (L × R) M
  let eZ : ComplexTensor.leftTerm k (L × R) (BlockModule.firstComplex L R Z) q ≃ₗ[L × R]
      BlockModule.First k L R (ComplexTensor.leftTerm k L Z q) := LinearEquiv.refl _ _
  exact (LeftTensor.congr (k := k) (A := L × R) (S := L × R) eM (RetainedBimodule.rightEquiv_left k (L × R) (L × R) M) eZ).trans
    (FirstBlockTensor.equivalence k L R (BimoduleCoefficients k R L (O.X p))
      (BimoduleCoefficients k L R (T.X p)) (ComplexTensor.leftTerm k L Z q))

public def secondTermEquiv (Z : CochainComplex (ModuleCat.{u} R) ℤ) (p q : ℤ) :
    term k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) p q ≃ₗ[L × R]
      BlockModule.First k L R (term k L R T Z p q) := by
  let M := OffDiagonal (BimoduleCoefficients k R L (O.X p)) (BimoduleCoefficients k L R (T.X p))
  let eM := RetainedBimodule.rightEquiv k (L × R) (L × R) M
  let eZ : ComplexTensor.leftTerm k (L × R) (BlockModule.secondComplex L R Z) q ≃ₗ[L × R]
      BlockModule.Second k L R (ComplexTensor.leftTerm k R Z q) := LinearEquiv.refl _ _
  exact (LeftTensor.congr (k := k) (A := L × R) (S := L × R) eM (RetainedBimodule.rightEquiv_left k (L × R) (L × R) M) eZ).trans
    (SecondBlockTensor.equivalence k L R (BimoduleCoefficients k R L (O.X p))
      (BimoduleCoefficients k L R (T.X p)) (ComplexTensor.leftTerm k R Z q))

theorem firstTermEquiv_map (Z : CochainComplex (ModuleCat.{u} L) ℤ) {p p' q q' : ℤ}
    (fO : O.X p ⟶ O.X p') (fT : T.X p ⟶ T.X p') (g : Z.X q ⟶ Z.X q') :
    (firstTermEquiv k L R O T Z p' q').toLinearMap.comp
      (map k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z)
        (OffDiagonal.objectMap k L R fO fT) ((ProductModules.firstInflation L R).map g)) =
    (BlockModule.secondMap k L R (map k R L O Z fO g)).comp
      (firstTermEquiv k L R O T Z p q).toLinearMap := by
  apply LinearMap.restrictScalars_injective k
  apply BalancedTensor.ext
  intro x z
  rfl

theorem secondTermEquiv_map (Z : CochainComplex (ModuleCat.{u} R) ℤ) {p p' q q' : ℤ}
    (fO : O.X p ⟶ O.X p') (fT : T.X p ⟶ T.X p') (g : Z.X q ⟶ Z.X q') :
    (secondTermEquiv k L R O T Z p' q').toLinearMap.comp
      (map k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z)
        (OffDiagonal.objectMap k L R fO fT) ((ProductModules.secondInflation L R).map g)) =
    (BlockModule.firstMap k L R (map k L R T Z fT g)).comp
      (secondTermEquiv k L R O T Z p q).toLinearMap := by
  apply LinearMap.restrictScalars_injective k
  apply BalancedTensor.ext
  intro x z
  rfl
end LittleFinitistic.OrdinarySimulation.BlockTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFirstBlockTotal ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.BlockTensor
universe u
variable (k L R : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]
variable (O : CochainComplex (ModuleCat.{u} (R ⊗[k] Lᵐᵒᵖ)) ℤ)
variable (T : CochainComplex (ModuleCat.{u} (L ⊗[k] Rᵐᵒᵖ)) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} L) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
open BimoduleComplexTensor

public def firstTotalEquiv (n : ℤ) :
    totalTerm k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) p n ≃ₗ[L × R]
      BlockModule.Second k L R (totalTerm k R L O Z p n) :=
  (LinearEquiv.piCongrRight (fun i => firstTermEquiv k L R O T Z (p i) (n + -(p i)))).trans
    (show (∀ i : Fin l, BlockModule.Second k L R (term k R L O Z (p i) (n + -(p i)))) ≃ₗ[L × R]
      BlockModule.Second k L R (totalTerm k R L O Z p n) from LinearEquiv.refl _ _)

@[simp] theorem firstTotalEquiv_apply (n : ℤ)
    (z : totalTerm k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) p n)
    (i : Fin l) : firstTotalEquiv k L R O T Z p n z i =
      firstTermEquiv k L R O T Z (p i) (n + -(p i)) (z i) := rfl

theorem first_entry (n : ℤ) (i j : Fin l) :
    (firstTermEquiv k L R O T Z (p j) ((n+1) + -(p j))).toLinearMap.comp
      (entry k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) p n i j) =
    (BlockModule.secondMap k L R (entry k R L O Z p n i j)).comp
      (firstTermEquiv k L R O T Z (p i) (n + -(p i))).toLinearMap := by
  unfold entry
  split_ifs with h
  · have he : n + -(p i) = (n+1) + -(p j) := by omega
    have ht : (ProductModules.firstInflation L R).map (eqToHom (congrArg Z.X he)) =
        eqToHom (congrArg (BlockModule.firstComplex L R Z).X he) := by
      generalize n + -(p i) = q at he ⊢
      generalize (n+1) + -(p j) = q' at he ⊢
      subst q'
      simp only [eqToHom_refl,CategoryTheory.Functor.map_id]
      rfl
    have hh := firstTermEquiv_map k L R O T Z (O.d (p i) (p j)) (T.d (p i) (p j)) (eqToHom (congrArg Z.X he))
    rw [ht,← OffDiagonal.complex_d_all] at hh
    exact hh
  · apply LinearMap.ext
    intro x
    change firstTermEquiv k L R O T Z (p j) ((n+1) + -(p j)) 0 = 0
    exact (firstTermEquiv k L R O T Z (p j) ((n+1) + -(p j))).map_zero

theorem first_vertical (n : ℤ) (i : Fin l) :
    (firstTermEquiv k L R O T Z (p i) ((n+1) + -(p i))).toLinearMap.comp
      (map k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) (𝟙 _)
        ((BlockModule.firstComplex L R Z).d (n + -(p i)) ((n+1) + -(p i)))) =
    (BlockModule.secondMap k L R (map k R L O Z (𝟙 _) (Z.d (n + -(p i)) ((n+1) + -(p i))))).comp
      (firstTermEquiv k L R O T Z (p i) (n + -(p i))).toLinearMap := by
  exact firstTermEquiv_map k L R O T Z (𝟙 (O.X (p i))) (𝟙 (T.X (p i))) (Z.d _ _)

theorem first_differential (n : ℤ)
    (z : totalTerm k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) p n) :
    firstTotalEquiv k L R O T Z p (n+1)
      (differential k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) p n z) =
    differential k R L O Z p n (firstTotalEquiv k L R O T Z p n z) := by
  funext j
  change firstTermEquiv k L R O T Z (p j) ((n+1) + -(p j))
      (differential k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) p n z j) =
    differential k R L O Z p n (firstTotalEquiv k L R O T Z p n z) j
  simp only [differential,
    LinearMap.pi_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearMap.sum_apply,map_add,map_sum]
  apply congrArg₂ (· + ·)
  · change firstTermEquiv k L R O T Z (p j) ((n+1) + -(p j))
        ((((-(p j)).negOnePow : ℤ)) •
          (map k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) (𝟙 _)
            ((BlockModule.firstComplex L R Z).d (n + -(p j)) ((n+1) + -(p j))) (z j))) =
      (((-(p j)).negOnePow : ℤ)) •
        (map k R L O Z (𝟙 _) (Z.d (n + -(p j)) ((n+1) + -(p j))))
          (firstTermEquiv k L R O T Z (p j) (n + -(p j)) (z j))
    rw [map_zsmul]
    congr 1
    exact congrArg (fun f => f (z j)) (first_vertical k L R O T Z p n j)
  · erw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun f => f (z i)) (first_entry k L R O T Z p n i j)

/-- Actual tensor with the off-diagonal complex on a first-block input is the second-block O-total. -/
public def firstTotalIso :
    total k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) p hp ≅
      BlockModule.secondComplex L R (total k R L O Z p hp) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (firstTotalEquiv k L R O T Z p n).toModuleIso) (by
    intro n m h
    change n+1=m at h
    subst m
    have h₁ : (total k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) p hp).d n (n+1) =
        ModuleCat.ofHom (differential k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) p n) :=
      CochainComplex.of_d (fun n => ModuleCat.of (L × R) (totalTerm k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) p n))
        (fun n => ModuleCat.ofHom (differential k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.firstComplex L R Z) p n)) n
    have h₂ : (total k R L O Z p hp).d n (n+1) = ModuleCat.ofHom (differential k R L O Z p n) :=
      CochainComplex.of_d (fun n => ModuleCat.of R (totalTerm k R L O Z p n))
        (fun n => ModuleCat.ofHom (differential k R L O Z p n)) n
    change _ ≫ (ProductModules.secondInflation L R).map ((total k R L O Z p hp).d n (n+1)) = _
    rw [h₁,h₂]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (first_differential k L R O T Z p n z).symm)
end LittleFinitistic.OrdinarySimulation.BlockTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinarySecondBlockTotal ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.BlockTensor
universe u
variable (k L R : Type u) [Field k] [Ring L] [Ring R] [Algebra k L] [Algebra k R]
variable (O : CochainComplex (ModuleCat.{u} (R ⊗[k] Lᵐᵒᵖ)) ℤ)
variable (T : CochainComplex (ModuleCat.{u} (L ⊗[k] Rᵐᵒᵖ)) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} R) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
open BimoduleComplexTensor

public def secondTotalEquiv (n : ℤ) :
    totalTerm k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) p n ≃ₗ[L × R]
      BlockModule.First k L R (totalTerm k L R T Z p n) :=
  (LinearEquiv.piCongrRight (fun i => secondTermEquiv k L R O T Z (p i) (n + -(p i)))).trans
    (show (∀ i : Fin l, BlockModule.First k L R (term k L R T Z (p i) (n + -(p i)))) ≃ₗ[L × R]
      BlockModule.First k L R (totalTerm k L R T Z p n) from LinearEquiv.refl _ _)

@[simp] theorem secondTotalEquiv_apply (n : ℤ)
    (z : totalTerm k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) p n)
    (i : Fin l) : secondTotalEquiv k L R O T Z p n z i =
      secondTermEquiv k L R O T Z (p i) (n + -(p i)) (z i) := rfl

theorem second_entry (n : ℤ) (i j : Fin l) :
    (secondTermEquiv k L R O T Z (p j) ((n+1) + -(p j))).toLinearMap.comp
      (entry k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) p n i j) =
    (BlockModule.firstMap k L R (entry k L R T Z p n i j)).comp
      (secondTermEquiv k L R O T Z (p i) (n + -(p i))).toLinearMap := by
  unfold entry
  split_ifs with h
  · have he : n + -(p i) = (n+1) + -(p j) := by omega
    have ht : (ProductModules.secondInflation L R).map (eqToHom (congrArg Z.X he)) =
        eqToHom (congrArg (BlockModule.secondComplex L R Z).X he) := by
      generalize n + -(p i) = q at he ⊢
      generalize (n+1) + -(p j) = q' at he ⊢
      subst q'
      simp only [eqToHom_refl,CategoryTheory.Functor.map_id]
      rfl
    have hh := secondTermEquiv_map k L R O T Z (O.d (p i) (p j)) (T.d (p i) (p j)) (eqToHom (congrArg Z.X he))
    rw [ht,← OffDiagonal.complex_d_all] at hh
    exact hh
  · apply LinearMap.ext
    intro x
    change secondTermEquiv k L R O T Z (p j) ((n+1) + -(p j)) 0 = 0
    exact (secondTermEquiv k L R O T Z (p j) ((n+1) + -(p j))).map_zero

theorem second_vertical (n : ℤ) (i : Fin l) :
    (secondTermEquiv k L R O T Z (p i) ((n+1) + -(p i))).toLinearMap.comp
      (map k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) (𝟙 _)
        ((BlockModule.secondComplex L R Z).d (n + -(p i)) ((n+1) + -(p i)))) =
    (BlockModule.firstMap k L R (map k L R T Z (𝟙 _) (Z.d (n + -(p i)) ((n+1) + -(p i))))).comp
      (secondTermEquiv k L R O T Z (p i) (n + -(p i))).toLinearMap := by
  exact secondTermEquiv_map k L R O T Z (𝟙 (O.X (p i))) (𝟙 (T.X (p i))) (Z.d _ _)

theorem second_differential (n : ℤ)
    (z : totalTerm k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) p n) :
    secondTotalEquiv k L R O T Z p (n+1)
      (differential k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) p n z) =
    differential k L R T Z p n (secondTotalEquiv k L R O T Z p n z) := by
  funext j
  change secondTermEquiv k L R O T Z (p j) ((n+1) + -(p j))
      (differential k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) p n z j) =
    differential k L R T Z p n (secondTotalEquiv k L R O T Z p n z) j
  simp only [differential,
    LinearMap.pi_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearMap.sum_apply,map_add,map_sum]
  apply congrArg₂ (· + ·)
  · change secondTermEquiv k L R O T Z (p j) ((n+1) + -(p j))
        ((((-(p j)).negOnePow : ℤ)) •
          (map k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) (𝟙 _)
            ((BlockModule.secondComplex L R Z).d (n + -(p j)) ((n+1) + -(p j))) (z j))) =
      (((-(p j)).negOnePow : ℤ)) •
        (map k L R T Z (𝟙 _) (Z.d (n + -(p j)) ((n+1) + -(p j))))
          (secondTermEquiv k L R O T Z (p j) (n + -(p j)) (z j))
    rw [map_zsmul]
    congr 1
    exact congrArg (fun f => f (z j)) (second_vertical k L R O T Z p n j)
  · erw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun f => f (z i)) (second_entry k L R O T Z p n i j)

/-- Actual tensor with the off-diagonal complex on a second-block input is the first-block T-total. -/
public def secondTotalIso :
    total k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) p hp ≅
      BlockModule.firstComplex L R (total k L R T Z p hp) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (secondTotalEquiv k L R O T Z p n).toModuleIso) (by
    intro n m h
    change n+1=m at h
    subst m
    have h₁ : (total k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) p hp).d n (n+1) =
        ModuleCat.ofHom (differential k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) p n) :=
      CochainComplex.of_d (fun n => ModuleCat.of (L × R) (totalTerm k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) p n))
        (fun n => ModuleCat.ofHom (differential k (L × R) (L × R) (OffDiagonal.complex k L R O T) (BlockModule.secondComplex L R Z) p n)) n
    have h₂ : (total k L R T Z p hp).d n (n+1) = ModuleCat.ofHom (differential k L R T Z p n) :=
      CochainComplex.of_d (fun n => ModuleCat.of L (totalTerm k L R T Z p n))
        (fun n => ModuleCat.ofHom (differential k L R T Z p n)) n
    change _ ≫ (ProductModules.firstInflation L R).map ((total k L R T Z p hp).d n (n+1)) = _
    rw [h₁,h₂]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (second_differential k L R O T Z p n z).symm)
end LittleFinitistic.OrdinarySimulation.BlockTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleCoefficientEquiv ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleCoefficients
universe u
variable (k S A : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable {M N : ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)}

public def equiv (e : M ≅ N) : BimoduleCoefficients k S A M ≃ₗ[Aᵐᵒᵖ] BimoduleCoefficients k S A N where
  __ := map k S A e.hom
  invFun := map k S A e.inv
  left_inv x := congrArg (fun h => h.hom x) e.hom_inv_id
  right_inv x := congrArg (fun h => h.hom x) e.inv_hom_id

theorem equiv_left (e : M ≅ N) (s : S) (x : BimoduleCoefficients k S A M) :
    equiv k S A e (s • x) = s • equiv k S A e x := map_left k S A e.hom s x
end LittleFinitistic.BimoduleCoefficients
namespace LittleFinitistic.BimoduleComplexTensor
universe u
variable (k S A : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable {Q Q' : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ}
variable (e : Q ≅ Q') (Z : CochainComplex (ModuleCat.{u} A) ℤ)

public def rightTermEquiv (p q : ℤ) : term k S A Q Z p q ≃ₗ[S] term k S A Q' Z p q :=
  LeftTensor.congr (BimoduleCoefficients.equiv k S A ((HomologicalComplex.eval _ _ p).mapIso e))
    (BimoduleCoefficients.equiv_left k S A ((HomologicalComplex.eval _ _ p).mapIso e))
    (LinearEquiv.refl A (ComplexTensor.leftTerm k A Z q))

/-- Both actual tensor maps respect an isomorphism of genuine bimodule complexes. -/
theorem rightTermEquiv_map (p p' q q' : ℤ) (g : Z.X q ⟶ Z.X q') :
    (rightTermEquiv k S A e Z p' q').toLinearMap.comp (map k S A Q Z (Q.d p p') g) =
    (map k S A Q' Z (Q'.d p p') g).comp (rightTermEquiv k S A e Z p q).toLinearMap := by
  apply LinearMap.restrictScalars_injective k
  apply BalancedTensor.ext
  intro x z
  exact congrArg (fun y => LeftTensor.mk k S A (BimoduleCoefficients k S A (Q'.X p'))
      (ComplexTensor.leftTerm k A Z q') y (g.hom z))
    (congrArg (fun f => f.hom x) (e.hom.comm p p')).symm

theorem rightTermEquiv_map_id (p q q' : ℤ) (g : Z.X q ⟶ Z.X q') :
    (rightTermEquiv k S A e Z p q').toLinearMap.comp (map k S A Q Z (𝟙 (Q.X p)) g) =
    (map k S A Q' Z (𝟙 (Q'.X p)) g).comp (rightTermEquiv k S A e Z p q).toLinearMap := by
  apply LinearMap.restrictScalars_injective k
  apply BalancedTensor.ext
  intro x z
  rfl
end LittleFinitistic.BimoduleComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFinitePiSupport ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.FinitePiSupport
universe u v w
variable {R : Type u} [Ring R] {ι : Type v} [DecidableEq ι]
variable (V : ι → Type w) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
variable (i₀ : ι) (hV : ∀ i, i ≠ i₀ → Subsingleton (V i))

/-- A product with all but one coordinate zero is exactly its remaining coordinate. -/
public def equivalence : (∀ i, V i) ≃ₗ[R] V i₀ :=
  LinearEquiv.ofBijective (LinearMap.proj i₀) ⟨by
    intro x y h
    funext i
    by_cases hi : i = i₀
    · subst i
      exact h
    · exact (hV i hi).elim _ _, by
    intro x
    refine ⟨fun i => if h : i = i₀ then h.symm ▸ x else 0, ?_⟩
    simp⟩

@[simp] theorem equivalence_apply (x : ∀ i, V i) : equivalence (R := R) V i₀ hV x = x i₀ := rfl
end LittleFinitistic.FinitePiSupport

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBalancedAssociativity ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.BalancedAssociativity
open BalancedTensor
universe u
variable (k A B M N Z : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
variable [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
variable [AddCommGroup Z] [Module k Z] [Module B Z]

public abbrev Left := Tensor k B (RightTensor k A B M N) Z
public abbrev Right := Tensor k A M (LeftTensor k B A N Z)

/-- Reassociate a fixed last input through the actual A-balanced quotient. -/
public def forwardAt (z : Z) : RightTensor k A B M N →ₗ[k] Right k A B M N Z :=
  lift ((mk k A M (LeftTensor k B A N Z)).compl₁₂ LinearMap.id ((LeftTensor.mk k A B N Z).flip z)) (by
    intro a m n
    change mk k A M (LeftTensor k B A N Z) (MulOpposite.op a • m) (LeftTensor.mk k A B N Z n z) =
      mk k A M (LeftTensor k B A N Z) m (LeftTensor.mk k A B N Z (a • n) z)
    rw [balance,LeftTensor.smul_mk])

@[simp] theorem forwardAt_mk (m : M) (n : N) (z : Z) :
    forwardAt k A B M N Z z (RightTensor.mk k A B M N m n) =
      mk k A M (LeftTensor k B A N Z) m (LeftTensor.mk k A B N Z n z) := rfl

public def forwardBilinear : RightTensor k A B M N →ₗ[k] Z →ₗ[k] Right k A B M N Z where
  toFun x :=
    { toFun := fun z => forwardAt k A B M N Z z x
      map_add' := fun z z' => by
        have h : forwardAt k A B M N Z (z+z') =
            forwardAt k A B M N Z z + forwardAt k A B M N Z z' := by
          apply BalancedTensor.ext
          intro m n
          change mk k A M (LeftTensor k B A N Z) m (LeftTensor.mk k A B N Z n (z+z')) =
            mk k A M (LeftTensor k B A N Z) m (LeftTensor.mk k A B N Z n z) +
            mk k A M (LeftTensor k B A N Z) m (LeftTensor.mk k A B N Z n z')
          simp only [map_add]
        exact congrArg (fun f => f x) h
      map_smul' := fun r z => by
        have h : forwardAt k A B M N Z (r • z) = r • forwardAt k A B M N Z z := by
          apply BalancedTensor.ext
          intro m n
          change mk k A M (LeftTensor k B A N Z) m (LeftTensor.mk k A B N Z n (r • z)) =
            r • mk k A M (LeftTensor k B A N Z) m (LeftTensor.mk k A B N Z n z)
          simp only [map_smul]
        exact congrArg (fun f => f x) h }
  map_add' x y := by ext z; exact (forwardAt k A B M N Z z).map_add x y
  map_smul' r x := by ext z; exact (forwardAt k A B M N Z z).map_smul r x

/-- The actual forward associativity map of balanced tensors. -/
public def forward : Left k A B M N Z →ₗ[k] Right k A B M N Z :=
  lift (forwardBilinear k A B M N Z) (by
    intro b x z
    have h : (forwardAt k A B M N Z z).comp (RightTensor.action k A B M N (MulOpposite.op b)) =
        forwardAt k A B M N Z (b • z) := by
      apply BalancedTensor.ext
      intro m n
      change forwardAt k A B M N Z z (MulOpposite.op b • RightTensor.mk k A B M N m n) =
        forwardAt k A B M N Z (b • z) (RightTensor.mk k A B M N m n)
      rw [RightTensor.smul_mk,forwardAt_mk,forwardAt_mk]
      exact congrArg (mk k A M (LeftTensor k B A N Z) m) (balance b n z)
    exact congrArg (fun f => f x) h)


@[simp] theorem forward_mk (m : M) (n : N) (z : Z) :
    forward k A B M N Z (mk k B (RightTensor k A B M N) Z (RightTensor.mk k A B M N m n) z) =
      mk k A M (LeftTensor k B A N Z) m (LeftTensor.mk k A B N Z n z) := rfl

/-- Reassociate a fixed first input through the actual B-balanced quotient. -/
public def inverseAt (m : M) : LeftTensor k B A N Z →ₗ[k] Left k A B M N Z :=
  lift ((mk k B (RightTensor k A B M N) Z).compl₁₂ (RightTensor.mk k A B M N m) LinearMap.id) (by
    intro b n z
    change mk k B (RightTensor k A B M N) Z (RightTensor.mk k A B M N m (MulOpposite.op b • n)) z =
      mk k B (RightTensor k A B M N) Z (RightTensor.mk k A B M N m n) (b • z)
    rw [← RightTensor.smul_mk,balance])

@[simp] theorem inverseAt_mk (m : M) (n : N) (z : Z) :
    inverseAt k A B M N Z m (LeftTensor.mk k A B N Z n z) =
      mk k B (RightTensor k A B M N) Z (RightTensor.mk k A B M N m n) z := rfl

public def inverseBilinear : M →ₗ[k] LeftTensor k B A N Z →ₗ[k] Left k A B M N Z where
  toFun := inverseAt k A B M N Z
  map_add' m m' := by
    apply BalancedTensor.ext
    intro n z
    change mk k B (RightTensor k A B M N) Z (RightTensor.mk k A B M N (m+m') n) z =
      mk k B (RightTensor k A B M N) Z (RightTensor.mk k A B M N m n) z +
      mk k B (RightTensor k A B M N) Z (RightTensor.mk k A B M N m' n) z
    simp only [map_add,LinearMap.add_apply]
  map_smul' r m := by
    apply BalancedTensor.ext
    intro n z
    change mk k B (RightTensor k A B M N) Z (RightTensor.mk k A B M N (r • m) n) z =
      r • mk k B (RightTensor k A B M N) Z (RightTensor.mk k A B M N m n) z
    simp only [map_smul,LinearMap.smul_apply]

/-- The actual inverse associativity map of balanced tensors. -/
public def inverse : Right k A B M N Z →ₗ[k] Left k A B M N Z :=
  lift (inverseBilinear k A B M N Z) (by
    intro a m x
    have h : inverseAt k A B M N Z (MulOpposite.op a • m) =
        (inverseAt k A B M N Z m).comp (LeftTensor.action k A B N Z a) := by
      apply BalancedTensor.ext
      intro n z
      change inverseAt k A B M N Z (MulOpposite.op a • m) (LeftTensor.mk k A B N Z n z) =
        inverseAt k A B M N Z m (a • LeftTensor.mk k A B N Z n z)
      rw [LeftTensor.smul_mk,inverseAt_mk,inverseAt_mk]
      exact congrArg (fun y => mk k B (RightTensor k A B M N) Z y z) (balance a m n)
    exact congrArg (fun f => f x) h)


@[simp] theorem inverse_mk (m : M) (n : N) (z : Z) :
    inverse k A B M N Z (mk k A M (LeftTensor k B A N Z) m (LeftTensor.mk k A B N Z n z)) =
      mk k B (RightTensor k A B M N) Z (RightTensor.mk k A B M N m n) z := rfl

/-- Associativity of the actual noncommutative balanced tensor, with no flatness hypotheses. -/
public def equivalence : Left k A B M N Z ≃ₗ[k] Right k A B M N Z where
  __ := forward k A B M N Z
  invFun := inverse k A B M N Z
  left_inv x := by
    let F := (inverse k A B M N Z).comp (forward k A B M N Z)
    have h : F = LinearMap.id := by
      apply BalancedTensor.ext
      intro y z
      have hz : F.comp ((mk k B (RightTensor k A B M N) Z).flip z) =
          (mk k B (RightTensor k A B M N) Z).flip z := by
        apply BalancedTensor.ext
        intro m n
        rfl
      exact congrArg (fun f => f y) hz
    exact congrArg (fun f => f x) h
  right_inv x := by
    let F := (forward k A B M N Z).comp (inverse k A B M N Z)
    have h : F = LinearMap.id := by
      apply BalancedTensor.ext
      intro m y
      have hm : F.comp (mk k A M (LeftTensor k B A N Z) m) =
          mk k A M (LeftTensor k B A N Z) m := by
        apply BalancedTensor.ext
        intro n z
        rfl
      exact congrArg (fun f => f y) hm
    exact congrArg (fun f => f x) h

end LittleFinitistic.BalancedAssociativity

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryAssociativityNaturality ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic
universe u
variable {k A B M M' N Z Z' : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
variable [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M'] [IsScalarTower k Aᵐᵒᵖ M']
variable [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
variable [AddCommGroup Z] [Module k Z] [Module B Z] [IsScalarTower k B Z]
variable [AddCommGroup Z'] [Module k Z'] [Module B Z'] [IsScalarTower k B Z']

/-- A map of the first right module retains the middle bimodule's right B-action. -/
public def RightTensor.mapFirst (f : M →ₗ[Aᵐᵒᵖ] M') : RightTensor k A B M N →ₗ[Bᵐᵒᵖ] RightTensor k A B M' N where
  __ := (BalancedTensor.mapLeft (k := k) N f).toAddHom
  map_smul' b x := by
    let F : RightTensor k A B M N →ₗ[k] RightTensor k A B M' N :=
      BalancedTensor.mapLeft (k := k) N f
    have h : F.comp (RightTensor.action k A B M N b) =
        (RightTensor.action k A B M' N b).comp F := by
      apply BalancedTensor.ext
      intro m n
      rfl
    exact congrArg (fun g => g x) h

/-- A map of the last left module retains the middle bimodule's left A-action. -/
public def LeftTensor.mapLast (g : Z →ₗ[B] Z') : LeftTensor k B A N Z →ₗ[A] LeftTensor k B A N Z' where
  __ := (BalancedTensor.mapRightTo (k := k) (M := N) g).toAddHom
  map_smul' a x := by
    let F : LeftTensor k B A N Z →ₗ[k] LeftTensor k B A N Z' :=
      BalancedTensor.mapRightTo (k := k) (M := N) g
    have h : F.comp (LeftTensor.action k A B N Z a) =
        (LeftTensor.action k A B N Z' a).comp F := by
      apply BalancedTensor.ext
      intro n z
      rfl
    exact congrArg (fun g => g x) h

namespace BalancedAssociativity

omit [IsScalarTower k B Z] in
/-- Actual associativity is natural in the complex's right-module term. -/
theorem natural_first (f : M →ₗ[Aᵐᵒᵖ] M') :
    (forward k A B M' N Z).comp
      (BalancedTensor.mapLeft (k := k) Z (RightTensor.mapFirst (k := k) (B := B) (N := N) f)) =
    (BalancedTensor.mapLeft (k := k) (LeftTensor k B A N Z) f).comp (forward k A B M N Z) := by
  let F := (forward k A B M' N Z).comp
    (BalancedTensor.mapLeft (k := k) Z (RightTensor.mapFirst (k := k) (B := B) (N := N) f))
  let G := (BalancedTensor.mapLeft (k := k) (LeftTensor k B A N Z) f).comp (forward k A B M N Z)
  apply BalancedTensor.ext
  intro x z
  have h : F.comp ((BalancedTensor.mk k B (RightTensor k A B M N) Z).flip z) =
      G.comp ((BalancedTensor.mk k B (RightTensor k A B M N) Z).flip z) := by
    apply BalancedTensor.ext
    intro m n
    rfl
  exact congrArg (fun f => f x) h

omit [IsScalarTower k Aᵐᵒᵖ M] in
/-- Actual associativity is natural in the arbitrary input module. -/
theorem natural_last (g : Z →ₗ[B] Z') :
    (forward k A B M N Z').comp (BalancedTensor.mapRightTo (k := k) (M := RightTensor k A B M N) g) =
    (BalancedTensor.mapRightTo (k := k) (M := M) (LeftTensor.mapLast (k := k) (A := A) (N := N) g)).comp
      (forward k A B M N Z) := by
  let F := (forward k A B M N Z').comp
    (BalancedTensor.mapRightTo (k := k) (M := RightTensor k A B M N) g)
  let G := (BalancedTensor.mapRightTo (k := k) (M := M)
    (LeftTensor.mapLast (k := k) (A := A) (N := N) g)).comp (forward k A B M N Z)
  apply BalancedTensor.ext
  intro x z
  have h : F.comp ((BalancedTensor.mk k B (RightTensor k A B M N) Z).flip z) =
      G.comp ((BalancedTensor.mk k B (RightTensor k A B M N) Z).flip z) := by
    apply BalancedTensor.ext
    intro m n
    rfl
  exact congrArg (fun f => f x) h

end BalancedAssociativity
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryMiddleTensorFunctors ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic
universe u
variable (k A B N : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- Tensor by the fixed middle bimodule, retaining its actual left action. -/
public def middleLeftFunctor : ModuleCat.{u} B ⥤ ModuleCat.{u} A where
  obj Z := ModuleCat.of A (LeftTensor k B A N (BalancedTensor.ScalarLeftModule k B Z))
  map {Z Z'} g := ModuleCat.ofHom
    (LeftTensor.mapLast (k := k) (A := A) (N := N)
      (Z := BalancedTensor.ScalarLeftModule k B Z) (Z' := BalancedTensor.ScalarLeftModule k B Z') g.hom)
  map_id Z := by
    apply ModuleCat.hom_ext
    apply LinearMap.restrictScalars_injective k
    apply BalancedTensor.ext
    intro n z
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.restrictScalars_injective k
    apply BalancedTensor.ext
    intro n z
    rfl

public instance middleLeftFunctor_additive : (middleLeftFunctor k A B N).Additive where
  map_add {Z Z'} {f g} := by
    dsimp only [middleLeftFunctor]
    apply ModuleCat.hom_ext
    apply LinearMap.restrictScalars_injective k
    apply BalancedTensor.ext
    intro n z
    exact (BalancedTensor.mk k B N (BalancedTensor.ScalarLeftModule k B Z') n).map_add (f.hom z) (g.hom z)

/-- Tensor a right module by the middle bimodule, retaining its actual right action. -/
public def middleRightFunctor : ModuleCat.{u} Aᵐᵒᵖ ⥤ ModuleCat.{u} Bᵐᵒᵖ where
  obj M := ModuleCat.of Bᵐᵒᵖ (RightTensor k A B (BalancedTensor.ScalarLeftModule k Aᵐᵒᵖ M) N)
  map {M M'} f := ModuleCat.ofHom
    (RightTensor.mapFirst (k := k) (B := B) (N := N)
      (M := BalancedTensor.ScalarLeftModule k Aᵐᵒᵖ M) (M' := BalancedTensor.ScalarLeftModule k Aᵐᵒᵖ M') f.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.restrictScalars_injective k
    apply BalancedTensor.ext
    intro m n
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.restrictScalars_injective k
    apply BalancedTensor.ext
    intro m n
    rfl

public instance middleRightFunctor_additive : (middleRightFunctor k A B N).Additive where
  map_add {M M'} {f g} := by
    dsimp only [middleRightFunctor]
    apply ModuleCat.hom_ext
    apply LinearMap.restrictScalars_injective k
    apply BalancedTensor.ext
    intro m n
    exact congrArg (fun h => h n)
      ((BalancedTensor.mk k A (BalancedTensor.ScalarLeftModule k Aᵐᵒᵖ M') N).map_add (f.hom m) (g.hom m))

/-- The genuine right tensor complex, with its right B-action. -/
public def middleRightComplex (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ) :
    CochainComplex (ModuleCat.{u} Bᵐᵒᵖ) ℤ :=
  ((middleRightFunctor k A B N).mapHomologicalComplex (.up ℤ)).obj Q

/-- The genuine left tensor complex, with its left A-action. -/
public def middleLeftComplex (Z : CochainComplex (ModuleCat.{u} B) ℤ) :
    CochainComplex (ModuleCat.{u} A) ℤ :=
  ((middleLeftFunctor k A B N).mapHomologicalComplex (.up ℤ)).obj Z
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinarySingleTensorTerms ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.SingleBimoduleTensor
universe u
variable (k S A N : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable [AddCommGroup N] [Module k N] [Module S N] [Module Aᵐᵒᵖ N]
  [IsScalarTower k S N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass S Aᵐᵒᵖ N]

public abbrev complex : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ :=
  (HomologicalComplex.single _ (.up ℤ) 0).obj (RetainedBimodule.object k S A N)

variable (Z : CochainComplex (ModuleCat.{u} A) ℤ)
open BimoduleComplexTensor

public def zeroCoefficientEquiv : BimoduleCoefficients k S A ((complex k S A N).X 0) ≃ₗ[Aᵐᵒᵖ] N :=
  (BimoduleCoefficients.equiv k S A (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (RetainedBimodule.object k S A N))).trans
    (RetainedBimodule.rightEquiv k S A N)

theorem zeroCoefficientEquiv_left (s : S) (x : BimoduleCoefficients k S A ((complex k S A N).X 0)) :
    zeroCoefficientEquiv k S A N (s • x) = s • zeroCoefficientEquiv k S A N x := by
  simp only [zeroCoefficientEquiv,LinearEquiv.trans_apply,BimoduleCoefficients.equiv_left,RetainedBimodule.rightEquiv_left]

public def zeroTermEquiv (n : ℤ) : term k S A (complex k S A N) Z 0 n ≃ₗ[S] (middleLeftComplex k S A N Z).X n :=
  LeftTensor.congr (zeroCoefficientEquiv k S A N) (zeroCoefficientEquiv_left k S A N)
    (LinearEquiv.refl A (ComplexTensor.leftTerm k A Z n))

theorem zeroTermEquiv_map {n m : ℤ} (g : Z.X n ⟶ Z.X m) :
    (zeroTermEquiv k S A N Z m).toLinearMap.comp (map k S A (complex k S A N) Z (𝟙 _) g) =
    ((middleLeftFunctor k S A N).map g).hom.comp (zeroTermEquiv k S A N Z n).toLinearMap := by
  let : Module k ((middleLeftComplex k S A N Z).X m) := inferInstanceAs (Module k (LeftTensor k A S N (ComplexTensor.leftTerm k A Z m)))
  let : IsScalarTower k S ((middleLeftComplex k S A N Z).X m) := inferInstanceAs (IsScalarTower k S (LeftTensor k A S N (ComplexTensor.leftTerm k A Z m)))
  apply LinearMap.restrictScalars_injective k
  apply BalancedTensor.ext
  intro x z
  rfl

variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p) (i₀ : Fin l) (h₀ : p i₀ = 0)

include hp h₀ in
theorem otherTerm_subsingleton (n : ℤ) (i : Fin l) (hi : i ≠ i₀) :
    Subsingleton (term k S A (complex k S A N) Z (p i) (n + -(p i))) := by
  have hz : p i ≠ 0 := by
    intro h
    exact hi (hp.injective (h.trans h₀.symm))
  have : Subsingleton (BimoduleCoefficients k S A ((complex k S A N).X (p i))) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (RetainedBimodule.object k S A N) (p i) hz)
  exact inferInstanceAs (Subsingleton (BalancedTensor.Tensor k A
    (BimoduleCoefficients k S A ((complex k S A N).X (p i))) (ComplexTensor.leftTerm k A Z (n + -(p i)))))

public def coefficientEquivAt (q : ℤ) (hq : q = 0) :
    BimoduleCoefficients k S A ((complex k S A N).X q) ≃ₗ[Aᵐᵒᵖ] N := by
  subst q
  exact zeroCoefficientEquiv k S A N

theorem coefficientEquivAt_left (q : ℤ) (hq : q = 0) (s : S)
    (x : BimoduleCoefficients k S A ((complex k S A N).X q)) :
    coefficientEquivAt k S A N q hq (s • x) = s • coefficientEquivAt k S A N q hq x := by
  subst q
  exact zeroCoefficientEquiv_left k S A N s x

public def termEquivAt (q : ℤ) (hq : q = 0) (n : ℤ) :
    term k S A (complex k S A N) Z q (n + -q) ≃ₗ[S] ((middleLeftComplex k S A N Z)⟦-q⟧).X n :=
  LeftTensor.congr (coefficientEquivAt k S A N q hq) (coefficientEquivAt_left k S A N q hq)
    (LinearEquiv.refl A (ComplexTensor.leftTerm k A Z (n + -q)))

theorem termEquivAt_map (q : ℤ) (hq : q = 0) (n m : ℤ) (g : Z.X (n + -q) ⟶ Z.X (m + -q)) :
    (termEquivAt k S A N Z q hq m).toLinearMap.comp (map k S A (complex k S A N) Z (𝟙 _) g) =
    ((middleLeftFunctor k S A N).map g).hom.comp (termEquivAt k S A N Z q hq n).toLinearMap := by
  let : Module k (((middleLeftComplex k S A N Z)⟦-q⟧).X m) :=
    inferInstanceAs (Module k (LeftTensor k A S N (ComplexTensor.leftTerm k A Z (m + -q))))
  let : IsScalarTower k S (((middleLeftComplex k S A N Z)⟦-q⟧).X m) :=
    inferInstanceAs (IsScalarTower k S (LeftTensor k A S N (ComplexTensor.leftTerm k A Z (m + -q))))
  apply LinearMap.restrictScalars_injective k
  apply BalancedTensor.ext
  intro x z
  rfl

public abbrev selectedTermEquiv (n : ℤ) := termEquivAt k S A N Z (p i₀) h₀ n

public def totalTermEquiv (n : ℤ) : totalTerm k S A (complex k S A N) Z p n ≃ₗ[S]
    ((middleLeftComplex k S A N Z)⟦-(p i₀)⟧).X n :=
  (FinitePiSupport.equivalence (fun i => term k S A (complex k S A N) Z (p i) (n + -(p i)))
    i₀ (otherTerm_subsingleton k S A N Z p hp i₀ h₀ n)).trans
    (selectedTermEquiv k S A N Z p i₀ h₀ n)
end LittleFinitistic.SingleBimoduleTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinarySingleTensorTotal ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.SingleBimoduleTensor
universe u
variable (k S A N : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable [AddCommGroup N] [Module k N] [Module S N] [Module Aᵐᵒᵖ N]
  [IsScalarTower k S N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass S Aᵐᵒᵖ N]
variable (Z : CochainComplex (ModuleCat.{u} A) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p) (i₀ : Fin l) (h₀ : p i₀ = 0)
open BimoduleComplexTensor

include hp h₀ in
theorem entry_selected_zero (n : ℤ) (z : totalTerm k S A (complex k S A N) Z p n) (i : Fin l) :
    entry k S A (complex k S A N) Z p n i i₀ (z i) = 0 := by
  by_cases hi : i = i₀
  · subst i
    unfold entry
    rw [dif_neg (show ¬ p i₀ + 1 = p i₀ by omega)]
    rfl
  · have hs := otherTerm_subsingleton k S A N Z p hp i₀ h₀ n i hi
    rw [hs.elim (z i) 0,map_zero]

include hp h₀ in
theorem differential_selected (n : ℤ) (z : totalTerm k S A (complex k S A N) Z p n) :
    differential k S A (complex k S A N) Z p n z i₀ =
      ((-(p i₀)).negOnePow • map k S A (complex k S A N) Z (𝟙 _)
        (Z.d (n + -(p i₀)) ((n+1) + -(p i₀)))) (z i₀) := by
  simp only [differential,LinearMap.pi_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearMap.sum_apply]
  rw [Finset.sum_eq_zero (fun i _ => entry_selected_zero k S A N Z p hp i₀ h₀ n z i),add_zero]

theorem termEquivAt_vertical (q : ℤ) (hq : q = 0) (n : ℤ)
    (y : term k S A (complex k S A N) Z q (n + -q)) :
    termEquivAt k S A N Z q hq (n+1)
      (((-q).negOnePow • map k S A (complex k S A N) Z (𝟙 _)
        (Z.d (n + -q) ((n+1) + -q))) y) =
    (((middleLeftComplex k S A N Z)⟦-q⟧).d n (n+1)).hom (termEquivAt k S A N Z q hq n y) := by
  change termEquivAt k S A N Z q hq (n+1)
      ((((-q).negOnePow : ℤ)) • (map k S A (complex k S A N) Z (𝟙 _)
        (Z.d (n + -q) ((n+1) + -q))) y) =
    (((-q).negOnePow : ℤ)) • (((middleLeftFunctor k S A N).map (Z.d (n + -q) ((n+1) + -q))).hom
      (termEquivAt k S A N Z q hq n y))
  rw [map_zsmul]
  congr 1
  exact congrArg (fun f => f y) (termEquivAt_map k S A N Z q hq n (n+1) (Z.d _ _))

theorem totalTermEquiv_differential (n : ℤ) (z : totalTerm k S A (complex k S A N) Z p n) :
    totalTermEquiv k S A N Z p hp i₀ h₀ (n+1) (differential k S A (complex k S A N) Z p n z) =
    (((middleLeftComplex k S A N Z)⟦-(p i₀)⟧).d n (n+1)).hom (totalTermEquiv k S A N Z p hp i₀ h₀ n z) := by
  change termEquivAt k S A N Z (p i₀) h₀ (n+1)
      (differential k S A (complex k S A N) Z p n z i₀) =
    (((middleLeftComplex k S A N Z)⟦-(p i₀)⟧).d n (n+1)).hom (termEquivAt k S A N Z (p i₀) h₀ n (z i₀))
  rw [differential_selected k S A N Z p hp i₀ h₀]
  exact termEquivAt_vertical k S A N Z (p i₀) h₀ n (z i₀)

/-- A genuine ordinary bimodule in degree zero has exactly its ordinary tensor complex as total. -/
public def shiftedTotalIso : total k S A (complex k S A N) Z p hp ≅ (middleLeftComplex k S A N Z)⟦-(p i₀)⟧ :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (totalTermEquiv k S A N Z p hp i₀ h₀ n).toModuleIso) (by
    intro n m h
    change n+1=m at h
    subst m
    have hd : (total k S A (complex k S A N) Z p hp).d n (n+1) = ModuleCat.ofHom (differential k S A (complex k S A N) Z p n) :=
      CochainComplex.of_d (fun n => ModuleCat.of S (totalTerm k S A (complex k S A N) Z p n))
        (fun n => ModuleCat.ofHom (differential k S A (complex k S A N) Z p n)) n
    rw [hd]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (totalTermEquiv_differential k S A N Z p hp i₀ h₀ n z).symm)

/-- Removing the proved zero shift identifies the ordinary tensor complex exactly. -/
public def totalIso : total k S A (complex k S A N) Z p hp ≅ middleLeftComplex k S A N Z :=
  shiftedTotalIso k S A N Z p hp i₀ h₀ ≪≫
    (eqToIso (congrArg (fun q : ℤ => (middleLeftComplex k S A N Z)⟦q⟧) (show -(p i₀) = 0 by omega))) ≪≫
    (shiftFunctorZero (CochainComplex (ModuleCat.{u} S) ℤ) ℤ).app (middleLeftComplex k S A N Z)
end LittleFinitistic.SingleBimoduleTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryVertexCompression ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.OrdinarySimulation.Compression
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable (P : CochainComplex (ModuleCat.{u} A) ℤ) (a : ℤ) (l : ℕ)

/-- Coordinate insertion is linear over the full coefficient algebra A. -/
public def insert (i : Fin (l+1)) : P.X (a+(i.val:ℤ)) →ₗ[A] Compression P a l :=
  LinearMap.single A (fun i : Fin (l+1) => P.X (a+(i.val:ℤ))) i

public def project (i : Fin (l+1)) : Compression P a l →ₗ[A] P.X (a+(i.val:ℤ)) := LinearMap.proj i

theorem vertex_action (i : Fin (l+1)) (v : Compression P a l) :
    ChainAlgebra.vertex k l i • v = insert P a l i (project P a l i v) := by
  exact OrdinaryTerms.action_vertex (intervalTerms (underlyingComplex (k := k) P) a l)
    (intervalDifferential (underlyingComplex (k := k) P) a l) i v

/-- The vertex part is a submodule over A, hence retains both B-actions when A=B tensor B-op. -/
public def vertexSpace (i : Fin (l+1)) : Submodule A (Compression P a l) where
  carrier := {v | ChainAlgebra.vertex k l i • v = v}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    change ChainAlgebra.vertex k l i • (x+y) = x+y
    rw [smul_add, hx, hy]
  smul_mem' r v hv := by
    change ChainAlgebra.vertex k l i • (r • v) = r • v
    rw [smul_comm, hv]

public def vertexInsert (i : Fin (l+1)) : P.X (a+(i.val:ℤ)) →ₗ[A] vertexSpace (k := k) P a l i :=
  (insert P a l i).codRestrict _ (fun v => by
    change ChainAlgebra.vertex k l i • insert P a l i v = insert P a l i v
    rw [vertex_action]
    congr 1
    change (Pi.single i v : ∀ j : Fin (l+1), P.X (a+(j.val:ℤ))) i = v
    simp)

/-- Actual A-linear identification of the compressed vertex with its original term. -/
public def vertexEquiv (i : Fin (l+1)) : vertexSpace (k := k) P a l i ≃ₗ[A] P.X (a+(i.val:ℤ)) where
  __ := (project P a l i).comp (vertexSpace (k := k) P a l i).subtype
  invFun := vertexInsert (k := k) P a l i
  left_inv x := by
    apply Subtype.ext
    exact (vertex_action (k := k) P a l i x.val).symm.trans x.property
  right_inv v := by
    change (Pi.single i v : ∀ j : Fin (l+1), P.X (a+(j.val:ℤ))) i = v
    simp

/-- Change only the scalar description of the same actual vertex subspace. -/
public def vertexSpaceScalarEquiv (i : Fin (l+1)) :
    IdempotentTensor.leftSpace (k := k) (ChainAlgebra.vertex k l i) (Compression P a l) ≃ₗ[k]
      vertexSpace (k := k) P a l i where
  toFun x := ⟨x.val,x.property⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The genuine balanced tensor on a vertex projective evaluates to the original term. -/
public def vertexTensorEquiv (i : Fin (l+1)) :
    BalancedTensor.Tensor k (ChainAlgebra k l)
      (IdempotentTensor.rightIdeal (ChainAlgebra.vertex k l i)) (Compression P a l) ≃ₗ[k]
      (underlyingComplex (k := k) P).X (a+(i.val:ℤ)) := by
  letI (n : ℤ) : Module k (P.X n) := Module.compHom _ (algebraMap k A)
  letI (n : ℤ) : IsScalarTower k A (P.X n) := IsScalarTower.of_compHom k A (P.X n)
  exact (IdempotentTensor.tensorEquiv (k := k) (ChainAlgebra.vertex k l i) (Compression P a l)
    (ChainAlgebra.vertex_idempotent k l i)).trans
      ((vertexSpaceScalarEquiv (k := k) P a l i).trans
        ((vertexEquiv (k := k) P a l i).restrictScalars k))
end LittleFinitistic.OrdinarySimulation.Compression

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorVertex ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.BimoduleO
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)

@[simp] theorem tensor_smul (b : B) (c : ChainAlgebra k l) (v : BimoduleO P a l) :
    (b ⊗ₜ[k] c) • v = b • (c • v) := rfl

@[simp] theorem tensor_vertex_smul (i : Fin (l+1)) (v : BimoduleO P a l) :
    TensorIdeal.vertex (k := k) (B := B) (ChainAlgebra.vertex k l i) • v =
      ChainAlgebra.vertex k l i • v := by
  change (1:B) • (ChainAlgebra.vertex k l i • v) = _
  exact one_smul _ _

/-- The BC vertex space is the same actual subspace of O as the C vertex space. -/
public def tensorVertexSpaceEquiv (i : Fin (l+1)) :
    IdempotentTensor.leftSpace (k := k) (TensorIdeal.vertex (k := k) (B := B) (ChainAlgebra.vertex k l i))
      (BimoduleO P a l) ≃ₗ[k] Compression.vertexSpace (k := k) P a l i where
  toFun x := ⟨x.val, by
    have h := x.property
    change TensorIdeal.vertex (k := k) (B := B) (ChainAlgebra.vertex k l i) • x.val = x.val at h
    rw [tensor_vertex_smul] at h
    exact h⟩
  invFun x := ⟨x.val, by
    exact (tensor_vertex_smul P a l i (show BimoduleO P a l from x.val)).trans x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation uses the actual balanced tensor over BC, not only over C. -/
public def tensorVertexEquiv (i : Fin (l+1)) :
    BalancedTensor.Tensor k (B ⊗[k] ChainAlgebra k l)
      (IdempotentTensor.rightIdeal (TensorIdeal.vertex (k := k) (B := B) (ChainAlgebra.vertex k l i)))
      (BimoduleO P a l) ≃ₗ[k] (underlyingComplex (k := k) P).X (a+(i.val:ℤ)) := by
  letI (n : ℤ) : Module k (P.X n) := Module.compHom _ (algebraMap k (Enveloping k B))
  have (n : ℤ) : IsScalarTower k (Enveloping k B) (P.X n) := IsScalarTower.of_compHom k (Enveloping k B) (P.X n)
  exact (IdempotentTensor.tensorEquiv (k := k)
    (TensorIdeal.vertex (k := k) (B := B) (ChainAlgebra.vertex k l i)) (BimoduleO P a l)
    (TensorIdeal.vertex_idempotent _ (ChainAlgebra.vertex_idempotent k l i))).trans
      ((tensorVertexSpaceEquiv P a l i).trans
        ((Compression.vertexEquiv (k := k) P a l i).restrictScalars k))
end LittleFinitistic.OrdinarySimulation.BimoduleO

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorBimoduleComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)

public def VertexTensor (i : Fin (l+1)) :=
  BalancedTensor.Tensor k (B ⊗[k] ChainAlgebra k l)
    (IdempotentTensor.rightIdeal (TensorIdeal.vertex (k := k) (B := B) (ChainAlgebra.vertex k l i)))
    (BimoduleO P a l)

namespace VertexTensor
variable (i : Fin (l+1))
public instance : AddCommGroup (VertexTensor P a l i) := inferInstanceAs (AddCommGroup (BalancedTensor.Tensor k (B ⊗[k] ChainAlgebra k l) _ (BimoduleO P a l)))
public instance : Module k (VertexTensor P a l i) := inferInstanceAs (Module k (BalancedTensor.Tensor k (B ⊗[k] ChainAlgebra k l) _ (BimoduleO P a l)))

public def action : Enveloping k B →ₐ[k] Module.End k (VertexTensor P a l i) :=
  by
    have : SMulCommClass Bᵐᵒᵖ (B ⊗[k] ChainAlgebra k l) (BimoduleO P a l) :=
      ⟨fun r x v => (smul_comm x r v).symm⟩
    exact BalancedTensor.bimoduleAction

public instance : Module (Enveloping k B) (VertexTensor P a l i) := Module.compHom _ (action P a l i).toRingHom
public instance : IsScalarTower k (Enveloping k B) (VertexTensor P a l i) where
  smul_assoc r x z := by
    change action P a l i (r • x) z = r • action P a l i x z
    rw [map_smul]
    rfl

public def mk : IdempotentTensor.rightIdeal (TensorIdeal.vertex (k := k) (B := B) (ChainAlgebra.vertex k l i)) →ₗ[k]
    BimoduleO P a l →ₗ[k] VertexTensor P a l i := BalancedTensor.mk k (B ⊗[k] ChainAlgebra k l)
    (IdempotentTensor.rightIdeal (TensorIdeal.vertex (k := k) (B := B) (ChainAlgebra.vertex k l i)))
    (BimoduleO P a l)

@[simp] theorem action_tmul_mk (b : B) (r : Bᵐᵒᵖ)
    (m : IdempotentTensor.rightIdeal (TensorIdeal.vertex (k := k) (B := B) (ChainAlgebra.vertex k l i)))
    (v : BimoduleO P a l) :
    (b ⊗ₜ[k] r) • mk P a l i m v = mk P a l i (b • m) (r • v) := rfl

local instance termScalar (n : ℤ) : Module k (P.X n) := Module.compHom _ (algebraMap k (Enveloping k B))
local instance termTower (n : ℤ) : IsScalarTower k (Enveloping k B) (P.X n) :=
  IsScalarTower.of_compHom k (Enveloping k B) (P.X n)

/-- Evaluation of the actual BC-balanced tensor. -/
public def evaluation : VertexTensor P a l i ≃ₗ[k] P.X (a+(i.val:ℤ)) :=
  BimoduleO.tensorVertexEquiv P a l i

@[simp] theorem evaluation_mk
    (m : IdempotentTensor.rightIdeal (TensorIdeal.vertex (k := k) (B := B) (ChainAlgebra.vertex k l i)))
    (v : BimoduleO P a l) :
    evaluation P a l i (mk P a l i m v) = (m.val • v : BimoduleO P a l) i := rfl

/-- The original enveloping-algebra action is the two original B-actions. -/
theorem enveloping_smul (b : B) (r : Bᵐᵒᵖ) (v : BimoduleO P a l) :
    (b ⊗ₜ[k] r : Enveloping k B) • v = b • (r • v) := by
  change (b ⊗ₜ[k] r : Enveloping k B) • (v : Compression P a l) =
    (b ⊗ₜ[k] (1:Bᵐᵒᵖ)) • (((1:B) ⊗ₜ[k] r) • (v : Compression P a l))
  rw [← mul_smul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem evaluation_tmul_smul (b : B) (r : Bᵐᵒᵖ) (z : VertexTensor P a l i) :
    evaluation P a l i ((b ⊗ₜ[k] r) • z) =
      (b ⊗ₜ[k] r : Enveloping k B) • (evaluation P a l i z : P.X (a+(i.val:ℤ))) := by
  have h : (evaluation P a l i).toLinearMap.comp (action P a l i (b ⊗ₜ[k] r)) =
      (Algebra.lsmul k k (P.X (a+(i.val:ℤ))) (b ⊗ₜ[k] r : Enveloping k B)).comp
        (evaluation P a l i).toLinearMap := by
    apply BalancedTensor.ext
    intro m v
    change evaluation P a l i ((b ⊗ₜ[k] r) • mk P a l i m v) =
      (b ⊗ₜ[k] r : Enveloping k B) • evaluation P a l i (mk P a l i m v)
    rw [action_tmul_mk, evaluation_mk, evaluation_mk]
    change (((TensorIdeal.coefficient b * m.val) • (r • v)) : BimoduleO P a l) i = _
    have hv : (TensorIdeal.coefficient b * m.val) • (r • v) =
        (b ⊗ₜ[k] r : Enveloping k B) • (m.val • v) := by
      rw [mul_smul, smul_comm m.val r]
      change (b ⊗ₜ[k] (1:ChainAlgebra k l)) • (r • (m.val • v)) = _
      rw [BimoduleO.tensor_smul, one_smul, ← enveloping_smul]
    exact congrArg (fun w : BimoduleO P a l => w i) hv
  exact congrArg (fun f => f z) h

theorem evaluation_smul (x : Enveloping k B) (z : VertexTensor P a l i) :
    evaluation P a l i (x • z) = x • (evaluation P a l i z : P.X (a+(i.val:ℤ))) := by
  induction x using _oai_tp_inductionOn with
  | tmul b r => exact evaluation_tmul_smul P a l i b r z
  | add x y hx hy => simp only [add_smul,map_add,hx,hy]

/-- Degreewise comparison as a genuine B-bimodule equivalence. -/
public def bimoduleEquiv : VertexTensor P a l i ≃ₗ[Enveloping k B] P.X (a+(i.val:ℤ)) where
  __ := (evaluation P a l i).toAddEquiv
  map_smul' x z := evaluation_smul P a l i x z
end VertexTensor
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorDifferential ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)
namespace VertexTensor

local instance {k B} [Field k] [Ring B] [Algebra k B] (P : CochainComplex (ModuleCat (TensorProduct k B Bᵐᵒᵖ)) ℤ) (n : ℤ) : Module k (P.X n) := Module.compHom _ (algebraMap k (TensorProduct k B Bᵐᵒᵖ))
local instance {k B} [Field k] [Ring B] [Algebra k B] (P : CochainComplex (ModuleCat (TensorProduct k B Bᵐᵒᵖ)) ℤ) (n : ℤ) : IsScalarTower k (TensorProduct k B Bᵐᵒᵖ) (P.X n) := IsScalarTower.of_compHom k (TensorProduct k B Bᵐᵒᵖ) (P.X n)

/-- The actual arrow between BC vertex projectives. -/
public def arrowMap (i : Fin l) :
    IdempotentTensor.rightIdeal (TensorIdeal.vertex (k := k) (B := B) (ChainAlgebra.vertex k l i.castSucc)) →ₗ[(B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ]
    IdempotentTensor.rightIdeal (TensorIdeal.vertex (k := k) (B := B) (ChainAlgebra.vertex k l i.succ)) where
  toFun x := ⟨((1:B) ⊗ₜ[k] ChainAlgebra.arrow k l i) * x.val, by
    change ((1:B) ⊗ₜ[k] ChainAlgebra.vertex k l i.succ) *
      (((1:B) ⊗ₜ[k] ChainAlgebra.arrow k l i) * x.val) = _
    rw [← mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,one_mul,ChainAlgebra.vertex_target_arrow]⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' r x := Subtype.ext (mul_assoc _ _ r.unop).symm

/-- Tensor the actual arrow with O; no differential is assumed. -/
public def rawDifferential (i : Fin l) : VertexTensor P a l i.castSucc →ₗ[k] VertexTensor P a l i.succ :=
  BalancedTensor.mapLeft (BimoduleO P a l) (arrowMap (k := k) (B := B) l i)

theorem arrow_coordinate (i : Fin l) (v : BimoduleO P a l) :
    (ChainAlgebra.arrow k l i • v : BimoduleO P a l) i.succ =
      (P.d (a+(i.castSucc.val:ℤ)) (a+(i.succ.val:ℤ))).hom (v i.castSucc) := by
  have h := OrdinaryTerms.action_arrow
    (intervalTerms (underlyingComplex (k := k) P) a l)
    (intervalDifferential (underlyingComplex (k := k) P) a l) i v
  have h' := congrArg (fun w => w i.succ) h
  change OrdinaryTerms.action (intervalTerms (underlyingComplex (k := k) P) a l)
    (intervalDifferential (underlyingComplex (k := k) P) a l) (ChainAlgebra.arrow k l i) v i.succ =
      intervalDifferential (underlyingComplex (k := k) P) a l i.castSucc i.succ (v i.castSucc)
  simpa only [Pi.single_eq_same] using h' 

/-- Evaluation identifies the computed arrow differential with the genuine d_P. -/
theorem evaluation_differential (i : Fin l) (z : VertexTensor P a l i.castSucc) :
    evaluation P a l i.succ (rawDifferential P a l i z) =
      (P.d (a+(i.castSucc.val:ℤ)) (a+(i.succ.val:ℤ))).hom (evaluation P a l i.castSucc z) := by
  have h : (evaluation P a l i.succ).toLinearMap.comp (rawDifferential P a l i) =
      ((P.d (a+(i.castSucc.val:ℤ)) (a+(i.succ.val:ℤ))).hom.restrictScalars k).comp
        (evaluation P a l i.castSucc).toLinearMap := by
    apply BalancedTensor.ext
    intro m v
    change ((((1:B) ⊗ₜ[k] ChainAlgebra.arrow k l i) * m.val) • v : BimoduleO P a l) i.succ =
      (P.d (a+(i.castSucc.val:ℤ)) (a+(i.succ.val:ℤ))).hom ((m.val • v : BimoduleO P a l) i.castSucc)
    have h : (((1:B) ⊗ₜ[k] ChainAlgebra.arrow k l i) * m.val) • v =
        ChainAlgebra.arrow k l i • (m.val • v) := by
      rw [mul_smul, BimoduleO.tensor_smul, one_smul]
    exact (congrArg (fun w : BimoduleO P a l => w i.succ) h).trans
      (arrow_coordinate P a l i (m.val • v))
  exact congrArg (fun f => f z) h

/-- The actual tensor differential retains both B-actions. -/
public def differential (i : Fin l) : VertexTensor P a l i.castSucc →ₗ[Enveloping k B] VertexTensor P a l i.succ where
  __ := (rawDifferential P a l i).toAddHom
  map_smul' r z := by
    apply (evaluation P a l i.succ).injective
    change evaluation P a l i.succ (rawDifferential P a l i (r • z)) =
      evaluation P a l i.succ (r • rawDifferential P a l i z)
    rw [evaluation_differential, evaluation_smul, evaluation_smul, evaluation_differential]
    exact (P.d _ _).hom.map_smul r _

/-- Equality of bimodule maps, with the source's actual differential. -/
theorem bimodule_differential_comparison (i : Fin l) :
    (bimoduleEquiv P a l i.succ).toLinearMap.comp (differential P a l i) =
      (P.d (a+(i.castSucc.val:ℤ)) (a+(i.succ.val:ℤ))).hom.comp
        (bimoduleEquiv P a l i.castSucc).toLinearMap := by
  ext z
  exact evaluation_differential P a l i z
end VertexTensor
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFullTensorTerms ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)

public instance BimoduleO.commuteRightTensor : SMulCommClass Bᵐᵒᵖ (B ⊗[k] ChainAlgebra k l) (BimoduleO P a l) :=
  ⟨fun r x v => (smul_comm x r v).symm⟩

/-- Every degree of Q_T tensor_BC O, carrying the actual outside B-actions. -/
public abbrev FullTensorTerm (n : ℕ) := TwoSidedTensor k (B ⊗[k] ChainAlgebra k l) B Bᵐᵒᵖ
  (TensorResolution.term k B l n) (BimoduleO P a l)

namespace FullTensorTerm
open ChainAlgebra

/-- Supported extended ideals are the same right ideals as the finite vertex terms. -/
public def supportedIdealEquiv (n : ℕ) (hn : n ≤ l) :
    TensorResolution.term k B l n ≃ₗ[(B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ]
      IdempotentTensor.rightIdeal (TensorIdeal.vertex (k := k) (B := B) (vertex k l ⟨n,by omega⟩)) where
  toFun x := ⟨x.val, by
    have hx := x.property
    change TensorIdeal.vertex (k := k) (B := B) (extendedVertex k l n) * x.val = x.val at hx
    rw [extendedVertex,dif_pos hn] at hx
    exact hx⟩
  invFun x := ⟨x.val, by
    change TensorIdeal.vertex (k := k) (B := B) (extendedVertex k l n) * x.val = x.val
    rw [extendedVertex,dif_pos hn]
    exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public def finiteModel (i : Fin (l+1)) :
    TwoSidedTensor k (B ⊗[k] ChainAlgebra k l) B Bᵐᵒᵖ
      (IdempotentTensor.rightIdeal (TensorIdeal.vertex (k := k) (B := B) (vertex k l i)))
      (BimoduleO P a l) ≃ₗ[Enveloping k B] VertexTensor P a l i where
  toFun z := z
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual degreewise B-bimodule comparison throughout the supported range. -/
public def supportedEquiv (n : ℕ) (hn : n ≤ l) : FullTensorTerm P a l n ≃ₗ[Enveloping k B] P.X (a+(n:ℤ)) :=
  (TwoSidedTensor.congrLeft (k := k) (S := B) (T := Bᵐᵒᵖ) (N := BimoduleO P a l)
    (supportedIdealEquiv (k := k) (B := B) l n hn) (fun _ _ => rfl)).trans
      ((finiteModel P a l ⟨n,by omega⟩).trans (VertexTensor.bimoduleEquiv P a l ⟨n,by omega⟩))

theorem subsingleton_above (n : ℕ) (hn : l < n) : Subsingleton (FullTensorTerm P a l n) := by
  let : Subsingleton (TensorResolution.term k B l n) :=
    (ModuleCat.isZero_iff_subsingleton).mp (TensorResolution.term_vanishes k B l n hn)
  exact inferInstanceAs (Subsingleton (BalancedTensor.Tensor k (B ⊗[k] ChainAlgebra k l)
    (TensorResolution.term k B l n) (BimoduleO P a l)))

/-- Use precisely the source's upper support bound for all remaining degrees. -/
public def outsideEquiv (n : ℕ) (hn : l < n) (hP : IsZero (P.X (a+(n:ℤ)))) :
    FullTensorTerm P a l n ≃ₗ[Enveloping k B] P.X (a+(n:ℤ)) := by
  letI := subsingleton_above P a l n hn
  letI : Subsingleton (P.X (a+(n:ℤ))) := ModuleCat.isZero_iff_subsingleton.mp hP
  exact { toFun := fun _ => 0
          invFun := fun _ => 0
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _
          map_add' := fun _ _ => Subsingleton.elim _ _
          map_smul' := fun _ _ => Subsingleton.elim _ _ }

/-- No extra support assumptions: P is required to vanish only above a+l here. -/
public def termEquiv (hP : ∀ n : ℕ, l < n → IsZero (P.X (a+(n:ℤ)))) (n : ℕ) :
    FullTensorTerm P a l n ≃ₗ[Enveloping k B] P.X (a+(n:ℤ)) :=
  if hn : n ≤ l then supportedEquiv P a l n hn else outsideEquiv P a l n (by omega) (hP n (by omega))
end FullTensorTerm
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFullTensorComplex ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.FullTensorTerm
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)
local instance {k B} [Field k] [Ring B] [Algebra k B] (P : CochainComplex (ModuleCat (TensorProduct k B Bᵐᵒᵖ)) ℤ) (n : ℤ) : Module k (P.X n) := Module.compHom _ (algebraMap k (TensorProduct k B Bᵐᵒᵖ))
local instance {k B} [Field k] [Ring B] [Algebra k B] (P : CochainComplex (ModuleCat (TensorProduct k B Bᵐᵒᵖ)) ℤ) (n : ℤ) : IsScalarTower k (TensorProduct k B Bᵐᵒᵖ) (P.X n) := IsScalarTower.of_compHom k (TensorProduct k B Bᵐᵒᵖ) (P.X n)

public def differential (n : ℕ) : FullTensorTerm P a l n →ₗ[Enveloping k B] FullTensorTerm P a l (n+1) :=
  TwoSidedTensor.map (T := Bᵐᵒᵖ) (N := BimoduleO P a l)
    (TensorResolution.differential k B l n) (TensorResolution.differential_left k B l n)

theorem differential_square (n : ℕ) : (differential P a l (n+1)).comp (differential P a l n) = 0 := by
  apply LinearMap.restrictScalars_injective k
  apply BalancedTensor.ext
  intro m v
  change BalancedTensor.mk k (B ⊗[k] ChainAlgebra k l) (TensorResolution.term k B l (n+2))
    (BimoduleO P a l) (TensorResolution.differential k B l (n+1)
      (TensorResolution.differential k B l n m)) v = 0
  have h := congrArg (fun f => f m) (TensorResolution.differential_square k B l n)
  change TensorResolution.differential k B l (n+1) (TensorResolution.differential k B l n m) = 0 at h
  rw [h,map_zero,LinearMap.zero_apply]

/-- Actual tensor complex, with both B-actions and the actual extended arrow maps. -/
public def complex : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of _ (FullTensorTerm P a l n))
    (fun n => ModuleCat.ofHom (differential P a l n))
    (fun n => ModuleCat.hom_ext (differential_square P a l n))

/-- Supported evaluation is the product action followed by the source coordinate projection. -/
theorem supportedEquiv_mk (n : ℕ) (hn : n ≤ l) (m : TensorResolution.term k B l n) (v : BimoduleO P a l) :
    supportedEquiv P a l n hn
      (TwoSidedTensor.mk k (B ⊗[k] ChainAlgebra k l) B Bᵐᵒᵖ (TensorResolution.term k B l n) (BimoduleO P a l) m v) =
        (m.val • v : BimoduleO P a l) ⟨n,by omega⟩ := rfl

theorem supported_differential (n : ℕ) (hn : n+1 ≤ l) (z : FullTensorTerm P a l n) :
    supportedEquiv P a l (n+1) hn (differential P a l n z) =
      (P.d (a+(n:ℤ)) (a+((n+1:ℕ):ℤ))).hom (supportedEquiv P a l n (by omega) z) := by
  have h : (supportedEquiv P a l (n+1) hn).toLinearMap.comp (differential P a l n) =
      (P.d (a+(n:ℤ)) (a+((n+1:ℕ):ℤ))).hom.comp
        (supportedEquiv P a l n (by omega)).toLinearMap := by
    apply LinearMap.restrictScalars_injective k
    apply BalancedTensor.ext
    intro m v
    change ((((1:B) ⊗ₜ[k] ChainAlgebra.extendedArrow k l n) * m.val) • v : BimoduleO P a l) ⟨n+1,by omega⟩ =
      (P.d (a+(n:ℤ)) (a+((n+1:ℕ):ℤ))).hom ((m.val • v : BimoduleO P a l) ⟨n,by omega⟩)
    have hv : (((1:B) ⊗ₜ[k] ChainAlgebra.extendedArrow k l n) * m.val) • v =
        ChainAlgebra.arrow k l ⟨n,by omega⟩ • (m.val • v) := by
      rw [mul_smul,BimoduleO.tensor_smul,one_smul,ChainAlgebra.extendedArrow,dif_pos (by omega)]
    exact (congrArg (fun w : BimoduleO P a l => w ⟨n+1,by omega⟩) hv).trans
      (VertexTensor.arrow_coordinate P a l ⟨n,by omega⟩ (m.val • v))
  exact congrArg (fun f => f z) h

variable (hP : ∀ n : ℕ, l < n → IsZero (P.X (a+(n:ℤ))))

theorem termEquiv_differential (n : ℕ) (z : FullTensorTerm P a l n) :
    termEquiv P a l hP (n+1) (differential P a l n z) =
      (P.d (a+(n:ℤ)) (a+((n+1:ℕ):ℤ))).hom (termEquiv P a l hP n z) := by
  by_cases hn : n+1 ≤ l
  · simp only [termEquiv,dif_pos hn,dif_pos (show n ≤ l by omega)]
    exact supported_differential P a l n hn z
  · let : Subsingleton (P.X (a+((n+1:ℕ):ℤ))) :=
      ModuleCat.isZero_iff_subsingleton.mp (hP (n+1) (by omega))
    exact Subsingleton.elim _ _

/-- The entire actual tensor complex identifies with P on degrees a,a+1,... . -/
public def complexIso : complex P a l ≅ P.restriction (ComplexShape.embeddingUpIntGE a) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (termEquiv P a l hP n).toModuleIso) (by
    intro n m hnm
    change n+1=m at hnm
    subst m
    change (termEquiv P a l hP n).toModuleIso.hom ≫ P.d (a+(n:ℤ)) (a+((n+1:ℕ):ℤ)) =
      CochainComplex.of.d (fun j => ModuleCat.of (Enveloping k B) (FullTensorTerm P a l j))
        (fun j => ModuleCat.ofHom (differential P a l j)) n (n+1) ≫ (termEquiv P a l hP (n+1)).toModuleIso.hom
    rw [CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (termEquiv_differential P a l hP n z).symm)
end LittleFinitistic.OrdinarySimulation.FullTensorTerm

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinarySimulationComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)

theorem differential_transport {n n' m m' : ℤ} (hn : n = n') (hm : m = m') :
    eqToHom (congrArg P.X hn) ≫ P.d n' m' = P.d n m ≫ eqToHom (congrArg P.X hm) := by
  subst n'
  subst m'
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]

/-- Align the finite resolution's degree n with the source's degree a+n. -/
public def restrictedShiftIso : P.restriction (ComplexShape.embeddingUpIntGE a) ≅
    (unsignedShift P (a+(l:ℤ))).restriction (TensorResolution.degreeEmbedding l) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => eqToIso (by
    change P.X (a+(n:ℤ)) = P.X ((-(l:ℤ)+n)+(a+l))
    congr 1
    omega)) (by
      intro n m _
      have hn : (-(l:ℤ)+(n:ℤ))+(a+l) = a+n := by omega
      have hm : (-(l:ℤ)+(m:ℤ))+(a+l) = a+m := by omega
      change eqToHom (congrArg P.X hn.symm) ≫ P.d ((-(l:ℤ)+n)+(a+l)) ((-(l:ℤ)+m)+(a+l)) =
        P.d (a+n) (a+m) ≫ eqToHom (congrArg P.X hm.symm)
      exact differential_transport P hn.symm hm.symm)

/-- The lower support condition of the manuscript supplies strict support after reindexing. -/
theorem unsignedSupport (hP : ∀ n : ℤ, n < a → IsZero (P.X n)) :
    (unsignedShift P (a+(l:ℤ))).IsStrictlySupported (TensorResolution.degreeEmbedding l) :=
  ⟨fun n hn => by
    have hlt : n < -(l:ℤ) := by
      by_contra h
      let j := (n+(l:ℤ)).toNat
      have hj : (TensorResolution.degreeEmbedding l).f j = n := by
        simp only [TensorResolution.degreeEmbedding_apply]
        dsimp [j]
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      exact hn j hj
    exact hP (n+(a+l)) (by omega)⟩

/-- The computed BC-balanced tensor complex in degrees -l,...,0 with both B-actions. -/
public def computedTensorComplex : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ :=
  (FullTensorTerm.complex P a l).extend (TensorResolution.degreeEmbedding l)

/-- Full bimodule chain comparison, including all zero terms and the genuine integer shift sign. -/
public def computedTensorIso
    (hLower : ∀ n : ℤ, n < a → IsZero (P.X n))
    (hUpper : ∀ n : ℕ, l < n → IsZero (P.X (a+(n:ℤ)))) :
    computedTensorComplex P a l ≅ P⟦a+(l:ℤ)⟧ := by
  letI := unsignedSupport P a l hLower
  exact ((TensorResolution.degreeEmbedding l).extendFunctor (ModuleCat.{u} (Enveloping k B))).mapIso
      (FullTensorTerm.complexIso P a l hUpper ≪≫ restrictedShiftIso P a l) ≪≫
    SupportedExtension.iso (unsignedShift P (a+(l:ℤ))) (TensorResolution.degreeEmbedding l) ≪≫
    shiftSignIso P (a+(l:ℤ))

/-- Exact source indexing: b=a+l, with only the manuscript's support hypothesis. -/
public def sourceShiftComparison (b : ℤ) (hb : a+(l:ℤ)=b)
    (hP : ∀ n : ℤ, n < a ∨ b < n → IsZero (P.X n)) :
    computedTensorComplex P a l ≅ P⟦b⟧ := by
  subst b
  exact computedTensorIso P a l (fun n hn => hP n (Or.inl hn))
    (fun n hn => hP (a+(n:ℤ)) (Or.inr (by omega)))
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryGenuineBimoduleComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)

public abbrev genuineTensorFunctor :=
  bimoduleTensorFunctor k B (B ⊗[k] ChainAlgebra k l) Bᵐᵒᵖ (BimoduleO P a l)

public def genuineFiniteTermIso (n : ℕ) :
    (genuineTensorFunctor P a l).obj ((TensorResolution.bimoduleComplex k B l).X n) ≅
      (FullTensorTerm.complex P a l).X n := by
  let e : BimoduleCoefficients k B (B ⊗[k] ChainAlgebra k l)
      ((TensorResolution.bimoduleComplex k B l).X n) ≃ₗ[(B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ]
        TensorResolution.term k B l n := (TensorResolution.forgetBimoduleTerm k B l n).toLinearEquiv
  have he (b : B) (x : BimoduleCoefficients k B (B ⊗[k] ChainAlgebra k l)
      ((TensorResolution.bimoduleComplex k B l).X n)) : e (b • x) = b • e x := by
    apply Subtype.ext
    change TensorIdeal.coefficient b * (x.val * 1) = TensorIdeal.coefficient b * x.val
    rw [mul_one]
  exact (TwoSidedTensor.congrLeft (k := k) (S := B) (T := Bᵐᵒᵖ) (N := BimoduleO P a l) e he).toModuleIso

/-- The actual finite bimodule tensor agrees with the existing full computation, preserving both B-actions. -/
public def genuineFiniteComplexIso :
    ((genuineTensorFunctor P a l).mapHomologicalComplex (.up ℕ)).obj
      (TensorResolution.bimoduleComplex k B l) ≅ FullTensorTerm.complex P a l :=
  HomologicalComplex.Hom.isoOfComponents (genuineFiniteTermIso P a l) (by
    intro n m h
    change n+1=m at h
    subst m
    change (genuineFiniteTermIso P a l n).hom ≫ (FullTensorTerm.complex P a l).d n (n+1) =
      (genuineTensorFunctor P a l).map ((TensorResolution.bimoduleComplex k B l).d n (n+1)) ≫
        (genuineFiniteTermIso P a l (n+1)).hom
    have h₁ : (FullTensorTerm.complex P a l).d n (n+1) = ModuleCat.ofHom (FullTensorTerm.differential P a l n) :=
      CochainComplex.of_d (fun n => ModuleCat.of (Enveloping k B) (FullTensorTerm P a l n))
        (fun n => ModuleCat.ofHom (FullTensorTerm.differential P a l n)) n
    have h₂ : (TensorResolution.bimoduleComplex k B l).d n (n+1) =
        ModuleCat.ofHom (TensorResolution.bimoduleDifferential k B l n) :=
      CochainComplex.of_d (fun n => ModuleCat.of (B ⊗[k] (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ)
        (TensorResolution.bimoduleTerm k B l n))
        (fun n => ModuleCat.ofHom (TensorResolution.bimoduleDifferential k B l n)) n
    rw [h₁,h₂]
    apply ModuleCat.hom_ext
    dsimp only [genuineTensorFunctor, bimoduleTensorFunctor, FullTensorTerm.complex]
    apply LinearMap.restrictScalars_injective k
    apply BalancedTensor.ext
    intro q o
    rfl)

/-- The actual all-integer tensor of genuine Q_T with O, retaining both outside B-actions. -/
public def genuineComputedTensor : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ :=
  ((genuineTensorFunctor P a l).mapHomologicalComplex (.up ℤ)).obj
    (TensorResolution.integerBimoduleComplex k B l)

/-- Agreement with the preserved full signed-comparison input in every integer degree. -/
public def genuineComputedTensorIso : genuineComputedTensor P a l ≅ computedTensorComplex P a l :=
  FunctorExtension.iso (genuineTensorFunctor P a l) (TensorResolution.bimoduleComplex k B l)
      (TensorResolution.degreeEmbedding l) ≪≫
    ((TensorResolution.degreeEmbedding l).extendFunctor _).mapIso (genuineFiniteComplexIso P a l)

/-- The actual ordinary tensor Q_T tensor O is isomorphic to P[b] as B-bimodule complexes.
Only the manuscript support and indexing hypotheses are used. -/
public def genuineSourceShiftComparison (b : ℤ) (hb : a+(l:ℤ)=b)
    (hP : ∀ n : ℤ, n < a ∨ b < n → IsZero (P.X n)) :
    genuineComputedTensor P a l ≅ P⟦b⟧ :=
  genuineComputedTensorIso P a l ≪≫ sourceShiftComparison P a l b hb hP
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorRightRestriction ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.TwoSidedTensor
universe u
variable (k A B S M N : Type u) [Field k] [Ring A] [Ring B] [Ring S]
  [Algebra k A] [Algebra k B] [Algebra k S]
variable [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module S M] [IsScalarTower k S M] [SMulCommClass S Aᵐᵒᵖ M]
variable [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

local instance : SMulCommClass Bᵐᵒᵖ A N := ⟨fun b a n => (smul_comm a b n).symm⟩

/-- The actual outside right action obtained by restricting the enveloping action. -/
public abbrev rightRestriction : ModuleCat.{u} Bᵐᵒᵖ :=
  (ModuleCat.restrictScalars (Algebra.TensorProduct.includeRight (R := k) (A := S) (B := Bᵐᵒᵖ)).toRingHom).obj
    (ModuleCat.of (S ⊗[k] Bᵐᵒᵖ) (TwoSidedTensor k A S Bᵐᵒᵖ M N))

/-- The one-sided right tensor action equals the restriction of the genuine two-sided action. -/
public def rightActionEquiv : RightTensor k A B M N ≃ₗ[Bᵐᵒᵖ] rightRestriction k A B S M N where
  toFun x := x
  invFun x := x
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl
  map_smul' r x := by
    let F : BalancedTensor.Tensor k A M N →ₗ[k] BalancedTensor.Tensor k A M N :=
      RightTensor.action k A B M N r
    let G : BalancedTensor.Tensor k A M N →ₗ[k] BalancedTensor.Tensor k A M N :=
      TwoSidedTensor.action k A S Bᵐᵒᵖ M N ((1:S) ⊗ₜ[k] r)
    have h : F = G := by
      apply BalancedTensor.ext
      intro m n
      change BalancedTensor.mk k A M N m (r • n) = BalancedTensor.mk k A M N ((1:S) • m) (r • n)
      rw [one_smul]
    exact congrArg (fun f => f x) h

end LittleFinitistic.TwoSidedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleAssociativity ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleAssociativity
universe u
variable (k S A B M N Z : Type u) [Field k] [Ring S] [Ring A] [Ring B]
  [Algebra k S] [Algebra k A] [Algebra k B]
variable [AddCommGroup M] [Module k M] [Module S M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k S M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass S Aᵐᵒᵖ M]
variable [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
variable [AddCommGroup Z] [Module k Z] [Module B Z] [IsScalarTower k B Z]
local instance : SMulCommClass Bᵐᵒᵖ A N := ⟨fun b a n => (smul_comm a b n).symm⟩

public abbrev coefficient := BimoduleCoefficients k S B
  (ModuleCat.of (S ⊗[k] Bᵐᵒᵖ) (TwoSidedTensor k A S Bᵐᵒᵖ M N))
public abbrev source := LeftTensor k B S (coefficient k S A B M N) Z
public abbrev target := LeftTensor k A S M (LeftTensor k B A N Z)

public def scalarEquiv : source k S A B M N Z ≃ₗ[k] target k S A B M N Z := by
  let e : coefficient k S A B M N ≃ₗ[Bᵐᵒᵖ] RightTensor k A B M N :=
    (TwoSidedTensor.rightActionEquiv k A B S M N).symm
  exact (BalancedTensor.congr (k := k) e (LinearEquiv.refl B Z)).trans
    (BalancedAssociativity.equivalence k A B M N Z)

@[simp] theorem scalarEquiv_mk (m : M) (n : N) (z : Z) :
    scalarEquiv k S A B M N Z (LeftTensor.mk k S B (coefficient k S A B M N) Z
      (TwoSidedTensor.mk k A S Bᵐᵒᵖ M N m n) z) =
    LeftTensor.mk k S A M (LeftTensor k B A N Z) m (LeftTensor.mk k A B N Z n z) := rfl

theorem coefficient_smul_mk (s : S) (m : M) (n : N) :
    s • (show coefficient k S A B M N from TwoSidedTensor.mk k A S Bᵐᵒᵖ M N m n) =
    (show coefficient k S A B M N from TwoSidedTensor.mk k A S Bᵐᵒᵖ M N (s • m) n) := by
  change (s ⊗ₜ[k] (1:Bᵐᵒᵖ)) • TwoSidedTensor.mk k A S Bᵐᵒᵖ M N m n = _
  rw [TwoSidedTensor.tmul_smul_mk,one_smul]

private theorem scalarEquiv_smul_mk (s : S) (m : M) (n : N) (z : Z) :
    scalarEquiv k S A B M N Z
        (s • LeftTensor.mk k S B (coefficient k S A B M N) Z
          (show coefficient k S A B M N from TwoSidedTensor.mk k A S Bᵐᵒᵖ M N m n) z) =
      s • scalarEquiv k S A B M N Z
        (LeftTensor.mk k S B (coefficient k S A B M N) Z
          (show coefficient k S A B M N from TwoSidedTensor.mk k A S Bᵐᵒᵖ M N m n) z) := by
  erw [LeftTensor.smul_mk, coefficient_smul_mk]
  exact (scalarEquiv_mk k S A B M N Z (s • m) n z).trans
    ((LeftTensor.smul_mk k S A M (LeftTensor k B A N Z) s m
      (LeftTensor.mk k A B N Z n z)).symm.trans
        (congrArg (fun y => s • y) (scalarEquiv_mk k S A B M N Z m n z).symm))

/-- Ordinary balanced associativity retains the actual outside left action. -/
public def equivalence : source k S A B M N Z ≃ₗ[S] target k S A B M N Z where
  __ := (scalarEquiv k S A B M N Z).toAddEquiv
  map_smul' s x := by
    let e := (scalarEquiv k S A B M N Z).toLinearMap
    let L := e.comp (LeftTensor.action k S B (coefficient k S A B M N) Z s)
    let R := (LeftTensor.action k S A M (LeftTensor k B A N Z) s).comp e
    have h : L = R := by
      apply BalancedTensor.ext
      intro y z
      let Lz : BalancedTensor.Tensor k A M N →+ target k S A B M N Z :=
        (L.comp ((LeftTensor.mk k S B (coefficient k S A B M N) Z).flip z)).toAddMonoidHom
      let Rz : BalancedTensor.Tensor k A M N →+ target k S A B M N Z :=
        (R.comp ((LeftTensor.mk k S B (coefficient k S A B M N) Z).flip z)).toAddMonoidHom
      have hz : Lz = Rz := by
        apply AddMonoidHom.ext
        intro y
        induction y using BalancedTensor.induction_on with
        | hz => exact Lz.map_zero.trans Rz.map_zero.symm
        | ha x y hx hy =>
          exact (Lz.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (Rz.map_add x y).symm)
        | ht m n => exact scalarEquiv_smul_mk k S A B M N Z s m n z
      exact congrArg (fun f => f y) hz
    exact congrArg (fun f => f x) h

end LittleFinitistic.BimoduleAssociativity

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleAssociativeTerms ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleComplexTensor
universe u
variable (k S A B N : Type u) [Field k] [Ring S] [Ring A] [Ring B]
  [Algebra k S] [Algebra k A] [Algebra k B]
variable [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
local instance : SMulCommClass Bᵐᵒᵖ A N := ⟨fun b a n => (smul_comm a b n).symm⟩
variable (Q : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} B) ℤ)

public abbrev middleBimoduleComplex := ((bimoduleTensorFunctor k S A Bᵐᵒᵖ N).mapHomologicalComplex (.up ℤ)).obj Q

/-- Associativity on actual cochain terms, retaining the outside S-action. -/
public def associativeTermEquiv (p q : ℤ) :
    term k S B (middleBimoduleComplex k S A B N Q) Z p q ≃ₗ[S]
      term k S A Q (middleLeftComplex k A B N Z) p q := by
  let eZ : LeftTensor k B A N (ComplexTensor.leftTerm k B Z q) ≃ₗ[A]
      ComplexTensor.leftTerm k A (middleLeftComplex k A B N Z) q := LinearEquiv.refl _ _
  exact (BimoduleAssociativity.equivalence k S A B (BimoduleCoefficients k S A (Q.X p)) N
    (ComplexTensor.leftTerm k B Z q)).trans
    (LeftTensor.congr (LinearEquiv.refl Aᵐᵒᵖ (BimoduleCoefficients k S A (Q.X p))) (fun _ _ => rfl) eZ)

/-- Associativity commutes with both actual cochain-term maps. -/
theorem associativeTermEquiv_map {p p' q q' : ℤ} (f : Q.X p ⟶ Q.X p') (g : Z.X q ⟶ Z.X q') :
    (associativeTermEquiv k S A B N Q Z p' q').toLinearMap.comp
      (map k S B (middleBimoduleComplex k S A B N Q) Z ((bimoduleTensorFunctor k S A Bᵐᵒᵖ N).map f) g) =
    (map k S A Q (middleLeftComplex k A B N Z) f ((middleLeftFunctor k A B N).map g)).comp
      (associativeTermEquiv k S A B N Q Z p q).toLinearMap := by
  let F := (associativeTermEquiv k S A B N Q Z p' q').toLinearMap.comp
    (map k S B (middleBimoduleComplex k S A B N Q) Z ((bimoduleTensorFunctor k S A Bᵐᵒᵖ N).map f) g)
  let G := (map k S A Q (middleLeftComplex k A B N Z) f ((middleLeftFunctor k A B N).map g)).comp
    (associativeTermEquiv k S A B N Q Z p q).toLinearMap
  apply LinearMap.restrictScalars_injective k
  apply BalancedTensor.ext
  intro x z
  let j := (LeftTensor.mk k S B
    (BimoduleCoefficients k S B ((middleBimoduleComplex k S A B N Q).X p))
    (ComplexTensor.leftTerm k B Z q)).flip z
  let L : BalancedTensor.Tensor k A (BimoduleCoefficients k S A (Q.X p)) N →+
      term k S A Q (middleLeftComplex k A B N Z) p' q' :=
    ((F.restrictScalars k).comp j).toAddMonoidHom
  let R : BalancedTensor.Tensor k A (BimoduleCoefficients k S A (Q.X p)) N →+
      term k S A Q (middleLeftComplex k A B N Z) p' q' :=
    ((G.restrictScalars k).comp j).toAddMonoidHom
  have h : L = R := by
    apply AddMonoidHom.ext
    intro x
    induction x using BalancedTensor.induction_on with
    | hz => exact L.map_zero.trans R.map_zero.symm
    | ht m n => rfl
    | ha x y hx hy =>
      exact (L.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (R.map_add x y).symm)
  exact congrArg (fun f => f x) h

end LittleFinitistic.BimoduleComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleTotalAssociativity ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleComplexTensor
universe u
variable (k S A B N : Type u) [Field k] [Ring S] [Ring A] [Ring B]
  [Algebra k S] [Algebra k A] [Algebra k B]
variable [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
local instance : SMulCommClass Bᵐᵒᵖ A N := ⟨fun b a n => (smul_comm a b n).symm⟩
variable (Q : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} B) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

public def associativeTotalEquiv (n : ℤ) :
    totalTerm k S B (middleBimoduleComplex k S A B N Q) Z p n ≃ₗ[S]
      totalTerm k S A Q (middleLeftComplex k A B N Z) p n :=
  LinearEquiv.piCongrRight (fun i => associativeTermEquiv k S A B N Q Z (p i) (n + -(p i)))

theorem associative_entry (n : ℤ) (i j : Fin l) :
    (associativeTermEquiv k S A B N Q Z (p j) ((n+1) + -(p j))).toLinearMap.comp
      (entry k S B (middleBimoduleComplex k S A B N Q) Z p n i j) =
    (entry k S A Q (middleLeftComplex k A B N Z) p n i j).comp
      (associativeTermEquiv k S A B N Q Z (p i) (n + -(p i))).toLinearMap := by
  unfold entry
  split_ifs with h
  · have he : n + -(p i) = (n+1) + -(p j) := by omega
    have hh := associativeTermEquiv_map k S A B N Q Z (Q.d (p i) (p j)) (eqToHom (congrArg Z.X he))
    have ht : (middleLeftFunctor k A B N).map (eqToHom (congrArg Z.X he)) =
        eqToHom (congrArg (middleLeftComplex k A B N Z).X he) := by
      generalize n + -(p i) = q at he ⊢
      generalize (n+1) + -(p j) = q' at he ⊢
      subst q'
      simp only [eqToHom_refl,CategoryTheory.Functor.map_id]
      rfl
    rw [ht] at hh
    exact hh
  · simp only [LinearMap.comp_zero,LinearMap.zero_comp]

theorem associative_vertical (n : ℤ) (i : Fin l) :
    (associativeTermEquiv k S A B N Q Z (p i) ((n+1) + -(p i))).toLinearMap.comp
      (map k S B (middleBimoduleComplex k S A B N Q) Z (𝟙 _)
        (Z.d (n + -(p i)) ((n+1) + -(p i)))) =
    (map k S A Q (middleLeftComplex k A B N Z) (𝟙 _)
      ((middleLeftComplex k A B N Z).d (n + -(p i)) ((n+1) + -(p i)))).comp
      (associativeTermEquiv k S A B N Q Z (p i) (n + -(p i))).toLinearMap := by
  have h := associativeTermEquiv_map k S A B N Q Z (𝟙 (Q.X (p i)))
    (Z.d (n + -(p i)) ((n+1) + -(p i)))
  rw [(bimoduleTensorFunctor k S A Bᵐᵒᵖ N).map_id] at h
  exact h

theorem associative_differential (n : ℤ)
    (z : totalTerm k S B (middleBimoduleComplex k S A B N Q) Z p n) :
    associativeTotalEquiv k S A B N Q Z p (n+1)
      (differential k S B (middleBimoduleComplex k S A B N Q) Z p n z) =
    differential k S A Q (middleLeftComplex k A B N Z) p n
      (associativeTotalEquiv k S A B N Q Z p n z) := by
  funext j
  simp only [associativeTotalEquiv,LinearEquiv.piCongrRight_apply,differential,
    LinearMap.pi_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearMap.sum_apply,map_add,map_sum]
  apply congrArg₂ (· + ·)
  · change associativeTermEquiv k S A B N Q Z (p j) ((n+1) + -(p j))
        ((((-(p j)).negOnePow : ℤ)) •
          (map k S B (middleBimoduleComplex k S A B N Q) Z (𝟙 _)
            (Z.d (n + -(p j)) ((n+1) + -(p j))) (z j))) =
      (((-(p j)).negOnePow : ℤ)) •
        (map k S A Q (middleLeftComplex k A B N Z) (𝟙 _)
          ((middleLeftComplex k A B N Z).d (n + -(p j)) ((n+1) + -(p j))))
          (associativeTermEquiv k S A B N Q Z (p j) (n + -(p j)) (z j))
    rw [map_zsmul]
    congr 1
    exact congrArg (fun f => f (z j)) (associative_vertical k S A B N Q Z p n j)
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun f => f (z i)) (associative_entry k S A B N Q Z p n i j)

/-- Full signed total associativity in S-modules, on every input complex Z. -/
public def totalAssociativityIso :
    total k S B (middleBimoduleComplex k S A B N Q) Z p hp ≅
      total k S A Q (middleLeftComplex k A B N Z) p hp :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (associativeTotalEquiv k S A B N Q Z p n).toModuleIso) (by
    intro n m h
    change n+1=m at h
    subst m
    have h₁ : (total k S B (middleBimoduleComplex k S A B N Q) Z p hp).d n (n+1) =
        ModuleCat.ofHom (differential k S B (middleBimoduleComplex k S A B N Q) Z p n) := CochainComplex.of_d
      (fun n => ModuleCat.of S (totalTerm k S B (middleBimoduleComplex k S A B N Q) Z p n))
      (fun n => ModuleCat.ofHom (differential k S B (middleBimoduleComplex k S A B N Q) Z p n)) n
    have h₂ : (total k S A Q (middleLeftComplex k A B N Z) p hp).d n (n+1) =
        ModuleCat.ofHom (differential k S A Q (middleLeftComplex k A B N Z) p n) := CochainComplex.of_d
      (fun n => ModuleCat.of S (totalTerm k S A Q (middleLeftComplex k A B N Z) p n))
      (fun n => ModuleCat.ofHom (differential k S A Q (middleLeftComplex k A B N Z) p n)) n
    rw [h₁,h₂]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (associative_differential k S A B N Q Z p n z).symm)
end LittleFinitistic.BimoduleComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleTotalCongruence ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleComplexTensor
universe u
variable (k S A : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable {Q Q' : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ}
variable (e : Q ≅ Q') (Z : CochainComplex (ModuleCat.{u} A) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

public def rightTotalEquiv (n : ℤ) : totalTerm k S A Q Z p n ≃ₗ[S] totalTerm k S A Q' Z p n :=
  LinearEquiv.piCongrRight (fun i => rightTermEquiv k S A e Z (p i) (n + -(p i)))

theorem right_entry (n : ℤ) (i j : Fin l) :
    (rightTermEquiv k S A e Z (p j) ((n+1) + -(p j))).toLinearMap.comp
      (entry k S A Q Z p n i j) =
    (entry k S A Q' Z p n i j).comp
      (rightTermEquiv k S A e Z (p i) (n + -(p i))).toLinearMap := by
  unfold entry
  split_ifs with h
  · exact rightTermEquiv_map k S A e Z _ _ _ _ (eqToHom (congrArg Z.X (show n + -(p i) = (n+1) + -(p j) by omega)))
  · simp only [LinearMap.comp_zero,LinearMap.zero_comp]

theorem right_differential (n : ℤ) (z : totalTerm k S A Q Z p n) :
    rightTotalEquiv k S A e Z p (n+1) (differential k S A Q Z p n z) =
    differential k S A Q' Z p n (rightTotalEquiv k S A e Z p n z) := by
  funext j
  simp only [rightTotalEquiv,LinearEquiv.piCongrRight_apply,differential,
    LinearMap.pi_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearMap.sum_apply,map_add,map_sum]
  apply congrArg₂ (· + ·)
  · change rightTermEquiv k S A e Z (p j) ((n+1) + -(p j))
        ((((-(p j)).negOnePow : ℤ)) • (map k S A Q Z (𝟙 _)
          (Z.d (n + -(p j)) ((n+1) + -(p j))) (z j))) =
      (((-(p j)).negOnePow : ℤ)) • (map k S A Q' Z (𝟙 _)
        (Z.d (n + -(p j)) ((n+1) + -(p j))))
        (rightTermEquiv k S A e Z (p j) (n + -(p j)) (z j))
    rw [map_zsmul]
    congr 1
    exact congrArg (fun f => f (z j)) (rightTermEquiv_map_id k S A e Z (p j) (n + -(p j)) ((n+1) + -(p j)) (Z.d (n + -(p j)) ((n+1) + -(p j))))
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun f => f (z i)) (right_entry k S A e Z p n i j)

/-- Tensor total preserves actual isomorphisms of genuine bimodule complexes and their outside action. -/
public def totalRightIso : total k S A Q Z p hp ≅ total k S A Q' Z p hp :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (rightTotalEquiv k S A e Z p n).toModuleIso) (by
    intro n m h
    change n+1=m at h
    subst m
    have h₁ : (total k S A Q Z p hp).d n (n+1) = ModuleCat.ofHom (differential k S A Q Z p n) :=
      CochainComplex.of_d (fun n => ModuleCat.of S (totalTerm k S A Q Z p n))
        (fun n => ModuleCat.ofHom (differential k S A Q Z p n)) n
    have h₂ : (total k S A Q' Z p hp).d n (n+1) = ModuleCat.ofHom (differential k S A Q' Z p n) :=
      CochainComplex.of_d (fun n => ModuleCat.of S (totalTerm k S A Q' Z p n))
        (fun n => ModuleCat.ofHom (differential k S A Q' Z p n)) n
    rw [h₁,h₂]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (right_differential k S A e Z p n z).symm)
end LittleFinitistic.BimoduleComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinarySourceBimoduleTotal ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)
variable (b : ℤ) (hb : a+(l:ℤ)=b)
variable (hP : ∀ n : ℤ, n < a ∨ b < n → IsZero (P.X n))
variable (Z : CochainComplex (ModuleCat.{u} B) ℤ)

/-- The source signed total comparison for every Z, with the actual outside B-action retained. -/
public def sourceBimoduleTotalComparison :
    BimoduleComplexTensor.total k B (B ⊗[k] ChainAlgebra k l)
      (TensorResolution.integerBimoduleComplex k B l)
      (middleLeftComplex k (B ⊗[k] ChainAlgebra k l) B (BimoduleO P a l) Z)
      (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l) ≅
    BimoduleComplexTensor.total k B B (P⟦b⟧) Z
      (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l) :=
  (BimoduleComplexTensor.totalAssociativityIso k B (B ⊗[k] ChainAlgebra k l) B (BimoduleO P a l)
    (TensorResolution.integerBimoduleComplex k B l) Z
    (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l)).symm ≪≫
  BimoduleComplexTensor.totalRightIso k B B (genuineSourceShiftComparison P a l b hb hP) Z
    (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l)
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryXBlockComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.XResolution
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)

/-- The first actual tensor application is exactly ordinary O tensor Z on the second block. -/
public def firstBlockComparison (Z : CochainComplex (ModuleCat.{u} B) ℤ) :
    (tensorFunctor P a l).obj (BlockModule.firstComplex B (B ⊗[k] ChainAlgebra k l) Z) ≅
    BlockModule.secondComplex B (B ⊗[k] ChainAlgebra k l)
      (middleLeftComplex k (B ⊗[k] ChainAlgebra k l) B (BimoduleO P a l) Z) :=
  BlockTensor.firstTotalIso k B (B ⊗[k] ChainAlgebra k l) (ordinaryOComplex P a l)
    (TensorResolution.integerBimoduleComplex k B l) Z
    (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l) ≪≫
  ((ProductModules.secondInflation B (B ⊗[k] ChainAlgebra k l)).mapHomologicalComplex (.up ℤ)).mapIso
    (SingleBimoduleTensor.totalIso k (B ⊗[k] ChainAlgebra k l) B (BimoduleO P a l) Z
      (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l) (Fin.last l)
      (by simp [TensorResolution.finiteDegrees]))

/-- The second actual tensor application selects Q_T and retains first-block support. -/
public def secondBlockComparison (Y : CochainComplex (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)) ℤ) :
    (tensorFunctor P a l).obj (BlockModule.secondComplex B (B ⊗[k] ChainAlgebra k l) Y) ≅
    BlockModule.firstComplex B (B ⊗[k] ChainAlgebra k l)
      (BimoduleComplexTensor.total k B (B ⊗[k] ChainAlgebra k l) (TensorResolution.integerBimoduleComplex k B l) Y
        (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l)) :=
  BlockTensor.secondTotalIso k B (B ⊗[k] ChainAlgebra k l) (ordinaryOComplex P a l)
    (TensorResolution.integerBimoduleComplex k B l) Y
    (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l)

/-- The complete actual chain-level square calculation, with the source support and outside action. -/
public def squareComparison (b : ℤ) (hb : a+(l:ℤ)=b)
    (hP : ∀ n : ℤ, n < a ∨ b < n → IsZero (P.X n))
    (Z : CochainComplex (ModuleCat.{u} B) ℤ) :
    (tensorFunctor P a l).obj ((tensorFunctor P a l).obj (BlockModule.firstComplex B (B ⊗[k] ChainAlgebra k l) Z)) ≅
    BlockModule.firstComplex B (B ⊗[k] ChainAlgebra k l)
      (BimoduleComplexTensor.total k B B (P⟦b⟧) Z
        (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l)) :=
  (tensorFunctor P a l).mapIso (firstBlockComparison P a l Z) ≪≫
  secondBlockComparison P a l (middleLeftComplex k (B ⊗[k] ChainAlgebra k l) B (BimoduleO P a l) Z) ≪≫
  ((ProductModules.firstInflation B (B ⊗[k] ChainAlgebra k l)).mapHomologicalComplex (.up ℤ)).mapIso
    (sourceBimoduleTotalComparison P a l b hb hP Z)
end LittleFinitistic.OrdinarySimulation.XResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryDerivedSquareComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.XResolution
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)
variable (b : ℤ) (hb : a+(l:ℤ)=b)
variable (hP : ∀ n : ℤ, n < a ∨ b < n → IsZero (P.X n))
variable [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (AlgebraD k l B))]

/-- The actual native derived square comparison on every complex Z, with first-block support.
Both tensor functors are the localization lifts of their verified bounded projective models. -/
public def derivedSquareComparison (Z : CochainComplex (ModuleCat.{u} B) ℤ) :
    (derivedTensor P a l).obj ((derivedTensor P a l).obj
      ((BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj (DerivedCategory.Q.obj Z))) ≅
    (BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj
      ((shiftedDerivedTensor P b l).obj (DerivedCategory.Q.obj Z)) :=
  (derivedTensor P a l).mapIso ((derivedTensor P a l).mapIso
    ((BlockModule.derivedFirstComparison B (B ⊗[k] ChainAlgebra k l)).app Z)) ≪≫
  (derivedTensor P a l).mapIso ((derivedTensorComparison P a l).app
    (BlockModule.firstComplex B (B ⊗[k] ChainAlgebra k l) Z)) ≪≫
  (derivedTensorComparison P a l).app
    ((tensorFunctor P a l).obj (BlockModule.firstComplex B (B ⊗[k] ChainAlgebra k l) Z)) ≪≫
  DerivedCategory.Q.mapIso (squareComparison P a l b hb hP Z) ≪≫
  ((BlockModule.derivedFirstComparison B (B ⊗[k] ChainAlgebra k l)).app
    (BimoduleComplexTensor.total k B B (P⟦b⟧) Z
      (TensorResolution.finiteDegrees l) (TensorResolution.finiteDegrees_strictMono l))).symm ≪≫
  (BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).mapIso
    ((shiftedDerivedTensorComparison P b l).app Z).symm
end LittleFinitistic.OrdinarySimulation.XResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinarySourceDerivedComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)
variable (b : ℤ) (hb : a+(l:ℤ)=b)
variable (hP : ∀ n : ℤ, n < a ∨ b < n → IsZero (P.X n))

section Bimodule
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (Enveloping k B))]

/-- The source's resolved T tensor O comparison in the native derived category of genuine B-bimodules.
Its left operand includes the actual bounded right-BC-projective resolution and augmentation to T. -/
public def resolvedBimoduleComparison :
    (TensorResolution.resolutionModel k B l).tensorOrdinary B (BimoduleO P a l) ≅
      DerivedCategory.Q.obj (P⟦b⟧) :=
  DerivedCategory.Q.mapIso (genuineSourceShiftComparison P a l b hb hP)
end Bimodule

variable [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (AlgebraD k l B))]

/-- The source's native derived square with both tensor functors tied to their certified full-support models. -/
public def resolvedSquareComparison (Z : CochainComplex (ModuleCat.{u} B) ℤ) :
    (XResolution.resolutionModel P a l).toFiniteProjectiveBimoduleComplex.derivedTensor.obj
      ((XResolution.resolutionModel P a l).toFiniteProjectiveBimoduleComplex.derivedTensor.obj
        ((BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj (DerivedCategory.Q.obj Z))) ≅
    (BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj
      ((shiftedResolutionModel P a l b hb hP).derivedTensor.obj (DerivedCategory.Q.obj Z)) :=
  XResolution.derivedSquareComparison P a l b hb hP Z
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryDerivedIterates ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.XResolution
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)
variable (b : ℤ) (hb : a+(l:ℤ)=b)
variable (hP : ∀ n : ℤ, n < a ∨ b < n → Limits.IsZero (P.X n))
variable [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (AlgebraD k l B))]

/-- The actual ordinary square on every native derived object, using essential surjectivity of Q. -/
public def derivedSquareObject (Y : DerivedCategory (ModuleCat.{u} B)) :
    (derivedTensor P a l).obj ((derivedTensor P a l).obj
      ((BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj Y)) ≅
    (BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj
      ((shiftedDerivedTensor P b l).obj Y) :=
  let e := DerivedCategory.Q.objObjPreimageIso Y
  (derivedTensor P a l).mapIso ((derivedTensor P a l).mapIso
    ((BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).mapIso e.symm)) ≪≫
  derivedSquareComparison P a l b hb hP (DerivedCategory.Q.objPreimage Y) ≪≫
  (BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).mapIso
    ((shiftedDerivedTensor P b l).mapIso e)

/-- Every even iterate is the first-block inflation of the corresponding actual P[b] tensor iterate. -/
public def derivedEvenIterate (n : ℕ) (Y : DerivedCategory (ModuleCat.{u} B)) :
    ((derivedTensor P a l).obj)^[2*n]
      ((BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj Y) ≅
    (BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj
      (((shiftedDerivedTensor P b l).obj)^[n] Y) := by
  induction n with
  | zero => exact Iso.refl _
  | succ n ih =>
    have hn : 2*(n+1) = (2*n+1)+1 := by omega
    rw [hn,Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (derivedTensor P a l).mapIso ((derivedTensor P a l).mapIso ih) ≪≫
      derivedSquareObject P a l b hb hP (((shiftedDerivedTensor P b l).obj)^[n] Y)
end LittleFinitistic.OrdinarySimulation.XResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.BoundedHomotopy ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits ZeroObject Pretriangulated
namespace LittleFinitistic.BoundedHomotopy

variable (C : Type*) [Category* C] [Preadditive C]

/-- Strict boundedness of the underlying complex, at both ends. -/
public def boundedComplex : ObjectProperty (CochainComplex C ℤ) :=
  fun X => ∃ a b : ℤ, X.IsStrictlyGE a ∧ X.IsStrictlyLE b

/-- The actual category of bounded cochain complexes, with chain maps. -/
public abbrev Complex := (boundedComplex C).FullSubcategory

/-- Bounded representatives, with homotopy classes of chain maps. -/
public def bounded : ObjectProperty (HomotopyCategory C (.up ℤ)) :=
  (boundedComplex C).strictMap (HomotopyCategory.quotient _ _)

@[simp] theorem bounded_quotient_obj_iff (X : CochainComplex C ℤ) :
    bounded C ((HomotopyCategory.quotient _ _).obj X) ↔ boundedComplex C X := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  simp only [bounded, ObjectProperty.strictMap_iff]
  rintro ⟨Y, h, he⟩
  obtain rfl : Y = X := congr_arg CategoryTheory.Quotient.as he
  exact h

public instance [HasZeroObject C] : (bounded C).ContainsZero where
  exists_zero := ⟨(HomotopyCategory.quotient _ _).obj 0,
    Functor.map_isZero _ (isZero_zero _), by
      rw [bounded_quotient_obj_iff]
      exact ⟨0, 0, inferInstance, inferInstance⟩⟩

public instance : (bounded C).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift := by
        intro X hX
        obtain ⟨X : CochainComplex _ _, rfl⟩ := X.quotient_obj_surjective
        rw [bounded_quotient_obj_iff] at hX
        obtain ⟨a, b, ha, hb⟩ := hX
        rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj,
          bounded_quotient_obj_iff]
        exact ⟨a-n, b-n, X.isStrictlyGE_shift a n (a-n) (by omega),
          X.isStrictlyLE_shift b n (b-n) (by omega)⟩ }

variable {C}
theorem bounded_mappingCone [HasBinaryBiproducts C]
    {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    (hX : boundedComplex C X) (hY : boundedComplex C Y) :
    boundedComplex C (CochainComplex.mappingCone f) := by
  obtain ⟨a,b,ha,hb⟩ := hX
  obtain ⟨c,d,hc,hd⟩ := hY
  refine ⟨min (a-1) c, max b d, CochainComplex.isStrictlyGE_mappingCone f a c _
    (by omega) (by omega), ?_⟩
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨X.isZero_of_isStrictlyLE b _ (by omega),
    Y.isZero_of_isStrictlyLE d _ (by omega)⟩

variable (C)
public instance [HasZeroObject C] [HasBinaryBiproducts C] :
    (bounded C).IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    have h₁' : boundedComplex C T.obj₁.as := (bounded_quotient_obj_iff _ _).mp h₁
    have h₂' : boundedComplex C T.obj₂.as := (bounded_quotient_obj_iff _ _).mp h₂
    obtain ⟨f : T.obj₁.as ⟶ T.obj₂.as, hf⟩ :=
      (HomotopyCategory.quotient _ _).map_surjective T.mor₁
    refine ⟨_, ?_, ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T _ hT
      (HomotopyCategory.mappingCone_triangleh_distinguished f)
      (Iso.refl _) (Iso.refl _) ?_)⟩⟩
    · exact (bounded_quotient_obj_iff _ _).mpr (bounded_mappingCone f h₁' h₂')
    · exact (Category.comp_id _).trans (hf.symm.trans (Category.id_comp _).symm)

public instance [HasZeroObject C] [HasBinaryBiproducts C] : (bounded C).IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

/-- The homotopy category Kᵇ(C); boundedness is part of each object. -/
public abbrev K := (bounded C).FullSubcategory

/-- Pass from bounded chain maps to their homotopy classes. -/
public def quotient : Complex C ⥤ K C :=
  ObjectProperty.lift _ ((boundedComplex C).ι ⋙ HomotopyCategory.quotient _ _)
    (fun X => (bounded_quotient_obj_iff _ _).mpr X.property)

public instance [HasZeroObject C] [HasBinaryBiproducts C] : IsTriangulated (K C) := inferInstance

end LittleFinitistic.BoundedHomotopy

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.BoundedRepresentatives ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BoundedHomotopy
variable (C : Type*) [Category* C] [Preadditive C]

/-- An actual bounded representative of each homotopy-category object. -/
public def representative (X : K C) : Complex C :=
  ⟨X.obj.as, (bounded_quotient_obj_iff _ _).mp X.property⟩

@[simp] theorem quotient_representative (X : K C) :
    (quotient C).obj (representative C X) = X := by
  cases X
  rfl

variable {C}
/-- A bounded chain-map representative of a homotopy-category morphism. -/
public def representativeMap {X Y : K C} (f : X ⟶ Y) :
    representative C X ⟶ representative C Y :=
  ObjectProperty.homMk ((HomotopyCategory.quotient C (.up ℤ)).preimage f.hom)

@[simp] theorem quotient_representativeMap {X Y : K C} (f : X ⟶ Y) :
    (HomotopyCategory.quotient C (.up ℤ)).map (representativeMap f).hom = f.hom :=
  (HomotopyCategory.quotient C (.up ℤ)).map_preimage _

/-- Zero in K means a genuine right-linear null-homotopy of the chain representative. -/
public def nullHomotopy {X Y : Complex C} (f : X ⟶ Y) (hf : (quotient C).map f = 0) :
    Homotopy f.hom 0 :=
  HomotopyCategory.homotopyOfEq _ _ (by
    have h := congrArg (fun g : (quotient C).obj X ⟶ (quotient C).obj Y =>
      (bounded C).ι.map g) hf
    rw [Functor.map_zero] at h
    exact h)

end LittleFinitistic.BoundedHomotopy

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.ProjectiveComplexes ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
namespace LittleFinitistic.ProjectiveComplexes
universe u
variable (B : Type u) [Ring B]

/-- Right B-modules are left modules over the opposite ring. -/
public abbrev RightModule := ModuleCat.{u} Bᵐᵒᵖ

public def finiteProjective : ObjectProperty (RightModule B) :=
  fun M => Module.Finite Bᵐᵒᵖ M ∧ Module.Projective Bᵐᵒᵖ M

public instance : (finiteProjective B).IsClosedUnderIsomorphisms where
  of_iso e h := by
    let := h.1
    let := h.2
    exact ⟨Module.Finite.equiv e.toLinearEquiv,
      Module.Projective.of_equiv e.toLinearEquiv⟩

public instance : (finiteProjective B).ContainsZero where
  exists_zero := ⟨ModuleCat.of Bᵐᵒᵖ PUnit, ModuleCat.isZero_of_subsingleton _,
    by constructor <;> infer_instance⟩

public instance : (finiteProjective B).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    let M := p.diag.obj (.mk .left)
    let N := p.diag.obj (.mk .right)
    have hM := p.prop_diag_obj (.mk .left)
    have hN := p.prop_diag_obj (.mk .right)
    let := hM.1
    let := hM.2
    let := hN.1
    let := hN.2
    have hp : finiteProjective B (ModuleCat.of Bᵐᵒᵖ (M × N)) :=
      ⟨inferInstance, inferInstance⟩
    apply (finiteProjective B).prop_of_iso _ hp
    exact IsLimit.conePointUniqueUpToIso (ModuleCat.binaryProductLimitCone M N).isLimit
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)

public instance : (finiteProjective B).IsClosedUnderFiniteProducts := .mk'

/-- The additive category of finitely generated projective right B-modules. -/
public abbrev Proj := (finiteProjective B).FullSubcategory

public instance : HasBinaryBiproducts (Proj B) := .of_hasBinaryProducts

/-- The actual category of bounded complexes of finitely generated projectives. -/
public abbrev Complex := BoundedHomotopy.Complex (Proj B)

/-- Section 3's K = Kᵇ(proj-B), with homotopy classes of chain maps. -/
public abbrev K := BoundedHomotopy.K (Proj B)

example : HasBinaryBiproducts (Proj B) := inferInstance
example : IsTriangulated (K B) := inferInstance

/-- The passage from bounded projective complexes to their homotopy category. -/
public abbrev quotient : Complex B ⥤ K B := BoundedHomotopy.quotient (Proj B)

end LittleFinitistic.ProjectiveComplexes

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexProjectives ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
namespace LittleFinitistic.VertexProjectives
universe u
variable {B : Type u} [Ring B]

/-- eB, represented in the opposite regular module to encode right linearity. -/
public def ideal (e : B) : Submodule Bᵐᵒᵖ Bᵐᵒᵖ :=
  (LinearMap.mulRight Bᵐᵒᵖ (MulOpposite.op e)).range

theorem fixed (e : B) (he : e * e = e) (x : ideal e) :
    x.val * MulOpposite.op e = x.val := by
  obtain ⟨y,hy⟩ := x.property
  change y * MulOpposite.op e = x.val at hy
  rw [← hy, mul_assoc, ← MulOpposite.op_mul, he]

public instance finite (e : B) : Module.Finite Bᵐᵒᵖ (ideal e) :=
  inferInstanceAs (Module.Finite Bᵐᵒᵖ (LinearMap.mulRight Bᵐᵒᵖ (MulOpposite.op e)).range)

theorem projective (e : B) (he : e * e = e) : Module.Projective Bᵐᵒᵖ (ideal e) := by
  apply Module.Projective.of_split (ideal e).subtype
    (LinearMap.mulRight Bᵐᵒᵖ (MulOpposite.op e)).rangeRestrict
  ext x
  exact fixed e he x

/-- The actual finitely generated projective right module eB. -/
public def object (e : B) (he : e * e = e) : ProjectiveComplexes.Proj B :=
  ⟨ModuleCat.of Bᵐᵒᵖ (ideal e), finite e, projective e he⟩

/-- Left multiplication by an arrow a with target idempotent e'. -/
public def arrow {e e' : B} (he : e * e = e) (he' : e' * e' = e')
    (a : B) (ha : e' * a = a) : object e he ⟶ object e' he' :=
  ObjectProperty.homMk (ModuleCat.ofHom
    (((LinearMap.mulRight Bᵐᵒᵖ (MulOpposite.op a)).comp (ideal e).subtype).codRestrict
      (ideal e') (fun x => ⟨x.val * MulOpposite.op a, by
        change (x.val * MulOpposite.op a) * MulOpposite.op e' = x.val * MulOpposite.op a
        rw [mul_assoc, ← MulOpposite.op_mul, ha]⟩)))

@[simp] theorem arrow_apply {e e' : B} (he : e * e = e) (he' : e' * e' = e')
    (a : B) (ha : e' * a = a) (x : ideal e) :
    ((arrow he he' a ha).hom.hom x).val = x.val * MulOpposite.op a := rfl

theorem arrow_comp {e₀ e₁ e₂ : B}
    (h₀ : e₀*e₀=e₀) (h₁ : e₁*e₁=e₁) (h₂ : e₂*e₂=e₂)
    (a b : B) (ha : e₁*a=a) (hb : e₂*b=b) :
    arrow h₀ h₁ a ha ≫ arrow h₁ h₂ b hb =
      arrow h₀ h₂ (b*a) (by rw [← mul_assoc, hb]) := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (x.val * MulOpposite.op a) * MulOpposite.op b = x.val * MulOpposite.op (b*a)
  simp only [MulOpposite.op_mul, mul_assoc]

end LittleFinitistic.VertexProjectives

end

end OAI
end

namespace OAI.Finitistic
noncomputable section
open scoped TensorProduct
open CategoryTheory
public def _milestoneProp_3 : Prop := ∀ (B : Type) [Ring B] [Algebra ℂ B] (P : CochainComplex (ModuleCat.{0} (OAI.LittleFinitistic.OrdinarySimulation.Enveloping ℂ B)) ℤ) (a : ℤ) (l n : ℕ) (hn : n ≤ l) (m : OAI.LittleFinitistic.OrdinarySimulation.TensorResolution.term ℂ B l n) (v : OAI.LittleFinitistic.OrdinarySimulation.BimoduleO P a l), OAI.LittleFinitistic.OrdinarySimulation.FullTensorTerm.supportedEquiv P a l n hn (OAI.LittleFinitistic.TwoSidedTensor.mk ℂ (TensorProduct ℂ B (OAI.LittleFinitistic.OrdinarySimulation.ChainAlgebra ℂ l)) B Bᵐᵒᵖ (OAI.LittleFinitistic.OrdinarySimulation.TensorResolution.term ℂ B l n) (OAI.LittleFinitistic.OrdinarySimulation.BimoduleO P a l) m v) = (m.val • v : OAI.LittleFinitistic.OrdinarySimulation.BimoduleO P a l) ⟨n, by omega⟩
end
end OAI.Finitistic

namespace OMA.R_mo_438166_R2_H2_R1_H2_R1
def H1 : Prop := OAI.Finitistic._milestoneProp_3
def H2 : Prop := OAI.Finitistic._milestoneProp_1 → OAI.Finitistic._milestoneProp_2 → OAI.Finitistic._milestoneProp_3 → ∃ (K : Type) (_ : CommRing K) (A : Type) (_ : Ring A) (_ : Algebra K A), IsNoetherianRing K ∧ ringKrullDim K < ⊤ ∧ Module.Finite K A ∧ OMA.S_mo_438166.littleFinitisticDimension A = ⊤
theorem main : H1 → H2 → OMA.R_mo_438166_R2_H2_R1.H2 :=
  fun hk h hm1 hm2 => h hm1 hm2 hk
end OMA.R_mo_438166_R2_H2_R1_H2_R1
