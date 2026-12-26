import OMAStatements.S_mo_438166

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

open scoped TensorProduct in
theorem _oai_tp_inductionOn {R M N : Type*}
    [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {motive : M ⊗[R] N → Prop} (t : M ⊗[R] N)
    (tmul : ∀ m n, motive (m ⊗ₜ[R] n))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive t :=
  TensorProduct.induction_on t (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add


-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryChainAlgebra ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable (k : Type u) [Field k] (l : ℕ)

/-- The radical-square-zero chain algebra, in vertex and arrow coordinates.
Arrow i goes from i to i+1, with the manuscript's right-projective convention. -/
public def ChainAlgebra := (Fin (l+1) → k) × (Fin l → k)
namespace ChainAlgebra
public instance : AddCommGroup (ChainAlgebra k l) :=
  inferInstanceAs (AddCommGroup ((Fin (l+1) → k) × (Fin l → k)))
public instance : Module k (ChainAlgebra k l) :=
  inferInstanceAs (Module k ((Fin (l+1) → k) × (Fin l → k)))
public instance : FiniteDimensional k (ChainAlgebra k l) :=
  inferInstanceAs (FiniteDimensional k ((Fin (l+1) → k) × (Fin l → k)))

@[simp] theorem zero_eq : (0 : ChainAlgebra k l) = (0,0) := rfl
@[simp] theorem add_eq (x y : ChainAlgebra k l) : x+y = (x.1+y.1,x.2+y.2) := rfl
@[simp] theorem smul_eq (c : k) (x : ChainAlgebra k l) : c • x = (c • x.1,c • x.2) := rfl

public def diagonal (x : ChainAlgebra k l) := x.1
public def radical (x : ChainAlgebra k l) := x.2

public def mul (x y : ChainAlgebra k l) : ChainAlgebra k l :=
  (fun i => x.1 i * y.1 i,
   fun i => x.1 i.succ * y.2 i + x.2 i * y.1 i.castSucc)
public def unit : ChainAlgebra k l := (fun _ => 1, fun _ => 0)

public instance : Ring (ChainAlgebra k l) where
  __ := (inferInstance : AddCommGroup (ChainAlgebra k l))
  mul := mul k l
  one := unit k l
  mul_assoc x y z := by
    change mul k l (mul k l x y) z = mul k l x (mul k l y z)
    apply Prod.ext <;> funext i <;> simp only [mul] <;> ring
  one_mul x := by
    change mul k l (unit k l) x = x
    apply Prod.ext <;> funext i <;> simp [mul, unit]
  mul_one x := by
    change mul k l x (unit k l) = x
    apply Prod.ext <;> funext i <;> simp [mul, unit]
  left_distrib x y z := by
    change mul k l x (y+z) = mul k l x y + mul k l x z
    rw [add_eq k l (mul k l x y) (mul k l x z), add_eq k l y z]
    apply Prod.ext <;> funext i <;> simp only [mul, Pi.add_apply] <;> ring
  right_distrib x y z := by
    change mul k l (x+y) z = mul k l x z + mul k l y z
    rw [add_eq k l (mul k l x z) (mul k l y z), add_eq k l x y]
    apply Prod.ext <;> funext i <;> simp only [mul, Pi.add_apply] <;> ring
  zero_mul x := by
    change mul k l 0 x = 0
    apply Prod.ext <;> funext i <;> simp [mul, zero_eq]
  mul_zero x := by
    change mul k l x 0 = 0
    apply Prod.ext <;> funext i <;> simp [mul, zero_eq]

public instance : Algebra k (ChainAlgebra k l) where
  algebraMap :=
    { toFun := fun c => (fun _ => c, fun _ => 0)
      map_one' := rfl
      map_mul' := by
        intro x y
        change ( ((fun _ => x*y), (0 : Fin l → k)) : ChainAlgebra k l) = mul k l (fun _ => x, 0) (fun _ => y, 0)
        apply Prod.ext <;> funext i <;> simp [mul]
      map_zero' := rfl
      map_add' := by
        intro x y
        change ((fun _ => x+y), (0 : Fin l → k)) = ((fun _ => x)+(fun _ => y), (0 : Fin l → k)+(0 : Fin l → k))
        apply Prod.ext <;> funext i <;> simp }
  commutes' c x := by
    apply Prod.ext <;> funext i
    · exact mul_comm c (x.1 i)
    · change c * x.2 i + 0 * x.1 i.castSucc = x.1 i.succ * 0 + x.2 i * c
      ring
  smul_def' c x := by
    apply Prod.ext <;> funext i
    · rfl
    · change c * x.2 i = c * x.2 i + 0 * x.1 i.castSucc
      ring

@[simp] theorem mul_diagonal (x y : ChainAlgebra k l) (i : Fin (l+1)) :
    (x*y).1 i = x.1 i * y.1 i := rfl
@[simp] theorem mul_radical (x y : ChainAlgebra k l) (i : Fin l) :
    (x*y).2 i = x.1 i.succ * y.2 i + x.2 i * y.1 i.castSucc := rfl

public def vertex (i : Fin (l+1)) : ChainAlgebra k l := (Pi.single i 1, 0)
public def arrow (i : Fin l) : ChainAlgebra k l := (0, Pi.single i 1)

@[simp] theorem vertex_idempotent (i : Fin (l+1)) :
    vertex k l i * vertex k l i = vertex k l i := by
  apply Prod.ext <;> funext j
  · change ((Pi.single i 1 : _ → k) j) * ((Pi.single i 1 : _ → k) j) = (Pi.single i 1 : _ → k) j
    by_cases h : j = i <;> simp [h]
  · change (mul k l (vertex k l i) (vertex k l i)).2 j = 0
    simp [mul, vertex]

@[simp] theorem arrow_mul_arrow (i j : Fin l) :
    arrow k l i * arrow k l j = 0 := by
  change mul k l (arrow k l i) (arrow k l j) = 0
  apply Prod.ext <;> funext a <;> simp [mul, arrow, zero_eq]

@[simp] theorem vertex_target_arrow (i : Fin l) :
    vertex k l i.succ * arrow k l i = arrow k l i := by
  apply Prod.ext <;> funext j
  · change (Pi.single i.succ 1 : Fin (l+1) → k) j * 0 = 0
    simp
  · change (Pi.single i.succ 1 : _ → k) j.succ * (Pi.single i 1 : _ → k) j + 0 * 0 = (Pi.single i 1 : _ → k) j
    by_cases h : j = i <;> simp [h, Fin.succ_inj]

@[simp] theorem arrow_vertex_source (i : Fin l) :
    arrow k l i * vertex k l i.castSucc = arrow k l i := by
  apply Prod.ext <;> funext j
  · change (0:k) * (Pi.single i.castSucc 1 : Fin (l+1) → k) j = 0
    simp
  · change 0 * 0 + (Pi.single i 1 : _ → k) j * (Pi.single i.castSucc 1 : _ → k) j.castSucc = (Pi.single i 1 : _ → k) j
    by_cases h : j = i <;> simp [h, Fin.castSucc_inj]

/-- The terminal simple right module is the character at vertex l. -/
public def terminalCharacter : ChainAlgebra k l →ₐ[k] k where
  toFun x := x.1 (Fin.last l)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
end ChainAlgebra

variable (B : Type u) [Ring B] [Algebra k B]
/-- The actual ordinary algebra D of Section 5. -/
public abbrev AlgebraD := B × (B ⊗[k] ChainAlgebra k l)
public instance finiteDimensionalD [FiniteDimensional k B] :
    FiniteDimensional k (AlgebraD k l B) := inferInstance
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryComplexAction ===
section
namespace OAI
noncomputable section
open scoped BigOperators
namespace LittleFinitistic.OrdinarySimulation
universe u v
variable {k : Type u} [Field k] {l : ℕ}
namespace ChainAlgebra
/-- The coefficient of the unique possible arrow from j to i. -/
public def coefficient (x : ChainAlgebra k l) (i j : Fin (l+1)) : k :=
  if h : j.val < l then if i.val = j.val+1 then x.2 ⟨j.val,h⟩ else 0 else 0

@[simp] theorem coefficient_mul (x y : ChainAlgebra k l) (i j : Fin (l+1)) :
    coefficient (x*y) i j = x.1 i * coefficient y i j + coefficient x i j * y.1 j := by
  unfold coefficient
  split
  next h =>
    split
    next hij =>
      have hi : i = (⟨j.val,h⟩ : Fin l).succ := Fin.ext hij
      have hj : j = (⟨j.val,h⟩ : Fin l).castSucc := rfl
      rw [mul_radical, hi]
      rfl
    next h => simp
  next h => simp

@[simp] theorem coefficient_one (i j : Fin (l+1)) :
    coefficient (1 : ChainAlgebra k l) i j = 0 := by
  unfold coefficient
  have hz (j : Fin l) : (1 : ChainAlgebra k l).2 j = 0 := rfl
  split <;> simp [hz]

@[simp] theorem coefficient_zero (i j : Fin (l+1)) :
    coefficient (0 : ChainAlgebra k l) i j = 0 := by
  unfold coefficient
  split <;> simp

@[simp] theorem coefficient_add (x y : ChainAlgebra k l) (i j : Fin (l+1)) :
    coefficient (x+y) i j = coefficient x i j + coefficient y i j := by
  unfold coefficient
  split <;> simp
  split <;> simp

@[simp] theorem coefficient_vertex (h i j : Fin (l+1)) :
    coefficient (vertex k l h) i j = 0 := by
  unfold coefficient
  split <;> simp [vertex]

@[simp] theorem coefficient_arrow (h : Fin l) (i j : Fin (l+1)) :
    coefficient (arrow k l h) i j = if i = h.succ ∧ j = h.castSucc then 1 else 0 := by
  classical
  simp only [coefficient, arrow, Pi.single_apply, Fin.ext_iff,
    Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> simp_all

end ChainAlgebra

/-- Actual finite direct sum of terms; the finite product is canonically that sum. -/
public abbrev OrdinaryTerms (V : Fin (l+1) → Type v) := ∀ i, V i

namespace OrdinaryTerms
variable (V : Fin (l+1) → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable (d : ∀ i j, V i →ₗ[k] V j)

/-- Coordinate action induced by the genuine differential, not an assumed representation. -/
public def action (x : ChainAlgebra k l) (v : OrdinaryTerms V) (i : Fin (l+1)) : V i :=
  x.1 i • v i + ∑ j, ChainAlgebra.coefficient x i j • d j i (v j)

theorem action_add (x : ChainAlgebra k l) (v w : OrdinaryTerms V) :
    action V d x (v+w) = action V d x v + action V d x w := by
  funext i
  simp only [action, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  abel

theorem action_smul (x : ChainAlgebra k l) (c : k) (v : OrdinaryTerms V) :
    action V d x (c • v) = c • action V d x v := by
  funext i
  simp only [action, Pi.smul_apply, map_smul, smul_add, Finset.smul_sum]
  congr 1
  · exact smul_comm _ _ _
  · apply Finset.sum_congr rfl; intro j _; exact smul_comm _ _ _

/-- The complex equation d²=0 implies associativity of the ordinary action. -/
theorem action_mul (dd : ∀ i j h, (d j h).comp (d i j) = 0)
    (x y : ChainAlgebra k l) (v : OrdinaryTerms V) :
    action V d (x*y) v = action V d x (action V d y v) := by
  have hz (i j h) (w : V i) : d j h (d i j w) = 0 := by
    have := LinearMap.congr_fun (dd i j h) w
    simpa using this
  funext i
  simp only [action, ChainAlgebra.mul_diagonal, ChainAlgebra.coefficient_mul,
    map_add, map_smul, map_sum, hz, smul_zero, Finset.sum_const_zero, add_zero,
    smul_add, Finset.smul_sum, add_smul, Finset.sum_add_distrib, smul_smul]
  simp only [mul_comm]
  abel

public def actionLinear (x : ChainAlgebra k l) : OrdinaryTerms V →ₗ[k] OrdinaryTerms V where
  toFun := action V d x
  map_add' := action_add V d x
  map_smul' := action_smul V d x

/-- Each ordinary vertex projects onto the corresponding genuine term. -/
theorem action_vertex (h : Fin (l+1)) (v : OrdinaryTerms V) :
    action V d (ChainAlgebra.vertex k l h) v = Pi.single h (v h) := by
  classical
  funext i
  simp only [action, ChainAlgebra.coefficient_vertex, zero_smul,
    Finset.sum_const_zero, add_zero]
  change (Pi.single h 1 : Fin (l+1) → k) i • v i = Pi.single h (v h) i
  by_cases hi : i = h
  · subst i; simp
  · simp [hi]

/-- Each ordinary arrow acts by the actual differential on its source term. -/
theorem action_arrow (h : Fin l) (v : OrdinaryTerms V) :
    action V d (ChainAlgebra.arrow k l h) v =
      Pi.single h.succ (d h.castSucc h.succ (v h.castSucc)) := by
  classical
  funext i
  have hz : (ChainAlgebra.arrow k l h).1 i = 0 := rfl
  simp only [action, hz, zero_smul, zero_add, ChainAlgebra.coefficient_arrow]
  by_cases hi : i = h.succ
  · subst i; simp
  · simp [hi]

theorem action_one (v : OrdinaryTerms V) : action V d 1 v = v := by
  funext i
  have ho : (1 : ChainAlgebra k l).1 i = 1 := rfl
  simp [action, ho]

theorem action_zero (v : OrdinaryTerms V) : action V d 0 v = 0 := by
  funext i
  simp only [action, ChainAlgebra.coefficient_zero, zero_smul, Finset.sum_const_zero, add_zero]
  simp [ChainAlgebra.zero_eq]

theorem add_action (x y : ChainAlgebra k l) (v : OrdinaryTerms V) :
    action V d (x+y) v = action V d x v + action V d y v := by
  funext i
  have ha : (x+y).1 i = x.1 i + y.1 i := rfl
  simp only [action, ha, Pi.add_apply, ChainAlgebra.coefficient_add, add_smul, Finset.sum_add_distrib]
  abel

/-- The ordinary C-module constructed from the complex equation. -/
public abbrev module (dd : ∀ i j h, (d j h).comp (d i j) = 0) :
    Module (ChainAlgebra k l) (OrdinaryTerms V) where
  smul := action V d
  one_smul := action_one V d
  mul_smul := action_mul V d dd
  smul_zero x := by
    change action V d x 0 = 0
    funext i
    simp [action]
  smul_add := action_add V d
  add_smul := add_action V d
  zero_smul := action_zero V d

variable (dd : ∀ i j h, (d j h).comp (d i j) = 0)

/-- The constructed action retains the given k-vector-space structure. -/
theorem scalarTower : letI := module V d dd; IsScalarTower k (ChainAlgebra k l) (OrdinaryTerms V) := by
  let := module V d dd
  refine ⟨?_⟩
  intro c x v
  change action V d (c • x) v = c • action V d x v
  funext i
  have hc (i j : Fin (l+1)) :
      ChainAlgebra.coefficient (c • x) i j = c * ChainAlgebra.coefficient x i j := by
    unfold ChainAlgebra.coefficient
    split <;> simp [ChainAlgebra.smul_eq]
  simp only [action, hc]
  simp only [ChainAlgebra.smul_eq, Pi.smul_apply, action,
    smul_eq_mul, mul_smul, smul_add, Finset.smul_sum]
/-- Any additional scalar action commuting with k and with d commutes with C.
Applied to B and Bᵐᵒᵖ this proves both bimodule actions, without postulating them. -/
theorem action_commutes (R : Type*) [Monoid R] [∀ i, DistribMulAction R (V i)]
    [∀ i, SMulCommClass k R (V i)]
    (hd : ∀ i j (r : R) (v : V i), d i j (r • v) = r • d i j v)
    (x : ChainAlgebra k l) (r : R) (v : OrdinaryTerms V) :
    action V d x (r • v) = r • action V d x v := by
  funext i
  simp only [action, Pi.smul_apply, hd, smul_add, Finset.smul_sum]
  congr 1
  · exact smul_comm _ _ _
  · apply Finset.sum_congr rfl; intro j _; exact smul_comm _ _ _

public instance finiteDimensional [∀ i, FiniteDimensional k (V i)] :
    FiniteDimensional k (OrdinaryTerms V) := inferInstanceAs (FiniteDimensional k (∀ i, V i))
end OrdinaryTerms
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryCochain ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k : Type u} [Field k]

/-- The genuine cochain differential on the selected finite interval. -/
public abbrev intervalTerms (P : CochainComplex (ModuleCat.{u} k) ℤ) (a : ℤ) (l : ℕ)
    (i : Fin (l+1)) : Type u := P.X (a + (i.val : ℤ))

public def intervalDifferential (P : CochainComplex (ModuleCat.{u} k) ℤ) (a : ℤ) (l : ℕ)
    (i j : Fin (l+1)) : intervalTerms P a l i →ₗ[k] intervalTerms P a l j :=
  (P.d (a + (i.val : ℤ)) (a + (j.val : ℤ))).hom

theorem intervalDifferential_square (P : CochainComplex (ModuleCat.{u} k) ℤ)
    (a : ℤ) (l : ℕ) (i j h : Fin (l+1)) :
    (intervalDifferential P a l j h).comp (intervalDifferential P a l i j) = 0 := by
  have h := P.d_comp_d (a + (i.val : ℤ)) (a + (j.val : ℤ)) (a + (h.val : ℤ))
  exact congrArg (fun f => f.hom) h

/-- The ordinary C-module O formed from the actual terms and differential of P. -/
public abbrev cochainModule (P : CochainComplex (ModuleCat.{u} k) ℤ) (a : ℤ) (l : ℕ) :
    Module (ChainAlgebra k l) (OrdinaryTerms (intervalTerms P a l)) :=
  OrdinaryTerms.module _ (intervalDifferential P a l) (intervalDifferential_square P a l)
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryCompression ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- Forgetting to k uses the actual restriction-of-scalars functor on complexes. -/
public abbrev underlyingComplex (P : CochainComplex (ModuleCat.{u} A) ℤ) :
    CochainComplex (ModuleCat.{u} k) ℤ :=
  ((ModuleCat.restrictScalars (algebraMap k A)).mapHomologicalComplex (.up ℤ)).obj P

/-- Ordinary finite compression of the actual dg A-module P on [a,a+l].
Take A=B tensor Bᵐᵒᵖ for a genuine dg B-bimodule. -/
public def Compression (P : CochainComplex (ModuleCat.{u} A) ℤ) (a : ℤ) (l : ℕ) :=
  ∀ i : Fin (l+1), P.X (a + (i.val : ℤ))

namespace Compression
variable (P : CochainComplex (ModuleCat.{u} A) ℤ) (a : ℤ) (l : ℕ)
public instance : AddCommGroup (Compression P a l) :=
  inferInstanceAs (AddCommGroup (∀ i : Fin (l+1), P.X (a + (i.val : ℤ))))
public instance : Module k (Compression P a l) :=
  inferInstanceAs (Module k (OrdinaryTerms (intervalTerms (underlyingComplex (k := k) P) a l)))
public instance : Module A (Compression P a l) :=
  inferInstanceAs (Module A (∀ i : Fin (l+1), P.X (a + (i.val : ℤ))))
public instance : Module (ChainAlgebra k l) (Compression P a l) :=
  cochainModule (underlyingComplex (k := k) P) a l
public instance : IsScalarTower k (ChainAlgebra k l) (Compression P a l) :=
  OrdinaryTerms.scalarTower _ _ (intervalDifferential_square (underlyingComplex (k := k) P) a l)

public instance scalarTowerA : IsScalarTower k A (Compression P a l) where
  smul_assoc c r v := by
    funext i
    change (c • r) • v i = (algebraMap k A c) • r • v i
    rw [Algebra.smul_def, mul_smul]

public instance : SMulCommClass (ChainAlgebra k l) A (Compression P a l) where
  smul_comm x r v := by
    let (n : ℤ) : Module k (P.X n) := Module.compHom _ (algebraMap k A)
    let (n : ℤ) : IsScalarTower k A (P.X n) := IsScalarTower.of_compHom k A (P.X n)
    let (i : Fin (l+1)) : Module A (intervalTerms (underlyingComplex (k := k) P) a l i) := inferInstanceAs (Module A (P.X (a + (i.val : ℤ))))
    let (i : Fin (l+1)) : SMulCommClass k A (intervalTerms (underlyingComplex (k := k) P) a l i) := inferInstanceAs (SMulCommClass k A (P.X (a + (i.val : ℤ))))
    change OrdinaryTerms.action (intervalTerms (underlyingComplex (k := k) P) a l) (intervalDifferential (underlyingComplex (k := k) P) a l) x (r • v) = r • OrdinaryTerms.action (intervalTerms (underlyingComplex (k := k) P) a l) (intervalDifferential (underlyingComplex (k := k) P) a l) x v
    apply OrdinaryTerms.action_commutes
    intro i j r v
    exact (P.d (a + (i.val : ℤ)) (a + (j.val : ℤ))).hom.map_smul r v

/-- The commuting actions give the actual tensor-algebra representation. -/
public def tensorAction : (A ⊗[k] ChainAlgebra k l) →ₐ[k] Module.End k (Compression P a l) :=
  Algebra.TensorProduct.lift (Algebra.lsmul k k (Compression P a l))
    (Algebra.lsmul k k (Compression P a l)) (by
      intro r x
      ext v
      change r • (x • v) = x • (r • v)
      exact (smul_comm x r v).symm)

@[simp] theorem tensorAction_tmul (r : A) (x : ChainAlgebra k l) (v : Compression P a l) :
    tensorAction (k := k) P a l (r ⊗ₜ[k] x) v = r • (x • v) := rfl

public instance finiteDimensional [∀ n, FiniteDimensional k ((underlyingComplex (k := k) P).X n)] :
    FiniteDimensional k (Compression P a l) :=
  inferInstanceAs (FiniteDimensional k (∀ i : Fin (l+1), (underlyingComplex (k := k) P).X (a+(i.val:ℤ))))
end Compression
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleCoefficients ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic
universe u
/-- A genuine tensor-algebra module with both scalar restrictions recorded together. -/
public def BimoduleCoefficients (k S A : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
    (M : ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) := M
namespace BimoduleCoefficients
variable (k S A : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable (M : ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ))
public instance : AddCommGroup (BimoduleCoefficients k S A M) := inferInstanceAs (AddCommGroup M)
public instance : Module (S ⊗[k] Aᵐᵒᵖ) (BimoduleCoefficients k S A M) := inferInstanceAs (Module (S ⊗[k] Aᵐᵒᵖ) M)
public instance : Module k (BimoduleCoefficients k S A M) := Module.compHom _ (algebraMap k (S ⊗[k] Aᵐᵒᵖ))
public instance : Module S (BimoduleCoefficients k S A M) := Module.compHom _
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := S) (B := Aᵐᵒᵖ)).toRingHom
public instance : Module Aᵐᵒᵖ (BimoduleCoefficients k S A M) := Module.compHom _
  (Algebra.TensorProduct.includeRight (R := k) (A := S) (B := Aᵐᵒᵖ)).toRingHom
public instance towerLeft : IsScalarTower k S (BimoduleCoefficients k S A M) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r m
  change (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := S) (B := Aᵐᵒᵖ) (algebraMap k S r)) • (m : M) =
    (algebraMap k (S ⊗[k] Aᵐᵒᵖ) r) • (m : M)
  rw [AlgHom.commutes]
public instance towerRight : IsScalarTower k Aᵐᵒᵖ (BimoduleCoefficients k S A M) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r m
  change (Algebra.TensorProduct.includeRight (R := k) (A := S) (B := Aᵐᵒᵖ) (algebraMap k Aᵐᵒᵖ r)) • (m : M) =
    (algebraMap k (S ⊗[k] Aᵐᵒᵖ) r) • (m : M)
  rw [AlgHom.commutes]
public instance commute : SMulCommClass S Aᵐᵒᵖ (BimoduleCoefficients k S A M) where
  smul_comm s a m := by
    change (s ⊗ₜ[k] (1:Aᵐᵒᵖ)) • (((1:S) ⊗ₜ[k] a) • (m : M)) =
      ((1:S) ⊗ₜ[k] a) • ((s ⊗ₜ[k] (1:Aᵐᵒᵖ)) • (m : M))
    rw [← mul_smul,← mul_smul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

variable {M} {M' : ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)}
public def map (f : M ⟶ M') : BimoduleCoefficients k S A M →ₗ[Aᵐᵒᵖ] BimoduleCoefficients k S A M' where
  __ := f.hom.toAddHom
  map_smul' a m := f.hom.map_smul (((1:S) ⊗ₜ[k] a)) m

theorem map_left (f : M ⟶ M') (s : S) (m : BimoduleCoefficients k S A M) :
    map k S A f (s • m) = s • map k S A f m :=
  f.hom.map_smul (s ⊗ₜ[k] (1:Aᵐᵒᵖ)) m
end BimoduleCoefficients
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Tensor.BalancedTensor ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.BalancedTensor
universe u v w w' z
variable (k : Type u) [Field k] (A : Type v) [Ring A]
variable (M : Type w) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
variable (N : Type w') [AddCommGroup N] [Module k N] [Module A N]

/-- Balancing relations for a right A-module and a left A-module, over k. -/
public def relations : Submodule k (M ⊗[k] N) := Submodule.span k
  (Set.range fun q : A × M × N =>
    (MulOpposite.op q.1 • q.2.1) ⊗ₜ[k] q.2.2 - q.2.1 ⊗ₜ[k] (q.1 • q.2.2))

/-- Tensor over the possibly noncommutative algebra A. -/
public abbrev Tensor := (M ⊗[k] N) ⧸ relations k A M N

public def mk : M →ₗ[k] N →ₗ[k] Tensor k A M N :=
  (TensorProduct.mk k M N).compr₂ (relations k A M N).mkQ

variable {k A M N}

theorem balance (a : A) (m : M) (n : N) :
    mk k A M N (MulOpposite.op a • m) n = mk k A M N m (a • n) := by
  apply sub_eq_zero.mp
  change (relations k A M N).mkQ ((MulOpposite.op a • m) ⊗ₜ[k] n) -
    (relations k A M N).mkQ (m ⊗ₜ[k] (a • n)) = 0
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span ⟨(a,m,n),rfl⟩)

variable {V : Type z} [AddCommGroup V] [Module k V]

/-- Universal property for k-bilinear maps satisfying the actual A-balancing equation. -/
public def lift (f : M →ₗ[k] N →ₗ[k] V)
    (hf : ∀ (a : A) m n, f (MulOpposite.op a • m) n = f m (a • n)) : Tensor k A M N →ₗ[k] V :=
  (relations k A M N).liftQ (TensorProduct.lift f) (by
    rw [relations, Submodule.span_le]
    rintro _ ⟨⟨a,m,n⟩,rfl⟩
    change TensorProduct.lift f ((MulOpposite.op a • m) ⊗ₜ[k] n - m ⊗ₜ[k] (a • n)) = 0
    simp only [map_sub, TensorProduct.lift.tmul, hf, sub_self])

@[simp] theorem lift_mk (f : M →ₗ[k] N →ₗ[k] V)
    (hf : ∀ (a : A) m n, f (MulOpposite.op a • m) n = f m (a • n)) (m : M) (n : N) :
    lift f hf (mk k A M N m n) = f m n := rfl

theorem induction_on {C : Tensor k A M N → Prop} (x : Tensor k A M N)
    (hz : C 0) (ht : ∀ m n, C (mk k A M N m n))
    (ha : ∀ a b, C a → C b → C (a+b)) : C x := by
  classical
  by_cases zero_tensor : x = 0
  · simpa [zero_tensor] using hz
  clear zero_tensor
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction x using _oai_tp_inductionOn with
    | tmul m n => exact ht m n
    | add a b h₁ h₂ => exact ha _ _ h₁ h₂

theorem ext {f g : Tensor k A M N →ₗ[k] V}
    (h : ∀ m n, f (mk k A M N m n) = g (mk k A M N m n)) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using induction_on with
  | hz => simp
  | ht m n => exact h m n
  | ha a b h₁ h₂ => simp [h₁,h₂]
end LittleFinitistic.BalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Tensor.BalancedTensorMaps ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.BalancedTensor
universe u v w w' w'' z
variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
variable {M : Type w} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
variable {M' : Type w'} [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M']
variable {M'' : Type w''} [AddCommGroup M''] [Module k M''] [Module Aᵐᵒᵖ M'']
variable (N : Type z) [AddCommGroup N] [Module k N] [Module A N]
variable [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M']
  [IsScalarTower k Aᵐᵒᵖ M'']

/-- Tensor an actual right-module homomorphism with the identity. -/
public def mapLeft (f : M →ₗ[Aᵐᵒᵖ] M') : Tensor k A M N →ₗ[k] Tensor k A M' N :=
  lift ((mk k A M' N).compl₁₂ (f.restrictScalars k) LinearMap.id) (by
    intro a m n
    change mk k A M' N (f (MulOpposite.op a • m)) n = mk k A M' N (f m) (a • n)
    rw [map_smul]
    exact balance a (f m) n)

@[simp] theorem mapLeft_mk (f : M →ₗ[Aᵐᵒᵖ] M') (m : M) (n : N) :
    mapLeft (k := k) N f (mk k A M N m n) = mk k A M' N (f m) n := rfl

@[simp] theorem mapLeft_id : mapLeft (k := k) N (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) = LinearMap.id := by
  apply ext
  intro m n
  rfl

@[simp] theorem mapLeft_comp (f : M →ₗ[Aᵐᵒᵖ] M') (g : M' →ₗ[Aᵐᵒᵖ] M'') :
    mapLeft (k := k) N (g.comp f) = (mapLeft (k := k) N g).comp (mapLeft (k := k) N f) := by
  apply ext
  intro m n
  rfl

@[simp] theorem mapLeft_add (f g : M →ₗ[Aᵐᵒᵖ] M') :
    mapLeft (k := k) N (f+g) = mapLeft (k := k) N f + mapLeft (k := k) N g := by
  apply ext
  intro m n
  simp
end LittleFinitistic.BalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBalancedActions ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.BalancedTensor
universe u
variable {k A M N S T : Type u} [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- Tensor an actual left-module homomorphism with the identity. -/
public def mapRight (f : N →ₗ[A] N) : Tensor k A M N →ₗ[k] Tensor k A M N :=
  lift ((mk k A M N).compl₁₂ LinearMap.id (f.restrictScalars k)) (by
    intro a m n
    change mk k A M N (MulOpposite.op a • m) (f n) = mk k A M N m (f (a • n))
    rw [f.map_smul, balance])

omit [IsScalarTower k Aᵐᵒᵖ M] in
@[simp] theorem mapRight_mk (f : N →ₗ[A] N) (m : M) (n : N) :
    mapRight (k := k) (M := M) f (mk k A M N m n) = mk k A M N m (f n) := rfl

variable [Ring S] [Algebra k S] [Module S M] [IsScalarTower k S M]
  [SMulCommClass S Aᵐᵒᵖ M]

/-- The left coefficient action is induced from the first balanced-tensor factor. -/
public def leftAction : S →ₐ[k] Module.End k (Tensor k A M N) where
  toFun s := mapLeft N (Algebra.lsmul k Aᵐᵒᵖ M s)
  map_one' := by apply ext; intro m n; simp
  map_mul' s t := by apply ext; intro m n; simp
  map_zero' := by apply ext; intro m n; simp
  map_add' s t := by apply ext; intro m n; simp
  commutes' r := by apply ext; intro m n; simp

omit [IsScalarTower k A N] in
@[simp] theorem leftAction_mk (s : S) (m : M) (n : N) :
    leftAction (k := k) (A := A) (N := N) s (mk k A M N m n) = mk k A M N (s • m) n := rfl

variable [Ring T] [Algebra k T] [Module T N] [IsScalarTower k T N]
  [SMulCommClass T A N]

/-- The right coefficient action is induced from the second balanced-tensor factor. -/
public def rightAction : T →ₐ[k] Module.End k (Tensor k A M N) where
  toFun t := mapRight (Algebra.lsmul k A N t)
  map_one' := by apply ext; intro m n; simp
  map_mul' s t := by apply ext; intro m n; simp
  map_zero' := by apply ext; intro m n; simp
  map_add' s t := by apply ext; intro m n; simp
  commutes' r := by apply ext; intro m n; simp

omit [IsScalarTower k Aᵐᵒᵖ M] in
@[simp] theorem rightAction_mk (t : T) (m : M) (n : N) :
    rightAction (k := k) (A := A) (M := M) t (mk k A M N m n) = mk k A M N m (t • n) := rfl

/-- Both outside actions on a balanced tensor, combined without forgetting either factor. -/
public def bimoduleAction : (S ⊗[k] T) →ₐ[k] Module.End k (Tensor k A M N) :=
  Algebra.TensorProduct.lift (leftAction (k := k) (A := A) (M := M) (N := N))
    (rightAction (k := k) (A := A) (M := M) (N := N)) (by
      intro s t
      apply ext
      intro m n
      rfl)

@[simp] theorem bimoduleAction_tmul_mk (s : S) (t : T) (m : M) (n : N) :
    bimoduleAction (k := k) (A := A) (M := M) (N := N) (s ⊗ₜ[k] t) (mk k A M N m n) =
      mk k A M N (s • m) (t • n) := rfl
end LittleFinitistic.BalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryAssociativeTensorModules ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic
universe u
/-- A tensor retaining the right action of the middle bimodule. -/
public def RightTensor (k A : Type u) (_ : Type u) (M N : Type u) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module A N] := BalancedTensor.Tensor k A M N

/-- A tensor retaining the left action of the middle bimodule. -/
public def LeftTensor (k B : Type u) (_ : Type u) (N Z : Type u) [Field k] [Ring B] [Algebra k B]
    [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N]
    [AddCommGroup Z] [Module k Z] [Module B Z] := BalancedTensor.Tensor k B N Z

variable (k A B M N Z : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
variable [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
variable [AddCommGroup Z] [Module k Z] [Module B Z] [IsScalarTower k B Z]

namespace RightTensor
public instance : AddCommGroup (RightTensor k A B M N) := inferInstanceAs (AddCommGroup (BalancedTensor.Tensor k A M N))
public instance : Module k (RightTensor k A B M N) := inferInstanceAs (Module k (BalancedTensor.Tensor k A M N))

local instance : SMulCommClass Bᵐᵒᵖ A N := ⟨fun b a n => (smul_comm a b n).symm⟩

public def action : Bᵐᵒᵖ →ₐ[k] Module.End k (RightTensor k A B M N) :=
  BalancedTensor.rightAction
public instance : Module Bᵐᵒᵖ (RightTensor k A B M N) := Module.compHom _ (action k A B M N).toRingHom
public instance : IsScalarTower k Bᵐᵒᵖ (RightTensor k A B M N) where
  smul_assoc r b z := by
    change action k A B M N (r • b) z = r • action k A B M N b z
    rw [map_smul]
    rfl

public def mk : M →ₗ[k] N →ₗ[k] RightTensor k A B M N := BalancedTensor.mk k A M N

omit [IsScalarTower k Aᵐᵒᵖ M] in
@[simp] theorem smul_mk (b : Bᵐᵒᵖ) (m : M) (n : N) :
    b • mk k A B M N m n = mk k A B M N m (b • n) := rfl
end RightTensor

namespace LeftTensor
public instance : AddCommGroup (LeftTensor k B A N Z) := inferInstanceAs (AddCommGroup (BalancedTensor.Tensor k B N Z))
public instance : Module k (LeftTensor k B A N Z) := inferInstanceAs (Module k (BalancedTensor.Tensor k B N Z))

public def action : A →ₐ[k] Module.End k (LeftTensor k B A N Z) := BalancedTensor.leftAction
public instance : Module A (LeftTensor k B A N Z) := Module.compHom _ (action k A B N Z).toRingHom
public instance : IsScalarTower k A (LeftTensor k B A N Z) where
  smul_assoc r a z := by
    change action k A B N Z (r • a) z = r • action k A B N Z a z
    rw [map_smul]
    rfl

public def mk : N →ₗ[k] Z →ₗ[k] LeftTensor k B A N Z := BalancedTensor.mk k B N Z

omit [IsScalarTower k B Z] in
@[simp] theorem smul_mk (a : A) (n : N) (z : Z) :
    a • mk k A B N Z n z = mk k A B N Z (a • n) z := rfl
end LeftTensor
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Tensor.IdempotentTensor ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.IdempotentTensor
universe u v w
variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
variable (e : A)

/-- The actual projective right ideal eA, presented as the fixed points of left multiplication. -/
public def rightIdeal : Submodule Aᵐᵒᵖ A where
  carrier := {a | e*a=a}
  zero_mem' := mul_zero e
  add_mem' ha hb := by change e*(_+_)=_+_; rw [mul_add,ha,hb]
  smul_mem' b a ha := by
    change e*(a*b.unop)=a*b.unop
    rw [← mul_assoc,ha]

variable (N : Type w) [AddCommGroup N] [Module k N] [Module A N]
  [IsScalarTower k A N]

/-- The vertex part eN, without assuming e is central. -/
public def leftSpace : Submodule k N where
  carrier := {n | e • n = n}
  zero_mem' := smul_zero e
  add_mem' ha hb := by change e • (_+_) = _+_; rw [smul_add,ha,hb]
  smul_mem' c n hn := by change e • (c • n) = c • n; rw [smul_comm e c,hn]

public def productEval : rightIdeal e →ₗ[k] N →ₗ[k] leftSpace (k := k) e N where
  toFun a :=
    { toFun := fun n => ⟨a.val • n, by change e • (a.val • n) = a.val • n; rw [← mul_smul,a.property]⟩
      map_add' n m := Subtype.ext (smul_add a.val n m)
      map_smul' c n := Subtype.ext (smul_comm a.val c n) }
  map_add' a b := by ext n; exact add_smul a.val b.val n
  map_smul' c a := by ext n; exact smul_assoc c a.val n

/-- The natural map eA tensor_A N → eN. -/
public def tensorEval : BalancedTensor.Tensor k A (rightIdeal e) N →ₗ[k] leftSpace (k := k) e N :=
  BalancedTensor.lift (productEval (k := k) e N) (by
    intro a m n
    apply Subtype.ext
    exact mul_smul m.val a n)

@[simp] theorem tensorEval_mk (m : rightIdeal e) (n : N) :
    (tensorEval (k := k) e N (BalancedTensor.mk k A (rightIdeal e) N m n)).val = m.val • n := rfl

variable (he : e*e=e)

public def tensorInv : leftSpace (k := k) e N →ₗ[k] BalancedTensor.Tensor k A (rightIdeal e) N :=
  (BalancedTensor.mk k A (rightIdeal e) N ⟨e,he⟩).comp (leftSpace (k := k) e N).subtype

@[simp] theorem tensorEval_tensorInv (n : leftSpace (k := k) e N) :
    tensorEval (k := k) e N (tensorInv (k := k) e N he n) = n := by
  apply Subtype.ext
  exact n.property

@[simp] theorem tensorInv_tensorEval (z : BalancedTensor.Tensor k A (rightIdeal e) N) :
    tensorInv (k := k) e N he (tensorEval (k := k) e N z) = z := by
  induction z using BalancedTensor.induction_on with
  | hz => simp
  | ht m n =>
    change BalancedTensor.mk k A (rightIdeal e) N ⟨e,he⟩ (m.val • n) =
      BalancedTensor.mk k A (rightIdeal e) N m n
    rw [← BalancedTensor.balance]
    have hm : MulOpposite.op m.val • (⟨e,he⟩ : rightIdeal e) = m := by
      apply Subtype.ext
      exact m.property
    rw [hm]
  | ha a b h₁ h₂ => simp [h₁,h₂]

/-- Evaluation on a vertex projective is its actual vertex space. -/
public def tensorEquiv : BalancedTensor.Tensor k A (rightIdeal e) N ≃ₗ[k] leftSpace (k := k) e N where
  __ := tensorEval (k := k) e N
  invFun := tensorInv (k := k) e N he
  left_inv := tensorInv_tensorEval (k := k) e N he
  right_inv := tensorEval_tensorInv (k := k) e N he
end LittleFinitistic.IdempotentTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorExactness ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic
namespace BalancedTensor
universe u
variable {k A M N N' N'' : Type u} [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']
variable [AddCommGroup N''] [Module k N''] [Module A N''] [IsScalarTower k A N'']

/-- The actual covariant map in the left-module factor of a balanced tensor. -/
public def mapRightTo (f : N →ₗ[A] N') : Tensor k A M N →ₗ[k] Tensor k A M N' :=
  lift ((mk k A M N').compl₁₂ LinearMap.id (f.restrictScalars k)) (by
    intro a m n
    change mk k A M N' (MulOpposite.op a • m) (f n) = mk k A M N' m (f (a • n))
    rw [f.map_smul,balance])

@[simp] theorem mapRightTo_mk (f : N →ₗ[A] N') (m : M) (n : N) :
    mapRightTo (k := k) (M := M) f (mk k A M N m n) = mk k A M N' m (f n) := rfl

end BalancedTensor

namespace IdempotentTensor
universe u
variable {k A N N' N'' : Type u} [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']
variable [AddCommGroup N''] [Module k N''] [Module A N''] [IsScalarTower k A N'']
variable (e : A)

public def spaceMap (f : N →ₗ[A] N') : leftSpace (k := k) e N →ₗ[k] leftSpace (k := k) e N' where
  toFun x := ⟨f x.val, by
    change e • f x.val = f x.val
    rw [← f.map_smul,x.property]⟩
  map_add' x y := Subtype.ext (f.map_add x.val y.val)
  map_smul' r x := Subtype.ext ((f.restrictScalars k).map_smul r x.val)

theorem tensorEval_naturality (f : N →ₗ[A] N') (z : BalancedTensor.Tensor k A (rightIdeal e) N) :
    tensorEval (k := k) e N' (BalancedTensor.mapRightTo f z) =
      spaceMap (k := k) e f (tensorEval (k := k) e N z) := by
  induction z using BalancedTensor.induction_on with
  | hz => simp only [map_zero]
  | ht m n =>
    apply Subtype.ext
    exact (f.map_smul m.val n).symm
  | ha x y hx hy => simp only [map_add,hx,hy]

/-- Taking an idempotent part preserves exactness, with an explicit projected preimage. -/
theorem spaceMap_exact (he : e*e=e) (f : N →ₗ[A] N') (g : N' →ₗ[A] N'')
    (h : Function.Exact f g) : Function.Exact (spaceMap (k := k) e f) (spaceMap (k := k) e g) := by
  intro x
  constructor
  · intro hx
    have hx' : g x.val = 0 := congrArg Subtype.val hx
    obtain ⟨y,hy⟩ := (h x.val).mp hx'
    refine ⟨⟨e • y, by change e • (e • y) = e • y; rw [← mul_smul,he]⟩, ?_⟩
    apply Subtype.ext
    change f (e • y) = x.val
    rw [f.map_smul,hy,x.property]
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    exact (h (f y.val)).mpr ⟨y.val,rfl⟩

/-- Tensor with the actual projective eA preserves every exact module sequence. -/
theorem tensor_exact (he : e*e=e) (f : N →ₗ[A] N') (g : N' →ₗ[A] N'')
    (h : Function.Exact f g) :
    Function.Exact (BalancedTensor.mapRightTo (k := k) (M := rightIdeal e) f)
      (BalancedTensor.mapRightTo (k := k) (M := rightIdeal e) g) := by
  intro z
  constructor
  · intro hz
    have hx : spaceMap (k := k) e g (tensorEquiv (k := k) e N' he z) = 0 := by
      change spaceMap (k := k) e g (tensorEval (k := k) e N' z) = 0
      rw [← tensorEval_naturality,hz,map_zero]
    obtain ⟨y,hy⟩ := (spaceMap_exact (k := k) e he f g h _).mp hx
    refine ⟨(tensorEquiv (k := k) e N he).symm y, ?_⟩
    apply (tensorEquiv (k := k) e N' he).injective
    change tensorEval (k := k) e N' (BalancedTensor.mapRightTo f ((tensorEquiv (k := k) e N he).symm y)) =
      tensorEquiv (k := k) e N' he z
    rw [tensorEval_naturality]
    change spaceMap (k := k) e f ((tensorEquiv (k := k) e N he) ((tensorEquiv (k := k) e N he).symm y)) = _
    rw [LinearEquiv.apply_symm_apply,hy]
  · rintro ⟨y,rfl⟩
    induction y using BalancedTensor.induction_on with
    | hz => simp only [map_zero]
    | ht m n =>
      rw [BalancedTensor.mapRightTo_mk,BalancedTensor.mapRightTo_mk,(h (f n)).mpr ⟨n,rfl⟩,map_zero]
    | ha x y hx hy => simp only [map_add,hx,hy,add_zero]
end IdempotentTensor
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFreeTensor ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.BalancedTensor.Free
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable (I N : Type u) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- A right-regular coefficient acts on the left tensor factor by its unop. -/
public def coefficientAction : Aᵐᵒᵖ →ₗ[k] N →ₗ[k] N :=
  (Algebra.lsmul k k N).toLinearMap.comp (MulOpposite.opLinearEquiv k).symm.toLinearMap

/-- Coordinate evaluation of a free right module tensor N. -/
public def evaluateBilinear : (I →₀ Aᵐᵒᵖ) →ₗ[k] N →ₗ[k] (I →₀ N) :=
  Finsupp.lsum k (fun i => (coefficientAction (k := k) (A := A) N).compr₂ (Finsupp.lsingle i))

@[simp] theorem evaluateBilinear_single (i : I) (x : Aᵐᵒᵖ) (n : N) :
    evaluateBilinear (k := k) I N (Finsupp.single i x) n = Finsupp.single i (x.unop • n) := by
  simp only [evaluateBilinear,Finsupp.lsum_single]
  rfl

public def evaluation : Tensor k A (I →₀ Aᵐᵒᵖ) N →ₗ[k] (I →₀ N) :=
  lift (evaluateBilinear (k := k) I N) (by
    intro a m n
    induction m using Finsupp.induction_linear with
    | zero => simp only [smul_zero,map_zero,LinearMap.zero_apply]
    | add x y hx hy => simp only [smul_add,map_add,LinearMap.add_apply,hx,hy]
    | single i x =>
      rw [Finsupp.smul_single,evaluateBilinear_single,evaluateBilinear_single]
      change Finsupp.single i ((x.unop*a) • n) = Finsupp.single i (x.unop • (a • n))
      rw [mul_smul])

@[simp] theorem evaluation_single (i : I) (x : Aᵐᵒᵖ) (n : N) :
    evaluation (k := k) I N (mk k A (I →₀ Aᵐᵒᵖ) N (Finsupp.single i x) n) =
      Finsupp.single i (x.unop • n) := evaluateBilinear_single I N i x n

public def insertion : (I →₀ N) →ₗ[k] Tensor k A (I →₀ Aᵐᵒᵖ) N :=
  Finsupp.lsum k (fun i => mk k A (I →₀ Aᵐᵒᵖ) N (Finsupp.single i 1))

omit [IsScalarTower k A N] in
@[simp] theorem insertion_single (i : I) (n : N) :
    insertion (k := k) (A := A) I N (Finsupp.single i n) =
      mk k A (I →₀ Aᵐᵒᵖ) N (Finsupp.single i 1) n := by
  simp only [insertion,Finsupp.lsum_single]

theorem evaluation_insertion (z : I →₀ N) :
    evaluation (k := k) (A := A) I N (insertion I N z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single i n => rw [insertion_single,evaluation_single,MulOpposite.unop_one,one_smul]

theorem insertion_evaluation (z : Tensor k A (I →₀ Aᵐᵒᵖ) N) :
    insertion I N (evaluation (k := k) I N z) = z := by
  induction z using BalancedTensor.induction_on with
  | hz => simp only [map_zero]
  | ht m n =>
    induction m using Finsupp.induction_linear with
    | zero => simp only [map_zero,LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
    | single i x =>
      rw [evaluation_single,insertion_single,← balance]
      congr 1
      rw [MulOpposite.op_unop,Finsupp.smul_single,smul_eq_mul,mul_one]
  | ha x y hx hy => simp only [map_add,hx,hy]

/-- The actual free balanced tensor, for arbitrary index sets and arbitrary modules N. -/
public def equivalence : Tensor k A (I →₀ Aᵐᵒᵖ) N ≃ₗ[k] (I →₀ N) where
  __ := evaluation (k := k) I N
  invFun := insertion I N
  left_inv := insertion_evaluation I N
  right_inv := evaluation_insertion I N
end LittleFinitistic.BalancedTensor.Free

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFreeTensorExactness ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.BalancedTensor.Free
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable (I : Type u)
variable {N N' N'' : Type u}
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']
variable [AddCommGroup N''] [Module k N''] [Module A N''] [IsScalarTower k A N'']

theorem evaluation_naturality (f : N →ₗ[A] N') (z : Tensor k A (I →₀ Aᵐᵒᵖ) N) :
    evaluation (k := k) I N' (mapRightTo f z) =
      Finsupp.mapRange.linearMap (f.restrictScalars k) (evaluation (k := k) I N z) := by
  induction z using BalancedTensor.induction_on with
  | hz => simp only [map_zero]
  | ht m n =>
    induction m using Finsupp.induction_linear with
    | zero => simp only [map_zero,LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
    | single i x =>
      simp only [mapRightTo_mk,evaluation_single]
      change Finsupp.single i (MulOpposite.unop x • f n) =
        Finsupp.mapRange f f.map_zero (Finsupp.single i (MulOpposite.unop x • n))
      rw [Finsupp.mapRange_single, f.map_smul]
  | ha x y hx hy => simp only [map_add,hx,hy]

/-- Direct sums preserve exactness, with a preimage supported on the given finite support. -/
theorem finsupp_exact (f : N →ₗ[A] N') (g : N' →ₗ[A] N'') (h : Function.Exact f g) :
    Function.Exact (Finsupp.mapRange.linearMap (f.restrictScalars k) : (I →₀ N) →ₗ[k] (I →₀ N'))
      (Finsupp.mapRange.linearMap (g.restrictScalars k)) := by
  classical
  intro z
  constructor
  · intro hz
    have hg (i : I) : g (z i) = 0 := congrArg (fun x : I →₀ N'' => x i) hz
    let y : I →₀ N := Finsupp.onFinset z.support
      (fun i => if hi : z i = 0 then 0 else Classical.choose ((h (z i)).mp (hg i))) (by
        intro i hi
        by_contra hn
        have hz0 : z i = 0 := by simpa only [Finsupp.mem_support_iff,not_not] using hn
        exact hi (by simp [hz0]))
    refine ⟨y, ?_⟩
    ext i
    change f (if hi : z i = 0 then 0 else Classical.choose ((h (z i)).mp (hg i))) = z i
    split_ifs with hi
    · rw [map_zero,hi]
    · exact Classical.choose_spec ((h (z i)).mp (hg i))
  · rintro ⟨y,rfl⟩
    ext i
    exact (h (f (y i))).mpr ⟨y i,rfl⟩

/-- Tensor by an arbitrary free right module preserves every exact module sequence. -/
theorem tensor_exact (f : N →ₗ[A] N') (g : N' →ₗ[A] N'') (h : Function.Exact f g) :
    Function.Exact (mapRightTo (k := k) (M := I →₀ Aᵐᵒᵖ) f)
      (mapRightTo (k := k) (M := I →₀ Aᵐᵒᵖ) g) := by
  intro z
  constructor
  · intro hz
    have hz' : Finsupp.mapRange.linearMap (g.restrictScalars k) (evaluation (k := k) I N' z) = 0 := by
      rw [← evaluation_naturality,hz,map_zero]
    obtain ⟨y,hy⟩ := (finsupp_exact (k := k) I f g h _).mp hz'
    refine ⟨(equivalence (k := k) (A := A) I N).symm y, ?_⟩
    apply (equivalence (k := k) (A := A) I N').injective
    change evaluation (k := k) I N' (mapRightTo f ((equivalence (k := k) (A := A) I N).symm y)) = _
    rw [evaluation_naturality]
    change Finsupp.mapRange.linearMap (f.restrictScalars k)
      ((equivalence (k := k) (A := A) I N) ((equivalence (k := k) (A := A) I N).symm y)) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hy
  · rintro ⟨y,rfl⟩
    induction y using BalancedTensor.induction_on with
    | hz => simp only [map_zero]
    | ht m n => rw [mapRightTo_mk,mapRightTo_mk,(h (f n)).mpr ⟨n,rfl⟩,map_zero]
    | ha x y hx hy => simp only [map_add,hx,hy,add_zero]
end LittleFinitistic.BalancedTensor.Free

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFixedTensorFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BalancedTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

public abbrev ScalarLeftModule (N : ModuleCat.{u} A) :=
  (ModuleCat.restrictScalars (algebraMap k A)).obj N

public instance scalarLeftTower (N : ModuleCat.{u} A) : IsScalarTower k A (ScalarLeftModule k A N) where
  smul_assoc r a n := by
    change (r • a) • (n : N) = algebraMap k A r • (a • (n : N))
    rw [Algebra.smul_def,mul_smul]

variable (M : Type u) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]

/-- Tensor by a fixed actual right module on every left module. -/
public def fixedTensorFunctor : ModuleCat.{u} A ⥤ ModuleCat.{u} k where
  obj N := ModuleCat.of k (Tensor k A M (ScalarLeftModule k A N))
  map {N N'} f := ModuleCat.ofHom
    (mapRightTo (k := k) (M := M) (N := ScalarLeftModule k A N) (N' := ScalarLeftModule k A N') f.hom)
  map_id N := by
    apply ModuleCat.hom_ext
    apply BalancedTensor.ext
    intro m n
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply BalancedTensor.ext
    intro m n
    rfl

public instance fixedTensorFunctor_additive : (fixedTensorFunctor k A M).Additive where
  map_add {N N'} {f g} := by
    apply ModuleCat.hom_ext
    apply BalancedTensor.ext
    intro m n
    exact (mk k A M (ScalarLeftModule k A N') m).map_add (f.hom n) (g.hom n)

variable (e : A) (he : e*e=e)

include he in
theorem idempotentTensor_mapsExact (S : ShortComplex (ModuleCat.{u} A)) (hS : S.Exact) :
    (S.map (fixedTensorFunctor k A (IdempotentTensor.rightIdeal e))).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  have h : Function.Exact
      (S.f.hom : ScalarLeftModule k A S.X₁ →ₗ[A] ScalarLeftModule k A S.X₂)
      (S.g.hom : ScalarLeftModule k A S.X₂ →ₗ[A] ScalarLeftModule k A S.X₃) := by
    intro n
    constructor
    · exact (ShortComplex.moduleCat_exact_iff S).mp hS n
    · rintro ⟨m,rfl⟩
      exact congrArg (fun f => f.hom m) S.zero
  have ht := @IdempotentTensor.tensor_exact k A
    (ScalarLeftModule k A S.X₁) (ScalarLeftModule k A S.X₂) (ScalarLeftModule k A S.X₃)
    _ _ _ _ _ _ (scalarLeftTower k A S.X₁)
    _ _ _ (scalarLeftTower k A S.X₂) _ _ _ (scalarLeftTower k A S.X₃)
    e he S.f.hom S.g.hom h
  intro z hz
  exact (ht z).mp hz

include he in
/-- Derived input complexes remain arbitrary: this functor preserves homology. -/
theorem idempotentTensor_preservesHomology :
    (fixedTensorFunctor k A (IdempotentTensor.rightIdeal e)).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (idempotentTensor_mapsExact k A e he)

include he in
/-- No boundedness, dimension, projectivity, or flatness hypothesis on either input complex. -/
theorem idempotentTensor_quasiIso
    {Z Z' : CochainComplex (ModuleCat.{u} A) ℤ} (f : Z ⟶ Z') [QuasiIso f] :
    QuasiIso (((fixedTensorFunctor k A (IdempotentTensor.rightIdeal e)).mapHomologicalComplex (.up ℤ)).map f) := by
  let := idempotentTensor_preservesHomology k A e he
  infer_instance
end LittleFinitistic.BalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryProjectiveTensor ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BalancedTensor
universe u
variable {k A M M' : Type u} [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
variable [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M'] [IsScalarTower k Aᵐᵒᵖ M']
variable {N N' N'' : Type u}
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']
variable [AddCommGroup N''] [Module k N''] [Module A N''] [IsScalarTower k A N'']

theorem mapLeft_mapRightTo (i : M →ₗ[Aᵐᵒᵖ] M') (f : N →ₗ[A] N') (z : Tensor k A M N) :
    mapLeft N' i (mapRightTo f z) = mapRightTo f (mapLeft N i z) := by
  induction z using BalancedTensor.induction_on with
  | hz => simp only [map_zero]
  | ht m n => rfl
  | ha x y hx hy => simp only [map_add,hx,hy]

omit [IsScalarTower k A N] in
theorem mapLeft_split (i : M →ₗ[Aᵐᵒᵖ] M') (p : M' →ₗ[Aᵐᵒᵖ] M)
    (hp : p.comp i = LinearMap.id) (z : Tensor k A M N) :
    mapLeft N p (mapLeft N i z) = z := by
  have hm := congrArg (fun f : Tensor k A M N →ₗ[k] Tensor k A M N => f z)
    (mapLeft_comp (k := k) N i p).symm
  simpa only [hp,mapLeft_id,LinearMap.id_apply,LinearMap.comp_apply] using hm

/-- Exactness descends through an actual split right-module retract. -/
theorem tensor_exact_of_split (i : M →ₗ[Aᵐᵒᵖ] M') (p : M' →ₗ[Aᵐᵒᵖ] M)
    (hp : p.comp i = LinearMap.id) (f : N →ₗ[A] N') (g : N' →ₗ[A] N'')
    (h : Function.Exact f g)
    (h' : Function.Exact (mapRightTo (k := k) (M := M') f) (mapRightTo (k := k) (M := M') g)) :
    Function.Exact (mapRightTo (k := k) (M := M) f) (mapRightTo (k := k) (M := M) g) := by
  intro z
  constructor
  · intro hz
    have hi : mapRightTo g (mapLeft N' i z) = 0 := by
      rw [← mapLeft_mapRightTo,hz,map_zero]
    obtain ⟨y,hy⟩ := (h' _).mp hi
    refine ⟨mapLeft N p y, ?_⟩
    rw [← mapLeft_mapRightTo,hy,mapLeft_split i p hp]
  · rintro ⟨y,rfl⟩
    induction y using BalancedTensor.induction_on with
    | hz => simp only [map_zero]
    | ht m n => rw [mapRightTo_mk,mapRightTo_mk,(h (f n)).mpr ⟨n,rfl⟩,map_zero]
    | ha x y hx hy => simp only [map_add,hx,hy,add_zero]

/-- Projectivity of the actual right module suffices, with no hypothesis on the left modules. -/
theorem projectiveTensor_exact [Module.Projective Aᵐᵒᵖ M]
    (f : N →ₗ[A] N') (g : N' →ₗ[A] N'') (h : Function.Exact f g) :
    Function.Exact (mapRightTo (k := k) (M := M) f) (mapRightTo (k := k) (M := M) g) := by
  obtain ⟨i,hi⟩ := (Module.projective_def' (R := Aᵐᵒᵖ) (P := M)).mp inferInstance
  exact tensor_exact_of_split i (Finsupp.linearCombination Aᵐᵒᵖ id) hi f g h
    (Free.tensor_exact (k := k) M f g h)

variable (k A M)

theorem projectiveTensor_mapsExact [Module.Projective Aᵐᵒᵖ M]
    (S : ShortComplex (ModuleCat.{u} A)) (hS : S.Exact) :
    (S.map (fixedTensorFunctor k A M)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  have h : Function.Exact
      (S.f.hom : ScalarLeftModule k A S.X₁ →ₗ[A] ScalarLeftModule k A S.X₂)
      (S.g.hom : ScalarLeftModule k A S.X₂ →ₗ[A] ScalarLeftModule k A S.X₃) := by
    intro n
    constructor
    · exact (ShortComplex.moduleCat_exact_iff S).mp hS n
    · rintro ⟨m,rfl⟩
      exact congrArg (fun f => f.hom m) S.zero
  have ht := @projectiveTensor_exact k A M _ _ _ _ _ _ _
    (ScalarLeftModule k A S.X₁) (ScalarLeftModule k A S.X₂) (ScalarLeftModule k A S.X₃)
    _ _ _ (scalarLeftTower k A S.X₁)
    _ _ _ (scalarLeftTower k A S.X₂) _ _ _ (scalarLeftTower k A S.X₃)
    _ S.f.hom S.g.hom h
  intro z hz
  exact (ht z).mp hz

theorem projectiveTensor_preservesHomology [Module.Projective Aᵐᵒᵖ M] :
    (fixedTensorFunctor k A M).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (projectiveTensor_mapsExact k A M)

/-- Degree-zero projective tensor preserves quasi-isomorphisms of arbitrary complexes. -/
theorem projectiveTensor_quasiIso [Module.Projective Aᵐᵒᵖ M]
    {Z Z' : CochainComplex (ModuleCat.{u} A) ℤ} (f : Z ⟶ Z') [QuasiIso f] :
    QuasiIso (((fixedTensorFunctor k A M).mapHomologicalComplex (.up ℤ)).map f) := by
  let := projectiveTensor_preservesHomology k A M
  infer_instance
end LittleFinitistic.BalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorBimap ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.BalancedTensor
universe u
variable {k A M M' M'' N N' N'' : Type u} [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
variable [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M'] [IsScalarTower k Aᵐᵒᵖ M']
variable [AddCommGroup M''] [Module k M''] [Module Aᵐᵒᵖ M''] [IsScalarTower k Aᵐᵒᵖ M'']
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']
variable [AddCommGroup N''] [Module k N''] [Module A N''] [IsScalarTower k A N'']

/-- The actual balanced tensor map in both variables. -/
public def bimap (f : M →ₗ[Aᵐᵒᵖ] M') (g : N →ₗ[A] N') : Tensor k A M N →ₗ[k] Tensor k A M' N' :=
  (mapRightTo g).comp (mapLeft N f)

@[simp] theorem bimap_mk (f : M →ₗ[Aᵐᵒᵖ] M') (g : N →ₗ[A] N') (m : M) (n : N) :
    bimap (k := k) f g (mk k A M N m n) = mk k A M' N' (f m) (g n) := rfl

@[simp] theorem bimap_comp (f : M →ₗ[Aᵐᵒᵖ] M') (f' : M' →ₗ[Aᵐᵒᵖ] M'')
    (g : N →ₗ[A] N') (g' : N' →ₗ[A] N'') :
    (bimap (k := k) f' g').comp (bimap f g) = bimap (f'.comp f) (g'.comp g) := by
  apply ext
  intro m n
  rfl

@[simp] theorem bimap_zero_left (g : N →ₗ[A] N') :
    bimap (k := k) (0 : M →ₗ[Aᵐᵒᵖ] M') g = 0 := by
  apply ext
  intro m n
  simp only [bimap_mk,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

@[simp] theorem bimap_zero_right (f : M →ₗ[Aᵐᵒᵖ] M') :
    bimap (k := k) f (0 : N →ₗ[A] N') = 0 := by
  apply ext
  intro m n
  simp only [bimap_mk,LinearMap.zero_apply,map_zero]
end LittleFinitistic.BalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryLeftTensorMaps ===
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

/-- The actual balanced bimap retains the outside left action. -/
public def bimap (f : M →ₗ[Aᵐᵒᵖ] M') (hf : ∀ (s : S) m, f (s • m) = s • f m)
    (g : N →ₗ[A] N') : LeftTensor k A S M N →ₗ[S] LeftTensor k A S M' N' where
  __ := (BalancedTensor.bimap (k := k) f g).toAddHom
  map_smul' s z := by
    change BalancedTensor.bimap (k := k) f g (action k S A M N s z) =
      action k S A M' N' s (BalancedTensor.bimap (k := k) f g z)
    induction z using BalancedTensor.induction_on with
    | hz =>
      exact ((BalancedTensor.bimap (k := k) f g).comp (action k S A M N s)).map_zero.trans
        (((action k S A M' N' s).comp (BalancedTensor.bimap (k := k) f g)).map_zero).symm
    | ht m n =>
      change BalancedTensor.mk k A M' N' (f (s • m)) (g n) =
        BalancedTensor.mk k A M' N' (s • f m) (g n)
      rw [hf]
    | ha x y hx hy =>
      exact (((BalancedTensor.bimap (k := k) f g).comp (action k S A M N s)).map_add x y).trans
        ((congrArg₂ (· + ·) hx hy).trans
          (((action k S A M' N' s).comp (BalancedTensor.bimap (k := k) f g)).map_add x y).symm)

@[simp] theorem bimap_mk (f : M →ₗ[Aᵐᵒᵖ] M') (hf : ∀ (s : S) m, f (s • m) = s • f m)
    (g : N →ₗ[A] N') (m : M) (n : N) :
    bimap f hf g (mk k S A M N m n) = mk k S A M' N' (f m) (g n) := rfl
end LittleFinitistic.LeftTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryShiftSign ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.OrdinarySimulation
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Reindex P by b, retaining the original differential. This is what the resolution computes. -/
public def unsignedShift (P : CochainComplex C ℤ) (b : ℤ) : CochainComplex C ℤ where
  X n := P.X (n+b)
  d n m := P.d (n+b) (m+b)
  shape n m h := P.shape _ _ (by
    change ¬ (n+b)+1 = m+b
    change ¬ n+1=m at h
    omega)
  d_comp_d' n m q _ _ := P.d_comp_d _ _ _

/-- Multiplication by an integer unit is an actual isomorphism in any additive category. -/
public def integerUnitIso (X : C) (u : ℤˣ) : X ≅ X where
  hom := u • 𝟙 X
  inv := u⁻¹ • 𝟙 X
  hom_inv_id := by
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp,
      smul_smul, inv_mul_cancel, one_smul]
  inv_hom_id := by
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp,
      smul_smul, mul_inv_cancel, one_smul]

/-- The source's degree-n sign (-1)^(b*n), for all integers b and n. -/
public def shiftSignIso (P : CochainComplex C ℤ) (b : ℤ) : unsignedShift P b ≅ P⟦b⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => integerUnitIso (P.X (n+b)) (b*n).negOnePow) (by
      intro n m h
      change n+1=m at h
      subst m
      change ((b*n).negOnePow • 𝟙 _) ≫ (b.negOnePow • P.d (n+b) (n+1+b)) =
        P.d (n+b) (n+1+b) ≫ ((b*(n+1)).negOnePow • 𝟙 _)
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp,
        Category.comp_id, smul_smul]
      rw [← Int.negOnePow_add]
      congr 2
      simp [mul_add, add_comm])
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryComplexTensorMaps ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ComplexTensor
open BalancedTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} A) ℤ)

public abbrev rightTerm (p : ℤ) := ScalarLeftModule k Aᵐᵒᵖ (Q.X p)
public abbrev leftTerm (q : ℤ) := ScalarLeftModule k A (Z.X q)
public abbrev term (p q : ℤ) := Tensor k A (rightTerm k A Q p) (leftTerm k A Z q)

/-- The balanced map for actual maps between terms of the two input complexes. -/
public def map {p p' q q' : ℤ} (f : Q.X p ⟶ Q.X p') (g : Z.X q ⟶ Z.X q') :
    term k A Q Z p q →ₗ[k] term k A Q Z p' q' :=
  bimap (k := k)
    (M := rightTerm k A Q p) (M' := rightTerm k A Q p')
    (N := leftTerm k A Z q) (N' := leftTerm k A Z q') f.hom g.hom

@[simp] theorem map_comp {p p' p'' q q' q'' : ℤ}
    (f : Q.X p ⟶ Q.X p') (f' : Q.X p' ⟶ Q.X p'')
    (g : Z.X q ⟶ Z.X q') (g' : Z.X q' ⟶ Z.X q'') :
    (map k A Q Z f' g').comp (map k A Q Z f g) = map k A Q Z (f ≫ f') (g ≫ g') :=
  bimap_comp _ _ _ _

@[simp] theorem map_zero_left {p p' q q' : ℤ} (g : Z.X q ⟶ Z.X q') :
    map k A Q Z (0 : Q.X p ⟶ Q.X p') g = 0 := bimap_zero_left _

@[simp] theorem map_zero_right {p p' q q' : ℤ} (f : Q.X p ⟶ Q.X p') :
    map k A Q Z f (0 : Z.X q ⟶ Z.X q') = 0 := bimap_zero_right _

/-- The column at right degree p, including the standard total-complex sign (-1)^p. -/
public def column (p : ℤ) : CochainComplex (ModuleCat.{u} k) ℤ :=
  (((fixedTensorFunctor k A (rightTerm k A Q p)).mapHomologicalComplex (.up ℤ)).obj Z)⟦-p⟧

@[simp] theorem column_d (p n m : ℤ) :
    ((column k A Q Z p).d n m).hom =
      (-p).negOnePow • map k A Q Z (𝟙 (Q.X p)) (Z.d (n + -p) (m + -p)) := by
  apply BalancedTensor.ext
  intro x y
  rfl

/-- Horizontal tensor maps reindex the unchanged left factor along the total degree. -/
public def horizontal (n p p' : ℤ) (h : p+1=p') :
    term k A Q Z p (n + -p) →ₗ[k] term k A Q Z p' ((n+1) + -p') :=
  map k A Q Z (Q.d p p') (eqToHom (congrArg Z.X (by omega)))

theorem horizontal_square (n p p' p'' : ℤ) (h : p+1=p') (h' : p'+1=p'') :
    (horizontal k A Q Z (n+1) p' p'' h').comp (horizontal k A Q Z n p p' h) = 0 := by
  unfold horizontal
  rw [map_comp,Q.d_comp_d,map_zero_left]
end LittleFinitistic.ComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorMixedSign ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ComplexTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} A) ℤ)

theorem transport_d {q q' r r' : ℤ} (hq : q=q') (hr : r=r') :
    eqToHom (congrArg Z.X hq) ≫ Z.d q' r' = Z.d q r ≫ eqToHom (congrArg Z.X hr) := by
  subst q'
  subst r'
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]

/-- Signed vertical tensor differential on the concrete balanced tensor term. -/
public def vertical (n p : ℤ) : term k A Q Z p (n + -p) →ₗ[k] term k A Q Z p ((n+1) + -p) :=
  (-p).negOnePow • map k A Q Z (𝟙 (Q.X p)) (Z.d (n + -p) ((n+1) + -p))

/-- The two mixed terms cancel with the actual integer total-complex signs. -/
theorem horizontal_mixed (n p p' : ℤ) (h : p+1=p') :
    (vertical k A Q Z (n+1) p').comp (horizontal k A Q Z n p p' h) +
      (horizontal k A Q Z (n+1) p p' h).comp (vertical k A Q Z n p) = 0 := by
  unfold vertical horizontal
  rw [LinearMap.smul_comp,LinearMap.comp_smul,map_comp,map_comp,Category.comp_id,Category.id_comp]
  have hd := transport_d A Z
    (show n + -p = (n+1) + -p' by omega)
    (show (n+1) + -p = ((n+1)+1) + -p' by omega)
  rw [hd]
  have hs : (-p').negOnePow = -(-p).negOnePow := by
    subst p'
    simp only [Int.negOnePow_neg,Int.negOnePow_succ]
  rw [hs]
  change (-(↑((-p).negOnePow) : ℤ)) • _ + (↑((-p).negOnePow) : ℤ) • _ = (0 : term k A Q Z p (n + -p) →ₗ[k] term k A Q Z p' (((n+1)+1) + -p'))
  rw [neg_smul,neg_add_cancel]
end LittleFinitistic.ComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTriangularExactness ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.TriangularExactness
universe u v
variable {R : Type u} [Ring R] {l : ℕ}
variable (E F G : Fin l → Type v)
variable [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
variable [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
variable [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]

/-- A finite upper triangular differential with exact diagonal complexes is exact.
The argument eliminates one coordinate at a time; the modules may be arbitrary. -/
theorem exact_of_diagonal
    (d : (∀ i, E i) →ₗ[R] (∀ i, F i)) (e : (∀ i, F i) →ₗ[R] (∀ i, G i))
    (d₀ : ∀ i, E i →ₗ[R] F i) (e₀ : ∀ i, F i →ₗ[R] G i)
    (hzero : e.comp d = 0)
    (hd : ∀ (i : Fin l) (x : E i) (j : Fin l), j.val < i.val → d (Pi.single i x) j = 0)
    (hdi : ∀ (i : Fin l) (x : E i), d (Pi.single i x) i = d₀ i x)
    (he : ∀ (i : Fin l) (z : ∀ j, F j), (∀ j : Fin l, j.val < i.val → z j = 0) →
      e z i = e₀ i (z i))
    (hex : ∀ i, Function.Exact (d₀ i) (e₀ i)) : Function.Exact d e := by
  classical
  intro z
  constructor
  · intro hz
    have step (n : ℕ) (hn : n ≤ l) :
        ∃ w : ∀ i, E i, ∀ j : Fin l, j.val < n → (z-d w) j = 0 := by
      induction n with
      | zero => exact ⟨0,fun j hj => by omega⟩
      | succ n ih =>
        obtain ⟨w,hw⟩ := ih (by omega)
        let i : Fin l := ⟨n,by omega⟩
        have hclosed : e (z-d w) = 0 := by
          rw [map_sub,hz]
          have hed : e (d w) = 0 := congrArg (fun f : (∀ i, E i) →ₗ[R] (∀ i, G i) => f w) hzero
          rw [hed,sub_self]
        have hei : e₀ i ((z-d w) i) = 0 := by
          rw [← he i (z-d w) (fun j hj => hw j hj)]
          exact congrArg (fun x => x i) hclosed
        obtain ⟨y,hy⟩ := (hex i _).mp hei
        refine ⟨w + Pi.single i y, ?_⟩
        intro j hj
        by_cases hji : j.val < n
        · have hj0 := hd i y j hji
          change z j - d (w + Pi.single i y) j = 0
          rw [map_add,Pi.add_apply,hj0,add_zero]
          exact hw j hji
        · have hij : j = i := Fin.ext (by dsimp [i]; omega)
          subst j
          change z i - d (w + Pi.single i y) i = 0
          rw [map_add,Pi.add_apply,hdi,hy]
          change z i - (d w i + (z i - d w i)) = 0
          abel
    obtain ⟨w,hw⟩ := step l (by rfl)
    refine ⟨w, ?_⟩
    ext i
    exact (sub_eq_zero.mp (hw i i.isLt)).symm
  · rintro ⟨w,rfl⟩
    exact congrArg (fun f : (∀ i, E i) →ₗ[R] (∀ i, G i) => f w) hzero
end LittleFinitistic.TriangularExactness

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFiniteColumnComplex ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.FiniteColumnComplex
universe u
variable {R : Type u} [Ring R] {l : ℕ}
variable (K : Fin l → CochainComplex (ModuleCat.{u} R) ℤ)

public abbrev term (n : ℤ) := ∀ i, (K i).X n

/-- A finite-column total differential, recorded independently of a chosen direct-sum presentation. -/
public structure Differential where
  d : ∀ n : ℤ, term K n →ₗ[R] term K (n+1)
  square : ∀ n, (d (n+1)).comp (d n) = 0
  triangular : ∀ (n : ℤ) (i : Fin l) (z : term K n),
    (∀ j : Fin l, j.val < i.val → z j = 0) →
    d n z i = ((K i).d n (n+1)).hom (z i)

variable (δ : Differential K)

public def complex : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of R (term K n))
    (fun n => ModuleCat.ofHom (δ.d n)) (fun n => ModuleCat.hom_ext (δ.square n))

@[simp] theorem complex_d (n : ℤ) :
    (complex K δ).d n (n+1) = ModuleCat.ofHom (δ.d n) := by
  exact CochainComplex.of_d (fun n => ModuleCat.of R (term K n))
    (fun n => ModuleCat.ofHom (δ.d n)) n

@[simp] theorem complex_d_hom (n : ℤ) :
    ((complex K δ).d n (n+1)).hom = δ.d n := by
  rw [complex_d]
  rfl

theorem lower_single (n : ℤ) (i : Fin l) (x : (K i).X n) (j : Fin l) (hji : j.val < i.val) :
    δ.d n (Pi.single i x : term K n) j = 0 := by
  classical
  have ht : ∀ t : Fin l, t.val < j.val → (Pi.single i x : term K n) t = 0 := by
    intro t ht
    simp [show t ≠ i from by intro h; subst t; omega]
  rw [δ.triangular n j (Pi.single i x) ht]
  rw [Pi.single_eq_of_ne (show j ≠ i from by intro h; subst j; omega),map_zero]

theorem diagonal_single (n : ℤ) (i : Fin l) (x : (K i).X n) :
    δ.d n (Pi.single i x) i = ((K i).d n (n+1)).hom x := by
  classical
  have ht : ∀ j : Fin l, j.val < i.val → (Pi.single i x : term K n) j = 0 := by
    intro j hj
    simp [show j ≠ i from by intro h; subst j; omega]
  rw [δ.triangular n i (Pi.single i x) ht,Pi.single_eq_same]

/-- Finite totalization preserves acyclicity when every column is acyclic. -/
theorem acyclic (hK : ∀ i, (K i).Acyclic) : (complex K δ).Acyclic := by
  intro n
  have hn : n-1+1=n := by omega
  suffices hh : (complex K δ).ExactAt (n-1+1) by simpa only [hn] using hh
  apply (HomologicalComplex.exactAt_iff' _ (n-1) (n-1+1) ((n-1+1)+1) (by simp) (by simp)).2
  rw [ShortComplex.moduleCat_exact_iff]
  have hex (i : Fin l) : Function.Exact
      ((K i).d (n-1) (n-1+1)).hom ((K i).d (n-1+1) ((n-1+1)+1)).hom := by
    have hh := (HomologicalComplex.exactAt_iff' (K i) (n-1) (n-1+1) ((n-1+1)+1)
      (by simp) (by simp)).mp (hK i _)
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hh
  have ht := TriangularExactness.exact_of_diagonal
    (fun i => (K i).X (n-1)) (fun i => (K i).X (n-1+1)) (fun i => (K i).X ((n-1+1)+1))
    (δ.d (n-1)) (δ.d (n-1+1))
    (fun i => ((K i).d (n-1) (n-1+1)).hom)
    (fun i => ((K i).d (n-1+1) ((n-1+1)+1)).hom)
    (δ.square (n-1)) (lower_single K δ (n-1)) (diagonal_single K δ (n-1))
    (δ.triangular (n-1+1)) hex
  change ∀ (z : term K (n-1+1)),
    ((complex K δ).d (n-1+1) ((n-1+1)+1)).hom z = 0 →
    ∃ w : term K (n-1), ((complex K δ).d (n-1) (n-1+1)).hom w = z
  simp only [complex_d_hom]
  exact fun z hz => (ht z).mp hz
end LittleFinitistic.FiniteColumnComplex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFiniteTotal ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.FiniteColumnComplex
universe u
variable {R : Type u} [Ring R] {l : ℕ}
variable (K : Fin l → CochainComplex (ModuleCat.{u} R) ℤ)

/-- The vertical differential on the finite direct sum of the columns. -/
public def diagonal (n : ℤ) : term K n →ₗ[R] term K (n+1) :=
  LinearMap.pi (fun i => ((K i).d n (n+1)).hom.comp (LinearMap.proj i))

@[simp] theorem diagonal_apply (n : ℤ) (z : term K n) (i : Fin l) :
    diagonal K n z i = ((K i).d n (n+1)).hom (z i) := rfl

theorem diagonal_square (n : ℤ) : (diagonal K (n+1)).comp (diagonal K n) = 0 := by
  apply LinearMap.ext
  intro z
  funext i
  exact congrArg (fun f => f.hom (z i)) ((K i).d_comp_d n (n+1) ((n+1)+1))

/-- A horizontal differential on signed columns, with its actual square and mixed relation. -/
public structure Horizontal where
  d : ∀ n : ℤ, term K n →ₗ[R] term K (n+1)
  square : ∀ n, (d (n+1)).comp (d n) = 0
  mixed : ∀ n, (diagonal K (n+1)).comp (d n) + (d (n+1)).comp (diagonal K n) = 0
  strictUpper : ∀ (n : ℤ) (i : Fin l) (z : term K n),
    (∀ j : Fin l, j.val < i.val → z j = 0) → d n z i = 0

variable (H : Horizontal K)

/-- The full differential is the sum of the signed vertical and horizontal differentials. -/
public def totalDifferential : Differential K where
  d n := diagonal K n + H.d n
  square n := by
    apply LinearMap.ext
    intro z
    funext i
    have hv := congrArg (fun f : term K n →ₗ[R] term K ((n+1)+1) => f z i) (diagonal_square K n)
    have hh := congrArg (fun f : term K n →ₗ[R] term K ((n+1)+1) => f z i) (H.square n)
    have hm := congrArg (fun f : term K n →ₗ[R] term K ((n+1)+1) => f z i) (H.mixed n)
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.zero_apply,Pi.add_apply,Pi.zero_apply] at hv hh hm ⊢
    simp only [map_add,Pi.add_apply]
    simp only [diagonal_apply] at hv hh hm ⊢
    rw [hv,hh]
    simpa only [zero_add,add_zero] using hm
  triangular n i z hz := by
    change diagonal K n z i + H.d n z i = _
    rw [H.strictUpper n i z hz,add_zero]
    rfl

public def total : CochainComplex (ModuleCat.{u} R) ℤ := complex K (totalDifferential K H)

theorem total_acyclic (hK : ∀ i, (K i).Acyclic) : (total K H).Acyclic :=
  acyclic K (totalDifferential K H) hK
end LittleFinitistic.FiniteColumnComplex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorFiniteMatrix ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ComplexTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} A) ℤ)
variable {l : ℕ} (p : Fin l → ℤ)

public abbrev columns := fun i : Fin l => column k A Q Z (p i)

/-- The actual horizontal matrix entry, zero unless the right degrees are consecutive. -/
public def entry (n : ℤ) (i j : Fin l) :
    term k A Q Z (p i) (n + -(p i)) →ₗ[k] term k A Q Z (p j) ((n+1) + -(p j)) :=
  if h : p i + 1 = p j then horizontal k A Q Z n (p i) (p j) h else 0

theorem entry_square (n : ℤ) (i j t : Fin l) :
    (entry k A Q Z p (n+1) j t).comp (entry k A Q Z p n i j) = 0 := by
  unfold entry
  split_ifs with h₁ h₂ h₂
  · exact horizontal_square k A Q Z n (p i) (p j) (p t) h₂ h₁
  · simp only [LinearMap.comp_zero]
  · simp only [LinearMap.zero_comp]
  · simp only [LinearMap.zero_comp]

theorem entry_mixed (n : ℤ) (i j : Fin l) :
    (vertical k A Q Z (n+1) (p j)).comp (entry k A Q Z p n i j) +
      (entry k A Q Z p (n+1) i j).comp (vertical k A Q Z n (p i)) = 0 := by
  unfold entry
  split_ifs with h
  · exact horizontal_mixed k A Q Z n (p i) (p j) h
  · simp only [LinearMap.comp_zero,LinearMap.zero_comp,add_zero]

/-- The actual finite horizontal tensor differential, on the sum of all selected columns. -/
public def matrix (n : ℤ) : FiniteColumnComplex.term (columns k A Q Z p) n →ₗ[k]
    FiniteColumnComplex.term (columns k A Q Z p) (n+1) :=
  LinearMap.pi (fun j => ∑ i : Fin l, (entry k A Q Z p n i j).comp (LinearMap.proj i))

@[simp] theorem matrix_apply (n : ℤ)
    (z : FiniteColumnComplex.term (columns k A Q Z p) n) (j : Fin l) :
    matrix k A Q Z p n z j = ∑ i : Fin l, entry k A Q Z p n i j (z i) := by
  change ((∑ i : Fin l, (entry k A Q Z p n i j).comp
    (LinearMap.proj i) : (∀ t : Fin l, term k A Q Z (p t) (n + -(p t))) →ₗ[k]
      term k A Q Z (p j) ((n+1) + -(p j))) z) = _
  exact LinearMap.sum_apply _ _ _

theorem matrix_square (n : ℤ) :
    (matrix k A Q Z p (n+1)).comp (matrix k A Q Z p n) = 0 := by
  apply LinearMap.ext
  intro z
  funext j
  change matrix k A Q Z p (n+1) (matrix k A Q Z p n z) j = 0
  simp only [matrix_apply,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro t _
  exact congrArg (fun f => f (z t)) (entry_square k A Q Z p n t i j)

theorem matrix_mixed (n : ℤ) :
    (FiniteColumnComplex.diagonal (columns k A Q Z p) (n+1)).comp (matrix k A Q Z p n) +
    (matrix k A Q Z p (n+1)).comp (FiniteColumnComplex.diagonal (columns k A Q Z p) n) = 0 := by
  apply LinearMap.ext
  intro z
  funext j
  change ((column k A Q Z (p j)).d (n+1) ((n+1)+1)).hom (matrix k A Q Z p n z j) +
    matrix k A Q Z p (n+1) (FiniteColumnComplex.diagonal (columns k A Q Z p) n z) j = 0
  simp only [matrix_apply,FiniteColumnComplex.diagonal_apply]
  erw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  have h := congrArg (fun f => f (z i)) (entry_mixed k A Q Z p n i j)
  simp only [vertical] at h
  simp only [column_d]
  exact h

theorem matrix_upper (hp : StrictMono p) (n : ℤ) (j : Fin l)
    (z : FiniteColumnComplex.term (columns k A Q Z p) n)
    (hz : ∀ i : Fin l, i.val < j.val → z i = 0) : matrix k A Q Z p n z j = 0 := by
  rw [matrix_apply]
  apply Finset.sum_eq_zero
  intro i _
  unfold entry
  split_ifs with h
  · have hij : i < j := hp.lt_iff_lt.mp (by omega)
    erw [hz i hij,map_zero]
    rfl
  · rfl

/-- Actual tensor horizontal maps satisfy every requirement of the finite total construction. -/
public def tensorHorizontal (hp : StrictMono p) : FiniteColumnComplex.Horizontal (columns k A Q Z p) where
  d := matrix k A Q Z p
  square := matrix_square k A Q Z p
  mixed := matrix_mixed k A Q Z p
  strictUpper := matrix_upper k A Q Z p hp

/-- The signed total tensor complex on a finite interval of the right complex. -/
public def finiteTotal (hp : StrictMono p) : CochainComplex (ModuleCat.{u} k) ℤ :=
  FiniteColumnComplex.total (columns k A Q Z p) (tensorHorizontal k A Q Z p hp)
end LittleFinitistic.ComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBalancedCongruence ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.BalancedTensor
universe u
variable {k A M M' N N' : Type u} [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
variable [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M'] [IsScalarTower k Aᵐᵒᵖ M']
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']

/-- Actual balanced tensor congruence under module equivalences in both factors. -/
public def congr (e : M ≃ₗ[Aᵐᵒᵖ] M') (f : N ≃ₗ[A] N') : Tensor k A M N ≃ₗ[k] Tensor k A M' N' where
  __ := bimap (k := k) e.toLinearMap f.toLinearMap
  invFun := bimap (k := k) e.symm.toLinearMap f.symm.toLinearMap
  left_inv x := by
    change bimap e.symm.toLinearMap f.symm.toLinearMap (bimap e.toLinearMap f.toLinearMap x) = x
    induction x using BalancedTensor.induction_on with
    | hz => simp only [map_zero]
    | ht m n => simp only [bimap_mk,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    | ha x y hx hy => simp only [map_add,hx,hy]
  right_inv x := by
    change bimap e.toLinearMap f.toLinearMap (bimap e.symm.toLinearMap f.symm.toLinearMap x) = x
    induction x using BalancedTensor.induction_on with
    | hz => simp only [map_zero]
    | ht m n => simp only [bimap_mk,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    | ha x y hx hy => simp only [map_add,hx,hy]
end LittleFinitistic.BalancedTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleTensorTerms ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleComplexTensor
universe u
variable (k S A : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} A) ℤ)

public abbrev rightComplex : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ :=
  ((ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight (R := k) (A := S) (B := Aᵐᵒᵖ)).toRingHom).mapHomologicalComplex (.up ℤ)).obj Q

public abbrev term (p q : ℤ) := LeftTensor k A S (BimoduleCoefficients k S A (Q.X p)) (ComplexTensor.leftTerm k A Z q)

/-- Both actual term maps with the outside left action retained. -/
public def map {p p' q q' : ℤ} (f : Q.X p ⟶ Q.X p') (g : Z.X q ⟶ Z.X q') :
    term k S A Q Z p q →ₗ[S] term k S A Q Z p' q' :=
  LeftTensor.bimap (BimoduleCoefficients.map k S A f) (BimoduleCoefficients.map_left k S A f) g.hom

/-- Forgetting the outside action gives exactly the previous balanced tensor term. -/
public def forgetEquiv (p q : ℤ) : term k S A Q Z p q ≃ₗ[k]
    ComplexTensor.term k A (rightComplex k S A Q) Z p q := by
  let e : BimoduleCoefficients k S A (Q.X p) ≃ₗ[Aᵐᵒᵖ]
      ComplexTensor.rightTerm k A (rightComplex k S A Q) p := LinearEquiv.refl _ _
  exact BalancedTensor.congr (k := k) e (LinearEquiv.refl A (ComplexTensor.leftTerm k A Z q))

/-- The retained-action map has precisely the same underlying balanced map. -/
theorem forget_map {p p' q q' : ℤ} (f : Q.X p ⟶ Q.X p') (g : Z.X q ⟶ Z.X q') :
    (forgetEquiv k S A Q Z p' q').toLinearMap.comp ((map k S A Q Z f g).restrictScalars k) =
      (ComplexTensor.map k A (rightComplex k S A Q) Z
        ((ModuleCat.restrictScalars (Algebra.TensorProduct.includeRight (R := k) (A := S) (B := Aᵐᵒᵖ)).toRingHom).map f) g).comp
        (forgetEquiv k S A Q Z p q).toLinearMap := by
  apply BalancedTensor.ext
  intro x y
  rfl
end LittleFinitistic.BimoduleComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleTensorTotal ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleComplexTensor
universe u
variable (k S A : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} A) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

public abbrev totalTerm (n : ℤ) := ∀ i : Fin l, term k S A Q Z (p i) (n + -(p i))

public def forgetTotalEquiv (n : ℤ) : totalTerm k S A Q Z p n ≃ₗ[k]
    FiniteColumnComplex.term (ComplexTensor.columns k A (rightComplex k S A Q) Z p) n :=
  LinearEquiv.piCongrRight (fun i => forgetEquiv k S A Q Z (p i) (n + -(p i)))

/-- The horizontal arrow map retains its left action and exact degree transport. -/
public def entry (n : ℤ) (i j : Fin l) : term k S A Q Z (p i) (n + -(p i)) →ₗ[S]
    term k S A Q Z (p j) ((n+1) + -(p j)) :=
  if h : p i + 1 = p j then map k S A Q Z (Q.d (p i) (p j))
    (eqToHom (congrArg Z.X (by omega))) else 0

/-- The actual signed differential, now linear for the outside algebra. -/
public def differential (n : ℤ) : totalTerm k S A Q Z p n →ₗ[S] totalTerm k S A Q Z p (n+1) :=
  LinearMap.pi (fun j =>
    ((-(p j)).negOnePow • map k S A Q Z (𝟙 (Q.X (p j)))
      (Z.d (n + -(p j)) ((n+1) + -(p j)))).comp (LinearMap.proj j) +
    ∑ i : Fin l, (entry k S A Q Z p n i j).comp (LinearMap.proj i))

theorem forget_entry (n : ℤ) (i j : Fin l) (z : term k S A Q Z (p i) (n + -(p i))) :
    forgetEquiv k S A Q Z (p j) ((n+1) + -(p j)) (entry k S A Q Z p n i j z) =
      ComplexTensor.entry k A (rightComplex k S A Q) Z p n i j
        (forgetEquiv k S A Q Z (p i) (n + -(p i)) z) := by
  unfold entry ComplexTensor.entry
  split_ifs with h
  · exact congrArg (fun f => f z) (forget_map k S A Q Z (Q.d (p i) (p j))
      (eqToHom (congrArg Z.X (show n + -(p i) = (n+1) + -(p j) by omega))))
  · exact map_zero _

/-- Forgetting the outside action gives exactly the previously verified signed differential. -/
theorem forget_differential (n : ℤ) (z : totalTerm k S A Q Z p n) :
    forgetTotalEquiv k S A Q Z p (n+1) (differential k S A Q Z p n z) =
      (FiniteColumnComplex.totalDifferential (ComplexTensor.columns k A (rightComplex k S A Q) Z p)
        (ComplexTensor.tensorHorizontal k A (rightComplex k S A Q) Z p hp)).d n
        (forgetTotalEquiv k S A Q Z p n z) := by
  funext j
  change forgetEquiv k S A Q Z (p j) ((n+1) + -(p j))
      ((differential k S A Q Z p n z) j) = _
  simp only [forgetTotalEquiv,differential,
    LinearMap.pi_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearMap.sum_apply,FiniteColumnComplex.totalDifferential,ComplexTensor.tensorHorizontal,
    FiniteColumnComplex.diagonal_apply,Pi.add_apply,ComplexTensor.matrix_apply]
  simp only [map_add,map_sum,LinearMap.smul_apply,ComplexTensor.column_d]
  apply congrArg₂ (· + ·)
  · change forgetEquiv k S A Q Z (p j) ((n+1) + -(p j))
        ((((-(p j)).negOnePow : ℤ)) •
          (map k S A Q Z (𝟙 (Q.X (p j))) (Z.d (n + -(p j)) ((n+1) + -(p j))) (z j))) =
      (((-(p j)).negOnePow : ℤ)) •
        (ComplexTensor.map k A (rightComplex k S A Q) Z (𝟙 ((rightComplex k S A Q).X (p j)))
          (Z.d (n + -(p j)) ((n+1) + -(p j)))
          (forgetEquiv k S A Q Z (p j) (n + -(p j)) (z j)))
    rw [map_zsmul]
    congr 1
    exact congrArg (fun f => f (z j)) (forget_map k S A Q Z (𝟙 (Q.X (p j)))
      (Z.d (n + -(p j)) ((n+1) + -(p j))))
  · apply Finset.sum_congr rfl
    intro i _
    exact forget_entry k S A Q Z p n i j (z i)

include hp in
theorem differential_square (n : ℤ) :
    (differential k S A Q Z p (n+1)).comp (differential k S A Q Z p n) = 0 := by
  apply LinearMap.ext
  intro z
  apply (forgetTotalEquiv k S A Q Z p ((n+1)+1)).injective
  change forgetTotalEquiv k S A Q Z p ((n+1)+1)
      (differential k S A Q Z p (n+1) (differential k S A Q Z p n z)) = _
  rw [forget_differential k S A Q Z p hp,forget_differential k S A Q Z p hp,LinearMap.zero_apply,map_zero]
  exact congrArg (fun f => f (forgetTotalEquiv k S A Q Z p n z))
    ((FiniteColumnComplex.totalDifferential (ComplexTensor.columns k A (rightComplex k S A Q) Z p)
      (ComplexTensor.tensorHorizontal k A (rightComplex k S A Q) Z p hp)).square n)

/-- Actual signed finite tensor total in modules over the outside algebra. -/
public def total : CochainComplex (ModuleCat.{u} S) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of S (totalTerm k S A Q Z p n))
    (fun n => ModuleCat.ofHom (differential k S A Q Z p n))
    (fun n => ModuleCat.hom_ext (differential_square k S A Q Z p hp n))
end LittleFinitistic.BimoduleComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleTotalForget ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleComplexTensor
universe u
variable (k S A : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} A) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

public abbrev forgetTotal : CochainComplex (ModuleCat.{u} k) ℤ :=
  ((ModuleCat.restrictScalars (algebraMap k S)).mapHomologicalComplex (.up ℤ)).obj (total k S A Q Z p hp)

public def forgetTermIso (n : ℤ) : (forgetTotal k S A Q Z p hp).X n ≅
    (ComplexTensor.finiteTotal k A (rightComplex k S A Q) Z p hp).X n := by
  let e : (forgetTotal k S A Q Z p hp).X n ≃ₗ[k] totalTerm k S A Q Z p n :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        have h (y : totalTerm k S A Q Z p n) : (algebraMap k S r) • y = r • y :=
          algebraMap_smul S r y
        exact h x }
  exact (e.trans (forgetTotalEquiv k S A Q Z p n)).toModuleIso

/-- The genuine outside-action total forgets to the actual previously verified k-total. -/
public def forgetTotalIso : forgetTotal k S A Q Z p hp ≅
    ComplexTensor.finiteTotal k A (rightComplex k S A Q) Z p hp :=
  HomologicalComplex.Hom.isoOfComponents (forgetTermIso k S A Q Z p hp) (by
    intro n m h
    change n+1=m at h
    subst m
    have h₁ : (total k S A Q Z p hp).d n (n+1) = ModuleCat.ofHom (differential k S A Q Z p n) :=
      CochainComplex.of_d (fun n => ModuleCat.of S (totalTerm k S A Q Z p n))
        (fun n => ModuleCat.ofHom (differential k S A Q Z p n)) n
    have h₂ : (ComplexTensor.finiteTotal k A (rightComplex k S A Q) Z p hp).d n (n+1) =
        ModuleCat.ofHom ((FiniteColumnComplex.totalDifferential
          (ComplexTensor.columns k A (rightComplex k S A Q) Z p)
          (ComplexTensor.tensorHorizontal k A (rightComplex k S A Q) Z p hp)).d n) :=
      CochainComplex.of_d (fun n => ModuleCat.of k
        (FiniteColumnComplex.term (ComplexTensor.columns k A (rightComplex k S A Q) Z p) n))
        (fun n => ModuleCat.ofHom ((FiniteColumnComplex.totalDifferential
          (ComplexTensor.columns k A (rightComplex k S A Q) Z p)
          (ComplexTensor.tensorHorizontal k A (rightComplex k S A Q) Z p hp)).d n)) n
    change (forgetTermIso k S A Q Z p hp n).hom ≫ _ =
      (ModuleCat.restrictScalars (algebraMap k S)).map ((total k S A Q Z p hp).d n (n+1)) ≫
        (forgetTermIso k S A Q Z p hp (n+1)).hom
    rw [h₁,h₂]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (forget_differential k S A Q Z p hp n z).symm)
end LittleFinitistic.BimoduleComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFiniteTotalMaps ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.FiniteColumnComplex
universe u
variable {R : Type u} [Ring R] {l : ℕ}
variable (K L : Fin l → CochainComplex (ModuleCat.{u} R) ℤ)
variable (δ : Differential K) (ε : Differential L)
variable (f : ∀ i, K i ⟶ L i)

/-- The degreewise map between the actual finite sums of columns. -/
public def componentMap (n : ℤ) : term K n →ₗ[R] term L n :=
  LinearMap.pi (fun i => ((f i).f n).hom.comp (LinearMap.proj i))

@[simp] theorem componentMap_apply (n : ℤ) (z : term K n) (i : Fin l) :
    componentMap K L f n z i = ((f i).f n).hom (z i) := rfl

/-- A compatible family of column maps gives an actual map of total complexes. -/
public def complexMap (hc : ∀ n,
    (ε.d n).comp (componentMap K L f n) = (componentMap K L f (n+1)).comp (δ.d n)) :
    complex K δ ⟶ complex L ε where
  f n := ModuleCat.ofHom (componentMap K L f n)
  comm' n m h := by
    change n+1=m at h
    subst m
    rw [complex_d,complex_d]
    apply ModuleCat.hom_ext
    exact hc n
end LittleFinitistic.FiniteColumnComplex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorInputMaps ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ComplexTensor
open BalancedTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
variable {Z Z' : CochainComplex (ModuleCat.{u} A) ℤ} (f : Z ⟶ Z')

/-- The actual map induced by an input chain map in a single balanced tensor term. -/
public def inputMap (p q : ℤ) : term k A Q Z p q →ₗ[k] term k A Q Z' p q :=
  bimap (k := k) (M := rightTerm k A Q p) (M' := rightTerm k A Q p)
    (N := leftTerm k A Z q) (N' := leftTerm k A Z' q) LinearMap.id (f.f q).hom

/-- Input chain maps act on the signed columns by the actual shifted tensor functor. -/
public def columnMap (p : ℤ) : column k A Q Z p ⟶ column k A Q Z' p :=
  (shiftFunctor _ (-p)).map
    (((fixedTensorFunctor k A (rightTerm k A Q p)).mapHomologicalComplex (.up ℤ)).map f)

@[simp] theorem columnMap_f (p n : ℤ) :
    ((columnMap k A Q f p).f n).hom = inputMap k A Q f p (n + -p) := by
  apply BalancedTensor.ext
  intro x y
  rfl

theorem inputMap_transport {q q' : ℤ} (h : q=q') :
    eqToHom (congrArg Z.X h) ≫ f.f q' = f.f q ≫ eqToHom (congrArg Z'.X h) := by
  subst q'
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]

/-- The horizontal tensor differential is natural in the arbitrary input complex. -/
theorem horizontal_inputMap (n p p' : ℤ) (h : p+1=p') :
    (horizontal k A Q Z' n p p' h).comp (inputMap k A Q f p (n + -p)) =
      (inputMap k A Q f p' ((n+1) + -p')).comp (horizontal k A Q Z n p p' h) := by
  unfold horizontal inputMap map
  erw [bimap_comp,bimap_comp,LinearMap.comp_id]
  congr 1
  have hn := inputMap_transport A f (show n + -p = (n+1) + -p' by omega)
  exact congrArg ModuleCat.Hom.hom hn.symm

variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

theorem entry_inputMap (n : ℤ) (i j : Fin l) :
    (entry k A Q Z' p n i j).comp (inputMap k A Q f (p i) (n + -(p i))) =
      (inputMap k A Q f (p j) ((n+1) + -(p j))).comp (entry k A Q Z p n i j) := by
  unfold entry
  split_ifs with h
  · exact horizontal_inputMap k A Q f n (p i) (p j) h
  · simp only [LinearMap.zero_comp,LinearMap.comp_zero]

/-- The full horizontal matrix commutes with the actual input map. -/
theorem matrix_inputMap (n : ℤ) :
    (matrix k A Q Z' p n).comp
      (FiniteColumnComplex.componentMap (columns k A Q Z p) (columns k A Q Z' p)
        (fun i => columnMap k A Q f (p i)) n) =
    (FiniteColumnComplex.componentMap (columns k A Q Z p) (columns k A Q Z' p)
      (fun i => columnMap k A Q f (p i)) (n+1)).comp (matrix k A Q Z p n) := by
  apply LinearMap.ext
  intro z
  funext j
  change matrix k A Q Z' p n
    (FiniteColumnComplex.componentMap (columns k A Q Z p) (columns k A Q Z' p)
      (fun i => columnMap k A Q f (p i)) n z) j =
      ((columnMap k A Q f (p j)).f (n+1)).hom (matrix k A Q Z p n z j)
  simp only [matrix_apply,FiniteColumnComplex.componentMap_apply,columnMap_f]
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun g => g (z i)) (entry_inputMap k A Q f p n i j)
end LittleFinitistic.ComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorTotalFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic
namespace FiniteColumnComplex
universe u
variable {R : Type u} [Ring R] {l : ℕ}
variable (K L : Fin l → CochainComplex (ModuleCat.{u} R) ℤ) (f : ∀ i, K i ⟶ L i)

theorem diagonal_componentMap (n : ℤ) :
    (diagonal L n).comp (componentMap K L f n) = (componentMap K L f (n+1)).comp (diagonal K n) := by
  apply LinearMap.ext
  intro z
  funext i
  exact congrArg (fun g => g.hom (z i)) ((f i).comm n (n+1))

end FiniteColumnComplex
namespace ComplexTensor
open BalancedTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
variable {Z Z' Z'' : CochainComplex (ModuleCat.{u} A) ℤ}
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

/-- Actual tensor total applied to an arbitrary chain map of input complexes. -/
public def finiteTotalMap (f : Z ⟶ Z') : finiteTotal k A Q Z p hp ⟶ finiteTotal k A Q Z' p hp :=
  FiniteColumnComplex.complexMap (columns k A Q Z p) (columns k A Q Z' p)
    (FiniteColumnComplex.totalDifferential _ (tensorHorizontal k A Q Z p hp))
    (FiniteColumnComplex.totalDifferential _ (tensorHorizontal k A Q Z' p hp))
    (fun i => columnMap k A Q f (p i)) (by
      intro n
      change (FiniteColumnComplex.diagonal (columns k A Q Z' p) n + matrix k A Q Z' p n).comp _ =
        (FiniteColumnComplex.componentMap _ _ (fun i => columnMap k A Q f (p i)) (n+1)).comp
          (FiniteColumnComplex.diagonal (columns k A Q Z p) n + matrix k A Q Z p n)
      rw [LinearMap.add_comp,LinearMap.comp_add,
        FiniteColumnComplex.diagonal_componentMap,matrix_inputMap])

@[simp] theorem finiteTotalMap_apply (f : Z ⟶ Z') (n : ℤ)
    (z : FiniteColumnComplex.term (columns k A Q Z p) n) (i : Fin l) :
    ((finiteTotalMap k A Q p hp f).f n).hom z i = inputMap k A Q f (p i) (n + -(p i)) (z i) := by
  change ((columnMap k A Q f (p i)).f n).hom (z i) = _
  rw [columnMap_f]
  rfl

@[simp] theorem inputMap_id (p q : ℤ) : inputMap k A Q (𝟙 Z) p q = LinearMap.id := by
  apply BalancedTensor.ext
  intro x y
  rfl

@[simp] theorem inputMap_comp (f : Z ⟶ Z') (g : Z' ⟶ Z'') (p q : ℤ) :
    (inputMap k A Q g p q).comp (inputMap k A Q f p q) = inputMap k A Q (f ≫ g) p q := by
  apply BalancedTensor.ext
  intro x y
  rfl

/-- The actual signed finite tensor total is a functor on all input complexes. -/
public def finiteTotalFunctor : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} k) ℤ where
  obj Z := finiteTotal k A Q Z p hp
  map f := finiteTotalMap k A Q p hp f
  map_id Z := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext i
    change ((finiteTotalMap k A Q p hp (𝟙 Z)).f n).hom z i = z i
    erw [finiteTotalMap_apply,inputMap_id,LinearMap.id_apply]
  map_comp f g := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext i
    change ((finiteTotalMap k A Q p hp (f ≫ g)).f n).hom z i =
      ((finiteTotalMap k A Q p hp g).f n).hom (((finiteTotalMap k A Q p hp f).f n).hom z) i
    erw [finiteTotalMap_apply,finiteTotalMap_apply,finiteTotalMap_apply]
    exact (congrArg (fun h => h (z i)) (inputMap_comp k A Q f g (p i) (n + -(p i)))).symm
end ComplexTensor
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleTotalMaps ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.BimoduleComplexTensor
universe u
variable (k S A : Type u) [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ)
variable {Z Z' : CochainComplex (ModuleCat.{u} A) ℤ} (f : Z ⟶ Z')
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

public def termInputMap (r q : ℤ) : term k S A Q Z r q →ₗ[S] term k S A Q Z' r q :=
  LeftTensor.bimap (N := ComplexTensor.leftTerm k A Z q) (N' := ComplexTensor.leftTerm k A Z' q)
    (BimoduleCoefficients.map k S A (𝟙 (Q.X r)))
    (BimoduleCoefficients.map_left k S A (𝟙 (Q.X r))) (f.f q).hom

theorem termInputMap_id (Z : CochainComplex (ModuleCat.{u} A) ℤ) (r q : ℤ) :
    termInputMap k S A Q (𝟙 Z) r q = LinearMap.id := by
  apply LinearMap.restrictScalars_injective k
  apply BalancedTensor.ext
  intro x y
  rfl

theorem termInputMap_comp {Z'' : CochainComplex (ModuleCat.{u} A) ℤ} (g : Z' ⟶ Z'') (r q : ℤ) :
    termInputMap k S A Q (f ≫ g) r q =
      (termInputMap k S A Q g r q).comp (termInputMap k S A Q f r q) := by
  apply LinearMap.restrictScalars_injective k
  apply BalancedTensor.ext
  intro x y
  rfl

public def totalInputMap (n : ℤ) : totalTerm k S A Q Z p n →ₗ[S] totalTerm k S A Q Z' p n :=
  LinearMap.pi (fun i => (termInputMap k S A Q f (p i) (n + -(p i))).comp (LinearMap.proj i))

/-- The retained-action input map is exactly the prior tensor map after forgetting. -/
theorem forget_totalInputMap (n : ℤ) (z : totalTerm k S A Q Z p n) :
    forgetTotalEquiv k S A Q Z' p n (totalInputMap k S A Q f p n z) =
      ((ComplexTensor.finiteTotalMap k A (rightComplex k S A Q) p hp f).f n).hom
        (forgetTotalEquiv k S A Q Z p n z) := by
  funext i
  rw [ComplexTensor.finiteTotalMap_apply]
  change forgetEquiv k S A Q Z' (p i) (n + -(p i))
      (termInputMap k S A Q f (p i) (n + -(p i)) (z i)) =
    ComplexTensor.inputMap k A (rightComplex k S A Q) f (p i) (n + -(p i))
      (forgetEquiv k S A Q Z (p i) (n + -(p i)) (z i))
  let L := (forgetEquiv k S A Q Z' (p i) (n + -(p i))).toLinearMap.comp
    ((termInputMap k S A Q f (p i) (n + -(p i))).restrictScalars k)
  let R := (ComplexTensor.inputMap k A (rightComplex k S A Q) f (p i) (n + -(p i))).comp
    (forgetEquiv k S A Q Z (p i) (n + -(p i))).toLinearMap
  change L (z i) = R (z i)
  induction z i using BalancedTensor.induction_on with
  | hz => exact L.map_zero.trans R.map_zero.symm
  | ht x y => rfl
  | ha x y hx hy =>
    exact (L.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (R.map_add x y).symm)

include hp in
theorem totalInputMap_comm (n : ℤ) :
    (differential k S A Q Z' p n).comp (totalInputMap k S A Q f p n) =
      (totalInputMap k S A Q f p (n+1)).comp (differential k S A Q Z p n) := by
  apply LinearMap.ext
  intro z
  apply (forgetTotalEquiv k S A Q Z' p (n+1)).injective
  change forgetTotalEquiv k S A Q Z' p (n+1)
      (differential k S A Q Z' p n (totalInputMap k S A Q f p n z)) =
    forgetTotalEquiv k S A Q Z' p (n+1)
      (totalInputMap k S A Q f p (n+1) (differential k S A Q Z p n z))
  rw [forget_differential k S A Q Z' p hp,forget_totalInputMap k S A Q f p hp,
    forget_totalInputMap k S A Q f p hp,forget_differential k S A Q Z p hp]
  have h := congrArg (fun g => g.hom (forgetTotalEquiv k S A Q Z p n z))
    ((ComplexTensor.finiteTotalMap k A (rightComplex k S A Q) p hp f).comm n (n+1))
  dsimp only [ComplexTensor.finiteTotal,FiniteColumnComplex.total] at h
  rw [FiniteColumnComplex.complex_d,FiniteColumnComplex.complex_d] at h
  exact h

/-- Actual chain maps of the outside-action tensor total. -/
public def totalMap : total k S A Q Z p hp ⟶ total k S A Q Z' p hp where
  f n := ModuleCat.ofHom (totalInputMap k S A Q f p n)
  comm' n m h := by
    change n+1=m at h
    subst m
    have h₁ : (total k S A Q Z p hp).d n (n+1) = ModuleCat.ofHom (differential k S A Q Z p n) :=
      CochainComplex.of_d (fun n => ModuleCat.of S (totalTerm k S A Q Z p n))
        (fun n => ModuleCat.ofHom (differential k S A Q Z p n)) n
    have h₂ : (total k S A Q Z' p hp).d n (n+1) = ModuleCat.ofHom (differential k S A Q Z' p n) :=
      CochainComplex.of_d (fun n => ModuleCat.of S (totalTerm k S A Q Z' p n))
        (fun n => ModuleCat.ofHom (differential k S A Q Z' p n)) n
    rw [h₁,h₂]
    apply ModuleCat.hom_ext
    exact totalInputMap_comm k S A Q f p hp n

theorem forgetTotalIso_natural :
    ((ModuleCat.restrictScalars (algebraMap k S)).mapHomologicalComplex (.up ℤ)).map
      (totalMap k S A Q f p hp) ≫ (forgetTotalIso k S A Q Z' p hp).hom =
    (forgetTotalIso k S A Q Z p hp).hom ≫
      ComplexTensor.finiteTotalMap k A (rightComplex k S A Q) p hp f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact forget_totalInputMap k S A Q f p hp n z
end LittleFinitistic.BimoduleComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryRestrictionHomology ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.RestrictionHomology
universe u v
variable {R S : Type u} [Ring R] [Ring S] (f : R →+* S)

theorem mapsExact (K : ShortComplex (ModuleCat.{u} S)) (hK : K.Exact) :
    (K.map (ModuleCat.restrictScalars f)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  exact hK

theorem preservesHomology : (ModuleCat.restrictScalars.{u} f).PreservesHomology :=
  CategoryTheory.Functor.preservesHomology_of_map_exact _ (mapsExact f)

theorem quasiIso_iff {I : Type v} {c : ComplexShape I}
    {K L : HomologicalComplex (ModuleCat.{u} S) c} (g : K ⟶ L) :
    QuasiIso (((ModuleCat.restrictScalars f).mapHomologicalComplex c).map g) ↔ QuasiIso g := by
  let := preservesHomology f
  exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology g (ModuleCat.restrictScalars f)
end LittleFinitistic.RestrictionHomology

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryConeQuasiIso ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K L : CochainComplex C ℤ} (f : K ⟶ L)

/-- The actual native mapping cone detects quasi-isomorphisms. -/
theorem quasiIso_iff_mappingCone_acyclic : QuasiIso f ↔ (CochainComplex.mappingCone f).Acyclic := by
  rw [← HomologicalComplex.mem_quasiIso_iff,
    ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished
    (CochainComplex.mappingCone.triangleh f) (HomotopyCategory.mappingCone_triangleh_distinguished f)).trans
    (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _)
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryConeCoordinates ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
namespace LittleFinitistic.ConeCoordinates
universe u
variable {R : Type u} [Ring R]
variable {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L)

/-- The native cone term in its actual two module coordinates. -/
public def coordinateIso (n : ℤ) : (CochainComplex.mappingCone f).X n ≅
    ModuleCat.of R (K.X (n+1) × L.X n) :=
  HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n+1) rfl ≪≫
    ModuleCat.biprodIsoProd (K.X (n+1)) (L.X n)

public def coordinateEquiv (n : ℤ) : (CochainComplex.mappingCone f).X n ≃ₗ[R] (K.X (n+1) × L.X n) :=
  (coordinateIso f n).toLinearEquiv

theorem coordinate_fst (n : ℤ) :
    (coordinateIso f n).hom ≫ ModuleCat.ofHom (LinearMap.fst R (K.X (n+1)) (L.X n)) =
      HomologicalComplex.homotopyCofiber.fstX f n (n+1) rfl := by
  unfold coordinateIso
  erw [Iso.trans_hom,Category.assoc,← ModuleCat.biprodIsoProd_inv_comp_fst,Iso.hom_inv_id_assoc]
  rfl

theorem coordinate_snd (n : ℤ) :
    (coordinateIso f n).hom ≫ ModuleCat.ofHom (LinearMap.snd R (K.X (n+1)) (L.X n)) =
      HomologicalComplex.homotopyCofiber.sndX f n := by
  unfold coordinateIso
  erw [Iso.trans_hom,Category.assoc,← ModuleCat.biprodIsoProd_inv_comp_snd,Iso.hom_inv_id_assoc]
  apply HomologicalComplex.homotopyCofiber.ext_from_X f (n+1) n rfl
  · erw [← Category.assoc, HomologicalComplex.homotopyCofiber.inlX_XIsoBiprod_hom,
      biprod.inl_snd, HomologicalComplex.homotopyCofiber.inlX_sndX]
  · erw [← Category.assoc, HomologicalComplex.homotopyCofiber.inrX_XIsoBiprod_hom,
      biprod.inr_snd, HomologicalComplex.homotopyCofiber.inrX_sndX]

/-- The first coordinate of the native cone differential carries its negative sign. -/
theorem differential_fst (n : ℤ) (z : (CochainComplex.mappingCone f).X n) :
    (coordinateEquiv f (n+1) (((CochainComplex.mappingCone f).d n (n+1)).hom z)).1 =
      -((K.d (n+1) ((n+1)+1)).hom (coordinateEquiv f n z).1) := by
  have hh := HomologicalComplex.homotopyCofiber.d_fstX f n (n+1) ((n+1)+1) rfl rfl
  rw [← coordinate_fst,← coordinate_fst] at hh
  exact congrArg (fun g => g.hom z) hh

/-- The second coordinate contains the input map and the target differential. -/
theorem differential_snd (n : ℤ) (z : (CochainComplex.mappingCone f).X n) :
    (coordinateEquiv f (n+1) (((CochainComplex.mappingCone f).d n (n+1)).hom z)).2 =
      (f.f (n+1)).hom (coordinateEquiv f n z).1 +
      (L.d n (n+1)).hom (coordinateEquiv f n z).2 := by
  have hh := HomologicalComplex.homotopyCofiber.d_sndX f n (n+1) rfl
  rw [← coordinate_snd,← coordinate_snd,← coordinate_fst] at hh
  exact congrArg (fun g => g.hom z) hh
end LittleFinitistic.ConeCoordinates

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFiniteConeReindex ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.FiniteColumnComplex
universe u
variable {R : Type u} [Ring R] {l : ℕ}
variable (K L : Fin l → CochainComplex (ModuleCat.{u} R) ℤ)
variable (δ : Differential K) (ε : Differential L)
variable (f : ∀ i, K i ⟶ L i)
variable (hc : ∀ n,
    (ε.d n).comp (componentMap K L f n) = (componentMap K L f (n+1)).comp (δ.d n))

public abbrev coneColumn (i : Fin l) := CochainComplex.mappingCone (f i)
public abbrev totalCone := CochainComplex.mappingCone (complexMap K L δ ε f hc)

/-- Distribution of a binary module product over the finite family of columns. -/
public def pairEquiv (n : ℤ) : (term K (n+1) × term L n) ≃ₗ[R] (∀ i, (K i).X (n+1) × (L i).X n) where
  toFun z i := (z.1 i,z.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reindex the actual cone of a total map into the actual cones of its column maps. -/
public def coneEquiv (n : ℤ) : (totalCone K L δ ε f hc).X n ≃ₗ[R] term (coneColumn K L f) n :=
  (ConeCoordinates.coordinateEquiv (complexMap K L δ ε f hc) n).trans
    ((pairEquiv K L n).trans
      (LinearEquiv.piCongrRight (fun i => (ConeCoordinates.coordinateEquiv (f i) n).symm)))

@[simp] theorem coneEquiv_coordinate (n : ℤ) (z : (totalCone K L δ ε f hc).X n) (i : Fin l) :
    ConeCoordinates.coordinateEquiv (f i) n (coneEquiv K L δ ε f hc n z i) =
      ((ConeCoordinates.coordinateEquiv (complexMap K L δ ε f hc) n z).1 i,
       (ConeCoordinates.coordinateEquiv (complexMap K L δ ε f hc) n z).2 i) := by
  exact (ConeCoordinates.coordinateEquiv (f i) n).apply_symm_apply _

@[simp] theorem coneEquiv_symm_coordinate (n : ℤ) (z : term (coneColumn K L f) n) (i : Fin l) :
    ((ConeCoordinates.coordinateEquiv (complexMap K L δ ε f hc) n ((coneEquiv K L δ ε f hc n).symm z)).1 i,
     (ConeCoordinates.coordinateEquiv (complexMap K L δ ε f hc) n ((coneEquiv K L δ ε f hc n).symm z)).2 i) =
      ConeCoordinates.coordinateEquiv (f i) n (z i) := by
  have hh := coneEquiv_coordinate K L δ ε f hc n ((coneEquiv K L δ ε f hc n).symm z) i
  rw [LinearEquiv.apply_symm_apply] at hh
  exact hh.symm

/-- Transport the genuine cone differential through this coordinate equivalence. -/
public def coneDifferential (n : ℤ) : term (coneColumn K L f) n →ₗ[R] term (coneColumn K L f) (n+1) :=
  (coneEquiv K L δ ε f hc (n+1)).toLinearMap.comp
    (((totalCone K L δ ε f hc).d n (n+1)).hom.comp (coneEquiv K L δ ε f hc n).symm.toLinearMap)

theorem coneDifferential_square (n : ℤ) :
    (coneDifferential K L δ ε f hc (n+1)).comp (coneDifferential K L δ ε f hc n) = 0 := by
  apply LinearMap.ext
  intro z
  change coneEquiv K L δ ε f hc ((n+1)+1)
    (((totalCone K L δ ε f hc).d (n+1) ((n+1)+1)).hom
      ((coneEquiv K L δ ε f hc (n+1)).symm
        (coneEquiv K L δ ε f hc (n+1)
          (((totalCone K L δ ε f hc).d n (n+1)).hom ((coneEquiv K L δ ε f hc n).symm z))))) = 0
  rw [LinearEquiv.symm_apply_apply]
  have hh := congrArg (fun g => g.hom ((coneEquiv K L δ ε f hc n).symm z))
    ((totalCone K L δ ε f hc).d_comp_d n (n+1) ((n+1)+1))
  change ((totalCone K L δ ε f hc).d (n+1) ((n+1)+1)).hom
    (((totalCone K L δ ε f hc).d n (n+1)).hom ((coneEquiv K L δ ε f hc n).symm z)) = 0 at hh
  rw [hh,map_zero]
end LittleFinitistic.FiniteColumnComplex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryFiniteConeTriangular ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.FiniteColumnComplex
universe u
variable {R : Type u} [Ring R] {l : ℕ}
variable (K L : Fin l → CochainComplex (ModuleCat.{u} R) ℤ)
variable (δ : Differential K) (ε : Differential L)
variable (f : ∀ i, K i ⟶ L i)
variable (hc : ∀ n,
    (ε.d n).comp (componentMap K L f n) = (componentMap K L f (n+1)).comp (δ.d n))

public abbrev coneSource (n : ℤ) (z : term (coneColumn K L f) n) : term K (n+1) :=
  fun i => (ConeCoordinates.coordinateEquiv (f i) n (z i)).1
public abbrev coneTarget (n : ℤ) (z : term (coneColumn K L f) n) : term L n :=
  fun i => (ConeCoordinates.coordinateEquiv (f i) n (z i)).2

theorem coneEquiv_symm_pair (n : ℤ) (z : term (coneColumn K L f) n) :
    ConeCoordinates.coordinateEquiv (complexMap K L δ ε f hc) n
      ((coneEquiv K L δ ε f hc n).symm z) = (coneSource K L f n z,coneTarget K L f n z) := by
  apply Prod.ext
  · funext i
    exact congrArg Prod.fst (coneEquiv_symm_coordinate K L δ ε f hc n z i)
  · funext i
    exact congrArg Prod.snd (coneEquiv_symm_coordinate K L δ ε f hc n z i)

/-- The conjugated genuine cone differential has the expected finite-column formula. -/
theorem coneDifferential_coordinate (n : ℤ) (z : term (coneColumn K L f) n) (i : Fin l) :
    ConeCoordinates.coordinateEquiv (f i) (n+1) (coneDifferential K L δ ε f hc n z i) =
      (-(δ.d (n+1) (coneSource K L f n z)) i,
       ((f i).f (n+1)).hom (coneSource K L f n z i) + (ε.d n (coneTarget K L f n z)) i) := by
  change ConeCoordinates.coordinateEquiv (f i) (n+1)
    (coneEquiv K L δ ε f hc (n+1)
      (((totalCone K L δ ε f hc).d n (n+1)).hom ((coneEquiv K L δ ε f hc n).symm z)) i) = _
  rw [coneEquiv_coordinate,ConeCoordinates.differential_fst,ConeCoordinates.differential_snd,
    coneEquiv_symm_pair]
  simp only [complex_d_hom]
  rfl

/-- The cone of a componentwise total map is triangular with the actual column cones on its diagonal. -/
public def coneTriangular : Differential (coneColumn K L f) where
  d := coneDifferential K L δ ε f hc
  square := coneDifferential_square K L δ ε f hc
  triangular n i z hz := by
    apply (ConeCoordinates.coordinateEquiv (f i) (n+1)).injective
    rw [coneDifferential_coordinate]
    have hSource : ∀ j : Fin l, j.val < i.val → coneSource K L f n z j = 0 := by
      intro j hj
      simp only [coneSource,hz j hj,map_zero,Prod.fst_zero]
    have hTarget : ∀ j : Fin l, j.val < i.val → coneTarget K L f n z j = 0 := by
      intro j hj
      simp only [coneTarget,hz j hj,map_zero,Prod.snd_zero]
    rw [δ.triangular (n+1) i _ hSource,ε.triangular n i _ hTarget]
    apply Prod.ext
    · exact (ConeCoordinates.differential_fst (f i) n (z i)).symm
    · exact (ConeCoordinates.differential_snd (f i) n (z i)).symm

/-- The triangular cone model is isomorphic to the native cone, not an assumed cone replacement. -/
public def coneIso : totalCone K L δ ε f hc ≅ complex (coneColumn K L f) (coneTriangular K L δ ε f hc) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (coneEquiv K L δ ε f hc n).toModuleIso) (by
    intro n m h
    change n+1=m at h
    subst m
    rw [complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change coneEquiv K L δ ε f hc (n+1)
      (((totalCone K L δ ε f hc).d n (n+1)).hom
        ((coneEquiv K L δ ε f hc n).symm (coneEquiv K L δ ε f hc n z))) =
      coneEquiv K L δ ε f hc (n+1) (((totalCone K L δ ε f hc).d n (n+1)).hom z)
    rw [LinearEquiv.symm_apply_apply])

/-- Quasi-isomorphisms in every column induce a quasi-isomorphism of the actual finite totals. -/
theorem complexMap_quasiIso [∀ i, QuasiIso (f i)] : QuasiIso (complexMap K L δ ε f hc) := by
  apply (LittleFinitistic.quasiIso_iff_mappingCone_acyclic _).mpr
  have ha := acyclic (coneColumn K L f) (coneTriangular K L δ ε f hc)
    (fun i => (LittleFinitistic.quasiIso_iff_mappingCone_acyclic (f i)).mp inferInstance)
  intro n
  exact (exactAt_iff_of_quasiIsoAt (coneIso K L δ ε f hc).hom n).mpr (ha n)
end LittleFinitistic.FiniteColumnComplex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinarySignedExactness ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic
universe u
variable {R E F G : Type u} [Ring R]
variable [AddCommGroup E] [Module R E]
variable [AddCommGroup F] [Module R F]
variable [AddCommGroup G] [Module R G]

/-- Multiplying both differentials by an integer unit preserves exactness. -/
theorem exact_units_smul (u : ℤˣ) (f : E →ₗ[R] F) (g : F →ₗ[R] G)
    (h : Function.Exact f g) : Function.Exact (u • f) (u • g) := by
  intro z
  constructor
  · intro hz
    have hg : g z = 0 := by
      have hh := congrArg (fun x : G => u⁻¹ • x) hz
      simpa only [LinearMap.smul_apply,smul_smul,inv_mul_cancel,one_smul,smul_zero] using hh
    obtain ⟨y,hy⟩ := (h z).mp hg
    refine ⟨u⁻¹ • y, ?_⟩
    change u • f ((↑(u⁻¹) : ℤ) • y) = z
    rw [map_zsmul]
    change u • (u⁻¹ • f y) = z
    rw [smul_smul,mul_inv_cancel,one_smul,hy]
  · rintro ⟨y,rfl⟩
    have hg : g (f y) = 0 := (h (f y)).mpr ⟨y,rfl⟩
    change u • g ((↑u : ℤ) • f y) = 0
    rw [map_zsmul,hg,smul_zero,smul_zero]
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorColumnAcyclic ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ComplexTensor
open BalancedTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} A) ℤ)

@[simp] theorem map_id_left {p q q' : ℤ} (g : Z.X q ⟶ Z.X q') :
    map k A Q Z (𝟙 (Q.X p)) g =
      @mapRightTo k A (rightTerm k A Q p) (leftTerm k A Z q) (leftTerm k A Z q')
        _ _ _ _ _ _ _ _ _ (scalarLeftTower k A (Z.X q))
        _ _ _ (scalarLeftTower k A (Z.X q')) g.hom := by
  apply BalancedTensor.ext
  intro x y
  rfl

/-- A signed tensor column for an actual projective right term preserves acyclicity. -/
theorem column_acyclic (p : ℤ) [Module.Projective Aᵐᵒᵖ (rightTerm k A Q p)]
    (hZ : Z.Acyclic) : (column k A Q Z p).Acyclic := by
  intro n
  have hh := (HomologicalComplex.exactAt_iff' Z ((n-1) + -p) (n + -p) ((n+1) + -p)
    (by simp; omega)
    (by simp; omega)).mp (hZ (n + -p))
  have hex : Function.Exact
      ((Z.d ((n-1) + -p) (n + -p)).hom : leftTerm k A Z ((n-1) + -p) →ₗ[A] leftTerm k A Z (n + -p))
      ((Z.d (n + -p) ((n+1) + -p)).hom : leftTerm k A Z (n + -p) →ₗ[A] leftTerm k A Z ((n+1) + -p)) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hh
  have ht := @projectiveTensor_exact k A (rightTerm k A Q p) _ _ _ _ _ _ _
    (leftTerm k A Z ((n-1) + -p)) (leftTerm k A Z (n + -p)) (leftTerm k A Z ((n+1) + -p))
    _ _ _ (scalarLeftTower k A (Z.X ((n-1) + -p)))
    _ _ _ (scalarLeftTower k A (Z.X (n + -p)))
    _ _ _ (scalarLeftTower k A (Z.X ((n+1) + -p))) _
    (Z.d ((n-1) + -p) (n + -p)).hom (Z.d (n + -p) ((n+1) + -p)).hom hex
  have hs := exact_units_smul (-p).negOnePow _ _ ht
  apply (HomologicalComplex.exactAt_iff' _ (n-1) n (n+1) (by simp) (by simp)).2
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ (z : term k A Q Z p (n + -p)),
    ((column k A Q Z p).d n (n+1)).hom z = 0 →
    ∃ w : term k A Q Z p ((n-1) + -p), ((column k A Q Z p).d (n-1) n).hom w = z
  simp only [column_d,map_id_left]
  exact fun z hz => (hs z).mp hz
end LittleFinitistic.ComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryChainResolution ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k : Type u} [Field k] {l : ℕ}
namespace ChainAlgebra

@[simp] theorem arrow_mul (i : Fin l) (x : ChainAlgebra k l) :
    arrow k l i * x = x.1 i.castSucc • arrow k l i := by
  apply Prod.ext <;> funext j
  · change (0:k) * x.1 j = x.1 i.castSucc * 0
    simp
  · change 0 * x.2 j + (Pi.single i 1 : Fin l → k) j * x.1 j.castSucc =
      x.1 i.castSucc * (Pi.single i 1 : Fin l → k) j
    by_cases h : j = i <;> simp [h]

@[simp] theorem smul_diagonal (c : k) (x : ChainAlgebra k l) (i : Fin (l+1)) :
    (c • x).1 i = c * x.1 i := rfl
@[simp] theorem smul_radical (c : k) (x : ChainAlgebra k l) (i : Fin l) :
    (c • x).2 i = c * x.2 i := rfl
@[simp] theorem vertex_diagonal (i j : Fin (l+1)) :
    (vertex k l i).1 j = (Pi.single i 1 : Fin (l+1) → k) j := rfl
@[simp] theorem arrow_diagonal (i : Fin l) (j : Fin (l+1)) :
    (arrow k l i).1 j = 0 := rfl
@[simp] theorem arrow_radical (i j : Fin l) :
    (arrow k l i).2 j = (Pi.single i 1 : Fin l → k) j := rfl

/-- The two displayed coordinates of each noninitial right projective. -/
theorem vertex_succ_mul (i : Fin l) (x : ChainAlgebra k l) :
    vertex k l i.succ * x = x.1 i.succ • vertex k l i.succ + x.2 i • arrow k l i := by
  rw [add_eq, smul_eq, smul_eq]
  apply Prod.ext <;> funext j
  · change (Pi.single i.succ 1 : Fin (l+1) → k) j * x.1 j =
      x.1 i.succ * (Pi.single i.succ 1 : Fin (l+1) → k) j + x.2 i * 0
    by_cases h : j = i.succ <;> simp [h]
  · change (Pi.single i.succ 1 : Fin (l+1) → k) j.succ * x.2 j + 0 * x.1 j.castSucc =
      x.1 i.succ * 0 + x.2 i * (Pi.single i 1 : Fin l → k) j
    by_cases h : j = i
    · subst j; simp
    · have hs : j.succ ≠ i.succ := fun e => h (Fin.succ_injective _ e)
      simp [h, hs]

/-- The initial projective has no radical coordinate. -/
theorem vertex_zero_mul (x : ChainAlgebra k l) :
    vertex k l 0 * x = x.1 0 • vertex k l 0 := by
  rw [smul_eq]
  apply Prod.ext <;> funext j
  · change (Pi.single 0 1 : Fin (l+1) → k) j * x.1 j =
      x.1 0 * (Pi.single 0 1 : Fin (l+1) → k) j
    by_cases h : j = 0 <;> simp [h]
  · change (Pi.single 0 1 : Fin (l+1) → k) j.succ * x.2 j + 0 * x.1 j.castSucc = x.1 0 * 0
    simp

/-- Actual right projectives in the source resolution. -/
public abbrev rightTerm (i : Fin (l+1)) := IdempotentTensor.rightIdeal (vertex k l i)

public def leftMultiply (x : ChainAlgebra k l) : ChainAlgebra k l →ₗ[(ChainAlgebra k l)ᵐᵒᵖ] ChainAlgebra k l where
  toFun y := x*y
  map_add' := mul_add x
  map_smul' r y := (mul_assoc x y r.unop).symm

public def retract (i : Fin (l+1)) : ChainAlgebra k l →ₗ[(ChainAlgebra k l)ᵐᵒᵖ] rightTerm (k := k) i :=
  (leftMultiply (vertex k l i)).codRestrict _ (fun x => by
    change vertex k l i * (vertex k l i * x) = vertex k l i * x
    rw [← mul_assoc, vertex_idempotent])

public def rightRegularEquiv : (ChainAlgebra k l)ᵐᵒᵖ ≃ₗ[(ChainAlgebra k l)ᵐᵒᵖ] ChainAlgebra k l where
  toFun := MulOpposite.unop
  invFun := MulOpposite.op
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rightTerm_projective (i : Fin (l+1)) :
    Module.Projective (ChainAlgebra k l)ᵐᵒᵖ (rightTerm (k := k) i) := by
  let : Module.Projective (ChainAlgebra k l)ᵐᵒᵖ (ChainAlgebra k l) := Module.Projective.of_equiv rightRegularEquiv
  apply Module.Projective.of_split (rightTerm (k := k) i).subtype (retract i)
  ext x
  exact x.property

/-- The differential is actual left multiplication by the source arrow. -/
public def resolutionMap (i : Fin l) : rightTerm (k := k) i.castSucc →ₗ[(ChainAlgebra k l)ᵐᵒᵖ] rightTerm (k := k) i.succ :=
  ((leftMultiply (arrow k l i)).comp (rightTerm (k := k) i.castSucc).subtype).codRestrict _ (fun x => by
    change vertex k l i.succ * (arrow k l i * x.val) = arrow k l i * x.val
    rw [← mul_assoc, vertex_target_arrow])

@[simp] theorem resolutionMap_value (i : Fin l) (x : rightTerm (k := k) i.castSucc) :
    (resolutionMap (k := k) i x).val = x.val.1 i.castSucc • arrow k l i := arrow_mul i x.val

/-- This is the explicit two-coordinate expansion, not a dimension argument. -/
theorem rightTerm_succ_expansion (i : Fin l) (x : rightTerm (k := k) i.succ) :
    x.val = x.val.1 i.succ • vertex k l i.succ + x.val.2 i • arrow k l i := by
  rw [← vertex_succ_mul]
  exact x.property.symm

/-- The source's resolution differentials square to zero. -/
theorem resolutionMap_square (i : ℕ) (hi : i+1 < l) :
    (resolutionMap (k := k) (⟨i+1,hi⟩ : Fin l)).comp
      (resolutionMap (k := k) (⟨i,by omega⟩ : Fin l)) = 0 := by
  ext x
  change arrow k l ⟨i+1,hi⟩ * (arrow k l ⟨i,by omega⟩ * x.val) = 0
  rw [← mul_assoc, arrow_mul_arrow, zero_mul]

theorem resolutionMap_zero_iff (i : Fin l) (x : rightTerm (k := k) i.castSucc) :
    resolutionMap (k := k) i x = 0 ↔ x.val.1 i.castSucc = 0 := by
  constructor
  · intro h
    have hr := congrArg (fun y : rightTerm (k := k) i.succ => y.val.2 i) h
    rw [resolutionMap_value, smul_radical, arrow_radical] at hr
    simpa using hr
  · intro h
    apply Subtype.ext
    rw [resolutionMap_value, h, zero_smul]
    rfl

/-- Exact description of the image: the one-dimensional radical in the next term. -/
theorem resolutionMap_range (i : Fin l) (x : rightTerm (k := k) i.succ) :
    (∃ y, resolutionMap (k := k) i y = x) ↔ x.val.1 i.succ = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [resolutionMap_value, smul_diagonal, arrow_diagonal, mul_zero]
  · intro hx
    let y : rightTerm (k := k) i.castSucc := ⟨x.val.2 i • vertex k l i.castSucc, by
      change vertex k l i.castSucc * (x.val.2 i • vertex k l i.castSucc) =
        x.val.2 i • vertex k l i.castSucc
      rw [mul_smul_comm, vertex_idempotent]⟩
    refine ⟨y, ?_⟩
    apply Subtype.ext
    rw [resolutionMap_value]
    have hy : y.val.1 i.castSucc = x.val.2 i := by
      dsimp [y]
      simp
    rw [hy]
    have he := rightTerm_succ_expansion i x
    rw [hx, zero_smul, zero_add] at he
    exact he.symm

/-- Exactness at every interior projective, with no assumed resolution predicate. -/
theorem resolution_exact (i : ℕ) (hi : i+1 < l)
    (x : rightTerm (k := k) (⟨i+1,by omega⟩ : Fin (l+1))) :
    resolutionMap (k := k) (⟨i+1,hi⟩ : Fin l) x = 0 ↔
      ∃ y : rightTerm (k := k) (⟨i,by omega⟩ : Fin (l+1)), resolutionMap (k := k) (⟨i,by omega⟩ : Fin l) y = x := by
  exact (resolutionMap_zero_iff (⟨i+1,hi⟩ : Fin l) x).trans
    (resolutionMap_range (⟨i,by omega⟩ : Fin l) x).symm

/-- Injectivity of the first nonzero differential in the resolution. -/
theorem resolution_first_injective (hl : 0 < l) :
    Function.Injective (resolutionMap (k := k) (⟨0,hl⟩ : Fin l)) := by
  intro x y hxy
  have hx : resolutionMap (k := k) (⟨0,hl⟩ : Fin l) (x-y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hz := (resolutionMap_zero_iff _ (x-y)).mp hx
  have he := vertex_zero_mul (x-y).val
  have hp : vertex k l 0 * (x-y).val = (x-y).val := (x-y).property
  change (x-y).val.1 0 = 0 at hz
  rw [hp, hz, zero_smul] at he
  have hsub : x-y = 0 := Subtype.ext he
  exact sub_eq_zero.mp hsub
end ChainAlgebra
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTerminalResolution ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.OrdinarySimulation
universe u
variable (k : Type u) [Field k] (l : ℕ)

/-- W is the genuine terminal right simple, via the terminal character. -/
public def TerminalSimple := k
namespace TerminalSimple
public instance : AddCommGroup (TerminalSimple k) := inferInstanceAs (AddCommGroup k)
public instance : Module k (TerminalSimple k) := inferInstanceAs (Module k k)
public instance : Module (ChainAlgebra k l)ᵐᵒᵖ (TerminalSimple k) :=
  Module.compHom k (ChainAlgebra.terminalCharacter k l).toRingHom.op
end TerminalSimple

namespace ChainAlgebra
/-- The augmentation of the terminal right projective. -/
public def augmentation : rightTerm (k := k) (Fin.last l) →ₗ[(ChainAlgebra k l)ᵐᵒᵖ] TerminalSimple k where
  toFun x := x.val.1 (Fin.last l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem augmentation_zero_iff (x : rightTerm (k := k) (Fin.last l)) :
    augmentation k l x = 0 ↔ x.val.1 (Fin.last l) = 0 := Iff.rfl

theorem augmentation_surjective : Function.Surjective (augmentation k l) := by
  intro w
  let x : rightTerm (k := k) (Fin.last l) := ⟨(show k from w) • vertex k l (Fin.last l), by
    change vertex k l (Fin.last l) * ((show k from w) • vertex k l (Fin.last l)) =
      (show k from w) • vertex k l (Fin.last l)
    rw [mul_smul_comm, vertex_idempotent]⟩
  refine ⟨x, ?_⟩
  change ((show k from w) • vertex k l (Fin.last l)).1 (Fin.last l) = (show k from w)
  rw [smul_diagonal, vertex_diagonal]
  simp only [Pi.single_eq_same]
  exact @mul_one k _ w

/-- Exactness at the augmentation for every positive chain length. -/
theorem augmentation_exact (x : rightTerm (k := k) (Fin.last (l+1))) :
    augmentation k (l+1) x = 0 ↔
      ∃ y, resolutionMap (k := k) (Fin.last l) y = x := by
  rw [augmentation_zero_iff, resolutionMap_range]
  rfl

theorem augmentation_zero_injective : Function.Injective (augmentation k 0) := by
  intro x y hxy
  have hz : (x-y).val.1 0 = 0 := by
    have hz : augmentation k 0 (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    exact (augmentation_zero_iff k 0 _).mp hz
  have he := vertex_zero_mul (x-y).val
  have hp : vertex k 0 0 * (x-y).val = (x-y).val := (x-y).property
  rw [hp, hz, zero_smul] at he
  exact sub_eq_zero.mp (show x-y = 0 from Subtype.ext he)

/-- For l=0, the source resolution is the actual isomorphism e₀C ≅ W. -/
public def zeroLengthResolution : rightTerm (k := k) (Fin.last 0) ≃ₗ[(ChainAlgebra k 0)ᵐᵒᵖ] TerminalSimple k :=
  LinearEquiv.ofBijective (augmentation k 0) ⟨augmentation_zero_injective k, augmentation_surjective k 0⟩
end ChainAlgebra
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryResolutionComplex ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
namespace LittleFinitistic.OrdinarySimulation.ChainAlgebra
universe u
variable (k : Type u) [Field k] (l : ℕ)

/-- Extending the source idempotents by zero keeps all right ideals in the same C. -/
public def extendedVertex (n : ℕ) : ChainAlgebra k l :=
  if h : n ≤ l then vertex k l ⟨n,by omega⟩ else 0

public def extendedArrow (n : ℕ) : ChainAlgebra k l :=
  if h : n < l then arrow k l ⟨n,h⟩ else 0

theorem extendedVertex_idempotent (n : ℕ) :
    extendedVertex k l n * extendedVertex k l n = extendedVertex k l n := by
  unfold extendedVertex
  split
  · exact vertex_idempotent k l _
  · exact zero_mul _

theorem extendedArrow_target (n : ℕ) :
    extendedVertex k l (n+1) * extendedArrow k l n = extendedArrow k l n := by
  by_cases h : n < l
  · have h1 : n+1 ≤ l := by omega
    simp only [extendedVertex, extendedArrow, dif_pos h, dif_pos h1]
    exact vertex_target_arrow k l ⟨n,h⟩
  · rw [extendedArrow, dif_neg h, mul_zero]

theorem extendedArrow_square (n : ℕ) : extendedArrow k l (n+1) * extendedArrow k l n = 0 := by
  by_cases h1 : n+1 < l
  · have h0 : n < l := by omega
    simp only [extendedArrow, dif_pos h1, dif_pos h0, arrow_mul_arrow]
  · rw [extendedArrow, dif_neg h1, zero_mul]

public abbrev resolutionIdeal (n : ℕ) := IdempotentTensor.rightIdeal (extendedVertex k l n)
public abbrev resolutionTerm (n : ℕ) : ModuleCat.{u} (ChainAlgebra k l)ᵐᵒᵖ :=
  ModuleCat.of _ (resolutionIdeal k l n)

/-- Actual left-arrow differentials, with no transport of module types. -/
public def resolutionDifferential (n : ℕ) : resolutionTerm k l n ⟶ resolutionTerm k l (n+1) :=
  ModuleCat.ofHom (((leftMultiply (extendedArrow k l n)).comp (resolutionIdeal k l n).subtype).codRestrict _
    (fun x => by
      change extendedVertex k l (n+1) * (extendedArrow k l n * x.val) = extendedArrow k l n * x.val
      rw [← mul_assoc, extendedArrow_target]))

theorem resolutionDifferential_square (n : ℕ) :
    resolutionDifferential k l n ≫ resolutionDifferential k l (n+1) = 0 := by
  ext x
  change extendedArrow k l (n+1) * (extendedArrow k l n * x.val) = 0
  rw [← mul_assoc, extendedArrow_square, zero_mul]

/-- The source's projective complex, extended by zero after degree l. -/
public def terminalProjectiveComplex : CochainComplex (ModuleCat.{u} (ChainAlgebra k l)ᵐᵒᵖ) ℕ :=
  CochainComplex.of (resolutionTerm k l) (resolutionDifferential k l) (resolutionDifferential_square k l)

theorem resolutionTerm_projective (n : ℕ) : Projective (resolutionTerm k l n) := by
  let : Module.Projective (ChainAlgebra k l)ᵐᵒᵖ (ChainAlgebra k l) := Module.Projective.of_equiv rightRegularEquiv
  let r : ChainAlgebra k l →ₗ[(ChainAlgebra k l)ᵐᵒᵖ] resolutionIdeal k l n :=
    (leftMultiply (extendedVertex k l n)).codRestrict _ (fun x => by
      change extendedVertex k l n * (extendedVertex k l n * x) = extendedVertex k l n * x
      rw [← mul_assoc, extendedVertex_idempotent])
  have : Module.Projective (ChainAlgebra k l)ᵐᵒᵖ (resolutionIdeal k l n) :=
    Module.Projective.of_split (resolutionIdeal k l n).subtype r (by ext x; exact x.property)
  infer_instance

theorem resolutionTerm_vanishes (n : ℕ) (h : l < n) : IsZero (resolutionTerm k l n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hz (x : resolutionIdeal k l n) : x = 0 := by
    apply Subtype.ext
    have hp := x.property
    change extendedVertex k l n * x.val = x.val at hp
    rw [extendedVertex, dif_neg (Nat.not_le.mpr h), zero_mul] at hp
    exact hp.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩
end LittleFinitistic.OrdinarySimulation.ChainAlgebra

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryResolutionExact ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
namespace LittleFinitistic.OrdinarySimulation.ChainAlgebra
universe u
variable (k : Type u) [Field k] (l : ℕ)

/-- In the supported range, the extended ideal is the source's actual right projective. -/
public def supportedIdealEquiv (n : ℕ) (h : n ≤ l) :
    resolutionIdeal k l n ≃ₗ[(ChainAlgebra k l)ᵐᵒᵖ] rightTerm (k := k) (⟨n,by omega⟩ : Fin (l+1)) where
  toFun x := ⟨x.val, by
    have hp := x.property
    change extendedVertex k l n * x.val = x.val at hp
    change vertex k l ⟨n,by omega⟩ * x.val = x.val
    simpa only [extendedVertex, dif_pos h] using hp⟩
  invFun x := ⟨x.val, by
    change extendedVertex k l n * x.val = x.val
    rw [extendedVertex, dif_pos h]
    exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem supportedIdealEquiv_d (n : ℕ) (h : n < l) (x : resolutionIdeal k l n) :
    supportedIdealEquiv k l (n+1) (by omega) ((resolutionDifferential k l n).hom x) =
      resolutionMap (k := k) ⟨n,h⟩ (supportedIdealEquiv k l n (by omega) x) := by
  apply Subtype.ext
  change extendedArrow k l n * x.val = arrow k l ⟨n,h⟩ * x.val
  rw [extendedArrow, dif_pos h]

/-- The actual bundled complex is exact at every interior degree. -/
theorem supported_complex_exact (n : ℕ) (h : n+1 < l) :
    (ShortComplex.mk (resolutionDifferential k l n) (resolutionDifferential k l (n+1))
      (resolutionDifferential_square k l n)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hx' := congrArg (supportedIdealEquiv k l (n+2) (by omega)) hx
  rw [supportedIdealEquiv_d k l (n+1) h, map_zero] at hx'
  obtain ⟨y,hy⟩ := (resolution_exact (k := k) n h (supportedIdealEquiv k l (n+1) (by omega) x)).mp hx'
  refine ⟨(supportedIdealEquiv k l n (by omega)).symm y, ?_⟩
  apply (supportedIdealEquiv k l (n+1) (by omega)).injective
  rw [supportedIdealEquiv_d k l n (by omega), LinearEquiv.apply_symm_apply, hy]

/-- The actual augmentation of the bundled complex in its last degree. -/
public def resolutionAugmentation : resolutionTerm k l l ⟶ ModuleCat.of (ChainAlgebra k l)ᵐᵒᵖ (TerminalSimple k) :=
  ModuleCat.ofHom ((augmentation k l).comp (supportedIdealEquiv k l l le_rfl).toLinearMap)

/-- A genuine chain map to the terminal simple placed in degree l. -/
public def terminalAugmentationMap : terminalProjectiveComplex k l ⟶
    (HomologicalComplex.single _ (.up ℕ) l).obj (ModuleCat.of (ChainAlgebra k l)ᵐᵒᵖ (TerminalSimple k)) :=
  HomologicalComplex.mkHomToSingle (resolutionAugmentation k l) (by
    intro i hi
    change i+1=l at hi
    subst l
    change CochainComplex.of.d _ _ i (i+1) ≫ resolutionAugmentation k (i+1) = 0
    rw [CochainComplex.of_d]
    ext x
    change (extendedArrow k (i+1) i * x.val).1 (Fin.last (i+1)) = (0:k)
    rw [extendedArrow, dif_pos (by omega), mul_diagonal, arrow_diagonal, zero_mul])
end LittleFinitistic.OrdinarySimulation.ChainAlgebra

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryResolutionQuasiIso ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
namespace LittleFinitistic.OrdinarySimulation.ChainAlgebra
universe u
variable (k : Type u) [Field k] (l : ℕ)

theorem resolutionInitial_injective (h : 0 < l) :
    Function.Injective (resolutionDifferential k l 0).hom := by
  intro x y hxy
  apply (supportedIdealEquiv k l 0 (by omega)).injective
  apply resolution_first_injective (k := k) h
  rw [← supportedIdealEquiv_d k l 0 h, ← supportedIdealEquiv_d k l 0 h, hxy]

/-- Exactness in every degree except the terminal homology degree. -/
theorem terminalProjectiveComplex_exactAt (n : ℕ) (hn : n ≠ l) :
    (terminalProjectiveComplex k l).ExactAt n := by
  by_cases h : l < n
  · exact HomologicalComplex.ExactAt.of_isZero (resolutionTerm_vanishes k l n h)
  have hnl : n < l := by omega
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : (resolutionDifferential k l 0).hom x = 0 := by
      change ((terminalProjectiveComplex k l).d 0 ((ComplexShape.up ℕ).next 0)).hom x = 0 at hx
      rw [show (ComplexShape.up ℕ).next 0 = 1 by simp] at hx
      change (CochainComplex.of.d (resolutionTerm k l) (resolutionDifferential k l) 0 (0+1)).hom x = 0 at hx
      rw [CochainComplex.of_d] at hx
      exact hx
    have hx0 : x = 0 := resolutionInitial_injective k l hnl (hx'.trans (map_zero _).symm)
    refine ⟨0, ?_⟩
    simp only [hx0, map_zero]
  | succ n =>
    apply (HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)).2
    change (ShortComplex.mk (CochainComplex.of.d _ _ n (n+1)) (CochainComplex.of.d _ _ (n+1) ((n+1)+1)) _).Exact
    simpa only [CochainComplex.of_d] using supported_complex_exact k l n hnl

theorem resolutionAugmentation_surjective : Function.Surjective (resolutionAugmentation k l).hom :=
  (augmentation_surjective k l).comp (supportedIdealEquiv k l l le_rfl).surjective

public instance resolutionAugmentation_epi : Epi (resolutionAugmentation k l) :=
  (ModuleCat.epi_iff_surjective _).mpr (resolutionAugmentation_surjective k l)

theorem resolutionAugmentation_comp (n : ℕ) :
    resolutionDifferential k (n+1) n ≫ resolutionAugmentation k (n+1) = 0 := by
  ext x
  change (extendedArrow k (n+1) n * x.val).1 (Fin.last (n+1)) = (0:k)
  rw [extendedArrow, dif_pos (by omega), mul_diagonal, arrow_diagonal, zero_mul]

theorem resolutionAugmentation_exact (n : ℕ) :
    (ShortComplex.mk (resolutionDifferential k (n+1) n) (resolutionAugmentation k (n+1))
      (resolutionAugmentation_comp k n)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hx' : augmentation k (n+1) (supportedIdealEquiv k (n+1) (n+1) le_rfl x) = 0 := hx
  obtain ⟨y,hy⟩ := (augmentation_exact k n _).mp hx'
  refine ⟨(supportedIdealEquiv k (n+1) n (by omega)).symm y, ?_⟩
  apply (supportedIdealEquiv k (n+1) (n+1) le_rfl).injective
  rw [supportedIdealEquiv_d k (n+1) n (by omega), LinearEquiv.apply_symm_apply]
  exact hy

theorem resolutionAugmentation_zero_injective :
    Function.Injective (resolutionAugmentation k 0).hom :=
  (augmentation_zero_injective k).comp (supportedIdealEquiv k 0 0 le_rfl).injective

theorem resolutionDifferential_last_zero : resolutionDifferential k l l = 0 := by
  ext x
  change extendedArrow k l l * x.val = 0
  rw [extendedArrow, dif_neg (lt_irrefl l), zero_mul]

/-- Postcomposing a short complex's second map by an isomorphism preserves exactness. -/
theorem exact_post_iso {R : Type u} [Ring R] {X Y Z Z' : ModuleCat.{u} R}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0) (e : Z ≅ Z')
    (h : (ShortComplex.mk f g hfg).Exact) :
    (ShortComplex.mk f (g ≫ e.hom) (by rw [← Category.assoc, hfg, zero_comp])).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at h ⊢
  intro x hx
  apply h x
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  exact hx.trans (map_zero _).symm

/-- The augmentation is a quasi-isomorphism at the terminal degree. -/
theorem terminalAugmentationMap_quasiIsoAt_last :
    QuasiIsoAt (terminalAugmentationMap k l) l := by
  rw [quasiIsoAt_iff]
  refine (ShortComplex.quasiIso_iff_of_zeros' _ ?_ ?_ ?_).2 ?_
  · change (terminalProjectiveComplex k l).d l ((ComplexShape.up ℕ).next l) = 0
    rw [show (ComplexShape.up ℕ).next l = l+1 by simp]
    change CochainComplex.of.d (resolutionTerm k l) (resolutionDifferential k l) l (l+1) = 0
    rw [CochainComplex.of_d]
    exact resolutionDifferential_last_zero k l
  · exact HomologicalComplex.single_obj_d (.up ℕ) l (ModuleCat.of (ChainAlgebra k l)ᵐᵒᵖ (TerminalSimple k)) ((ComplexShape.up ℕ).prev l) l
  · exact HomologicalComplex.single_obj_d (.up ℕ) l (ModuleCat.of (ChainAlgebra k l)ᵐᵒᵖ (TerminalSimple k)) l ((ComplexShape.up ℕ).next l)
  · change (ShortComplex.mk ((terminalProjectiveComplex k l).d ((ComplexShape.up ℕ).prev l) l)
        ((terminalAugmentationMap k l).f l) _).Exact ∧ Epi ((terminalAugmentationMap k l).f l)
    have hf : (terminalAugmentationMap k l).f l = resolutionAugmentation k l ≫
        (HomologicalComplex.singleObjXSelf (.up ℕ) l
          (ModuleCat.of (ChainAlgebra k l)ᵐᵒᵖ (TerminalSimple k))).inv := by
      unfold terminalAugmentationMap
      apply HomologicalComplex.mkHomToSingle_f
    simp only [hf]
    constructor
    · refine exact_post_iso _ _ ?_
        (HomologicalComplex.singleObjXSelf (.up ℕ) l
          (ModuleCat.of (ChainAlgebra k l)ᵐᵒᵖ (TerminalSimple k))).symm ?_
      · cases l with
        | zero =>
          have hz := (terminalProjectiveComplex k 0).shape ((ComplexShape.up ℕ).prev 0) 0 (by simp)
          erw [hz, zero_comp]
        | succ n =>
          rw [show (ComplexShape.up ℕ).prev (n+1) = n by simp]
          simp only [terminalProjectiveComplex, CochainComplex.of_d]
          convert resolutionAugmentation_comp k n using 1
          rfl
      cases l with
      | zero =>
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        have hx' : (resolutionAugmentation k 0).hom x = 0 := hx
        have hx0 : x = 0 := resolutionAugmentation_zero_injective k (hx'.trans (map_zero _).symm)
        refine ⟨0, ?_⟩
        simp only [hx0, map_zero]
      | succ n =>
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
          (resolutionAugmentation_exact k n) x hx
        change ∃ z : resolutionTerm k (n+1) ((ComplexShape.up ℕ).prev (n+1)),
          (CochainComplex.of.d (resolutionTerm k (n+1)) (resolutionDifferential k (n+1))
            ((ComplexShape.up ℕ).prev (n+1)) (n+1)).hom z = x
        rw [show (ComplexShape.up ℕ).prev (n+1) = n by simp]
        exact ⟨y, by simpa only [CochainComplex.of_d] using hy⟩
    · erw [ModuleCat.epi_iff_surjective]
      exact ((ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi
        (HomologicalComplex.singleObjXSelf (.up ℕ) l
          (ModuleCat.of (ChainAlgebra k l)ᵐᵒᵖ (TerminalSimple k))).inv)).comp
        (resolutionAugmentation_surjective k l)

/-- The source's finite projective resolution now has its actual augmentation quasi-isomorphism. -/
theorem terminalAugmentationMap_quasiIso : QuasiIso (terminalAugmentationMap k l) := by
  constructor
  intro n
  by_cases hn : n = l
  · subst n; exact terminalAugmentationMap_quasiIsoAt_last k l
  · apply (quasiIsoAt_iff_exactAt' _ n ?_).2 (terminalProjectiveComplex_exactAt k l n hn)
    exact HomologicalComplex.ExactAt.of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
end LittleFinitistic.OrdinarySimulation.ChainAlgebra

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorIdeal ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.TensorIdeal
universe u
variable {k B C : Type u} [Field k] [Ring B] [Ring C] [Algebra k B] [Algebra k C]
variable (e : C) (he : e*e=e)

public def vertex : B ⊗[k] C := (1:B) ⊗ₜ[k] e

include he in
theorem vertex_idempotent : vertex (k := k) (B := B) e * vertex e = vertex e := by
  simp only [vertex, Algebra.TensorProduct.tmul_mul_tmul, one_mul, he]

public def project : C →ₗ[k] IdempotentTensor.rightIdeal e where
  toFun c := ⟨e*c, by change e*(e*c)=e*c; rw [← mul_assoc,he]⟩
  map_add' x y := Subtype.ext (mul_add e x y)
  map_smul' r x := Subtype.ext (mul_smul_comm r e x)

public def inclusion : B ⊗[k] IdempotentTensor.rightIdeal e →ₗ[k] B ⊗[k] C :=
  TensorProduct.map (LinearMap.id) ((IdempotentTensor.rightIdeal e).subtype.restrictScalars k)

public def retraction : B ⊗[k] C →ₗ[k] B ⊗[k] IdempotentTensor.rightIdeal e :=
  TensorProduct.map (LinearMap.id) (project e he)

theorem inclusion_retraction (z : B ⊗[k] C) :
    inclusion e (retraction e he z) = vertex e * z := by
  induction z using _oai_tp_inductionOn with
  | tmul b c =>
    simp only [inclusion,retraction,TensorProduct.map_tmul,LinearMap.id_apply,
      LinearMap.restrictScalars_apply,Submodule.subtype_apply,project,LinearMap.coe_mk,
      AddHom.coe_mk,vertex,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  | add x y hx hy => simp only [map_add,mul_add,hx,hy]

theorem retraction_inclusion (z : B ⊗[k] IdempotentTensor.rightIdeal e) :
    retraction e he (inclusion e z) = z := by
  induction z using _oai_tp_inductionOn with
  | tmul b c =>
    change b ⊗ₜ[k] (⟨e*c.val, _⟩ : IdempotentTensor.rightIdeal e) = b ⊗ₜ[k] c
    congr 1
    exact Subtype.ext c.property
  | add x y hx hy => simp only [map_add,hx,hy]

include he in
theorem inclusion_fixed (z : B ⊗[k] IdempotentTensor.rightIdeal e) :
    vertex e * inclusion e z = inclusion e z := by
  rw [← inclusion_retraction e he, retraction_inclusion e he]

/-- The source term B tensor eC is the actual right ideal (1 tensor e)(B tensor C). -/
public def equivalence : B ⊗[k] IdempotentTensor.rightIdeal e ≃ₗ[k]
    IdempotentTensor.rightIdeal (vertex (k := k) (B := B) e) where
  toFun z := ⟨inclusion e z, inclusion_fixed e he z⟩
  invFun z := retraction e he z.val
  left_inv := retraction_inclusion e he
  right_inv z := Subtype.ext ((inclusion_retraction e he z.val).trans z.property)
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' r x := Subtype.ext (map_smul _ r x)

@[simp] theorem equivalence_tmul (b : B) (c : IdempotentTensor.rightIdeal e) :
    (equivalence (B := B) e he (b ⊗ₜ[k] c)).val = b ⊗ₜ[k] c.val := rfl
end LittleFinitistic.OrdinarySimulation.TensorIdeal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorIdealActions ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.TensorIdeal
universe u
variable {k B C : Type u} [Field k] [Ring B] [Ring C] [Algebra k B] [Algebra k C]
variable (e : C)

public abbrev coefficient : B →ₐ[k] B ⊗[k] C := Algebra.TensorProduct.includeLeft

theorem coefficient_commute (b : B) :
    vertex (k := k) e * coefficient b = coefficient b * vertex e := by
  simp only [vertex,coefficient,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

public def leftMultiply (b : B) : IdempotentTensor.rightIdeal (vertex (k := k) (B := B) e) →ₗ[(B ⊗[k] C)ᵐᵒᵖ]
    IdempotentTensor.rightIdeal (vertex (k := k) (B := B) e) where
  toFun x := ⟨coefficient b * x.val, by
    change vertex e * (coefficient b * x.val) = coefficient b * x.val
    rw [← mul_assoc, coefficient_commute, mul_assoc, x.property]⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' r x := Subtype.ext (mul_assoc _ _ r.unop).symm

public def leftAction : B →ₐ[k] Module.End (B ⊗[k] C)ᵐᵒᵖ
    (IdempotentTensor.rightIdeal (vertex (k := k) (B := B) e)) where
  toFun := leftMultiply e
  map_one' := by ext x; exact one_mul x.val
  map_mul' b c := by
    ext x
    change coefficient (b*c) * x.val = coefficient b * (coefficient c * x.val)
    rw [map_mul,mul_assoc]
  map_zero' := by
    ext x
    change coefficient (0:B) * x.val = 0
    rw [map_zero,zero_mul]
  map_add' b c := by
    ext x
    change coefficient (b+c) * x.val = coefficient b * x.val + coefficient c * x.val
    rw [map_add,add_mul]
  commutes' r := by
    ext x
    change coefficient (algebraMap k B r) * x.val = r • x.val
    rw [AlgHom.commutes, Algebra.smul_def]

public instance leftModule : Module B (IdempotentTensor.rightIdeal (vertex (k := k) (B := B) e)) :=
  Module.compHom _ (leftAction (k := k) (B := B) e).toRingHom

public instance towerLeft : IsScalarTower k B (IdempotentTensor.rightIdeal (vertex (k := k) (B := B) e)) where
  smul_assoc r b x := by
    change leftAction e (r • b) x = r • leftAction e b x
    rw [map_smul]
    rfl

public instance commute : SMulCommClass B (B ⊗[k] C)ᵐᵒᵖ
    (IdempotentTensor.rightIdeal (vertex (k := k) (B := B) e)) where
  smul_comm b r x := (leftAction e b).map_smul r x

@[simp] theorem left_smul_value (b : B)
    (x : IdempotentTensor.rightIdeal (vertex (k := k) (B := B) e)) :
    (b • x).val = coefficient b * x.val := rfl
end LittleFinitistic.OrdinarySimulation.TensorIdeal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorResolution ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)
namespace TensorResolution
open ChainAlgebra

public abbrev term (n : ℕ) := IdempotentTensor.rightIdeal
  (TensorIdeal.vertex (k := k) (B := B) (extendedVertex k l n))

public def termEquiv (n : ℕ) : B ⊗[k] resolutionIdeal k l n ≃ₗ[k] term k B l n :=
  TensorIdeal.equivalence _ (extendedVertex_idempotent k l n)

public def regularEquiv : (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ ≃ₗ[(B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ]
    B ⊗[k] ChainAlgebra k l where
  toFun := MulOpposite.unop
  invFun := MulOpposite.op
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public def leftMultiply (x : B ⊗[k] ChainAlgebra k l) :
    B ⊗[k] ChainAlgebra k l →ₗ[(B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ] B ⊗[k] ChainAlgebra k l where
  toFun y := x*y
  map_add' := mul_add x
  map_smul' r y := (mul_assoc x y r.unop).symm

public def retract (n : ℕ) : B ⊗[k] ChainAlgebra k l →ₗ[(B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ] term k B l n :=
  (leftMultiply k B l (TensorIdeal.vertex (k := k) (B := B) (extendedVertex k l n))).codRestrict _ (fun x => by
    change _ * (_ * x) = _ * x
    rw [← mul_assoc, TensorIdeal.vertex_idempotent _ (extendedVertex_idempotent k l n)])

public instance term_projective (n : ℕ) : Module.Projective (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (term k B l n) := by
  let : Module.Projective (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (B ⊗[k] ChainAlgebra k l) :=
    Module.Projective.of_equiv (regularEquiv k B l)
  apply Module.Projective.of_split (term k B l n).subtype (retract k B l n)
  ext x
  exact x.property

/-- The B-extended resolution differential is left multiplication by 1 tensor c. -/
public def differential (n : ℕ) : term k B l n →ₗ[(B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ] term k B l (n+1) :=
  ((leftMultiply k B l ((1:B) ⊗ₜ[k] extendedArrow k l n)).comp (term k B l n).subtype).codRestrict _ (fun x => by
    change TensorIdeal.vertex (k := k) (B := B) (extendedVertex k l (n+1)) *
      (((1:B) ⊗ₜ[k] extendedArrow k l n) * x.val) = ((1:B) ⊗ₜ[k] extendedArrow k l n) * x.val
    rw [← mul_assoc]
    congr 1
    simp only [TensorIdeal.vertex,Algebra.TensorProduct.tmul_mul_tmul,one_mul,extendedArrow_target])

theorem differential_square (n : ℕ) : (differential k B l (n+1)).comp (differential k B l n) = 0 := by
  ext x
  change ((1:B) ⊗ₜ[k] extendedArrow k l (n+1)) * (((1:B) ⊗ₜ[k] extendedArrow k l n) * x.val) = 0
  rw [← mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,extendedArrow_square,TensorProduct.tmul_zero,zero_mul]

theorem termEquiv_d (n : ℕ) (z : B ⊗[k] resolutionIdeal k l n) :
    termEquiv k B l (n+1) (((resolutionDifferential k l n).hom.restrictScalars k).lTensor B z) =
      differential k B l n (termEquiv k B l n z) := by
  induction z using _oai_tp_inductionOn with
  | tmul b c =>
    apply Subtype.ext
    change b ⊗ₜ[k] (extendedArrow k l n * c.val) =
      ((1:B) ⊗ₜ[k] extendedArrow k l n) * (b ⊗ₜ[k] c.val)
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Every interior exact sequence stays exact after the actual B-extension over k. -/
theorem differential_exact (n : ℕ) (hn : n+1 < l) :
    Function.Exact (differential k B l n) (differential k B l (n+1)) := by
  have hc : Function.Exact ((resolutionDifferential k l n).hom.restrictScalars k)
      ((resolutionDifferential k l (n+1)).hom.restrictScalars k) := by
    intro x
    constructor
    · intro hx
      exact (ShortComplex.moduleCat_exact_iff _).mp (supported_complex_exact k l n hn) x hx
    · rintro ⟨y,rfl⟩
      have h := congrArg (fun f => f.hom y) (resolutionDifferential_square k l n)
      exact h
  have ht := Module.Flat.lTensor_exact B hc
  intro x
  constructor
  · intro hx
    have hzero : (((resolutionDifferential k l (n+1)).hom.restrictScalars k).lTensor B)
        ((termEquiv k B l (n+1)).symm x) = 0 := by
      apply (termEquiv k B l (n+2)).injective
      rw [termEquiv_d,LinearEquiv.apply_symm_apply,hx,map_zero]
    obtain ⟨y,hy⟩ := (ht _).mp hzero
    refine ⟨termEquiv k B l n y, ?_⟩
    rw [← termEquiv_d,hy,LinearEquiv.apply_symm_apply]
  · rintro ⟨y,rfl⟩
    exact congrArg (fun f => f y) (differential_square k B l n)
end TensorResolution
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimodule ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
public abbrev Enveloping (k B : Type u) [Field k] [Ring B] [Algebra k B] := B ⊗[k] Bᵐᵒᵖ

/-- O from the genuine dg B-bimodule, as an ordinary finite sum of its terms. -/
public def BimoduleO (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ)
    (a : ℤ) (l : ℕ) := Compression P a l

namespace BimoduleO
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)
public instance : AddCommGroup (BimoduleO P a l) := inferInstanceAs (AddCommGroup (Compression P a l))
public instance : Module k (BimoduleO P a l) := inferInstanceAs (Module k (Compression P a l))
public instance : Module (Enveloping k B) (BimoduleO P a l) := inferInstanceAs (Module (Enveloping k B) (Compression P a l))
public instance : IsScalarTower k (Enveloping k B) (BimoduleO P a l) := inferInstanceAs (IsScalarTower k (Enveloping k B) (Compression P a l))
public instance : Module B (BimoduleO P a l) :=
  Module.compHom (Compression P a l) (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := Bᵐᵒᵖ)).toRingHom
public instance : Module Bᵐᵒᵖ (BimoduleO P a l) :=
  Module.compHom (Compression P a l) (Algebra.TensorProduct.includeRight (R := k) (A := B)).toRingHom
public instance : Module (ChainAlgebra k l) (BimoduleO P a l) :=
  inferInstanceAs (Module (ChainAlgebra k l) (Compression P a l))
public instance : IsScalarTower k (ChainAlgebra k l) (BimoduleO P a l) :=
  inferInstanceAs (IsScalarTower k (ChainAlgebra k l) (Compression P a l))

public instance : SMulCommClass (ChainAlgebra k l) (Enveloping k B) (BimoduleO P a l) :=
  inferInstanceAs (SMulCommClass (ChainAlgebra k l) (Enveloping k B) (Compression P a l))

public instance towerLeft : IsScalarTower k B (BimoduleO P a l) := by
  apply IsScalarTower.of_algebraMap_smul
  intro c v
  change (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := Bᵐᵒᵖ) ((algebraMap k B) c)) •
    (v : Compression P a l) = c • v
  rw [AlgHom.commutes]
  exact algebraMap_smul (Enveloping k B) c v

public instance towerRight : IsScalarTower k Bᵐᵒᵖ (BimoduleO P a l) := by
  apply IsScalarTower.of_algebraMap_smul
  intro c v
  change (Algebra.TensorProduct.includeRight (R := k) (A := B) ((algebraMap k Bᵐᵒᵖ) c)) •
    (v : Compression P a l) = c • v
  rw [AlgHom.commutes]
  exact algebraMap_smul (Enveloping k B) c v

public instance commuteLeftRight : SMulCommClass B Bᵐᵒᵖ (BimoduleO P a l) where
  smul_comm b r v := by
    change ((b ⊗ₜ[k] (1:Bᵐᵒᵖ)) : Enveloping k B) •
      (((1:B) ⊗ₜ[k] r) • (v : Compression P a l)) =
      ((1:B) ⊗ₜ[k] r) • ((b ⊗ₜ[k] (1:Bᵐᵒᵖ)) • (v : Compression P a l))
    rw [← mul_smul, ← mul_smul]
    simp [Algebra.TensorProduct.tmul_mul_tmul]

public instance commuteChainLeft : SMulCommClass (ChainAlgebra k l) B (BimoduleO P a l) where
  smul_comm x b v := by
    change x • (((b ⊗ₜ[k] (1:Bᵐᵒᵖ)) : Enveloping k B) • (v : Compression P a l)) =
      ((b ⊗ₜ[k] (1:Bᵐᵒᵖ)) : Enveloping k B) • (x • (v : Compression P a l))
    exact smul_comm _ _ _

public instance commuteChainRight : SMulCommClass (ChainAlgebra k l) Bᵐᵒᵖ (BimoduleO P a l) where
  smul_comm x b v := by
    change x • ((((1:B) ⊗ₜ[k] b) : Enveloping k B) • (v : Compression P a l)) =
      (((1:B) ⊗ₜ[k] b) : Enveloping k B) • (x • (v : Compression P a l))
    exact smul_comm _ _ _

/-- The left B tensor C action takes values in actual right-B-linear maps. -/
public def leftAction : (B ⊗[k] ChainAlgebra k l) →ₐ[k] Module.End Bᵐᵒᵖ (BimoduleO P a l) :=
  Algebra.TensorProduct.lift (Algebra.lsmul k Bᵐᵒᵖ (BimoduleO P a l))
    (Algebra.lsmul k Bᵐᵒᵖ (BimoduleO P a l)) (by
      intro b x
      ext v
      exact (smul_comm x b v).symm)

public instance leftModule : Module (B ⊗[k] ChainAlgebra k l) (BimoduleO P a l) :=
  Module.compHom (BimoduleO P a l) (leftAction P a l).toRingHom

public instance towerTensor : IsScalarTower k (B ⊗[k] ChainAlgebra k l) (BimoduleO P a l) where
  smul_assoc c x v := by
    change leftAction P a l (c • x) v = c • leftAction P a l x v
    rw [map_smul]
    rfl

public instance commuteTensorRight : SMulCommClass (B ⊗[k] ChainAlgebra k l) Bᵐᵒᵖ (BimoduleO P a l) where
  smul_comm x b v := (leftAction P a l x).map_smul b v

public instance finiteDimensional [∀ n, FiniteDimensional k ((underlyingComplex (k := k) P).X n)] :
    FiniteDimensional k (BimoduleO P a l) := inferInstanceAs (FiniteDimensional k (Compression P a l))
end BimoduleO
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTerminal ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)

/-- The terminal character extended along the B-factor. -/
public def terminalAugmentation : (B ⊗[k] ChainAlgebra k l) →ₐ[k] B :=
  Algebra.TensorProduct.lift (AlgHom.id k B)
    ((Algebra.ofId k B).comp (ChainAlgebra.terminalCharacter k l)) (by
      intro b c
      change b * algebraMap k B (ChainAlgebra.terminalCharacter k l c) =
        algebraMap k B (ChainAlgebra.terminalCharacter k l c) * b
      exact (Algebra.commutes _ _).symm)

/-- Coordinate model for B tensor_k W, with its specified terminal right action. -/
public def TerminalTensor := B
namespace TerminalTensor
public instance : AddCommGroup (TerminalTensor B) := inferInstanceAs (AddCommGroup B)
public instance : Module k (TerminalTensor B) := inferInstanceAs (Module k B)
public instance : Module B (TerminalTensor B) := inferInstanceAs (Module B B)
public instance : Module (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B) :=
  Module.compHom B (terminalAugmentation k B l).toRingHom.op

public def value (t : TerminalTensor B) : B := t

@[simp] theorem right_action (x : (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ) (t : TerminalTensor B) :
    value B (x • t) = value B t * terminalAugmentation k B l x.unop := rfl

public instance towerLeft : IsScalarTower k B (TerminalTensor B) := inferInstanceAs (IsScalarTower k B B)

public instance towerRight : IsScalarTower k (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B) where
  smul_assoc c x v := by
    change value B v * terminalAugmentation k B l (c • x.unop) = c • (value B v * terminalAugmentation k B l x.unop)
    rw [map_smul, mul_smul_comm]

public instance commuteActions : SMulCommClass B (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B) where
  smul_comm b x t := by
    change b * (value B t * terminalAugmentation k B l x.unop) =
      (b*value B t) * terminalAugmentation k B l x.unop
    exact (mul_assoc _ _ _).symm

/-- Explicit identification of this coordinate model with the source tensor product. -/
public def tensorModel : (B ⊗[k] k) ≃ₗ[k] TerminalTensor B := TensorProduct.rid k B

@[simp] theorem tensorModel_tmul (b : B) (c : k) :
    tensorModel k B (b ⊗ₜ[k] c) = c • b := rfl

/-- The coordinate right action has exactly the regular-B/terminal-W tensor formula. -/
theorem tensor_right_formula (b b' : B) (w : k) (c : ChainAlgebra k l) :
    MulOpposite.op (b' ⊗ₜ[k] c) • tensorModel k B (b ⊗ₜ[k] w) =
      tensorModel k B ((b*b') ⊗ₜ[k] (w * ChainAlgebra.terminalCharacter k l c)) := by
  change (w • b) * (b' * algebraMap k B (ChainAlgebra.terminalCharacter k l c)) =
    (w * ChainAlgebra.terminalCharacter k l c) • (b*b')
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  have hc := Algebra.commutes (R := k) (A := B) (ChainAlgebra.terminalCharacter k l c) (b*b')
  calc
    _ = algebraMap k B w * ((b*b') * algebraMap k B (ChainAlgebra.terminalCharacter k l c)) := by simp only [mul_assoc]
    _ = _ := by rw [← hc]; simp only [mul_assoc]

public instance finiteDimensional [FiniteDimensional k B] : FiniteDimensional k (TerminalTensor B) :=
  inferInstanceAs (FiniteDimensional k B)
end TerminalTensor
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorAugmentation ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)

public instance TerminalSimple.tower : IsScalarTower k (ChainAlgebra k l)ᵐᵒᵖ (TerminalSimple k) where
  smul_assoc r x w := by
    change (show k from w) * (r * (ChainAlgebra.terminalCharacter k l x.unop)) =
      r * ((show k from w) * ChainAlgebra.terminalCharacter k l x.unop)
    ring

namespace TensorResolution
open ChainAlgebra

public def simpleCoordinates : TerminalSimple k ≃ₗ[k] k where
  toFun w := w
  invFun w := w
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public def terminalEquiv : B ⊗[k] TerminalSimple k ≃ₗ[k] TerminalTensor B :=
  (TensorProduct.congr (LinearEquiv.refl k B) (simpleCoordinates k)).trans (TerminalTensor.tensorModel k B)

/-- The augmentation retains the actual right BC-action. -/
public def augmentation : term k B l l →ₗ[(B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ] TerminalTensor B where
  toFun x := terminalAugmentation k B l x.val
  map_add' x y := map_add _ x.val y.val
  map_smul' r x := map_mul (terminalAugmentation k B l) x.val r.unop

/-- The ordinary augmentation is exactly B tensor the terminal C-augmentation. -/
theorem augmentation_tensor (z : B ⊗[k] resolutionIdeal k l l) :
    augmentation k B l (termEquiv k B l l z) =
      terminalEquiv k B (((resolutionAugmentation k l).hom.restrictScalars k).lTensor B z) := by
  induction z using _oai_tp_inductionOn with
  | tmul b c =>
    change b * algebraMap k B (c.val.1 (Fin.last l)) = (c.val.1 (Fin.last l)) • b
    rw [Algebra.smul_def,Algebra.commutes]
  | add x y hx hy => simp only [map_add,hx,hy]

/-- The augmentation preserves the regular left B-action as well. -/
theorem augmentation_left (b : B) (x : term k B l l) :
    augmentation k B l (b • x) = b • augmentation k B l x := by
  change terminalAugmentation k B l (TensorIdeal.coefficient b * x.val) =
    b * terminalAugmentation k B l x.val
  rw [map_mul]
  congr 1
  change b * algebraMap k B (ChainAlgebra.terminalCharacter k l 1) = b
  rw [map_one,map_one,mul_one]

theorem augmentation_comp (n : ℕ) :
    (augmentation k B (n+1)).comp (differential k B (n+1) n) = 0 := by
  ext x
  change terminalAugmentation k B (n+1) (((1:B) ⊗ₜ[k] extendedArrow k (n+1) n) * x.val) = 0
  rw [map_mul]
  have hz : terminalAugmentation k B (n+1) ((1:B) ⊗ₜ[k] extendedArrow k (n+1) n) = 0 := by
    rw [extendedArrow,dif_pos (by omega)]
    change 1 * algebraMap k B ((arrow k (n+1) ⟨n,by omega⟩).1 (Fin.last (n+1))) = 0
    rw [arrow_diagonal,map_zero,mul_zero]
  rw [hz,zero_mul]

theorem augmentation_exact (n : ℕ) :
    Function.Exact (differential k B (n+1) n) (augmentation k B (n+1)) := by
  have hc : Function.Exact ((resolutionDifferential k (n+1) n).hom.restrictScalars k)
      ((resolutionAugmentation k (n+1)).hom.restrictScalars k) := by
    intro x
    constructor
    · intro hx
      exact (ShortComplex.moduleCat_exact_iff _).mp (resolutionAugmentation_exact k n) x hx
    · rintro ⟨y,rfl⟩
      exact congrArg (fun f => f.hom y) (resolutionAugmentation_comp k n)
  have ht := Module.Flat.lTensor_exact B hc
  intro x
  constructor
  · intro hx
    have hz : (((resolutionAugmentation k (n+1)).hom.restrictScalars k).lTensor B)
        ((termEquiv k B (n+1) (n+1)).symm x) = 0 := by
      apply (terminalEquiv k B).injective
      rw [← augmentation_tensor,LinearEquiv.apply_symm_apply,hx,map_zero]
    obtain ⟨y,hy⟩ := (ht _).mp hz
    refine ⟨termEquiv k B (n+1) n y, ?_⟩
    rw [← termEquiv_d,hy,LinearEquiv.apply_symm_apply]
  · rintro ⟨y,rfl⟩
    exact congrArg (fun f => f y) (augmentation_comp k B n)

/-- Surjectivity is explicit: the terminal vertex lifts every coefficient b. -/
theorem augmentation_surjective : Function.Surjective (augmentation k B l) := by
  intro b
  let x : term k B l l := ⟨(show B from b) ⊗ₜ[k] vertex k l (Fin.last l), by
    change ((1:B) ⊗ₜ[k] extendedVertex k l l) * _ = _
    rw [extendedVertex,dif_pos le_rfl]
    have hi : (⟨l,by omega⟩ : Fin (l+1)) = Fin.last l := rfl
    rw [hi,Algebra.TensorProduct.tmul_mul_tmul,one_mul,vertex_idempotent]⟩
  refine ⟨x, ?_⟩
  change (show B from b) * algebraMap k B ((vertex k l (Fin.last l)).1 (Fin.last l)) = (show B from b)
  rw [vertex_diagonal,Pi.single_eq_same,map_one,mul_one]

theorem initial_injective (h : 0 < l) : Function.Injective (differential k B l 0) := by
  have hi := Module.Flat.lTensor_preserves_injective_linearMap
    ((resolutionDifferential k l 0).hom.restrictScalars k) (resolutionInitial_injective k l h) (M := B)
  intro x y hxy
  apply (termEquiv k B l 0).symm.injective
  apply hi
  apply (termEquiv k B l 1).injective
  rw [termEquiv_d,termEquiv_d,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hxy]

theorem augmentation_zero_injective : Function.Injective (augmentation k B 0) := by
  have hi := Module.Flat.lTensor_preserves_injective_linearMap
    ((resolutionAugmentation k 0).hom.restrictScalars k) (resolutionAugmentation_zero_injective k) (M := B)
  intro x y hxy
  apply (termEquiv k B 0 0).symm.injective
  apply hi
  apply (terminalEquiv k B).injective
  rw [← augmentation_tensor,← augmentation_tensor,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hxy]
end TensorResolution
end LittleFinitistic.OrdinarySimulation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorResolutionComplex ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.TensorResolution
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)

public abbrev termObject (n : ℕ) : ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ := ModuleCat.of _ (term k B l n)

public def complex : CochainComplex (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ) ℕ :=
  CochainComplex.of (termObject k B l) (fun n => ModuleCat.ofHom (differential k B l n))
    (fun n => by apply ModuleCat.hom_ext; exact differential_square k B l n)

public instance projectiveTerm (n : ℕ) : Projective (termObject k B l n) := inferInstance

theorem term_vanishes (n : ℕ) (h : l < n) : IsZero (termObject k B l n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hz (x : term k B l n) : x = 0 := by
    apply Subtype.ext
    have hp := x.property
    change ((1:B) ⊗ₜ[k] ChainAlgebra.extendedVertex k l n) * x.val = x.val at hp
    rw [ChainAlgebra.extendedVertex,dif_neg (Nat.not_le.mpr h),TensorProduct.tmul_zero,zero_mul] at hp
    exact hp.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Every differential preserves the regular left B-action. -/
theorem differential_left (n : ℕ) (b : B) (x : term k B l n) :
    differential k B l n (b • x) = b • differential k B l n x := by
  apply Subtype.ext
  change ((1:B) ⊗ₜ[k] ChainAlgebra.extendedArrow k l n) * (TensorIdeal.coefficient b * x.val) =
    TensorIdeal.coefficient b * (((1:B) ⊗ₜ[k] ChainAlgebra.extendedArrow k l n) * x.val)
  rw [← mul_assoc,← mul_assoc]
  congr 1
  simp only [TensorIdeal.coefficient,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

theorem complex_exactAt (n : ℕ) (hn : n ≠ l) : (complex k B l).ExactAt n := by
  by_cases h : l < n
  · exact HomologicalComplex.ExactAt.of_isZero (term_vanishes k B l n h)
  have hnl : n < l := by omega
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : differential k B l 0 x = 0 := by
      change ((complex k B l).d 0 ((ComplexShape.up ℕ).next 0)).hom x = 0 at hx
      rw [show (ComplexShape.up ℕ).next 0 = 1 by simp] at hx
      change (CochainComplex.of.d (termObject k B l) (fun n => ModuleCat.ofHom (differential k B l n)) 0 (0+1)).hom x = 0 at hx
      rw [CochainComplex.of_d] at hx
      exact hx
    have hx0 : x = 0 := initial_injective k B l hnl (hx'.trans (map_zero _).symm)
    exact ⟨0, by simp only [hx0,map_zero]⟩
  | succ n =>
    apply (HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)).2
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : differential k B l (n+1) x = 0 := by
      change (CochainComplex.of.d (termObject k B l) (fun n => ModuleCat.ofHom (differential k B l n)) (n+1) ((n+1)+1)).hom x = 0 at hx
      rw [CochainComplex.of_d] at hx
      exact hx
    obtain ⟨y,hy⟩ := (differential_exact k B l n hnl x).mp hx'
    refine ⟨y, ?_⟩
    change (CochainComplex.of.d (termObject k B l)
      (fun j => ModuleCat.ofHom (differential k B l j)) n (n+1)).hom y = x
    rw [CochainComplex.of_d]
    exact hy

public abbrev augmentationHom : termObject k B l l ⟶ ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B) :=
  ModuleCat.ofHom (augmentation k B l)

public instance augmentation_epi : Epi (augmentationHom k B l) :=
  (ModuleCat.epi_iff_surjective _).mpr (augmentation_surjective k B l)

/-- The actual B-extended resolution augmentation as a chain map. -/
public def augmentationMap : complex k B l ⟶
    (HomologicalComplex.single _ (.up ℕ) l).obj (ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B)) :=
  HomologicalComplex.mkHomToSingle (augmentationHom k B l) (by
    intro i hi
    change i+1=l at hi
    subst l
    change CochainComplex.of.d _ _ i (i+1) ≫ augmentationHom k B (i+1) = 0
    rw [CochainComplex.of_d]
    ext x
    exact congrArg (fun f => f x) (augmentation_comp k B i))

theorem differential_last_zero : differential k B l l = 0 := by
  ext x
  change ((1:B) ⊗ₜ[k] ChainAlgebra.extendedArrow k l l) * x.val = 0
  rw [ChainAlgebra.extendedArrow,dif_neg (lt_irrefl l),TensorProduct.tmul_zero,zero_mul]

theorem augmentationMap_quasiIsoAt_last : QuasiIsoAt (augmentationMap k B l) l := by
  rw [quasiIsoAt_iff]
  refine (ShortComplex.quasiIso_iff_of_zeros' _ ?_ ?_ ?_).2 ?_
  · change (complex k B l).d l ((ComplexShape.up ℕ).next l) = 0
    rw [show (ComplexShape.up ℕ).next l = l+1 by simp]
    change CochainComplex.of.d (termObject k B l) (fun n => ModuleCat.ofHom (differential k B l n)) l (l+1) = 0
    rw [CochainComplex.of_d]
    apply ModuleCat.hom_ext
    exact differential_last_zero k B l
  · exact HomologicalComplex.single_obj_d (.up ℕ) l (ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B)) ((ComplexShape.up ℕ).prev l) l
  · exact HomologicalComplex.single_obj_d (.up ℕ) l (ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B)) l ((ComplexShape.up ℕ).next l)
  · change (ShortComplex.mk ((complex k B l).d ((ComplexShape.up ℕ).prev l) l)
      ((augmentationMap k B l).f l) _).Exact ∧ Epi ((augmentationMap k B l).f l)
    have hf : (augmentationMap k B l).f l = augmentationHom k B l ≫
        (HomologicalComplex.singleObjXSelf (.up ℕ) l
          (ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B))).inv := by
      unfold augmentationMap
      apply HomologicalComplex.mkHomToSingle_f
    simp only [hf]
    constructor
    · refine ChainAlgebra.exact_post_iso _ _ ?_
        (HomologicalComplex.singleObjXSelf (.up ℕ) l
          (ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B))).symm ?_
      · cases l with
        | zero =>
          have hz := (complex k B 0).shape ((ComplexShape.up ℕ).prev 0) 0 (by simp)
          erw [hz,zero_comp]
        | succ n =>
          rw [show (ComplexShape.up ℕ).prev (n+1) = n by simp]
          change CochainComplex.of.d _ _ n (n+1) ≫ augmentationHom k B (n+1) = 0
          rw [CochainComplex.of_d]
          ext x
          exact congrArg (fun f => f x) (augmentation_comp k B n)
      cases l with
      | zero =>
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        have hx0 : x = 0 := augmentation_zero_injective k B (hx.trans (map_zero _).symm)
        exact ⟨0, by simp only [hx0,map_zero]⟩
      | succ n =>
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        obtain ⟨y,hy⟩ := (augmentation_exact k B n x).mp hx
        change ∃ z : termObject k B (n+1) ((ComplexShape.up ℕ).prev (n+1)),
          (CochainComplex.of.d (termObject k B (n+1))
            (fun j => ModuleCat.ofHom (differential k B (n+1) j))
            ((ComplexShape.up ℕ).prev (n+1)) (n+1)).hom z = x
        rw [show (ComplexShape.up ℕ).prev (n+1) = n by simp]
        exact ⟨y, by rw [CochainComplex.of_d]; exact hy⟩
    · erw [ModuleCat.epi_iff_surjective]
      exact ((ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi
        (HomologicalComplex.singleObjXSelf (.up ℕ) l
          (ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B))).inv)).comp
        (augmentation_surjective k B l)

/-- Actual augmentation quasi-isomorphism for the finite right-BC-projective resolution. -/
theorem augmentationMap_quasiIso : QuasiIso (augmentationMap k B l) := by
  constructor
  intro n
  by_cases hn : n = l
  · subst n; exact augmentationMap_quasiIsoAt_last k B l
  · apply (quasiIsoAt_iff_exactAt' _ n ?_).2 (complex_exactAt k B l n hn)
    exact HomologicalComplex.ExactAt.of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
end LittleFinitistic.OrdinarySimulation.TensorResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryIntegerResolution ===
section
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.TensorResolution
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)

public def degreeEmbedding : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ) :=
  ComplexShape.embeddingUpIntGE (-(l:ℤ))

public instance degreeEmbedding_rel : (degreeEmbedding l).IsRelIff :=
  inferInstanceAs ((ComplexShape.embeddingUpIntGE (-(l:ℤ))).IsRelIff)

@[simp] theorem degreeEmbedding_apply (n : ℕ) : (degreeEmbedding l).f n = -(l:ℤ)+n := rfl

/-- Q_T in the manuscript's cohomological degrees -l,...,0. -/
public def integerComplex : CochainComplex (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ) ℤ :=
  (complex k B l).extend (degreeEmbedding l)

public def integerTermIso (n : ℕ) : (integerComplex k B l).X (-(l:ℤ)+n) ≅ termObject k B l n :=
  (complex k B l).extendXIso (degreeEmbedding l) rfl

/-- The terminal simple is in degree zero after the actual reindexing. -/
public def integerAugmentation : integerComplex k B l ⟶
    (HomologicalComplex.single _ (.up ℤ) 0).obj
      (ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B)) :=
  HomologicalComplex.extendMap (augmentationMap k B l) (degreeEmbedding l) ≫
    (HomologicalComplex.extendSingleIso (e := degreeEmbedding l)
      (X := ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B)) l 0 (by simp)).hom

theorem integerAugmentation_quasiIso : QuasiIso (integerAugmentation k B l) := by
  have := augmentationMap_quasiIso k B l
  exact inferInstanceAs (QuasiIso
    (HomologicalComplex.extendMap (augmentationMap k B l) (degreeEmbedding l) ≫
      (HomologicalComplex.extendSingleIso (e := degreeEmbedding l)
        (X := ModuleCat.of (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ (TerminalTensor B)) l 0 (by simp)).hom))

theorem integerTerm_lower (n : ℤ) (h : n < -(l:ℤ)) : IsZero ((integerComplex k B l).X n) := by
  apply (complex k B l).isZero_extend_X (degreeEmbedding l) n
  intro j hj
  simp only [degreeEmbedding_apply] at hj
  omega

theorem integerTerm_upper (n : ℤ) (h : 0 < n) : IsZero ((integerComplex k B l).X n) := by
  let j := (n+(l:ℤ)).toNat
  have hj : (degreeEmbedding l).f j = n := by
    simp only [degreeEmbedding_apply]
    dsimp [j]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hjl : l < j := by
    have hc : (j:ℤ) = n+(l:ℤ) := Int.toNat_of_nonneg (by omega)
    omega
  exact (term_vanishes k B l j hjl).of_iso ((complex k B l).extendXIso (degreeEmbedding l) hj)

theorem integerTerm_projective (n : ℤ) : Projective ((integerComplex k B l).X n) := by
  by_cases h : n < -(l:ℤ)
  · exact (integerTerm_lower k B l n h).projective
  let j := (n+(l:ℤ)).toNat
  have hj : (degreeEmbedding l).f j = n := by
    simp only [degreeEmbedding_apply]
    dsimp [j]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  exact Projective.of_iso ((complex k B l).extendXIso (degreeEmbedding l) hj).symm (projectiveTerm k B l j)
end LittleFinitistic.OrdinarySimulation.TensorResolution

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorTotalAcyclic ===
section
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic
namespace ComplexTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} A) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

/-- The actual signed finite tensor total of projective right terms preserves acyclicity.
No bound, finiteness, dimension or projectivity condition is imposed on Z. -/
theorem finiteTotal_acyclic [∀ i, Module.Projective Aᵐᵒᵖ (rightTerm k A Q (p i))]
    (hZ : Z.Acyclic) : (finiteTotal k A Q Z p hp).Acyclic :=
  FiniteColumnComplex.total_acyclic (columns k A Q Z p) (tensorHorizontal k A Q Z p hp)
    (fun i => column_acyclic k A Q Z (p i) hZ)

end ComplexTensor
namespace OrdinarySimulation.TensorResolution
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)

/-- Exactly the manuscript's finite interval [-l,0] of Q_T. -/
public def finiteDegrees (i : Fin (l+1)) : ℤ := -(l:ℤ) + i.val

theorem finiteDegrees_strictMono : StrictMono (finiteDegrees l) := by
  intro i j hij
  change -(l:ℤ) + (i.val:ℤ) < -(l:ℤ) + (j.val:ℤ)
  change i.val < j.val at hij
  omega

public instance integerTerm_moduleProjective (n : ℤ) :
    Module.Projective (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ
      (ComplexTensor.rightTerm k (B ⊗[k] ChainAlgebra k l) (integerComplex k B l) n) := by
  let := integerTerm_projective k B l n
  exact (inferInstance : Module.Projective (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ ((integerComplex k B l).X n))

/-- Actual signed tensor with the manuscript's Q_T on an arbitrary complex of BC-modules. -/
public def tensorTotal (Z : CochainComplex (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)) ℤ) :
    CochainComplex (ModuleCat.{u} k) ℤ :=
  ComplexTensor.finiteTotal k (B ⊗[k] ChainAlgebra k l) (integerComplex k B l) Z
    (finiteDegrees l) (finiteDegrees_strictMono l)

/-- Q_T is K-flat in the acyclic-input characterization, for its actual signed tensor total. -/
theorem tensorTotal_acyclic (Z : CochainComplex (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)) ℤ)
    (hZ : Z.Acyclic) : (tensorTotal k B l Z).Acyclic :=
  ComplexTensor.finiteTotal_acyclic k (B ⊗[k] ChainAlgebra k l) (integerComplex k B l) Z
    (finiteDegrees l) (finiteDegrees_strictMono l) hZ
end OrdinarySimulation.TensorResolution
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorTotalQuasiIso ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic
namespace ComplexTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
variable {Z Z' : CochainComplex (ModuleCat.{u} A) ℤ} (f : Z ⟶ Z')

/-- Every shifted projective tensor column preserves arbitrary quasi-isomorphisms. -/
theorem columnMap_quasiIso (p : ℤ) [Module.Projective Aᵐᵒᵖ (rightTerm k A Q p)] [QuasiIso f] :
    QuasiIso (columnMap k A Q f p) := by
  have ht := BalancedTensor.projectiveTensor_quasiIso k A (rightTerm k A Q p) f
  let := ht
  exact inferInstanceAs (QuasiIso ((shiftFunctor _ (-p)).map
    (((BalancedTensor.fixedTensorFunctor k A (rightTerm k A Q p)).mapHomologicalComplex
      (.up ℤ)).map f)))

variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

/-- The actual signed finite tensor functor preserves quasi-isomorphisms of arbitrary complexes. -/
theorem finiteTotalMap_quasiIso [∀ i, Module.Projective Aᵐᵒᵖ (rightTerm k A Q (p i))] [QuasiIso f] :
    QuasiIso (finiteTotalMap k A Q p hp f) := by
  let (i : Fin l) := columnMap_quasiIso k A Q f (p i)
  unfold finiteTotalMap
  exact FiniteColumnComplex.complexMap_quasiIso _ _ _ _ _ _

end ComplexTensor
namespace OrdinarySimulation.TensorResolution
open scoped TensorProduct
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)

public def tensorTotalFunctor : CochainComplex (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)) ℤ ⥤
    CochainComplex (ModuleCat.{u} k) ℤ :=
  ComplexTensor.finiteTotalFunctor k (B ⊗[k] ChainAlgebra k l) (integerComplex k B l)
    (finiteDegrees l) (finiteDegrees_strictMono l)

/-- The actual bounded projective Q_T computes a homotopy-invariant tensor on every input complex. -/
theorem tensorTotalFunctor_quasiIso
    {Z Z' : CochainComplex (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)) ℤ} (f : Z ⟶ Z') [QuasiIso f] :
    QuasiIso ((tensorTotalFunctor k B l).map f) :=
  ComplexTensor.finiteTotalMap_quasiIso k (B ⊗[k] ChainAlgebra k l) (integerComplex k B l) f
    (finiteDegrees l) (finiteDegrees_strictMono l)
end OrdinarySimulation.TensorResolution
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleTotalFunctor ===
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

/-- The actual tensor total is a functor retaining its outside action on every complex. -/
public def totalFunctor : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} S) ℤ where
  obj Z := total k S A Q Z p hp
  map f := totalMap k S A Q f p hp
  map_id Z := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext i
    change termInputMap k S A Q (𝟙 Z) (p i) (n + -(p i)) (z i) = z i
    rw [termInputMap_id]
    rfl
  map_comp f g := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext i
    change termInputMap k S A Q (f ≫ g) (p i) (n + -(p i)) (z i) =
      termInputMap k S A Q g (p i) (n + -(p i)) (termInputMap k S A Q f (p i) (n + -(p i)) (z i))
    rw [termInputMap_comp]
    rfl

/-- The forgetful chain comparison is natural in all input complexes. -/
public def forgetTotalFunctorIso :
    totalFunctor k S A Q p hp ⋙ (ModuleCat.restrictScalars (algebraMap k S)).mapHomologicalComplex (.up ℤ) ≅
    ComplexTensor.finiteTotalFunctor k A (rightComplex k S A Q) p hp :=
  NatIso.ofComponents (fun Z => forgetTotalIso k S A Q Z p hp)
    (fun f => forgetTotalIso_natural k S A Q f p hp)

/-- The genuine outside-action tensor preserves arbitrary quasi-isomorphisms when its right terms
are projective. There are no restrictions on either input complex. -/
theorem totalFunctor_quasiIso
    [∀ i, Module.Projective Aᵐᵒᵖ (ComplexTensor.rightTerm k A (rightComplex k S A Q) (p i))]
    {Z Z' : CochainComplex (ModuleCat.{u} A) ℤ} (f : Z ⟶ Z') [QuasiIso f] :
    QuasiIso ((totalFunctor k S A Q p hp).map f) := by
  apply (RestrictionHomology.quasiIso_iff (algebraMap k S) _).mp
  let g := ((ModuleCat.restrictScalars (algebraMap k S)).mapHomologicalComplex (.up ℤ)).map
    (totalMap k S A Q f p hp)
  have := ComplexTensor.finiteTotalMap_quasiIso k A (rightComplex k S A Q) f p hp
  have hg : QuasiIso (g ≫ (forgetTotalIso k S A Q Z' p hp).hom) := by
    dsimp only [g]
    rw [forgetTotalIso_natural]
    infer_instance
  exact (quasiIso_iff_comp_right g (forgetTotalIso k S A Q Z' p hp).hom).mp hg
end LittleFinitistic.BimoduleComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorDerivedFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ComplexTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} A)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} k)]
variable [∀ i, Module.Projective Aᵐᵒᵖ (rightTerm k A Q (p i))]

omit [HasDerivedCategory.{u+1} (ModuleCat.{u} A)] in
/-- The proved actual total functor sends every quasi-isomorphism to an isomorphism after localization. -/
theorem finiteTotal_inverts : (HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ)).IsInvertedBy
    (finiteTotalFunctor k A Q p hp ⋙ DerivedCategory.Q) := by
  intro Z Z' f hf
  let : QuasiIso f := hf
  let := finiteTotalMap_quasiIso k A Q f p hp
  exact (inferInstance : IsIso (DerivedCategory.Q.map (finiteTotalMap k A Q p hp f)))

/-- Localization of the actual signed total tensor functor, justified by the proved preservation theorem. -/
public def derivedFiniteTotal : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} k) :=
  Localization.lift (finiteTotalFunctor k A Q p hp ⋙ DerivedCategory.Q)
    (finiteTotal_inverts k A Q p hp) DerivedCategory.Q

/-- The explicit natural comparison with the actual chain-level total on every input complex. -/
public def derivedFiniteTotalComparison :
    DerivedCategory.Q ⋙ derivedFiniteTotal k A Q p hp ≅ finiteTotalFunctor k A Q p hp ⋙ DerivedCategory.Q :=
  Localization.fac (finiteTotalFunctor k A Q p hp ⋙ DerivedCategory.Q)
    (finiteTotal_inverts k A Q p hp) DerivedCategory.Q
end LittleFinitistic.ComplexTensor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexFunctor ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.VertexFunctor
universe u
variable {A B : Type u} [Ring A] [Ring B]
variable (β : B →+* A) (e : A) (he : e*e=e) (hc : ∀ b, e*β b=β b*e)

public abbrev restricted (M : ModuleCat.{u} A) := (ModuleCat.restrictScalars β).obj M

/-- The original vertex action is linear for the commuting right restriction. -/
public def action (M : ModuleCat.{u} A) : restricted β M →ₗ[B] restricted β M where
  toFun m := e • (m : M)
  map_add' x y := smul_add _ _ _
  map_smul' b m := by
    change e • (β b • (m : M)) = β b • (e • (m : M))
    rw [← mul_smul,← mul_smul,hc]

public def fixed (M : ModuleCat.{u} A) : Submodule B (restricted β M) :=
  (action β e hc M - LinearMap.id).ker

@[simp] theorem mem_fixed (M : ModuleCat.{u} A) (m : restricted β M) :
    m ∈ fixed β e hc M ↔ e • (m : M) = m := by
  simp [fixed,action,sub_eq_zero]

/-- The genuine projection onto the vertex component. -/
public def projection (M : ModuleCat.{u} A) : restricted β M →ₗ[B] fixed β e hc M :=
  (action β e hc M).codRestrict _ (by
    intro m
    rw [mem_fixed]
    change e • (e • (m : M)) = e • (m : M)
    rw [← mul_smul,he])

public def inclusion (M : ModuleCat.{u} A) : fixed β e hc M →ₗ[B] restricted β M :=
  (fixed β e hc M).subtype

theorem projection_inclusion (M : ModuleCat.{u} A) :
    (projection β e he hc M).comp (inclusion β e hc M) = LinearMap.id := by
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  exact (mem_fixed β e hc M m.val).1 m.property

/-- Module maps restrict to the actual vertex fixed submodules. -/
public def map {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    fixed β e hc M →ₗ[B] fixed β e hc N where
  toFun m := ⟨f.hom m.val,by
    apply (mem_fixed β e hc N _).2
    have hm := (mem_fixed β e hc M m.val).1 m.property
    exact (f.hom.map_smul e (m.val : M)).symm.trans (congrArg f.hom hm)⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' b x := by
    apply Subtype.ext
    change f.hom (β b • (x.val : M)) = β b • f.hom x.val
    exact f.hom.map_smul _ _

/-- The actual vertex-component functor; it retains the original right action. -/
public def functor : ModuleCat.{u} A ⥤ ModuleCat.{u} B where
  obj M := ModuleCat.of B (fixed β e hc M)
  map f := ModuleCat.ofHom (map β e hc f)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl

public instance additive : (functor β e hc).Additive where
  map_add := by
    intros
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl

include he in
/-- Vertex components of right-projective modules are right-projective. -/
theorem projective (M : ModuleCat.{u} A) [Module.Projective B (restricted β M)] :
    Module.Projective B (fixed β e hc M) := by
  exact Module.Projective.of_split (inclusion β e hc M) (projection β e he hc M)
    (projection_inclusion β e he hc M)

include he in
/-- Applying a vertex component preserves actual short exact sequences. -/
theorem map_shortExact (S : ShortComplex (ModuleCat.{u} A)) (hS : S.ShortExact) :
    (S.map (functor β e hc)).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro x
    constructor
    · intro hx
      have hx' : S.g.hom x.val = 0 := congrArg Subtype.val hx
      obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff S).1 hS.exact x.val hx'
      refine ⟨projection β e he hc S.X₁ y,?_⟩
      apply Subtype.ext
      change S.f.hom (e • y) = x.val
      rw [S.f.hom.map_smul,hy]
      exact (mem_fixed β e hc S.X₂ x.val).1 x.property
    · rintro ⟨y,rfl⟩
      apply Subtype.ext
      exact S.moduleCat_zero_apply y.val
  · intro x y h
    apply Subtype.ext
    apply hS.moduleCat_injective_f
    exact congrArg Subtype.val h
  · intro z
    obtain ⟨y,hy⟩ := hS.moduleCat_surjective_g z.val
    refine ⟨projection β e he hc S.X₂ y,?_⟩
    apply Subtype.ext
    change S.g.hom (e • y) = z.val
    rw [S.g.hom.map_smul,hy]
    exact (mem_fixed β e hc S.X₃ z.val).1 z.property
end LittleFinitistic.VertexFunctor

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.DirectedBound ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
open TensorProduct
namespace LittleFinitistic.DirectedBound
universe u v
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] {n : ℕ}

/-- The displayed algebraic hypotheses of Section 3, Lemma directed-bound.
The field and algebra are unital; zero idempotents are allowed by the source. -/
public structure DirectedSystem (k A : Type u) [Field k] [Ring A] [Algebra k A] (n : ℕ) where
  e : Fin n → A
  idem : ∀ i, e i * e i = e i
  orthogonal : ∀ i j, i ≠ j → e i * e j = 0
  complete : ∑ i, e i = 1
  diagonal : ∀ i a, ∃ c : k, e i * a * e i = c • e i
  directed : ∀ i j, j < i → ∀ a, e j * a * e i = 0

namespace DirectedSystem
variable (D : DirectedSystem k A n)
variable (M : Type v) [AddCommGroup M] [Module A M] [Module k M]
  [IsScalarTower k A M]

/-- Vanishing of vertex components below p, for arbitrary modules. -/
public def Supported (p : ℕ) : Prop := ∀ j : Fin n, j.val < p → ∀ m : M, D.e j • m = 0

/-- Evaluation of the free induced module. -/
public def evaluation (_D : DirectedSystem k A n) : A ⊗[k] M →ₗ[A] M := AlgebraTensorModule.lift
  { toFun := fun a =>
      { toFun := fun m => a • m
        map_add' := smul_add a
        map_smul' := fun c m => smul_comm a c m }
    map_add' := fun a b => by ext m; exact add_smul a b m
    map_smul' := fun a b => by ext m; exact mul_smul a b m }

@[simp] theorem evaluation_tmul (a : A) (m : M) :
    evaluation M D (a ⊗ₜ[k] m) = a • m := rfl

/-- One summand of the separable diagonal projection. -/
public def vertexProjection (i : Fin n) : A ⊗[k] M →ₗ[A] A ⊗[k] M :=
  AlgebraTensorModule.lift
    { toFun := fun a =>
        { toFun := fun m => (a * D.e i) ⊗ₜ[k] (D.e i • m)
          map_add' := fun x y => by simp [smul_add, tmul_add]
          map_smul' := fun c m => by
            simp only [RingHom.id_apply, smul_comm (D.e i) c, tmul_smul] }
      map_add' := fun a b => by ext m; simp [add_mul, add_tmul]
      map_smul' := fun a b => by
        ext m
        change ((a * b) * D.e i) ⊗ₜ[k] (D.e i • m) =
          a • ((b * D.e i) ⊗ₜ[k] (D.e i • m))
        rw [smul_tmul', smul_eq_mul, mul_assoc] }

@[simp] theorem vertexProjection_tmul (i : Fin n) (a : A) (m : M) :
    D.vertexProjection M i (a ⊗ₜ[k] m) = (a * D.e i) ⊗ₜ[k] (D.e i • m) := rfl

public def projection : A ⊗[k] M →ₗ[A] A ⊗[k] M := ∑ i, D.vertexProjection M i

@[simp] theorem projection_tmul (a : A) (m : M) :
    D.projection M (a ⊗ₜ[k] m) = ∑ i, (a * D.e i) ⊗ₜ[k] (D.e i • m) := by
  simp [projection]


lemma projection_vertexTensor (i : Fin n) (a : A) (m : M) :
    D.projection M ((a * D.e i) ⊗ₜ[k] (D.e i • m)) =
      (a * D.e i) ⊗ₜ[k] (D.e i • m) := by
  rw [projection_tmul, Finset.sum_eq_single i]
  · simp only [mul_assoc, D.idem, ← mul_smul]
  · intro j _ hji
    rw [mul_assoc, D.orthogonal i j hji.symm, mul_zero, zero_tmul]
  · simp

lemma projection_idempotent (x : A ⊗[k] M) :
    D.projection M (D.projection M x) = D.projection M x := by
  induction x using _oai_tp_inductionOn with
  | tmul a m =>
    rw [projection_tmul, map_sum]
    simp only [projection_vertexTensor]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma evaluation_projection (x : A ⊗[k] M) :
    evaluation M D (D.projection M x) = evaluation M D x := by
  induction x using _oai_tp_inductionOn with
  | tmul a m =>
    simp only [projection_tmul, map_sum, evaluation_tmul, ← mul_smul, mul_assoc, D.idem]
    rw [← Finset.sum_smul, ← Finset.mul_sum, D.complete, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The manuscript's projective cover, realized as an actual direct summand. -/
public abbrev Cover := LinearMap.range (D.projection M)

public instance cover_addCommGroup : AddCommGroup (D.Cover M) :=
  Submodule.addCommGroup _

public instance cover_projective : Module.Projective A (D.Cover M) := by
  apply Module.Projective.of_split (D.projection M).range.subtype
    (D.projection M).rangeRestrict
  ext x
  obtain ⟨t, ht⟩ := x.property
  change D.projection M x.val = x.val
  rw [← ht, projection_idempotent]

/-- Evaluation restricted to the projective summand. -/
public abbrev coverMap : D.Cover M →ₗ[A] M :=
  (evaluation M D).comp (D.projection M).range.subtype

lemma coverMap_surjective : Function.Surjective (D.coverMap M) := by
  intro m
  refine ⟨(D.projection M).rangeRestrict (1 ⊗ₜ[k] m), ?_⟩
  change evaluation M D (D.projection M (1 ⊗ₜ[k] m)) = m
  rw [evaluation_projection, evaluation_tmul, one_smul]

lemma low_tensor {p : ℕ} (hM : D.Supported M p) (j : Fin n) (hj : j.val ≤ p)
    (i : Fin n) (a : A) (m : M) :
    (D.e j * a * D.e i) ⊗ₜ[k] (D.e i • m) =
      D.e j ⊗ₜ[k] ((D.e j * a * D.e i) • (D.e i • m)) := by
  by_cases hij : i = j
  · subst i
    obtain ⟨c, hc⟩ := D.diagonal j a
    rw [hc, smul_tmul, smul_assoc, ← mul_smul, D.idem, tmul_smul]
  · rcases lt_or_gt_of_ne hij with hij | hij
    · have hz := hM i (by omega) m
      simp [hz]
    · rw [D.directed i j hij a]
      simp

lemma low_projection {p : ℕ} (hM : D.Supported M p) (j : Fin n) (hj : j.val ≤ p)
    (x : A ⊗[k] M) :
    D.e j • D.projection M x =
      D.e j ⊗ₜ[k] evaluation M D (D.e j • D.projection M x) := by
  induction x using _oai_tp_inductionOn with
  | tmul a m =>
    simp only [projection_tmul, Finset.smul_sum, smul_tmul', smul_eq_mul, map_sum,
      evaluation_tmul, tmul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [← mul_assoc] using D.low_tensor M hM j hj i a m
  | add x y hx hy =>
    simp only [map_add, smul_add, tmul_add]
    exact congrArg₂ (· + ·) hx hy

/-- One syzygy raises the lower bound on the support by one. -/
lemma kernel_supported {p : ℕ} (hM : D.Supported M p) :
    D.Supported (LinearMap.ker (D.coverMap M)) (p + 1) := by
  intro j hj x
  apply Subtype.ext
  apply Subtype.ext
  change D.e j • x.val.val = 0
  obtain ⟨t, ht⟩ := x.val.property
  have h := D.low_projection M hM j (by omega) t
  rw [ht] at h
  rw [h, map_smul]
  have hz : evaluation M D x.val.val = 0 := x.property
  rw [hz, smul_zero, tmul_zero]

open CategoryTheory

omit [Module k M] [IsScalarTower k A M] in
lemma supported_subsingleton (hM : D.Supported M n) : Subsingleton M := by
  have hz (m : M) : m = 0 := by
    calc
      m = (1 : A) • m := (one_smul A m).symm
      _ = (∑ i, D.e i) • m := by rw [D.complete]
      _ = ∑ i, D.e i • m := Finset.sum_smul
      _ = 0 := Finset.sum_eq_zero (fun i _ => hM i i.isLt m)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- The support induction uses genuine projective dimensions (vanishing Ext),
via mathlib's short exact sequence dimension-shifting theorem. -/
theorem supported_projectiveDimensionLT (r : ℕ) :
    ∀ (p : ℕ), p + r = n → ∀ (N : Type (max u v))
      [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N],
      D.Supported N p → HasProjectiveDimensionLT (ModuleCat.of A N) r := by
  induction r with
  | zero =>
    intro p hp N _ _ _ _ hN
    have hp' : p = n := by omega
    subst p
    have := D.supported_subsingleton N hN
    exact (ModuleCat.isZero_iff_subsingleton.mpr inferInstance).hasProjectiveDimensionLT_zero
  | succ r ih =>
    intro p hp N _ _ _ _ hN
    have hK := ih (p + 1) (by omega) (LinearMap.ker (D.coverMap N))
      (D.kernel_supported N hN)
    have hP : HasProjectiveDimensionLT (ModuleCat.of A (D.Cover N)) (r + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (r + 1) (by omega)
    exact (LinearMap.shortExact_shortComplexKer (D.coverMap_surjective N)).hasProjectiveDimensionLT_X₃ r hK hP

include D

/-- Every left module is covered, with no finite generation restriction. -/
theorem all_modules_projectiveDimensionLT (N : ModuleCat.{max u v} A) :
    HasProjectiveDimensionLT N n := by
  let : Module k N := Module.compHom N (algebraMap k A)
  let : IsScalarTower k A N := IsScalarTower.of_compHom k A N
  exact D.supported_projectiveDimensionLT n 0 (by omega) N (by
    intro j hj
    omega)

theorem all_modules_projectiveDimension_le (N : ModuleCat.{max u v} A) :
    projectiveDimension N ≤ (n - 1 : ℕ) := by
  have := D.all_modules_projectiveDimensionLT N
  apply (projectiveDimension_le_iff N (n - 1)).mpr
  exact hasProjectiveDimensionLT_of_ge N n ((n - 1) + 1) (by omega)

/-- Reversing the vertices transfers exactly the hypotheses to right modules. -/
public def opposite : DirectedSystem k Aᵐᵒᵖ n where
  e i := MulOpposite.op (D.e i.rev)
  idem i := by
    apply MulOpposite.unop_injective
    exact D.idem i.rev
  orthogonal i j hij := by
    apply MulOpposite.unop_injective
    exact D.orthogonal j.rev i.rev (fun h => hij (Fin.rev_injective h.symm))
  complete := by
    apply MulOpposite.unop_injective
    change (MulOpposite.opAddEquiv.symm : Aᵐᵒᵖ ≃+ A)
      (∑ i : Fin n, MulOpposite.op (D.e i.rev)) = 1
    rw [map_sum]
    change (∑ i : Fin n, D.e i.rev) = 1
    calc
      ∑ i : Fin n, D.e i.rev = ∑ i, D.e i := Equiv.sum_comp Fin.revPerm D.e
      _ = 1 := D.complete
  diagonal i a := by
    obtain ⟨c, hc⟩ := D.diagonal i.rev a.unop
    refine ⟨c, ?_⟩
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul,
      mul_assoc] using hc
  directed i j hij a := by
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero,
      mul_assoc] using D.directed j.rev i.rev (Fin.rev_lt_rev.mpr hij) a.unop

/-- Both sides, quantified over arbitrary modules in any larger universe. -/
theorem both_sides_projectiveDimension_le :
    (∀ N : ModuleCat.{max u v} A, projectiveDimension N ≤ (n - 1 : ℕ)) ∧
    (∀ N : ModuleCat.{max u v} Aᵐᵒᵖ, projectiveDimension N ≤ (n - 1 : ℕ)) :=
  ⟨D.all_modules_projectiveDimension_le, D.opposite.all_modules_projectiveDimension_le⟩

/-- The global dimensions are the suprema of the actual module projective dimensions. -/
theorem both_sides_globalDimension_le :
    (⨆ N : ModuleCat.{max u v} A, projectiveDimension N) ≤ (n - 1 : ℕ) ∧
    (⨆ N : ModuleCat.{max u v} Aᵐᵒᵖ, projectiveDimension N) ≤ (n - 1 : ℕ) :=
  ⟨iSup_le D.all_modules_projectiveDimension_le,
   iSup_le D.opposite.all_modules_projectiveDimension_le⟩
end DirectedSystem

open CategoryTheory
/-- Section 3, Lemma directed-bound, with its displayed hypotheses expanded.
Finite dimensionality is retained here although the proof proves a stronger result. -/
theorem directed_bound [FiniteDimensional k A] (e : Fin n → A)
    (idem : ∀ i, e i * e i = e i)
    (orthogonal : ∀ i j, i ≠ j → e i * e j = 0)
    (complete : ∑ i, e i = 1)
    (diagonal : ∀ i a, ∃ c : k, e i * a * e i = c • e i)
    (directed : ∀ i j, j < i → ∀ a, e j * a * e i = 0) :
    (⨆ N : ModuleCat.{max u v} A, projectiveDimension N) ≤ (n - 1 : ℕ) ∧
    (⨆ N : ModuleCat.{max u v} Aᵐᵒᵖ, projectiveDimension N) ≤ (n - 1 : ℕ) :=
  (DirectedSystem.mk e idem orthogonal complete diagonal directed).both_sides_globalDimension_le
end LittleFinitistic.DirectedBound

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.ThreeVertexAlgebra ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic
universe u v
variable {k V W U : Type u} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]

/-- Coordinates by the six possible path endpoints: three vertices,
0-to-1 arrows, 1-to-2 arrows, and length-two paths modulo relations. -/
public abbrev ThreeVertexAlgebra (_μ : W →ₗ[k] V →ₗ[k] U) := k × k × k × V × W × U

namespace ThreeVertexAlgebra
variable (μ : W →ₗ[k] V →ₗ[k] U)

public instance : AddCommGroup (ThreeVertexAlgebra μ) :=
  inferInstanceAs (AddCommGroup (k × k × k × V × W × U))
public instance : Module k (ThreeVertexAlgebra μ) :=
  inferInstanceAs (Module k (k × k × k × V × W × U))

@[simp] theorem zero_eq : (0 : ThreeVertexAlgebra μ) = (0, 0, 0, 0, 0, 0) := rfl
@[simp] theorem add_eq (x y : ThreeVertexAlgebra μ) :
    x + y = (x.1+y.1, x.2.1+y.2.1, x.2.2.1+y.2.2.1,
      x.2.2.2.1+y.2.2.2.1, x.2.2.2.2.1+y.2.2.2.2.1,
      x.2.2.2.2.2+y.2.2.2.2.2) := rfl
@[simp] theorem smul_eq (c : k) (x : ThreeVertexAlgebra μ) :
    c • x = (c*x.1, c*x.2.1, c*x.2.2.1,
      c • x.2.2.2.1, c • x.2.2.2.2.1, c • x.2.2.2.2.2) := rfl

public def mul (x y : ThreeVertexAlgebra μ) : ThreeVertexAlgebra μ :=
  (x.1 * y.1, x.2.1 * y.2.1, x.2.2.1 * y.2.2.1,
   y.1 • x.2.2.2.1 + x.2.1 • y.2.2.2.1,
   y.2.1 • x.2.2.2.2.1 + x.2.2.1 • y.2.2.2.2.1,
   y.1 • x.2.2.2.2.2 + μ x.2.2.2.2.1 y.2.2.2.1 + x.2.2.1 • y.2.2.2.2.2)

public def unit : ThreeVertexAlgebra μ := (1, 1, 1, 0, 0, 0)

theorem ext (x y : ThreeVertexAlgebra μ)
    (h0 : x.1 = y.1) (h1 : x.2.1 = y.2.1) (h2 : x.2.2.1 = y.2.2.1)
    (hv : x.2.2.2.1 = y.2.2.2.1) (hw : x.2.2.2.2.1 = y.2.2.2.2.1)
    (hu : x.2.2.2.2.2 = y.2.2.2.2.2) : x = y :=
  Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Prod.ext hv (Prod.ext hw hu))))

public instance : Ring (ThreeVertexAlgebra μ) where
  __ := (inferInstance : AddCommGroup (ThreeVertexAlgebra μ))
  mul := mul μ
  one := unit μ
  mul_assoc x y z := by
    change mul μ (mul μ x y) z = mul μ x (mul μ y z)
    apply Prod.ext <;> dsimp [mul]
    · ring
    apply Prod.ext
    · ring
    apply Prod.ext
    · ring
    apply Prod.ext
    · simp only [smul_add, smul_smul]; module
    apply Prod.ext
    · simp only [smul_add, smul_smul]; module
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_add, smul_smul]; module
  one_mul x := by
    change mul μ (unit μ) x = x
    apply Prod.ext <;> dsimp [mul, unit]
    · simp
    apply Prod.ext
    · simp
    apply Prod.ext
    · simp
    apply Prod.ext
    · simp
    apply Prod.ext <;> simp
  mul_one x := by
    change mul μ x (unit μ) = x
    apply Prod.ext <;> dsimp [mul, unit]
    · simp
    apply Prod.ext
    · simp
    apply Prod.ext
    · simp
    apply Prod.ext
    · simp
    apply Prod.ext <;> simp
  left_distrib x y z := by
    change mul μ x (y + z) = mul μ x y + mul μ x z
    rw [add_eq μ (mul μ x y) (mul μ x z), add_eq μ y z]
    ext <;> simp [mul, mul_add, smul_add, add_smul, map_add] <;> abel
  right_distrib x y z := by
    change mul μ (x + y) z = mul μ x z + mul μ y z
    rw [add_eq μ (mul μ x z) (mul μ y z), add_eq μ x y]
    ext <;> simp [mul, add_mul, smul_add, add_smul, map_add] <;> abel
  zero_mul x := by
    change (mul μ 0 x : k × k × k × V × W × U) = 0
    ext <;> simp [mul]
  mul_zero x := by
    change (mul μ x 0 : k × k × k × V × W × U) = 0
    ext <;> simp [mul]


@[simp] theorem mul_eq (x y : ThreeVertexAlgebra μ) : x * y = mul μ x y := rfl
@[simp] theorem one_eq : (1 : ThreeVertexAlgebra μ) = unit μ := rfl

public instance : Algebra k (ThreeVertexAlgebra μ) where
  algebraMap :=
    { toFun := fun c => (c, c, c, 0, 0, 0)
      map_zero' := (zero_eq μ).symm
      map_one' := rfl
      map_add' := fun a b => by
        change ((a+b, a+b, a+b, 0, 0, 0) : ThreeVertexAlgebra μ) =
          (a, a, a, 0, 0, 0) + (b, b, b, 0, 0, 0)
        rw [add_eq μ]
        simp
      map_mul' := fun a b => by
        change ((a*b, a*b, a*b, 0, 0, 0) : ThreeVertexAlgebra μ) =
          mul μ (a, a, a, 0, 0, 0) (b, b, b, 0, 0, 0)
        simp [mul] }
  commutes' c x := by
    change mul μ (c, c, c, 0, 0, 0) x = mul μ x (c, c, c, 0, 0, 0)
    ext <;> simp [mul, mul_comm]
  smul_def' c x := by
    change c • x = mul μ (c, c, c, 0, 0, 0) x
    rw [smul_eq μ]
    simp [mul]

public instance [FiniteDimensional k V] [FiniteDimensional k W] [FiniteDimensional k U] :
    FiniteDimensional k (ThreeVertexAlgebra μ) :=
  inferInstanceAs (FiniteDimensional k (k × k × k × V × W × U))

/-- The three vertex idempotents, in the manuscript's order. -/
public def vertex : Fin 3 → ThreeVertexAlgebra μ
  | ⟨0, _⟩ => (1, 0, 0, 0, 0, 0)
  | ⟨1, _⟩ => (0, 1, 0, 0, 0, 0)
  | ⟨2, _⟩ => (0, 0, 1, 0, 0, 0)

public def directedSystem : DirectedBound.DirectedSystem k (ThreeVertexAlgebra μ) 3 where
  e := vertex μ
  idem i := by fin_cases i <;> ext <;> simp [vertex, mul]
  orthogonal i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all [vertex, mul]
  complete := by
    simp [Fin.sum_univ_succ, vertex, unit, add_eq μ]
  diagonal i a := by
    fin_cases i
    · exact ⟨a.1, by ext <;> simp [vertex, mul, smul_eq μ]⟩
    · exact ⟨a.2.1, by ext <;> simp [vertex, mul, smul_eq μ]⟩
    · exact ⟨a.2.2.1, by ext <;> simp [vertex, mul, smul_eq μ]⟩
  directed i j hij a := by
    fin_cases i <;> fin_cases j <;> simp_all [vertex, mul]

open CategoryTheory
/-- The three-vertex coordinate algebra has global dimension at most two on both sides. -/
theorem globalDimension_le_two :
    (⨆ N : ModuleCat.{max u v} (ThreeVertexAlgebra μ), projectiveDimension N) ≤ (2 : ℕ) ∧
    (⨆ N : ModuleCat.{max u v} (ThreeVertexAlgebra μ)ᵐᵒᵖ, projectiveDimension N) ≤ (2 : ℕ) :=
  (directedSystem μ).both_sides_globalDimension_le
end ThreeVertexAlgebra
end LittleFinitistic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.QuadraticEncoding ===
section
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.QuadraticEncoding
universe u v
variable {k : Type u} [Field k] {d t : ℕ}

/-- Coefficients of the finite quadratic relation list, including degrees zero and one. -/
public structure Relations (k : Type u) (d t : ℕ) where
  constant : Fin t → k
  linear : Fin t → Fin d → k
  quadratic : Fin t → Fin d → Fin d → k

public abbrev Arrows (k : Type u) (d : ℕ) := Fin (d + 1) → k
public abbrev Paths (k : Type u) [Field k] (d : ℕ) := Arrows k d ⊗[k] Arrows k d

public def basis (i : Fin (d + 1)) : Arrows k d := Pi.single i 1

public def commutation (h : Fin d) : Paths k d :=
  basis h.succ ⊗ₜ[k] basis 0 - basis 0 ⊗ₜ[k] basis h.succ

public def homogenized (P : Relations k d t) (j : Fin t) : Paths k d :=
  (∑ h, ∑ l, P.quadratic j h l • (basis h.succ ⊗ₜ[k] basis l.succ)) +
  (∑ h, P.linear j h • (basis 0 ⊗ₜ[k] basis h.succ)) +
  P.constant j • (basis 0 ⊗ₜ[k] basis 0)

/-- Exactly the span of a'_h s - s' a_h and all homogenized p_j. -/
public def relationSpace (P : Relations k d t) : Submodule k (Paths k d) :=
  Submodule.span k (Set.range (commutation (k := k) (d := d)) ∪ Set.range (homogenized P))

/-- Compose arrows, then quotient only the length-two path space by the specified relations. -/
public def composition (P : Relations k d t) :
    Arrows k d →ₗ[k] Arrows k d →ₗ[k] (Paths k d ⧸ relationSpace P) :=
  (TensorProduct.mk k (Arrows k d) (Arrows k d)).compr₂ (relationSpace P).mkQ

/-- The six path-endpoint components of the manuscript's directed encoding. -/
public abbrev B (P : Relations k d t) := ThreeVertexAlgebra (composition P)

variable (P : Relations k d t)

theorem finiteDimensional : FiniteDimensional k (B P) := by
  have : FiniteDimensional k (Arrows k d) := inferInstance
  have : FiniteDimensional k (Paths k d) := inferInstance
  have : FiniteDimensional k (Paths k d ⧸ relationSpace P) := inferInstance
  exact inferInstanceAs (FiniteDimensional k
    (k × k × k × Arrows k d × Arrows k d × (Paths k d ⧸ relationSpace P)))

open CategoryTheory in
/-- Actual global dimensions of the constructed finite-dimensional encoding. -/
theorem globalDimension_le_two :
    (⨆ N : ModuleCat.{max u v} (B P), projectiveDimension N) ≤ (2 : ℕ) ∧
    (⨆ N : ModuleCat.{max u v} (B P)ᵐᵒᵖ, projectiveDimension N) ≤ (2 : ℕ) :=
  ThreeVertexAlgebra.globalDimension_le_two (composition P)

/-- Includes a length-two residue class as the 0-to-2 component. -/
public def lengthTwo : (Paths k d ⧸ relationSpace P) →ₗ[k] B P where
  toFun z := (0, 0, 0, 0, 0, z)
  map_add' x y := by
    change ((0, 0, 0, 0, 0, x+y) : B P) = (0, 0, 0, 0, 0, x) + (0, 0, 0, 0, 0, y)
    rw [ThreeVertexAlgebra.add_eq (composition P)]
    simp
  map_smul' c x := by
    change ((0, 0, 0, 0, 0, c • x) : B P) = c • (0, 0, 0, 0, 0, x)
    rw [ThreeVertexAlgebra.smul_eq (composition P)]
    simp

public def pathMap : Paths k d →ₗ[k] B P := (lengthTwo P).comp (relationSpace P).mkQ

/-- This records that no additional linear length-two relation was introduced. -/
theorem pathMap_eq_zero_iff (z : Paths k d) : pathMap P z = 0 ↔ z ∈ relationSpace P := by
  have hi : Function.Injective (lengthTwo P) := by
    intro x y h
    exact congrArg (fun a : B P => a.2.2.2.2.2) h
  rw [pathMap, LinearMap.comp_apply, (map_eq_zero_iff _ hi)]
  exact Submodule.Quotient.mk_eq_zero _

/-- Arrows s,a_1,...,a_d from vertex 0 to 1; index zero is s. -/
public def arrow01 (i : Fin (d + 1)) : B P := (0, 0, 0, basis i, 0, 0)
/-- Arrows s',a'_1,...,a'_d from vertex 1 to 2; index zero is s'. -/
public def arrow12 (i : Fin (d + 1)) : B P := (0, 0, 0, 0, basis i, 0)

lemma arrow_product (i j : Fin (d + 1)) :
    arrow12 P i * arrow01 P j = pathMap P (basis i ⊗ₜ[k] basis j) := by
  change ThreeVertexAlgebra.mul (composition P) (0,0,0,0,basis i,0)
    (0,0,0,basis j,0,0) = (0,0,0,0,0,(relationSpace P).mkQ (basis i ⊗ₜ[k] basis j))
  simp [ThreeVertexAlgebra.mul, composition]

/-- Equation a'_h s = s' a_h, with exactly the manuscript's composition order. -/
theorem commutation_holds (h : Fin d) :
    arrow12 P h.succ * arrow01 P 0 = arrow12 P 0 * arrow01 P h.succ := by
  rw [arrow_product, arrow_product, ← sub_eq_zero, ← map_sub]
  exact (pathMap_eq_zero_iff P _).mpr (Submodule.subset_span (Or.inl ⟨h, rfl⟩))

/-- Every homogenized defining equation holds in the constructed algebra. -/
theorem homogenized_holds (j : Fin t) :
    (∑ h, ∑ l, P.quadratic j h l • (arrow12 P h.succ * arrow01 P l.succ)) +
    (∑ h, P.linear j h • (arrow12 P 0 * arrow01 P h.succ)) +
    P.constant j • (arrow12 P 0 * arrow01 P 0) = 0 := by
  have hz := (pathMap_eq_zero_iff P (homogenized P j)).mpr
    (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
  simpa only [homogenized, map_add, map_sum, map_smul, ← arrow_product] using hz
end LittleFinitistic.QuadraticEncoding

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.CornerSpaces ===
section
namespace OAI

namespace LittleFinitistic.CornerSpaces
open ThreeVertexAlgebra

universe u
variable {k V W U : Type u} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]
variable (μ : W →ₗ[k] V →ₗ[k] U)

/-- The actual two-sided corner e_i B e_j as a vector subspace. -/
public def corner (i j : Fin 3) : Submodule k (ThreeVertexAlgebra μ) where
  carrier := {x | vertex μ i * x * vertex μ j = x}
  zero_mem' := by
    change vertex μ i * (0 : ThreeVertexAlgebra μ) * vertex μ j = 0
    rw [mul_zero,zero_mul]
  add_mem' := by
    intro x y hx hy
    change vertex μ i * x * vertex μ j = x at hx
    change vertex μ i * y * vertex μ j = y at hy
    change vertex μ i * (x+y) * vertex μ j = x+y
    rw [mul_add,add_mul,hx,hy]
  smul_mem' := by
    intro r x hx
    change vertex μ i * x * vertex μ j = x at hx
    change vertex μ i * (r • x) * vertex μ j = r • x
    rw [mul_smul_comm,smul_mul_assoc,hx]

public noncomputable def corner10Equiv : corner μ 1 0 ≃ₗ[k] V where
  toFun x := x.val.2.2.2.1
  invFun v := ⟨(0,0,0,v,0,0),by
    change mul μ (mul μ (vertex μ 1) (0,0,0,v,0,0)) (vertex μ 0) = _
    simp [vertex,mul]⟩
  left_inv x := by
    apply Subtype.ext
    have hx := x.property
    change mul μ (mul μ (vertex μ 1) x.val) (vertex μ 0) = x.val at hx
    simpa [vertex,mul] using hx
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public noncomputable def corner21Equiv : corner μ 2 1 ≃ₗ[k] W where
  toFun x := x.val.2.2.2.2.1
  invFun w := ⟨(0,0,0,0,w,0),by
    change mul μ (mul μ (vertex μ 2) (0,0,0,0,w,0)) (vertex μ 1) = _
    simp [vertex,mul]⟩
  left_inv x := by
    apply Subtype.ext
    have hx := x.property
    change mul μ (mul μ (vertex μ 2) x.val) (vertex μ 1) = x.val at hx
    simpa [vertex,mul] using hx
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public noncomputable def corner20Equiv : corner μ 2 0 ≃ₗ[k] U where
  toFun x := x.val.2.2.2.2.2
  invFun u := ⟨(0,0,0,0,0,u),by
    change mul μ (mul μ (vertex μ 2) (0,0,0,0,0,u)) (vertex μ 0) = _
    simp [vertex,mul]⟩
  left_inv x := by
    apply Subtype.ext
    have hx := x.property
    change mul μ (mul μ (vertex μ 2) x.val) (vertex μ 0) = x.val at hx
    simpa [vertex,mul] using hx
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A diagonal corner has only its scalar trivial path. -/
public noncomputable def diagonalEquiv (i : Fin 3) : corner μ i i ≃ₗ[k] k where
  toFun x := if i = 0 then x.val.1 else if i = 1 then x.val.2.1 else x.val.2.2.1
  invFun c := ⟨c • vertex μ i,by
    change vertex μ i * (c • vertex μ i) * vertex μ i = c • vertex μ i
    rw [mul_smul_comm,smul_mul_assoc]
    have hi := (directedSystem μ).idem i
    change vertex μ i * vertex μ i = vertex μ i at hi
    rw [hi,hi]⟩
  left_inv x := by
    apply Subtype.ext
    have hx := x.property
    change mul μ (mul μ (vertex μ i) x.val) (vertex μ i) = x.val at hx
    fin_cases i <;> simpa [vertex,mul,smul_eq μ] using hx
  right_inv c := by fin_cases i <;> simp [vertex,smul_eq μ]
  map_add' x y := by fin_cases i <;> rfl
  map_smul' c x := by fin_cases i <;> rfl

/-- No path points backwards in the actual algebra. -/
theorem corner_zero_of_lt (i j : Fin 3) (hij : i < j) (x : corner μ i j) : x = 0 := by
  apply Subtype.ext
  have hx := x.property
  change (directedSystem μ).e i * x.val * (directedSystem μ).e j = x.val at hx
  rw [(directedSystem μ).directed j i hij x.val] at hx
  exact hx.symm
end LittleFinitistic.CornerSpaces

end OAI
end

namespace OAI.Finitistic
noncomputable section
open scoped TensorProduct
open CategoryTheory
public def _milestoneProp_1 : Prop := ∀ {d t : ℕ} (P : OAI.LittleFinitistic.QuadraticEncoding.Relations ℂ d t) (j : Fin t), (∑ h, ∑ l, P.quadratic j h l • (OAI.LittleFinitistic.QuadraticEncoding.arrow12 P h.succ * OAI.LittleFinitistic.QuadraticEncoding.arrow01 P l.succ)) + (∑ h, P.linear j h • (OAI.LittleFinitistic.QuadraticEncoding.arrow12 P 0 * OAI.LittleFinitistic.QuadraticEncoding.arrow01 P h.succ)) + P.constant j • (OAI.LittleFinitistic.QuadraticEncoding.arrow12 P 0 * OAI.LittleFinitistic.QuadraticEncoding.arrow01 P 0) = 0
end
end OAI.Finitistic

namespace OMA.R_mo_438166_R2
def H1 : Prop := OAI.Finitistic._milestoneProp_1
def H2 : Prop := OAI.Finitistic._milestoneProp_1 → ∃ (K : Type) (_ : CommRing K) (A : Type) (_ : Ring A) (_ : Algebra K A), IsNoetherianRing K ∧ ringKrullDim K < ⊤ ∧ Module.Finite K A ∧ OMA.S_mo_438166.littleFinitisticDimension A = ⊤
theorem main : H1 → H2 → type_of% @OMA.S_mo_438166.main :=
  fun h1 h2 => h2 h1
end OMA.R_mo_438166_R2
