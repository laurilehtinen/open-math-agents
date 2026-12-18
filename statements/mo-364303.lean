import Mathlib

/-!
# Invertible bimodule for hereditary algebras

Source: https://mathoverflow.net/questions/364303
Credit: @laurilehtinen

Let `A = KQ` be the path algebra over a field `K` of a finite acyclic quiver `Q`, with enveloping
algebra `A^e = A ⊗_K A^op`. The MathOverflow question asks: when is it true that the
Auslander-Reiten translate `τ_{A^e}(A)` is isomorphic to `A` both as a left `A`-module and as a
right `A`-module?

Formalization.
* A finite quiver `Q` on a finite vertex type `V` is given by Mathlib's `Quiver.{0} V` (arrows in
  `Type`) with `Fintype (u ⟶ v)` for all `u v : V`. It is acyclic (`IsAcyclic V`) when every
  closed path has length `0`.
* `PathAlgebra K V` is the path algebra `KQ`: finitely supported `K`-linear combinations of paths
  `Σ u v : V, Quiver.Path u v`, with multiplication by path concatenation (`p * q = p.comp q` when
  endpoints match, and `0` otherwise). Both the question (`τ_{A^e}(A) ≅ A` as left and as right
  `A`-modules) and the classification (components isomorphic to `0 → 1 ← 2` or `0 ← 1 → 2`) are
  invariant under passing to the opposite quiver, so either path-composition order gives the same
  theorem.
* `EnvelopingAlgebra K V` is `A ⊗[K] Aᵐᵒᵖ`, acting on `A` (wrapped as `BimoduleA K V`) by
  `(a ⊗ op b) • x = a * x * b`.
* A minimal projective presentation `P₁ →[f] P₀ →[p] M → 0` over a ring `Λ` (`IsMinimalProjPres`)
  consists of finitely generated projective `Λ`-modules `P₁, P₀`, a surjection `p` with
  `range f = ker p`, and superfluous kernels `ker p ≤ P₀` and `ker f ≤ P₁`.
* For a `K`-algebra `Λ`, the transpose `Transpose Λ f` is the cokernel of
  `Hom_Λ(f, Λ) : Hom_Λ(P₀, Λ) → Hom_Λ(P₁, Λ)` as a `Λᵐᵒᵖ`-module, and the Auslander-Reiten
  translate `ARTranslate K Λ f` is its `K`-dual `Hom_K(Transpose Λ f, K)` as a left `Λ`-module.
* `HasTauIsoA K V` states that `A` admits a minimal projective `A^e`-presentation whose
  Auslander-Reiten translate is isomorphic to `A` both as a left `A`-module (via `a ↦ a ⊗ 1`) and
  as a right `A`-module (i.e. as a left `Aᵐᵒᵖ`-module via `op b ↦ 1 ⊗ op b`).
* The classification characterizes this property as: every connected component of `Q` is isomorphic
  as a quiver to `A3Sink` (`0 → 1 ← 2`) or `A3Source` (`0 ← 1 → 2`).
-/

namespace OMA.S_mo_364303

open scoped TensorProduct

/-- A quiver is acyclic if every closed path has length zero. -/
def IsAcyclic (V : Type) [Quiver.{0} V] : Prop :=
  ∀ (v : V) (p : Quiver.Path v v), p.length = 0

/-- The index type of all directed paths in a quiver. -/
abbrev PathKey (V : Type) [Quiver.{0} V] : Type :=
  Σ u v : V, Quiver.Path u v

/-- The path algebra `KQ` of a quiver on vertex type `V` over a field `K`. -/
structure PathAlgebra (K V : Type) [Field K] [Quiver.{0} V] where
  toFinsupp : PathKey V →₀ K

namespace PathAlgebra

variable {K V : Type} [Field K] [Quiver.{0} V]

noncomputable instance : Zero (PathAlgebra K V) := ⟨⟨0⟩⟩
noncomputable instance : Add (PathAlgebra K V) := ⟨fun x y => ⟨x.toFinsupp + y.toFinsupp⟩⟩
noncomputable instance : Neg (PathAlgebra K V) := ⟨fun x => ⟨-x.toFinsupp⟩⟩
noncomputable instance : Sub (PathAlgebra K V) := ⟨fun x y => ⟨x.toFinsupp - y.toFinsupp⟩⟩
noncomputable instance : SMul ℕ (PathAlgebra K V) := ⟨fun n x => ⟨n • x.toFinsupp⟩⟩
noncomputable instance : SMul ℤ (PathAlgebra K V) := ⟨fun n x => ⟨n • x.toFinsupp⟩⟩
noncomputable instance : SMul K (PathAlgebra K V) := ⟨fun c x => ⟨c • x.toFinsupp⟩⟩

noncomputable instance : AddCommGroup (PathAlgebra K V) :=
  Function.Injective.addCommGroup PathAlgebra.toFinsupp
    (fun ⟨_⟩ ⟨_⟩ h => congrArg PathAlgebra.mk h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

noncomputable instance : Module K (PathAlgebra K V) :=
  Function.Injective.module K
    { toFun := PathAlgebra.toFinsupp
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun ⟨_⟩ ⟨_⟩ h => congrArg PathAlgebra.mk h)
    (fun _ _ => rfl)

/-- Basis element corresponding to a single path `p` from `u` to `v` with scalar `c`. -/
noncomputable def single {u v : V} (p : Quiver.Path u v) (c : K) : PathAlgebra K V :=
  ⟨Finsupp.single ⟨u, v, p⟩ c⟩

/-- Transport the start vertex of a path along an equality of vertices. -/
def pathCastLeft {u u' v : V} (h : u = u') (p : Quiver.Path u' v) : Quiver.Path u v :=
  h ▸ p

/-- Concatenation of two basis paths in `PathKey V →₀ K`. -/
noncomputable def mulKey (K : Type) [Field K] (p q : PathKey V) : PathKey V →₀ K := by
  classical
  exact if h : p.2.1 = q.1 then
    Finsupp.single ⟨p.1, q.2.1, p.2.2.comp (pathCastLeft h q.2.2)⟩ (1 : K)
  else 0

/-- `K`-bilinear multiplication map on `PathKey V →₀ K`. -/
noncomputable def mulLin (K : Type) [Field K] :
    (PathKey V →₀ K) →ₗ[K] (PathKey V →₀ K) →ₗ[K] (PathKey V →₀ K) :=
  Finsupp.lsum K fun p =>
    LinearMap.toSpanSingleton K ((PathKey V →₀ K) →ₗ[K] (PathKey V →₀ K))
      (Finsupp.lsum K fun q => LinearMap.toSpanSingleton K (PathKey V →₀ K) (mulKey K p q))

noncomputable instance : Mul (PathAlgebra K V) :=
  ⟨fun x y => ⟨mulLin K x.toFinsupp y.toFinsupp⟩⟩

/-- Unit element `∑ v : V, e_v` for a finite vertex set. -/
noncomputable def oneFinsupp [Fintype V] : PathKey V →₀ K :=
  ∑ v : V, Finsupp.single ⟨v, v, Quiver.Path.nil⟩ (1 : K)

noncomputable instance [Fintype V] : One (PathAlgebra K V) := ⟨⟨oneFinsupp⟩⟩

noncomputable instance [Fintype V] : Ring (PathAlgebra K V) where
  left_distrib a b c := congrArg PathAlgebra.mk (map_add (mulLin K a.toFinsupp) b.toFinsupp c.toFinsupp)
  right_distrib a b c := congrArg PathAlgebra.mk
    (by change mulLin K (a.toFinsupp + b.toFinsupp) c.toFinsupp = _; rw [map_add]; rfl)
  zero_mul a := congrArg PathAlgebra.mk (by change mulLin K 0 a.toFinsupp = 0; simp)
  mul_zero a := congrArg PathAlgebra.mk (map_zero (mulLin K a.toFinsupp))
  mul_assoc a b c := by
    classical
    apply congrArg PathAlgebra.mk
    change mulLin K (mulLin K a.toFinsupp b.toFinsupp) c.toFinsupp =
      mulLin K a.toFinsupp (mulLin K b.toFinsupp c.toFinsupp)
    have hsingle : ∀ (p q : PathKey V),
        mulLin K (Finsupp.single p (1 : K)) (Finsupp.single q (1 : K)) = mulKey K p q := by
      intro p q; simp [mulLin]
    have hassoc : ∀ x y z : PathKey V →₀ K,
        mulLin K (mulLin K x y) z = mulLin K x (mulLin K y z) := by
      intro x
      induction x using Finsupp.induction_linear with
      | zero => intro y z; simp
      | add x₁ x₂ ih₁ ih₂ =>
        intro y z; simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
      | single p cp =>
        intro y
        induction y using Finsupp.induction_linear with
        | zero => intro z; simp
        | add y₁ y₂ ih₁ ih₂ =>
          intro z; simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
        | single q cq =>
          intro z
          induction z using Finsupp.induction_linear with
          | zero => simp
          | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
          | single r cr =>
            rw [show Finsupp.single p cp = cp • Finsupp.single p (1 : K) by simp,
                show Finsupp.single q cq = cq • Finsupp.single q (1 : K) by simp,
                show Finsupp.single r cr = cr • Finsupp.single r (1 : K) by simp]
            simp only [map_smul, LinearMap.smul_apply, hsingle]
            congr 1; congr 1; congr 1
            by_cases hpq : p.2.1 = q.1
            · by_cases hqr : q.2.1 = r.1
              · simp only [mulKey, hpq, hqr, ↓reduceDIte, hsingle]
                cases p with | mk u₁ p' => cases p' with | mk v₁ pp =>
                cases q with | mk u₂ q' => cases q' with | mk v₂ qq =>
                cases r with | mk u₃ r' => cases r' with | mk v₃ rr =>
                dsimp at hpq hqr; subst hpq; subst hqr
                simp [pathCastLeft, Quiver.Path.comp_assoc]
              · simp only [mulKey, hpq, hqr, ↓reduceDIte, map_zero]
                cases p with | mk u₁ p' => cases p' with | mk v₁ pp =>
                cases q with | mk u₂ q' => cases q' with | mk v₂ qq =>
                dsimp at hpq hqr; subst hpq
                simp [mulKey, hsingle, hqr]
            · simp only [mulKey, hpq, ↓reduceDIte, map_zero, LinearMap.zero_apply]
              by_cases hqr : q.2.1 = r.1
              · simp only [hqr, ↓reduceDIte, hsingle]
                cases q with | mk u₂ q' => cases q' with | mk v₂ qq =>
                cases r with | mk u₃ r' => cases r' with | mk v₃ rr =>
                dsimp at hpq hqr; subst hqr
                simp [mulKey, hpq]
              · simp [hqr]
    exact hassoc a.toFinsupp b.toFinsupp c.toFinsupp
  one_mul a := by
    classical
    apply congrArg PathAlgebra.mk
    change mulLin K oneFinsupp a.toFinsupp = a.toFinsupp
    have hsingle : ∀ (p q : PathKey V),
        mulLin K (Finsupp.single p (1 : K)) (Finsupp.single q (1 : K)) = mulKey K p q := by
      intro p q; simp [mulLin]
    have hone : ∀ y : PathKey V →₀ K, mulLin K oneFinsupp y = y := by
      intro y
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | single q cq =>
        rw [show Finsupp.single q cq = cq • Finsupp.single q (1 : K) by simp, map_smul]
        congr 1
        simp only [oneFinsupp, map_sum, LinearMap.sum_apply, hsingle, mulKey]
        rw [Finset.sum_eq_single q.1]
        · cases q with | mk u q' => cases q' with | mk w qq =>
          simp [pathCastLeft]
        · intro v _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
    exact hone a.toFinsupp
  mul_one a := by
    classical
    apply congrArg PathAlgebra.mk
    change mulLin K a.toFinsupp oneFinsupp = a.toFinsupp
    have hsingle : ∀ (p q : PathKey V),
        mulLin K (Finsupp.single p (1 : K)) (Finsupp.single q (1 : K)) = mulKey K p q := by
      intro p q; simp [mulLin]
    have hone : ∀ x : PathKey V →₀ K, mulLin K x oneFinsupp = x := by
      intro x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
      | single p cp =>
        rw [show Finsupp.single p cp = cp • Finsupp.single p (1 : K) by simp,
            map_smul, LinearMap.smul_apply]
        congr 1
        simp only [oneFinsupp, map_sum, hsingle, mulKey]
        rw [Finset.sum_eq_single p.2.1]
        · cases p with | mk u p' => cases p' with | mk w pp =>
          simp [pathCastLeft]
        · intro v _ hne; simp [Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
    exact hone a.toFinsupp

noncomputable instance [Fintype V] : Algebra K (PathAlgebra K V) :=
  Algebra.ofModule
    (fun c x y => congrArg PathAlgebra.mk
      (by change mulLin K (c • x.toFinsupp) y.toFinsupp = _; rw [map_smul]; rfl))
    (fun c x y => congrArg PathAlgebra.mk
      (map_smul (mulLin K x.toFinsupp) c y.toFinsupp))

end PathAlgebra

/-- The enveloping algebra `A^e = A ⊗_K A^op` of `A = KQ`. -/
abbrev EnvelopingAlgebra (K V : Type) [Field K] [Fintype V] [Quiver.{0} V] : Type :=
  PathAlgebra K V ⊗[K] (PathAlgebra K V)ᵐᵒᵖ

/-- `A = KQ` viewed as a left `A^e`-module via `(a ⊗ op b) • x = a * x * b`. -/
structure BimoduleA (K V : Type) [Field K] [Fintype V] [Quiver.{0} V] where
  val : PathAlgebra K V

namespace BimoduleA

variable {K V : Type} [Field K] [Fintype V] [Quiver.{0} V]

noncomputable instance : Zero (BimoduleA K V) := ⟨⟨0⟩⟩
noncomputable instance : Add (BimoduleA K V) := ⟨fun x y => ⟨x.val + y.val⟩⟩
noncomputable instance : Neg (BimoduleA K V) := ⟨fun x => ⟨-x.val⟩⟩
noncomputable instance : Sub (BimoduleA K V) := ⟨fun x y => ⟨x.val - y.val⟩⟩
noncomputable instance : SMul ℕ (BimoduleA K V) := ⟨fun n x => ⟨n • x.val⟩⟩
noncomputable instance : SMul ℤ (BimoduleA K V) := ⟨fun n x => ⟨n • x.val⟩⟩

noncomputable instance : AddCommGroup (BimoduleA K V) :=
  Function.Injective.addCommGroup BimoduleA.val
    (fun ⟨_⟩ ⟨_⟩ h => congrArg BimoduleA.mk h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The algebra homomorphism `A^e → End_K(A)` giving the canonical `A`-bimodule structure on `A`. -/
noncomputable def actionHom (K V : Type) [Field K] [Fintype V] [Quiver.{0} V] :
    EnvelopingAlgebra K V →ₐ[K] Module.End K (PathAlgebra K V) :=
  let f : PathAlgebra K V →ₐ[K] Module.End K (PathAlgebra K V) :=
    { toFun := LinearMap.mulLeft K
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp
      map_zero' := by ext x; simp
      map_add' := fun a b => by ext x; simp [add_mul]
      commutes' := fun c => by ext x; simp [Algebra.algebraMap_eq_smul_one] }
  let g : (PathAlgebra K V)ᵐᵒᵖ →ₐ[K] Module.End K (PathAlgebra K V) :=
    { toFun := fun b => LinearMap.mulRight K b.unop
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp [mul_assoc]
      map_zero' := by ext x; simp
      map_add' := fun a b => by ext x; simp [mul_add]
      commutes' := fun c => by ext x; simp [Algebra.algebraMap_eq_smul_one] }
  Algebra.TensorProduct.lift f g (fun a b => by ext x; simp [f, g, mul_assoc])

noncomputable instance : Module (EnvelopingAlgebra K V) (BimoduleA K V) where
  smul r x := ⟨actionHom K V r x.val⟩
  one_smul x := congrArg BimoduleA.mk (by simp)
  mul_smul r s x := congrArg BimoduleA.mk (by
    change actionHom K V (r * s) x.val = actionHom K V r (actionHom K V s x.val)
    rw [map_mul]; rfl)
  smul_zero r := congrArg BimoduleA.mk (map_zero (actionHom K V r))
  smul_add r x y := congrArg BimoduleA.mk (map_add (actionHom K V r) x.val y.val)
  add_smul r s x := congrArg BimoduleA.mk (by
    change actionHom K V (r + s) x.val = actionHom K V r x.val + actionHom K V s x.val
    rw [map_add]; rfl)
  zero_smul x := congrArg BimoduleA.mk (by simp)

end BimoduleA

/-- A submodule `N` of `M` is superfluous if `L ⊔ N = ⊤` implies `L = ⊤`. -/
def IsSuperfluous {Λ M : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] (N : Submodule Λ M) : Prop :=
  ∀ L : Submodule Λ M, L ⊔ N = ⊤ → L = ⊤

/-- A minimal projective presentation `P₁ →[f] P₀ →[p] M → 0` of a left `Λ`-module `M`. -/
def IsMinimalProjPres (Λ M : Type) [Ring Λ] [AddCommGroup M] [Module Λ M]
    (P₁ P₀ : Type) [AddCommGroup P₁] [Module Λ P₁] [AddCommGroup P₀] [Module Λ P₀]
    (f : P₁ →ₗ[Λ] P₀) (p : P₀ →ₗ[Λ] M) : Prop :=
  Module.Projective Λ P₀ ∧ Module.Finite Λ P₀ ∧
  Module.Projective Λ P₁ ∧ Module.Finite Λ P₁ ∧
  Function.Surjective p ∧
  LinearMap.range f = LinearMap.ker p ∧
  IsSuperfluous (LinearMap.ker p) ∧
  IsSuperfluous (LinearMap.ker f)

/-- `Hom_Λ(P, Λ)` equipped with its canonical right `Λ`-module (`Λᵐᵒᵖ`-module) structure. -/
structure DualHom (Λ P : Type) [Ring Λ] [AddCommGroup P] [Module Λ P] where
  toLinearMap : P →ₗ[Λ] Λ

namespace DualHom

variable {Λ P : Type} [Ring Λ] [AddCommGroup P] [Module Λ P]

instance : Zero (DualHom Λ P) := ⟨⟨0⟩⟩
instance : Add (DualHom Λ P) := ⟨fun φ ψ => ⟨φ.toLinearMap + ψ.toLinearMap⟩⟩
instance : Neg (DualHom Λ P) := ⟨fun φ => ⟨-φ.toLinearMap⟩⟩
instance : Sub (DualHom Λ P) := ⟨fun φ ψ => ⟨φ.toLinearMap - ψ.toLinearMap⟩⟩
instance : SMul ℕ (DualHom Λ P) := ⟨fun n φ => ⟨n • φ.toLinearMap⟩⟩
instance : SMul ℤ (DualHom Λ P) := ⟨fun n φ => ⟨n • φ.toLinearMap⟩⟩

instance : AddCommGroup (DualHom Λ P) :=
  Function.Injective.addCommGroup DualHom.toLinearMap
    (fun ⟨_⟩ ⟨_⟩ h => congrArg DualHom.mk h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module Λᵐᵒᵖ (DualHom Λ P) where
  smul a φ := ⟨{
    toFun := fun x => φ.toLinearMap x * a.unop
    map_add' := fun x y => by simp [add_mul]
    map_smul' := fun r x => by simp [mul_assoc] }⟩
  one_smul φ := by apply congrArg DualHom.mk; ext x; exact mul_one _
  mul_smul a b φ := by apply congrArg DualHom.mk; ext x; exact (mul_assoc _ _ _).symm
  smul_zero a := by apply congrArg DualHom.mk; ext x; exact zero_mul _
  smul_add a φ ψ := by apply congrArg DualHom.mk; ext x; exact add_mul _ _ _
  add_smul a b φ := by apply congrArg DualHom.mk; ext x; exact mul_add _ _ _
  zero_smul φ := by apply congrArg DualHom.mk; ext x; exact mul_zero _

instance {K : Type} [Field K] [Algebra K Λ] : Module K (DualHom Λ P) where
  smul c φ := ⟨{
    toFun := fun x => φ.toLinearMap x * algebraMap K Λ c
    map_add' := fun x y => by simp [add_mul]
    map_smul' := fun r x => by simp [mul_assoc] }⟩
  one_smul φ := by apply congrArg DualHom.mk; ext x; simp
  mul_smul c d φ := by
    apply congrArg DualHom.mk; ext x
    change φ.toLinearMap x * algebraMap K Λ (c * d) =
      (φ.toLinearMap x * algebraMap K Λ d) * algebraMap K Λ c
    rw [mul_assoc, ← map_mul, mul_comm d c]
  smul_zero c := by apply congrArg DualHom.mk; ext x; exact zero_mul _
  smul_add c φ ψ := by apply congrArg DualHom.mk; ext x; exact add_mul _ _ _
  add_smul c d φ := by
    apply congrArg DualHom.mk; ext x
    change φ.toLinearMap x * algebraMap K Λ (c + d) =
      φ.toLinearMap x * algebraMap K Λ c + φ.toLinearMap x * algebraMap K Λ d
    rw [map_add, mul_add]
  zero_smul φ := by apply congrArg DualHom.mk; ext x; simp

instance {K : Type} [Field K] [Algebra K Λ] : IsScalarTower K Λᵐᵒᵖ (DualHom Λ P) where
  smul_assoc c a φ := by
    apply congrArg DualHom.mk; ext x
    change φ.toLinearMap x * MulOpposite.unop (c • a) =
      (φ.toLinearMap x * MulOpposite.unop a) * algebraMap K Λ c
    rw [Algebra.smul_def, MulOpposite.unop_mul]
    change φ.toLinearMap x * (MulOpposite.unop a * algebraMap K Λ c) = _
    rw [mul_assoc]

instance {K : Type} [Field K] [Algebra K Λ] : SMulCommClass Λᵐᵒᵖ K (DualHom Λ P) where
  smul_comm a c φ := by
    apply congrArg DualHom.mk; ext x
    change (φ.toLinearMap x * algebraMap K Λ c) * MulOpposite.unop a =
      (φ.toLinearMap x * MulOpposite.unop a) * algebraMap K Λ c
    rw [mul_assoc, Algebra.commutes, ← mul_assoc]

end DualHom

/-- The `Λᵐᵒᵖ`-linear pullback `f* : Hom_Λ(P₀, Λ) → Hom_Λ(P₁, Λ)`. -/
def dualMap (Λ : Type) [Ring Λ]
    {P₁ P₀ : Type} [AddCommGroup P₁] [Module Λ P₁] [AddCommGroup P₀] [Module Λ P₀]
    (f : P₁ →ₗ[Λ] P₀) : DualHom Λ P₀ →ₗ[Λᵐᵒᵖ] DualHom Λ P₁ where
  toFun φ := ⟨φ.toLinearMap.comp f⟩
  map_add' _ _ := by apply congrArg DualHom.mk; ext _; rfl
  map_smul' _ _ := by apply congrArg DualHom.mk; ext _; rfl

/-- The transpose `Tr_Λ(M) = coker(f*)` associated to a presentation `f : P₁ → P₀`. -/
abbrev Transpose (Λ : Type) [Ring Λ]
    {P₁ P₀ : Type} [AddCommGroup P₁] [Module Λ P₁] [AddCommGroup P₀] [Module Λ P₀]
    (f : P₁ →ₗ[Λ] P₀) : Type :=
  DualHom Λ P₁ ⧸ LinearMap.range (dualMap Λ f)

/-- The Auslander-Reiten translate `τ_Λ(M) = Hom_K(Tr_Λ(M), K)` as a left `Λ`-module. -/
structure ARTranslate (K Λ : Type) [Field K] [Ring Λ] [Algebra K Λ]
    {P₁ P₀ : Type} [AddCommGroup P₁] [Module Λ P₁] [AddCommGroup P₀] [Module Λ P₀]
    (f : P₁ →ₗ[Λ] P₀) where
  toLinearMap : Transpose Λ f →ₗ[K] K

namespace ARTranslate

variable {K Λ : Type} [Field K] [Ring Λ] [Algebra K Λ]
  {P₁ P₀ : Type} [AddCommGroup P₁] [Module Λ P₁] [AddCommGroup P₀] [Module Λ P₀]
  {f : P₁ →ₗ[Λ] P₀}

instance : Zero (ARTranslate K Λ f) := ⟨⟨0⟩⟩
instance : Add (ARTranslate K Λ f) := ⟨fun φ ψ => ⟨φ.toLinearMap + ψ.toLinearMap⟩⟩
instance : Neg (ARTranslate K Λ f) := ⟨fun φ => ⟨-φ.toLinearMap⟩⟩
instance : Sub (ARTranslate K Λ f) := ⟨fun φ ψ => ⟨φ.toLinearMap - ψ.toLinearMap⟩⟩
instance : SMul ℕ (ARTranslate K Λ f) := ⟨fun n φ => ⟨n • φ.toLinearMap⟩⟩
instance : SMul ℤ (ARTranslate K Λ f) := ⟨fun n φ => ⟨n • φ.toLinearMap⟩⟩

instance : AddCommGroup (ARTranslate K Λ f) :=
  Function.Injective.addCommGroup ARTranslate.toLinearMap
    (fun ⟨_⟩ ⟨_⟩ h => congrArg ARTranslate.mk h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Scalar action of `Λ` on `ARTranslate K Λ f`. -/
def arSmul (a : Λ) (ψ : ARTranslate K Λ f) : ARTranslate K Λ f :=
  ⟨{ toFun := fun y => ψ.toLinearMap (MulOpposite.op a • y)
     map_add' := fun x y => by rw [smul_add, map_add]
     map_smul' := fun c y => by
       have hc : MulOpposite.op a • (c • y) = c • (MulOpposite.op a • y) := by
         induction y using Submodule.Quotient.induction_on with
         | _ x =>
           change Submodule.Quotient.mk (MulOpposite.op a • (c • x)) =
             Submodule.Quotient.mk (c • (MulOpposite.op a • x))
           rw [smul_comm]
       rw [hc, map_smul]; rfl }⟩

instance : Module Λ (ARTranslate K Λ f) where
  smul := arSmul
  one_smul ψ := congrArg ARTranslate.mk (LinearMap.ext fun y => by
    change ψ.toLinearMap (MulOpposite.op (1 : Λ) • y) = ψ.toLinearMap y
    rw [MulOpposite.op_one, one_smul])
  mul_smul a b ψ := congrArg ARTranslate.mk (LinearMap.ext fun y => by
    change ψ.toLinearMap (MulOpposite.op (a * b) • y) =
      ψ.toLinearMap (MulOpposite.op b • (MulOpposite.op a • y))
    rw [MulOpposite.op_mul, mul_smul])
  smul_zero a := congrArg ARTranslate.mk (LinearMap.ext fun _ => rfl)
  smul_add a ψ₁ ψ₂ := congrArg ARTranslate.mk (LinearMap.ext fun _ => rfl)
  add_smul a b ψ := congrArg ARTranslate.mk (LinearMap.ext fun y => by
    change ψ.toLinearMap (MulOpposite.op (a + b) • y) =
      ψ.toLinearMap (MulOpposite.op a • y) + ψ.toLinearMap (MulOpposite.op b • y)
    rw [MulOpposite.op_add, add_smul, map_add])
  zero_smul ψ := congrArg ARTranslate.mk (LinearMap.ext fun y => by
    change ψ.toLinearMap (MulOpposite.op (0 : Λ) • y) = 0
    rw [MulOpposite.op_zero, zero_smul, map_zero])

end ARTranslate

/-- `τ_{A^e}(A) ≅ A` as a left `A`-module and as a right `A`-module (for a minimal projective
presentation of `A` over `A^e`). -/
def HasTauIsoA (K V : Type) [Field K] [Fintype V] [Quiver.{0} V] : Prop :=
  ∃ (P₁ P₀ : Type) (_ : AddCommGroup P₁) (_ : Module (EnvelopingAlgebra K V) P₁)
    (_ : AddCommGroup P₀) (_ : Module (EnvelopingAlgebra K V) P₀)
    (f : P₁ →ₗ[EnvelopingAlgebra K V] P₀) (p : P₀ →ₗ[EnvelopingAlgebra K V] BimoduleA K V),
    IsMinimalProjPres (EnvelopingAlgebra K V) (BimoduleA K V) P₁ P₀ f p ∧
    letI : Module (PathAlgebra K V) (ARTranslate K (EnvelopingAlgebra K V) f) :=
      Module.compHom (ARTranslate K (EnvelopingAlgebra K V) f)
        (Algebra.TensorProduct.includeLeft : PathAlgebra K V →ₐ[K] EnvelopingAlgebra K V).toRingHom
    letI : Module (PathAlgebra K V)ᵐᵒᵖ (ARTranslate K (EnvelopingAlgebra K V) f) :=
      Module.compHom (ARTranslate K (EnvelopingAlgebra K V) f)
        (Algebra.TensorProduct.includeRight :
          (PathAlgebra K V)ᵐᵒᵖ →ₐ[K] EnvelopingAlgebra K V).toRingHom
    Nonempty (ARTranslate K (EnvelopingAlgebra K V) f ≃ₗ[PathAlgebra K V] PathAlgebra K V) ∧
    Nonempty (ARTranslate K (EnvelopingAlgebra K V) f ≃ₗ[(PathAlgebra K V)ᵐᵒᵖ] PathAlgebra K V)

/-- Undirected adjacency in a quiver. -/
def UndirAdj {V : Type} [Quiver.{0} V] (u v : V) : Prop :=
  Nonempty (u ⟶ v) ∨ Nonempty (v ⟶ u)

/-- Same connected component in the underlying undirected graph of a quiver. -/
def SameComponent {V : Type} [Quiver.{0} V] (u v : V) : Prop :=
  Relation.ReflTransGen UndirAdj u v

/-- Induced full subquiver on a subtype of vertices. -/
instance subquiverInst {V : Type} [Quiver.{0} V] (P : V → Prop) : Quiver.{0} {v : V // P v} where
  Hom x y := x.1 ⟶ y.1

/-- Isomorphism of quivers: a bijection of vertices with bijections on all arrow sets. -/
def QuiverIso (V W : Type) [Quiver.{0} V] [Quiver.{0} W] : Prop :=
  ∃ e : V ≃ W, ∀ u v : V, Nonempty ((u ⟶ v) ≃ (e u ⟶ e v))

/-- Vertex type for the 3-vertex sink quiver `0 → 1 ← 2`. -/
def A3Sink : Type := Fin 3

/-- The 3-vertex sink quiver `0 → 1 ← 2`. -/
instance : Quiver.{0} A3Sink where
  Hom i j := PLift ((i = (0 : Fin 3) ∧ j = (1 : Fin 3)) ∨ (i = (2 : Fin 3) ∧ j = (1 : Fin 3)))

/-- Vertex type for the 3-vertex source quiver `0 ← 1 → 2`. -/
def A3Source : Type := Fin 3

/-- The 3-vertex source quiver `0 ← 1 → 2`. -/
instance : Quiver.{0} A3Source where
  Hom i j := PLift ((i = (1 : Fin 3) ∧ j = (0 : Fin 3)) ∨ (i = (1 : Fin 3) ∧ j = (2 : Fin 3)))

/-- For a finite acyclic quiver `Q` over a field `K`, `τ_{A^e}(A) ≅ A` as left and right
`A`-modules if and only if every connected component of `Q` is isomorphic to `0 → 1 ← 2` or
`0 ← 1 → 2`. -/
theorem main :
    ∀ (K : Type) [Field K] (V : Type) [Fintype V] [DecidableEq V] [Quiver.{0} V]
      [∀ u v : V, Fintype (u ⟶ v)],
      IsAcyclic V →
      (HasTauIsoA K V ↔
        ∀ v₀ : V, QuiverIso {v : V // SameComponent v₀ v} A3Sink ∨
                  QuiverIso {v : V // SameComponent v₀ v} A3Source) := by
  sorry

end OMA.S_mo_364303
