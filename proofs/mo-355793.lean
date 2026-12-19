import OMAStatements.S_mo_355793

-- Disproof of MathOverflow #355793 (An analog of the representation dimension for algebras)
-- Statement: @deepqntm
-- Credit: @laurilehtinen
-- Uses: #2662046, #2662050
-- Prior literature: V. Dlab and C. M. Ringel, C. R. Math. Rep. Acad. Sci. Canada 30 (2008), 89-96
-- Construction: over K = ZMod 2, let Kron be the 4-dimensional Kronecker algebra (0 => 1).
-- For every m : Nat, BigMod m = P_0 + P_1 + P_3 + ... + P_{2m+1} + I_1 + I_0 is a finite
-- generator-cogenerator of Kron whose endomorphism algebra EndAlg m is strictly directed
-- (so GlDimLE (EndAlg m) (m + 3) holds) yet has Ext^{m+3}(S_0, P(I_0)) nontrivial
-- (via the Koszul exact sequences and injective resolution of P_{2m+2}), refuting
-- GlDimLE (EndAlg m) m for m := N.

namespace MO355793

/-- Base field `ZMod 2`. All constructions work over any field. -/
abbrev K := ZMod 2

/-- The 4-dimensional Kronecker algebra `0 ⇉ 1` over `K` (arrows `a, b : 0 → 1`). -/
structure Kron where
  e0 : K
  e1 : K
  a : K
  b : K

lemma Kron.ext {x y : Kron} (h0 : x.e0 = y.e0) (h1 : x.e1 = y.e1)
    (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr

instance : Zero Kron := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Kron := ⟨⟨1, 1, 0, 0⟩⟩
instance : Add Kron := ⟨fun x y => ⟨x.e0 + y.e0, x.e1 + y.e1, x.a + y.a, x.b + y.b⟩⟩
instance : Neg Kron := ⟨fun x => ⟨-x.e0, -x.e1, -x.a, -x.b⟩⟩
instance : Sub Kron := ⟨fun x y => ⟨x.e0 - y.e0, x.e1 - y.e1, x.a - y.a, x.b - y.b⟩⟩
instance : Mul Kron := ⟨fun x y =>
  ⟨x.e0 * y.e0, x.e1 * y.e1, x.a * y.e0 + x.e1 * y.a, x.b * y.e0 + x.e1 * y.b⟩⟩
instance : SMul K Kron := ⟨fun c x => ⟨c * x.e0, c * x.e1, c * x.a, c * x.b⟩⟩

lemma Kron.add_e0 (x y : Kron) : (x + y).e0 = x.e0 + y.e0 := rfl
lemma Kron.add_e1 (x y : Kron) : (x + y).e1 = x.e1 + y.e1 := rfl
lemma Kron.add_a (x y : Kron) : (x + y).a = x.a + y.a := rfl
lemma Kron.add_b (x y : Kron) : (x + y).b = x.b + y.b := rfl
lemma Kron.mul_e0 (x y : Kron) : (x * y).e0 = x.e0 * y.e0 := rfl
lemma Kron.mul_e1 (x y : Kron) : (x * y).e1 = x.e1 * y.e1 := rfl
lemma Kron.mul_a (x y : Kron) : (x * y).a = x.a * y.e0 + x.e1 * y.a := rfl
lemma Kron.mul_b (x y : Kron) : (x * y).b = x.b * y.e0 + x.e1 * y.b := rfl
lemma Kron.smul_e0 (c : K) (x : Kron) : (c • x).e0 = c * x.e0 := rfl
lemma Kron.smul_e1 (c : K) (x : Kron) : (c • x).e1 = c * x.e1 := rfl
lemma Kron.smul_a (c : K) (x : Kron) : (c • x).a = c * x.a := rfl
lemma Kron.smul_b (c : K) (x : Kron) : (c • x).b = c * x.b := rfl

instance : Ring Kron where
  add_assoc _ _ _ := Kron.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Kron.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := Kron.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel _ := Kron.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Kron.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := Kron.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := Kron.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
    (by simp only [Kron.mul_a, Kron.mul_e0, Kron.mul_e1]; ring)
    (by simp only [Kron.mul_b, Kron.mul_e0, Kron.mul_e1]; ring)
  one_mul x := Kron.ext (one_mul _) (one_mul _)
    (by change 0 * x.e0 + 1 * x.a = x.a; ring)
    (by change 0 * x.e0 + 1 * x.b = x.b; ring)
  mul_one x := Kron.ext (mul_one _) (mul_one _)
    (by change x.a * 1 + x.e1 * 0 = x.a; ring)
    (by change x.b * 1 + x.e1 * 0 = x.b; ring)
  left_distrib x y z := Kron.ext (mul_add _ _ _) (mul_add _ _ _)
    (by simp only [Kron.mul_a, Kron.add_e0, Kron.add_a]; ring)
    (by simp only [Kron.mul_b, Kron.add_e0, Kron.add_b]; ring)
  right_distrib x y z := Kron.ext (add_mul _ _ _) (add_mul _ _ _)
    (by simp only [Kron.mul_a, Kron.add_e1, Kron.add_a]; ring)
    (by simp only [Kron.mul_b, Kron.add_e1, Kron.add_b]; ring)
  zero_mul x := Kron.ext (zero_mul _) (zero_mul _)
    (by change 0 * x.e0 + 0 * x.a = 0; ring)
    (by change 0 * x.e0 + 0 * x.b = 0; ring)
  mul_zero x := Kron.ext (mul_zero _) (mul_zero _)
    (by change x.a * 0 + x.e1 * 0 = 0; ring)
    (by change x.b * 0 + x.e1 * 0 = 0; ring)

instance : Algebra K Kron where
  algebraMap :=
    { toFun := fun c => ⟨c, c, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => Kron.ext rfl rfl (by change 0 = 0 * y + x * 0; ring)
        (by change 0 = 0 * y + x * 0; ring)
      map_zero' := rfl
      map_add' := fun _ _ => Kron.ext rfl rfl (add_zero 0).symm (add_zero 0).symm }
  commutes' c x := Kron.ext (mul_comm _ _) (mul_comm _ _)
    (by change 0 * x.e0 + c * x.a = x.a * c + x.e1 * 0; ring)
    (by change 0 * x.e0 + c * x.b = x.b * c + x.e1 * 0; ring)
  smul_def' c x := Kron.ext rfl rfl
    (by change c * x.a = 0 * x.e0 + c * x.a; ring)
    (by change c * x.b = 0 * x.e0 + c * x.b; ring)

lemma Kron.eq_alg_smul (c : K) (x : Kron) : algebraMap K Kron c * x = c • x :=
  (Algebra.smul_def c x).symm

instance : FiniteDimensional K Kron := by
  let e : Kron ≃ₗ[K] (Fin 4 → K) :=
    { toFun := fun x i => match i with | 0 => x.e0 | 1 => x.e1 | 2 => x.a | 3 => x.b
      invFun := fun f => ⟨f 0, f 1, f 2, f 3⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun f => funext fun i => by fin_cases i <;> rfl
      map_add' := fun _ _ => funext fun i => by fin_cases i <;> rfl
      map_smul' := fun _ _ => funext fun i => by fin_cases i <;> rfl }
  exact Module.Finite.equiv e.symm

def kE0 : Kron := ⟨1, 0, 0, 0⟩
def kE1 : Kron := ⟨0, 1, 0, 0⟩
def kA : Kron := ⟨0, 0, 1, 0⟩
def kB : Kron := ⟨0, 0, 0, 1⟩

lemma Kron.decomp (r : Kron) : r = r.e0 • kE0 + r.e1 • kE1 + r.a • kA + r.b • kB :=
  Kron.ext (by simp [kE0, kE1, kA, kB, Kron.add_e0, Kron.smul_e0])
    (by simp [kE0, kE1, kA, kB, Kron.add_e1, Kron.smul_e1])
    (by simp [kE0, kE1, kA, kB, Kron.add_a, Kron.smul_a])
    (by simp [kE0, kE1, kA, kB, Kron.add_b, Kron.smul_b])

/-! ### Representation model `KRep` for `Kron`-modules -/

/-- A Kronecker representation `V0 ⇉ V1`. -/
structure KRep where
  V0 : Type
  V1 : Type
  instA0 : AddCommGroup V0
  instA1 : AddCommGroup V1
  instM0 : Module K V0
  instM1 : Module K V1
  f : @LinearMap K K _ _ (RingHom.id K) V0 V1 instA0.toAddCommMonoid instA1.toAddCommMonoid instM0 instM1
  g : @LinearMap K K _ _ (RingHom.id K) V0 V1 instA0.toAddCommMonoid instA1.toAddCommMonoid instM0 instM1

instance (X : KRep) : AddCommGroup X.V0 := X.instA0
instance (X : KRep) : AddCommGroup X.V1 := X.instA1
instance (X : KRep) : Module K X.V0 := X.instM0
instance (X : KRep) : Module K X.V1 := X.instM1

structure KRep.Mod (X : KRep) : Type where
  v0 : X.V0
  v1 : X.V1

lemma KRep.Mod.ext {X : KRep} {u v : X.Mod} (h0 : u.v0 = v.v0) (h1 : u.v1 = v.v1) : u = v := by
  cases u; cases v; congr

instance (X : KRep) : AddCommGroup X.Mod :=
  Equiv.addCommGroup
    { toFun := fun u => (u.v0, u.v1), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }

instance (X : KRep) : Module Kron X.Mod where
  smul r v := ⟨r.e0 • v.v0, r.e1 • v.v1 + r.a • X.f v.v0 + r.b • X.g v.v0⟩
  one_smul v := KRep.Mod.ext (one_smul K v.v0) (by
    change (1 : K) • v.v1 + (0 : K) • X.f v.v0 + (0 : K) • X.g v.v0 = v.v1
    simp)
  mul_smul r s v := KRep.Mod.ext (mul_smul r.e0 s.e0 v.v0) (by
    change (r.e1 * s.e1) • v.v1 + (r.a * s.e0 + r.e1 * s.a) • X.f v.v0 + (r.b * s.e0 + r.e1 * s.b) • X.g v.v0 =
      r.e1 • (s.e1 • v.v1 + s.a • X.f v.v0 + s.b • X.g v.v0) + r.a • X.f (s.e0 • v.v0) + r.b • X.g (s.e0 • v.v0)
    rw [map_smul, map_smul, smul_add, smul_add, mul_smul, add_smul, add_smul, mul_smul, mul_smul,
      mul_smul, mul_smul, smul_comm r.a s.e0, smul_comm r.b s.e0]
    abel)
  smul_zero r := KRep.Mod.ext (smul_zero r.e0) (by
    change r.e1 • 0 + r.a • X.f 0 + r.b • X.g 0 = 0
    simp)
  smul_add r u v := KRep.Mod.ext (smul_add r.e0 u.v0 v.v0) (by
    change r.e1 • (u.v1 + v.v1) + r.a • X.f (u.v0 + v.v0) + r.b • X.g (u.v0 + v.v0) =
      (r.e1 • u.v1 + r.a • X.f u.v0 + r.b • X.g u.v0) + (r.e1 • v.v1 + r.a • X.f v.v0 + r.b • X.g v.v0)
    rw [map_add, map_add, smul_add, smul_add, smul_add]; abel)
  add_smul r s v := KRep.Mod.ext (add_smul r.e0 s.e0 v.v0) (by
    change (r.e1 + s.e1) • v.v1 + (r.a + s.a) • X.f v.v0 + (r.b + s.b) • X.g v.v0 =
      (r.e1 • v.v1 + r.a • X.f v.v0 + r.b • X.g v.v0) + (s.e1 • v.v1 + s.a • X.f v.v0 + s.b • X.g v.v0)
    rw [add_smul, add_smul, add_smul]; abel)
  zero_smul v := KRep.Mod.ext (zero_smul K v.v0) (by
    change (0 : K) • v.v1 + (0 : K) • X.f v.v0 + (0 : K) • X.g v.v0 = 0
    simp)

lemma KRep.smul_def (X : KRep) (r : Kron) (v : X.Mod) :
    r • v = ⟨r.e0 • v.v0, r.e1 • v.v1 + r.a • X.f v.v0 + r.b • X.g v.v0⟩ := rfl

lemma KRep.algMap_smul (X : KRep) (c : K) (v : X.Mod) :
    algebraMap K Kron c • v = ⟨c • v.v0, c • v.v1⟩ :=
  KRep.Mod.ext rfl (by change c • v.v1 + (0 : K) • X.f v.v0 + (0 : K) • X.g v.v0 = c • v.v1; simp)

/-- Morphism constructor from compatible `K`-linear maps `(φ0, φ1)`. -/
def KRep.mkHom {X Y : KRep} (φ0 : X.V0 →ₗ[K] Y.V0) (φ1 : X.V1 →ₗ[K] Y.V1)
    (hf : ∀ x, φ1 (X.f x) = Y.f (φ0 x)) (hg : ∀ x, φ1 (X.g x) = Y.g (φ0 x)) :
    X.Mod →ₗ[Kron] Y.Mod where
  toFun v := ⟨φ0 v.v0, φ1 v.v1⟩
  map_add' u v := KRep.Mod.ext (map_add φ0 u.v0 v.v0) (map_add φ1 u.v1 v.v1)
  map_smul' r v := KRep.Mod.ext (map_smul φ0 r.e0 v.v0) (by
    change φ1 (r.e1 • v.v1 + r.a • X.f v.v0 + r.b • X.g v.v0) =
      r.e1 • φ1 v.v1 + r.a • Y.f (φ0 v.v0) + r.b • Y.g (φ0 v.v0)
    rw [map_add, map_add, map_smul, map_smul, map_smul, hf, hg])

lemma KRep.hom_fst {X Y : KRep} (φ : X.Mod →ₗ[Kron] Y.Mod) (x : X.V0) :
    (φ ⟨x, 0⟩).v1 = 0 := by
  have h : kE0 • (⟨x, 0⟩ : X.Mod) = ⟨x, 0⟩ :=
    KRep.Mod.ext (one_smul K x) (by change (0 : K) • 0 + (0 : K) • X.f x + (0 : K) • X.g x = 0; simp)
  have h2 := congrArg KRep.Mod.v1 (show φ (kE0 • (⟨x, 0⟩ : X.Mod)) = kE0 • φ ⟨x, 0⟩ from map_smul φ kE0 ⟨x, 0⟩)
  rw [h] at h2
  have hr : (kE0 • φ ⟨x, 0⟩).v1 = 0 := by
    change (0 : K) • (φ ⟨x, 0⟩).v1 + (0 : K) • Y.f (φ ⟨x, 0⟩).v0 + (0 : K) • Y.g (φ ⟨x, 0⟩).v0 = 0; simp
  exact h2.trans hr

lemma KRep.hom_snd {X Y : KRep} (φ : X.Mod →ₗ[Kron] Y.Mod) (y : X.V1) :
    (φ ⟨0, y⟩).v0 = 0 := by
  have h : kE1 • (⟨0, y⟩ : X.Mod) = ⟨0, y⟩ :=
    KRep.Mod.ext (zero_smul K (0 : X.V0)) (by change (1 : K) • y + (0 : K) • X.f 0 + (0 : K) • X.g 0 = y; simp)
  have h2 := congrArg KRep.Mod.v0 (show φ (kE1 • (⟨0, y⟩ : X.Mod)) = kE1 • φ ⟨0, y⟩ from map_smul φ kE1 ⟨0, y⟩)
  rw [h] at h2
  have hr : (kE1 • φ ⟨0, y⟩).v0 = 0 := zero_smul K (φ ⟨0, y⟩).v0
  exact h2.trans hr

def KRep.hom0 {X Y : KRep} (φ : X.Mod →ₗ[Kron] Y.Mod) : X.V0 →ₗ[K] Y.V0 where
  toFun x := (φ ⟨x, 0⟩).v0
  map_add' x y := by
    have hadd : (⟨x + y, 0⟩ : X.Mod) = ⟨x, 0⟩ + ⟨y, 0⟩ := KRep.Mod.ext rfl (add_zero 0).symm
    change (φ ⟨x + y, 0⟩).v0 = (φ ⟨x, 0⟩).v0 + (φ ⟨y, 0⟩).v0
    rw [hadd, map_add]; rfl
  map_smul' c x := by
    have hsm : (⟨c • x, 0⟩ : X.Mod) = algebraMap K Kron c • ⟨x, 0⟩ := by
      rw [KRep.algMap_smul]; exact KRep.Mod.ext rfl (smul_zero c).symm
    change (φ ⟨c • x, 0⟩).v0 = c • (φ ⟨x, 0⟩).v0
    rw [hsm, map_smul, KRep.algMap_smul]

def KRep.hom1 {X Y : KRep} (φ : X.Mod →ₗ[Kron] Y.Mod) : X.V1 →ₗ[K] Y.V1 where
  toFun y := (φ ⟨0, y⟩).v1
  map_add' x y := by
    have hadd : (⟨0, x + y⟩ : X.Mod) = ⟨0, x⟩ + ⟨0, y⟩ := KRep.Mod.ext (add_zero 0).symm rfl
    change (φ ⟨0, x + y⟩).v1 = (φ ⟨0, x⟩).v1 + (φ ⟨0, y⟩).v1
    rw [hadd, map_add]; rfl
  map_smul' c y := by
    have hsm : (⟨0, c • y⟩ : X.Mod) = algebraMap K Kron c • ⟨0, y⟩ := by
      rw [KRep.algMap_smul]; exact KRep.Mod.ext (smul_zero c).symm rfl
    change (φ ⟨0, c • y⟩).v1 = c • (φ ⟨0, y⟩).v1
    rw [hsm, map_smul, KRep.algMap_smul]

lemma KRep.hom_apply {X Y : KRep} (φ : X.Mod →ₗ[Kron] Y.Mod) (v : X.Mod) :
    φ v = ⟨KRep.hom0 φ v.v0, KRep.hom1 φ v.v1⟩ := by
  have hv : v = ⟨v.v0, 0⟩ + ⟨0, v.v1⟩ := KRep.Mod.ext (add_zero v.v0).symm (zero_add v.v1).symm
  conv_lhs => rw [hv, map_add]
  exact KRep.Mod.ext
    (by change (φ ⟨v.v0, 0⟩).v0 + (φ ⟨0, v.v1⟩).v0 = (φ ⟨v.v0, 0⟩).v0; rw [KRep.hom_snd, add_zero])
    (by change (φ ⟨v.v0, 0⟩).v1 + (φ ⟨0, v.v1⟩).v1 = (φ ⟨0, v.v1⟩).v1; rw [KRep.hom_fst, zero_add])

lemma KRep.hom_comm_f {X Y : KRep} (φ : X.Mod →ₗ[Kron] Y.Mod) (x : X.V0) :
    KRep.hom1 φ (X.f x) = Y.f (KRep.hom0 φ x) := by
  have h := congrArg KRep.Mod.v1 (show φ (kA • (⟨x, 0⟩ : X.Mod)) = kA • φ ⟨x, 0⟩ from map_smul φ kA ⟨x, 0⟩)
  have hl : kA • (⟨x, 0⟩ : X.Mod) = ⟨0, X.f x⟩ :=
    KRep.Mod.ext (zero_smul K x) (by change (0 : K) • 0 + (1 : K) • X.f x + (0 : K) • X.g x = X.f x; simp)
  have hr : (kA • φ ⟨x, 0⟩).v1 = Y.f (φ ⟨x, 0⟩).v0 := by
    change (0 : K) • (φ ⟨x, 0⟩).v1 + (1 : K) • Y.f (φ ⟨x, 0⟩).v0 + (0 : K) • Y.g (φ ⟨x, 0⟩).v0 = _; simp
  rw [hl] at h
  exact h.trans hr

lemma KRep.hom_comm_g {X Y : KRep} (φ : X.Mod →ₗ[Kron] Y.Mod) (x : X.V0) :
    KRep.hom1 φ (X.g x) = Y.g (KRep.hom0 φ x) := by
  have h := congrArg KRep.Mod.v1 (show φ (kB • (⟨x, 0⟩ : X.Mod)) = kB • φ ⟨x, 0⟩ from map_smul φ kB ⟨x, 0⟩)
  have hl : kB • (⟨x, 0⟩ : X.Mod) = ⟨0, X.g x⟩ :=
    KRep.Mod.ext (zero_smul K x) (by change (0 : K) • 0 + (0 : K) • X.f x + (1 : K) • X.g x = X.g x; simp)
  have hr : (kB • φ ⟨x, 0⟩).v1 = Y.g (φ ⟨x, 0⟩).v0 := by
    change (0 : K) • (φ ⟨x, 0⟩).v1 + (0 : K) • Y.f (φ ⟨x, 0⟩).v0 + (1 : K) • Y.g (φ ⟨x, 0⟩).v0 = _; simp
  rw [hl] at h
  exact h.trans hr

lemma KRep.hom_ext {X Y : KRep} {φ ψ : X.Mod →ₗ[Kron] Y.Mod}
    (h0 : KRep.hom0 φ = KRep.hom0 ψ) (h1 : KRep.hom1 φ = KRep.hom1 ψ) : φ = ψ :=
  LinearMap.ext fun v => by rw [KRep.hom_apply φ, KRep.hom_apply ψ, h0, h1]

/-! ### Preprojective modules `P k` and injective modules `I₀, I₁` -/

def shiftX (k : ℕ) : (Fin k → K) →ₗ[K] (Fin (k + 1) → K) where
  toFun p j := if h : j.1 < k then p ⟨j.1, h⟩ else 0
  map_add' p q := funext fun j => by
    change (if h : j.1 < k then p ⟨j.1, h⟩ + q ⟨j.1, h⟩ else 0) =
      (if h : j.1 < k then p ⟨j.1, h⟩ else 0) + (if h : j.1 < k then q ⟨j.1, h⟩ else 0)
    by_cases h : j.1 < k <;> simp [h]
  map_smul' c p := funext fun j => by
    change (if h : j.1 < k then c * p ⟨j.1, h⟩ else 0) = c * (if h : j.1 < k then p ⟨j.1, h⟩ else 0)
    by_cases h : j.1 < k <;> simp [h]

def shiftY (k : ℕ) : (Fin k → K) →ₗ[K] (Fin (k + 1) → K) where
  toFun p j := if h : 0 < j.1 then p ⟨j.1 - 1, by omega⟩ else 0
  map_add' p q := funext fun j => by
    change (if h : 0 < j.1 then p ⟨j.1 - 1, by omega⟩ + q ⟨j.1 - 1, by omega⟩ else 0) =
      (if h : 0 < j.1 then p ⟨j.1 - 1, by omega⟩ else 0) + (if h : 0 < j.1 then q ⟨j.1 - 1, by omega⟩ else 0)
    by_cases h : 0 < j.1 <;> simp [h]
  map_smul' c p := funext fun j => by
    change (if h : 0 < j.1 then c * p ⟨j.1 - 1, by omega⟩ else 0) =
      c * (if h : 0 < j.1 then p ⟨j.1 - 1, by omega⟩ else 0)
    by_cases h : 0 < j.1 <;> simp [h]

lemma shiftX_injective (k : ℕ) : Function.Injective (shiftX k) := by
  intro p q h; funext i
  have := congrFun h ⟨i.1, by omega⟩
  simpa [shiftX, i.2] using this

abbrev PRep (k : ℕ) : KRep where
  V0 := Fin k → K
  V1 := Fin (k + 1) → K
  instA0 := inferInstance
  instA1 := inferInstance
  instM0 := inferInstance
  instM1 := inferInstance
  f := shiftX k
  g := shiftY k

abbrev I0Rep : KRep where
  V0 := K
  V1 := PUnit
  instA0 := inferInstance
  instA1 := inferInstance
  instM0 := inferInstance
  instM1 := inferInstance
  f := 0
  g := 0

abbrev I1Rep : KRep where
  V0 := K × K
  V1 := K
  instA0 := inferInstance
  instA1 := inferInstance
  instM0 := inferInstance
  instM1 := inferInstance
  f := LinearMap.fst K K K
  g := LinearMap.snd K K K

/-- Standard basis vector `e_s` in `Fin n → K`. -/
def stdVec {n : ℕ} (s : Fin n) : Fin n → K := fun j => if j = s then 1 else 0

lemma eq_sum_stdVec {n : ℕ} (p : Fin n → K) : p = ∑ s : Fin n, p s • stdVec s :=
  funext fun j => by
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [stdVec]
    · intro s _ hs; simp [stdVec, hs.symm]
    · intro h; exact absurd (Finset.mem_univ j) h

lemma shiftX_stdVec {k : ℕ} (s : Fin k) :
    shiftX k (stdVec s) = stdVec ⟨s.1, by omega⟩ := funext fun j => by
  simp only [shiftX, LinearMap.coe_mk, AddHom.coe_mk, stdVec]
  by_cases h1 : j.1 < k
  · rw [dif_pos h1]
    have hiff : ((⟨j.1, h1⟩ : Fin k) = s) ↔ (j = ⟨s.1, by omega⟩) :=
      ⟨fun h => Fin.ext (show j.1 = s.1 from congrArg Fin.val h),
       fun h => Fin.ext (show j.1 = s.1 from congrArg Fin.val h)⟩
    simp [hiff]
  · rw [dif_neg h1, if_neg (fun h => h1 (by have hv : j.1 = s.1 := congrArg Fin.val h; omega))]

lemma shiftY_stdVec {k : ℕ} (s : Fin k) :
    shiftY k (stdVec s) = stdVec ⟨s.1 + 1, by omega⟩ := funext fun j => by
  simp only [shiftY, LinearMap.coe_mk, AddHom.coe_mk, stdVec]
  by_cases h1 : 0 < j.1
  · rw [dif_pos h1]
    have hiff : ((⟨j.1 - 1, by omega⟩ : Fin k) = s) ↔ (j = ⟨s.1 + 1, by omega⟩) :=
      ⟨fun h => Fin.ext (by have hv : j.1 - 1 = s.1 := congrArg Fin.val h; change j.1 = s.1 + 1; omega),
       fun h => Fin.ext (by have hv : j.1 = s.1 + 1 := congrArg Fin.val h; change j.1 - 1 = s.1; omega)⟩
    simp [hiff]
  · rw [dif_neg h1, if_neg (fun h => h1 (by have hv : j.1 = s.1 + 1 := congrArg Fin.val h; omega))]

/-- Polynomial convolution map `P i →ₗ[Kron] P j` indexed by `c : Fin (j - i + 1) → K`. -/
def polyHom (i j : ℕ) (hij : i ≤ j) (c : Fin (j - i + 1) → K) : (PRep i).Mod →ₗ[Kron] (PRep j).Mod :=
  let φ0 : (Fin i → K) →ₗ[K] (Fin j → K) :=
    { toFun := fun p r =>
        ∑ s : Fin i, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * p s else 0
      map_add' := fun p q => funext fun r => by
        change (∑ s : Fin i, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * (p s + q s) else 0) =
          (∑ s : Fin i, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * p s else 0) +
          (∑ s : Fin i, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * q s else 0)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by
          by_cases h : s.1 ≤ r.1 ∧ r.1 ≤ j - i + s.1 <;> simp [h, mul_add]
      map_smul' := fun t p => funext fun r => by
        change (∑ s : Fin i, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * (t * p s) else 0) =
          t * (∑ s : Fin i, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * p s else 0)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by
          by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1
          · rw [dif_pos h, dif_pos h]; ring
          · rw [dif_neg h, dif_neg h, mul_zero] }
  let φ1 : (Fin (i + 1) → K) →ₗ[K] (Fin (j + 1) → K) :=
    { toFun := fun q r =>
        ∑ s : Fin (i + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * q s else 0
      map_add' := fun p q => funext fun r => by
        change (∑ s : Fin (i + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * (p s + q s) else 0) =
          (∑ s : Fin (i + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * p s else 0) +
          (∑ s : Fin (i + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * q s else 0)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by
          by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1
          · rw [dif_pos h, dif_pos h, dif_pos h]; ring
          · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
      map_smul' := fun t p => funext fun r => by
        change (∑ s : Fin (i + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * (t * p s) else 0) =
          t * (∑ s : Fin (i + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * p s else 0)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by
          by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1
          · rw [dif_pos h, dif_pos h]; ring
          · rw [dif_neg h, dif_neg h, mul_zero] }
  KRep.mkHom φ0 φ1
    (fun p => funext fun r => by
      change (∑ s : Fin (i + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1
          then c ⟨r.1 - s.1, h.2⟩ * (if hs : s.1 < i then p ⟨s.1, hs⟩ else 0) else 0) =
        if hr : r.1 < j then
          ∑ s : Fin i, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then c ⟨r.1 - s.1, h.2⟩ * p s else 0
        else 0
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, dite_false, mul_zero, dite_eq_ite, ite_self, add_zero,
        Fin.val_castSucc, Fin.is_lt, dite_true]
      by_cases hr : r.1 < j
      · rw [if_pos hr]
      · rw [if_neg hr]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hn : ¬ (s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1) := by omega
        exact dif_neg hn)
    (fun p => funext fun r => by
      change (∑ s : Fin (i + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1
          then c ⟨r.1 - s.1, h.2⟩ * (if hs : 0 < s.1 then p ⟨s.1 - 1, by omega⟩ else 0) else 0) =
        if hr : 0 < r.1 then
          ∑ s : Fin i, if h : s.1 ≤ r.1 - 1 ∧ (r.1 - 1) - s.1 < j - i + 1 then c ⟨(r.1 - 1) - s.1, h.2⟩ * p s else 0
        else 0
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, dite_eq_ite, ite_self, zero_add,
        Fin.val_succ, Nat.add_sub_cancel, Nat.succ_pos]
      by_cases hr : 0 < r.1
      · rw [if_pos hr]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hiff : (s.1 + 1 ≤ r.1 ∧ r.1 - (s.1 + 1) < j - i + 1) ↔
            (s.1 ≤ r.1 - 1 ∧ r.1 - 1 - s.1 < j - i + 1) := by omega
        by_cases h1 : s.1 ≤ r.1 - 1 ∧ r.1 - 1 - s.1 < j - i + 1
        · rw [dif_pos (hiff.mpr h1), dif_pos h1]
          congr 2; exact Fin.ext (show r.1 - (s.1 + 1) = r.1 - 1 - s.1 by omega)
        · rw [dif_neg (fun h => h1 (hiff.mp h)), dif_neg h1]
      · rw [if_neg hr]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hn : ¬ (s.1 + 1 ≤ r.1 ∧ r.1 - (s.1 + 1) < j - i + 1) := by omega
        exact dif_neg hn)

lemma hom_P_toeplitz {i j : ℕ} (φ : (PRep i).Mod →ₗ[Kron] (PRep j).Mod)
    (s : Fin i) (r : Fin j) :
    KRep.hom1 φ (stdVec ⟨s.1, by omega⟩) ⟨r.1, by omega⟩ =
      KRep.hom1 φ (stdVec ⟨s.1 + 1, by omega⟩) ⟨r.1 + 1, by omega⟩ := by
  have hf := congrFun (KRep.hom_comm_f φ (stdVec s)) ⟨r.1, by omega⟩
  have hg := congrFun (KRep.hom_comm_g φ (stdVec s)) ⟨r.1 + 1, by omega⟩
  rw [shiftX_stdVec] at hf
  rw [shiftY_stdVec] at hg
  have hfl : (shiftX j (KRep.hom0 φ (stdVec s))) ⟨r.1, by omega⟩ = KRep.hom0 φ (stdVec s) r := by
    simp [shiftX, r.2]
  have hgl : (shiftY j (KRep.hom0 φ (stdVec s))) ⟨r.1 + 1, by omega⟩ = KRep.hom0 φ (stdVec s) r := by
    simp [shiftY]
  exact hf.trans (hfl.trans (hgl.symm.trans hg.symm))

lemma hom_P_bot_zero {i j : ℕ} (φ : (PRep i).Mod →ₗ[Kron] (PRep j).Mod) (s : Fin i) :
    KRep.hom1 φ (stdVec ⟨s.1 + 1, by omega⟩) ⟨0, by omega⟩ = 0 := by
  have hg := congrFun (KRep.hom_comm_g φ (stdVec s)) ⟨0, by omega⟩
  rw [shiftY_stdVec] at hg
  simpa [shiftY] using hg

lemma hom_P_top_zero {i j : ℕ} (φ : (PRep i).Mod →ₗ[Kron] (PRep j).Mod) (s : Fin i) :
    KRep.hom1 φ (stdVec ⟨s.1, by omega⟩) ⟨j, by omega⟩ = 0 := by
  have hf := congrFun (KRep.hom_comm_f φ (stdVec s)) ⟨j, by omega⟩
  rw [shiftX_stdVec] at hf
  simpa [shiftX] using hf

lemma hom_P_shift_eq {i j : ℕ} (φ : (PRep i).Mod →ₗ[Kron] (PRep j).Mod)
    (d : ℕ) (s r : ℕ) (hs : s + d < i + 1) (hr : r + d < j + 1) :
    KRep.hom1 φ (stdVec ⟨s, by omega⟩) ⟨r, by omega⟩ =
      KRep.hom1 φ (stdVec ⟨s + d, hs⟩) ⟨r + d, hr⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    calc KRep.hom1 φ (stdVec ⟨s, by omega⟩) ⟨r, by omega⟩
        = KRep.hom1 φ (stdVec ⟨s + d, by omega⟩) ⟨r + d, by omega⟩ := ih (by omega) (by omega)
      _ = KRep.hom1 φ (stdVec ⟨s + d + 1, by omega⟩) ⟨r + d + 1, by omega⟩ :=
          hom_P_toeplitz φ ⟨s + d, by omega⟩ ⟨r + d, by omega⟩

lemma hom_P_zero_of_lt {i j : ℕ} (φ : (PRep i).Mod →ₗ[Kron] (PRep j).Mod)
    (s : Fin (i + 1)) (r : Fin (j + 1)) (h : r.1 < s.1) :
    KRep.hom1 φ (stdVec s) r = 0 := by
  have h1 := hom_P_shift_eq φ r.1 (s.1 - r.1) 0 (by omega) (by omega)
  have heq : s.1 - r.1 + r.1 = s.1 := by omega
  have h2 : KRep.hom1 φ (stdVec ⟨s.1 - r.1, by omega⟩) ⟨0, by omega⟩ = 0 := by
    have := hom_P_bot_zero φ ⟨s.1 - r.1 - 1, by omega⟩
    have hs' : (⟨s.1 - r.1 - 1 + 1, by omega⟩ : Fin (i + 1)) = ⟨s.1 - r.1, by omega⟩ :=
      Fin.ext (show s.1 - r.1 - 1 + 1 = s.1 - r.1 by omega)
    rwa [hs'] at this
  have hs1 : (⟨s.1 - r.1 + r.1, by omega⟩ : Fin (i + 1)) = s := Fin.ext heq
  have hr1 : (⟨0 + r.1, by omega⟩ : Fin (j + 1)) = r := Fin.ext (zero_add r.1)
  rw [hs1, hr1] at h1
  exact h1.symm.trans h2

lemma hom_P_zero_of_gt {i j : ℕ} (φ : (PRep i).Mod →ₗ[Kron] (PRep j).Mod)
    (s : Fin (i + 1)) (r : Fin (j + 1)) (h : s.1 + j < r.1 + i) :
    KRep.hom1 φ (stdVec s) r = 0 := by
  have h1 := hom_P_shift_eq φ (j - r.1) s.1 r.1 (by omega) (by omega)
  have h2 := hom_P_top_zero φ ⟨s.1 + (j - r.1), by omega⟩
  have hr1 : (⟨r.1 + (j - r.1), by omega⟩ : Fin (j + 1)) = ⟨j, by omega⟩ :=
    Fin.ext (show r.1 + (j - r.1) = j by omega)
  rw [hr1] at h1
  exact h1.trans h2

lemma hom_P_gt_eq_zero {i j : ℕ} (h : j < i) (φ : (PRep i).Mod →ₗ[Kron] (PRep j).Mod) : φ = 0 := by
  have h1 : KRep.hom1 φ = 0 := by
    apply LinearMap.ext; intro q
    rw [eq_sum_stdVec q, map_sum]
    funext r
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [map_smul, Pi.smul_apply]
    have hz : KRep.hom1 φ (stdVec s) r = 0 := by
      by_cases hlt : r.1 < s.1
      · exact hom_P_zero_of_lt φ s r hlt
      · exact hom_P_zero_of_gt φ s r (by omega)
    rw [hz, smul_zero]
  have h0 : KRep.hom0 φ = 0 := by
    apply LinearMap.ext; intro p
    apply shiftX_injective j
    have := KRep.hom_comm_f φ p
    rw [h1] at this
    simpa using this.symm
  exact KRep.hom_ext h0 h1

lemma hom_P_eq_polyHom {i j : ℕ} (hij : i ≤ j) (φ : (PRep i).Mod →ₗ[Kron] (PRep j).Mod) :
    ∃ c : Fin (j - i + 1) → K, φ = polyHom i j hij c := by
  let c : Fin (j - i + 1) → K := fun d => KRep.hom1 φ (stdVec ⟨0, by omega⟩) ⟨d.1, by omega⟩
  refine ⟨c, ?_⟩
  have h1 : KRep.hom1 φ = KRep.hom1 (polyHom i j hij c) := by
    apply LinearMap.ext; intro q
    rw [eq_sum_stdVec q, map_sum, map_sum]
    funext r
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply]
    congr 1
    change KRep.hom1 φ (stdVec s) r =
      ∑ t : Fin (i + 1), if ht : t.1 ≤ r.1 ∧ r.1 - t.1 < j - i + 1 then c ⟨r.1 - t.1, ht.2⟩ * stdVec s t else 0
    rw [Finset.sum_eq_single s]
    · simp only [stdVec, ite_true, mul_one]
      split_ifs with hsr
      · have := hom_P_shift_eq φ s.1 0 (r.1 - s.1) (by omega) (by omega)
        have hs' : (⟨0 + s.1, by omega⟩ : Fin (i + 1)) = s := Fin.ext (zero_add s.1)
        have hr' : (⟨r.1 - s.1 + s.1, by omega⟩ : Fin (j + 1)) = r := Fin.ext (show r.1 - s.1 + s.1 = r.1 by omega)
        rw [hs', hr'] at this
        exact this.symm
      · by_cases hlt : r.1 < s.1
        · exact hom_P_zero_of_lt φ s r hlt
        · exact hom_P_zero_of_gt φ s r (by omega)
    · intro t _ ht; simp [stdVec, ht]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have h0 : KRep.hom0 φ = KRep.hom0 (polyHom i j hij c) := by
    apply LinearMap.ext; intro p
    apply shiftX_injective j
    rw [← KRep.hom_comm_f φ p, ← KRep.hom_comm_f (polyHom i j hij c) p, h1]
  exact KRep.hom_ext h0 h1

lemma polyHom_eq_zero_iff {i j : ℕ} (hij : i ≤ j) (c : Fin (j - i + 1) → K) :
    polyHom i j hij c = 0 ↔ c = 0 := by
  constructor
  · intro h; funext d
    have := congrFun (congrArg (fun ψ => KRep.hom1 ψ (stdVec ⟨0, by omega⟩)) h) ⟨d.1, by omega⟩
    change (∑ s : Fin (i + 1), if hs : s.1 ≤ d.1 ∧ d.1 - s.1 < j - i + 1
      then c ⟨d.1 - s.1, hs.2⟩ * stdVec ⟨0, by omega⟩ s else 0) = 0 at this
    rw [Finset.sum_eq_single ⟨0, by omega⟩] at this
    · simp only [Nat.zero_le, Nat.sub_zero, d.2, and_self, dite_true, stdVec, ite_true, mul_one] at this
      exact this
    · intro s _ hs; simp [stdVec, show s ≠ 0 from hs]
    · intro hs; exact absurd (Finset.mem_univ _) hs
  · rintro rfl
    apply KRep.hom_ext
    · apply LinearMap.ext; intro p; funext r
      change (∑ s : Fin i, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then (0 : K) * p s else 0) = 0
      exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp
    · apply LinearMap.ext; intro q; funext r
      change (∑ s : Fin (i + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < j - i + 1 then (0 : K) * q s else 0) = 0
      exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp

/-- `polyHom i i le_rfl c` is scalar multiplication by `c 0`. -/
lemma hom_P_end_scalar (i : ℕ) (φ : (PRep i).Mod →ₗ[Kron] (PRep i).Mod) :
    ∃ c : K, ∀ v : (PRep i).Mod, φ v = algebraMap K Kron c • v := by
  obtain ⟨f, rfl⟩ := hom_P_eq_polyHom (le_refl i) φ
  refine ⟨f ⟨0, by omega⟩, fun v => ?_⟩
  rw [KRep.hom_apply, KRep.algMap_smul]
  refine KRep.Mod.ext (funext fun r => ?_) (funext fun r => ?_)
  · change (∑ s : Fin i, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < i - i + 1 then f ⟨r.1 - s.1, h.2⟩ * v.v0 s else 0) =
      f ⟨0, by omega⟩ * v.v0 r
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      have hn : ¬ (s.1 ≤ r.1 ∧ r.1 - s.1 < i - i + 1) := by intro ⟨h1, h2⟩; exact hs (Fin.ext (by omega))
      rw [dif_neg hn]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · change (∑ s : Fin (i + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < i - i + 1 then f ⟨r.1 - s.1, h.2⟩ * v.v1 s else 0) =
      f ⟨0, by omega⟩ * v.v1 r
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      have hn : ¬ (s.1 ≤ r.1 ∧ r.1 - s.1 < i - i + 1) := by intro ⟨h1, h2⟩; exact hs (Fin.ext (by omega))
      rw [dif_neg hn]
    · intro hr; exact absurd (Finset.mem_univ r) hr

/-- `Hom(X, I0) ≃ (X.V0 →ₗ[K] K)` and `Hom(X, I1) ≃ (X.V1 →ₗ[K] K)`. -/
def homToI0 (X : KRep) (ℓ : X.V0 →ₗ[K] K) : X.Mod →ₗ[Kron] I0Rep.Mod :=
  KRep.mkHom ℓ 0 (fun _ => rfl) (fun _ => rfl)

def homToI1 (X : KRep) (ℓ : X.V1 →ₗ[K] K) : X.Mod →ₗ[Kron] I1Rep.Mod :=
  KRep.mkHom ((ℓ.comp X.f).prod (ℓ.comp X.g)) ℓ (fun _ => rfl) (fun _ => rfl)

lemma hom_I0_eq (X : KRep) (φ : X.Mod →ₗ[Kron] I0Rep.Mod) : φ = homToI0 X (KRep.hom0 φ) :=
  KRep.hom_ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => PUnit.ext _ _)

lemma hom_I1_eq (X : KRep) (φ : X.Mod →ₗ[Kron] I1Rep.Mod) : φ = homToI1 X (KRep.hom1 φ) :=
  KRep.hom_ext (LinearMap.ext fun x => Prod.ext (KRep.hom_comm_f φ x).symm (KRep.hom_comm_g φ x).symm)
    (LinearMap.ext fun _ => rfl)

lemma hom_I0_P_zero (k : ℕ) (φ : I0Rep.Mod →ₗ[Kron] (PRep k).Mod) : φ = 0 := by
  have h1 : KRep.hom1 φ = 0 := LinearMap.ext fun _ => funext fun r => by
    change KRep.hom1 φ PUnit.unit r = 0
    have hu : (PUnit.unit : PUnit) = 0 := rfl
    rw [hu, map_zero]; rfl
  have h0 : KRep.hom0 φ = 0 := LinearMap.ext fun x => shiftX_injective k (by
    have := KRep.hom_comm_f φ x; rw [h1] at this; simpa using this.symm)
  exact KRep.hom_ext h0 h1

lemma hom_I1_P_zero (k : ℕ) (φ : I1Rep.Mod →ₗ[Kron] (PRep k).Mod) : φ = 0 := by
  have h0_zero : ∀ x : K, KRep.hom0 φ (x, 0) = 0 := fun x => by
    apply funext; intro r
    have hgx : KRep.hom1 φ (I1Rep.g (x, 0)) = 0 := by change KRep.hom1 φ 0 = 0; simp
    have hstep := congrFun (KRep.hom_comm_g φ (x, 0)) ⟨r.1 + 1, by omega⟩
    rw [hgx] at hstep
    change (0 : K) = shiftY k (KRep.hom0 φ (x, 0)) ⟨r.1 + 1, by omega⟩ at hstep
    have hsy : shiftY k (KRep.hom0 φ (x, 0)) ⟨r.1 + 1, by omega⟩ = KRep.hom0 φ (x, 0) r := by
      simp [shiftY]
    exact (hstep.trans hsy).symm
  have h0_zero2 : ∀ y : K, KRep.hom0 φ (0, y) = 0 := fun y => by
    apply funext; intro r
    have hfx : KRep.hom1 φ (I1Rep.f (0, y)) = 0 := by change KRep.hom1 φ 0 = 0; simp
    have hstep := congrFun (KRep.hom_comm_f φ (0, y)) ⟨r.1, by omega⟩
    rw [hfx] at hstep
    change (0 : K) = shiftX k (KRep.hom0 φ (0, y)) ⟨r.1, by omega⟩ at hstep
    have hsx : shiftX k (KRep.hom0 φ (0, y)) ⟨r.1, by omega⟩ = KRep.hom0 φ (0, y) r := by
      simp [shiftX, r.2]
    exact (hstep.trans hsx).symm
  have h0 : KRep.hom0 φ = 0 := LinearMap.ext fun p => by
    have hp : p = (p.1, (0 : K)) + ((0 : K), p.2) := Prod.ext (add_zero p.1).symm (zero_add p.2).symm
    change KRep.hom0 φ p = 0
    rw [hp, map_add, h0_zero, h0_zero2, add_zero]
  have h1 : KRep.hom1 φ = 0 := LinearMap.ext fun y => by
    have hf := KRep.hom_comm_f φ (y, 0)
    rw [h0] at hf
    exact hf.trans (map_zero (PRep k).f)
  exact KRep.hom_ext h0 h1

lemma hom_I0_I1_zero (φ : I0Rep.Mod →ₗ[Kron] I1Rep.Mod) : φ = 0 := by
  rw [hom_I1_eq I0Rep φ]
  have h1 : KRep.hom1 φ = 0 := LinearMap.ext fun _ => by
    change KRep.hom1 φ PUnit.unit = 0
    have hu : (PUnit.unit : PUnit) = 0 := rfl
    rw [hu, map_zero]
  rw [h1]
  exact KRep.hom_ext (LinearMap.ext fun _ => Prod.ext rfl rfl) (LinearMap.ext fun _ => rfl)

lemma hom_I0_end_scalar (φ : I0Rep.Mod →ₗ[Kron] I0Rep.Mod) :
    ∃ c : K, ∀ v : I0Rep.Mod, φ v = algebraMap K Kron c • v := by
  refine ⟨KRep.hom0 φ 1, fun v => ?_⟩
  rw [KRep.hom_apply, KRep.algMap_smul]
  refine KRep.Mod.ext ?_ (PUnit.ext _ _)
  have hv : v.v0 = v.v0 • (1 : K) := (mul_one v.v0).symm
  change KRep.hom0 φ v.v0 = KRep.hom0 φ 1 * v.v0
  conv_lhs => rw [hv]
  rw [map_smul]; change v.v0 * KRep.hom0 φ 1 = KRep.hom0 φ 1 * v.v0; ring

lemma hom_I1_end_scalar (φ : I1Rep.Mod →ₗ[Kron] I1Rep.Mod) :
    ∃ c : K, ∀ v : I1Rep.Mod, φ v = algebraMap K Kron c • v := by
  refine ⟨KRep.hom1 φ 1, fun v => ?_⟩
  have h1 : ∀ y : K, KRep.hom1 φ y = KRep.hom1 φ 1 * y := fun y => by
    have hy : y = y • (1 : K) := (mul_one y).symm
    conv_lhs => rw [hy]
    rw [map_smul]; change y * KRep.hom1 φ 1 = KRep.hom1 φ 1 * y; ring
  rw [KRep.hom_apply, KRep.algMap_smul]
  exact KRep.Mod.ext (Prod.ext ((KRep.hom_comm_f φ v.v0).symm.trans (h1 v.v0.1))
    ((KRep.hom_comm_g φ v.v0).symm.trans (h1 v.v0.2))) (h1 v.v1)


open CategoryTheory

/-! ### Reusable categorical helpers for `ModuleCat.{0} R` -/

lemma moduleCat_shortExact_of {R X Y Z : Type} [Ring R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact hex.apply_apply_eq_zero x)).ShortExact := by
  have hmono : Mono (ModuleCat.ofHom f) := (ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mpr hf
  have hepi : Epi (ModuleCat.ofHom g) := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom g)).mpr hg
  refine ShortComplex.ShortExact.mk' ?_ hmono hepi
  rw [ShortComplex.moduleCat_exact_iff]
  exact fun x hx => (hex x).mp hx

lemma cat_proj_of_mod_proj {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    [Module.Projective R P] : Projective (ModuleCat.of R P) := by
  refine ⟨fun {M N} f g hg => ?_⟩
  have hsurj : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).mp hg
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g.hom f.hom hsurj
  exact ⟨ModuleCat.ofHom h, by apply ModuleCat.hom_ext; exact hh⟩

lemma ext_subsingleton_of_ses_left {R : Type} [Ring R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    {n : ℕ} (Y : ModuleCat.{0} R)
    (h1 : Subsingleton (Abelian.Ext.{0} S.X₁ Y n))
    (h3 : Subsingleton (Abelian.Ext.{0} S.X₃ Y n)) :
    Subsingleton (Abelian.Ext.{0} S.X₂ Y n) := by
  refine subsingleton_of_forall_eq 0 fun x₂ => ?_
  have h0 : (Abelian.Ext.mk₀ S.f).comp x₂ (zero_add n) = 0 := Subsingleton.elim _ _
  obtain ⟨x₃, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₂ hS Y x₂ h0
  rw [Subsingleton.elim x₃ 0]
  simp only [Abelian.Ext.comp_zero]

lemma ext_subsingleton_shift_proj_succ {R : Type} [Ring R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    [Projective S.X₂] {n : ℕ} (Y : ModuleCat.{0} R)
    (h1 : Subsingleton (Abelian.Ext.{0} S.X₁ Y n)) :
    Subsingleton (Abelian.Ext.{0} S.X₃ Y (n + 1)) := by
  have _ : Subsingleton (Abelian.Ext.{0} S.X₂ Y (n + 1)) :=
    Abelian.Ext.subsingleton_of_projective S.X₂ Y n
  refine subsingleton_of_forall_eq 0 fun x₃ => ?_
  have h0 : (Abelian.Ext.mk₀ S.g).comp x₃ (zero_add (n + 1)) = 0 := Subsingleton.elim _ _
  obtain ⟨x₁, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Y x₃ h0 (show 1 + n = n + 1 by omega)
  rw [Subsingleton.elim x₁ 0]
  simp only [Abelian.Ext.comp_zero]

lemma ext_subsingleton_shift_proj_inv {R : Type} [Ring R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    [Projective S.X₂] {n : ℕ} (Y : ModuleCat.{0} R)
    (h3 : Subsingleton (Abelian.Ext.{0} S.X₃ Y (n + 2))) :
    Subsingleton (Abelian.Ext.{0} S.X₁ Y (n + 1)) := by
  have _ : Subsingleton (Abelian.Ext.{0} S.X₂ Y (n + 1)) :=
    Abelian.Ext.subsingleton_of_projective S.X₂ Y n
  refine subsingleton_of_forall_eq 0 fun x₁ => ?_
  have h0 : hS.extClass.comp x₁ (show 1 + (n + 1) = n + 2 by omega) = 0 := Subsingleton.elim _ _
  obtain ⟨x₂, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y x₁ (by omega) h0
  rw [Subsingleton.elim x₂ 0]
  simp only [Abelian.Ext.comp_zero]

lemma ext_subsingleton_of_iso_left {R : Type} [Ring R] {X₁ X₂ Y : ModuleCat.{0} R}
    (e : X₁ ≅ X₂) {n : ℕ} (h : Subsingleton (Abelian.Ext.{0} X₂ Y n)) :
    Subsingleton (Abelian.Ext.{0} X₁ Y n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h1 : (Abelian.Ext.mk₀ e.inv).comp x (zero_add n) = 0 := Subsingleton.elim _ _
  have h2 := congrArg (fun z => (Abelian.Ext.mk₀ e.hom).comp z (zero_add n)) h1
  rw [Abelian.Ext.comp_zero,
    ← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ e.hom) (Abelian.Ext.mk₀ e.inv) x (zero_add 0) (zero_add n) (zero_add n),
    Abelian.Ext.mk₀_comp_mk₀, e.hom_inv_id, Abelian.Ext.mk₀_id_comp] at h2
  exact h2

lemma ext_subsingleton_ge_of_eq {R : Type} [Ring R] {d : ℕ}
    (hd : ∀ X Y : ModuleCat.{0} R, Subsingleton (Abelian.Ext.{0} X Y (d + 1))) :
    ∀ j : ℕ, d + 1 ≤ j → ∀ X Y : ModuleCat.{0} R, Subsingleton (Abelian.Ext.{0} X Y j) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hd
  | succ k hk ih =>
    intro X Y
    let π : (X →₀ R) →ₗ[R] X := Finsupp.linearCombination R id
    have hπ : Function.Surjective π := fun x => ⟨Finsupp.single x 1, by simp [π]⟩
    let fπ : ModuleCat.of R (LinearMap.ker π) ⟶ ModuleCat.of R (X →₀ R) :=
      ModuleCat.ofHom (LinearMap.ker π).subtype
    let gπ : ModuleCat.of R (X →₀ R) ⟶ ModuleCat.of R X := ModuleCat.ofHom π
    let S : ShortComplex (ModuleCat.{0} R) :=
      ShortComplex.mk fπ gπ
        (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact show π x.1 = 0 from x.2)
    have hS : S.ShortExact :=
      moduleCat_shortExact_of (X := LinearMap.ker π) (Y := X →₀ R) (Z := X)
        (LinearMap.ker π).subtype π Subtype.val_injective hπ
        (fun y => ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨⟨_, hz⟩, he⟩ => he ▸ hz⟩)
    haveI : Projective S.X₂ := cat_proj_of_mod_proj (P := X →₀ R)
    exact ext_subsingleton_shift_proj_succ hS Y (ih (ModuleCat.of R (LinearMap.ker π)) Y)

/-! ### Global dimension bound for finite directed split algebras -/

section Directed

variable {K R : Type} [Field K] [Ring R] [Algebra K R] {n : ℕ} {e : Fin n → R}

lemma diag_unique (hne : ∀ i, e i ≠ 0) (i : Fin n) {c₁ c₂ : K}
    (h : c₁ • e i = c₂ • e i) : c₁ = c₂ := by
  by_contra hne'
  have hsub : (c₁ - c₂) • e i = 0 := by rw [sub_smul, h, sub_self]
  have hinv := congrArg (fun a => (c₁ - c₂)⁻¹ • a) hsub
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne'), one_smul, smul_zero] at hinv
  exact hne i hinv

noncomputable def diagHom
    (he : CompleteOrthogonalIdempotents e) (hne : ∀ i, e i ≠ 0)
    (hdir : ∀ i j : Fin n, i < j → ∀ r : R, e i * r * e j = 0)
    (hdiag : ∀ i : Fin n, ∀ r : R, ∃ c : K, e i * r * e i = c • e i)
    (i : Fin n) : R →+* K where
  toFun r := (hdiag i r).choose
  map_one' := diag_unique hne i (by
    rw [← (hdiag i 1).choose_spec, mul_one, he.1.1 i, one_smul])
  map_mul' r s := diag_unique hne i (by
    rw [← (hdiag i (r * s)).choose_spec]
    have hsplit : e i * (r * s) * e i = ∑ j : Fin n, (e i * r * e j) * (e j * s * e i) := by
      calc e i * (r * s) * e i = e i * r * (1 : R) * s * e i := by noncomm_ring
        _ = e i * r * (∑ j : Fin n, e j) * s * e i := by rw [he.2]
        _ = ∑ j : Fin n, e i * r * e j * s * e i := by
            simp only [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ j : Fin n, (e i * r * e j) * (e j * s * e i) :=
            Finset.sum_congr rfl fun j _ => by
              calc e i * r * e j * s * e i = e i * r * (e j * e j) * s * e i := by rw [he.1.1 j]
                _ = (e i * r * e j) * (e j * s * e i) := by noncomm_ring
    rw [hsplit, Finset.sum_eq_single i]
    · have hr := (hdiag i r).choose_spec
      have hs := (hdiag i s).choose_spec
      generalize (hdiag i r).choose = cr at hr ⊢
      generalize (hdiag i s).choose = cs at hs ⊢
      rw [hr, hs, smul_mul_smul_comm, he.1.1 i]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [hdir j i hlt s, mul_zero]
      · rw [hdir i j hgt r, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi)
  map_zero' := diag_unique hne i (by
    rw [← (hdiag i 0).choose_spec, mul_zero, zero_mul, zero_smul])
  map_add' r s := diag_unique hne i (by
    rw [← (hdiag i (r + s)).choose_spec, add_smul, ← (hdiag i r).choose_spec,
      ← (hdiag i s).choose_spec]
    noncomm_ring)

lemma diagHom_spec
    (he : CompleteOrthogonalIdempotents e) (hne : ∀ i, e i ≠ 0)
    (hdir : ∀ i j : Fin n, i < j → ∀ r : R, e i * r * e j = 0)
    (hdiag : ∀ i : Fin n, ∀ r : R, ∃ c : K, e i * r * e i = c • e i)
    (i : Fin n) (r : R) :
    e i * r * e i = diagHom he hne hdir hdiag i r • e i :=
  (hdiag i r).choose_spec

lemma diagHom_algMap
    (he : CompleteOrthogonalIdempotents e) (hne : ∀ i, e i ≠ 0)
    (hdir : ∀ i j : Fin n, i < j → ∀ r : R, e i * r * e j = 0)
    (hdiag : ∀ i : Fin n, ∀ r : R, ∃ c : K, e i * r * e i = c • e i)
    (i : Fin n) (c : K) :
    diagHom he hne hdir hdiag i (algebraMap K R c) = c :=
  diag_unique hne i (by
    rw [← diagHom_spec he hne hdir hdiag i (algebraMap K R c), ← Algebra.commutes c (e i),
      mul_assoc, he.1.1 i, ← Algebra.smul_def])

lemma directed_ext_subsingleton
    (he : CompleteOrthogonalIdempotents e) (hne : ∀ i, e i ≠ 0)
    (hdir : ∀ i j : Fin n, i < j → ∀ r : R, e i * r * e j = 0)
    (hdiag : ∀ i : Fin n, ∀ r : R, ∃ c : K, e i * r * e i = c • e i) :
    ∀ k : ℕ, k ≤ n →
      ∀ (X : ModuleCat.{0} R),
        (∀ i : Fin n, i.1 < k → ∀ x : X, e i • x = 0) →
        ∀ j : ℕ, n - k ≤ j →
        ∀ Y : ModuleCat.{0} R, Subsingleton (Abelian.Ext.{0} X Y j) := by
  intro k hk
  suffices h : ∀ d : ℕ, d ≤ n →
      ∀ (X : ModuleCat.{0} R),
        (∀ i : Fin n, i.1 < n - d → ∀ x : X, e i • x = 0) →
        ∀ j : ℕ, d ≤ j →
        ∀ Y : ModuleCat.{0} R, Subsingleton (Abelian.Ext.{0} X Y j) by
    have := h (n - k) (Nat.sub_le n k)
    rwa [Nat.sub_sub_self hk] at this
  intro d hd
  induction d with
  | zero =>
    intro X hsupp j _ Y
    haveI : Subsingleton X := subsingleton_of_forall_eq 0 fun x => by
      have : (1 : R) • x = 0 := by
        rw [← he.2, Finset.sum_smul]
        exact Finset.sum_eq_zero fun i _ => hsupp i (by omega) x
      rwa [one_smul] at this
    have hz : Limits.IsZero X := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have : Abelian.Ext.mk₀ (𝟙 X) = 0 := by
      have : (𝟙 X : X ⟶ X) = 0 := hz.eq_of_src _ _
      rw [this]; exact Abelian.Ext.mk₀_zero X X
    calc x = (Abelian.Ext.mk₀ (𝟙 X)).comp x (zero_add j) := (Abelian.Ext.mk₀_id_comp x).symm
      _ = (0 : Abelian.Ext.{0} X X 0).comp x (zero_add j) := by rw [this]
      _ = 0 := by simp only [Abelian.Ext.zero_comp]
  | succ d ih =>
    intro X hsupp j hj Y
    let k0 : Fin n := ⟨n - (d + 1), by omega⟩
    let X' : Submodule R X :=
      { carrier := { x : X | e k0 • x = 0 }
        add_mem' := fun hx hy => by change e k0 • (_ + _) = 0; rw [smul_add, hx, hy, add_zero]
        zero_mem' := smul_zero (e k0)
        smul_mem' := fun r x hx => by
          change e k0 • (r • x) = 0
          rw [← mul_smul]
          have h1 : e k0 * r = ∑ l : Fin n, (e k0 * r * e l) := by
            rw [← Finset.mul_sum, he.2, mul_one]
          rw [h1, Finset.sum_smul]
          refine Finset.sum_eq_zero fun l _ => ?_
          rcases lt_trichotomy l k0 with hlt | rfl | hgt
          · rw [mul_smul, hsupp l (by change l.1 < n - (d + 1); exact hlt) x, smul_zero]
          · have hs := diagHom_spec he hne hdir hdiag k0 r
            rw [hs, Algebra.smul_def, mul_smul, hx, smul_zero]
          · rw [hdir k0 l hgt r, zero_smul] }
    have hsupp' : ∀ i : Fin n, i.1 < n - d → ∀ z : X', e i • z = 0 := fun i hi z => Subtype.ext (by
      by_cases hlt : i.1 < n - (d + 1)
      · exact hsupp i hlt z.1
      · have heq : i = k0 := Fin.ext (by change i.1 = n - (d + 1); omega)
        rw [heq]; exact z.2)
    have hExtX' : ∀ m : ℕ, d ≤ m → Subsingleton (Abelian.Ext.{0} (ModuleCat.of R X') Y m) :=
      fun m hm => ih (by omega) (ModuleCat.of R X') hsupp' m hm Y
    let Q := X ⧸ X'
    let S : ShortComplex (ModuleCat.{0} R) :=
      ShortComplex.mk (ModuleCat.ofHom X'.subtype) (ModuleCat.ofHom X'.mkQ) (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact (Submodule.Quotient.mk_eq_zero X').mpr x.2)
    have hS : S.ShortExact := moduleCat_shortExact_of X'.subtype X'.mkQ Subtype.val_injective
      (Submodule.mkQ_surjective X')
      (fun x => ⟨fun hx => ⟨⟨x, (Submodule.Quotient.mk_eq_zero X').mp hx⟩, rfl⟩,
        fun ⟨⟨_, hy⟩, heq⟩ => heq ▸ (Submodule.Quotient.mk_eq_zero X').mpr hy⟩)
    -- Show `Q` is annihilated by `e l` for `l ≠ k0`, and `r` acts via `diagHom k0 r`
    let χ := diagHom he hne hdir hdiag k0
    have hQ_other : ∀ (l : Fin n), l ≠ k0 → ∀ q : Q, e l • q = 0 := fun l hlk q => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective X' q
      change Submodule.Quotient.mk (e l • x) = (0 : Q)
      rw [Submodule.Quotient.mk_eq_zero]
      change e k0 • (e l • x) = 0
      rw [← mul_smul, he.1.2 hlk.symm, zero_smul]
    have hQ_k0 : ∀ q : Q, e k0 • q = q := fun q => by
      conv_rhs => rw [← one_smul R q, ← he.2, Finset.sum_smul]
      symm
      exact Finset.sum_eq_single k0 (fun l _ hl => hQ_other l hl q)
        (fun hk0 => absurd (Finset.mem_univ k0) hk0)
    have hQ_act : ∀ (r : R) (q : Q), r • q = algebraMap K R (χ r) • q := fun r q => by
      have h1 : r • q = (e k0 * r * e k0) • q := by
        calc r • q = (∑ l : Fin n, e l) • (r • ((∑ t : Fin n, e t) • q)) := by
              rw [he.2, one_smul, one_smul]
          _ = ∑ l : Fin n, e l • (r • (∑ t : Fin n, e t • q)) := by
              rw [Finset.sum_smul, Finset.sum_smul]
          _ = e k0 • (r • (∑ t : Fin n, e t • q)) := by
              rw [Finset.sum_eq_single k0]
              · intro l _ hl; exact hQ_other l hl _
              · intro h'; exact absurd (Finset.mem_univ k0) h'
          _ = e k0 • (r • (e k0 • q)) := by
              rw [Finset.sum_eq_single k0]
              · intro t _ ht; exact hQ_other t ht q
              · intro h'; exact absurd (Finset.mem_univ k0) h'
          _ = (e k0 * r * e k0) • q := by rw [mul_smul, mul_smul]
      rw [h1, diagHom_spec he hne hdir hdiag k0 r, Algebra.smul_def, mul_smul, hQ_k0]
    -- Realize `Q ≅ (ι →₀ Simp)` where `Simp = K` with `r • t = χ r * t`
    let Simp : Type := K
    letI : AddCommGroup Simp := inferInstanceAs (AddCommGroup K)
    letI : Module R Simp := Module.compHom Simp χ
    letI : Module K Q := Module.compHom Q (algebraMap K R)
    let b := Module.Basis.ofVectorSpace K Q
    let ι := Module.Basis.ofVectorSpaceIndex K Q
    let eQ : Q ≃ₗ[R] (ι →₀ Simp) :=
      { toFun := b.repr
        invFun := b.repr.symm
        left_inv := b.repr.left_inv
        right_inv := b.repr.right_inv
        map_add' := b.repr.map_add'
        map_smul' := fun r q => by
          change b.repr (r • q) = r • b.repr q
          rw [hQ_act r q]
          change b.repr (χ r • q) = r • b.repr q
          rw [map_smul]
          exact Finsupp.ext fun α => rfl }
    -- Projective cover `ι →₀ P0 → ι →₀ Simp`
    let P0 : Submodule R R := LinearMap.range (LinearMap.mulRight R (e k0))
    let π0 : P0 →ₗ[R] Simp :=
      { toFun := fun r => χ r.1
        map_add' := fun r s => map_add χ r.1 s.1
        map_smul' := fun a r => by
          change χ (a * r.1) = χ a * χ r.1
          exact map_mul χ a r.1 }
    have hπ0_surj : Function.Surjective π0 := fun t =>
      ⟨⟨algebraMap K R t * e k0, ⟨algebraMap K R t, rfl⟩⟩, by
        change χ (algebraMap K R t * e k0) = t
        rw [map_mul, diagHom_algMap he hne hdir hdiag k0 t]
        have hek : χ (e k0) = 1 := diag_unique hne k0 (by
          rw [← diagHom_spec he hne hdir hdiag k0 (e k0), he.1.1 k0, he.1.1 k0, one_smul])
        rw [hek, mul_one]⟩
    let K0 : Submodule R P0 := LinearMap.ker π0
    have hP0_proj : Module.Projective R P0 :=
      Module.Projective.of_split P0.subtype
        { toFun := fun r => ⟨r * e k0, ⟨r, rfl⟩⟩
          map_add' := fun r s => Subtype.ext (add_mul r s (e k0))
          map_smul' := fun a r => Subtype.ext (mul_assoc a r (e k0)) }
        (LinearMap.ext fun ⟨_, ⟨r, rfl⟩⟩ => Subtype.ext (by
          change r * e k0 * e k0 = r * e k0; rw [mul_assoc, he.1.1 k0]))
    have hFP0_proj : Module.Projective R (ι →₀ P0) := by
      refine Module.Projective.of_lifting_property' ?_
      intro A B _ _ _ _ f g hf
      have hcoord : ∀ α : ι, ∃ hα : P0 →ₗ[R] A, f.comp hα = g.comp (Finsupp.lsingle α) := fun α =>
        Module.projective_lifting_property f (g.comp (Finsupp.lsingle α)) hf
      choose hα hhα using hcoord
      let H : (ι →₀ P0) →ₗ[R] A :=
        { toFun := fun v => v.sum fun α p => hα α p
          map_add' := fun u w => Finsupp.sum_add_index' (fun _ => map_zero _) (fun α p q => map_add (hα α) p q)
          map_smul' := fun r v => by
            change (r • v).sum (fun α p => hα α p) = r • v.sum (fun α p => hα α p)
            rw [Finsupp.sum_smul_index' (fun _ => map_zero _), Finsupp.sum, Finsupp.sum, Finset.smul_sum]
            exact Finset.sum_congr rfl fun α _ => map_smul (hα α) r (v α) }
      refine ⟨H, LinearMap.ext fun v => ?_⟩
      change f (H v) = g v
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add u w hu hw => simp [map_add, hu, hw]
      | single α p =>
        have hH : H (Finsupp.single α p) = hα α p := by
          change (Finsupp.single α p).sum (fun β q => hα β q) = hα α p
          exact Finsupp.sum_single_index (map_zero (hα α))
        rw [hH]
        exact LinearMap.congr_fun (hhα α) p
    let πF : (ι →₀ P0) →ₗ[R] (ι →₀ Simp) := Finsupp.mapRange.linearMap π0
    let ιF : (ι →₀ K0) →ₗ[R] (ι →₀ P0) := Finsupp.mapRange.linearMap K0.subtype
    have hιF_inj : Function.Injective ιF := fun u v huv => Finsupp.ext fun α =>
      Subtype.ext (Finsupp.ext_iff.mp huv α)
    have hπF_surj : Function.Surjective πF := fun v => by
      classical
      let pre : Simp → P0 := fun t => if t = 0 then 0 else (hπ0_surj t).choose
      have hpre : ∀ t : Simp, π0 (pre t) = t := fun t => by
        by_cases ht : t = 0
        · simp [pre, ht]
        · simp [pre, ht, (hπ0_surj t).choose_spec]
      refine ⟨v.mapRange pre (by simp [pre]), Finsupp.ext fun α => hpre (v α)⟩
    have hexF : Function.Exact ιF πF := fun v => by
      classical
      constructor
      · intro hv
        have hmem : ∀ α : ι, v α ∈ K0 := fun α => by
          change π0 (v α) = 0
          have := Finsupp.ext_iff.mp hv α
          simpa [πF] using this
        refine ⟨v.mapRange (fun p => if hp : p ∈ K0 then ⟨p, hp⟩ else 0) (by simp), ?_⟩
        exact Finsupp.ext fun α => by
          change (if hp : v α ∈ K0 then (⟨v α, hp⟩ : K0) else 0).1 = v α
          rw [dif_pos (hmem α)]
      · rintro ⟨u, rfl⟩
        exact Finsupp.ext fun α => by
          change π0 (u α).1 = 0
          exact (u α).2
    let ιFh : ModuleCat.of R (ι →₀ K0) ⟶ ModuleCat.of R (ι →₀ P0) := ModuleCat.ofHom ιF
    let πFh : ModuleCat.of R (ι →₀ P0) ⟶ ModuleCat.of R (ι →₀ Simp) := ModuleCat.ofHom πF
    let SF : ShortComplex (ModuleCat.{0} R) :=
      ShortComplex.mk ιFh πFh (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro u; exact show πF (ιF u) = 0 from hexF.apply_apply_eq_zero u)
    have hSF : SF.ShortExact :=
      moduleCat_shortExact_of (X := ι →₀ K0) (Y := ι →₀ P0) (Z := ι →₀ Simp)
        ιF πF hιF_inj hπF_surj hexF
    have hsuppK : ∀ i : Fin n, i.1 < n - d → ∀ u : (ι →₀ K0), e i • u = 0 := fun i hi u =>
      Finsupp.ext fun α => Subtype.ext (Subtype.ext (by
        change e i * (u α).1.1 = 0
        obtain ⟨r, hr⟩ := (u α).1.2
        have hre : (u α).1.1 = r * e k0 := hr.symm
        rw [hre]
        by_cases hlt : i.1 < n - (d + 1)
        · rw [← mul_assoc]; exact hdir i k0 hlt r
        · have heq : i = k0 := Fin.ext (by change i.1 = n - (d + 1); omega)
          rw [heq, ← mul_assoc, diagHom_spec he hne hdir hdiag k0 r]
          have hz : diagHom he hne hdir hdiag k0 r = 0 := by
            have := (u α).2; change χ (u α).1.1 = 0 at this; rw [hre, map_mul] at this
            have hek : χ (e k0) = 1 := diag_unique hne k0 (by
              rw [← diagHom_spec he hne hdir hdiag k0 (e k0), he.1.1 k0, he.1.1 k0, one_smul])
            rwa [hek, mul_one] at this
          rw [hz, zero_smul]))
    haveI : Projective SF.X₂ := cat_proj_of_mod_proj (P := ι →₀ P0)
    have hExtK : Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (ι →₀ K0)) Y (j - 1)) :=
      ih (by omega) (ModuleCat.of R (ι →₀ K0)) hsuppK (j - 1) (by omega) Y
    have hExtSimp : Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (ι →₀ Simp)) Y j) := by
      have := ext_subsingleton_shift_proj_succ hSF Y hExtK
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
    have hExtQ : Subsingleton (Abelian.Ext.{0} S.X₃ Y j) :=
      ext_subsingleton_of_iso_left eQ.toModuleIso hExtSimp
    exact ext_subsingleton_of_ses_left hS Y (hExtX' j (by omega)) hExtQ

end Directed


open CategoryTheory OMA.S_mo_355793

/-! ### Part 1: The generator-cogenerator `BigMod m = P₀ ⊕ P₁ ⊕ P₃ ⊕ ⋯ ⊕ P_{2m+1} ⊕ I₁ ⊕ I₀` -/

def objRep (m : ℕ) (u : Fin (m + 4)) : KRep :=
  if u.1 = 0 then PRep 0
  else if u.1 ≤ m + 1 then PRep (2 * u.1 - 1)
  else if u.1 = m + 2 then I1Rep
  else I0Rep

def repCast {X Y : KRep} (h : X = Y) : X.Mod ≃ₗ[Kron] Y.Mod where
  toFun v := h ▸ v
  invFun v := h.symm ▸ v
  left_inv v := by subst h; rfl
  right_inv v := by subst h; rfl
  map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl

lemma objRep_eq_P0 {m : ℕ} {u : Fin (m + 4)} (h0 : u.1 = 0) : objRep m u = PRep 0 := by
  unfold objRep; rw [if_pos h0]

lemma objRep_eq_Podd {m : ℕ} {u : Fin (m + 4)} (h0 : u.1 ≠ 0) (h1 : u.1 ≤ m + 1) :
    objRep m u = PRep (2 * u.1 - 1) := by
  unfold objRep; rw [if_neg h0, if_pos h1]

lemma objRep_eq_I1 {m : ℕ} {u : Fin (m + 4)} (h2 : u.1 = m + 2) : objRep m u = I1Rep := by
  unfold objRep; rw [if_neg (by omega), if_neg (by omega), if_pos h2]

lemma objRep_eq_I0 {m : ℕ} {u : Fin (m + 4)} (h3 : u.1 = m + 3) : objRep m u = I0Rep := by
  unfold objRep; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

abbrev BigMod (m : ℕ) : Type := ∀ u : Fin (m + 4), (objRep m u).Mod

abbrev EndAlg (m : ℕ) : Type := Module.End Kron (BigMod m)

lemma krep_finite (X : KRep) [Module.Finite K X.V0] [Module.Finite K X.V1] :
    ∃ (n : ℕ) (g : Fin n → X.Mod), ∀ v : X.Mod, ∃ c : Fin n → K, v = ∑ i, algebraMap K Kron (c i) • g i := by
  obtain ⟨s0, hs0⟩ := Module.Finite.fg_top (R := K) (M := X.V0)
  obtain ⟨s1, hs1⟩ := Module.Finite.fg_top (R := K) (M := X.V1)
  let e0 : Fin s0.card ≃ s0 := (Fintype.equivFinOfCardEq (Fintype.card_coe s0)).symm
  let e1 : Fin s1.card ≃ s1 := (Fintype.equivFinOfCardEq (Fintype.card_coe s1)).symm
  refine ⟨s0.card + s1.card,
    Fin.append (fun i => ⟨(e0 i).1, 0⟩) (fun j => ⟨0, (e1 j).1⟩), fun v => ?_⟩
  have hv0 : v.v0 ∈ Submodule.span K (s0 : Set X.V0) := hs0 ▸ Submodule.mem_top
  have hv1 : v.v1 ∈ Submodule.span K (s1 : Set X.V1) := hs1 ▸ Submodule.mem_top
  obtain ⟨c0, hc0⟩ := (Finsupp.mem_span_iff_linearCombination K (s0 : Set X.V0) v.v0).mp hv0
  obtain ⟨c1, hc1⟩ := (Finsupp.mem_span_iff_linearCombination K (s1 : Set X.V1) v.v1).mp hv1
  refine ⟨Fin.append (fun i => c0 (e0 i)) (fun j => c1 (e1 j)), ?_⟩
  rw [Fin.sum_univ_add]
  have h0 : (∑ i : Fin s0.card, algebraMap K Kron (c0 (e0 i)) • (⟨(e0 i).1, 0⟩ : X.Mod)) = ⟨v.v0, 0⟩ := by
    have hsum0 : (∑ i : Fin s0.card, c0 (e0 i) • (e0 i).1) = v.v0 := by
      rw [← hc0, Finsupp.linearCombination_apply, Finsupp.sum]
      exact (e0.sum_comp (fun y : s0 => c0 y • y.1)).trans
        (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by
          rw [Finsupp.notMem_support_iff.mp hy, zero_smul]).symm
    rw [← hsum0]
    induction (Finset.univ : Finset (Fin s0.card)) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ih, KRep.algMap_smul]
      exact KRep.Mod.ext rfl (by change c0 (e0 a) • (0 : X.V1) + 0 = 0; simp)
  have h1 : (∑ j : Fin s1.card, algebraMap K Kron (c1 (e1 j)) • (⟨0, (e1 j).1⟩ : X.Mod)) = ⟨0, v.v1⟩ := by
    have hsum1 : (∑ j : Fin s1.card, c1 (e1 j) • (e1 j).1) = v.v1 := by
      rw [← hc1, Finsupp.linearCombination_apply, Finsupp.sum]
      exact (e1.sum_comp (fun y : s1 => c1 y • y.1)).trans
        (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by
          rw [Finsupp.notMem_support_iff.mp hy, zero_smul]).symm
    rw [← hsum1]
    induction (Finset.univ : Finset (Fin s1.card)) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ih, KRep.algMap_smul]
      exact KRep.Mod.ext (by change c1 (e1 a) • (0 : X.V0) + 0 = 0; simp) rfl
  simp only [Fin.append_left, Fin.append_right]
  rw [h0, h1]
  exact KRep.Mod.ext (add_zero v.v0).symm (zero_add v.v1).symm

lemma krep_finite_eq {X Y : KRep} (h : X = Y) [Module.Finite K X.V0] [Module.Finite K X.V1] :
    ∃ (n : ℕ) (g : Fin n → Y.Mod), ∀ v : Y.Mod, ∃ c : Fin n → K, v = ∑ i, algebraMap K Kron (c i) • g i := by
  subst h; exact krep_finite X

lemma bigMod_finite (m : ℕ) : Module.Finite Kron (BigMod m) := by
  haveI : ∀ u : Fin (m + 4), Module.Finite Kron (objRep m u).Mod := fun u => by
    classical
    have hspan : ∃ (n : ℕ) (g : Fin n → (objRep m u).Mod),
        ∀ v : (objRep m u).Mod, ∃ c : Fin n → K, v = ∑ i, algebraMap K Kron (c i) • g i := by
      by_cases h0 : u.1 = 0
      · exact krep_finite_eq (objRep_eq_P0 h0).symm
      · by_cases h1 : u.1 ≤ m + 1
        · exact krep_finite_eq (objRep_eq_Podd h0 h1).symm
        · by_cases h2 : u.1 = m + 2
          · exact krep_finite_eq (objRep_eq_I1 h2).symm
          · exact krep_finite_eq (objRep_eq_I0 (by omega)).symm
    obtain ⟨n, g, hg⟩ := hspan
    refine Module.Finite.of_fg_top ⟨Finset.univ.image g, ?_⟩
    rw [eq_top_iff]; intro v _
    obtain ⟨c, rfl⟩ := hg v
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_image_of_mem g (Finset.mem_univ i))
  exact inferInstance

lemma isGenerator_bigMod (m : ℕ) : IsGenerator Kron (ModuleCat.of Kron (BigMod m)) := by
  let u0 : Fin (m + 4) := ⟨0, by omega⟩
  let u1 : Fin (m + 4) := ⟨1, by omega⟩
  have hr0 : objRep m u0 = PRep 0 := objRep_eq_P0 rfl
  have hr1 : objRep m u1 = PRep 1 := objRep_eq_Podd Nat.one_ne_zero (Nat.succ_le_succ (Nat.zero_le m))
  let g0 : (PRep 0).Mod →ₗ[Kron] Kron :=
    { toFun := fun v => ⟨0, v.v1 ⟨0, by omega⟩, 0, 0⟩
      map_add' := fun _ _ => Kron.ext (add_zero 0).symm rfl (add_zero 0).symm (add_zero 0).symm
      map_smul' := fun r v => Kron.ext (mul_zero r.e0).symm
        (by change r.e1 * v.v1 ⟨0, by omega⟩ + r.a * 0 + r.b * 0 = r.e1 * v.v1 ⟨0, by omega⟩; ring)
        (by change 0 = r.a * 0 + r.e1 * 0; ring)
        (by change 0 = r.b * 0 + r.e1 * 0; ring) }
  let g1 : (PRep 1).Mod →ₗ[Kron] Kron :=
    { toFun := fun v => ⟨v.v0 ⟨0, by omega⟩, 0, v.v1 ⟨0, by omega⟩, v.v1 ⟨1, by omega⟩⟩
      map_add' := fun _ _ => Kron.ext rfl (add_zero 0).symm rfl rfl
      map_smul' := fun r v => Kron.ext rfl (mul_zero r.e1).symm
        (by change r.e1 * v.v1 ⟨0, by omega⟩ + r.a * v.v0 ⟨0, by omega⟩ + r.b * 0 =
              r.a * v.v0 ⟨0, by omega⟩ + r.e1 * v.v1 ⟨0, by omega⟩; ring)
        (by change r.e1 * v.v1 ⟨1, by omega⟩ + r.a * 0 + r.b * v.v0 ⟨0, by omega⟩ =
              r.b * v.v0 ⟨0, by omega⟩ + r.e1 * v.v1 ⟨1, by omega⟩; ring) }
  let p0 : (objRep m u0).Mod →ₗ[Kron] Kron := g0.comp (repCast hr0).toLinearMap
  let p1 : (objRep m u1).Mod →ₗ[Kron] Kron := g1.comp (repCast hr1).toLinearMap
  let π : (Fin 1 → BigMod m) →ₗ[Kron] Kron :=
    { toFun := fun f => p0 (f 0 u0) + p1 (f 0 u1)
      map_add' := fun f g => by
        change p0 (f 0 u0 + g 0 u0) + p1 (f 0 u1 + g 0 u1) = _
        rw [map_add, map_add]; abel
      map_smul' := fun r f => by
        change p0 (r • f 0 u0) + p1 (r • f 0 u1) = r * (p0 (f 0 u0) + p1 (f 0 u1))
        rw [map_smul, map_smul, mul_add]; rfl }
  refine ⟨1, π, fun x => ?_⟩
  let v0 : (PRep 0).Mod := ⟨Fin.elim0, fun _ => x.e1⟩
  let v1 : (PRep 1).Mod := ⟨fun _ => x.e0, fun j => if j.1 = 0 then x.a else x.b⟩
  let f : Fin 1 → BigMod m := fun _ u =>
    if h0 : u = u0 then h0 ▸ (repCast hr0).symm v0
    else if h1 : u = u1 then h1 ▸ (repCast hr1).symm v1
    else 0
  refine ⟨f, ?_⟩
  have hne : u1 ≠ u0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  have hf0 : p0 (f 0 u0) = ⟨0, x.e1, 0, 0⟩ := by
    change g0 (repCast hr0 (f 0 u0)) = _
    have hfv : f 0 u0 = (repCast hr0).symm v0 := by simp [f]
    rw [hfv, (repCast hr0).apply_symm_apply]
    rfl
  have hf1 : p1 (f 0 u1) = ⟨x.e0, 0, x.a, x.b⟩ := by
    change g1 (repCast hr1 (f 0 u1)) = _
    have hfv : f 0 u1 = (repCast hr1).symm v1 := by simp [f, hne]
    rw [hfv, (repCast hr1).apply_symm_apply]
    rfl
  change p0 (f 0 u0) + p1 (f 0 u1) = x
  rw [hf0, hf1]
  exact Kron.ext (zero_add _) (add_zero _) (zero_add _) (zero_add _)

lemma exists_func_eq_one {V : Type} [AddCommGroup V] [Module K V] {v : V} (hv : v ≠ 0) :
    ∃ ℓ : V →ₗ[K] K, ℓ v = 1 := by
  let b := Module.Basis.ofVectorSpace K V
  have hex : ∃ i, b.repr v i ≠ 0 := by
    by_contra h; push Not at h
    exact hv (b.repr.injective ((Finsupp.ext h).trans (map_zero b.repr).symm))
  obtain ⟨i, hi⟩ := hex
  refine ⟨(b.repr v i)⁻¹ • ((Finsupp.lapply i).comp b.repr.toLinearMap), ?_⟩
  change (b.repr v i)⁻¹ * b.repr v i = 1
  exact inv_mul_cancel₀ hi

lemma isCogenerator_bigMod (m : ℕ) : IsCogenerator Kron (ModuleCat.of Kron (BigMod m)) := by
  intro X _ x hx
  letI : Module K X := Module.compHom X (algebraMap K Kron)
  have hsplit : kE0 • x + kE1 • x = x := by
    rw [← add_smul]
    have h1 : kE0 + kE1 = (1 : Kron) := Kron.ext (add_zero 1) (zero_add 1) (add_zero 0) (add_zero 0)
    rw [h1, one_smul]
  have hne : kE0 • x ≠ 0 ∨ kE1 • x ≠ 0 := by
    by_contra h; push Not at h
    rw [h.1, h.2, add_zero] at hsplit; exact hx hsplit.symm
  let uI1 : Fin (m + 4) := ⟨m + 2, by omega⟩
  let uI0 : Fin (m + 4) := ⟨m + 3, by omega⟩
  have hrI1 : objRep m uI1 = I1Rep := objRep_eq_I1 rfl
  have hrI0 : objRep m uI0 = I0Rep := objRep_eq_I0 rfl
  let incl (u : Fin (m + 4)) : (objRep m u).Mod →ₗ[Kron] BigMod m :=
    { toFun := fun v w => if h : w = u then h ▸ v else 0
      map_add' := fun v w => funext fun t => by
        by_cases h : t = u
        · subst h; simp
        · simp [h]
      map_smul' := fun r v => funext fun t => by
        by_cases h : t = u
        · subst h; simp
        · simp [h] }
  rcases hne with h0 | h1
  · obtain ⟨ℓ, hℓ⟩ := exists_func_eq_one h0
    let φ : X →ₗ[Kron] I0Rep.Mod :=
      { toFun := fun y => ⟨ℓ (kE0 • y), PUnit.unit⟩
        map_add' := fun y z => KRep.Mod.ext (by
          change ℓ (kE0 • (y + z)) = ℓ (kE0 • y) + ℓ (kE0 • z)
          rw [smul_add, map_add]) (PUnit.ext _ _)
        map_smul' := fun r y => KRep.Mod.ext (by
          have hk : kE0 * r = algebraMap K Kron r.e0 * kE0 :=
            Kron.ext (by simp [kE0, Kron.mul_e0]; rfl) (by simp [kE0, Kron.mul_e1])
              (by simp [kE0, Kron.mul_a]; rfl)
              (by simp [kE0, Kron.mul_b]; rfl)
          change ℓ (kE0 • (r • y)) = r.e0 * ℓ (kE0 • y)
          rw [← mul_smul, hk, mul_smul]; exact map_smul ℓ r.e0 (kE0 • y)) (PUnit.ext _ _) }
    let cast0 : I0Rep.Mod →ₗ[Kron] (objRep m uI0).Mod := (repCast hrI0).symm.toLinearMap
    refine ⟨(incl uI0).comp (cast0.comp φ), fun hz => ?_⟩
    have hv := congrFun hz uI0
    have hℓ0 : ℓ (kE0 • x) = 0 := by
      have hcz : (repCast hrI0).symm (φ x) = 0 := by
        change (if h : uI0 = uI0 then h ▸ (repCast hrI0).symm (φ x) else 0) = 0 at hv
        rwa [dif_pos rfl] at hv
      have hφ0 : φ x = 0 := (repCast hrI0).symm.injective (by rw [hcz, map_zero])
      exact congrArg KRep.Mod.v0 hφ0
    exact one_ne_zero (hℓ.symm.trans hℓ0)
  · obtain ⟨ℓ, hℓ⟩ := exists_func_eq_one h1
    let φ : X →ₗ[Kron] I1Rep.Mod :=
      { toFun := fun y => ⟨(ℓ (kA • y), ℓ (kB • y)), ℓ (kE1 • y)⟩
        map_add' := fun y z => KRep.Mod.ext
          (Prod.ext
            (by change ℓ (kA • (y + z)) = ℓ (kA • y) + ℓ (kA • z); rw [smul_add, map_add])
            (by change ℓ (kB • (y + z)) = ℓ (kB • y) + ℓ (kB • z); rw [smul_add, map_add]))
          (by change ℓ (kE1 • (y + z)) = ℓ (kE1 • y) + ℓ (kE1 • z); rw [smul_add, map_add])
        map_smul' := fun r y => KRep.Mod.ext
          (Prod.ext (by
            have hk : kA * r = algebraMap K Kron r.e0 * kA :=
              Kron.ext (by simp [kA, Kron.mul_e0]) (by simp [kA, Kron.mul_e1])
                (by simp [kA, Kron.mul_a]; rfl) (by simp [kA, Kron.mul_b])
            change ℓ (kA • (r • y)) = r.e0 * ℓ (kA • y)
            rw [← mul_smul, hk, mul_smul]; exact map_smul ℓ r.e0 (kA • y))
          (by
            have hk : kB * r = algebraMap K Kron r.e0 * kB :=
              Kron.ext (by simp [kB, Kron.mul_e0]) (by simp [kB, Kron.mul_e1])
                (by simp [kB, Kron.mul_a]) (by simp [kB, Kron.mul_b]; rfl)
            change ℓ (kB • (r • y)) = r.e0 * ℓ (kB • y)
            rw [← mul_smul, hk, mul_smul]; exact map_smul ℓ r.e0 (kB • y)))
          (by
            have hk : kE1 * r = algebraMap K Kron r.e1 * kE1 + algebraMap K Kron r.a * kA + algebraMap K Kron r.b * kB :=
              Kron.ext
                (by simp [kE1, kA, kB, Kron.mul_e0, Kron.add_e0])
                (by simp [kE1, kA, kB, Kron.mul_e1, Kron.add_e1]; rfl)
                (by simp [kE1, kA, kB, Kron.mul_a, Kron.add_a]; rfl)
                (by simp [kE1, kA, kB, Kron.mul_b, Kron.add_b]; rfl)
            change ℓ (kE1 • (r • y)) = r.e1 * ℓ (kE1 • y) + r.a * ℓ (kA • y) + r.b * ℓ (kB • y)
            rw [← mul_smul, hk, add_smul, add_smul, map_add, map_add, mul_smul, mul_smul, mul_smul]
            exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (map_smul ℓ r.e1 _) (map_smul ℓ r.a _)) (map_smul ℓ r.b _)) }
    let cast1 : I1Rep.Mod →ₗ[Kron] (objRep m uI1).Mod := (repCast hrI1).symm.toLinearMap
    refine ⟨(incl uI1).comp (cast1.comp φ), fun hz => ?_⟩
    have hv := congrFun hz uI1
    have hℓ0 : ℓ (kE1 • x) = 0 := by
      have hcz : (repCast hrI1).symm (φ x) = 0 := by
        change (if h : uI1 = uI1 then h ▸ (repCast hrI1).symm (φ x) else 0) = 0 at hv
        rwa [dif_pos rfl] at hv
      have hφ0 : φ x = 0 := (repCast hrI1).symm.injective (by rw [hcz, map_zero])
      exact congrArg KRep.Mod.v1 hφ0
    exact one_ne_zero (hℓ.symm.trans hℓ0)

/-! ### Part 2: `EndAlg m` is directed, hence `GlDimLE (EndAlg m) (m + 3)` -/

noncomputable instance (m : ℕ) : Algebra K (EndAlg m) where
  smul c r :=
    { toFun := fun f u => algebraMap K Kron c • r f u
      map_add' := fun f g => funext fun u => by change algebraMap K Kron c • (r (f + g) u) = _; rw [map_add]; exact smul_add _ _ _
      map_smul' := fun a f => funext fun u => by
        change algebraMap K Kron c • (r (a • f) u) = a • (algebraMap K Kron c • r f u)
        rw [map_smul]; change algebraMap K Kron c • (a • r f u) = _
        rw [← mul_smul, ← mul_smul, Algebra.commutes] }
  algebraMap :=
    { toFun := fun c =>
        { toFun := fun f u => algebraMap K Kron c • f u
          map_add' := fun f g => funext fun u => smul_add (algebraMap K Kron c) (f u) (g u)
          map_smul' := fun r f => funext fun u => by
            change algebraMap K Kron c • (r • f u) = r • (algebraMap K Kron c • f u)
            rw [← mul_smul, ← mul_smul, Algebra.commutes] }
      map_one' := LinearMap.ext fun f => funext fun u => by simp
      map_mul' := fun x y => LinearMap.ext fun f => funext fun u => by
        change algebraMap K Kron (x * y) • f u = algebraMap K Kron x • (algebraMap K Kron y • f u)
        rw [map_mul, mul_smul]
      map_zero' := LinearMap.ext fun f => funext fun u => by simp
      map_add' := fun x y => LinearMap.ext fun f => funext fun u => by
        change algebraMap K Kron (x + y) • f u = algebraMap K Kron x • f u + algebraMap K Kron y • f u
        rw [map_add, add_smul] }
  commutes' c r := LinearMap.ext fun f => funext fun u => by
    change algebraMap K Kron c • r f u = r (fun w => algebraMap K Kron c • f w) u
    have : (fun w => algebraMap K Kron c • f w) = algebraMap K Kron c • f := rfl
    rw [this, map_smul]; rfl
  smul_def' c r := LinearMap.ext fun f => funext fun u => rfl

def inclSummand (m : ℕ) (u : Fin (m + 4)) : (objRep m u).Mod →ₗ[Kron] BigMod m where
  toFun v w := if h : w = u then h ▸ v else 0
  map_add' v w := funext fun t => by by_cases h : t = u <;> (try subst h) <;> simp [*]
  map_smul' r v := funext fun t => by by_cases h : t = u <;> (try subst h) <;> simp [*]

def projSummand (m : ℕ) (u : Fin (m + 4)) : BigMod m →ₗ[Kron] (objRep m u).Mod :=
  LinearMap.proj u

def idem (m : ℕ) (u : Fin (m + 4)) : EndAlg m := (inclSummand m u).comp (projSummand m u)

lemma idem_complete (m : ℕ) : CompleteOrthogonalIdempotents (idem m) := by
  refine ⟨⟨fun u => LinearMap.ext fun f => funext fun w => ?_,
           fun u v huv => LinearMap.ext fun f => funext fun w => ?_⟩,
          LinearMap.ext fun f => funext fun w => ?_⟩
  · by_cases h : w = u <;> (try subst h) <;> simp [idem, inclSummand, projSummand, *]
  · by_cases h : w = u
    · subst h; simp [idem, inclSummand, projSummand, huv]
    · simp [idem, inclSummand, projSummand, h]
  · rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single w]
    · simp [idem, inclSummand, projSummand]
    · intro u _ hu; simp [idem, inclSummand, projSummand, hu.symm]
    · intro hw; exact absurd (Finset.mem_univ w) hw

lemma krep_ne_zero_of_eq {X Y : KRep} (h : X = Y) (hx : ∃ v : X.Mod, v ≠ 0) :
    ∃ v : Y.Mod, v ≠ 0 := by subst h; exact hx

lemma idem_ne_zero (m : ℕ) (u : Fin (m + 4)) : idem m u ≠ 0 := by
  intro hz
  have hex : ∃ v : (objRep m u).Mod, v ≠ 0 := by
    by_cases h0 : u.1 = 0
    · exact krep_ne_zero_of_eq (objRep_eq_P0 h0).symm
        ⟨⟨Fin.elim0, fun _ => 1⟩, fun h => one_ne_zero (congrFun (congrArg KRep.Mod.v1 h) ⟨0, by omega⟩)⟩
    · by_cases h1 : u.1 ≤ m + 1
      · exact krep_ne_zero_of_eq (objRep_eq_Podd h0 h1).symm
          ⟨⟨0, fun _ => 1⟩, fun h => one_ne_zero (congrFun (congrArg KRep.Mod.v1 h) ⟨0, by omega⟩)⟩
      · by_cases h2 : u.1 = m + 2
        · exact krep_ne_zero_of_eq (objRep_eq_I1 h2).symm
            ⟨⟨0, 1⟩, fun h => one_ne_zero (congrArg KRep.Mod.v1 h)⟩
        · exact krep_ne_zero_of_eq (objRep_eq_I0 (by omega)).symm
            ⟨⟨1, PUnit.unit⟩, fun h => one_ne_zero (congrArg KRep.Mod.v0 h)⟩
  obtain ⟨v, hv⟩ := hex
  have := congrFun (LinearMap.congr_fun hz (inclSummand m u v)) u
  simp [idem, inclSummand, projSummand] at this
  exact hv this

lemma krep_hom_zero_of_eq {X Y X' Y' : KRep} (hX : X = X') (hY : Y = Y')
    (hz : ∀ ψ : X'.Mod →ₗ[Kron] Y'.Mod, ψ = 0) (φ : X.Mod →ₗ[Kron] Y.Mod) : φ = 0 := by
  subst hX; subst hY; exact hz φ

lemma krep_end_scalar_of_eq {X X' : KRep} (hX : X = X')
    (hs : ∀ ψ : X'.Mod →ₗ[Kron] X'.Mod, ∃ c : K, ∀ v : X'.Mod, ψ v = algebraMap K Kron c • v)
    (φ : X.Mod →ₗ[Kron] X.Mod) : ∃ c : K, ∀ v : X.Mod, φ v = algebraMap K Kron c • v := by
  subst hX; exact hs φ

lemma hom_objRep_gt_zero (m : ℕ) (u v : Fin (m + 4)) (huv : u < v)
    (φ : (objRep m v).Mod →ₗ[Kron] (objRep m u).Mod) : φ = 0 := by
  have hlt : u.1 < v.1 := huv
  by_cases hu0 : u.1 = 0
  · have hv0 : v.1 ≠ 0 := by omega
    by_cases hv1 : v.1 ≤ m + 1
    · exact krep_hom_zero_of_eq (objRep_eq_Podd hv0 hv1) (objRep_eq_P0 hu0) (hom_P_gt_eq_zero (by omega)) φ
    · by_cases hv2 : v.1 = m + 2
      · exact krep_hom_zero_of_eq (objRep_eq_I1 hv2) (objRep_eq_P0 hu0) (hom_I1_P_zero 0) φ
      · exact krep_hom_zero_of_eq (objRep_eq_I0 (by omega)) (objRep_eq_P0 hu0) (hom_I0_P_zero 0) φ
  · by_cases hu1 : u.1 ≤ m + 1
    · have hv0 : v.1 ≠ 0 := by omega
      by_cases hv1 : v.1 ≤ m + 1
      · exact krep_hom_zero_of_eq (objRep_eq_Podd hv0 hv1) (objRep_eq_Podd hu0 hu1) (hom_P_gt_eq_zero (by omega)) φ
      · by_cases hv2 : v.1 = m + 2
        · exact krep_hom_zero_of_eq (objRep_eq_I1 hv2) (objRep_eq_Podd hu0 hu1) (hom_I1_P_zero _) φ
        · exact krep_hom_zero_of_eq (objRep_eq_I0 (by omega)) (objRep_eq_Podd hu0 hu1) (hom_I0_P_zero _) φ
    · exact krep_hom_zero_of_eq (objRep_eq_I0 (by omega)) (objRep_eq_I1 (by omega)) hom_I0_I1_zero φ

lemma idem_dir (m : ℕ) (u v : Fin (m + 4)) (huv : u < v) (r : EndAlg m) :
    idem m u * r * idem m v = 0 := by
  let φ : (objRep m v).Mod →ₗ[Kron] (objRep m u).Mod :=
    (projSummand m u).comp (r.comp (inclSummand m v))
  have hφ : φ = 0 := hom_objRep_gt_zero m u v huv φ
  apply LinearMap.ext; intro f; funext w
  by_cases h : w = u
  · subst h
    have := LinearMap.congr_fun hφ (f v)
    simpa [idem, inclSummand, projSummand, φ, Module.End.mul_apply] using this
  · simp [idem, inclSummand, projSummand, h, Module.End.mul_apply]

lemma idem_diag (m : ℕ) (u : Fin (m + 4)) (r : EndAlg m) :
    ∃ c : K, idem m u * r * idem m u = c • idem m u := by
  let φ : (objRep m u).Mod →ₗ[Kron] (objRep m u).Mod :=
    (projSummand m u).comp (r.comp (inclSummand m u))
  have hsc : ∃ c : K, ∀ v : (objRep m u).Mod, φ v = algebraMap K Kron c • v := by
    by_cases h0 : u.1 = 0
    · exact krep_end_scalar_of_eq (objRep_eq_P0 h0) (hom_P_end_scalar 0) φ
    · by_cases h1 : u.1 ≤ m + 1
      · exact krep_end_scalar_of_eq (objRep_eq_Podd h0 h1) (hom_P_end_scalar (2 * u.1 - 1)) φ
      · by_cases h2 : u.1 = m + 2
        · exact krep_end_scalar_of_eq (objRep_eq_I1 h2) hom_I1_end_scalar φ
        · exact krep_end_scalar_of_eq (objRep_eq_I0 (by omega)) hom_I0_end_scalar φ
  obtain ⟨c, hc⟩ := hsc
  refine ⟨c, LinearMap.ext fun f => funext fun w => ?_⟩
  by_cases h : w = u
  · subst h
    have hL : (idem m w * r * idem m w) f w = φ (f w) := by
      simp [idem, inclSummand, projSummand, φ, Module.End.mul_apply]
    have hR : (c • idem m w) f w = algebraMap K Kron c • f w := by
      change algebraMap K Kron c • idem m w f w = algebraMap K Kron c • f w
      simp [idem, inclSummand, projSummand]
    rw [hL, hR]; exact hc (f w)
  · have hL : (idem m u * r * idem m u) f w = 0 := by
      simp [idem, inclSummand, projSummand, h, Module.End.mul_apply]
    have hR : (c • idem m u) f w = 0 := by
      change algebraMap K Kron c • idem m u f w = 0
      simp [idem, inclSummand, projSummand, h]
    rw [hL, hR]

lemma glDimLE_endAlg (m : ℕ) : GlDimLE (EndAlg m) (m + 3) := by
  intro X Y
  exact directed_ext_subsingleton (idem_complete m) (idem_ne_zero m) (idem_dir m) (idem_diag m)
    0 (Nat.zero_le _) X (fun _ hi => absurd hi (Nat.not_lt_zero _)) (m + 4) (by omega) Y


open CategoryTheory OMA.S_mo_355793

/-! ### Part 3: Exact sequence `0 → P(I₀)^{2m+4} → P(I₁)^{2m+3} → P(P_{2m+1})² → ⋯ → P(P₀) → S₀ → 0` -/

/-- Left `EndAlg m`-module `Hom_Kron(X, BigMod m)` with action `r • φ = r.comp φ`. -/
abbrev HomMod (m : ℕ) (X : Type) [AddCommGroup X] [Module Kron X] : Type :=
  X →ₗ[Kron] BigMod m

instance (m : ℕ) (X : Type) [AddCommGroup X] [Module Kron X] :
    Module (EndAlg m) (HomMod m X) where
  smul r φ := r.comp φ
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero r := LinearMap.ext fun _ => map_zero r
  smul_add r φ ψ := LinearMap.ext fun x => map_add r (φ x) (ψ x)
  add_smul _ _ _ := LinearMap.ext fun _ => rfl
  zero_smul _ := LinearMap.ext fun _ => rfl

def homModCastEquiv (m : ℕ) {X Y : KRep} (h : X = Y) :
    HomMod m X.Mod ≃ₗ[EndAlg m] HomMod m Y.Mod where
  toFun φ := φ.comp (repCast h).symm.toLinearMap
  invFun φ := φ.comp (repCast h).toLinearMap
  left_inv φ := LinearMap.ext fun v => by
    change φ ((repCast h).symm (repCast h v)) = φ v
    rw [(repCast h).symm_apply_apply]
  right_inv φ := LinearMap.ext fun v => by
    change φ (repCast h ((repCast h).symm v)) = φ v
    rw [(repCast h).apply_symm_apply]
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

/-- Projective left `EndAlg m`-module `P(u) = R · e_u`. -/
abbrev ProjSub (m : ℕ) (u : Fin (m + 4)) : Submodule (EndAlg m) (EndAlg m) :=
  LinearMap.range (LinearMap.mulRight (EndAlg m) (idem m u))

lemma projSub_proj (m : ℕ) (u : Fin (m + 4)) : Module.Projective (EndAlg m) (ProjSub m u) :=
  Module.Projective.of_split (ProjSub m u).subtype
    { toFun := fun r => ⟨r * idem m u, ⟨r, rfl⟩⟩
      map_add' := fun r s => Subtype.ext (add_mul r s (idem m u))
      map_smul' := fun a r => Subtype.ext (mul_assoc a r (idem m u)) }
    (LinearMap.ext fun ⟨_, ⟨r, rfl⟩⟩ => Subtype.ext (by
      change r * idem m u * idem m u = r * idem m u
      rw [mul_assoc, (idem_complete m).1.1 u]))

def homEquivProjSub (m : ℕ) (u : Fin (m + 4)) :
    HomMod m (objRep m u).Mod ≃ₗ[EndAlg m] ProjSub m u where
  toFun φ := ⟨φ.comp (projSummand m u), ⟨φ.comp (projSummand m u),
    LinearMap.ext fun f => by
      change φ ((idem m u f) u) = φ (f u)
      simp [idem, inclSummand, projSummand]⟩⟩
  invFun r := r.1.comp (inclSummand m u)
  left_inv φ := LinearMap.ext fun v => by
    change φ ((inclSummand m u v) u) = φ v
    simp [inclSummand]
  right_inv r := Subtype.ext (LinearMap.ext fun f => by
    obtain ⟨a, ha⟩ := r.2
    have hre : r.1 = a * idem m u := ha.symm
    change r.1 (inclSummand m u (f u)) = r.1 f
    rw [hre]
    change a (idem m u (inclSummand m u (f u))) = a (idem m u f)
    congr 1; funext w
    by_cases h : w = u
    · subst h; simp [idem, inclSummand, projSummand]
    · simp [idem, inclSummand, projSummand, h])
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)

lemma homMod_proj_proj (m : ℕ) (u : Fin (m + 4)) :
    Module.Projective (EndAlg m) (HomMod m (objRep m u).Mod) := by
  have : Module.Projective (EndAlg m) (ProjSub m u) := projSub_proj m u
  exact Module.Projective.of_equiv (homEquivProjSub m u).symm

lemma projective_prod_end {R M₁ M₂ : Type} [Ring R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [Module.Projective R M₁] [Module.Projective R M₂] :
    Module.Projective R (M₁ × M₂) := by
  refine Module.Projective.of_lifting_property' ?_
  intro A B _ _ _ _ p q hp
  obtain ⟨h1, hh1⟩ := Module.projective_lifting_property p (q.comp (LinearMap.inl R M₁ M₂)) hp
  obtain ⟨h2, hh2⟩ := Module.projective_lifting_property p (q.comp (LinearMap.inr R M₁ M₂)) hp
  refine ⟨h1.coprod h2, LinearMap.ext fun ⟨x, y⟩ => ?_⟩
  change p (h1 x + h2 y) = q (x, y)
  rw [map_add]
  have e1 : p (h1 x) = q (x, 0) := LinearMap.congr_fun hh1 x
  have e2 : p (h2 y) = q (0, y) := LinearMap.congr_fun hh2 y
  rw [e1, e2, ← map_add]; congr 1; exact Prod.ext (add_zero x) (zero_add y)

lemma hom_projSub_gt_zero (m : ℕ) (u v : Fin (m + 4)) (huv : u < v)
    (g : ProjSub m u →ₗ[EndAlg m] ProjSub m v) : g = 0 := by
  let eu : ProjSub m u := ⟨idem m u, ⟨1, one_mul _⟩⟩
  have hgeu : (g eu).1 = 0 := by
    have h1 : idem m u * (g eu).1 = (g eu).1 := by
      have hm : (idem m u) • eu = eu := Subtype.ext ((idem_complete m).1.1 u)
      have := congrArg Subtype.val (map_smul g (idem m u) eu)
      rw [hm] at this; exact this.symm
    have h2 : (g eu).1 * idem m v = (g eu).1 := by
      obtain ⟨a, ha⟩ := (g eu).2
      rw [← ha]
      change a * idem m v * idem m v = a * idem m v
      rw [mul_assoc, (idem_complete m).1.1 v]
    rw [← h2, ← h1]
    exact idem_dir m u v huv (g eu).1
  apply LinearMap.ext; intro ⟨r, ⟨a, ha⟩⟩
  have hr : (⟨r, ⟨a, ha⟩⟩ : ProjSub m u) = a • eu := Subtype.ext (by
    change r = a * idem m u; exact ha.symm)
  apply Subtype.ext
  rw [hr, map_smul]; change a * (g eu).1 = 0; rw [hgeu, mul_zero]

/-! ### `alphaMap`, `betaMap`, and Koszul exactness -/

def alphaMap (d : ℕ) : (PRep d).Mod →ₗ[Kron] (PRep (d + 1)).Mod :=
  polyHom d (d + 1) (by omega) (fun t => if t.1 = 0 then 1 else 0)

def betaMap (d : ℕ) : (PRep d).Mod →ₗ[Kron] (PRep (d + 1)).Mod :=
  polyHom d (d + 1) (by omega) (fun t => if t.1 = 1 then 1 else 0)

lemma alphaMap_v0 (d : ℕ) (p : Fin d → K) (r : Fin (d + 1)) :
    KRep.hom0 (alphaMap d) p r = shiftX d p r := by
  change (∑ s : Fin d, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < (d + 1) - d + 1
    then (if r.1 - s.1 = 0 then (1 : K) else 0) * p s else 0) = if hr : r.1 < d then p ⟨r.1, hr⟩ else 0
  by_cases hr : r.1 < d
  · rw [dif_pos hr, Finset.sum_eq_single ⟨r.1, hr⟩]
    · simp
    · intro s _ hs
      by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < (d + 1) - d + 1
      · rw [dif_pos h, if_neg (by intro he; exact hs (Fin.ext (show s.1 = r.1 by omega))), zero_mul]
      · rw [dif_neg h]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hr]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < (d + 1) - d + 1
    · rw [dif_pos h, if_neg (by omega), zero_mul]
    · rw [dif_neg h]

lemma alphaMap_v1 (d : ℕ) (q : Fin (d + 1) → K) (r : Fin (d + 2)) :
    KRep.hom1 (alphaMap d) q r = shiftX (d + 1) q r := by
  change (∑ s : Fin (d + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < (d + 1) - d + 1
    then (if r.1 - s.1 = 0 then (1 : K) else 0) * q s else 0) = if hr : r.1 < d + 1 then q ⟨r.1, hr⟩ else 0
  by_cases hr : r.1 < d + 1
  · rw [dif_pos hr, Finset.sum_eq_single ⟨r.1, hr⟩]
    · simp
    · intro s _ hs
      by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < (d + 1) - d + 1
      · rw [dif_pos h, if_neg (by intro he; exact hs (Fin.ext (show s.1 = r.1 by omega))), zero_mul]
      · rw [dif_neg h]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hr]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < (d + 1) - d + 1
    · rw [dif_pos h, if_neg (by omega), zero_mul]
    · rw [dif_neg h]

lemma betaMap_v0 (d : ℕ) (p : Fin d → K) (r : Fin (d + 1)) :
    KRep.hom0 (betaMap d) p r = shiftY d p r := by
  change (∑ s : Fin d, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < (d + 1) - d + 1
    then (if r.1 - s.1 = 1 then (1 : K) else 0) * p s else 0) = if hr : 0 < r.1 then p ⟨r.1 - 1, by omega⟩ else 0
  by_cases hr : 0 < r.1
  · rw [dif_pos hr, Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
    · have h : r.1 - 1 ≤ r.1 ∧ r.1 - (r.1 - 1) < (d + 1) - d + 1 := by omega
      rw [dif_pos h, if_pos (show r.1 - (r.1 - 1) = 1 by omega), one_mul]
    · intro s _ hs
      by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < (d + 1) - d + 1
      · rw [dif_pos h, if_neg (by intro he; exact hs (Fin.ext (show s.1 = r.1 - 1 by omega))), zero_mul]
      · rw [dif_neg h]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hr]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < (d + 1) - d + 1
    · rw [dif_pos h, if_neg (by omega), zero_mul]
    · rw [dif_neg h]

lemma betaMap_v1 (d : ℕ) (q : Fin (d + 1) → K) (r : Fin (d + 2)) :
    KRep.hom1 (betaMap d) q r = shiftY (d + 1) q r := by
  change (∑ s : Fin (d + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < (d + 1) - d + 1
    then (if r.1 - s.1 = 1 then (1 : K) else 0) * q s else 0) = if hr : 0 < r.1 then q ⟨r.1 - 1, by omega⟩ else 0
  by_cases hr : 0 < r.1
  · rw [dif_pos hr, Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
    · have h : r.1 - 1 ≤ r.1 ∧ r.1 - (r.1 - 1) < (d + 1) - d + 1 := by omega
      rw [dif_pos h, if_pos (show r.1 - (r.1 - 1) = 1 by omega), one_mul]
    · intro s _ hs
      by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < (d + 1) - d + 1
      · rw [dif_pos h, if_neg (by intro he; exact hs (Fin.ext (show s.1 = r.1 - 1 by omega))), zero_mul]
      · rw [dif_neg h]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hr]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < (d + 1) - d + 1
    · rw [dif_pos h, if_neg (by omega), zero_mul]
    · rw [dif_neg h]

lemma polyHom_add {d b : ℕ} (hdb : d ≤ b) (f1 f2 : Fin (b - d + 1) → K) :
    polyHom d b hdb f1 + polyHom d b hdb f2 = polyHom d b hdb (f1 + f2) := by
  apply KRep.hom_ext
  · apply LinearMap.ext; intro p; funext r
    change (∑ s : Fin d, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1 then f1 ⟨r.1 - s.1, h.2⟩ * p s else 0) +
      (∑ s : Fin d, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1 then f2 ⟨r.1 - s.1, h.2⟩ * p s else 0) =
      ∑ s : Fin d, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1 then (f1 ⟨r.1 - s.1, h.2⟩ + f2 ⟨r.1 - s.1, h.2⟩) * p s else 0
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1
      · rw [dif_pos h, dif_pos h, dif_pos h]; ring
      · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  · apply LinearMap.ext; intro q; funext r
    change (∑ s : Fin (d + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1 then f1 ⟨r.1 - s.1, h.2⟩ * q s else 0) +
      (∑ s : Fin (d + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1 then f2 ⟨r.1 - s.1, h.2⟩ * q s else 0) =
      ∑ s : Fin (d + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1 then (f1 ⟨r.1 - s.1, h.2⟩ + f2 ⟨r.1 - s.1, h.2⟩) * q s else 0
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1
      · rw [dif_pos h, dif_pos h, dif_pos h]; ring
      · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]

lemma polyHom_neg {d b : ℕ} (hdb : d ≤ b) (f : Fin (b - d + 1) → K) :
    -(polyHom d b hdb f) = polyHom d b hdb (-f) := by
  apply KRep.hom_ext
  · apply LinearMap.ext; intro p; funext r
    change -(∑ s : Fin d, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1 then f ⟨r.1 - s.1, h.2⟩ * p s else 0) =
      ∑ s : Fin d, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1 then (-f ⟨r.1 - s.1, h.2⟩) * p s else 0
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1
      · rw [dif_pos h, dif_pos h]; ring
      · rw [dif_neg h, dif_neg h, neg_zero]
  · apply LinearMap.ext; intro q; funext r
    change -(∑ s : Fin (d + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1 then f ⟨r.1 - s.1, h.2⟩ * q s else 0) =
      ∑ s : Fin (d + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1 then (-f ⟨r.1 - s.1, h.2⟩) * q s else 0
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      by_cases h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1
      · rw [dif_pos h, dif_pos h]; ring
      · rw [dif_neg h, dif_neg h, neg_zero]

lemma polyHom_comp_alpha_aux (n b d : ℕ) (hdb : d + 1 ≤ b) (c : Fin (b - (d + 1) + 1) → K)
    (p : Fin n → K) (r : Fin (n + (b - d))) :
    (∑ s : Fin (n + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - (d + 1) + 1
      then c ⟨r.1 - s.1, h.2⟩ * shiftX n p s else 0) =
    ∑ s : Fin n, if _ : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1
      then (if ht : r.1 - s.1 < b - (d + 1) + 1 then c ⟨r.1 - s.1, ht⟩ else 0) * p s else 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : shiftX n p (Fin.last n) = 0 := by simp [shiftX]
  rw [hlast]
  simp only [mul_zero, dite_eq_ite, ite_self, add_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsx : shiftX n p s.castSucc = p s := by simp [shiftX, s.2]
  rw [hsx]
  by_cases h1 : s.1 ≤ r.1 ∧ r.1 - s.1 < b - (d + 1) + 1
  · have h1' : s.castSucc.1 ≤ r.1 ∧ r.1 - s.castSucc.1 < b - (d + 1) + 1 := by
      rw [Fin.val_castSucc]; exact h1
    rw [dif_pos h1', if_pos (by omega), dif_pos h1.2]
    congr 2
  · have h1' : ¬(s.castSucc.1 ≤ r.1 ∧ r.1 - s.castSucc.1 < b - (d + 1) + 1) := by
      rw [Fin.val_castSucc]; exact h1
    rw [dif_neg h1']
    by_cases h2 : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1
    · rw [if_pos h2, dif_neg (by omega), zero_mul]
    · rw [if_neg h2]

lemma polyHom_comp_alpha (d b : ℕ) (hdb : d + 1 ≤ b) (c : Fin (b - (d + 1) + 1) → K) :
    (polyHom (d + 1) b hdb c).comp (alphaMap d) =
      polyHom d b (by omega) (fun t => if ht : t.1 < b - (d + 1) + 1 then c ⟨t.1, ht⟩ else 0) := by
  apply KRep.hom_ext
  · apply LinearMap.ext; intro p; funext r
    have ha : KRep.hom0 (alphaMap d) p = shiftX d p := funext (alphaMap_v0 d p)
    change KRep.hom0 (polyHom (d + 1) b hdb c) (KRep.hom0 (alphaMap d) p) r = _
    rw [ha]
    have haux := polyHom_comp_alpha_aux d b d hdb c p ⟨r.1, by omega⟩
    exact haux
  · apply LinearMap.ext; intro q; funext r
    have ha : KRep.hom1 (alphaMap d) q = shiftX (d + 1) q := funext (alphaMap_v1 d q)
    change KRep.hom1 (polyHom (d + 1) b hdb c) (KRep.hom1 (alphaMap d) q) r = _
    rw [ha]
    have haux := polyHom_comp_alpha_aux (d + 1) b d hdb c q ⟨r.1, by omega⟩
    exact haux

lemma polyHom_comp_beta_aux (n b d : ℕ) (hdb : d + 1 ≤ b) (c : Fin (b - (d + 1) + 1) → K)
    (p : Fin n → K) (r : Fin (n + (b - d))) :
    (∑ s : Fin (n + 1), if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - (d + 1) + 1
      then c ⟨r.1 - s.1, h.2⟩ * shiftY n p s else 0) =
    ∑ s : Fin n, if h : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1
      then (if _ : 0 < r.1 - s.1 then c ⟨r.1 - s.1 - 1, by omega⟩ else 0) * p s else 0 := by
  rw [Fin.sum_univ_succ]
  have h0 : shiftY n p 0 = 0 := by simp [shiftY]
  rw [h0]
  simp only [mul_zero, dite_eq_ite, ite_self, zero_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsy : shiftY n p s.succ = p s := by simp [shiftY]
  rw [hsy]
  by_cases h1 : s.1 + 1 ≤ r.1 ∧ r.1 - (s.1 + 1) < b - (d + 1) + 1
  · have h1' : s.succ.1 ≤ r.1 ∧ r.1 - s.succ.1 < b - (d + 1) + 1 := by
      rw [Fin.val_succ]; exact h1
    rw [dif_pos h1', dif_pos (by omega), if_pos (by omega)]
    congr 2
  · have h1' : ¬(s.succ.1 ≤ r.1 ∧ r.1 - s.succ.1 < b - (d + 1) + 1) := by
      rw [Fin.val_succ]; exact h1
    rw [dif_neg h1']
    by_cases h2 : s.1 ≤ r.1 ∧ r.1 - s.1 < b - d + 1
    · rw [dif_pos h2, if_neg (by omega), zero_mul]
    · rw [dif_neg h2]

lemma polyHom_comp_beta (d b : ℕ) (hdb : d + 1 ≤ b) (c : Fin (b - (d + 1) + 1) → K) :
    (polyHom (d + 1) b hdb c).comp (betaMap d) =
      polyHom d b (by omega) (fun t => if ht : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0) := by
  apply KRep.hom_ext
  · apply LinearMap.ext; intro p; funext r
    have hb : KRep.hom0 (betaMap d) p = shiftY d p := funext (betaMap_v0 d p)
    change KRep.hom0 (polyHom (d + 1) b hdb c) (KRep.hom0 (betaMap d) p) r = _
    rw [hb]
    exact polyHom_comp_beta_aux d b d hdb c p ⟨r.1, by omega⟩
  · apply LinearMap.ext; intro q; funext r
    have hb : KRep.hom1 (betaMap d) q = shiftY (d + 1) q := funext (betaMap_v1 d q)
    change KRep.hom1 (polyHom (d + 1) b hdb c) (KRep.hom1 (betaMap d) q) r = _
    rw [hb]
    exact polyHom_comp_beta_aux (d + 1) b d hdb c q ⟨r.1, by omega⟩

lemma alpha_beta_comm (d : ℕ) : (betaMap (d + 1)).comp (alphaMap d) = (alphaMap (d + 1)).comp (betaMap d) := by
  have hL : (betaMap (d + 1)).comp (alphaMap d) =
      polyHom d (d + 2) (by omega) (fun t =>
        if ht : t.1 < (d + 2) - (d + 1) + 1 then (if t.1 = 1 then (1 : K) else 0) else 0) :=
    polyHom_comp_alpha d (d + 2) (by omega) (fun t => if t.1 = 1 then 1 else 0)
  have hR : (alphaMap (d + 1)).comp (betaMap d) =
      polyHom d (d + 2) (by omega) (fun t =>
        if ht : 0 < t.1 then (if t.1 - 1 = 0 then (1 : K) else 0) else 0) :=
    polyHom_comp_beta d (d + 2) (by omega) (fun t => if t.1 = 0 then 1 else 0)
  rw [hL, hR]
  congr 1; funext t
  by_cases h0 : t.1 = 0 <;> by_cases h1 : t.1 = 1
  · omega
  · simp [h0]
  · simp [h1]
  · simp only [h1, ite_false, dite_eq_ite]
    split_ifs <;> first | rfl | omega

/-! ### Dual shift exactness for `I₀` and `I₁` -/

lemma dual_shift_exact (n : ℕ) :
    (∀ μ : (Fin (n + 2) → K) →ₗ[K] K,
      μ.comp (shiftY (n + 1)) = 0 → μ.comp (shiftX (n + 1)) = 0 → μ = 0) ∧
    (∀ ℓ₁ ℓ₂ : (Fin (n + 1) → K) →ₗ[K] K,
      ℓ₁.comp (shiftX n) + ℓ₂.comp (shiftY n) = 0 →
      ∃ μ : (Fin (n + 2) → K) →ₗ[K] K, μ.comp (shiftY (n + 1)) = ℓ₁ ∧ -(μ.comp (shiftX (n + 1))) = ℓ₂) ∧
    (∀ ν : (Fin n → K) →ₗ[K] K,
      ∃ ℓ₁ ℓ₂ : (Fin (n + 1) → K) →ₗ[K] K, ℓ₁.comp (shiftX n) + ℓ₂.comp (shiftY n) = ν) := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ hY hX
    apply LinearMap.ext; intro v
    rw [eq_sum_stdVec v, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [map_smul]
    have h0 : μ (stdVec r) = 0 := by
      by_cases hr : r.1 < n + 1
      · have := LinearMap.congr_fun hX (stdVec ⟨r.1, hr⟩)
        simpa [shiftX_stdVec] using this
      · have := LinearMap.congr_fun hY (stdVec ⟨r.1 - 1, by omega⟩)
        have heq : (⟨r.1 - 1 + 1, by omega⟩ : Fin (n + 2)) = r := Fin.ext (show r.1 - 1 + 1 = r.1 by omega)
        simpa [shiftY_stdVec, heq] using this
    rw [h0, smul_zero]
  · intro ℓ₁ ℓ₂ h0
    let μ : (Fin (n + 2) → K) →ₗ[K] K :=
      { toFun := fun v => -ℓ₂ (stdVec ⟨0, by omega⟩) * v ⟨0, by omega⟩ +
          ∑ s : Fin (n + 1), ℓ₁ (stdVec s) * v ⟨s.1 + 1, by omega⟩
        map_add' := fun u v => by
          have hs : (∑ s : Fin (n + 1), ℓ₁ (stdVec s) * (u ⟨s.1 + 1, by omega⟩ + v ⟨s.1 + 1, by omega⟩)) =
              (∑ s : Fin (n + 1), ℓ₁ (stdVec s) * u ⟨s.1 + 1, by omega⟩) +
              (∑ s : Fin (n + 1), ℓ₁ (stdVec s) * v ⟨s.1 + 1, by omega⟩) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
          change -ℓ₂ (stdVec ⟨0, by omega⟩) * (u ⟨0, by omega⟩ + v ⟨0, by omega⟩) +
              (∑ s : Fin (n + 1), ℓ₁ (stdVec s) * (u ⟨s.1 + 1, by omega⟩ + v ⟨s.1 + 1, by omega⟩)) = _
          rw [hs]; ring
        map_smul' := fun c v => by
          have hs : (∑ s : Fin (n + 1), ℓ₁ (stdVec s) * (c * v ⟨s.1 + 1, by omega⟩)) =
              c * (∑ s : Fin (n + 1), ℓ₁ (stdVec s) * v ⟨s.1 + 1, by omega⟩) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          change -ℓ₂ (stdVec ⟨0, by omega⟩) * (c * v ⟨0, by omega⟩) +
              (∑ s : Fin (n + 1), ℓ₁ (stdVec s) * (c * v ⟨s.1 + 1, by omega⟩)) =
            c * (-ℓ₂ (stdVec ⟨0, by omega⟩) * v ⟨0, by omega⟩ +
              (∑ s : Fin (n + 1), ℓ₁ (stdVec s) * v ⟨s.1 + 1, by omega⟩))
          rw [hs]; ring }
    refine ⟨μ, ?_, ?_⟩
    · apply LinearMap.ext; intro q
      rw [eq_sum_stdVec q, map_sum, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, map_smul]; congr 1
      change μ (shiftY (n + 1) (stdVec t)) = ℓ₁ (stdVec t)
      rw [shiftY_stdVec]
      change -ℓ₂ (stdVec ⟨0, by omega⟩) * stdVec ⟨t.1 + 1, by omega⟩ ⟨0, by omega⟩ +
        ∑ s : Fin (n + 1), ℓ₁ (stdVec s) * stdVec ⟨t.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩ = ℓ₁ (stdVec t)
      have hz0 : stdVec ⟨t.1 + 1, by omega⟩ (⟨0, by omega⟩ : Fin (n + 2)) = 0 :=
        if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      rw [hz0, mul_zero, zero_add, Finset.sum_eq_single t]
      · simp [stdVec]
      · intro s _ hs
        have hne : (⟨s.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨t.1 + 1, by omega⟩ :=
          fun h => hs (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        simp [stdVec, hne]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    · apply LinearMap.ext; intro q
      rw [eq_sum_stdVec q, map_sum, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, map_smul]; congr 1
      change -μ (shiftX (n + 1) (stdVec t)) = ℓ₂ (stdVec t)
      rw [shiftX_stdVec]
      change -(-ℓ₂ (stdVec ⟨0, by omega⟩) * stdVec ⟨t.1, by omega⟩ ⟨0, by omega⟩ +
        ∑ s : Fin (n + 1), ℓ₁ (stdVec s) * stdVec ⟨t.1, by omega⟩ ⟨s.1 + 1, by omega⟩) = ℓ₂ (stdVec t)
      by_cases ht : t.1 = 0
      · have ht0 : t = ⟨0, by omega⟩ := Fin.ext ht
        rw [ht0]
        have hs0 : (∑ s : Fin (n + 1), ℓ₁ (stdVec s) * stdVec (⟨0, by omega⟩ : Fin (n + 2)) ⟨s.1 + 1, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun s _ => by
            have hne : (⟨s.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨0, by omega⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [stdVec]
        rw [hs0]; simp [stdVec]
      · have hz0 : stdVec ⟨t.1, by omega⟩ (⟨0, by omega⟩ : Fin (n + 2)) = 0 :=
          if_neg (fun h => ht (by have := congrArg Fin.val h; dsimp at this; omega))
        rw [hz0, mul_zero, zero_add, Finset.sum_eq_single ⟨t.1 - 1, by omega⟩]
        · have heq : (⟨t.1 - 1 + 1, by omega⟩ : Fin (n + 2)) = ⟨t.1, by omega⟩ :=
            Fin.ext (show t.1 - 1 + 1 = t.1 by omega)
          rw [heq]; simp only [stdVec, ite_true, mul_one]
          have hrel := LinearMap.congr_fun h0 (stdVec ⟨t.1 - 1, by omega⟩)
          change ℓ₁ (shiftX n (stdVec ⟨t.1 - 1, by omega⟩)) + ℓ₂ (shiftY n (stdVec ⟨t.1 - 1, by omega⟩)) = 0 at hrel
          rw [shiftX_stdVec, shiftY_stdVec] at hrel
          have ht' : (⟨t.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = t := Fin.ext (show t.1 - 1 + 1 = t.1 by omega)
          rw [ht'] at hrel
          linear_combination -hrel
        · intro s _ hs
          have hne : (⟨s.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨t.1, by omega⟩ :=
            fun h => hs (Fin.ext (by
              have hv : s.1 + 1 = t.1 := congrArg Fin.val h
              change s.1 = t.1 - 1; omega))
          simp [stdVec, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  · intro ν
    let ℓ₁ : (Fin (n + 1) → K) →ₗ[K] K :=
      { toFun := fun q => ν (fun s => q ⟨s.1, by omega⟩)
        map_add' := fun _ _ => map_add ν _ _
        map_smul' := fun _ _ => map_smul ν _ _ }
    refine ⟨ℓ₁, 0, LinearMap.ext fun p => ?_⟩
    change ν (fun s => shiftX n p ⟨s.1, by omega⟩) + 0 = ν p
    rw [add_zero]; congr 1; funext s; simp [shiftX, s.2]

/-! ### Exactness of the Koszul sequence on every summand `objRep m u` -/

abbrev KoszulExactOn (d : ℕ) (X : KRep) : Prop :=
  (∀ ψ : (PRep (d + 2)).Mod →ₗ[Kron] X.Mod,
    ψ.comp (betaMap (d + 1)) = 0 → ψ.comp (alphaMap (d + 1)) = 0 → ψ = 0) ∧
  (∀ φ₁ φ₂ : (PRep (d + 1)).Mod →ₗ[Kron] X.Mod,
    φ₁.comp (alphaMap d) + φ₂.comp (betaMap d) = 0 →
    ∃ ψ : (PRep (d + 2)).Mod →ₗ[Kron] X.Mod,
      ψ.comp (betaMap (d + 1)) = φ₁ ∧ -(ψ.comp (alphaMap (d + 1))) = φ₂) ∧
  (∀ g : (PRep d).Mod →ₗ[Kron] X.Mod,
    ∃ φ₁ φ₂ : (PRep (d + 1)).Mod →ₗ[Kron] X.Mod,
      φ₁.comp (alphaMap d) + φ₂.comp (betaMap d) = g)

lemma koszulExactOn_of_eq {d : ℕ} {X Y : KRep} (h : X = Y) (hX : KoszulExactOn d X) :
    KoszulExactOn d Y := by subst h; exact hX

lemma koszulExactOn_P (d b : ℕ) (hb : d + 1 ≤ b ∨ b < d) : KoszulExactOn d (PRep b) := by
  rcases hb with hge | hlt
  · refine ⟨?_, ?_, ?_⟩
    · intro ψ _ hX
      by_cases h2 : d + 2 ≤ b
      · obtain ⟨c, rfl⟩ := hom_P_eq_polyHom h2 ψ
        rw [show (polyHom (d + 2) b h2 c).comp (alphaMap (d + 1)) = _ from polyHom_comp_alpha (d + 1) b h2 c,
            polyHom_eq_zero_iff] at hX
        have hc0 : c = 0 := funext fun t => by
          have := congrFun hX ⟨t.1, by omega⟩
          simpa [t.2] using this
        rw [hc0, (polyHom_eq_zero_iff h2 0).mpr rfl]
      · exact hom_P_gt_eq_zero (by omega) ψ
    · intro φ₁ φ₂ h0
      obtain ⟨c1, rfl⟩ := hom_P_eq_polyHom hge φ₁
      obtain ⟨c2, rfl⟩ := hom_P_eq_polyHom hge φ₂
      rw [show (polyHom (d + 1) b hge c1).comp (alphaMap d) = _ from polyHom_comp_alpha d b hge c1,
          show (polyHom (d + 1) b hge c2).comp (betaMap d) = _ from polyHom_comp_beta d b hge c2,
          polyHom_add] at h0
      have hrel : ∀ t : Fin (b - d + 1),
          (if ht : t.1 < b - (d + 1) + 1 then c1 ⟨t.1, ht⟩ else 0) +
          (if ht : 0 < t.1 then c2 ⟨t.1 - 1, by omega⟩ else 0) = 0 :=
        fun t => congrFun ((polyHom_eq_zero_iff (by omega) _).mp h0) t
      by_cases h2 : d + 2 ≤ b
      · let c : Fin (b - (d + 2) + 1) → K := fun s => c1 ⟨s.1 + 1, by omega⟩
        refine ⟨polyHom (d + 2) b h2 c, ?_, ?_⟩
        · rw [show (polyHom (d + 2) b h2 c).comp (betaMap (d + 1)) = _ from polyHom_comp_beta (d + 1) b h2 c]
          congr 1; funext t
          by_cases ht : 0 < t.1
          · rw [dif_pos ht]; exact congrArg c1 (Fin.ext (show t.1 - 1 + 1 = t.1 by omega))
          · rw [dif_neg ht]
            have hr := hrel ⟨0, by omega⟩
            have ht0 : t = ⟨0, by omega⟩ := Fin.ext (show t.1 = 0 by omega)
            rw [ht0]; simpa using hr.symm
        · rw [show (polyHom (d + 2) b h2 c).comp (alphaMap (d + 1)) = _ from polyHom_comp_alpha (d + 1) b h2 c,
              polyHom_neg]; congr 1; funext t
          by_cases ht : t.1 < b - (d + 2) + 1
          · change -(if ht' : t.1 < b - (d + 1 + 1) + 1 then c ⟨t.1, ht'⟩ else 0) = c2 t
            rw [dif_pos (show t.1 < b - (d + 1 + 1) + 1 by omega)]
            have hr := hrel ⟨t.1 + 1, by omega⟩
            have hlt1 : t.1 + 1 < b - (d + 1) + 1 := by omega
            have hpos : 0 < t.1 + 1 := Nat.succ_pos _
            simp only [hlt1, dite_true, hpos, Nat.add_sub_cancel] at hr
            change -c1 ⟨t.1 + 1, _⟩ = c2 t
            linear_combination -hr
          · change -(if ht' : t.1 < b - (d + 1 + 1) + 1 then c ⟨t.1, ht'⟩ else 0) = c2 t
            rw [dif_neg (show ¬ t.1 < b - (d + 1 + 1) + 1 by omega), neg_zero]
            have hr := hrel ⟨b - d, by omega⟩
            have hnl : ¬ b - d < b - (d + 1) + 1 := by omega
            have hpos : 0 < b - d := by omega
            simp only [hnl, dite_false, zero_add, hpos, dite_true] at hr
            have hteq : t = ⟨b - d - 1, by omega⟩ := Fin.ext (show t.1 = b - d - 1 by omega)
            rw [hteq]; exact hr.symm
      · have hc1 : c1 = 0 := funext fun t => by
          have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by omega)
          rw [ht0]; simpa using hrel ⟨0, by omega⟩
        have hc2 : c2 = 0 := funext fun t => by
          have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by omega)
          rw [ht0]
          have hr := hrel ⟨1, by omega⟩
          simp [show ¬ 1 < b - (d + 1) + 1 by omega] at hr
          exact hr
        exact ⟨0, by rw [LinearMap.zero_comp, hc1, (polyHom_eq_zero_iff hge 0).mpr rfl],
                  by rw [LinearMap.zero_comp, neg_zero, hc2, (polyHom_eq_zero_iff hge 0).mpr rfl]⟩
    · intro g
      obtain ⟨c, rfl⟩ := hom_P_eq_polyHom (by omega : d ≤ b) g
      let c1 : Fin (b - (d + 1) + 1) → K := fun t => c ⟨t.1, by omega⟩
      let c2 : Fin (b - (d + 1) + 1) → K := fun t => if t.1 = b - (d + 1) then c ⟨b - d, by omega⟩ else 0
      refine ⟨polyHom (d + 1) b hge c1, polyHom (d + 1) b hge c2, ?_⟩
      rw [show (polyHom (d + 1) b hge c1).comp (alphaMap d) = _ from polyHom_comp_alpha d b hge c1,
          show (polyHom (d + 1) b hge c2).comp (betaMap d) = _ from polyHom_comp_beta d b hge c2,
          polyHom_add]; congr 1; funext t
      change (if ht : t.1 < b - (d + 1) + 1 then c ⟨t.1, by omega⟩ else 0) +
        (if ht : 0 < t.1 then (if t.1 - 1 = b - (d + 1) then c ⟨b - d, by omega⟩ else 0) else 0) = c t
      by_cases hlt' : t.1 < b - (d + 1) + 1
      · rw [dif_pos hlt']
        have h2 : (if ht : 0 < t.1 then (if t.1 - 1 = b - (d + 1) then c ⟨b - d, by omega⟩ else 0) else 0) = 0 := by
          by_cases hp : 0 < t.1
          · rw [dif_pos hp, if_neg (by omega)]
          · rw [dif_neg hp]
        rw [h2, add_zero]
      · rw [dif_neg hlt', zero_add, dif_pos (by omega), if_pos (by omega)]
        exact congrArg c (Fin.ext (show b - d = t.1 by omega))
  · exact ⟨fun ψ _ _ => hom_P_gt_eq_zero (by omega) ψ,
           fun φ₁ φ₂ _ => ⟨0, by rw [LinearMap.zero_comp, hom_P_gt_eq_zero (by omega) φ₁],
                              by rw [LinearMap.zero_comp, neg_zero, hom_P_gt_eq_zero (by omega) φ₂]⟩,
           fun g => ⟨0, 0, by rw [LinearMap.zero_comp, LinearMap.zero_comp, add_zero, hom_P_gt_eq_zero hlt g]⟩⟩

lemma hom0_comp_krep {X Y Z : KRep} (ψ : Y.Mod →ₗ[Kron] Z.Mod) (φ : X.Mod →ₗ[Kron] Y.Mod) (x : X.V0) :
    KRep.hom0 (ψ.comp φ) x = KRep.hom0 ψ (KRep.hom0 φ x) := by
  change (ψ (φ ⟨x, 0⟩)).v0 = (ψ ⟨(φ ⟨x, 0⟩).v0, 0⟩).v0
  rw [KRep.hom_apply φ ⟨x, 0⟩]; simp [KRep.hom0, KRep.hom1, map_zero]

lemma hom1_comp_krep {X Y Z : KRep} (ψ : Y.Mod →ₗ[Kron] Z.Mod) (φ : X.Mod →ₗ[Kron] Y.Mod) (y : X.V1) :
    KRep.hom1 (ψ.comp φ) y = KRep.hom1 ψ (KRep.hom1 φ y) := by
  change (ψ (φ ⟨0, y⟩)).v1 = (ψ ⟨0, (φ ⟨0, y⟩).v1⟩).v1
  rw [KRep.hom_apply φ ⟨0, y⟩]; simp [KRep.hom0, KRep.hom1, map_zero]

lemma hom0_add_apply {X Y : KRep} (φ ψ : X.Mod →ₗ[Kron] Y.Mod) (x : X.V0) :
    KRep.hom0 (φ + ψ) x = KRep.hom0 φ x + KRep.hom0 ψ x := rfl

lemma hom1_add_apply {X Y : KRep} (φ ψ : X.Mod →ₗ[Kron] Y.Mod) (y : X.V1) :
    KRep.hom1 (φ + ψ) y = KRep.hom1 φ y + KRep.hom1 ψ y := rfl

lemma hom0_sum_apply {X Y : KRep} {ι : Type*} (s : Finset ι) (f : ι → X.Mod →ₗ[Kron] Y.Mod) (x : X.V0) :
    KRep.hom0 (∑ i ∈ s, f i) x = ∑ i ∈ s, KRep.hom0 (f i) x := by
  change ((∑ i ∈ s, f i) ⟨x, 0⟩).v0 = ∑ i ∈ s, (f i ⟨x, 0⟩).v0
  rw [LinearMap.sum_apply]
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

lemma hom1_sum_apply {X Y : KRep} {ι : Type*} (s : Finset ι) (f : ι → X.Mod →ₗ[Kron] Y.Mod) (y : X.V1) :
    KRep.hom1 (∑ i ∈ s, f i) y = ∑ i ∈ s, KRep.hom1 (f i) y := by
  change ((∑ i ∈ s, f i) ⟨0, y⟩).v1 = ∑ i ∈ s, (f i ⟨0, y⟩).v1
  rw [LinearMap.sum_apply]
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

lemma koszulExactOn_I1 (d : ℕ) : KoszulExactOn d I1Rep := by
  obtain ⟨hI1, hI2, hI3⟩ := dual_shift_exact (d + 1)
  refine ⟨?_, ?_, ?_⟩
  · intro ψ hY hX
    rw [hom_I1_eq (PRep (d + 2)) ψ]
    have hμ : KRep.hom1 ψ = 0 := hI1 (KRep.hom1 ψ)
      (LinearMap.ext fun q => by
        have h1 := LinearMap.congr_fun (congrArg KRep.hom1 hY) q
        have hb : KRep.hom1 (betaMap (d + 1)) q = shiftY (d + 2) q := funext (betaMap_v1 (d + 1) q)
        rw [hom1_comp_krep, hb] at h1; exact h1)
      (LinearMap.ext fun q => by
        have h1 := LinearMap.congr_fun (congrArg KRep.hom1 hX) q
        have ha : KRep.hom1 (alphaMap (d + 1)) q = shiftX (d + 2) q := funext (alphaMap_v1 (d + 1) q)
        rw [hom1_comp_krep, ha] at h1; exact h1)
    rw [hμ]; exact KRep.hom_ext (LinearMap.ext fun _ => Prod.ext rfl rfl) (LinearMap.ext fun _ => rfl)
  · intro φ₁ φ₂ hrel
    have h0' : (KRep.hom1 φ₁).comp (shiftX (d + 1)) + (KRep.hom1 φ₂).comp (shiftY (d + 1)) = 0 :=
      LinearMap.ext fun q => by
        have h1 := LinearMap.congr_fun (congrArg KRep.hom1 hrel) q
        rw [hom1_add_apply, hom1_comp_krep, hom1_comp_krep] at h1
        have ha : KRep.hom1 (alphaMap d) q = shiftX (d + 1) q := funext (alphaMap_v1 d q)
        have hb : KRep.hom1 (betaMap d) q = shiftY (d + 1) q := funext (betaMap_v1 d q)
        rwa [ha, hb] at h1
    obtain ⟨μ, hμ1, hμ2⟩ := hI2 (KRep.hom1 φ₁) (KRep.hom1 φ₂) h0'
    refine ⟨homToI1 (PRep (d + 2)) μ, ?_, ?_⟩
    · rw [hom_I1_eq (PRep (d + 1)) φ₁, hom_I1_eq (PRep (d + 1)) ((homToI1 (PRep (d + 2)) μ).comp (betaMap (d + 1)))]
      congr 1; apply LinearMap.ext; intro q
      have hb : KRep.hom1 (betaMap (d + 1)) q = shiftY (d + 2) q := funext (betaMap_v1 (d + 1) q)
      rw [hom1_comp_krep, hb]; exact LinearMap.congr_fun hμ1 q
    · rw [hom_I1_eq (PRep (d + 1)) φ₂, hom_I1_eq (PRep (d + 1)) (-((homToI1 (PRep (d + 2)) μ).comp (alphaMap (d + 1))))]
      congr 1; apply LinearMap.ext; intro q
      have ha : KRep.hom1 (alphaMap (d + 1)) q = shiftX (d + 2) q := funext (alphaMap_v1 (d + 1) q)
      change -KRep.hom1 ((homToI1 (PRep (d + 2)) μ).comp (alphaMap (d + 1))) q = KRep.hom1 φ₂ q
      rw [hom1_comp_krep, ha]; exact LinearMap.congr_fun hμ2 q
  · intro g
    obtain ⟨ℓ₁, ℓ₂, hℓ⟩ := hI3 (KRep.hom1 g)
    refine ⟨homToI1 (PRep (d + 1)) ℓ₁, homToI1 (PRep (d + 1)) ℓ₂, ?_⟩
    rw [hom_I1_eq (PRep d) g,
        hom_I1_eq (PRep d) ((homToI1 (PRep (d + 1)) ℓ₁).comp (alphaMap d) + (homToI1 (PRep (d + 1)) ℓ₂).comp (betaMap d))]
    congr 1; apply LinearMap.ext; intro q
    have ha : KRep.hom1 (alphaMap d) q = shiftX (d + 1) q := funext (alphaMap_v1 d q)
    have hb : KRep.hom1 (betaMap d) q = shiftY (d + 1) q := funext (betaMap_v1 d q)
    rw [hom1_add_apply, hom1_comp_krep, hom1_comp_krep, ha, hb]; exact LinearMap.congr_fun hℓ q

lemma koszulExactOn_I0 (d : ℕ) : KoszulExactOn d I0Rep := by
  obtain ⟨hI1, hI2, hI3⟩ := dual_shift_exact d
  refine ⟨?_, ?_, ?_⟩
  · intro ψ hY hX
    rw [hom_I0_eq (PRep (d + 2)) ψ]
    have hμ : KRep.hom0 ψ = 0 := hI1 (KRep.hom0 ψ)
      (LinearMap.ext fun p => by
        have h1 := LinearMap.congr_fun (congrArg KRep.hom0 hY) p
        have hb : KRep.hom0 (betaMap (d + 1)) p = shiftY (d + 1) p := funext (betaMap_v0 (d + 1) p)
        rw [hom0_comp_krep, hb] at h1; exact h1)
      (LinearMap.ext fun p => by
        have h1 := LinearMap.congr_fun (congrArg KRep.hom0 hX) p
        have ha : KRep.hom0 (alphaMap (d + 1)) p = shiftX (d + 1) p := funext (alphaMap_v0 (d + 1) p)
        rw [hom0_comp_krep, ha] at h1; exact h1)
    rw [hμ]; exact KRep.hom_ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => PUnit.ext _ _)
  · intro φ₁ φ₂ hrel
    have h0' : (KRep.hom0 φ₁).comp (shiftX d) + (KRep.hom0 φ₂).comp (shiftY d) = 0 :=
      LinearMap.ext fun p => by
        have h1 := LinearMap.congr_fun (congrArg KRep.hom0 hrel) p
        rw [hom0_add_apply, hom0_comp_krep, hom0_comp_krep] at h1
        have ha : KRep.hom0 (alphaMap d) p = shiftX d p := funext (alphaMap_v0 d p)
        have hb : KRep.hom0 (betaMap d) p = shiftY d p := funext (betaMap_v0 d p)
        rwa [ha, hb] at h1
    obtain ⟨μ, hμ1, hμ2⟩ := hI2 (KRep.hom0 φ₁) (KRep.hom0 φ₂) h0'
    refine ⟨homToI0 (PRep (d + 2)) μ, ?_, ?_⟩
    · rw [hom_I0_eq (PRep (d + 1)) φ₁, hom_I0_eq (PRep (d + 1)) ((homToI0 (PRep (d + 2)) μ).comp (betaMap (d + 1)))]
      congr 1; apply LinearMap.ext; intro p
      have hb : KRep.hom0 (betaMap (d + 1)) p = shiftY (d + 1) p := funext (betaMap_v0 (d + 1) p)
      rw [hom0_comp_krep, hb]; exact LinearMap.congr_fun hμ1 p
    · rw [hom_I0_eq (PRep (d + 1)) φ₂, hom_I0_eq (PRep (d + 1)) (-((homToI0 (PRep (d + 2)) μ).comp (alphaMap (d + 1))))]
      congr 1; apply LinearMap.ext; intro p
      have ha : KRep.hom0 (alphaMap (d + 1)) p = shiftX (d + 1) p := funext (alphaMap_v0 (d + 1) p)
      change -KRep.hom0 ((homToI0 (PRep (d + 2)) μ).comp (alphaMap (d + 1))) p = KRep.hom0 φ₂ p
      rw [hom0_comp_krep, ha]; exact LinearMap.congr_fun hμ2 p
  · intro g
    obtain ⟨ℓ₁, ℓ₂, hℓ⟩ := hI3 (KRep.hom0 g)
    refine ⟨homToI0 (PRep (d + 1)) ℓ₁, homToI0 (PRep (d + 1)) ℓ₂, ?_⟩
    rw [hom_I0_eq (PRep d) g,
        hom_I0_eq (PRep d) ((homToI0 (PRep (d + 1)) ℓ₁).comp (alphaMap d) + (homToI0 (PRep (d + 1)) ℓ₂).comp (betaMap d))]
    congr 1; apply LinearMap.ext; intro p
    have ha : KRep.hom0 (alphaMap d) p = shiftX d p := funext (alphaMap_v0 d p)
    have hb : KRep.hom0 (betaMap d) p = shiftY d p := funext (betaMap_v0 d p)
    rw [hom0_add_apply, hom0_comp_krep, hom0_comp_krep, ha, hb]; exact LinearMap.congr_fun hℓ p

/-! ### Terminal exact sequence `0 → Hom(I₀, M)^{2m+4} → Hom(I₁, M)^{2m+3} → Hom(P_{2m+2}, M) → 0` -/

def evalCoord {n : ℕ} (r : Fin n) : (Fin n → K) →ₗ[K] K where
  toFun v := v r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pairF : I1Rep.Mod →ₗ[Kron] I0Rep.Mod := homToI0 I1Rep (LinearMap.fst K K K)
def pairG : I1Rep.Mod →ₗ[Kron] I0Rep.Mod := homToI0 I1Rep (LinearMap.snd K K K)

def iotaR (d : ℕ) (r : Fin (d + 1)) : (PRep d).Mod →ₗ[Kron] I1Rep.Mod :=
  homToI1 (PRep d) (evalCoord r)

abbrev TermExactOn (d : ℕ) (X : KRep) : Prop :=
  (∀ w : Fin (d + 2) → (I0Rep.Mod →ₗ[Kron] X.Mod),
    (∀ r : Fin (d + 1), (w ⟨r.1 + 1, by omega⟩).comp pairF - (w ⟨r.1, by omega⟩).comp pairG = 0) →
    w = 0) ∧
  (∀ ψ : Fin (d + 1) → (I1Rep.Mod →ₗ[Kron] X.Mod),
    (∑ r : Fin (d + 1), (ψ r).comp (iotaR d r) = 0) →
    ∃ w : Fin (d + 2) → (I0Rep.Mod →ₗ[Kron] X.Mod),
      ∀ r : Fin (d + 1), (w ⟨r.1 + 1, by omega⟩).comp pairF - (w ⟨r.1, by omega⟩).comp pairG = ψ r) ∧
  (∀ g : (PRep d).Mod →ₗ[Kron] X.Mod,
    ∃ ψ : Fin (d + 1) → (I1Rep.Mod →ₗ[Kron] X.Mod),
      ∑ r : Fin (d + 1), (ψ r).comp (iotaR d r) = g)

lemma termExactOn_of_eq {d : ℕ} {X Y : KRep} (h : X = Y) (hX : TermExactOn d X) :
    TermExactOn d Y := by subst h; exact hX

lemma termExactOn_P {d b : ℕ} (hbd : b < d) : TermExactOn d (PRep b) :=
  ⟨fun w _ => funext fun t => hom_I0_P_zero b (w t),
   fun ψ _ => ⟨0, fun r => by simp [hom_I1_P_zero b (ψ r)]⟩,
   fun g => ⟨0, by simp [hom_P_gt_eq_zero hbd g]⟩⟩

lemma termExactOn_I1 (d : ℕ) : TermExactOn d I1Rep := by
  refine ⟨fun w _ => funext fun t => hom_I0_I1_zero (w t), ?_, ?_⟩
  · intro ψ hψ
    refine ⟨0, fun r => ?_⟩
    have hr : KRep.hom1 (ψ r) 1 = 0 := by
      have h1 := LinearMap.congr_fun (congrArg KRep.hom1 hψ) (stdVec r)
      rw [hom1_sum_apply] at h1
      rw [show KRep.hom1 (0 : (PRep d).Mod →ₗ[Kron] I1Rep.Mod) (stdVec r) = 0 from rfl] at h1
      have h1' : (∑ t : Fin (d + 1), KRep.hom1 (ψ t) (stdVec r t)) = 0 := by
        convert h1 using 2 with t _
        rw [hom1_comp_krep]; rfl
      rw [Finset.sum_eq_single r] at h1'
      · simpa [stdVec] using h1'
      · intro t _ ht; simp [stdVec, ht]
      · intro h; exact absurd (Finset.mem_univ r) h
    symm
    rw [hom_I1_eq I1Rep (ψ r)]
    have h1z : KRep.hom1 (ψ r) = 0 := LinearMap.ext fun y => by
      have hy : y = y • (1 : K) := (mul_one y).symm
      change KRep.hom1 (ψ r) y = 0; conv_lhs => rw [hy]
      rw [map_smul, hr, smul_zero]
    rw [h1z]
    exact KRep.hom_ext (LinearMap.ext fun _ => Prod.ext rfl rfl) (LinearMap.ext fun _ => rfl)
  · intro g
    let ψ : Fin (d + 1) → (I1Rep.Mod →ₗ[Kron] I1Rep.Mod) := fun r =>
      homToI1 I1Rep ((KRep.hom1 g (stdVec r)) • LinearMap.id)
    refine ⟨ψ, ?_⟩
    rw [hom_I1_eq (PRep d) g, hom_I1_eq (PRep d) (∑ r, (ψ r).comp (iotaR d r))]
    congr 1; apply LinearMap.ext; intro q
    rw [eq_sum_stdVec q, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, map_smul]; congr 1
    rw [hom1_sum_apply]
    change ∑ r : Fin (d + 1), KRep.hom1 ((ψ r).comp (iotaR d r)) (stdVec t) = KRep.hom1 g (stdVec t)
    have hrewrite : (∑ r : Fin (d + 1), KRep.hom1 ((ψ r).comp (iotaR d r)) (stdVec t)) =
        ∑ r : Fin (d + 1), KRep.hom1 g (stdVec r) * stdVec t r :=
      Finset.sum_congr rfl fun r _ => by rw [hom1_comp_krep]; rfl
    rw [hrewrite, Finset.sum_eq_single t]
    · simp [stdVec]
    · intro r _ hr; simp [stdVec, hr]
    · intro h; exact absurd (Finset.mem_univ t) h

lemma termExactOn_I0 (d : ℕ) : TermExactOn d I0Rep := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    funext t
    rw [hom_I0_eq I0Rep (w t)]
    suffices hc : KRep.hom0 (w t) 1 = 0 by
      have h0z : KRep.hom0 (w t) = 0 := LinearMap.ext fun x => by
        have hx : x = x • (1 : K) := (mul_one x).symm
        change KRep.hom0 (w t) x = 0; conv_lhs => rw [hx]; rw [map_smul, hc, smul_zero]
      rw [h0z]; exact KRep.hom_ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => PUnit.ext _ _)
    by_cases ht : t.1 = 0
    · have h0' := LinearMap.congr_fun (congrArg KRep.hom0 (hw ⟨0, by omega⟩)) (0, 1)
      change KRep.hom0 (w ⟨1, by omega⟩) 0 - KRep.hom0 (w ⟨0, by omega⟩) 1 = 0 at h0'
      rw [map_zero, zero_sub, neg_eq_zero] at h0'
      have he : t = ⟨0, by omega⟩ := Fin.ext ht
      rw [he]; exact h0'
    · have h0' := LinearMap.congr_fun (congrArg KRep.hom0 (hw ⟨t.1 - 1, by omega⟩)) (1, 0)
      change KRep.hom0 (w ⟨t.1 - 1 + 1, by omega⟩) 1 - KRep.hom0 (w ⟨t.1 - 1, by omega⟩) 0 = 0 at h0'
      rw [map_zero, sub_zero] at h0'
      have he : (⟨t.1 - 1 + 1, by omega⟩ : Fin (d + 2)) = t := Fin.ext (show t.1 - 1 + 1 = t.1 by omega)
      rwa [he] at h0'
  · intro ψ hψ
    let p_c (r : Fin (d + 1)) : K := KRep.hom0 (ψ r) (1, 0)
    let q_c (r : Fin (d + 1)) : K := KRep.hom0 (ψ r) (0, 1)
    have hrel : ∀ s : Fin d, p_c ⟨s.1, by omega⟩ + q_c ⟨s.1 + 1, by omega⟩ = 0 := fun s => by
      have h1 := LinearMap.congr_fun (congrArg KRep.hom0 hψ) (stdVec s)
      rw [hom0_sum_apply] at h1
      rw [show KRep.hom0 (0 : (PRep d).Mod →ₗ[Kron] I0Rep.Mod) (stdVec s) = 0 from rfl] at h1
      have h1' : (∑ r : Fin (d + 1), KRep.hom0 (ψ r) (shiftX d (stdVec s) r, shiftY d (stdVec s) r)) = 0 := by
        convert h1 using 2 with r _
        rw [hom0_comp_krep]; rfl
      rw [shiftX_stdVec, shiftY_stdVec] at h1'
      have hsum : (∑ r : Fin (d + 1), KRep.hom0 (ψ r) (stdVec ⟨s.1, by omega⟩ r, stdVec ⟨s.1 + 1, by omega⟩ r)) =
          p_c ⟨s.1, by omega⟩ + q_c ⟨s.1 + 1, by omega⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s.1, by omega⟩ : Fin (d + 1)))]
        have hne : (⟨s.1 + 1, by omega⟩ : Fin (d + 1)) ∈ Finset.univ.erase ⟨s.1, by omega⟩ :=
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hne]
        have hrest : ∑ r ∈ (Finset.univ.erase ⟨s.1, by omega⟩).erase ⟨s.1 + 1, by omega⟩,
            KRep.hom0 (ψ r) (stdVec ⟨s.1, by omega⟩ r, stdVec ⟨s.1 + 1, by omega⟩ r) = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have h1' : r ≠ ⟨s.1 + 1, by omega⟩ := (Finset.mem_erase.mp hr).1
            have h2' : r ≠ ⟨s.1, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp only [stdVec, h1', h2', ite_false]
            exact map_zero (KRep.hom0 (ψ r))
        rw [hrest, add_zero]
        have hne1 : (⟨s.1, by omega⟩ : Fin (d + 1)) ≠ ⟨s.1 + 1, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [stdVec, hne1, hne1.symm, p_c, q_c]
      exact hsum.symm.trans h1'
    let wc (t : Fin (d + 2)) : K :=
      if t.1 = 0 then -q_c ⟨0, by omega⟩ else p_c ⟨t.1 - 1, by omega⟩
    refine ⟨fun t => homToI0 I0Rep (wc t • LinearMap.id), fun r => ?_⟩
    apply KRep.hom_ext
    · apply LinearMap.ext; intro ⟨a, b⟩
      have h1' : wc ⟨r.1 + 1, by omega⟩ = p_c r := by simp [wc]
      have h2' : -wc ⟨r.1, by omega⟩ = q_c r := by
        by_cases hr0 : r.1 = 0
        · have he : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [he]; simp [wc]
        · simp only [wc, hr0, ite_false]
          have := hrel ⟨r.1 - 1, by omega⟩
          have he : (⟨r.1 - 1 + 1, by omega⟩ : Fin (d + 1)) = r := Fin.ext (show r.1 - 1 + 1 = r.1 by omega)
          rw [he] at this; linear_combination -this
      change wc ⟨r.1 + 1, by omega⟩ * a - wc ⟨r.1, by omega⟩ * b = KRep.hom0 (ψ r) (a, b)
      have hab : (a, b) = a • ((1 : K), (0 : K)) + b • ((0 : K), (1 : K)) := Prod.ext (by simp) (by simp)
      conv_rhs => rw [hab, map_add, map_smul, map_smul]
      change _ = a * p_c r + b * q_c r
      rw [h1', ← h2']; ring
    · exact LinearMap.ext fun _ => PUnit.ext _ _
  · intro g
    let ψ : Fin (d + 1) → (I1Rep.Mod →ₗ[Kron] I0Rep.Mod) := fun r =>
      if hr : r.1 < d then homToI0 I1Rep ((KRep.hom0 g (stdVec ⟨r.1, hr⟩)) • LinearMap.fst K K K)
      else 0
    refine ⟨ψ, ?_⟩
    rw [hom_I0_eq (PRep d) g, hom_I0_eq (PRep d) (∑ r, (ψ r).comp (iotaR d r))]
    congr 1; apply LinearMap.ext; intro p
    rw [eq_sum_stdVec p, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, map_smul]; congr 1
    rw [hom0_sum_apply]
    change ∑ r : Fin (d + 1), KRep.hom0 ((ψ r).comp (iotaR d r)) (stdVec s) = KRep.hom0 g (stdVec s)
    have hrewrite : (∑ r : Fin (d + 1), KRep.hom0 ((ψ r).comp (iotaR d r)) (stdVec s)) =
        ∑ r : Fin (d + 1), KRep.hom0 (ψ r) (shiftX d (stdVec s) r, shiftY d (stdVec s) r) :=
      Finset.sum_congr rfl fun r _ => by rw [hom0_comp_krep]; rfl
    rw [hrewrite, Finset.sum_eq_single ⟨s.1, by omega⟩]
    · simp only [ψ, s.2, dite_true, shiftX_stdVec, stdVec, ite_true, KRep.hom0, homToI0, KRep.mkHom,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul, mul_one]
    · intro r _ hr
      by_cases hlt : r.1 < d
      · have hne : (⟨s.1, by omega⟩ : Fin (d + 1)) ≠ r := hr.symm
        simp only [ψ, hlt, dite_true, shiftX_stdVec, stdVec, hne.symm, ite_false, KRep.hom0, homToI0, KRep.mkHom,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul, mul_zero]
      · simp [ψ, hlt]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h

lemma termExactOn_objRep (m : ℕ) (u : Fin (m + 4)) : TermExactOn (2 * m + 2) (objRep m u) := by
  by_cases h0 : u.1 = 0
  · exact termExactOn_of_eq (objRep_eq_P0 h0).symm (termExactOn_P (by omega))
  · by_cases h1 : u.1 ≤ m + 1
    · exact termExactOn_of_eq (objRep_eq_Podd h0 h1).symm (termExactOn_P (by omega))
    · by_cases h2 : u.1 = m + 2
      · exact termExactOn_of_eq (objRep_eq_I1 h2).symm (termExactOn_I1 _)
      · exact termExactOn_of_eq (objRep_eq_I0 (by omega)).symm (termExactOn_I0 _)

lemma pair_iota_cancel (m d : ℕ) (w : Fin (d + 2) → (I0Rep.Mod →ₗ[Kron] BigMod m)) :
    ∑ r : Fin (d + 1), ((w ⟨r.1 + 1, by omega⟩).comp pairF - (w ⟨r.1, by omega⟩).comp pairG).comp (iotaR d r) = 0 := by
  apply LinearMap.ext; intro v
  rw [LinearMap.sum_apply]
  change (∑ r : Fin (d + 1),
    (w ⟨r.1 + 1, by omega⟩ ⟨shiftX d v.v0 r, PUnit.unit⟩ -
     w ⟨r.1, by omega⟩ ⟨shiftY d v.v0 r, PUnit.unit⟩)) = 0
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ r : Fin (d + 1), w ⟨r.1 + 1, by omega⟩ ⟨shiftX d v.v0 r, PUnit.unit⟩) =
      ∑ s : Fin d, w ⟨s.1 + 1, by omega⟩ ⟨v.v0 s, PUnit.unit⟩ := by
    rw [Fin.sum_univ_castSucc]
    have hlast : shiftX d v.v0 (Fin.last d) = 0 := by simp [shiftX]
    rw [hlast]
    have hz : w ⟨(Fin.last d).1 + 1, by omega⟩ ⟨0, PUnit.unit⟩ = 0 := map_zero _
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun s _ => by
      have hsx : shiftX d v.v0 s.castSucc = v.v0 s := by simp [shiftX, s.2]
      rw [hsx]; rfl
  have h2 : (∑ r : Fin (d + 1), w ⟨r.1, by omega⟩ ⟨shiftY d v.v0 r, PUnit.unit⟩) =
      ∑ s : Fin d, w ⟨s.1 + 1, by omega⟩ ⟨v.v0 s, PUnit.unit⟩ := by
    rw [Fin.sum_univ_succ]
    have hfirst : shiftY d v.v0 0 = 0 := by simp [shiftY]
    rw [hfirst]
    have hz : w ⟨(0 : Fin (d + 1)).1, by omega⟩ ⟨0, PUnit.unit⟩ = 0 := map_zero _
    rw [hz, zero_add]
    exact Finset.sum_congr rfl fun s _ => by
      have hsy : shiftY d v.v0 s.succ = v.v0 s := by simp [shiftY]
      rw [hsy]; rfl
  rw [h1, h2, sub_self]

/-! ### Part 4: Nonvanishing of `Ext^{m+3}(S₀, P(I₀))` and `OMA.disproof` -/

lemma not_ext_shift_proj {R : Type} [Ring R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    [Projective S.X₂] {n : ℕ} (Y : ModuleCat.{0} R)
    (h1 : ¬ Subsingleton (Abelian.Ext.{0} S.X₁ Y (n + 1))) :
    ¬ Subsingleton (Abelian.Ext.{0} S.X₃ Y (n + 2)) :=
  fun h3 => h1 (ext_subsingleton_shift_proj_inv hS Y h3)

lemma not_ext1_term (m : ℕ) :
    ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of (EndAlg m) (HomMod m (PRep (2 * m + 2)).Mod))
        (ModuleCat.of (EndAlg m) (ProjSub m ⟨m + 3, by omega⟩)) 1) := by
  intro hsub
  let d := 2 * m + 2
  let uI0 : Fin (m + 4) := ⟨m + 3, by omega⟩
  let uI1 : Fin (m + 4) := ⟨m + 2, by omega⟩
  have hrI0 : objRep m uI0 = I0Rep := objRep_eq_I0 rfl
  have hrI1 : objRep m uI1 = I1Rep := objRep_eq_I1 rfl
  let X1 := Fin (d + 2) → HomMod m I0Rep.Mod
  let X2 := Fin (d + 1) → HomMod m I1Rep.Mod
  let X3 := HomMod m (PRep d).Mod
  let f : X1 →ₗ[EndAlg m] X2 :=
    { toFun := fun w r => (w ⟨r.1 + 1, by omega⟩).comp pairF - (w ⟨r.1, by omega⟩).comp pairG
      map_add' := fun w1 w2 => funext fun r => LinearMap.ext fun v => by
        change ((w1 ⟨r.1 + 1, by omega⟩ + w2 ⟨r.1 + 1, by omega⟩) (pairF v)) -
          ((w1 ⟨r.1, by omega⟩ + w2 ⟨r.1, by omega⟩) (pairG v)) =
          (w1 ⟨r.1 + 1, by omega⟩ (pairF v) - w1 ⟨r.1, by omega⟩ (pairG v)) +
          (w2 ⟨r.1 + 1, by omega⟩ (pairF v) - w2 ⟨r.1, by omega⟩ (pairG v))
        change (w1 _ (pairF v) + w2 _ (pairF v)) - (w1 _ (pairG v) + w2 _ (pairG v)) = _
        abel
      map_smul' := fun a w => funext fun r => LinearMap.ext fun v => by
        change a (w _ (pairF v)) - a (w _ (pairG v)) = a (w _ (pairF v) - w _ (pairG v))
        exact (map_sub a _ _).symm }
  let g : X2 →ₗ[EndAlg m] X3 :=
    { toFun := fun ψ => ∑ r : Fin (d + 1), (ψ r).comp (iotaR d r)
      map_add' := fun ψ1 ψ2 => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun a ψ => LinearMap.ext fun v => by
        change (∑ r : Fin (d + 1), (ψ r).comp (iotaR d r)) v |> fun _ => _ = _
        have hL : ((∑ r : Fin (d + 1), (a • ψ r).comp (iotaR d r)) v) =
            ∑ r : Fin (d + 1), a (ψ r (iotaR d r v)) := by rw [LinearMap.sum_apply]; rfl
        have hR : a ((∑ r : Fin (d + 1), (ψ r).comp (iotaR d r)) v) =
            ∑ r : Fin (d + 1), a (ψ r (iotaR d r v)) := by rw [LinearMap.sum_apply, map_sum]; rfl
        exact hL.trans hR.symm }
  have hf_inj : Function.Injective f := fun w1 w2 hw => by
    have hz : f (w1 - w2) = 0 := by rw [map_sub, hw, sub_self]
    suffices h : w1 - w2 = 0 from sub_eq_zero.mp h
    funext t; apply LinearMap.ext; intro v; funext u
    have hu : (fun s => (projSummand m u).comp ((w1 - w2) s)) = 0 :=
      (termExactOn_objRep m u).1 _ (fun r => by
        have := congrFun hz r
        apply LinearMap.ext; intro x
        exact congrFun (LinearMap.congr_fun this x) u)
    exact LinearMap.congr_fun (congrFun hu t) v
  have hg_surj : Function.Surjective g := fun φ => by
    have hcomp : ∀ u : Fin (m + 4), ∃ ψu : Fin (d + 1) → (I1Rep.Mod →ₗ[Kron] (objRep m u).Mod),
        ∑ r : Fin (d + 1), (ψu r).comp (iotaR d r) = (projSummand m u).comp φ :=
      fun u => (termExactOn_objRep m u).2.2 _
    choose ψu hψu using hcomp
    refine ⟨fun r => ∑ u : Fin (m + 4), (inclSummand m u).comp (ψu u r), ?_⟩
    apply LinearMap.ext; intro v; funext u
    rw [show g _ v = ∑ r : Fin (d + 1), ∑ t : Fin (m + 4), inclSummand m t (ψu t r (iotaR d r v)) from by
      change (∑ r : Fin (d + 1), ((∑ t : Fin (m + 4), (inclSummand m t).comp (ψu t r)).comp (iotaR d r))) v = _
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [LinearMap.comp_apply, LinearMap.sum_apply]; rfl]
    rw [Finset.sum_apply]
    simp_rw [Finset.sum_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single u]
    · have h1 := LinearMap.congr_fun (hψu u) v
      rw [LinearMap.sum_apply] at h1
      simpa [inclSummand, projSummand] using h1
    · intro t _ ht; exact Finset.sum_eq_zero fun _ _ => by simp [inclSummand, ht.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have hex : Function.Exact f g := fun ψ => by
    constructor
    · intro hψ
      have hcomp : ∀ u : Fin (m + 4), ∃ wu : Fin (d + 2) → (I0Rep.Mod →ₗ[Kron] (objRep m u).Mod),
          ∀ r : Fin (d + 1), (wu ⟨r.1 + 1, by omega⟩).comp pairF - (wu ⟨r.1, by omega⟩).comp pairG =
            (projSummand m u).comp (ψ r) := fun u =>
        (termExactOn_objRep m u).2.1 _ (LinearMap.ext fun v => by
          have h1 := congrFun (LinearMap.congr_fun hψ v) u
          change (∑ r : Fin (d + 1), (ψ r).comp (iotaR d r)) v u = 0 at h1
          rw [LinearMap.sum_apply, Finset.sum_apply] at h1
          rw [LinearMap.sum_apply]
          exact h1)
      choose wu hwu using hcomp
      refine ⟨fun t => ∑ u : Fin (m + 4), (inclSummand m u).comp (wu u t), ?_⟩
      funext r; apply LinearMap.ext; intro v; funext u
      change ((∑ t : Fin (m + 4), (inclSummand m t).comp (wu t ⟨r.1 + 1, by omega⟩)) (pairF v) -
              (∑ t : Fin (m + 4), (inclSummand m t).comp (wu t ⟨r.1, by omega⟩)) (pairG v)) u = ψ r v u
      rw [LinearMap.sum_apply, LinearMap.sum_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply,
          Finset.sum_eq_single u, Finset.sum_eq_single u]
      · have h1 := LinearMap.congr_fun (hwu u r) v
        simpa [inclSummand, projSummand] using h1
      · intro t _ ht; simp [inclSummand, ht.symm]
      · intro hu; exact absurd (Finset.mem_univ u) hu
      · intro t _ ht; simp [inclSummand, ht.symm]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    · rintro ⟨w, rfl⟩
      exact pair_iota_cancel m d w
  let S : ShortComplex (ModuleCat.{0} (EndAlg m)) :=
    ShortComplex.mk
      (show ModuleCat.of (EndAlg m) X1 ⟶ ModuleCat.of (EndAlg m) X2 from ModuleCat.ofHom f)
      (show ModuleCat.of (EndAlg m) X2 ⟶ ModuleCat.of (EndAlg m) X3 from ModuleCat.ofHom g)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro w; exact show g (f w) = 0 from hex.apply_apply_eq_zero w)
  have hS : S.ShortExact := moduleCat_shortExact_of (X := X1) (Y := X2) (Z := X3) f g hf_inj hg_surj hex
  let Y := ModuleCat.of (EndAlg m) (ProjSub m uI0)
  let e0 : HomMod m I0Rep.Mod ≃ₗ[EndAlg m] ProjSub m uI0 :=
    (homModCastEquiv m hrI0.symm).trans (homEquivProjSub m uI0)
  let e1 : HomMod m I1Rep.Mod ≃ₗ[EndAlg m] ProjSub m uI1 :=
    (homModCastEquiv m hrI1.symm).trans (homEquivProjSub m uI1)
  let p0 : X1 →ₗ[EndAlg m] ProjSub m uI0 := e0.toLinearMap.comp (LinearMap.proj (⟨0, by omega⟩ : Fin (d + 2)))
  have h0 : hS.extClass.comp (Abelian.Ext.mk₀ (show S.X₁ ⟶ Y from ModuleCat.ofHom p0)) (add_zero 1) = 0 :=
    @Subsingleton.elim _ hsub _ _
  obtain ⟨x2, hx2⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y
    (Abelian.Ext.mk₀ (show S.X₁ ⟶ Y from ModuleCat.ofHom p0)) (by omega) h0
  have hx2_zero : Abelian.Ext.homEquiv₀ x2 = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ
    have hψ : ψ = ∑ r : Fin (d + 1), LinearMap.single (EndAlg m) (fun _ : Fin (d + 1) => HomMod m I1Rep.Mod) r (ψ r) :=
      funext fun s => by
        rw [Finset.sum_apply, Finset.sum_eq_single s]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr.symm]
        · intro h; exact absurd (Finset.mem_univ s) h
    change (Abelian.Ext.homEquiv₀ x2).hom ψ = 0
    rw [hψ, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    let hcomp : ProjSub m uI1 →ₗ[EndAlg m] ProjSub m uI0 :=
      (Abelian.Ext.homEquiv₀ x2).hom.comp
        ((LinearMap.single (EndAlg m) (fun _ : Fin (d + 1) => HomMod m I1Rep.Mod) r).comp e1.symm.toLinearMap)
    have hz : hcomp = 0 := hom_projSub_gt_zero m uI1 uI0 (by change m + 2 < m + 3; omega) hcomp
    have hval := LinearMap.congr_fun hz (e1 (ψ r))
    simpa [hcomp] using hval
  have hx2z : x2 = 0 := by rw [← Abelian.Ext.mk₀_homEquiv₀_apply x2, hx2_zero]; simp
  rw [hx2z] at hx2
  simp only [Abelian.Ext.comp_zero] at hx2
  have hp0_zero : (show S.X₁ ⟶ Y from ModuleCat.ofHom p0) = 0 := by
    apply Abelian.Ext.homEquiv₀.symm.injective
    change Abelian.Ext.mk₀ (show S.X₁ ⟶ Y from ModuleCat.ofHom p0) = Abelian.Ext.mk₀ 0
    simpa using hx2.symm
  let w0 : X1 := fun t => if t.1 = 0 then e0.symm ⟨idem m uI0, ⟨1, one_mul _⟩⟩ else 0
  have hval := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hp0_zero) w0
  change p0 w0 = 0 at hval
  have heq : p0 w0 = ⟨idem m uI0, ⟨1, one_mul _⟩⟩ := by
    change e0 (w0 ⟨0, by omega⟩) = _
    simp [w0]
  rw [heq] at hval
  exact idem_ne_zero m uI0 (congrArg Subtype.val hval)

lemma koszulExactOn_mid (m k : ℕ) (hk : 1 ≤ k) (_hkm : k ≤ m) (u : Fin (m + 4)) :
    KoszulExactOn (2 * k) (objRep m u) := by
  by_cases h0 : u.1 = 0
  · exact koszulExactOn_of_eq (objRep_eq_P0 h0).symm (koszulExactOn_P _ 0 (Or.inr (by omega)))
  · by_cases h1 : u.1 ≤ m + 1
    · refine koszulExactOn_of_eq (objRep_eq_Podd h0 h1).symm (koszulExactOn_P _ (2 * u.1 - 1) ?_)
      by_cases hu : u.1 ≤ k
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · by_cases h2 : u.1 = m + 2
      · exact koszulExactOn_of_eq (objRep_eq_I1 h2).symm (koszulExactOn_I1 _)
      · exact koszulExactOn_of_eq (objRep_eq_I0 (by omega)).symm (koszulExactOn_I0 _)

lemma koszul_seq_exact (m d : ℕ)
    (hcomp_ok : ∀ u : Fin (m + 4), KoszulExactOn d (objRep m u)) :
    let X1 := HomMod m (PRep (d + 2)).Mod
    let X2 := HomMod m (PRep (d + 1)).Mod × HomMod m (PRep (d + 1)).Mod
    let X3 := HomMod m (PRep d).Mod
    let f : X1 →ₗ[EndAlg m] X2 :=
      { toFun := fun ψ => (ψ.comp (betaMap (d + 1)), -(ψ.comp (alphaMap (d + 1))))
        map_add' := fun _ _ => Prod.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => neg_add _ _)
        map_smul' := fun a _ => Prod.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => (map_neg a _).symm) }
    let g : X2 →ₗ[EndAlg m] X3 :=
      { toFun := fun p => p.1.comp (alphaMap d) + p.2.comp (betaMap d)
        map_add' := fun p q => LinearMap.ext fun v => by
          change (p.1 (alphaMap d v) + q.1 (alphaMap d v)) + (p.2 (betaMap d v) + q.2 (betaMap d v)) =
            (p.1 (alphaMap d v) + p.2 (betaMap d v)) + (q.1 (alphaMap d v) + q.2 (betaMap d v))
          abel
        map_smul' := fun a _ => LinearMap.ext fun _ => (map_add a _ _).symm }
    Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := by
  intro X1 X2 X3 f g
  refine ⟨?_, ?_, ?_⟩
  · intro ψ1 ψ2 h
    have hz : f (ψ1 - ψ2) = 0 := by rw [map_sub, h, sub_self]
    suffices ψ1 - ψ2 = 0 from sub_eq_zero.mp this
    apply LinearMap.ext; intro v; funext u
    have hu := (hcomp_ok u).1 ((projSummand m u).comp (ψ1 - ψ2))
      (LinearMap.ext fun x => congrFun (LinearMap.congr_fun (congrArg Prod.fst hz) x) u)
      (LinearMap.ext fun x => neg_eq_zero.mp (congrFun (LinearMap.congr_fun (congrArg Prod.snd hz) x) u))
    exact LinearMap.congr_fun hu v
  · intro h
    have hc : ∀ u : Fin (m + 4), ∃ φ₁ φ₂ : (PRep (d + 1)).Mod →ₗ[Kron] (objRep m u).Mod,
        φ₁.comp (alphaMap d) + φ₂.comp (betaMap d) = (projSummand m u).comp h :=
      fun u => (hcomp_ok u).2.2 _
    choose φ₁ φ₂ hφ using hc
    refine ⟨(∑ u, (inclSummand m u).comp (φ₁ u), ∑ u, (inclSummand m u).comp (φ₂ u)), ?_⟩
    apply LinearMap.ext; intro v; funext u
    change ((∑ t : Fin (m + 4), (inclSummand m t).comp (φ₁ t)) (alphaMap d v) +
      (∑ t : Fin (m + 4), (inclSummand m t).comp (φ₂ t)) (betaMap d v)) u = h v u
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
        Finset.sum_eq_single u, Finset.sum_eq_single u]
    · have h1 := LinearMap.congr_fun (hφ u) v; simpa [inclSummand, projSummand] using h1
    · intro t _ ht; simp [inclSummand, ht.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
    · intro t _ ht; simp [inclSummand, ht.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  · intro ⟨φ₁, φ₂⟩
    constructor
    · intro h0
      have hc : ∀ u : Fin (m + 4), ∃ ψu : (PRep (d + 2)).Mod →ₗ[Kron] (objRep m u).Mod,
          ψu.comp (betaMap (d + 1)) = (projSummand m u).comp φ₁ ∧
          -(ψu.comp (alphaMap (d + 1))) = (projSummand m u).comp φ₂ := fun u =>
        (hcomp_ok u).2.1 _ _ (LinearMap.ext fun v => congrFun (LinearMap.congr_fun h0 v) u)
      choose ψu hψ1 hψ2 using hc
      refine ⟨∑ u, (inclSummand m u).comp (ψu u), Prod.ext ?_ ?_⟩
      · apply LinearMap.ext; intro v; funext u
        change (∑ t : Fin (m + 4), (inclSummand m t).comp (ψu t)) (betaMap (d + 1) v) u = φ₁ v u
        rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single u]
        · have h1 := LinearMap.congr_fun (hψ1 u) v; simpa [inclSummand, projSummand] using h1
        · intro t _ ht; simp [inclSummand, ht.symm]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      · apply LinearMap.ext; intro v; funext u
        change -((∑ t : Fin (m + 4), (inclSummand m t).comp (ψu t)) (alphaMap (d + 1) v) u) = φ₂ v u
        rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single u]
        · have h1 := LinearMap.congr_fun (hψ2 u) v; simpa [inclSummand, projSummand] using h1
        · intro t _ ht; simp [inclSummand, ht.symm]
        · intro hu; exact absurd (Finset.mem_univ u) hu
    · rintro ⟨ψ, hψ⟩
      rw [← hψ]
      apply LinearMap.ext; intro v
      have hcomm : betaMap (d + 1) (alphaMap d v) = alphaMap (d + 1) (betaMap d v) :=
        LinearMap.congr_fun (alpha_beta_comm d) v
      change ψ (betaMap (d + 1) (alphaMap d v)) + -(ψ (alphaMap (d + 1) (betaMap d v))) = 0
      rw [hcomm, add_neg_cancel]

lemma not_ext_mid (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) {n : ℕ}
    (hnext : ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of (EndAlg m) (HomMod m (PRep (2 * k + 2)).Mod))
        (ModuleCat.of (EndAlg m) (ProjSub m ⟨m + 3, by omega⟩)) (n + 1))) :
    ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of (EndAlg m) (HomMod m (PRep (2 * k)).Mod))
        (ModuleCat.of (EndAlg m) (ProjSub m ⟨m + 3, by omega⟩)) (n + 2)) := by
  let d := 2 * k
  let X1 := HomMod m (PRep (d + 2)).Mod
  let X2 := HomMod m (PRep (d + 1)).Mod × HomMod m (PRep (d + 1)).Mod
  let X3 := HomMod m (PRep d).Mod
  let f : X1 →ₗ[EndAlg m] X2 :=
    { toFun := fun ψ => (ψ.comp (betaMap (d + 1)), -(ψ.comp (alphaMap (d + 1))))
      map_add' := fun _ _ => Prod.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => neg_add _ _)
      map_smul' := fun a _ => Prod.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => (map_neg a _).symm) }
  let g : X2 →ₗ[EndAlg m] X3 :=
    { toFun := fun p => p.1.comp (alphaMap d) + p.2.comp (betaMap d)
      map_add' := fun p q => LinearMap.ext fun v => by
        change (p.1 (alphaMap d v) + q.1 (alphaMap d v)) + (p.2 (betaMap d v) + q.2 (betaMap d v)) =
          (p.1 (alphaMap d v) + p.2 (betaMap d v)) + (q.1 (alphaMap d v) + q.2 (betaMap d v))
        abel
      map_smul' := fun a _ => LinearMap.ext fun _ => (map_add a _ _).symm }
  obtain ⟨hf_inj, hg_surj, hex⟩ := koszul_seq_exact m d (koszulExactOn_mid m k hk hkm)
  let uk : Fin (m + 4) := ⟨k + 1, by omega⟩
  have hrk : objRep m uk = PRep (d + 1) := by
    have := objRep_eq_Podd (m := m) (u := uk) (by change k + 1 ≠ 0; omega) (by change k + 1 ≤ m + 1; omega)
    simpa [show 2 * uk.1 - 1 = d + 1 by change 2 * (k + 1) - 1 = 2 * k + 1; omega] using this
  have : Module.Projective (EndAlg m) (HomMod m (objRep m uk).Mod) := homMod_proj_proj m uk
  have : Module.Projective (EndAlg m) (HomMod m (PRep (d + 1)).Mod) :=
    Module.Projective.of_equiv (homModCastEquiv m hrk)
  have : Module.Projective (EndAlg m) X2 := projective_prod_end
  let S : ShortComplex (ModuleCat.{0} (EndAlg m)) :=
    ShortComplex.mk
      (show ModuleCat.of (EndAlg m) X1 ⟶ ModuleCat.of (EndAlg m) X2 from ModuleCat.ofHom f)
      (show ModuleCat.of (EndAlg m) X2 ⟶ ModuleCat.of (EndAlg m) X3 from ModuleCat.ofHom g)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; exact show g (f ψ) = 0 from hex.apply_apply_eq_zero ψ)
  have hS : S.ShortExact := moduleCat_shortExact_of (X := X1) (Y := X2) (Z := X3) f g hf_inj hg_surj hex
  have : Projective S.X₂ := cat_proj_of_mod_proj (P := X2)
  exact not_ext_shift_proj hS _ hnext

noncomputable def chi0 (m : ℕ) : EndAlg m →+* K :=
  diagHom (idem_complete m) (idem_ne_zero m) (idem_dir m) (idem_diag m) ⟨0, by omega⟩

structure S0Type (m : ℕ) : Type where
  val : K

instance (m : ℕ) : AddCommGroup (S0Type m) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := congrArg S0Type.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg S0Type.mk (zero_add a.val)
  add_zero a := congrArg S0Type.mk (add_zero a.val)
  neg_add_cancel a := congrArg S0Type.mk (neg_add_cancel a.val)
  add_comm a b := congrArg S0Type.mk (add_comm a.val b.val)
  nsmul_zero a := congrArg S0Type.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg S0Type.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg S0Type.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg S0Type.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg S0Type.mk (SubNegMonoid.zsmul_neg' n a.val)

noncomputable instance (m : ℕ) : Module (EndAlg m) (S0Type m) where
  smul r x := ⟨chi0 m r * x.val⟩
  one_smul x := congrArg S0Type.mk (by change chi0 m 1 * x.val = x.val; rw [map_one, one_mul])
  mul_smul r s x := congrArg S0Type.mk (by
    change chi0 m (r * s) * x.val = chi0 m r * (chi0 m s * x.val)
    rw [map_mul, mul_assoc])
  smul_zero r := congrArg S0Type.mk (mul_zero (chi0 m r))
  smul_add r x y := congrArg S0Type.mk (mul_add (chi0 m r) x.val y.val)
  add_smul r s x := congrArg S0Type.mk (by
    change chi0 m (r + s) * x.val = chi0 m r * x.val + chi0 m s * x.val
    rw [map_add, add_mul])
  zero_smul x := congrArg S0Type.mk (by change chi0 m 0 * x.val = 0; rw [map_zero, zero_mul])

noncomputable def pi0 (m : ℕ) : HomMod m (PRep 0).Mod →ₗ[EndAlg m] S0Type m where
  toFun φ := ⟨chi0 m ((homEquivProjSub m ⟨0, by omega⟩
    ((homModCastEquiv m (objRep_eq_P0 (m := m) (u := ⟨0, by omega⟩) rfl)).symm φ)).1)⟩
  map_add' φ ψ := congrArg S0Type.mk (by
    rw [map_add, map_add]; exact map_add (chi0 m) _ _)
  map_smul' a φ := congrArg S0Type.mk (by
    rw [map_smul, map_smul]; exact map_mul (chi0 m) a _)

lemma pi0_surjective (m : ℕ) : Function.Surjective (pi0 m) := fun ⟨t⟩ => by
  let u0 : Fin (m + 4) := ⟨0, by omega⟩
  have hr0 : objRep m u0 = PRep 0 := objRep_eq_P0 rfl
  let r : ProjSub m u0 := ⟨algebraMap K (EndAlg m) t * idem m u0, ⟨algebraMap K (EndAlg m) t, rfl⟩⟩
  refine ⟨(homModCastEquiv m hr0) ((homEquivProjSub m u0).symm r), congrArg S0Type.mk ?_⟩
  change chi0 m ((homEquivProjSub m u0 ((homModCastEquiv m hr0).symm
    ((homModCastEquiv m hr0) ((homEquivProjSub m u0).symm r)))).1) = t
  rw [(homModCastEquiv m hr0).symm_apply_apply, (homEquivProjSub m u0).apply_symm_apply]
  change chi0 m (algebraMap K (EndAlg m) t * idem m u0) = t
  rw [map_mul, show chi0 m (algebraMap K (EndAlg m) t) = t from diagHom_algMap _ _ _ _ u0 t]
  have he0 : chi0 m (idem m u0) = 1 := diag_unique (idem_ne_zero m) u0 (by
    change diagHom (idem_complete m) (idem_ne_zero m) (idem_dir m) (idem_diag m) u0 (idem m u0) • idem m u0 =
      (1 : K) • idem m u0
    rw [← diagHom_spec (idem_complete m) (idem_ne_zero m) (idem_dir m) (idem_diag m) u0 (idem m u0),
      (idem_complete m).1.1 u0, (idem_complete m).1.1 u0, one_smul])
  rw [he0, mul_one]

lemma mem_ker_pi0_iff (m : ℕ) (φ : HomMod m (PRep 0).Mod) :
    φ ∈ LinearMap.ker (pi0 m) ↔ (projSummand m ⟨0, by omega⟩).comp φ = 0 := by
  let u0 : Fin (m + 4) := ⟨0, by omega⟩
  have hr0 : objRep m u0 = PRep 0 := objRep_eq_P0 rfl
  constructor
  · intro hφ
    have hχ : chi0 m ((homEquivProjSub m u0 ((homModCastEquiv m hr0).symm φ)).1) = 0 :=
      congrArg S0Type.val hφ
    have h0 : idem m u0 * (homEquivProjSub m u0 ((homModCastEquiv m hr0).symm φ)).1 * idem m u0 = 0 := by
      rw [show idem m u0 * (homEquivProjSub m u0 ((homModCastEquiv m hr0).symm φ)).1 * idem m u0 =
        chi0 m ((homEquivProjSub m u0 ((homModCastEquiv m hr0).symm φ)).1) • idem m u0 from
          diagHom_spec (idem_complete m) (idem_ne_zero m) (idem_dir m) (idem_diag m) u0 _, hχ, zero_smul]
    apply LinearMap.ext; intro v
    have h1 := congrFun (LinearMap.congr_fun h0 (inclSummand m u0 ((repCast hr0).symm v))) u0
    have hL : (idem m u0 * (homEquivProjSub m u0 ((homModCastEquiv m hr0).symm φ)).1 * idem m u0)
        (inclSummand m u0 ((repCast hr0).symm v)) u0 = φ v u0 := by
      change (inclSummand m u0 (projSummand m u0
        (φ (repCast hr0 (projSummand m u0 (inclSummand m u0 ((repCast hr0).symm v))))))) u0 = φ v u0
      simp only [inclSummand, projSummand, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.proj_apply, dite_true]
      rw [(repCast hr0).apply_symm_apply]
    rw [hL] at h1
    exact h1
  · intro h0
    have hz : idem m u0 * (homEquivProjSub m u0 ((homModCastEquiv m hr0).symm φ)).1 * idem m u0 = 0 := by
      apply LinearMap.ext; intro f; funext w
      by_cases hw : w = u0
      · subst hw
        have h1 := LinearMap.congr_fun h0 (repCast hr0 (f u0))
        change (inclSummand m u0 (projSummand m u0 (φ (repCast hr0 (f u0))))) u0 = 0
        simp only [inclSummand, projSummand, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.proj_apply, dite_true]
        exact h1
      · change (inclSummand m u0 (projSummand m u0 (φ (repCast hr0 (f u0))))) w = 0
        simp only [inclSummand, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hw]
    have hspec : idem m u0 * (homEquivProjSub m u0 ((homModCastEquiv m hr0).symm φ)).1 * idem m u0 =
        chi0 m ((homEquivProjSub m u0 ((homModCastEquiv m hr0).symm φ)).1) • idem m u0 :=
      diagHom_spec (idem_complete m) (idem_ne_zero m) (idem_dir m) (idem_diag m) u0 _
    rw [hz] at hspec
    exact congrArg S0Type.mk (diag_unique (idem_ne_zero m) u0 (hspec.symm.trans (zero_smul K (idem m u0)).symm))

lemma not_ext_K0 (m : ℕ) (Y : ModuleCat.{0} (EndAlg m))
    (hZ1 : ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of (EndAlg m) (HomMod m (PRep 2).Mod)) Y (m + 1))) :
    ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of (EndAlg m) (LinearMap.ker (pi0 m))) Y (m + 2)) := by
  let u0 : Fin (m + 4) := ⟨0, by omega⟩
  let u1 : Fin (m + 4) := ⟨1, by omega⟩
  have hr0 : objRep m u0 = PRep 0 := objRep_eq_P0 rfl
  have hr1 : objRep m u1 = PRep 1 := objRep_eq_Podd Nat.one_ne_zero (Nat.succ_le_succ (Nat.zero_le m))
  let K0 := LinearMap.ker (pi0 m)
  let X1 := HomMod m (PRep 2).Mod
  let X2 := HomMod m (PRep 1).Mod × HomMod m (PRep 1).Mod
  let f1 : X1 →ₗ[EndAlg m] X2 :=
    { toFun := fun ψ => (ψ.comp (betaMap 1), -(ψ.comp (alphaMap 1)))
      map_add' := fun _ _ => Prod.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => neg_add _ _)
      map_smul' := fun a _ => Prod.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => (map_neg a _).symm) }
  let g1_full : X2 →ₗ[EndAlg m] HomMod m (PRep 0).Mod :=
    { toFun := fun p => p.1.comp (alphaMap 0) + p.2.comp (betaMap 0)
      map_add' := fun p q => LinearMap.ext fun v => by
        change (p.1 (alphaMap 0 v) + q.1 (alphaMap 0 v)) + (p.2 (betaMap 0 v) + q.2 (betaMap 0 v)) =
          (p.1 (alphaMap 0 v) + p.2 (betaMap 0 v)) + (q.1 (alphaMap 0 v) + q.2 (betaMap 0 v))
        abel
      map_smul' := fun a _ => LinearMap.ext fun _ => (map_add a _ _).symm }
  let g1 : X2 →ₗ[EndAlg m] K0 := g1_full.codRestrict K0 fun p => (mem_ker_pi0_iff m _).mpr (by
    have h1 := krep_hom_zero_of_eq rfl hr0 (hom_P_gt_eq_zero (by omega : 0 < 1)) ((projSummand m u0).comp p.1)
    have h2 := krep_hom_zero_of_eq rfl hr0 (hom_P_gt_eq_zero (by omega : 0 < 1)) ((projSummand m u0).comp p.2)
    apply LinearMap.ext; intro v
    change (projSummand m u0).comp p.1 (alphaMap 0 v) + (projSummand m u0).comp p.2 (betaMap 0 v) = 0
    rw [h1, h2]; simp)
  have hcomp_nz : ∀ u : Fin (m + 4), u.1 ≠ 0 → KoszulExactOn 0 (objRep m u) := fun u hu => by
    by_cases h1 : u.1 ≤ m + 1
    · exact koszulExactOn_of_eq (objRep_eq_Podd hu h1).symm (koszulExactOn_P 0 (2 * u.1 - 1) (Or.inl (by omega)))
    · by_cases h2 : u.1 = m + 2
      · exact koszulExactOn_of_eq (objRep_eq_I1 h2).symm (koszulExactOn_I1 0)
      · exact koszulExactOn_of_eq (objRep_eq_I0 (by omega)).symm (koszulExactOn_I0 0)
  have hf1_inj : Function.Injective f1 := fun ψ1 ψ2 h => by
    have hz : f1 (ψ1 - ψ2) = 0 := by rw [map_sub, h, sub_self]
    suffices ψ1 - ψ2 = 0 from sub_eq_zero.mp this
    apply LinearMap.ext; intro v; funext u
    by_cases hu0 : u.1 = 0
    · exact LinearMap.congr_fun
        (krep_hom_zero_of_eq rfl (objRep_eq_P0 hu0) (hom_P_gt_eq_zero (by omega : 0 < 2)) ((projSummand m u).comp (ψ1 - ψ2))) v
    · exact LinearMap.congr_fun ((hcomp_nz u hu0).1 ((projSummand m u).comp (ψ1 - ψ2))
        (LinearMap.ext fun x => congrFun (LinearMap.congr_fun (congrArg Prod.fst hz) x) u)
        (LinearMap.ext fun x => neg_eq_zero.mp (congrFun (LinearMap.congr_fun (congrArg Prod.snd hz) x) u))) v
  have hg1_surj : Function.Surjective g1 := fun ⟨h, hh⟩ => by
    have hu0_z : (projSummand m u0).comp h = 0 := (mem_ker_pi0_iff m h).mp hh
    have hc : ∀ u : Fin (m + 4), ∃ φ₁ φ₂ : (PRep 1).Mod →ₗ[Kron] (objRep m u).Mod,
        φ₁.comp (alphaMap 0) + φ₂.comp (betaMap 0) = (projSummand m u).comp h := fun u => by
      by_cases hu : u.1 = 0
      · have heq : u = u0 := Fin.ext hu
        rw [heq, hu0_z]; exact ⟨0, 0, by simp⟩
      · exact (hcomp_nz u hu).2.2 _
    choose φ₁ φ₂ hφ using hc
    refine ⟨(∑ u, (inclSummand m u).comp (φ₁ u), ∑ u, (inclSummand m u).comp (φ₂ u)), Subtype.ext ?_⟩
    apply LinearMap.ext; intro v; funext u
    change ((∑ t : Fin (m + 4), (inclSummand m t).comp (φ₁ t)) (alphaMap 0 v) +
      (∑ t : Fin (m + 4), (inclSummand m t).comp (φ₂ t)) (betaMap 0 v)) u = h v u
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
        Finset.sum_eq_single u, Finset.sum_eq_single u]
    · have h1 := LinearMap.congr_fun (hφ u) v; simpa [inclSummand, projSummand] using h1
    · intro t _ ht; simp [inclSummand, ht.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
    · intro t _ ht; simp [inclSummand, ht.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have hex1 : Function.Exact f1 g1 := fun ⟨φ₁, φ₂⟩ => by
    constructor
    · intro h0
      have h0' : g1_full (φ₁, φ₂) = 0 := congrArg Subtype.val h0
      have hc : ∀ u : Fin (m + 4), ∃ ψu : (PRep 2).Mod →ₗ[Kron] (objRep m u).Mod,
          ψu.comp (betaMap 1) = (projSummand m u).comp φ₁ ∧
          -(ψu.comp (alphaMap 1)) = (projSummand m u).comp φ₂ := fun u => by
        by_cases hu : u.1 = 0
        · refine ⟨0, ?_, ?_⟩
          · rw [LinearMap.zero_comp]
            exact (krep_hom_zero_of_eq rfl (objRep_eq_P0 hu) (hom_P_gt_eq_zero (by omega : 0 < 1)) _).symm
          · rw [LinearMap.zero_comp, neg_zero]
            exact (krep_hom_zero_of_eq rfl (objRep_eq_P0 hu) (hom_P_gt_eq_zero (by omega : 0 < 1)) _).symm
        · exact (hcomp_nz u hu).2.1 _ _ (LinearMap.ext fun v => congrFun (LinearMap.congr_fun h0' v) u)
      choose ψu hψ1 hψ2 using hc
      refine ⟨∑ u, (inclSummand m u).comp (ψu u), Prod.ext ?_ ?_⟩
      · apply LinearMap.ext; intro v; funext u
        change (∑ t : Fin (m + 4), (inclSummand m t).comp (ψu t)) (betaMap 1 v) u = φ₁ v u
        rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single u]
        · have h1 := LinearMap.congr_fun (hψ1 u) v; simpa [inclSummand, projSummand] using h1
        · intro t _ ht; simp [inclSummand, ht.symm]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      · apply LinearMap.ext; intro v; funext u
        change -((∑ t : Fin (m + 4), (inclSummand m t).comp (ψu t)) (alphaMap 1 v) u) = φ₂ v u
        rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single u]
        · have h1 := LinearMap.congr_fun (hψ2 u) v; simpa [inclSummand, projSummand] using h1
        · intro t _ ht; simp [inclSummand, ht.symm]
        · intro hu; exact absurd (Finset.mem_univ u) hu
    · rintro ⟨ψ, hψ⟩
      rw [← hψ]
      apply Subtype.ext; apply LinearMap.ext; intro v
      have hcomm : betaMap 1 (alphaMap 0 v) = alphaMap 1 (betaMap 0 v) :=
        LinearMap.congr_fun (alpha_beta_comm 0) v
      change ψ (betaMap 1 (alphaMap 0 v)) + -(ψ (alphaMap 1 (betaMap 0 v))) = 0
      rw [hcomm, add_neg_cancel]
  have : Module.Projective (EndAlg m) (HomMod m (objRep m u1).Mod) := homMod_proj_proj m u1
  have : Module.Projective (EndAlg m) (HomMod m (PRep 1).Mod) :=
    Module.Projective.of_equiv (homModCastEquiv m hr1)
  have : Module.Projective (EndAlg m) X2 := projective_prod_end
  let S1 : ShortComplex (ModuleCat.{0} (EndAlg m)) :=
    ShortComplex.mk
      (show ModuleCat.of (EndAlg m) X1 ⟶ ModuleCat.of (EndAlg m) X2 from ModuleCat.ofHom f1)
      (show ModuleCat.of (EndAlg m) X2 ⟶ ModuleCat.of (EndAlg m) K0 from ModuleCat.ofHom g1)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; exact show g1 (f1 ψ) = 0 from hex1.apply_apply_eq_zero ψ)
  have hS1 : S1.ShortExact := moduleCat_shortExact_of (X := X1) (Y := X2) (Z := K0) f1 g1 hf1_inj hg1_surj hex1
  have : Projective S1.X₂ := cat_proj_of_mod_proj (P := X2)
  exact not_ext_shift_proj hS1 Y hZ1

lemma not_ext_S0 (m : ℕ) (Y : ModuleCat.{0} (EndAlg m))
    (hZ1 : ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of (EndAlg m) (HomMod m (PRep 2).Mod)) Y (m + 1)))
    (hgldim : GlDimLE (EndAlg m) (m + 2)) : False := by
  let u0 : Fin (m + 4) := ⟨0, by omega⟩
  have hr0 : objRep m u0 = PRep 0 := objRep_eq_P0 rfl
  let K0 : Submodule (EndAlg m) (HomMod m (PRep 0).Mod) := LinearMap.ker (pi0 m)
  have hK0 : ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of (EndAlg m) K0) Y (m + 2)) :=
    not_ext_K0 m Y hZ1
  have hproj0 : Module.Projective (EndAlg m) (HomMod m (PRep 0).Mod) := by
    have : Module.Projective (EndAlg m) (HomMod m (objRep m u0).Mod) := homMod_proj_proj m u0
    exact Module.Projective.of_equiv (homModCastEquiv m hr0)
  let S0c : ShortComplex (ModuleCat.{0} (EndAlg m)) :=
    ShortComplex.mk
      (show ModuleCat.of (EndAlg m) K0 ⟶ ModuleCat.of (EndAlg m) (HomMod m (PRep 0).Mod) from ModuleCat.ofHom K0.subtype)
      (show ModuleCat.of (EndAlg m) (HomMod m (PRep 0).Mod) ⟶ ModuleCat.of (EndAlg m) (S0Type m) from ModuleCat.ofHom (pi0 m))
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact show pi0 m x.1 = 0 from x.2)
  have hS0c : S0c.ShortExact := moduleCat_shortExact_of (X := K0) (Y := HomMod m (PRep 0).Mod) (Z := S0Type m)
    K0.subtype (pi0 m) Subtype.val_injective (pi0_surjective m)
    (fun y => ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx⟩)
  have hprojC : Projective S0c.X₂ := by
    have : Module.Projective (EndAlg m) (HomMod m (PRep 0).Mod) := hproj0
    exact cat_proj_of_mod_proj (P := HomMod m (PRep 0).Mod)
  have hS0_ext : ¬ Subsingleton (Abelian.Ext.{0} S0c.X₃ Y (m + 3)) :=
    @not_ext_shift_proj (EndAlg m) _ S0c hS0c hprojC (m + 1) Y hK0
  exact hS0_ext (hgldim S0c.X₃ Y)

lemma not_glDimLE_pred (m : ℕ) : ¬ GlDimLE (EndAlg m) (m + 2) := by
  intro hgldim
  let Y := ModuleCat.of (EndAlg m) (ProjSub m ⟨m + 3, by omega⟩)
  have hZ : ∀ j : ℕ, j ≤ m →
      ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of (EndAlg m) (HomMod m (PRep (2 * (m - j) + 2)).Mod)) Y (j + 1)) := by
    intro j
    induction j with
    | zero => intro _; simpa using not_ext1_term m
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hstep := not_ext_mid m (m - j) (by omega) (by omega) hprev
      have hk : 2 * (m - j) = 2 * (m - (j + 1)) + 2 := by omega
      rwa [hk] at hstep
  have hZ1 : ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of (EndAlg m) (HomMod m (PRep 2).Mod)) Y (m + 1)) := by
    have h0 := hZ m le_rfl
    have heq : 2 * (m - m) + 2 = 2 := by rw [Nat.sub_self]
    rwa [heq] at h0
  exact not_ext_S0 m Y hZ1 hgldim

end MO355793

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355793.main) := by
  intro h
  obtain ⟨N, hN⟩ := (h MO355793.K MO355793.Kron).1
  have hgl : OMA.S_mo_355793.GlDimLE (MO355793.EndAlg N) N :=
    hN (ModuleCat.of MO355793.Kron (MO355793.BigMod N))
      (MO355793.bigMod_finite N)
      (MO355793.isGenerator_bigMod N)
      (MO355793.isCogenerator_bigMod N)
      ⟨N + 3, MO355793.glDimLE_endAlg N⟩
  exact MO355793.not_glDimLE_pred N (fun X Y =>
    MO355793.ext_subsingleton_ge_of_eq hgl (N + 3) (by omega) X Y)
