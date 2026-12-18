import OMAStatements.S_mo_347062
import Mathlib

namespace MO347062

open CategoryTheory OMA.S_mo_347062

/-! ## Section 1: The 9-dimensional radical-cube-zero algebra over ZMod 2 -/

/-- Basis indices: 0 = e0, 1 = e1, 2 = e2, 3 = p (0->2), 4 = q (0->2),
5 = r (1->2), 6 = s (1->1), 7 = t (1->0), 8 = w (1->2).
Only nonzero arrow products: q * t = w and r * s = w. -/
structure Alg where
  val : Fin 9 → ZMod 2

namespace Alg

lemma ext {a b : Alg} (h : ∀ i, a.val i = b.val i) : a = b := by
  cases a
  cases b
  congr
  funext i
  exact h i

instance : Zero Alg := ⟨⟨0⟩⟩
instance : Add Alg := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg Alg := ⟨fun a => ⟨-a.val⟩⟩
instance : Sub Alg := ⟨fun a b => ⟨a.val - b.val⟩⟩
instance : SMul (ZMod 2) Alg := ⟨fun c a => ⟨c • a.val⟩⟩

def oneVal : Fin 9 → ZMod 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨_ + 3, _⟩ => 0

instance : One Alg := ⟨⟨oneVal⟩⟩

def mulVal (a b : Fin 9 → ZMod 2) : Fin 9 → ZMod 2
  | ⟨0, _⟩ => a 0 * b 0
  | ⟨1, _⟩ => a 1 * b 1
  | ⟨2, _⟩ => a 2 * b 2
  | ⟨3, _⟩ => a 2 * b 3 + a 3 * b 0
  | ⟨4, _⟩ => a 2 * b 4 + a 4 * b 0
  | ⟨5, _⟩ => a 2 * b 5 + a 5 * b 1
  | ⟨6, _⟩ => a 1 * b 6 + a 6 * b 1
  | ⟨7, _⟩ => a 0 * b 7 + a 7 * b 1
  | ⟨8, _⟩ => a 2 * b 8 + a 8 * b 1 + a 4 * b 7 + a 5 * b 6

instance : Mul Alg := ⟨fun a b => ⟨mulVal a.val b.val⟩⟩

@[simp] lemma zero_val (i : Fin 9) : (0 : Alg).val i = 0 := rfl
@[simp] lemma add_val (a b : Alg) (i : Fin 9) : (a + b).val i = a.val i + b.val i := rfl
@[simp] lemma neg_val (a : Alg) (i : Fin 9) : (-a).val i = -a.val i := rfl
@[simp] lemma sub_val (a b : Alg) (i : Fin 9) : (a - b).val i = a.val i - b.val i := rfl
@[simp] lemma smul_val (c : ZMod 2) (a : Alg) (i : Fin 9) : (c • a).val i = c * a.val i := rfl
@[simp] lemma one_val (i : Fin 9) : (1 : Alg).val i = oneVal i := rfl
@[simp] lemma mul_val (a b : Alg) (i : Fin 9) : (a * b).val i = mulVal a.val b.val i := rfl

instance : AddCommGroup Alg where
  add_assoc a b c := ext fun i => add_assoc _ _ _
  zero_add a := ext fun i => zero_add _
  add_zero a := ext fun i => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext fun i => neg_add_cancel _
  add_comm a b := ext fun i => add_comm _ _
  sub_eq_add_neg a b := ext fun i => sub_eq_add_neg _ _

instance : Ring Alg where
  left_distrib a b c := ext fun i => by
    fin_cases i <;> simp [mulVal] <;> ring
  right_distrib a b c := ext fun i => by
    fin_cases i <;> simp [mulVal] <;> ring
  zero_mul a := ext fun i => by
    fin_cases i <;> simp [mulVal]
  mul_zero a := ext fun i => by
    fin_cases i <;> simp [mulVal]
  mul_assoc a b c := ext fun i => by
    fin_cases i <;> simp [mulVal] <;> ring
  one_mul a := ext fun i => by
    fin_cases i <;> simp [mulVal, oneVal]
  mul_one a := ext fun i => by
    fin_cases i <;> simp [mulVal, oneVal]

def algMap : ZMod 2 →+* Alg where
  toFun c := c • (1 : Alg)
  map_one' := ext fun i => by fin_cases i <;> simp [oneVal]
  map_mul' x y := ext fun i => by fin_cases i <;> simp [mulVal, oneVal]
  map_zero' := ext fun i => by fin_cases i <;> simp [oneVal]
  map_add' x y := ext fun i => by fin_cases i <;> simp [oneVal]

instance : Algebra (ZMod 2) Alg where
  algebraMap := algMap
  commutes' c a := ext fun i => by
    fin_cases i <;> simp [algMap, mulVal, oneVal] <;> ring
  smul_def' c a := ext fun i => by
    fin_cases i <;> simp [algMap, mulVal, oneVal]

@[simp] lemma algMap_val (c : ZMod 2) (i : Fin 9) :
    (algebraMap (ZMod 2) Alg c).val i = c * oneVal i := rfl

def equivFin9 : Alg ≃ (Fin 9 → ZMod 2) where
  toFun := Alg.val
  invFun v := ⟨v⟩
  left_inv a := by cases a; rfl
  right_inv _ := rfl

instance : Fintype Alg := Fintype.ofEquiv (Fin 9 → ZMod 2) equivFin9.symm

instance : Module.Finite (ZMod 2) Alg := Module.Finite.of_finite

/-- Basis vector at coordinate k. -/
def b (k : Fin 9) : Alg := ⟨fun i => if i = k then 1 else 0⟩

lemma smul_eq_algMap_mul (c : ZMod 2) (a : Alg) : c • a = algebraMap (ZMod 2) Alg c * a :=
  Algebra.smul_def c a

abbrev e0 : Alg := b 0
abbrev e1 : Alg := b 1
abbrev e2 : Alg := b 2
abbrev bp : Alg := b 3
abbrev bq : Alg := b 4
abbrev br : Alg := b 5
abbrev bs : Alg := b 6
abbrev bt : Alg := b 7
abbrev bw : Alg := b 8

lemma mul_e2_bp : e2 * bp = bp := ext fun i => by fin_cases i <;> simp [e2, bp, b, mulVal]
lemma mul_e2_bq : e2 * bq = bq := ext fun i => by fin_cases i <;> simp [e2, bq, b, mulVal]
lemma mul_e2_br : e2 * br = br := ext fun i => by fin_cases i <;> simp [e2, br, b, mulVal]
lemma mul_e1_bs : e1 * bs = bs := ext fun i => by fin_cases i <;> simp [e1, bs, b, mulVal]
lemma mul_e0_bt : e0 * bt = bt := ext fun i => by fin_cases i <;> simp [e0, bt, b, mulVal]
lemma mul_bs_bs : bs * bs = 0 := ext fun i => by fin_cases i <;> simp [bs, b, mulVal]
lemma mul_bp_bt : bp * bt = 0 := ext fun i => by fin_cases i <;> simp [bp, bt, b, mulVal]
lemma mul_br_bs : br * bs = bw := ext fun i => by fin_cases i <;> simp [br, bs, bw, b, mulVal]
lemma mul_bq_bt : bq * bt = bw := ext fun i => by fin_cases i <;> simp [bq, bt, bw, b, mulVal]

/-! ## Section 2: Exact Jacobson radical -/

def radIdeal : Ideal Alg where
  carrier := {a : Alg | a.val 0 = 0 ∧ a.val 1 = 0 ∧ a.val 2 = 0}
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' c {a} ha := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [mulVal, ha.1, ha.2.1, ha.2.2]

lemma rad_cube_zero {a : Alg} (ha : a ∈ radIdeal) : a * a * a = 0 := by
  apply ext
  intro i
  fin_cases i <;> simp [mulVal, ha.1, ha.2.1, ha.2.2]

def projV (v : Fin 3) : Alg →+* ZMod 2 where
  toFun a := a.val ⟨v.val, by omega⟩
  map_one' := by fin_cases v <;> rfl
  map_mul' a b := by fin_cases v <;> rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma projV_surjective (v : Fin 3) : Function.Surjective (projV v) := by
  intro c
  refine ⟨c • b ⟨v.val, by omega⟩, ?_⟩
  fin_cases v <;> simp [projV, b]

lemma jacobson_eq_radIdeal : Ring.jacobson Alg = radIdeal := by
  apply le_antisymm
  · intro a ha
    have h0 : ∀ v : Fin 3, projV v a = 0 := by
      intro v
      have : RingHomSurjective (projV v) := ⟨projV_surjective v⟩
      have hmem : projV v a ∈ Ring.jacobson (ZMod 2) :=
        Ring.le_comap_jacobson (projV v) ha
      have hbot : Ring.jacobson (ZMod 2) = ⊥ := by
        rw [Ring.jacobson_eq_sInf_isMaximal]
        exact le_bot_iff.mp (sInf_le Ideal.bot_isMaximal)
      rw [hbot] at hmem
      exact hmem
    exact ⟨h0 0, h0 1, h0 2⟩
  · rw [Ring.jacobson_eq_sInf_isMaximal]
    refine le_sInf fun I hI => ?_
    intro x hx
    by_contra hxI
    have htop : I ⊔ Ideal.span {x} = ⊤ := by
      by_contra hne
      have heq : I = I ⊔ Ideal.span {x} := hI.eq_of_le hne le_sup_left
      have hx_in : x ∈ I ⊔ Ideal.span {x} :=
        (le_sup_right : Ideal.span {x} ≤ I ⊔ Ideal.span {x}) (Ideal.subset_span rfl)
      rw [← heq] at hx_in
      exact hxI hx_in
    have h1 : (1 : Alg) ∈ I ⊔ Ideal.span {x} := htop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    rcases h1 with ⟨y, hyI, z, hz, hyz⟩
    rw [Ideal.span, Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    change y + c * x = 1 at hyz
    have hcx : c * x ∈ radIdeal := radIdeal.smul_mem c hx
    have hcube : (c * x) * (c * x) * (c * x) = 0 := rad_cube_zero hcx
    have hy_eq : 1 - c * x = y := by
      calc
        1 - c * x = (y + c * x) - c * x := by rw [hyz]
        _ = y := add_sub_cancel_right y (c * x)
    have hinv2 : (1 + c * x + (c * x) * (c * x)) * y = 1 := by
      rw [← hy_eq]
      calc
        (1 + c * x + (c * x) * (c * x)) * (1 - c * x)
            = 1 - (c * x) * (c * x) * (c * x) := by noncomm_ring
        _ = 1 := by rw [hcube, sub_zero]
    have h1I : (1 : Alg) ∈ I := hinv2 ▸ I.smul_mem (1 + c * x + (c * x) * (c * x)) hyI
    exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I h1I isUnit_one)

lemma mem_jacobson_iff (a : Alg) :
    a ∈ Ring.jacobson Alg ↔ a.val 0 = 0 ∧ a.val 1 = 0 ∧ a.val 2 = 0 := by
  rw [jacobson_eq_radIdeal]
  rfl

/-! ## Section 3: Reflexivity of the Jacobson radical -/

abbrev J := Ring.jacobson Alg

def mkJ (a : Alg) (h0 : a.val 0 = 0) (h1 : a.val 1 = 0) (h2 : a.val 2 = 0) : J :=
  ⟨a, (mem_jacobson_iff a).2 ⟨h0, h1, h2⟩⟩

def jp : J := mkJ bp rfl rfl rfl
def jq : J := mkJ bq rfl rfl rfl
def jr : J := mkJ br rfl rfl rfl
def js : J := mkJ bs rfl rfl rfl
def jt : J := mkJ bt rfl rfl rfl
def jw : J := mkJ bw rfl rfl rfl

lemma j_decomp (x : J) :
    x = x.1.val 3 • jp + x.1.val 4 • jq + x.1.val 5 • jr +
        x.1.val 6 • js + x.1.val 7 • jt + x.1.val 8 • jw := by
  apply Subtype.ext
  have hx := (mem_jacobson_iff x.1).1 x.2
  apply ext
  intro i
  fin_cases i <;> simp [jp, jq, jr, js, jt, jw, mkJ, bp, bq, br, bs, bt, bw, b,
    hx.1, hx.2.1, hx.2.2]

lemma j_smul_zmod (c : ZMod 2) (x : J) :
    c • x = algebraMap (ZMod 2) Alg c • x := by
  apply Subtype.ext
  change c • x.1 = algebraMap (ZMod 2) Alg c * x.1
  exact smul_eq_algMap_mul c x.1

/-- Explicit generators of J* = Hom_Alg(J, Alg). -/
def phiP : J →ₗ[Alg] Alg where
  toFun x := x.1.val 3 • e2
  map_add' x y := ext fun i => by fin_cases i <;> simp [e2, b]
  map_smul' a x := by
    have hx := (mem_jacobson_iff x.1).1 x.2
    apply ext
    intro i
    fin_cases i <;> (simp [e2, b, mulVal, hx.1]; try ring)

def phiQ : J →ₗ[Alg] Alg where
  toFun x := x.1.val 4 • e2
  map_add' x y := ext fun i => by fin_cases i <;> simp [e2, b]
  map_smul' a x := by
    have hx := (mem_jacobson_iff x.1).1 x.2
    apply ext
    intro i
    fin_cases i <;> (simp [e2, b, mulVal, hx.1]; try ring)

def phiR : J →ₗ[Alg] Alg where
  toFun x := x.1.val 5 • e2
  map_add' x y := ext fun i => by fin_cases i <;> simp [e2, b]
  map_smul' a x := by
    have hx := (mem_jacobson_iff x.1).1 x.2
    apply ext
    intro i
    fin_cases i <;> (simp [e2, b, mulVal, hx.2.1]; try ring)

def phiST : J →ₗ[Alg] Alg where
  toFun x := x.1.val 6 • bs + x.1.val 7 • bt + x.1.val 8 • bw
  map_add' x y := ext fun i => by fin_cases i <;> simp [bs, bt, bw, b]
  map_smul' a x := by
    have hx := (mem_jacobson_iff x.1).1 x.2
    apply ext
    intro i
    fin_cases i <;> simp [bs, bt, bw, b, mulVal, hx.2.1]

lemma op_smul_apply (a : Alg) (f : J →ₗ[Alg] Alg) (x : J) :
    (MulOpposite.op a • f) x = f x * a := rfl

lemma op_e2_smul_phiP : MulOpposite.op e2 • phiP = phiP := by
  apply LinearMap.ext; intro x
  apply ext; intro i
  fin_cases i <;> simp [phiP, e2, b, mulVal]

lemma op_e2_smul_phiQ : MulOpposite.op e2 • phiQ = phiQ := by
  apply LinearMap.ext; intro x
  apply ext; intro i
  fin_cases i <;> simp [phiQ, e2, b, mulVal]

lemma op_e2_smul_phiR : MulOpposite.op e2 • phiR = phiR := by
  apply LinearMap.ext; intro x
  apply ext; intro i
  fin_cases i <;> simp [phiR, e2, b, mulVal]

lemma op_e1_smul_phiST : MulOpposite.op e1 • phiST = phiST := by
  apply LinearMap.ext; intro x
  apply ext; intro i
  fin_cases i <;> simp [phiST, e1, bs, bt, bw, b, mulVal]

lemma op_bs_smul_phiST : MulOpposite.op bs • phiST = 0 := by
  apply LinearMap.ext; intro x
  apply ext; intro i
  fin_cases i <;> simp [phiST, bs, bt, bw, b, mulVal]

lemma f_mul_apply (f : J →ₗ[Alg] Alg) (a : Alg) (x : J) : a * f x = f (a • x) :=
  (f.map_smul a x).symm

lemma f_jp_eq (f : J →ₗ[Alg] Alg) : e2 * f jp = f jp := by
  rw [f_mul_apply]; congr 1; exact Subtype.ext mul_e2_bp

lemma f_jq_eq (f : J →ₗ[Alg] Alg) : e2 * f jq = f jq := by
  rw [f_mul_apply]; congr 1; exact Subtype.ext mul_e2_bq

lemma f_jr_eq (f : J →ₗ[Alg] Alg) : e2 * f jr = f jr := by
  rw [f_mul_apply]; congr 1; exact Subtype.ext mul_e2_br

lemma f_js_eq (f : J →ₗ[Alg] Alg) : f js = (f js).val 6 • bs := by
  have h1 : e1 * f js = f js := by
    rw [f_mul_apply]; congr 1; exact Subtype.ext mul_e1_bs
  have h2 : bs * f js = 0 := by
    rw [f_mul_apply]
    have h0 : bs • js = (0 : J) := Subtype.ext mul_bs_bs
    rw [h0, map_zero]
  have hv : ∀ i, (e1 * f js).val i = (f js).val i := fun i => congrArg (fun z => z.val i) h1
  have hv2 : (bs * f js).val 6 = 0 := by rw [h2]; rfl
  have h1_0 : (f js).val 1 = 0 := by
    have : (bs * f js).val 6 = (f js).val 1 := by simp [bs, b, mulVal]
    exact this.symm.trans hv2
  apply ext
  intro i
  fin_cases i
  · have := hv 0; simp [e1, b, mulVal] at this; simp [bs, b, this.symm]
  · simp [bs, b, h1_0]
  · have := hv 2; simp [e1, b, mulVal] at this; simp [bs, b, this.symm]
  · have := hv 3; simp [e1, b, mulVal] at this; simp [bs, b, this.symm]
  · have := hv 4; simp [e1, b, mulVal] at this; simp [bs, b, this.symm]
  · have := hv 5; simp [e1, b, mulVal] at this; simp [bs, b, this.symm]
  · simp [bs, b]
  · have := hv 7; simp [e1, b, mulVal] at this; simp [bs, b, this.symm]
  · have := hv 8; simp [e1, b, mulVal] at this; simp [bs, b, this.symm]

lemma f_jt_eq (f : J →ₗ[Alg] Alg) : f jt = (f js).val 6 • bt := by
  have h1 : e0 * f jt = f jt := by
    rw [f_mul_apply]; congr 1; exact Subtype.ext mul_e0_bt
  have h2 : bp * f jt = 0 := by
    rw [f_mul_apply]
    have h0 : bp • jt = (0 : J) := Subtype.ext mul_bp_bt
    rw [h0, map_zero]
  have hv : ∀ i, (e0 * f jt).val i = (f jt).val i := fun i => congrArg (fun z => z.val i) h1
  have hv2 : (bp * f jt).val 3 = 0 := by rw [h2]; rfl
  have h0_0 : (f jt).val 0 = 0 := by
    have : (bp * f jt).val 3 = (f jt).val 0 := by simp [bp, b, mulVal]
    exact this.symm.trans hv2
  have hjt_tmp : f jt = (f jt).val 7 • bt := by
    apply ext; intro i
    fin_cases i
    · simp [bt, b, h0_0]
    · have := hv 1; simp [e0, b, mulVal] at this; simp [bt, b, this.symm]
    · have := hv 2; simp [e0, b, mulVal] at this; simp [bt, b, this.symm]
    · have := hv 3; simp [e0, b, mulVal] at this; simp [bt, b, this.symm]
    · have := hv 4; simp [e0, b, mulVal] at this; simp [bt, b, this.symm]
    · have := hv 5; simp [e0, b, mulVal] at this; simp [bt, b, this.symm]
    · have := hv 6; simp [e0, b, mulVal] at this; simp [bt, b, this.symm]
    · simp [bt, b]
    · have := hv 8; simp [e0, b, mulVal] at this; simp [bt, b, this.symm]
  have hqt : bq * f jt = f jw := by
    rw [f_mul_apply]; congr 1; exact Subtype.ext mul_bq_bt
  have hrs : br * f js = f jw := by
    rw [f_mul_apply]; congr 1; exact Subtype.ext mul_br_bs
  have heq : bq * f jt = br * f js := hqt.trans hrs.symm
  rw [hjt_tmp, f_js_eq f] at heq
  have h8 := congrArg (fun z => z.val 8) heq
  have hcoeff : (f jt).val 7 = (f js).val 6 := by
    simpa [bq, br, bs, bt, b, mulVal] using h8
  rw [hjt_tmp, hcoeff]

lemma f_jw_eq (f : J →ₗ[Alg] Alg) : f jw = (f js).val 6 • bw := by
  have hrs : br * f js = f jw := by
    rw [f_mul_apply]; congr 1; exact Subtype.ext mul_br_bs
  rw [← hrs, f_js_eq f]
  apply ext; intro i
  fin_cases i <;> simp [br, bs, bw, b, mulVal]

lemma dual_decomp (f : J →ₗ[Alg] Alg) :
    f = MulOpposite.op (f jp) • phiP +
        MulOpposite.op (f jq) • phiQ +
        MulOpposite.op (f jr) • phiR +
        MulOpposite.op (algebraMap (ZMod 2) Alg ((f js).val 6)) • phiST := by
  apply LinearMap.ext
  intro x
  have hjp := f_jp_eq f
  have hjq := f_jq_eq f
  have hjr := f_jr_eq f
  have hjs := f_js_eq f
  have hjt := f_jt_eq f
  have hjw := f_jw_eq f
  have hx := j_decomp x
  conv_lhs => rw [hx]
  simp only [map_add, j_smul_zmod, LinearMap.map_smul]
  simp only [LinearMap.add_apply, op_smul_apply]
  have h1 : phiP x * f jp = algebraMap (ZMod 2) Alg (x.1.val 3) * f jp := by
    change (x.1.val 3 • e2) * f jp = _
    rw [smul_eq_algMap_mul, mul_assoc, hjp]
  have h2 : phiQ x * f jq = algebraMap (ZMod 2) Alg (x.1.val 4) * f jq := by
    change (x.1.val 4 • e2) * f jq = _
    rw [smul_eq_algMap_mul, mul_assoc, hjq]
  have h3 : phiR x * f jr = algebraMap (ZMod 2) Alg (x.1.val 5) * f jr := by
    change (x.1.val 5 • e2) * f jr = _
    rw [smul_eq_algMap_mul, mul_assoc, hjr]
  have h4 : phiST x * algebraMap (ZMod 2) Alg ((f js).val 6) =
      algebraMap (ZMod 2) Alg (x.1.val 6) * f js +
      algebraMap (ZMod 2) Alg (x.1.val 7) * f jt +
      algebraMap (ZMod 2) Alg (x.1.val 8) * f jw := by
    set c := (f js).val 6
    have hjs' : f js = c • bs := hjs
    have hjt' : f jt = c • bt := hjt
    have hjw' : f jw = c • bw := hjw
    rw [hjs', hjt', hjw']
    apply ext; intro i
    fin_cases i <;> simp [phiST, bs, bt, bw, b, mulVal, oneVal] <;> ring
  rw [h1, h2, h3, h4]
  change algebraMap (ZMod 2) Alg (x.1.val 3) * f jp +
      algebraMap (ZMod 2) Alg (x.1.val 4) * f jq +
      algebraMap (ZMod 2) Alg (x.1.val 5) * f jr +
      algebraMap (ZMod 2) Alg (x.1.val 6) * f js +
      algebraMap (ZMod 2) Alg (x.1.val 7) * f jt +
      algebraMap (ZMod 2) Alg (x.1.val 8) * f jw = _
  abel

lemma mul_e2_eq_smul_e2 (a : Alg) (h : a * e2 = a) : a = a.val 2 • e2 := by
  apply ext; intro i
  have hi := congrArg (fun z => z.val i) h
  fin_cases i <;> simp [e2, b, mulVal] at hi ⊢ <;> exact hi.symm

lemma isReflexive_jacobson : IsReflexive Alg J := by
  constructor
  · intro x y hxy
    have hval := congrArg (fun g => (g J.subtype).unop) hxy
    exact Subtype.ext hval
  · intro g
    let ap : Alg := (g phiP).unop
    let aq : Alg := (g phiQ).unop
    let ar : Alg := (g phiR).unop
    let y : Alg := (g phiST).unop
    have hap_e2 : ap * e2 = ap := by
      have h := congrArg MulOpposite.unop (g.map_smul (MulOpposite.op e2) phiP)
      rw [op_e2_smul_phiP] at h
      exact h.symm
    have haq_e2 : aq * e2 = aq := by
      have h := congrArg MulOpposite.unop (g.map_smul (MulOpposite.op e2) phiQ)
      rw [op_e2_smul_phiQ] at h
      exact h.symm
    have har_e2 : ar * e2 = ar := by
      have h := congrArg MulOpposite.unop (g.map_smul (MulOpposite.op e2) phiR)
      rw [op_e2_smul_phiR] at h
      exact h.symm
    have hy_e1 : y * e1 = y := by
      have h := congrArg MulOpposite.unop (g.map_smul (MulOpposite.op e1) phiST)
      rw [op_e1_smul_phiST] at h
      exact h.symm
    have hy_bs : y * bs = 0 := by
      have h := congrArg MulOpposite.unop (g.map_smul (MulOpposite.op bs) phiST)
      rw [op_bs_smul_phiST, map_zero] at h
      exact h.symm
    have hap : ap = ap.val 2 • e2 := mul_e2_eq_smul_e2 ap hap_e2
    have haq : aq = aq.val 2 • e2 := mul_e2_eq_smul_e2 aq haq_e2
    have har : ar = ar.val 2 • e2 := mul_e2_eq_smul_e2 ar har_e2
    have hy0 : y.val 0 = 0 := by
      have := congrArg (fun z => z.val 0) hy_e1; simpa [e1, b, mulVal] using this.symm
    have hy2 : y.val 2 = 0 := by
      have := congrArg (fun z => z.val 2) hy_e1; simpa [e1, b, mulVal] using this.symm
    have hy3 : y.val 3 = 0 := by
      have := congrArg (fun z => z.val 3) hy_e1; simpa [e1, b, mulVal] using this.symm
    have hy4 : y.val 4 = 0 := by
      have := congrArg (fun z => z.val 4) hy_e1; simpa [e1, b, mulVal] using this.symm
    have hy1 : y.val 1 = 0 := by
      have := congrArg (fun z => z.val 6) hy_bs; simpa [bs, b, mulVal] using this
    have hy5 : y.val 5 = 0 := by
      have := congrArg (fun z => z.val 8) hy_bs; simpa [bs, b, mulVal] using this
    let jy : J := mkJ y hy0 hy1 hy2
    let jg : J := ap.val 2 • jp + aq.val 2 • jq + ar.val 2 • jr + jy
    refine ⟨jg, ?_⟩
    apply LinearMap.ext
    intro f
    apply MulOpposite.unop_injective
    change f jg = (g f).unop
    have hgf : (g f).unop =
        ap * f jp + aq * f jq + ar * f jr + y * algebraMap (ZMod 2) Alg ((f js).val 6) := by
      conv_lhs => rw [dual_decomp f]
      simp only [map_add, LinearMap.map_smul, MulOpposite.unop_add]
      rfl
    rw [hgf, hap, haq, har]
    have h1 : (ap.val 2 • e2) * f jp = ap.val 2 • f jp := by
      rw [smul_eq_algMap_mul, mul_assoc, f_jp_eq f, ← smul_eq_algMap_mul]
    have h2 : (aq.val 2 • e2) * f jq = aq.val 2 • f jq := by
      rw [smul_eq_algMap_mul, mul_assoc, f_jq_eq f, ← smul_eq_algMap_mul]
    have h3 : (ar.val 2 • e2) * f jr = ar.val 2 • f jr := by
      rw [smul_eq_algMap_mul, mul_assoc, f_jr_eq f, ← smul_eq_algMap_mul]
    have h4 : f jy = y * algebraMap (ZMod 2) Alg ((f js).val 6) := by
      have hjy_eq : jy = y.val 6 • js + y.val 7 • jt + y.val 8 • jw := by
        apply Subtype.ext; apply ext; intro i
        fin_cases i <;> simp [jy, mkJ, js, jt, jw, bs, bt, bw, b, hy0, hy1, hy2, hy3, hy4, hy5]
      set c := (f js).val 6
      have hjs' : f js = c • bs := f_js_eq f
      have hjt' : f jt = c • bt := f_jt_eq f
      have hjw' : f jw = c • bw := f_jw_eq f
      rw [hjy_eq]
      simp only [map_add, j_smul_zmod, LinearMap.map_smul]
      rw [hjs', hjt', hjw']
      apply ext; intro i
      fin_cases i <;> simp [bs, bt, bw, b, mulVal, oneVal, hy0, hy1, hy2, hy3, hy4, hy5] <;> ring
    rw [h1, h2, h3, ← h4]
    change f (ap.val 2 • jp + aq.val 2 • jq + ar.val 2 • jr + jy) = _
    simp only [map_add, j_smul_zmod, LinearMap.map_smul]
    change algebraMap (ZMod 2) Alg (ap.val 2) * f jp +
        algebraMap (ZMod 2) Alg (aq.val 2) * f jq +
        algebraMap (ZMod 2) Alg (ar.val 2) * f jr + f jy = _
    simp only [← smul_eq_algMap_mul]

/-! ## Section 4: A 3-dimensional module M3 of projective dimension 2 -/

/-- Projective summand P0 = Alg * e0, coordinates (e0, p, q). -/
structure P0 where
  c0 : ZMod 2
  cp : ZMod 2
  cq : ZMod 2

/-- Projective summand P1 = Alg * e1, coordinates (e1, r, s, t, w). -/
structure P1 where
  c1 : ZMod 2
  cr : ZMod 2
  cs : ZMod 2
  ct : ZMod 2
  cw : ZMod 2

/-- Projective summand P2 = Alg * e2, coordinate (e2). -/
structure P2 where
  c2 : ZMod 2

/-- Kernel K2 = Alg * t = P0 / P2, coordinates (t, w). -/
structure K2 where
  ct : ZMod 2
  cw : ZMod 2

/-- Quotient module M3 = P1 / K2, coordinates (e1, r, s). -/
structure M3 where
  c1 : ZMod 2
  cr : ZMod 2
  cs : ZMod 2

-- P0 instances
lemma P0.ext {x y : P0} (h0 : x.c0 = y.c0) (hp : x.cp = y.cp) (hq : x.cq = y.cq) : x = y := by
  cases x; cases y; congr

instance : Zero P0 := ⟨⟨0, 0, 0⟩⟩
instance : Add P0 := ⟨fun x y => ⟨x.c0 + y.c0, x.cp + y.cp, x.cq + y.cq⟩⟩
instance : Neg P0 := ⟨fun x => ⟨-x.c0, -x.cp, -x.cq⟩⟩
instance : Sub P0 := ⟨fun x y => ⟨x.c0 - y.c0, x.cp - y.cp, x.cq - y.cq⟩⟩
instance : SMul Alg P0 := ⟨fun a x =>
  ⟨a.val 0 * x.c0, a.val 2 * x.cp + a.val 3 * x.c0, a.val 2 * x.cq + a.val 4 * x.c0⟩⟩

@[simp] lemma P0.zero_c0 : (0 : P0).c0 = 0 := rfl
@[simp] lemma P0.zero_cp : (0 : P0).cp = 0 := rfl
@[simp] lemma P0.zero_cq : (0 : P0).cq = 0 := rfl
@[simp] lemma P0.add_c0 (x y : P0) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma P0.add_cp (x y : P0) : (x + y).cp = x.cp + y.cp := rfl
@[simp] lemma P0.add_cq (x y : P0) : (x + y).cq = x.cq + y.cq := rfl
@[simp] lemma P0.smul_c0 (a : Alg) (x : P0) : (a • x).c0 = a.val 0 * x.c0 := rfl
@[simp] lemma P0.smul_cp (a : Alg) (x : P0) : (a • x).cp = a.val 2 * x.cp + a.val 3 * x.c0 := rfl
@[simp] lemma P0.smul_cq (a : Alg) (x : P0) : (a • x).cq = a.val 2 * x.cq + a.val 4 * x.c0 := rfl

instance : AddCommGroup P0 where
  add_assoc a b c := P0.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := P0.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := P0.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := P0.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := P0.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := P0.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Module Alg P0 where
  one_smul x := P0.ext (by simp [oneVal]) (by simp [oneVal]) (by simp [oneVal])
  mul_smul a b x := P0.ext (by simp [mulVal]; ring) (by simp [mulVal]; ring) (by simp [mulVal]; ring)
  smul_zero a := P0.ext (by simp) (by simp) (by simp)
  smul_add a x y := P0.ext (by simp; ring) (by simp; ring) (by simp; ring)
  add_smul a b x := P0.ext (by simp; ring) (by simp; ring) (by simp; ring)
  zero_smul x := P0.ext (by simp) (by simp) (by simp)

-- P1 instances
lemma P1.ext {x y : P1} (h1 : x.c1 = y.c1) (hr : x.cr = y.cr) (hs : x.cs = y.cs)
    (ht : x.ct = y.ct) (hw : x.cw = y.cw) : x = y := by
  cases x; cases y; congr

instance : Zero P1 := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Add P1 := ⟨fun x y => ⟨x.c1 + y.c1, x.cr + y.cr, x.cs + y.cs, x.ct + y.ct, x.cw + y.cw⟩⟩
instance : Neg P1 := ⟨fun x => ⟨-x.c1, -x.cr, -x.cs, -x.ct, -x.cw⟩⟩
instance : Sub P1 := ⟨fun x y => ⟨x.c1 - y.c1, x.cr - y.cr, x.cs - y.cs, x.ct - y.ct, x.cw - y.cw⟩⟩
instance : SMul Alg P1 := ⟨fun a x =>
  ⟨a.val 1 * x.c1,
   a.val 2 * x.cr + a.val 5 * x.c1,
   a.val 1 * x.cs + a.val 6 * x.c1,
   a.val 0 * x.ct + a.val 7 * x.c1,
   a.val 2 * x.cw + a.val 8 * x.c1 + a.val 4 * x.ct + a.val 5 * x.cs⟩⟩

@[simp] lemma P1.zero_c1 : (0 : P1).c1 = 0 := rfl
@[simp] lemma P1.zero_cr : (0 : P1).cr = 0 := rfl
@[simp] lemma P1.zero_cs : (0 : P1).cs = 0 := rfl
@[simp] lemma P1.zero_ct : (0 : P1).ct = 0 := rfl
@[simp] lemma P1.zero_cw : (0 : P1).cw = 0 := rfl
@[simp] lemma P1.add_c1 (x y : P1) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma P1.add_cr (x y : P1) : (x + y).cr = x.cr + y.cr := rfl
@[simp] lemma P1.add_cs (x y : P1) : (x + y).cs = x.cs + y.cs := rfl
@[simp] lemma P1.add_ct (x y : P1) : (x + y).ct = x.ct + y.ct := rfl
@[simp] lemma P1.add_cw (x y : P1) : (x + y).cw = x.cw + y.cw := rfl
@[simp] lemma P1.smul_c1 (a : Alg) (x : P1) : (a • x).c1 = a.val 1 * x.c1 := rfl
@[simp] lemma P1.smul_cr (a : Alg) (x : P1) : (a • x).cr = a.val 2 * x.cr + a.val 5 * x.c1 := rfl
@[simp] lemma P1.smul_cs (a : Alg) (x : P1) : (a • x).cs = a.val 1 * x.cs + a.val 6 * x.c1 := rfl
@[simp] lemma P1.smul_ct (a : Alg) (x : P1) : (a • x).ct = a.val 0 * x.ct + a.val 7 * x.c1 := rfl
@[simp] lemma P1.smul_cw (a : Alg) (x : P1) :
    (a • x).cw = a.val 2 * x.cw + a.val 8 * x.c1 + a.val 4 * x.ct + a.val 5 * x.cs := rfl

instance : AddCommGroup P1 where
  add_assoc a b c := P1.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := P1.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero a := P1.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := P1.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := P1.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := P1.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Module Alg P1 where
  one_smul x := P1.ext (by simp [oneVal]) (by simp [oneVal]) (by simp [oneVal])
    (by simp [oneVal]) (by simp [oneVal])
  mul_smul a b x := P1.ext (by simp [mulVal]; ring) (by simp [mulVal]; ring)
    (by simp [mulVal]; ring) (by simp [mulVal]; ring) (by simp [mulVal]; ring)
  smul_zero a := P1.ext (by simp) (by simp) (by simp) (by simp) (by simp)
  smul_add a x y := P1.ext (by simp; ring) (by simp; ring) (by simp; ring)
    (by simp; ring) (by simp; ring)
  add_smul a b x := P1.ext (by simp; ring) (by simp; ring) (by simp; ring)
    (by simp; ring) (by simp; ring)
  zero_smul x := P1.ext (by simp) (by simp) (by simp) (by simp) (by simp)

-- P2 instances
lemma P2.ext {x y : P2} (h2 : x.c2 = y.c2) : x = y := by
  cases x; cases y; congr

instance : Zero P2 := ⟨⟨0⟩⟩
instance : Add P2 := ⟨fun x y => ⟨x.c2 + y.c2⟩⟩
instance : Neg P2 := ⟨fun x => ⟨-x.c2⟩⟩
instance : Sub P2 := ⟨fun x y => ⟨x.c2 - y.c2⟩⟩
instance : SMul Alg P2 := ⟨fun a x => ⟨a.val 2 * x.c2⟩⟩

@[simp] lemma P2.zero_c2 : (0 : P2).c2 = 0 := rfl
@[simp] lemma P2.add_c2 (x y : P2) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma P2.smul_c2 (a : Alg) (x : P2) : (a • x).c2 = a.val 2 * x.c2 := rfl

instance : AddCommGroup P2 where
  add_assoc a b c := P2.ext (add_assoc _ _ _)
  zero_add a := P2.ext (zero_add _)
  add_zero a := P2.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := P2.ext (neg_add_cancel _)
  add_comm a b := P2.ext (add_comm _ _)
  sub_eq_add_neg a b := P2.ext (sub_eq_add_neg _ _)

instance : Module Alg P2 where
  one_smul x := P2.ext (by simp [oneVal])
  mul_smul a b x := P2.ext (by simp [mulVal]; ring)
  smul_zero a := P2.ext (by simp)
  smul_add a x y := P2.ext (by simp; ring)
  add_smul a b x := P2.ext (by simp; ring)
  zero_smul x := P2.ext (by simp)

-- K2 instances
lemma K2.ext {x y : K2} (ht : x.ct = y.ct) (hw : x.cw = y.cw) : x = y := by
  cases x; cases y; congr

instance : Zero K2 := ⟨⟨0, 0⟩⟩
instance : Add K2 := ⟨fun x y => ⟨x.ct + y.ct, x.cw + y.cw⟩⟩
instance : Neg K2 := ⟨fun x => ⟨-x.ct, -x.cw⟩⟩
instance : Sub K2 := ⟨fun x y => ⟨x.ct - y.ct, x.cw - y.cw⟩⟩
instance : SMul Alg K2 := ⟨fun a x => ⟨a.val 0 * x.ct, a.val 2 * x.cw + a.val 4 * x.ct⟩⟩

@[simp] lemma K2.zero_ct : (0 : K2).ct = 0 := rfl
@[simp] lemma K2.zero_cw : (0 : K2).cw = 0 := rfl
@[simp] lemma K2.add_ct (x y : K2) : (x + y).ct = x.ct + y.ct := rfl
@[simp] lemma K2.add_cw (x y : K2) : (x + y).cw = x.cw + y.cw := rfl
@[simp] lemma K2.smul_ct (a : Alg) (x : K2) : (a • x).ct = a.val 0 * x.ct := rfl
@[simp] lemma K2.smul_cw (a : Alg) (x : K2) : (a • x).cw = a.val 2 * x.cw + a.val 4 * x.ct := rfl

instance : AddCommGroup K2 where
  add_assoc a b c := K2.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := K2.ext (zero_add _) (zero_add _)
  add_zero a := K2.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := K2.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := K2.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := K2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Module Alg K2 where
  one_smul x := K2.ext (by simp [oneVal]) (by simp [oneVal])
  mul_smul a b x := K2.ext (by simp [mulVal]; ring) (by simp [mulVal]; ring)
  smul_zero a := K2.ext (by simp) (by simp)
  smul_add a x y := K2.ext (by simp; ring) (by simp; ring)
  add_smul a b x := K2.ext (by simp; ring) (by simp; ring)
  zero_smul x := K2.ext (by simp) (by simp)

-- M3 instances
lemma M3.ext {x y : M3} (h1 : x.c1 = y.c1) (hr : x.cr = y.cr) (hs : x.cs = y.cs) : x = y := by
  cases x; cases y; congr

instance : Zero M3 := ⟨⟨0, 0, 0⟩⟩
instance : Add M3 := ⟨fun x y => ⟨x.c1 + y.c1, x.cr + y.cr, x.cs + y.cs⟩⟩
instance : Neg M3 := ⟨fun x => ⟨-x.c1, -x.cr, -x.cs⟩⟩
instance : Sub M3 := ⟨fun x y => ⟨x.c1 - y.c1, x.cr - y.cr, x.cs - y.cs⟩⟩
instance : SMul Alg M3 := ⟨fun a x =>
  ⟨a.val 1 * x.c1, a.val 2 * x.cr + a.val 5 * x.c1, a.val 1 * x.cs + a.val 6 * x.c1⟩⟩

@[simp] lemma M3.zero_c1 : (0 : M3).c1 = 0 := rfl
@[simp] lemma M3.zero_cr : (0 : M3).cr = 0 := rfl
@[simp] lemma M3.zero_cs : (0 : M3).cs = 0 := rfl
@[simp] lemma M3.add_c1 (x y : M3) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma M3.add_cr (x y : M3) : (x + y).cr = x.cr + y.cr := rfl
@[simp] lemma M3.add_cs (x y : M3) : (x + y).cs = x.cs + y.cs := rfl
@[simp] lemma M3.smul_c1 (a : Alg) (x : M3) : (a • x).c1 = a.val 1 * x.c1 := rfl
@[simp] lemma M3.smul_cr (a : Alg) (x : M3) : (a • x).cr = a.val 2 * x.cr + a.val 5 * x.c1 := rfl
@[simp] lemma M3.smul_cs (a : Alg) (x : M3) : (a • x).cs = a.val 1 * x.cs + a.val 6 * x.c1 := rfl

instance : AddCommGroup M3 where
  add_assoc a b c := M3.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := M3.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := M3.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := M3.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := M3.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := M3.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Module Alg M3 where
  one_smul x := M3.ext (by simp [oneVal]) (by simp [oneVal]) (by simp [oneVal])
  mul_smul a b x := M3.ext (by simp [mulVal]; ring) (by simp [mulVal]; ring)
    (by simp [mulVal]; ring)
  smul_zero a := M3.ext (by simp) (by simp) (by simp)
  smul_add a x y := M3.ext (by simp; ring) (by simp; ring) (by simp; ring)
  add_smul a b x := M3.ext (by simp; ring) (by simp; ring) (by simp; ring)
  zero_smul x := M3.ext (by simp) (by simp) (by simp)

def equivM3 : M3 ≃ (ZMod 2 × ZMod 2 × ZMod 2) where
  toFun x := (x.c1, x.cr, x.cs)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance : Fintype M3 := Fintype.ofEquiv _ equivM3.symm

instance : Module.Finite Alg M3 := Module.Finite.of_finite

-- Projectivity of P0, P1, P2 as direct summands of Alg

def inclP0 : P0 →ₗ[Alg] Alg where
  toFun x := x.c0 • e0 + x.cp • bp + x.cq • bq
  map_add' x y := ext fun i => by fin_cases i <;> simp [e0, bp, bq, b]
  map_smul' a x := ext fun i => by fin_cases i <;> simp [e0, bp, bq, b, mulVal]

def projP0 : Alg →ₗ[Alg] P0 where
  toFun a := ⟨a.val 0, a.val 3, a.val 4⟩
  map_add' _ _ := rfl
  map_smul' a x := P0.ext (by simp [mulVal]) (by simp [mulVal]) (by simp [mulVal])

instance instProjP0 : Module.Projective Alg P0 :=
  Module.Projective.of_split inclP0 projP0 (LinearMap.ext fun x =>
    P0.ext (by simp [inclP0, projP0, e0, bp, bq, b])
      (by simp [inclP0, projP0, e0, bp, bq, b])
      (by simp [inclP0, projP0, e0, bp, bq, b]))

def inclP1 : P1 →ₗ[Alg] Alg where
  toFun x := x.c1 • e1 + x.cr • br + x.cs • bs + x.ct • bt + x.cw • bw
  map_add' x y := ext fun i => by fin_cases i <;> simp [e1, br, bs, bt, bw, b]
  map_smul' a x := ext fun i => by fin_cases i <;> simp [e1, br, bs, bt, bw, b, mulVal]

def projP1 : Alg →ₗ[Alg] P1 where
  toFun a := ⟨a.val 1, a.val 5, a.val 6, a.val 7, a.val 8⟩
  map_add' _ _ := rfl
  map_smul' a x := P1.ext (by simp [mulVal]) (by simp [mulVal]) (by simp [mulVal])
    (by simp [mulVal]) (by simp [mulVal])

instance instProjP1 : Module.Projective Alg P1 :=
  Module.Projective.of_split inclP1 projP1 (LinearMap.ext fun x =>
    P1.ext (by simp [inclP1, projP1, e1, br, bs, bt, bw, b])
      (by simp [inclP1, projP1, e1, br, bs, bt, bw, b])
      (by simp [inclP1, projP1, e1, br, bs, bt, bw, b])
      (by simp [inclP1, projP1, e1, br, bs, bt, bw, b])
      (by simp [inclP1, projP1, e1, br, bs, bt, bw, b]))

def inclP2 : P2 →ₗ[Alg] Alg where
  toFun x := x.c2 • e2
  map_add' x y := ext fun i => by fin_cases i <;> simp [e2, b]
  map_smul' a x := ext fun i => by fin_cases i <;> (simp [e2, b, mulVal]; try ring)

def projP2 : Alg →ₗ[Alg] P2 where
  toFun a := ⟨a.val 2⟩
  map_add' _ _ := rfl
  map_smul' a x := P2.ext (by simp [mulVal])

instance instProjP2 : Module.Projective Alg P2 :=
  Module.Projective.of_split inclP2 projP2 (LinearMap.ext fun x =>
    P2.ext (by simp [inclP2, projP2, e2, b]))

-- Exact sequences 0 -> P2 -> P0 -> K2 -> 0 and 0 -> K2 -> P1 -> M3 -> 0

def mapP2P0 : P2 →ₗ[Alg] P0 where
  toFun x := ⟨0, x.c2, 0⟩
  map_add' _ _ := P0.ext (by simp) rfl (by simp)
  map_smul' a x := P0.ext (by simp) (by simp) (by simp)

def mapP0K2 : P0 →ₗ[Alg] K2 where
  toFun x := ⟨x.c0, x.cq⟩
  map_add' _ _ := rfl
  map_smul' _ _ := K2.ext rfl rfl

def seqK2 : ShortComplex (ModuleCat.{0} Alg) :=
  ShortComplex.mk (ModuleCat.ofHom mapP2P0) (ModuleCat.ofHom mapP0K2) (by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)

lemma shortExact_seqK2 : seqK2.ShortExact := by
  have hmono : Mono seqK2.f := (ModuleCat.mono_iff_injective _).2 fun x y h =>
    P2.ext (congrArg P0.cp h)
  have hepi : Epi seqK2.g := (ModuleCat.epi_iff_surjective _).2 fun y =>
    ⟨⟨y.ct, 0, y.cw⟩, rfl⟩
  refine ShortComplex.ShortExact.mk ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have h0 : x.c0 = 0 := congrArg K2.ct hx
  have hq : x.cq = 0 := congrArg K2.cw hx
  exact ⟨⟨x.cp⟩, P0.ext h0.symm rfl hq.symm⟩

def mapK2P1 : K2 →ₗ[Alg] P1 where
  toFun x := ⟨0, 0, 0, x.ct, x.cw⟩
  map_add' _ _ := P1.ext (by simp) (by simp) (by simp) rfl rfl
  map_smul' a x := P1.ext (by simp) (by simp) (by simp) (by simp) (by simp)

def mapP1M3 : P1 →ₗ[Alg] M3 where
  toFun x := ⟨x.c1, x.cr, x.cs⟩
  map_add' _ _ := rfl
  map_smul' _ _ := M3.ext rfl rfl rfl

def seqM3 : ShortComplex (ModuleCat.{0} Alg) :=
  ShortComplex.mk (ModuleCat.ofHom mapK2P1) (ModuleCat.ofHom mapP1M3) (by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)

lemma shortExact_seqM3 : seqM3.ShortExact := by
  have hmono : Mono seqM3.f := (ModuleCat.mono_iff_injective _).2 fun x y h =>
    K2.ext (congrArg P1.ct h) (congrArg P1.cw h)
  have hepi : Epi seqM3.g := (ModuleCat.epi_iff_surjective _).2 fun y =>
    ⟨⟨y.c1, y.cr, y.cs, 0, 0⟩, rfl⟩
  refine ShortComplex.ShortExact.mk ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have h1 : x.c1 = 0 := congrArg M3.c1 hx
  have hr : x.cr = 0 := congrArg M3.cr hx
  have hs : x.cs = 0 := congrArg M3.cs hx
  exact ⟨⟨x.ct, x.cw⟩, P1.ext h1.symm hr.symm hs.symm rfl rfl⟩

lemma pd_M3_le_two : HasProjectiveDimensionLE (ModuleCat.of Alg M3) 2 := by
  have : Projective seqK2.X₂ :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of Alg P0)
  have : Projective seqM3.X₂ :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of Alg P1)
  have : Projective seqK2.X₁ :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of Alg P2)
  have hK2 : HasProjectiveDimensionLT seqM3.X₁ 2 :=
    shortExact_seqK2.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance
  exact shortExact_seqM3.hasProjectiveDimensionLT_X₃ 2 hK2 inferInstance

lemma not_pd_M3_le_one : ¬ HasProjectiveDimensionLE (ModuleCat.of Alg M3) 1 := by
  intro hM3
  have hP1 : Projective seqM3.X₂ :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of Alg P1)
  have hK2_lt1 : HasProjectiveDimensionLT (ModuleCat.of Alg K2) 1 :=
    (shortExact_seqM3.hasProjectiveDimensionLT_X₃_iff 0 hP1).1 hM3
  have hK2_proj : Projective seqK2.X₃ :=
    projective_iff_hasProjectiveDimensionLT_one.2 hK2_lt1
  have : Epi seqK2.g := shortExact_seqK2.epi_g
  obtain ⟨sec, hsec⟩ := hK2_proj.factors (𝟙 seqK2.X₃) seqK2.g
  let sec' : K2 →ₗ[Alg] P0 := sec.hom
  let tGen : K2 := ⟨1, 0⟩
  let u : P0 := sec' tGen
  have hsec_apply : mapP0K2 u = tGen :=
    congrArg (fun φ : seqK2.X₃ ⟶ seqK2.X₃ => φ.hom tGen) hsec
  have hu_c0 : u.c0 = 1 := congrArg K2.ct hsec_apply
  have hpt : bp • tGen = (0 : K2) := K2.ext (by simp [bp, b, tGen]) (by simp [bp, b, tGen])
  have hpu : bp • u = (0 : P0) := by
    change bp • sec' tGen = 0
    rw [← sec'.map_smul, hpt, map_zero]
  have hcp : (bp • u).cp = 1 := by
    simp [bp, b, hu_c0]
  have hcp0 : (bp • u).cp = 0 := by rw [hpu]; rfl
  rw [hcp0] at hcp
  exact zero_ne_one hcp

end Alg

end MO347062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347062.main) := by
  intro hmain
  have hfin : OMA.S_mo_347062.FinDimLE MO347062.Alg 1 :=
    hmain (ZMod 2) MO347062.Alg MO347062.Alg.isReflexive_jacobson
  have hpd1 : CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of MO347062.Alg MO347062.Alg.M3) 1 :=
    hfin MO347062.Alg.M3 ⟨2, MO347062.Alg.pd_M3_le_two⟩
  exact MO347062.Alg.not_pd_M3_le_one hpd1
