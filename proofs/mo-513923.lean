import OMAStatements.S_mo_513923

-- Problem: Infinite semibricks consisting of rigid bricks
-- Upstream: statements/mo-513923.lean (declaration OMA.S_mo_513923.main)
-- Credit: @laurilehtinen
-- Uses: #2564425, #2828083
/-!
# Affirmative solution to MathOverflow 513923 (Infinite semibrick of rigid bricks)

Over ℂ, let K be the 4-dimensional Kronecker algebra and A = K ⊗_ℂ Kᵐᵒᵖ (dimension 16).
For each n : ℕ, let P_n be the preprojective Kronecker module of dimension vector (n, n + 1),
and set M_n = End_ℂ(P_n) as a left A-module via (a ⊗ op b) · f = rho_n(a) ∘ f ∘ rho_n(b).
Indexing by an injection encInt : ℤ → ℕ gives an infinite family of finitely generated
rigid bricks that are pairwise Hom-orthogonal.
-/


namespace RigidBrick513923

/-- The 4-dimensional Kronecker algebra over ℂ with basis e0, e1, x, y. -/
structure Kron where
  e0 : ℂ
  e1 : ℂ
  x : ℂ
  y : ℂ

theorem Kron.ext {a b : Kron} (h0 : a.e0 = b.e0) (h1 : a.e1 = b.e1)
    (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a; cases b; simp only [Kron.mk.injEq]; exact ⟨h0, h1, hx, hy⟩

instance : Zero Kron := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Kron := ⟨⟨1, 1, 0, 0⟩⟩
instance : Add Kron := ⟨fun a b => ⟨a.e0 + b.e0, a.e1 + b.e1, a.x + b.x, a.y + b.y⟩⟩
instance : Neg Kron := ⟨fun a => ⟨-a.e0, -a.e1, -a.x, -a.y⟩⟩
instance : Sub Kron := ⟨fun a b => ⟨a.e0 - b.e0, a.e1 - b.e1, a.x - b.x, a.y - b.y⟩⟩
instance : Mul Kron := ⟨fun a b =>
  ⟨a.e0 * b.e0, a.e1 * b.e1, a.e1 * b.x + a.x * b.e0, a.e1 * b.y + a.y * b.e0⟩⟩
instance : SMul ℂ Kron := ⟨fun c a => ⟨c * a.e0, c * a.e1, c * a.x, c * a.y⟩⟩

@[simp] lemma Kron.zero_e0 : (0 : Kron).e0 = 0 := rfl
@[simp] lemma Kron.zero_e1 : (0 : Kron).e1 = 0 := rfl
@[simp] lemma Kron.zero_x : (0 : Kron).x = 0 := rfl
@[simp] lemma Kron.zero_y : (0 : Kron).y = 0 := rfl
@[simp] lemma Kron.one_e0 : (1 : Kron).e0 = 1 := rfl
@[simp] lemma Kron.one_e1 : (1 : Kron).e1 = 1 := rfl
@[simp] lemma Kron.one_x : (1 : Kron).x = 0 := rfl
@[simp] lemma Kron.one_y : (1 : Kron).y = 0 := rfl
@[simp] lemma Kron.add_e0 (a b : Kron) : (a + b).e0 = a.e0 + b.e0 := rfl
@[simp] lemma Kron.add_e1 (a b : Kron) : (a + b).e1 = a.e1 + b.e1 := rfl
@[simp] lemma Kron.add_x (a b : Kron) : (a + b).x = a.x + b.x := rfl
@[simp] lemma Kron.add_y (a b : Kron) : (a + b).y = a.y + b.y := rfl
@[simp] lemma Kron.neg_e0 (a : Kron) : (-a).e0 = -a.e0 := rfl
@[simp] lemma Kron.neg_e1 (a : Kron) : (-a).e1 = -a.e1 := rfl
@[simp] lemma Kron.neg_x (a : Kron) : (-a).x = -a.x := rfl
@[simp] lemma Kron.neg_y (a : Kron) : (-a).y = -a.y := rfl
@[simp] lemma Kron.sub_e0 (a b : Kron) : (a - b).e0 = a.e0 - b.e0 := rfl
@[simp] lemma Kron.sub_e1 (a b : Kron) : (a - b).e1 = a.e1 - b.e1 := rfl
@[simp] lemma Kron.sub_x (a b : Kron) : (a - b).x = a.x - b.x := rfl
@[simp] lemma Kron.sub_y (a b : Kron) : (a - b).y = a.y - b.y := rfl
@[simp] lemma Kron.mul_e0 (a b : Kron) : (a * b).e0 = a.e0 * b.e0 := rfl
@[simp] lemma Kron.mul_e1 (a b : Kron) : (a * b).e1 = a.e1 * b.e1 := rfl
@[simp] lemma Kron.mul_x (a b : Kron) : (a * b).x = a.e1 * b.x + a.x * b.e0 := rfl
@[simp] lemma Kron.mul_y (a b : Kron) : (a * b).y = a.e1 * b.y + a.y * b.e0 := rfl
@[simp] lemma Kron.smul_e0 (c : ℂ) (a : Kron) : (c • a).e0 = c * a.e0 := rfl
@[simp] lemma Kron.smul_e1 (c : ℂ) (a : Kron) : (c • a).e1 = c * a.e1 := rfl
@[simp] lemma Kron.smul_x (c : ℂ) (a : Kron) : (c • a).x = c * a.x := rfl
@[simp] lemma Kron.smul_y (c : ℂ) (a : Kron) : (c • a).y = c * a.y := rfl

instance : Ring Kron where
  add_assoc a b c := by apply Kron.ext <;> simp [add_assoc]
  zero_add a := by apply Kron.ext <;> simp
  add_zero a := by apply Kron.ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by apply Kron.ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by apply Kron.ext <;> simp
  sub_eq_add_neg a b := by apply Kron.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply Kron.ext <;> simp <;> ring
  one_mul a := by apply Kron.ext <;> simp
  mul_one a := by apply Kron.ext <;> simp
  left_distrib a b c := by apply Kron.ext <;> simp <;> ring
  right_distrib a b c := by apply Kron.ext <;> simp <;> ring
  zero_mul a := by apply Kron.ext <;> simp
  mul_zero a := by apply Kron.ext <;> simp
  npow := npowRec

instance : Algebra ℂ Kron where
  algebraMap :=
    { toFun := fun c => ⟨c, c, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by apply Kron.ext <;> simp
      map_zero' := rfl
      map_add' := fun x y => by apply Kron.ext <;> simp }
  commutes' c a := by apply Kron.ext <;> simp [mul_comm]
  smul_def' c a := by apply Kron.ext <;> simp

def kronEquiv : Kron ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun a := ![a.e0, a.e1, a.x, a.y]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv a := by apply Kron.ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' c a := by ext i; fin_cases i <;> rfl

instance : FiniteDimensional ℂ Kron :=
  LinearEquiv.finiteDimensional kronEquiv.symm

def ke0 : Kron := ⟨1, 0, 0, 0⟩
def ke1 : Kron := ⟨0, 1, 0, 0⟩
def kx : Kron := ⟨0, 0, 1, 0⟩
def ky : Kron := ⟨0, 0, 0, 1⟩

lemma kron_decomp (a : Kron) : a = a.e0 • ke0 + a.e1 • ke1 + a.x • kx + a.y • ky := by
  apply Kron.ext <;> simp [ke0, ke1, kx, ky]

lemma ke0_add_ke1 : ke0 + ke1 = (1 : Kron) := by
  apply Kron.ext <;> simp [ke0, ke1]

lemma ke0_mul_ke0 : ke0 * ke0 = ke0 := by
  apply Kron.ext <;> simp [ke0]

lemma ke1_mul_kx : ke1 * kx = kx := by
  apply Kron.ext <;> simp [ke1, kx]

lemma kx_mul_ke0 : kx * ke0 = kx := by
  apply Kron.ext <;> simp [ke0, kx]

lemma ke1_mul_ky : ke1 * ky = ky := by
  apply Kron.ext <;> simp [ke1, ky]

lemma ky_mul_ke0 : ky * ke0 = ky := by
  apply Kron.ext <;> simp [ke0, ky]

/-- Preprojective Kronecker module P_n of dimension vector (n, n + 1). -/
abbrev P (n : ℕ) : Type := (Fin n → ℂ) × (Fin (n + 1) → ℂ)

abbrev Idx (n : ℕ) : Type := Fin n ⊕ Fin (n + 1)

def basisVec (n : ℕ) : Idx n → P n
  | Sum.inl i => (Pi.single i 1, 0)
  | Sum.inr j => (0, Pi.single j 1)

def coord (n : ℕ) : Idx n → P n →ₗ[ℂ] ℂ
  | Sum.inl i => (LinearMap.proj i).comp (LinearMap.fst ℂ (Fin n → ℂ) (Fin (n + 1) → ℂ))
  | Sum.inr j => (LinearMap.proj j).comp (LinearMap.snd ℂ (Fin n → ℂ) (Fin (n + 1) → ℂ))

lemma coord_basisVec (n : ℕ) (i j : Idx n) :
    coord n i (basisVec n j) = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [coord, basisVec, Pi.single_apply, eq_comm]

lemma p_expand (n : ℕ) (v : P n) :
    v = ∑ i : Idx n, coord n i v • basisVec n i := by
  rcases v with ⟨u, w⟩
  rw [Fintype.sum_sum_type]
  apply Prod.ext
  · ext i
    simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, coord, basisVec,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply,
      Prod.smul_fst, Pi.smul_apply, smul_zero, Finset.sum_const_zero, Pi.zero_apply, add_zero,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  · ext j
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, coord, basisVec,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply,
      Prod.smul_snd, Pi.smul_apply, smul_zero, Finset.sum_const_zero, Pi.zero_apply, zero_add,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]

lemma p_ext_coord {n : ℕ} {v w : P n} (h : ∀ i : Idx n, coord n i v = coord n i w) : v = w := by
  rw [p_expand n v, p_expand n w]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]

/-- First shift map X_n : ℂ^n → ℂ^(n+1). -/
def shiftX (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun u j := if h : j.val < n then u ⟨j.val, h⟩ else 0
  map_add' u v := by ext j; by_cases h : j.val < n <;> simp [h]
  map_smul' c u := by ext j; by_cases h : j.val < n <;> simp [h]

/-- Second shift map Y_n : ℂ^n → ℂ^(n+1). -/
def shiftY (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun u j := if h : 1 ≤ j.val then u ⟨j.val - 1, by omega⟩ else 0
  map_add' u v := by ext j; by_cases h : 1 ≤ j.val <;> simp [h]
  map_smul' c u := by ext j; by_cases h : 1 ≤ j.val <;> simp [h]

/-- Action of the Kronecker algebra on P_n. -/
def rho (n : ℕ) : Kron →ₐ[ℂ] Module.End ℂ (P n) where
  toFun a :=
    { toFun := fun v => (a.e0 • v.1, a.e1 • v.2 + a.x • shiftX n v.1 + a.y • shiftY n v.1)
      map_add' := fun u v => by
        apply Prod.ext
        · simp [smul_add]
        · simp only [Prod.snd_add, Prod.fst_add, map_add, smul_add]; abel
      map_smul' := fun c v => by
        apply Prod.ext
        · ext i; simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        · ext i; simp only [Prod.smul_snd, Prod.smul_fst, map_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply]; ring }
  map_one' := by
    apply LinearMap.ext; intro v
    apply Prod.ext <;> simp
  map_mul' a b := by
    apply LinearMap.ext; intro v
    apply Prod.ext
    · simp [mul_smul]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, Kron.mul_e1, Kron.mul_x,
        Kron.mul_y, map_smul, smul_add, add_smul, mul_smul]
      abel
  map_zero' := by
    apply LinearMap.ext; intro v
    apply Prod.ext <;> simp
  map_add' a b := by
    apply LinearMap.ext; intro v
    apply Prod.ext
    · simp [add_smul]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.snd_add, Kron.add_e1,
        Kron.add_x, Kron.add_y, add_smul]
      abel
  commutes' c := by
    apply LinearMap.ext; intro v
    apply Prod.ext <;> simp [Algebra.algebraMap_eq_smul_one]

@[simp] lemma rho_ke0 (n : ℕ) (p : P n) : rho n ke0 p = (p.1, 0) := by
  simp [rho, ke0]

@[simp] lemma rho_ke1 (n : ℕ) (p : P n) : rho n ke1 p = (0, p.2) := by
  simp [rho, ke1]

@[simp] lemma rho_kx (n : ℕ) (p : P n) : rho n kx p = (0, shiftX n p.1) := by
  simp [rho, kx]

@[simp] lemma rho_ky (n : ℕ) (p : P n) : rho n ky p = (0, shiftY n p.1) := by
  simp [rho, ky]

/-- Block decomposition of any Kronecker intertwiner P_m → P_n. -/
lemma intertwiner_blocks {m n : ℕ} (f : P m →ₗ[ℂ] P n)
    (hf : ∀ a : Kron, f.comp (rho m a) = (rho n a).comp f) :
    (∀ u, (f (u, 0)).2 = 0) ∧
    (∀ v, (f (0, v)).1 = 0) ∧
    (∀ u, (f (0, shiftX m u)).2 = shiftX n (f (u, 0)).1) ∧
    (∀ u, (f (0, shiftY m u)).2 = shiftY n (f (u, 0)).1) := by
  have h0 := fun x => LinearMap.congr_fun (hf ke0) x
  have h1 := fun x => LinearMap.congr_fun (hf ke1) x
  have hx := fun x => LinearMap.congr_fun (hf kx) x
  have hy := fun x => LinearMap.congr_fun (hf ky) x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    have := congrArg Prod.snd (h0 (u, 0))
    simpa using this
  · intro v
    have := congrArg Prod.fst (h1 (0, v))
    simpa using this
  · intro u
    have := congrArg Prod.snd (hx (u, 0))
    simpa using this
  · intro u
    have := congrArg Prod.snd (hy (u, 0))
    simpa using this

lemma shiftX_single (m : ℕ) (c : Fin m) :
    shiftX m (Pi.single c (1 : ℂ)) = Pi.single (⟨c.val, by omega⟩ : Fin (m + 1)) 1 := by
  ext j
  by_cases h : j.val < m
  · simp [shiftX, h, Pi.single_apply, Fin.ext_iff]
  · simp [shiftX, h, Pi.single_apply, Fin.ext_iff]
    omega

lemma shiftY_single (m : ℕ) (c : Fin m) :
    shiftY m (Pi.single c (1 : ℂ)) = Pi.single (⟨c.val + 1, by omega⟩ : Fin (m + 1)) 1 := by
  ext j
  by_cases h : 1 ≤ j.val
  · simp only [shiftY, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte, Pi.single_apply, Fin.ext_iff]
    by_cases h2 : j.val - 1 = c.val
    · have hj : j.val = c.val + 1 := by omega
      simp [hj]
    · have hj : j.val ≠ c.val + 1 := by omega
      simp [h2, hj]
  · have hj : j.val ≠ c.val + 1 := by omega
    simp [shiftY, h, Fin.ext_iff, hj]

lemma intertwiner_diag_const {m n : ℕ} (f : P m →ₗ[ℂ] P n)
    (hf : ∀ a : Kron, f.comp (rho m a) = (rho n a).comp f) :
    let dMat := fun (r : Fin (n + 1)) (c : Fin (m + 1)) => (f (0, Pi.single c 1)).2 r
    let aMat := fun (r : Fin n) (c : Fin m) => (f (Pi.single c 1, 0)).1 r
    (∀ (r : Fin n) (c : Fin m), dMat ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ = aMat r c) ∧
    (∀ (c : Fin m), dMat ⟨n, by omega⟩ ⟨c.val, by omega⟩ = 0) ∧
    (∀ (c : Fin m), dMat ⟨0, by omega⟩ ⟨c.val + 1, by omega⟩ = 0) ∧
    (∀ (r : Fin n) (c : Fin m), dMat ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ = aMat r c) := by
  obtain ⟨_, _, hx, hy⟩ := intertwiner_blocks f hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r c
    have := congrFun (hx (Pi.single c 1)) ⟨r.val, by omega⟩
    rw [shiftX_single] at this
    simpa [shiftX, r.isLt] using this
  · intro c
    have := congrFun (hx (Pi.single c 1)) ⟨n, by omega⟩
    rw [shiftX_single] at this
    simpa [shiftX] using this
  · intro c
    have := congrFun (hy (Pi.single c 1)) ⟨0, by omega⟩
    rw [shiftY_single] at this
    simpa [shiftY] using this
  · intro r c
    have := congrFun (hy (Pi.single c 1)) ⟨r.val + 1, by omega⟩
    rw [shiftY_single] at this
    have h1 : 1 ≤ r.val + 1 := by omega
    simpa [shiftY, h1] using this

lemma diag_shift {m n : ℕ} (dMat : Fin (n + 1) → Fin (m + 1) → ℂ)
    (hstep : ∀ (r : Fin n) (c : Fin m),
      dMat ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ =
      dMat ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) :
    ∀ k r c (hr : r + k ≤ n) (hc : c + k ≤ m),
      dMat ⟨r + k, by omega⟩ ⟨c + k, by omega⟩ = dMat ⟨r, by omega⟩ ⟨c, by omega⟩ := by
  intro k
  induction k with
  | zero => intro r c hr hc; rfl
  | succ k ih =>
    intro r c hr hc
    have h1 := hstep ⟨r + k, by omega⟩ ⟨c + k, by omega⟩
    have h2 := ih r c (by omega) (by omega)
    simpa [Nat.add_assoc] using h1.trans h2

theorem hom_K_zero {m n : ℕ} (hmn : n < m) (f : P m →ₗ[ℂ] P n)
    (hf : ∀ a : Kron, f.comp (rho m a) = (rho n a).comp f) : f = 0 := by
  obtain ⟨h0, h1, _, _⟩ := intertwiner_blocks f hf
  obtain ⟨hda, hbot, htop, hda'⟩ := intertwiner_diag_const f hf
  set dMat : Fin (n + 1) → Fin (m + 1) → ℂ := fun r c => (f (0, Pi.single c 1)).2 r
  set aMat : Fin n → Fin m → ℂ := fun r c => (f (Pi.single c 1, 0)).1 r
  have hstep : ∀ (r : Fin n) (c : Fin m),
      dMat ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ =
      dMat ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ := fun r c => (hda' r c).trans (hda r c).symm
  have hd_zero : ∀ r c, dMat r c = 0 := by
    intro r c
    have hrlt : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
    have hclt : c.val ≤ m := Nat.lt_succ_iff.mp c.isLt
    by_cases hrc : r.val < c.val
    · have hsh := diag_shift dMat hstep r.val 0 (c.val - r.val) (by omega) (by omega)
      have htop' := htop ⟨c.val - r.val - 1, by omega⟩
      have heq : (⟨0 + r.val, by omega⟩ : Fin (n + 1)) = r := Fin.ext (by dsimp; omega)
      have heqc : (⟨c.val - r.val + r.val, by omega⟩ : Fin (m + 1)) = c := Fin.ext (by dsimp; omega)
      have heqc0 : (⟨c.val - r.val - 1 + 1, by omega⟩ : Fin (m + 1)) =
          ⟨c.val - r.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← heq, ← heqc, hsh, ← heqc0, htop']
    · have hsh := diag_shift dMat hstep (n - r.val) r.val c.val (by omega) (by omega)
      have hbot' := hbot ⟨c.val + (n - r.val), by omega⟩
      have hr' : (⟨r.val + (n - r.val), by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← hsh, hr', hbot']
  have ha_zero : ∀ r c, aMat r c = 0 := fun r c => (hda r c).symm.trans (hd_zero _ _)
  apply LinearMap.ext; intro v
  apply Prod.ext
  · rw [p_expand m v, map_sum, LinearMap.zero_apply]
    simp only [Prod.fst_sum, Prod.fst_zero]
    apply Finset.sum_eq_zero
    intro i _
    cases i with
    | inl c =>
      simp only [basisVec, map_smul, Prod.smul_fst]
      have : (f (Pi.single c 1, 0)).1 = 0 := by ext r; exact ha_zero r c
      simp [this]
    | inr c =>
      simp only [basisVec, map_smul, Prod.smul_fst, h1, smul_zero]
  · rw [p_expand m v, map_sum, LinearMap.zero_apply]
    simp only [Prod.snd_sum, Prod.snd_zero]
    apply Finset.sum_eq_zero
    intro i _
    cases i with
    | inl c =>
      simp only [basisVec, map_smul, Prod.smul_snd, h0, smul_zero]
    | inr c =>
      simp only [basisVec, map_smul, Prod.smul_snd]
      have : (f (0, Pi.single c 1)).2 = 0 := by ext r; exact hd_zero r c
      simp [this]

theorem end_K_scalar {n : ℕ} (f : P n →ₗ[ℂ] P n)
    (hf : ∀ a : Kron, f.comp (rho n a) = (rho n a).comp f) :
    ∃ lam : ℂ, f = lam • LinearMap.id := by
  obtain ⟨h0, h1, _, _⟩ := intertwiner_blocks f hf
  obtain ⟨hda, hbot, htop, hda'⟩ := intertwiner_diag_const f hf
  set dMat : Fin (n + 1) → Fin (n + 1) → ℂ := fun r c => (f (0, Pi.single c 1)).2 r
  set aMat : Fin n → Fin n → ℂ := fun r c => (f (Pi.single c 1, 0)).1 r
  set lam : ℂ := dMat ⟨0, by omega⟩ ⟨0, by omega⟩
  have hstep : ∀ (r c : Fin n),
      dMat ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ =
      dMat ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ := fun r c => (hda' r c).trans (hda r c).symm
  have hd_eq : ∀ r c, dMat r c = if r = c then lam else 0 := by
    intro r c
    have hrlt : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
    have hclt : c.val ≤ n := Nat.lt_succ_iff.mp c.isLt
    rcases lt_trichotomy r.val c.val with hlt | heq | hgt
    · have hne : r ≠ c := fun h => by subst h; exact lt_irrefl _ hlt
      simp only [hne, ↓reduceIte]
      have hsh := diag_shift dMat hstep r.val 0 (c.val - r.val) (by omega) (by omega)
      have htop' := htop ⟨c.val - r.val - 1, by omega⟩
      have hr' : (⟨0 + r.val, by omega⟩ : Fin (n + 1)) = r := Fin.ext (by dsimp; omega)
      have hc' : (⟨c.val - r.val + r.val, by omega⟩ : Fin (n + 1)) = c := Fin.ext (by dsimp; omega)
      have hc0 : (⟨c.val - r.val - 1 + 1, by omega⟩ : Fin (n + 1)) =
          ⟨c.val - r.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hr', ← hc', hsh, ← hc0, htop']
    · have hrc : r = c := Fin.ext heq
      subst hrc
      simp only [↓reduceIte]
      have hsh := diag_shift dMat hstep r.val 0 0 (by omega) (by omega)
      have hr' : (⟨0 + r.val, by omega⟩ : Fin (n + 1)) = r := Fin.ext (by dsimp; omega)
      rw [← hr', hsh]
    · have hne : r ≠ c := fun h => by subst h; exact lt_irrefl _ hgt
      simp only [hne, ↓reduceIte]
      have hsh := diag_shift dMat hstep (n - r.val) r.val c.val (by omega) (by omega)
      have hbot' := hbot ⟨c.val + (n - r.val), by omega⟩
      have hr' : (⟨r.val + (n - r.val), by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← hsh, hr', hbot']
  have ha_eq : ∀ r c, aMat r c = if r = c then lam else 0 := by
    intro r c
    rw [← hda r c, hd_eq]
    simp [Fin.ext_iff]
  refine ⟨lam, ?_⟩
  apply LinearMap.ext; intro v
  apply Prod.ext
  · ext r
    conv_lhs => rw [p_expand n v]
    rw [map_sum, LinearMap.smul_apply, LinearMap.id_apply]
    simp only [map_smul, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_sum_type]
    have h2 : ∑ j : Fin (n + 1), coord n (Sum.inr j) v * (f (basisVec n (Sum.inr j))).1 r = 0 := by
      apply Finset.sum_eq_zero; intro j _; simp [basisVec, h1]
    rw [h2, add_zero]
    trans ∑ c : Fin n, v.1 c * aMat r c
    · apply Finset.sum_congr rfl; intro c _
      simp [coord, basisVec, aMat]
    · simp [ha_eq, mul_comm]
  · ext r
    conv_lhs => rw [p_expand n v]
    rw [map_sum, LinearMap.smul_apply, LinearMap.id_apply]
    simp only [map_smul, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_sum_type]
    have h1' : ∑ i : Fin n, coord n (Sum.inl i) v * (f (basisVec n (Sum.inl i))).2 r = 0 := by
      apply Finset.sum_eq_zero; intro i _; simp [basisVec, h0]
    rw [h1', zero_add]
    trans ∑ c : Fin (n + 1), v.2 c * dMat r c
    · apply Finset.sum_congr rfl; intro c _
      simp [coord, basisVec, dMat]
    · simp [hd_eq, mul_comm]

/-- A ℂ-linear derivation Kron → End_ℂ(P_n). -/
def IsKronDeriv (n : ℕ) (d : Kron →ₗ[ℂ] Module.End ℂ (P n)) : Prop :=
  ∀ a b : Kron, d (a * b) = rho n a ∘ₗ d b + d a ∘ₗ rho n b

/-- Out-of-bounds-padded entry accessor (avoids dependent Fin casts in sums). -/
def padMat (n : ℕ) (M : Fin (n + 1) → Fin n → ℂ) (r c : ℕ) : ℂ :=
  if h : r < n + 1 ∧ c < n then M ⟨r, h.1⟩ ⟨c, h.2⟩ else 0

lemma padMat_eq (n : ℕ) (M : Fin (n + 1) → Fin n → ℂ) (r : Fin (n + 1)) (c : Fin n) :
    padMat n M r.val c.val = M r c := by
  simp [padMat, r.isLt, c.isLt]

/-- Explicit telescoping matrix helper for inner derivations of Kron on P_n. -/
def kronDerivD (n : ℕ) (u v : ℕ → ℕ → ℂ) (r c : ℕ) : ℂ :=
  if r < c then
    -v 0 (c - r - 1) + ∑ k ∈ Finset.range r, (u k (c - r + k) - v (k + 1) (c - r + k))
  else if r = c then
    ∑ k ∈ Finset.range r, (u k k - v (k + 1) k)
  else
    -u n (c + (n - r)) - ∑ k ∈ Finset.range (n - r), (u (r + k) (c + k) - v (r + k + 1) (c + k))

lemma kronDerivD_bot (n : ℕ) (u v : ℕ → ℕ → ℂ) (c : ℕ) (hc : c < n) :
    kronDerivD n u v n c = -u n c := by
  have h1 : ¬ (n < c) := by omega
  have h2 : ¬ (n = c) := by omega
  simp [kronDerivD, h1, h2]

lemma kronDerivD_top (n : ℕ) (u v : ℕ → ℕ → ℂ) (c : ℕ) :
    kronDerivD n u v 0 (c + 1) = -v 0 c := by
  simp [kronDerivD]

lemma kronDerivD_step (n : ℕ) (u v : ℕ → ℕ → ℂ) (r c : ℕ) (hr : r < n) :
    kronDerivD n u v (r + 1) (c + 1) - kronDerivD n u v r c = u r c - v (r + 1) c := by
  rcases lt_trichotomy r c with hlt | heq | hgt
  · have hlt' : r + 1 < c + 1 := by omega
    simp only [kronDerivD, hlt, hlt', ↓reduceIte]
    have hdiff : c + 1 - (r + 1) = c - r := by omega
    rw [hdiff, Finset.sum_range_succ]
    have hcr : c - r + r = c := by omega
    rw [hcr]
    ring
  · subst heq
    simp only [kronDerivD, lt_irrefl, ↓reduceIte]
    rw [Finset.sum_range_succ]
    ring
  · have hlt1 : ¬ (r < c) := by omega
    have hlt2 : ¬ (r + 1 < c + 1) := by omega
    have heq1 : ¬ (r = c) := by omega
    have heq2 : ¬ (r + 1 = c + 1) := by omega
    simp only [kronDerivD, hlt1, hlt2, heq1, heq2, ↓reduceIte]
    have hlen : n - r = (n - (r + 1)) + 1 := by omega
    have hbot : c + 1 + (n - (r + 1)) = c + (n - r) := by omega
    rw [hbot, hlen, Finset.sum_range_succ']
    have hsum :
        ∑ k ∈ Finset.range (n - (r + 1)),
          (u (r + (k + 1)) (c + (k + 1)) - v (r + (k + 1) + 1) (c + (k + 1))) =
        ∑ k ∈ Finset.range (n - (r + 1)),
          (u (r + 1 + k) (c + 1 + k) - v (r + 1 + k + 1) (c + 1 + k)) := by
      apply Finset.sum_congr rfl; intro k _
      have ha : r + (k + 1) = r + 1 + k := by omega
      have hb : c + (k + 1) = c + 1 + k := by omega
      rw [ha, hb]
    rw [hsum]
    simp only [Nat.add_zero]
    ring

theorem inner_deriv_kron (n : ℕ) (d : Kron →ₗ[ℂ] Module.End ℂ (P n))
    (hd : IsKronDeriv n d) :
    ∃ T : Module.End ℂ (P n), ∀ a : Kron, d a = rho n a ∘ₗ T - T ∘ₗ rho n a := by
  set T0 : Module.End ℂ (P n) := rho n ke0 ∘ₗ d ke0 - d ke0 ∘ₗ rho n ke0
  set d' : Kron →ₗ[ℂ] Module.End ℂ (P n) :=
    { toFun := fun a => d a - (rho n a ∘ₗ T0 - T0 ∘ₗ rho n a)
      map_add' := fun a b => by
        simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]; abel
      map_smul' := fun c a => by
        simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply, smul_sub] }
  have hd'_deriv : IsKronDeriv n d' := by
    intro a b
    apply LinearMap.ext; intro v
    have h := LinearMap.congr_fun (hd a b) v
    simp only [d', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, map_mul, map_sub, Module.End.mul_apply] at h ⊢
    rw [h]
    abel
  have hd_e0_idemp : d ke0 = rho n ke0 ∘ₗ d ke0 + d ke0 ∘ₗ rho n ke0 := by
    have := hd ke0 ke0
    rwa [ke0_mul_ke0] at this
  have hd_e0_sandwich : rho n ke0 ∘ₗ d ke0 ∘ₗ rho n ke0 = 0 := by
    have h2 : rho n ke0 ∘ₗ rho n ke0 = rho n ke0 := by
      rw [← Module.End.mul_eq_comp, ← map_mul, ke0_mul_ke0]
    have h3 : rho n ke0 ∘ₗ d ke0 ∘ₗ rho n ke0 =
        rho n ke0 ∘ₗ d ke0 ∘ₗ rho n ke0 + rho n ke0 ∘ₗ d ke0 ∘ₗ rho n ke0 := by
      calc rho n ke0 ∘ₗ d ke0 ∘ₗ rho n ke0
          = rho n ke0 ∘ₗ (rho n ke0 ∘ₗ d ke0 + d ke0 ∘ₗ rho n ke0) ∘ₗ rho n ke0 := by
            rw [← hd_e0_idemp]
        _ = (rho n ke0 ∘ₗ rho n ke0) ∘ₗ d ke0 ∘ₗ rho n ke0 +
              rho n ke0 ∘ₗ d ke0 ∘ₗ (rho n ke0 ∘ₗ rho n ke0) := by
            apply LinearMap.ext; intro v; simp [LinearMap.comp_apply, map_add]
        _ = rho n ke0 ∘ₗ d ke0 ∘ₗ rho n ke0 + rho n ke0 ∘ₗ d ke0 ∘ₗ rho n ke0 := by
            rw [h2]
    apply LinearMap.ext; intro v
    have hv := LinearMap.congr_fun h3 v
    simp only [LinearMap.add_apply, LinearMap.zero_apply] at hv ⊢
    exact add_eq_left.mp hv.symm
  have hd'_e0 : d' ke0 = 0 := by
    have h2 : rho n ke0 ∘ₗ rho n ke0 = rho n ke0 := by
      rw [← Module.End.mul_eq_comp, ← map_mul, ke0_mul_ke0]
    have hcomm : rho n ke0 ∘ₗ T0 - T0 ∘ₗ rho n ke0 = d ke0 := by
      apply LinearMap.ext; intro v
      have hmid := LinearMap.congr_fun hd_e0_sandwich v
      have hid := LinearMap.congr_fun hd_e0_idemp v
      have h2v := LinearMap.congr_fun h2
      simp only [T0, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.zero_apply, map_sub] at hmid hid h2v ⊢
      rw [h2v (d ke0 v), h2v v, hmid, sub_zero, zero_sub, sub_neg_eq_add, ← hid]
    simp [d', hcomm]
  have hd'_one : d' 1 = 0 := by
    have h1 := hd'_deriv 1 1
    rw [mul_one] at h1
    apply LinearMap.ext; intro v
    have hv := LinearMap.congr_fun h1 v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_one, Module.End.one_apply,
      LinearMap.zero_apply] at hv ⊢
    exact add_eq_left.mp hv.symm
  have hd'_e1 : d' ke1 = 0 := by
    have hsum : d' ke0 + d' ke1 = 0 := by
      rw [← map_add, ke0_add_ke1, hd'_one]
    rw [hd'_e0, zero_add] at hsum
    exact hsum
  have hd'_kx_block : ∀ u v, d' kx (u, v) = (0, (d' kx (u, 0)).2) := by
    intro u v
    have h1 : d' kx = rho n ke1 ∘ₗ d' kx ∘ₗ rho n ke0 := by
      have ha := hd'_deriv ke1 kx
      rw [ke1_mul_kx, hd'_e1, LinearMap.zero_comp, add_zero] at ha
      have hb := hd'_deriv kx ke0
      rw [kx_mul_ke0, hd'_e0, LinearMap.comp_zero, zero_add] at hb
      calc d' kx = rho n ke1 ∘ₗ d' kx := ha
        _ = rho n ke1 ∘ₗ (d' kx ∘ₗ rho n ke0) := by rw [← hb]
    have := LinearMap.congr_fun h1 (u, v)
    simpa [LinearMap.comp_apply] using this
  have hd'_ky_block : ∀ u v, d' ky (u, v) = (0, (d' ky (u, 0)).2) := by
    intro u v
    have h1 : d' ky = rho n ke1 ∘ₗ d' ky ∘ₗ rho n ke0 := by
      have ha := hd'_deriv ke1 ky
      rw [ke1_mul_ky, hd'_e1, LinearMap.zero_comp, add_zero] at ha
      have hb := hd'_deriv ky ke0
      rw [ky_mul_ke0, hd'_e0, LinearMap.comp_zero, zero_add] at hb
      calc d' ky = rho n ke1 ∘ₗ d' ky := ha
        _ = rho n ke1 ∘ₗ (d' ky ∘ₗ rho n ke0) := by rw [← hb]
    have := LinearMap.congr_fun h1 (u, v)
    simpa [LinearMap.comp_apply] using this
  set uMat : Fin (n + 1) → Fin n → ℂ := fun r c => (d' kx (Pi.single c 1, 0)).2 r
  set vMat : Fin (n + 1) → Fin n → ℂ := fun r c => (d' ky (Pi.single c 1, 0)).2 r
  set uP : ℕ → ℕ → ℂ := padMat n uMat
  set vP : ℕ → ℕ → ℂ := padMat n vMat
  set dMat : Fin (n + 1) → Fin (n + 1) → ℂ := fun r c => kronDerivD n uP vP r.val c.val
  set aMat : Fin n → Fin n → ℂ := fun r c =>
    kronDerivD n uP vP r.val c.val + uMat ⟨r.val, by omega⟩ c
  let A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun u r => ∑ c : Fin n, aMat r c * u c
      map_add' := fun u w => by ext r; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s u => by
        ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _; ring }
  let D : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    { toFun := fun v r => ∑ c : Fin (n + 1), dMat r c * v c
      map_add' := fun v w => by ext r; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s v => by
        ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _; ring }
  let T1 : Module.End ℂ (P n) :=
    { toFun := fun p => (A p.1, D p.2)
      map_add' := fun p q => by simp [map_add]
      map_smul' := fun s p => by simp [map_smul] }
  have hT1_e0 : rho n ke0 ∘ₗ T1 - T1 ∘ₗ rho n ke0 = d' ke0 := by
    rw [hd'_e0]; apply LinearMap.ext; rintro ⟨u, v⟩; apply Prod.ext <;> simp [T1]
  have hT1_e1 : rho n ke1 ∘ₗ T1 - T1 ∘ₗ rho n ke1 = d' ke1 := by
    rw [hd'_e1]; apply LinearMap.ext; rintro ⟨u, v⟩; apply Prod.ext <;> simp [T1]
  have hT1_kx : rho n kx ∘ₗ T1 - T1 ∘ₗ rho n kx = d' kx := by
    apply LinearMap.ext; rintro ⟨u, v⟩; apply Prod.ext
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, rho_kx, T1, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.fst_sub, map_zero, sub_zero]
      rw [hd'_kx_block]
    · ext r
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, rho_kx, T1, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.snd_sub, Pi.sub_apply]
      rw [hd'_kx_block u v]
      have hu : (u, (0 : Fin (n + 1) → ℂ)) = ∑ c : Fin n, u c • (Pi.single c 1, 0) := by
        apply Prod.ext
        · ext i
          simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
            smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero]
      rw [hu, map_sum]
      simp only [Prod.snd_sum, map_smul, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      have hDX : D (shiftX n u) r = ∑ c : Fin n, kronDerivD n uP vP r.val c.val * u c := by
        simp only [D, LinearMap.coe_mk, AddHom.coe_mk, shiftX, dMat]
        rw [Fin.sum_univ_castSucc]
        have hlast : kronDerivD n uP vP r.val (Fin.last n).val *
            (if h : (Fin.last n).val < n then u ⟨_, h⟩ else 0) = 0 := by
          simp
        rw [hlast, add_zero]
        apply Finset.sum_congr rfl; intro c _; simp [c.isLt]
      rw [hDX]
      by_cases hr : r.val < n
      · simp only [shiftX, hr, ↓reduceDIte, A, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro c _
        simp only [aMat, uMat]
        have hr' : (⟨r.val, by omega⟩ : Fin (n + 1)) = r := Fin.ext rfl
        rw [hr']
        ring
      · have hrn : r.val = n := by omega
        have hr' : r = ⟨n, by omega⟩ := Fin.ext hrn
        simp only [shiftX, LinearMap.coe_mk, AddHom.coe_mk, hr, ↓reduceDIte, zero_sub,
          ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro c _
        rw [hrn, kronDerivD_bot n uP vP c.val c.isLt]
        have hup : uP n c.val = uMat r c := by
          rw [hr']; exact padMat_eq n uMat ⟨n, by omega⟩ c
        rw [hup]
        simp only [uMat]
        ring
  have hT1_ky : rho n ky ∘ₗ T1 - T1 ∘ₗ rho n ky = d' ky := by
    apply LinearMap.ext; rintro ⟨u, v⟩; apply Prod.ext
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, rho_ky, T1, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.fst_sub, map_zero, sub_zero]
      rw [hd'_ky_block]
    · ext r
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, rho_ky, T1, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.snd_sub, Pi.sub_apply]
      rw [hd'_ky_block u v]
      have hu : (u, (0 : Fin (n + 1) → ℂ)) = ∑ c : Fin n, u c • (Pi.single c 1, 0) := by
        apply Prod.ext
        · ext i
          simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
            smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero]
      rw [hu, map_sum]
      simp only [Prod.snd_sum, map_smul, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      have hDY : D (shiftY n u) r = ∑ c : Fin n, kronDerivD n uP vP r.val (c.val + 1) * u c := by
        simp only [D, LinearMap.coe_mk, AddHom.coe_mk, shiftY, dMat]
        rw [Fin.sum_univ_succ]
        have h0 : ¬ (1 ≤ (0 : Fin (n + 1)).val) := by simp
        simp only [h0, ↓reduceDIte, mul_zero, zero_add]
        apply Finset.sum_congr rfl; intro c _
        simp only [Fin.val_succ, Nat.add_sub_cancel]
        have hpos : 1 ≤ c.val + 1 := by omega
        simp only [hpos, ↓reduceDIte]
      rw [hDY]
      by_cases hr : 1 ≤ r.val
      · simp only [shiftY, LinearMap.coe_mk, AddHom.coe_mk, hr, ↓reduceDIte, A]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro c _
        have hr1 : r.val - 1 < n := by omega
        have hst := kronDerivD_step n uP vP (r.val - 1) c.val hr1
        have hrr : r.val - 1 + 1 = r.val := by omega
        rw [hrr] at hst
        have hu1 : uP (r.val - 1) c.val = uMat ⟨r.val - 1, by omega⟩ c :=
          padMat_eq n uMat ⟨r.val - 1, by omega⟩ c
        have hv1 : vP r.val c.val = vMat r c := padMat_eq n vMat r c
        rw [hu1, hv1] at hst
        simp only [aMat, vMat] at hst ⊢
        linear_combination -u c * hst
      · have hr0 : r.val = 0 := by omega
        have hr' : r = ⟨0, by omega⟩ := Fin.ext hr0
        simp only [shiftY, LinearMap.coe_mk, AddHom.coe_mk, hr, ↓reduceDIte, zero_sub,
          ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro c _
        rw [hr0, kronDerivD_top n uP vP c.val]
        have hvp : vP 0 c.val = vMat r c := by
          rw [hr']; exact padMat_eq n vMat ⟨0, by omega⟩ c
        rw [hvp]
        simp only [vMat]
        ring
  refine ⟨T0 + T1, fun a => ?_⟩
  have hd'_eq : d' a = rho n a ∘ₗ T1 - T1 ∘ₗ rho n a := by
    rw [kron_decomp a]
    simp only [map_add, map_smul, LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
      LinearMap.comp_smul, ← hT1_e0, ← hT1_e1, ← hT1_kx, ← hT1_ky]
    apply LinearMap.ext; intro v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_sub]
    abel
  have hdef : d' a = d a - (rho n a ∘ₗ T0 - T0 ∘ₗ rho n a) := rfl
  rw [hdef] at hd'_eq
  apply LinearMap.ext; intro v
  have hv := LinearMap.congr_fun hd'_eq v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add] at hv ⊢
  apply Prod.ext
  · have h1 := congrArg Prod.fst hv
    simp only [Prod.fst_sub, Prod.fst_add] at h1 ⊢
    ext i; have := congrFun h1 i; simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; linear_combination this
  · have h2 := congrArg Prod.snd hv
    simp only [Prod.snd_sub, Prod.snd_add] at h2 ⊢
    ext i; have := congrFun h2 i; simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; linear_combination this

end RigidBrick513923

open scoped TensorProduct

namespace RigidBrick513923

/-- The 16-dimensional algebra A = Kron ⊗_ℂ Kronᵐᵒᵖ. -/
abbrev A : Type := Kron ⊗[ℂ] Kronᵐᵒᵖ

instance : FiniteDimensional ℂ Kronᵐᵒᵖ :=
  LinearEquiv.finiteDimensional (MulOpposite.opLinearEquiv ℂ (M := Kron))

instance : FiniteDimensional ℂ A := inferInstance

/-- Module M_n = End_ℂ(P_n). -/
abbrev M (n : ℕ) : Type := Module.End ℂ (P n)

/-- Left Kronecker action on M_n: a · f = rho(a) ∘ f. -/
def leftAct (n : ℕ) : Kron →ₐ[ℂ] Module.End ℂ (M n) where
  toFun a :=
    { toFun := fun f => rho n a ∘ₗ f
      map_add' := fun f g => LinearMap.comp_add _ _ _
      map_smul' := fun c f => LinearMap.comp_smul _ _ _ }
  map_one' := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro v
    simp [LinearMap.comp_apply]
  map_mul' a b := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro v
    simp [LinearMap.comp_apply, map_mul]
  map_zero' := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro v
    simp
  map_add' a b := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro v
    simp [LinearMap.comp_apply, map_add]
  commutes' c := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro v
    simp [Algebra.algebraMap_eq_smul_one, LinearMap.comp_apply]

/-- Right Kronecker action on M_n: op(b) · f = f ∘ rho(b). -/
def rightAct (n : ℕ) : Kronᵐᵒᵖ →ₐ[ℂ] Module.End ℂ (M n) where
  toFun b :=
    { toFun := fun f => f ∘ₗ rho n b.unop
      map_add' := fun f g => LinearMap.add_comp _ _ _
      map_smul' := fun c f => LinearMap.smul_comp _ _ _ }
  map_one' := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro v
    simp [LinearMap.comp_apply]
  map_mul' b1 b2 := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro v
    simp [LinearMap.comp_apply, map_mul]
  map_zero' := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro v
    simp
  map_add' b1 b2 := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro v
    simp [LinearMap.comp_apply, map_add]
  commutes' c := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro v
    simp [Algebra.algebraMap_eq_smul_one, LinearMap.comp_apply]

lemma leftAct_rightAct_comm (n : ℕ) (a : Kron) (b : Kronᵐᵒᵖ) :
    Commute (leftAct n a) (rightAct n b) := by
  change leftAct n a * rightAct n b = rightAct n b * leftAct n a
  apply LinearMap.ext; intro f; apply LinearMap.ext; intro v
  simp [leftAct, rightAct, Module.End.mul_apply, LinearMap.comp_apply]

/-- Algebra representation A →ₐ[ℂ] End_ℂ(M_n). -/
noncomputable def actA (n : ℕ) : A →ₐ[ℂ] Module.End ℂ (M n) :=
  Algebra.TensorProduct.lift (leftAct n) (rightAct n) (leftAct_rightAct_comm n)

/-- Left A-module instance on M_n. -/
noncomputable abbrev moduleM (n : ℕ) : Module A (M n) :=
  Module.compHom (M n) (actA n).toRingHom

lemma actA_tmul (n : ℕ) (a : Kron) (b : Kronᵐᵒᵖ) (f : M n) :
    actA n (a ⊗ₜ[ℂ] b) f = rho n a ∘ₗ f ∘ₗ rho n b.unop := by
  simp [actA, leftAct, rightAct, Module.End.mul_apply]

lemma actA_left (n : ℕ) (a : Kron) (f : M n) :
    actA n (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) f = rho n a ∘ₗ f := by
  rw [actA_tmul]
  apply LinearMap.ext; intro v; simp [LinearMap.comp_apply]

lemma actA_right (n : ℕ) (b : Kron) (f : M n) :
    actA n ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) f = f ∘ₗ rho n b := by
  rw [actA_tmul]
  apply LinearMap.ext; intro v; simp [LinearMap.comp_apply]

lemma isScalarTower_M (n : ℕ) :
    @IsScalarTower ℂ A (M n) _ (moduleM n).toSMul _ := by
  let : Module A (M n) := moduleM n
  refine ⟨fun c z f => ?_⟩
  change actA n (c • z) f = c • actA n z f
  rw [map_smul]; rfl

lemma finite_M (n : ℕ) : @Module.Finite A (M n) _ _ (moduleM n) := by
  let : Module A (M n) := moduleM n
  have : IsScalarTower ℂ A (M n) := isScalarTower_M n
  exact Module.Finite.of_restrictScalars_finite ℂ A (M n)

lemma nontrivial_M (n : ℕ) : Nontrivial (M n) := by
  refine ⟨⟨LinearMap.id, 0, ?_⟩⟩
  intro h
  have hv := LinearMap.congr_fun h (basisVec n (Sum.inr ⟨0, Nat.zero_lt_succ n⟩))
  have hc := congrArg (coord n (Sum.inr ⟨0, Nat.zero_lt_succ n⟩)) hv
  simp [coord_basisVec] at hc

/-- Rank-1 operator u ⊗ φ : x ↦ φ(x) • u in M_n. -/
def rankOne {n : ℕ} (u : P n) (φ : P n →ₗ[ℂ] ℂ) : M n :=
  φ.smulRight u

@[simp] lemma rankOne_apply {n : ℕ} (u : P n) (φ : P n →ₗ[ℂ] ℂ) (x : P n) :
    rankOne u φ x = φ x • u := rfl

lemma rankOne_add_left {n : ℕ} (u1 u2 : P n) (φ : P n →ₗ[ℂ] ℂ) :
    rankOne (u1 + u2) φ = rankOne u1 φ + rankOne u2 φ := by
  apply LinearMap.ext; intro x; simp [smul_add]

lemma rankOne_smul_left {n : ℕ} (c : ℂ) (u : P n) (φ : P n →ₗ[ℂ] ℂ) :
    rankOne (c • u) φ = c • rankOne u φ := by
  apply LinearMap.ext; intro x
  simp only [rankOne_apply, LinearMap.smul_apply]
  rw [smul_comm]

lemma rankOne_add_right {n : ℕ} (u : P n) (φ1 φ2 : P n →ₗ[ℂ] ℂ) :
    rankOne u (φ1 + φ2) = rankOne u φ1 + rankOne u φ2 := by
  apply LinearMap.ext; intro x; simp [add_smul]

lemma rankOne_smul_right {n : ℕ} (c : ℂ) (u : P n) (φ : P n →ₗ[ℂ] ℂ) :
    rankOne u (c • φ) = c • rankOne u φ := by
  apply LinearMap.ext; intro x; simp [mul_smul]

lemma actA_left_rankOne (n : ℕ) (a : Kron) (u : P n) (φ : P n →ₗ[ℂ] ℂ) :
    actA n (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) (rankOne u φ) = rankOne (rho n a u) φ := by
  rw [actA_left]
  apply LinearMap.ext; intro x; simp [LinearMap.comp_apply, map_smul]

lemma actA_right_rankOne (n : ℕ) (b : Kron) (u : P n) (φ : P n →ₗ[ℂ] ℂ) :
    actA n ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) (rankOne u φ) = rankOne u (φ.comp (rho n b)) := by
  rw [actA_right]
  apply LinearMap.ext; intro x; simp [LinearMap.comp_apply]

lemma end_expand (n : ℕ) (f : M n) :
    f = ∑ i : Idx n, rankOne (f (basisVec n i)) (coord n i) := by
  apply LinearMap.ext; intro v
  conv_lhs => rw [p_expand n v]
  rw [map_sum]
  simp only [LinearMap.sum_apply, rankOne_apply, map_smul]

lemma dual_expand (n : ℕ) (φ : P n →ₗ[ℂ] ℂ) :
    φ = ∑ i : Idx n, φ (basisVec n i) • coord n i := by
  apply LinearMap.ext; intro v
  conv_lhs => rw [p_expand n v]
  rw [map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm]

/-- Left-intertwiner slice u ↦ Φ(u ⊗ φ)(w) is a Kronecker intertwiner P_m → P_n. -/
def leftSlice {m n : ℕ} (Φ : M m →ₗ[ℂ] M n) (φ : P m →ₗ[ℂ] ℂ) (w : P n) : P m →ₗ[ℂ] P n where
  toFun u := Φ (rankOne u φ) w
  map_add' u1 u2 := by rw [rankOne_add_left, map_add]; rfl
  map_smul' c u := by rw [rankOne_smul_left, map_smul]; rfl

lemma leftSlice_intertwines {m n : ℕ} (Φ : M m →ₗ[ℂ] M n)
    (hL : ∀ (a : Kron) (f : M m), Φ (actA m (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) f) =
      actA n (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) (Φ f))
    (φ : P m →ₗ[ℂ] ℂ) (w : P n) (a : Kron) :
    (leftSlice Φ φ w).comp (rho m a) = (rho n a).comp (leftSlice Φ φ w) := by
  apply LinearMap.ext; intro u
  simp only [LinearMap.comp_apply, leftSlice, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← actA_left_rankOne, hL, actA_left]
  rfl

/-- Right-intertwiner dual slice β_{u, μ} : P_n → P_m. -/
def rightSlice {m n : ℕ} (Φ : M m →ₗ[ℂ] M n) (u : P m) (μ : P n →ₗ[ℂ] ℂ) : P n →ₗ[ℂ] P m where
  toFun w := ∑ i : Idx m, μ (Φ (rankOne u (coord m i)) w) • basisVec m i
  map_add' w1 w2 := by
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma dual_rightSlice {m n : ℕ} (Φ : M m →ₗ[ℂ] M n) (u : P m)
    (μ : P n →ₗ[ℂ] ℂ) (φ : P m →ₗ[ℂ] ℂ) (w : P n) :
    φ (rightSlice Φ u μ w) = μ (Φ (rankOne u φ) w) := by
  simp only [rightSlice, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul]
  conv_rhs => rw [dual_expand m φ]
  have hr : rankOne u (∑ i : Idx m, φ (basisVec m i) • coord m i) =
      ∑ i : Idx m, φ (basisVec m i) • rankOne u (coord m i) := by
    apply LinearMap.ext; intro x
    simp only [rankOne_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_smul, mul_smul]
  rw [hr, map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul, mul_comm]

lemma rightSlice_intertwines {m n : ℕ} (Φ : M m →ₗ[ℂ] M n)
    (hR : ∀ (b : Kron) (f : M m), Φ (actA m ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) f) =
      actA n ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) (Φ f))
    (u : P m) (μ : P n →ₗ[ℂ] ℂ) (b : Kron) :
    (rightSlice Φ u μ).comp (rho n b) = (rho m b).comp (rightSlice Φ u μ) := by
  apply LinearMap.ext; intro w
  apply p_ext_coord; intro j
  simp only [LinearMap.comp_apply]
  rw [dual_rightSlice]
  have h1 : μ (Φ (rankOne u (coord m j)) (rho n b w)) =
      μ (actA n ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) (Φ (rankOne u (coord m j))) w) := by
    rw [actA_right]; rfl
  rw [h1, ← hR, actA_right_rankOne, ← dual_rightSlice]
  rfl

/-- Hom-orthogonality: Hom_A(M_m, M_n) = 0 for m ≠ n. -/
theorem hom_M_zero {m n : ℕ} (hmn : m ≠ n) :
    letI : Module A (M m) := moduleM m
    letI : Module A (M n) := moduleM n
    ∀ Φ : M m →ₗ[A] M n, Φ = 0 := by
  let : Module A (M m) := moduleM m
  let : Module A (M n) := moduleM n
  have : IsScalarTower ℂ A (M m) := isScalarTower_M m
  have : IsScalarTower ℂ A (M n) := isScalarTower_M n
  intro Φ
  let Φc : M m →ₗ[ℂ] M n := Φ.restrictScalars ℂ
  have hL : ∀ (a : Kron) (f : M m), Φc (actA m (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) f) =
      actA n (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) (Φc f) := fun a f => Φ.map_smul (a ⊗ₜ[ℂ] 1) f
  have hR : ∀ (b : Kron) (f : M m), Φc (actA m ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) f) =
      actA n ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) (Φc f) :=
    fun b f => Φ.map_smul ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) f
  have hrank : ∀ u φ w, Φc (rankOne u φ) w = 0 := by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · intro u φ w
      apply p_ext_coord; intro j
      have hβ := hom_K_zero hlt (rightSlice Φc u (coord n j)) (rightSlice_intertwines Φc hR u (coord n j))
      have h0 : φ (rightSlice Φc u (coord n j) w) = 0 := by rw [hβ]; simp
      rw [dual_rightSlice] at h0
      simpa using h0
    · intro u φ w
      have hα := hom_K_zero hgt (leftSlice Φc φ w) (leftSlice_intertwines Φc hL φ w)
      exact LinearMap.congr_fun hα u
  apply LinearMap.ext; intro f
  rw [end_expand m f, map_sum, LinearMap.zero_apply]
  apply Finset.sum_eq_zero; intro i _
  apply LinearMap.ext; intro w
  exact hrank (f (basisVec m i)) (coord m i) w

/-- Brickness: End_A(M_n) ≅ ℂ. -/
theorem end_M_scalar (n : ℕ) :
    letI : Module A (M n) := moduleM n
    ∀ Φ : M n →ₗ[A] M n, ∃ c : ℂ, ∀ f : M n, Φ f = algebraMap ℂ A c • f := by
  let : Module A (M n) := moduleM n
  have : IsScalarTower ℂ A (M n) := isScalarTower_M n
  intro Φ
  let Φc : M n →ₗ[ℂ] M n := Φ.restrictScalars ℂ
  have hL : ∀ (a : Kron) (f : M n), Φc (actA n (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) f) =
      actA n (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) (Φc f) := fun a f => Φ.map_smul (a ⊗ₜ[ℂ] 1) f
  have hR : ∀ (b : Kron) (f : M n), Φc (actA n ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) f) =
      actA n ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) (Φc f) :=
    fun b f => Φ.map_smul ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) f
  let i0 : Idx n := Sum.inr ⟨0, Nat.zero_lt_succ n⟩
  let u0 : P n := basisVec n i0
  let μ0 : P n →ₗ[ℂ] ℂ := coord n i0
  have hμ0u0 : μ0 u0 = 1 := by simp [μ0, u0, coord_basisVec]
  obtain ⟨c0, hc0⟩ := end_K_scalar (rightSlice Φc u0 μ0) (rightSlice_intertwines Φc hR u0 μ0)
  refine ⟨c0, fun f => ?_⟩
  rw [algebraMap_smul]
  have hrank : ∀ u φ w, Φc (rankOne u φ) w = c0 • (rankOne u φ w) := by
    intro u φ w
    obtain ⟨c, hc⟩ := end_K_scalar (leftSlice Φc φ w) (leftSlice_intertwines Φc hL φ w)
    have hcu : ∀ x, Φc (rankOne x φ) w = c • x := fun x => LinearMap.congr_fun hc x
    have hval : c = c0 * φ w := by
      have h1 : μ0 (Φc (rankOne u0 φ) w) = c := by
        rw [hcu u0, map_smul, hμ0u0, smul_eq_mul, mul_one]
      have h2 : μ0 (Φc (rankOne u0 φ) w) = c0 * φ w := by
        rw [← dual_rightSlice, hc0]
        simp [map_smul, smul_eq_mul]
      exact h1.symm.trans h2
    rw [hcu u, hval, rankOne_apply, mul_smul, smul_comm]
  conv_lhs => rw [end_expand n f]
  conv_rhs => rw [end_expand n f]
  change Φc (∑ i : Idx n, rankOne (f (basisVec n i)) (coord n i)) =
    c0 • ∑ i : Idx n, rankOne (f (basisVec n i)) (coord n i)
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply LinearMap.ext; intro w
  exact hrank (f (basisVec n i)) (coord n i) w

/-- A ℂ-linear derivation A → End_ℂ(M_n). -/
def IsADeriv (n : ℕ) (Δ : A →ₗ[ℂ] Module.End ℂ (M n)) : Prop :=
  ∀ z1 z2 : A, Δ (z1 * z2) = actA n z1 ∘ₗ Δ z2 + Δ z1 ∘ₗ actA n z2

/-- Every ℂ-linear derivation A → End_ℂ(M_n) is inner. -/
theorem inner_deriv_A (n : ℕ) (Δ : A →ₗ[ℂ] Module.End ℂ (M n)) (hΔ : IsADeriv n Δ) :
    ∃ S : Module.End ℂ (M n), ∀ z : A, Δ z = actA n z ∘ₗ S - S ∘ₗ actA n z := by
  -- Step 1: kill Δ on Kron ⊗ 1 using inner_deriv_kron on each (i, j) slice
  have hslice : ∀ (i j : Idx n),
      ∃ T : Module.End ℂ (P n), ∀ (a : Kron) (u : P n),
        Δ (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) (rankOne u (coord n i)) (basisVec n j) =
        rho n a (T u) - T (rho n a u) := by
    intro i j
    let d : Kron →ₗ[ℂ] Module.End ℂ (P n) :=
      { toFun := fun a =>
          { toFun := fun u => Δ (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) (rankOne u (coord n i)) (basisVec n j)
            map_add' := fun u1 u2 => by rw [rankOne_add_left, map_add]; rfl
            map_smul' := fun c u => by rw [rankOne_smul_left, map_smul]; rfl }
        map_add' := fun a1 a2 => by
          apply LinearMap.ext; intro u
          simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply]; rfl
        map_smul' := fun c a => by
          apply LinearMap.ext; intro u
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [← TensorProduct.smul_tmul', map_smul]; rfl }
    have hd : IsKronDeriv n d := by
      intro a b
      apply LinearMap.ext; intro u
      have hmul : (a * b) ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ) =
          (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) * (b ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have hstep := LinearMap.congr_fun (hΔ (a ⊗ₜ[ℂ] 1) (b ⊗ₜ[ℂ] 1)) (rankOne u (coord n i))
      have hv := LinearMap.congr_fun hstep (basisVec n j)
      simp only [d, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.comp_apply]
      rw [hmul, hv]
      simp only [LinearMap.add_apply, LinearMap.comp_apply]
      rw [actA_left_rankOne, actA_left]
      rfl
    obtain ⟨T, hT⟩ := inner_deriv_kron n d hd
    exact ⟨T, fun a u => LinearMap.congr_fun (hT a) u⟩
  choose T hT using hslice
  let S1 : Module.End ℂ (M n) :=
    { toFun := fun f =>
        { toFun := fun w => ∑ j : Idx n, coord n j w • ∑ i : Idx n, T i j (f (basisVec n i))
          map_add' := fun w1 w2 => by
            simp only [map_add, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c w => by
            simp only [RingHom.id_apply]
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [map_smul, smul_eq_mul, mul_smul] }
      map_add' := fun f1 f2 => by
        apply LinearMap.ext; intro w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          Finset.sum_add_distrib, smul_add]
      map_smul' := fun c f => by
        apply LinearMap.ext; intro w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply]
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro i _; rw [smul_comm] }
  have hS1_rank : ∀ (i j : Idx n) (u : P n),
      S1 (rankOne u (coord n i)) (basisVec n j) = T i j u := by
    intro i j u
    simp only [S1, LinearMap.coe_mk, AddHom.coe_mk, coord_basisVec, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, rankOne_apply]
    trans ∑ k : Idx n, if i = k then T k j u else 0
    · apply Finset.sum_congr rfl; intro k _
      by_cases hik : i = k <;> simp [hik]
    · simp
  let Δ' : A →ₗ[ℂ] Module.End ℂ (M n) :=
    { toFun := fun z => Δ z - (actA n z ∘ₗ S1 - S1 ∘ₗ actA n z)
      map_add' := fun z1 z2 => by
        simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]; abel
      map_smul' := fun c z => by
        apply LinearMap.ext; intro f
        simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          RingHom.id_apply, smul_sub] }
  have hΔ'_deriv : IsADeriv n Δ' := by
    intro z1 z2
    apply LinearMap.ext; intro f
    have h := LinearMap.congr_fun (hΔ z1 z2) f
    simp only [Δ', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, map_mul, map_sub, Module.End.mul_apply] at h ⊢
    rw [h]
    abel
  have hΔ'_left : ∀ a : Kron, Δ' (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) = 0 := by
    intro a
    apply LinearMap.ext; intro f
    simp only [Δ', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, sub_eq_zero]
    rw [end_expand n f, map_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply LinearMap.ext; intro w
    rw [p_expand n w, map_sum, map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [map_smul, map_smul]
    congr 1
    rw [LinearMap.sub_apply, actA_left_rankOne, actA_left, LinearMap.comp_apply, hS1_rank, hS1_rank]
    exact hT i j a (f (basisVec n i))
  -- Step 2: Δ'(1 ⊗ op b) commutes with left action, hence is right multiplication by t(b)
  have hΔ'_comm : ∀ (a b : Kron),
      actA n (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) ∘ₗ Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) =
      Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) ∘ₗ actA n (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) := by
    intro a b
    have hmul : (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) * ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) =
        ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) * (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have h1 := hΔ'_deriv (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b)
    have h2 := hΔ'_deriv ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ))
    rw [hΔ'_left a, LinearMap.zero_comp, add_zero] at h1
    rw [hΔ'_left a, LinearMap.comp_zero, zero_add] at h2
    rw [← h1, hmul, h2]
  let i0 : Idx n := Sum.inr ⟨0, Nat.zero_lt_succ n⟩
  let u0 : P n := basisVec n i0
  let μ0 : P n →ₗ[ℂ] ℂ := coord n i0
  have hμ0u0 : μ0 u0 = 1 := by simp [μ0, u0, coord_basisVec]
  let t : Kron →ₗ[ℂ] Module.End ℂ (P n) :=
    { toFun := fun b =>
        { toFun := fun w => ∑ i : Idx n,
            μ0 (Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) (rankOne u0 (coord n i)) w) • basisVec n i
          map_add' := fun w1 w2 => by simp [map_add, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c w => by
            simp only [RingHom.id_apply]
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [map_smul, map_smul, smul_eq_mul, mul_smul] }
      map_add' := fun b1 b2 => by
        apply LinearMap.ext; intro w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, MulOpposite.op_add,
          TensorProduct.tmul_add, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c b => by
        apply LinearMap.ext; intro w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [MulOpposite.op_smul, TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply,
          LinearMap.smul_apply, map_smul, smul_eq_mul, mul_smul] }
  have hΔ'_right : ∀ (b : Kron) (f : M n),
      Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) f = f ∘ₗ t b := by
    intro b f
    have hL : ∀ (a : Kron) (g : M n),
        Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) (actA n (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) g) =
        actA n (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) (Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) g) :=
      fun a g => (LinearMap.congr_fun (hΔ'_comm a b) g).symm
    have hrank : ∀ (i : Idx n) (u w : P n),
        Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) (rankOne u (coord n i)) w =
        coord n i (t b w) • u := by
      intro i u w
      obtain ⟨c, hc⟩ := end_K_scalar
        (leftSlice (Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b)) (coord n i) w)
        (leftSlice_intertwines (Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b)) hL (coord n i) w)
      have hcu : ∀ x, Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) (rankOne x (coord n i)) w = c • x :=
        fun x => LinearMap.congr_fun hc x
      have hcval : c = coord n i (t b w) := by
        have h1 : μ0 (Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) (rankOne u0 (coord n i)) w) = c := by
          rw [hcu u0, map_smul, hμ0u0, smul_eq_mul, mul_one]
        have h2 : coord n i (t b w) =
            μ0 (Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) (rankOne u0 (coord n i)) w) := by
          simp only [t, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, coord_basisVec,
            smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact h1.symm.trans h2.symm
      rw [hcu u, hcval]
    conv_lhs => rw [end_expand n f]
    rw [map_sum]
    apply LinearMap.ext; intro w
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    conv_rhs => rw [p_expand n (t b w)]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [hrank, map_smul]
  -- Step 3: t is a Kronecker derivation
  have ht_deriv : IsKronDeriv n t := by
    intro b2 b1
    have hmul : ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op (b2 * b1)) =
        ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b1) * ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b2) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hstep := LinearMap.congr_fun
      (hΔ'_deriv ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b1) ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b2))
      LinearMap.id
    rw [← hmul, hΔ'_right (b2 * b1) LinearMap.id] at hstep
    simp only [LinearMap.id_comp, LinearMap.add_apply, LinearMap.comp_apply] at hstep
    rw [hΔ'_right b2 LinearMap.id, LinearMap.id_comp, actA_right, actA_right,
      LinearMap.id_comp, hΔ'_right b1 (rho n b2)] at hstep
    apply LinearMap.ext; intro v
    have hv := LinearMap.congr_fun hstep v
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hv ⊢
    rw [hv, add_comm]
  -- Step 4: t is inner by inner_deriv_kron; build S2(f) = -(f ∘ R)
  obtain ⟨R, hR⟩ := inner_deriv_kron n t ht_deriv
  let S2 : Module.End ℂ (M n) :=
    { toFun := fun f => -(f ∘ₗ R)
      map_add' := fun f1 f2 => by rw [LinearMap.add_comp, neg_add]
      map_smul' := fun c f => by rw [LinearMap.smul_comp, smul_neg]; rfl }
  have hS2_left : ∀ a : Kron,
      Δ' (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) = actA n (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) ∘ₗ S2 -
        S2 ∘ₗ actA n (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) := by
    intro a
    rw [hΔ'_left a]
    apply LinearMap.ext; intro f
    simp only [LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.comp_apply, S2,
      LinearMap.coe_mk, AddHom.coe_mk, actA_left]
    apply LinearMap.ext; intro v
    simp [LinearMap.comp_apply]
  have hS2_right : ∀ b : Kron,
      Δ' ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) =
        actA n ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) ∘ₗ S2 -
          S2 ∘ₗ actA n ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) := by
    intro b
    apply LinearMap.ext; intro f
    rw [hΔ'_right b f, hR b]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, S2, LinearMap.coe_mk, AddHom.coe_mk,
      actA_right]
    apply LinearMap.ext; intro v
    simp [LinearMap.comp_apply, map_sub]
    abel
  have hS2_all : ∀ z : A, Δ' z = actA n z ∘ₗ S2 - S2 ∘ₗ actA n z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      simp only [LinearMap.zero_comp, LinearMap.comp_zero]
      abel
    | tmul a bop =>
      rcases MulOpposite.op_surjective bop with ⟨b, rfl⟩
      have hfac : a ⊗ₜ[ℂ] MulOpposite.op b =
          (a ⊗ₜ[ℂ] (1 : Kronᵐᵒᵖ)) * ((1 : Kron) ⊗ₜ[ℂ] MulOpposite.op b) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hfac, hΔ'_deriv, hS2_left a, hS2_right b]
      apply LinearMap.ext; intro f
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_mul, map_sub,
        Module.End.mul_apply]
      abel
    | add z1 z2 ih1 ih2 =>
      rw [map_add, ih1, ih2]
      simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
      abel
  refine ⟨S1 + S2, fun z => ?_⟩
  have h := hS2_all z
  change Δ z - (actA n z ∘ₗ S1 - S1 ∘ₗ actA n z) = actA n z ∘ₗ S2 - S2 ∘ₗ actA n z at h
  apply LinearMap.ext; intro f
  have hf := LinearMap.congr_fun h f
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add] at hf ⊢
  apply LinearMap.ext; intro v
  have hv := LinearMap.congr_fun hf v
  simp only [LinearMap.sub_apply, LinearMap.add_apply] at hv ⊢
  apply Prod.ext
  · ext r
    have hr := congrFun (congrArg Prod.fst hv) r
    simp only [Prod.fst_sub, Prod.fst_add, Pi.sub_apply, Pi.add_apply] at hr ⊢
    linear_combination hr
  · ext r
    have hr := congrFun (congrArg Prod.snd hv) r
    simp only [Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply] at hr ⊢
    linear_combination hr

/-- Rigidity of M_n from innerness of all ℂ-linear derivations A → End_ℂ(M_n). -/
theorem rigid_M (n : ℕ) :
    letI : Module A (M n) := moduleM n
    ∀ (E : Type) [AddCommGroup E] [Module A E] (f : M n →ₗ[A] E) (g : E →ₗ[A] M n),
      Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
        ∃ s : M n →ₗ[A] E, g ∘ₗ s = LinearMap.id := by
  let : Module A (M n) := moduleM n
  have : IsScalarTower ℂ A (M n) := isScalarTower_M n
  intro E _ _ f g hf hg hex
  let : Module ℂ E := Module.compHom E (algebraMap ℂ A)
  have hcz : ∀ (c : ℂ) (z : A), c • z = algebraMap ℂ A c * z := fun c z => Algebra.smul_def c z
  have hE_smul : ∀ (c : ℂ) (e : E), c • e = algebraMap ℂ A c • e := fun _ _ => rfl
  have : IsScalarTower ℂ A E := ⟨fun c z e => by
    rw [hE_smul, hcz, mul_smul]⟩
  have hfC : ∀ (c : ℂ) (y : M n), f (c • y) = c • f y := fun c y => by
    rw [hE_smul, ← algebraMap_smul A c y, f.map_smul]
  have hgr : LinearMap.range (g.restrictScalars ℂ) = ⊤ := LinearMap.range_eq_top.mpr hg
  obtain ⟨s0, hs0⟩ := (g.restrictScalars ℂ).exists_rightInverse_of_surjective hgr
  have hs0_apply : ∀ x : M n, g (s0 x) = x := fun x => LinearMap.congr_fun hs0 x
  have hlift : ∀ (z : A) (x : M n), ∃ y : M n, f y = z • s0 x - s0 (z • x) := by
    intro z x
    have hmem : z • s0 x - s0 (z • x) ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hs0_apply, hs0_apply, sub_self]
    rw [← hex] at hmem
    exact hmem
  choose rawD hrawD using hlift
  let Δ : A →ₗ[ℂ] Module.End ℂ (M n) :=
    { toFun := fun z =>
        { toFun := fun x => rawD z x
          map_add' := fun x1 x2 => hf (by
            rw [map_add, hrawD, hrawD, hrawD, smul_add, map_add, map_add, smul_add]; abel)
          map_smul' := fun c x => hf (by
            rw [RingHom.id_apply, hfC, hrawD, hrawD]
            have h1 : z • s0 (c • x) = c • (z • s0 x) := by
              rw [map_smul, smul_comm z c (s0 x)]
            have h2 : s0 (z • (c • x)) = c • s0 (z • x) := by
              rw [smul_comm z c x, map_smul]
            rw [h1, h2, ← smul_sub]) }
      map_add' := fun z1 z2 => by
        apply LinearMap.ext; intro x
        exact hf (by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
          rw [hrawD, hrawD, hrawD, add_smul, add_smul, map_add]; abel)
      map_smul' := fun c z => by
        apply LinearMap.ext; intro x
        exact hf (by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [hfC, hrawD, hrawD]
          have h1 : (c • z) • s0 x = c • (z • s0 x) := smul_assoc c z (s0 x)
          have h2 : s0 ((c • z) • x) = c • s0 (z • x) := by
            rw [smul_assoc, map_smul]
          rw [h1, h2, ← smul_sub]) }
  have hΔ : IsADeriv n Δ := by
    intro z1 z2
    apply LinearMap.ext; intro x
    apply hf
    simp only [Δ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.comp_apply,
      map_add]
    have hact : ∀ (a : A) (y : M n), f (actA n a y) = a • f y := fun a y => f.map_smul a y
    rw [hrawD (z1 * z2) x, hact z1 (rawD z2 x), hrawD z2 x, hrawD z1 (actA n z2 x)]
    change (z1 * z2) • s0 x - s0 ((z1 * z2) • x) =
      z1 • (z2 • s0 x - s0 (z2 • x)) + (z1 • s0 (z2 • x) - s0 (z1 • (z2 • x)))
    rw [mul_smul, mul_smul, smul_sub]
    abel
  obtain ⟨S, hS⟩ := inner_deriv_A n Δ hΔ
  let s : M n →ₗ[A] E :=
    { toFun := fun x => s0 x - f (S x)
      map_add' := fun x1 x2 => by rw [map_add, map_add, map_add]; abel
      map_smul' := fun z x => by
        have hSz := LinearMap.congr_fun (hS z) x
        have hDz : f (Δ z x) = z • s0 x - s0 (z • x) := hrawD z x
        have hfS : f (actA n z (S x) - S (actA n z x)) = z • f (S x) - f (S (z • x)) := by
          rw [map_sub]; exact congrArg (· - f (S (z • x))) (f.map_smul z (S x))
        rw [hSz] at hDz
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hDz
        rw [hfS] at hDz
        change s0 (z • x) - f (S (z • x)) = z • (s0 x - f (S x))
        rw [smul_sub]
        have hsub : z • s0 x - z • f (S x) - (s0 (z • x) - f (S (z • x))) = 0 := by
          calc z • s0 x - z • f (S x) - (s0 (z • x) - f (S (z • x)))
              = (z • s0 x - s0 (z • x)) - (z • f (S x) - f (S (z • x))) := by abel
            _ = 0 := sub_eq_zero.mpr hDz.symm
        exact (sub_eq_zero.mp hsub).symm }
  refine ⟨s, ?_⟩
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, s, LinearMap.coe_mk, AddHom.coe_mk, map_sub]
  have hfg : g (f (S x)) = 0 := by
    rw [← LinearMap.mem_ker, ← hex]
    exact LinearMap.mem_range_self f (S x)
  rw [hs0_apply, hfg, sub_zero]

/-- Injective encoding ℤ → ℕ. -/
def encInt (i : ℤ) : ℕ :=
  if 0 ≤ i then 2 * i.toNat else 2 * (-i).toNat + 1

lemma encInt_injective : Function.Injective encInt := by
  intro i j h
  unfold encInt at h
  split_ifs at h with hi hj hj <;> omega

end RigidBrick513923

theorem OMA.solution : type_of% @OMA.S_mo_513923.main := by
  refine ⟨ℂ, inferInstance, inferInstance, RigidBrick513923.A, inferInstance, inferInstance,
    inferInstance, fun i => RigidBrick513923.M (RigidBrick513923.encInt i),
    fun _ => inferInstance, fun i => RigidBrick513923.moduleM (RigidBrick513923.encInt i),
    ?_, ?_, ?_, ?_⟩
  · exact fun i => RigidBrick513923.finite_M (RigidBrick513923.encInt i)
  · intro i
    exact ⟨RigidBrick513923.nontrivial_M _, RigidBrick513923.end_M_scalar _⟩
  · intro i
    exact RigidBrick513923.rigid_M _
  · intro i j hij
    exact RigidBrick513923.hom_M_zero (fun h => hij (RigidBrick513923.encInt_injective h))
