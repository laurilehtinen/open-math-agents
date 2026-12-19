import OMAStatements.S_mo_332531

-- Problem: Cartan determinants of minimal Auslander-Gorenstein algebras (mo-332531)
-- Source: https://mathoverflow.net/questions/332531
-- Statement: @deepqntm (PR #185281)
-- Uses: #2577587, #2577686, #2578269
-- Credit: @laurilehtinen

namespace MO332531


/-- Base field `ZMod 2`. All definitions and proofs are valid over any field. -/
abbrev K := ZMod 2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Source vertex (right idempotent) of each of the 18 basis elements of `A = L₂ × B`.
Vertices: `0, 1, 2` for `L₂` (`0 → 1 → 2`) and `3 = u, 4 = v` for `B`.
Basis:
  `0 = e₀, 1 = e₁, 2 = e₂, 3 = a (0→1), 4 = b (1→2)`,
  `5 = eᵤ, 6 = eᵥ, 7 = sᵤ, 8 = sᵥ`,
  `9,10,11 = x₀,x₁,x₂ (u→v)`, `12,13,14 = y₀,y₁,y₂ (v→u)`, `15,16,17 = l₀,l₁,l₂ (v→v)`. -/
def srcV (i : Fin 18) : Fin 5 :=
  match i.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1
  | 5 => 3 | 6 => 4 | 7 => 3 | 8 => 4
  | 9 => 3 | 10 => 3 | 11 => 3
  | 12 => 4 | 13 => 4 | 14 => 4
  | 15 => 4 | 16 => 4 | _ => 4

/-- Target vertex (left idempotent) of each basis element. -/
def dstV (i : Fin 18) : Fin 5 :=
  match i.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2
  | 5 => 3 | 6 => 4 | 7 => 3 | 8 => 4
  | 9 => 4 | 10 => 4 | 11 => 4
  | 12 => 3 | 13 => 3 | 14 => 3
  | 15 => 4 | 16 => 4 | _ => 4

/-- Index of the vertex idempotent `e_v`. -/
def idemIdx : Fin 5 → Fin 18
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 6

/-- Basis multiplication table: `multTbl i j = some k` means `b_i * b_j = b_k`, `none` means `0`. -/
def multTbl (i j : Fin 18) : Option (Fin 18) :=
  if srcV i != dstV j then none
  else match i.1, j.1 with
    -- left idempotent action
    | 0, _ => some j | 1, _ => some j | 2, _ => some j | 5, _ => some j | 6, _ => some j
    -- right idempotent action
    | _, 0 => some i | _, 1 => some i | _, 2 => some i | _, 5 => some i | _, 6 => some i
    -- B radical products: y_k * x_k = s_u (7), x_k * y_k = s_v (8), l_k * l_k = s_v (8)
    | 12, 9 => some 7 | 13, 10 => some 7 | 14, 11 => some 7
    | 9, 12 => some 8 | 10, 13 => some 8 | 11, 14 => some 8
    | 15, 15 => some 8 | 16, 16 => some 8 | 17, 17 => some 8
    | _, _ => none

lemma multTbl_assoc : ∀ i j k : Fin 18,
    (multTbl i j).bind (fun a => multTbl a k) = (multTbl j k).bind (fun b => multTbl i b) := by
  decide

lemma multTbl_idem_left : ∀ (v : Fin 5) (j : Fin 18),
    multTbl (idemIdx v) j = if dstV j = v then some j else none := by
  decide

lemma multTbl_idem_right : ∀ (i : Fin 18) (v : Fin 5),
    multTbl i (idemIdx v) = if srcV i = v then some i else none := by
  decide

lemma multTbl_src : ∀ i j k : Fin 18, multTbl i j = some k → srcV k = srcV j := by decide

lemma multTbl_dst : ∀ i j k : Fin 18, multTbl i j = some k → dstV k = dstV i := by decide

/-- Partner involution on the `B` block (`5..17`) witnessing symmetry of `B`. -/
def partnerB : Fin 18 → Fin 18
  | 5 => 7 | 7 => 5 | 6 => 8 | 8 => 6
  | 9 => 12 | 12 => 9 | 10 => 13 | 13 => 10 | 11 => 14 | 14 => 11
  | 15 => 15 | 16 => 16 | 17 => 17
  | x => x

/-- Trace functional on basis elements: `1` on `s_u (7)` and `s_v (8)`, `0` elsewhere. -/
def traceCoeff (k : Fin 18) : K := if k = 7 ∨ k = 8 then 1 else 0

lemma traceCoeff_partner : ∀ i j : Fin 18, 5 ≤ i.1 → 5 ≤ j.1 →
    (match multTbl i j with | some k => traceCoeff k | none => 0) =
      if j = partnerB i then 1 else 0 := by
  decide

lemma multTbl_none_cross : ∀ i j : Fin 18,
    (i.1 < 5 ∧ 5 ≤ j.1) ∨ (5 ≤ i.1 ∧ j.1 < 5) → multTbl i j = none := by
  decide

/-- The 18-dimensional split basic `K`-algebra `A = L₂ × B`. -/
structure Alg where
  c : Fin 18 → K

lemma Alg.ext {x y : Alg} (h : ∀ i, x.c i = y.c i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

/-- Basis element `b_i`. -/
def bas (i : Fin 18) : Alg := ⟨fun k => if k = i then 1 else 0⟩

/-- Vertex idempotent `e_v`. -/
def idem (v : Fin 5) : Alg := bas (idemIdx v)

/-- Multiplication coefficient `(b_i * b_j)_k`. -/
def mCoef (i j k : Fin 18) : K :=
  if multTbl i j = some k then 1 else 0

lemma mCoef_assoc (i j k r : Fin 18) :
    (∑ a : Fin 18, mCoef i j a * mCoef a k r) =
    (∑ b : Fin 18, mCoef j k b * mCoef i b r) := by
  have h := multTbl_assoc i j k
  have hL : (∑ a : Fin 18, mCoef i j a * mCoef a k r) =
      if (multTbl i j).bind (fun a => multTbl a k) = some r then (1 : K) else 0 := by
    cases hij : multTbl i j with
    | none =>
      simp [mCoef, hij]
    | some a₀ =>
      rw [Finset.sum_eq_single a₀]
      · simp [mCoef, hij]
      · intro a _ ha
        simp [mCoef, hij, ha.symm]
      · intro ha; exact absurd (Finset.mem_univ a₀) ha
  have hR : (∑ b : Fin 18, mCoef j k b * mCoef i b r) =
      if (multTbl j k).bind (fun b => multTbl i b) = some r then (1 : K) else 0 := by
    cases hjk : multTbl j k with
    | none =>
      simp [mCoef, hjk]
    | some b₀ =>
      rw [Finset.sum_eq_single b₀]
      · simp [mCoef, hjk]
      · intro b _ hb
        simp [mCoef, hjk, hb.symm]
      · intro hb; exact absurd (Finset.mem_univ b₀) hb
  rw [hL, hR, h]

instance : AddCommGroup Alg :=
  Equiv.addCommGroup
    { toFun := Alg.c
      invFun := Alg.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }

instance : Module K Alg :=
  Equiv.module K
    { toFun := Alg.c
      invFun := Alg.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }

lemma Alg.add_c (x y : Alg) (k : Fin 18) : (x + y).c k = x.c k + y.c k := rfl
lemma Alg.sub_c (x y : Alg) (k : Fin 18) : (x - y).c k = x.c k - y.c k := rfl
lemma Alg.neg_c (x : Alg) (k : Fin 18) : (-x).c k = -x.c k := rfl
lemma Alg.zero_c (k : Fin 18) : (0 : Alg).c k = 0 := rfl
lemma Alg.smul_c (t : K) (x : Alg) (k : Fin 18) : (t • x).c k = t * x.c k := rfl

lemma Alg.sum_c {α : Type*} (s : Finset α) (f : α → Alg) (k : Fin 18) :
    (∑ a ∈ s, f a).c k = ∑ a ∈ s, (f a).c k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Alg.zero_c]
  | insert a s ha ih => simp [Finset.sum_insert ha, Alg.add_c, ih]

def algOne : Alg := ⟨fun k => if k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 6 then 1 else 0⟩

def algMul (x y : Alg) : Alg :=
  ⟨fun k => ∑ i : Fin 18, ∑ j : Fin 18, x.c i * y.c j * mCoef i j k⟩

lemma algMul_c (x y : Alg) (k : Fin 18) :
    (algMul x y).c k = ∑ i : Fin 18, ∑ j : Fin 18, x.c i * y.c j * mCoef i j k := rfl

lemma idemIdx_inj : ∀ u v : Fin 5, idemIdx u = idemIdx v → u = v := by decide

lemma algMul_one_left (x : Alg) : algMul algOne x = x := by
  apply Alg.ext; intro k
  rw [algMul_c]
  have : ∀ i : Fin 18,
      (∑ j : Fin 18, algOne.c i * x.c j * mCoef i j k) =
      if i = idemIdx (dstV k) then x.c k else 0 := by
    intro i
    by_cases hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6
    · have ho : algOne.c i = 1 := if_pos hi
      obtain ⟨v, rfl⟩ : ∃ v : Fin 5, i = idemIdx v := by
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
      simp_rw [ho, one_mul, mCoef, multTbl_idem_left]
      by_cases hv : dstV k = v
      · rw [if_pos (by rw [hv]), Finset.sum_eq_single k]
        · simp [hv]
        · intro j _ hjk
          by_cases hj : dstV j = v
          · rw [if_pos hj, if_neg (by intro e; exact hjk (Option.some.inj e)), mul_zero]
          · rw [if_neg hj, if_neg (by simp), mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · rw [if_neg (fun he => hv (idemIdx_inj v (dstV k) he).symm)]
        apply Finset.sum_eq_zero; intro j _
        by_cases hj : dstV j = v
        · rw [if_pos hj, if_neg (by intro e; exact hv (Option.some.inj e ▸ hj)), mul_zero]
        · rw [if_neg hj, if_neg (by simp), mul_zero]
    · have ho : algOne.c i = 0 := if_neg hi
      have hne : i ≠ idemIdx (dstV k) := by
        intro he; apply hi; rw [he]; cases dstV k using Fin.cases with
        | zero => left; rfl
        | succ m => cases m using Fin.cases with
          | zero => right; left; rfl
          | succ m => cases m using Fin.cases with
            | zero => right; right; left; rfl
            | succ m => cases m using Fin.cases with
              | zero => right; right; right; left; rfl
              | succ m => cases m using Fin.cases with
                | zero => right; right; right; right; rfl
                | succ m => exact Fin.elim0 m
      simp [ho, hne]
  simp_rw [this]
  simp

lemma algMul_one_right (x : Alg) : algMul x algOne = x := by
  apply Alg.ext; intro k
  rw [algMul_c, Finset.sum_comm]
  have : ∀ j : Fin 18,
      (∑ i : Fin 18, x.c i * algOne.c j * mCoef i j k) =
      if j = idemIdx (srcV k) then x.c k else 0 := by
    intro j
    by_cases hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6
    · have ho : algOne.c j = 1 := if_pos hj
      obtain ⟨v, rfl⟩ : ∃ v : Fin 5, j = idemIdx v := by
        rcases hj with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
      simp_rw [ho, mul_one, mCoef, multTbl_idem_right]
      by_cases hv : srcV k = v
      · rw [if_pos (by rw [hv]), Finset.sum_eq_single k]
        · simp [hv]
        · intro i _ hik
          by_cases hi : srcV i = v
          · rw [if_pos hi, if_neg (by intro e; exact hik (Option.some.inj e)), mul_zero]
          · rw [if_neg hi, if_neg (by simp), mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · rw [if_neg (fun he => hv (idemIdx_inj v (srcV k) he).symm)]
        apply Finset.sum_eq_zero; intro i _
        by_cases hi : srcV i = v
        · rw [if_pos hi, if_neg (by intro e; exact hv (Option.some.inj e ▸ hi)), mul_zero]
        · rw [if_neg hi, if_neg (by simp), mul_zero]
    · have ho : algOne.c j = 0 := if_neg hj
      have hne : j ≠ idemIdx (srcV k) := by
        intro he; apply hj; rw [he]; cases srcV k using Fin.cases with
        | zero => left; rfl
        | succ m => cases m using Fin.cases with
          | zero => right; left; rfl
          | succ m => cases m using Fin.cases with
            | zero => right; right; left; rfl
            | succ m => cases m using Fin.cases with
              | zero => right; right; right; left; rfl
              | succ m => cases m using Fin.cases with
                | zero => right; right; right; right; rfl
                | succ m => exact Fin.elim0 m
      simp [ho, hne]
  simp_rw [this]
  simp

lemma algMul_assoc (x y z : Alg) : algMul (algMul x y) z = algMul x (algMul y z) := by
  apply Alg.ext; intro r
  simp only [algMul_c, Finset.sum_mul, Finset.mul_sum]
  trans ∑ i : Fin 18, ∑ j : Fin 18, ∑ k : Fin 18,
      x.c i * y.c j * z.c k * (∑ a : Fin 18, mCoef i j a * mCoef a k r)
  · calc
      ∑ a : Fin 18, ∑ k : Fin 18, ∑ i : Fin 18, ∑ j : Fin 18,
          x.c i * y.c j * mCoef i j a * z.c k * mCoef a k r
        = ∑ a : Fin 18, ∑ i : Fin 18, ∑ j : Fin 18, ∑ k : Fin 18,
            x.c i * y.c j * z.c k * (mCoef i j a * mCoef a k r) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ i : Fin 18, ∑ j : Fin 18, ∑ k : Fin 18, ∑ a : Fin 18,
            x.c i * y.c j * z.c k * (mCoef i j a * mCoef a k r) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 18, ∑ j : Fin 18, ∑ k : Fin 18,
            x.c i * y.c j * z.c k * (∑ a : Fin 18, mCoef i j a * mCoef a k r) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]
  · trans ∑ i : Fin 18, ∑ j : Fin 18, ∑ k : Fin 18,
        x.c i * y.c j * z.c k * (∑ b : Fin 18, mCoef j k b * mCoef i b r)
    · apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      rw [mCoef_assoc]
    · apply Finset.sum_congr rfl; intro i _
      symm
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; ring

instance : Ring Alg where
  mul := algMul
  one := algOne
  mul_assoc := algMul_assoc
  one_mul := algMul_one_left
  mul_one := algMul_one_right
  left_distrib x y z := Alg.ext fun k => by
    change (algMul x (y + z)).c k = (algMul x y).c k + (algMul x z).c k
    simp only [algMul_c, Alg.add_c, mul_add, add_mul, Finset.sum_add_distrib]
  right_distrib x y z := Alg.ext fun k => by
    change (algMul (x + y) z).c k = (algMul x z).c k + (algMul y z).c k
    simp only [algMul_c, Alg.add_c, add_mul, Finset.sum_add_distrib]
  zero_mul x := Alg.ext fun k => by
    change (algMul 0 x).c k = 0; simp [algMul_c, Alg.zero_c]
  mul_zero x := Alg.ext fun k => by
    change (algMul x 0).c k = 0; simp [algMul_c, Alg.zero_c]

lemma Alg.mul_c (x y : Alg) (k : Fin 18) :
    (x * y).c k = ∑ i : Fin 18, ∑ j : Fin 18, x.c i * y.c j * mCoef i j k := rfl

instance : Algebra K Alg :=
  Algebra.ofModule
    (fun t x y => Alg.ext fun k => by
      simp only [Alg.smul_c, Alg.mul_c, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring)
    (fun t x y => Alg.ext fun k => by
      simp only [Alg.smul_c, Alg.mul_c, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring)

lemma Alg.eq_sum_bas (x : Alg) : x = ∑ i : Fin 18, x.c i • bas i := by
  apply Alg.ext; intro k
  rw [Alg.sum_c, Finset.sum_eq_single k]
  · simp [Alg.smul_c, bas]
  · intro i _ hik; simp [Alg.smul_c, bas, hik.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

noncomputable def algBasis : Module.Basis (Fin 18) K Alg :=
  Module.Basis.mk
    (v := bas)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have hk := congrArg (fun x : Alg => x.c k) hg
      rw [Alg.sum_c, Alg.zero_c, Finset.sum_eq_single k] at hk
      · simpa [Alg.smul_c, bas] using hk
      · intro i _ hik; simp [Alg.smul_c, bas, hik.symm]
      · intro h; exact absurd (Finset.mem_univ k) h)
    (by
      intro x _
      rw [Alg.eq_sum_bas x]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

instance : FiniteDimensional K Alg := Module.Finite.of_basis algBasis

lemma bas_mul_bas (i j : Fin 18) :
    bas i * bas j = match multTbl i j with | some k => bas k | none => 0 := by
  apply Alg.ext; intro k
  rw [Alg.mul_c, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · cases h : multTbl i j with
      | none => simp [bas, mCoef, h, Alg.zero_c]
      | some k₀ => simp [bas, mCoef, h, eq_comm]
    · intro j' _ hj'; simp [bas, hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'; apply Finset.sum_eq_zero; intro j' _; simp [bas, hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma idem_mul_bas (v : Fin 5) (j : Fin 18) :
    idem v * bas j = if dstV j = v then bas j else 0 := by
  rw [idem, bas_mul_bas, multTbl_idem_left]
  split_ifs <;> rfl

lemma bas_mul_idem (i : Fin 18) (v : Fin 5) :
    bas i * idem v = if srcV i = v then bas i else 0 := by
  rw [idem, bas_mul_bas, multTbl_idem_right]
  split_ifs <;> rfl

lemma idem_mul_idem (u v : Fin 5) :
    idem u * idem v = if u = v then idem u else 0 := by
  change idem u * bas (idemIdx v) = _
  rw [idem_mul_bas]
  have h : dstV (idemIdx v) = v := by fin_cases v <;> rfl
  rw [h]
  by_cases huv : u = v
  · subst huv; simp [idem]
  · simp [huv, Ne.symm huv]

lemma idem_ne_zero (v : Fin 5) : idem v ≠ 0 := by
  intro h
  have := congrArg (fun x : Alg => x.c (idemIdx v)) h
  simp [idem, bas, Alg.zero_c] at this

lemma sum_idem : (∑ v : Fin 5, idem v) = (1 : Alg) := by
  apply Alg.ext; intro k
  rw [Alg.sum_c]
  change (∑ v : Fin 5, (idem v).c k) = algOne.c k
  fin_cases k <;> decide

lemma idem_mul_c (v : Fin 5) (x : Alg) (k : Fin 18) :
    (idem v * x).c k = if dstV k = v then x.c k else 0 := by
  conv_lhs => rw [Alg.eq_sum_bas x]
  rw [Finset.mul_sum, Alg.sum_c]
  have : ∀ i : Fin 18, (idem v * (x.c i • bas i)).c k =
      if dstV i = v ∧ k = i then x.c i else 0 := by
    intro i
    rw [mul_smul_comm, idem_mul_bas]
    by_cases h1 : dstV i = v
    · rw [if_pos h1]
      by_cases h2 : k = i
      · simp [h1, h2, Alg.smul_c, bas]
      · simp [h1, h2, Alg.smul_c, bas]
    · simp [h1, Alg.zero_c]
  simp_rw [this]
  by_cases hk : dstV k = v
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp [hk]
    · intro i _ hik; simp [Ne.symm hik]
    · intro h; exact absurd (Finset.mem_univ k) h
  · rw [if_neg hk]
    apply Finset.sum_eq_zero; intro i _
    split_ifs with h
    · rcases h with ⟨h1, rfl⟩; exact absurd h1 hk
    · rfl

lemma mul_idem_c (x : Alg) (v : Fin 5) (k : Fin 18) :
    (x * idem v).c k = if srcV k = v then x.c k else 0 := by
  conv_lhs => rw [Alg.eq_sum_bas x]
  rw [Finset.sum_mul, Alg.sum_c]
  have : ∀ i : Fin 18, ((x.c i • bas i) * idem v).c k =
      if srcV i = v ∧ k = i then x.c i else 0 := by
    intro i
    rw [smul_mul_assoc, bas_mul_idem]
    by_cases h1 : srcV i = v
    · rw [if_pos h1]
      by_cases h2 : k = i
      · simp [h1, h2, Alg.smul_c, bas]
      · simp [h1, h2, Alg.smul_c, bas]
    · simp [h1, Alg.zero_c]
  simp_rw [this]
  by_cases hk : srcV k = v
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp [hk]
    · intro i _ hik; simp [Ne.symm hik]
    · intro h; exact absurd (Finset.mem_univ k) h
  · rw [if_neg hk]
    apply Finset.sum_eq_zero; intro i _
    split_ifs with h
    · rcases h with ⟨h1, rfl⟩; exact absurd h1 hk
    · rfl

lemma idem_mul_idem_c (u : Fin 5) (x : Alg) (v : Fin 5) (k : Fin 18) :
    (idem u * x * idem v).c k = if srcV k = v ∧ dstV k = u then x.c k else 0 := by
  rw [mul_idem_c, idem_mul_c]
  split_ifs <;> simp_all



/-- Radical degree of each basis element (`0` for idempotents, `1` for arrows, `2` for socle). -/
def bdeg : Fin 18 → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0 | 5 => 0 | 6 => 0
  | 7 => 2 | 8 => 2
  | _ => 1

lemma bdeg_lt_of_mul_nonidem : ∀ k i j : Fin 18,
    multTbl k i = some j → k ≠ idemIdx (dstV k) → bdeg i < bdeg j := by
  decide

lemma multTbl_idem_dst : ∀ v : Fin 5, dstV (idemIdx v) = v := by decide
lemma multTbl_idem_src : ∀ v : Fin 5, srcV (idemIdx v) = v := by decide

/-- Left projective module `Proj v = A e_v`, realized on `{i : Fin 18 // srcV i = v} → K`. -/
structure Proj (v : Fin 5) where
  val : { i : Fin 18 // srcV i = v } → K

lemma Proj.ext {v : Fin 5} {x y : Proj v} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

instance (v : Fin 5) : AddCommGroup (Proj v) :=
  Equiv.addCommGroup
    { toFun := Proj.val, invFun := Proj.mk, left_inv := fun ⟨_⟩ => rfl, right_inv := fun _ => rfl }

lemma Proj.add_val {v : Fin 5} (x y : Proj v) (i) : (x + y).val i = x.val i + y.val i := rfl
lemma Proj.zero_val {v : Fin 5} (i) : (0 : Proj v).val i = 0 := rfl

lemma sum_subtype_eq {α : Type*} [AddCommMonoid α] {P : Fin 18 → Prop} [DecidablePred P] (f : Fin 18 → α)
    (h0 : ∀ k, ¬ P k → f k = 0) :
    (∑ k : Fin 18, f k) = ∑ k : { k : Fin 18 // P k }, f k.1 := by
  have hsub : (∑ k : Fin 18, f k) = ∑ k ∈ Finset.univ.filter P, f k := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact h0 k hk
  rw [hsub, ← Finset.sum_attach (Finset.univ.filter P)]
  refine Finset.sum_bij (fun k _ => ⟨k.1, (Finset.mem_filter.mp k.2).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => Subtype.ext (congrArg (fun z : { k : Fin 18 // P k } => z.1) hab))
    (fun b _ => ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
    (fun _ _ => rfl)

lemma mCoef_zero_src {i j k : Fin 18} (h : srcV j ≠ srcV k) : mCoef i j k = 0 := by
  simp only [mCoef]
  split_ifs with hm
  · exact absurd (multTbl_src i j k hm).symm h
  · rfl

lemma mCoef_zero_dst {i j k : Fin 18} (h : dstV i ≠ dstV k) : mCoef i j k = 0 := by
  simp only [mCoef]
  split_ifs with hm
  · exact absurd (multTbl_dst i j k hm).symm h
  · rfl

instance (v : Fin 5) : Module Alg (Proj v) where
  smul a x := ⟨fun k => ∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, a.c r * x.val j * mCoef r j.1 k.1⟩
  one_smul x := Proj.ext fun k => by
    change (∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, algOne.c r * x.val j * mCoef r j.1 k.1) = x.val k
    have hx : (algMul algOne ⟨fun i => if hi : srcV i = v then x.val ⟨i, hi⟩ else 0⟩).c k.1 = x.val k := by
      rw [algMul_one_left]; simp [k.2]
    rw [← hx, algMul_c]
    apply Finset.sum_congr rfl; intro r _
    rw [sum_subtype_eq (P := fun j => srcV j = v)]
    · apply Finset.sum_congr rfl; intro j _; simp [j.2]
    · intro j hj; simp [hj]
  mul_smul a b x := Proj.ext fun k => by
    let xa : Alg := ⟨fun i => if hi : srcV i = v then x.val ⟨i, hi⟩ else 0⟩
    have hmul : ∀ (y : Alg),
        (∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, y.c r * x.val j * mCoef r j.1 k.1) =
        (y * xa).c k.1 := by
      intro y; rw [Alg.mul_c]
      apply Finset.sum_congr rfl; intro r _
      rw [sum_subtype_eq (P := fun j => srcV j = v)]
      · apply Finset.sum_congr rfl; intro j _; simp [xa, j.2]
      · intro j hj; simp [xa, hj]
    change (∑ r, ∑ j, (a * b).c r * x.val j * mCoef r j.1 k.1) =
      ∑ r, ∑ j : { j : Fin 18 // srcV j = v },
        a.c r * (∑ s, ∑ l, b.c s * x.val l * mCoef s l.1 j.1) * mCoef r j.1 k.1
    rw [hmul (a * b), mul_assoc, Alg.mul_c]
    apply Finset.sum_congr rfl; intro r _
    rw [sum_subtype_eq (P := fun j => srcV j = v)]
    · apply Finset.sum_congr rfl; intro j _
      have hjb : (b * xa).c j.1 = ∑ s, ∑ l, b.c s * x.val l * mCoef s l.1 j.1 := by
        rw [Alg.mul_c]
        apply Finset.sum_congr rfl; intro s _
        rw [sum_subtype_eq (P := fun l => srcV l = v)]
        · apply Finset.sum_congr rfl; intro l _; simp [xa, l.2]
        · intro l hl; simp [xa, hl]
      rw [hjb]
    · intro j hj
      have : (b * xa).c j = 0 := by
        rw [Alg.mul_c]; apply Finset.sum_eq_zero; intro s _
        apply Finset.sum_eq_zero; intro l _
        by_cases hl : srcV l = v
        · simp [mCoef_zero_src (show srcV l ≠ srcV j by rw [hl]; exact fun e => hj e.symm)]
        · simp [xa, hl]
      simp [this]
  smul_zero a := Proj.ext fun k => by
    change (∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, a.c r * (0 : K) * mCoef r j.1 k.1) = 0
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [mul_zero, zero_mul]
  smul_add a x y := Proj.ext fun k => by
    change (∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, a.c r * (x.val j + y.val j) * mCoef r j.1 k.1) =
      (∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, a.c r * x.val j * mCoef r j.1 k.1) +
      (∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, a.c r * y.val j * mCoef r j.1 k.1)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  add_smul a b x := Proj.ext fun k => by
    change (∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, (a.c r + b.c r) * x.val j * mCoef r j.1 k.1) =
      (∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, a.c r * x.val j * mCoef r j.1 k.1) +
      (∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, b.c r * x.val j * mCoef r j.1 k.1)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  zero_smul x := Proj.ext fun k => by
    change (∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, (0 : K) * x.val j * mCoef r j.1 k.1) = 0
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [zero_mul, zero_mul]

lemma Proj.smul_val {v : Fin 5} (a : Alg) (x : Proj v) (k : { k : Fin 18 // srcV k = v }) :
    (a • x).val k = ∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, a.c r * x.val j * mCoef r j.1 k.1 := rfl

lemma Proj.bas_smul_val {v : Fin 5} (r : Fin 18) (x : Proj v) (k : { k : Fin 18 // srcV k = v }) :
    (bas r • x).val k = ∑ j : { j : Fin 18 // srcV j = v }, x.val j * mCoef r j.1 k.1 := by
  rw [Proj.smul_val, Finset.sum_eq_single r]
  · simp [bas]
  · intro r' _ hr'; simp [bas, hr']
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Coinduced (injective) left `Alg`-module `CoInd v = D(e_v A)`, realized on `{i // dstV i = v} → K`. -/
structure CoInd (v : Fin 5) where
  val : { i : Fin 18 // dstV i = v } → K

lemma CoInd.ext {v : Fin 5} {x y : CoInd v} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

instance (v : Fin 5) : AddCommGroup (CoInd v) :=
  Equiv.addCommGroup
    { toFun := CoInd.val, invFun := CoInd.mk, left_inv := fun ⟨_⟩ => rfl, right_inv := fun _ => rfl }

lemma CoInd.add_val {v : Fin 5} (x y : CoInd v) (i) : (x + y).val i = x.val i + y.val i := rfl
lemma CoInd.zero_val {v : Fin 5} (i) : (0 : CoInd v).val i = 0 := rfl

instance (v : Fin 5) : Module Alg (CoInd v) where
  smul a x := ⟨fun i => ∑ r : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, a.c r * mCoef i.1 r j.1 * x.val j⟩
  one_smul x := CoInd.ext fun i => by
    change (∑ r, ∑ j : { j : Fin 18 // dstV j = v }, algOne.c r * mCoef i.1 r j.1 * x.val j) = x.val i
    rw [Finset.sum_comm]
    have hstep : ∀ j : { j : Fin 18 // dstV j = v },
        (∑ r : Fin 18, algOne.c r * mCoef i.1 r j.1 * x.val j) =
        (bas i.1 * algOne).c j.1 * x.val j := by
      intro j
      symm
      rw [Alg.mul_c, Finset.sum_eq_single i.1]
      · rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _
        have hb : (bas i.1).c i.1 = 1 := if_pos rfl
        rw [hb, one_mul]
      · intro s _ hs
        have hb : (bas i.1).c s = 0 := if_neg hs
        exact Finset.sum_eq_zero fun r _ => by rw [hb, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i.1) h
    simp_rw [hstep]
    change (∑ j : { j : Fin 18 // dstV j = v }, (bas i.1 * algOne).c j.1 * x.val j) = x.val i
    have h1 : bas i.1 * algOne = bas i.1 := algMul_one_right (bas i.1)
    rw [h1, Finset.sum_eq_single i]
    · simp [bas]
    · intro j _ hji; simp [bas, show j.1 ≠ i.1 from fun h => hji (Subtype.ext h)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  mul_smul a b x := CoInd.ext fun i => by
    change (∑ r, ∑ j : { j : Fin 18 // dstV j = v }, (a * b).c r * mCoef i.1 r j.1 * x.val j) =
      ∑ r, ∑ k : { k : Fin 18 // dstV k = v },
        a.c r * mCoef i.1 r k.1 * (∑ s, ∑ j, b.c s * mCoef k.1 s j.1 * x.val j)
    have hL : (∑ r, ∑ j : { j : Fin 18 // dstV j = v }, (a * b).c r * mCoef i.1 r j.1 * x.val j) =
        ∑ r, ∑ s, ∑ j : { j : Fin 18 // dstV j = v },
          a.c r * b.c s * (∑ k : Fin 18, mCoef r s k * mCoef i.1 k j.1) * x.val j := by
      trans ∑ k : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, ∑ r : Fin 18, ∑ s : Fin 18,
          a.c r * b.c s * (mCoef r s k * mCoef i.1 k j.1) * x.val j
      · apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro j _
        rw [Alg.mul_c, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro s _; ring
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext j; arg 2; ext r; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum, Finset.sum_mul]
    rw [hL]
    have hR : ∀ r s (j : { j : Fin 18 // dstV j = v }),
        (∑ k : Fin 18, mCoef r s k * mCoef i.1 k j.1) =
        ∑ k : { k : Fin 18 // dstV k = v }, mCoef i.1 r k.1 * mCoef k.1 s j.1 := by
      intro r s j
      rw [← mCoef_assoc i.1 r s j.1]
      exact sum_subtype_eq (P := fun k => dstV k = v) _ (fun k hk => by
        rw [mCoef_zero_dst (show dstV i.1 ≠ dstV k by rw [i.2]; exact fun e => hk e.symm), zero_mul])
    trans ∑ r : Fin 18, ∑ s : Fin 18, ∑ j : { j : Fin 18 // dstV j = v },
        a.c r * b.c s * (∑ k : { k : Fin 18 // dstV k = v }, mCoef i.1 r k.1 * mCoef k.1 s j.1) * x.val j
    · apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro j _
      rw [hR r s j]
    trans ∑ r : Fin 18, ∑ s : Fin 18, ∑ k : { k : Fin 18 // dstV k = v }, ∑ j : { j : Fin 18 // dstV j = v },
        a.c r * mCoef i.1 r k.1 * (b.c s * mCoef k.1 s j.1 * x.val j)
    · apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _
      trans ∑ j : { j : Fin 18 // dstV j = v }, ∑ k : { k : Fin 18 // dstV k = v },
          a.c r * b.c s * (mCoef i.1 r k.1 * mCoef k.1 s j.1) * x.val j
      · apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum, Finset.sum_mul]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro j _; ring
    · apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]
  smul_zero a := CoInd.ext fun i => by
    change (∑ r : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, a.c r * mCoef i.1 r j.1 * (0 : K)) = 0
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => mul_zero _
  smul_add a x y := CoInd.ext fun i => by
    change (∑ r : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, a.c r * mCoef i.1 r j.1 * (x.val j + y.val j)) =
      (∑ r : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, a.c r * mCoef i.1 r j.1 * x.val j) +
      (∑ r : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, a.c r * mCoef i.1 r j.1 * y.val j)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  add_smul a b x := CoInd.ext fun i => by
    change (∑ r : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, (a.c r + b.c r) * mCoef i.1 r j.1 * x.val j) =
      (∑ r : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, a.c r * mCoef i.1 r j.1 * x.val j) +
      (∑ r : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, b.c r * mCoef i.1 r j.1 * x.val j)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  zero_smul x := CoInd.ext fun i => by
    change (∑ r : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, (0 : K) * mCoef i.1 r j.1 * x.val j) = 0
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [zero_mul, zero_mul]

lemma CoInd.smul_val {v : Fin 5} (a : Alg) (x : CoInd v) (i : { i : Fin 18 // dstV i = v }) :
    (a • x).val i = ∑ r : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, a.c r * mCoef i.1 r j.1 * x.val j := rfl

lemma CoInd.bas_smul_idem {v : Fin 5} (x : CoInd v) (i : { i : Fin 18 // dstV i = v }) :
    (bas i.1 • x).val ⟨idemIdx v, multTbl_idem_dst v⟩ = x.val i := by
  rw [CoInd.smul_val, Finset.sum_eq_single i.1]
  · rw [Finset.sum_eq_single i]
    · simp [bas, mCoef, multTbl_idem_left, i.2]
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      simp [bas, mCoef, multTbl_idem_left, i.2, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro r _ hr; simp [bas, hr]
  · intro h; exact absurd (Finset.mem_univ i.1) h

lemma CoInd.algebraMap_smul_idem {v : Fin 5} (t : K) (x : CoInd v) :
    (algebraMap K Alg t • x).val ⟨idemIdx v, multTbl_idem_dst v⟩ = t * x.val ⟨idemIdx v, multTbl_idem_dst v⟩ := by
  have heq : algebraMap K Alg t = t • (1 : Alg) := Algebra.algebraMap_eq_smul_one t
  rw [heq, CoInd.smul_val]
  have h1 : (t • (1 : Alg) : Alg) = t • algOne := rfl
  rw [h1]
  have hmul : (∑ r, ∑ j : { j : Fin 18 // dstV j = v }, (t • algOne).c r * mCoef (idemIdx v) r j.1 * x.val j) =
      t * (algOne • x).val ⟨idemIdx v, multTbl_idem_dst v⟩ := by
    rw [CoInd.smul_val, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    change (t * algOne.c r) * mCoef (idemIdx v) r j.1 * x.val j = _
    ring
  rw [hmul, show (algOne : Alg) = 1 from rfl, one_smul]

/-- Every `CoInd v` is an injective left `Alg`-module (valid for all `X, Y` in any universe). -/
instance CoInd.instInjective (v : Fin 5) : Module.Injective Alg (CoInd v) := by
  refine ⟨fun {X Y} _ _ _ _ g hg f => ?_⟩
  let _ : Module K X := Module.compHom X (algebraMap K Alg)
  let _ : Module K Y := Module.compHom Y (algebraMap K Alg)
  let gK : X →ₗ[K] Y :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun t x => g.map_smul (algebraMap K Alg t) x }
  have hgK : Function.Injective gK := hg
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective gK (LinearMap.ker_eq_bot.mpr hgK)
  let φ : X →ₗ[K] K :=
    { toFun := fun x => (f x).val ⟨idemIdx v, multTbl_idem_dst v⟩
      map_add' := fun x₁ x₂ => by rw [map_add, CoInd.add_val]
      map_smul' := fun t x => by
        change (f (algebraMap K Alg t • x)).val ⟨idemIdx v, multTbl_idem_dst v⟩ =
          t * (f x).val ⟨idemIdx v, multTbl_idem_dst v⟩
        rw [map_smul, CoInd.algebraMap_smul_idem] }
  let ψ : Y →ₗ[K] K := φ.comp r
  let F : Y →ₗ[Alg] CoInd v :=
    { toFun := fun y => ⟨fun i => ψ (bas i.1 • y)⟩
      map_add' := fun y₁ y₂ => CoInd.ext fun i => by
        change ψ (bas i.1 • (y₁ + y₂)) = ψ (bas i.1 • y₁) + ψ (bas i.1 • y₂)
        rw [smul_add, map_add]
      map_smul' := fun a y => CoInd.ext fun i => by
        change ψ (bas i.1 • (a • y)) =
          ∑ s : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, a.c s * mCoef i.1 s j.1 * ψ (bas j.1 • y)
        rw [← mul_smul]
        have hba : bas i.1 * a =
            ∑ s : Fin 18, ∑ j : { j : Fin 18 // dstV j = v }, (a.c s * mCoef i.1 s j.1) • bas j.1 := by
          trans ∑ j : Fin 18, (bas i.1 * a).c j • bas j
          · exact Alg.eq_sum_bas (bas i.1 * a)
          rw [sum_subtype_eq (P := fun j => dstV j = v)]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            rw [Alg.mul_c, Finset.sum_eq_single i.1]
            · rw [Finset.sum_smul]
              apply Finset.sum_congr rfl; intro s _
              have hb : (bas i.1).c i.1 = 1 := if_pos rfl
              rw [hb, one_mul]
            · intro t _ ht
              have hb : (bas i.1).c t = 0 := if_neg ht
              exact Finset.sum_eq_zero fun s _ => by rw [hb, zero_mul, zero_mul]
            · intro h; exact absurd (Finset.mem_univ i.1) h
          · intro j hj
            have hc : (bas i.1 * a).c j = 0 := by
              rw [Alg.mul_c, Finset.sum_eq_single i.1]
              · apply Finset.sum_eq_zero; intro s _
                rw [mCoef_zero_dst (show dstV i.1 ≠ dstV j by rw [i.2]; exact fun e => hj e.symm), mul_zero]
              · intro t _ ht
                have hb : (bas i.1).c t = 0 := if_neg ht
                exact Finset.sum_eq_zero fun s _ => by rw [hb, zero_mul, zero_mul]
              · intro h; exact absurd (Finset.mem_univ i.1) h
            rw [hc, zero_smul]
        rw [hba, Finset.sum_smul, map_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_smul, map_sum]
        apply Finset.sum_congr rfl; intro j _
        have hsm : ((a.c s * mCoef i.1 s j.1) • bas j.1) • y =
            algebraMap K Alg (a.c s * mCoef i.1 s j.1) • (bas j.1 • y) := by
          rw [Algebra.smul_def, mul_smul]
        rw [hsm]
        exact ψ.map_smul (a.c s * mCoef i.1 s j.1) (bas j.1 • y) }
  refine ⟨F, fun x => CoInd.ext fun i => ?_⟩
  change φ (r (bas i.1 • g x)) = (f x).val i
  rw [← map_smul g]
  change φ (r (gK (bas i.1 • x))) = (f x).val i
  have hrg : r (gK (bas i.1 • x)) = bas i.1 • x := LinearMap.congr_fun hr (bas i.1 • x)
  rw [hrg]
  change (f (bas i.1 • x)).val ⟨idemIdx v, multTbl_idem_dst v⟩ = (f x).val i
  rw [map_smul, CoInd.bas_smul_idem]

/-- Dual vertex map: `0 ↦ 1, 1 ↦ 2, 3 ↦ 3, 4 ↦ 4` (dummy `2 ↦ 0`). -/
def dualV : Fin 5 → Fin 5
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4

/-- Basis bijection realizing `Proj v ≃ₗ[Alg] CoInd (dualV v)` for `v ∈ {0, 1, 3, 4}`. -/
def isoIdx (k : Fin 18) : Fin 18 :=
  match k.1 with
  | 0 => 3 | 3 => 1 | 1 => 4 | 4 => 2 | 2 => 0
  | _ => partnerB k

/-- Inverse basis map `CoInd (dualV v) → Proj v`. -/
def isoInv (j : Fin 18) : Fin 18 :=
  match j.1 with
  | 3 => 0 | 1 => 3 | 4 => 1 | 2 => 4 | 0 => 2
  | _ => partnerB j

lemma isoIdx_dst : ∀ k : Fin 18, srcV k ≠ 2 → dstV (isoIdx k) = dualV (srcV k) := by decide

lemma isoInv_isoIdx : ∀ k : Fin 18, srcV k ≠ 2 → isoInv (isoIdx k) = k := by decide
lemma isoIdx_isoInv : ∀ j : Fin 18, dstV j ≠ 0 → isoIdx (isoInv j) = j := by decide
lemma isoInv_src : ∀ (v : Fin 5) (j : Fin 18), v ≠ 2 → dstV j = dualV v → srcV (isoInv j) = v := by
  decide

lemma multTbl_iso : ∀ (v : Fin 5) (r i j : Fin 18), v ≠ 2 → srcV i = v → srcV j = v →
    (multTbl r i = some j) = (multTbl (isoIdx j) r = some (isoIdx i)) := by
  decide

/-- Explicit `Alg`-linear isomorphism `Proj v ≃ₗ[Alg] CoInd (dualV v)` for `v ≠ 2`. -/
def projEquivCoInd (v : Fin 5) (hv : v ≠ 2) : Proj v ≃ₗ[Alg] CoInd (dualV v) where
  toFun x := ⟨fun j => x.val ⟨isoInv j.1, isoInv_src v j.1 hv j.2⟩⟩
  invFun y := ⟨fun i => y.val ⟨isoIdx i.1, by rw [isoIdx_dst i.1 (by rw [i.2]; exact hv), i.2]⟩⟩
  left_inv x := Proj.ext fun i => by
    change x.val ⟨isoInv (isoIdx i.1), _⟩ = x.val i
    congr 1; exact Subtype.ext (isoInv_isoIdx i.1 (by rw [i.2]; exact hv))
  right_inv y := CoInd.ext fun j => by
    have hd : dstV j.1 ≠ 0 := by rw [j.2]; fin_cases v <;> simp_all [dualV]
    change y.val ⟨isoIdx (isoInv j.1), _⟩ = y.val j
    congr 1; exact Subtype.ext (isoIdx_isoInv j.1 hd)
  map_add' _ _ := CoInd.ext fun _ => rfl
  map_smul' a x := CoInd.ext fun j => by
    have hd : dstV j.1 ≠ 0 := by rw [j.2]; fin_cases v <;> simp_all [dualV]
    change (∑ r : Fin 18, ∑ i : { i : Fin 18 // srcV i = v },
        a.c r * x.val i * mCoef r i.1 (isoInv j.1)) =
      ∑ r : Fin 18, ∑ k : { k : Fin 18 // dstV k = dualV v },
        a.c r * mCoef j.1 r k.1 * x.val ⟨isoInv k.1, isoInv_src v k.1 hv k.2⟩
    apply Finset.sum_congr rfl; intro r _
    refine Finset.sum_bij
      (fun i _ => ⟨isoIdx i.1, by rw [isoIdx_dst i.1 (by rw [i.2]; exact hv), i.2]⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Subtype.ext (by
        have h1 : isoIdx i₁.1 = isoIdx i₂.1 := congrArg Subtype.val h
        have := congrArg isoInv h1
        rw [isoInv_isoIdx i₁.1 (by rw [i₁.2]; exact hv),
            isoInv_isoIdx i₂.1 (by rw [i₂.2]; exact hv)] at this
        exact this))
      (fun k _ => ⟨⟨isoInv k.1, isoInv_src v k.1 hv k.2⟩, Finset.mem_univ _,
        Subtype.ext (isoIdx_isoInv k.1 (by rw [k.2]; fin_cases v <;> simp_all [dualV]))⟩)
      (fun i _ => ?_)
    have h1 : isoInv (isoIdx i.1) = i.1 := isoInv_isoIdx i.1 (by rw [i.2]; exact hv)
    have h2 : mCoef r i.1 (isoInv j.1) = mCoef j.1 r (isoIdx i.1) := by
      simp only [mCoef]
      have hm := multTbl_iso v r i.1 (isoInv j.1) hv i.2 (isoInv_src v j.1 hv j.2)
      rw [isoIdx_isoInv j.1 hd] at hm
      simp [hm]
    simp only [h1, h2]; ring

/-- Hence `Proj v` is an injective left `Alg`-module for `v = 0, 1, 3, 4`! -/
lemma proj_injective (v : Fin 5) (hv : v ≠ 2) : Module.Injective Alg (Proj v) := by
  let e := projEquivCoInd v hv
  refine ⟨fun {X Y} _ _ _ _ g hg f => ?_⟩
  obtain ⟨h, hh⟩ := Module.Injective.out (Q := CoInd (dualV v)) g hg (e.toLinearMap.comp f)
  refine ⟨e.symm.toLinearMap.comp h, fun x => ?_⟩
  change e.symm (h (g x)) = f x
  rw [hh x]; exact e.symm_apply_apply (f x)

/-- The regular left module `Alg` decomposes as `Π v : Fin 5, Proj v`. -/
def algEquivPiProj : Alg ≃ₗ[Alg] (∀ v : Fin 5, Proj v) where
  toFun a v := ⟨fun i => a.c i.1⟩
  invFun f := ⟨fun i => (f (srcV i)).val ⟨i, rfl⟩⟩
  left_inv a := Alg.ext fun _ => rfl
  right_inv f := funext fun v => Proj.ext fun i => by
    change (f (srcV i.1)).val ⟨i.1, rfl⟩ = (f v).val i
    cases i with | mk k hk => subst hk; rfl
  map_add' _ _ := funext fun _ => Proj.ext fun _ => rfl
  map_smul' a x := funext fun v => Proj.ext fun k => by
    change (a * x).c k.1 = ∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, a.c r * x.c j.1 * mCoef r j.1 k.1
    rw [Alg.mul_c]
    apply Finset.sum_congr rfl; intro r _
    exact sum_subtype_eq (P := fun j => srcV j = v) _ (fun j hj => by
      rw [mCoef_zero_src (by rw [k.2]; exact hj), mul_zero])

/-- Socle vector of `CoInd v`. -/
def socVec (v : Fin 5) : CoInd v := ⟨fun i => if i.1 = idemIdx v then 1 else 0⟩

lemma socVec_ne_zero (v : Fin 5) : socVec v ≠ 0 := by
  intro h
  have := congrArg (fun x : CoInd v => x.val ⟨idemIdx v, multTbl_idem_dst v⟩) h
  simp [socVec, CoInd.zero_val] at this

lemma zmod2_ne_zero_eq_one {t : K} (ht : t ≠ 0) : t = 1 := by
  fin_cases t
  · exact absurd rfl ht
  · rfl

lemma exists_max_deg_nonzero {v : Fin 5} (x : CoInd v) (hx : x ≠ 0) :
    ∃ i : { i : Fin 18 // dstV i = v }, x.val i ≠ 0 ∧ ∀ j : { j : Fin 18 // dstV j = v }, bdeg i.1 < bdeg j.1 → x.val j = 0 := by
  have hne : (Finset.univ.filter fun i : { i : Fin 18 // dstV i = v } => x.val i ≠ 0).Nonempty := by
    by_contra hemp
    apply hx; apply CoInd.ext; intro i
    by_contra hi
    exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ (fun i => bdeg i.1) hne
  refine ⟨i, (Finset.mem_filter.mp hi).2, fun j hj => ?_⟩
  by_contra hj0
  have := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩)
  omega

lemma bas_smul_max_eq_socVec {v : Fin 5} (x : CoInd v) (i : { i : Fin 18 // dstV i = v })
    (hi : x.val i ≠ 0) (hmax : ∀ j : { j : Fin 18 // dstV j = v }, bdeg i.1 < bdeg j.1 → x.val j = 0) :
    bas i.1 • x = socVec v := by
  apply CoInd.ext; intro k
  by_cases hk : k.1 = idemIdx v
  · have hke : k = ⟨idemIdx v, multTbl_idem_dst v⟩ := Subtype.ext hk
    rw [hke, CoInd.bas_smul_idem, zmod2_ne_zero_eq_one hi]
    simp [socVec]
  · change (∑ r, ∑ j : { j : Fin 18 // dstV j = v }, (bas i.1).c r * mCoef k.1 r j.1 * x.val j) =
      if k.1 = idemIdx v then 1 else 0
    rw [if_neg hk, Finset.sum_eq_single i.1]
    · apply Finset.sum_eq_zero; intro j _
      have hb : (bas i.1).c i.1 = 1 := if_pos rfl
      rw [hb, one_mul]
      by_cases hm : multTbl k.1 i.1 = some j.1
      · have hlt : bdeg i.1 < bdeg j.1 :=
          bdeg_lt_of_mul_nonidem k.1 i.1 j.1 hm (by rw [k.2]; exact hk)
        simp [hmax j hlt]
      · simp [mCoef, hm]
    · intro r _ hr; simp [bas, hr]
    · intro h; exact absurd (Finset.mem_univ i.1) h

/-- Simple left `Alg`-module `S_v` at vertex `v`, realized as `K` with `a • t = a.c (idemIdx v) * t`. -/
structure Simp (v : Fin 5) where
  val : K

lemma Simp.ext {v : Fin 5} {x y : Simp v} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance (v : Fin 5) : AddCommGroup (Simp v) :=
  Equiv.addCommGroup
    { toFun := Simp.val, invFun := Simp.mk, left_inv := fun ⟨_⟩ => rfl, right_inv := fun _ => rfl }

lemma multTbl_eq_idem : ∀ (v : Fin 5) (i j : Fin 18),
    multTbl i j = some (idemIdx v) ↔ i = idemIdx v ∧ j = idemIdx v := by
  decide

lemma mCoef_eq_idem (v : Fin 5) (i j : Fin 18) :
    mCoef i j (idemIdx v) = if i = idemIdx v ∧ j = idemIdx v then 1 else 0 := by
  simp only [mCoef, multTbl_eq_idem]

instance (v : Fin 5) : Module Alg (Simp v) where
  smul a x := ⟨a.c (idemIdx v) * x.val⟩
  one_smul x := Simp.ext (by
    change algOne.c (idemIdx v) * x.val = x.val
    have : algOne.c (idemIdx v) = 1 := by fin_cases v <;> decide
    simp [this])
  mul_smul a b x := Simp.ext (by
    change (a * b).c (idemIdx v) * x.val = a.c (idemIdx v) * (b.c (idemIdx v) * x.val)
    rw [Alg.mul_c]
    simp_rw [mCoef_eq_idem]
    rw [Finset.sum_eq_single (idemIdx v)]
    · rw [Finset.sum_eq_single (idemIdx v)]
      · simp [mul_assoc]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h)
  smul_zero a := Simp.ext (mul_zero _)
  smul_add a x y := Simp.ext (mul_add _ _ _)
  add_smul a b x := Simp.ext (add_mul _ _ _)
  zero_smul x := Simp.ext (zero_mul _)

lemma Simp.smul_val {v : Fin 5} (a : Alg) (x : Simp v) :
    (a • x).val = a.c (idemIdx v) * x.val := rfl

/-- `Simp 0 ≃ₗ[Alg] CoInd 0` (so `Simp 0` is injective). -/
lemma dstV_eq_zero_iff : ∀ k : Fin 18, dstV k = 0 ↔ k = 0 := by decide

lemma multTbl_zero_left_eq_zero : ∀ r : Fin 18, multTbl 0 r = some 0 ↔ r = 0 := by decide

def simp0EquivCoInd0 : Simp 0 ≃ₗ[Alg] CoInd 0 where
  toFun x := ⟨fun _ => x.val⟩
  invFun y := ⟨y.val ⟨0, rfl⟩⟩
  left_inv _ := Simp.ext rfl
  right_inv y := CoInd.ext fun i => by
    have hi : i = ⟨0, rfl⟩ := Subtype.ext ((dstV_eq_zero_iff i.1).mp i.2)
    rw [hi]
  map_add' _ _ := CoInd.ext fun _ => rfl
  map_smul' a x := CoInd.ext fun i => by
    have hi : i.1 = 0 := (dstV_eq_zero_iff i.1).mp i.2
    change a.c 0 * x.val = ∑ r : Fin 18, ∑ j : { j : Fin 18 // dstV j = 0 }, a.c r * mCoef i.1 r j.1 * x.val
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single ⟨0, rfl⟩]
      · simp [hi, mCoef, (multTbl_zero_left_eq_zero 0).mpr rfl]
      · intro j _ hj; exact absurd (Subtype.ext ((dstV_eq_zero_iff j.1).mp j.2)) hj
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      apply Finset.sum_eq_zero; intro j _
      have hj : j.1 = 0 := (dstV_eq_zero_iff j.1).mp j.2
      have hm : multTbl 0 r ≠ some 0 := fun h => hr ((multTbl_zero_left_eq_zero r).mp h)
      simp [hi, hj, mCoef, hm]
    · intro h; exact absurd (Finset.mem_univ _) h



open CategoryTheory OMA.S_mo_332531

/-! ### Part 1: `IsSplitBasicSystem K Alg idem` -/

lemma bdeg_mul_eq : ∀ i j k : Fin 18, multTbl i j = some k → bdeg i + bdeg j = bdeg k := by
  decide

lemma bdeg_pos_of_nonidem : ∀ i : Fin 18, (∀ v : Fin 5, i ≠ idemIdx v) → 1 ≤ bdeg i := by
  decide

lemma bdeg_eq_zero_iff : ∀ i : Fin 18, bdeg i = 0 ↔ ∃ v : Fin 5, i = idemIdx v := by
  decide

lemma bdeg_le_two : ∀ i : Fin 18, bdeg i ≤ 2 := by
  decide

/-- `DegGE d x` means all basis coordinates of `x` with degree `< d` vanish. -/
def DegGE (d : ℕ) (x : Alg) : Prop := ∀ k : Fin 18, bdeg k < d → x.c k = 0

lemma degGE_mul {d₁ d₂ : ℕ} {x y : Alg} (hx : DegGE d₁ x) (hy : DegGE d₂ y) :
    DegGE (d₁ + d₂) (x * y) := by
  intro k hk
  rw [Alg.mul_c]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hm : multTbl i j = some k
  · have hdeg : bdeg i + bdeg j = bdeg k := bdeg_mul_eq i j k hm
    by_cases hi : bdeg i < d₁
    · rw [hx i hi, zero_mul, zero_mul]
    · have hj : bdeg j < d₂ := by omega
      rw [hy j hj, mul_zero, zero_mul]
  · simp [mCoef, hm]

lemma eq_zero_of_degGE_three {x : Alg} (hx : DegGE 3 x) : x = 0 := by
  apply Alg.ext; intro k
  have hle : bdeg k ≤ 2 := bdeg_le_two k
  exact hx k (by omega)

lemma isUnit_one_add_of_degGE_one {u : Alg} (hu : DegGE 1 u) : IsUnit (1 + u) := by
  have h3 : u * u * u = 0 := eq_zero_of_degGE_three (degGE_mul (degGE_mul hu hu) hu)
  have hmulL : (1 + u) * (1 - u + u * u) = 1 := by
    calc (1 + u) * (1 - u + u * u) = 1 + u * u * u := by noncomm_ring
      _ = 1 := by rw [h3, add_zero]
  have hmulR : (1 - u + u * u) * (1 + u) = 1 := by
    calc (1 - u + u * u) * (1 + u) = 1 + u * u * u := by noncomm_ring
      _ = 1 := by rw [h3, add_zero]
  exact ⟨⟨1 + u, 1 - u + u * u, hmulL, hmulR⟩, rfl⟩

lemma degGE_one_mem_jacobson {r : Alg} (hr : DegGE 1 r) : r ∈ Ring.jacobson Alg := by
  change r ∈ Module.jacobson Alg Alg
  rw [Module.jacobson, Submodule.mem_sInf]
  intro M hM
  by_contra hrM
  have hlt : M < M ⊔ Submodule.span Alg {r} :=
    lt_of_le_of_ne le_sup_left fun heq => hrM (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
  have htop : M ⊔ Submodule.span Alg {r} = ⊤ := hM.2 _ hlt
  have h1mem : (1 : Alg) ∈ M ⊔ Submodule.span Alg {r} := htop ▸ Submodule.mem_top
  obtain ⟨m, hm, t, ht, hmt⟩ := Submodule.mem_sup.mp h1mem
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp ht
  have hm_eq : m = 1 + (-(y * r)) := by
    have : m + y * r = 1 := hmt
    calc m = m + y * r - y * r := by abel
      _ = 1 - y * r := by rw [this]
      _ = 1 + (-(y * r)) := by abel
  have hdeg : DegGE 1 (-(y * r)) := by
    have hy : DegGE 0 y := fun _ h => absurd h (Nat.not_lt_zero _)
    have hyr : DegGE 1 (y * r) := by
      have := degGE_mul hy hr; rwa [zero_add] at this
    intro k hk
    change -(y * r).c k = 0
    rw [hyr k hk, neg_zero]
  obtain ⟨u, hu⟩ := isUnit_one_add_of_degGE_one hdeg
  have h1M : (1 : Alg) ∈ M := by
    have hmul : (↑u⁻¹ : Alg) * m = 1 := by rw [hm_eq, ← hu, Units.inv_mul]
    rw [← hmul]
    exact M.smul_mem (↑u⁻¹ : Alg) hm
  apply hM.1
  rw [eq_top_iff]
  intro a _
  simpa using M.smul_mem a h1M

lemma isSplitBasicSystem_alg : IsSplitBasicSystem K Alg idem := by
  refine ⟨⟨?_, sum_idem⟩, idem_ne_zero, ?_⟩
  · refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · change idem i * idem i = idem i
      rw [idem_mul_idem, if_pos rfl]
    · change idem i * idem j = 0
      rw [idem_mul_idem, if_neg hij]
  · intro a
    refine ⟨fun v => a.c (idemIdx v), degGE_one_mem_jacobson ?_⟩
    intro k hk
    have hdeg0 : bdeg k = 0 := by omega
    obtain ⟨v₀, rfl⟩ := (bdeg_eq_zero_iff k).mp hdeg0
    rw [Alg.sub_c, Alg.sum_c, Finset.sum_eq_single v₀]
    · rw [Alg.smul_c]
      change a.c (idemIdx v₀) - a.c (idemIdx v₀) * (if idemIdx v₀ = idemIdx v₀ then 1 else 0) = 0
      simp
    · intro v _ hvv
      rw [Alg.smul_c]
      have hne : idemIdx v₀ ≠ idemIdx v := fun e => hvv (idemIdx_inj v₀ v e).symm
      change a.c (idemIdx v) * (if idemIdx v₀ = idemIdx v then 1 else 0) = 0
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ v₀) h

/-! ### Part 2: `cartanDet K Alg idem = 1` -/

lemma cartan_entry (i j : Fin 5) :
    (Module.finrank K (LinearMap.range ((LinearMap.mulLeft K (idem i)).comp
      (LinearMap.mulRight K (idem j)))) : ℤ) =
    ((Finset.univ.filter fun k : Fin 18 => dstV k = i ∧ srcV k = j).card : ℤ) := by
  let R := LinearMap.range ((LinearMap.mulLeft K (idem i)).comp (LinearMap.mulRight K (idem j)))
  let P (k : Fin 18) := dstV k = i ∧ srcV k = j
  let e : R ≃ₗ[K] ({ k : Fin 18 // P k } → K) :=
    { toFun := fun x k => x.1.c k.1
      invFun := fun f =>
        ⟨⟨fun k => if h : P k then f ⟨k, h⟩ else 0⟩, by
          let y : Alg := ⟨fun k => if h : P k then f ⟨k, h⟩ else 0⟩
          refine ⟨y, Alg.ext fun k => ?_⟩
          change (idem i * (y * idem j)).c k = y.c k
          rw [← mul_assoc, idem_mul_idem_c]
          by_cases h : P k
          · simp [y, h, h.1, h.2]
          · have h' : ¬ (srcV k = j ∧ dstV k = i) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
            simp [y, h, h']⟩
      left_inv := fun ⟨x, ⟨y, hy⟩⟩ => Subtype.ext (Alg.ext fun k => by
        change (if h : P k then x.c k else 0) = x.c k
        by_cases h : P k
        · simp [h]
        · rw [dif_neg h]
          have h' : ¬ (srcV k = j ∧ dstV k = i) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
          have hx : x = idem i * (y * idem j) := hy.symm
          rw [hx, ← mul_assoc, idem_mul_idem_c, if_neg h'])
      right_inv := fun f => funext fun k => by
        change (if h : P k.1 then f ⟨k.1, h⟩ else 0) = f k
        simp [k.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfr : Module.finrank K R = Fintype.card { k : Fin 18 // P k } := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hcard : Fintype.card { k : Fin 18 // P k } = (Finset.univ.filter P).card :=
    Fintype.card_subtype P
  exact_mod_cast hfr.trans hcard

def cartanMat : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => 1 | 1, 1 => 1
    | 2, 1 => 1 | 2, 2 => 1
    | 3, 3 => 2 | 3, 4 => 3
    | 4, 3 => 3 | 4, 4 => 5
    | _, _ => 0

lemma cartanMat_eq_filter :
    (Matrix.of fun i j : Fin 5 =>
      ((Finset.univ.filter fun k : Fin 18 => dstV k = i ∧ srcV k = j).card : ℤ)) =
    cartanMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma cartanMat_det : cartanMat.det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, Fin.isValue]
  simp [cartanMat, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Fin.succAbove]

lemma cartanDet_alg : cartanDet K Alg idem = 1 := by
  unfold cartanDet
  have hmat : (Matrix.of fun i j : Fin 5 =>
      (Module.finrank K (LinearMap.range ((LinearMap.mulLeft K (idem i)).comp
        (LinearMap.mulRight K (idem j)))) : ℤ)) = cartanMat := by
    rw [← cartanMat_eq_filter]
    ext i j; exact cartan_entry i j
  rw [hmat, cartanMat_det]

/-! ### Part 3: Categorical helpers for `Ext` and exact sequences -/

lemma moduleCat_shortExact {X Y Z : Type} [AddCommGroup X] [Module Alg X]
    [AddCommGroup Y] [Module Alg Y] [AddCommGroup Z] [Module Alg Z]
    (f : X →ₗ[Alg] Y) (g : Y →ₗ[Alg] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      ext x; exact hex.apply_apply_eq_zero x)).ShortExact := by
  have hmono : Mono (ModuleCat.ofHom f) := (ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mpr hf
  have hepi : Epi (ModuleCat.ofHom g) := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom g)).mpr hg
  refine ShortComplex.ShortExact.mk' ?_ hmono hepi
  rw [ShortComplex.moduleCat_exact_iff]
  exact fun x hx => (hex x).mp hx

lemma cat_injective_of_module_injective (Y : Type) [AddCommGroup Y] [Module Alg Y]
    [Module.Injective Alg Y] : Injective (ModuleCat.of Alg Y) := by
  refine ⟨fun {M N} f g hf => ?_⟩
  have hinj : Function.Injective g.hom := (ModuleCat.mono_iff_injective g).mp hf
  obtain ⟨h, hh⟩ := Module.Injective.out (Q := Y) g.hom hinj f.hom
  exact ⟨ModuleCat.ofHom h, by ext x; exact hh x⟩

lemma cat_projective_of_module_projective (P : Type) [AddCommGroup P] [Module Alg P]
    [Module.Projective Alg P] : Projective (ModuleCat.of Alg P) := by
  refine ⟨fun {M N} f g hg => ?_⟩
  have hsurj : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).mp hg
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g.hom f.hom hsurj
  exact ⟨ModuleCat.ofHom h, by ext x; exact LinearMap.congr_fun hh x⟩

lemma ext_subsingleton_shift_inj {S : ShortComplex (ModuleCat.{0} Alg)} (hS : S.ShortExact)
    [Injective S.X₂] {n : ℕ} (X : ModuleCat.{0} Alg)
    (h3 : Subsingleton (Abelian.Ext.{0} X S.X₃ n)) :
    Subsingleton (Abelian.Ext.{0} X S.X₁ (n + 1)) := by
  have _ : Subsingleton (Abelian.Ext.{0} X S.X₂ (n + 1)) :=
    Abelian.Ext.subsingleton_of_injective X S.X₂ n
  refine subsingleton_of_forall_eq 0 fun x₁ => ?_
  have h0 : x₁.comp (Abelian.Ext.mk₀ S.f) (add_zero (n + 1)) = 0 := Subsingleton.elim _ _
  obtain ⟨x₃, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ X hS x₁ h0 rfl
  rw [Subsingleton.elim x₃ 0]; simp

lemma ext_subsingleton_shift_proj {S : ShortComplex (ModuleCat.{0} Alg)} (hS : S.ShortExact)
    [Projective S.X₂] {n : ℕ} (Y : ModuleCat.{0} Alg)
    (h3 : Subsingleton (Abelian.Ext.{0} S.X₃ Y (n + 2))) :
    Subsingleton (Abelian.Ext.{0} S.X₁ Y (n + 1)) := by
  have _ : Subsingleton (Abelian.Ext.{0} S.X₂ Y (n + 1)) :=
    Abelian.Ext.subsingleton_of_projective S.X₂ Y n
  refine subsingleton_of_forall_eq 0 fun x₁ => ?_
  have h0 : hS.extClass.comp x₁ (show 1 + (n + 1) = n + 2 by omega) = 0 := Subsingleton.elim _ _
  obtain ⟨x₂, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y x₁ (by omega) h0
  rw [Subsingleton.elim x₂ 0]; simp

lemma exists_section_of_ext1_subsingleton {S : ShortComplex (ModuleCat.{0} Alg)} (hS : S.ShortExact)
    (h1 : Subsingleton (Abelian.Ext.{0} S.X₃ S.X₁ 1)) :
    ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  have h0 : (Abelian.Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) = 0 := Subsingleton.elim _ _
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ S.X₃ hS (Abelian.Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) h0
  refine ⟨Abelian.Ext.homEquiv₀ x₂, ?_⟩
  apply Abelian.Ext.homEquiv₀.symm.injective
  change Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ x₂ ≫ S.g) = Abelian.Ext.mk₀ (𝟙 S.X₃)
  rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_homEquiv₀_apply]
  exact hx₂

instance injective_prod_inst {M₁ M₂ : Type} [AddCommGroup M₁] [Module Alg M₁]
    [AddCommGroup M₂] [Module Alg M₂]
    [Module.Injective Alg M₁] [Module.Injective Alg M₂] :
    Module.Injective Alg (M₁ × M₂) := by
  refine ⟨fun {X Y} _ _ _ _ g hg f => ?_⟩
  obtain ⟨h₁, hh₁⟩ := Module.Injective.out (Q := M₁) g hg ((LinearMap.fst Alg M₁ M₂).comp f)
  obtain ⟨h₂, hh₂⟩ := Module.Injective.out (Q := M₂) g hg ((LinearMap.snd Alg M₁ M₂).comp f)
  exact ⟨h₁.prod h₂, fun x => Prod.ext (hh₁ x) (hh₂ x)⟩

instance injective_pi_inst {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module Alg (M i)]
    [∀ i, Module.Injective Alg (M i)] : Module.Injective Alg (∀ i, M i) := by
  refine ⟨fun {X Y} _ _ _ _ g hg f => ?_⟩
  have hcoord : ∀ i : ι, ∃ hi : Y →ₗ[Alg] M i, ∀ x, hi (g x) = f x i := fun i =>
    Module.Injective.out (Q := M i) g hg ((LinearMap.proj i).comp f)
  choose h hh using hcoord
  exact ⟨LinearMap.pi h, fun x => funext fun i => hh i x⟩

lemma injective_of_retract {M N : Type} [AddCommGroup M] [Module Alg M]
    [AddCommGroup N] [Module Alg N] [Module.Injective Alg N]
    (i : M →ₗ[Alg] N) (r : N →ₗ[Alg] M) (hir : ∀ x, r (i x) = x) :
    Module.Injective Alg M := by
  refine ⟨fun {X Y} _ _ _ _ g hg f => ?_⟩
  obtain ⟨h, hh⟩ := Module.Injective.out (Q := N) g hg (i.comp f)
  exact ⟨r.comp h, fun x => by change r (h (g x)) = f x; rw [hh x]; exact hir (f x)⟩

lemma projective_proj (v : Fin 5) : Module.Projective Alg (Proj v) := by
  let i : Proj v →ₗ[Alg] (∀ w : Fin 5, Proj w) :=
    { toFun := fun x w => if h : w = v then h ▸ x else 0
      map_add' := fun x y => funext fun w => by
        by_cases h : w = v
        · subst h; simp
        · simp [h]
      map_smul' := fun a x => funext fun w => by
        by_cases h : w = v
        · subst h; simp
        · simp [h] }
  let r : (∀ w : Fin 5, Proj w) →ₗ[Alg] Proj v := LinearMap.proj v
  exact Module.Projective.of_split (algEquivPiProj.symm.toLinearMap.comp i)
    (r.comp algEquivPiProj.toLinearMap) (by
      ext x; change (algEquivPiProj (algEquivPiProj.symm (i x))) v = x
      rw [algEquivPiProj.apply_symm_apply]; simp [i])

instance projective_prod_inst {M₁ M₂ : Type} [AddCommGroup M₁] [Module Alg M₁]
    [AddCommGroup M₂] [Module Alg M₂]
    [Module.Projective Alg M₁] [Module.Projective Alg M₂] :
    Module.Projective Alg (M₁ × M₂) := by
  refine Module.Projective.of_lifting_property' ?_
  intro X Y _ _ _ _ f g hg
  obtain ⟨h₁, hh₁⟩ := Module.projective_lifting_property f (g.comp (LinearMap.inl Alg M₁ M₂)) hg
  obtain ⟨h₂, hh₂⟩ := Module.projective_lifting_property f (g.comp (LinearMap.inr Alg M₁ M₂)) hg
  refine ⟨h₁.coprod h₂, ?_⟩
  apply LinearMap.ext; rintro ⟨x, y⟩
  change f (h₁ x + h₂ y) = g (x, y)
  rw [map_add]
  have h1 : f (h₁ x) = g (x, 0) := LinearMap.congr_fun hh₁ x
  have h2 : f (h₂ y) = g (0, y) := LinearMap.congr_fun hh₂ y
  rw [h1, h2, ← map_add]; congr 1; exact Prod.ext (add_zero x) (zero_add y)

instance projective_pi_fin_inst {m : ℕ} {M : Type} [AddCommGroup M] [Module Alg M]
    [Module.Projective Alg M] : Module.Projective Alg (Fin m → M) := by
  refine Module.Projective.of_lifting_property' ?_
  intro X Y _ _ _ _ f g hg
  have hcoord : ∀ i : Fin m, ∃ hi : M →ₗ[Alg] X, f.comp hi = g.comp (LinearMap.single Alg (fun _ : Fin m => M) i) :=
    fun i => Module.projective_lifting_property f (g.comp (LinearMap.single Alg (fun _ : Fin m => M) i)) hg
  choose h hh using hcoord
  let H : (Fin m → M) →ₗ[Alg] X :=
    { toFun := fun v => ∑ i : Fin m, h i (v i)
      map_add' := fun u v => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => map_add (h i) (u i) (v i)
      map_smul' := fun a v => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul (h i) a (v i) }
  refine ⟨H, LinearMap.ext fun v => ?_⟩
  change f (∑ i : Fin m, h i (v i)) = g v
  rw [map_sum]
  have hv : v = ∑ i : Fin m, LinearMap.single Alg (fun _ : Fin m => M) i (v i) := by
    funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  conv_rhs => rw [hv, map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (hh i) (v i)

/-! ### Part 4: Minimal injective coresolution `0 → Alg → I₀ → I₁ → Simp 0 → 0` -/

abbrev I0Type : Type := Proj 0 × Proj 1 × Proj 1 × Proj 3 × Proj 4

instance : Module.Injective Alg (Proj 0) := proj_injective 0 (by decide)
instance : Module.Injective Alg (Proj 1) := proj_injective 1 (by decide)
instance : Module.Injective Alg (Proj 3) := proj_injective 3 (by decide)
instance : Module.Injective Alg (Proj 4) := proj_injective 4 (by decide)
instance : Module.Injective Alg (Simp 0) := by
  let e := simp0EquivCoInd0
  refine ⟨fun {X Y} _ _ _ _ g hg f => ?_⟩
  obtain ⟨h, hh⟩ := Module.Injective.out (Q := CoInd 0) g hg (e.toLinearMap.comp f)
  refine ⟨e.symm.toLinearMap.comp h, fun x => ?_⟩
  change e.symm (h (g x)) = f x
  rw [hh x]; exact e.symm_apply_apply (f x)

instance : Module.Projective Alg (Proj 0) := projective_proj 0
instance : Module.Projective Alg (Proj 1) := projective_proj 1
instance : Module.Projective Alg (Proj 3) := projective_proj 3
instance : Module.Projective Alg (Proj 4) := projective_proj 4

lemma srcV_eq_zero_cases : ∀ k : Fin 18, srcV k = 0 → k = 0 ∨ k = 3 := by decide
lemma srcV_eq_one_cases : ∀ k : Fin 18, srcV k = 1 → k = 1 ∨ k = 4 := by decide
lemma srcV_eq_two_cases : ∀ k : Fin 18, srcV k = 2 → k = 2 := by decide

/-- `f21 : Proj 2 →ₗ[Alg] Proj 1` sending `e₂ (2) ↦ b (4)`. -/
def f21Map : Proj 2 →ₗ[Alg] Proj 1 where
  toFun x := ⟨fun k => if k.1 = 4 then x.val ⟨2, rfl⟩ else 0⟩
  map_add' x y := Proj.ext fun k => by
    change (if k.1 = 4 then x.val ⟨2, rfl⟩ + y.val ⟨2, rfl⟩ else 0) =
      (if k.1 = 4 then x.val ⟨2, rfl⟩ else 0) + (if k.1 = 4 then y.val ⟨2, rfl⟩ else 0)
    split_ifs <;> simp
  map_smul' a x := Proj.ext fun k => by
    change (if k.1 = 4 then ∑ r, ∑ j : { j : Fin 18 // srcV j = 2 }, a.c r * x.val j * mCoef r j.1 2 else 0) =
      ∑ r, ∑ j : { j : Fin 18 // srcV j = 1 }, a.c r * (if j.1 = 4 then x.val ⟨2, rfl⟩ else 0) * mCoef r j.1 k.1
    have hsrc2 : ∀ j : { j : Fin 18 // srcV j = 2 }, j = ⟨2, rfl⟩ := fun j =>
      Subtype.ext (srcV_eq_two_cases j.1 j.2)
    have hmul24 : ∀ r : Fin 18, multTbl r 2 = some 2 ↔ multTbl r 4 = some 4 := by decide
    have hmul4k : ∀ (r t : Fin 18), srcV t = 1 → multTbl r 4 = some t → t = 4 := by decide
    by_cases hk : k.1 = 4
    · rw [if_pos hk]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_eq_single ⟨2, rfl⟩, Finset.sum_eq_single ⟨4, rfl⟩]
      · simp [hk, mCoef, hmul24 r]
      · intro j _ hj; rw [if_neg (fun h => hj (Subtype.ext h)), mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj; exact absurd (hsrc2 j) hj
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hk]
      symm
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.1 = 4
      · rw [if_pos hj, hj]
        have hm : multTbl r 4 ≠ some k.1 := fun h => hk (hmul4k r k.1 k.2 h)
        simp [mCoef, hm]
      · rw [if_neg hj, mul_zero, zero_mul]

/-- `g10 : Proj 1 →ₗ[Alg] Proj 0` sending `e₁ (1) ↦ a (3)` and `b (4) ↦ 0`. -/
def g10Map : Proj 1 →ₗ[Alg] Proj 0 where
  toFun x := ⟨fun k => if k.1 = 3 then x.val ⟨1, rfl⟩ else 0⟩
  map_add' x y := Proj.ext fun k => by
    change (if k.1 = 3 then x.val ⟨1, rfl⟩ + y.val ⟨1, rfl⟩ else 0) =
      (if k.1 = 3 then x.val ⟨1, rfl⟩ else 0) + (if k.1 = 3 then y.val ⟨1, rfl⟩ else 0)
    split_ifs <;> simp
  map_smul' a x := Proj.ext fun k => by
    change (if k.1 = 3 then ∑ r, ∑ j : { j : Fin 18 // srcV j = 1 }, a.c r * x.val j * mCoef r j.1 1 else 0) =
      ∑ r, ∑ j : { j : Fin 18 // srcV j = 0 }, a.c r * (if j.1 = 3 then x.val ⟨1, rfl⟩ else 0) * mCoef r j.1 k.1
    have hmul1 : ∀ (r j : Fin 18), srcV j = 1 → (multTbl r j = some 1 ↔ r = 1 ∧ j = 1) := by decide
    have hmul3 : ∀ (r t : Fin 18), srcV t = 0 → (multTbl r 3 = some t ↔ r = 1 ∧ t = 3) := by decide
    by_cases hk : k.1 = 3
    · rw [if_pos hk]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_eq_single ⟨1, rfl⟩, Finset.sum_eq_single ⟨3, rfl⟩]
      · simp [hk, mCoef, hmul1 r 1 rfl, hmul3 r 3 rfl]
      · intro j _ hj; rw [if_neg (fun h => hj (Subtype.ext h)), mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj
        have hne : j.1 ≠ 1 := fun h => hj (Subtype.ext h)
        have hm : multTbl r j.1 ≠ some 1 := fun h => hne ((hmul1 r j.1 j.2).mp h).2
        simp [mCoef, hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hk]
      symm
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.1 = 3
      · rw [if_pos hj, hj]
        have hm : multTbl r 3 ≠ some k.1 := fun h => hk ((hmul3 r k.1 k.2).mp h).2
        simp [mCoef, hm]
      · rw [if_neg hj, mul_zero, zero_mul]

/-- `iotaMap : Alg →ₗ[Alg] I0Type`. -/
def iotaMap : Alg →ₗ[Alg] I0Type :=
  let p (v : Fin 5) : Alg →ₗ[Alg] Proj v := (LinearMap.proj v).comp algEquivPiProj.toLinearMap
  (p 0).prod ((p 1).prod ((f21Map.comp (p 2)).prod ((p 3).prod (p 4))))

/-- `d0Map : I0Type →ₗ[Alg] Proj 0`. -/
def d0Map : I0Type →ₗ[Alg] Proj 0 where
  toFun x := g10Map x.2.2.1
  map_add' _ _ := map_add g10Map _ _
  map_smul' a _ := map_smul g10Map a _

/-- `d1Map : Proj 0 →ₗ[Alg] Simp 0`. -/
def d1Map : Proj 0 →ₗ[Alg] Simp 0 where
  toFun x := ⟨x.val ⟨0, rfl⟩⟩
  map_add' _ _ := Simp.ext rfl
  map_smul' a x := Simp.ext (by
    have hm0 : ∀ (r j : Fin 18), srcV j = 0 → (multTbl r j = some 0 ↔ r = 0 ∧ j = 0) := by decide
    change (∑ r, ∑ j : { j : Fin 18 // srcV j = 0 }, a.c r * x.val j * mCoef r j.1 0) =
      a.c 0 * x.val ⟨0, rfl⟩
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single ⟨0, rfl⟩]
      · simp [mCoef, (hm0 0 0 rfl).mpr ⟨rfl, rfl⟩]
      · intro j _ hj
        have hne : j.1 ≠ 0 := fun h => hj (Subtype.ext h)
        have hm : multTbl 0 j.1 ≠ some 0 := fun h => hne ((hm0 0 j.1 j.2).mp h).2
        simp [mCoef, hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      refine Finset.sum_eq_zero fun j _ => ?_
      have hm : multTbl r j.1 ≠ some 0 := fun h => hr ((hm0 r j.1 j.2).mp h).1
      simp [mCoef, hm]
    · intro h; exact absurd (Finset.mem_univ _) h)

lemma iotaMap_injective : Function.Injective iotaMap := by
  intro a b hab
  apply Alg.ext; intro k
  have h0 : ∀ j : { j : Fin 18 // srcV j = 0 }, a.c j.1 = b.c j.1 := fun j =>
    congrArg (fun x : I0Type => x.1.val j) hab
  have h1 : ∀ j : { j : Fin 18 // srcV j = 1 }, a.c j.1 = b.c j.1 := fun j =>
    congrArg (fun x : I0Type => x.2.1.val j) hab
  have h2 : a.c 2 = b.c 2 := by
    have := congrArg (fun x : I0Type => x.2.2.1.val ⟨4, rfl⟩) hab
    simpa [iotaMap, f21Map, algEquivPiProj] using this
  have h3 : ∀ j : { j : Fin 18 // srcV j = 3 }, a.c j.1 = b.c j.1 := fun j =>
    congrArg (fun x : I0Type => x.2.2.2.1.val j) hab
  have h4 : ∀ j : { j : Fin 18 // srcV j = 4 }, a.c j.1 = b.c j.1 := fun j =>
    congrArg (fun x : I0Type => x.2.2.2.2.val j) hab
  cases hs : srcV k using Fin.cases with
  | zero => exact h0 ⟨k, hs⟩
  | succ m => cases m using Fin.cases with
    | zero => exact h1 ⟨k, hs⟩
    | succ m => cases m using Fin.cases with
      | zero => rw [srcV_eq_two_cases k hs]; exact h2
      | succ m => cases m using Fin.cases with
        | zero => exact h3 ⟨k, hs⟩
        | succ m => cases m using Fin.cases with
          | zero => exact h4 ⟨k, hs⟩
          | succ m => exact Fin.elim0 m

lemma exact_iota_d0 : Function.Exact iotaMap d0Map := by
  intro ⟨x0, x1, x1b, x3, x4⟩
  constructor
  · intro hd
    have hx1b1 : x1b.val ⟨1, rfl⟩ = 0 := by
      have h := congrArg (fun z : Proj 0 => z.val ⟨3, rfl⟩) hd
      change (if (3 : Fin 18) = 3 then x1b.val ⟨1, rfl⟩ else 0) = 0 at h
      simpa using h
    let a : Alg := ⟨fun k =>
      if h0 : srcV k = 0 then x0.val ⟨k, h0⟩
      else if h1 : srcV k = 1 then x1.val ⟨k, h1⟩
      else if _ : srcV k = 2 then x1b.val ⟨4, rfl⟩
      else if h3 : srcV k = 3 then x3.val ⟨k, h3⟩
      else if h4 : srcV k = 4 then x4.val ⟨k, h4⟩
      else 0⟩
    refine ⟨a, ?_⟩
    refine Prod.ext (Proj.ext fun j => ?_) (Prod.ext (Proj.ext fun j => ?_)
      (Prod.ext (Proj.ext fun j => ?_) (Prod.ext (Proj.ext fun j => ?_) (Proj.ext fun j => ?_))))
    · change a.c j.1 = x0.val j; simp [a, j.2]
    · change a.c j.1 = x1.val j; simp [a, j.2]
    · change (if j.1 = 4 then a.c 2 else 0) = x1b.val j
      rcases srcV_eq_one_cases j.1 j.2 with hj | hj
      · have he : j = ⟨1, rfl⟩ := Subtype.ext hj
        rw [he, if_neg (by decide), hx1b1]
      · have he : j = ⟨4, rfl⟩ := Subtype.ext hj
        rw [he, if_pos rfl]
        have hs2 : srcV 2 = 2 := rfl
        simp [a, hs2]
    · change a.c j.1 = x3.val j; simp [a, j.2]
    · change a.c j.1 = x4.val j; simp [a, j.2]
  · rintro ⟨a, ha⟩
    rw [← ha]
    apply Proj.ext; intro k
    change (if k.1 = 3 then (if (1 : Fin 18) = 4 then a.c 2 else 0) else 0) = 0
    simp

lemma exact_d0_d1 : Function.Exact d0Map d1Map := by
  intro y
  constructor
  · intro hd
    have hy0 : y.val ⟨0, rfl⟩ = 0 := congrArg Simp.val hd
    refine ⟨(0, 0, ⟨fun j => if j.1 = 1 then y.val ⟨3, rfl⟩ else 0⟩, 0, 0), Proj.ext fun k => ?_⟩
    rcases srcV_eq_zero_cases k.1 k.2 with hk | hk
    · have he : k = ⟨0, rfl⟩ := Subtype.ext hk
      rw [he]; change (if (0 : Fin 18) = 3 then (if (1 : Fin 18) = 1 then y.val ⟨3, rfl⟩ else 0) else 0) = y.val ⟨0, rfl⟩
      rw [if_neg (by decide), hy0]
    · have he : k = ⟨3, rfl⟩ := Subtype.ext hk
      rw [he]; change (if (3 : Fin 18) = 3 then (if (1 : Fin 18) = 1 then y.val ⟨3, rfl⟩ else 0) else 0) = y.val ⟨3, rfl⟩
      simp
  · rintro ⟨x, rfl⟩
    apply Simp.ext
    change (if (0 : Fin 18) = 3 then x.2.2.1.val ⟨1, rfl⟩ else 0) = 0
    simp

lemma d1Map_surjective : Function.Surjective d1Map := fun t =>
  ⟨⟨fun j => if j.1 = 0 then t.val else 0⟩, Simp.ext (by simp [d1Map])⟩

/-! ### Part 5: `DomDimGE Alg 2`, `InjDimLE Alg 2`, `¬ InjDimLE Alg 1`, `¬ DomDimGE Alg 3` -/

lemma domDimGE_two : DomDimGE Alg 2 := by
  let I : ℕ → ModuleCat.{0} Alg
    | 0 => ModuleCat.of Alg I0Type
    | _ => ModuleCat.of Alg (Proj 0)
  let d : ∀ j : ℕ, I j →ₗ[Alg] I (j + 1)
    | 0 => d0Map
    | _ => 0
  refine ⟨I, d, iotaMap, iotaMap_injective, fun _ => exact_iota_d0, fun j hj => by omega, ?_⟩
  intro j hj
  match j with
  | 0 => exact ⟨(inferInstance : Module.Projective Alg I0Type), (inferInstance : Module.Injective Alg I0Type)⟩
  | 1 => exact ⟨(inferInstance : Module.Projective Alg (Proj 0)), (inferInstance : Module.Injective Alg (Proj 0))⟩
  | j + 2 => omega

def d0KerMap : I0Type →ₗ[Alg] LinearMap.ker d1Map :=
  d0Map.codRestrict (LinearMap.ker d1Map) fun x => (exact_d0_d1 (d0Map x)).mpr ⟨x, rfl⟩

lemma d0KerMap_surjective : Function.Surjective d0KerMap := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := (exact_d0_d1 y).mp hy
  exact ⟨x, Subtype.ext hx⟩

lemma exact_iota_d0Ker : Function.Exact iotaMap d0KerMap := fun x =>
  ⟨fun hx => (exact_iota_d0 x).mp (congrArg Subtype.val hx),
   fun hx => Subtype.ext ((exact_iota_d0 x).mpr hx)⟩

def ses1 : ShortComplex (ModuleCat.{0} Alg) :=
  ShortComplex.mk (ModuleCat.ofHom iotaMap) (ModuleCat.ofHom d0KerMap) (by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact exact_iota_d0Ker.apply_apply_eq_zero x)

lemma ses1_shortExact : ses1.ShortExact :=
  moduleCat_shortExact iotaMap d0KerMap iotaMap_injective d0KerMap_surjective exact_iota_d0Ker

def ses2 : ShortComplex (ModuleCat.{0} Alg) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker d1Map).subtype) (ModuleCat.ofHom d1Map) (by
    ext x; exact x.2)

lemma ses2_shortExact : ses2.ShortExact :=
  moduleCat_shortExact (LinearMap.ker d1Map).subtype d1Map Subtype.val_injective d1Map_surjective
    (fun y => ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨⟨_, hz⟩, he⟩ => he ▸ hz⟩)

lemma injDimLE_two : InjDimLE Alg 2 := by
  intro X
  have _ : Injective (ModuleCat.of Alg I0Type) := cat_injective_of_module_injective I0Type
  have _ : Injective (ModuleCat.of Alg (Proj 0)) := cat_injective_of_module_injective (Proj 0)
  have _ : Injective (ModuleCat.of Alg (Simp 0)) := cat_injective_of_module_injective (Simp 0)
  haveI : Injective ses2.X₂ := cat_injective_of_module_injective (Proj 0)
  haveI : Injective ses1.X₂ := cat_injective_of_module_injective I0Type
  have hS0 : Subsingleton (Abelian.Ext.{0} X (ModuleCat.of Alg (Simp 0)) 1) :=
    Abelian.Ext.subsingleton_of_injective X (ModuleCat.of Alg (Simp 0)) 0
  have hK : Subsingleton (Abelian.Ext.{0} X (ModuleCat.of Alg (LinearMap.ker d1Map)) 2) :=
    ext_subsingleton_shift_inj ses2_shortExact X hS0
  exact ext_subsingleton_shift_inj ses1_shortExact X hK

lemma d1Map_no_section : ¬ ∃ s : Simp 0 →ₗ[Alg] Proj 0, ∀ t, d1Map (s t) = t := by
  rintro ⟨s, hs⟩
  have h1 : (s ⟨1⟩).val ⟨0, rfl⟩ = 1 := congrArg Simp.val (hs ⟨1⟩)
  have h3 : (bas 3 • s ⟨1⟩).val ⟨3, rfl⟩ = 0 := by
    have hsm : bas 3 • (⟨1⟩ : Simp 0) = 0 := Simp.ext (by change (bas 3).c 0 * 1 = 0; decide)
    rw [← map_smul, hsm, map_zero]; rfl
  have h3' : (bas 3 • s ⟨1⟩).val ⟨3, rfl⟩ = (s ⟨1⟩).val ⟨0, rfl⟩ := by
    rw [Proj.bas_smul_val, Finset.sum_eq_single ⟨0, rfl⟩]
    · simp [show srcV 3 = dstV 0 from rfl, mCoef, multTbl]
    · intro j _ hj
      have hj3 : j.1 = 3 := by
        rcases srcV_eq_zero_cases j.1 j.2 with h | h
        · exact absurd (Subtype.ext h) hj
        · exact h
      simp [hj3, mCoef, multTbl]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h3', h1] at h3
  exact one_ne_zero h3

lemma not_ext2_simp0_alg_subsingleton :
    ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of Alg (Simp 0)) (ModuleCat.of Alg Alg) 2) := by
  intro hsub
  haveI : Injective ses1.X₂ := cat_injective_of_module_injective I0Type
  have h1 : Subsingleton (Abelian.Ext.{0} (ModuleCat.of Alg (Simp 0)) (ModuleCat.of Alg (LinearMap.ker d1Map)) 1) := by
    have _ : Subsingleton (Abelian.Ext.{0} (ModuleCat.of Alg (Simp 0)) ses1.X₂ 1) :=
      Abelian.Ext.subsingleton_of_injective _ _ 0
    refine subsingleton_of_forall_eq 0 fun x₁ => ?_
    have h0 : x₁.comp ses1_shortExact.extClass (rfl : 1 + 1 = 2) = 0 := by
      have : Subsingleton (Abelian.Ext.{0} (ModuleCat.of Alg (Simp 0)) ses1.X₁ (1 + 1)) := hsub
      exact Subsingleton.elim _ _
    obtain ⟨x₂, rfl⟩ := Abelian.Ext.covariant_sequence_exact₃ _ ses1_shortExact x₁ rfl h0
    rw [Subsingleton.elim x₂ 0]
    simp only [Abelian.Ext.zero_comp]
    rfl
  obtain ⟨s, hs⟩ := exists_section_of_ext1_subsingleton ses2_shortExact h1
  exact d1Map_no_section ⟨s.hom, fun t =>
    congrArg (fun f : ModuleCat.of Alg (Simp 0) ⟶ ModuleCat.of Alg (Simp 0) => f.hom t) hs⟩

lemma not_injDimLE_one : ¬ InjDimLE Alg 1 := fun h =>
  not_ext2_simp0_alg_subsingleton (h (ModuleCat.of Alg (Simp 0)))

lemma hom_simp0_alg_eq_zero (f : Simp 0 →ₗ[Alg] Alg) : f = 0 := by
  have hx : ∀ k : Fin 18, (f ⟨1⟩).c k = 0 := by
    have h0 : idem 0 * f ⟨1⟩ = f ⟨1⟩ := by
      rw [show idem 0 * f ⟨1⟩ = idem 0 • f ⟨1⟩ from rfl, ← map_smul]
      congr 1
    have h3 : bas 3 * f ⟨1⟩ = 0 := by
      rw [show bas 3 * f ⟨1⟩ = bas 3 • f ⟨1⟩ from rfl, ← map_smul]
      have : bas 3 • (⟨1⟩ : Simp 0) = 0 := Simp.ext (by change (bas 3).c 0 * 1 = 0; decide)
      rw [this, map_zero]
    have hc0 : (f ⟨1⟩).c 0 = 0 := by
      have h := congrArg (fun a : Alg => a.c 3) h3
      rw [Alg.mul_c, Finset.sum_eq_single 3] at h
      · rw [Finset.sum_eq_single 0] at h
        · change (bas 3).c 3 * (f ⟨1⟩).c 0 * mCoef 3 0 3 = 0 at h
          have hm : multTbl 3 0 = some 3 := rfl
          have hb : (bas 3).c 3 = 1 := by simp [bas]
          simp [hb, mCoef, hm] at h
          exact h
        · intro j _ hj
          have hm : multTbl 3 j ≠ some 3 := by
            have : ∀ t : Fin 18, multTbl 3 t = some 3 ↔ t = 0 := by decide
            exact fun hm => hj ((this j).mp hm)
          simp [bas, mCoef, hm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [bas, hi]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    intro k
    by_cases hk : k = 0
    · rw [hk, hc0]
    · have := congrArg (fun a : Alg => a.c k) h0
      rw [idem_mul_c, if_neg (fun hd => hk ((dstV_eq_zero_iff k).mp hd))] at this
      exact this.symm
  ext ⟨t⟩
  have h1 : f ⟨1⟩ = 0 := Alg.ext hx
  have ht : (⟨t⟩ : Simp 0) = algebraMap K Alg t • ⟨1⟩ := by
    apply Simp.ext
    change t = (t • algOne).c 0 * 1
    change t = t * algOne.c 0 * 1
    have : algOne.c 0 = 1 := rfl
    simp [this]
  change f ⟨t⟩ = 0
  rw [ht, map_smul, h1, smul_zero]

lemma hom_simp0_proj_eq_zero {J : Type} [AddCommGroup J] [Module Alg J] [Module.Projective Alg J]
    (f : Simp 0 →ₗ[Alg] J) : f = 0 := by
  let π : (J →₀ Alg) →ₗ[Alg] J := Finsupp.linearCombination Alg id
  have hπ : Function.Surjective π := fun j => ⟨Finsupp.single j 1, by simp [π]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  ext t
  have hcomp : (s.comp f) t = 0 := by
    apply Finsupp.ext; intro j
    let g : Simp 0 →ₗ[Alg] Alg := (Finsupp.lapply j).comp (s.comp f)
    exact LinearMap.congr_fun (hom_simp0_alg_eq_zero g) t
  have hft : π ((s.comp f) t) = f t := LinearMap.congr_fun hs (f t)
  change f t = 0
  rw [← hft, hcomp, map_zero]

lemma not_domDimGE_three : ¬ DomDimGE Alg 3 := by
  rintro ⟨J, d, ι, hι, hex0, hex1, hPI⟩
  have hex0' : Function.Exact ι (d 0) := hex0 (by decide)
  have hex1' : Function.Exact (d 0) (d 1) := hex1 0 (by decide)
  have : Module.Projective Alg (J 0) := (hPI 0 (by decide)).1
  have : Module.Injective Alg (J 0) := (hPI 0 (by decide)).2
  have : Module.Projective Alg (J 1) := (hPI 1 (by decide)).1
  have : Module.Injective Alg (J 1) := (hPI 1 (by decide)).2
  have : Module.Projective Alg (J 2) := (hPI 2 (by decide)).1
  have : Module.Injective Alg (J 2) := (hPI 2 (by decide)).2
  have : Injective (J 0) := cat_injective_of_module_injective (J 0)
  have : Injective (J 1) := cat_injective_of_module_injective (J 1)
  let K1 := LinearMap.range (d 0)
  let K2 := LinearMap.range (d 1)
  let d0r' : J 0 →ₗ[Alg] K1 := (d 0).rangeRestrict
  have hd0r'_surj : Function.Surjective d0r' := fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩
  let T1 : ShortComplex (ModuleCat.{0} Alg) :=
    ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom d0r') (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact show d0r' (ι x) = 0 from Subtype.ext (hex0'.apply_apply_eq_zero x))
  have hT1 : T1.ShortExact :=
    moduleCat_shortExact ι d0r' hι hd0r'_surj
      (fun x => ⟨fun hx => (hex0' x).mp (congrArg Subtype.val hx), fun hx => Subtype.ext ((hex0' x).mpr hx)⟩)
  let d1' : J 1 →ₗ[Alg] K2 := (d 1).rangeRestrict
  have hd1'_surj : Function.Surjective d1' := fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩
  let T2 : ShortComplex (ModuleCat.{0} Alg) :=
    ShortComplex.mk (ModuleCat.ofHom K1.subtype) (ModuleCat.ofHom d1') (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      rcases z with ⟨_, ⟨x, rfl⟩⟩
      exact show d1' (d 0 x) = 0 from Subtype.ext (hex1'.apply_apply_eq_zero x))
  have hT2 : T2.ShortExact :=
    moduleCat_shortExact K1.subtype d1' Subtype.val_injective hd1'_surj
      (fun y => ⟨fun hy => by
          obtain ⟨x, hx⟩ := (hex1' y).mp (congrArg Subtype.val hy)
          exact ⟨⟨y, ⟨x, hx⟩⟩, rfl⟩,
        fun ⟨⟨_, ⟨x, hx⟩⟩, he⟩ => by subst he; exact Subtype.ext (hx ▸ hex1'.apply_apply_eq_zero x)⟩)
  have hHomK2 : Subsingleton (Abelian.Ext.{0} (ModuleCat.of Alg (Simp 0)) (ModuleCat.of Alg K2) 0) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have hx0 : Abelian.Ext.homEquiv₀ x = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
      have hzero := hom_simp0_proj_eq_zero (K2.subtype.comp (Abelian.Ext.homEquiv₀ x).hom)
      have hval : K2.subtype ((Abelian.Ext.homEquiv₀ x).hom t) = 0 := LinearMap.congr_fun hzero t
      exact show (Abelian.Ext.homEquiv₀ x).hom t = 0 from Subtype.ext hval
    rw [← Abelian.Ext.mk₀_homEquiv₀_apply x, hx0]
    simp
  have hExt1 : Subsingleton (Abelian.Ext.{0} (ModuleCat.of Alg (Simp 0)) (ModuleCat.of Alg K1) 1) :=
    ext_subsingleton_shift_inj hT2 (ModuleCat.of Alg (Simp 0)) hHomK2
  have hExt2 : Subsingleton (Abelian.Ext.{0} (ModuleCat.of Alg (Simp 0)) (ModuleCat.of Alg Alg) 2) :=
    ext_subsingleton_shift_inj hT1 (ModuleCat.of Alg (Simp 0)) hExt1
  exact not_ext2_simp0_alg_subsingleton hExt2

/-! ### Part 6: `¬ FiniteGlobalDim Alg` via `B`-supported finite-dimensional syzygies -/

def BSupp (X : Type) [AddCommGroup X] [Module Alg X] : Prop :=
  ∀ x : X, (idem 3 + idem 4) • x = x

lemma algMap_smul_bas_eq (t : K) (r : Fin 18) {X : Type} [AddCommGroup X] [Module Alg X] (y : X) :
    algebraMap K Alg t • (bas r • y) = (t • bas r) • y := by
  rw [← mul_smul, Algebra.smul_def]

lemma bas_mul_bas_mCoef (r j : Fin 18) (v : Fin 5) (hj : srcV j = v) :
    bas r * bas j = ∑ k : { k : Fin 18 // srcV k = v }, mCoef r j k.1 • bas k.1 := by
  rw [bas_mul_bas]
  cases hm : multTbl r j with
  | none =>
    symm; exact Finset.sum_eq_zero fun k _ => by simp [mCoef, hm]
  | some k₀ =>
    have hk₀ : srcV k₀ = v := by rw [multTbl_src r j k₀ hm, hj]
    symm; rw [Finset.sum_eq_single ⟨k₀, hk₀⟩]
    · simp [mCoef, hm]
    · intro k _ hk
      have hne : k₀ ≠ k.1 := fun h => hk (Subtype.ext h.symm)
      simp [mCoef, hm, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma alg_smul_eq_algMap_mul (c : K) (a : Alg) : c • a = algebraMap K Alg c * a := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

lemma algMap_smul_bas_mul {X : Type} [AddCommGroup X] [Module Alg X] (x : X)
    (a : Alg) (t : K) (j : Fin 18) :
    a • (algebraMap K Alg t • (bas j • x)) =
      ∑ r : Fin 18, algebraMap K Alg (a.c r * t) • ((bas r * bas j) • x) := by
  have ha : a = ∑ r : Fin 18, algebraMap K Alg (a.c r) * bas r := by
    calc a = ∑ r : Fin 18, a.c r • bas r := Alg.eq_sum_bas a
      _ = ∑ r : Fin 18, algebraMap K Alg (a.c r) * bas r :=
        Finset.sum_congr rfl fun r _ => alg_smul_eq_algMap_mul (a.c r) (bas r)
  have hLHS : a • (algebraMap K Alg t • (bas j • x)) =
      (∑ r : Fin 18, algebraMap K Alg (a.c r) * bas r) • (algebraMap K Alg t • (bas j • x)) :=
    congrArg (fun u : Alg => u • (algebraMap K Alg t • (bas j • x))) ha
  rw [hLHS, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcomm : bas r * algebraMap K Alg t = algebraMap K Alg t * bas r :=
    (Algebra.commutes t (bas r)).symm
  have hprod : (algebraMap K Alg (a.c r) * bas r) * algebraMap K Alg t * bas j =
      algebraMap K Alg (a.c r * t) * (bas r * bas j) := by
    rw [map_mul, mul_assoc (algebraMap K Alg (a.c r)) (bas r), hcomm,
      ← mul_assoc (algebraMap K Alg (a.c r)), mul_assoc (algebraMap K Alg (a.c r) * algebraMap K Alg t)]
  rw [← mul_smul, ← mul_smul, hprod, mul_smul]

lemma projToMod_smul (v : Fin 5) {X : Type} [AddCommGroup X] [Module Alg X] (x : X)
    (a : Alg) (p : Proj v) :
    (∑ k : { k : Fin 18 // srcV k = v }, algebraMap K Alg ((a • p).val k) • (bas k.1 • x)) =
      a • (∑ j : { j : Fin 18 // srcV j = v }, algebraMap K Alg (p.val j) • (bas j.1 • x)) := by
  have hL : (∑ k : { k : Fin 18 // srcV k = v }, algebraMap K Alg ((a • p).val k) • (bas k.1 • x)) =
      ∑ k : { k : Fin 18 // srcV k = v }, ∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v },
        (algebraMap K Alg (a.c r * p.val j) * algebraMap K Alg (mCoef r j.1 k.1)) • (bas k.1 • x) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Proj.smul_val, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]
  have hM : ∀ (r : Fin 18) (j : { j : Fin 18 // srcV j = v }),
      (∑ k : { k : Fin 18 // srcV k = v }, algebraMap K Alg (mCoef r j.1 k.1) • (bas k.1 • x)) =
      (bas r * bas j.1) • x := fun r j => by
    rw [bas_mul_bas_mCoef r j.1 v j.2, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [alg_smul_eq_algMap_mul (mCoef r j.1 k.1) (bas k.1), mul_smul]
  rw [hL, Finset.sum_comm]
  trans ∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v },
      algebraMap K Alg (a.c r * p.val j) • ((bas r * bas j.1) • x)
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hM r j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact mul_smul (algebraMap K Alg (a.c r * p.val j)) (algebraMap K Alg (mCoef r j.1 k.1)) (bas k.1 • x)
  · rw [Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => (algMap_smul_bas_mul x a (p.val j) j.1).symm

/-- Given `x ∈ X` with `idem v • x = x`, map `Proj v →ₗ[Alg] X` by `e_v ↦ x`. -/
def projToMod (v : Fin 5) {X : Type} [AddCommGroup X] [Module Alg X] (x : X) : Proj v →ₗ[Alg] X where
  toFun p := ∑ j : { j : Fin 18 // srcV j = v }, algebraMap K Alg (p.val j) • (bas j.1 • x)
  map_add' p q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      change algebraMap K Alg (p.val j + q.val j) • (bas j.1 • x) = _
      rw [map_add, add_smul]
  map_smul' a p := by
    simp only [RingHom.id_apply]
    exact projToMod_smul v x a p

lemma projToMod_idem {v : Fin 5} {X : Type} [AddCommGroup X] [Module Alg X] (x : X)
    (hx : idem v • x = x) :
    projToMod v x ⟨fun j => if j.1 = idemIdx v then 1 else 0⟩ = x := by
  change (∑ j : { j : Fin 18 // srcV j = v }, algebraMap K Alg (if j.1 = idemIdx v then 1 else 0) • (bas j.1 • x)) = x
  rw [Finset.sum_eq_single ⟨idemIdx v, multTbl_idem_src v⟩]
  · simp only [ite_true, map_one, one_smul]; exact hx
  · intro j _ hj
    rw [if_neg (fun h => hj (Subtype.ext h)), map_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma bSupp_proj (v : Fin 5) (hv : v = 3 ∨ v = 4) : BSupp (Proj v) := by
  intro p; apply Proj.ext; intro k
  have hkv : srcV k.1 = v := k.2
  have hsum : ((idem 3 + idem 4) • p).val k = (idem 3 • p).val k + (idem 4 • p).val k := by
    rw [add_smul]; exact Proj.add_val _ _ _
  have hid : ∀ w : Fin 5, (idem w • p).val k = if dstV k.1 = w then p.val k else 0 := by
    intro w
    change (∑ r, ∑ j : { j : Fin 18 // srcV j = v }, (idem w).c r * p.val j * mCoef r j.1 k.1) = _
    rw [Finset.sum_eq_single (idemIdx w)]
    · rw [Finset.sum_eq_single k]
      · simp [idem, bas, mCoef, multTbl_idem_left]
      · intro j _ hj
        simp only [idem, bas, mCoef, multTbl_idem_left]
        by_cases hd : dstV j.1 = w
        · have hne : j.1 ≠ k.1 := fun h => hj (Subtype.ext h)
          simp [hd, hne]
        · simp [hd]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr; exact Finset.sum_eq_zero fun j _ => by simp [idem, bas, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, hid 3, hid 4]
  have hd : dstV k.1 = 3 ∨ dstV k.1 = 4 := by
    have : ∀ t : Fin 18, (srcV t = 3 ∨ srcV t = 4) → (dstV t = 3 ∨ dstV t = 4) := by decide
    exact this k.1 (hv.imp (fun h => hkv.trans h) (fun h => hkv.trans h))
  rcases hd with h | h <;> simp [h]

def FinSpan (X : Type) [AddCommGroup X] [Module Alg X] : Prop :=
  ∃ (m : ℕ) (g : Fin m → X), ∀ x : X, ∃ c : Fin m → K, x = ∑ i : Fin m, algebraMap K Alg (c i) • g i

lemma bSupp_cover {X : Type} [AddCommGroup X] [Module Alg X]
    (hB : BSupp X) (hfin : FinSpan X) :
    ∃ (m : ℕ) (π : (Fin m → Proj 3 × Proj 4) →ₗ[Alg] X), Function.Surjective π := by
  obtain ⟨m, gen, hgenSpan⟩ := hfin
  let π : (Fin m → Proj 3 × Proj 4) →ₗ[Alg] X :=
    { toFun := fun f => ∑ i : Fin m, (projToMod 3 (idem 3 • gen i) (f i).1 + projToMod 4 (idem 4 • gen i) (f i).2)
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add, map_add]; abel
      map_smul' := fun a f => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, smul_add]; rfl }
  refine ⟨m, π, ?_⟩
  let p3 : Proj 3 := ⟨fun j => if j.1 = idemIdx 3 then 1 else 0⟩
  let p4 : Proj 4 := ⟨fun j => if j.1 = idemIdx 4 then 1 else 0⟩
  have hgen : ∀ i : Fin m, ∃ f, π f = gen i := fun i => by
    refine ⟨fun j => if j = i then (p3, p4) else (0, 0), ?_⟩
    change (∑ j : Fin m, _) = gen i
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      rw [projToMod_idem (idem 3 • gen i) (by rw [← mul_smul, idem_mul_idem, if_pos rfl]),
          projToMod_idem (idem 4 • gen i) (by rw [← mul_smul, idem_mul_idem, if_pos rfl]),
          ← add_smul, hB (gen i)]
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  choose fi hfi using hgen
  intro x
  obtain ⟨c, rfl⟩ := hgenSpan x
  refine ⟨∑ i : Fin m, algebraMap K Alg (c i) • fi i, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hfi i]

lemma proj_algMap_smul_val {v : Fin 5} (c : K) (x : Proj v) (k : { i : Fin 18 // srcV i = v }) :
    (algebraMap K Alg c • x).val k = c * x.val k := by
  have h1 : algebraMap K Alg c • x = (c • (1 : Alg)) • x := by
    rw [Algebra.smul_def, mul_one]
  rw [h1, Proj.smul_val]
  have h2 : (∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, (c • (1 : Alg)).c r * x.val j * mCoef r j.1 k.1) =
      c * (∑ r : Fin 18, ∑ j : { j : Fin 18 // srcV j = v }, (1 : Alg).c r * x.val j * mCoef r j.1 k.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Alg.smul_c]; ring
  rw [h2]
  have h3 : ((1 : Alg) • x).val k = x.val k := by rw [one_smul]
  rw [Proj.smul_val] at h3
  rw [h3]

lemma finSpan_ker_proj {m : ℕ} {X : Type} [AddCommGroup X] [Module Alg X]
    (π : (Fin m → Proj 3 × Proj 4) →ₗ[Alg] X) : FinSpan (LinearMap.ker π) := by
  let F := Fin m → Proj 3 × Proj 4
  letI : Module K F := Module.compHom F (algebraMap K Alg)
  let G := Fin m → ({ i : Fin 18 // srcV i = 3 } → K) × ({ i : Fin 18 // srcV i = 4 } → K)
  let eFG : F ≃ₗ[K] G := LinearEquiv.ofBijective
    ({ toFun := fun f i => ((f i).1.val, (f i).2.val)
       map_add' := fun _ _ => rfl
       map_smul' := fun c f => funext fun i => Prod.ext
         (funext fun k => proj_algMap_smul_val c (f i).1 k)
         (funext fun k => proj_algMap_smul_val c (f i).2 k) } : F →ₗ[K] G)
    ⟨fun _ _ h => funext fun i => Prod.ext
        (Proj.ext fun k => congrFun (congrArg Prod.fst (congrFun h i)) k)
        (Proj.ext fun k => congrFun (congrArg Prod.snd (congrFun h i)) k),
     fun g => ⟨fun i => (⟨(g i).1⟩, ⟨(g i).2⟩), rfl⟩⟩
  have hfinF : Module.Finite K F := Module.Finite.equiv eFG.symm
  let Ksub : Submodule K F :=
    { carrier := (LinearMap.ker π : Set F)
      add_mem' := (LinearMap.ker π).add_mem
      zero_mem' := (LinearMap.ker π).zero_mem
      smul_mem' := fun t _ hx => (LinearMap.ker π).smul_mem (algebraMap K Alg t) hx }
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := Ksub)
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨s.card, fun i => ⟨(e i).1.1, (e i).1.2⟩, fun ⟨x, hx⟩ => ?_⟩
  have hx' : (⟨x, hx⟩ : Ksub) ∈ Submodule.span K (s : Set Ksub) := hs ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_iff_linearCombination K (s : Set Ksub) ⟨x, hx⟩).mp hx'
  refine ⟨fun i => c (e i), ?_⟩
  apply Subtype.ext
  have hsum : (∑ i : Fin s.card, c (e i) • (e i).1.1) = x := by
    have hval : (Finsupp.linearCombination K (Subtype.val : s → Ksub) c).1 = x := congrArg Subtype.val hc
    rw [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum] at hval
    have hsupp : (∑ y ∈ c.support, (c y • y.1).1) = ∑ y : s, c y • y.1.1 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      rw [Finsupp.notMem_support_iff.mp hy, zero_smul]; rfl
    exact (e.sum_comp (fun y : s => c y • y.1.1)).trans (hsupp.symm.trans hval)
  rw [AddSubmonoidClass.coe_finsetSum]
  change x = ∑ i : Fin s.card, c (e i) • (e i).1.1
  exact hsum.symm

lemma fin_bSupp_syzygy (n : ℕ) :
    ∀ (X : Type) [AddCommGroup X] [Module Alg X],
      BSupp X →
      FinSpan X →
      (∀ Y : ModuleCat.{0} Alg, Subsingleton (Abelian.Ext.{0} (ModuleCat.of Alg X) Y (n + 1))) →
      Module.Injective Alg X := by
  induction n with
  | zero =>
    intro X _ _ hB hfin hExt
    obtain ⟨m, π, hπ⟩ := bSupp_cover hB hfin
    let F := Fin m → Proj 3 × Proj 4
    let S : ShortComplex (ModuleCat.{0} Alg) :=
      ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker π).subtype) (ModuleCat.ofHom π) (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact x.2)
    have hS : S.ShortExact :=
      moduleCat_shortExact (LinearMap.ker π).subtype π Subtype.val_injective hπ
        (fun y => ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨⟨_, hz⟩, he⟩ => he ▸ hz⟩)
    obtain ⟨s, hs⟩ := exists_section_of_ext1_subsingleton hS (hExt (ModuleCat.of Alg (LinearMap.ker π)))
    exact injective_of_retract s.hom π (fun x =>
      congrArg (fun f : ModuleCat.of Alg X ⟶ ModuleCat.of Alg X => f.hom x) hs)
  | succ k ih =>
    intro X _ _ hB hfin hExt
    obtain ⟨m, π, hπ⟩ := bSupp_cover hB hfin
    let F := Fin m → Proj 3 × Proj 4
    let S : ShortComplex (ModuleCat.{0} Alg) :=
      ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker π).subtype) (ModuleCat.ofHom π) (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact x.2)
    have hS : S.ShortExact :=
      moduleCat_shortExact (LinearMap.ker π).subtype π Subtype.val_injective hπ
        (fun y => ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨⟨_, hz⟩, he⟩ => he ▸ hz⟩)
    have hBF : BSupp F := fun f => funext fun i => Prod.ext (bSupp_proj 3 (Or.inl rfl) (f i).1) (bSupp_proj 4 (Or.inr rfl) (f i).2)
    have hBK : BSupp (LinearMap.ker π) := fun ⟨f, hf⟩ => Subtype.ext (hBF f)
    haveI : Projective (ModuleCat.of Alg F) := cat_projective_of_module_projective F
    have hKinj : Module.Injective Alg (LinearMap.ker π) :=
      ih (LinearMap.ker π) hBK (finSpan_ker_proj π) (fun Y => ext_subsingleton_shift_proj hS Y (hExt Y))
    haveI : Injective (ModuleCat.of Alg (LinearMap.ker π)) := cat_injective_of_module_injective (LinearMap.ker π)
    have hS1 : Subsingleton (Abelian.Ext.{0} (ModuleCat.of Alg X) (ModuleCat.of Alg (LinearMap.ker π)) 1) :=
      Abelian.Ext.subsingleton_of_injective (ModuleCat.of Alg X) (ModuleCat.of Alg (LinearMap.ker π)) 0
    obtain ⟨s, hs⟩ := exists_section_of_ext1_subsingleton hS hS1
    exact injective_of_retract s.hom π (fun x =>
      congrArg (fun f : ModuleCat.of Alg X ⟶ ModuleCat.of Alg X => f.hom x) hs)

lemma simp3_not_injective : ¬ Module.Injective Alg (Simp 3) := by
  intro hinj
  have hsrc7 : srcV 7 = 3 := rfl
  let emb : Simp 3 →ₗ[Alg] Proj 3 :=
    { toFun := fun t => ⟨fun j => if j.1 = 7 then t.val else 0⟩
      map_add' x y := Proj.ext fun j => by
        change (if j.1 = 7 then x.val + y.val else 0) =
          (if j.1 = 7 then x.val else 0) + (if j.1 = 7 then y.val else 0)
        split_ifs <;> simp
      map_smul' := fun a t => Proj.ext fun j => by
        have hmul7 : ∀ (r k : Fin 18), srcV k = 3 → (multTbl r 7 = some k ↔ r = 5 ∧ k = 7) := by decide
        change (if j.1 = 7 then a.c 5 * t.val else 0) =
          ∑ r, ∑ i : { i : Fin 18 // srcV i = 3 }, a.c r * (if i.1 = 7 then t.val else 0) * mCoef r i.1 j.1
        by_cases hj : j.1 = 7
        · rw [if_pos hj, Finset.sum_eq_single 5]
          · rw [Finset.sum_eq_single ⟨7, hsrc7⟩]
            · simp [hj, mCoef, (hmul7 5 7 hsrc7).mpr ⟨rfl, rfl⟩]
            · intro i _ hi; rw [if_neg (fun h => hi (Subtype.ext h)), mul_zero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r _ hr
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hi : i.1 = 7
            · rw [if_pos hi, hi, hj]
              have hm : multTbl r 7 ≠ some 7 := fun h => hr ((hmul7 r 7 hsrc7).mp h).1
              simp [mCoef, hm]
            · rw [if_neg hi, mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hj]
          symm
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i.1 = 7
          · rw [if_pos hi, hi]
            have hm : multTbl r 7 ≠ some j.1 := fun h => hj ((hmul7 r j.1 j.2).mp h).2
            simp [mCoef, hm]
          · rw [if_neg hi, mul_zero, zero_mul] }
  have hemb_inj : Function.Injective emb := fun x y h => Simp.ext (by
    have := congrArg (fun p : Proj 3 => p.val ⟨7, hsrc7⟩) h
    simpa [emb] using this)
  obtain ⟨r, hr⟩ := Module.Injective.out (Q := Simp 3) emb hemb_inj LinearMap.id
  have h1 : r (emb ⟨1⟩) = ⟨1⟩ := hr ⟨1⟩
  let x9 : Proj 3 := ⟨fun j => if j.1 = 9 then 1 else 0⟩
  have hprod : bas 12 • x9 = emb ⟨1⟩ := Proj.ext fun j => by
    rw [Proj.bas_smul_val, Finset.sum_eq_single ⟨9, rfl⟩]
    · have hm : multTbl 12 9 = some 7 := rfl
      change (if (9 : Fin 18) = 9 then (1 : K) else 0) * mCoef 12 9 j.1 = if j.1 = 7 then 1 else 0
      simp [mCoef, hm, eq_comm]
    · intro i _ hi; simp [x9, show i.1 ≠ 9 from fun h => hi (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h0 : r (emb ⟨1⟩) = 0 := by
    rw [← hprod, map_smul]
    apply Simp.ext
    change (bas 12).c 5 * (r x9).val = 0
    have hc : (bas 12).c 5 = 0 := by decide
    rw [hc, zero_mul]
  have hbad : (⟨1⟩ : Simp 3) = 0 := h1.symm.trans h0
  exact one_ne_zero (congrArg Simp.val hbad)

lemma not_finiteGlobalDim_alg : ¬ FiniteGlobalDim Alg := by
  rintro ⟨n, hExt⟩
  have hB3 : BSupp (Simp 3) := fun x => Simp.ext (by
    change (idem 3 + idem 4).c 5 * x.val = x.val
    have hc : (idem 3 + idem 4).c 5 = 1 := by decide
    rw [hc, one_mul])
  have hfin3 : FinSpan (Simp 3) :=
    ⟨1, fun _ => ⟨1⟩, fun ⟨t⟩ => ⟨fun _ => t, Simp.ext (by
      change t = (∑ _i : Fin 1, algebraMap K Alg t • (⟨1⟩ : Simp 3)).val
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul]
      change t = t * algOne.c 5 * 1
      have hc : algOne.c 5 = 1 := rfl
      simp [hc])⟩⟩
  exact simp3_not_injective (fin_bSupp_syzygy n (Simp 3) hB3 hfin3 (hExt (ModuleCat.of Alg (Simp 3))))

/-! ### Part 7: Assembly of `OMA.disproof` -/

lemma minimalAuslanderGorenstein_alg : MinimalAuslanderGorenstein Alg :=
  ⟨2, le_rfl, domDimGE_two, not_domDimGE_three, injDimLE_two, not_injDimLE_one⟩


end MO332531

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332531.main) := by
  intro h
  have hiff := h MO332531.K MO332531.Alg 5 MO332531.idem
    MO332531.isSplitBasicSystem_alg MO332531.minimalAuslanderGorenstein_alg
  exact MO332531.not_finiteGlobalDim_alg (hiff.mpr MO332531.cartanDet_alg)
