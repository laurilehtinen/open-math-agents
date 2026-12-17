import OMAStatements.S_mo_313007

-- Problem: Projective dimensions of the terms in a minimal injective resolution of the regular module
-- Upstream: formal-conjectures statements/mo-313007.lean:0 (declaration OMA.S_mo_313007.main)
-- Credit: @laurilehtinen (clean-room Lean 4 disproof; 6-vertex poset counterexample idea from desk note #2574259)


namespace MO313007

open Matrix

/-- Base field `ZMod 2` (characteristic 2 avoids all sign bookkeeping). -/
abbrev K := ZMod 2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Rank function on the 6-vertex ordinal-sum poset `{0} < {1,2} < {3,4} < {5}`. -/
def rk : Fin 6 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 3

/-- Partial order on `Fin 6`: `a ≤ b` iff `a = b` or `rk a < rk b`. -/
def leP (a b : Fin 6) : Prop := a = b ∨ rk a < rk b

instance : DecidableRel leP := fun a b => inferInstanceAs (Decidable (a = b ∨ rk a < rk b))

lemma leP_refl (a : Fin 6) : leP a a := Or.inl rfl

lemma leP_trans {a b c : Fin 6} (hab : leP a b) (hbc : leP b c) : leP a c := by
  rcases hab with rfl | h1
  · exact hbc
  · rcases hbc with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (lt_trans h1 h2)

lemma leP_antisymm {a b : Fin 6} (hab : leP a b) (hba : leP b a) : a = b := by
  rcases hab with rfl | h1
  · rfl
  · rcases hba with rfl | h2
    · rfl
    · exact False.elim (lt_asymm h1 h2)

lemma rk_le_of_leP {a b : Fin 6} (h : leP a b) : rk a ≤ rk b := by
  rcases h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt hlt

lemma leP_zero (a : Fin 6) : leP 0 a := by
  fin_cases a <;> decide

lemma leP_five (a : Fin 6) : leP a 5 := by
  fin_cases a <;> decide

/-- The 19-dimensional incidence algebra of `leP` as a subalgebra of `Matrix (Fin 6) (Fin 6) K`. -/
def incSubalg : Subalgebra K (Matrix (Fin 6) (Fin 6) K) where
  carrier := { M | ∀ i j, M i j ≠ 0 → leP i j }
  mul_mem' := by
    intro M N hM hN i j hij
    simp only [mul_apply] at hij
    have hex : ∃ k : Fin 6, M i k * N k j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hij (Finset.sum_eq_zero fun k _ => hall k)
    rcases hex with ⟨k, hk⟩
    exact leP_trans (hM i k (left_ne_zero_of_mul hk)) (hN k j (right_ne_zero_of_mul hk))
  one_mem' := by
    intro i j hij
    simp only [Matrix.one_apply] at hij
    split_ifs at hij with h
    · exact h ▸ leP_refl i
    · exact False.elim (hij rfl)
  add_mem' := by
    intro M N hM hN i j hij
    rw [Matrix.add_apply] at hij
    by_cases h1 : M i j = 0
    · rw [h1, zero_add] at hij; exact hN i j hij
    · exact hM i j h1
  zero_mem' := by
    intro i j hij
    exact False.elim (hij rfl)
  algebraMap_mem' := by
    intro c i j hij
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply] at hij
    split_ifs at hij with h
    · exact h ▸ leP_refl i
    · simp at hij

abbrev A : Type := incSubalg

lemma A_entry_eq_zero {a : A} {i j : Fin 6} (h : ¬ leP i j) : a.1 i j = 0 := by
  by_contra hne
  exact h (a.2 i j hne)

/-- Matrix unit `E i j` in `A` for `leP i j`. -/
def E (i j : Fin 6) (h : leP i j) : A :=
  ⟨Matrix.single i j (1 : K), by
    intro r s hrs
    rw [Matrix.single_apply] at hrs
    split_ifs at hrs with h1
    · rcases h1 with ⟨rfl, rfl⟩; exact h
    · exact False.elim (hrs rfl)⟩

/-- Diagonal idempotent `e_i` in `A`. -/
def idem (i : Fin 6) : A := E i i (leP_refl i)

lemma E_apply (i j : Fin 6) (h : leP i j) (r s : Fin 6) :
    (E i j h).1 r s = if i = r ∧ j = s then 1 else 0 :=
  Matrix.single_apply i j 1 r s

lemma idem_apply (i r s : Fin 6) :
    (idem i).1 r s = if i = r ∧ i = s then 1 else 0 :=
  E_apply i i (leP_refl i) r s

lemma sum_idem : (∑ i : Fin 6, idem i) = (1 : A) := by
  apply Subtype.ext
  ext r s
  rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, OneMemClass.coe_one, Matrix.one_apply]
  rw [Finset.sum_eq_single r]
  · rw [idem_apply]; by_cases hrs : r = s <;> simp [hrs]
  · intro b _ hbr; rw [idem_apply]; simp [hbr]
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

lemma E_mul_A (v i : Fin 6) (hvi : leP v i) (a : A) :
    E v i hvi * a = ∑ j : { j : Fin 6 // leP v j }, a.1 i j.1 • E v j.1 j.2 := by
  apply Subtype.ext
  ext r s
  rw [Subalgebra.coe_mul, mul_apply, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [E_apply]
    by_cases hvr : v = r
    · subst hvr
      simp only [true_and, ite_true, one_mul]
      by_cases hvs : leP v s
      · rw [Finset.sum_eq_single ⟨s, hvs⟩]
        · rw [SetLike.val_smul, Matrix.smul_apply, E_apply]; simp
        · intro j _ hj
          rw [SetLike.val_smul, Matrix.smul_apply, E_apply]
          have hne : j.1 ≠ s := fun h => hj (Subtype.ext h)
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero]
        · exact A_entry_eq_zero (fun his => hvs (leP_trans hvi his))
        · intro j _
          rw [SetLike.val_smul, Matrix.smul_apply, E_apply]
          have hne : j.1 ≠ s := fun h => hvs (h ▸ j.2)
          simp [hne]
    · simp only [hvr, false_and, ite_false, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [SetLike.val_smul, Matrix.smul_apply, E_apply]
      simp [hvr]
  · intro k _ hki
    rw [E_apply]; simp [Ne.symm hki]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma E_mul_E {i j k l : Fin 6} (hij : leP i j) (hkl : leP k l) :
    E i j hij * E k l hkl = if h : j = k then E i l (leP_trans hij (h ▸ hkl)) else 0 := by
  apply Subtype.ext
  ext r s
  split_ifs with hjk
  · subst hjk
    rw [Subalgebra.coe_mul, mul_apply, E_apply]
    rw [Finset.sum_eq_single j]
    · rw [E_apply, E_apply]
      by_cases hr : i = r <;> by_cases hs : l = s <;> simp [hr, hs]
    · intro b _ hbj; rw [E_apply]; simp [Ne.symm hbj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · rw [Subalgebra.coe_mul, mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro b _
    rw [E_apply, E_apply]
    by_cases h1 : j = b
    · subst h1; simp [Ne.symm hjk]
    · simp [h1]

lemma sum_subtype_eq {P : Fin 6 → Prop} [DecidablePred P] {M : Type} [AddCommMonoid M]
    (f : Fin 6 → M) (h0 : ∀ k, ¬ P k → f k = 0) :
    (∑ k : Fin 6, f k) = ∑ k : { k : Fin 6 // P k }, f k.1 := by
  have hsub : (∑ k : Fin 6, f k) = ∑ k ∈ Finset.univ.filter P, f k := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact h0 k hk
  rw [hsub, ← Finset.sum_attach (Finset.univ.filter P)]
  refine Finset.sum_bij (fun k _ => ⟨k.1, (Finset.mem_filter.mp k.2).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => Subtype.ext (congrArg (Subtype.val : { k : Fin 6 // P k } → Fin 6) hab))
    (fun b _ => ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
    (fun _ _ => rfl)

/-- For any `K`-vector space `V` and vertex `v`, the coinduced left `A`-module `CoInd v V`
with underlying type `{ i : Fin 6 // leP v i } → V`. -/
structure CoInd (v : Fin 6) (V : Type) where
  val : { i : Fin 6 // leP v i } → V

lemma CoInd.ext {v : Fin 6} {V : Type} {x y : CoInd v V} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

instance (v : Fin 6) (V : Type) [AddCommGroup V] : AddCommGroup (CoInd v V) :=
  Equiv.addCommGroup
    { toFun := CoInd.val
      invFun := CoInd.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }

lemma CoInd.add_val {v : Fin 6} {V : Type} [AddCommGroup V] (x y : CoInd v V) (i) :
    (x + y).val i = x.val i + y.val i := rfl

lemma CoInd.zero_val {v : Fin 6} {V : Type} [AddCommGroup V] (i) :
    (0 : CoInd v V).val i = 0 := rfl

instance (v : Fin 6) (V : Type) [AddCommGroup V] [Module K V] : Module A (CoInd v V) where
  smul a x := ⟨fun i => ∑ j : { j : Fin 6 // leP v j }, a.1 i.1 j.1 • x.val j⟩
  one_smul x := CoInd.ext fun i => by
    change (∑ j : { j : Fin 6 // leP v j }, (1 : A).1 i.1 j.1 • x.val j) = x.val i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [OneMemClass.coe_one, Matrix.one_apply]
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp [hne]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  mul_smul a b x := CoInd.ext fun i => by
    change (∑ l : { l : Fin 6 // leP v l }, (a * b).1 i.1 l.1 • x.val l) =
      ∑ k : { k : Fin 6 // leP v k }, a.1 i.1 k.1 •
        (∑ l : { l : Fin 6 // leP v l }, b.1 k.1 l.1 • x.val l)
    simp_rw [Subalgebra.coe_mul, mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    have hinner : ∀ l : { l : Fin 6 // leP v l },
        (∑ k : Fin 6, (a.1 i.1 k * b.1 k l.1) • x.val l) =
        ∑ k : { k : Fin 6 // leP v k }, (a.1 i.1 k.1 * b.1 k.1 l.1) • x.val l := by
      intro l
      exact sum_subtype_eq (fun k => (a.1 i.1 k * b.1 k l.1) • x.val l) fun k hk => by
        have ha0 : a.1 i.1 k = 0 := A_entry_eq_zero (fun hik => hk (leP_trans i.2 hik))
        simp [ha0]
    simp_rw [hinner]
    exact Finset.sum_comm
  smul_zero a := CoInd.ext fun i => by
    change (∑ j : { j : Fin 6 // leP v j }, a.1 i.1 j.1 • (0 : V)) = 0
    simp
  smul_add a x y := CoInd.ext fun i => by
    change (∑ j, a.1 i.1 j.1 • (x.val j + y.val j)) =
      (∑ j, a.1 i.1 j.1 • x.val j) + ∑ j, a.1 i.1 j.1 • y.val j
    simp [smul_add, Finset.sum_add_distrib]
  add_smul a b x := CoInd.ext fun i => by
    change (∑ j, (a + b).1 i.1 j.1 • x.val j) =
      (∑ j, a.1 i.1 j.1 • x.val j) + ∑ j, b.1 i.1 j.1 • x.val j
    simp [AddMemClass.coe_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  zero_smul x := CoInd.ext fun i => by
    change (∑ j, (0 : A).1 i.1 j.1 • x.val j) = 0
    simp

lemma CoInd.smul_val {v : Fin 6} {V : Type} [AddCommGroup V] [Module K V]
    (a : A) (x : CoInd v V) (i : { i : Fin 6 // leP v i }) :
    (a • x).val i = ∑ j : { j : Fin 6 // leP v j }, a.1 i.1 j.1 • x.val j := rfl

lemma CoInd.E_smul_v {v : Fin 6} {V : Type} [AddCommGroup V] [Module K V]
    (x : CoInd v V) (i : { i : Fin 6 // leP v i }) :
    (E v i.1 i.2 • x).val ⟨v, leP_refl v⟩ = x.val i := by
  rw [CoInd.smul_val]
  rw [Finset.sum_eq_single i]
  · rw [E_apply]; simp
  · intro j _ hji
    rw [E_apply]
    have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    simp [hne]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Adjunction map: any `K`-linear map `ψ : N →ₗ[K] V` (with scalar action via `algebraMap K A`)
induces an `A`-linear map `N →ₗ[A] CoInd v V`. -/
def coIndLift {v : Fin 6} {V N : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup N] [Module A N]
    (ψ : @LinearMap K K _ _ (RingHom.id K) N V _ _ (Module.compHom N (algebraMap K A)) _) :
    N →ₗ[A] CoInd v V where
  toFun n := ⟨fun i => ψ (E v i.1 i.2 • n)⟩
  map_add' n₁ n₂ := CoInd.ext fun i => by
    change ψ (E v i.1 i.2 • (n₁ + n₂)) = ψ (E v i.1 i.2 • n₁) + ψ (E v i.1 i.2 • n₂)
    rw [smul_add, map_add]
  map_smul' a n := CoInd.ext fun i => by
    let _ : Module K N := Module.compHom N (algebraMap K A)
    change ψ (E v i.1 i.2 • (a • n)) =
      ∑ j : { j : Fin 6 // leP v j }, a.1 i.1 j.1 • ψ (E v j.1 j.2 • n)
    rw [← mul_smul, E_mul_A v i.1 i.2 a, Finset.sum_smul, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hsmul : (a.1 i.1 j.1 • E v j.1 j.2) • n =
        a.1 i.1 j.1 • (E v j.1 j.2 • n) := by
      rw [Algebra.smul_def, mul_smul]
      rfl
    rw [hsmul, map_smul]

/-- Every `CoInd v V` is an injective left `A`-module (for any `K`-vector space `V`, even infinite). -/
instance CoInd.instInjective (v : Fin 6) (V : Type) [AddCommGroup V] [Module K V] :
    Module.Injective A (CoInd v V) := by
  refine ⟨fun {X Y} _ _ _ _ g hg f => ?_⟩
  let _ : Module K X := Module.compHom X (algebraMap K A)
  let _ : Module K Y := Module.compHom Y (algebraMap K A)
  let gK : X →ₗ[K] Y :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun c x => g.map_smul (algebraMap K A c) x }
  have hgK : Function.Injective gK := hg
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective gK (LinearMap.ker_eq_bot.mpr hgK)
  let φ : X →ₗ[K] V :=
    { toFun := fun x => (f x).val ⟨v, leP_refl v⟩
      map_add' := fun x₁ x₂ => by rw [map_add, CoInd.add_val]
      map_smul' := fun c x => by
        change (f (algebraMap K A c • x)).val ⟨v, leP_refl v⟩ = c • (f x).val ⟨v, leP_refl v⟩
        rw [map_smul, CoInd.smul_val]
        rw [Finset.sum_eq_single ⟨v, leP_refl v⟩]
        · rw [Algebra.algebraMap_eq_smul_one, SetLike.val_smul, Matrix.smul_apply,
            OneMemClass.coe_one, Matrix.one_apply]
          simp
        · intro j _ hj
          rw [Algebra.algebraMap_eq_smul_one, SetLike.val_smul, Matrix.smul_apply,
            OneMemClass.coe_one, Matrix.one_apply]
          have hne : v ≠ j.1 := fun h => hj (Subtype.ext h.symm)
          simp [hne]
        · intro hv; exact False.elim (hv (Finset.mem_univ _)) }
  let ψ : Y →ₗ[K] V := φ.comp r
  refine ⟨coIndLift ψ, fun x => CoInd.ext fun i => ?_⟩
  change ψ (E v i.1 i.2 • g x) = (f x).val i
  rw [← map_smul g]
  change φ (r (gK (E v i.1 i.2 • x))) = (f x).val i
  have hrg : r (gK (E v i.1 i.2 • x)) = E v i.1 i.2 • x := LinearMap.congr_fun hr _
  rw [hrg]
  change (f (E v i.1 i.2 • x)).val ⟨v, leP_refl v⟩ = (f x).val i
  rw [map_smul]
  exact CoInd.E_smul_v (f x) i

/-- The indecomposable injective left `A`-module `I(v)` at vertex `v`. -/
abbrev Inj (v : Fin 6) : Type := CoInd v K

/-- The indecomposable projective left `A`-module `P(v)` at vertex `v` (`{ i // leP i v } → K`). -/
structure Proj (v : Fin 6) where
  val : { i : Fin 6 // leP i v } → K

lemma Proj.ext {v : Fin 6} {x y : Proj v} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

instance (v : Fin 6) : AddCommGroup (Proj v) :=
  Equiv.addCommGroup
    { toFun := Proj.val
      invFun := Proj.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }

instance (v : Fin 6) : Module A (Proj v) where
  smul a x := ⟨fun i => ∑ j : { j : Fin 6 // leP j v }, a.1 i.1 j.1 * x.val j⟩
  one_smul x := Proj.ext fun i => by
    change (∑ j : { j : Fin 6 // leP j v }, (1 : A).1 i.1 j.1 * x.val j) = x.val i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [OneMemClass.coe_one, Matrix.one_apply]
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp [hne]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  mul_smul a b x := Proj.ext fun i => by
    change (∑ l : { l : Fin 6 // leP l v }, (a * b).1 i.1 l.1 * x.val l) =
      ∑ k : { k : Fin 6 // leP k v }, a.1 i.1 k.1 *
        (∑ l : { l : Fin 6 // leP l v }, b.1 k.1 l.1 * x.val l)
    simp_rw [Subalgebra.coe_mul, mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    have hinner : ∀ l : { l : Fin 6 // leP l v },
        (∑ k : Fin 6, a.1 i.1 k * (b.1 k l.1 * x.val l)) =
        ∑ k : { k : Fin 6 // leP k v }, a.1 i.1 k.1 * (b.1 k.1 l.1 * x.val l) := by
      intro l
      exact sum_subtype_eq (fun k => a.1 i.1 k * (b.1 k l.1 * x.val l)) fun k hk => by
        have hb0 : b.1 k l.1 = 0 := A_entry_eq_zero (fun hkl => hk (leP_trans hkl l.2))
        simp [hb0]
    simp_rw [hinner]
    exact Finset.sum_comm
  smul_zero a := Proj.ext fun i => by
    change (∑ j : { j : Fin 6 // leP j v }, a.1 i.1 j.1 * (0 : K)) = 0
    simp
  smul_add a x y := Proj.ext fun i => by
    change (∑ j, a.1 i.1 j.1 * (x.val j + y.val j)) =
      (∑ j, a.1 i.1 j.1 * x.val j) + ∑ j, a.1 i.1 j.1 * y.val j
    simp [mul_add, Finset.sum_add_distrib]
  add_smul a b x := Proj.ext fun i => by
    change (∑ j, (a + b).1 i.1 j.1 * x.val j) =
      (∑ j, a.1 i.1 j.1 * x.val j) + ∑ j, b.1 i.1 j.1 * x.val j
    simp [AddMemClass.coe_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  zero_smul x := Proj.ext fun i => by
    change (∑ j, (0 : A).1 i.1 j.1 * x.val j) = 0
    simp

/-- Column embedding `Proj v →ₗ[A] A` placing `x` into column `v`. -/
def projIncl (v : Fin 6) : Proj v →ₗ[A] A where
  toFun x := ⟨Matrix.of fun i j => if j = v then (if hi : leP i v then x.val ⟨i, hi⟩ else 0) else 0, by
    intro i j hij
    change (if j = v then (if hi : leP i v then x.val ⟨i, hi⟩ else 0) else 0) ≠ 0 at hij
    split_ifs at hij with h1 h2
    · exact h1 ▸ h2
    · exact False.elim (hij rfl)
    · exact False.elim (hij rfl)⟩
  map_add' x y := by
    apply Subtype.ext; ext i j
    change (if j = v then (if hi : leP i v then x.val ⟨i, hi⟩ + y.val ⟨i, hi⟩ else 0) else 0) =
      (if j = v then (if hi : leP i v then x.val ⟨i, hi⟩ else 0) else 0) +
      (if j = v then (if hi : leP i v then y.val ⟨i, hi⟩ else 0) else 0)
    split_ifs <;> simp
  map_smul' a x := by
    apply Subtype.ext; ext i j
    change (if j = v then (if hi : leP i v then
        ∑ k : { k : Fin 6 // leP k v }, a.1 i k.1 * x.val k else 0) else 0) =
      ∑ k : Fin 6, a.1 i k * (if j = v then (if hk : leP k v then x.val ⟨k, hk⟩ else 0) else 0)
    by_cases hj : j = v
    · subst hj
      simp only [ite_true]
      by_cases hi : leP i j
      · simp only [hi, dite_true]
        symm
        rw [sum_subtype_eq (P := fun k => leP k j)
          (fun k => a.1 i k * if hk : leP k j then x.val ⟨k, hk⟩ else 0)
          (fun k hk => by simp [hk])]
        apply Finset.sum_congr rfl
        intro k _
        simp [k.2]
      · simp only [hi, dite_false]
        symm
        apply Finset.sum_eq_zero
        intro k _
        split_ifs with hk
        · have ha0 : a.1 i k = 0 := A_entry_eq_zero (fun hik => hi (leP_trans hik hk))
          simp [ha0]
        · simp
    · simp [hj]

/-- Column projection `A →ₗ[A] Proj v` reading column `v`. -/
def projProj (v : Fin 6) : A →ₗ[A] Proj v where
  toFun M := ⟨fun i => M.1 i.1 v⟩
  map_add' _ _ := Proj.ext fun _ => rfl
  map_smul' a M := Proj.ext fun i => by
    change (∑ k : Fin 6, a.1 i.1 k * M.1 k v) =
      ∑ k : { k : Fin 6 // leP k v }, a.1 i.1 k.1 * M.1 k.1 v
    exact sum_subtype_eq (fun k => a.1 i.1 k * M.1 k v) fun k hk => by
      have hM0 : M.1 k v = 0 := A_entry_eq_zero hk
      simp [hM0]

lemma projProj_comp_projIncl (v : Fin 6) : (projProj v).comp (projIncl v) = LinearMap.id := by
  ext x
  exact Proj.ext fun i => by
    change (if v = v then (if hi : leP i.1 v then x.val ⟨i.1, hi⟩ else 0) else 0) = x.val i
    simp [i.2]

instance Proj.instProjective (v : Fin 6) : Module.Projective A (Proj v) :=
  Module.Projective.of_split (projIncl v) (projProj v) (projProj_comp_projIncl v)

/-- `Inj 0` is isomorphic to `Proj 5`, hence projective as well as injective. -/
def inj0EquivProj5 : Inj 0 ≃ₗ[A] Proj 5 where
  toFun x := ⟨fun i => x.val ⟨i.1, leP_zero i.1⟩⟩
  invFun y := ⟨fun i => y.val ⟨i.1, leP_five i.1⟩⟩
  left_inv x := CoInd.ext fun _ => rfl
  right_inv y := Proj.ext fun _ => rfl
  map_add' _ _ := Proj.ext fun _ => rfl
  map_smul' a x := Proj.ext fun i => by
    change (∑ j : { j : Fin 6 // leP 0 j }, a.1 i.1 j.1 * x.val j) =
      ∑ j : { j : Fin 6 // leP j 5 }, a.1 i.1 j.1 * x.val ⟨j.1, leP_zero j.1⟩
    refine Fintype.sum_equiv
      { toFun := fun j => ⟨j.1, leP_five j.1⟩
        invFun := fun j => ⟨j.1, leP_zero j.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ (fun _ => rfl)

instance Inj0.instProjective : Module.Projective A (Inj 0) :=
  Module.Projective.of_equiv inj0EquivProj5.symm

/-- Decomposition of the regular module `A` into its 6 projective columns `∀ v : Fin 6, Proj v`. -/
def regEquivPiProj : A ≃ₗ[A] (∀ v : Fin 6, Proj v) where
  toFun M v := projProj v M
  invFun f := ∑ v : Fin 6, projIncl v (f v)
  left_inv M := by
    apply Subtype.ext
    ext i j
    rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
    rw [Finset.sum_eq_single j]
    · change (if j = j then (if hi : leP i j then M.1 i j else 0) else 0) = M.1 i j
      by_cases hij : leP i j
      · simp [hij]
      · simp [hij, A_entry_eq_zero hij]
    · intro b _ hbj
      change (if j = b then (if hi : leP i b then M.1 i b else 0) else 0) = 0
      simp [Ne.symm hbj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  right_inv f := by
    funext v
    exact Proj.ext fun i => by
      change (∑ b : Fin 6, projIncl b (f b)).1 i.1 v = (f v).val i
      rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
      rw [Finset.sum_eq_single v]
      · change (if v = v then (if hi : leP i.1 v then (f v).val ⟨i.1, hi⟩ else 0) else 0) = (f v).val i
        simp [i.2]
      · intro b _ hbv
        change (if v = b then (if hi : leP i.1 b then (f b).val ⟨i.1, hi⟩ else 0) else 0) = 0
        simp [Ne.symm hbv]
      · intro hv; exact False.elim (hv (Finset.mem_univ v))
  map_add' M N := by funext v; exact (projProj v).map_add M N
  map_smul' a M := by funext v; exact (projProj v).map_smul a M

end MO313007


namespace MO313007

open CategoryTheory

/-- Build a `ShortComplex.ShortExact` in `ModuleCat.{0} A` from a linear short exact sequence. -/
lemma moduleCat_shortExact {X Y Z : Type} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      ext x; exact hex.apply_apply_eq_zero x)).ShortExact := by
  have hmono : Mono (ModuleCat.ofHom f) := (ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mpr hf
  have hepi : Epi (ModuleCat.ofHom g) := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom g)).mpr hg
  refine ShortComplex.ShortExact.mk' ?_ hmono hepi
  rw [ShortComplex.moduleCat_exact_iff]
  exact fun x hx => (hex x).mp hx

/-- Convert `Module.Injective A Y` to categorical `Injective (ModuleCat.of A Y)`. -/
lemma cat_injective_of_module_injective (Y : Type) [AddCommGroup Y] [Module A Y]
    [Module.Injective A Y] : Injective (ModuleCat.of A Y) := by
  refine ⟨fun {M N} f g hf => ?_⟩
  have hinj : Function.Injective g.hom := (ModuleCat.mono_iff_injective g).mp hf
  obtain ⟨h, hh⟩ := Module.Injective.out g.hom hinj f.hom
  exact ⟨ModuleCat.ofHom h, by ext x; exact hh x⟩

/-- Convert `Module.Projective A P` to categorical `Projective (ModuleCat.of A P)`. -/
lemma cat_projective_of_module_projective (P : Type) [AddCommGroup P] [Module A P]
    [Module.Projective A P] : Projective (ModuleCat.of A P) := by
  refine ⟨fun {M N} f g hg => ?_⟩
  have hsurj : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).mp hg
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g.hom f.hom hsurj
  exact ⟨ModuleCat.ofHom h, by ext x; exact LinearMap.congr_fun hh x⟩

/-- Injective dimension shift along a short exact sequence `0 → X₁ → X₂ → X₃ → 0` with `X₂` injective. -/
lemma ext_subsingleton_shift_inj {S : ShortComplex (ModuleCat.{0} A)} (hS : S.ShortExact)
    [Injective S.X₂] {n : ℕ} (X : ModuleCat.{0} A)
    (h3 : Subsingleton (Abelian.Ext.{0} X S.X₃ n)) :
    Subsingleton (Abelian.Ext.{0} X S.X₁ (n + 1)) := by
  have _ : Subsingleton (Abelian.Ext.{0} X S.X₂ (n + 1)) :=
    Abelian.Ext.subsingleton_of_injective X S.X₂ n
  refine subsingleton_of_forall_eq 0 fun x₁ => ?_
  have h0 : x₁.comp (Abelian.Ext.mk₀ S.f) (add_zero (n + 1)) = 0 := Subsingleton.elim _ _
  obtain ⟨x₃, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ X hS x₁ h0 rfl
  rw [Subsingleton.elim x₃ 0]; simp

/-- Projective dimension ≤ 1 from a short exact sequence `0 → X₁ → X₂ → X₃ → 0` with `X₁, X₂` projective. -/
lemma ext2_subsingleton_of_proj_res {S : ShortComplex (ModuleCat.{0} A)} (hS : S.ShortExact)
    [Projective S.X₁] [Projective S.X₂] (Y : ModuleCat.{0} A) :
    Subsingleton (Abelian.Ext.{0} S.X₃ Y 2) := by
  have _ : Subsingleton (Abelian.Ext.{0} S.X₂ Y 2) :=
    Abelian.Ext.subsingleton_of_projective S.X₂ Y 1
  have _ : Subsingleton (Abelian.Ext.{0} S.X₁ Y 1) :=
    Abelian.Ext.subsingleton_of_projective S.X₁ Y 0
  refine subsingleton_of_forall_eq 0 fun x₃ => ?_
  have h0 : (Abelian.Ext.mk₀ S.g).comp x₃ (zero_add 2) = 0 := Subsingleton.elim _ _
  obtain ⟨x₁, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Y x₃ h0 (n₀ := 1) rfl
  rw [Subsingleton.elim x₁ 0]; simp

/-- Vanishing `Ext^1(X₃, X₁)` splits `0 → X₁ → X₂ → X₃ → 0`. -/
lemma exists_section_of_ext1_subsingleton {S : ShortComplex (ModuleCat.{0} A)} (hS : S.ShortExact)
    (h1 : Subsingleton (Abelian.Ext.{0} S.X₃ S.X₁ 1)) :
    ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  have h0 : (Abelian.Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) = 0 := Subsingleton.elim _ _
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ S.X₃ hS (Abelian.Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) h0
  refine ⟨Abelian.Ext.homEquiv₀ x₂, ?_⟩
  apply Abelian.Ext.homEquiv₀.symm.injective
  change Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ x₂ ≫ S.g) = Abelian.Ext.mk₀ (𝟙 S.X₃)
  rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_homEquiv₀_apply]
  exact hx₂

/-- `Y` has support rank `≥ k` if every vertex of rank `< k` annihilates `Y`. -/
def LowRankGE (k : ℕ) (Y : Type) [AddCommGroup Y] [Module A Y] : Prop :=
  ∀ v : Fin 6, rk v < k → ∀ y : Y, idem v • y = 0

lemma lowRankGE_zero (Y : Type) [AddCommGroup Y] [Module A Y] : LowRankGE 0 Y :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

lemma rk_lt_four (v : Fin 6) : rk v < 4 := by
  fin_cases v <;> decide

lemma subsingleton_of_lowRankGE_four {Y : Type} [AddCommGroup Y] [Module A Y]
    (h : LowRankGE 4 Y) : Subsingleton Y := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  calc y = (1 : A) • y := (one_smul A y).symm
    _ = (∑ v : Fin 6, idem v) • y := by rw [sum_idem]
    _ = ∑ v : Fin 6, idem v • y := Finset.sum_smul ..
    _ = ∑ _v : Fin 6, (0 : Y) := Finset.sum_congr rfl fun v _ => h v (rk_lt_four v) y
    _ = 0 := Finset.sum_const_zero

lemma injective_of_subsingleton (Y : Type) [AddCommGroup Y] [Module A Y] [Subsingleton Y] :
    Module.Injective A Y :=
  ⟨fun {_ _} _ _ _ _ _ _ _ => ⟨0, fun _ => Subsingleton.elim _ _⟩⟩

/-- Product of `Module.Injective` modules is `Module.Injective`. -/
lemma injective_pi {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    [∀ i, Module.Injective A (M i)] : Module.Injective A (∀ i, M i) := by
  refine ⟨fun {X Y} _ _ _ _ g hg f => ?_⟩
  have hcoord : ∀ i : ι, ∃ hi : Y →ₗ[A] M i, ∀ x, hi (g x) = f x i := fun i =>
    Module.Injective.out g hg ((LinearMap.proj i).comp f)
  choose h hh using hcoord
  exact ⟨LinearMap.pi h, fun x => funext fun i => hh i x⟩

/-- The `K`-vector space `e_v • Y` as an `AddSubgroup Y`. -/
def eSubGroup (v : Fin 6) (Y : Type) [AddCommGroup Y] [Module A Y] : AddSubgroup Y where
  carrier := { y | idem v • y = y }
  add_mem' := fun {a b} ha hb => by change idem v • (a + b) = a + b; rw [smul_add, ha, hb]
  zero_mem' := by change idem v • (0 : Y) = 0; exact smul_zero _
  neg_mem' := fun {a} ha => by change idem v • (-a) = -a; rw [smul_neg, ha]

abbrev eSub (v : Fin 6) (Y : Type) [AddCommGroup Y] [Module A Y] : Type := eSubGroup v Y

instance (v : Fin 6) (Y : Type) [AddCommGroup Y] [Module A Y] : Module K (eSub v Y) where
  smul c y := ⟨algebraMap K A c • y.1, by
    change idem v • (algebraMap K A c • y.1) = algebraMap K A c • y.1
    rw [← mul_smul, ← Algebra.commutes, mul_smul, y.2]⟩
  one_smul y := Subtype.ext (by change algebraMap K A 1 • y.1 = y.1; rw [map_one, one_smul])
  mul_smul c₁ c₂ y := Subtype.ext (by
    change algebraMap K A (c₁ * c₂) • y.1 = algebraMap K A c₁ • (algebraMap K A c₂ • y.1)
    rw [map_mul, mul_smul])
  smul_zero c := Subtype.ext (smul_zero _)
  smul_add c y₁ y₂ := Subtype.ext (smul_add _ _ _)
  add_smul c₁ c₂ y := Subtype.ext (by
    change algebraMap K A (c₁ + c₂) • y.1 = algebraMap K A c₁ • y.1 + algebraMap K A c₂ • y.1
    rw [map_add, add_smul])
  zero_smul y := Subtype.ext (by
    change algebraMap K A 0 • y.1 = 0
    rw [map_zero, zero_smul])

lemma idem_mul_E (v i : Fin 6) (hvi : leP v i) : idem v * E v i hvi = E v i hvi := by
  unfold idem
  rw [E_mul_E (leP_refl v) hvi]
  simp

lemma idem_mul_idem (v : Fin 6) : idem v * idem v = idem v :=
  idem_mul_E v v (leP_refl v)

lemma E_mul_idem (v i w : Fin 6) (hvi : leP v i) :
    E v i hvi * idem w = if h : i = w then E v w (h ▸ hvi) else 0 := by
  unfold idem
  exact E_mul_E hvi (leP_refl w)

/-- One rank-step embedding of `Y` (with `LowRankGE k Y`) into an injective module `J`
whose cokernel has `LowRankGE (k + 1)`. -/
lemma exists_inj_step (k : ℕ) (Y : Type) [AddCommGroup Y] [Module A Y] (hY : LowRankGE k Y) :
    ∃ (J : Type) (_ : AddCommGroup J) (_ : Module A J) (_ : Module.Injective A J)
      (emb : Y →ₗ[A] J), Function.Injective emb ∧
      LowRankGE (k + 1) (J ⧸ LinearMap.range emb) := by
  let J : Type := ∀ v : { v : Fin 6 // k ≤ rk v }, CoInd v.1 (eSub v.1 Y)
  have _ : Module.Injective A J := injective_pi
  let _ : Module K Y := Module.compHom Y (algebraMap K A)
  let projIdem : ∀ v : Fin 6, @LinearMap K K _ _ (RingHom.id K) Y (eSub v Y) _ _
      (Module.compHom Y (algebraMap K A)) _ := fun v =>
    { toFun := fun y => ⟨idem v • y, by
        change idem v • (idem v • y) = idem v • y
        rw [← mul_smul, idem_mul_idem v]⟩
      map_add' := fun y₁ y₂ => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c y => Subtype.ext (by
        change idem v • (algebraMap K A c • y) = algebraMap K A c • (idem v • y)
        rw [← mul_smul, ← mul_smul, Algebra.commutes]) }
  let emb : Y →ₗ[A] J := LinearMap.pi fun v => coIndLift (projIdem v.1)
  have hemb_val : ∀ (y : Y) (v : { v : Fin 6 // k ≤ rk v }) (i : { i : Fin 6 // leP v.1 i }),
      ((emb y v).val i).1 = E v.1 i.1 i.2 • y := by
    intro y v i
    change idem v.1 • (E v.1 i.1 i.2 • y) = E v.1 i.1 i.2 • y
    rw [← mul_smul, idem_mul_E v.1 i.1 i.2]
  have hinj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hall : ∀ v : Fin 6, idem v • y = 0 := by
      intro v
      by_cases hlt : rk v < k
      · exact hY v hlt y
      · have hge : k ≤ rk v := Nat.le_of_not_lt hlt
        have h0 := congrArg (fun f : J => ((f ⟨v, hge⟩).val ⟨v, leP_refl v⟩).1) hy
        rw [hemb_val] at h0
        exact h0
    calc y = (1 : A) • y := (one_smul A y).symm
      _ = (∑ v : Fin 6, idem v) • y := by rw [sum_idem]
      _ = ∑ v : Fin 6, idem v • y := Finset.sum_smul ..
      _ = 0 := Finset.sum_eq_zero fun v _ => hall v
  refine ⟨J, inferInstance, inferInstance, inferInstance, emb, hinj, ?_⟩
  intro w hw q
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul]
  rw [Submodule.Quotient.mk_eq_zero]
  by_cases hlt : rk w < k
  · have hz0 : idem w • z = 0 := by
      funext v
      apply CoInd.ext
      intro i
      apply Subtype.ext
      change (∑ j : { j : Fin 6 // leP v.1 j }, (idem w).1 i.1 j.1 • (z v).val j).1 = 0
      have hnw : w ≠ i.1 := by
        intro hwi
        have hle := rk_le_of_leP (hwi ▸ i.2)
        omega
      have hzero : (∑ j : { j : Fin 6 // leP v.1 j }, (idem w).1 i.1 j.1 • (z v).val j) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [idem_apply]
        simp [hnw]
      rw [hzero]; rfl
    rw [hz0]
    exact Submodule.zero_mem _
  · have heq : rk w = k := by omega
    have hwk : k ≤ rk w := le_of_eq heq.symm
    let u : Y := ((z ⟨w, hwk⟩).val ⟨w, leP_refl w⟩).1
    have hu : idem w • u = u := ((z ⟨w, hwk⟩).val ⟨w, leP_refl w⟩).2
    refine ⟨u, ?_⟩
    funext v
    apply CoInd.ext
    intro i
    apply Subtype.ext
    rw [hemb_val]
    have hmul : E v.1 i.1 i.2 • u = (E v.1 i.1 i.2 * idem w) • u := by
      rw [mul_smul, hu]
    rw [hmul, E_mul_idem]
    change (if h : i.1 = w then E v.1 w (h ▸ i.2) else 0) • u =
      (∑ j : { j : Fin 6 // leP v.1 j }, (idem w).1 i.1 j.1 • (z v).val j).1
    by_cases hiw : i.1 = w
    · have hvw : v.1 = w := by
        have hle : leP v.1 w := hiw ▸ i.2
        rcases hle with h1 | h2
        · exact h1
        · have hv := v.2; omega
      have hveq : v = ⟨w, hwk⟩ := Subtype.ext hvw
      subst hveq
      have hieq' : i = ⟨w, leP_refl w⟩ := Subtype.ext hiw
      subst hieq'
      simp only [dite_true]
      rw [Finset.sum_eq_single ⟨w, leP_refl w⟩]
      · rw [idem_apply]
        simp only [and_self, ite_true, one_smul]
        exact hu
      · intro j _ hj
        rw [idem_apply]
        have hne : w ≠ j.1 := fun h => hj (Subtype.ext h.symm)
        simp [hne]
      · intro hw'; exact False.elim (hw' (Finset.mem_univ _))
    · simp only [hiw, dite_false, zero_smul]
      have hzero : (∑ j : { j : Fin 6 // leP v.1 j }, (idem w).1 i.1 j.1 • (z v).val j) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [idem_apply]
        simp [Ne.symm hiw]
      rw [hzero]; rfl

/-- Induction downward on `k` from `4` to `0`: any module with `LowRankGE (4 - d) Y` has
`Subsingleton (Ext X Y (d + 1))`. -/
lemma ext_subsingleton_of_lowRankGE :
    ∀ (d : ℕ) (Y : Type) [AddCommGroup Y] [Module A Y],
      LowRankGE (4 - d) Y →
      ∀ X : ModuleCat.{0} A, Subsingleton (Abelian.Ext.{0} X (ModuleCat.of A Y) (d + 1))
  | 0, Y, _, _, hY, X => by
      have _ : Subsingleton Y := subsingleton_of_lowRankGE_four hY
      have _ : Module.Injective A Y := injective_of_subsingleton Y
      have _ : Injective (ModuleCat.of A Y) := cat_injective_of_module_injective Y
      exact Abelian.Ext.subsingleton_of_injective X (ModuleCat.of A Y) 0
  | d + 1, Y, _, _, hY, X => by
      by_cases hd : d < 4
      · obtain ⟨J, _, _, _, emb, hinj, hQ⟩ := exists_inj_step (4 - (d + 1)) Y hY
        have hQ' : LowRankGE (4 - d) (J ⧸ LinearMap.range emb) := by
          have : 4 - (d + 1) + 1 = 4 - d := by omega
          exact this ▸ hQ
        have _ : Injective (ModuleCat.of A J) := cat_injective_of_module_injective J
        have hS := moduleCat_shortExact emb (Submodule.mkQ (LinearMap.range emb))
          hinj (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range emb)
        have ih := ext_subsingleton_of_lowRankGE d (J ⧸ LinearMap.range emb) hQ' X
        exact ext_subsingleton_shift_inj hS X ih
      · obtain ⟨J, _, _, _, emb, hinj, _⟩ := exists_inj_step 0 Y (by
          have : 4 - (d + 1) = 0 := by omega
          exact this ▸ hY)
        have hQ' : LowRankGE (4 - d) (J ⧸ LinearMap.range emb) := by
          have : 4 - d = 0 := by omega
          rw [this]; exact lowRankGE_zero _
        have _ : Injective (ModuleCat.of A J) := cat_injective_of_module_injective J
        have hS := moduleCat_shortExact emb (Submodule.mkQ (LinearMap.range emb))
          hinj (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range emb)
        have ih := ext_subsingleton_of_lowRankGE d (J ⧸ LinearMap.range emb) hQ' X
        exact ext_subsingleton_shift_inj hS X ih

/-- Our 19-dimensional algebra `A` has finite global dimension (`≤ 4`). -/
theorem finiteGlobalDim_A : OMA.S_mo_313007.FiniteGlobalDim A :=
  ⟨4, fun X Y => ext_subsingleton_of_lowRankGE 4 Y (lowRankGE_zero Y) X⟩

end MO313007


namespace MO313007

open CategoryTheory OMA.S_mo_313007

/-- Restriction map `Inj u →ₗ[A] Inj v` for `leP u v`. -/
def injRestr {u v : Fin 6} (huv : leP u v) : Inj u →ₗ[A] Inj v where
  toFun x := ⟨fun i => x.val ⟨i.1, leP_trans huv i.2⟩⟩
  map_add' _ _ := CoInd.ext fun _ => rfl
  map_smul' a x := CoInd.ext fun i => by
    change (∑ j : { j : Fin 6 // leP u j }, a.1 i.1 j.1 * x.val j) =
      ∑ j : { j : Fin 6 // leP v j }, a.1 i.1 j.1 * x.val ⟨j.1, leP_trans huv j.2⟩
    have h1 : (∑ j : Fin 6, if hj : leP u j then a.1 i.1 j * x.val ⟨j, hj⟩ else 0) =
        ∑ j : { j : Fin 6 // leP u j }, a.1 i.1 j.1 * x.val j := by
      rw [sum_subtype_eq (P := fun j => leP u j) _ (fun j hj => by simp [hj])]
      exact Finset.sum_congr rfl fun j _ => by simp [j.2]
    have h2 : (∑ j : Fin 6, if hj : leP u j then a.1 i.1 j * x.val ⟨j, hj⟩ else 0) =
        ∑ j : { j : Fin 6 // leP v j }, a.1 i.1 j.1 * x.val ⟨j.1, leP_trans huv j.2⟩ := by
      rw [sum_subtype_eq (P := fun j => leP v j) _ (fun j hj => by
        split_ifs with hju
        · have ha0 : a.1 i.1 j = 0 := A_entry_eq_zero (fun hij => hj (leP_trans i.2 hij))
          simp [ha0]
        · rfl)]
      exact Finset.sum_congr rfl fun j _ => by simp [leP_trans huv j.2]
    exact h1.symm.trans h2

lemma injRestr_surjective {u v : Fin 6} (huv : leP u v) : Function.Surjective (injRestr huv) := by
  intro y
  refine ⟨⟨fun i => if hi : leP v i.1 then y.val ⟨i.1, hi⟩ else 0⟩, CoInd.ext fun i => ?_⟩
  change (if hi : leP v i.1 then y.val ⟨i.1, hi⟩ else 0) = y.val i
  simp [i.2]

/-- Inclusion `Proj v →ₗ[A] Inj 0` extending by `0` outside `↓v`. -/
def projToInj0 (v : Fin 6) : Proj v →ₗ[A] Inj 0 where
  toFun x := ⟨fun i => if h : leP i.1 v then x.val ⟨i.1, h⟩ else 0⟩
  map_add' x y := CoInd.ext fun i => by
    change (if h : leP i.1 v then x.val ⟨i.1, h⟩ + y.val ⟨i.1, h⟩ else 0) =
      (if h : leP i.1 v then x.val ⟨i.1, h⟩ else 0) + (if h : leP i.1 v then y.val ⟨i.1, h⟩ else 0)
    split_ifs <;> simp
  map_smul' a x := CoInd.ext fun i => by
    change (if h : leP i.1 v then
        ∑ j : { j : Fin 6 // leP j v }, a.1 i.1 j.1 * x.val j else 0) =
      ∑ j : { j : Fin 6 // leP 0 j }, a.1 i.1 j.1 * if hj : leP j.1 v then x.val ⟨j.1, hj⟩ else 0
    have h0 : (∑ j : { j : Fin 6 // leP 0 j },
          a.1 i.1 j.1 * if hj : leP j.1 v then x.val ⟨j.1, hj⟩ else 0) =
        ∑ j : Fin 6, a.1 i.1 j * if hj : leP j v then x.val ⟨j, hj⟩ else 0 := by
      symm
      exact sum_subtype_eq (P := fun j => leP 0 j) _ (fun j hj => False.elim (hj (leP_zero j)))
    rw [h0]
    by_cases hi : leP i.1 v
    · simp only [hi, dite_true]
      symm
      rw [sum_subtype_eq (P := fun j => leP j v) _ (fun j hj => by simp [hj])]
      exact Finset.sum_congr rfl fun j _ => by simp [j.2]
    · simp only [hi, dite_false]
      symm
      apply Finset.sum_eq_zero
      intro j _
      split_ifs with hj
      · have ha0 : a.1 i.1 j = 0 := A_entry_eq_zero (fun hij => hi (leP_trans hij hj))
        simp [ha0]
      · simp

lemma projToInj0_injective (v : Fin 6) : Function.Injective (projToInj0 v) := by
  intro x y hxy
  apply Proj.ext
  intro i
  have h := congrArg (fun z : Inj 0 => z.val ⟨i.1, leP_zero i.1⟩) hxy
  change (if hi : leP i.1 v then x.val ⟨i.1, hi⟩ else 0) =
    (if hi : leP i.1 v then y.val ⟨i.1, hi⟩ else 0) at h
  simpa [i.2] using h

/-- Socle vector `δ_v` of `Inj v`. -/
def socVec (v : Fin 6) : Inj v := ⟨fun i => if i.1 = v then 1 else 0⟩

lemma socVec_ne_zero (v : Fin 6) : socVec v ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : Inj v => z.val ⟨v, leP_refl v⟩) h
  change (if v = v then (1 : K) else 0) = 0 at h1
  simp at h1

lemma zmod2_eq_one_of_ne_zero {c : K} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact False.elim (hc rfl)
  · rfl

lemma E_smul_eq_socVec {v : Fin 6} (x : Inj v) (i : { i : Fin 6 // leP v i }) (hx : x.val i ≠ 0) :
    E v i.1 i.2 • x = socVec v := by
  apply CoInd.ext
  intro k
  rw [CoInd.smul_val]
  rw [Finset.sum_eq_single i]
  · rw [E_apply, zmod2_eq_one_of_ne_zero hx]
    change (if v = k.1 ∧ i.1 = i.1 then (1 : K) else 0) * 1 = if k.1 = v then 1 else 0
    by_cases hk : k.1 = v
    · simp [hk]
    · have hk' : v ≠ k.1 := Ne.symm hk
      simp [hk, hk']
  · intro j _ hji
    rw [E_apply]
    have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    simp [hne]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma E_smul_eq_zero_of_not_leP {u v i : Fin 6} (hvi : leP v i) (hnuv : ¬ leP u v) (x : Inj u) :
    E v i hvi • x = 0 := by
  apply CoInd.ext
  intro k
  rw [CoInd.smul_val]
  apply Finset.sum_eq_zero
  intro j _
  rw [E_apply]
  have hne : v ≠ k.1 := fun h => hnuv (h ▸ k.2)
  simp [hne]

lemma exists_ne_zero_of_ne_bot {M : Type} [AddCommGroup M] [Module A M] {N : Submodule A M}
    (hN : N ≠ ⊥) : ∃ x ∈ N, x ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hN
  exact eq_bot_iff.mpr fun x hx => (Submodule.mem_bot A).mpr (hall x hx)

lemma ne_bot_of_mem_ne_zero {M : Type} [AddCommGroup M] [Module A M] {N : Submodule A M}
    {x : M} (hx : x ∈ N) (h0 : x ≠ 0) : N ≠ ⊥ := by
  intro hbot
  rw [hbot] at hx
  exact h0 ((Submodule.mem_bot A).mp hx)

lemma isEssential_of_socVec {v : Fin 6} {S : Submodule A (Inj v)} (h : socVec v ∈ S) :
    IsEssential S := by
  intro N hN
  rcases exists_ne_zero_of_ne_bot hN with ⟨x, hxN, hx0⟩
  have hcoord : ∃ i : { i : Fin 6 // leP v i }, x.val i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 (CoInd.ext hall)
  rcases hcoord with ⟨i, hi⟩
  refine ne_bot_of_mem_ne_zero (x := socVec v) ⟨?_, h⟩ (socVec_ne_zero v)
  rw [← E_smul_eq_socVec x i hi]
  exact N.smul_mem _ hxN

lemma isEssential_incomp_prod {u v : Fin 6} (_huv : ¬ leP u v) (hvu : ¬ leP v u)
    {S : Submodule A (Inj u × Inj v)}
    (hu : (socVec u, (0 : Inj v)) ∈ S) (hv : ((0 : Inj u), socVec v) ∈ S) :
    IsEssential S := by
  intro N hN
  rcases exists_ne_zero_of_ne_bot hN with ⟨⟨x, y⟩, hxyN, hxy0⟩
  by_cases hx : x ≠ 0
  · have hcoord : ∃ i : { i : Fin 6 // leP u i }, x.val i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (CoInd.ext hall)
    rcases hcoord with ⟨i, hi⟩
    have hsm : E u i.1 i.2 • (x, y) = (socVec u, (0 : Inj v)) :=
      Prod.ext (E_smul_eq_socVec x i hi) (E_smul_eq_zero_of_not_leP i.2 hvu y)
    exact ne_bot_of_mem_ne_zero (x := (socVec u, (0 : Inj v)))
      ⟨hsm ▸ N.smul_mem _ hxyN, hu⟩ (fun h => socVec_ne_zero u (congrArg Prod.fst h))
  · push Not at hx
    subst hx
    have hy : y ≠ 0 := fun h => hxy0 (Prod.ext rfl h)
    have hcoord : ∃ j : { j : Fin 6 // leP v j }, y.val j ≠ 0 := by
      by_contra hall; push Not at hall; exact hy (CoInd.ext hall)
    rcases hcoord with ⟨j, hj⟩
    have hsm : E v j.1 j.2 • ((0 : Inj u), y) = ((0 : Inj u), socVec v) :=
      Prod.ext (smul_zero _) (E_smul_eq_socVec y j hj)
    exact ne_bot_of_mem_ne_zero (x := ((0 : Inj u), socVec v))
      ⟨hsm ▸ N.smul_mem _ hxyN, hv⟩ (fun h => socVec_ne_zero v (congrArg Prod.snd h))

lemma isEssential_top {M : Type} [AddCommGroup M] [Module A M] :
    IsEssential (⊤ : Submodule A M) := fun N hN => by simpa using hN

lemma isEssential_prod {M₁ M₂ : Type} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂]
    {S₁ : Submodule A M₁} {S₂ : Submodule A M₂}
    (h₁ : IsEssential S₁) (h₂ : IsEssential S₂) :
    IsEssential (S₁.prod S₂) := by
  intro N hN
  rcases exists_ne_zero_of_ne_bot hN with ⟨⟨x, y⟩, hxyN, hxy0⟩
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun h => hxy0 (Prod.ext rfl h)
    let N₂ : Submodule A M₂ := N.comap (LinearMap.inr A M₁ M₂)
    have hN₂ : N₂ ≠ ⊥ := ne_bot_of_mem_ne_zero (x := y) hxyN hy
    rcases exists_ne_zero_of_ne_bot (h₂ N₂ hN₂) with ⟨z, ⟨hzN, hzS⟩, hz0⟩
    exact ne_bot_of_mem_ne_zero (x := ((0 : M₁), z))
      ⟨hzN, ⟨Submodule.zero_mem _, hzS⟩⟩ (fun h => hz0 (congrArg Prod.snd h))
  · let N₁ : Submodule A M₁ := N.map (LinearMap.fst A M₁ M₂)
    have hN₁ : N₁ ≠ ⊥ := ne_bot_of_mem_ne_zero (x := x) ⟨(x, y), hxyN, rfl⟩ hx
    rcases exists_ne_zero_of_ne_bot (h₁ N₁ hN₁) with ⟨z₁, ⟨⟨⟨a₁, z₂⟩, hzN, rfl⟩, hz₁S⟩, hz₁0⟩
    by_cases hz₂ : z₂ ∈ S₂
    · exact ne_bot_of_mem_ne_zero (x := (a₁, z₂))
        ⟨hzN, ⟨hz₁S, hz₂⟩⟩ (fun h => hz₁0 (congrArg Prod.fst h))
    · have hz₂0 : z₂ ≠ 0 := fun h => hz₂ (h ▸ Submodule.zero_mem _)
      have hC₂ : Submodule.span A {z₂} ≠ ⊥ :=
        ne_bot_of_mem_ne_zero (Submodule.subset_span (Set.mem_singleton z₂)) hz₂0
      rcases exists_ne_zero_of_ne_bot (h₂ _ hC₂) with ⟨w, ⟨hwC, hwS⟩, hw0⟩
      change w ∈ Submodule.span A {z₂} at hwC
      rw [Submodule.mem_span_singleton] at hwC
      rcases hwC with ⟨a, rfl⟩
      exact ne_bot_of_mem_ne_zero (x := a • (a₁, z₂))
        ⟨N.smul_mem a hzN, ⟨S₁.smul_mem a hz₁S, hwS⟩⟩
        (fun h => hw0 (congrArg Prod.snd h))

lemma isEssential_pi_fin6 {S : Fin 6 → Submodule A (Inj 0)} (hS : ∀ v, IsEssential (S v)) :
    IsEssential (Submodule.pi Set.univ fun v => S v) := by
  classical
  intro N hN
  have hstep : ∀ (n : ℕ) (x : Fin 6 → Inj 0),
      x ∈ N → x ≠ 0 →
      (Finset.univ.filter fun v : Fin 6 => x v ∉ S v).card ≤ n →
      ∃ y ∈ N ⊓ Submodule.pi Set.univ (fun v => S v), y ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro x hxN hx0 hcard
      have hemp : (Finset.univ.filter fun v : Fin 6 => x v ∉ S v) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      refine ⟨x, ⟨hxN, fun v _ => ?_⟩, hx0⟩
      by_contra hv
      have hmem : v ∈ Finset.univ.filter fun w : Fin 6 => x w ∉ S w :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty v hmem
    | succ n ih =>
      intro x hxN hx0 hcard
      by_cases hall : ∀ v : Fin 6, x v ∈ S v
      · exact ⟨x, ⟨hxN, fun v _ => hall v⟩, hx0⟩
      · push Not at hall
        rcases hall with ⟨v₀, hv₀⟩
        have hxv₀ : x v₀ ≠ 0 := fun h => hv₀ (h ▸ Submodule.zero_mem _)
        have hC : Submodule.span A {x v₀} ≠ ⊥ :=
          ne_bot_of_mem_ne_zero (Submodule.subset_span (Set.mem_singleton _)) hxv₀
        rcases exists_ne_zero_of_ne_bot (hS v₀ _ hC) with ⟨w, ⟨hwC, hwS⟩, hw0⟩
        change w ∈ Submodule.span A {x v₀} at hwC
        rw [Submodule.mem_span_singleton] at hwC
        rcases hwC with ⟨a, rfl⟩
        have haxN : a • x ∈ N := N.smul_mem a hxN
        have hax0 : a • x ≠ 0 := fun h => hw0 (congrFun h v₀)
        have hsub : (Finset.univ.filter fun v : Fin 6 => (a • x) v ∉ S v) ⊂
            (Finset.univ.filter fun v : Fin 6 => x v ∉ S v) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            exact hwS
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            intro hxv
            exact hv ((S v).smul_mem a hxv)
        have hlt := Finset.card_lt_card hsub
        exact ih (a • x) haxN hax0 (by omega)
  rcases exists_ne_zero_of_ne_bot hN with ⟨x, hxN, hx0⟩
  have hle6 : (Finset.univ.filter fun v : Fin 6 => x v ∉ S v).card ≤ 6 :=
    le_trans (Finset.card_filter_le _ _) (by decide)
  obtain ⟨y, hy, hy0⟩ := hstep 6 x hxN hx0 hle6
  exact ne_bot_of_mem_ne_zero hy hy0

/-- Terms of the minimal injective coresolution of `A`. -/
abbrev I0 : Type := Fin 6 → Inj 0
abbrev I1 : Type := (Inj 1 × Inj 2) × Inj 2 × Inj 1 × Inj 4 × Inj 3
abbrev I2 : Type := Inj 3 × Inj 4
abbrev I3 : Type := Inj 5

lemma injective_prod {M₁ M₂ : Type} [AddCommGroup M₁] [Module A M₁] [Module.Injective A M₁]
    [AddCommGroup M₂] [Module A M₂] [Module.Injective A M₂] :
    Module.Injective A (M₁ × M₂) := by
  refine ⟨fun {X Y} _ _ _ _ g hg f => ?_⟩
  obtain ⟨h₁, hh₁⟩ := Module.Injective.out g hg ((LinearMap.fst A M₁ M₂).comp f)
  obtain ⟨h₂, hh₂⟩ := Module.Injective.out g hg ((LinearMap.snd A M₁ M₂).comp f)
  exact ⟨h₁.prod h₂, fun x => Prod.ext (hh₁ x) (hh₂ x)⟩

instance : Module.Injective A I0 := injective_pi
instance : Module.Injective A I2 := injective_prod
instance : Module.Injective A I1 := by
  have _ : Module.Injective A (Inj 1 × Inj 2) := injective_prod
  have _ : Module.Injective A (Inj 4 × Inj 3) := injective_prod
  have _ : Module.Injective A (Inj 1 × Inj 4 × Inj 3) := injective_prod
  have _ : Module.Injective A (Inj 2 × Inj 1 × Inj 4 × Inj 3) := injective_prod
  exact injective_prod
instance : Module.Injective A PUnit.{1} := injective_of_subsingleton PUnit.{1}

/-- The sequence of injective modules `I 0, I 1, I 2, I 3, 0, ...`. -/
def I : ℕ → ModuleCat.{0} A
  | 0 => ModuleCat.of A I0
  | 1 => ModuleCat.of A I1
  | 2 => ModuleCat.of A I2
  | 3 => ModuleCat.of A I3
  | _ + 4 => ModuleCat.of A PUnit.{1}

/-- Augmentation `ι : A →ₗ[A] I0` embedding each column `Proj v` into `Inj 0`. -/
def ι : A →ₗ[A] I0 :=
  LinearMap.pi fun v => (projToInj0 v).comp (projProj v)

/-- Coordinate projection `I0 →ₗ[A] Inj 0`. -/
def projI0 (v : Fin 6) : I0 →ₗ[A] Inj 0 :=
  LinearMap.proj (R := A) (φ := fun _ : Fin 6 => Inj 0) v

/-- Differential `d0 : I0 →ₗ[A] I1`. -/
def d0 : I0 →ₗ[A] I1 :=
  let s0 : I0 →ₗ[A] (Inj 1 × Inj 2) :=
    ((injRestr (u := 0) (v := 1) (by decide)).comp (projI0 0)).prod
      ((injRestr (u := 0) (v := 2) (by decide)).comp (projI0 0))
  let s1 : I0 →ₗ[A] Inj 2 := (injRestr (u := 0) (v := 2) (by decide)).comp (projI0 1)
  let s2 : I0 →ₗ[A] Inj 1 := (injRestr (u := 0) (v := 1) (by decide)).comp (projI0 2)
  let s3 : I0 →ₗ[A] Inj 4 := (injRestr (u := 0) (v := 4) (by decide)).comp (projI0 3)
  let s4 : I0 →ₗ[A] Inj 3 := (injRestr (u := 0) (v := 3) (by decide)).comp (projI0 4)
  s0.prod (s1.prod (s2.prod (s3.prod s4)))

/-- Differential `d1 : I1 →ₗ[A] I2`. -/
def d1 : I1 →ₗ[A] I2 :=
  let p1 : I1 →ₗ[A] Inj 1 := (LinearMap.fst A (Inj 1) (Inj 2)).comp (LinearMap.fst A _ _)
  let p2 : I1 →ₗ[A] Inj 2 := (LinearMap.snd A (Inj 1) (Inj 2)).comp (LinearMap.fst A _ _)
  let r3 : I1 →ₗ[A] Inj 3 :=
    (injRestr (u := 1) (v := 3) (by decide)).comp p1 +
      (injRestr (u := 2) (v := 3) (by decide)).comp p2
  let r4 : I1 →ₗ[A] Inj 4 :=
    (injRestr (u := 1) (v := 4) (by decide)).comp p1 +
      (injRestr (u := 2) (v := 4) (by decide)).comp p2
  r3.prod r4

/-- Differential `d2 : I2 →ₗ[A] I3`. -/
def d2 : I2 →ₗ[A] I3 :=
  (injRestr (u := 3) (v := 5) (by decide)).comp (LinearMap.fst A (Inj 3) (Inj 4)) +
    (injRestr (u := 4) (v := 5) (by decide)).comp (LinearMap.snd A (Inj 3) (Inj 4))

/-- Differentials `d j : I j →ₗ[A] I (j + 1)`. -/
def d : ∀ j : ℕ, I j →ₗ[A] I (j + 1)
  | 0 => d0
  | 1 => d1
  | 2 => d2
  | _ + 3 => 0

lemma ι_injective : Function.Injective ι := by
  intro M N hMN
  apply regEquivPiProj.injective
  funext v
  exact projToInj0_injective v (congrFun hMN v)

lemma zmod2_add_eq_zero_iff (a b : K) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have hneg := eq_neg_of_add_eq_zero_left h
    rw [CharTwo.neg_eq] at hneg
    exact hneg
  · rintro rfl
    exact CharTwo.add_self_eq_zero a

lemma exact_ι_d0 : Function.Exact ι d0 := by
  intro f
  constructor
  · intro hf
    have h01 : injRestr (u := 0) (v := 1) (by decide) (f 0) = 0 := congrArg (fun z => z.1.1) hf
    have h02 : injRestr (u := 0) (v := 2) (by decide) (f 0) = 0 := congrArg (fun z => z.1.2) hf
    have h12 : injRestr (u := 0) (v := 2) (by decide) (f 1) = 0 := congrArg (fun z => z.2.1) hf
    have h21 : injRestr (u := 0) (v := 1) (by decide) (f 2) = 0 := congrArg (fun z => z.2.2.1) hf
    have h34 : injRestr (u := 0) (v := 4) (by decide) (f 3) = 0 := congrArg (fun z => z.2.2.2.1) hf
    have h43 : injRestr (u := 0) (v := 3) (by decide) (f 4) = 0 := congrArg (fun z => z.2.2.2.2) hf
    refine ⟨regEquivPiProj.symm (fun v => ⟨fun i => (f v).val ⟨i.1, leP_zero i.1⟩⟩), ?_⟩
    funext v
    apply CoInd.ext
    intro i
    change (if hi : leP i.1 v then
        (projProj v (regEquivPiProj.symm (fun w => ⟨fun k => (f w).val ⟨k.1, leP_zero k.1⟩⟩))).val ⟨i.1, hi⟩
      else 0) = (f v).val i
    have hrv : projProj v (regEquivPiProj.symm (fun w => ⟨fun k => (f w).val ⟨k.1, leP_zero k.1⟩⟩)) =
        ⟨fun k => (f v).val ⟨k.1, leP_zero k.1⟩⟩ :=
      congrFun (regEquivPiProj.apply_symm_apply _) v
    rw [hrv]
    by_cases hi : leP i.1 v
    · simp [hi]
    · simp only [hi, dite_false]
      symm
      rcases i with ⟨i, _⟩
      dsimp only at hi
      have hv_case : (v = 0 ∧ (leP 1 i ∨ leP 2 i)) ∨ (v = 1 ∧ leP 2 i) ∨
          (v = 2 ∧ leP 1 i) ∨ (v = 3 ∧ leP 4 i) ∨ (v = 4 ∧ leP 3 i) := by
        fin_cases v <;> fin_cases i <;> first | exact False.elim (hi (by decide)) | decide
      rcases hv_case with ⟨rfl, h1 | h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h4⟩ | ⟨rfl, h3⟩
      · exact congrArg (fun z : Inj 1 => z.val ⟨i, h1⟩) h01
      · exact congrArg (fun z : Inj 2 => z.val ⟨i, h2⟩) h02
      · exact congrArg (fun z : Inj 2 => z.val ⟨i, h2⟩) h12
      · exact congrArg (fun z : Inj 1 => z.val ⟨i, h1⟩) h21
      · exact congrArg (fun z : Inj 4 => z.val ⟨i, h4⟩) h34
      · exact congrArg (fun z : Inj 3 => z.val ⟨i, h3⟩) h43
  · rintro ⟨M, rfl⟩
    have hkill : ∀ (v w : Fin 6) (h0w : leP 0 w) (hnot : ∀ i, leP w i → ¬ leP i v),
        injRestr h0w (projToInj0 v (projProj v M)) = 0 := by
      intro v w h0w hnot
      apply CoInd.ext
      intro i
      change (if hi : leP i.1 v then (projProj v M).val ⟨i.1, hi⟩ else 0) = 0
      simp [hnot i.1 i.2]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact hkill 0 1 (by decide) fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide
    · exact hkill 0 2 (by decide) fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide
    · exact hkill 1 2 (by decide) fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide
    · exact hkill 2 1 (by decide) fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide
    · exact hkill 3 4 (by decide) fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide
    · exact hkill 4 3 (by decide) fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide

lemma exact_d0_d1 : Function.Exact d0 d1 := by
  intro y
  rcases y with ⟨⟨x1, x2⟩, y1, y2, y3, y4⟩
  constructor
  · intro hy
    have h3 : ∀ i : { i : Fin 6 // leP 3 i },
        x1.val ⟨i.1, leP_trans (by decide) i.2⟩ = x2.val ⟨i.1, leP_trans (by decide) i.2⟩ := by
      intro i
      have h := congrArg (fun z : I2 => z.1.val i) hy
      change x1.val ⟨i.1, leP_trans (by decide) i.2⟩ + x2.val ⟨i.1, leP_trans (by decide) i.2⟩ = 0 at h
      exact (zmod2_add_eq_zero_iff _ _).mp h
    have h4 : ∀ i : { i : Fin 6 // leP 4 i },
        x1.val ⟨i.1, leP_trans (by decide) i.2⟩ = x2.val ⟨i.1, leP_trans (by decide) i.2⟩ := by
      intro i
      have h := congrArg (fun z : I2 => z.2.val i) hy
      change x1.val ⟨i.1, leP_trans (by decide) i.2⟩ + x2.val ⟨i.1, leP_trans (by decide) i.2⟩ = 0 at h
      exact (zmod2_add_eq_zero_iff _ _).mp h
    obtain ⟨f1, hf1⟩ := injRestr_surjective (u := 0) (v := 2) (by decide) y1
    obtain ⟨f2, hf2⟩ := injRestr_surjective (u := 0) (v := 1) (by decide) y2
    obtain ⟨f3, hf3⟩ := injRestr_surjective (u := 0) (v := 4) (by decide) y3
    obtain ⟨f4, hf4⟩ := injRestr_surjective (u := 0) (v := 3) (by decide) y4
    let f0 : Inj 0 := ⟨fun i =>
      if h1 : leP 1 i.1 then x1.val ⟨i.1, h1⟩
      else if h2 : leP 2 i.1 then x2.val ⟨i.1, h2⟩
      else 0⟩
    let f : I0 := fun v => match v with
      | 0 => f0
      | 1 => f1
      | 2 => f2
      | 3 => f3
      | 4 => f4
      | 5 => 0
    refine ⟨f, Prod.ext (Prod.ext ?_ ?_) (Prod.ext hf1 (Prod.ext hf2 (Prod.ext hf3 hf4)))⟩
    · apply CoInd.ext; intro i
      change (if h1 : leP 1 i.1 then x1.val ⟨i.1, h1⟩
        else if h2 : leP 2 i.1 then x2.val ⟨i.1, h2⟩ else 0) = x1.val i
      simp [i.2]
    · apply CoInd.ext; intro i
      change (if h1 : leP 1 i.1 then x1.val ⟨i.1, h1⟩
        else if h2 : leP 2 i.1 then x2.val ⟨i.1, h2⟩ else 0) = x2.val i
      by_cases h1 : leP 1 i.1
      · simp only [h1, dite_true]
        rcases i with ⟨i, hi⟩
        dsimp only at h1
        fin_cases i
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact absurd h1 (by decide)
        · exact h3 ⟨3, by decide⟩
        · exact h4 ⟨4, by decide⟩
        · exact h3 ⟨5, by decide⟩
      · simp [h1, i.2]
  · rintro ⟨f, hf⟩
    have hx1 : injRestr (u := 0) (v := 1) (by decide) (f 0) = x1 := congrArg (fun z => z.1.1) hf
    have hx2 : injRestr (u := 0) (v := 2) (by decide) (f 0) = x2 := congrArg (fun z => z.1.2) hf
    subst hx1 hx2
    refine Prod.ext (CoInd.ext fun i => ?_) (CoInd.ext fun i => ?_)
    · change (f 0).val ⟨i.1, _⟩ + (f 0).val ⟨i.1, _⟩ = 0
      exact (zmod2_add_eq_zero_iff _ _).mpr rfl
    · change (f 0).val ⟨i.1, _⟩ + (f 0).val ⟨i.1, _⟩ = 0
      exact (zmod2_add_eq_zero_iff _ _).mpr rfl

lemma exact_d1_d2 : Function.Exact d1 d2 := by
  intro ⟨u3, u4⟩
  constructor
  · intro hu
    have h5 : u3.val ⟨5, by decide⟩ = u4.val ⟨5, by decide⟩ := by
      have h := congrArg (fun z : I3 => z.val ⟨5, leP_refl 5⟩) hu
      change u3.val ⟨5, by decide⟩ + u4.val ⟨5, by decide⟩ = 0 at h
      exact (zmod2_add_eq_zero_iff _ _).mp h
    let x1 : Inj 1 := ⟨fun i =>
      if h3 : leP 3 i.1 then u3.val ⟨i.1, h3⟩
      else if h4 : leP 4 i.1 then u4.val ⟨i.1, h4⟩
      else 0⟩
    refine ⟨((x1, 0), 0, 0, 0, 0), Prod.ext (CoInd.ext fun i => ?_) (CoInd.ext fun i => ?_)⟩
    · change (if h3 : leP 3 i.1 then u3.val ⟨i.1, h3⟩ else _) + 0 = u3.val i
      simp [i.2]
    · change (if h3 : leP 3 i.1 then u3.val ⟨i.1, h3⟩
        else if h4 : leP 4 i.1 then u4.val ⟨i.1, h4⟩ else 0) + 0 = u4.val i
      rw [add_zero]
      rcases i with ⟨i, hi⟩
      fin_cases i
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · simp [show ¬ leP 3 4 by decide, show leP 4 4 by decide]
      · simp [show leP 3 5 by decide, h5]
  · rintro ⟨⟨⟨x1, x2⟩, _⟩, h⟩
    have h3 : injRestr (u := 1) (v := 3) (by decide) x1 +
        injRestr (u := 2) (v := 3) (by decide) x2 = u3 := congrArg Prod.fst h
    have h4 : injRestr (u := 1) (v := 4) (by decide) x1 +
        injRestr (u := 2) (v := 4) (by decide) x2 = u4 := congrArg Prod.snd h
    subst h3 h4
    apply CoInd.ext
    intro i
    change (x1.val ⟨i.1, _⟩ + x2.val ⟨i.1, _⟩) + (x1.val ⟨i.1, _⟩ + x2.val ⟨i.1, _⟩) = 0
    exact (zmod2_add_eq_zero_iff _ _).mpr rfl

lemma d2_surjective : Function.Surjective d2 := by
  intro z
  obtain ⟨u3, hu3⟩ := injRestr_surjective (u := 3) (v := 5) (by decide) z
  refine ⟨(u3, 0), ?_⟩
  change injRestr (u := 3) (v := 5) (by decide) u3 + 0 = z
  rw [add_zero, hu3]

lemma exact_d (j : ℕ) : Function.Exact (d j) (d (j + 1)) := by
  match j with
  | 0 => exact exact_d0_d1
  | 1 => exact exact_d1_d2
  | 2 =>
    intro z
    constructor
    · intro _; exact d2_surjective z
    · intro _; rfl
  | j + 3 =>
    intro z
    constructor
    · intro _; exact ⟨0, rfl⟩
    · intro _; rfl

lemma injective_I (j : ℕ) : Module.Injective A (I j) := by
  match j with
  | 0 => exact inferInstanceAs (Module.Injective A I0)
  | 1 => exact inferInstanceAs (Module.Injective A I1)
  | 2 => exact inferInstanceAs (Module.Injective A I2)
  | 3 => exact inferInstanceAs (Module.Injective A I3)
  | j + 4 => exact inferInstanceAs (Module.Injective A PUnit.{1})

lemma isEssential_range_ι : IsEssential (LinearMap.range ι) := by
  have hpi : LinearMap.range ι = Submodule.pi Set.univ (fun v => LinearMap.range (projToInj0 v)) := by
    ext f
    constructor
    · rintro ⟨M, rfl⟩ v _
      exact ⟨projProj v M, rfl⟩
    · intro hf
      choose x hx using fun v => hf v (Set.mem_univ v)
      refine ⟨regEquivPiProj.symm x, funext fun v => ?_⟩
      change projToInj0 v (projProj v (regEquivPiProj.symm x)) = f v
      have hrv : projProj v (regEquivPiProj.symm x) = x v :=
        congrFun (regEquivPiProj.apply_symm_apply x) v
      rw [hrv, hx v]
  rw [hpi]
  apply isEssential_pi_fin6
  intro v
  apply isEssential_of_socVec
  refine ⟨⟨fun i => if i.1 = 0 then 1 else 0⟩, CoInd.ext fun i => ?_⟩
  change (if hi : leP i.1 v then (if i.1 = 0 then (1 : K) else 0) else 0) =
    if i.1 = 0 then 1 else 0
  by_cases h0 : i.1 = 0
  · simp [h0, leP_zero v]
  · simp [h0]

lemma isEssential_range_d0 : IsEssential (LinearMap.range d0) := by
  let S0 : Submodule A (Inj 1 × Inj 2) :=
    LinearMap.range
      ((injRestr (u := 0) (v := 1) (by decide)).prod (injRestr (u := 0) (v := 2) (by decide)))
  have hS0 : IsEssential S0 := by
    apply isEssential_incomp_prod (by decide) (by decide)
    · refine ⟨⟨fun i => if i.1 = 1 then 1 else 0⟩, Prod.ext (CoInd.ext fun i => ?_) (CoInd.ext fun i => ?_)⟩
      · rfl
      · change (if i.1 = 1 then (1 : K) else 0) = 0
        have hne : i.1 ≠ 1 := fun h => absurd (h ▸ i.2) (by decide)
        simp [hne]
    · refine ⟨⟨fun i => if i.1 = 2 then 1 else 0⟩, Prod.ext (CoInd.ext fun i => ?_) (CoInd.ext fun i => ?_)⟩
      · change (if i.1 = 2 then (1 : K) else 0) = 0
        have hne : i.1 ≠ 2 := fun h => absurd (h ▸ i.2) (by decide)
        simp [hne]
      · rfl
  have hrange : LinearMap.range d0 =
      S0.prod ((⊤ : Submodule A (Inj 2)).prod
        ((⊤ : Submodule A (Inj 1)).prod
          ((⊤ : Submodule A (Inj 4)).prod (⊤ : Submodule A (Inj 3))))) := by
    ext ⟨⟨x1, x2⟩, y1, y2, y3, y4⟩
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨⟨f 0, Prod.ext (congrArg (fun z => z.1.1) hf) (congrArg (fun z => z.1.2) hf)⟩,
        trivial, trivial, trivial, trivial⟩
    · rintro ⟨⟨f0, hf0⟩, _, _, _, _⟩
      obtain ⟨f1, hf1⟩ := injRestr_surjective (u := 0) (v := 2) (by decide) y1
      obtain ⟨f2, hf2⟩ := injRestr_surjective (u := 0) (v := 1) (by decide) y2
      obtain ⟨f3, hf3⟩ := injRestr_surjective (u := 0) (v := 4) (by decide) y3
      obtain ⟨f4, hf4⟩ := injRestr_surjective (u := 0) (v := 3) (by decide) y4
      let f : I0 := fun v => match v with
        | 0 => f0
        | 1 => f1
        | 2 => f2
        | 3 => f3
        | 4 => f4
        | 5 => 0
      exact ⟨f, Prod.ext hf0 (Prod.ext hf1 (Prod.ext hf2 (Prod.ext hf3 hf4)))⟩
  rw [hrange]
  exact isEssential_prod hS0
    (isEssential_prod isEssential_top
      (isEssential_prod isEssential_top
        (isEssential_prod isEssential_top isEssential_top)))

lemma isEssential_range_d1 : IsEssential (LinearMap.range d1) := by
  apply isEssential_incomp_prod (by decide) (by decide)
  · let x1 : Inj 1 := ⟨fun i => if i.1 = 3 then 1 else 0⟩
    refine ⟨((x1, 0), 0, 0, 0, 0), Prod.ext (CoInd.ext fun i => ?_) (CoInd.ext fun i => ?_)⟩
    · change (if i.1 = 3 then (1 : K) else 0) + 0 = if i.1 = 3 then 1 else 0
      rw [add_zero]
    · change (if i.1 = 3 then (1 : K) else 0) + 0 = 0
      have hne : i.1 ≠ 3 := fun h => absurd (h ▸ i.2) (by decide)
      simp [hne]
  · let x1 : Inj 1 := ⟨fun i => if i.1 = 4 then 1 else 0⟩
    refine ⟨((x1, 0), 0, 0, 0, 0), Prod.ext (CoInd.ext fun i => ?_) (CoInd.ext fun i => ?_)⟩
    · change (if i.1 = 4 then (1 : K) else 0) + 0 = 0
      have hne : i.1 ≠ 4 := fun h => absurd (h ▸ i.2) (by decide)
      simp [hne]
    · change (if i.1 = 4 then (1 : K) else 0) + 0 = if i.1 = 4 then 1 else 0
      rw [add_zero]

lemma isEssential_range_d (j : ℕ) : IsEssential (LinearMap.range (d j)) := by
  match j with
  | 0 => exact isEssential_range_d0
  | 1 => exact isEssential_range_d1
  | 2 =>
    have htop : LinearMap.range d2 = ⊤ := LinearMap.range_eq_top.mpr d2_surjective
    change IsEssential (LinearMap.range d2)
    rw [htop]
    exact isEssential_top
  | j + 3 =>
    intro N hN
    exfalso
    rcases exists_ne_zero_of_ne_bot hN with ⟨x, _, hx0⟩
    have _ : Subsingleton (I (j + 4)) := inferInstanceAs (Subsingleton PUnit.{1})
    exact hx0 (Subsingleton.elim x 0)

/-- Complete verification that `0 → A → I 0 → I 1 → I 2 → I 3 → 0` is a minimal injective coresolution. -/
theorem isMinInjCoresolution_A : IsMinInjCoresolution A I ι d :=
  ⟨ι_injective, exact_ι_d0, exact_d, injective_I, isEssential_range_ι, isEssential_range_d⟩

end MO313007


namespace MO313007

open CategoryTheory OMA.S_mo_313007

lemma projective_prod {M₁ M₂ : Type} [AddCommGroup M₁] [Module A M₁] [Module.Projective A M₁]
    [AddCommGroup M₂] [Module A M₂] [Module.Projective A M₂] :
    Module.Projective A (M₁ × M₂) := by
  refine Module.Projective.of_lifting_property fun {X Y} _ _ _ _ f g hsurj => ?_
  obtain ⟨h₁, hh₁⟩ := Module.projective_lifting_property f (g.comp (LinearMap.inl A M₁ M₂)) hsurj
  obtain ⟨h₂, hh₂⟩ := Module.projective_lifting_property f (g.comp (LinearMap.inr A M₁ M₂)) hsurj
  refine ⟨h₁.coprod h₂, LinearMap.ext fun ⟨x₁, x₂⟩ => ?_⟩
  change f (h₁ x₁ + h₂ x₂) = g (x₁, x₂)
  rw [map_add]
  have e1 : f (h₁ x₁) = g (x₁, 0) := LinearMap.congr_fun hh₁ x₁
  have e2 : f (h₂ x₂) = g (0, x₂) := LinearMap.congr_fun hh₂ x₂
  rw [e1, e2, ← map_add]
  congr 1
  exact Prod.ext (add_zero x₁) (zero_add x₂)

lemma projective_I0 : Module.Projective A I0 := by
  let incl : I0 →ₗ[A] (Fin 6 → A) :=
    LinearMap.pi fun v => (projIncl 5).comp (inj0EquivProj5.toLinearMap.comp (projI0 v))
  let proj : (Fin 6 → A) →ₗ[A] I0 :=
    LinearMap.pi fun v => inj0EquivProj5.symm.toLinearMap.comp
      ((projProj 5).comp (LinearMap.proj (R := A) (φ := fun _ : Fin 6 => A) v))
  have hcomp : proj.comp incl = LinearMap.id := LinearMap.ext fun f => funext fun v => by
    change inj0EquivProj5.symm (projProj 5 (projIncl 5 (inj0EquivProj5 (f v)))) = f v
    have hp : projProj 5 (projIncl 5 (inj0EquivProj5 (f v))) = inj0EquivProj5 (f v) :=
      LinearMap.congr_fun (projProj_comp_projIncl 5) (inj0EquivProj5 (f v))
    rw [hp]
    exact inj0EquivProj5.symm_apply_apply (f v)
  have _ : Module.Projective A (Fin 6 → A) := Module.Projective.of_basis (Pi.basisFun A (Fin 6))
  exact Module.Projective.of_split incl proj hcomp

lemma pdLE_I0 : PdLE A (I 0) 0 := by
  have _ : Module.Projective A I0 := projective_I0
  have _ : Projective (I 0) := cat_projective_of_module_projective I0
  intro Y
  exact Abelian.Ext.subsingleton_of_projective (I 0) Y 0

/-- Short exact sequence `0 → Proj 4 × Proj 3 → Inj 0 × Inj 0 → Inj 3 × Inj 4 → 0`. -/
def resF : (Proj 4 × Proj 3) →ₗ[A] (Inj 0 × Inj 0) :=
  (projToInj0 4).prodMap (projToInj0 3)

def resG : (Inj 0 × Inj 0) →ₗ[A] I2 :=
  (injRestr (u := 0) (v := 3) (by decide)).prodMap (injRestr (u := 0) (v := 4) (by decide))

lemma resF_injective : Function.Injective resF := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  exact Prod.ext
    (projToInj0_injective 4 (congrArg Prod.fst h))
    (projToInj0_injective 3 (congrArg Prod.snd h))

lemma resG_surjective : Function.Surjective resG := by
  intro ⟨u, v⟩
  obtain ⟨x, hx⟩ := injRestr_surjective (u := 0) (v := 3) (by decide) u
  obtain ⟨y, hy⟩ := injRestr_surjective (u := 0) (v := 4) (by decide) v
  exact ⟨(x, y), Prod.ext hx hy⟩

lemma exact_resF_resG : Function.Exact resF resG := by
  intro ⟨x, y⟩
  constructor
  · intro hxy
    have hx : injRestr (u := 0) (v := 3) (by decide) x = 0 := congrArg Prod.fst hxy
    have hy : injRestr (u := 0) (v := 4) (by decide) y = 0 := congrArg Prod.snd hxy
    refine ⟨(⟨fun i => x.val ⟨i.1, leP_zero i.1⟩⟩, ⟨fun i => y.val ⟨i.1, leP_zero i.1⟩⟩),
      Prod.ext (CoInd.ext fun i => ?_) (CoInd.ext fun i => ?_)⟩
    · change (if hi : leP i.1 4 then x.val ⟨i.1, leP_zero i.1⟩ else 0) = x.val i
      by_cases hi : leP i.1 4
      · simp [hi]
      · simp only [hi, dite_false]
        have h3 : leP 3 i.1 := by
          rcases i with ⟨i, _⟩; dsimp only at hi ⊢
          fin_cases i <;> first | exact False.elim (hi (by decide)) | decide
        exact (congrArg (fun z : Inj 3 => z.val ⟨i.1, h3⟩) hx).symm
    · change (if hi : leP i.1 3 then y.val ⟨i.1, leP_zero i.1⟩ else 0) = y.val i
      by_cases hi : leP i.1 3
      · simp [hi]
      · simp only [hi, dite_false]
        have h4 : leP 4 i.1 := by
          rcases i with ⟨i, _⟩; dsimp only at hi ⊢
          fin_cases i <;> first | exact False.elim (hi (by decide)) | decide
        exact (congrArg (fun z : Inj 4 => z.val ⟨i.1, h4⟩) hy).symm
  · rintro ⟨⟨a, b⟩, h⟩
    have ha : projToInj0 4 a = x := congrArg Prod.fst h
    have hb : projToInj0 3 b = y := congrArg Prod.snd h
    subst ha hb
    refine Prod.ext (CoInd.ext fun i => ?_) (CoInd.ext fun i => ?_)
    · change (if hi : leP i.1 4 then a.val ⟨i.1, hi⟩ else 0) = 0
      have hnot : ¬ leP i.1 4 := by
        rcases i with ⟨i, hi⟩; change ¬ leP i 4
        fin_cases i <;> first | exact absurd hi (by decide) | decide
      simp [hnot]
    · change (if hi : leP i.1 3 then b.val ⟨i.1, hi⟩ else 0) = 0
      have hnot : ¬ leP i.1 3 := by
        rcases i with ⟨i, hi⟩; change ¬ leP i 3
        fin_cases i <;> first | exact absurd hi (by decide) | decide
      simp [hnot]

lemma pdEqOne_I2 : PdEqOne A (I 2) := by
  have hS := moduleCat_shortExact resF resG resF_injective resG_surjective exact_resF_resG
  have _ : Module.Projective A (Proj 4 × Proj 3) := projective_prod
  have _ : Module.Projective A (Inj 0 × Inj 0) := projective_prod
  have _ : Projective (ModuleCat.of A (Proj 4 × Proj 3)) :=
    cat_projective_of_module_projective (Proj 4 × Proj 3)
  have _ : Projective (ModuleCat.of A (Inj 0 × Inj 0)) :=
    cat_projective_of_module_projective (Inj 0 × Inj 0)
  constructor
  · intro Y
    exact ext2_subsingleton_of_proj_res hS Y
  · intro h0
    have h1 : Subsingleton (Abelian.Ext.{0} (I 2) (ModuleCat.of A (Proj 4 × Proj 3)) 1) :=
      h0 (ModuleCat.of A (Proj 4 × Proj 3))
    obtain ⟨s, hs⟩ := exists_section_of_ext1_subsingleton hS h1
    let u : Inj 3 := ⟨fun i => if i.1 = 5 then 1 else 0⟩
    have hgs : resG (s.hom (u, (0 : Inj 4))) = (u, (0 : Inj 4)) := by
      have h := ConcreteCategory.congr_hom hs (u, (0 : Inj 4))
      exact h
    let w : Inj 0 := (s.hom (u, (0 : Inj 4))).1
    have hw5 : w.val ⟨5, leP_zero 5⟩ = 1 := by
      have h1 := congrArg (fun p : I2 => p.1.val ⟨5, by decide⟩) hgs
      exact h1
    have hkill : E 0 5 (leP_zero 5) • (u, (0 : Inj 4)) = 0 :=
      Prod.ext (E_smul_eq_zero_of_not_leP (leP_zero 5) (by decide) u) (smul_zero _)
    have hsw : E 0 5 (leP_zero 5) • w = 0 := by
      have h1 : s.hom (E 0 5 (leP_zero 5) • (u, (0 : Inj 4))) = 0 := by
        rw [hkill, map_zero]
      rw [map_smul] at h1
      exact congrArg Prod.fst h1
    have h01 : w.val ⟨5, leP_zero 5⟩ = 0 := by
      have h := congrArg (fun z : Inj 0 => z.val ⟨0, leP_refl 0⟩) hsw
      rw [CoInd.E_smul_v w ⟨5, leP_zero 5⟩] at h
      exact h
    rw [hw5] at h01
    exact one_ne_zero h01

end MO313007

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313007.main) := by
  intro ⟨_, h2, _⟩
  exact h2 MO313007.K MO313007.A inferInstance MO313007.finiteGlobalDim_A
    MO313007.I MO313007.ι MO313007.d MO313007.isMinInjCoresolution_A
    MO313007.pdLE_I0 2 (by decide) MO313007.pdEqOne_I2
