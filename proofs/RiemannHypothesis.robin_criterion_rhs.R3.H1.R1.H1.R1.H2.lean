import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R3_H1_R1_H1_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Herbrand ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Function Subgroup
variable {A B G : Type*} [CommGroup A] [CommGroup B] [Group G]
public abbrev MAction (G A : Type*) [Group G] [CommGroup A] :=
  G →* Monoid.End A
namespace MAction
variable (ρ : MAction G A)
public def fixed : Subgroup A where
  carrier := {x | ∀ g, ρ g x = x}
  one_mem' _ := map_one _
  mul_mem' hx hy g := by rw [map_mul, hx, hy]
  inv_mem' hx g := by rw [map_inv, hx]
lemma mem_fixed (x : A) : x ∈ ρ.fixed ↔ ∀ g, ρ g x = x := Iff.rfl
public def D (g : G) : A →* A :=
  MonoidHom.id A / (show A →* A from ρ g)
lemma D_apply (g : G) (x : A) : ρ.D g x = x / ρ g x := rfl
variable [Fintype G]
public def N : A →* A where
  toFun x := ∏ g, ρ g x
  map_one' := by simp
  map_mul' := by simp [Finset.prod_mul_distrib]
lemma N_apply (x : A) : ρ.N x = ∏ g, ρ g x := rfl
public def h0 : ℕ := ρ.N.range.relIndex ρ.fixed
public def H90 (g : G) : Prop := ρ.N.ker ≤ (ρ.D g).range
lemma range_N : ρ.N.range ≤ ρ.fixed := by
  rintro _ ⟨x, rfl⟩ g
  rw [N_apply, map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun h ↦ by simp)
lemma range_D (g : G) : (ρ.D g).range ≤ ρ.N.ker := by
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, D_apply, map_div, div_eq_one, N_apply, N_apply]
  exact (Fintype.prod_equiv (Equiv.mulRight g) _ _ (fun h ↦ by simp)).symm
lemma ker_N_eq {g : G} (h90 : ρ.H90 g) : ρ.N.ker = (ρ.D g).range :=
  le_antisymm h90 (range_D ρ g)
lemma ker_D {g : G} (hg : ∀ a, a ∈ zpowers g) : (ρ.D g).ker = ρ.fixed := by
  ext x
  rw [mem_fixed, MonoidHom.mem_ker, D_apply, div_eq_one]
  refine ⟨fun e a ↦ ?_, fun h ↦ (h g).symm⟩
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
  change ρ (g ^ n) x = x
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ, ← e] using ih
lemma h0_eq (i : B →* A) (hi : Injective i) (hf : i.range = ρ.fixed)
    (f : A →* B) (he : ∀ x, ρ.N x = i (f x)) :
    ρ.h0 = f.range.index := by
  rw [h0, ← hf, ← index_comap]
  congr 1
  ext x
  simp [he, hi.eq_iff]
private lemma cat (i : A →* B) (hi : Injective i)
    (D : A →* A) (E : B →* B) (h : ∀ x, E (i x) = i (D x)) :
    (D.ker.map i).relIndex E.ker * (D.range.map i).relIndex E.range = i.range.index := by
  have h₁ : D.ker.map i = i.range ⊓ E.ker := by
    ext x
    simp only [mem_map, mem_inf, MonoidHom.mem_range, MonoidHom.mem_ker]
    rw [← exists_and_right]
    exact exists_congr (fun a ↦ by
      by_cases e : i a = x
      · simp [← e, h, map_eq_one_iff i hi]
      · simp [e])
  have h₂ : D.range.map i = i.range.map E := by
    ext
    simp [h]
  rw [h₁, inf_relIndex_right, h₂, ← index_comap, comap_map_eq,
    ← relIndex_sup_left]
  exact relIndex_mul_index le_sup_left
variable (σ : MAction G B)
lemma transfer {g : G} (hg : ∀ a, a ∈ zpowers g)
    (ha : ρ.H90 g) (hb : σ.H90 g)
    (i : A →* B) (hi : Injective i) (hf : i.range.index ≠ 0)
    (he : ∀ a x, σ a (i x) = i (ρ a x)) :
    ρ.h0 = σ.h0 := by
  have e (x) : σ.N (i x) = i (ρ.N x) := by simp [N_apply, he]
  have h₁ := cat i hi (ρ.D g) (σ.D g) (by simp [D_apply, he])
  rw [ker_D ρ hg, ker_D σ hg, mul_comm] at h₁
  have h₂ := cat i hi _ _ e
  rw [ker_N_eq ρ ha, ker_N_eq σ hb] at h₂
  rw [← h₁, mul_ne_zero_iff] at hf
  have k := mul_left_cancel₀ hf.1 (h₁.trans h₂.symm)
  have hf' : ρ.fixed.map i ≤ σ.fixed := by
    rintro _ ⟨x,hx,rfl⟩ a
    rw [he, hx]
  have hn : ρ.N.range.map i ≤ σ.N.range := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_, e x⟩
  apply mul_right_cancel₀ hf.2
  rw [h0, h0, ← relIndex_map_map_of_injective _ _ hi,
    relIndex_mul_relIndex _ _ _ (map_mono ρ.range_N) hf', k, mul_comm,
    relIndex_mul_relIndex _ _ _ hn σ.range_N]
public def prod : MAction G (A × B) where
  toFun g := MonoidHom.prodMap (ρ g) (σ g)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' _ _ := by rw [map_mul, map_mul]; rfl
lemma N_prod (x : A × B) :
    (prod ρ σ).N x = (ρ.N x.1, σ.N x.2) := by
  rw [N_apply]
  apply Prod.ext
  · exact map_prod (MonoidHom.fst A B) _ _
  · exact map_prod (MonoidHom.snd A B) _ _
lemma H90_prod {g : G} (h : ρ.H90 g) (k : σ.H90 g) :
    (prod ρ σ).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, N_prod, Prod.ext_iff] at hx
  obtain ⟨a,ha⟩ := h hx.1
  obtain ⟨b,hb⟩ := k hx.2
  exact ⟨(a,b),Prod.ext ha hb⟩
lemma h0_prod : (prod ρ σ).h0 = ρ.h0 * σ.h0 := by
  let i := ρ.fixed.subtype.prodMap σ.fixed.subtype
  have hf : (prod ρ σ).fixed = i.range := by
    ext ⟨a,b⟩
    simp [prod, mem_fixed, i, mem_prod]
    rw [← forall_and]
    exact forall_congr' (fun _ ↦ Prod.ext_iff)
  rw [h0, hf, ← index_comap, h0, h0, relIndex, relIndex, ← index_prod]
  congr 1
  ext ⟨a,b⟩
  simp [i, N_prod]
  rfl
lemma index_pow_Z (n : ℕ) :
    (powMonoidHom (α := Multiplicative ℤ) n).range.index = n := by
  have e : (powMonoidHom (α := Multiplicative ℤ) n).range =
      (AddSubgroup.zmultiples (n : ℤ)).toSubgroup := by
    ext x
    change (∃ y : ℤ, n • y = x.toAdd) ↔ (∃ y : ℤ, y • (n : ℤ) = x.toAdd)
    simp [mul_comm]
  rw [e, AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast]
public def Z (G : Type*) [Group G] : MAction G (Multiplicative ℤ) :=
  1
lemma N_Z (x) : (Z G).N x = x ^ Fintype.card G := by
  rw [N_apply]
  change ∏ _g : G, x = _
  simp
lemma H90_Z (g : G) : (Z G).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, N_Z] at hx
  have : x = 1 := pow_left_injective (Fintype.card_pos (α := G)).ne'
    (hx.trans (one_pow _).symm)
  rw [this]
  exact one_mem _
lemma h0_Z : (Z G).h0 = Fintype.card G := by
  have hf : (Z G).fixed = ⊤ := top_unique (fun _ _ _ ↦ rfl)
  have e : (Z G).N = powMonoidHom (Fintype.card G) := MonoidHom.ext N_Z
  rw [h0, hf, relIndex_top_right, e, index_pow_Z]
open scoped Classical
public def perm (G I A : Type*) [Group G] [MulAction G I] [CommGroup A] :
    MAction G (I → A) where
  toFun g :=
    { toFun := fun x i ↦ x (g⁻¹ • i)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext; simp; rfl
  map_mul' := by intros; ext; simp [mul_smul]; rfl
variable {I J : Type*} [MulAction G I]
omit [Fintype G] in
lemma perm_apply (g : G) (x : I → A) (i : I) :
    perm G I A g x i = x (g⁻¹ • i) := rfl
lemma div_mem_D {g : G} (hg : ∀ a, a ∈ zpowers g) (x : A) (a : G) :
    x / ρ a x ∈ (ρ.D g).range := by
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
  change x / ρ (g ^ n) x ∈ _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, ← div_mul_div_cancel x (ρ (g ^ n) x)]
    exact mul_mem ih ⟨_,rfl⟩
private lemma sparse [Fintype I] {g : G} (hg : ∀ a, a ∈ zpowers g)
    (rep : I → Prop) (hr : ∀ i, ∃ a : G, rep (a • i)) (x : I → A) :
    ∃ y : I → A, (∀ i, ¬ rep i → y i = 1) ∧ x / y ∈ ((perm G I A).D g).range := by
  choose a ha using hr
  refine ⟨∏ i, perm G I A (a i) (Pi.mulSingle i (x i)), ?_, ?_⟩
  · intro j hj
    rw [Finset.prod_apply]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [perm_apply, Pi.mulSingle_eq_of_ne]
    intro e
    exact hj (by rw [inv_smul_eq_iff.mp e]; exact ha i)
  · have e : x = ∏ i : I, (Pi.mulSingle i (x i) : I → A) := by
      ext j
      simp [Finset.prod_apply, Pi.mulSingle_apply]
    nth_rw 1 [e]
    rw [← Finset.prod_div_distrib]
    exact prod_mem (fun i _ ↦ div_mem_D _ hg _ _)
lemma herbrand_perm (A : Type*) [CommGroup A] [Fintype I] [Fintype J]
    {g : G} (hg : ∀ a, a ∈ zpowers g)
    (b : I → J) (r : J → I) (hb : ∀ a : G, ∀ i, b (a • i) = b i)
    (hr : ∀ j, b (r j) = j)
    (ho : ∀ i, ∃ a : G, a • i = r (b i))
    (d : J → ℕ) (hd : ∀ j, d j = Nat.card (MulAction.stabilizer G (r j)))
    (hi : ∀ j, Injective (fun x : A ↦ x ^ d j)) :
    (perm G I A).H90 g ∧
    (perm G I A).h0 = ∏ j, (powMonoidHom (α := A) (d j)).range.index := by
  let t := perm G I A
  let f : (J → A) →* (I → A) := ⟨⟨fun x i ↦ x (b i), rfl⟩, fun _ _ ↦ rfl⟩
  have hfix {y} (hy : y ∈ t.fixed) (i) : y (r (b i)) = y i := by
    obtain ⟨a,ha⟩ := ho i
    simpa [t, perm_apply, ha] using congrFun (hy a⁻¹) i
  have hf : t.fixed = f.range := by
    apply le_antisymm
    · exact fun y hy ↦ ⟨fun j ↦ y (r j), funext (hfix hy)⟩
    · rintro _ ⟨x,rfl⟩ a
      ext i
      exact congrArg x (hb a⁻¹ i)
  have comp (y : I → A) (hy : ∀ i, r (b i) ≠ i → y i = 1) (j) :
      t.N y (r j) = y (r j) ^ d j := by
    let S := MulAction.stabilizer G (r j)
    rw [N_apply, Finset.prod_apply, hd]
    simp only [t, perm_apply]
    have e (a : G) : y (a⁻¹ • r j) = if a ∈ S then y (r j) else 1 := by
      split_ifs with h
      · rw [show a⁻¹ • r j = _ from S.inv_mem h]
      · apply hy
        rw [hb, hr]
        intro e
        exact h (inv_smul_eq_iff.mp e.symm).symm
    simp_rw [e]
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    exact (Fintype.card_subtype _).symm.trans (Nat.card_eq_fintype_card (α := S)).symm
  have rep (x : I → A) : ∃ y, x / y ∈ (t.D g).range ∧
      (∀ i, r (b i) ≠ i → y i = 1) ∧ ∀ j, t.N x (r j) = y (r j) ^ d j := by
    obtain ⟨y,hy,h⟩ := sparse hg (fun i ↦ r (b i) = i) (by
      intro i; obtain ⟨a,ha⟩ := ho i; exact ⟨a, by rw [hb, ha]⟩) x
    have e := range_D t g h
    rw [MonoidHom.mem_ker, map_div, div_eq_one] at e
    exact ⟨y,h,hy, e.symm ▸ comp y hy⟩
  constructor
  · intro x (hx : t.N x = 1)
    obtain ⟨y,h,hy,k⟩ := rep x
    have : y = 1 := by
      ext i
      by_cases e : r (b i) = i
      · specialize k (b i)
        rw [hx, e] at k
        exact hi (b i) (k.symm.trans (one_pow _).symm)
      exact hy i e
    rwa [this, div_one] at h
  · rw [h0, hf, ← index_comap, ← index_pi]
    congr 1
    ext x
    rw [mem_comap, mem_pi]
    constructor
    · rintro ⟨y,e⟩ j -
      obtain ⟨z,-,-,k⟩ := rep y
      specialize k j
      rw [e] at k
      change x (b (r j)) = _ at k
      rw [hr] at k
      exact ⟨_,k.symm⟩
    intro h
    choose z hz using fun j ↦ (show ∃ w, w ^ d j = x j from h j trivial)
    let y (i) := if r (b i) = i then z (b i) else 1
    refine ⟨y, funext (fun i ↦ ?_)⟩
    change t.N y i = x (b i)
    rw [← hfix (range_N t ⟨y,rfl⟩), comp y (fun i h ↦ if_neg h)]
    simp [y, hr, hz]
lemma regular (G A : Type*) [Group G] [Fintype G] [CommGroup A]
    {g : G} (hg : ∀ a, a ∈ zpowers g) :
    (perm G G A).H90 g ∧ (perm G G A).h0 = 1 := by
  have hd : 1 = Nat.card (MulAction.stabilizer G (1 : G)) := by
    simp
  have hi : (powMonoidHom (α := A) 1).range = ⊤ :=
    top_unique (fun x _ ↦ ⟨x,pow_one x⟩)
  simpa [hi] using herbrand_perm A hg (fun _ : G ↦ ()) (fun _ ↦ 1)
    (by intros; rfl) (by intros; rfl) (fun i ↦ ⟨i⁻¹, inv_mul_cancel i⟩)
    (fun _ ↦ 1) (fun _ ↦ hd) (by simp [Injective])
end MAction
namespace MAction
variable (K L : Type) [Field K] [Field L] [Algebra K L]
public def field : MAction Gal(L/K) Lˣ where
  toFun g := Units.map g.toAlgHom.toMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl
variable [FiniteDimensional K L] [IsGalois K L]
lemma field_fixed :
    (field K L).fixed = (Units.map (algebraMap K L).toMonoidHom).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha⟩ := (IsGalois.mem_bot_iff_fixed (F := K) x.val).mpr
      (fun g ↦ congrArg Units.val (hx g))
    have ne : a ≠ 0 := fun e ↦ x.ne_zero (by rw [← ha, e, map_zero])
    exact ⟨Units.mk0 _ ne, Units.ext ha⟩
  · rintro _ ⟨a,rfl⟩ g
    exact Units.ext (g.commutes _)
lemma field_N (x : Lˣ) :
    (field K L).N x = Units.map (algebraMap K L).toMonoidHom
      (Units.map (Algebra.norm K) x) := by
  apply Units.ext
  rw [N_apply]
  refine (map_prod (Units.coeHom L) _ _).trans ?_
  exact (Algebra.norm_eq_prod_automorphisms K x.val).symm
lemma field_h0 :
    (field K L).h0 = (Units.map (Algebra.norm K (S := L))).range.index :=
  h0_eq _ _ (Units.map_injective (algebraMap K L).injective)
    (field_fixed K L).symm _ (field_N K L)
lemma field_H90 [IsCyclic Gal(L/K)] {g : Gal(L/K)} (hg : ∀ a, a ∈ zpowers g) :
    (field K L).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, field_N,
    (map_eq_one_iff _ (Units.map_injective (algebraMap K L).injective))] at hx
  obtain ⟨y,hy⟩ := groupCohomology.exists_div_of_norm_eq_one hg
    (x := x.val) (congrArg Units.val hx)
  refine ⟨y,Units.ext ?_⟩
  rw [D_apply, Units.val_div_eq_div_val]
  exact hy
end MAction
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.CycloBasis ===
section
section
namespace IsPrimitiveRoot
open Polynomial
variable {K L : Type*} [NormedField K] [NormedField L] [IsUltrametricDist L] {ζ η : L}
variable {p n : ℕ} [hp : Fact p.Prime]
omit [IsUltrametricDist L] in
lemma norm_is_one (h : IsPrimitiveRoot ζ n) (hn : n ≠ 0) : ‖ζ‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp
  rw [← norm_pow, h.pow_eq_one, one_pow, norm_one]
lemma ultra_sub_one_le [NeZero n] (h : IsPrimitiveRoot ζ n) (hη : η ^ n = 1) :
    ‖η - 1‖ ≤ ‖ζ - 1‖ := by
  obtain ⟨i,_,rfl⟩ := h.eq_pow_of_pow_eq_one hη
  rw [← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun j _ => by rw [norm_pow, h.norm_is_one (NeZero.ne _), one_pow]))
theorem ultra_norm_sub_one_pow (h : IsPrimitiveRoot ζ (p ^ (n+1))) :
    ‖ζ - 1‖ ^ Nat.totient (p ^ (n+1)) = ‖(p : L)‖ := by
  classical
  rw [← eval_one_cyclotomic_prime_pow n, cyclotomic_eq_prod_X_sub_primitiveRoots h,
    eval_prod, norm_prod, ← h.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun η hη => ?_
  rw [eval_sub, eval_X, eval_C, norm_sub_rev 1]
  have hη' := isPrimitiveRoot_of_mem_primitiveRoots hη
  exact le_antisymm (hη'.ultra_sub_one_le h.pow_eq_one) (h.ultra_sub_one_le hη'.pow_eq_one)
end IsPrimitiveRoot
namespace OAI.NumberTheory.Transcendence.Ultrametric
open Polynomial
variable {K L : Type*} [NormedField K] [NormedField L] [IsUltrametricDist L]
variable [NormedAlgebra K L]
variable {q : ℝ} (hq : 1 < q)
  (hd : ∀ x : K, x ≠ 0 → ∃ m : ℤ, ‖x‖ = q ^ m)
include hq hd
lemma discrete_scale_le {x y : K} (h : ‖x‖ < ‖y‖) :
    ‖x‖ * q ≤ ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨a, ha⟩ := hd x hx
  obtain ⟨b, hb⟩ := hd y (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))
  rw [ha,hb] at h ⊢
  rw [← zpow_add_one₀ (zero_lt_one.trans hq).ne', zpow_le_zpow_iff_right₀ hq]
  exact (zpow_lt_zpow_iff_right₀ hq).mp h
variable {π : L} {d : ℕ} (hd₀ : 0 < d) (he : ‖π‖^d = q⁻¹)
include hd₀ he
omit hd [IsUltrametricDist L] in
private lemma size (i : ℕ) (hi : i < d) :
    0 < ‖π‖ ∧ ‖π‖ < 1 ∧ q⁻¹ < ‖π‖ ^ i := by
  have hπ₀ : 0 < ‖π‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro h
    apply (inv_pos.mpr (zero_lt_one.trans hq)).ne
    rw [← he, ← h, zero_pow hd₀.ne']
  have hπ₁ : ‖π‖ < 1 := by
    by_contra! h
    exact (inv_lt_one_of_one_lt₀ hq).not_ge (he ▸ one_le_pow₀ h)
  exact ⟨hπ₀,hπ₁,he ▸ pow_lt_pow_right_of_lt_one₀ hπ₀ hπ₁ hi⟩
omit [NormedAlgebra K L] [IsUltrametricDist L] in
private lemma apart (x y : K) (hx : x ≠ 0)
    {i j : ℕ} (hij : i < j) (hj : j < d) :
    ‖x‖ * ‖π‖^i ≠ ‖y‖ * ‖π‖^j := by
  obtain ⟨h₀,h₁,h₂⟩ := size hq hd₀ he j hj
  rcases lt_or_ge ‖x‖ ‖y‖ with h | h
  · refine ne_of_lt ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h₀.le h₁.le)).trans_lt ?_)
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h₂ ((norm_nonneg _).trans_lt h))
    rw [← div_eq_mul_inv, le_div_iff₀ (zero_lt_one.trans hq)]
    exact discrete_scale_le hq hd h
  · exact ne_of_gt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h
      (pow_lt_pow_right_of_lt_one₀ h₀ h₁ hij) (pow_nonneg h₀.le _) (norm_pos_iff.mpr hx))
lemma norm_term_le_norm_aeval (f : K[X]) (hf : f.natDegree < d) (i : ℕ) :
    ‖f.coeff i‖ * ‖π‖^i ≤ ‖aeval π f‖ := by
  rcases eq_or_ne (f.coeff i) 0 with hi | hi
  · simp [hi]
  have hii := mem_support_iff.mpr hi
  rw [aeval_def, eval₂_eq_sum, sum_def,
    IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i,hii⟩]
  · simp_rw [norm_mul, norm_algebraMap', norm_pow]
    exact Finset.le_sup' (f := fun j => ‖f.coeff j‖ * ‖π‖^j) hii
  · intro j hj k hk hjk
    simp only [norm_mul, norm_algebraMap', norm_pow]
    rcases hjk.lt_or_gt with h|h
    · exact apart hq hd hd₀ he _ _ (mem_support_iff.mp hj) h
        ((le_natDegree_of_mem_supp k hk).trans_lt hf)
    · exact (apart hq hd hd₀ he _ _ (mem_support_iff.mp hk) h
        ((le_natDegree_of_mem_supp j hj).trans_lt hf)).symm
lemma norm_coeff_lt (f : K[X]) (hf : f.natDegree < d) (i : ℕ) (hi : f.coeff i ≠ 0) :
    ‖f.coeff i‖ < ‖aeval π f‖ * q := by
  have hii := (le_natDegree_of_mem_supp i (mem_support_iff.mpr hi)).trans_lt hf
  rw [← div_lt_iff₀ (zero_lt_one.trans hq), div_eq_mul_inv]
  exact (mul_lt_mul_of_pos_left (size hq hd₀ he i hii).2.2 (norm_pos_iff.mpr hi)).trans_le
    (norm_term_le_norm_aeval hq hd hd₀ he f hf i)
end OAI.NumberTheory.Transcendence.Ultrametric
namespace IsPrimitiveRoot
open OAI.NumberTheory.Transcendence.Ultrametric Polynomial
variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
variable [IsUltrametricDist K] [IsUltrametricDist L]
private lemma exists_coeff_taylor (g : K[X]) (i : ℕ) :
    ∃ j, ‖(taylor (-1) g).coeff i‖ ≤ ‖g.coeff j‖ := by
  rw [taylor_coeff, eval_eq_sum_range]
  obtain ⟨j,_,hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le
    (Finset.range ((hasseDeriv i g).natDegree + 1))
    (fun j => (hasseDeriv i g).coeff j * (-1)^j)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, hasseDeriv_coeff, norm_mul] at hj
  exact ⟨_, hj.trans (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))⟩
variable {p n : ℕ} [hp : Fact p.Prime]
variable {ζ : L} (h : IsPrimitiveRoot ζ (p^(n+1)))
  (hpn : ‖(p : K)‖ = (p : ℝ)⁻¹)
  (hd : ∀ x : K, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ)^m)
include h hpn hd
theorem ultra_norm_coeff_lt (f : K[X]) (hf : f.natDegree < Nat.totient (p^(n+1)))
    (i : ℕ) (hi : f.coeff i ≠ 0) :
    ‖f.coeff i‖ < ‖aeval ζ f‖ * p := by
  obtain ⟨j, hj⟩ := exists_coeff_taylor (taylor 1 f) i
  simp only [taylor_taylor, neg_add_cancel, taylor_zero] at hj
  have e : ‖ζ - 1‖^Nat.totient (p^(n+1)) = (p : ℝ)⁻¹ := by
    rw [h.ultra_norm_sub_one_pow, ← map_natCast (algebraMap K L), norm_algebraMap', hpn]
  refine hj.trans_lt ?_
  have ht := norm_coeff_lt (by exact_mod_cast hp.1.one_lt) hd
    (Nat.totient_pos.mpr (pow_pos hp.1.pos _)) e (taylor 1 f) (by rwa [natDegree_taylor]) j
    (norm_pos_iff.mp ((norm_pos_iff.mpr hi).trans_le hj))
  simpa [taylor_apply, aeval_comp] using ht
theorem ultra_norm_coeff_le_one (f : K[X]) (hf : f.natDegree < Nat.totient (p^(n+1)))
    (hf' : ‖aeval ζ f‖ ≤ 1) (i : ℕ) : ‖f.coeff i‖ ≤ 1 := by
  by_contra! hgt
  have hpn' : 1 < (p : ℝ) := by exact_mod_cast hp.1.one_lt
  apply (h.ultra_norm_coeff_lt hpn hd f hf i (norm_pos_iff.mp (zero_lt_one.trans hgt))).not_ge
  rw [← norm_one (α := K)] at hf' hgt
  exact (mul_le_mul_of_nonneg_right hf' (Nat.cast_nonneg _)).trans (discrete_scale_le hpn' hd hgt)
omit [IsUltrametricDist K] [IsUltrametricDist L] hpn hd in
private theorem cyclo_zero : aeval ζ (cyclotomic (p^(n+1)) K) = 0 := by
  rw [aeval_def, ← eval_map, map_cyclotomic]
  exact h.isRoot_cyclotomic (pow_pos hp.1.pos _)
theorem ultra_minpoly : minpoly K ζ = cyclotomic (p^(n+1)) K := by
  have he := cyclo_zero (K := K) h
  have hm := cyclotomic.monic (p^(n+1)) K
  have hm' := minpoly.monic (show IsIntegral K ζ from ⟨_,hm,he⟩)
  refine (eq_of_monic_of_dvd_of_natDegree_le hm' hm (minpoly.dvd _ _ he) ?_).symm
  rw [natDegree_cyclotomic]
  by_contra! hb
  have := h.ultra_norm_coeff_lt hpn hd _ hb _ (hm'.coeff_natDegree ▸ one_ne_zero)
  simp [hm'.coeff_natDegree, minpoly.aeval] at this
  exact this.not_ge zero_le_one
open IntermediateField
theorem ultra_exists_aeval (x : L) (hx : x ∈ K⟮ζ⟯) :
    ∃ f : K[X], f.natDegree < Nat.totient (p^(n+1)) ∧ aeval ζ f = x := by
  have hi : IsIntegral K ζ := ⟨_,cyclotomic.monic .., cyclo_zero h⟩
  obtain ⟨f,hf,he⟩ := (adjoin.powerBasis hi).exists_eq_aeval ⟨x,hx⟩
  rw [adjoin.powerBasis_dim, h.ultra_minpoly hpn hd, natDegree_cyclotomic] at hf
  rw [adjoin.powerBasis_gen] at he
  have := congrArg (K⟮ζ⟯.val) he.symm
  rw [← aeval_algHom_apply] at this
  exact ⟨f,hf,this⟩
variable [FiniteDimensional K L]
theorem ultra_trace (hn : 0 < n) : Algebra.trace K L ζ = 0 := by
  have hpos := Nat.totient_pos.mpr (pow_pos hp.1.pos (n+1))
  suffices hs : (cyclotomic (p^(n+1)) K).nextCoeff = 0 by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, h.ultra_minpoly hpn hd, hs, neg_zero, mul_zero]
  rw [nextCoeff_of_natDegree_pos (by rwa [natDegree_cyclotomic]),
    natDegree_cyclotomic, cyclotomic_prime_pow_eq_geom_sum hp.1, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [← pow_mul, coeff_X_pow, if_neg]
  intro he
  have hd₁ : p^n ∣ (p^(n+1)).totient := Nat.totient_prime_pow_succ hp.1 _ ▸ dvd_mul_right _ _
  have hd₂ : p^n ∣ (p^(n+1)).totient - 1 := he.symm ▸ dvd_mul_right _ _
  have := Nat.dvd_sub hd₁ hd₂
  rw [Nat.sub_sub_self hpos, Nat.dvd_one] at this
  exact (one_lt_pow₀ hp.1.one_lt hn.ne').ne' this
theorem ultra_trace_pow (i : ℕ) (hi : ¬ p^n ∣ i) : Algebra.trace K L (ζ ^ i) = 0 := by
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp.1).mp
    (orderOf_dvd_of_pow_eq_one (show (ζ ^ i) ^ (p^(n+1)) = 1 by
      rw [pow_right_comm, h.pow_eq_one, one_pow]))
  have hk' : 1 < k := by
    by_contra! hle
    apply hi
    refine Nat.dvd_of_mul_dvd_mul_right hp.1.pos ?_
    rw [← pow_succ]
    apply h.dvd_of_pow_eq_one
    rw [pow_mul, ← orderOf_dvd_iff_pow_eq_one, hk]
    exact (pow_dvd_pow p hle).trans (by simp)
  have h' := IsPrimitiveRoot.orderOf (ζ ^ i)
  rw [hk] at h'
  cases k with
  | zero => omega
  | succ k => exact ultra_trace h' hpn hd (by omega)
end IsPrimitiveRoot
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Split ===
section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open NumberField
public def SplitsCompletely (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  p.Prime ∧ ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P →
    P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1
theorem SplitsCompletely.prime {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (h : SplitsCompletely K p) : p.Prime := h.1
end OAI.NumberTheory.Transcendence.Arith.Local
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.Summable ===
section
section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
lemma FinPlace.summable_absNorm {s : ℝ} (hs : 1 < s) :
    Summable (fun v : FinPlace K => (v.asIdeal.absNorm : ℝ) ^ (-s)) := by
  have h := (Real.summable_nat_rpow.mpr (neg_lt_neg hs)).mul_left (Module.finrank ℚ K : ℝ)
  let p (v : FinPlace K) := v.resPrime.val
  refine summable_of_sum_le (fun v => Real.rpow_nonneg (by positivity) _) fun S =>
    le_trans ?_ (h.sum_le_tsum (S.image p) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image p) (g := p)
    (fun _ hv => Finset.mem_image_of_mem _ hv)]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hq
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((p w : ℝ) ^ (-s)) ?_) ?_
  · intro v hv
    rw [← (Finset.mem_filter.mp hv).2, v.absNorm_eq]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr v.resPrime.property.pos)
      (Nat.cast_le.mpr (Nat.le_self_pow v.f_pos.ne' _)) (neg_nonpos.mpr (zero_le_one.trans hs.le))
  · rw [nsmul_eq_mul]
    have : Fact (p w).Prime := ⟨w.resPrime.property⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card (fun _ hv => mem_pPlaces.mpr (Finset.mem_filter.mp hv).2)).trans
        (card_pPlaces_le K (p w)))) (by positivity)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.RingOfIntegers ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField
public instance {K L : Type*} [Field K] [Field L] [Algebra K L] :
    SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) where
  smul_comm g a x := by
    simp only [Algebra.smul_def]
    apply RingOfIntegers.coe_injective
    change g (algebraMap K L (a : K) * (x : L)) =
      algebraMap K L (a : K) * g (x : L)
    rw [map_mul, AlgEquiv.commutes]
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Unramified ===
section
noncomputable section
open NumberField Function MulAction
open scoped Pointwise
namespace OAI.NumberTheory.Transcendence.Arith.FinPlace
open Place
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]
variable (K) (w : FinPlace L)
open Polynomial in
lemma card_le_of_pow_self {F : Type*} [CommRing F] [IsDomain F] [Finite F] {n : ℕ}
    (hn : 1 < n) (h : ∀ x : F, x ^ n = x) : Nat.card F ≤ n := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  by_contra! hc
  have hp : (X ^ n - X : Polynomial F).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X_pow, natDegree_X]
  rw [eq_zero_of_natDegree_lt_card_of_eval_eq_zero (X ^ n - X) (injective_id (α := F))
    (by simp [h]) (by rwa [hp]), natDegree_zero] at hp
  omega
local instance fintResInst : Finite (𝓞 L ⧸ w.asIdeal) := by
  have h : 0 < w.asIdeal.absNorm := by
    rw [absNorm_eq]; exact pow_pos w.resPrime.property.pos _
  exact (Nat.card_pos_iff.mp (show 0 < Nat.card (𝓞 L ⧸ w.asIdeal) from h)).2
lemma exists_isArithFrobAt : ∃ g : Gal(L/K), IsArithFrobAt (𝓞 K) g w.asIdeal := by
  let invariant := Algebra.isInvariant_of_isGalois (𝓞 K) K L (𝓞 L)
  let : Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := ⟨fun b hb =>
    invariant.1 b fun g => by
      apply RingOfIntegers.coe_injective
      exact (algebraMap_galRestrict_apply (𝓞 K) g b).trans
        (congrArg (fun z : 𝓞 L => (z : L)) (hb g))⟩
  exact IsArithFrobAt.exists_of_isInvariant ..
variable {K w} {g : Gal(L/K)}
omit [NumberField K] [IsGalois K L] in
lemma mem_stabilizer_of_isArithFrobAt (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    g ∈ stabilizer Gal(L/K) (fin w) := by
  rw [mem_stabilizer_iff, smul_fin]
  congr 1
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [asIdeal_smul]
  exact hg.mem_stabilizer
omit [IsGalois K L] in
lemma relF_le_of_isArithFrobAt (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    w.relF (algebraMap K L) ≤ orderOf g := by
  let v := w.comap (algebraMap K L)
  let q := v.asIdeal.absNorm
  have hq : 1 < q := by
    rw [show q = _ from v.absNorm_eq]
    exact one_lt_pow₀ v.resPrime.property.one_lt v.f_pos.ne'
  let f := Ideal.Quotient.mk w.asIdeal
  have key (n : ℕ) (x : 𝓞 L) : f (g ^ n • x) = f x ^ (q ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, pow_succ q, pow_mul, ← ih]
      exact hg.mk_apply _
  apply (pow_right_strictMono₀ hq).le_iff_le.mp
  rw [show q ^ w.relF (algebraMap K L) = Nat.card (𝓞 L ⧸ w.asIdeal) from
    (absNorm_relF (v := v) (w := w) rfl).symm]
  apply card_le_of_pow_self (one_lt_pow₀ hq (orderOf_pos g).ne')
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change f y ^ _ = f y
  rw [← key, pow_orderOf_eq_one, one_smul]
lemma stabilizer_of_isArithFrobAt (he : w.relE (algebraMap K L) = 1)
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    stabilizer Gal(L/K) (fin w) = Subgroup.zpowers g := by
  symm
  refine Subgroup.eq_of_le_of_card_ge (by
    rw [Subgroup.zpowers_le]
    exact mem_stabilizer_of_isArithFrobAt hg) ?_
  rw [card_stabilizer, relDeg_fin, he, one_mul, Nat.card_zpowers]
  exact relF_le_of_isArithFrobAt hg
lemma isCyclic_stabilizer (he : w.relE (algebraMap K L) = 1) :
    IsCyclic (stabilizer Gal(L/K) (fin w)) := by
  obtain ⟨g,hg⟩ := exists_isArithFrobAt K w
  rw [stabilizer_of_isArithFrobAt he hg]
  infer_instance
lemma isCyclic_localGal {v : Place K} (h : (fin w).comap (algebraMap K L) = v)
    (he : w.relE (algebraMap K L) = 1) :
    letI := mapAlgebra _ h
    IsCyclic Gal((fin w).Completion/v.Completion) := by
  let := mapAlgebra _ h
  have := isCyclic_stabilizer he
  exact isCyclic_of_surjective _ (stabilizerEquiv h).surjective
end OAI.NumberTheory.Transcendence.Arith.FinPlace
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adele.Global ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Filter Topology NumberField
open scoped RestrictedProduct Classical
variable {K : Type*} [Field K] [NumberField K]
namespace Idele
lemma ideal_single_inf (v : InfinitePlace K) (x : (Place.inf v).Completionˣ) :
    ideal (single (.inf v) x) = 1 := by
  rw [ideal_eq_one, single_mem_level]
  simp
lemma isOpen_ker_ideal :
    IsOpen ((ideal (K := K)).ker : Set (Idele K)) :=
  (ker_ideal (K := K)).symm ▸ isOpen_level ∅
lemma isLocallyConstant_ideal : IsLocallyConstant (ideal (K := K)) := by
  intro s
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hd : Tendsto (· / x) (𝓝 x) (𝓝 1) := by
    simpa using ((continuous_id'.div_const x).tendsto x)
  filter_upwards [hd (isOpen_ker_ideal.mem_nhds ideal.ker.one_mem)] with y hy
  change ideal (y / x) = 1 at hy
  rw [map_div, div_eq_one] at hy
  change ideal y ∈ s
  exact hy.symm ▸ (show ideal x ∈ s from hx)
lemma isLocallyConstant_classMap : IsLocallyConstant (classMap (K := K)) :=
  (isLocallyConstant_ideal (K := K)).comp (ClassGroup.mk K)
variable (K) {L : Type*} [Field L] [NumberField L] [Algebra K L]
lemma normMap_diag (y : Lˣ) :
    normMap (algebraMap K L) (diag y) = diag (Units.map (Algebra.norm K) y) :=
  ext (fun v => Place.prod_normMap v y)
variable [IsGalois K L]
lemma map_normMap (y : Idele L) :
    map (algebraMap K L) (normMap (algebraMap K L) y) = ∏ g : Gal(L/K), g • y := by
  apply ext
  intro w
  rw [prod_apply]
  exact Place.mapUnits_prod_normMap (K := K) ⟨w, rfl⟩ (fun z => y z.val)
end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.SpecNorm ===
section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
public structure NormBoundAt (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] : Prop where
  isOpen : IsOpen ((Idele.normMap (algebraMap K L)).range : Set (Idele K))
  mem (x : Idele K) :
    x ∈ (Idele.normMap (algebraMap K L)).range ↔
    ∀ (v : Place K) (w : Place L) (h : w.comap (algebraMap K L) = v),
      x v ∈ (Place.normMap h).range
  index [IsCyclic Gal(L/K)] :
    let k := ((Idele.diag (K := K)).range ⊔
      (Idele.normMap (algebraMap K L)).range).index
    k ≠ 0 ∧ Module.finrank K L ∣ k
  localIndex (v : Place K) (w : Place L) (h : w.comap (algebraMap K L) = v)
      [IsCyclic (MulAction.stabilizer Gal(L/K) w)] :
    (Place.normMap h).range.index = w.relDeg (algebraMap K L)
public def NormBound : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L], NormBoundAt K L
end OAI.NumberTheory.Transcendence.Arith.CFT
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Cyclo.Rat ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Idele
open NumberField
namespace CycloRat
variable (v : FinPlace ℚ)
lemma ef : v.e = 1 ∧ v.f = 1 :=
  mul_eq_one.mp (show v.deg = 1 from v.place.rat_deg)
lemma absNorm : v.asIdeal.absNorm = v.resPrime.val := by
  rw [v.absNorm_eq, (ef v).2, pow_one]
public def base : ℚˣ := Units.mk0 v.resPrime.val (Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero)
lemma normDiag : ‖(diag (base v) v.place : v.place.Completion)‖ = v.step⁻¹ := by
  rw [diag_apply_val, Place.norm_algebraMap]
  simp [base, v.abv_resPrime, FinPlace.step, (ef v).1]
lemma normDiag_ne (w : FinPlace ℚ) (hw : w ≠ v) :
    ‖(diag (base v) w.place : w.place.Completion)‖ = 1 := by
  rw [diag_apply_val, base, Units.val_mk0]
  have hle : ‖algebraMap ℚ w.place.Completion ↑↑v.resPrime‖ ≤ 1 := by
    rw [map_natCast]; exact IsUltrametricDist.norm_natCast_le_one ..
  by_contra h
  have hlt := hle.lt_of_ne h
  have hm : (v.resPrime.val : 𝓞 ℚ) ∈ w.asIdeal := by
    rw [← w.abv_lt_one_iff]
    erw [w.place.norm_algebraMap _] at hlt
    simpa using hlt
  exact hw (FinPlace.rat_resPrime_injective
    (Subtype.ext ((w.prime_mem_iff _ v.resPrime.property).mp hm)))
lemma unitized (x : v.place.Completionˣ) :
    single v.place x / diag (base v ^ v.ord x) ∈ restricted ℚ ∅ := by
  rw [map_zpow]
  rw [mem_level]
  rintro (_ | w) _
  · simp
  rw [Place.mem_subgroup_fin, RestrictedProduct.div_apply, zpow_apply, Units.val_div_eq_div_val,
    norm_div, Units.val_zpow_eq_zpow_val, norm_zpow]
  by_cases e : w = v
  · subst w
    rw [single_same, normDiag, inv_zpow, ← zpow_neg, ← v.norm_eq]
    exact div_self (norm_ne_zero_iff.mpr x.ne_zero)
  · rw [single_ne (by simpa using e), normDiag_ne v w e]
    simp
end CycloRat
lemma clears_rat_empty : Clears ℚ ∅ := by
  refine eq_top_of_uniformizers ?_ le_sup_right (.of_forall fun v =>
    ⟨_, v.ord_uniformizer, ?_⟩)
  · apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    exact Filter.mem_of_superset
      ((isOpen_level _).mem_nhds (show (1 : Idele ℚ) ∈ restricted ℚ ∅ from one_mem _))
      (SetLike.coe_subset_coe.mpr le_sup_left)
  · exact Subgroup.mem_sup.mpr ⟨_, CycloRat.unitized v v.uniformizer, _, ⟨_,rfl⟩,
      div_mul_cancel _ _⟩
lemma pm_of_diag_restricted_rat {a : ℚˣ} (ha : diag a ∈ restricted ℚ ∅) :
    a = 1 ∨ a = -1 := by
  let v : InfinitePlace ℚ := Classical.ofNonempty
  have h := Place.finprod_abv_pow_deg a.ne_zero
  simp_rw [Place.rat_deg, pow_one] at h
  rw [finprod_eq_single _ (.inf v)] at h
  · have e : (Place.inf v).abv (a : ℚ) = ‖(a : ℚ)‖ := by
      have he := v.map_ratCast (a : ℚ)
      rw [Rat.cast_id] at he
      exact he
    rw [e] at h
    change |((a : ℚ) : ℝ)| = 1 at h
    have h' : |(a : ℚ)| = 1 := by exact_mod_cast h
    exact (abs_eq (by norm_num) |>.mp h').imp Units.ext Units.ext
  · rintro (_ | w) hn
    · exact (hn (Place.rat_base_injective rfl)).elim
    have := mem_level.mp ha w.place (by simp [places])
    rw [Place.mem_subgroup_fin, diag_apply_val, Place.norm_algebraMap] at this
    exact this
end OAI.NumberTheory.Transcendence.Arith.Idele
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Cyclo.Character ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Idele
open NumberField Place.Infinity
variable (p : ℕ) [Fact p.Prime]
namespace CycloRat
private def inf : InfinitePlace ℚ := Classical.ofNonempty
private def sgn : Idele ℚ →* ℚ_[p]ˣ :=
  (Units.map (Int.castRingHom _).toMonoidHom).comp ((sign inf).comp (eval (.inf inf)))
variable {p}
private def proj (v : PPlace ℚ p) : Idele ℚ →* ℚ_[p]ˣ :=
  (Units.map v.ratEquiv.toMonoidHom).comp (eval v.place)
private lemma proj_eq (v : PPlace ℚ p) (x : Idele ℚ) :
    (proj v x : ℚ_[p]) = v.ratEquiv (x v.place) := rfl
private lemma proj_diag (v : PPlace ℚ p) (a : ℚˣ) :
    (proj v (diag a) : ℚ_[p]) = ((a : ℚ) : ℚ_[p]) :=
  v.ratEquiv_algebraMap _
variable (p)
private lemma sgn_eq (x : Idele ℚ) :
    (sgn p x : ℚ_[p]) = ((sign inf (x (.inf inf)) : ℤ) : ℚ_[p]) := rfl
private def ratio : restricted ℚ ∅ →* ℚ_[p]ˣ :=
  (sgn p / proj Classical.ofNonempty).comp (restricted ℚ ∅).subtype
private lemma ratio_diag (a : ℚˣ) (ha : diag a ∈ restricted ℚ ∅) :
    ratio p ⟨diag a, ha⟩ = 1 := by
  change sgn p (diag a) / proj _ (diag a) = 1
  rw [div_eq_one]
  rcases pm_of_diag_restricted_rat ha with rfl | rfl
  · simp
  · apply Units.ext
    have hm : diag (-1) (.inf inf) = -1 := by ext; simp
    rw [sgn_eq, hm, sign_neg_one, proj_diag]
    · simp
    · exact ⟨inf.embedding, ComplexEmbedding.isReal_iff.mpr (Subsingleton.elim _ _), inf.mk_embedding⟩
private def rat : Idele ℚ →* ℚ_[p]ˣ :=
  extend clears_rat_empty.clearsPow (ratio p) (ratio_diag p)
private lemma rat_diag (a : ℚˣ) : rat p (diag a) = 1 := extend_diag ..
private lemma continuous_rat : Continuous (rat p) := by
  refine continuous_extend _ _ _ ?_
  have hs : Continuous (sgn p) := by
    unfold sgn
    exact (Units.continuous_map continuous_of_discreteTopology).comp
      ((continuous_sign _).comp (continuous_eval _))
  have hp (v : PPlace ℚ p) : Continuous (proj v) :=
    (Units.continuous_map (f := v.ratEquiv.toMonoidHom) v.isometry_ratEquiv.continuous).comp
      (continuous_eval _)
  exact (hs.div' (hp Classical.ofNonempty)).comp continuous_subtype_val
variable {p}
private lemma via (v : PPlace ℚ p) (x : Idele ℚ) (hx : x ∈ restricted ℚ ∅) :
    rat p x = sgn p x / proj v x := by
  rw [Subsingleton.elim v Classical.ofNonempty]
  exact (extend_apply clears_rat_empty.clearsPow (ratio p) (ratio_diag p) ⟨x,hx⟩).trans (pow_one _)
variable (p)
private lemma norm_rat (x : Idele ℚ) : ‖(rat p x : ℚ_[p])‖ = 1 := by
  obtain ⟨y, hy, a, rfl⟩ := clears_rat_empty.factor x
  let v : PPlace ℚ p := Classical.ofNonempty
  rw [map_mul, rat_diag, mul_one, via v y hy, Units.val_div_eq_div_val, norm_div,
    proj_eq, sgn_eq, v.norm_ratEquiv]
  have h : ‖(y v.place : v.place.Completion)‖ = 1 :=
    (Place.mem_subgroup_fin ..).mp (mem_level.mp hy v.place (by simp [PPlace.place]))
  rw [h, div_one]
  rcases Int.units_eq_one_or (sign inf (y (.inf inf))) with h | h <;> simp [h]
private lemma rat_inf (w : InfinitePlace ℚ) (x : (Place.inf w).Completionˣ) :
    (rat p (single _ x) : ℚ_[p]) = ((sign w x : ℤ) : ℚ_[p]) := by
  have he : w = inf := Place.inf.inj (Place.rat_base_injective rfl)
  subst w
  rw [via (v := Classical.ofNonempty), Units.val_div_eq_div_val, proj_eq, sgn_eq, single_same,
    single_ne (by intro h; cases h), Units.val_one, map_one, div_one]
  exact (single_mem_level _).mpr fun _ => by simp
private lemma sgn_base (v : FinPlace ℚ) : sgn p (diag (base v)) = 1 := by
  ext
  have h : sign inf (diag (base v) (.inf inf)) = 1 := by
    rw [Place.Infinity.sign_eq_one_iff]
    intro hv
    rw [diag_apply_val, base, Units.val_mk0, map_natCast, map_natCast]
    exact_mod_cast v.resPrime.property.pos
  simp [sgn_eq, h]
variable {p}
private lemma rat_fin (v : FinPlace ℚ) (x : v.place.Completionˣ) (w : PPlace ℚ p) :
    (rat p (single _ x) : ℚ_[p]) =
      (v.asIdeal.absNorm : ℚ_[p]) ^ v.ord x / proj w (single _ x) := by
  have hs : sgn p (single _ x) = 1 := by
    apply Units.ext
    rw [sgn_eq, single_ne (by simp), map_one]
    simp
  have h := via w _ (unitized v x)
  rw [map_div, rat_diag, div_one, map_div, hs, map_div, map_zpow, map_zpow, sgn_base, one_zpow,
    div_one, one_div, inv_div] at h
  rw [h, Units.val_div_eq_div_val, map_zpow, Units.val_zpow_eq_zpow_val, proj_diag,
    base, Units.val_mk0, Rat.cast_natCast, absNorm]
end CycloRat
open CycloRat
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
private def atRat : Idele K →* ℚ_[p]ˣ :=
  (rat p).comp (normMap (algebraMap ℚ K))
private def unitVal : Idele K →* ℤ_[p] where
  toFun x := ⟨atRat p x, (norm_rat p _).le⟩
  map_one' := Subtype.ext (congrArg Units.val (map_one (atRat p (K := K))))
  map_mul' x y := Subtype.ext (congrArg Units.val (map_mul (atRat p) x y))
public def cyclo : Idele K →* ℤ_[p]ˣ := (unitVal p).toHomUnits
private lemma cyclo_eq (x : Idele K) :
    ((cyclo p x : ℤ_[p]) : ℚ_[p]) =
      rat p (normMap (algebraMap ℚ K) x) := rfl
lemma continuous_cyclo : Continuous (cyclo p (K := K)) := by
  have hv : Continuous (unitVal p (K := K)) :=
    ((Units.continuous_val.comp (continuous_rat p)).comp (continuous_normMap _)).subtype_mk _
  exact Units.continuous_iff.mpr ⟨hv,hv.comp continuous_inv⟩
lemma cyclo_eq_one_of_norm (x : Idele K) (h : normMap (algebraMap ℚ K) x ∈ diag.range) :
    cyclo p x = 1 := by
  obtain ⟨a, ha⟩ := h
  apply Units.ext; apply Subtype.ext
  rw [cyclo_eq, ← ha, rat_diag]; rfl
@[simp] lemma cyclo_diag (x : Kˣ) : cyclo p (diag x) = 1 :=
  cyclo_eq_one_of_norm p _ (by rw [normMap_diag]; exact ⟨_, rfl⟩)
lemma cyclo_normMap (f : K →+* L) (x : Idele L) :
    cyclo p (normMap f x) = cyclo p x := by
  apply Units.ext; apply Subtype.ext
  rw [cyclo_eq, cyclo_eq, ← MonoidHom.comp_apply (normMap _), ← normMap_comp,
    Subsingleton.elim (f.comp _) (algebraMap ℚ L)]
lemma cyclo_inf (v : InfinitePlace K) (x : (Place.inf v).Completionˣ) :
    (cyclo p (single _ x) : ℤ_[p]) = (sign v x : ℤ) := by
  apply Subtype.ext
  rw [cyclo_eq, normMap_single (Place.comap_inf _ _), rat_inf, sign_normMap,
    PadicInt.coe_intCast]
lemma cyclo_inf_neg_one {v : InfinitePlace K} (hv : v.IsReal) :
    cyclo p (single (.inf v) (-1)) = -1 := by
  apply Units.ext
  rw [cyclo_inf, sign_neg_one hv]
  simp
variable {p}
private lemma cyclo_fin_aux (u : PPlace ℚ p) {w : FinPlace ℚ} {v : FinPlace K}
    (h : v.place.comap (algebraMap ℚ K) = w.place) (x : v.place.Completionˣ) :
    ((cyclo p (single _ x) : ℤ_[p]) : ℚ_[p]) =
      (v.asIdeal.absNorm : ℚ_[p]) ^ v.ord x /
        u.ratEquiv (single _ (Place.normMap h x) u.place) := by
  have hw : v.comap (algebraMap ℚ K) = w := Place.fin.inj h
  rw [cyclo_eq, normMap_single h, rat_fin _ _ u, proj_eq, FinPlace.ord_normMap,
      FinPlace.absNorm_relF hw, Nat.cast_pow, zpow_mul, zpow_natCast]
lemma cyclo_away {v : FinPlace K} (hv : v.resPrime.val ≠ p) (x : v.place.Completionˣ) :
    ((cyclo p (single _ x) : ℤ_[p]) : ℚ_[p]) =
      (v.asIdeal.absNorm : ℚ_[p]) ^ v.ord x := by
  let u : PPlace ℚ p := Classical.ofNonempty
  have h : u.place ≠ (v.comap (algebraMap ℚ K)).place := by
    intro e
    have eu : u.val = _ := Place.fin.inj e
    exact hv (by simpa [eu] using u.property)
  rw [cyclo_fin_aux u (Place.comap_fin _ _), single_ne h, Units.val_one, map_one, div_one]
lemma cyclo_p (v : PPlace K p) (x : v.place.Completionˣ) :
    ((cyclo p (single _ x) : ℤ_[p]) : ℚ_[p]) =
      (v.val.asIdeal.absNorm : ℚ_[p]) ^ v.val.ord x /
        Algebra.norm ℚ_[p] (x : v.place.Completion) := by
  let u : PPlace ℚ p := Classical.ofNonempty
  erw [cyclo_fin_aux u (v := v.val) (w := u.val) (u.rat_comap v), single_same,
    PPlace.ratEquiv_normMap (u.rat_comap v)]
end OAI.NumberTheory.Transcendence.Arith.Idele
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.SUnitDirichlet ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
open NumberField Module TensorProduct Function
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {S : Set Nat.Primes}
public instance : Nonempty (places K S) :=
  (inferInstance : Nonempty (InfinitePlace K)).map fun v ↦ ⟨_, inf_mem_places v⟩
namespace SUnits
private lemma upper (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)
    [_root_.Finite (places K S)] :
    Module.Finite ℤ (Additive (SUnits K S)) ∧
    finrank ℤ (Additive (SUnits K S)) + 1 ≤ Nat.card (places K S) := by
  let J := {v : FinPlace K // v.resPrime ∈ S}
  let e : InfinitePlace K ⊕ J ≃ places K S :=
    { toFun
      | .inl v => ⟨_, inf_mem_places v⟩
      | .inr w => ⟨.fin w.1, w.2⟩
      invFun
      | ⟨.inf v, _⟩ => .inl v
      | ⟨.fin v, hv⟩ => .inr ⟨v, hv⟩
      left_inv := by rintro (_|_) <;> rfl
      right_inv := by rintro ⟨_|_,_⟩ <;> rfl }
  have : _root_.Finite (InfinitePlace K ⊕ J) := Finite.of_equiv _ e.symm
  have : _root_.Finite J := Finite.of_injective Sum.inr (Sum.inr_injective (α := InfinitePlace K))
  let d₀ (x : Additive (SUnits K S)) (w : J) :=
    (w.1.valuation K x.toMul.val.val).log
  have hd₀ (x) (w : J) : w.1.abv x.toMul.val = w.1.step ^ d₀ x w :=
    w.1.abv_eq_step (Units.ne_zero _)
  have hd₁ (x y) : d₀ (x+y) = d₀ x + d₀ y := by
    ext w
    apply (zpow_right_strictMono₀ w.1.one_lt_step).injective
    beta_reduce
    rw [Pi.add_apply, zpow_add₀ w.1.step_pos.ne', ← hd₀, ← hd₀, ← hd₀]
    exact map_mul _ _ _
  let d := (AddMonoidHom.mk' d₀ hd₁).toIntLinearMap
  have hmem (x : d.ker) : x.val.toMul.val ∈ SUnits K ∅ := by
    intro v _
    by_cases hv : v.resPrime ∈ S
    · have hd : d₀ x.val = 0 := x.property
      simpa [hd] using hd₀ x.val ⟨v,hv⟩
    exact x.val.toMul.property _ hv
  let f : d.ker →ₗ[ℤ] Additive (SUnits K ∅) :=
    (AddMonoidHom.mk' (fun x ↦ Additive.ofMul ⟨_, hmem x⟩) (by intros; rfl)).toIntLinearMap
  have hf : Injective f :=
    fun _ _ h ↦ Subtype.ext (Additive.toMul.injective
      (Subtype.ext (congrArg (fun x ↦ x.toMul.val) h)))
  let i : Additive (SUnits K ∅) ≃ₗ[ℤ] Additive (𝓞 K)ˣ :=
    AddEquiv.toIntLinearEquiv (MulEquiv.toAdditive (emptyEquiv (K := K)))
  let F := i.toLinearMap.comp f
  have hF : Injective F := i.injective.comp hf
  have : Module.Finite ℤ d.ker := Module.Finite.of_injective F hF
  have h : Module.Finite ℤ (Additive (SUnits K S)) :=
    Module.Finite.of_exact (f := d.ker.subtype) (by
      intro x; simp [Subtype.ext_iff]) d.surjective_rangeRestrict
  refine ⟨h, ?_⟩
  let := Fintype.ofFinite J
  rw [← d.ker.finrank_quotient_add_finrank, d.quotKerEquivRange.finrank_eq,
    ← Nat.card_congr e, Nat.card_sum]
  have h₁ := LinearMap.finrank_le_finrank_of_injective hF
  rw [Units.finrank_eq, Units.rank] at h₁
  have h₂ := d.range.finrank_le
  rw [finrank_fintype_fun_eq_card] at h₂
  have h₃ := Fintype.card_pos (α := InfinitePlace K)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega
public instance finite [_root_.Finite (places K S)] : Module.Finite ℤ (Additive (SUnits K S)) :=
  (upper K S).1
public def logMap : Additive (SUnits K S) →ₗ[ℤ] (places K S → ℝ) :=
  (AddMonoidHom.mk'
    (fun x w ↦ w.val.deg * Real.log (w.val.abv x.toMul.val)) (by
      intro x y
      ext w
      change _ * Real.log (w.val.abv (x.toMul.val * y.toMul.val : K)) = _ + _
      rw [map_mul, Real.log_mul (w.val.abv.pos x.toMul.val.ne_zero).ne'
        (w.val.abv.pos y.toMul.val.ne_zero).ne', mul_add])).toIntLinearMap
lemma logMap_apply (x : Additive (SUnits K S)) (w : places K S) :
    logMap x w = w.val.deg * Real.log (w.val.abv x.toMul.val) := rfl
lemma sum_logMap [Fintype (places K S)] (x : Additive (SUnits K S)) :
    ∑ w, logMap x w = 0 := by
  have h := congrArg Real.log (Place.finprod_abv_pow_deg x.toMul.val.ne_zero)
  rw [Real.log_one, Real.log_finprod (fun w ↦ pow_pos (w.abv.pos x.toMul.val.ne_zero) _)] at h
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.map
    (Function.Embedding.subtype (· ∈ places K S))), Finset.sum_map] at h
  · simpa [Real.log_pow, logMap_apply] using h
  intro w hw
  have : w ∈ places K S := by
    cases w with
    | inf => trivial
    | fin w =>
      by_contra hn
      apply hw
      simp [x.toMul.property w hn]
  exact Finset.mem_map.mpr ⟨⟨_, this⟩, Finset.mem_univ _, rfl⟩
private def down (g : K ≃+* K) (v : places K S) : places K S :=
  ⟨v.val.comap g.toRingHom, (comap_mem_places _ _).mpr v.property⟩
private lemma down_mul (g h : K ≃+* K) (v : places K S) :
    down (g*h) v = down h (down g v) :=
  Subtype.ext (Place.comap_comp _ g.toRingHom h.toRingHom)
private lemma down_one (v : places K S) : down 1 v = v :=
  Subtype.ext (Place.comap_id _)
private def unweighted (w : places K S) : Additive (SUnits K S) →+ ℝ :=
  AddMonoidHom.mk' (fun x ↦ Real.log (w.val.abv x.toMul.val)) (by
    intro x y
    change Real.log (w.val.abv (x.toMul.val * y.toMul.val : K)) = _
    rw [map_mul, Real.log_mul (w.val.abv.pos x.toMul.val.ne_zero).ne'
      (w.val.abv.pos y.toMul.val.ne_zero).ne'])
private def negRel (v w : places K S) : Prop :=
  (w.val.IsInf ∧ v.val.IsInf ∧ w ≠ v) ∨ (¬w.val.IsInf ∧ w = v)
private def zeroRel (v w : places K S) : Prop :=
  ¬w.val.IsInf ∧ w ≠ v
private def Good (v : places K S) (x : Additive (SUnits K S)) : Prop :=
  ∀ w, (negRel v w → unweighted w x < 0) ∧ (zeroRel v w → unweighted w x = 0)
private lemma existsGood (v : places K S) : ∃ x, Good v x := by
  rcases v with ⟨(v|v),hv⟩
  · obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit K v
    let x := emptyEquiv.symm u
    refine ⟨Additive.ofMul ⟨x.val, SUnits_mono (Set.empty_subset _) x.property⟩, ?_⟩
    rintro ⟨(w|w),hw⟩ <;> simp [negRel, zeroRel]
    · exact hu w
    change Real.log (w.abv x.val) = _
    rw [x.property w (Set.notMem_empty _), Real.log_one]
  · obtain ⟨a,n,h⟩ := v.exists_power_principal
    refine ⟨Additive.ofMul ⟨_, h.mem_SUnits hv⟩, ?_⟩
    rintro ⟨(w|w),hw⟩ <;> simp [negRel, zeroRel]
    constructor
    · rintro rfl
      exact Real.log_neg (w.abv.pos h.coe_ne_zero) h.abv_lt
    · intro hne
      change Real.log (w.abv a) = _
      rw [h.abv_ne hne, Real.log_one]
private def act (g : K ≃+* K) : Additive (SUnits K S) →+ Additive (SUnits K S) :=
  MonoidHom.toAdditive (map g.toRingHom)
private lemma existsFamily (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) :
    ∃ f : places K S → Additive (SUnits K S),
      (∀ v, Good v (f v)) ∧ ∀ g v, act g (f (down g v)) = f v := by
  have : _root_.Finite (K ≃+* K) :=
    Finite.of_injective (fun g ↦ g.toRingHom.toRatAlgHom)
      (fun _ _ h ↦ RingEquiv.ext (fun x ↦ DFunLike.congr_fun h x))
  let := Fintype.ofFinite (K ≃+* K)
  choose f hf using (existsGood (K := K) (S := S))
  refine ⟨fun v ↦ ∑ g : K ≃+* K, act g (f (down g v)), ?_, ?_⟩
  · intro v w
    have h₁ (g : K ≃+* K) (x : Additive (SUnits K S)) :
        unweighted w (act g x) = unweighted (down g w) x :=
      congrArg Real.log (Place.abv_comap g.toRingHom _ _).symm
    have h₂ (g : K ≃+* K) (v : places K S) : (down g v).val.IsInf ↔ v.val.IsInf := by
      simp [down]
    have h₃ (g : K ≃+* K) : Injective (down (S := S) g) :=
      LeftInverse.injective (g := down g⁻¹) (fun x ↦ by rw [← down_mul, mul_inv_cancel, down_one])
    simp only [map_sum, h₁]
    constructor
    · exact fun h ↦ Finset.sum_neg (fun g _ ↦ (hf _ _).1 (by
        simpa [negRel, h₂, (h₃ g).eq_iff] using h)) Finset.univ_nonempty
    · exact fun h ↦ Finset.sum_eq_zero (fun g _ ↦ (hf _ _).2 (by
        simpa [zeroRel, h₂, (h₃ g).eq_iff] using h))
  · intro g v
    simp only [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h ↦ ?_)
    rw [← down_mul]
    rfl
public def family (v : places K S) : SUnits K S :=
  ((existsFamily K S).choose v).toMul
lemma family_equivariant (g : K ≃+* K) {v w : places K S}
    (h : w.val.comap g.toRingHom = v.val) :
    map g.toRingHom (family v) = family w := by
  rw [← show down g w = v from Subtype.ext h]
  exact congrArg Additive.toMul ((existsFamily K S).choose_spec.2 g w)
variable [Fintype (places K S)]
lemma kernel_family (x : places K S → ℝ) (hx : ∑ v, x v = 0)
    (h : ∑ v, x v • logMap (Additive.ofMul (family v)) = 0) :
    x = 0 := by
  let A (v w : places K S) := logMap (Additive.ofMul (family v)) w
  have hneg (v w) (r : negRel v w) : A v w < 0 :=
    mul_neg_of_pos_of_neg (Nat.cast_pos.mpr w.val.deg_pos)
      (((existsFamily K S).choose_spec.1 v w).1 r)
  have hz (v w) (r : zeroRel v w) : A v w = 0 :=
    mul_eq_zero_of_right _ (((existsFamily K S).choose_spec.1 v w).2 r)
  have hr (w) : ∑ v, x v * A v w = 0 := by
    simpa [Finset.sum_apply] using congrFun h w
  have hi (v) (hv : x v ≠ 0) : v.val.IsInf := by
    by_contra hn
    specialize hr v
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _) (fun w _ hw ↦
      mul_eq_zero_of_right _ (hz w v ⟨hn, hw.symm⟩))] at hr
    exact mul_ne_zero hv (hneg v v (.inr ⟨hn, rfl⟩)).ne hr
  suffices ∀ v, x v ≤ 0 from funext (fun v ↦
    (Finset.sum_eq_zero_iff_of_nonpos (fun v _ ↦ this v)).mp hx v (Finset.mem_univ _))
  intro p
  by_contra! hp
  obtain ⟨q,hq⟩ : ∃ q, x q < 0 := by
    by_contra! hn
    exact (Finset.sum_pos' (fun i _ ↦ hn i) ⟨p,Finset.mem_univ _,hp⟩).ne' hx
  have hoff (v w) (hv : x v ≠ 0) (hw : w ≠ v) : A v w ≤ 0 := by
    by_cases hw' : w.val.IsInf
    · exact (hneg v w (.inl ⟨hw',hi v hv,hw⟩)).le
    exact (hz v w ⟨hw',hw⟩).le
  let r v := max (x v) 0
  have hr₀ (w) (hw : x w ≤ 0) (v) : r v * A v w ≤ 0 := by
    rcases le_or_gt (x v) 0 with hv | hv
    · simp [r, hv]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
      (hoff v w hv.ne' (ne_of_apply_ne x (hw.trans_lt hv).ne))
  have hr₁ (w) : ∑ v, r v * A v w ≤ 0 := by
    rcases le_or_gt (x w) 0 with hw | hw
    · exact Finset.sum_nonpos (fun v _ ↦ hr₀ w hw v)
    rw [← hr w]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rcases lt_or_ge (x v) 0 with hv | hv
    · exact mul_le_mul_of_nonpos_right (le_max_left _ _)
        (hoff v w hv.ne (ne_of_apply_ne x (hv.trans hw).ne'))
    · simp [r, hv]
  have hr₂ : ∑ v, r v * A v q < 0 :=
    Finset.sum_neg' (fun v _ ↦ hr₀ _ hq.le v) ⟨p, Finset.mem_univ _,
      mul_neg_of_pos_of_neg (hp.trans_le (le_max_left _ _))
        (hneg _ _ (.inl ⟨hi q hq.ne, hi p hp.ne', ne_of_apply_ne x (hq.trans hp).ne⟩))⟩
  apply (Finset.sum_neg' (fun w _ ↦ hr₁ w) ⟨q,Finset.mem_univ _,hr₂⟩).ne
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, A, sum_logMap]
public def augmented :
    (places K S → ℤ) →ₗ[ℤ] Additive (SUnits K S) × ℤ where
  toFun x := (∑ v, x v • Additive.ofMul (family v), ∑ v, x v)
  map_add' := by simp [add_zsmul, Finset.sum_add_distrib]
  map_smul' := by
    simp [mul_smul, Finset.mul_sum]
    intro m x
    symm
    exact Finset.smul_sum (r := m) (f := fun v ↦ x v • Additive.ofMul (family v))
lemma augmented_apply (x : places K S → ℤ) :
    augmented x = (∑ v, x v • Additive.ofMul (family v), ∑ v, x v) := rfl
lemma augmented_injective :
    Injective (augmented (K := K) (S := S)) := by
  refine (injective_iff_map_eq_zero augmented).mpr (fun x h ↦ ?_)
  rw [augmented_apply, Prod.ext_iff] at h
  have he := congrArg ⇑logMap h.1
  have e : (fun v ↦ (x v : ℝ)) = 0 := by
    apply kernel_family
    · exact_mod_cast h.2
    simpa only [map_sum, map_smul, Prod.fst_zero, map_zero, Int.cast_smul_eq_zsmul] using he
  ext v
  simpa using congrFun e v
end SUnits
lemma rank_rationalize (A : Type*) [AddCommGroup A] :
    finrank ℚ (ℚ ⊗[ℤ] A) = finrank ℤ A := by
  rw [finrank, IsLocalization.rank_eq _ (nonZeroDivisors ℤ) le_rfl]
  have h := IsLocalization.tensorProduct_isLocalizedModule (M := A) (nonZeroDivisors ℤ) ℚ
  exact @IsLocalizedModule.finrank_eq ℤ A (ℚ ⊗[ℤ] A) _ _ _ _ _ _ _ h le_rfl
lemma rank_int_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] [Module.Finite ℤ B] :
    finrank ℤ (A × B) = finrank ℤ A + finrank ℤ B := by
  rw [← rank_rationalize, (prodRight ℤ ℚ ℚ A B).finrank_eq,
    finrank_prod, rank_rationalize, rank_rationalize]
lemma finite_quotient_of_rank {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (B : Submodule ℤ A) (h : finrank ℤ B = finrank ℤ A) :
    _root_.Finite (A ⧸ B) := by
  have : Module.Finite ℤ (A ⧸ B) := Module.Finite.of_surjective B.mkQ B.mkQ_surjective
  apply finite_of_fg_torsion
  apply finrank_eq_zero_iff_isTorsion.mp
  apply Nat.add_right_cancel
  exact B.finrank_quotient_add_finrank.trans (h.symm.trans (Nat.zero_add _).symm)
namespace SUnits
lemma rank (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)
    [_root_.Finite (places K S)] :
    finrank ℤ (Additive (SUnits K S)) + 1 = Nat.card (places K S) := by
  let := Fintype.ofFinite (places K S)
  apply (upper K S).2.antisymm
  have := LinearMap.finrank_le_finrank_of_injective
    (augmented_injective (K := K) (S := S))
  rwa [rank_int_prod, finrank_self, finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card] at this
variable [Fintype (places K S)]
lemma augmented_cokernel_finite :
    _root_.Finite ((Additive (SUnits K S) × ℤ) ⧸ (augmented (K := K) (S := S)).range) := by
  apply finite_quotient_of_rank
  rw [LinearMap.finrank_range_of_inj (augmented_injective (K := K) (S := S)),
    finrank_fintype_fun_eq_card, rank_int_prod, finrank_self, rank, Nat.card_eq_fintype_card]
public def zeroSum (ι R : Type*) [Fintype ι] [CommRing R] : Submodule R (ι → R) :=
  LinearMap.ker (⟨⟨fun x ↦ ∑ i, x i, by simp [Finset.sum_add_distrib]⟩,
    by simp [Finset.mul_sum]⟩ : (ι → R) →ₗ[R] R)
lemma finrank_zeroSum (ι R : Type*) [Fintype ι] [Field R] [Nonempty ι] :
    finrank R (zeroSum ι R) + 1 = Nat.card ι := by
  unfold zeroSum
  generalize hf : (LinearMap.mk _ _ : (ι → R) →ₗ[R] R) = f
  have hs : Surjective f := by
    intro x
    refine ⟨Pi.single (Classical.ofNonempty : ι) x, ?_⟩
    rw [← hf]; simp [Pi.single_apply]
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, add_comm,
    finrank_fintype_fun_eq_card] at h
  rwa [Nat.card_eq_fintype_card]
private def send : zeroSum (places K S) ℚ →ₗ[ℚ] ℚ ⊗[ℤ] Additive (SUnits K S) where
  toFun x := ∑ v, x.val v ⊗ₜ Additive.ofMul (family v)
  map_add' := by simp [add_tmul, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum, smul_tmul']
private lemma send_bijective : Bijective (send (K := K) (S := S)) := by
  have hi : Injective (send (K := K) (S := S)) := by
    refine (injective_iff_map_eq_zero send).mpr (fun x hx ↦ Subtype.ext ?_)
    have h : (fun v ↦ (x.val v : ℝ)) = 0 := by
      apply kernel_family
      · exact_mod_cast show ∑ v, x.val v = 0 from x.property
      · simpa only [send, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
          LinearMap.liftBaseChange_tmul, map_zero, Rat.cast_smul_eq_qsmul] using
          congrArg ⇑((logMap (K := K) (S := S)).liftBaseChange ℚ) hx
    ext v
    simpa using congrFun h v
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  apply Nat.add_right_cancel (m := 1)
  rw [finrank_zeroSum, rank_rationalize, rank]
public def familyEquiv :
    zeroSum (places K S) ℚ ≃ₗ[ℚ] ℚ ⊗[ℤ] Additive (SUnits K S) :=
  LinearEquiv.ofBijective send send_bijective
lemma familyEquiv_apply (x : zeroSum (places K S) ℚ) :
    familyEquiv x = ∑ v, x.val v ⊗ₜ Additive.ofMul (family v) := by rfl
lemma span_logMap :
    Submodule.span ℝ (Set.range (logMap (K := K) (S := S))) = zeroSum (places K S) ℝ := by
  let V := zeroSum (places K S) ℝ
  have hi (u : Additive (SUnits K S)) : logMap u ∈ V := sum_logMap u
  refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hi)) ?_
  let f : Module.End ℝ V :=
    { toFun := fun x ↦ ⟨∑ v, x.val v • logMap (Additive.ofMul (family v)),
        V.sum_mem (fun _ _ ↦ V.smul_mem _ (hi _))⟩
      map_add' := by intros; apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; apply Subtype.ext; simp [mul_smul, Finset.smul_sum] }
  have hs : Surjective f :=
    LinearMap.injective_iff_surjective.mp ((injective_iff_map_eq_zero f).mpr (fun x hx ↦
      Subtype.ext (kernel_family _ x.property (congrArg Subtype.val hx))))
  intro x hx
  obtain ⟨y,hy⟩ := hs ⟨x,hx⟩
  rw [← show (f y).val = x from congrArg Subtype.val hy]
  exact Submodule.sum_mem _ (fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))
end SUnits
end
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.CharPowers ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open scoped Classical
namespace Char
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
lemma ker_le_pow (χ : Char G) (i : ℕ) : χ.ker ≤ (χ ^ i).ker := by
  intro x hx
  rw [mem_ker, pow_apply, χ.mem_ker.mp hx, one_pow]
lemma exists_pow_of_ker_le {χ ψ : Char G} (hf : χ.ker.FiniteIndex) (h : χ.ker ≤ ψ.ker) :
    ∃ i < orderOf χ, χ ^ i = ψ := by
  let H := G ⧸ χ.ker
  let a : H →* qbar := QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl
  let b : H →* qbar := QuotientGroup.lift χ.ker ψ.toMonoidHom h
  have inj : Function.Injective a := by
    refine (injective_iff_map_eq_one a).mpr fun x => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective χ.ker x
    exact fun h => (QuotientGroup.eq_one_iff g).mpr h
  have := χ.isCyclic_quotient hf
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have ho := orderOf_eq_card_of_forall_mem_zpowers hg
  have hroot := IsPrimitiveRoot.orderOf (a g)
  rw [orderOf_injective a inj, ho] at hroot
  obtain ⟨i, hi, he⟩ := hroot.eq_pow_of_pow_eq_one (ξ := b g)
    (by rw [← map_pow, pow_card_eq_one', map_one])
  rw [χ.orderOf_eq hf]
  refine ⟨i, hi, ext fun x => ?_⟩
  rw [pow_apply]
  change a (x : H) ^ i = b (x : H)
  obtain ⟨m, heq⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  rw [← heq, map_zpow, map_zpow, ← he, ← zpow_natCast, ← zpow_natCast _ i, ← zpow_mul, ← zpow_mul, mul_comm]
lemma ker_pow_eq_of_coprime (χ : Char G) {i : ℕ} (hi : i.Coprime (orderOf χ)) :
    (χ ^ i).ker = χ.ker := by
  refine le_antisymm (fun x hx => ?_) (χ.ker_le_pow i)
  rw [mem_ker, pow_apply] at hx
  rw [mem_ker, ← orderOf_eq_one_iff, ← Nat.dvd_one, ← hi.gcd_eq_one]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) (orderOf_map_dvd (eval x) χ)
variable [CompactSpace G]
lemma ker_le_iff_pow (χ ψ : Char G) : χ.ker ≤ ψ.ker ↔ ∃ i : ℕ, χ ^ i = ψ :=
  ⟨fun h =>
      let ⟨i, _, hi⟩ := exists_pow_of_ker_le χ.finiteIndex_ker h
      ⟨i, hi⟩,
    by rintro ⟨i, rfl⟩; exact χ.ker_le_pow i⟩
lemma ker_pow_eq_iff (χ : Char G) (i : ℕ) :
    (χ ^ i).ker = χ.ker ↔ i.Coprime (orderOf χ) := by
  refine ⟨fun h => ?_, χ.ker_pow_eq_of_coprime⟩
  have he : orderOf (χ ^ i) = orderOf χ := by
    rw [orderOf_eq _ (χ ^ i).finiteIndex_ker, orderOf_eq _ χ.finiteIndex_ker, h]
  rw [IsOfFinOrder.orderOf_pow χ _ (orderOf_pos_iff.mp χ.orderOf_pos), Nat.div_eq_self] at he
  exact Nat.coprime_comm.mp (he.resolve_left χ.orderOf_pos.ne')
lemma ker_eq_iff_pow (χ ψ : Char G) :
    χ.ker = ψ.ker ↔ ∃ i : ℕ, i.Coprime (orderOf χ) ∧ χ ^ i = ψ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (ker_le_iff_pow ..).mp h.le
    exact ⟨i, (χ.ker_pow_eq_iff i).mp h.symm, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact (χ.ker_pow_eq_of_coprime hi).symm
public def powers (χ : Char G) : Finset (Char G) :=
  (Finset.range (orderOf χ)).image (χ ^ ·)
lemma mem_powers {χ ψ : Char G} : ψ ∈ χ.powers ↔ χ.ker ≤ ψ.ker := by
  simp only [powers, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, _, he⟩ => (ker_le_iff_pow ..).mpr ⟨i, he⟩,
    exists_pow_of_ker_le χ.finiteIndex_ker⟩
omit [CompactSpace G] in
lemma card_powers (χ : Char G) : χ.powers.card = orderOf χ := by
  rw [powers, Finset.card_image_of_injOn, Finset.card_range]
  simpa using pow_injOn_Iio_orderOf (x := χ)
public def faithfulPowers (χ : Char G) : Finset (Char G) :=
  χ.powers.filter (fun ψ => ψ.ker = χ.ker)
lemma mem_faithfulPowers {χ ψ : Char G} :
    ψ ∈ χ.faithfulPowers ↔ ψ.ker = χ.ker := by
  rw [faithfulPowers, Finset.mem_filter, mem_powers]
  exact and_iff_right_of_imp fun h => h.ge
public def oddPowers (χ : Char G) : Finset (Char G) :=
  (χ ^ 2).powers.image (· * χ)
omit [CompactSpace G] in
lemma card_oddPowers (χ : Char G) : χ.oddPowers.card = orderOf (χ ^ 2) := by
  rw [oddPowers, Finset.card_image_of_injOn, card_powers]
  exact fun _ _ _ _ => mul_right_cancel
lemma mem_oddPowers_div {χ ψ : Char G} :
    ψ ∈ χ.oddPowers ↔ (χ ^ 2).ker ≤ (ψ / χ).ker := by
  simp only [oddPowers, Finset.mem_image, mem_powers, ← eq_div_iff_mul_eq']
  exact exists_eq_right
lemma mem_oddPowers {χ ψ : Char G} :
    ψ ∈ χ.oddPowers ↔ ∃ i : ℕ, Odd i ∧ χ ^ i = ψ := by
  rw [mem_oddPowers_div, ker_le_iff_pow]
  simp_rw [eq_div_iff_mul_eq', ← pow_mul, ← pow_succ]
  exact ⟨fun ⟨i, he⟩ => ⟨_, ⟨i, rfl⟩, he⟩, by rintro ⟨_, ⟨i, rfl⟩, he⟩; exact ⟨i, he⟩⟩
lemma oddPowers_subset {χ ψ : Char G} (h : ψ ∈ χ.oddPowers) :
    ψ.oddPowers ⊆ χ.oddPowers := by
  obtain ⟨i, hi, rfl⟩ := mem_oddPowers.mp h
  intro η hη
  obtain ⟨j, hj, rfl⟩ := mem_oddPowers.mp hη
  exact mem_oddPowers.mpr ⟨i * j, hi.mul hj, pow_mul ..⟩
lemma faithfulPowers_subset (χ : Char G) : χ.faithfulPowers ⊆ χ.oddPowers := by
  intro ψ hψ
  rw [mem_faithfulPowers] at hψ
  rw [mem_oddPowers_div]
  intro g hg
  rw [mem_ker, div_apply, div_eq_one_iff_eq (χ.ne_zero _)]
  rw [mem_ker, pow_apply] at hg
  have he : ψ g ^ 2 = 1 := by
    rw [← map_pow, ← mem_ker, hψ, mem_ker, map_pow, hg]
  have h : ψ g = 1 ↔ χ g = 1 := by rw [← mem_ker, ← mem_ker, hψ]
  by_cases hg' : χ g = 1
  · rw [h.mpr hg', hg']
  rw [(sq_eq_one_iff.mp hg).resolve_left hg', (sq_eq_one_iff.mp he).resolve_left (h.not.mpr hg')]
lemma mem_faithfulPowers_self (χ : Char G) : χ ∈ χ.faithfulPowers :=
  mem_faithfulPowers.mpr rfl
lemma mem_oddPowers_self (χ : Char G) : χ ∈ χ.oddPowers :=
  χ.faithfulPowers_subset χ.mem_faithfulPowers_self
end Char
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Dual ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter Topology NumberField
section Algebraic
variable {A B : Type*} [CommGroup A] [Finite A] [Group B]
lemma exists_hom_of_surjective {G G' M : Type*} [Group G] [Group G'] [Group M]
    (f : G →* G') (hs : Function.Surjective f) (g : G →* M) (h : f.ker ≤ g.ker) :
    ∃ g' : G' →* M, ∀ x, g' (f x) = g x := by
  let g' := f.liftOfSurjective hs ⟨g,h⟩
  have he : g'.comp f = g := congrArg Subtype.val
    ((f.liftOfSurjective hs).symm_apply_apply ⟨g,h⟩)
  exact ⟨g', DFunLike.congr_fun he⟩
lemma extends_char (f : B →* A) (g : B →* qbar) (h : f.ker ≤ g.ker) :
    ∃ g' : A →* qbar, ∀ x, g' (f x) = g x := by
  obtain ⟨e,he⟩ := exists_hom_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    g.toHomUnits (by
      rw [MonoidHom.ker_rangeRestrict]
      exact fun _ hx => MonoidHom.mem_ker.mpr (Units.ext (h hx)))
  obtain ⟨e',he'⟩ := MonoidHom.domRestrict_surjective qbar f.range e
  refine ⟨(Units.coeHom _).comp e', fun x => ?_⟩
  have : e' (f x) = g.toHomUnits x :=
    (DFunLike.congr_fun he' (f.rangeRestrict x)).trans (he x)
  exact congrArg Units.val this
lemma exists_char_eq (a : A) {z : qbar} (hz : z ^ orderOf a = 1) :
    ∃ χ : A →* qbar, χ a = z := by
  have hz0 : z ≠ 0 := by intro he; rw [he, zero_pow (orderOf_pos a).ne'] at hz; simp at hz
  let u := Units.mk0 z hz0
  have hu : u ^ orderOf a = 1 := Units.ext (by simpa [u] using hz)
  obtain ⟨χ,hχ⟩ := extends_char (zpowersHom _ a) ((Units.coeHom _).comp (zpowersHom _ u)) (by
    intro i hi
    obtain ⟨j,hj⟩ := orderOf_dvd_iff_zpow_eq_one.mpr (show a ^ i.toAdd = 1 from hi)
    have : u ^ i.toAdd = 1 := by rw [hj, zpow_mul, zpow_natCast, hu, one_zpow]
    exact congrArg Units.val this)
  exact ⟨χ, by simpa [u] using hχ (.ofAdd 1)⟩
end Algebraic
namespace Char
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
public def ann (U : Subgroup G) : Subgroup (Char G) where
  carrier := {χ | U ≤ χ.ker}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    rintro χ ψ (h : U ≤ χ.ker) (k : U ≤ ψ.ker) g hg
    rw [mem_ker, mul_apply, mem_ker _ |>.mp (h hg), mem_ker _ |>.mp (k hg), mul_one]
  inv_mem' := by
    rintro χ (h : U ≤ χ.ker) g hg
    rw [mem_ker, inv_apply, mem_ker _ |>.mp (h hg), inv_one]
lemma mem_ann {U : Subgroup G} {χ : Char G} : χ ∈ ann U ↔ U ≤ χ.ker := Iff.rfl
variable {U : Subgroup G} [U.Normal]
public def dualIncl (h : IsOpen (U : Set G)) (ψ : G ⧸ U →* (↥qbar)ˣ) : ann U :=
  let φ := (Units.coeHom _).comp (ψ.comp (QuotientGroup.mk' U))
  have hle : U ≤ φ.ker := fun g hg => by
    change ((ψ g : (↥qbar)ˣ) : qbar) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hg, map_one, Units.val_one]
  ⟨⟨φ, Subgroup.isOpen_mono hle h⟩, hle⟩
public def dualEquiv (h : IsOpen (U : Set G)) : (G ⧸ U →* (↥qbar)ˣ) ≃* ann U where
  toFun := dualIncl h
  map_mul' _ _ := Subtype.ext (Char.ext fun _ => rfl)
  invFun χ := QuotientGroup.lift U χ.val.toUnits
    (by rw [ker_toUnits]; exact χ.prop)
  left_inv ψ := MonoidHom.ext fun g => by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ g
    exact Units.ext rfl
  right_inv _ := Subtype.ext (Char.ext fun _ => rfl)
variable [IsMulCommutative (G ⧸ U)] [U.FiniteIndex]
open scoped IsMulCommutative
lemma card_ann (h : IsOpen (U : Set G)) : Nat.card (ann U) = U.index := by
  rw [← Nat.card_congr (dualEquiv h).toEquiv]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G ⧸ U) qbar
lemma separates (h : IsOpen (U : Set G)) {g : G} (hg : g ∉ U) :
    ∃ χ : Char G, U ≤ χ.ker ∧ χ g ≠ 1 := by
  have hg' : (g : G ⧸ U) ≠ 1 := mt (QuotientGroup.eq_one_iff _).mp hg
  obtain ⟨ψ,hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ qbar hg'
  exact ⟨(dualIncl h ψ).val, (dualIncl h ψ).prop, fun he => hψ (Units.ext he)⟩
end Char
namespace Char
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
lemma pow_of_ker_le {χ ψ : Char G} (h : χ.ker.FiniteIndex) (hle : χ.ker ≤ ψ.ker) :
    ∃ n : ℕ, χ ^ n = ψ := by
  have hc : IsCyclic (G ⧸ χ.ker) := χ.isCyclic_quotient h
  let A := ann χ.ker
  let a : A := ⟨χ,mem_ann.mpr le_rfl⟩
  have ha : orderOf a = Nat.card A := by
    rw [← orderOf_injective A.subtype A.subtype_injective]
    exact (χ.orderOf_eq h).trans (card_ann χ.isOpen_ker).symm
  have hpos : 0 < Nat.card A := by rw [card_ann χ.isOpen_ker]; exact Nat.pos_of_ne_zero h.index_ne_zero
  have : Finite A := (Nat.card_pos_iff.mp hpos).2
  have hall : Subgroup.zpowers a = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, ha])
  have hb : (⟨ψ,hle⟩ : A) ∈ Subgroup.zpowers a := hall.ge (Subgroup.mem_top _)
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr hb
  exact ⟨n, congrArg Subtype.val hn⟩
end Char
namespace Char
variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
variable {U : Subgroup A} [U.FiniteIndex]
lemma card_ann' (h : IsOpen (U : Set A)) : Nat.card (ann U) = U.index := by
  have : IsMulCommutative (A ⧸ U) := IsMulCommutative.of_comm mul_comm
  exact card_ann h
lemma separates' (h : IsOpen (U : Set A)) {x : A} (hx : x ∉ U) :
    ∃ χ : Char A, U ≤ χ.ker ∧ χ x ≠ 1 := by
  have : IsMulCommutative (A ⧸ U) := IsMulCommutative.of_comm mul_comm
  exact separates h hx
end Char
namespace Hecke
variable {K : Type*} [Field K] [NumberField K]
public def ann (U : Subgroup (Idele K)) : Subgroup (Hecke K) :=
  (Char.ann U).comap toCharHom
lemma mem_ann {U : Subgroup (Idele K)} {ψ : Hecke K} :
    ψ ∈ ann U ↔ U ≤ ψ.ker := Iff.rfl
variable {U : Subgroup (Idele K)}
public def annEquiv (hd : Idele.diag.range ≤ U) : ann U ≃* Char.ann U where
  toFun ψ := ⟨ψ.val.toChar, ψ.prop⟩
  invFun χ := ⟨⟨χ.val, fun x => (Char.mem_ann.mp χ.prop) (hd ⟨x,rfl⟩)⟩, χ.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
variable [U.FiniteIndex]
lemma card_ann (h : IsOpen (U : Set (Idele K))) (hd : Idele.diag.range ≤ U) :
    Nat.card (ann U) = U.index :=
  (Nat.card_congr (annEquiv hd).toEquiv).trans (Char.card_ann' h)
lemma separates (h : IsOpen (U : Set (Idele K))) (hd : Idele.diag.range ≤ U)
    {x : Idele K} (hne : x ∉ U) :
    ∃ ψ : Hecke K, U ≤ ψ.ker ∧ ψ x ≠ 1 := by
  obtain ⟨χ,hχ,hx⟩ := Char.separates' h hne
  exact ⟨((annEquiv hd).symm ⟨χ,hχ⟩).val, hχ, hx⟩
end Hecke
namespace Char
variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
variable [CompactSpace A] [TotallyDisconnectedSpace A]
lemma mem_of_chars {S : Subgroup A} (hS : IsClosed (S : Set A))
    {x : A} (hx : ∀ χ : Char A, S ≤ χ.ker → χ x = 1) :
    x ∈ S := by
  have he : S = sInf {N : Subgroup A | IsOpen (N : Set A) ∧ S ≤ N} :=
    ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨S,hS⟩
  rw [he, Subgroup.mem_sInf]
  rintro U ⟨hU,hle⟩
  by_contra hn
  have := QuotientGroup.discreteTopology_iff.mpr hU
  have : Finite (A ⧸ U) := finite_of_compact_of_discrete
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨χ,hχ,hx'⟩ := separates' hU hn
  exact hx' (hx χ (hle.trans hχ))
lemma eq_of_chars {x y : A} (h : ∀ χ : Char A, χ x = χ y) : x = y := by
  rw [← div_eq_one, ← Subgroup.mem_bot]
  apply mem_of_chars
  · exact isClosed_singleton
  · intro χ _
    rw [map_div, h, div_self (χ.ne_zero _)]
end Char
section Simultaneous
variable {A G : Type*} [CommGroup A] [Group G]
lemma simultaneous_finite [Finite A] (e : G →* A →* (↥qbar)ˣ)
    (y : A →* (↥qbar)ˣ) (hy : ∀ a, (∀ x, e x a = 1) → y a = 1) : y ∈ e.range := by
  have : Finite (A →* (↥qbar)ˣ) := by
    apply (Nat.card_pos_iff.mp _).2
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    exact Nat.card_pos
  have : HasEnoughRootsOfUnity (↥qbar) (Monoid.exponent (A →* (↥qbar)ˣ)) := by
    rw [Monoid.exponent_eq_of_mulEquiv (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A qbar).some]
    infer_instance
  rw [← CommGroup.forall_monoidHom_apply_eq_one_iff qbar]
  intro φ hφ
  rw [← CommGroup.apply_monoidHomMonoidHomEquiv]
  exact hy _ fun x => by rw [CommGroup.apply_monoidHomMonoidHomEquiv]; exact hφ _ ⟨x,rfl⟩
variable [TopologicalSpace G] [IsTopologicalGroup G]
lemma simultaneous (hA : ∀ a : A, 0 < orderOf a) (e : A →* Char G)
    (hk : ∃ s : Set G, IsCompact s ∧ ∀ x, ∃ x' ∈ s, ∀ a, e a x' = e a x)
    (y : A →* qbar) (hy : ∀ a, (∀ x, e a x = 1) → y a = 1) :
    ∃ x, ∀ a, e a x = y a := by
  obtain ⟨s,hs,hk⟩ := hk
  suffices (s ∩ ⋂ a, {x | e a x = y a}).Nonempty by
    obtain ⟨x,-,hx⟩ := this
    exact ⟨x, Set.mem_iInter.mp hx⟩
  apply hs.inter_iInter_nonempty _ fun a => isClosed_eq (e a).continuous continuous_const
  intro i
  let T := Subgroup.closure (i : Set A)
  have : Finite T := CommGroup.finite_of_fg_isMulTorsion _ (fun t => orderOf_pos_iff.mp (by
    rw [← orderOf_injective T.subtype T.subtype_injective]
    exact hA _))
  let φ : G →* T →* (↥qbar)ˣ :=
    MonoidHom.flip
      { toFun := fun a => (e a).toUnits
        map_one' := MonoidHom.ext fun _ => Units.ext (by simp)
        map_mul' := fun a b => MonoidHom.ext fun _ => Units.ext (by simp) }
  obtain ⟨x,hx⟩ := simultaneous_finite φ (y.toHomUnits.domRestrict T)
    (fun a ha => Units.ext (hy a (fun x => congrArg Units.val (ha x))))
  obtain ⟨z,hz,hzx⟩ := hk x
  refine ⟨z, hz, Set.mem_iInter₂.mpr (fun a ha => ?_)⟩
  let t : T := ⟨a, Subgroup.subset_closure ha⟩
  have ht := congrArg Units.val (DFunLike.congr_fun hx t)
  exact (hzx a).trans ht
end Simultaneous
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.HeckeNorm ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
open Filter NumberField Place
variable {K L M : Type*} [Field K] [Field L] [Field M]
  [NumberField K] [NumberField L] [NumberField M] (i : K →+* L)
section Norm
variable (ψ : Hecke K)
public def baseChange : Hecke L where
  toChar := ψ.toChar.comp _ (Idele.continuous_normMap i)
  principal x := by
    let := i.toAlgebra
    change ψ (Idele.normMap (algebraMap K L) (Idele.diag x)) = 1
    rw [Idele.normMap_diag, apply_diag]
@[simp] lemma baseChange_apply (x) :
    ψ.baseChange i x = ψ (Idele.normMap i x) := rfl
public def baseChangeHom : Hecke K →* Hecke L where
  toFun := baseChange i
  map_one' := ext fun _ => rfl
  map_mul' _ _ := ext fun _ => rfl
lemma baseChange_id : ψ.baseChange (RingHom.id K) = ψ := by apply ext; intro x; simp
lemma baseChange_comp (j : L →+* M) :
    ψ.baseChange (j.comp i) = (ψ.baseChange i).baseChange j := by
  apply ext; intro x; simp [Idele.normMap_comp]
lemma baseChange_eq_one :
    ψ.baseChange i = 1 ↔ (Idele.normMap i).range ≤ ψ.ker := by
  constructor
  · rintro h _ ⟨x,rfl⟩; exact DFunLike.congr_fun h x
  · intro h; exact ext fun x => h ⟨x,rfl⟩
variable {i}
lemma component_baseChange {v : Place K} {w : Place L} (h : w.comap i = v) (x) :
    (ψ.baseChange i).component w x = ψ.component v (normMap h x) := by
  rw [component_apply, component_apply, baseChange_apply, Idele.normMap_single h]
lemma parity_baseChange {v : InfinitePlace K} {w : InfinitePlace L}
    (h : (Place.inf w).comap i = .inf v) (hw : w.IsReal) :
    (ψ.baseChange i).parity w = ψ.parity v := by
  rw [parity, component_baseChange ψ h, component_inf, Infinity.sign_normMap, Infinity.sign_neg_one hw]
  simp
variable {ψ} {v : FinPlace K} {w : FinPlace L}
lemma Unramified.baseChange (h : ψ.Unramified v) (he : w.comap i = v) :
    (ψ.baseChange i).Unramified w := by
  subst v
  apply unramified_iff.mpr
  intro x hx
  rw [component_baseChange ψ (comap_fin i w)]
  exact unramified_iff.mp h _ (by rw [FinPlace.ord_normMap, hx, mul_zero])
lemma Unramified.euler_baseChange (h : ψ.Unramified v) (he : w.comap i = v) :
    (ψ.baseChange i).euler w = ψ.euler v ^ w.relF i := by
  rw [(h.baseChange he).euler_eq]
  subst v
  rw [component_baseChange ψ (comap_fin i w), h.component_eq, FinPlace.ord_normMap]
  simp
end Norm
section Restrict
variable (ψ : Hecke L)
public def restrictTo : Hecke K where
  toChar := ψ.toChar.comp _ (Idele.continuous_map i)
  principal := by simp
@[simp] lemma restrictTo_apply (x) :
    ψ.restrictTo i x = ψ (Idele.map i x) := rfl
lemma component_restrictTo (v : Place K) (x) :
    (ψ.restrictTo i).component v x =
    ∏ w : Above i v, ψ.component w.val (mapUnits w.property x) := by
  rw [component_apply, restrictTo_apply, Idele.map_single, map_prod]
  rfl
lemma restrictTo_equiv (e : K ≃+* L) :
    ψ.restrictTo e.toRingHom = ψ.baseChange e.symm.toRingHom := by
  apply ext; intro x; rw [restrictTo_apply, baseChange_apply, Idele.map_equiv]
lemma component_restrictTo_fin (v : FinPlace K) (x) :
    (ψ.restrictTo i).component (fin v) x =
    ∏ w : FinPlace.Above i v, ψ.component (fin w.val)
      (mapUnits ((comap_fin i w.val).trans (congrArg fin w.property)) x) := by
  rw [component_restrictTo, ← (FinPlace.aboveEquiv i v).prod_comp]
  rfl
variable {ψ} {v : FinPlace K}
lemma unramified_restrictTo (h : ∀ w : FinPlace.Above i v, ψ.Unramified w.val) :
    (ψ.restrictTo i).Unramified v := by
  apply unramified_iff.mpr
  intro x hx
  rw [component_restrictTo_fin]
  exact Finset.prod_eq_one fun w _ =>
    unramified_iff.mp (h w) _ (by rw [FinPlace.ord_mapUnits, hx, mul_zero])
lemma euler_restrictTo (h : ∀ w : FinPlace.Above i v, ψ.Unramified w.val) :
    (ψ.restrictTo i).euler v = ∏ w : FinPlace.Above i v, ψ.euler w.val ^ w.val.relE i := by
  rw [(unramified_restrictTo i h).euler_eq, component_restrictTo_fin]
  apply Finset.prod_congr rfl
  intro w _
  rw [(h w).component_eq, FinPlace.ord_mapUnits]
  simp
end Restrict
lemma restrictTo_baseChange (L : Type*) [Field L] [NumberField L] [Algebra K L] (ψ : Hecke K) :
    (ψ.baseChange (algebraMap K L)).restrictTo (algebraMap K L) = ψ ^ Module.finrank K L := by
  apply ext; intro x; simp [Idele.normMap_map]
end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Adic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Filter IsLocalRing
open scoped Topology
section Adic
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {I : Ideal (integers K)} {x : integers K}
theorem coe_span_eq_closedBall (x : integers K) :
    (Ideal.span {x} : Set (integers K)) = Metric.closedBall 0 ‖x‖ := by
  ext y
  rw [SetLike.mem_coe, mem_span_iff_norm_le, Metric.mem_closedBall, dist_zero_right]
theorem isOpen_ideal (hI : I ≠ ⊥) : IsOpen (I : Set (integers K)) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine I.toAddSubgroup.isOpen_of_mem_nhds
    (mem_of_superset (Metric.closedBall_mem_nhds 0 (norm_pos_iff.mpr hx0)) ?_)
  rw [← coe_span_eq_closedBall]
  exact (Ideal.span_singleton_le_iff_mem ..).mpr hx
theorem isClosed_ideal (I : Ideal (integers K)) : IsClosed (I : Set (integers K)) := by
  obtain rfl | h := eq_or_ne I ⊥
  · exact isClosed_singleton
  · exact I.toAddSubgroup.isClosed_of_isOpen (isOpen_ideal h)
theorem isAdic_of_le_span (hI : I ≠ ⊥) (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdic I := by
  refine isAdic_iff.mpr ⟨fun n => isOpen_ideal (pow_ne_zero n hI), fun s hs => ?_⟩
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hx
  refine ⟨n, Set.Subset.trans (Ideal.pow_right_mono h n) ?_⟩
  rw [Ideal.span_singleton_pow, coe_span_eq_closedBall, norm_pow]
  exact (Metric.closedBall_subset_closedBall hn.le).trans hs
theorem isAdic_span (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    IsAdic (Ideal.span {x}) :=
  isAdic_of_le_span (by simpa using hx0) hx le_rfl
theorem isAdic_maximalIdeal [IsDiscreteValuationRing (integers K)] :
    IsAdic (maximalIdeal (integers K)) := by
  obtain ⟨x, hx⟩ := (inferInstance : (maximalIdeal (integers K)).IsPrincipal).principal
  exact isAdic_of_le_span (IsDiscreteValuationRing.not_a_field _)
    (mem_maximalIdeal_iff_norm.mp ((Ideal.span_singleton_le_iff_mem ..).mp hx.ge)) hx.le
variable [CompleteSpace K]
theorem isAdicComplete_of_le_span (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdicComplete I (integers K) := by
  obtain rfl | hI := eq_or_ne I ⊥
  · infer_instance
  · exact (isAdic_of_le_span hI hx h).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
theorem isAdicComplete_span (hx : ‖x‖ < 1) :
    IsAdicComplete (Ideal.span {x}) (integers K) :=
  isAdicComplete_of_le_span hx le_rfl
public instance [IsDiscreteValuationRing (integers K)] :
    IsAdicComplete (maximalIdeal (integers K)) (integers K) :=
  isAdic_maximalIdeal.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
theorem henselianRing (hI : I ≠ ⊤) : HenselianRing (integers K) I := by
  have him := le_maximalIdeal hI
  have hj : I ≤ Ideal.jacobson ⊥ := him.trans (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  refine ⟨hj, fun f hf a ha hu => ?_⟩
  have : IsAdicComplete (Ideal.span {f.eval a}) (integers K) :=
    isAdicComplete_span (mem_maximalIdeal_iff_norm.mp (him ha))
  have hl := isLocalHom_of_le_jacobson_bot I hj
  obtain ⟨x, hx, hx'⟩ := HenselianRing.is_henselian f hf a
    (Ideal.mem_span_singleton_self _) ((IsUnit.of_map (Ideal.Quotient.mk I) _ hu).map _)
  exact ⟨x, hx, ((Ideal.span_singleton_le_iff_mem ..).mpr ha) hx'⟩
public instance : HenselianLocalRing (integers K) where
  is_henselian f hf a ha hu :=
    have := henselianRing (I := maximalIdeal (integers K)) (maximalIdeal.isMaximal _).ne_top
    HenselianRing.is_henselian f hf a ha (hu.map _)
end Adic
variable (p : ℕ) [Fact p.Prime]
section Padic
variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
theorem isAdic_p :
    IsAdic (Ideal.span {(p : integers K)}) :=
  have hp := (Fact.out : p.Prime).pos
  isAdic_span (norm_ne_zero_iff.mp (by rw [norm_p_integers]; positivity))
    (norm_p_integers_lt_one p K)
public instance : IsHausdorff (Ideal.span {(p : integers K)}) (integers K) :=
  (isAdic_p p K).isHausdorff_iff.mpr inferInstance
public instance : IsHausdorff (maximalIdeal ℤ_[p]) (integers K) := by
  rw [← IsHausdorff.map_algebraMap_iff (S := integers K),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  infer_instance
variable [CompleteSpace K]
public instance : IsAdicComplete (Ideal.span {(p : integers K)}) (integers K) :=
  isAdicComplete_span (norm_p_integers_lt_one p K)
public instance : IsAdicComplete (maximalIdeal ℤ_[p]) (integers K) := by
  rw [← IsAdicComplete.map_algebraMap_iff (S := integers K),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  infer_instance
public instance : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) (integers K) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance
end Padic
section Integral
variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
open Polynomial
theorem isIntegral_iff_norm_le {x : L} (hx : IsAlgebraic K x) :
    IsIntegral (integers K) x ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => valuation_integers.mem_of_integral (h.tower_top), fun h => ?_⟩
  have hm := minpoly.monic hx.isIntegral
  rw [norm_eq_spectralNorm hx, spectralNorm, spectralValue_le_one_iff hm] at h
  have hl : minpoly K x ∈ lifts (algebraMap (integers K) K) := by
    rw [lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨_, h i⟩, rfl⟩
  obtain ⟨f, hf, -, hfm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  exact ⟨f, hfm, by rw [← aeval_def, ← aeval_map_algebraMap K, hf, minpoly.aeval]⟩
public instance [Algebra.IsAlgebraic K L] :
    IsIntegralClosure (integers L) (integers K) L where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_iff_norm_le (Algebra.IsAlgebraic.isAlgebraic x)]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩
scoped instance [Algebra.IsAlgebraic K L] :
    Algebra.IsIntegral (integers K) (integers L) :=
  IsIntegralClosure.isIntegral_algebra _ L
scoped instance [IsNoetherianRing (integers K)] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] :
    Module.Finite (integers K) (integers L) :=
  IsIntegralClosure.finite _ K L _
end Integral
section Padic
variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
scoped instance [Algebra.IsAlgebraic ℚ_[p] K] :
    Algebra.IsIntegral ℤ_[p] (integers K) :=
  (inferInstance : Algebra.IsIntegral (integers ℚ_[p]) (integers K))
scoped instance [FiniteDimensional ℚ_[p] K] :
    Module.Finite ℤ_[p] (integers K) :=
  (inferInstance : Module.Finite (integers ℚ_[p]) (integers K))
variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
theorem isIntegral_zp_iff {x : K} (hx : IsAlgebraic ℚ_[p] x) :
    IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  rw [← isIntegral_iff_norm_le hx]
  unfold IsIntegral
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] K]
  rfl
public instance [Algebra.IsAlgebraic ℚ_[p] K] :
    IsIntegralClosure (integers K) ℤ_[p] K where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_zp_iff _ _ (Algebra.IsAlgebraic.isAlgebraic x)]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩
end Padic
section Orthogonal
variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
  {ι : Type*} {x : ι → integers L}
  (hx : LinearIndependent (res K) (fun i => residue _ (x i)))
include hx
theorem le_norm_sum_of_res (s : Finset ι) (a : ι → K) (i : ι) (hi : i ∈ s) :
    ‖a i‖ ≤ ‖∑ j ∈ s, a j • (x j : L)‖ := by
  classical
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => ‖a j‖) ⟨i, hi⟩
  apply (hmax i hi).trans
  by_contra! h
  have hpos := (norm_nonneg _).trans_lt h
  let b (j : ι) : integers K :=
    if h : j ∈ s then ⟨(a k)⁻¹ * a j, by
      rw [mem_integers, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
      exact hmax _ h⟩ else 0
  have hb j (hj : j ∈ s) : (b j : K) = (a k)⁻¹ * a j := by simp [b, hj]
  have hz : residue _ (∑ j ∈ s, b j • x j) = 0 := by
    have eq : algebraMap (integers L) L (∑ j ∈ s, b j • x j) =
        (a k)⁻¹ • (∑ j ∈ s, a j • (x j : L)) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_smul, ← hb j hj]; rfl
    apply residue_eq_zero_iff_norm.mpr
    change ‖algebraMap (integers L) L _‖ < 1
    rwa [eq, norm_smul, norm_inv, inv_mul_lt_iff₀ hpos, mul_one]
  have hz' : (∑ j ∈ s, residue _ (b j) • residue _ (x j)) = 0 := by
    simp only [Algebra.smul_def, ResidueField.algebraMap_residue, ← map_mul, ← map_sum]
    simpa only [Algebra.smul_def] using hz
  have hb1 : b k = 1 := Subtype.ext <| (hb k hk).trans <| inv_mul_cancel₀ (norm_pos_iff.mp hpos)
  have := linearIndependent_iff'.mp hx s (fun j => residue _ (b j)) hz' k hk
  rw [hb1, map_one] at this
  exact one_ne_zero this
theorem linearIndependent_of_res :
    LinearIndependent K (fun i => (x i : L)) := by
  refine linearIndependent_iff'.mpr fun s a h i hi => ?_
  have := le_norm_sum_of_res hx s a i hi
  simpa [h] using this
variable [FiniteDimensional K L]
theorem exists_sum_int_of_res [Fintype ι] (he : Fintype.card ι = Module.finrank K L)
    (y : integers L) :
    ∃ c : ι → integers K, ∑ i, c i • x i = y ∧ ∀ i, ‖c i‖ ≤ ‖y‖ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (he.symm ▸ Module.finrank_pos)
  obtain ⟨a, ha⟩ : ∃ a : ι → K, ∑ i, a i • (x i : L) = (y : L) := by
    rw [← Submodule.mem_span_range_iff_exists_fun,
      (linearIndependent_of_res hx).span_eq_top_of_card_eq_finrank he]
    trivial
  have hn i : ‖a i‖ ≤ ‖y‖ :=
    (le_norm_sum_of_res hx _ a i (Finset.mem_univ i)).trans (by rw [ha]; exact le_rfl)
  refine ⟨fun i => ⟨a i, (hn i).trans (norm_le_one y)⟩, ?_, hn⟩
  apply Subtype.ext
  change algebraMap (integers L) L _ = _
  rw [map_sum]
  exact ha
omit hx
variable (K L)
omit [FiniteDimensional K L] in
private theorem exists_lifted_basis :
    ∃ x : Module.Free.ChooseBasisIndex (res K) (res L) → integers L,
      LinearIndependent (res K) (fun i => residue _ (x i)) := by
  choose x hx using fun i => residue_surjective (Module.Free.chooseBasis (res K) (res L) i)
  exact ⟨x, by simpa only [hx] using (Module.Free.chooseBasis (res K) (res L)).linearIndependent⟩
scoped instance : FiniteDimensional (res K) (res L) := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  have := (linearIndependent_of_res hx).finite
  exact Module.Finite.of_basis (Module.Free.chooseBasis (res K) (res L))
theorem finrank_res_le : Module.finrank (res K) (res L) ≤ Module.finrank K L := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))]
  exact (linearIndependent_of_res hx).fintype_card_le_finrank
theorem map_maximalIdeal_of_finrank_res_eq
    (he : Module.finrank (res K) (res L) = Module.finrank K L) :
    (maximalIdeal (integers K)).map (algebraMap (integers K) (integers L)) =
      maximalIdeal (integers L) := by
  apply le_antisymm
  · exact map_maximalIdeal_le _
  · obtain ⟨x, hx⟩ := exists_lifted_basis K L
    rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))] at he
    intro y hy
    obtain ⟨c, hc, hn⟩ := exists_sum_int_of_res hx he y
    rw [← hc]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem_maximalIdeal_iff_norm.mpr
      ((hn i).trans_lt (mem_maximalIdeal_iff_norm.mp hy))))
end Orthogonal
section Residue
variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]
open IntermediateField
scoped instance (priority := 100) [NormedAlgebra K L] [Algebra.IsAlgebraic K L] :
    Algebra.IsAlgebraic (res K) (res L) := by
  constructor
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  let E := adjoin K {(x : L)}
  have : FiniteDimensional K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (x : L)).isIntegral
  let y : integers E := ⟨⟨x, mem_adjoin_simple_self K (x : L)⟩, x.prop⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := res K) (residue _ y)).algHom
    (IsScalarTower.toAlgHom _ _ (res L))
open Polynomial
theorem splits_of_monic [IsAlgClosed K] {f : Polynomial (integers K)} (hf : f.Monic) :
    f.Splits := by
  let σ := algebraMap (integers K) K
  refine Splits.of_splits_map_of_injective (i := σ) Subtype.val_injective
    (IsAlgClosed.splits _) (fun x hx => ?_)
  have hx' : IsIntegral (integers K) x :=
    ⟨f, hf, (eval_map _ _).symm.trans ((mem_roots (hf.map σ).ne_zero).mp hx)⟩
  exact ⟨⟨x, valuation_integers.mem_of_integral hx'⟩, rfl⟩
public instance [IsAlgClosed K] : IsAlgClosed (res K) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hi => ?_
  have hs : f.Splits := by
    obtain ⟨g, rfl, -, hg⟩ := lifts_and_natDegree_eq_and_monic
      (map_surjective _ residue_surjective f) hf
    exact (splits_of_monic hg).map _
  exact hs.exists_eval_eq_zero hi.degree_pos.ne'
theorem exists_lift_of_monic [IsAlgClosed K] {f : Polynomial (integers K)}
    (hf : f.Monic) (x : integers K) (hx : f.eval x ∈ maximalIdeal _) :
    ∃ y, f.eval y = 0 ∧ y - x ∈ maximalIdeal _ := by
  have hr : residue _ x ∈ (f.map (residue _)).roots := by
    rwa [mem_roots (hf.map _).ne_zero, Polynomial.IsRoot, eval_map_apply,
      IsLocalRing.residue_eq_zero_iff]
  rw [(splits_of_monic hf).roots_map_of_ne_zero (hf.map _).ne_zero,
    Multiset.mem_map] at hr
  obtain ⟨y, hy, e⟩ := hr
  exact ⟨y, (mem_roots hf.ne_zero).mp hy,
    (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, e, sub_self])⟩
public instance (priority := 100) [IsAlgClosed K] : HenselianLocalRing (integers K) where
  is_henselian _ hf x hx _ := exists_lift_of_monic hf x hx
lemma approximation {f : K →+* L} (hf : Isometry f) (hd : DenseRange f)
    (x : integers L) {ε : ℝ} (hε : 0 < ε) : ∃ y, ‖x - mapInt f hf y‖ < ε := by
  obtain ⟨y, hy⟩ := hd.exists_dist_lt (x : L) (lt_min hε zero_lt_one)
  have hy' : y ∈ integers K := by
    rw [mem_integers, ← hf.norm_map_of_map_zero (map_zero f)]
    rw [← dist_zero_left]
    apply (IsUltrametricDist.dist_triangle_max _ (x : L) _).trans
    rw [dist_zero_left]
    exact max_le x.prop (lt_min_iff.mp hy).2.le
  exact ⟨⟨y, hy'⟩, (by rw [← dist_eq_norm]; exact (lt_min_iff.mp hy).1)⟩
lemma denseRange_mapInt {f : K →+* L} (hf : Isometry f) (hd : DenseRange f) :
    DenseRange (mapInt f hf) := by
  simpa only [Metric.denseRange_iff, dist_eq_norm] using approximation hf hd
lemma surjective_mapRes {f : K →+* L} (hf : Isometry f) (hd : DenseRange f) :
    Function.Surjective (mapRes f hf) := by
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  obtain ⟨y, hy⟩ := approximation hf hd x zero_lt_one
  exact ⟨residue _ y, (residue_eq_iff_norm.mpr hy).symm⟩
variable [NormedAlgebra K L]
lemma surjective_algebraMap_res (hd : DenseRange (algebraMap K L)) :
    Function.Surjective (algebraMap (res K) (res L)) := by
  rw [← mapRes_algebraMap]
  exact surjective_mapRes _ hd
lemma denseRange_algebraMap_int (hd : DenseRange (algebraMap K L)) :
    DenseRange (algebraMap (integers K) (integers L)) :=
  denseRange_mapInt (algebraMap_isometry K L) hd
omit [IsUltrametricDist K] in
lemma exists_norm_eq (hd : DenseRange (algebraMap K L)) (x : L) :
    ∃ y : K, ‖y‖ = ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (norm_pos_iff.mpr hx)
  exact ⟨y, by
    rw [← dist_zero_left x] at hy ⊢
    rw [← norm_algebraMap' L, ← dist_zero_left,
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hy.ne', max_eq_left hy.le]⟩
end Residue
section Discrete
open IsDiscreteValuationRing
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
theorem dvr_of_maximalIdeal {π : integers K}
    (hπ : π ≠ 0) (hm : maximalIdeal (integers K) = Ideal.span {π}) :
    IsDiscreteValuationRing (integers K) := by
  refine ofHasUnitMulPowIrreducibleFactorization
    ⟨π, irreducible_of_span_eq_maximalIdeal _ hπ hm, fun {x} hx => ?_⟩
  have hlt : ‖π‖ < 1 := mem_maximalIdeal_iff_norm.mp (hm.symm ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) hlt
  have hf : FiniteMultiplicity π x := by
    refine ⟨n, fun h => ?_⟩
    have hd := dvd_trans (pow_dvd_pow π (Nat.le_succ n)) h
    rw [dvd_iff_norm_le, norm_pow] at hd
    exact hn.not_ge hd
  obtain ⟨c, hc, hnd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit c := by
    rwa [← notMem_maximalIdeal, hm, Ideal.mem_span_singleton]
  exact ⟨_, hu.unit, hc.symm⟩
theorem exists_norm_zpow [IsDiscreteValuationRing (integers K)] {π : integers K}
    (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hπ hx
  refine ⟨n, ?_⟩
  change ‖(↑(u : integers K) : K) * (π : K) ^ n‖ = _
  rw [norm_mul, norm_coe_unit, one_mul, norm_zpow]
  rfl
end Discrete
public def UnramNorm (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n
section UnramNorm
variable {p} {K L : Type*} [NormedField K] [NormedField L]
omit [Fact p.Prime] in
theorem UnramNorm.of_extension [NormedAlgebra K L] (h : UnramNorm p L) :
    UnramNorm p K := by
  intro x hx
  rw [← norm_algebraMap' L]
  exact h _ ((map_ne_zero _).mpr hx)
omit [Fact p.Prime] in
theorem UnramNorm.of_dense [NormedAlgebra K L] [IsUltrametricDist L]
    (h : UnramNorm p K) (hd : DenseRange (algebraMap K L)) :
    UnramNorm p L := by
  intro x hx
  obtain ⟨y, hy⟩ := exists_norm_eq hd x
  rw [← hy]
  exact h y (norm_ne_zero_iff.mp (hy.trans_ne (norm_ne_zero_iff.mpr hx)))
variable [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable (p K) in
theorem p_int_ne_zero : (p : integers K) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_p_integers]
  have := (Fact.out : p.Prime).pos
  positivity
theorem unramNorm_iff_maximalIdeal :
    UnramNorm p K ↔ maximalIdeal (integers K) = Ideal.span {(p : integers K)} := by
  constructor
  · intro h
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem ..).mpr (p_mem_maximalIdeal p K))
    intro x hx
    rw [mem_span_iff_norm_le, norm_p_integers]
    by_cases hx' : (x : K) = 0
    · change ‖(x : K)‖ ≤ _
      rw [hx', norm_zero]
      positivity
    obtain ⟨n, hn : ‖x‖ = _⟩ := h x hx'
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [mem_maximalIdeal_iff_norm, hn, ← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp] at hx
    rw [hn, ← zpow_neg_one, zpow_le_zpow_iff_right₀ hp]
    omega
  · intro hm x hx
    have := dvr_of_maximalIdeal (p_int_ne_zero p K) hm
    obtain ⟨n, hn⟩ := exists_norm_zpow
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ..).mpr hm) hx
    exact ⟨-n, by rw [hn, norm_p_integers, zpow_neg, inv_zpow]⟩
theorem UnramNorm.maximalIdeal_eq (h : UnramNorm p K) :
    maximalIdeal (integers K) = Ideal.span {(p : integers K)} :=
  unramNorm_iff_maximalIdeal.mp h
theorem UnramNorm.dvr (h : UnramNorm p K) :
    IsDiscreteValuationRing (integers K) :=
  dvr_of_maximalIdeal (p_int_ne_zero p K) h.maximalIdeal_eq
variable (p) in
theorem unramNorm_qp : UnramNorm p ℚ_[p] :=
  unramNorm_iff_maximalIdeal.mpr (PadicInt.maximalIdeal_eq_span_p ..)
theorem unramNorm_of_finrank_res [FiniteDimensional ℚ_[p] K]
    (he : Module.finrank (res ℚ_[p]) (res K) = Module.finrank ℚ_[p] K) :
    UnramNorm p K := by
  rw [unramNorm_iff_maximalIdeal, ← map_maximalIdeal_of_finrank_res_eq _ _ he,
    (unramNorm_qp p).maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast]
end UnramNorm
section Hensel
variable {R : Type*} [CommRing R] [IsLocalRing R]
open Polynomial
lemma eq_of_simple {f : R[X]} {x y : R} (hx : f.eval x = 0) (hy : f.eval y = 0)
    (he : residue _ x = residue _ y) (hu : IsUnit (f.derivative.eval x)) : x = y :=
  eq_of_eval_eq_zero_of_not_isUnit_sub hx hy
    ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, he, sub_self])) hu
lemma root_of_unity_ext {n : ℕ} (hn : IsUnit (n : R)) {x y : R}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (he : residue _ x = residue _ y) : x = y := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  exact eq_of_simple (f := X ^ n - 1) (by simp [hx]) (by simp [hy]) he (by
    simpa [derivative_X_pow] using hn.mul (hu.pow (n - 1)))
end Hensel
section Lift
variable {R : Type*} [CommRing R] [HenselianLocalRing R]
open Polynomial
lemma exists_simple_lift {f : R[X]} (hf : f.Monic) (x : ResidueField R)
    (hx : aeval x f = 0) (hu : aeval x f.derivative ≠ 0) :
    ∃ y : R, f.eval y = 0 ∧ residue _ y = x :=
  ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mp
    (inferInstance : HenselianLocalRing R) f hf x hx hu
lemma exists_root_of_unity_lift {n : ℕ} (hn : IsUnit (n : R)) (x : ResidueField R)
    (hx : x ^ n = 1) :
    ∃ y : R, y ^ n = 1 ∧ residue _ y = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  have h := exists_simple_lift (R := R) (monic_X_pow_sub_C 1 hn0) x (by simp [hx])
    (by simpa [derivative_X_pow] using
      ((hn.map (residue R)).mul (hu.pow (n - 1))).ne_zero)
  simpa [sub_eq_zero] using h
end Lift
section Padic
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable (K) in
lemma isUnit_natCast (n : ℕ) : IsUnit (n : integers K) ↔ ¬ p ∣ n := by
  have := charP_res p K
  rw [← notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero_iff _ p]
variable {p}
omit [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] in
lemma norm_one_of_pow_one {x : K} {n : ℕ} (hx : x ^ n = 1) (hn : n ≠ 0) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).mp (by rw [← norm_pow, hx, norm_one])
lemma eq_of_pow_eq_one {n : ℕ} (hn : ¬ p ∣ n) {x y : K}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (h : ‖x - y‖ < 1) : x = y := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  let a : integers K := ⟨x, (norm_one_of_pow_one hx n0).le⟩
  let b : integers K := ⟨y, (norm_one_of_pow_one hy n0).le⟩
  have : a = b := root_of_unity_ext ((isUnit_natCast p K n).mpr hn)
    (Subtype.ext hx) (Subtype.ext hy) (residue_eq_iff_norm.mpr h)
  exact congrArg Subtype.val this
variable (p)
lemma exists_pow_eq_one_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] {x : res K}
    (hx : x ≠ 0) :
    ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1 := by
  let E := IntermediateField.adjoin (res ℚ_[p]) {x}
  have : FiniteDimensional (res ℚ_[p]) E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : Finite E := Module.finite_of_finite (res ℚ_[p])
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hp : p ∣ Nat.card E := by
    rw [Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]
    exact dvd_pow_self _ Module.finrank_pos.ne'
  refine ⟨Nat.card E - 1, fun hd => ?_, ?_⟩
  · have := Nat.dvd_sub hp hd
    rw [Nat.sub_sub_self Nat.card_pos] at this
    exact (Fact.out : p.Prime).not_dvd_one this
  · let := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one y hy)
lemma exists_teich_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] [HenselianLocalRing (integers K)]
    {x : res K} (hx : x ≠ 0) :
    ∃ (n : ℕ) (y : integers K), ¬ p ∣ n ∧ y ^ n = 1 ∧ residue _ y = x := by
  obtain ⟨n, hn, he⟩ := exists_pow_eq_one_res p hx
  obtain ⟨y, hy⟩ := exists_root_of_unity_lift ((isUnit_natCast p K n).mpr hn) x he
  exact ⟨n, y, hn, hy⟩
public instance : Algebra.IsAlgebraic (res ℚ_[p]) (res ℂ_[p]) := by
  constructor
  intro x
  obtain ⟨y, rfl⟩ := surjective_algebraMap_res (K := Qpbar p) (L := ℂ_[p])
    UniformSpace.Completion.denseRange_coe x
  exact (Algebra.IsAlgebraic.isAlgebraic y).algHom
    (IsScalarTower.toAlgHom (res ℚ_[p]) (res (Qpbar p)) (res ℂ_[p]))
end Padic
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Kummer ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
open Local Place Filter Topology
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p n : ℕ}
  [Fact p.Prime] (ι : qbar →+* Qpbar p)
public def localMap (K : IntermediateField ℚ ℂ) [NumberField K] (ι : qbar →+* Qpbar p) :
    (fin (finPlace K ι)).Completion →+* Qpbar p :=
  (localField K ι).val.toRingHom.comp (Local.completionEquiv K ι).toAlgHom.toRingHom
lemma fix_localMap (x : (fin (finPlace K ι)).Completion) {g : GQp p}
    (hg : g ∈ localGal K ι) : g (localMap K ι x) = localMap K ι x :=
  (mem_localField K ι).mp (Local.completionEquiv K ι x).property g hg
lemma norm_localMap (x : (fin (finPlace K ι)).Completion) :
    ‖localMap K ι x‖ = ‖x‖ :=
  norm_completionEquiv K ι x
lemma localMap_algebra (x : K) :
    localMap K ι (algebraMap K _ x) = ι (inclQbar K x) :=
  congrArg Subtype.val (Local.completionEquiv_apply K ι x)
lemma inertia_fix_of_unit (hn : ¬p ∣ n) {g : GQp p} (hg : g ∈ inertia p)
    {x : Qpbar p} (hx : ‖x ^ n‖ = 1) (he : g (x^n) = x^n) : g x = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hx' : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn0).mp
    (by rwa [← norm_pow])
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [hx']; exact zero_lt_one)
  apply (div_eq_one_iff_eq hx0).mp
  apply eq_of_pow_eq_one hn _ (one_pow n)
  · rw [div_sub_one hx0, norm_div, hx', div_one]
    exact mem_inertia_iff_norm.mp hg x hx'.le
  · rw [div_pow, ← map_pow, he, div_self (pow_ne_zero n hx0)]
lemma inertia_fix (hn : ¬p ∣ n) (t : Kˣ)
    (ht : (n : ℤ) ∣ (finPlace K ι).ord ((fin (finPlace K ι)).algebraUnits t))
    {x : qbar} (hx : x^n = inclQbar K t) {g : GQp p} (hg : g ∈ localInertia K ι) :
    resQ ι g x = x := by
  let v := finPlace K ι
  obtain ⟨m,hm⟩ := ht
  obtain ⟨y,hy⟩ := v.ord_surjective m
  let z := (fin v).algebraUnits t / y^n
  have hz : ‖z.val‖ = 1 := by
    rw [← v.ord_eq_zero_iff]
    unfold z
    rw [v.ord_div, v.ord_pow, hy]
    exact sub_eq_zero.mpr hm
  have he : (ι x / localMap K ι y)^n = localMap K ι z := by
    unfold z
    rw [div_pow, ← map_pow, hx, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      coe_algebraUnits, map_div₀, map_pow, localMap_algebra]
  have h : g (ι x / localMap K ι y) = ι x / localMap K ι y := by
    apply inertia_fix_of_unit hn hg.1
    · rw [he, norm_localMap]; exact hz
    · rw [he]
      exact fix_localMap ι _ hg.2
  rw [map_div₀, fix_localMap ι _ hg.2] at h
  apply ι.injective
  rw [resQ_apply]
  exact (div_left_inj' ((map_ne_zero (localMap K ι)).mpr y.ne_zero)).mp h
variable [NeZero n]
lemma fixed_pow_one {A : Type*} [Field A] {ζ : A} (hζ : IsPrimitiveRoot ζ n)
    (g : A →+* A) (hg : g ζ = ζ) {y : A} (hy : y^n = 1) : g y = y := by
  obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
  rw [map_pow, hg]
lemma ratio_eq {A : Type*} [Field A] {ζ : A} (hζ : IsPrimitiveRoot ζ n)
    (g : A →+* A) (hg : g ζ = ζ) {x y : A} (hy : y ≠ 0) (he : x^n = y^n) :
    g x / x = g y / y := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact pow_ne_zero n hy (he.symm.trans (zero_pow (NeZero.ne n)))
  have h : g (x / y) = x / y :=
    fixed_pow_one hζ g hg (by rw [div_pow, he, div_self (pow_ne_zero n hy)])
  rw [map_div₀, div_eq_div_iff ((map_ne_zero g).mpr hy) hy] at h
  rw [div_eq_div_iff hx hy, h, mul_comm]
public def root (n : ℕ) [NeZero n] (t : Kˣ) : qbar :=
  (IsAlgClosed.exists_pow_nat_eq (inclQbar K t) (Nat.pos_of_neZero n)).choose
lemma root_pow (t : Kˣ) : root n t ^ n = inclQbar K t :=
  (IsAlgClosed.exists_pow_nat_eq (inclQbar K t) (Nat.pos_of_neZero n)).choose_spec
variable {ζ : K} (hζ : IsPrimitiveRoot ζ n)
lemma root_ne (t : Kˣ) : root n t ≠ 0 := by
  intro h
  exact ((map_ne_zero (inclQbar K)).mpr t.ne_zero) (by rw [← root_pow (n := n), h, zero_pow (NeZero.ne n)])
public def value (n : ℕ) [NeZero n] (t : Kˣ) (g : GK K) : qbar :=
  g.val (root n t) / root n t
include hζ in
lemma value_eq {t : Kˣ} (g : GK K) {x : qbar} (hx : x^n = inclQbar K t) :
    value n t g = g.val x / x :=
  (ratio_eq (hζ.map_of_injective (inclQbar K).injective)
    g.val.toRingEquiv.toRingHom (apply_inclQbar K g ζ)
    (root_ne t) (hx.trans (root_pow t).symm)).symm
public def homValue (hζ : IsPrimitiveRoot ζ n) (t : Kˣ) : GK K →* qbar where
  toFun := value n t
  map_one' := div_self (root_ne t)
  map_mul' g h := by
    have : (h.val (root n t))^n = inclQbar K t := by
      rw [← map_pow, root_pow, apply_inclQbar]
    rw [value_eq hζ g this]
    unfold value
    rw [← mul_div_assoc, div_mul_cancel₀ _ ((map_ne_zero h.val).mpr (root_ne t))]
    rfl
public def symbol (hζ : IsPrimitiveRoot ζ n) : Kˣ →* GalChar K where
  toFun t :=
    { toMonoidHom := homValue hζ t
      isOpen_ker := by
        apply (homValue hζ t).ker.isOpen_of_mem_nhds (g := 1)
        have h := (continuous_subtype_val.tendsto (1 : GK K)).eventually
          (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (root n t)) _)
        exact mem_of_superset h (fun _ he => (div_eq_one_iff_eq (root_ne t)).mpr he) }
  map_one' := Char.ext fun g => by
    change value n 1 g = 1
    rw [value_eq hζ g (x := 1) (by simp), map_one, div_one]
  map_mul' a b := Char.ext fun g => by
    change value n (a*b) g = value n a g * value n b g
    rw [value_eq hζ g (x := root n a * root n b) (by simp [mul_pow, root_pow]),
      map_mul, mul_div_mul_comm]
    rfl
lemma symbol_apply (t : Kˣ) (g : GK K) :
    symbol hζ t g = g.val (root n t) / root n t := rfl
lemma symbol_apply_of_pow (t : Kˣ) (g : GK K) {x : qbar} (hx : x^n = inclQbar K t) :
    symbol hζ t g = g.val x / x :=
  value_eq hζ g hx
lemma symbol_pow (t : Kˣ) : symbol hζ t ^ n = 1 := by
  apply Char.ext
  intro g
  rw [Char.pow_apply, Char.one_apply, symbol_apply, div_pow, ← map_pow, root_pow,
    apply_inclQbar, div_self ((map_ne_zero _).mpr t.ne_zero)]
lemma symbol_eq_one (t : Kˣ) :
    symbol hζ t = 1 ↔ ∃ y, y^n = t := by
  constructor
  · intro h
    have hx : (root n t : ℂ) ∈ K := by
      rw [← forall_GK_apply_eq_iff]
      intro g hg
      apply (div_eq_one_iff_eq (root_ne t)).mp
      change symbol hζ t ⟨g,hg⟩ = 1
      rw [h, Char.one_apply]
    let y : K := ⟨_,hx⟩
    have hy : y ≠ 0 := by
      intro he
      exact root_ne t (show inclQbar K y = 0 from by rw [he, map_zero])
    refine ⟨Units.mk0 y hy, Units.ext ((inclQbar K).injective ?_)⟩
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact root_pow t
  · rintro ⟨y,rfl⟩
    rw [map_pow, symbol_pow]
lemma symbol_inertia (hn : ¬p ∣ n) (t : Kˣ)
    (ht : (n : ℤ) ∣ (finPlace K ι).ord ((fin (finPlace K ι)).algebraUnits t))
    (g : localGal K ι) (hg : g.val ∈ inertia p) :
    symbol hζ t (resK K ι g) = 1 := by
  rw [symbol_apply]
  exact (div_eq_one_iff_eq (root_ne t)).mpr
    (inertia_fix ι hn t ht (root_pow t) ⟨hg,g.property⟩)
lemma symbol_local (t : Kˣ) (g : localGal K ι)
    (ht : ∃ y, y ^ n = (fin (finPlace K ι)).algebraUnits t) :
    symbol hζ t (resK K ι g) = 1 := by
  obtain ⟨y,hy⟩ := ht
  let v := fin (finPlace K ι)
  have hζ' := (hζ.map_of_injective (algebraMap K v.Completion).injective).map_of_injective
    (localMap K ι).injective
  have he : (ι (root n t)) ^ n = (localMap K ι y)^n := by
    rw [← map_pow, root_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hy,
      coe_algebraUnits, localMap_algebra]
  have hne := (map_ne_zero (localMap K ι)).mpr y.ne_zero
  rw [symbol_apply]
  apply ι.injective
  rw [map_div₀, coe_resK, resQ_apply, map_one]
  have h := ratio_eq hζ' g.val.toRingEquiv.toRingHom
    (fix_localMap ι _ g.property) hne he
  calc
    _ = g.val (localMap K ι y) / localMap K ι y := h
    _ = 1 := by rw [fix_localMap ι _ g.property, div_self hne]
variable [Reciprocity]
lemma symbol_unramified (t : Kˣ) (v : FinPlace K)
    (hn : ¬v.resPrime.val ∣ n)
    (ht : (n : ℤ) ∣ v.ord ((fin v).algebraUnits t)) :
    (GalChar.hecke (symbol hζ t)).Unramified v := by
  obtain ⟨ι,hι⟩ := exists_finPlace K v
  rw [← hι, Match.unramified_iff ι (GalChar.match_hecke (symbol hζ t))]
  exact symbol_inertia ι hζ hn t (by rw [hι]; exact ht)
include hζ in
lemma pow_of_local (t : Kˣ)
    (ht : ∀ v : FinPlace K, ∃ y, y ^ n = (fin v).algebraUnits t) : ∃ y, y^n = t := by
  have h : Match (symbol hζ t) 1 := by
    apply Eventually.of_forall
    intro p ι g hg x hx
    obtain ⟨a,_,ha⟩ := (isGeoFrobK_iff K ι).mp hg
    have he : resK K ι a⁻¹ = g := by rw [map_inv, ha, inv_inv]
    rw [← he, symbol_local ι hζ _ _ (ht _)]
    rfl
  exact (symbol_eq_one hζ t).mp (h.unique_left Match.one)
variable {s : Set Nat.Primes}
omit [Reciprocity] in
lemma unit_pow {a : SUnits K s} :
    (∃ y, y^n = a) ↔ ∃ y, y^n = (a : Kˣ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩
  · rintro ⟨y,hy⟩
    refine ⟨⟨y, mem_SUnits.mpr (fun v hv => ?_)⟩,Subtype.ext hy⟩
    apply (pow_left_strictMonoOn₀ (NeZero.ne n)).injOn (v.abv.nonneg _) zero_le_one
    have h := mem_SUnits.mp a.property v hv
    rw [← hy] at h
    simpa using h
include hζ in
lemma finite_detect (hs : s.Finite) :
    ∃ t : Set Nat.Primes, t.Finite ∧
      ∀ a : SUnits K s,
        (∀ v : FinPlace K, v.resPrime ∈ t → ∃ y, y^n = (fin v).algebraUnits a) →
        ∃ y, y^n = a := by
  have : Finite (places K s) := places_finite hs
  have : Group.FG (SUnits K s) :=
    GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp inferInstance)
  let U := (powMonoidHom (α := SUnits K s) n).range
  have : U.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ (NeZero.ne n)
  let Q := {x : (SUnits K s) ⧸ U // x ≠ 1}
  have h (x : Q) : ∃ v : FinPlace K, ∀ a : SUnits K s, (a : _ ⧸ U) = x.val →
      ¬ ∃ y, y^n = (fin v).algebraUnits a := by
    obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective U x.val
    have : ¬ ∀ v : FinPlace K, ∃ y, y^n = (fin v).algebraUnits b := by
      intro he
      exact x.property (hb.symm.trans ((QuotientGroup.eq_one_iff _).mpr
        (unit_pow.mpr (pow_of_local hζ b he))))
    obtain ⟨v,hv⟩ := not_forall.mp this
    refine ⟨v, ?_⟩
    rintro a ha ⟨y,hy⟩
    obtain ⟨z,hz⟩ : b / a ∈ U := QuotientGroup.eq_iff_div_mem.mp (hb.trans ha.symm)
    have he : (b : Kˣ) = (z : Kˣ)^n * a := congrArg Subtype.val (div_eq_iff_eq_mul.mp hz.symm)
    exact hv ⟨(fin v).algebraUnits z * y, by rw [he, map_mul, map_pow, mul_pow, hy]⟩
  choose v hv using h
  refine ⟨_, Set.finite_range (fun x => (v x).resPrime), fun a ha => ?_⟩
  by_contra he
  let x : Q := ⟨a, (QuotientGroup.eq_one_iff _).not.mpr he⟩
  exact hv x a rfl (ha _ ⟨x,rfl⟩)
open Idele
public def Detects (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ)
    (s : Set Nat.Primes) : Prop :=
  ∀ a : SUnits K s, (∃ y, y^n = block (places K s) (diag a)) → ∃ y, y^n = a
include hζ in
theorem exists_detects (hs : s.Finite) (hc : Clears K s) :
    ∃ t, t.Finite ∧ s ⊆ t ∧ Detects K n t := by
  obtain ⟨u,hu,h⟩ := finite_detect hζ hs
  let t := s ∪ u
  have ht : (places K t).Finite := places_finite (hs.union hu)
  refine ⟨t, hs.union hu, Set.subset_union_left, ?_⟩
  rintro a ⟨x,hx⟩
  let z := packs (places K t) ht x
  obtain ⟨y,hy,b,hb⟩ := hc.factor z
  have ha := (diag_mem_restricted t _).mpr a.property
  have htail : diag a / z^n ∈ tail (places K t) := by
    unfold z
    rw [← map_pow, hx]
    exact div_packs_block_mem_tail ht ha
  have hd : a.val / b^n ∈ SUnits K s := by
    rw [← diag_mem_restricted, map_div, map_pow]
    have he : diag a / z^n ∈ restricted K s := tail_le_level _ _ htail
    have := (restricted K s).mul_mem he ((restricted K s).pow_mem hy n)
    rw [hb, mul_pow, mul_comm, ← mul_div_assoc] at this
    simpa using this
  obtain ⟨c,hc'⟩ : ∃ c, c^n = (⟨_,hd⟩ : SUnits K s) := by
    apply h
    intro v hv
    let w : places K t := ⟨fin v,(fin_mem_places v).mpr (.inr hv)⟩
    have hw : (x w)^n = (fin v).algebraUnits a := congrFun hx w
    refine ⟨x w / (fin v).algebraUnits b, ?_⟩
    change _ = (fin v).algebraUnits (a / b^n)
    rw [div_pow, hw, map_div, map_pow]
  refine unit_pow.mpr ⟨c * b, ?_⟩
  rw [mul_pow]
  exact (div_eq_iff_eq_mul.mp (congrArg Subtype.val hc').symm).symm
end OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Frob ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable (p : ℕ) [Fact p.Prime]
theorem smul_res_algebraMap {F : Type*} [NormedField F]
    [IsUltrametricDist F] [NormedAlgebra F (Qpbar p)] (g : GQp p)
    (h : ∀ x : F, g (algebraMap F (Qpbar p) x) = algebraMap F (Qpbar p) x)
    (x : res F) :
    g • algebraMap (res F) (res (Qpbar p)) x =
      algebraMap (res F) (res (Qpbar p)) x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [ResidueField.algebraMap_residue, ← ResidueField.residue_smul]
  exact congrArg (residue _) (Subtype.ext (h x))
public abbrev ResidueGal := Gal((res (Qpbar p))/(res ℚ_[p]))
public def residueAction : GQp p →* ResidueGal p where
  toFun g :=
    { MulSemiringAction.toRingEquiv _ _ g with
      commutes' := smul_res_algebraMap p g (g.commutes) }
  map_one' := AlgEquiv.ext (fun x => one_smul (GQp p) x)
  map_mul' g h := AlgEquiv.ext (mul_smul g h)
theorem continuous_residueAction : Continuous (residueAction p) :=
  continuous_krull_iff.mpr fun x _ g => eventually_smul_res g x
theorem ker_residueAction : (residueAction p).ker = inertia p := by
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, mem_inertia]
  rfl
scoped instance : T2Space (ResidueGal p) := krullTopology_t2
scoped instance : IsAlgClosure (res ℚ_[p]) (res (Qpbar p)) :=
  ⟨inferInstance, inferInstance⟩
scoped instance : IsGalois (res ℚ_[p]) (res (Qpbar p)) := ⟨⟩
variable {p}
theorem residueAction_apply (g : GQp p) (x : res (Qpbar p)) :
    residueAction p g x = g • x := rfl
variable (F : IntermediateField ℚ_[p] (Qpbar p))
public def residueImage : IntermediateField (res ℚ_[p]) (res (Qpbar p)) :=
  (IsScalarTower.toAlgHom (res ℚ_[p]) (res F) (res (Qpbar p))).fieldRange
theorem mem_residueImage {x : res (Qpbar p)} :
    x ∈ residueImage F ↔ ∃ y, algebraMap (res F) (res (Qpbar p)) y = x :=
  Iff.rfl
public def residueImageEquiv : res F ≃ₐ[res ℚ_[p]] residueImage F :=
  AlgHom.equivFieldRange _
theorem residueImage_eq_fixedField :
    residueImage F = fixedField (F.fixingSubgroup.map (residueAction p)) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    refine (mem_fixedField_iff ..).mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    exact smul_res_algebraMap p g
      (fun z : F => (F.mem_fixingSubgroup_iff g).mp hg z z.prop) y
  · intro x hx
    obtain rfl | h0 := eq_or_ne x 0
    · exact zero_mem _
    obtain ⟨n, y, hn, hy, rfl⟩ := exists_teich_res p h0
    have hF : (y : Qpbar p) ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, mem_fixedField_iff]
      intro g hg
      suffices g • y = y from congrArg Subtype.val this
      apply root_of_unity_ext ((isUnit_natCast p _ n).mpr hn) _ hy
      · rw [ResidueField.residue_smul]
        exact (mem_fixedField_iff ..).mp hx _ ⟨g, hg, rfl⟩
      · rw [← smul_pow', hy, smul_one]
    let z : integers F := ⟨⟨y, hF⟩, y.prop⟩
    exact (mem_residueImage _).mpr ⟨residue _ z, ResidueField.algebraMap_residue ..⟩
theorem map_fixingSubgroup_residueAction :
    F.fixingSubgroup.map (residueAction p) = (residueImage F).fixingSubgroup := by
  rw [residueImage_eq_fixedField]
  exact (InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, ((InfiniteGalois.fixingSubgroup_isClosed F).isCompact.image (continuous_residueAction p)).isClosed⟩).symm
theorem finrank_residueImage :
    Module.finrank (res ℚ_[p]) (residueImage F) =
      Module.finrank (res ℚ_[p]) (res F) :=
  (residueImageEquiv F).symm.toLinearEquiv.finrank_eq
variable (p) in
@[simp]
theorem residueImage_bot :
    residueImage (⊥ : IntermediateField ℚ_[p] (Qpbar p)) = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff, finrank_residueImage]
  exact le_antisymm
    ((finrank_res_le ..).trans (IntermediateField.finrank_eq_one_iff.mpr rfl).le)
    Module.finrank_pos
variable (p) in
theorem residueAction_surjective : Function.Surjective (residueAction p) := by
  intro σ
  obtain ⟨g, -, hg⟩ : σ ∈ (⊤ : Subgroup (GQp p)).map (residueAction p) := by
    rw [← fixingSubgroup_bot, map_fixingSubgroup_residueAction, residueImage_bot, fixingSubgroup_bot]
    trivial
  exact ⟨g, hg⟩
theorem index_fixingSubgroup_sup_inertia :
    (F.fixingSubgroup ⊔ inertia p).index = Module.finrank (res ℚ_[p]) (res F) := by
  rw [← ker_residueAction, ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ (residueAction_surjective p),
    map_fixingSubgroup_residueAction, ← finrank_eq_fixingSubgroup_index, finrank_residueImage]
theorem exists_geoFrob_mem_fixingSubgroup [Finite (res F)] :
    ∃ g ∈ F.fixingSubgroup, IsGeoFrob g (localResCard F) := by
  let := Fintype.ofFinite (res F)
  have : Algebra.IsAlgebraic (res F) (res (Qpbar p)) :=
    Algebra.IsAlgebraic.tower_top (K := res ℚ_[p]) _
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (res F) (res (Qpbar p))
  obtain ⟨g, hg, hφ⟩ : φ.symm.restrictScalars (res ℚ_[p]) ∈
      F.fixingSubgroup.map (residueAction p) := by
    rw [map_fixingSubgroup_residueAction, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    exact φ.symm.commutes y
  refine ⟨g, hg, isGeoFrob_iff_res.mpr fun x => ?_⟩
  rw [← residueAction_apply, hφ, localResCard, Nat.card_eq_fintype_card]
  exact φ.apply_symm_apply x
variable (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)
theorem exists_geoFrobAt [NumberField K] : ∃ g, IsGeoFrobAt K ι g := by
  simpa only [IsGeoFrobAt, resCard, fixingSubgroup_localField] using exists_geoFrob_mem_fixingSubgroup (localField K ι)
theorem exists_geoFrobK [NumberField K] : ∃ σ, IsGeoFrobK K ι σ :=
  let ⟨g, hg⟩ := exists_geoFrobAt K ι
  ⟨resK K ι ⟨g, hg.1⟩, g, hg, rfl⟩
variable (p) in
theorem exists_geoFrob : ∃ g : GQp p, IsGeoFrob g p := by
  simpa only [isGeoFrobAt_bot] using exists_geoFrobAt ⊥ (p := p) (Classical.arbitrary _)
open Polynomial in
theorem pow_card_eq_iff {k L : Type*} [Field k] [Field L] [Finite k]
    (f : k →+* L) (x : L) : x ^ Nat.card k = x ↔ ∃ y, f y = x := by
  constructor
  · intro h
    exact splits_X_pow_nat_card_sub_X.mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero _ Finite.one_lt_card)
      (i := f) (by simp [IsRoot, h])
  · rintro ⟨y, rfl⟩
    let := Fintype.ofFinite k
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
theorem pow_card_eq_iff_mem_residueImage [Finite (res F)] (x : res (Qpbar p)) :
    x ^ localResCard F = x ↔ x ∈ residueImage F :=
  pow_card_eq_iff (algebraMap (res F) (res (Qpbar p))) x
variable {K ι}
theorem fixingSubgroup_le_of_geoFrob [Finite (res F)]
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : inertia p ⊓ F.fixingSubgroup ≤ H) {g : GQp p}
    (hg : IsGeoFrob g (localResCard F)) (hF : g ∈ F.fixingSubgroup) (h : g ∈ H) :
    F.fixingSubgroup ≤ H := by
  let J := (H ⊓ F.fixingSubgroup).map (residueAction p)
  have hJ : IsClosed (J : Set (ResidueGal p)) :=
    ((hH.inter (InfiniteGalois.fixingSubgroup_isClosed F)).isCompact.image
      (continuous_residueAction p)).isClosed
  have le : fixedField J ≤ residueImage F := by
    intro x hx
    have hx' : g • x = x :=
      (mem_fixedField_iff ..).mp hx _ ⟨g, ⟨h, hF⟩, rfl⟩
    apply (pow_card_eq_iff_mem_residueImage F _).mp
    simpa only [hx'] using hg.res_eq x
  have le' : F.fixingSubgroup.map (residueAction p) ≤ J := by
    rw [map_fixingSubgroup_residueAction]
    exact (fixingSubgroup_antitone le).trans
      (InfiniteGalois.fixingSubgroup_fixedField ⟨_, hJ⟩).le
  intro x hx
  obtain ⟨y, ⟨hy, hyF⟩, he⟩ := le' (Subgroup.mem_map_of_mem _ hx)
  rw [← mul_inv_cancel_left y x]
  refine H.mul_mem hy (hi ⟨?_, F.fixingSubgroup.mul_mem (F.fixingSubgroup.inv_mem hyF) hx⟩)
  change y⁻¹ * x ∈ inertia p
  rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
theorem IsGeoFrobAt.localGal_le [NumberField K] {g : GQp p}
    (hg : IsGeoFrobAt K ι g)
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : localInertia K ι ≤ H) (h : g ∈ H) :
    localGal K ι ≤ H := by
  rw [← fixingSubgroup_localField]
  exact fixingSubgroup_le_of_geoFrob _ H hH (by rwa [fixingSubgroup_localField]) hg.2
    (by rw [fixingSubgroup_localField]; exact hg.1) h
theorem IsGeoFrobAt.factor [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    ∃ y ∈ closure (Set.range fun n : ℕ => g ^ n),
      ∃ i ∈ localInertia K ι, y * i = x := by
  let Z := (Subgroup.zpowers g).topologicalClosure
  let ρ := residueAction p
  have hZ : IsClosed (Z : Set (GQp p)) := Subgroup.isClosed_topologicalClosure _
  have le : localGal K ι ≤ (Z.map ρ).comap ρ := by
    refine hg.localGal_le _ ?_ ?_ ?_
    · exact (hZ.isCompact.image (continuous_residueAction p)).isClosed.preimage
        (continuous_residueAction p)
    · rw [Subgroup.comap_map_eq]
      simp only [ρ, ker_residueAction]
      exact inf_le_left.trans le_sup_right
    · rw [Subgroup.comap_map_eq]
      exact (show Z ≤ Z ⊔ ρ.ker from le_sup_left)
        ((Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers g))
  obtain ⟨y, hy, he⟩ := le hx
  have leZ : Z ≤ localGal K ι := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr hg.1) (isClosed_localGal K ι)
  refine ⟨y, ?_, y⁻¹ * x, (mem_localInertia K ι).mpr ⟨?_, mul_mem (inv_mem (leZ hy)) hx⟩, by simp⟩
  · rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe]
    exact hy
  · rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
theorem IsGeoFrobAt.mem_closure [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    x ∈ closure {h | ∃ n : ℕ, ∃ i ∈ localInertia K ι, g ^ n * i = h} := by
  obtain ⟨_, hy, i, hi, rfl⟩ := hg.factor hx
  refine Set.MapsTo.closure (f := (· * i)) ?_ (by fun_prop) hy
  rintro _ ⟨n, rfl⟩; exact ⟨n, i, hi, rfl⟩
theorem unram_factor_dense {g : GQp p} (hg : IsGeoFrob g p) :
    Dense {h | ∃ n : ℕ, ∃ i ∈ inertia p, g ^ n * i = h} := by
  intro x
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [localInertia, localGal_bot, inf_top_eq] using
    this.mem_closure (x := x) (by simp)
theorem dense_localGal {g : localGal K ι} [NumberField K]
    (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    Dense {h : localGal K ι | ∃ n : ℕ, ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ g ^ n * i = h} := by
  intro x
  rw [closure_subtype]
  have hg' : IsGeoFrobAt K ι g := ⟨g.prop, hg⟩
  refine closure_mono ?_ (hg'.mem_closure x.prop)
  rintro _ ⟨n, i, hi, rfl⟩
  exact ⟨_, ⟨n, ⟨i, hi.2⟩, hi.1, rfl⟩, rfl⟩
theorem IsGeoFrobK.range_le [NumberField K] {σ : GK K}
    (hσ : IsGeoFrobK K ι σ)
    (H : Subgroup (GK K)) (hH : IsClosed (H : Set (GK K)))
    (hi : ∀ i : localGal K ι, (i : GQp p) ∈ inertia p → resK K ι i ∈ H) (h : σ ∈ H) :
    (resK K ι).range ≤ H := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rintro _ ⟨x, rfl⟩
  refine closure_minimal ?_ (hH.preimage (continuous_resK K ι)) (dense_localGal hg x)
  rintro _ ⟨n, i, hi', rfl⟩
  change resK K ι (_ * _) ∈ H
  rw [map_mul, map_pow]
  exact H.mul_mem (H.pow_mem h _) (hi i hi')
theorem IsGeoFrobAt.iff {g h : GQp p} (hg : IsGeoFrobAt K ι g) :
    IsGeoFrobAt K ι h ↔ g⁻¹ * h ∈ localInertia K ι := by
  rw [mem_localInertia]
  constructor
  · intro hh
    exact ⟨hg.2.inv_mul_mem_inertia hh.2, mul_mem (inv_mem hg.1) hh.1⟩
  · rintro ⟨hi, hh⟩
    rw [← mul_inv_cancel_left g h]
    exact ⟨mul_mem hg.1 hh, hg.2.mul_inertia hi⟩
theorem IsGeoFrobK.iff {σ τ : GK K} (hσ : IsGeoFrobK K ι σ) :
    IsGeoFrobK K ι τ ↔
      ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ σ * resK K ι i = τ := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rw [isGeoFrobK_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g⁻¹ * h, hg.inv_mul_mem_inertia hh, by rw [← map_mul, mul_inv_cancel_left]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨g * i, hg.mul_inertia hi, map_mul ..⟩
variable {ι' : qbar →+* Qpbar p}
theorem samePlace_qbar_iff_post :
    SamePlace qbar ι ι' ↔ ∃ g : GQp p, g.toRingHom.comp ι = ι' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_post_eq
    exact ⟨g, RingHom.ext fun x => hg x x.prop⟩
  · rintro ⟨g, rfl⟩; exact samePlace_post qbar ι g
theorem isGeoFrobK_iff_of_samePlace (h : SamePlace qbar ι ι') (σ : GK K) :
    IsGeoFrobK K ι σ ↔ IsGeoFrobK K ι' σ := by
  obtain ⟨_, rfl⟩ := samePlace_qbar_iff_post.mp h
  exact (isGeoFrobK_post ..).symm
theorem IsGeoFrob.dvd [Finite (res F)] {n : ℕ} {g : GQp p}
    (hg : IsGeoFrob g (p ^ n)) (h : g ∈ F.fixingSubgroup) :
    Module.finrank (res ℚ_[p]) (res F) ∣ n := by
  let := Fintype.ofFinite (res ℚ_[p])
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    orderOf_dvd_iff_pow_eq_one]
  refine AlgEquiv.ext fun x => ?_
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ← Nat.card_eq_fintype_card, card_res_qp]
  apply (algebraMap (res F) (res (Qpbar p))).injective
  rw [map_pow]
  have hx := smul_res_algebraMap p g
    (fun z : F => (F.mem_fixingSubgroup_iff g).mp h z z.prop) x
  simpa only [AlgEquiv.one_apply, hx] using hg.res_eq (algebraMap (res F) (res (Qpbar p)) x)
section BaseChange
variable {L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {g : GQp p} {σ : GK K}
theorem IsGeoFrob.resDeg_dvd {n : ℕ} (hg : IsGeoFrob g (p ^ n))
    (h : g ∈ localGal K ι) :
    resDeg K ι ∣ n := by
  rw [resDeg_eq_finrank]; exact hg.dvd _ (by simpa)
theorem IsGeoFrobAt.resDeg_eq (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    resDeg L ι = resDeg K ι :=
  Nat.dvd_antisymm
    (IsGeoFrob.resDeg_dvd (by rw [← resCard_eq_pow]; exact hg.2) hL)
    (resDeg_dvd ι h)
theorem IsGeoFrobAt.baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    IsGeoFrobAt L ι g :=
  ⟨hL, by rw [resCard_eq_pow, hg.resDeg_eq h hL, ← resCard_eq_pow]; exact hg.2⟩
theorem IsGeoFrobK.resDeg_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resDeg L ι = resDeg K ι := by
  obtain ⟨g, hg, he⟩ := hσ
  exact hg.resDeg_eq h (by rw [mem_localGal, he]; exact hL)
theorem IsGeoFrobK.resCard_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resCard L ι = resCard K ι := by
  rw [resCard_eq_pow, hσ.resDeg_eq h hL, ← resCard_eq_pow]
theorem IsGeoFrobK.baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    IsGeoFrobK L ι ⟨σ, hL⟩ := by
  obtain ⟨g, hg, he⟩ := hσ
  exact ⟨g, hg.baseChange h (by rw [mem_localGal, he]; exact hL), he⟩
theorem IsGeoFrobAt.pow_baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    IsGeoFrobAt L ι (g ^ (resDeg L ι / resDeg K ι)) := by
  have he : IsGeoFrob (g ^ (resDeg L ι / resDeg K ι)) (resCard L ι) := by
    rw [resCard_eq_pow_div ι h]
    exact hg.2.pow _
  obtain ⟨f, hf⟩ := exists_geoFrobAt L ι
  refine hf.iff.mpr ?_
  rw [mem_localInertia]
  have hi := hf.2.inv_mul_mem_inertia he
  exact ⟨hi, hu ((mem_localInertia ..).mpr ⟨hi, mul_mem
    (inv_mem (localGal_antitone ι h hf.1)) (pow_mem hg.1 _)⟩)⟩
theorem IsGeoFrobK.pow_baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    ∃ τ, IsGeoFrobK L ι τ ∧
      (τ : GQ) = (σ : GQ) ^ (resDeg L ι / resDeg K ι) := by
  obtain ⟨g, hg, he⟩ := hσ
  have hg' := hg.pow_baseChange h hu
  exact ⟨⟨_, (mem_localGal ..).mp hg'.1⟩, ⟨_, hg', rfl⟩,
    by change resQ ι _ = _; rw [map_pow, he]⟩
theorem IsGeoFrob.pow_resDeg (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) :
    IsGeoFrobAt K ι (g ^ resDeg K ι) := by
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [resDeg_bot, Nat.div_one] using this.pow_baseChange bot_le (inf_le_left.trans hu)
theorem IsGeoFrob.pow_mem_iff (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) (n : ℕ) :
    g ^ n ∈ localGal K ι ↔ resDeg K ι ∣ n := by
  refine ⟨(hg.pow n).resDeg_dvd, ?_⟩
  rintro ⟨_, rfl⟩
  rw [pow_mul]
  exact pow_mem (hg.pow_resDeg hu).1 _
end BaseChange
theorem relIndex_sup {G : Type*} [Group G] (H N : Subgroup G) [N.Normal] :
    H.relIndex N = H.relIndex (H ⊔ N) := by
  rw [sup_comm]
  let f := Subgroup.quotientSubgroupOfEmbeddingOfLE H (show N ≤ N ⊔ H from le_sup_left)
  refine Nat.card_eq_of_bijective f ⟨f.injective, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  refine ⟨QuotientGroup.mk (⟨y, hy⟩ : N), ?_⟩
  apply QuotientGroup.eq.mpr
  change y⁻¹ * (y * z) ∈ H
  simpa using hz
theorem relIndex_inertia_mul_finrank :
    F.fixingSubgroup.relIndex (inertia p) * Module.finrank (res ℚ_[p]) (res F) =
      Module.finrank ℚ_[p] F := by
  rw [relIndex_sup, ← index_fixingSubgroup_sup_inertia,
    Subgroup.relIndex_mul_index le_sup_left, finrank_eq_fixingSubgroup_index]
section
variable (K) [NumberField K] (ι)
theorem relIndex_localGal_inertia :
    (localGal K ι).relIndex (inertia p) = (finPlace K ι).e := by
  refine Nat.eq_of_mul_eq_mul_right (resDeg_pos K ι) ?_
  rw [← finrank_localField_eq, ← fixingSubgroup_localField,
    resDeg_eq_finrank, relIndex_inertia_mul_finrank]
theorem relIndex_localInertia :
    (localInertia K ι).relIndex (inertia p) = (finPlace K ι).e := by
  rw [localInertia, Subgroup.inf_relIndex_left, relIndex_localGal_inertia]
theorem inertia_le_localGal_iff :
    inertia p ≤ localGal K ι ↔ (finPlace K ι).e = 1 := by
  rw [← relIndex_localGal_inertia, Subgroup.relIndex_eq_one]
theorem index_localGal_sup_inertia :
    (localGal K ι ⊔ inertia p).index = resDeg K ι := by
  rw [← fixingSubgroup_localField, index_fixingSubgroup_sup_inertia, resDeg_eq_finrank]
variable {K} {L : IntermediateField ℚ ℂ} [NumberField L]
theorem relIndex_localInertia_of_le (h : K ≤ L) :
    (localInertia L ι).relIndex (localInertia K ι) * (finPlace K ι).e = (finPlace L ι).e := by
  rw [← relIndex_localInertia, Subgroup.relIndex_mul_relIndex _ _ _ (localInertia_antitone ι h)
    inf_le_left, relIndex_localInertia]
theorem localInertia_le_localGal_iff (h : K ≤ L) :
    localInertia K ι ≤ localGal L ι ↔ (finPlace L ι).e = (finPlace K ι).e := by
  rw [← relIndex_localInertia_of_le ι h, mul_eq_right₀ (finPlace K ι).e_pos.ne',
    Subgroup.relIndex_eq_one]
  exact ⟨fun h => le_inf inf_le_left h, fun h => h.trans inf_le_right⟩
end
open NumberField
variable (p K) [NumberField K]
theorem not_dvd_discr_iff :
    ¬(p : ℤ) ∣ discr K ↔ ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  have hp := (Fact.out : p.Prime)
  rw [not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  simp only [inertia_le_localGal_iff]
  constructor
  · intro h ι
    apply h
    exact ⟨by rw [FinPlace.under_int, resPrime_finPlace]⟩
  · intro h P hP hlo
    have pne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      simp [hp.ne_zero]
    let v : FinPlace K := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot pne P⟩
    have hv : v.resPrime.val = p := by
      change Ideal.absNorm (P.under ℤ) = p
      rw [← hlo.over, Ideal.absNorm_span_natCast]
      simp
    obtain ⟨ι, hi⟩ := pPlace_surjective K p ⟨v, hv⟩
    have he : finPlace K ι = v := congrArg Subtype.val hi
    change v.e = 1
    rw [← he, h]
theorem eventually_inertia_le :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  rw [eventually_cofinite]
  have h := (Set.finite_Iic (discr K).natAbs).preimage
    (f := fun p : Nat.Primes => p.val) (Subtype.val_injective.injOn)
  refine h.subset fun p hp => Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero _)) ?_
  rw [← Int.natCast_dvd]
  exact not_not.mp (mt (not_dvd_discr_iff p K).mp hp)
theorem eventually_localInertia_eq :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localInertia K ι = inertia p :=
  (eventually_inertia_le K).mono fun _ h ι => inf_eq_left.mpr (h ι)
theorem eventually_resQ_mem {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p), ∀ g ∈ inertia p, resQ ι g ∈ s := by
  obtain ⟨L, hL, _, _, h⟩ := exists_galois_GK_subset ⊥ hs
  exact (eventually_inertia_le L).mono fun _ hu ι _ hg => h (hu ι hg)
omit [NumberField K] in
theorem eventually_resK_mem {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : localGal K ι),
      (g : GQp p) ∈ inertia p → resK K ι g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, h⟩ := hs
  exact (eventually_resQ_mem ht).mono fun _ hu ι _ hg => h (hu ι _ hg)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.FrobMatch ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter NumberField Local Place
variable {K : IntermediateField ℚ ℂ} [NumberField K]
public def FrobMatch (χ : GalChar K) (ψ : Hecke K) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) : Prop :=
  ∀ g : GK K, IsGeoFrobK K ι g⁻¹ →
    ∀ x, (finPlace K ι).ord x = 1 → χ g = ψ.component (fin (finPlace K ι)) x
variable {χ : GalChar K} {ψ : Hecke K} {p : ℕ} [Fact p.Prime]
  {ι : qbar →+* Qpbar p}
lemma match_iff_frobMatch : Match χ ψ ↔
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, FrobMatch χ ψ ι := Iff.rfl
lemma exists_inverse_frob (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar p) :
    ∃ g : GK K, IsGeoFrobK K ι g⁻¹ := by
  obtain ⟨g,h⟩ := exists_geoFrobK K ι
  exact ⟨g⁻¹, by rwa [inv_inv]⟩
namespace FrobMatch
variable (h : FrobMatch χ ψ ι)
include h
lemma unramified : ψ.Unramified (finPlace K ι) := by
  rw [Hecke.unramified_iff]
  intro x hx
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have ha := h g hg _ (finPlace K ι).ord_uniformizer
  have hb := h g hg ((finPlace K ι).uniformizer * x) (by rw [FinPlace.ord_mul]; simp [hx])
  rw [map_mul, ← ha] at hb
  exact (mul_eq_left₀ (χ.ne_zero _)).mp hb.symm
lemma at_frob {g : localGal K ι} (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    χ (resK K ι g) = (ψ.euler (finPlace K ι))⁻¹ := by
  rw [← inv_inj, inv_inv, ← map_inv, h.unramified.euler_eq]
  apply h _ _ _ (finPlace K ι).ord_uniformizer
  rw [inv_inv, isGeoFrobK_iff]
  exact ⟨_,hg,rfl⟩
lemma inertia_trivial {g : localGal K ι} (hg : (g : GQp p) ∈ inertia p) :
    χ (resK K ι g) = 1 := by
  obtain ⟨f,hf,hf'⟩ := exists_geoFrobAt K ι
  let s : localGal K ι := ⟨f,hf⟩
  have hh := h.at_frob (g := s * g) (hf'.mul_inertia hg)
  rw [map_mul, map_mul, ← h.at_frob (g := s) hf'] at hh
  exact (mul_eq_left₀ (χ.ne_zero _)).mp hh
lemma at_frob_pow {n : ℕ} {g : localGal K ι}
    (hg : IsGeoFrob (g : GQp p) (resCard K ι ^ n)) :
    χ (resK K ι g) = (ψ.euler (finPlace K ι))⁻¹ ^ n := by
  obtain ⟨f,hf,hf'⟩ := exists_geoFrobAt K ι
  let s : localGal K ι := ⟨f,hf⟩
  have he := h.inertia_trivial (g := (s ^ n)⁻¹ * g)
    ((hf'.pow n).inv_mul_mem_inertia hg)
  calc
    _ = χ (resK K ι (s ^ n * ((s ^ n)⁻¹ * g))) := by simp
    _ = _ := by rw [map_mul, map_mul, he, mul_one, map_pow, map_pow, h.at_frob (g := s) hf']
lemma at_frob_pow' {n : ℕ} {g : localGal K ι}
    (hg : IsGeoFrob (g : GQp p) (resCard K ι ^ n))
    {x} (hx : (finPlace K ι).ord x = n) :
    χ (resK K ι g)⁻¹ = ψ.component (fin (finPlace K ι)) x := by
  rw [h.unramified.component_eq, hx, map_inv, h.at_frob_pow hg, inv_pow, inv_inv, zpow_natCast]
end FrobMatch
lemma eventually_finPlace {P : FinPlace K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔
      ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, P (finPlace K ι) := by
  constructor
  · intro h
    apply ((eventually_cofinite.mp h).image FinPlace.resPrime).subset
    intro p hp
    obtain ⟨ι, hi⟩ := not_forall.mp hp
    exact ⟨_, hi, Subtype.ext (resPrime_finPlace K ι)⟩
  · intro h
    have : Tendsto (fun v : FinPlace K => v.resPrime) cofinite cofinite :=
      fun _ hs => Set.Finite.preimage' hs fun p _ =>
        (FinPlace.finite_resPrime K p.val).subset fun _ he => congrArg Subtype.val he
    filter_upwards [this.eventually h] with v hv
    obtain ⟨ι, hi⟩ := exists_finPlace K v
    exact hi ▸ hv ι
lemma Match.eq_right (h : Match χ ψ) {ψ' : Hecke K} (h' : Match χ ψ') : ψ = ψ' := by
  apply Hecke.ext_uniformizer
  rw [eventually_finPlace]
  filter_upwards [h, h'] with p h h' ι
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  refine ⟨_, (finPlace K ι).ord_uniformizer, ?_⟩
  exact (h ι g hg _ (finPlace K ι).ord_uniformizer).symm.trans
    (h' ι g hg _ (finPlace K ι).ord_uniformizer)
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Pointed ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith
open Local
variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ ℂ)
variable (ι : qbar →+* Qpbar p)
public def decompAt : Subgroup (GK K) := (resK K ι).range
public def inertiaAt : Subgroup (GK K) :=
  ((inertia p).subgroupOf (localGal K ι)).map (resK K ι)
theorem inertiaAt_le_decompAt : inertiaAt K ι ≤ decompAt K ι := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨_,rfl⟩
public def arithFrobAt : GK K :=
  resK K ι ((Classical.epsilon (fun g : localGal K ι =>
    IsGeoFrob (g : GQp p) (resCard K ι)))⁻¹)
theorem arithFrobAt_mem_decompAt : arithFrobAt K ι ∈ decompAt K ι := ⟨_,rfl⟩
theorem decompAt_le_normalizer : decompAt K ι ≤ Subgroup.normalizer (inertiaAt K ι) := by
  rw [inertiaAt]
  refine le_trans ?_ (Subgroup.le_normalizer_map _)
  rw [Subgroup.normalizer_eq_top]
  rintro _ ⟨g,rfl⟩
  exact ⟨_,trivial,rfl⟩
theorem isClosed_decompAt : IsClosed (decompAt K ι : Set (GK K)) :=
  (isCompact_range (continuous_resK K ι)).isClosed
public instance : CompactSpace (decompAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_decompAt K ι).isCompact
theorem isClosed_inertiaAt : IsClosed (inertiaAt K ι : Set (GK K)) :=
  (((isClosed_inertia p).preimage continuous_subtype_val).isCompact.image
    (continuous_resK K ι)).isClosed
public instance : CompactSpace (inertiaAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_inertiaAt K ι).isCompact
variable {K} [NumberField K] (v : FinPlace K)
public def pointAt : qbar →+* Qpbar v.resPrime := (exists_finPlace K v).choose
@[simp] theorem finPlace_pointAt : finPlace K (pointAt v) = v :=
  (exists_finPlace K v).choose_spec
public abbrev decompGroup : Subgroup (GK K) := decompAt K (pointAt v)
public abbrev inertiaGroup : Subgroup (GK K) := inertiaAt K (pointAt v)
public abbrev arithFrob : GK K := arithFrobAt K (pointAt v)
end Arith
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.GalLocal ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith.CFT.Char
open Classical
open scoped Local
variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K) (v : FinPlace K)
public def IsUnramified : Prop :=
  inertiaGroup v ≤ χ.ker
public def Split : Prop :=
  decompGroup v ≤ χ.ker
public def atPrime : qbar :=
  if χ.IsUnramified v then χ (arithFrob v) else 0
@[simp] theorem atPrime_ne_zero_iff : χ.atPrime v ≠ 0 ↔ χ.IsUnramified v := by
  simp [atPrime]
variable {χ v}
theorem Split.isUnramified (h : χ.Split v) : χ.IsUnramified v :=
  (inertiaAt_le_decompAt K _).trans h
theorem Split.atPrime_eq_one (h : χ.Split v) : χ.atPrime v = 1 := by
  rw [atPrime, if_pos h.isUnramified]
  exact h (arithFrobAt_mem_decompAt K _)
end Arith.CFT.Char
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith
open Local
variable {K : IntermediateField ℚ ℂ}
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {ι : qbar →+* Qpbar p} {κ : qbar →+* Qpbar q}
theorem arithFrobAt_spec (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar p) : IsGeoFrobK K ι (arithFrobAt K ι)⁻¹ := by
  obtain ⟨g,hg,h⟩ := exists_geoFrobAt K ι
  rw [arithFrobAt, map_inv, inv_inv, isGeoFrobK_iff]
  refine ⟨_, ?_, rfl⟩
  exact Classical.epsilon_spec (p := fun g : localGal K ι => IsGeoFrob (g : GQp p) (resCard K ι))
    ⟨⟨g,hg⟩, h⟩
namespace Local.IsGeoFrobK
variable {g : GK K} (h : IsGeoFrobK K ι g)
include h
lemma mem_decompAt : g ∈ decompAt K ι := by
  obtain ⟨t,-,rfl⟩ := (isGeoFrobK_iff ..).mp h
  exact ⟨_,rfl⟩
lemma iff_inv_mul_mem (t : GK K) :
    IsGeoFrobK K ι t ↔ g⁻¹ * t ∈ inertiaAt K ι := by
  rw [h.iff, inertiaAt, Subgroup.mem_map]
  simp_rw [← eq_inv_mul_iff_mul_eq]
  rfl
lemma inertiaAt_iff (t : GK K) : t ∈ inertiaAt K ι ↔ IsGeoFrobK K ι (g * t) := by
  rw [h.iff_inv_mul_mem, inv_mul_cancel_left]
lemma decompAt_le [NumberField K] {H : Subgroup (GK K)} (hH : IsClosed (H : Set (GK K)))
    (hi : inertiaAt K ι ≤ H) (hg : g ∈ H) : decompAt K ι ≤ H :=
  h.range_le H hH (fun _ ht => hi ⟨_,ht,rfl⟩) hg
end Local.IsGeoFrobK
public def ConjFrob (ι : qbar →+* Qpbar p) (κ : qbar →+* Qpbar q) (σ : GK K) : Prop :=
  ∀ g, IsGeoFrobK K ι g ↔ IsGeoFrobK K κ (MulAut.conj σ g)
variable [NumberField K]
theorem exists_conjFrob (h : finPlace K ι = finPlace K κ) :
    ∃ σ : GK K, ConjFrob ι κ σ := by
  have : p = q := (resPrime_finPlace K ι).symm.trans (h ▸ resPrime_finPlace K κ)
  subst q
  exact ((finPlace_eq_iff ..).mp h.symm).isGeoFrobK
variable (K ι) in
theorem conjFrob_pointAt :
    ∃ σ : GK K, ConjFrob ι (pointAt (finPlace K ι)) σ :=
  exists_conjFrob (finPlace_pointAt _).symm
namespace ConjFrob
variable {σ : GK K} (h : ConjFrob ι κ σ)
include h
omit [NumberField K] in
lemma symm : ConjFrob κ ι σ⁻¹ := by
  intro g
  rw [h _, map_inv, MulAut.apply_inv_self]
omit [NumberField K] in
lemma arith (g : GK K) :
    IsGeoFrobK K ι g⁻¹ ↔ IsGeoFrobK K κ (MulAut.conj σ g)⁻¹ := by
  rw [h _, map_inv]
lemma inertia (t : GK K) :
    t ∈ inertiaAt K ι ↔ MulAut.conj σ t ∈ inertiaAt K κ := by
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι
  rw [hg.inertiaAt_iff, h _, map_mul, ← ((h g).mp hg).inertiaAt_iff]
private lemma decomp_one_way {t : GK K} (ht : t ∈ decompAt K ι) :
    MulAut.conj σ t ∈ decompAt K κ := by
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι
  refine hg.decompAt_le (H := (decompAt K κ).comap (MulAut.conj σ)) ?_ ?_ ?_ ht
  · exact (isClosed_decompAt ..).preimage ((continuous_const.mul continuous_id).mul continuous_const)
  · exact fun t ht => inertiaAt_le_decompAt K κ ((h.inertia t).mp ht)
  · exact ((h g).mp hg).mem_decompAt
lemma decomp (t : GK K) :
    t ∈ decompAt K ι ↔ MulAut.conj σ t ∈ decompAt K κ :=
  ⟨h.decomp_one_way, fun ht => by
    simpa only [map_inv, MulAut.inv_apply_self] using h.symm.decomp_one_way ht⟩
end ConjFrob
omit [NumberField K] in
private lemma normal_test (N : Subgroup (GK K)) [N.Normal]
    {A B : Subgroup (GK K)} {σ : GK K}
    (h : ∀ g, g ∈ A ↔ MulAut.conj σ g ∈ B) : A ≤ N ↔ B ≤ N := by
  have hn : ∀ g, g ∈ N ↔ MulAut.conj σ g ∈ N := by
    exact Subgroup.mem_normalizer_iff.mp (by simp [Subgroup.normalizer_eq_top])
  constructor
  · intro le g hg
    obtain ⟨t,rfl⟩ := (MulAut.conj σ).surjective g
    exact (hn _).mp (le ((h _).mpr hg))
  exact fun le g hg => (hn _).mpr (le ((h _).mp hg))
variable (ι)
lemma decompGroup_le_normal (N : Subgroup (GK K)) [N.Normal] :
    decompGroup (finPlace K ι) ≤ N ↔ decompAt K ι ≤ N := by
  obtain ⟨σ,h⟩ := conjFrob_pointAt K ι
  exact (normal_test N h.decomp).symm
lemma inertiaGroup_le_normal (N : Subgroup (GK K)) [N.Normal] :
    inertiaGroup (finPlace K ι) ≤ N ↔ inertiaAt K ι ≤ N := by
  obtain ⟨σ,h⟩ := conjFrob_pointAt K ι
  exact (normal_test N h.inertia).symm
end Arith
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Unramified ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime]
namespace IsGeoFrob
variable {g : GQp p} {q : ℕ}
theorem inv_apply (hg : IsGeoFrob g q) (x : Qpbar p) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg (g⁻¹ x) (by simpa)
theorem root (hg : IsGeoFrob g q) {x : Qpbar p} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← map_pow, hx, map_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.inv_apply x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)
theorem cp (hg : IsGeoFrob g q) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖(g • x) ^ q - x‖ < 1 := by
  let ι := algebraMap (Qpbar p) ℂ_[p]
  have hd : DenseRange (algebraMap (integers (Qpbar p)) (integers ℂ_[p])) :=
    denseRange_algebraMap_int UniformSpace.Completion.denseRange_coe
  refine hd.induction_on (p := fun y => ‖(g • (y : ℂ_[p])) ^ q - y‖ < 1)
    ⟨x, hx⟩ ?_ ?_
  · simp only [← dist_zero_right]
    change IsClosed ((fun y : integers ℂ_[p] => (g • (y : ℂ_[p])) ^ q - y) ⁻¹' Metric.ball 0 1)
    exact (IsUltrametricDist.isClosed_ball ..).preimage (((continuous_subtype_val.const_smul g).pow q).sub continuous_subtype_val)
  · intro y
    change ‖(g • ι y) ^ q - ι y‖ < _
    rw [← algebraMap_gqp_apply, ← map_pow, ← map_sub, norm_algebraMap']
    exact hg _ y.prop
theorem cp_inv (hg : IsGeoFrob g q) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ • x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg.cp (g⁻¹ • x) (by simpa [norm_smul_cp])
theorem root_cp (hg : IsGeoFrob g q) {x : ℂ_[p]} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ • x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← smul_pow', hx, smul_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.cp_inv x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)
end IsGeoFrob
theorem root_mem_unram {x : Qpbar p} {n : ℕ} (hn : ¬ p ∣ n) (hx : x ^ n = 1) :
    x ∈ unram p :=
  (mem_unram p).mpr fun g hg => by
    simpa using (isGeoFrob_one.mpr ((inertia p).inv_mem hg)).root hn hx
section Norm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
theorem UnramNorm.dvd_of_lt_one (h : UnramNorm p K) {x : integers K} (hx : ‖x‖ < 1) :
    (p : integers K) ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← h.maximalIdeal_eq, mem_maximalIdeal_iff_norm]
variable [FiniteDimensional ℚ_[p] K]
theorem UnramNorm.exists_generator (h : UnramNorm p K) :
    ∃ (n : ℕ) (z : integers K),
      ¬p ∣ n ∧ z ^ n = 1 ∧ Algebra.adjoin ℤ_[p] {z} = ⊤ := by
  have := FiniteDimensional.proper ℚ_[p] K
  have : Finite (res K) := Module.finite_of_finite (res ℚ_[p])
  obtain ⟨a, ha⟩ := IsCyclic.exists_monoid_generator (α := (res K)ˣ)
  obtain ⟨n, z, hn, hz, he⟩ := exists_teich_res p a.ne_zero
  let S := Algebra.adjoin ℤ_[p] {z}
  refine ⟨n, z, hn, hz, top_unique ?_⟩
  change ⊤ ≤ S.toSubmodule
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) ?_
  intro x _
  obtain ⟨y, hy, he⟩ : ∃ y ∈ S, residue _ y = residue _ x := by
    by_cases hx : residue _ x = 0
    · exact ⟨0, S.zero_mem, by rw [hx, map_zero]⟩
    obtain ⟨k, hk⟩ := ha (Units.mk0 _ hx)
    refine ⟨z ^ k, S.pow_mem (Algebra.self_mem_adjoin_singleton ℤ_[p] _) _, ?_⟩
    rw [map_pow, he]
    exact congrArg Units.val hk
  refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, add_sub_cancel ..⟩
  obtain ⟨b, hb⟩ := h.dvd_of_lt_one (residue_eq_iff_norm.mp he.symm)
  rw [hb, ← map_natCast (algebraMap ℤ_[p] (integers K)), ← Algebra.smul_def]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _
end Norm
section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [Algebra.IsAlgebraic ℚ_[p] K]
variable (p) in
theorem exists_finite_int_cover
    (S : Set (integers K)) (hS : S.Finite) :
    ∃ F : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] F ∧
      S ⊆ Set.range (algebraMap (integers F) (integers K)) := by
  let T := Subtype.val '' S
  let F := adjoin ℚ_[p] T
  have : Finite T := hS.image _
  refine ⟨F, finiteDimensional_adjoin (fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral), ?_⟩
  intro x hx
  exact ⟨⟨⟨x, subset_adjoin ℚ_[p] T ⟨x, hx, rfl⟩⟩, x.prop⟩, rfl⟩
theorem UnramNorm.exists_adjoin_cover (h : UnramNorm p K)
    (S : Set (integers K)) (hS : S.Finite) :
    ∃ (n : ℕ) (z : integers K),
      ¬p ∣ n ∧ z ^ n = 1 ∧ S ⊆ Algebra.adjoin ℤ_[p] {z} := by
  obtain ⟨F, hF, hs⟩ := exists_finite_int_cover p S hS
  obtain ⟨n, z, hn, hz, he⟩ := (h.of_extension (K := F)).exists_generator
  let f := IsScalarTower.toAlgHom ℤ_[p] (integers F) (integers K)
  refine ⟨n, f z, hn, by rw [← map_pow, hz, map_one], ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hs hx
  have hl : ⊤ ≤ (Algebra.adjoin ℤ_[p] {f z}).comap f := by
    rw [← he]
    exact Algebra.adjoin_le <| Set.singleton_subset_iff.mpr
      (Algebra.self_mem_adjoin_singleton ℤ_[p] (f z))
  exact hl (show y ∈ (⊤ : Subalgebra ℤ_[p] (integers F)) by trivial)
end
variable {F : IntermediateField ℚ_[p] (Qpbar p)}
theorem UnramNorm.le_unram (h : UnramNorm p F) : F ≤ unram p := by
  let i := IsScalarTower.toAlgHom ℤ_[p] (integers F) (Qpbar p)
  let U := ((unram p).toSubalgebra.restrictScalars ℤ_[p]).comap i
  have hu (x : integers F) : i x ∈ unram p := by
    obtain ⟨n, z, hn, hz, hs⟩ := h.exists_adjoin_cover {x} (Set.finite_singleton x)
    have le : Algebra.adjoin ℤ_[p] {z} ≤ U := by
      refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
      change i z ∈ unram p
      exact root_mem_unram hn (by rw [← map_pow, hz, map_one])
    exact le (hs rfl)
  intro x hx
  obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective (integers F) (⟨x, hx⟩ : F)
  have he' : i a / i b = x := congrArg Subtype.val he
  rw [← he']
  exact (unram p).div_mem (hu a) (hu b)
theorem le_unram_iff :
    F ≤ unram p ↔ inertia p ≤ F.fixingSubgroup :=
  IntermediateField.le_iff_le ..
theorem le_unram_iff_finrank_res [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F := by
  rw [le_unram_iff, ← Subgroup.relIndex_eq_one, ← relIndex_inertia_mul_finrank,
    eq_comm (b := _ * _), mul_eq_right₀ Module.finrank_pos.ne']
variable (p) in
theorem unramNorm_unram : UnramNorm p (unram p) := by
  intro x hx
  let F := ℚ_[p]⟮(x : Qpbar p)⟯
  have le : F ≤ unram p := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.prop)
  have : FiniteDimensional ℚ_[p] F :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have h := unramNorm_of_finrank_res (le_unram_iff_finrank_res.mp le)
  let y : F := ⟨x, mem_adjoin_simple_self ℚ_[p] (x : Qpbar p)⟩
  change ∃ n : ℤ, ‖y‖ = _
  exact h y (fun he => hx (Subtype.ext (congrArg (fun z : F => z.val) he)))
theorem unramNorm_iff : UnramNorm p F ↔ F ≤ unram p := by
  refine ⟨UnramNorm.le_unram, fun h => ?_⟩
  let := inclusionAlgebra h
  exact (unramNorm_unram p).of_extension
theorem localField_le_unram (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p) :
    localField K ι ≤ unram p ↔ inertia p ≤ localGal K ι := by
  rw [le_unram_iff, fixingSubgroup_localField]
theorem eventually_localField_le_unram (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localField K ι ≤ unram p :=
  (eventually_inertia_le K).mono fun _ h ι => (localField_le_unram ..).mpr (h ι)
theorem eventually_mem_unram (x : qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, ι x ∈ unram p := by
  let K := ℚ⟮(x : ℂ)⟯
  have : FiniteDimensional ℚ K :=
    adjoin.finiteDimensional (mem_algebraicClosure_iff.mp x.prop).isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ _
  exact (eventually_localField_le_unram K).mono fun _ h ι =>
    h ι (emb_mem_localField K ι x (mem_adjoin_simple_self ℚ (x : ℂ)))
omit [Fact p.Prime] in
theorem UnramNorm.le_zpow {K : Type*} [NormedField K] (h : UnramNorm p K)
    (hp : 1 < p) {x : K} (n : ℤ) (hx : ‖x‖ < (p : ℝ) ^ (n + 1)) :
    ‖x‖ ≤ (p : ℝ) ^ n := by
  obtain rfl | h0 := eq_or_ne x 0
  · rw [norm_zero]
    positivity
  obtain ⟨m, hm⟩ := h x h0
  have hp : 1 < (p : ℝ) := by exact_mod_cast hp
  rw [hm, zpow_lt_zpow_iff_right₀ hp] at hx
  rw [hm, zpow_le_zpow_iff_right₀ hp]
  omega
theorem norm_le_zpow_of_mem_unram {x : Qpbar p} (h : x ∈ unram p)
    (n : ℤ) (hx : ‖x‖ < (p : ℝ) ^ (n + 1)) :
    ‖x‖ ≤ (p : ℝ) ^ n :=
  (unramNorm_unram p).le_zpow (Fact.out : p.Prime).one_lt (x := ⟨x, h⟩) n hx
theorem residueAction_comm (g h : GQp p) :
    residueAction p g * residueAction p h = residueAction p h * residueAction p g := by
  obtain ⟨f, hf⟩ := exists_geoFrob p
  let ρ := residueAction p
  have hcomm : Commute (ρ f) (ρ h) := by
    have hh := hf.inv_mul_mem_inertia (hf.conj h)
    rw [← ker_residueAction, MonoidHom.mem_ker] at hh
    change ρ _ = 1 at hh
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv,
      inv_mul_eq_one, eq_mul_inv_iff_mul_eq] at hh
  refine closure_minimal ?_ (isClosed_eq
    ((continuous_residueAction p).mul continuous_const)
    (continuous_const.mul (continuous_residueAction p))) (unram_factor_dense hf g)
  rintro _ ⟨n, i, hi, rfl⟩
  rw [← ker_residueAction, MonoidHom.mem_ker] at hi
  change residueAction p (_ * _) * _ = _ * residueAction p (_ * _)
  rw [map_mul, map_pow, hi, mul_one]
  exact hcomm.pow_left n
theorem isGalois_of_le_unram (h : F ≤ unram p) : IsGalois ℚ_[p] F := by
  refine (InfiniteGalois.normal_iff_isGalois _).mp ⟨fun g hg σ => ?_⟩
  have hm : g⁻¹ * (σ * g * σ⁻¹) ∈ inertia p := by
    rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv,
      map_inv, residueAction_comm σ g, mul_inv_cancel_right, inv_mul_cancel]
  rw [← mul_inv_cancel_left g (σ * _ * _)]
  exact mul_mem hg (le_unram_iff.mp h hm)
variable (p)
theorem surjective_res_unram :
    Function.Surjective (algebraMap (res (unram p)) (res (Qpbar p))) := by
  intro x
  apply (mem_residueImage _).mp
  rw [residueImage_eq_fixedField, fixingSubgroup_unram, mem_fixedField_iff]
  rintro _ ⟨g, hg, rfl⟩
  exact mem_inertia.mp hg x
public instance : IsAlgClosed (res (unram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective _ ⟨(algebraMap _ _).injective, surjective_res_unram p⟩).symm
public instance : IsAlgClosed (res (completedUnram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective (algebraMap (res (unram p)) (res (completedUnram p)))
      ⟨(algebraMap (res (unram p)) (res (completedUnram p))).injective,
      surjective_algebraMap_res (denseRange_completed (unram p))⟩)
theorem surjective_res_unram_cp :
    Function.Surjective (algebraMap (res (unram p)) (res ℂ_[p])) := by
  rw [IsScalarTower.algebraMap_eq _ (res (Qpbar p)), RingHom.coe_comp]
  exact Function.Surjective.comp
    (surjective_algebraMap_res (K := Qpbar p) (L := ℂ_[p])
      UniformSpace.Completion.denseRange_coe)
    (surjective_res_unram p)
theorem surjective_res_completedUnram :
    Function.Surjective (algebraMap (res (completedUnram p)) (res ℂ_[p])) := by
  intro x
  obtain ⟨y, rfl⟩ := surjective_res_unram_cp p x
  exact ⟨_, (IsScalarTower.algebraMap_apply _ (res (completedUnram p)) _ y).symm⟩
public instance : IsDiscreteValuationRing (integers (unram p)) :=
  (unramNorm_unram p).dvr
theorem unramNorm_completedUnram : UnramNorm p (completedUnram p) :=
  (unramNorm_unram p).of_dense (denseRange_completed _)
public instance : IsDiscreteValuationRing (integers (completedUnram p)) :=
  (unramNorm_completedUnram p).dvr
variable {p} {q : ℕ} {g : GQp p}
theorem IsGeoFrob.dvd_unram (hg : IsGeoFrob g q) (x : integers (unram p)) :
    (p : integers (unram p)) ∣ g⁻¹ • x - x ^ q :=
  (unramNorm_unram p).dvd_of_lt_one (hg.inv_apply x x.prop)
theorem IsGeoFrob.dvd_completedUnram (hg : IsGeoFrob g q) (x : integers (completedUnram p)) :
    (p : integers (completedUnram p)) ∣ g⁻¹ • x - x ^ q :=
  (unramNorm_completedUnram p).dvd_of_lt_one (hg.cp_inv x x.prop)
theorem smul_unram_of_mem_inertia (hg : g ∈ inertia p) (x : unram p) :
    g • x = x := Subtype.ext ((mem_unram p).mp x.prop g hg)
theorem smul_completedUnram_of_mem_inertia (hg : g ∈ inertia p)
    (x : completedUnram p) : g • x = x := by
  refine (denseRange_completed (unram p)).induction_on x
    (isClosed_eq (continuous_const_smul g) continuous_id) fun y => ?_
  rw [← algebraMap_completed_smul, smul_unram_of_mem_inertia hg]
theorem smul_unram_int_of_mem_inertia (hg : g ∈ inertia p)
    (x : integers (unram p)) : g • x = x :=
  Subtype.ext (smul_unram_of_mem_inertia hg x)
theorem smul_completedUnram_int_of_mem_inertia (hg : g ∈ inertia p)
    (x : integers (completedUnram p)) : g • x = x :=
  Subtype.ext (smul_completedUnram_of_mem_inertia hg x)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Relative ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open IntermediateField Topology
variable {K L M : IntermediateField ℚ ℂ}
public abbrev inc (h : K ≤ L) : K →+* L := (inclusion h).toRingHom
public abbrev incAlg (h : K ≤ L) : Algebra K L := (inc h).toAlgebra
lemma inc_comp_inc (h : K ≤ L) (h' : L ≤ M) :
    (inc h').comp (inc h) = inc (h.trans h') := rfl
lemma tower_inc (h : K ≤ L) (h' : L ≤ M) :
    letI := incAlg h; letI := incAlg h'; letI := incAlg (h.trans h')
    IsScalarTower K L M := by
  let := incAlg h; let := incAlg h'; let := incAlg (h.trans h')
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl
public abbrev GKrel (K L : IntermediateField ℚ ℂ) : Subgroup (GK K) :=
  (GK L).subgroupOf (GK K)
lemma mem_GKrel {g : GK K} : g ∈ GKrel K L ↔ (g : GQ) ∈ GK L := Iff.rfl
lemma isClosed_GKrel : IsClosed (GKrel K L : Set (GK K)) :=
  (isClosed_GK L).preimage continuous_subtype_val
lemma isOpen_GKrel [NumberField L] : IsOpen (GKrel K L : Set (GK K)) :=
  (isOpen_GK L).preimage continuous_subtype_val
lemma map_subtype_GKrel (h : K ≤ L) : (GKrel K L).map (GK K).subtype = GK L :=
  (Subgroup.subgroupOf_map_subtype _ _).trans (inf_eq_left.mpr (GK_antitone h))
lemma GKrel_sup [NumberField L] [NumberField M] :
    GKrel K (L ⊔ M) = GKrel K L ⊓ GKrel K M := by rw [GKrel, GK_sup]; rfl
@[simp] lemma GKrel_self : GKrel K K = ⊤ := by ext; simp
lemma exists_GKrel_eq [NumberField K] (U : Subgroup (GK K)) (hU : IsOpen (U : Set (GK K))) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ GKrel K L = U := by
  obtain ⟨L, hL, h⟩ := exists_GK_eq (U.map (GK K).subtype)
    ((isOpen_GK K).isOpenMap_subtype_val _ hU)
  refine ⟨L, hL, (GK_le_iff _ _).mp ?_, ?_⟩
  · rw [h]; rintro _ ⟨g, -, rfl⟩; exact g.prop
  · rw [GKrel, h]
    exact Subgroup.comap_map_eq_self_of_injective (GK K).subtype_injective _
section Algebraic
variable [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L]
lemma alg_le_qbar : K ≤ qbar :=
  le_algebraicClosure' ℚ ℂ fun x => by
    obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
    refine ⟨p, hp0, ?_⟩
    rw [Polynomial.aeval_def] at hp ⊢
    convert hp using 2
    exact Subsingleton.elim _ _
public abbrev inclAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : K →+* qbar :=
  inc alg_le_qbar
@[simp] lemma coe_inclAlg (x : K) : (inclAlg K x : ℂ) = x := rfl
lemma mem_GK_iff_alg {g : GQ} : g ∈ GK K ↔ ∀ x, g (inclAlg K x) = inclAlg K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x,hx⟩⟩
@[simp] lemma GK_apply_inclAlg (g : GK K) (x : K) :
    (g : GQ) (inclAlg K x) = inclAlg K x := mem_GK_iff_alg.mp g.prop x
omit [Algebra.IsAlgebraic ℚ K] in
lemma GK_le_iff_alg : GK K ≤ GK L ↔ L ≤ K :=
  ⟨fun h x hx =>
    (forall_GK_apply_eq_iff K (x := inclAlg L ⟨x,hx⟩)).mp
      fun _ hg => mem_GK_iff_alg.mp (h hg) _, fun h => GK_antitone h⟩
public abbrev qbAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : Algebra K qbar :=
  incAlg alg_le_qbar
local instance _inst_qbAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : Algebra K qbar := qbAlg K
local instance qbAlg_alg : Algebra.IsAlgebraic K qbar :=
  Algebra.IsAlgebraic.tower_top (K := ℚ) _
local instance qbAlg_galois : IsGalois K qbar :=
  IsGalois.tower_top_of_isGalois ℚ _ _
lemma tower_qb (h : K ≤ L) :
    letI := incAlg h
    IsScalarTower K L qbar := tower_inc h alg_le_qbar
public def GKEquiv (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] :
    GK K ≃* Gal(qbar/K) where
  toFun g :=
    { (g : GQ) with
      commutes' := GK_apply_inclAlg g }
  invFun g := ⟨g.restrictScalars ℚ, mem_GK_iff_alg.mpr g.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
@[simp] lemma GKEquiv_apply (g : GK K) (x : qbar) :
    GKEquiv K g x = (g : GQ) x := rfl
lemma normal_GKrel_iff (h : K ≤ L) :
    letI := incAlg h
    (GKrel K L).Normal ↔ IsGalois K L := by
  let := incAlg h
  let : IsScalarTower K L qbar := tower_qb h
  let f := IsScalarTower.toAlgHom K L qbar
  let e : L ≃ₐ[K] f.fieldRange := AlgEquiv.ofInjectiveField f
  have heq : GKrel K L = f.fieldRange.fixingSubgroup.comap (GKEquiv K).toMonoidHom := by
    ext g
    rw [Subgroup.mem_comap, mem_GKrel, mem_GK_iff_alg, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h _ ⟨x, hx⟩ => hx ▸ h x, fun h x => h _ ⟨x,rfl⟩⟩
  rw [heq, Subgroup.normal_comap_iff_of_surjective (GKEquiv K).surjective,
    InfiniteGalois.normal_iff_isGalois]
  exact e.transfer_galois.symm
variable (h : K ≤ L) [(GKrel K L).Normal]
lemma galoisRel : letI := incAlg h; IsGalois K L :=
  (normal_GKrel_iff h).mp inferInstance
public def restrictRel :
    letI := incAlg h
    GK K →* Gal(L/K) :=
  letI := incAlg h
  letI : IsScalarTower K L qbar := tower_qb h
  letI : IsGalois K L := galoisRel h
  (AlgEquiv.restrictNormalHom L).comp (GKEquiv K).toMonoidHom
lemma restrictRel_surjective : Function.Surjective (restrictRel h) := by
  let := incAlg h
  let : IsScalarTower K L qbar := tower_qb h
  let : IsGalois K L := galoisRel h
  exact (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) qbar).comp (GKEquiv K).surjective
@[simp] lemma inclAlg_restrictRel (g : GK K) (x : L) :
    inclAlg L (restrictRel h g x) = (g : GQ) (inclAlg L x) :=
  letI := incAlg h
  letI : IsScalarTower K L qbar := tower_qb h
  letI : IsGalois K L := galoisRel h
  AlgEquiv.restrictNormal_commutes (GKEquiv K g) L x
@[simp] lemma coe_restrictRel (g : GK K) (x : L) :
    (restrictRel h g x : ℂ) = ((g : GQ) (inclAlg L x) : ℂ) :=
  congrArg Subtype.val (inclAlg_restrictRel h g x)
@[simp] lemma ker_restrictRel : (restrictRel h).ker = GKrel K L := by
  let := incAlg h
  ext g
  rw [mem_GKrel, mem_GK_iff_alg, MonoidHom.mem_ker, AlgEquiv.ext_iff]
  simp_rw [← inclAlg_restrictRel h, (inclAlg L).injective.eq_iff]
  rfl
lemma continuous_restrictRel : Continuous (restrictRel h) := by
  let := incAlg h
  rw [continuous_krull_iff]
  intro x hx g
  have hx' : IsAlgebraic ℚ (inclAlg L x) := Algebra.IsAlgebraic.isAlgebraic _
  filter_upwards [(continuous_subtype_val.tendsto g).eventually
      (eventually_krull_apply_eq hx' (g : GQ))] with i hi
  apply (inclAlg L).injective
  rwa [inclAlg_restrictRel, inclAlg_restrictRel]
set_option synthInstance.maxHeartbeats 200000 in
public def galRelEquiv :
    letI := incAlg h
    GK K ⧸ GKrel K L ≃ₜ* Gal(L/K) := by
  letI := incAlg h
  have : IsGalois K L := galoisRel h
  let f := QuotientGroup.lift (GKrel K L) (restrictRel h) (ker_restrictRel h).ge
  have hb : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_one]
      rintro x hx
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [← ker_restrictRel h]
      exact hx
    · intro g
      obtain ⟨x,rfl⟩ := restrictRel_surjective h g
      exact ⟨x,rfl⟩
  let e := MulEquiv.ofBijective f hb
  have he : Continuous e.toEquiv :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_restrictRel h)
  letI : Algebra.IsIntegral K L := ⟨IsGalois.integral K⟩
  letI : T2Space Gal(L/K) := krullTopology_t2
  exact ⟨e, he, he.homeoOfEquivCompactToT2.symm.continuous⟩
@[simp] lemma galRelEquiv_mk (g : GK K) : galRelEquiv h g = restrictRel h g := rfl
end Algebraic
lemma GKrel_antitone : Antitone (GKrel K) :=
  fun _ _ h => Subgroup.subgroupOf_mono _ (GK_antitone h)
lemma GKrel_le_iff [Algebra.IsAlgebraic ℚ M] (h : K ≤ L) :
    GKrel K L ≤ GKrel K M ↔ M ≤ L :=
  ⟨fun h' => GK_le_iff_alg.mp fun g hg =>
    @h' (⟨g, GK_antitone h hg⟩ : GK K) hg,
    fun h => GKrel_antitone h⟩
lemma index_GKrel [NumberField K] [NumberField L] (h : K ≤ L) :
    letI := incAlg h
    (GKrel K L).index = Module.finrank K L := by
  let := incAlg h
  haveI : Module.Free K L := Module.Free.of_divisionRing _ _
  apply mul_right_cancel₀ (Subgroup.FiniteIndex.index_ne_zero (H := GK K))
  rw [GKrel, ← Subgroup.relIndex, Subgroup.relIndex_mul_index (GK_antitone h),
    index_GK, index_GK, mul_comm, Module.finrank_mul_finrank ℚ]
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Field ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
namespace Char
variable {K L : IntermediateField ℚ ℂ} [NumberField K] (χ : Char (GK K))
public def H : IntermediateField ℚ ℂ :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose
public instance : NumberField χ.H :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.left
lemma le_H : K ≤ χ.H :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.right.left
lemma GKrel_H : GKrel K χ.H = χ.ker :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.right.right
public instance : Algebra K χ.H := incAlg χ.le_H
public instance : (GKrel K χ.H).Normal := by
  rw [χ.GKrel_H]
  infer_instance
public instance : IsGalois K χ.H := galoisRel χ.le_H
lemma finrank_H : Module.finrank K χ.H = orderOf χ := by
  rw [χ.orderOf_eq χ.finiteIndex_ker, ← χ.GKrel_H]
  exact (index_GKrel χ.le_H).symm
lemma H_le_iff (h : K ≤ L) : χ.H ≤ L ↔ GKrel K L ≤ χ.ker := by
  rw [← χ.GKrel_H, GKrel_le_iff h]
lemma H_le_H_iff (ψ : Char (GK K)) : χ.H ≤ ψ.H ↔ ψ.ker ≤ χ.ker := by
  rw [χ.H_le_iff ψ.le_H, ψ.GKrel_H]
section
variable [Algebra.IsAlgebraic ℚ L] [(GKrel K L).Normal] (h : K ≤ L) (h' : χ.H ≤ L)
public def onRel : letI := incAlg h; Gal(L/K) →* qbar :=
  letI := incAlg h
  (QuotientGroup.lift (GKrel K L) χ.toMonoidHom ((χ.H_le_iff h).mp h')).comp
    (galRelEquiv h).symm.toMulEquiv.toMonoidHom
@[simp] lemma onRel_restrictRel (g : GK K) : χ.onRel h h' (restrictRel h g) = χ g := by
  let := incAlg h
  change QuotientGroup.lift _ _ ((χ.H_le_iff h).mp h') ((galRelEquiv h).symm _) = _
  rw [← galRelEquiv_mk h, ContinuousMulEquiv.symm_apply_apply]
  rfl
end
public def onH : Gal(χ.H/K) →* qbar :=
  χ.onRel χ.le_H le_rfl
@[simp] lemma onH_restrictRel (g : GK K) :
    χ.onH (restrictRel χ.le_H g) = χ g :=
  χ.onRel_restrictRel ..
lemma onH_injective : Function.Injective χ.onH := by
  refine (injective_iff_map_eq_one χ.onH).mpr fun s => ?_
  obtain ⟨g, rfl⟩ := restrictRel_surjective χ.le_H s
  rw [onH_restrictRel, ← MonoidHom.mem_ker, ker_restrictRel, GKrel_H]
  exact id
public instance : IsCyclic Gal(χ.H/K) :=
  isCyclic_of_injective_ringHom χ.onH χ.onH_injective
lemma baseChange_H [NumberField L] (h : K ≤ L) :
    (GalChar.baseChange χ h).H = L ⊔ χ.H := by
  have hker : GKrel L (L ⊔ χ.H) = (GalChar.baseChange χ h).ker := by
    rw [GKrel_sup, GKrel_self, top_inf_eq]
    ext g
    change Subgroup.inclusion (GK_antitone h) g ∈ GKrel K χ.H ↔ _
    rw [GKrel_H]
    rfl
  exact le_antisymm (((GalChar.baseChange χ h).H_le_iff le_sup_left).mpr hker.le)
    ((GKrel_le_iff (GalChar.baseChange χ h).le_H).mp (by rw [hker, GKrel_H]))
end Char
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.FieldLocal ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Local
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
lemma Local.relIndex_localGal :
    (localGal L ι).relIndex (localGal K ι) = (finPlace L ι).place.relDeg (inc h) := by
  apply mul_right_cancel₀ (finPlace K ι).deg_pos.ne'
  have hind := Subgroup.relIndex_mul_index (localGal_antitone ι h)
  rw [index_localGal, index_localGal, finrank_localField, finrank_localField] at hind
  rw [hind, mul_comm]
  exact Place.deg_eq (FinPlace.over_ (comap_finPlace ι h))
lemma Local.relIndex_localInertia_eq :
    (localInertia L ι).relIndex (localInertia K ι) = (finPlace L ι).relE (inc h) := by
  apply mul_right_cancel₀ (finPlace K ι).e_pos.ne'
  rw [relIndex_localInertia_of_le ι h, mul_comm]
  exact FinPlace.e_eq (comap_finPlace ι h)
lemma relIndex_GKrel_decompAt :
    (GKrel K L).relIndex (decompAt K ι) = (finPlace L ι).place.relDeg (inc h) := by
  rw [decompAt, ← Subgroup.index_comap]
  exact relIndex_localGal h ι
lemma relIndex_GKrel_inertiaAt :
    (GKrel K L).relIndex (inertiaAt K ι) = (finPlace L ι).relE (inc h) := by
  rw [inertiaAt, ← Subgroup.relIndex_comap]
  change Subgroup.relIndex ((localGal L ι).comap (localGal K ι).subtype) _ = _
  rw [Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype, ← Subgroup.inf_relIndex_left]
  rw [inf_assoc, inf_eq_right.mpr (localGal_antitone ι h)]
  exact relIndex_localInertia_eq h ι
lemma decompAt_le_GKrel_iff :
    decompAt K ι ≤ GKrel K L ↔ (finPlace L ι).place.relDeg (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_decompAt h]
lemma inertiaAt_le_GKrel_iff :
    inertiaAt K ι ≤ GKrel K L ↔ (finPlace L ι).relE (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_inertiaAt h]
variable [(GKrel K L).Normal]
lemma card_map_restrictRel_decompAt :
    Nat.card ((decompAt K ι).map (restrictRel h)) = (finPlace L ι).place.relDeg (inc h) := by
  rw [← Subgroup.relIndex_ker, ker_restrictRel, relIndex_GKrel_decompAt h]
lemma card_map_restrictRel_inertiaAt :
    Nat.card ((inertiaAt K ι).map (restrictRel h)) = (finPlace L ι).relE (inc h) := by
  rw [← Subgroup.relIndex_ker, ker_restrictRel, relIndex_GKrel_inertiaAt h]
lemma map_restrictRel_decompAt :
    letI := incAlg h
    (decompAt K ι).map (restrictRel h) = MulAction.stabilizer Gal(L/K) (finPlace L ι).place := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [MulAction.mem_stabilizer_iff, Place.smul_eq_iff]
    apply Place.ext
    intro x
    rw [Place.abv_comap]
    change (finPlace L ι).abv (restrictRel h σ x) = (finPlace L ι).abv x
    rw [abv_finPlace, abv_finPlace]
    change ‖ι (inclAlg L (restrictRel h σ x))‖ = _
    rw [inclAlg_restrictRel]
    exact (mem_range_resK ..).mp hσ _
  · rw [Place.card_stabilizer, card_map_restrictRel_decompAt]
    exact le_rfl
variable {v : FinPlace K} {w : FinPlace L}
lemma relIndex_GKrel_decompGroup (hw : w.comap (inc h) = v) :
    (GKrel K L).relIndex (decompGroup v) = w.place.relDeg (inc h) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  rw [decompGroup, relIndex_GKrel_decompAt h]
  exact Place.relDeg_eq (FinPlace.over_ (((comap_finPlace _ h).trans
    (finPlace_pointAt v)).trans hw.symm))
lemma relIndex_GKrel_inertiaGroup (hw : w.comap (inc h) = v) :
    (GKrel K L).relIndex (inertiaGroup v) = w.relE (inc h) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  rw [inertiaGroup, relIndex_GKrel_inertiaAt h]
  obtain ⟨σ, hσ⟩ := FinPlace.exists_smul (K := K)
    (((comap_finPlace _ h).trans (finPlace_pointAt v)).trans hw.symm)
  rw [← hσ]
  exact (FinPlace.relE_smul ..).symm
lemma decompGroup_le_GKrel_iff (hw : w.comap (inc h) = v) :
    decompGroup v ≤ GKrel K L ↔ w.place.relDeg (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_decompGroup h hw]
lemma inertiaGroup_le_GKrel_iff (hw : w.comap (inc h) = v) :
    inertiaGroup v ≤ GKrel K L ↔ w.relE (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_inertiaGroup h hw]
end OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Char
variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)
    {v : FinPlace K} {w : FinPlace χ.H}
lemma split_iff_relDeg (hw : w.comap (algebraMap K χ.H) = v) :
    χ.Split v ↔ w.place.relDeg (algebraMap K χ.H) = 1 := by
  rw [Split, ← χ.GKrel_H]
  exact decompGroup_le_GKrel_iff χ.le_H hw
lemma isUnramified_iff_relE (hw : w.comap (algebraMap K χ.H) = v) :
    χ.IsUnramified v ↔ w.relE (algebraMap K χ.H) = 1 := by
  rw [IsUnramified, ← χ.GKrel_H]
  exact inertiaGroup_le_GKrel_iff χ.le_H hw
lemma split_iff_stabilizer (hw : w.comap (algebraMap K χ.H) = v) :
    χ.Split v ↔ MulAction.stabilizer Gal(χ.H/K) w.place = ⊥ := by
  rw [split_iff_relDeg χ hw, ← Place.card_stabilizer]
  exact Subgroup.card_eq_one
lemma split_iff_free (hw : w.comap (algebraMap K χ.H) = v) :
    χ.Split v ↔ ∀ g : Gal(χ.H/K), g • w = w → g = 1 := by
  rw [split_iff_stabilizer χ hw, Subgroup.eq_bot_iff_forall]
  apply forall_congr'
  intro g
  rw [MulAction.mem_stabilizer_iff]
  change Place.fin (g • w) = Place.fin w → _ ↔ _
  rw [Place.fin.injEq]
variable {χ}
lemma IsUnramified.relE (h : χ.IsUnramified v) (hw : w.comap (algebraMap K χ.H) = v) :
    w.relE (algebraMap K χ.H) = 1 :=
  (χ.isUnramified_iff_relE hw).mp h
namespace Split
variable (h : χ.Split v) (hw : w.comap (algebraMap K χ.H) = v)
include h hw
lemma relDeg : w.place.relDeg (algebraMap K χ.H) = 1 :=
  (χ.split_iff_relDeg hw).mp h
lemma relE : w.relE (algebraMap K χ.H) = 1 :=
  h.isUnramified.relE hw
lemma relF : w.relF (algebraMap K χ.H) = 1 := by
  have hd := h.relDeg hw
  rw [FinPlace.relDeg_fin, h.relE hw, one_mul] at hd
  exact hd
lemma stabilizer : MulAction.stabilizer Gal(χ.H/K) w.place = ⊥ :=
  (χ.split_iff_stabilizer hw).mp h
lemma free {g : Gal(χ.H/K)} (hg : g • w = w) : g = 1 :=
  (χ.split_iff_free hw).mp h g hg
lemma mapUnits_normMap (x : w.place.Completionˣ) :
    Place.mapUnits (FinPlace.over_ hw) (Place.normMap (FinPlace.over_ hw) x) = x := by
  rw [Place.mapUnits_normMap, Finset.prod_eq_single 1]
  · exact Place.mapUnits_id ..
  · intro g _ hg
    exact (hg (Subtype.ext ((h.stabilizer hw).le g.property))).elim
  · simp
end Split
end OAI.NumberTheory.Transcendence.Arith.CFT.Char
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper ===
section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
public def UpperNorm : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L], IsOpen ((Idele.normMap (algebraMap K L)).range : Set (Idele K)) →
      (Idele.diag.range ⊔ (Idele.normMap (algebraMap K L)).range).index ≤ Module.finrank K L
public def WeakExistence : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (χ : GalChar K) (ψ : Hecke K),
    (Idele.normMap (algebraMap K χ.H)).range ≤ ψ.ker → ∃ χ' : GalChar K, Match χ' ψ
end OAI.NumberTheory.Transcendence.Arith.CFT
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.GalLift ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {K L M : IntermediateField ℚ ℂ}
  [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L] [Algebra.IsAlgebraic ℚ M]
public def GalLift (g : GQ) (i : K →+* L) : Prop :=
  ∀ x, inclAlg L (i x) = g (inclAlg K x)
lemma exists_galLift (i : K →+* L) : ∃ g, GalLift g i := by
  let := qbAlg K
  let := qbAlg L
  let j : K →ₐ[ℚ] L := { i with commutes' := fun _ => by simp }
  exact ⟨AlgEquiv.ofBijective (j.liftNormal qbar) (AlgHom.normal_bijective ..),
    fun x => (j.liftNormal_commutes qbar x).symm⟩
namespace GalLift
variable {g g' : GQ} {i : K →+* L}
lemma one (h : K ≤ L) : GalLift 1 (inc h) := fun _ => rfl
lemma incl_iff (h : K ≤ L) : GalLift g (inc h) ↔ g ∈ GK K := by
  rw [mem_GK_iff_alg]
  exact forall_congr' fun _ => eq_comm
lemma restrictRel (h : K ≤ L) [(GKrel K L).Normal] (g : GK K) :
    GalLift (g : GQ) (OAI.NumberTheory.Transcendence.restrictRel h g : L →+* L) :=
  inclAlg_restrictRel h g
lemma mul {j : L →+* M} (h' : GalLift g' j) (h : GalLift g i) :
    GalLift (g' * g) (j.comp i) := by
  intro x
  rw [RingHom.comp_apply, h', h]
  rfl
lemma symm {e : K ≃+* L} (h : GalLift g e.toRingHom) :
    GalLift g⁻¹ e.symm.toRingHom := by
  intro x
  apply g.injective
  rw [← h]
  simp
lemma iff_mem (h : GalLift g i) : GalLift g' i ↔ g⁻¹ * g' ∈ GK K := by
  rw [mem_GK_iff_alg]
  unfold GalLift
  simp_rw [show ∀ x, inclAlg L (i x) = _ from h]
  exact forall_congr' fun _ => eq_comm.trans (g.symm.injective.eq_iff.symm.trans (by simp))
lemma pull_mem (h : GalLift g i) (σ : GK L) :
    g⁻¹ * (σ : GQ) * g ∈ GK K := by
  rw [mul_assoc, ← h.iff_mem]
  exact ((incl_iff (le_refl L)).mpr σ.prop).mul h
public def pull (h : GalLift g i) : GK L →ₜ* GK K where
  toFun σ := ⟨_, h.pull_mem σ⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by fun_prop
@[simp] lemma coe_pull (h : GalLift g i) (σ : GK L) :
    (h.pull σ : GQ) = g⁻¹ * σ * g := rfl
lemma pull_injective (h : GalLift g i) : Function.Injective h.pull := by
  intro _ _ h
  apply Subtype.ext
  simpa using congrArg Subtype.val h
lemma pull_one (h : K ≤ L) (σ : GK L) :
    (one h).pull σ = Subgroup.inclusion (GK_antitone h) σ :=
  Subtype.ext (by simp)
lemma pull_mul {j : L →+* M} (h' : GalLift g' j) (h : GalLift g i) (σ : GK M) :
    (h'.mul h).pull σ = h.pull (h'.pull σ) :=
  Subtype.ext (by simp [mul_assoc])
lemma pull_symm {e : K ≃+* L} (h : GalLift g e.toRingHom) (σ : GK K) :
    h.pull (h.symm.pull σ) = σ :=
  Subtype.ext (by simp [mul_assoc])
lemma exists_conj_pull (h : GalLift g i) (h' : GalLift g' i) :
    ∃ τ, ∀ σ, h'.pull σ = τ⁻¹ * h.pull σ * τ := by
  refine ⟨⟨_, h.iff_mem.mp h'⟩, fun σ => Subtype.ext ?_⟩
  simp [mul_assoc]
end GalLift
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.GalLift ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.GalLift
open Arith Local
variable {K L : IntermediateField ℚ ℂ} {σ : GQ} {i : K →+* L} {p : ℕ} [Fact p.Prime]
  (ι : qbar →+* Qpbar p)
section Algebraic
variable [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L]
lemma localGal_le (h : GalLift σ i) :
    localGal L ι ≤ localGal K (ι.comp σ.toRingHom) := by
  intro g hg
  rw [mem_localGal, resQ_pre]
  exact h.pull_mem ⟨_,hg⟩
lemma pull_resK (h : GalLift σ i) (g : localGal L ι) :
    h.pull (resK L ι g) =
      resK K (ι.comp σ.toRingHom) (Subgroup.inclusion (h.localGal_le ι) g) := by
  ext : 1
  simp only [coe_pull, coe_resK, resQ_pre, Subgroup.coe_inclusion]
end Algebraic
variable [NumberField K] [NumberField L]
lemma comap_finPlace (h : GalLift σ i) :
    (finPlace L ι).comap i = finPlace K (ι.comp σ.toRingHom) := by
  apply FinPlace.abv_injective
  apply AbsoluteValue.ext
  intro x
  rw [FinPlace.abv_comap, abv_finPlace, abv_finPlace]
  change ‖ι (inclAlg L (i x))‖ = _
  rw [h]
  rfl
end OAI.NumberTheory.Transcendence.GalLift
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.BaseChange ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter NumberField Local Place
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] {χ : GalChar K}
  {ψ : Hecke K} {i : K →+* L} {σ : GQ}
lemma FrobMatch.pull {p : ℕ} [Fact p.Prime] (hi : GalLift σ i) (ι : qbar →+* Qpbar p)
    (h : FrobMatch χ ψ (ι.comp σ.toRingHom)) :
    FrobMatch (χ.comp hi.pull hi.pull.continuous) (ψ.baseChange i) ι := by
  intro g hg x hx
  obtain ⟨s,hs,he⟩ := (isGeoFrobK_iff ..).mp hg
  have hv := hi.comap_finPlace ι
  change χ (hi.pull g) = _
  rw [show g = (resK L ι s)⁻¹ by simp [he], map_inv, hi.pull_resK,
    Hecke.component_baseChange ψ ((comap_fin ..).trans (congrArg fin hv))]
  have hc : resCard L ι =
      resCard K (ι.comp σ.toRingHom) ^ (finPlace L ι).relF i := by
    rw [resCard_eq_absNorm, resCard_eq_absNorm]
    exact FinPlace.absNorm_relF hv
  rw [hc] at hs
  exact h.at_frob_pow' (g := Subgroup.inclusion (hi.localGal_le ι) s) (n := (finPlace L ι).relF i)
    (by rw [Subgroup.coe_inclusion]; exact hs)
    (by rw [FinPlace.ord_normMap, hx, mul_one])
lemma Match.pull (h : Match χ ψ) (hi : GalLift σ i) :
    Match (χ.comp hi.pull hi.pull.continuous) (ψ.baseChange i) := by
  rw [match_iff_frobMatch] at h ⊢
  filter_upwards [h] with p hp ι
  exact FrobMatch.pull hi ι (hp _)
lemma Match.baseChange (h : Match χ ψ) (hi : K ≤ L) :
    Match (χ.baseChange hi) (ψ.baseChange (inc hi)) := by
  convert h.pull (GalLift.one hi) using 1
  refine Char.ext fun g => ?_
  change χ (Subgroup.inclusion (GK_antitone hi) g) = χ ((GalLift.one hi).pull g)
  rw [GalLift.pull_one]
lemma GalChar.hecke_baseChange [Reciprocity] (χ : GalChar K) (hi : K ≤ L) :
    (χ.baseChange hi).hecke = χ.hecke.baseChange (inc hi) :=
  (match_iff ..).mp (χ.match_hecke.baseChange hi)
lemma Match.trivial_norm (h : Match χ ψ) (hi : K ≤ L) (hk : GKrel K L ≤ χ.ker) :
    (Idele.normMap (inc hi)).range ≤ ψ.ker := by
  have he : χ.baseChange hi = 1 :=
    Char.ext fun g => hk (show Subgroup.inclusion (GK_antitone hi) g ∈ GKrel K L from g.prop)
  exact (ψ.baseChange_eq_one _).mp ((h.baseChange hi).eq_right (he.symm ▸ Match.one))
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.NormCharacter ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter NumberField Place Local
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
lemma inc_over (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    Place.comap (inc h) (fin (finPlace L ι)) = fin (finPlace K ι) :=
  FinPlace.over_ (comap_finPlace ι h)
lemma relF_of_frob (h : K ≤ L) {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) (hm : (g : GQ) ∈ GK L) :
    (finPlace L ι).relF (inc h) = 1 := by
  have he := hg.resDeg_eq h (inv_mem hm)
  have hv : FinPlace.comap (inc h) (finPlace L ι) = finPlace K ι := comap_finPlace ι h
  rw [resDeg_eq_f, resDeg_eq_f, FinPlace.f_eq hv] at he
  exact (mul_eq_left₀ (finPlace K ι).f_pos.ne').mp he
lemma Match.trivial_left (lo : NormBound) {χ : GalChar K} (h : Match χ 1) : χ = 1 := by
  have hb := lo K χ.H
  suffices he : Idele.diag.range ⊔ (Idele.normMap (algebraMap K χ.H)).range = ⊤ by
    have := hb.index.2
    rwa [he, Subgroup.index_top, Nat.dvd_one, χ.finrank_H, orderOf_eq_one_iff] at this
  apply Idele.eq_top_of_uniformizers (Subgroup.isOpen_mono le_sup_right hb.isOpen) le_sup_left
  rw [match_iff_frobMatch] at h
  rw [eventually_finPlace]
  filter_upwards [h] with p hp ι
  specialize hp ι
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have hm : g ∈ GKrel K χ.H := by
    rw [Char.GKrel_H, Char.mem_ker, hp g hg _ (finPlace K ι).ord_uniformizer]
    simp
  refine ⟨normMap (inc_over χ.le_H ι) (finPlace χ.H ι).uniformizer, ?_,
    Subgroup.mem_sup_right ?_⟩
  · rw [FinPlace.ord_normMap, relF_of_frob χ.le_H hg hm]; simp
  · exact ⟨_,Idele.normMap_single (inc_over χ.le_H ι) _⟩
lemma Match.eq_left {χ χ' : GalChar K} {ψ} (h : Match χ ψ) (h' : Match χ' ψ)
    (lo : NormBound) : χ = χ' :=
  div_eq_one.mp ((div_self' ψ ▸ h.div h').trivial_left lo)
lemma Match.order_eq {χ : GalChar K} {ψ} (h : Match χ ψ) (lo : NormBound) :
    _root_.orderOf χ = _root_.orderOf ψ := by
  apply Nat.dvd_antisymm <;> apply orderOf_dvd_of_pow_eq_one
  · exact (pow_orderOf_eq_one ψ ▸ h.pow (_root_.orderOf ψ)).trivial_left lo
  · exact (pow_orderOf_eq_one χ ▸ h.pow (_root_.orderOf χ)).eq_right Match.one
namespace Descent
public def norms (χ : GalChar K) : Subgroup (Idele K) :=
  Idele.diag.range ⊔ (Idele.normMap (inc χ.le_H)).range
public def ann (χ : GalChar K) := Hecke.ann (norms χ)
variable {χ : GalChar K} {ψ η : Hecke K}
lemma mem_ann :
    ψ ∈ ann χ ↔ ψ.baseChange (inc χ.le_H) = 1 := by
  rw [ann, Hecke.mem_ann, norms, sup_le_iff, and_iff_right ψ.le_ker_diag,
    Hecke.baseChange_eq_one]
lemma matched_mem (h : Match χ ψ) : ψ ∈ ann χ :=
  mem_ann.mpr ((ψ.baseChange_eq_one _).mpr (h.trivial_norm _ χ.GKrel_H.le))
lemma ann_baseChange (h : ψ ∈ ann χ) (hL : K ≤ L) :
    ψ.baseChange (inc hL) ∈ ann (χ.baseChange hL) := by
  have hl : χ.H ≤ (χ.baseChange hL).H := by rw [Char.baseChange_H]; exact le_sup_right
  rw [mem_ann, ← Hecke.baseChange_comp,
    show (inc (χ.baseChange hL).le_H).comp (inc hL) = (inc hl).comp (inc χ.le_H) from rfl,
    Hecke.baseChange_comp, mem_ann.mp h]
  exact map_one (Hecke.baseChangeHom _)
public class Counts : Prop where
  lo : NormBound
  hi : UpperNorm
lemma Counts.assemblyStep (lo : NormBound) (hi : UpperNorm) : Counts := ⟨lo,hi⟩
variable [Counts]
lemma ann_card (χ : GalChar K) : Nat.card (ann χ) = orderOf χ := by
  have hb := Counts.lo K χ.H
  have hi : (norms χ).index ≤ _ := Counts.hi K χ.H hb.isOpen
  have : (norms χ).FiniteIndex := ⟨hb.index.1⟩
  have ho : IsOpen ((norms χ) : Set (Idele K)) := Subgroup.isOpen_mono le_sup_right hb.isOpen
  rw [ann, Hecke.card_ann ho le_sup_left, ← Char.finrank_H]
  exact hi.antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hb.index.1) hb.index.2)
lemma finite_ann (χ : GalChar K) : Finite (ann χ) :=
  (Nat.card_pos_iff.mp ((ann_card χ).symm ▸ χ.orderOf_pos)).2
lemma exists_match_pow (hψ : ψ ∈ ann χ) (h : Match χ η) :
    ∃ k : ℕ, Match (χ ^ k) ψ := by
  have := finite_ann χ
  let e : ann χ := ⟨η,matched_mem h⟩
  have he : orderOf e = Nat.card (ann χ) := by
    rw [ann_card, ← orderOf_injective (ann χ).subtype (ann χ).subtype_injective]
    exact (h.order_eq Counts.lo).symm
  have hall : Subgroup.zpowers e = ⊤ := Subgroup.eq_top_of_card_eq _ (by rwa [Nat.card_zpowers])
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr
    (hall.ge (Subgroup.mem_top ⟨ψ,hψ⟩))
  rw [← show η ^ n = ψ from congrArg Subtype.val hn]
  exact ⟨n,h.pow n⟩
end Descent
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.Density ===
section
noncomputable section
open Filter Topology Set NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith.PrimeDensity
open CFT
universe u
variable {K : Type u} [Field K] [NumberField K]
public def weight (s : ℝ) (v : FinPlace K) : ℝ :=
  (v.asIdeal.absNorm : ℝ) ^ (-s)
public structure HasMean (f : FinPlace K → ℂ) (x : ℂ) : Prop where
  summable {s : ℝ} : 1 < s → Summable (fun v => f v * weight s v)
  tendsto : Tendsto (fun s => (∑' v, f v * weight s v) / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 x)
lemma summable_weight {s : ℝ} (hs : 1 < s) :
    Summable (weight (K := K) s) :=
  FinPlace.summable_absNorm K hs
private lemma q_ge (v : FinPlace K) : 2 ≤ (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v : 1 < v.asIdeal.absNorm)
private lemma q_pos (v : FinPlace K) : 0 < (v.asIdeal.absNorm : ℝ) :=
  lt_of_lt_of_le (by norm_num) (q_ge v)
lemma weight_pos (s : ℝ) (v : FinPlace K) : 0 < weight s v :=
  Real.rpow_pos_of_pos (q_pos v) _
lemma weight_anti (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    weight s v ≤ weight t v :=
  Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) (q_ge v)) (neg_le_neg h)
private lemma weight_cont (v : FinPlace K) :
    Continuous (weight · v) :=
  continuous_const.rpow continuous_id'.neg (fun _ => Or.inl (q_pos v).ne')
namespace HasMean
variable {f g : FinPlace K → ℂ} {x y : ℂ}
lemma unique (hf : HasMean f x) (hg : HasMean f y) : x = y :=
  tendsto_nhds_unique hf.tendsto hg.tendsto
lemma zero : HasMean (fun _ : FinPlace K => (0 : ℂ)) 0 := by
  constructor
  · simp
  · simp
lemma add (hf : HasMean f x) (hg : HasMean g y) :
    HasMean (fun v => f v + g v) (x + y) := by
  constructor
  · intro s hs
    simp_rw [add_mul]
    exact (hf.summable hs).add (hg.summable hs)
  · refine (hf.tendsto.add hg.tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp_rw [add_mul, (hf.summable hs).tsum_add (hg.summable hs), add_div]
lemma const_mul (hf : HasMean f x) (c : ℂ) :
    HasMean (fun v => c * f v) (c * x) := by
  constructor
  · intro s hs
    simp_rw [mul_assoc]
    exact (hf.summable hs).mul_left _
  · simpa only [mul_assoc, tsum_mul_left, mul_div_assoc] using hf.tendsto.const_mul c
lemma sum {ι : Type*} (t : Finset ι)
    {F : ι → FinPlace K → ℂ} {L : ι → ℂ}
    (h : ∀ i ∈ t, HasMean (F i) (L i)) :
    HasMean (fun v => ∑ i ∈ t, F i v) (∑ i ∈ t, L i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (zero (K := K))
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
end HasMean
private lemma approach_one : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
lemma scale_tendsto : Tendsto (fun s : ℝ => - Real.log (s - 1)) (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using approach_one.sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with s hs using (sub_pos.mpr (show 1 < s from hs) : 0 < s - 1)
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h)
private lemma div_scale {F : ℝ → ℂ} {c : ℂ} (h : Tendsto F (𝓝[>] 1) (𝓝 c)) :
    Tendsto (fun s => F s / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 0) := by
  simpa only [Function.comp_def, div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_zero,
    mul_zero] using h.mul (tendsto_inv_atTop_zero.comp scale_tendsto).ofReal
private lemma weight_bound (z : ℂ) (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    ‖z * weight s v‖ ≤ ‖z * weight t v‖ := by
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ v).le]
  exact mul_le_mul_of_nonneg_left (weight_anti _ h) (norm_nonneg _)
lemma hasMean_zero {f : FinPlace K → ℂ}
    (h : Summable (fun v => f v * weight 1 v)) :
    HasMean f 0 := by
  constructor
  · intro s hs
    exact h.norm.of_norm_bounded fun v => weight_bound _ _ hs.le
  · refine div_scale (c := ∑' v, f v * weight 1 v) ?_
    refine tendsto_tsum_of_dominated_convergence h.norm (fun v => ?_) ?_
    · exact tendsto_const_nhds.mul (((weight_cont v).tendsto 1).comp approach_one).ofReal
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun _ => weight_bound _ _ (le_of_lt hs)
lemma HasMean.of_sub {f g : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x)
    (h' : Summable (fun v => (g v - f v) * weight 1 v)) :
    HasMean g x := by
  simpa using (hasMean_zero (f := fun v => g v - f v) h').add h
lemma HasMean.congr {f g : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x)
    (h' : f =ᶠ[cofinite] g) :
    HasMean g x := by
  apply h.of_sub
  apply summable_zero.of_norm_bounded_eventually
  filter_upwards [h'] with _ hv
  simp [hv]
lemma HasMean.frequently {f : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x) (hx : x ≠ 0) :
    ∃ᶠ v in cofinite, f v ≠ 0 := by
  by_contra! hf
  exact hx ((h.congr hf).unique HasMean.zero)
lemma pullback_bound (L : Type*) [Field L] [NumberField L] [Algebra K L]
    {f : FinPlace K → ℝ} (hn : ∀ v, 0 ≤ f v) (hf : Summable f) :
    let g := f ∘ FinPlace.comap (algebraMap K L)
    Summable g ∧ ∑' w, g w ≤ Module.finrank K L * ∑' v, f v := by
  intro g
  let i := algebraMap K L
  let e := Equiv.sigmaFiberEquiv (FinPlace.comap i)
  let F v := ∑' w : FinPlace.Above i v, g w
  have h (v : FinPlace K) : F v ≤ Module.finrank K L * f v := by
    unfold F
    simp_rw [show ∀ w : FinPlace.Above i v, g w = f v from fun w => congrArg f w.prop]
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    apply mul_le_mul_of_nonneg_right _ (hn _)
    rw [Nat.cast_le, Fintype.card_congr (FinPlace.aboveEquiv i v),
      ← Place.sum_relDeg K L (Place.fin v), ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => Place.relDeg_pos ..
  have hs : Summable F :=
    (hf.mul_left _).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hn _) h
  have hg : Summable (fun x => g (e x)) :=
    (summable_sigma_of_nonneg (fun _ => hn _)).mpr ⟨fun _ => (hasSum_fintype _).summable, hs⟩
  refine ⟨e.summable_iff.mp hg, ?_⟩
  rw [← e.tsum_eq g, hg.tsum_sigma, ← tsum_mul_left]
  exact hs.tsum_le_tsum h (hf.mul_left _)
lemma HasMean.degreeOne {f : FinPlace K → ℂ} {x : ℂ}
    (h : HasMean f x) (hb : ∀ w, ‖f w‖ ≤ 1) :
    HasMean (fun w => if w.deg = 1 then f w else 0) x := by
  let i := algebraMap ℚ K
  apply h.of_sub
  refine (pullback_bound K (K := ℚ) (fun v => (weight_pos 2 v).le)
    (summable_weight (by norm_num))).1.of_norm_bounded_eventually ?_
  filter_upwards [FinPlace.eventually_relE i] with w he
  let v := w.comap i
  change _ ≤ weight 2 v
  split_ifs with hd
  · simpa using (weight_pos 2 v).le
  rw [zero_sub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ _).le]
  refine le_trans (mul_le_of_le_one_left (weight_pos _ _).le (hb _)) ?_
  have hdeg : w.deg = w.relF i := by
    change (Place.fin w).deg = _
    rw [Place.deg_eq (FinPlace.over_ (i := i) rfl), Place.rat_deg, one_mul,
      FinPlace.relDeg_fin, he, one_mul]
  have hl : 2 ≤ w.relF i := by
    rw [← hdeg]
    exact lt_of_le_of_ne (show 1 ≤ w.deg from w.deg_pos) (Ne.symm hd)
  rw [weight, weight, FinPlace.absNorm_relF (show w.comap i = v from rfl), Nat.cast_pow,
    ← Real.rpow_natCast_mul (q_pos v).le, mul_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) (q_ge v))
    (neg_le_neg (by exact_mod_cast hl))
open Complex in
private lemma log_limit {F : ℝ → ℂ} {a : ℝ} (hc : ContinuousOn F (Ioi a)) {z : ℂ}
    (hz : z ≠ 0) (h : Tendsto (fun s => exp (F s)) (𝓝[>] a) (𝓝 z)) :
    ∃ c, Tendsto F (𝓝[>] a) (𝓝 c) := by
  let u s := exp (F s) / z
  have h1 : Tendsto u (𝓝[>] a) (𝓝 1) := by simpa [hz] using h.div_const z
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h1 (isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  let g s := F s - log (u s)
  have cg : ContinuousOn g (Ioo a b) :=
    let fc := hc.mono (Ioo_subset_Ioi_self : Ioo a b ⊆ _)
    fc.sub ((fc.cexp.div_const _).clog fun _ hs => hb hs)
  have sub : g '' Ioo a b ⊆ exp ⁻¹' {z} := by
    rintro _ ⟨s, -, rfl⟩
    change exp (F s - log (exp (F s) / z)) = z
    rw [exp_sub, exp_log (div_ne_zero (exp_ne_zero _) hz), div_div_cancel₀ (exp_ne_zero _)]
  have singleton := (countable_singleton z).preimage_cexp.isTotallyDisconnected _
    sub (isPreconnected_Ioo.image _ cg)
  change a < b at hab
  obtain ⟨s₀, hs₀⟩ := nonempty_Ioo.mpr hab
  refine ⟨_, ((h1.clog one_mem_slitPlane).add_const (g s₀)).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hab] with s hs
  rw [singleton (mem_image_of_mem _ hs₀) (mem_image_of_mem _ hs)]
  simp [g]
open Complex in
private lemma log_order_limit {F E : ℝ → ℂ} (hc : ContinuousOn F (Ioi 1))
    {c : ℂ} (he : Tendsto E (𝓝[>] 1) (𝓝 c)) {L : ℂ → ℂ} (hL : MeromorphicAt L 1)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = ↑(-m))
    (h : ∀ s : ℝ, 1 < s → exp (F s) = L s * exp (E s)) :
    Tendsto (fun s => F s / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 m) := by
  obtain ⟨g, cg, nz, hg⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  let G s := F s + m * (Real.log (s - 1) : ℂ)
  have cG : ContinuousOn G (Ioi 1) :=
    hc.add (continuousOn_const.mul
      (continuous_ofReal.comp_continuousOn ((continuousOn_id.sub continuousOn_const).log
        fun _ hs => (sub_pos.mpr hs).ne')))
  have hG : Tendsto (fun s => exp (G s)) (𝓝[>] 1) (𝓝 (g 1 * exp c)) := by
    have t : Tendsto (ofReal) (𝓝[>] 1) (𝓝 1) := by simpa using approach_one.ofReal
    have u : Tendsto (ofReal) (𝓝[>] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨t, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      simpa using hs.ne'
    refine ((cg.continuousAt.tendsto.comp t).mul he.cexp).congr' ?_
    filter_upwards [self_mem_nhdsWithin, u.eventually hg] with s (hs : 1 < s) hgs
    dsimp [G]
    rw [exp_add, h s hs, hgs, smul_eq_mul, exp_int_mul,
      ← ofReal_exp, Real.exp_log (sub_pos.mpr hs), ofReal_sub, ofReal_one, zpow_neg]
    have nzs : ((s : ℂ) - 1) ^ m ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (sub_pos.mpr hs).ne')
    field_simp
  obtain ⟨_, lim⟩ := log_limit cG (mul_ne_zero nz (exp_ne_zero _)) hG
  rw [← zero_add (m : ℂ)]
  refine ((div_scale lim).add_const _).congr' ?_
  filter_upwards [scale_tendsto.eventually (eventually_gt_atTop 0)] with s hs
  have nne : ((- Real.log (s - 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  rw [div_add' _ _ _ nne, ofReal_neg]
  unfold G
  ring
section
open Complex
variable (ψ : Hecke K)
private def term (s : ℝ) (v : FinPlace K) : ℂ :=
  (ψ.euler v : ℂ) * weight s v
private def error (s : ℝ) (v : FinPlace K) : ℂ :=
  log (1 - term ψ s v) + term ψ s v
private lemma term_bound (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    ‖term ψ s v‖ ≤ weight t v := by
  rw [term, norm_mul, norm_real, Real.norm_of_nonneg (weight_pos _ _).le]
  exact (mul_le_of_le_one_left (weight_pos _ _).le (ψ.norm_euler_le v)).trans (weight_anti _ h)
private lemma term_bound_half (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    ‖term ψ s v‖ ≤ 1 / 2 := by
  refine (term_bound ψ v hs).trans ?_
  rw [weight, Real.rpow_neg_one, one_div]
  exact inv_anti₀ (by norm_num) (q_ge v)
private lemma term_cont (v : FinPlace K) : Continuous (term ψ · v) :=
  continuous_const.mul (continuous_ofReal.comp (weight_cont v))
private lemma sum_term_cont : ContinuousOn (fun s => ∑' v, term ψ s v) (Ioi 1) := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := exists_between (show 1 < s from hs)
  apply tendsto_nhdsWithin_of_tendsto_nhds
  exact tendsto_tsum_of_dominated_convergence (summable_weight ht)
    (fun v => (term_cont ψ v).tendsto s)
    ((eventually_ge_nhds hts).mono fun _ h v => term_bound ψ v h)
private lemma error_bound (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    ‖error ψ s v‖ ≤ weight 2 v := by
  have h := term_bound_half ψ v hs
  have hlog := norm_log_one_add_sub_self_le (z := -(term ψ s v)) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add] at hlog
  calc
    _ ≤ _ := hlog
    _ ≤ weight 1 v ^ 2 * (1 / 2 : ℝ)⁻¹ / 2 := by
      have h1 := term_bound ψ v hs
      have hw := weight_pos 1 v
      have h2 : (1 / 2 : ℝ) ≤ 1 - ‖term ψ s v‖ := by linarith
      gcongr
    _ = _ := by
      rw [weight, weight, ← Real.rpow_mul_natCast (q_pos v).le]
      norm_num
private lemma slit (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    1 - term ψ s v ∈ slitPlane := by
  left
  simp only [sub_re, one_re, sub_pos]
  exact lt_of_le_of_lt ((re_le_norm _).trans (term_bound_half ψ v hs)) (by norm_num)
private lemma sum_error_tendsto :
    Tendsto (fun s => ∑' v, error ψ s v) (𝓝[>] 1) (𝓝 (∑' v, error ψ 1 v)) := by
  refine tendsto_tsum_of_dominated_convergence (summable_weight (show (1 : ℝ) < 2 by norm_num))
    (fun v => ?_) ?_
  · have h := ((term_cont ψ v).tendsto 1).comp approach_one
    exact ((tendsto_const_nhds.sub h).clog (slit ψ v le_rfl)).add h
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s) v using error_bound ψ v hs.le
variable [Thesis.LTheory.{u}]
lemma hasMean_euler :
    HasMean (fun v => (ψ.euler v : ℂ)) (if ψ = 1 then 1 else 0) := by
  have ht {s : ℝ} (hs : 1 < s) : Summable (term ψ s) :=
    (summable_weight hs).of_norm_bounded fun v => term_bound ψ v le_rfl
  refine ⟨ht, ?_⟩
  let m : ℤ := if ψ = 1 then 1 else 0
  have hm : meromorphicOrderAt (ψ.L ∅) 1 = ↑(-m) := by
    rw [ψ.L_order_one]; unfold m; split <;> simp
  rw [show (if ψ = 1 then (1 : ℂ) else 0) = m by simp [m]]
  refine log_order_limit (sum_term_cont ψ) (sum_error_tendsto ψ)
    (ψ.L_meromorphicAt _ _) hm ?_
  intro s hs
  have he : Summable (error ψ s) :=
    (summable_weight (show (1 : ℝ) < 2 by norm_num)).of_norm_bounded fun v =>
      error_bound ψ v hs.le
  refine (ht hs).hasSum.cexp.unique ?_
  have euler := ψ.L_empty_hasProd (show 1 < (s : ℂ).re from hs)
  convert! euler.mul he.hasSum.cexp using 1
  funext v
  simp only [Function.comp_apply, error]
  have heq : ψ.eulerDen v s = 1 - term ψ s v := by
    rw [Hecke.eulerDen, term, weight, ofReal_cpow (q_pos v).le,
      ofReal_natCast, ofReal_neg]
  have hn := slitPlane_ne_zero (slit ψ v hs.le)
  rw [heq, exp_add, exp_log hn, inv_mul_cancel_left₀ hn]
end
private lemma avg_char {A : Type*} [Group A] [Fintype A] (t u : A →* qbar) :
    (Fintype.card A : qbar)⁻¹ * ∑ a, (t a)⁻¹ * u a =
      if ∀ a, u a = t a then 1 else 0 := by
  have hn (a : A) : t a ≠ 0 := (t.toHomUnits a).ne_zero
  split_ifs with h
  · simp [h, hn]
  obtain ⟨b, hb⟩ := not_forall.mp h
  suffices ∑ a, (t a)⁻¹ * u a = 0 by rw [this, mul_zero]
  by_contra hne
  have eq : (t b)⁻¹ * u b = 1 := by
    refine mul_right_cancel₀ hne ?_
    rw [one_mul, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft b) (fun a => (t a)⁻¹ * u a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Equiv.coe_mulLeft, map_mul, map_mul, mul_inv_rev]
    ring
  exact hb ((inv_mul_eq_one₀ (hn b)).mp eq).symm
public def varpi (v : FinPlace K) : Idele K :=
  Idele.single (Place.fin v) v.uniformizer
variable [Thesis.LTheory.{u}]
lemma hasMean_one : HasMean (fun _ : FinPlace K => 1) 1 := by
  simpa [Hecke.euler_one] using hasMean_euler (1 : Hecke K)
lemma hasMean_varpi (ψ : Hecke K) :
    HasMean (fun v => (ψ (varpi v) : ℂ)) (if ψ = 1 then 1 else 0) := by
  apply (hasMean_euler ψ).congr
  filter_upwards [ψ.eventually_unramified] with _ hv
  rw [hv.euler_eq]
  rfl
theorem orthogonality {A : Type*} [Group A] [Finite A] (ψ : A →* Hecke K)
    (hinj : Function.Injective ψ) (t : A →* qbar) :
    HasMean (fun v => if ∀ a, ψ a (varpi v) = t a then 1 else 0)
      (Nat.card A : ℂ)⁻¹ := by
  let := Fintype.ofFinite A
  have hone (a : A) : ψ a = 1 ↔ a = 1 := by rw [← map_one ψ, hinj.eq_iff]
  have hm := HasMean.sum Finset.univ (fun a _ =>
    (hasMean_varpi (ψ a)).const_mul (t a : ℂ)⁻¹)
  simp only [hone, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    map_one, IntermediateField.coe_one, inv_one] at hm
  rw [Nat.card_eq_fintype_card, ← mul_one ((Fintype.card A : ℂ)⁻¹)]
  refine (hm.const_mul _).congr (Eventually.of_forall fun v => ?_)
  have h := congrArg (fun z : qbar => (z : ℂ)) (avg_char t ((Hecke.eval (varpi v)).comp ψ))
  by_cases hh : ∀ a, ψ a (varpi v) = t a <;> simpa [hh] using h
end OAI.NumberTheory.Transcendence.Arith.PrimeDensity
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev ===
section
noncomputable section
open Filter Topology Set NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
open PrimeDensity
namespace CFT
private lemma le_pullback {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {f : FinPlace K → ℂ} {g : FinPlace L → ℂ} {x y : ℂ}
    (hf : HasMean f x) (hg : HasMean g y) (hn : ∀ v, 0 ≤ (f v).re)
    (h : ∀ w, (g w).re ≤ (f (w.comap (algebraMap K L))).re) :
    y.re ≤ Module.finrank K L * x.re := by
  refine le_of_tendsto_of_tendsto
    ((Complex.continuous_re.tendsto _).comp hg.tendsto)
    (((Complex.continuous_re.tendsto _).comp hf.tendsto).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin,
    scale_tendsto.eventually (eventually_ge_atTop 0)] with s (hs : 1 < s) hscale
  dsimp
  rw [Complex.div_ofReal_re, Complex.div_ofReal_re, ← mul_div_assoc,
    Complex.re_tsum (hg.summable hs), Complex.re_tsum (hf.summable hs)]
  apply div_le_div_of_nonneg_right _ hscale
  obtain ⟨sum, le⟩ := pullback_bound L (f := fun v => (f v * weight s v).re)
    (by
      intro v
      simpa [Complex.mul_re] using mul_nonneg (hn v) (weight_pos s v).le)
    ((hf.summable hs).map Complex.reCLM Complex.reCLM.continuous)
  refine le_trans (Summable.tsum_le_tsum ?_ ?_ sum) le
  · intro w
    let i := algebraMap K L
    let v := w.comap i
    change _ ≤ (_ * weight s v : ℂ).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    refine mul_le_mul (h w) ?_ (weight_pos s w).le (hn _)
    rw [weight, weight, FinPlace.absNorm_relF (show w.comap i = v from rfl)]
    have hz := HeightOneSpectrum.one_lt_absNorm v
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (zero_lt_one.trans hz))
      (by exact_mod_cast Nat.le_self_pow (FinPlace.relF_pos i w).ne' _)
      (neg_nonpos.mpr (zero_lt_one.trans hs).le)
  · exact (hg.summable hs).map Complex.reCLM Complex.reCLM.continuous
theorem UpperNorm.assemblyStep [Thesis.LTheory.{0}] : UpperNorm := by
  intro K L _ _ _ _ _ _ hopen
  let i := algebraMap K L
  let U := Idele.diag.range ⊔ (Idele.normMap i).range
  change U.index ≤ _
  have hd : Idele.diag.range ≤ U := le_sup_left
  have hu : IsOpen (U : Set (Idele K)) := Subgroup.isOpen_mono le_sup_right hopen
  have := Idele.finiteIndex hu hd
  let A := Hecke.ann U
  have hcard : Nat.card A = U.index := Hecke.card_ann hu hd
  have hpos : 0 < U.index := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
  have : Finite A := (Nat.card_pos_iff.mp (hcard.symm ▸ hpos)).2
  have hf := orthogonality A.subtype A.subtype_injective 1
  have hg := (hasMean_one (K := L)).degreeOne (by simp)
  suffices (1 : ℝ) ≤ Module.finrank K L * (U.index : ℝ)⁻¹ by
    rw [← div_eq_mul_inv, one_le_div (by exact_mod_cast hpos)] at this
    exact_mod_cast this
  suffices (1 : ℂ).re ≤ Module.finrank K L * ((Nat.card A : ℂ)⁻¹).re by
    rwa [hcard, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re,
      Complex.one_re] at this
  refine le_pullback hf hg (by intro; split <;> simp) ?_
  intro w
  by_cases hw : w.deg = 1
  swap
  · rw [if_neg hw]; split <;> simp
  let v := w.comap i
  have hcv : (Place.fin w).comap i = Place.fin v := FinPlace.over_ rfl
  have hr : (Place.fin w).relDeg i = 1 :=
    Nat.eq_one_of_mul_eq_one_left ((Place.deg_eq hcv).symm.trans hw)
  have hm : varpi v ∈ U := by
    apply (show (Idele.normMap i).range ≤ U from le_sup_right)
    refine ⟨Idele.single _ (Place.mapUnits hcv v.uniformizer), ?_⟩
    rw [Idele.normMap_single hcv, Place.normMap_mapUnits, hr, pow_one]
    rfl
  rw [if_pos hw, if_pos]
  intro a
  exact Hecke.mem_ann.mp a.prop hm
end CFT
open CFT
namespace Local
variable [Thesis.LTheory.{0}] [Reciprocity]
private lemma exists_abelian {K : IntermediateField ℚ ℂ} [NumberField K]
    (σ : GK K) (U : Subgroup (GK K)) [U.Normal] [IsMulCommutative (GK K ⧸ U)]
    (hu : IsOpen (U : Set (GK K))) {P : Nat.Primes → Prop} (hP : ∀ᶠ p in cofinite, P p) :
    ∃ p, P p ∧ ∃ (ι : qbar →+* Qpbar p), localField K ι = ⊥ ∧ ∃ g,
      IsGeoFrobK K ι g ∧ σ⁻¹ * g ∈ U := by
  let A := Char.ann U
  have := QuotientGroup.discreteTopology_iff.mpr hu
  have : Finite (GK K ⧸ U) := finite_of_compact_of_discrete
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcard : Nat.card A ≠ 0 := by
    rw [Char.card_ann hu]
    exact Subgroup.FiniteIndex.index_ne_zero
  have : Finite A := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)).2
  let ψ : A →* Hecke K := heckeHom.comp A.subtype
  let t := (Char.eval σ⁻¹).comp A.subtype
  have hinj : Function.Injective ψ := GalChar.injective_hecke.comp A.subtype_injective
  have freq := ((orthogonality ψ hinj t).degreeOne
    (by intro; split <;> simp)).frequently (inv_ne_zero (by exact_mod_cast hcard))
  have hall : ∀ a : A, Match a.val (ψ a) := fun a => GalChar.match_hecke a.val
  unfold Match at hall
  by_contra no
  apply freq
  rw [eventually_finPlace]
  filter_upwards [hP, eventually_all.mpr hall] with p hp hm ι
  simp only [not_not]
  split_ifs with hd ht
  any_goals rfl
  obtain ⟨g, hg⟩ := exists_geoFrobK K ι
  exfalso
  apply no
  refine ⟨p, hp, ι, (localField_eq_bot_iff ..).mpr hd, g, hg, ?_⟩
  by_contra hne
  obtain ⟨χ, hχ, hsep⟩ := Char.separates hu hne
  let a : A := ⟨χ, hχ⟩
  have eq : χ g⁻¹ = χ σ⁻¹ := (hm a ι g⁻¹ (by simpa using hg)
    _ (finPlace K ι).ord_uniformizer).trans (ht a)
  exact hsep (by rw [map_mul, ← eq, ← map_mul, inv_mul_cancel, map_one])
theorem FrobeniusDensity.assemblyStep : FrobeniusDensity := by
  constructor
  intro K _ P hP σ
  apply mem_closure_iff_nhds.mpr
  intro W hW
  rw [nhds_subtype] at hW
  obtain ⟨s, hs, hsub⟩ := hW
  have ht : Tendsto (fun x => (σ : GQ) * x) (𝓝 1) (𝓝 (σ : GQ)) := by
    have cont : Continuous (fun x => (σ : GQ) * x) := continuous_const.mul continuous_id'
    simpa using cont.tendsto 1
  obtain ⟨L, _, _, hk, hsmall⟩ := exists_galois_GK_subset K (ht hs)
  let q := QuotientGroup.mk' (GK L)
  let C := Subgroup.zpowers (q σ)
  let H := GK K ⊓ C.comap q
  have σH : (σ : GQ) ∈ H := ⟨σ.prop, Subgroup.mem_zpowers _⟩
  have hopen : IsOpen (H : Set GQ) := by
    refine Subgroup.isOpen_mono (le_inf (GK_antitone hk) ?_) (isOpen_GK L)
    intro g hg
    have : q g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    rw [Subgroup.mem_comap, this]
    exact C.one_mem
  obtain ⟨F, _, hF⟩ := exists_GK_eq H hopen
  have sub : GK F ≤ H := hF.le
  have subK : GK F ≤ GK K := sub.trans inf_le_left
  have kf : K ≤ F := (GK_le_iff ..).mp subK
  let σF : GK F := ⟨σ, hF.ge σH⟩
  let φ := q.comp (GK F).subtype
  have ker (x : GK F) : x ∈ φ.ker ↔ (x : GQ) ∈ GK L :=
    QuotientGroup.eq_one_iff _
  have ho : IsOpen (φ.ker : Set (GK F)) := by
    rw [show (φ.ker : Set (GK F)) = Subtype.val ⁻¹' (GK L : Set GQ) from Set.ext ker]
    exact (isOpen_GK L).preimage continuous_subtype_val
  have r : φ.range ≤ C := by
    rintro _ ⟨x, rfl⟩
    exact (sub x.prop).2
  have : IsCyclic (GK F ⧸ φ.ker) :=
    let e := QuotientGroup.quotientKerEquivRange φ
    isCyclic_of_injective ((Subgroup.inclusion r).comp e.toMonoidHom)
      ((Subgroup.inclusion_injective r).comp e.injective)
  obtain ⟨p, hp, ι, hι, g, hg, hmem⟩ := exists_abelian σF φ.ker ho hP
  have hι' : localField K ι = ⊥ :=
    le_bot_iff.mp ((localField_monotone ι kf).trans hι.le)
  refine ⟨Subgroup.inclusion subK g, ?_, p, hp, ι, hι', ?_⟩
  · apply hsub
    change (g : GQ) ∈ s
    have hs' : (σ : GQ) * ((σ : GQ)⁻¹ * g) ∈ s :=
      hsmall ((ker _).mp hmem)
    rwa [mul_inv_cancel_left] at hs'
  · obtain ⟨t, ⟨tm, tf⟩, te⟩ := hg
    refine ⟨t, ⟨localGal_antitone ι kf tm, ?_⟩, te⟩
    simpa [resCard, hι, hι'] using tf
end Local
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Def ===
section
noncomputable section
namespace PadicComplex
public structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n+1) / ((n : K) + 1)) (f (1+x))
public def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)
end PadicComplex
public def Padic.log {p : ℕ} [Fact p.Prime] : ℚ_[p] → ℚ_[p] :=
  Classical.epsilon (PadicComplex.IsLog p)
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
public def LogCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ f : ℂ_[p] → ℂ_[p], PadicComplex.IsLog p f ↔ f = PadicComplex.log) ∧
    (∀ f : ℚ_[p] → ℚ_[p], PadicComplex.IsLog p f ↔ f = Padic.log)
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Disc ===
section
public noncomputable def PadicComplex.expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))
public def OAI.NumberTheory.Transcendence.PadicLogarithms.ExpRadiusCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℂ_[p]),
    HasSum (fun n : ℕ => x^n / (n.factorial : ℂ_[p])) (NormedSpace.exp x) ↔
    ‖x‖ < PadicComplex.expRadius p
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Series ===
section
noncomputable section
namespace PadicComplex
open Topology Filter
namespace LogTheory
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [NormedField K]
  [NormedAlgebra ℚ_[p] K]
include p
lemma norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
lemma norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one
lemma norm_natCast {n : ℕ} (hn : 0 < n) :
    ‖(n : K)‖ = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn.ne'),
    Padic.valuation_natCast, zpow_neg, zpow_natCast]
lemma inv_norm_natCast_le (n : ℕ) :
    ‖(n : K)‖⁻¹ ≤ (n : ℝ) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  rw [norm_natCast p K hn, inv_inv]
  exact_mod_cast Nat.le_of_dvd hn (pow_padicValNat_dvd (p := p))
lemma tendsto_pow_p : Tendsto (fun n : ℕ => (p : K)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt_one p K)
variable {K}
omit p in
private lemma summable_bound {x : K} (h : ‖x‖ < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖x‖^(n+1)) := by
  have := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖‖x‖‖ < 1 from by simpa)
  simpa using (summable_nat_add_iff 1).mpr this
private lemma norm_term_le {c : K} (hc : ‖c‖ ≤ 1) (x : K) (n : ℕ) :
    ‖c * x ^ (n+1) / ((n : K) + 1)‖ ≤ ((n : ℝ) + 1) * ‖x‖^(n+1) := by
  rw [norm_div, norm_mul, norm_pow, div_eq_inv_mul]
  nth_rw 2 [← one_mul (‖x‖^(n+1))]
  gcongr
  simpa using inv_norm_natCast_le p K (n+1)
private lemma sum_series [CompleteSpace K] {x : K} (h : ‖x‖ < 1) :
    Summable (fun n : ℕ => (-1)^n * x^(n+1) / ((n : K) + 1)) :=
  (summable_bound h).of_norm_bounded fun n => norm_term_le p (by simp) x n
variable [CharZero K]
omit p in
private lemma choose_shift {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (m.choose (k+1) : K) = m * ((m-1).choose k : K) / ((k : K) + 1) := by
  cases m with
  | zero => cases hm
  | succ m =>
    rw [Nat.succ_sub_one]
    apply (eq_div_iff (show (k : K) + 1 ≠ 0 by exact_mod_cast k.succ_ne_zero)).mpr
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
private lemma choose_limit (k : ℕ) :
    Tendsto (fun n => ((p^n-1).choose k : K)) atTop (𝓝 ((-1)^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_neg_one, ← zero_sub]
    have little := ((tendsto_pow_p p K).mul ih).div_const ((k : K)+1)
    rw [zero_mul, zero_div] at little
    refine (little.sub ih).congr fun n => ?_
    have hp' : 0 < p^n := pow_pos hp.out.pos n
    rw [← Nat.cast_pow, ← choose_shift hp', Nat.choose_succ_right _ _ hp', Nat.cast_add,
      add_sub_cancel_left]
omit p in
private lemma tsum_choose {m : ℕ} (hm : 0 < m) (x : K) :
    (∑' k : ℕ, ((m-1).choose k : K) * x^(k+1) / ((k : K) + 1)) =
    ((1+x)^m - 1) / m := by
  rw [tsum_eq_sum (s := Finset.range m)]
  · rw [add_comm 1 x, add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [add_sub_cancel_right, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [choose_shift hm]
    have : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  · intro k hk
    rw [Finset.mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (show m-1 < k by omega)]
variable [CompleteSpace K] [IsUltrametricDist K]
private lemma limit_series {x : K} (h : ‖x‖ < 1) :
    Tendsto (fun n : ℕ => ((1+x) ^ (p^n) - 1) / (p : K)^n) atTop
      (𝓝 (∑' k : ℕ, (-1)^k * x^(k+1) / ((k : K)+1))) := by
  refine (tendsto_tsum_of_dominated_convergence (summable_bound h)
    (fun k => ((choose_limit p k).mul_const (x^(k+1))).div_const ((k : K)+1))
    (Eventually.of_forall fun n k =>
      norm_term_le p (IsUltrametricDist.norm_natCast_le_one _ _) x k)).congr ?_
  intro n
  rw [tsum_choose (pow_pos hp.out.pos n), Nat.cast_pow]
public def localLog {L : Type*} [NormedField L] (x : L) : L :=
  ∑' k : ℕ, (-1)^k * (x-1)^(k+1) / ((k : L)+1)
omit [CharZero K] [IsUltrametricDist K] in
lemma hasSum_localLog {x : K} (h : ‖x‖ < 1) :
    HasSum (fun k : ℕ => (-1)^k * x^(k+1) / ((k : K)+1)) (localLog (1+x)) := by
  rw [localLog, add_sub_cancel_left]
  exact (sum_series p h).hasSum
lemma tendsto_localLog {x : K} (h : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => (x ^ (p^n) - 1) / (p : K)^n) atTop (𝓝 (localLog x)) := by
  simpa only [localLog, add_sub_cancel] using limit_series p h
section
omit p [CharZero K] [CompleteSpace K]
open IsUltrametricDist
lemma norm_eq_of_sub_lt {x y : K} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa only [sub_add_cancel, max_eq_right h.le] using norm_add_eq_max_of_norm_ne_norm h.ne
lemma close_norm {x : K} (hx : ‖x-1‖ < 1) : ‖x‖ = 1 := by
  simpa using norm_eq_of_sub_lt (x := x) (y := 1) (by simpa using hx)
lemma close_ne {x : K} (hx : ‖x-1‖ < 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [close_norm hx]; exact one_ne_zero)
lemma close_mul {r : ℝ} (hr : r ≤ 1) {x y : K} (hx : ‖x-1‖ < r) (hy : ‖y-1‖ < r) :
    ‖x*y-1‖ < r := by
  rw [show x*y-1 = (x-1)*y + (y-1) by ring]
  refine (norm_add_le_max ..).trans_lt (max_lt ?_ hy)
  rwa [norm_mul, close_norm (hy.trans_le hr), mul_one]
lemma close_inv {r : ℝ} (hr : r ≤ 1) {x : K} (hx : ‖x-1‖ < r) : ‖x⁻¹-1‖ < r := by
  have hne := close_ne (hx.trans_le hr)
  rwa [show x⁻¹-1 = -(x-1)/x by field_simp; ring, norm_div, norm_neg, close_norm (hx.trans_le hr),
    div_one]
end
lemma tendsto_pow_pow {x : K} (hx : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1) := by
  have h := ((tendsto_localLog p hx).mul (tendsto_pow_p p K)).add_const 1
  rw [mul_zero, zero_add] at h
  refine h.congr fun n => ?_
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)), sub_add_cancel]
lemma localLog_mul {x y : K} (hx : ‖x-1‖ < 1) (hy : ‖y-1‖ < 1) :
    localLog (x*y) = localLog x + localLog y := by
  have h := ((tendsto_localLog p hx).mul (tendsto_pow_pow p hy)).add (tendsto_localLog p hy)
  rw [mul_one] at h
  refine tendsto_nhds_unique (tendsto_localLog p (close_mul le_rfl hx hy)) (h.congr fun n => ?_)
  rw [mul_pow]
  ring
end LogTheory
end PadicComplex
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Approximation ===
section
namespace PadicComplex
namespace LogTheory
public def Approximation (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (x : K), x ≠ 0 →
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : K) ^ z - 1‖ < r
variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K]
section Compact
variable [NormedAlgebra ℚ_[p] K]
private lemma shell (x : K) (hx : x ≠ 0) :
    ∃ z : ℤ, ‖x * (p : K) ^ z‖ ∈ Set.Icc 1 (p : ℝ) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨z, lo, hi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hx) h
  refine ⟨z, ?_⟩
  rw [norm_mul, norm_zpow, norm_p, inv_zpow, ← div_eq_mul_inv]
  have : 0 < (p : ℝ) := zero_lt_one.trans h
  have hz : 0 < (p : ℝ)^z := by positivity
  rw [zpow_add₀ this.ne', zpow_one, mul_comm] at hi
  exact ⟨(one_le_div hz).mpr lo, (div_le_iff₀ hz).mpr hi.le⟩
lemma approximation_of_proper [ProperSpace K] : Approximation p K := by
  intro r hr x hx
  choose z hz using fun n : ℕ => shell p (x^n) (pow_ne_zero _ hx)
  let u (n : ℕ) := x ^ n * (p : K) ^ z n
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : K) (p : ℝ)).tendsto_subseq
    (x := u) (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hz n).2)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq r hr
  have hlt := hφ (Nat.lt_succ_self N)
  refine ⟨_, Nat.sub_pos_of_lt hlt, z (φ (N+1)) - z (φ N), ?_⟩
  have lo : 1 ≤ ‖u (φ N)‖ := (hz _).1
  have hne := norm_pos_iff.mp (zero_lt_one.trans_le lo)
  have hpne : (p : K) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_p]
    have := hp.out.pos
    positivity
  rw [pow_sub₀ x hx hlt.le, ← div_eq_mul_inv, zpow_sub₀ hpne, div_mul_div_comm]
  change ‖u _ / u _ - 1‖ < r
  rw [div_sub_one hne, norm_div, ← dist_eq_norm]
  exact (div_le_self dist_nonneg lo).trans_lt (hN (N+1) (Nat.le_succ _))
end Compact
lemma close_pow [IsUltrametricDist K] {r : ℝ} (hr : r ≤ 1)
    {x : K} (hx : ‖x-1‖ < r) (n : ℕ) : ‖x^n-1‖ < r := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans_lt hx
  | succ n ih => rw [pow_succ]; exact close_mul hr ih hx
open IntermediateField in
lemma approximation_of_algebraic [NormedAlgebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] :
    Approximation p K := by
  intro r hr x hx
  let L := ℚ_[p]⟮x⟯
  let y : L := AdjoinSimple.gen ℚ_[p] x
  have : FiniteDimensional ℚ_[p] L :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have := FiniteDimensional.proper ℚ_[p] L
  have hy : y ≠ 0 := fun h => hx (congrArg L.val h)
  obtain ⟨n, hn, z, hz⟩ := approximation_of_proper p r hr y hy
  refine ⟨n, hn, z, ?_⟩
  change ‖L.val _‖ < r at hz
  rw [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at hz
  exact hz
lemma approximation_padics : Approximation p ℚ_[p] :=
  approximation_of_proper p
lemma approximation_cp : Approximation p ℂ_[p] := by
  intro r hr x hx
  let ε := min r 1
  have hpos : 0 < ε := lt_min hr zero_lt_one
  have hle : ε ≤ 1 := min_le_right _ _
  have hx' := norm_pos_iff.mpr hx
  let f := algebraMap (PadicAlgCl p) ℂ_[p]
  have hd : DenseRange f := UniformSpace.Completion.denseRange_coe
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (mul_pos hpos hx')
  have h1 : ‖f y / x - 1‖ < ε := by
    rwa [div_sub_one hx, norm_div, div_lt_iff₀ hx', ← dist_eq_norm, dist_comm]
  have hfy : f y ≠ 0 := (div_ne_zero_iff.mp (close_ne (h1.trans_le hle))).1
  obtain ⟨n, hn, z, hz⟩ := approximation_of_algebraic p ε hpos y
    (fun h => hfy (by rw [h, map_zero]))
  have h2 : ‖f y ^ n * (p : ℂ_[p]) ^ z - 1‖ < ε := by
    have : ‖f (y ^ n * (p : PadicAlgCl p) ^ z - 1)‖ < ε := by
      change ‖((_ : PadicAlgCl p) : ℂ_[p])‖ < ε
      rwa [norm_extends]
    rwa [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at this
  have h := close_mul hle (close_pow hle (close_inv hle h1) n) h2
  rw [inv_div, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hfy] at h
  exact ⟨n, hn, z, h.trans_le (min_le_left ..)⟩
end LogTheory
lemma exists_power_close {p : ℕ} [Fact p.Prime]
    {x : ℂ_[p]} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : ℂ_[p]) ^ z - 1‖ < r :=
  LogTheory.approximation_cp p r hr x hx
end PadicComplex
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Basic ===
section
noncomputable section
namespace PadicComplex
open LogTheory
variable {K : Type*} [NormedField K]
section Extension
variable [IsUltrametricDist K]
private def small (K : Type*) [NormedField K] [IsUltrametricDist K] : Subgroup Kˣ where
  carrier := {x | ‖(x : K) - 1‖ < 1}
  mul_mem' := close_mul le_rfl
  inv_mem' {x} hx := by
    show ‖((x⁻¹ : Kˣ) : K) - 1‖ < 1
    rw [Units.val_inv_eq_inv_val]
    exact close_inv le_rfl hx
  one_mem' := by show ‖(1 : K) - 1‖ < 1; simp
private theorem injective_small (t : Kˣ) (ht : ‖(t : K)‖ < 1) :
    Function.Injective
      ((QuotientGroup.mk' (Subgroup.zpowers t)).comp (small K).subtype) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
    ((QuotientGroup.eq_one_iff (N := Subgroup.zpowers t) x.val).mp hx)
  have heq : ‖(x.val : K)‖ = 1 := close_norm x.property
  rw [← hz, Units.val_zpow_eq_zpow_val, norm_zpow] at heq
  have : z = 0 := by
    apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr t.ne_zero) ht).injective
    exact heq.trans (zpow_zero _).symm
  apply Subtype.ext
  rw [← hz, this, zpow_zero]
  rfl
theorem exists_log (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [CharZero K] [CompleteSpace K] : ∃ f : K → K, IsLog p f := by
  classical
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let t := Units.mk0 (p : K) hpne
  let q := QuotientGroup.mk' (Subgroup.zpowers t)
  let g : Additive (small K) →+ K := AddMonoidHom.mk'
    (fun x => localLog (x.toMul.val : K))
    (fun x y => localLog_mul p x.toMul.property y.toMul.property)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible K).extension_property_addMonoidHom
    (M := Additive (small K)) (N := Additive (Kˣ ⧸ Subgroup.zpowers t))
    (MonoidHom.toAdditive (q.comp (small K).subtype))
    (by exact injective_small t (norm_p_lt_one p K)) g
  refine ⟨(fun x => if hx : x ≠ 0 then h (.ofMul (q (Units.mk0 x hx))) else 0), ?_⟩
  constructor
  · simp
  · intro x y hx hy
    rw [dif_pos hx, dif_pos hy, dif_pos (mul_ne_zero hx hy), Units.mk0_mul, map_mul,
      ← map_add]
    rfl
  · have : q t = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    rw [dif_pos hpne, this]
    exact h.map_zero
  · intro x hx
    have h' : ‖1+x-1‖ < 1 := by simpa
    rw [dif_pos (close_ne h')]
    have he := DFunLike.congr_fun hh (.ofMul ⟨Units.mk0 _ (close_ne h'), h'⟩)
    change h (.ofMul (q (Units.mk0 _ (close_ne h')))) = localLog (1+x) at he
    rw [he]
    exact hasSum_localLog p hx
end Extension
namespace IsLog
variable {p : ℕ} {f : K → K} (hf : IsLog p f)
include hf
lemma one : f 1 = 0 := by
  simpa using (hf.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero)
lemma pow (x : K) (n : ℕ) : f (x^n) = n * f x := by
  induction n with
  | zero => simp [hf.one]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, hf.at_zero]
    rw [pow_succ, hf.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]
lemma inv (x : K) : f x⁻¹ = -f x := by
  by_cases hx : x = 0
  · simp [hx, hf.at_zero]
  rw [eq_neg_iff_add_eq_zero, ← hf.mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, hf.one]
lemma zpow (x : K) (z : ℤ) : f (x^z) = z * f x := by
  cases z using Int.rec with
  | ofNat n => simp [hf.pow]
  | negSucc n => simp [hf.inv, hf.pow]; ring
variable [hp : Fact p.Prime] [CharZero K]
lemma balanced {x : K} (hx : x ≠ 0) (n : ℕ) (z : ℤ) :
    f (x ^ n * (p : K) ^ z) = n * f x := by
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hf.mul (pow_ne_zero _ hx) (zpow_ne_zero _ hpne), hf.pow, hf.zpow, hf.at_p, mul_zero, add_zero]
lemma map {L : Type*} [NormedField L] [CharZero L] {g : L → L}
    (hg : IsLog p g) (hap : Approximation p K) (i : K →+* L) (hi : Isometry i) (x : K) :
    i (f x) = g (i x) := by
  have small {y : K} (hy : ‖y-1‖ < 1) : i (f y) = g (i y) := by
    have h := (hf.series hy).map i hi.continuous
    rw [add_sub_cancel] at h
    simp only [Function.comp_def, map_div₀, map_add, map_mul, map_pow, map_natCast, map_neg,
      map_one] at h
    refine h.unique ?_
    have hy' : ‖i (y-1)‖ < 1 := by rwa [hi.norm_map_of_map_zero (map_zero i)]
    have := hg.series hy'
    rwa [show 1 + i (y-1) = i y by rw [map_sub, map_one, add_sub_cancel]] at this
  by_cases hx : x = 0
  · rw [hx, hf.at_zero, map_zero, hg.at_zero]
  obtain ⟨n, hn, z, hz⟩ := hap 1 zero_lt_one x hx
  have h := small hz
  rw [hf.balanced hx, map_mul, map_mul, map_pow, map_zpow₀, map_natCast, map_natCast,
    hg.balanced ((map_ne_zero i).mpr hx)] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h
lemma unique (hap : Approximation p K) {g} (hg : IsLog p g) : f = g :=
  funext (hf.map hg hap (.id K) isometry_id)
end IsLog
variable {p : ℕ} [Fact p.Prime]
variable (p) in
lemma isLog : IsLog p (log : ℂ_[p] → ℂ_[p]) :=
  Classical.epsilon_spec (PadicComplex.exists_log p)
lemma log_zero : log (0 : ℂ_[p]) = 0 := (isLog p).at_zero
lemma log_one : log (1 : ℂ_[p]) = 0 := (isLog p).one
lemma log_p : log (p : ℂ_[p]) = 0 := (isLog p).at_p
lemma log_mul {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : log (x*y) = log x + log y :=
  (isLog p).mul hx hy
lemma log_inv (x : ℂ_[p]) : log x⁻¹ = -log x := (isLog p).inv x
lemma log_pow (x : ℂ_[p]) (n : ℕ) : log (x^n) = n * log x := (isLog p).pow x n
lemma log_zpow (x : ℂ_[p]) (z : ℤ) : log (x^z) = z * log x := (isLog p).zpow x z
lemma hasSum_log {x : ℂ_[p]} (h : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (-1)^n * x^(n+1)/((n : ℂ_[p])+1)) (log (1+x)) :=
  (isLog p).series h
end PadicComplex
namespace Padic
open PadicComplex (IsLog)
variable {p : ℕ} [Fact p.Prime]
variable (p) in
lemma isLog : IsLog p (log : ℚ_[p] → ℚ_[p]) :=
  Classical.epsilon_spec (PadicComplex.exists_log p)
lemma log_zero : log (0 : ℚ_[p]) = 0 := (isLog p).at_zero
lemma log_one : log (1 : ℚ_[p]) = 0 := (isLog p).one
lemma log_p : log (p : ℚ_[p]) = 0 := (isLog p).at_p
lemma log_mul {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : log (x*y) = log x + log y :=
  (isLog p).mul hx hy
lemma log_inv (x : ℚ_[p]) : log x⁻¹ = -log x := (isLog p).inv x
lemma log_pow (x : ℚ_[p]) (n : ℕ) : log (x^n) = n * log x := (isLog p).pow x n
lemma log_zpow (x : ℚ_[p]) (z : ℤ) : log (x^z) = z * log x := (isLog p).zpow x z
lemma hasSum_log {x : ℚ_[p]} (h : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (-1)^n * x^(n+1)/((n : ℚ_[p])+1)) (log (1+x)) :=
  (isLog p).series h
end Padic
open PadicComplex PadicComplex.LogTheory
lemma PadicComplex.log_algebraMap {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    log (algebraMap ℚ_[p] ℂ_[p] x) = algebraMap ℚ_[p] ℂ_[p] (Padic.log x) := by
  symm
  refine (Padic.isLog p).map (isLog p) (approximation_padics p) _ ?_ x
  refine Isometry.of_dist_eq fun _ _ => ?_
  rw [dist_eq_norm, ← map_sub, norm_algebraMap', dist_eq_norm]
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
theorem logCorrect : LogCorrect := by
  intro p _
  constructor
  · exact fun f => ⟨fun h => h.unique (approximation_cp p) (isLog p), by rintro rfl; exact isLog p⟩
  · exact fun f => ⟨fun h => h.unique (approximation_padics p) (Padic.isLog p),
      by rintro rfl; exact Padic.isLog p⟩
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp ===
section
noncomputable section
namespace PadicComplex
open Filter NormedSpace Topology
variable (p : ℕ) [hp : Fact p.Prime]
include hp in
private lemma p_real : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
lemma expRadius_pos : 0 < expRadius p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (p_real p)) _
lemma expRadius_lt_one : expRadius p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (p_real p)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (p_real p)))
lemma expRadius_pow : expRadius p ^ (p-1) = (p : ℝ)⁻¹ := by
  rw [expRadius, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub hp.out.one_le,
    Nat.cast_one, div_mul_cancel₀ _ (sub_pos.mpr (p_real p)).ne', Real.rpow_neg_one]
lemma inv_p_le_expRadius : (p : ℝ)⁻¹ ≤ expRadius p := by
  rw [← expRadius_pow]
  exact pow_le_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.sub_pos_of_lt hp.out.one_lt).ne'
namespace LogTheory
variable (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]
private lemma norm_factorial (n : ℕ) :
    ‖(n.factorial : K)‖ = expRadius p ^ ((p-1) * padicValNat p n.factorial) := by
  rw [norm_natCast p K n.factorial_pos, pow_mul, expRadius_pow, inv_pow]
lemma le_norm_factorial (n : ℕ) :
    expRadius p ^ (n-1) ≤ ‖(n.factorial : K)‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [norm_factorial p]
  exact pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.le_sub_one_of_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn))
private lemma norm_factorial_pow (k : ℕ) :
    ‖((p^k).factorial : K)‖ = expRadius p ^ (p^k-1) := by
  have h : (p.digits (p ^ k)).sum = 1 := by
    rw [← mul_one (p^k), Nat.digits_base_pow_mul hp.out.one_lt zero_lt_one]
    simp [Nat.digits_of_lt p 1 one_ne_zero hp.out.one_lt]
  rw [norm_factorial p, sub_one_mul_padicValNat_factorial, h]
lemma le_radius :
    ENNReal.ofReal (expRadius p) ≤ (expSeries ℚ_[p] K).radius := by
  change ((expRadius p).toNNReal : ENNReal) ≤ _
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm, norm_inv,
    Real.coe_toNNReal _ (expRadius_pos p).le, ← div_eq_inv_mul]
  have hp' := expRadius_pos p
  exact div_le_one_of_le₀
    ((pow_le_pow_of_le_one hp'.le (expRadius_lt_one p).le
      (Nat.sub_le n 1)).trans (le_norm_factorial p _ n))
    (norm_nonneg _)
variable {p K}
lemma mem_exp_ball {x : K} (hx : ‖x‖ < expRadius p) :
    x ∈ Metric.eball 0 (expSeries ℚ_[p] K).radius := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (expRadius_pos p)).mpr hx)
    (le_radius p K)
variable [CompleteSpace K]
lemma hasSum_exp {x : K} (hx : ‖x‖ < expRadius p) :
    HasSum (fun n : ℕ => x^n / (n.factorial : K)) (exp x) :=
  expSeries_div_hasSum_exp_of_mem_ball _ x (mem_exp_ball hx)
omit [CompleteSpace K] in
lemma norm_lt_of_exp_summable {x : K}
    (hx : Summable (fun n : ℕ => x^n / (n.factorial : K))) :
    ‖x‖ < expRadius p := by
  by_contra! h
  have lim := hx.tendsto_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)
  obtain ⟨k, hk⟩ := (lim.eventually (Metric.ball_mem_nhds _ (expRadius_pos p))).exists
  rw [dist_zero_right, Function.comp_apply, norm_div, norm_pow,
    norm_factorial_pow, div_lt_iff₀ (pow_pos (expRadius_pos p) _),
    ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)] at hk
  exact hk.not_ge (pow_le_pow_left₀ (expRadius_pos p).le h _)
lemma exp_add {x y : K} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    exp (x+y) = exp x * exp y :=
  exp_add_of_mem_ball (mem_exp_ball hx) (mem_exp_ball hy)
variable [IsUltrametricDist K]
omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K] hp in
private lemma nat_mul_close {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    ‖(m : K)*x‖ < expRadius p := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg x)
    (IsUltrametricDist.norm_natCast_le_one K m)).trans_lt hx
lemma exp_nat_mul {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    exp ((m : K)*x) = exp x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, exp_add (nat_mul_close hx m) hx, ih, pow_succ]
section
omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
lemma norm_hasSum_le {f : ℕ → K} {y : K} (hf : HasSum f y)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖f n‖ ≤ r) : ‖y‖ ≤ r := by
  refine le_of_tendsto' hf.tendsto_sum_nat.norm fun n => ?_
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (hb n))
omit [IsUltrametricDist K] in
private lemma error_le {x : K} (hx : ‖x‖ < expRadius p)
    (n : ℕ) {d : K} (hd : expRadius p ^ (n+1) ≤ ‖d‖) :
    ‖x‖^(n+2) / ‖d‖ ≤ ‖x‖^2 / expRadius p := by
  have hp' := expRadius_pos p
  rw [div_le_div_iff₀ ((pow_pos hp' _).trans_le hd) hp', pow_add, mul_comm (‖x‖^n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hd) (sq_nonneg _)
  rw [pow_succ]
  gcongr
private lemma norm_of_quadratic {x z : K} (hx : ‖x‖ < expRadius p)
    (hz : ‖z-x‖ ≤ ‖x‖^2 / expRadius p) : ‖z‖ = ‖x‖ := by
  by_cases h : x = 0
  · simpa [h] using hz
  refine norm_eq_of_sub_lt (hz.trans_lt ?_)
  rw [div_lt_iff₀ (expRadius_pos p), sq]
  gcongr
end
lemma norm_exp_error {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1 - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h0 := LogTheory.hasSum_exp hx
  have h := (hasSum_nat_add_iff' (f := fun n => x^n / (n.factorial : K)) 2).mpr h0
  simp [Finset.sum_range_succ, ← sub_sub] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_pow]
  exact error_le hx n (le_norm_factorial p K (n+2))
lemma norm_exp_sub_one {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1‖ = ‖x‖ :=
  norm_of_quadratic hx (norm_exp_error hx)
section
omit [CompleteSpace K]
variable {f : K → K}
lemma norm_log_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (1+x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h := (hasSum_nat_add_iff' 1).mpr (hf.series (hx.trans (expRadius_lt_one p)))
  simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_mul, Nat.cast_zero,
    div_one] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    ← Nat.cast_add_one]
  refine error_le hx n ((le_norm_factorial p K (n+2)).trans ?_)
  rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
lemma norm_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    ‖f x‖ = ‖x-1‖ := by
  simpa only [add_sub_cancel] using norm_of_quadratic hx (norm_log_error hf hx)
lemma norm_log_sub_log (hf : IsLog p f) {x y : K}
    (hx : ‖x-1‖ < expRadius p) (hy : ‖y-1‖ < expRadius p) :
    ‖f x - f y‖ = ‖x-y‖ := by
  have h := expRadius_lt_one p
  have hy' := close_inv h.le hy
  rw [sub_eq_add_neg, ← hf.inv, ← hf.mul (close_ne (hx.trans h)) (close_ne (hy'.trans h)),
    norm_log hf (close_mul h.le hx hy'), ← div_eq_mul_inv,
    div_sub_one (close_ne (hy.trans h)), norm_div, close_norm (hy.trans h), div_one]
end
variable {f : K → K}
private lemma norm_log_exp_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (exp x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have he := norm_exp_sub_one hx
  have h := norm_log_error hf (he.trans_lt hx)
  rw [add_sub_cancel, he] at h
  rw [← sub_add_sub_cancel (f (exp x)) (exp x - 1) x]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h (norm_exp_error hx))
lemma log_exp (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    f (exp x) = x := by
  have lim := (tendsto_pow_p p K).norm.mul_const (‖x‖^2 / expRadius p)
  rw [norm_zero, zero_mul] at lim
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto' lim fun n => ?_
  have h := norm_log_exp_error hf (nat_mul_close hx (p^n))
  rw [exp_nat_mul hx, hf.pow, ← mul_sub, Nat.cast_pow, norm_mul, norm_mul,
    mul_pow, mul_div_assoc, sq, mul_assoc] at h
  refine le_of_mul_le_mul_left h ?_
  rw [norm_pow, norm_p]
  have := hp.out.pos
  positivity
lemma exp_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    exp (f x) = x := by
  have h := (norm_log hf hx).trans_lt hx
  have := norm_log_sub_log hf ((norm_exp_sub_one h).trans_lt h) hx
  rw [log_exp hf h, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
  exact this
section
omit [CompleteSpace K]
lemma kernel [CharZero K] (hf : IsLog p f) (ha : Approximation p K)
    {x : K} (hx : x ≠ 0) :
    f x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, x ^ m = (p : K)^z := by
  constructor
  · intro h
    obtain ⟨m, hm, z, hz⟩ := ha _ (expRadius_pos p) x hx
    refine ⟨m, hm, -z, ?_⟩
    have := (norm_log hf hz).symm
    rw [hf.balanced hx, h, mul_zero, norm_zero, norm_eq_zero, sub_eq_zero] at this
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left this
  · rintro ⟨m, hm, z, h⟩
    apply_fun f at h
    rw [hf.pow, hf.zpow, hf.at_p, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
lemma continuousAt_log (hf : IsLog p f) {x : K} (hx : x ≠ 0) :
    ContinuousAt f x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min ε (expRadius p) * ‖x‖, mul_pos (lt_min hε (expRadius_pos p)) (by positivity), ?_⟩
  intro y hy
  have h : ‖y/x-1‖ < min ε (expRadius p) := by
    rwa [div_sub_one hx, norm_div, div_lt_iff₀ (by positivity), ← dist_eq_norm]
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  rw [← div_mul_cancel₀ y hx, hf.mul (close_ne (h₂.trans (expRadius_lt_one p))) hx,
    dist_eq_norm, add_sub_cancel_right, norm_log hf h₂]
  exact h₁
end
end LogTheory
variable {p}
lemma hasSum_exp {x : ℂ_[p]} (hx : ‖x‖ < expRadius p) :
    HasSum (fun n : ℕ => x^n / (n.factorial : ℂ_[p])) (exp x) :=
  LogTheory.hasSum_exp hx
lemma log_exp {x : ℂ_[p]} (hx : ‖x‖ < expRadius p) : log (exp x) = x :=
  LogTheory.log_exp (isLog p) hx
lemma exp_log {x : ℂ_[p]} (hx : ‖x-1‖ < expRadius p) : exp (log x) = x :=
  LogTheory.exp_log (isLog p) hx
lemma norm_log {x : ℂ_[p]} (hx : ‖x-1‖ < expRadius p) : ‖log x‖ = ‖x-1‖ :=
  LogTheory.norm_log (isLog p) hx
lemma log_eq_zero {x : ℂ_[p]} (hx : x ≠ 0) :
    log x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, x ^ m = (p : ℂ_[p])^z :=
  LogTheory.kernel (isLog p) (LogTheory.approximation_cp p) hx
lemma continuousAt_log {x : ℂ_[p]} (hx : x ≠ 0) : ContinuousAt log x :=
  LogTheory.continuousAt_log (isLog p) hx
lemma exp_ne_zero {x : ℂ_[p]} (hx : ‖x‖ < expRadius p) : exp x ≠ 0 :=
  LogTheory.close_ne ((LogTheory.norm_exp_sub_one hx).trans_lt (hx.trans (expRadius_lt_one p)))
end PadicComplex
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex
theorem expRadiusCorrect : ExpRadiusCorrect :=
  fun _ _ _ => ⟨fun h => LogTheory.norm_lt_of_exp_summable h.summable, hasSum_exp⟩
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Log ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open PadicComplex PadicComplex.LogTheory
open Filter Topology
variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime]
public def FinPlace.log (v : FinPlace K) : v.place.Completion → v.place.Completion :=
  Classical.epsilon (IsLog v.resPrime.val)
namespace PPlace
variable (v : PPlace K p)
public instance : Algebra ℤ_[p] v.place.Completion :=
  ((algebraMap ℚ_[p] _).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
public instance : IsScalarTower ℤ_[p] ℚ_[p] v.place.Completion :=
  IsScalarTower.of_algebraMap_eq' rfl
omit [Fact p.Prime] in
public def log : v.place.Completion → v.place.Completion := FinPlace.log v.val
lemma isLog : IsLog p v.log := by
  change IsLog p (Classical.epsilon (IsLog v.val.resPrime.val)
    : v.place.Completion → v.place.Completion)
  rw [v.property]
  exact Classical.epsilon_spec (exists_log p)
lemma map_log {F : Type*} [NormedField F] [CharZero F] {g : F → F} (hg : IsLog p g)
    (i : v.place.Completion →+* F) (hi : Isometry i) (x : v.place.Completion) :
    i (v.log x) = g (i x) :=
  v.isLog.map hg (approximation_of_proper p) i hi _
lemma log_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] ℂ_[p]) (x : v.place.Completion) :
    τ (v.log x) = PadicComplex.log (τ x) :=
  v.map_log (PadicComplex.isLog p) τ.toRingHom
    (AddMonoidHomClass.isometry_of_norm _ (v.norm_algHom τ)) _
lemma log_algebraMap (x : ℚ_[p]) :
    v.log (algebraMap ℚ_[p] _ x) = algebraMap ℚ_[p] _ (Padic.log x) :=
  ((Padic.isLog p).map v.isLog (approximation_padics p) _
    (AddMonoidHomClass.isometry_of_norm _ (fun _ => norm_algebraMap' ..)) x).symm
lemma continuousAt_log {x : v.place.Completion} (hx : x ≠ 0) :
    ContinuousAt v.log x := LogTheory.continuousAt_log v.isLog hx
lemma continuous_log_units :
    Continuous (fun x : v.place.Completionˣ => v.log x) :=
  continuous_iff_continuousAt.mpr fun x =>
    (v.continuousAt_log x.ne_zero).comp (Units.continuous_val.continuousAt)
end PPlace
namespace FinPlace
variable (w : FinPlace K)
lemma isLog : IsLog w.resPrime.val w.log :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  (show PPlace K w.resPrime.val from ⟨w,rfl⟩).isLog
public def logAdd : Additive w.place.Completionˣ →+ w.place.Completion where
  toFun x := w.log x.toMul
  map_zero' := w.isLog.one
  map_add' x y := w.isLog.mul x.toMul.ne_zero y.toMul.ne_zero
@[simp] lemma logAdd_ofMul (x : w.place.Completionˣ) :
    w.logAdd (.ofMul x) = w.log x := rfl
end FinPlace
namespace PPlace
variable (v : PPlace K p)
omit [Fact p.Prime] in
public def logAdd : Additive v.place.Completionˣ →+ v.place.Completion := FinPlace.logAdd v.val
omit [Fact p.Prime] in
@[simp] lemma logAdd_ofMul (x : v.place.Completionˣ) :
    v.logAdd (.ofMul x) = v.log x := rfl
lemma continuous_logAdd : Continuous v.logAdd := v.continuous_log_units
public def rationalPrime : v.place.Completionˣ := Units.mk0 p (Nat.cast_ne_zero.mpr
  (Fact.out : p.Prime).ne_zero)
lemma exists_compact_mod_rationalPrime :
    ∃ s : Set v.place.Completionˣ, IsCompact s ∧ ∀ x, ∃ n : ℤ, x * v.rationalPrime ^ n ∈ s := by
  let s := {x : v.place.Completion | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ p}
  have hs : IsCompact s :=
    (isCompact_closedBall 0 p).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
       (isClosed_le continuous_norm continuous_const))
      (by simp [s, Set.subset_def])
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hne (x : s) : x.val ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le x.property.1)
  let u (x : s) := Units.mk0 x.val (hne x)
  have hc : Continuous u := Units.continuous_iff.mpr
    ⟨continuous_subtype_val, by simp only [Units.val_inv_eq_inv_val]; exact continuous_subtype_val.inv₀ hne⟩
  refine ⟨_, isCompact_range hc, fun x => ?_⟩
  have hp := (Fact.out : p.Prime)
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp1
  obtain ⟨n,hnf,hnt⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.ne_zero) hp1
  have hpn : 0 < (p : ℝ) ^ n := by positivity
  have hm : x.val * p ^ n ∈ s := by
    have e : ‖(p : v.place.Completion)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
    simpa only [s, Set.mem_ofPred_eq, norm_mul, norm_zpow, e, inv_zpow, ← div_eq_mul_inv,
      le_div_iff₀ hpn, div_le_iff₀ hpn, one_mul, mul_comm (p : ℝ), ← zpow_add_one₀ hp0.ne']
      using And.intro hnf hnt.le
  refine ⟨n, ⟨_,hm⟩, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val]; rfl
lemma bounded_log : ∃ C : ℝ, ∀ x, ‖v.log x‖ ≤ C := by
  obtain ⟨s,hs,hm⟩ := v.exists_compact_mod_rationalPrime
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn v.continuous_log_units.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  obtain rfl|hx := eq_or_ne x 0
  · simp [v.isLog.at_zero]
  have hp := (Fact.out : p.Prime)
  obtain ⟨n,hn⟩ := hm (Units.mk0 x hx)
  have h : ‖v.log (x * p ^ n)‖ ≤ C := by simpa [rationalPrime] using hC _ hn
  rw [v.isLog.mul hx (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)),
    v.isLog.zpow, v.isLog.at_p, mul_zero, add_zero] at h
  exact h.trans (le_max_left _ _)
public def exp (x : v.place.Completion) : v.place.Completionˣ :=
  if h : ‖x‖ < expRadius p then
    Units.mk0 (NormedSpace.exp x) (close_ne (by
      rw [norm_exp_sub_one h]
      exact h.trans (expRadius_lt_one p)))
  else 1
lemma exp_val {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    (v.exp x).val = NormedSpace.exp x := by simp [exp, hx]
lemma close_exp {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    ‖(v.exp x).val - 1‖ < expRadius p := by
  rwa [v.exp_val hx, norm_exp_sub_one hx]
lemma norm_exp {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    ‖(v.exp x).val‖ = 1 :=
  close_norm ((v.close_exp hx).trans (expRadius_lt_one p))
lemma log_exp {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    v.log (v.exp x) = x := by
  rw [v.exp_val hx, LogTheory.log_exp v.isLog hx]
lemma exp_log (x : v.place.Completionˣ) (hx : ‖x.val - 1‖ < expRadius p) :
    v.exp (v.log x) = x := by
  have h : ‖v.log x‖ < expRadius p := by rwa [LogTheory.norm_log v.isLog hx]
  apply Units.ext
  rw [v.exp_val h, LogTheory.exp_log v.isLog hx]
lemma exp_add {x y : v.place.Completion} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    v.exp (x+y) = v.exp x * v.exp y := by
  have h := (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
  apply Units.ext
  rw [v.exp_val h, Units.val_mul, v.exp_val hx, v.exp_val hy, LogTheory.exp_add hx hy]
lemma injOn_exp : Set.InjOn v.exp (Metric.ball 0 (expRadius p)) :=
  Set.LeftInvOn.injOn (f := v.exp) (f₁' := fun x => v.log x)
    (fun _ hx => v.log_exp (by simpa using hx))
lemma exp_image (ε : ℝ) (hε : 0 < ε) :
    v.exp '' Metric.ball 0 ε ∈ 𝓝 1 := by
  change ∀ᶠ x in 𝓝 (1 : v.place.Completionˣ), ∃ y ∈ Metric.ball 0 ε, v.exp y = x
  have h : Tendsto Units.val (𝓝 (1 : v.place.Completionˣ)) (𝓝 1) :=
    Units.continuous_val.tendsto _
  filter_upwards [h (Metric.ball_mem_nhds (1 : v.place.Completion)
    (lt_min (expRadius_pos p) hε))] with x hx
  change x.val ∈ Metric.ball _ _ at hx
  rw [Metric.mem_ball, dist_eq_norm, lt_min_iff] at hx
  exact ⟨v.log x, by simpa [LogTheory.norm_log v.isLog hx.1] using hx.2, v.exp_log x hx.1⟩
lemma exp_map {L : Type*} [Field L] [NumberField L] (w : PPlace L p)
    (i : v.place.Completion →+* w.place.Completion) (hi : Isometry i)
    {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    i (v.exp x) = (w.exp (i x)).val := by
  rw [← v.log_exp hx, v.exp_log _ (v.close_exp hx), v.map_log w.isLog _ hi]
  let y := Units.map i.toMonoidHom (v.exp x)
  have h : ‖y.val - 1‖ < expRadius p := by
    change ‖i (v.exp x) - 1‖ < _
    simpa using (hi.norm_map_of_map_zero (map_zero i) ((v.exp x).val - 1)).trans_lt
      (v.close_exp hx)
  exact congrArg Units.val (w.exp_log y h).symm
lemma isOpen_pow_range {n : ℕ} (hn : n ≠ 0) :
    IsOpen (Set.range (fun x : v.place.Completionˣ => x ^ n)) := by
  let f : v.place.Completionˣ →* _ := powMonoidHom n
  refine f.range.isOpen_of_mem_nhds (g := 1) ?_
  have hn0 : (n : v.place.Completion) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    (((continuous_id'.div_const (n : v.place.Completion)).tendsto 0)
      (by simpa using Metric.ball_mem_nhds (0 : v.place.Completion) (expRadius_pos p) :
        Metric.ball 0 (expRadius p) ∈ 𝓝 (0 / (n : v.place.Completion))))
  refine mem_of_superset (v.exp_image _ (lt_min hε (expRadius_pos p))) ?_
  rintro _ ⟨x,hx,rfl⟩
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hx
  have hxn : ‖x / n‖ < expRadius p := by
    simpa using (show x / n ∈ Metric.ball 0 (expRadius p) from h (by simpa using hx.1))
  refine ⟨v.exp (x/n), Units.ext ?_⟩
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, v.exp_val hxn, v.exp_val hx.2,
    ← LogTheory.exp_nat_mul hxn, mul_div_cancel₀ _ hn0]
end PPlace
namespace FinPlace
variable (w : FinPlace K)
lemma isOpen_pow_range {n : ℕ} (hn : n ≠ 0) :
    IsOpen (Set.range (fun x : w.place.Completionˣ => x ^ n)) :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  (show PPlace K w.resPrime.val from ⟨w,rfl⟩).isOpen_pow_range hn
lemma exists_small_equivariant_exp :
    ∃ f : w.place.Completion → w.place.Completionˣ, ∃ r > 0,
      (∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x * f y) ∧
      Set.InjOn f (Metric.ball 0 r) ∧
      (∀ ε > 0, f '' Metric.ball 0 ε ∈ 𝓝 1) ∧
      (∀ x, ‖x‖ < r → ∀ e : w.place.Completion →+* w.place.Completion, Isometry e →
        e (f x).val = (f (e x)).val ∧ ‖(f x).val‖ = 1) :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  let v : PPlace K w.resPrime.val := ⟨w,rfl⟩
  ⟨v.exp, _, expRadius_pos w.resPrime.val, fun _ _ => v.exp_add, v.injOn_exp, v.exp_image,
    fun _ hx _ he => ⟨v.exp_map v _ he hx, v.norm_exp hx⟩⟩
end FinPlace
lemma _root_.PadicComplex.IsLog.prod {F : Type*} [NormedField F] {g : F → F}
    {q : ℕ} (hg : IsLog q g) {ι : Type*} (s : Finset ι) (x : ι → F)
    (hx : ∀ i ∈ s, x i ≠ 0) : g (∏ i ∈ s, x i) = ∑ i ∈ s, g (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hg.one]
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hx
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hg.mul hx.1 (Finset.prod_ne_zero_iff.mpr hx.2),
      ih hx.2]
namespace PPlace
variable (v : PPlace K p)
lemma log_norm_formula {F : Type*} [Field F] [CharZero F] [Algebra ℚ_[p] F]
    [Algebra F v.place.Completion] [IsScalarTower ℚ_[p] F v.place.Completion]
    (g : F → F) (τ : F →ₐ[ℚ_[p]] ℂ_[p]) (hτ : ∀ x, τ (g x) = PadicComplex.log (τ x))
    (x : v.place.Completion) :
    g (Algebra.norm F x) = Algebra.trace F _ (v.log x) := by
  have : FiniteDimensional F v.place.Completion := Module.Finite.of_restrictScalars_finite ℚ_[p] _ _
  let := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] F ℂ_[p] := IsScalarTower.of_algebraMap_eq (τ.commutes · |>.symm)
  apply (algebraMap F ℂ_[p]).injective
  change ∀ x, (algebraMap F ℂ_[p]) (g x) = PadicComplex.log ((algebraMap F ℂ_[p]) x) at hτ
  rw [hτ]
  obtain rfl|hx := eq_or_ne x 0
  · simp [v.isLog.at_zero, PadicComplex.log_zero]
  rw [Algebra.norm_eq_prod_embeddings, (PadicComplex.isLog p).prod, trace_eq_sum_embeddings]
  · exact Finset.sum_congr rfl fun σ _ => (v.log_algHom (σ.restrictScalars ℚ_[p]) _).symm
  · exact fun σ _ => (map_ne_zero σ).mpr hx
lemma log_norm (x : v.place.Completion) :
    Padic.log (Algebra.norm ℚ_[p] x) = Algebra.trace ℚ_[p] _ (v.log x) :=
  v.log_norm_formula Padic.log (Algebra.ofId ℚ_[p] ℂ_[p])
    (fun _ => (PadicComplex.log_algebraMap _).symm) x
lemma log_norm_rel {L : Type*} [Field L] [NumberField L] (w : PPlace L p)
    [Algebra v.place.Completion w.place.Completion]
    [IsScalarTower ℚ_[p] v.place.Completion w.place.Completion]
    (x : w.place.Completion) :
    v.log (Algebra.norm v.place.Completion x) = Algebra.trace v.place.Completion _ (w.log x) :=
  w.log_norm_formula v.log (IsAlgClosed.lift (R := ℚ_[p])) (v.log_algHom _) x
end PPlace
section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
lemma nsmul_index_of_finite_coker (n : ℕ) (ha : Function.Injective (fun a : A => n • a))
    (i : A →+ B) (hi : Function.Injective i) (hfin : i.range.FiniteIndex) :
    (nsmulAddMonoidHom (α := B) n).range.index =
      (nsmulAddMonoidHom (α := A) n).range.index *
        Nat.card (nsmulAddMonoidHom (α := B) n).ker := by
  let f : A →+ A := nsmulAddMonoidHom n
  let g : B →+ B := nsmulAddMonoidHom n
  have h : i.range.relIndex (i.range ⊔ g.ker) = Nat.card g.ker := by
    have he : i.range.addSubgroupOf g.ker = ⊥ := by
      refine bot_unique ?_
      rintro ⟨b,hb⟩ ⟨a,rfl⟩
      change n • i a = 0 at hb
      rw [← map_nsmul, ← map_zero i] at hb
      have ha0 : a = 0 := ha (by simpa using hi hb)
      exact AddSubgroup.mem_bot.mpr (Subtype.ext (show i a = 0 from by simp [ha0]))
    rw [AddSubgroup.relIndex_sup_left, AddSubgroup.relIndex, he, AddSubgroup.index_bot]
  have hl := i.range.relIndex_mul_index (show i.range ≤ i.range ⊔ g.ker from le_sup_left)
  rw [h] at hl
  have he := congrArg (fun f : A →+ B => f.range.index)
    (show i.comp f = g.comp i from AddMonoidHom.ext fun a => map_nsmul i n a)
  simp only [AddMonoidHom.range_comp, AddSubgroup.index_map,
    (AddMonoidHom.ker_eq_bot_iff _).mpr hi, sup_bot_eq] at he
  change g.range.index = f.range.index * Nat.card g.ker
  apply mul_left_cancel₀ hfin.index_ne_zero
  calc
    _ = Nat.card g.ker * ((i.range ⊔ g.ker).index * g.range.index) := by rw [← mul_assoc, hl]
    _ = _ := by rw [← he]; ac_rfl
lemma nsmul_index_int (n : ℕ) :
    (nsmulAddMonoidHom (α := ℤ) n).range.index = n := by
  have he : (nsmulAddMonoidHom (α := ℤ) n).range = AddSubgroup.zmultiples (n : ℤ) := by
    ext
    simp [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff, mul_comm]
  rw [he, Int.index_zmultiples, Int.natAbs_natCast]
lemma nsmul_index_prod (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).range.index =
      (nsmulAddMonoidHom (α := A) n).range.index * (nsmulAddMonoidHom (α := B) n).range.index := by
  rw [← AddSubgroup.index_prod]
  congr 1
  ext x
  simp [AddSubgroup.mem_prod, AddMonoidHom.mem_range, Prod.ext_iff, exists_and_right, exists_and_left]
lemma nsmul_index_pi_const (n : ℕ) (ι : Type*) [Fintype ι] :
    (nsmulAddMonoidHom (α := ι → A) n).range.index =
      (nsmulAddMonoidHom (α := A) n).range.index ^ Fintype.card ι := by
  have h : (nsmulAddMonoidHom (α := ι → A) n).range =
      AddSubgroup.pi Set.univ (fun _ => (nsmulAddMonoidHom n).range) := by
    ext
    simp [AddSubgroup.mem_pi, AddMonoidHom.mem_range, funext_iff, Classical.skolem]
  rw [h, AddSubgroup.index_pi, Finset.prod_const, Finset.card_univ]
variable (p)
lemma nsmul_index_padicInt {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := ℤ_[p]) n).range.index = p ^ padicValNat p n := by
  let m := padicValNat p n
  let f := (PadicInt.toZModPow m (p := p)).toAddMonoidHom
  have he : (nsmulAddMonoidHom n).range = f.ker := by
    have hd : (n : ℤ_[p]).valuation = m := by
      rw [← Int.ofNat_inj, ← PadicInt.valuation_coe, PadicInt.coe_natCast,
        Padic.valuation_natCast]
    ext x
    change _ ↔ x ∈ RingHom.ker (PadicInt.toZModPow m)
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, nsmul_eq_mul, eq_comm (b := x), ← dvd_def]
    rw [PadicInt.unitCoeff_spec (Nat.cast_ne_zero.mpr hn), hd, Units.mul_left_dvd]
  have hsur : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr fun x =>
    ⟨(x.val : ℤ_[p]), by simp [f]⟩
  rw [he, AddSubgroup.index_ker, hsur, AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card]
end
lemma exists_small_padic_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] {d : ℕ} (hd : Module.finrank ℚ_[p] E = d)
    {s : Set E} (hs : s ∈ 𝓝 0) :
    ∃ i : (Fin d → ℤ_[p]) →+ E,
      Function.Injective i ∧ (∀ x, i x ∈ s) ∧ Set.range i ∈ 𝓝 0 := by
  let e : (Fin d → ℚ_[p]) ≃L[ℚ_[p]] E := .ofFinrankEq (by simp [hd])
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    ((e.continuous.tendsto 0) (show s ∈ _ from by simpa using hs))
  obtain ⟨c,c0,cε⟩ := NormedField.exists_norm_lt ℚ_[p] hε
  have cn := norm_pos_iff.mp c0
  let coe (x : Fin d → ℤ_[p]) := fun j => (x j : ℚ_[p])
  let i := AddMonoidHom.mk' (fun x => e (c • coe x)) fun x y => by
    have : coe (x + y) = coe x + coe y := by ext; simp [coe]
    rw [this, smul_add, map_add]
  refine ⟨i, fun x y he => ?_, fun x => ?_, ?_⟩
  · have : coe x = coe y := smul_right_injective _ cn (e.injective he)
    exact funext fun j => Subtype.ext (congrFun this j)
  · have hx : ‖coe x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (x j).property
    have hx' : ‖c‖ * ‖coe x‖ < ε := (mul_le_of_le_one_right c0.le hx).trans_lt cε
    exact h (show c • coe x ∈ _ by simpa [norm_smul] using hx')
  · have ht : Tendsto (fun x => c⁻¹ • e.symm x) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_const_smul c⁻¹ |>.comp e.symm.continuous).tendsto 0
    refine mem_of_superset (ht (Metric.closedBall_mem_nhds _ zero_lt_one)) ?_
    intro y hy
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg zero_le_one] at hy
    refine ⟨fun j => ⟨_,hy j⟩, ?_⟩
    change e (c • c⁻¹ • e.symm y) = y
    rw [smul_inv_smul₀ cn, ContinuousLinearEquiv.apply_symm_apply]
namespace PPlace
variable (v : PPlace K p)
lemma finiteIndex_of_isOpen_of_rationalPrime
    (H : AddSubgroup (Additive v.place.Completionˣ))
    (ho : IsOpen (H : Set (Additive v.place.Completionˣ)))
    (h : Additive.ofMul v.rationalPrime ∈ H) : H.FiniteIndex := by
  let q := QuotientAddGroup.mk' H
  obtain ⟨s,hs,hm⟩ := v.exists_compact_mod_rationalPrime
  have : DiscreteTopology (Additive v.place.Completionˣ ⧸ H) := QuotientAddGroup.discreteTopology_iff.mpr ho
  have e : (fun x => q (.ofMul x)) '' s = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H y
    obtain ⟨n,hn⟩ := hm x.toMul
    refine ⟨_, hn, ?_⟩
    change q (x + n • Additive.ofMul v.rationalPrime) = q x
    rw [map_add, show q (n • _) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (H.zsmul_mem h n)]
    exact add_zero (q x)
  have hc : Continuous q := QuotientAddGroup.continuous_mk
  have : CompactSpace (Additive v.place.Completionˣ ⧸ H) := ⟨e ▸ hs.image hc⟩
  have : Finite (Additive v.place.Completionˣ ⧸ H) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩
lemma exists_lattice :
    ∃ f : (ℤ × (Fin v.val.deg → ℤ_[p])) →+ Additive v.place.Completionˣ,
      Function.Injective f ∧ f.range.FiniteIndex := by
  obtain ⟨i,hi,hsmall,ho⟩ := exists_small_padic_lattice v.finrank
    (Metric.ball_mem_nhds 0 (expRadius_pos p))
  simp only [Metric.mem_ball, dist_zero_right] at hsmall
  let g := AddMonoidHom.mk' (fun x => Additive.ofMul (v.exp (i x))) fun x y => by
    rw [map_add, v.exp_add (hsmall x) (hsmall y)]
    rfl
  let P := Additive.ofMul v.rationalPrime
  let f : (ℤ × (Fin v.val.deg → ℤ_[p])) →+ Additive v.place.Completionˣ :=
    AddMonoidHom.mk' (fun x => x.1 • P + g x.2) fun x y => by
      rw [Prod.fst_add, Prod.snd_add, add_smul x.1 y.1 P, map_add, add_add_add_comm]
  refine ⟨f, (injective_iff_map_eq_zero f).mpr ?_,
    v.finiteIndex_of_isOpen_of_rationalPrime _ ?_ ⟨(1,0), by
      change (1 : ℤ) • P + g 0 = P; simp⟩⟩
  · rintro ⟨n,x⟩ he
    change n • P + g x = 0 at he
    have hxlog := congrArg v.logAdd he
    have hP : v.logAdd P = 0 := v.isLog.at_p
    rw [map_add, map_zsmul, hP, smul_zero, zero_add, show v.logAdd (g x) = i x from
      v.log_exp (hsmall x), map_zero, ← i.map_zero] at hxlog
    obtain rfl := hi hxlog
    rw [map_zero, add_zero] at he
    change v.rationalPrime ^ n = 1 at he
    have hn := congrArg (fun x => ‖Units.val x‖) he
    simp only [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_one, norm_one] at hn
    have hanti := zpow_right_strictAnti₀ (norm_pos_iff.mpr v.rationalPrime.ne_zero)
      (LogTheory.norm_p_lt_one p _)
    have : n = 0 := hanti.injective (hn.trans (zpow_zero _).symm)
    rw [this]
    rfl
  · apply f.range.isOpen_of_mem_nhds (g := 0)
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ho
    refine mem_of_superset (v.exp_image ε hε) ?_
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := he hy
    refine ⟨(0,x),?_⟩
    change (0 : ℤ) • P + g x = g x
    simp
lemma index_pow_range {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom (α := v.place.Completionˣ) n).range.index =
      n * (p ^ padicValNat p n)^v.val.deg * Nat.card (rootsOfUnity n v.place.Completion) := by
  obtain ⟨i,hi,hf⟩ := v.exists_lattice
  have ha : Function.Injective (fun x : ℤ × (Fin v.val.deg → ℤ_[p]) => n • x) :=
    nsmul_right_injective hn
  have h := nsmul_index_of_finite_coker n ha i hi hf
  rw [nsmul_index_prod, nsmul_index_int, nsmul_index_pi_const,
    nsmul_index_padicInt p hn, Fintype.card_fin] at h
  exact h
end PPlace
namespace FinPlace
variable (w : FinPlace K)
lemma index_pow_range {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom (α := w.place.Completionˣ) n).range.index =
      n * (w.resPrime.val ^ padicValNat w.resPrime.val n)^w.deg *
        Nat.card (rootsOfUnity n w.place.Completion) :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  (show PPlace K w.resPrime.val from ⟨w,rfl⟩).index_pow_range hn
lemma finiteIndex_pow_range {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom (α := w.place.Completionˣ) n).range.FiniteIndex := by
  have : NeZero n := ⟨hn⟩
  exact ⟨by
    rw [w.index_pow_range hn]
    exact mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ (pow_ne_zero _ w.resPrime.property.ne_zero)))
      Nat.card_pos.ne'⟩
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.LocalIndex ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Function Filter Topology Set
open scoped Classical
section
lemma field_index_ne_zero {L : Type*} [NormedField L] [ProperSpace L]
    (U : Subgroup Lˣ) (ho : IsOpen (U : Set Lˣ))
    (u : Lˣ) (hu : u ∈ U) (hn : 1 < ‖(u : L)‖) :
    U.index ≠ 0 := by
  let V : Set Lˣ := {x | ‖(x : L)‖ ∈ Icc 1 ‖(u : L)‖}
  have hc : IsCompact V := by
    have e : Units.val '' V = {x : L | ‖x‖ ∈ Icc 1 ‖(u : L)‖} := by
      ext x
      constructor
      · rintro ⟨_,h,rfl⟩; exact h
      · exact fun h ↦ ⟨Units.mk0 x (norm_pos_iff.mp (zero_lt_one.trans_le h.1)), h, rfl⟩
    rw [Units.isEmbedding_val₀.isCompact_iff, e]
    exact (isCompact_closedBall (0 : L) ‖(u : L)‖).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
      (fun _ h ↦ mem_closedBall_zero_iff.mpr h.2)
  let f := QuotientGroup.mk' U
  have := QuotientGroup.discreteTopology_iff.mpr ho
  have : Finite (Lˣ ⧸ U) := by
    have hf : Continuous f := QuotientGroup.continuous_mk
    refine finite_univ_iff.mp ((hc.image hf).finite_of_discrete.subset (fun x _ ↦ ?_))
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective U x
    obtain ⟨n,h₁,h₂⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.ne_zero) hn
    have hp := zero_lt_one.trans hn
    refine ⟨x / u^n, ?_, ?_⟩
    · simp only [V, mem_ofPred_eq, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
        norm_div, norm_zpow]
      rw [zpow_add₀ hp.ne', zpow_one, mul_comm] at h₂
      exact ⟨(one_le_div (zpow_pos hp _)).mpr h₁, (div_le_iff₀ (zpow_pos hp _)).mpr h₂.le⟩
    · have : f u = 1 := (QuotientGroup.eq_one_iff _).mpr hu
      rw [map_div, map_zpow, this, one_zpow, div_one]
  exact (show Nat.card (Lˣ ⧸ U) ≠ 0 from Nat.card_pos.ne')
open MAction
section
variable (K L : Type) [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]
  [IsCyclic Gal(L/K)] [ProperSpace L]
private lemma of_regular (A : Type) [CommGroup A]
    (j : (Gal(L/K) → A) →* Lˣ)
    (hi : Injective j) (ho : (j.range : Set Lˣ) ∈ 𝓝 1)
    (hn : ∀ x, ‖(j x : L)‖ = 1)
    (he : ∀ (g : Gal(L/K)) x, field K L g (j x) = j (perm _ _ A g x)) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  obtain ⟨t,ht⟩ := NormedField.exists_one_lt_norm K
  let u : Lˣ := Units.mk0 (algebraMap K L t)
    ((map_ne_zero _).mpr (norm_pos_iff.mp (zero_lt_one.trans ht)))
  have hu : 1 < ‖(u : L)‖ := by simpa [u] using ht
  let f : ((Gal(L/K) → A) × Multiplicative ℤ) →* Lˣ :=
    MonoidHom.mk' (fun x ↦ j x.1 * u ^ x.2.toAdd) (by
      intros; simp [zpow_add, mul_mul_mul_comm])
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨ha,hb⟩ := regular Gal(L/K) A hg
  rw [← field_h0,
    ← transfer _ _ hg (H90_prod _ _ ha (H90_Z g)) (field_H90 K L hg) f,
    h0_prod, hb, one_mul, h0_Z, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]
  · refine (injective_iff_map_eq_one f).mpr ?_
    rintro ⟨x,n⟩ (e : j x * u ^ n.toAdd = 1)
    have hz : n = 1 := by
      apply Multiplicative.toAdd.injective
      apply (zpow_right_strictMono₀ hu).injective
      simpa [norm_mul, hn] using congrArg (fun y : Lˣ ↦ ‖(y : L)‖) e
    refine Prod.ext (hi ?_) hz
    simpa [hz] using e
  · refine field_index_ne_zero _ (f.range.isOpen_of_mem_nhds (g := 1) ?_) u
      ⟨(1, Multiplicative.ofAdd 1), by simp [f]⟩ hu
    refine mem_of_superset ho ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,1), by simp [f]⟩
  · rintro g ⟨x,n⟩
    have hfix : field K L g u = u := Units.ext (g.commutes t)
    change field K L g (j x * u ^ n.toAdd) = _
    rw [map_mul, map_zpow, hfix, he]
    rfl
lemma nonarch_index [CompleteSpace K]
    (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (f : L → Lˣ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x * f y)
    (hi : InjOn f (Metric.ball 0 r))
    (ho : ∀ t > 0, f '' Metric.ball 0 t ∈ 𝓝 1)
    (hn : ∀ x, ‖x‖ < r → ‖(f x : L)‖ = 1)
    (he : ∀ (g : Gal(L/K)) x, ‖x‖ < r → g (f x) = (f (g x) : L)) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  let b := IsGalois.normalBasis K L
  let e := b.equivFun.symm.toContinuousLinearEquiv
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (e.continuous.continuousAt (x := 0)
    (by rw [map_zero]; exact Metric.ball_mem_nhds _ hr))
  let A : AddSubgroup K :=
    { carrier := {x | ‖x‖ < δ}
      add_mem' hx hy := (hu _ _).trans_lt (max_lt hx hy)
      zero_mem' := by simp [hδ]
      neg_mem' := by simp }
  let val (x : Gal(L/K) → Multiplicative A) : Gal(L/K) → K :=
    fun g ↦ (x g).toAdd
  have hv (x) : ‖e (val x)‖ < r := by
    rw [← mem_ball_zero_iff]
    apply h
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
    exact fun g ↦ (x g).toAdd.property
  let j := MonoidHom.mk' (fun x ↦ f (e (val x))) (by
    intro x y
    rw [← hf _ _ (hv x) (hv y), ← map_add]; rfl)
  refine of_regular K L _ j ?_ ?_ (fun x ↦ hn _ (hv x)) ?_
  · intro x y hxy
    have w := e.injective
      (hi (mem_ball_zero_iff.mpr (hv x)) (mem_ball_zero_iff.mpr (hv y)) hxy)
    exact funext (fun g ↦ Multiplicative.toAdd.injective (Subtype.ext (congrFun w g)))
  · obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp
      (e.symm.continuous.continuousAt (x := 0) (by rw [map_zero]; exact Metric.ball_mem_nhds _ hδ))
    refine mem_of_superset (ho t ht) ?_
    rintro _ ⟨y,hy,rfl⟩
    have hy' := hsub hy
    rw [mem_preimage, mem_ball_zero_iff, pi_norm_lt_iff hδ] at hy'
    exact ⟨fun g ↦ Multiplicative.ofAdd ⟨_,hy' g⟩, congrArg f (e.apply_symm_apply y)⟩
  · intro g x
    have m (a) : g (b a) = b (g*a) := by
      unfold b
      rw [IsGalois.normalBasis_apply a, IsGalois.normalBasis_apply (g*a)]
      rfl
    have w : g (e (val x)) = e (val (perm _ _ _ g x)) := by
      change g (b.equivFun.symm _) = b.equivFun.symm _
      rw [b.equivFun_symm_apply, b.equivFun_symm_apply, map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun a ↦ by simp [val, m, perm_apply])
    apply Units.ext
    change g (f (e (val x))) = _
    rw [he g _ (hv x), w]
    rfl
end
open Place
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  {v : FinPlace K} {w : FinPlace L}
lemma open_fin_norm {i : K →+* L} (h : (fin w).comap i = fin v) :
    IsOpen ((normMap h).range : Set (fin v).Completionˣ) := by
  have ho : IsOpen ((powMonoidHom (α := (fin v).Completionˣ) ((fin w).relDeg i)).range :
      Set (fin v).Completionˣ) :=
    v.isOpen_pow_range ((fin w).relDeg_pos i).ne'
  refine Subgroup.isOpen_mono ?_ ho
  rintro _ ⟨x,rfl⟩
  exact ⟨mapUnits h x, normMap_mapUnits h x⟩
variable [Algebra K L] [IsGalois K L]
lemma index_fin_norm
    (h : (fin w).comap (algebraMap K L) = fin v)
    [IsCyclic (MulAction.stabilizer Gal(L/K) (fin w))] :
    (normMap h).range.index = (fin w).relDeg (algebraMap K L) := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  obtain ⟨f,r,hr,hf,hi,ho,he⟩ := w.exists_small_equivariant_exp
  have : IsCyclic Gal((fin w).Completion/(fin v).Completion) :=
    isCyclic_of_surjective _ (stabilizerEquiv h).surjective
  rw [← finrank_eq h]
  refine nonarch_index _ _ IsUltrametricDist.norm_add_le_max f r hr hf hi ho
    (fun x hx ↦ (he x hx (RingHom.id _) isometry_id).2) ?_
  intro g x hx
  obtain ⟨a,rfl⟩ := (stabilizerEquiv h).surjective g
  exact (he x hx _ (map_isometry _ (stabilizer_comap a))).1
open Subgroup
lemma norm_iff_unram_of_isCyclic
    (h : (fin w).comap (algebraMap K L) = fin v)
    [IsCyclic (MulAction.stabilizer Gal(L/K) (fin w))]
    (he : w.relE (algebraMap K L) = 1) (x : (fin v).Completionˣ) :
    x ∈ (normMap h).range ↔ (w.relF (algebraMap K L) : ℤ) ∣ v.ord x := by
  let f := w.relF (algebraMap K L)
  let H := (powMonoidHom f).range.comap v.ordHom
  have mem (y) : y ∈ H ↔ (f : ℤ) ∣ v.ord y := by
    change (∃ z : ℤ, f • z = v.ord y) ↔ _
    simp [dvd_def, @eq_comm _ _ (v.ord y)]
  have hle : (normMap h).range ≤ H := by
    rintro _ ⟨y,rfl⟩
    rw [mem, FinPlace.ord_normMap]
    exact dvd_mul_right _ _
  have hs : Surjective v.ordHom := fun x ↦ v.ord_surjective x.toAdd
  have hr := relIndex_mul_index hle
  rw [index_fin_norm, FinPlace.relDeg_fin, he, one_mul,
    index_comap_of_surjective _ hs, index_pow_Z] at hr
  have hge : H ≤ (normMap h).range := by
    rw [← relIndex_eq_one]
    exact mul_right_cancel₀ (w.relF_pos (algebraMap K L)).ne'
      (hr.trans (one_mul _).symm)
  rw [le_antisymm hle hge]
  exact mem _
end
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Lower ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open MAction Place Filter Function
open scoped Classical
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {s : Set Nat.Primes}
private lemma abv_descend (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    (x : Lˣ)
    (hx : ∀ (g : Gal(L/K)) (w : FinPlace L), w.resPrime ∉ s →
      w.abv x = w.abv (g x)) :
    ∃ a : Kˣ, ∀ w : FinPlace L, w.resPrime ∉ s →
      w.abv x = w.abv (algebraMap K L a) := by
  have lift (v : FinPlace K) :
      ∃ u : (fin v).Completionˣ, ∀ w : FinPlace L, v.resPrime ∉ s →
        w.comap (algebraMap K L) = v → w.abv x = ‖u.val‖ := by
    obtain ⟨w,rfl⟩ := FinPlace.comap_surjective (algebraMap K L) v
    obtain ⟨a,ha⟩ := (w.comap (algebraMap K L)).exists_norm_eq_step_zpow
      ((w.valuation L x).log)
    refine ⟨Units.mk0 a (norm_pos_iff.mp (by rw [ha]; exact zpow_pos (FinPlace.step_pos _) _)),
      ?_⟩
    intro z hw hz
    rw [FinPlace.resPrime_comap] at hw
    obtain ⟨g,rfl⟩ := FinPlace.exists_smul hz.symm
    change _ = ‖a‖
    rw [FinPlace.abv_smul, ← hx g.symm w hw, ha, ← FinPlace.step_pow_relE rfl, he w hw, pow_one]
    exact w.abv_eq_step x.ne_zero
  choose u hu using lift
  let U (v : Place K) : v.Completionˣ := match v with
    | .inf _ => 1
    | .fin v => u v
  have hU : ∀ᶠ v in cofinite, U v ∈ v.subgroup := by
    have hf : ∀ᶠ w : Place L in cofinite, w.abv x = 1 := hasFiniteMulSupport x.ne_zero
    rw [eventually_iff_fin] at hf ⊢
    filter_upwards [eventually_iff_fin.mp (places_finite (K := K) hs).eventually_cofinite_notMem,
      FinPlace.eventually_above (algebraMap K L) hf] with v hv h
    obtain ⟨w⟩ := (inferInstance : Nonempty (FinPlace.Above (algebraMap K L) v))
    exact (mem_subgroup _ _).mpr fun _ ↦ (hu v _ hv w.property).symm.trans (h w)
  obtain ⟨y,hy,a,h⟩ := hc.factor ⟨U,hU⟩
  refine ⟨a, fun w hw ↦ ?_⟩
  let v := w.comap (algebraMap K L)
  have hv : v.resPrime ∉ s := by simpa [v] using hw
  have e₁ := (mem_subgroup (fin v) _).mp (Idele.mem_level.mp hy _ hv) (by simp)
  have e₂ : u v = y (fin v) * Idele.diag a (fin v) :=
    congrArg (fun x : Idele K ↦ x (fin v)) h
  rw [hu v w hv rfl, e₂, Units.val_mul, norm_mul, e₁, one_mul, Idele.diag_apply_val,
    Place.norm_algebraMap]
  exact FinPlace.abv_comap _ _ _
private def sun (K L : Type) [Field K] [Field L] [NumberField L]
    [Algebra K L] (s : Set Nat.Primes) :
    MAction Gal(L/K) (SUnits L s) where
  toFun g := SUnits.map g.toAlgHom.toRingHom
  map_one' := rfl
  map_mul' _ _ := rfl
omit [IsGalois K L] in
private lemma N_sun_val (x : SUnits L s) :
    ((sun K L s).N x).val = (field K L).N x.val := by
  rw [N_apply, N_apply]
  exact map_prod (SUnits L s).subtype _ _
private lemma h0_sun :
    (sun K L s).h0 = (SUnits.norm (S := s) (L := L) K).range.index := by
  let i := SUnits.map (S := s) (algebraMap K L)
  refine h0_eq _ i ?_ ?_ _ ?_
  · intro a b h
    exact Subtype.ext (Units.map_injective (algebraMap K L).injective
      (congrArg Subtype.val h))
  · apply le_antisymm
    · rintro _ ⟨a,rfl⟩ g
      exact Subtype.ext (Units.ext (g.commutes _))
    intro x hx
    have : x.val ∈ (field K L).fixed := fun g ↦ congrArg Subtype.val (hx g)
    rw [field_fixed] at this
    obtain ⟨a,ha⟩ := this
    exact ⟨⟨a,(map_mem_SUnits _ _).mp (ha.symm ▸ x.property)⟩, Subtype.ext ha⟩
  · intro x
    apply Subtype.ext
    rw [N_sun_val, field_N]
    rfl
private lemma H90_sun (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    [IsCyclic Gal(L/K)] {g : Gal(L/K)} (hg : ∀ a, a ∈ Subgroup.zpowers g) :
    (sun K L s).H90 g := by
  intro y (hy : (sun K L s).N y = 1)
  have : y.val ∈ (field K L).N.ker := by
    rw [MonoidHom.mem_ker, ← N_sun_val, hy]; rfl
  obtain ⟨x,hx⟩ := field_H90 K L hg this
  have e (w : FinPlace L) (hw : w.resPrime ∉ s) : w.abv x = w.abv (g x) := by
    have h := y.property w hw
    rw [← hx, D_apply, Units.val_div_eq_div_val, map_div₀,
      div_eq_one_iff_eq (w.abv.pos (Units.ne_zero _)).ne'] at h
    exact h
  have ex (a : Gal(L/K)) (w : FinPlace L) (hw : w.resPrime ∉ s) :
      w.abv x = w.abv (a x) := by
    obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
    change _ = w.abv ((g ^ n) x)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      have := e (w.comap (g ^ n : Gal(L/K)).toAlgHom.toRingHom) (by simp [hw])
      rw [FinPlace.abv_comap, FinPlace.abv_comap] at this
      exact this
  obtain ⟨a,ha⟩ := abv_descend hs hc he x ex
  let b := Units.map (algebraMap K L).toMonoidHom a
  have hb : field K L g b = b := Units.ext (g.commutes _)
  have hm : x / b ∈ SUnits L s := by
    intro w hw
    rw [Units.val_div_eq_div_val, map_div₀, div_eq_one_iff_eq (w.abv.pos b.ne_zero).ne']
    exact ha w hw
  refine ⟨⟨x / b, hm⟩, Subtype.ext ?_⟩
  change (field K L).D g (x / b) = _
  rw [map_div, hx, D_apply, hb, div_self', div_one]
private abbrev placeAction (K L : Type) [Field K] [Field L] [NumberField L]
    [Algebra K L] (s : Set Nat.Primes) :
    MulAction Gal(L/K) (places L s) where
  smul g w := ⟨g • w.val, (comap_mem_places _ _).mpr w.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
local instance _inst_placeAction (K L : Type) [Field K] [Field L] [NumberField L] [Algebra K L] (s : Set Nat.Primes) : MulAction Gal(L/K) (places L s) := placeAction K L s
section
variable [Fintype (places L s)]
private def embed : (places L s → Multiplicative ℤ) →* SUnits L s × Multiplicative ℤ :=
  MonoidHom.mk' (fun x ↦
    let (a,n) := SUnits.augmented (fun w ↦ (x w).toAdd)
    (a.toMul, Multiplicative.ofAdd n)) (by
      intro x y
      simp only
      rw [show (fun w ↦ ((x*y) w).toAdd) =
        (fun w ↦ (x w).toAdd) + (fun w ↦ (y w).toAdd) from rfl, map_add]
      rfl)
private lemma embed_injective : Injective (embed (L := L) (s := s)) :=
  SUnits.augmented_injective (K := L) (S := s)
private lemma embed_index : (embed (L := L) (s := s)).range.index ≠ 0 := by
  have : Finite (_ ⧸ (embed (L := L) (s := s)).range) :=
    SUnits.augmented_cokernel_finite (K := L) (S := s)
  exact (Nat.card_pos (α := _ ⧸ (embed (L := L) (s := s)).range)).ne'
private lemma embed_apply (x : places L s → Multiplicative ℤ) :
    embed x = (∏ w, SUnits.family w ^ (x w).toAdd, ∏ w, x w) := by
  simp [embed, SUnits.augmented_apply]
omit [IsGalois K L] [NumberField K] in
private lemma embed_equiv (g : Gal(L/K)) (x : places L s → Multiplicative ℤ) :
    MAction.prod (sun K L s) (Z Gal(L/K)) g (embed x) =
      embed (perm _ _ _ g x) := by
  rw [embed_apply, embed_apply]
  apply Prod.ext
  · change sun K L s g (∏ w, _) = ∏ w, _
    rw [map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun w ↦ ?_)
    rw [perm_apply, MulAction.toPerm_apply, inv_smul_smul, map_zpow]
    congr 1
    exact SUnits.family_equivariant g.toRingEquiv (comap_smul_self g w.val)
  · exact Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun w ↦ by
      rw [perm_apply, MulAction.toPerm_apply, inv_smul_smul])
end
lemma index_sunits (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    [IsCyclic Gal(L/K)] [Fintype (places K s)]
    (z : ∀ v : places K s, Above (algebraMap K L) v.val) :
    (SUnits.norm (S := s) (L := L) K).range.index * Module.finrank K L =
      ∏ v, (z v).val.relDeg (algebraMap K L) := by
  let := (places_finite (K := L) hs).fintype
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  let b (w : places L s) : places K s :=
    ⟨_, (comap_mem_places (algebraMap K L) _).mpr w.property⟩
  let r (v : places K s) : places L s :=
    ⟨(z v).val, (comap_mem_places (algebraMap K L) _).mp (by
      rw [(z v).property]; exact v.property)⟩
  have ho (w) : ∃ a : Gal(L/K), a • w = r (b w) := by
    obtain ⟨a,ha⟩ := Place.exists_smul (z (b w)).property.symm
    exact ⟨a,Subtype.ext ha⟩
  have hd (v) : (z v).val.relDeg (algebraMap K L) =
      Nat.card (MulAction.stabilizer Gal(L/K) (r v)) := by
    have e : MulAction.stabilizer Gal(L/K) (r v) = MulAction.stabilizer Gal(L/K) (z v).val :=
      Subgroup.ext (fun _ ↦ Subtype.ext_iff)
    rw [e, Place.card_stabilizer]
  obtain ⟨ha,hb⟩ := herbrand_perm (Multiplicative ℤ) hg b r
    (fun a w ↦ Subtype.ext (comap_smul a w.val)) (fun v ↦ Subtype.ext (z v).property)
    ho _ hd (fun _ ↦ pow_left_injective (relDeg_pos _ _).ne')
  have transfer_eq := transfer _ _ hg ha
    (H90_prod _ _ (H90_sun hs hc he hg) (H90_Z g)) embed embed_injective embed_index embed_equiv
  rw [hb, h0_prod, h0_sun, h0_Z, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank] at transfer_eq
  simpa [index_pow_Z] using transfer_eq.symm
lemma mem_norm_id (x : Idele K) :
    x ∈ (Idele.normMap (algebraMap K L)).range ↔
    ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
      x v ∈ (Place.normMap h).range := by
  constructor
  · rintro ⟨y,rfl⟩ v w h
    rw [Idele.normMap_apply]
    refine prod_mem (fun z _ ↦ ?_)
    rw [Place.range_normMap_eq h z.property]
    exact ⟨_, rfl⟩
  intro hx
  have hv (v : Place K) : ∃ y : Idele L,
      Idele.normMap (algebraMap K L) y v = x v ∧
      (x v ∈ v.subgroup → ∀ w, y w ∈ w.subgroup) := by
    obtain ⟨z⟩ := (inferInstance : Nonempty (Above (algebraMap K L) v))
    obtain ⟨a,ha⟩ := hx _ _ z.property
    refine ⟨Idele.single z.val a, ?_, fun h w ↦ ?_⟩
    · rw [Idele.normMap_single z.property, Idele.single_same, ha]
    · obtain rfl | hw := eq_or_ne w z.val
      · rwa [Idele.single_same, ← Place.normMap_mem z.property, ha]
      rw [Idele.single_ne hw]; exact one_mem _
  choose y hy hmem using hv
  refine ⟨⟨fun w ↦ y (w.comap (algebraMap K L)) w, ?_⟩, Idele.ext (fun v ↦ ?_)⟩
  · filter_upwards [(Place.tendsto_comap (algebraMap K L)).eventually x.2] with w hw
    exact hmem _ hw _
  erw [← hy v, Idele.normMap_apply, Idele.normMap_apply]
  exact Finset.prod_congr rfl (fun z _ ↦
    congrArg (fun t ↦ normMap z.property (y t z.val)) z.property)
open Subgroup
lemma index_pi_dep {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Group (A i)]
    (H : ∀ i, Subgroup (A i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simp only [index, ← Nat.card_pi]
  apply Nat.card_congr
  refine Equiv.trans ?_ (Setoid.piQuotientEquiv _).symm
  apply Quotient.congrRight
  intro x y
  rw [QuotientGroup.leftRel_pi]
omit [IsGalois K L] in
private lemma diag_norm (x : Lˣ) :
    Idele.normMap (algebraMap K L) (Idele.diag x) =
      Idele.diag (Units.map (Algebra.norm K) x) :=
  Idele.ext (fun v ↦ prod_normMap v x)
private lemma global_index [IsCyclic Gal(L/K)] (hs : s.Finite)
    (hc : Idele.Clears K s) (hc' : Idele.Clears L s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    (z : ∀ v, Above (algebraMap K L) v)
    (U : ∀ v : Place K, Subgroup v.Completionˣ)
    (hu : (Idele.normMap (algebraMap K L)).range = Idele.box U)
    (hi : ∀ v, (U v).index = (z v).val.relDeg (algebraMap K L))
    (ho : ∀ v ∉ places K s, v.subgroup ≤ U v) :
    let k := ((Idele.diag (K := K)).range ⊔
      (Idele.normMap (algebraMap K L)).range).index
    k ≠ 0 ∧ Module.finrank K L ∣ k := by
  let H := (Idele.normMap (algebraMap K L)).range ⊓ Idele.restricted K s
  have hrepl : Idele.diag.range ⊔ (Idele.normMap (algebraMap K L)).range =
      H ⊔ Idele.diag.range := by
    rw [sup_comm]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup inf_le_left le_rfl)
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,a,rfl⟩ := hc'.factor x
    rw [map_mul, diag_norm]
    exact mul_mem (mem_sup_left ⟨⟨_,rfl⟩, Idele.normMap_mem_restricted _ hy⟩)
      (mem_sup_right ⟨_,rfl⟩)
  have ht : Idele.tail (places K s) ≤ H := by
    intro x hx
    refine ⟨?_, (Idele.mem_tail.mp hx).1⟩
    rw [hu]
    apply Idele.mem_box.mpr
    obtain ⟨h₁,h₂⟩ := Idele.mem_tail_iff.mp hx
    intro v
    by_cases hv : v ∈ places K s
    · rw [h₂ v hv]; exact one_mem _
    exact ho v hv (h₁ v)
  have hf := places_finite (K := K) hs
  let V := Subgroup.pi Set.univ (fun v : places K s ↦ U v.val)
  have hp : H.comap (Idele.packs _ hf) = V := by
    ext x
    rw [Subgroup.mem_comap, show H = Idele.box U ⊓ Idele.restricted K s from by rw [← hu],
      Subgroup.mem_inf, and_iff_left (Idele.packs_mem_level _ x), Idele.mem_box]
    constructor
    · intro h v _
      specialize h v.val
      rwa [Idele.packs_of_mem _ _ v.property] at h
    · intro h v
      by_cases hv : v ∈ places K s
      · rw [Idele.packs_of_mem _ _ hv]
        exact h ⟨_,hv⟩ trivial
      · rw [Idele.packs_of_notMem _ _ hv]
        exact one_mem _
  rw [hrepl, hc.ray_index hs ht inf_le_right, hp]
  let D := (Idele.block (places K s)).comp Idele.diag
  let W := (SUnits K s).map D
  let j := D.comp (SUnits K s).subtype
  have hW : j.range = W := by
    simp [j, W, MonoidHom.range_comp]
  have hd : V.relIndex W ∣ (SUnits.norm (S := s) (L := L) K).range.index := by
    rw [← hW, ← index_comap]
    apply index_dvd_of_le
    rintro _ ⟨a,rfl⟩ v _
    have : Idele.diag (SUnits.norm K a).val ∈ Idele.box U := by
      rw [← hu]
      exact ⟨_, diag_norm a.val⟩
    exact (Idele.mem_box.mp this) v.val
  let := hf.fintype
  have hv : V.index = ∏ v : places K s, (z v.val).val.relDeg (algebraMap K L) := by
    simp [V, index_pi_dep, hi]
  have e := relIndex_mul_index (show V ≤ V ⊔ W from le_sup_left)
  rw [relIndex_sup_left, hv] at e
  have nz : V.relIndex W ≠ 0 ∧ (V ⊔ W).index ≠ 0 :=
    mul_ne_zero_iff.mp (e.symm ▸ Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ (relDeg_pos _ _).ne'))
  refine ⟨nz.2, ?_⟩
  change _ ∣ (V ⊔ W).index
  apply (mul_dvd_mul_iff_left nz.1).mp
  rw [e, ← index_sunits hs hc he (fun v ↦ z v.val)]
  exact mul_dvd_mul_right hd _
lemma lower_of_local
    (open_local : ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
      IsOpen ((normMap h).range : Set v.Completionˣ))
    (index_local : ∀ v w (h : (w : Place L).comap (algebraMap K L) = v)
      [IsCyclic (MulAction.stabilizer Gal(L/K) w)],
      (normMap h).range.index = w.relDeg (algebraMap K L))
    (units_unram : ∀ (v : FinPlace K) (w : FinPlace L)
      (h : (fin w).comap (algebraMap K L) = fin v),
      w.relE (algebraMap K L) = 1 →
      (fin v).subgroup ≤ (normMap h).range)
    (ck : ∃ s : Set Nat.Primes, s.Finite ∧ Idele.Clears K s)
    (cl : ∃ s : Set Nat.Primes, s.Finite ∧ Idele.Clears L s) :
    NormBoundAt K L := by
  obtain ⟨k,hfk,hck⟩ := ck
  obtain ⟨l,hfl,hcl⟩ := cl
  let r := {w : FinPlace L | w.relE (algebraMap K L) ≠ 1}
  have hr : r.Finite := FinPlace.eventually_relE _
  let s := k ∪ l ∪ FinPlace.resPrime '' r
  have hs := (hfk.union hfl).union (hr.image FinPlace.resPrime)
  have he (w : FinPlace L) (hw : w.resPrime ∉ s) : w.relE (algebraMap K L) = 1 :=
    by_contra fun h ↦ hw (.inr ⟨w,h,rfl⟩)
  let z (v) : Above (algebraMap K L) v := Classical.ofNonempty
  let U v := (normMap (z v).property).range
  have hu : (Idele.normMap (algebraMap K L)).range = Idele.box U := by
    ext x
    rw [mem_norm_id, Idele.mem_box]
    refine ⟨fun h v ↦ h _ _ (z v).property, fun h v w hv ↦ ?_⟩
    rw [range_normMap_eq hv (z v).property]
    exact h v
  have ho (v) (hv : v ∉ places K s) : v.subgroup ≤ U v := by
    obtain (_|v) := v
    · exact (hv trivial).elim
    unfold U
    obtain ⟨w,hw⟩ := FinPlace.comap_surjective (algebraMap K L) v
    rw [range_normMap_eq (z (fin v)).property (FinPlace.over_ hw)]
    refine units_unram _ _ _ (he w ?_)
    rw [← FinPlace.resPrime_comap (algebraMap K L), hw]
    exact hv
  refine ⟨?_, mem_norm_id, ?_, index_local⟩
  · rw [hu]
    exact Idele.isOpen_box (fun v ↦ open_local _ _ _)
      ((places_finite hs).eventually_cofinite_notMem.mono ho)
  intro _
  exact global_index hs (hck.mono (fun _ h ↦ .inl (.inl h)))
    (hcl.mono (fun _ h ↦ .inl (.inr h))) he z U hu (fun v ↦ index_local _ _ _) ho
theorem NormBound.assemblyStep : NormBound := by
  intro K L _ _ _ _ _ _
  refine lower_of_local ?_ ?_ ?_ (Idele.exists_clears K) (Idele.exists_clears L)
  · rintro v (w|w) h <;> subst v
    · exact Infinity.isOpen_range_normMap rfl
    · exact open_fin_norm rfl
  · rintro v (w|w) h inst <;> subst v
    · exact Infinity.index_range_normMap rfl
    · exact index_fin_norm rfl
  · intro v w h he x hx
    have := FinPlace.isCyclic_stabilizer he
    rw [norm_iff_unram_of_isCyclic h he x, Idele.mem_subgroup_ord.mpr hx]
    exact dvd_zero _
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ModCyc ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Complex
open scoped Real
public def tateChar (n : ℕ) : AddChar (ZMod n) qbar :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    { toFun := fun a => ⟨ZMod.stdAddChar a, by
        change IsIntegral ℚ _
        apply IsIntegral.of_pow (NeZero.pos n)
        rw [← AddChar.map_nsmul_eq_pow]
        simp [isIntegral_one]⟩
      map_zero_eq_one' := Subtype.ext ZMod.stdAddChar.map_zero_eq_one
      map_add_eq_mul' := fun a b => Subtype.ext (ZMod.stdAddChar.map_add_eq_mul a b) }
public def tateRoot (n : ℕ) : qbar := tateChar n 1
@[simp] theorem tateChar_one (n : ℕ) : tateChar n 1 = tateRoot n := rfl
theorem coe_tateChar {n : ℕ} [NeZero n] (a : ZMod n) :
    (tateChar n a : ℂ) = ZMod.stdAddChar a := by
  rw [tateChar, dif_neg (NeZero.ne n)]
  rfl
theorem coe_tateChar_intCast (n : ℕ) (a : ℤ) :
    (tateChar n (a : ZMod n) : ℂ) = exp (2 * π * I * a / n) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [coe_tateChar, ZMod.stdAddChar_coe]
theorem coe_tateRoot (n : ℕ) :
    (tateRoot n : ℂ) = exp (2 * π * I / n) := by
  simpa using coe_tateChar_intCast n 1
theorem isPrimitiveRoot_tateRoot (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (tateRoot n) n := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ qbar.val.injective
  change IsPrimitiveRoot (tateRoot n : ℂ) n
  rw [coe_tateRoot]
  exact Complex.isPrimitiveRoot_exp n (NeZero.ne _)
theorem injective_tateChar (n : ℕ) [NeZero n] : Function.Injective (tateChar n) := by
  intro x y h
  apply ZMod.injective_stdAddChar
  rw [← coe_tateChar, ← coe_tateChar, h]
theorem tateChar_natCast (n a : ℕ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_nsmul_eq_pow a 1
theorem tateChar_intCast (n : ℕ) (a : ℤ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_zsmul_eq_zpow a 1
@[simp] theorem tateChar_ne_zero {n : ℕ} (a : ZMod n) : tateChar n a ≠ 0 := by
  intro h
  simpa [h] using (tateChar n).map_add_eq_mul a (-a)
@[simp] theorem tateRoot_ne_zero (n : ℕ) : tateRoot n ≠ 0 := tateChar_ne_zero _
@[simp] theorem tateChar_pow {n : ℕ} (a : ZMod n) : tateChar n a ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp
@[simp] theorem tateRoot_pow (n : ℕ) : tateRoot n ^ n = 1 := tateChar_pow _
theorem exists_tateChar {n : ℕ} [NeZero n] {z : qbar} (hz : z ^ n = 1) :
    ∃ a : ZMod n, tateChar n a = z := by
  obtain ⟨i, _, rfl⟩ := (isPrimitiveRoot_tateRoot n).eq_pow_of_pow_eq_one hz
  exact ⟨_, tateChar_natCast n i⟩
theorem tateRoot_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) :
    tateRoot n ^ (n / m) = tateRoot m := by
  apply Subtype.ext
  change (tateRoot n : ℂ) ^ (n / m) = _
  rw [coe_tateRoot, coe_tateRoot, ← Complex.exp_nat_mul, Nat.cast_div h]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  congr 1
  field_simp
  exact_mod_cast (ne_zero_of_dvd_ne_zero (NeZero.ne n) h)
theorem tateChar_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    tateChar n a ^ (n / m) = tateChar m (a.cast : ZMod m) := by
  rw [← ZMod.natCast_zmod_val a, ZMod.cast_natCast h,
    tateChar_natCast, pow_right_comm, tateRoot_pow_div h, tateChar_natCast]
public def modCyc (n : ℕ) : GQ →* (ZMod n)ˣ :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    (modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity).comp
      (MulSemiringAction.toRingAut GQ qbar)
theorem modCyc_apply (n : ℕ) [NeZero n] (σ : GQ) :
    modCyc n σ =
      modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity
        σ.toRingEquiv := by
  rw [modCyc, dif_neg (NeZero.ne n)]
  rfl
theorem modCyc_spec (σ : GQ) {n : ℕ} [NeZero n] {z : qbar} (hz : z ^ n = 1) :
    σ z = z ^ (modCyc n σ).val.val := by
  rw [modCyc_apply]
  exact modularCyclotomicCharacter.spec qbar
    (isPrimitiveRoot_tateRoot n).card_rootsOfUnity σ.toRingEquiv
    (rootsOfUnity.mkOfPowEq z hz).property
theorem gal_tateChar (σ : GQ) {n : ℕ} (a : ZMod n) :
    σ (tateChar n a) = tateChar n ((modCyc n σ).val * a) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [modCyc_spec _ (tateChar_pow _), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val]
theorem gal_tateRoot (σ : GQ) (n : ℕ) :
    σ (tateRoot n) = tateChar n (modCyc n σ).val := by
  simpa using gal_tateChar σ (1 : ZMod n)
theorem cast_modCyc {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GQ) :
    ((modCyc n σ).val.cast : ZMod m) = (modCyc m σ).val := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  apply injective_tateChar
  rw [← tateChar_pow_div h, ← gal_tateRoot, ← gal_tateRoot, ← map_pow, tateRoot_pow_div h]
theorem isLocallyConstant_modCyc (n : ℕ) : IsLocallyConstant (modCyc n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n
    simp [modCyc]
  have : NeZero n := ⟨h⟩
  filter_upwards [eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (tateRoot n)) σ] with τ hτ
  exact Units.ext (injective_tateChar _ (by rwa [← gal_tateRoot, ← gal_tateRoot]))
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.ArchCyc ===
section
namespace OAI.NumberTheory.Transcendence.Arith
lemma modCyc_conjQ (n : ℕ) [NeZero n] :
    modCyc n conjQ = -1 := by
  apply Units.ext
  apply injective_tateChar
  rw [← gal_tateRoot, Units.val_neg, Units.val_one,
    show (-1:ZMod n) = ((-1:ℤ):ZMod n) by simp]
  apply Subtype.ext
  rw [coe_conjQ, coe_tateChar_intCast, coe_tateRoot, ← Complex.exp_conj]
  simp [map_ofNat]
lemma modCyc_archConj (n : ℕ) [NeZero n] (g : GQ) :
    modCyc n (archConj g) = -1 := by
  rw [archConj, map_mul, map_mul, map_inv, mul_comm _ (modCyc n conjQ),
    mul_assoc, inv_mul_cancel, mul_one, modCyc_conjQ]
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Torsion.ZHat ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
public instance zhatFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
public abbrev ZHat := ∀ p : Nat.Primes, ℤ_[p.val]
public abbrev QZ := AddCircle (1 : ℚ)
namespace ZHat
open Function Topology Filter
public def proj (p : Nat.Primes) : ZHat →+* ℤ_[p.val] :=
  Pi.evalRingHom _ _
@[simp] lemma proj_apply (p : Nat.Primes) (x : ZHat) : proj p x = x p := rfl
lemma continuous_proj (p : Nat.Primes) : Continuous (proj p) :=
  continuous_apply p
lemma surjective_proj (p : Nat.Primes) : Surjective (proj p) := by
  classical
  exact fun x => ⟨Pi.single p x, by simp⟩
lemma dvd_iff {x y : ZHat} : x ∣ y ↔ ∀ p, x p ∣ y p := by
  refine ⟨fun h p => map_dvd (proj p) h, fun h => ?_⟩
  choose z hz using h
  exact ⟨z, funext hz⟩
lemma prime_pow_dvd (p : Nat.Primes) (k : ℕ) {x : ZHat} :
    (p.val : ZHat) ^ k ∣ x ↔ (p.val : ℤ_[p.val]) ^ k ∣ x p := by
  simp only [dvd_iff, Pi.pow_apply, Pi.natCast_apply]
  refine ⟨fun h => h p, fun h q => ?_⟩
  rcases eq_or_ne q p with (rfl | hp)
  · exact h
  · have hunit : IsUnit (p.val : ℤ_[q.val]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.coprime_primes q.2 p.2]
      exact fun e => hp (Subtype.ext e)
    exact (hunit.pow k).dvd
public instance : CharZero ZHat := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  constructor
  intro m n h
  simpa using congrArg (proj p) h
lemma exists_mod (m : ℕ) (h : m ≠ 0) :
    ∃ f : ZHat →+* ZMod m, ∀ x, f x = 0 → (m : ZHat) ∣ x := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    let q : Nat.Primes := ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    change ∃ f : ZHat →+* ZMod (q.val ^ k), _
    refine ⟨(PadicInt.toZModPow k).comp (proj q), fun x hx => ?_⟩
    rw [Nat.cast_pow, prime_pow_dvd q]
    rwa [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  | coprime a b ha hb hc ia ib =>
    obtain ⟨f, hf⟩ := ia (by omega)
    obtain ⟨g, hg⟩ := ib (by omega)
    let e := (ZMod.chineseRemainder hc).symm
    refine ⟨e.toRingHom.comp (f.prod g), fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (e.map_eq_zero_iff.mp hx)
    have hab : IsCoprime (a : ZHat) (b : ZHat) := by
      simpa using hc.isCoprime.map (Int.castRingHom ZHat)
    rw [Nat.cast_mul]
    exact hab.mul_dvd (hf x h₁) (hg x h₂)
public def mod (m : ℕ) [NeZero m] : ZHat →+* ZMod m :=
  (exists_mod m (NeZero.ne _)).choose
section Mod
variable (m : ℕ) [NeZero m]
lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp
lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]
lemma dvd_sub_mod_val (x : ZHat) : (m : ZHat) ∣ x - (mod m x).val := by
  rw [← mod_eq]
  simp
lemma ker_mod : RingHom.ker (mod m) = Ideal.span {(m : ZHat)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, mod_eq_zero]
lemma surjective_mod : Surjective (mod m) :=
  ZMod.ringHom_surjective _
lemma eq_mod (f : ZHat →+* ZMod m) : f = mod m := by
  ext x
  simpa [sub_eq_zero] using map_dvd f (dvd_sub_mod_val m x)
lemma continuous_mod : Continuous (mod m) := by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s, {x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y, rfl⟩ := surjective_mod m i
  let f (z : ZHat) := (m : ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq, mod_eq, dvd_def, sub_eq_iff_eq_add, Set.mem_range, f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod
lemma cast_mod {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : ZHat) :
    (mod n x).cast = mod m x := by
  exact DFunLike.congr_fun (eq_mod _ ((ZMod.castHom h (ZMod m)).comp (mod n))) _
lemma mod_eq_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) {x y : ZHat}
    (e : mod n x = mod n y) : mod m x = mod m y := by
  rw [← cast_mod h x, ← cast_mod h y, e]
lemma mod_prime_pow (p : Nat.Primes) (k : ℕ) (x : ZHat) :
    mod (p.val ^ k) x = PadicInt.toZModPow k (x p) :=
  DFunLike.congr_fun (eq_mod _ ((PadicInt.toZModPow k).comp (proj p))).symm _
lemma mod_prime (p : Nat.Primes) (x : ZHat) :
    mod p.val x = PadicInt.toZMod (x p) :=
  DFunLike.congr_fun (eq_mod _ (PadicInt.toZMod.comp (proj p))).symm _
lemma eq_of_mod {x y : ZHat} (h : ∀ m : ℕ, [NeZero m] → mod m x = mod m y) :
    x = y := by
  funext p
  refine PadicInt.ext_of_toZModPow.mp (fun k => ?_)
  rw [← mod_prime_pow, ← mod_prime_pow, h]
lemma exists_all_pnat {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : ℕ+ → Set X) (hc : ∀ m, IsClosed (s m)) (hne : ∀ m, (s m).Nonempty)
    (hd : ∀ (m n : ℕ+), m.val ∣ n.val → s n ⊆ s m) :
    ∃ x, ∀ m, x ∈ s m := by
  simp only [← Set.mem_iInter]
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s ?_ hne
    (fun m => (hc m).isCompact) hc
  intro m n
  exact ⟨m*n, hd _ _ (dvd_mul_right m.val n.val), hd _ _ (dvd_mul_left n.val m.val)⟩
lemma exists_of_compatible (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) :
    ∃ x, ∀ m : ℕ+, mod m x = f m := by
  apply exists_all_pnat (fun m => {x | mod m x = f m}) (fun m =>
    isClosed_eq (continuous_mod _) continuous_const) (fun m => surjective_mod _ _)
  intro m n d x hx
  change mod m x = f m
  rw [← cast_mod d, show mod n x = f n from hx, h _ _ d]
public def lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) : ZHat :=
  (exists_of_compatible f h).choose
@[simp]
lemma mod_lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m)
    (m : ℕ+) : mod m (lift f h) = f m :=
  (exists_of_compatible f h).choose_spec m
lemma hasBasis_mod (x : ZHat) :
    (𝓝 x).HasBasis (fun _ : ℕ+ => True) (fun m => {y | mod m y = mod m x}) := by
  constructor
  intro s
  simp only [true_and]
  constructor
  · intro hs
    obtain ⟨u, hus, hu, hx⟩ := mem_nhds_iff.mp hs
    by_contra! h
    let t (m : ℕ+) := {y | mod m y = mod m x} ∩ uᶜ
    have hc m : IsClosed (t m) :=
      (isClosed_eq (continuous_mod _) continuous_const).inter hu.isClosed_compl
    have hn m : (t m).Nonempty := by
      obtain ⟨y, h₁, h₂⟩ := Set.not_subset.mp (h m)
      exact ⟨y, h₁, fun hy => h₂ (hus hy)⟩
    obtain ⟨y, hy⟩ := exists_all_pnat t hc hn
      (fun _ _ d _ hz => ⟨mod_eq_of_dvd d hz.1, hz.2⟩)
    have he : y = x := eq_of_mod (fun m _ => (hy ⟨m, NeZero.pos _⟩).1)
    subst y
    exact (hy 1).2 hx
  · rintro ⟨m, hm⟩
    exact mem_of_superset ((continuous_mod (m:ℕ)).continuousAt
      (show {mod m x} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)) hm
lemma tendsto_iff {X : Type*} {l : Filter X} {f : X → ZHat} {x : ZHat} :
    Tendsto f l (𝓝 x) ↔ ∀ m : ℕ+, ∀ᶠ i in l, mod m (f i) = mod m x := by
  simp only [(hasBasis_mod x).tendsto_right_iff, true_implies, Set.mem_ofPred_eq]
lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ZHat} :
    Continuous f ↔ ∀ m : ℕ+, Continuous (mod m ∘ f) := by
  refine ⟨fun h m => (continuous_mod _).comp h, fun h => ?_⟩
  exact continuous_iff_continuousAt.mpr (fun x => tendsto_iff.mpr (fun m =>
    (h m).continuousAt (show {mod m (f x)} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)))
lemma denseRange_natCast : DenseRange (Nat.cast : ℕ → ZHat) := by
  intro x
  refine mem_closure_iff_nhds.mpr (fun t ht => ?_)
  obtain ⟨m, _, hm⟩ := (hasBasis_mod x).mem_iff.mp ht
  exact ⟨(mod m x).val, hm (by simp), (mod m x).val, rfl⟩
lemma denseRange_intCast : DenseRange (Int.cast : ℤ → ZHat) := by
  intro x
  refine closure_mono ?_ (denseRange_natCast x)
  rintro _ ⟨n, rfl⟩
  exact ⟨(n:ℤ), by simp⟩
end ZHat
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField
variable {K : Type*} [Field K] [NumberField K]
namespace Idele
public def cycloHat : Idele K →* ZHat where
  toFun x p := cyclo p.val x
  map_one' := by funext; simp
  map_mul' x y := by funext; simp
@[simp] lemma cycloHat_apply (x : Idele K) (p : Nat.Primes) :
    cycloHat x p = cyclo p.val x := rfl
lemma continuous_cycloHat : Continuous (cycloHat (K := K)) :=
  continuous_pi fun p => Units.continuous_val.comp (continuous_cyclo p.val)
variable (m : ℕ) [NeZero m]
public def cycloMod : Idele K →* (ZMod m)ˣ :=
  ((ZHat.mod m).toMonoidHom.comp cycloHat).toHomUnits
lemma continuous_cycloMod : Continuous (cycloMod m (K := K)) :=
  Units.continuous_iff.mpr ⟨(ZHat.continuous_mod m).comp continuous_cycloHat,
    ((ZHat.continuous_mod m).comp continuous_cycloHat).comp continuous_inv⟩
@[simp] lemma cycloMod_diag (x : Kˣ) : cycloMod m (diag x) = 1 := by
  apply Units.ext
  have : cycloHat (diag x) = 1 := by funext; simp
  change ZHat.mod m (cycloHat _) = _
  rw [this, map_one]
  rfl
lemma cycloMod_inf_neg_one {v : InfinitePlace K} (hv : v.IsReal) :
    cycloMod m (single (.inf v) (-1)) = -1 := by
  have : cycloHat (single (.inf v) (-1)) = -1 := by funext; simp [cyclo_inf_neg_one _ hv]
  apply Units.ext
  change ZHat.mod m (cycloHat _) = _
  rw [this, map_neg, map_one]
  rfl
lemma cycloMod_away {v : FinPlace K} (hv : ¬ v.resPrime.val ∣ m)
    {x : v.place.Completionˣ} (hx : v.ord x = 1) :
    (cycloMod m (single _ x) : ZMod m) = v.asIdeal.absNorm := by
  change ZHat.mod m (cycloHat _) = _
  rw [← map_natCast (ZHat.mod m), ZHat.mod_eq, ZHat.dvd_iff]
  intro p
  simp only [Pi.sub_apply, Pi.natCast_apply, cycloHat_apply]
  by_cases h : v.resPrime.val = p.val
  · apply IsUnit.dvd
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr (h ▸ hv)
  · have e : (cyclo p.val (single _ x) : ℤ_[p.val]) = v.asIdeal.absNorm := by
      apply Subtype.ext
      rw [cyclo_away h, hx, zpow_one, PadicInt.coe_natCast]
    rw [e, sub_self]
    exact dvd_zero _
end Idele
namespace CFT
variable (K) in
public def cycloHecke {m : ℕ} [NeZero m] (φ : (ZMod m)ˣ →* qbar) : Hecke K where
  toMonoidHom := φ.comp (Idele.cycloMod m)
  isOpen_ker := (isOpen_discrete {x | φ x = 1}).preimage (Idele.continuous_cycloMod m)
  principal x := by change φ (Idele.cycloMod m _) = 1; simp
lemma cycloHecke_apply {m : ℕ} [NeZero m] (φ : (ZMod m)ˣ →* qbar) (x : Idele K) :
    cycloHecke K φ x = φ (Idele.cycloMod m x) := rfl
theorem CycloAux.assemblyStep : CycloAux where
  exists_cyclo K _ m _ φ := by
    refine ⟨cycloHecke K φ, ?_, ?_⟩
    · intro v hv x hx z hz
      have h : Idele.cycloMod m (Idele.single _ x) = z :=
        Units.ext ((Idele.cycloMod_away m hv hx).trans hz.symm)
      rw [Hecke.component_apply, cycloHecke_apply, h]
    · intro v hv
      rw [Hecke.parity, Hecke.component_apply, cycloHecke_apply, Idele.cycloMod_inf_neg_one m hv]
end CFT
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Torsion.Tate ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
public def cycHatVal (g : GQ) : ZHat :=
  ZHat.lift (fun n => modCyc n g) fun _ _ h => cast_modCyc h g
lemma mod_cycHatVal (n : ℕ) [NeZero n] (g : GQ) :
    ZHat.mod n (cycHatVal g) = modCyc n g :=
  ZHat.mod_lift _ _ ⟨n, NeZero.pos n⟩
public def cycHat : GQ →* ZHatˣ :=
  MonoidHom.toHomUnits
    { toFun := cycHatVal
      map_one' := ZHat.eq_of_mod fun n _ => by simp [mod_cycHatVal]
      map_mul' := fun _ _ => ZHat.eq_of_mod fun n _ => by simp [mod_cycHatVal] }
lemma mod_cycHat (n : ℕ) [NeZero n] (g : GQ) :
    ZHat.mod n (cycHat g) = modCyc n g :=
  mod_cycHatVal n g
lemma continuous_cycHat : Continuous cycHat := by
  have hc : Continuous (Units.val ∘ cycHat) := by
    refine ZHat.continuous_iff.mpr fun n => ?_
    simp_rw [Function.comp_def, mod_cycHat]
    exact ((isLocallyConstant_modCyc n).comp Units.val).continuous
  refine Units.continuous_iff.mpr ⟨hc, ?_⟩
  simp_rw [← map_inv]
  exact hc.comp continuous_inv
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.CycBridge ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith.Local
lemma cycQ_toZModPow (p : ℕ) [Fact p.Prime] (g : GQ) (n : ℕ) :
    PadicInt.toZModPow n (cycQ p g).val = (modCyc (p^n) g).val := by
  rw [modCyc_apply]
  exact cyclotomicCharacter.toZModPow ..
lemma proj_cycHat (p : Nat.Primes) (g : GQ) :
    ZHat.proj p (cycHat g) = cycQ p.val g := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [cycQ_toZModPow, ZHat.proj_apply, ← ZHat.mod_prime_pow, mod_cycHat]
lemma cycHat_apply (g : GQ) (p : Nat.Primes) :
    (cycHat g).val p = cycQ p.val g :=
  proj_cycHat p g
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.ModCyc ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime]
section Split
variable (K : Type*) [Field K] [NumberField K]
variable (p) in
theorem splitsCompletely_iff_degree :
    SplitsCompletely K p ↔ ∀ v : PPlace K p, v.val.deg = 1 := by
  have hp := (Fact.out : p.Prime)
  simp only [FinPlace.deg, mul_eq_one]
  constructor
  · intro h v
    exact h.2 _ (by infer_instance) ((v.val.prime_mem_iff _ hp).mpr v.prop)
  · intro h
    refine ⟨hp, fun P hP hpP => ?_⟩
    have hne : P ≠ ⊥ := by
      rintro rfl; simp [hp.ne_zero] at hpP
    let w : FinPlace K := ⟨P, hP, hne⟩
    exact h ⟨w, (w.prime_mem_iff _ hp).mp hpP⟩
variable {K}
theorem degree_one_iff (σ : K →+* Qpbar p) :
    (PPlace.ofEmb σ).val.deg = 1 ↔
      ∀ x, σ x ∈ (⊥ : IntermediateField ℚ_[p] (Qpbar p)) := by
  rw [← PPlace.card_fiber _ (Qpbar p), Nat.card_eq_one_iff_unique]
  simp only [IntermediateField.mem_bot, InfiniteGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · rintro ⟨⟨h⟩, -⟩ x g
    have he := (PPlace.ofHom_eq_iff_exists_aut σ (g.toRingHom.comp σ)).mpr ⟨g, fun _ => rfl⟩
    exact DFunLike.congr_fun (congrArg Subtype.val (h ⟨_, he.symm⟩ ⟨σ, rfl⟩)) x
  · intro h
    have he (τ : K →+* Qpbar p) (e : PPlace.ofEmb τ = PPlace.ofEmb σ) : σ = τ := by
      obtain ⟨g, hg⟩ := (PPlace.ofHom_eq_iff_exists_aut σ τ).mp e.symm
      exact RingHom.ext fun x => (h x g).symm.trans (hg x)
    exact ⟨⟨fun a b => Subtype.ext ((he _ a.prop).symm.trans (he _ b.prop))⟩, ⟨σ, rfl⟩⟩
omit [NumberField K] in
theorem factor_qp (σ : K →+* Qpbar p)
    (h : ∀ x, σ x ∈ (⊥ : IntermediateField ℚ_[p] (Qpbar p))) :
    ∃ j, (algebraMap ℚ_[p] (Qpbar p)).comp j = σ := by
  let e := botEquiv ℚ_[p] (Qpbar p)
  let f := σ.codRestrict _ h
  refine ⟨e.toRingHom.comp f, RingHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply (f x))
theorem splitsCompletely_iff_mem_bot :
    SplitsCompletely K p ↔
      ∀ (σ : K →+* Qpbar p) x, σ x ∈ (⊥ : IntermediateField ℚ_[p] (Qpbar p)) := by
  simp_rw [splitsCompletely_iff_degree, ← degree_one_iff]
  exact ⟨fun h _ => h _, fun h v => by simpa using h v.embedding⟩
theorem SplitsCompletely.factor (hs : SplitsCompletely K p)
    (σ : K →+* Qpbar p) : ∃ j, (algebraMap ℚ_[p] (Qpbar p)).comp j = σ :=
  factor_qp σ (splitsCompletely_iff_mem_bot.mp hs σ)
theorem SplitsCompletely.exists_emb (hs : SplitsCompletely K p) :
    Nonempty (K →+* ℚ_[p]) := by
  obtain ⟨j, _⟩ := hs.factor (Classical.arbitrary _)
  exact ⟨j⟩
theorem splitsCompletely_of_emb [Normal ℚ K] (j : K →+* ℚ_[p]) :
    SplitsCompletely K p := by
  let := ((algebraMap ℚ_[p] (Qpbar p)).comp j).toAlgebra
  refine splitsCompletely_iff_mem_bot.mpr fun σ x => IntermediateField.mem_bot.mpr ?_
  exact ⟨j _, σ.toRatAlgHom.restrictNormal_commutes K x⟩
theorem SplitsCompletely.of_hom {L : Type*} [Field L] [NumberField L]
    (hs : SplitsCompletely L p) (f : K →+* L) : SplitsCompletely K p := by
  refine splitsCompletely_iff_mem_bot.mpr fun σ x => ?_
  let := f.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let τ : L →ₐ[K] Qpbar p := IsAlgClosed.lift
  exact (τ.commutes x) ▸ splitsCompletely_iff_mem_bot.mp hs τ.toRingHom (f x)
end Split
section Split
variable (K : IntermediateField ℚ ℂ) [NumberField K]
variable (p) in
theorem splitsCompletely_iff_localField :
    SplitsCompletely K p ↔ ∀ ι : qbar →+* Qpbar p, localField K ι = ⊥ := by
  simp_rw [splitsCompletely_iff_degree, (pPlace_surjective K p).forall, localField_eq_bot_iff,
    val_pPlace]
variable (p) in
theorem exists_emb_iff :
    Nonempty (K →+* ℚ_[p]) ↔ ∃ ι : qbar →+* Qpbar p, localField K ι = ⊥ := by
  simp_rw [eq_bot_iff, localField_le_emb]
  constructor
  · rintro ⟨j⟩
    obtain ⟨ι, hi⟩ := emb_surjective p K ((algebraMap ℚ_[p] (Qpbar p)).comp j)
    exact ⟨ι, fun x => by rw [hi]; exact IntermediateField.mem_bot.mpr ⟨j x, rfl⟩⟩
  · rintro ⟨ι, h⟩
    obtain ⟨j, _⟩ := factor_qp _ h
    exact ⟨j⟩
variable {K}
theorem SplitsCompletely.localField_eq_bot (hs : SplitsCompletely K p) (ι : qbar →+* Qpbar p) :
    localField K ι = ⊥ :=
  (splitsCompletely_iff_localField ..).mp hs ι
theorem SplitsCompletely.localGal_eq_top (hs : SplitsCompletely K p) (ι : qbar →+* Qpbar p) :
    localGal K ι = ⊤ :=
  (Local.localField_eq_bot ..).mp (hs.localField_eq_bot ι)
theorem SplitsCompletely.resQ_mem (hs : SplitsCompletely K p) (ι : qbar →+* Qpbar p)
    (g : GQp p) : resQ ι g ∈ GK K := by
  rw [← mem_localGal, hs.localGal_eq_top]; trivial
theorem SplitsCompletely.sup {L : IntermediateField ℚ ℂ} [NumberField L]
    (hs : SplitsCompletely K p) (hs' : SplitsCompletely L p) :
    SplitsCompletely (K ⊔ L : IntermediateField ℚ ℂ) p :=
  (splitsCompletely_iff_localField ..).mpr fun ι => by
    rw [localField_sup, hs.localField_eq_bot, hs'.localField_eq_bot, sup_bot_eq]
end Split
theorem continuous_modCyc (n : ℕ) : Continuous (modCyc n) :=
  (isLocallyConstant_modCyc n).continuous
theorem modCyc_eq_iff {n : ℕ} [NeZero n] {z : qbar} (hz : IsPrimitiveRoot z n)
    (σ : GQ) (u : (ZMod n)ˣ) :
    modCyc n σ = u ↔ σ z = z ^ u.val.val := by
  rw [modCyc_spec σ hz.pow_eq_one]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact Units.ext (ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))
theorem modCyc_surjective (n : ℕ) [NeZero n] : Function.Surjective (modCyc n) := by
  intro u
  have hn := NeZero.pos n
  have hz := isPrimitiveRoot_tateRoot n
  have hz' := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have h : IsConjRoot ℚ (tateRoot n ^ u.val.val) (tateRoot n) :=
    (Polynomial.cyclotomic_eq_minpoly_rat hz' hn).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat hz hn)
  obtain ⟨σ, hσ⟩ := h.exists_algEquiv
  exact ⟨σ, (modCyc_eq_iff hz ..).mpr hσ⟩
theorem cycHat_surjective : Function.Surjective cycHat := by
  intro u
  let s (m : ℕ+) := {σ | ZHat.mod m (cycHat σ) = ZHat.mod m u}
  have hc (m : ℕ+) : IsClosed (s m) :=
    isClosed_eq ((ZHat.continuous_mod _).comp (Units.continuous_val.comp continuous_cycHat)) continuous_const
  have hne (m : ℕ+) : (s m).Nonempty := by
    obtain ⟨σ, hσ⟩ := modCyc_surjective m (Units.map (ZHat.mod m).toMonoidHom u)
    exact ⟨σ, (mod_cycHat ..).trans (congrArg Units.val hσ)⟩
  obtain ⟨σ, hσ⟩ := ZHat.exists_all_pnat s hc hne (fun _ _ h _ => ZHat.mod_eq_of_dvd h)
  exact ⟨σ, Units.ext (ZHat.eq_of_mod fun m _ => hσ ⟨m, NeZero.pos m⟩)⟩
private theorem cyclo_isOpen {G H : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [CompactSpace G] [Group H] [TopologicalSpace H] [T2Space H]
    {f : G →* H} (hc : Continuous f) (hs : Function.Surjective f) : IsOpenMap f :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap (hc.isClosedMap.isQuotientMap hc hs)).isOpenMap
theorem isOpenMap_cycHat : IsOpenMap cycHat :=
  cyclo_isOpen continuous_cycHat cycHat_surjective
theorem exists_inertia_of_primitive {n : ℕ} {x y : Qpbar p}
    (hx : IsPrimitiveRoot x (p ^ n)) (hy : IsPrimitiveRoot y (p ^ n)) :
    ∃ g ∈ inertia p, g x = y := by
  cases n with
  | zero =>
      have hx' : x = 1 := by simpa using hx.pow_eq_one
      have hy' : y = 1 := by simpa using hy.pow_eq_one
      exact ⟨1, one_mem _, hx'.trans hy'.symm⟩
  | succ n =>
      have hn := norm_p p (unram p)
      have hd := unramNorm_unram p
      have h : IsConjRoot (unram p) y x :=
        (hy.ultra_minpoly hn hd).trans (hx.ultra_minpoly hn hd).symm
      obtain ⟨g, hg⟩ := h.exists_algEquiv
      refine ⟨g.restrictScalars ℚ_[p], ?_, hg⟩
      rw [← fixingSubgroup_unram, IntermediateField.mem_fixingSubgroup_iff]
      exact fun z hz => g.commutes ⟨z, hz⟩
variable (ι : qbar →+* Qpbar p)
theorem modCyc_inertia_surjective (n : ℕ) (u : (ZMod (p ^ n))ˣ) :
    ∃ g ∈ inertia p, modCyc (p ^ n) (resQ ι g) = u := by
  have hz := isPrimitiveRoot_tateRoot (p ^ n)
  have hz' := hz.map_of_injective ι.injective
  obtain ⟨g, hg, he⟩ := exists_inertia_of_primitive hz'
    (hz'.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))
  refine ⟨g, hg, (modCyc_eq_iff hz ..).mpr (ι.injective ?_)⟩
  rw [resQ_apply, he, map_pow]
theorem modCyc_inertia_prime_surjective (u : (ZMod p)ˣ) :
    ∃ g ∈ inertia p, modCyc p (resQ ι g) = u := by
  have h := modCyc_inertia_surjective ι 1
  rw [pow_one] at h
  exact h u
public instance inertiaCompactSpace : CompactSpace (inertia p) :=
  isCompact_iff_compactSpace.mp (isClosed_inertia p).isCompact
variable (p)
theorem cyc_inertia_surjective (u : ℤ_[p]ˣ) :
    ∃ g ∈ inertia p, cyc p g = u := by
  let i : qbar →+* Qpbar p := Classical.arbitrary _
  let s (n : ℕ) :=
    {g : inertia p | (modCyc (p ^ n) (resQ i g)).val = PadicInt.toZModPow n u.val}
  have hc (n : ℕ) : IsClosed (s n) :=
    isClosed_eq (Units.continuous_val.comp
      ((continuous_modCyc _).comp ((continuous_resQ i).comp continuous_subtype_val))) continuous_const
  have hd (n : ℕ) : s (n + 1) ⊆ s n := by
    intro g hg
    simp only [s, Set.mem_ofPred] at hg ⊢
    rw [← cast_modCyc (pow_dvd_pow p (Nat.le_succ n)), hg,
      PadicInt.cast_toZModPow _ _ (Nat.le_succ n)]
  have hne (n : ℕ) : (s n).Nonempty := by
    obtain ⟨g, hg, he⟩ := modCyc_inertia_surjective i n
      (Units.map (PadicInt.toZModPow n).toMonoidHom u)
    exact ⟨⟨g, hg⟩, congrArg Units.val he⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hd hne (hc 0).isCompact hc
  refine ⟨g, g.prop, Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)⟩
  rw [← cycQ_resQ i, cycQ_toZModPow]
  exact Set.mem_iInter.mp hg n
theorem cyc_surjective : Function.Surjective (cyc p) := by
  intro u
  obtain ⟨g, _, h⟩ := cyc_inertia_surjective p u
  exact ⟨g, h⟩
theorem cycQ_surjective : Function.Surjective (cycQ p) := by
  intro u
  obtain ⟨g, rfl⟩ := cyc_surjective p u
  exact ⟨_, cycQ_resQ (Classical.arbitrary _) g⟩
theorem isOpenMap_cyc : IsOpenMap (cyc p) :=
  cyclo_isOpen (continuous_cyc p) (cyc_surjective p)
theorem isOpenMap_cycQ : IsOpenMap (cycQ p) :=
  cyclo_isOpen (continuous_cycQ p) (cycQ_surjective p)
theorem isOpenMap_cyc_inertia : IsOpenMap (fun g : inertia p => cyc p g) := by
  refine cyclo_isOpen (f := (cyc p).comp (inertia p).subtype)
    ((continuous_cyc p).comp continuous_subtype_val) fun u => ?_
  obtain ⟨g, hg, he⟩ := cyc_inertia_surjective p u
  exact ⟨⟨g, hg⟩, he⟩
variable {p}
namespace IsGeoFrob
variable {q : ℕ} {g : GQp p} {n : ℕ}
theorem modCyc_inv (hg : IsGeoFrob g q) (hn : ¬ p ∣ n) :
    (modCyc n (resQ ι (g⁻¹))).val = q := by
  have : NeZero n := ⟨by rintro rfl; exact hn (dvd_zero _)⟩
  apply injective_tateChar
  rw [← gal_tateRoot, tateChar_natCast]
  apply ι.injective
  rw [resQ_apply, map_pow]
  exact hg.root hn (by rw [← map_pow, tateRoot_pow, map_one])
theorem modCyc_mul (hg : IsGeoFrob g q) (hn : ¬ p ∣ n) :
    (modCyc n (resQ ι g)).val * q = 1 := by
  rw [← hg.modCyc_inv ι hn, map_inv, map_inv]
  exact Units.mul_inv _
variable {ℓ : ℕ} [Fact ℓ.Prime]
theorem cycQ_inv (hg : IsGeoFrob g q) (hne : p ≠ ℓ) :
    (cycQ ℓ (resQ ι (g⁻¹))).val = q := by
  have hp := (Fact.out : p.Prime)
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [cycQ_toZModPow, map_natCast]
  exact hg.modCyc_inv ι (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Fact.out).mp
    (hp.dvd_of_dvd_pow h)))
theorem cycQ_mul (hg : IsGeoFrob g q) (hne : p ≠ ℓ) :
    (cycQ ℓ (resQ ι g)).val * q = 1 := by
  rw [← hg.cycQ_inv ι hne, map_inv, map_inv]
  exact Units.mul_inv _
end IsGeoFrob
theorem modCyc_inertia {g : GQp p} (hg : g ∈ inertia p)
    {n : ℕ} (hn : ¬ p ∣ n) : modCyc n (resQ ι g) = 1 :=
  Units.ext (by simpa using (isGeoFrob_one.mpr hg).modCyc_mul ι hn)
theorem cycQ_inertia {g : GQp p} (hg : g ∈ inertia p)
    {ℓ : ℕ} [Fact ℓ.Prime] (hne : p ≠ ℓ) : cycQ ℓ (resQ ι g) = 1 :=
  Units.ext (by simpa using (isGeoFrob_one.mpr hg).cycQ_mul ι hne)
variable {ι} {K : IntermediateField ℚ ℂ}
namespace IsGeoFrobK
variable {σ : GK K} {n : ℕ}
theorem modCyc_inv (h : IsGeoFrobK K ι σ) (hn : ¬ p ∣ n) :
    (modCyc n ((σ : GQ)⁻¹)).val = resCard K ι := by
  obtain ⟨g, hg, he⟩ := h
  rw [← he, ← map_inv]
  exact hg.2.modCyc_inv ι hn
theorem modCyc_mul (h : IsGeoFrobK K ι σ) (hn : ¬ p ∣ n) :
    (modCyc n σ).val * resCard K ι = 1 := by
  rw [← h.modCyc_inv hn, map_inv]
  exact Units.mul_inv _
variable {ℓ : ℕ} [Fact ℓ.Prime]
theorem cycQ_inv (h : IsGeoFrobK K ι σ) (hne : p ≠ ℓ) :
    (cycQ ℓ ((σ : GQ)⁻¹)).val = resCard K ι := by
  obtain ⟨g, hg, he⟩ := h
  rw [← he, ← map_inv]
  exact hg.2.cycQ_inv ι hne
theorem cycQ_mul (h : IsGeoFrobK K ι σ) (hne : p ≠ ℓ) :
    (cycQ ℓ σ).val * resCard K ι = 1 := by
  rw [← h.cycQ_inv hne, map_inv]
  exact Units.mul_inv _
theorem cycQ_coe (h : IsGeoFrobK K ι σ) (hne : p ≠ ℓ) :
    ((cycQ ℓ σ).val : ℚ_[ℓ]) = (resCard K ι : ℚ_[ℓ])⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa using congrArg (fun x : ℤ_[ℓ] => (x : ℚ_[ℓ])) (h.cycQ_mul hne)
end IsGeoFrobK
theorem ker_cycHat_le_modCyc (n : ℕ) : cycHat.ker ≤ (modCyc n).ker := by
  intro σ h
  rw [MonoidHom.mem_ker] at h ⊢
  obtain rfl | hn := eq_or_ne n 0
  · simp [modCyc]
  have : NeZero n := ⟨hn⟩
  exact Units.ext (by rw [← mod_cycHat, h, Units.val_one, map_one, Units.val_one])
theorem ker_modCyc_le {m n : ℕ} [NeZero n] (h : m ∣ n) :
    (modCyc n).ker ≤ (modCyc m).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  exact Units.ext (by rw [← cast_modCyc h, hσ, Units.val_one, ZMod.cast_one h, Units.val_one])
theorem ker_cycHat_le_cycQ (p : ℕ) [Fact p.Prime] :
    cycHat.ker ≤ (cycQ p).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  let P : Nat.Primes := ⟨p, Fact.out⟩
  change cycQ P σ = 1
  exact Units.ext (by rw [← proj_cycHat, hσ, Units.val_one, map_one, Units.val_one])
theorem ker_cycHat_le_iff {H : Subgroup GQ} (hH : IsOpen (H : Set GQ)) :
    cycHat.ker ≤ H ↔ ∃ n : ℕ, n ≠ 0 ∧ (modCyc n).ker ≤ H := by
  constructor
  · intro h
    by_contra! h'
    let s (n : ℕ+) := {σ | modCyc n σ = 1 ∧ σ ∉ H}
    have hc (n : ℕ+) : IsClosed (s n) :=
      (isClosed_eq (continuous_modCyc _) continuous_const).inter hH.isClosed_compl
    have hne (n : ℕ+) : (s n).Nonempty := by
      obtain ⟨σ, hσ, hn⟩ := Set.not_subset.mp (h' n (NeZero.ne _))
      exact ⟨σ, hσ, hn⟩
    obtain ⟨σ, hσ⟩ := ZHat.exists_all_pnat s hc hne
      (fun _ _ d _ he => ⟨ker_modCyc_le d he.1, he.2⟩)
    refine (hσ 1).2 (h (MonoidHom.mem_ker.mpr (Units.ext
      (ZHat.eq_of_mod fun n _ => ?_))))
    have hm : modCyc n σ = 1 := (hσ ⟨n, NeZero.pos n⟩).1
    rw [mod_cycHat, hm, Units.val_one, Units.val_one, map_one]
  · rintro ⟨n, _, hn⟩
    exact (ker_cycHat_le_modCyc n).trans hn
public class KWTwo : Prop where
  kernel (H : Subgroup GQ) (op : IsOpen (H : Set GQ))
    (comm : ∀ x y, x * y * x⁻¹ * y⁻¹ ∈ H)
    (n : ℕ) (ex : ∀ x, x ^ (2 ^ n : ℕ) ∈ H) :
    ∃ m : ℕ, m ≠ 0 ∧ (modCyc m).ker ≤ H
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Twisting ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Descent
open Filter NumberField Place Local
section
variable (K : IntermediateField ℚ ℂ)
variable {m : ℕ} (φ : (ZMod m)ˣ →* qbar)
public def cycChar : GalChar K where
  toMonoidHom := φ.comp ((modCyc m).comp (GK K).subtype)
  isOpen_ker := ((isLocallyConstant_modCyc m) {x | φ x = 1}).preimage continuous_subtype_val
@[simp] lemma cycChar_apply (g : GK K) : cycChar K φ g = φ (modCyc m g) := rfl
variable [NumberField K] [NeZero m]
lemma exists_cycChar [CycloAux] : ∃ ψ : Hecke K, Match (cycChar K φ) ψ ∧
    (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ m → ∀ ι : qbar →+* Qpbar p,
      FrobMatch (cycChar K φ) ψ ι) ∧
    ∀ g (h : archConj g ∈ GK K), ψ.parity (.mk (archEmb K g)) = cycChar K φ ⟨_,h⟩ := by
  obtain ⟨ψ,hf,ha⟩ := CycloAux.exists_cyclo K m φ
  have hs (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ m) (ι : qbar →+* Qpbar p) :
      FrobMatch (cycChar K φ) ψ ι := by
    intro g hg x hx
    rw [cycChar_apply]
    exact (hf _ (by rwa [resPrime_finPlace]) x hx _ (by
      simpa [resCard_eq_absNorm] using hg.modCyc_inv hp)).symm
  refine ⟨ψ, ?_, hs, fun g h => ?_⟩
  · have hp : ∀ᶠ p : Nat.Primes in cofinite, m < p.val := by
      apply (Set.finite_Iic m).preimage Subtype.val_injective.injOn |>.subset
      exact fun p (h : ¬ m < p.val) => not_lt.mp h
    filter_upwards [hp] with p hp using hs p.val (fun hd => hp.not_ge (Nat.le_of_dvd (NeZero.pos m) hd))
  · rw [cycChar_apply, ha]
    · simp only [modCyc_archConj]
    · exact (InfinitePlace.isReal_mk_iff ..).mpr ((archConj_mem_GK_iff ..).mp h)
end
private lemma order_test {q d : ℕ} (hq : 1 < q) (hd : 0 < d)
    (a : (ZMod (q^d - 1))ˣ) (ha : a.val = q) :
    orderOf a = d := by
  have he (m : ℕ) : a ^ m = 1 ↔ q^d - 1 ∣ q^m - 1 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, ha, Units.val_one,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ hq.le), Nat.cast_pow, Nat.cast_one,
      sub_eq_zero]
  rw [orderOf_eq_iff hd]
  refine ⟨(he _).mpr dvd_rfl, fun m hm hm' h => ?_⟩
  have h1 : 1 < q^m := one_lt_pow₀ hq hm'.ne'
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) ((he _).mp h)
  have h3 : q^m < q^d := pow_lt_pow_right₀ hq hm
  omega
variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)
lemma test_frob {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ (m : ℕ) (_ : NeZero m) (φ : (ZMod m)ˣ →* qbar), ¬ p ∣ m ∧ cycChar K φ g = χ g := by
  let q := resCard K ι
  have he : q = p ^ resDeg K ι := resCard_eq_pow ..
  have hp := (Fact.out : p.Prime)
  have hq : 1 < q := he.symm ▸ one_lt_pow₀ hp.one_lt (resDeg_pos K ι).ne'
  let m := q^orderOf χ - 1
  have hqd := one_lt_pow₀ hq χ.orderOf_pos.ne'
  have : NeZero m := ⟨(Nat.sub_pos_of_lt hqd).ne'⟩
  have hm : ¬ p ∣ m := by
    have ha : p ∣ q := he.symm ▸ dvd_pow_self _ (resDeg_pos K ι).ne'
    intro hb
    exact hp.not_dvd_one ((Nat.dvd_add_right hb).mp
      ((Nat.sub_add_cancel hqd.le).symm ▸ dvd_pow ha χ.orderOf_pos.ne'))
  have ho : orderOf (modCyc m g) = orderOf χ :=
    order_test hq χ.orderOf_pos _ (by simpa using hg.modCyc_inv hm)
  obtain ⟨φ,hφ⟩ := exists_char_eq (modCyc m g) (z := χ g)
    (by rw [ho, ← Char.pow_apply, pow_orderOf_eq_one, Char.one_apply])
  exact ⟨m, inferInstance, φ, hm, hφ⟩
omit [NumberField K] in
lemma test_arch (g : GQ) (h : archConj g ∈ GK K) :
    ∃ φ : (ZMod 3)ˣ →* qbar, cycChar K φ ⟨_,h⟩ = χ ⟨_,h⟩ := by
  simp only [cycChar_apply, modCyc_archConj]
  apply exists_char_eq
  have he : orderOf (-1 : (ZMod 3)ˣ) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  rw [he, sq, ← map_mul, show (⟨_,h⟩ : GK K) * ⟨_,h⟩ = 1 from Subtype.ext (archConj_mul_self g),
    map_one]
private lemma rich_root (p : ℕ) [Fact p.Prime] :
    ∃ φ : (ZMod p)ˣ →* qbar, ∀ z : qbar, z ^ (p-1) = 1 → ∃ u, φ u = z := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card] at ha
  have : NeZero (p-1) := ⟨(Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'⟩
  have hr := isPrimitiveRoot_tateRoot (p-1)
  obtain ⟨φ,hφ⟩ := exists_char_eq a (z := tateRoot (p-1)) (by rw [ha,hr.pow_eq_one])
  refine ⟨φ, fun z hz => ?_⟩
  obtain ⟨i,_,hi⟩ := hr.eq_pow_of_pow_eq_one hz
  exact ⟨a ^ i, by rw [map_pow,hφ,hi]⟩
variable {m : ℕ} (φ : (ZMod m)ˣ →* qbar)
public def test : IntermediateField ℚ ℂ := (χ / cycChar K φ).H
public instance : NumberField (test χ φ) := inferInstanceAs (NumberField (χ / cycChar K φ).H)
lemma le_test : K ≤ test χ φ := Char.le_H _
lemma mem_test (g : GK K) : (g : GQ) ∈ GK (test χ φ) ↔ cycChar K φ g = χ g := by
  rw [← mem_GKrel, test, Char.GKrel_H, Char.mem_ker, Char.div_apply,
    div_eq_one_iff_eq ((cycChar K φ).ne_zero _), eq_comm]
lemma base_test :
    χ.baseChange (le_test χ φ) = cycChar _ φ :=
  Char.ext fun g =>
    ((mem_test χ φ (Subgroup.inclusion (GK_antitone (le_test χ φ)) g)).mp g.prop).symm
lemma match_test [NeZero m] [CycloAux] : ∃ η, Match (χ.baseChange (le_test χ φ)) η :=
  base_test χ φ ▸ (exists_cycChar _ φ).imp fun _ h => h.1
lemma fresh [CycloAux] (M : IntermediateField ℚ ℂ) [NumberField M] :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      (∃ η, Match (χ.baseChange h) η) ∧
      ∀ g : GK K, ∃ δ ∈ GKrel K M, g * δ ∈ GKrel K L ∧ χ (g * δ) = χ g := by
  have hi := (eventually_inertia_le χ.H).and (eventually_inertia_le M)
  obtain ⟨n,hn⟩ := ((eventually_cofinite.mp hi).image Subtype.val).bddAbove
  obtain ⟨p,hp,hpn,hd⟩ := Nat.exists_prime_gt_modEq_one n χ.orderOf_pos.ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ,hφ⟩ := rich_root p
  refine ⟨_, inferInstance, le_test χ φ, match_test χ φ, fun g => ?_⟩
  have hil := of_not_not (fun h => hpn.not_ge (hn ⟨⟨p,hp⟩,h,rfl⟩))
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  obtain ⟨u,hu⟩ := hφ (χ g) (by
    rw [← Char.pow_apply, orderOf_dvd_iff_pow_eq_one.mp
      ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hd.symm), Char.one_apply])
  obtain ⟨s,hs,he⟩ := modCyc_inertia_prime_surjective ι ((modCyc p g)⁻¹ * u)
  have hr := (mem_localGal χ.H ι).mp (hil.1 ι hs)
  let δ : GK K := ⟨_,GK_antitone χ.le_H hr⟩
  have hd' : χ δ = 1 := χ.GKrel_H.le (show δ ∈ GKrel K χ.H from hr)
  have hdg : χ (g * δ) = χ g := by rw [map_mul,hd',mul_one]
  refine ⟨δ,(mem_localGal M ι).mp (hil.2 ι hs),(mem_test χ φ (g * δ)).mpr ?_,hdg⟩
  rw [hdg,cycChar_apply,Subgroup.coe_mul,map_mul,show modCyc p δ = _ from he,
    mul_inv_cancel_left,hu]
end OAI.NumberTheory.Transcendence.Arith.CFT.Descent
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Descent ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter NumberField Place Local
variable {K L M : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] [NumberField M]
  {χ : GalChar K} {ψ : Hecke K}
lemma FrobMatch.pow {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    (h : FrobMatch χ ψ ι) (k : ℕ) : FrobMatch (χ ^ k) (ψ ^ k) ι := by
  intro g hg x hx; simp [h g hg x hx]
namespace Descent
public def Over (χ : GalChar K) (ψ : Hecke K) (k : ℕ) (h : K ≤ L) : Prop :=
  Match (χ.baseChange h ^ k) (ψ.baseChange (inc h))
lemma Over.mono {k : ℕ} {h : K ≤ L} (ho : Over χ ψ k h) (h' : L ≤ M) :
    Over χ ψ k (h.trans h') := by
  unfold Over at *
  have hs := ho.baseChange h'
  rw [← Hecke.baseChange_comp] at hs
  convert! hs using 1
  apply Char.ext
  intro g
  simp only [GalChar.baseChange_apply, Char.pow_apply]
  rfl
public def All (χ : GalChar K) (ψ : Hecke K) (k : ℕ) : Prop :=
  ∀ {L : IntermediateField ℚ ℂ} [NumberField L] (h : K ≤ L),
    (∃ η, Match (χ.baseChange h) η) → Over χ ψ k h
section
variable [Counts]
lemma exists_over (ha : ψ ∈ ann χ) (h : K ≤ L) (hm : ∃ η, Match (χ.baseChange h) η) :
    ∃ k, Over χ ψ k h := by
  obtain ⟨η,he⟩ := hm
  exact exists_match_pow (ann_baseChange ha h) he
lemma Over.consistent {k m : ℕ} {h : K ≤ L} {h' : K ≤ M}
    (ho : Over χ ψ k h) (ho' : Over χ ψ m h')
    (g : GK K) (hl : g ∈ GKrel K L) (hm : g ∈ GKrel K M) :
    χ g ^ k = χ g ^ m := by
  have hg : g ∈ GKrel K (L ⊔ M) := by rw [GKrel_sup]; exact ⟨hl,hm⟩
  have he := Match.eq_left (ho.mono (le_sup_left (b := M))) (ho'.mono le_sup_right) Counts.lo
  have he' := DFunLike.congr_fun he ⟨g,hg⟩
  rw [Char.pow_apply,Char.pow_apply] at he'
  exact he'
variable [CycloAux]
lemma exists_all (ha : ψ ∈ ann χ) : ∃ k, All χ ψ k := by
  obtain ⟨L,hNL,hL,hmatch,hfresh⟩ := fresh χ K
  obtain ⟨k,hk⟩ := exists_over ha hL hmatch
  refine ⟨k, fun {M} _ hM hm => ?_⟩
  obtain ⟨m,hm⟩ := exists_over ha hM hm
  obtain ⟨N,hNN,hN,hmatch',hfresh'⟩ := fresh χ (L ⊔ M)
  simp_rw [GKrel_sup] at hfresh'
  obtain ⟨n,hn⟩ := exists_over ha hN hmatch'
  have he (g : GK K) : χ g ^ k = χ g ^ n := by
    obtain ⟨δ,_,hL,hδ⟩ := hfresh g
    obtain ⟨δ',h,hN,hδ'⟩ := hfresh' (g * δ)
    rw [← hδ, ← hδ']
    exact hk.consistent hn _ (mul_mem hL h.1) hN
  unfold Over at hm ⊢
  convert hm using 1
  apply Char.ext
  intro s
  let g := Subgroup.inclusion (GK_antitone hM) s
  have hg : g ∈ GKrel K M := s.prop
  obtain ⟨δ,h,hN,hδ⟩ := hfresh' g
  rw [Char.pow_apply,Char.pow_apply]
  change χ g ^ k = χ g ^ m
  rw [he,← hδ]
  exact hn.consistent hm _ hN (mul_mem hg h.2)
end
lemma all_one (h : Match χ ψ) : All χ ψ 1 := by
  intro L _ hL _
  simpa [Over] using h.baseChange hL
namespace All
variable [CycloAux] {k : ℕ} (h : All χ ψ k) {m p : ℕ} [NeZero m] [Fact p.Prime]
include h
lemma frob_test (φ : (ZMod m)ˣ →* qbar) (hm : ¬ p ∣ m) (ι : qbar →+* Qpbar p) :
    FrobMatch (χ.baseChange (le_test χ φ) ^ k) (ψ.baseChange (inc (le_test χ φ))) ι := by
  obtain ⟨η,he,hf,_⟩ := exists_cycChar (test χ φ) φ
  have ho := h (le_test χ φ) (match_test χ φ)
  unfold Over at ho
  rw [base_test] at ho ⊢
  rw [ho.eq_right (he.pow k)]
  exact (hf _ hm _).pow _
lemma exists_uniformizer {ι : qbar →+* Qpbar p} {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ x, (finPlace K ι).ord x = 1 ∧
      (χ ^ k) g = ψ.component (fin (finPlace K ι)) x := by
  obtain ⟨m,hn,φ,hm,hφ⟩ := test_frob χ hg
  have hg' := (mem_test χ φ g).mpr hφ
  let s : GK (test χ φ) := ⟨_,hg'⟩
  have hs : IsGeoFrobK (test χ φ) ι s⁻¹ :=
    hg.baseChange (le_test χ φ) (inv_mem hg')
  have he := h.frob_test φ hm ι s hs _ (finPlace _ ι).ord_uniformizer
  rw [Char.pow_apply, GalChar.baseChange_apply,
    Hecke.component_baseChange ψ (inc_over (le_test χ φ) ι)] at he
  rw [Char.pow_apply]
  refine ⟨_,?_,he⟩
  rw [FinPlace.ord_normMap, relF_of_frob (le_test χ φ) hg hg']
  simp
lemma matched : Match (χ ^ k) ψ := by
  filter_upwards [eventually_finPlace.mp ψ.eventually_unramified] with p hp ι g hg x hx
  obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
  rw [he, (hp ι).component_eq x, (hp ι).component_eq y, hx, hy]
end All
variable [Counts] [CycloAux]
lemma matches_power (ha : ψ ∈ ann χ) : ∃ k : ℕ, Match (χ ^ k) ψ :=
  (exists_all ha).imp fun _ h => h.matched
lemma exists_match (χ : GalChar K) : ∃ ψ, Match χ ψ := by
  have hm (ψ : ann χ) : ∃ ρ : χ.powers, Match ρ.val ψ.val := by
    obtain ⟨k,hk⟩ := matches_power ψ.prop
    exact ⟨⟨_, Char.mem_powers.mpr (χ.ker_le_pow _)⟩,hk⟩
  choose f hf using hm
  have hi : Function.Injective f := by
    intro a b he
    exact Subtype.ext ((hf a).eq_right (he.symm ▸ hf b))
  have := finite_ann χ
  have hs : Function.Surjective f := by
    refine (Finite.injective_iff_surjective_of_equiv (Finite.card_eq.mp ?_).some).mp hi
    rw [ann_card, Nat.card_eq_finsetCard, Char.card_powers]
  obtain ⟨ψ,hψ⟩ := hs ⟨χ, Char.mem_powers.mpr le_rfl⟩
  have := hf ψ
  rw [hψ] at this
  exact ⟨_,this⟩
end Descent
open Descent
lemma WeakExistence.assemblyStep [Counts] [CycloAux] : WeakExistence := by
  intro K _ χ ψ h
  obtain ⟨_,he⟩ := matches_power (χ := χ) (mem_ann.mpr ((ψ.baseChange_eq_one _).mpr h))
  exact ⟨_,he⟩
lemma Match.exists_uniformizer [CycloAux] (h : Match χ ψ)
    {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p} {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ x, (finPlace K ι).ord x = 1 ∧ χ g = ψ.component (fin (finPlace K ι)) x := by
  simpa only [pow_one] using All.exists_uniformizer (all_one h) hg
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Existence ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
open Place Idele Function NumberField
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : Set Nat.Primes}
  {n : ℕ} [NeZero n] {ζ : K}
public abbrev powers (G : Type*) [CommGroup G] (n : ℕ) : Subgroup G :=
  (powMonoidHom n).range
lemma powers_open (v : Place K) :
    IsOpen (powers v.Completionˣ n : Set v.Completionˣ) := by
  rcases v with v | v
  · exact Subgroup.isOpen_mono
      (fun x hx => Infinity.exists_pow v x hx (NeZero.ne n)) (Infinity.isOpen_ker_sign v)
  · exact v.isOpen_pow_range (NeZero.ne n)
lemma arch_count_real {v : InfinitePlace K} (hv : v.IsReal)
    (hζ : IsPrimitiveRoot ζ n) :
    (powers (Place.inf v).Completionˣ n).index = n := by
  have he : ∃ a : ℝ, IsPrimitiveRoot a n :=
    ⟨_, (hζ.map_of_injective (algebraMap K _).injective).map_of_injective
      (Infinity.equivReal hv).injective⟩
  obtain ⟨a,ha⟩ := he
  have ha2 : a^2 = 1 := by
    apply (pow_eq_one_iff_of_nonneg (sq_nonneg a) (NeZero.ne n)).mp
    rw [pow_right_comm, ha.pow_eq_one, one_pow]
  rcases (Nat.dvd_prime Nat.prime_two).mp (ha.dvd_of_pow_eq_one _ ha2) with rfl | rfl
  · have : powers (Place.inf v).Completionˣ 1 = ⊤ :=
      top_unique (fun x _ => ⟨x, pow_one x⟩)
    rw [this, Subgroup.index_top]
  · have : powers (Place.inf v).Completionˣ 2 = (Infinity.sign v).ker :=
      Subgroup.ext fun x => (Infinity.sign_square_iff v x).symm
    rw [this, Infinity.index_ker_sign, if_pos hv]
lemma fin_abv (v : FinPlace K) :
    (fin v).abv n = ((v.resPrime.val : ℝ) ^ padicValNat v.resPrime.val n)⁻¹ := by
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have he := (show PPlace K v.resPrime.val from ⟨v,rfl⟩).abv_ratCast (n : ℚ)
  rw [Rat.cast_natCast, Rat.cast_natCast, Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (NeZero.ne n)), Padic.valuation_natCast,
    zpow_neg, zpow_natCast] at he
  exact he
lemma count (v : Place K) (hζ : IsPrimitiveRoot ζ n) :
    ((powers v.Completionˣ n).index : ℝ) * v.abv n ^ v.deg = (n : ℝ)^2 := by
  rcases v with v | v
  · rw [deg_inf, show (Place.inf v).abv n = (n : ℝ) from v.map_natCast n]
    rcases v.isReal_or_isComplex with hv | hv
    · rw [arch_count_real hv hζ, show v.mult = 1 from InfinitePlace.mult_isReal ⟨v,hv⟩,
        pow_one, sq]
    · have : powers (Place.inf v).Completionˣ n = ⊤ :=
        top_unique (fun x _ => Infinity.exists_pow v x (Infinity.sign_complex hv x) (NeZero.ne n))
      rw [this, Subgroup.index_top, Nat.cast_one, one_mul,
        show v.mult = 2 from InfinitePlace.mult_isComplex ⟨v,hv⟩]
  · rw [fin_abv, deg_fin, powers, v.index_pow_range (NeZero.ne n),
      (hζ.map_of_injective (algebraMap K _).injective).card_rootsOfUnity]
    push_cast
    have := v.resPrime.property.pos
    rw [inv_pow]
    field_simp
public def atN (n : ℕ) : Set Nat.Primes := {p | p.val ∣ n}
lemma formula [Fintype (places K s)] (hn : atN n ⊆ s) :
    (∏ v : places K s, v.val.abv n ^ v.val.deg) = 1 := by
  rw [← finprod_eq_prod_of_fintype, finprod_set_coe_eq_finprod_mem
      (f := fun v : Place K => v.abv n ^ v.deg),
    finprod_mem_def, ← finprod_abv_pow_deg (K := K) (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  refine finprod_congr fun v => ?_
  by_cases hv : v ∈ places K s
  · rw [Set.mulIndicator_of_mem hv]
  rw [Set.mulIndicator_of_notMem hv]
  rcases v with v | v
  · exact (hv (inf_mem_places _)).elim
  have : ¬ v.resPrime.val ∣ n := fun h => hv ((fin_mem_places v).mpr (hn h))
  rw [fin_abv, padicValNat.eq_zero_of_not_dvd this, pow_zero, inv_one, one_pow]
variable (K s) in
public abbrev Locals := (v : places K s) → v.val.Completionˣ
omit [NeZero n] in
lemma powers_locals :
    powers (Locals K s) n = Subgroup.pi Set.univ fun v => powers v.val.Completionˣ n := by
  ext
  simp [Subgroup.mem_pi, powers, MonoidHom.mem_range, funext_iff, Classical.skolem]
lemma open_locals (hs : s.Finite) :
    IsOpen (powers (Locals K s) n : Set (Locals K s)) := by
  have : Finite (places K s) := places_finite hs
  rw [powers_locals]
  exact isOpen_set_pi Set.finite_univ (fun v _ => powers_open v.val)
lemma index_locals (hs : s.Finite) (hn : atN n ⊆ s) (hζ : IsPrimitiveRoot ζ n) :
    (powers (Locals K s) n).index = (n ^ Nat.card (places K s))^2 := by
  let := (places_finite (K := K) hs).fintype
  rw [powers_locals, index_pi_dep]
  apply (Nat.cast_injective (R := ℝ))
  rw [Nat.cast_prod, ← mul_one (∏ _, _), ← formula (K := K) hn,
    ← Finset.prod_mul_distrib]
  simp_rw [fun v => count v hζ]
  rw [Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_pow,
    Nat.card_eq_fintype_card, pow_right_comm]
public abbrev augmentedGroup (K : IntermediateField ℚ ℂ) [NumberField K] (s : Set Nat.Primes) :=
  Additive (SUnits K s) × ℤ
lemma roots_mem (x : rootsOfUnity n K) : x.val ∈ SUnits K s := by
  refine mem_SUnits.mpr fun v _ =>
    (pow_eq_one_iff_of_nonneg (v.abv.nonneg _) (NeZero.ne n)).mp ?_
  rw [← map_pow, ← Units.val_pow_eq_pow_val, show x.val^n = 1 from x.property]
  exact map_one _
lemma card_ker (hζ : IsPrimitiveRoot ζ n) :
    Nat.card (nsmulAddMonoidHom (α := augmentedGroup K s) n).ker = n := by
  refine Eq.trans (Nat.card_congr ?_) hζ.card_rootsOfUnity
  refine { toFun := fun x => ⟨x.val.1.toMul.val, ?_⟩
           invFun := fun y => ⟨(Additive.ofMul ⟨y.val, roots_mem y⟩, 0), ?_⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  · exact congrArg (fun x : augmentedGroup K s => x.1.toMul.val) x.property
  · exact Prod.ext (Additive.toMul.injective (Subtype.ext y.property)) (smul_zero n)
  · intro x
    refine Subtype.ext (Prod.ext rfl ?_)
    change 0 = x.val.2
    exact nsmul_right_injective (NeZero.ne n)
      ((smul_zero n).trans (congrArg Prod.snd x.property).symm)
lemma index_units (hs : s.Finite) (hζ : IsPrimitiveRoot ζ n) :
    (powers (SUnits K s) n).index = n ^ Nat.card (places K s) := by
  let := (places_finite (K := K) hs).fintype
  let i := (SUnits.augmented (K := K) (S := s)).toAddMonoidHom
  have : Finite (_ ⧸ i.range) := SUnits.augmented_cokernel_finite
  have h := nsmul_index_of_finite_coker n (nsmul_right_injective (NeZero.ne n))
    i SUnits.augmented_injective ⟨Nat.card_pos.ne'⟩
  rw [nsmul_index_prod, nsmul_index_pi_const, nsmul_index_int, card_ker hζ] at h
  rw [Nat.card_eq_fintype_card]
  exact mul_right_cancel₀ (NeZero.ne n) h
variable (K n s) in
public def condition : Subgroup (Idele K) :=
  restricted K s ⊓ (powers (Locals K s) n).comap (block (places K s))
public abbrev ray (K : IntermediateField ℚ ℂ) [NumberField K] (s : Set Nat.Primes) (n : ℕ) :=
  condition K s n ⊔ diag.range
omit [NeZero n] in
lemma tail_le_condition : tail (places K s) ≤ condition K s n := by
  intro x hx
  obtain ⟨hr,hb⟩ := mem_tail.mp hx
  refine ⟨hr, ?_⟩
  change block (places K s) x ∈ powers _ _
  rw [hb]
  exact Subgroup.one_mem _
lemma open_ray (hs : s.Finite) : IsOpen (ray K s n : Set (Idele K)) :=
  Subgroup.isOpen_mono le_sup_left
    ((isOpen_level _).inter ((open_locals hs).preimage (continuous_block _)))
omit [NeZero n] in
lemma comap_condition (hs : s.Finite) :
    (condition K s n).comap (packs (places K s) (places_finite hs)) =
      powers (Locals K s) n := by
  refine Subgroup.ext fun x => ?_
  simp [condition, restricted, packs_mem_level]
open Subgroup
lemma index_ray (hs : s.Finite) (hc : Clears K s) (hn : atN n ⊆ s)
    (hd : Detects K n s) (hζ : IsPrimitiveRoot ζ n) :
    (ray K s n).index = n ^ Nat.card (places K s) := by
  let T := powers (Locals K s) n
  let f := ((block (places K s)).comp diag).comp (SUnits K s).subtype
  have hpre : T.comap f = powers (SUnits K s) n := by
    refine le_antisymm (fun a ha => hd a ha) ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨f a, (map_pow f a n).symm⟩
  have he := relIndex_mul_index (show T ≤ T ⊔ f.range from le_sup_left)
  rw [relIndex_sup_left, ← index_comap, hpre, index_units hs hζ] at he
  unfold T f at he
  rw [index_locals hs hn hζ, sq, MonoidHom.range_comp, range_subtype] at he
  rw [ray, hc.ray_index hs tail_le_condition inf_le_left, comap_condition hs]
  exact mul_left_cancel₀ (pow_ne_zero _ (NeZero.ne n)) he
omit [NeZero n] in
lemma mem_ann_ray (hs : s.Finite) {ψ : Hecke K}
    (ht : tail (places K s) ≤ ψ.ker) (hp : ψ^n = 1) :
    ψ ∈ Hecke.ann (ray K s n) := by
  apply Hecke.mem_ann.mpr
  refine sup_le ?_ ?_
  · intro x hx
    refine (packs_block_mem (places_finite hs) ht hx.1).mp ?_
    obtain ⟨a,ha⟩ : block (places K s) x ∈ powers (Locals K s) n := hx.2
    change ψ _ = 1
    rw [← show a^n = _ from ha, map_pow, map_pow, ← ψ.pow_apply, hp]
    rfl
  · rintro _ ⟨a,rfl⟩
    exact ψ.apply_diag a
variable [Reciprocity]
lemma mem_ann_symbol (hs : s.Finite) (hn : atN n ⊆ s)
    (hζ : IsPrimitiveRoot ζ n) (a : SUnits K s) :
    heckeHom (symbol hζ a) ∈ Hecke.ann (ray K s n) := by
  refine mem_ann_ray hs ?_ (by rw [← map_pow, symbol_pow, map_one])
  apply (Hecke.tail_le_ker_iff _ _ inf_mem_places).mpr
  intro v hv
  have hmem := mem_level.mp ((diag_mem_restricted ..).mpr a.property) _ hv
  refine symbol_unramified hζ _ _ (fun h => hv ((fin_mem_places v).mpr (hn h))) ?_
  rw [show v.ord ((fin v).algebraUnits a) = 0 from mem_subgroup_ord.mpr hmem]
  exact dvd_zero _
lemma saturation (hs : s.Finite) (hc : Clears K s) (hn : atN n ⊆ s)
    (hd : Detects K n s) (hζ : IsPrimitiveRoot ζ n)
    (ψ : Hecke K) (hp : ψ^n = 1) (ht : tail (places K s) ≤ ψ.ker) :
    ∃ χ, Match χ ψ := by
  have hi := index_ray hs hc hn hd hζ
  have : (ray K s n).FiniteIndex := ⟨by rw [hi]; exact pow_ne_zero _ (NeZero.ne n)⟩
  have ha := (Hecke.card_ann (open_ray hs) le_sup_right).trans hi
  have : Finite (Hecke.ann (ray K s n)) :=
    Nat.finite_of_card_ne_zero (by rw [ha]; exact pow_ne_zero _ (NeZero.ne n))
  let f := (heckeHom.comp (symbol hζ)).comp (SUnits K s).subtype
  have he : f.range = Hecke.ann (ray K s n) := by
    apply eq_of_le_of_card_ge
    · rintro _ ⟨a,rfl⟩; exact mem_ann_symbol hs hn hζ _
    have hk : f.ker = powers (SUnits K s) n := by
      refine Subgroup.ext fun a => ?_
      change heckeHom (symbol hζ a) = 1 ↔ ∃ b, b^n = a
      rw [map_eq_one_iff _ GalChar.injective_hecke, symbol_eq_one, unit_pow]
    rw [ha, ← index_ker, hk, index_units hs hζ]
  obtain ⟨a,ha⟩ : ψ ∈ f.range := he.symm ▸ mem_ann_ray hs ht hp
  exact ⟨symbol hζ a, (match_iff ..).mpr ha⟩
theorem existence_kummer (hζ : IsPrimitiveRoot ζ n) (ψ : Hecke K) (hp : ψ^n = 1) :
    ∃ χ, Match χ ψ := by
  obtain ⟨r,hr,hk⟩ := exists_tail_le ψ.isOpen_ker
  obtain ⟨t,ht,hc⟩ := exists_clears K
  have hn : (atN n).Finite :=
    ((Set.finite_Iic n).preimage Subtype.val_injective.injOn).subset
      (fun _ h => Nat.le_of_dvd (Nat.pos_of_neZero n) h)
  obtain ⟨s,hs,hsub,hd⟩ := exists_detects hζ (ht.union (hr.union hn)) (hc.mono Set.subset_union_left)
  refine saturation hs (hc.mono (fun _ h => hsub (.inl h))) (fun _ h => hsub (.inr (.inr h)))
    hd hζ ψ hp ((tail_anti (places_mono (show r ⊆ s from fun _ h => hsub (.inr (.inl h))))).trans hk)
end OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Function Subgroup
open scoped Classical
section
variable {H G Q : Type*} [Group H] [Group G] [Group Q] [IsCyclic Q]
  [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
public def ExtChars (A B : Type*) [Group A] [Group B] : Prop :=
  ∀ (f : B →* A) (g : B →* qbar), f.ker ≤ g.ker →
    ∃ g' : A →* qbar, ∀ x, g' (f x) = g x
lemma extends_comm {A B : Type*} [CommGroup A] [Finite A] [Group B] : ExtChars A B :=
  extends_char
lemma extends_char' {A B : Type*} [g : Group A] [hc : IsMulCommutative A] [Finite A] [Group B] :
    ExtChars A B := by
  let c : CommGroup A := { g with mul_comm := hc.is_comm.comm }
  exact (show c.toGroup = g from rfl) ▸ (show @ExtChars A B c.toGroup _ from extends_comm)
lemma Char.extend_cyclic (i : H →* G) (q : G →* Q)
    (hi : Injective i) (ho : IsOpenMap i) (he : i.range = q.ker)
    (χ : Char H) (hv : ∀ g : G, ∀ x : H, ∃ y : H, i y = g * i x * g⁻¹ ∧ χ y = χ x) :
    ∃ η : Char G, ∀ x, η (i x) = χ x := by
  let N := χ.ker.map i
  have : N.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    obtain ⟨y,hy,h⟩ := hv g x
    exact ⟨y,h.trans hx,hy⟩
  let r := QuotientGroup.mk' N
  let f := QuotientGroup.lift N q (he ▸ map_le_range _ _)
  have : IsMulCommutative (G ⧸ N) := by
    apply f.isMulCommutative_of_isCyclic_of_ker_le_center
    intro x hx
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨x,rfl⟩ : z ∈ i.range := he.symm ▸ (show z ∈ q.ker from hx)
    rw [mem_center_iff]
    intro a
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨y,hy,h⟩ := hv g x
    rw [← map_mul, ← map_mul]
    refine QuotientGroup.eq_iff_div_mem.mpr ⟨y / x, ?_, ?_⟩
    · change χ (y / x) = 1
      rw [map_div, h, div_self (χ.ne_zero x)]
    · rw [map_div, hy]; simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  have hN : IsOpen (N : Set G) := ho _ χ.isOpen_ker
  have : Finite (G ⧸ N) := by
    have := QuotientGroup.discreteTopology_iff.mpr hN
    exact finite_of_compact_of_discrete
  have hker : (r.comp i).ker ≤ χ.ker := by
    intro x hx
    obtain ⟨y,hy,h⟩ := (QuotientGroup.eq_one_iff (i x)).mp hx
    exact hi h ▸ hy
  obtain ⟨η,hη⟩ := extends_char' (r.comp i) χ.toMonoidHom hker
  have : N ≤ (η.comp r).ker := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      show r x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, map_one]
  refine ⟨⟨η.comp r, Subgroup.isOpen_mono this hN⟩, fun x => ?_⟩
  change (η.comp r) (i x) = _
  rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply (f := i)]
  exact hη x
end
namespace Kummer
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  [Reciprocity]
lemma invariant (h : K ≤ L) [(GKrel K L).Normal] {χ : GalChar L} {ψ : Hecke K}
    (hm : Match χ (ψ.baseChange (inc h))) (g : GK K) (x : GK L) :
    ∃ y : GK L,
      inclusion (GK_antitone h) y = g * inclusion (GK_antitone h) x * g⁻¹ ∧ χ y = χ x := by
  let := incAlg h
  let e : L →+* L := restrictRel h g⁻¹
  have he : GalLift (g⁻¹ : GK K) e := GalLift.restrictRel h g⁻¹
  refine ⟨he.pull x, Subtype.ext ?_, ?_⟩
  · simp
  · have heq : e.comp (inc h) = inc h :=
      RingHom.ext fun _ => (restrictRel h g⁻¹).commutes _
    have hp := hm.pull he
    rw [← Hecke.baseChange_comp, heq] at hp
    exact DFunLike.congr_fun (hp.unique_left hm) x
lemma descend (hw : WeakExistence) (τ : GalChar K) (ψ : Hecke K)
    (hm : ∃ χ, Match χ (ψ.baseChange (inc τ.le_H))) : ∃ η, Match η ψ := by
  obtain ⟨χ,hm⟩ := hm
  let i := inclusion (GK_antitone τ.le_H)
  have ho : IsOpenMap i := (isOpen_GK τ.H).isOpenMap_inclusion (GK_antitone τ.le_H)
  have he : i.range = (restrictRel τ.le_H).ker := by
    rw [ker_restrictRel]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.property
    · exact fun g hg => ⟨⟨g,hg⟩,rfl⟩
  obtain ⟨η,hη⟩ := χ.extend_cyclic i (restrictRel τ.le_H)
    (inclusion_injective _) ho he (invariant _ hm)
  change GalChar K at η
  have hη' : η.baseChange τ.le_H = χ := Char.ext hη
  have hd : (ψ / η.hecke).baseChange (inc τ.le_H) = 1 := by
    change Hecke.baseChangeHom (inc τ.le_H) (ψ / η.hecke) = 1
    rw [map_div, div_eq_one]
    change ψ.baseChange (inc τ.le_H) = η.hecke.baseChange (inc τ.le_H)
    rw [← η.hecke_baseChange, hη']
    exact hm.unique_right χ.match_hecke
  obtain ⟨δ,hδ⟩ := hw K τ (ψ / η.hecke) ((Hecke.baseChange_eq_one (inc τ.le_H) _).mp hd)
  exact ⟨δ*η, by simpa only [div_mul_cancel] using hδ.mul η.match_hecke⟩
variable {n : ℕ} [NeZero n]
omit [Reciprocity] in
lemma has_root (h : ∀ g ∈ GK K, modCyc n g = 1) :
    ∃ ζ : K, IsPrimitiveRoot ζ n := by
  have hz := isPrimitiveRoot_tateRoot n
  have hm : (tateRoot n : ℂ) ∈ K := by
    rw [← forall_GK_apply_eq_iff]
    intro g hg
    rw [modCyc_spec g hz.pow_eq_one, h g hg, ← map_one (modCyc n), ← modCyc_spec _ hz.pow_eq_one]
    rfl
  exact ⟨⟨_,hm⟩, IsPrimitiveRoot.of_map_of_injective hz (inclQbar K).injective⟩
lemma induction_aux (hw : WeakExistence) (ψ : Hecke K) (hp : ψ^n = 1) (s : Finset (ZMod n)ˣ)
    (hs : ∀ g ∈ GK K, modCyc n g ≠ 1 → modCyc n g ∈ s) :
    ∃ χ, Match χ ψ := by
  induction s using Finset.induction_on generalizing K with
  | empty =>
    obtain ⟨ζ,hζ⟩ := has_root (K := K) (n := n)
      (fun g hg => by_contra fun h => Finset.notMem_empty _ (hs g hg h))
    exact existence_kummer hζ ψ hp
  | insert a s _ ih =>
    by_cases ha : a = 1
    · exact ih ψ hp fun g hg h => (Finset.mem_insert.mp (hs g hg h)).resolve_left (ha ▸ h)
    obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ qbar ha
    let τ := Descent.cycChar K ((Units.coeHom _).comp φ)
    apply descend hw τ ψ
    apply ih
    · change (Hecke.baseChangeHom _ ψ)^n = 1
      rw [← map_pow, hp, map_one]
    intro g hg h
    have hg' := GK_antitone τ.le_H hg
    refine (Finset.mem_insert.mp (hs g hg' h)).resolve_left fun he => hφ (Units.ext ?_)
    rw [← he]
    change (⟨g,hg'⟩ : GK K) ∈ τ.ker
    rw [← τ.GKrel_H]
    exact hg
end Kummer
lemma Existence.assemblyStep [Reciprocity] (hw : WeakExistence) : Existence where
  exists_match ψ :=
    have : NeZero (orderOf ψ) := ⟨ψ.orderOf_pos.ne'⟩
    Kummer.induction_aux hw ψ (pow_orderOf_eq_one _) Finset.univ (fun _ _ _ => Finset.mem_univ _)
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Descent Filter NumberField Place Local
namespace Match
variable [CycloAux] {K : IntermediateField ℚ ℂ} [NumberField K]
  {χ : GalChar K} {ψ : Hecke K}
  (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
include h
private lemma unram (hi : inertiaAt K ι ≤ χ.ker) :
    ψ.Unramified (finPlace K ι) := by
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  obtain ⟨m,hn,φ,hm,hφ⟩ := test_frob χ hg
  have hdec : decompAt K ι ≤ GKrel K (test χ φ) := by
    refine hg.range_le _ ?_ ?_ (inv_mem ((mem_test χ φ g).mpr hφ))
    · exact Subgroup.isClosed_of_isOpen _ isOpen_GKrel
    · intro i hi'
      rw [mem_GKrel,mem_test]
      have hs : χ (resK K ι i) = 1 := hi ⟨i,hi',rfl⟩
      rw [hs,cycChar_apply]
      change φ (modCyc m (resQ ι i)) = 1
      rw [modCyc_inertia ι hi' hm,map_one]
  have hd := (decompAt_le_GKrel_iff (le_test χ φ) ι).mp hdec
  have hu := (All.frob_test (all_one h) φ hm ι).unramified
  apply Hecke.unramified_iff.mpr
  intro x hx
  have hv := inc_over (le_test χ φ) ι
  have hz := Hecke.unramified_iff.mp hu (mapUnits hv x) (by rw [FinPlace.ord_mapUnits,hx,mul_zero])
  rwa [Hecke.component_baseChange ψ hv,normMap_mapUnits,hd,pow_one] at hz
private lemma frob_of_unram (hu : ψ.Unramified (finPlace K ι)) : FrobMatch χ ψ ι := by
  intro g hg x hx
  obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
  rw [he,hu.component_eq,hu.component_eq x,hx,hy]
private lemma inertia_iff :
    inertiaAt K ι ≤ χ.ker ↔
      (fin (finPlace K ι)).subgroup ≤ (ψ.component (fin (finPlace K ι))).ker := by
  refine ⟨fun hi _ hx => h.unram ι hi _ hx, ?_⟩
  rintro hu _ ⟨i,hi,rfl⟩
  exact (h.frob_of_unram ι (fun _ hx => hu hx)).inertia_trivial hi
private lemma decomp_iff :
    decompAt K ι ≤ χ.ker ↔ ⊤ ≤ (ψ.component (fin (finPlace K ι))).ker := by
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have hv := (finPlace K ι).ord_uniformizer
  constructor
  · intro hd x _
    have hu := h.unram ι ((inertiaAt_le_decompAt K ι).trans hd)
    have he : χ g = 1 := hd (by simpa using inv_mem hg.mem_decompAt)
    have : ψ.euler (finPlace K ι) = 1 := by
      rw [hu.euler_eq, ← h.frob_of_unram ι hu _ hg _ hv, he]
    rw [Char.mem_ker, hu.component_eq, this, one_zpow]
  · intro he
    have hf := h.frob_of_unram ι (fun _ _ => he trivial)
    apply hg.range_le _ (Subgroup.isClosed_of_isOpen _ χ.isOpen_ker) (fun i hi => hf.inertia_trivial hi)
    apply inv_mem
    rw [Char.mem_ker,hf g hg _ hv]
    exact he trivial
end Match
private lemma finiteIndex_comap {G H : Type*} [Group G] [Group H] {S : Subgroup H} [S.Normal]
    (h : S.FiniteIndex) (f : G →* H) : (S.comap f).FiniteIndex := by
  constructor
  rw [Subgroup.index_comap]
  exact ne_zero_of_dvd_ne_zero h.index_ne_zero (S.relIndex_dvd_index_of_normal _)
namespace Char
variable {G : Type*} [Group G] [TopologicalSpace G]
lemma mem_range_iff (χ : Char G) (hf : χ.ker.FiniteIndex) (z : qbar) :
    z ∈ Set.range χ ↔ ∀ n : ℕ, (∀ g, χ g ^ n = 1) → z ^ n = 1 := by
  refine ⟨by rintro ⟨g,rfl⟩ n h; exact h g, fun hz => ?_⟩
  let φ := QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl
  have hi : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro a
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ a
    exact fun h => (QuotientGroup.eq_one_iff _).mpr h
  have := χ.isCyclic_quotient hf
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ χ.ker)
  have hp := IsPrimitiveRoot.orderOf (φ a)
  rw [orderOf_injective φ hi,ha] at hp
  obtain ⟨i,_,hi⟩ := hp.eq_pow_of_pow_eq_one (hz _ (fun g => by
    rw [← map_pow]; exact χ.ker.pow_index_mem g))
  rw [← map_pow] at hi
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective _ (a ^ i)
  rw [← hg] at hi
  exact ⟨g,hi⟩
lemma mem_image_iff [IsTopologicalGroup G] (χ : Char G) (hf : χ.ker.FiniteIndex)
    (S : Subgroup G) (z : qbar) :
    z ∈ χ '' (S : Set G) ↔ ∀ n : ℕ, S ≤ (χ ^ n).ker → z ^ n = 1 := by
  have he : Set.range (χ.restrict S) = χ '' (S : Set G) := Set.range_domRestrict ..
  have : (χ.restrict S).ker.FiniteIndex := finiteIndex_comap hf S.subtype
  rw [← he, mem_range_iff _ this]
  simp only [restrict_apply, SetLike.le_def,mem_ker,pow_apply,Subtype.forall]
end Char
namespace Match
variable {K : IntermediateField ℚ ℂ} [NumberField K]
private lemma finiteIndex_component (ψ : Hecke K) (v : Place K) :
    (ψ.component v).ker.FiniteIndex :=
  finiteIndex_comap ψ.finiteIndex_ker (Idele.single v)
variable [CycloAux] {χ : GalChar K} {ψ : Hecke K}
  (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
include h
lemma image_inertia :
    χ '' (inertiaAt K ι : Set (GK K)) =
    ψ.component (fin (finPlace K ι)) '' ((fin (finPlace K ι)).subgroup : Set _) := by
  ext z
  rw [Char.mem_image_iff _ χ.finiteIndex_ker,
    Char.mem_image_iff _ (finiteIndex_component ψ _)]
  simp_rw [← Hecke.component_pow, (h.pow _).inertia_iff]
lemma toLocalInfo : LocalInfo χ ψ ι where
  frobenius := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g,hg,rfl⟩
      obtain ⟨x,hx,he⟩ := h.exists_uniformizer hg
      exact ⟨x,hx,he.symm⟩
    · rintro _ ⟨x,(hx : (finPlace K ι).ord x = 1),rfl⟩
      obtain ⟨g,hg⟩ := exists_inverse_frob K ι
      obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
      have hu : x / y ∈ (fin (finPlace K ι)).subgroup := by
        simpa [FinPlace.ord_eq_iff] using
          (show (finPlace K ι).ord (x / y) = 0 by rw [FinPlace.ord_div,hx,hy,sub_self])
      obtain ⟨t,ht,het⟩ := (h.image_inertia ι).ge ⟨_,hu,rfl⟩
      refine ⟨t * g, ?_, ?_⟩
      · change IsGeoFrobK _ _ _
        rw [mul_inv_rev]
        exact (hg.inertiaAt_iff _).mp ((inertiaAt K ι).inv_mem ht)
      · rw [map_mul, he, het, ← map_mul, div_mul_cancel]
  ramification := by
    rw [← h.image_inertia ι,inertiaAt,Subgroup.coe_map,Set.image_image]
    rfl
  decomposition := by
    change Set.range (χ ∘ resK K ι) = _
    rw [← Set.image_univ (f := ψ.component _), Set.range_comp, ← Subgroup.coe_top]
    change χ '' (decompAt K ι : Set (GK K)) = _
    ext z
    rw [Char.mem_image_iff _ χ.finiteIndex_ker, Char.mem_image_iff _ (finiteIndex_component ψ _)]
    simp_rw [← Hecke.component_pow, (h.pow _).decomp_iff]
lemma arch (g : GQ) (hg : archConj g ∈ GK K) :
    ψ.parity (.mk (archEmb K g)) = χ ⟨_, hg⟩ := by
  obtain ⟨φ,hφ⟩ := test_arch χ g hg
  have hg' := (mem_test χ φ _).mpr hφ
  obtain ⟨η,he,_,ha⟩ := exists_cycChar (test χ φ) φ
  have hm := h.baseChange (le_test χ φ)
  rw [base_test] at hm
  have hv : Place.comap (inc (le_test χ φ))
      (Place.inf (.mk (archEmb (test χ φ) g))) = Place.inf (.mk (archEmb K g)) := by
    rw [Place.comap_inf,InfinitePlace.comap_mk]
    rfl
  have hr := InfinitePlace.isReal_mk_iff.mpr ((archConj_mem_GK_iff _ g).mp hg')
  rw [← ψ.parity_baseChange hv hr, hm.eq_right he, ha g hg']
  exact hφ
end Match
lemma Reciprocity.assemblyStep [Counts] [CycloAux] : Reciprocity where
  atField _ := {
    unique_left := fun h h' => h.eq_left h' Counts.lo
    unique_right := fun h h' => h.eq_right h'
    exists_match := exists_match
    fin_loc := fun h _ _ ι => h.toLocalInfo ι
    arch_loc := fun h g hg => h.arch g hg }
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end


section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R3_H1_R1_H1_R1.H2 := by
  intro hL
  have : Thesis.LTheory.{0} := hL
  have := CycloAux.assemblyStep
  have := Descent.Counts.assemblyStep NormBound.assemblyStep UpperNorm.assemblyStep
  have := Reciprocity.assemblyStep
  have := Existence.assemblyStep WeakExistence.assemblyStep
  exact CFT.Full.assemblyStep
end
