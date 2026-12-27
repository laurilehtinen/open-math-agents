import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
This closed atomic reduction tree partitions the 649-module (~6.72 MB stripped)
proof into 15 reductions and 16 leaf proofs, each <= 460 KB and <= 60 local
definitions per reduction. The `scl` tactic / `Arith.Scl.*` and `generic_point`
modules were replaced with direct Mathlib proofs, and all disallowed `set_option`,
`attribute`, `notation`, and `@[...]` directives were replaced with plain Lean 4.33.1.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Character ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Groups Arith Matrix Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
public structure CharacterGroupInputs (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  equations (K : IntermediateField qbar ℂ) (s : Set (GL ι ℂ)) (x : GL ι ℂ) :
    (∀ f ∈ GLRelations K s, MvPolynomial.aeval (glEntries x) f = 0) →
      x ∈ zClosureOver K s
  powers (G : Subgroup (GL ι ℂ)) :
    ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
    DefinedOver qbar (G : Set (GL ι ℂ)) →
    ∀ n : ℕ, 0 < n →
      (G : Set (GL ι ℂ)) ⊆ zClosure ((fun g => g ^ n) ''
        {g : GL ι ℂ | g ∈ G ∧ IsRationalPoint qbar g})
  closure_subgroup (H : Subgroup (GL ι ℂ × ℂˣ)) :
    ∃ H' : Subgroup (GL ι ℂ × ℂˣ), (H' : Set (GL ι ℂ × ℂˣ)) = zClosure (H : Set (GL ι ℂ × ℂˣ))
  fst_closed (H : Subgroup (GL ι ℂ × ℂˣ)) :
    ZClosed (H : Set (GL ι ℂ × ℂˣ)) → ZClosed (Prod.fst '' (H : Set (GL ι ℂ × ℂˣ)))
  descend (H : Subgroup (GL ι ℂ × ℂˣ)) (G : Subgroup (GL ι ℂ))
      (f : H →* G) (g : H →* ℂˣ) :
    ZClosed (H : Set (GL ι ℂ × ℂˣ)) → ZClosed (G : Set (GL ι ℂ)) →
    Regular f → Regular g → Function.Surjective f → f.ker ≤ g.ker →
    ∃ χ : G →* ℂˣ, Regular χ ∧ ∀ x, χ (f x) = g x
public structure CharacterInputs : Prop where
  groups (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι
  uncountable (σ : Scale) : ¬ (σ.S : Set ℂ).Countable
end
namespace Character
private abbrev Pair (ι : Type) [Fintype ι] [DecidableEq ι] := GL ι ℂ × ℂˣ
variable {K S : IntermediateField qbar ℂ} {G : Subgroup (GL ι ℂ)}
    {p : GL ι ℂ} {y : ℂˣ}
private structure Test (K : IntermediateField qbar ℂ) (f : Pair ι → ℂ) : Prop where
  regular : Regular f
  support : ∃ s ⊆ (K : Set ℂ), s.Finite ∧ ∀ σ : GalC, (∀ a ∈ s, σ a = a) →
    ∀ x, σ (f x) = f (twist σ x)
private theorem Test.fixed {f : Pair ι → ℂ} (hf : Test K f) {σ : GalC} (hσ : Fixes σ K) :
    ∀ x, σ (f x) = f (twist σ x) := by
  obtain ⟨s, hs, -, h⟩ := hf.support
  exact h σ fun a ha => hσ ⟨a, hs ha⟩
private theorem Test.mul {f g : Pair ι → ℂ} (hf : Test K f) (hg : Test K g) :
    Test K (f * g) := by
  obtain ⟨s, hs, fs, h⟩ := hf.support
  obtain ⟨t, ht, ft, h'⟩ := hg.support
  refine ⟨hf.regular.mul hg.regular, s ∪ t, union_subset hs ht, fs.union ft, fun σ hσ x => ?_⟩
  simp only [Pi.mul_apply, map_mul,
    h σ (fun a ha => hσ a (.inl ha)), h' σ (fun a ha => hσ a (.inr ha))]
private theorem Test.add {f g : Pair ι → ℂ} (hf : Test K f) (hg : Test K g) :
    Test K (f + g) := by
  obtain ⟨s, hs, fs, h⟩ := hf.support
  obtain ⟨t, ht, ft, h'⟩ := hg.support
  refine ⟨hf.regular.add hg.regular, s ∪ t, union_subset hs ht, fs.union ft, fun σ hσ x => ?_⟩
  simp only [Pi.add_apply, map_add,
    h σ (fun a ha => hσ a (.inl ha)), h' σ (fun a ha => hσ a (.inr ha))]
private theorem Test.const {a : ℂ} (ha : a ∈ K) :
    Test K (fun _ : Pair ι => a) :=
  ⟨regular_const, {a}, singleton_subset_iff.mpr ha, finite_singleton _,
    fun _ h _ => h a (mem_singleton _)⟩
private def tests (K : IntermediateField qbar ℂ) : Subsemiring (Pair ι → ℂ) where
  carrier := {f | Test K f}
  add_mem' := Test.add
  mul_mem' := Test.mul
  one_mem' := Test.const (one_mem K)
  zero_mem' := Test.const (zero_mem K)
private theorem test_entry (b : Bool × ι × ι) :
    Test K (fun x : Pair ι => glEntries x.1 b) := by
  constructor
  · rcases b with ⟨(_|_), i, j⟩
    · exact regular_fst.units_val.matrix_apply i j
    · exact regular_fst.inv.units_val.matrix_apply i j
  · refine ⟨∅, empty_subset _, finite_empty, fun σ _ x => ?_⟩
    rw [twist_fst, twist_gl_eq_map, glEntries_map]
    rfl
private theorem test_entries (f : MvPolynomial (Bool × ι × ι) K) :
    Test K (fun x : Pair ι => MvPolynomial.aeval (glEntries x.1) f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact Test.const a.prop
  | add _ _ hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X _ i hf =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hf.mul (test_entry _)
private theorem test_value : Test K (fun x : Pair ι => (x.2 : ℂ)) :=
  ⟨regular_snd.units_val, ∅, empty_subset _, finite_empty, fun _ _ _ => rfl⟩
open IntermediateField in
set_option synthInstance.maxHeartbeats 80000 in
private theorem finite_test_of_algebraic
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p) (y : ℂ)) :
    ∃ f, Test K f ∧ f (p, y) = 0 ∧ {z : ℂˣ | f (p, z) = 0}.Finite := by
  obtain ⟨q, ne, hy⟩ := hy
  have le : K ⊔ matrixField qbar p ≤ K.adjoinSet (Set.range (glEntries p)) :=
    sup_le (le_adjoinSet ..) (matrixField_le_iff.mpr
      fun i j => subset_adjoinSet _ _ ⟨(false, i, j), rfl⟩)
  let n := q.natDegree + 1
  obtain ⟨d, hd, a, ha⟩ := clear_of_adjoin (K := K) (x := glEntries p)
    (z := fun i : Fin n => (q.coeff i.val : ℂ)) (fun i => le (q.coeff i.val).prop)
  let f : Pair ι → ℂ :=
    ∑ i : Fin n, (fun x => MvPolynomial.aeval (glEntries x.1) (a i))
      * (fun x => (x.2 : ℂ)) ^ i.val
  have eq (z : ℂˣ) :
      f (p, z) = MvPolynomial.aeval (glEntries p) d * Polynomial.aeval (z : ℂ) q := by
    rw [Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    simp only [f, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, ← ha, mul_assoc]
    rfl
  refine ⟨f, ?_, by rw [eq, hy, mul_zero], ?_⟩
  · change f ∈ tests K
    unfold f
    apply sum_mem
    intro i _
    apply mul_mem
    · exact test_entries _
    apply pow_mem
    exact test_value
  · apply Finite.of_injOn (f := fun z : ℂˣ => (z : ℂ)) _ _ (q.rootSet_finite ℂ)
    · intro z hz
      simp only [mem_ofPred_eq, eq, mul_eq_zero] at hz
      exact Polynomial.mem_rootSet.mpr ⟨ne, hz.resolve_left hd⟩
    · exact fun _ _ _ _ => Units.ext
private def Lifts (G : Subgroup (GL ι ℂ)) (K : IntermediateField qbar ℂ)
    (a : Pair ι) : Prop :=
  ∀ f, Test K f → f a = 0 →
    ∃ H : Subgroup (Pair ι), ZClosed (H : Set (Pair ι)) ∧
      DefinedOver qbar (H : Set (Pair ι)) ∧
      Prod.fst '' (H : Set (Pair ι)) = G ∧
      ∀ x ∈ H, f (a * x) = 0
private def rawGroup (G : Subgroup (GL ι ℂ)) (s : Set ℂ) (a : Pair ι) :
    Subgroup (Pair ι) where
  carrier := {x | x.1 ∈ G ∧ IsRationalPoint qbar x ∧
    ∃ σ : GalC, Fixes σ qbar ∧ (∀ z ∈ s, σ z = z) ∧ twist σ a = a * x}
  one_mem' :=
    ⟨G.one_mem, isRationalPoint_one, .refl _, Fixes.refl _, fun _ _ => rfl,
      by rw [twist_refl, mul_one]⟩
  mul_mem' := by
    rintro x y ⟨hx, rx, σ, hσ, sσ, ax⟩ ⟨hy, ry, τ, hτ, sτ, ay⟩
    refine ⟨G.mul_mem hx hy, rx.mul ry, τ.trans σ, hτ.trans hσ,
      fun z hz => by rw [RingEquiv.trans_apply, sτ _ hz, sσ _ hz], ?_⟩
    rw [twist_trans, ay, twist_mul, ry σ hσ, ax, mul_assoc]
  inv_mem' := by
    rintro x ⟨hx, rx, σ, hσ, sσ, ax⟩
    exact ⟨G.inv_mem hx, rx.inv, σ.symm, hσ.symm,
      fun z hz => σ.injective (by rw [RingEquiv.apply_symm_apply, sσ _ hz]),
      by rw [← rx σ.symm hσ.symm, eq_mul_inv_iff_mul_eq,
        ← twist_mul, ← ax, twist_symm_twist]⟩
private structure Setting (G : Subgroup (GL ι ℂ)) : Prop where
  facts : CharacterGroupInputs ι
  closed : ZClosed (G : Set (GL ι ℂ))
  connected : ZConnected (G : Set (GL ι ℂ))
  defined : DefinedOver qbar (G : Set (GL ι ℂ))
private theorem lifts_of_powers (hG : Setting G) {a : Pair ι}
    (lift : ∀ s ⊆ (K : Set ℂ), s.Finite →
      ∃ n : ℕ, 0 < n ∧ ∀ g ∈ G, IsRationalPoint qbar g →
        ∃ c, (g ^ n, c) ∈ rawGroup G s a) :
    Lifts G K a := by
  intro f hf hfa
  obtain ⟨s, hs, fs, supp⟩ := hf.support
  let R := rawGroup G s a
  obtain ⟨H, he⟩ := hG.facts.closure_subgroup R
  have le : (R : Set (Pair ι)) ⊆ H := he.symm ▸ subset_zClosure
  have hc : ZClosed (H : Set (Pair ι)) := he.symm ▸ zClosed_zClosure
  refine ⟨H, hc, ?_, Subset.antisymm ?_ ?_, ?_⟩
  · rw [he]
    exact (DefinedOver.of_isRationalPoint fun _ hx => hx.2.1).zClosure
  · rw [he, image_subset_iff]
    exact zClosure_minimal (fun _ hx => hx.1) (hG.closed.preimage regular_fst)
  · obtain ⟨n, hn, lift'⟩ := lift s hs fs
    refine (hG.facts.powers G hG.closed hG.connected hG.defined n hn).trans
      (zClosure_minimal ?_ (hG.facts.fst_closed H hc))
    rintro _ ⟨g, ⟨hg, rat⟩, rfl⟩
    obtain ⟨c, h⟩ := lift' g hg rat
    exact ⟨_, le h, rfl⟩
  · have reg : Regular (fun x => f (a * x)) :=
      hf.regular.comp (regular_const.mul regular_id)
    change (H : Set (Pair ι)) ⊆ {x | f (a * x) = 0}
    rw [he]
    refine zClosure_minimal ?_ reg.zClosed_eq_zero
    rintro x ⟨-, -, σ, -, sσ, ax⟩
    rw [mem_ofPred_eq, ← ax, ← supp σ sσ, hfa, map_zero]
private theorem rational_iff_mem (z : ℂ) :
    IsRationalPoint qbar z ↔ z ∈ qbar :=
  ⟨fun h => (Fields.fixed_iff_mem qbar _).mp fun σ => h _ (fixes_algEquiv σ),
    fun h _ hσ => hσ ⟨z, h⟩⟩
private theorem entries_mem (hp : IsRationalPoint qbar p) :
    ∀ i j, p i j ∈ qbar := by
  simpa only [isRationalPoint_gl_iff, isRationalPoint_matrix_iff, rational_iff_mem] using hp
private theorem lifts_of_no_witness (hG : Setting G) (hk : K ≤ S)
    (hS : ¬ (S : Set ℂ).Countable)
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p) (y : ℂ))
    (h : ∀ M : GL ι ℂ, (∀ i j, M i j ∈ S) →
      ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ c ∈ S, ∀ m : ℕ,
        Witness G (glueCoords (M * p).val z) (c * (y : ℂ) ^ m) → False) :
    Lifts G K (p, y) := by
  apply lifts_of_powers hG
  intro s hs fin
  obtain ⟨n, hn, lift⟩ := lift_matrix_of_no_witness (G := G) (p := p)
    hS (hy.mono_base (sup_le_sup hk le_rfl)) h fin (fun _ ha => hk (hs ha))
  refine ⟨n, hn, fun g hg rat => ?_⟩
  obtain ⟨σ, pσ, ⟨c, hc, ne, yσ⟩, sσ⟩ := lift g hg (entries_mem rat)
  have rat' : IsRationalPoint qbar (g ^ n) :=
    fun τ hτ => by rw [twist_pow, rat τ hτ]
  exact ⟨Units.mk0 c ne, G.pow_mem hg _,
    isRationalPoint_prod_iff.mpr ⟨rat', isRationalPoint_units_iff.mpr
      ((rational_iff_mem _).mpr hc)⟩,
    σ.toRingEquiv, fixes_algEquiv σ, sσ, Prod.ext pσ
      (Units.ext (yσ.trans (mul_comm ..)))⟩
private theorem generic (hG : Setting G)
    (lift : Lifts G K (p, y)) (hp : p ∈ G) :
    zClosureOver K {p} = (G : Set (GL ι ℂ)) := by
  refine Subset.antisymm (zClosureOver_minimal (singleton_subset_iff.mpr hp)
    hG.closed (hG.defined.mono K)) (fun q hq => ?_)
  apply hG.facts.equations
  intro f hf
  obtain ⟨H, -, -, surj, rel⟩ := lift _ (test_entries f) (hf p (mem_singleton _))
  obtain ⟨x, hx, hx'⟩ := surj.symm.subset (G.mul_mem (G.inv_mem hp) hq)
  simpa only [Prod.fst_mul, hx', mul_inv_cancel_left] using rel x hx
variable {H : Subgroup (Pair ι)}
private theorem character_of_finite_kernel (hG : Setting G)
    (hc : ZClosed (H : Set (Pair ι))) (hd : DefinedOver qbar (H : Set (Pair ι)))
    (im : Prod.fst '' (H : Set (Pair ι)) = G)
    (fin : {c | (1, c) ∈ H}.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : G →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧
      ∀ (g : G) (c), (g.val, c) ∈ H → χ g = c ^ n := by
  let ker := H.comap (MonoidHom.inr (GL ι ℂ) ℂˣ)
  have : Finite ker := fin.to_subtype
  let n := Nat.card ker
  let φ : H →* G := ((MonoidHom.fst _ _).domRestrict H).codRestrict G
    (fun x => im.subset (mem_image_of_mem _ x.prop))
  let ψ : H →* ℂˣ := (powMonoidHom n).comp ((MonoidHom.snd _ _).domRestrict H)
  have surj : Function.Surjective φ := fun g => by
    obtain ⟨x, hx, e⟩ := im.symm.subset g.prop
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have le : φ.ker ≤ ψ.ker := by
    rintro ⟨⟨g, c⟩, hx⟩ eq
    have : g = 1 := congrArg Subtype.val (show φ _ = _ from eq)
    subst g
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨c, hx⟩ : ker)))
  obtain ⟨χ, reg, eq⟩ := hG.facts.descend H G φ ψ hc hG.closed
    (regular_subtype_iff.mpr ((regular_subgroup_subtype H).fst))
    ((regular_subgroup_subtype H).snd.pow n) surj le
  have spec (g : G) (c) (h : (g.val, c) ∈ H) : χ g = c ^ n := eq ⟨_, h⟩
  refine ⟨n, Nat.card_pos, χ, reg, ?_, spec⟩
  intro σ hσ g hg hg'
  obtain ⟨⟨g, c⟩, hc', rfl⟩ := im.symm.subset hg
  rw [spec _ _ hc', spec _ (twist σ c) (hd σ hσ hc'), twist_pow]
private theorem character [Uncountable ℂ] (hG : Setting G) (p : G)
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p.val) (y : ℂ))
    (lift : Lifts G K (p.val, y)) :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : G →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧
      IsAlgebraic K ((y ^ n / χ p : ℂˣ) : ℂ) := by
  obtain ⟨f, test, van, fin⟩ := finite_test_of_algebraic hy
  obtain ⟨H, hc, hd, im, rel⟩ := lift f test van
  have ker : {c | (1, c) ∈ H}.Finite := by
    refine fin.of_injOn (f := (y * ·)) ?_ (fun _ _ _ _ => mul_left_cancel)
    intro c h
    have e := rel (1, c) h
    rwa [Prod.mk_mul_mk, mul_one] at e
  obtain ⟨n, hn, χ, reg, rat, spec⟩ := character_of_finite_kernel hG hc hd im ker
  refine ⟨n, hn, χ, reg, rat, Fields.isAlgebraic_of_countable_orbit _ ?_⟩
  refine (fin.image (fun z => ((z ^ n / χ p : ℂˣ) : ℂ))).countable.mono ?_
  rintro _ ⟨τ, rfl⟩
  let σ := τ.toRingEquiv
  have hσ : Fixes σ K := fixes_algEquiv τ
  have hσ' : Fixes σ qbar := hσ.of_tower _
  let g : G := p⁻¹ * ⟨_, hG.defined _ hσ'.symm p.prop⟩
  have pg : twist σ (p.val * g.val) = p.val := by
    change twist σ (p.val * (p.val⁻¹ * twist σ.symm p.val)) = _
    rw [mul_inv_cancel_left, twist_twist_symm]
  obtain ⟨⟨g', c⟩, hm, hg⟩ := im.symm.subset g.prop
  change g' = g.val at hg
  subst g'
  refine ⟨twist σ (y * c), ?_, ?_⟩
  · have eq := congrArg σ (rel (g.val, c) hm)
    rw [test.fixed hσ, Prod.mk_mul_mk, map_zero] at eq
    change f (twist σ (p.val * g.val), twist σ (y * c)) = 0 at eq
    rw [pg] at eq
    exact eq
  · have eq : twist σ (χ (p * g)) = χ p := rat.twist_eq hσ' pg
    suffices e : twist σ (y * c) ^ n / χ p = twist σ (y ^ n / χ p) from
      congrArg (fun z : ℂˣ => (z : ℂ)) e
    calc
      _ = twist σ ((y * c) ^ n / χ (p * g)) := by rw [twist_div, twist_pow, eq]
      _ = _ := by rw [mul_pow, map_mul, spec g c hm, mul_div_mul_right_eq_div]
private theorem cancel_shift (b : GL ι ℂ) (rat : IsRationalPoint qbar b)
    (h : Cancels G (b * p)) :
    Cancels G p := by
  intro σ M hm ν _ z hz β a ha x y hx hy
  let φ := GeneralLinearGroup.map (n := ι) σ.ι.toRingHom
  have ob : φ b = b :=
    Units.ext (Matrix.ext fun i j => σ.ι.commutes ⟨_, entries_mem rat i j⟩)
  apply h σ (M * b⁻¹) _ z hz β a ha x y _ hy
  · intro i j
    exact sum_mem fun k _ => mul_mem (hm i k)
      (σ.S.algebraMap_mem ⟨_, entries_mem rat.inv k j⟩)
  · change x = glueCoords ((M * b⁻¹) * φ (b * p)).val z
    rw [map_mul, ob, mul_assoc, inv_mul_cancel_left]
    exact hx
private theorem auto_map (σ : Scale) (p : GL ι ℂ) (z : ℂ) :
    ∃ τ : GalC, Fixes τ qbar ∧
      twist τ p = GeneralLinearGroup.map σ.ι.toRingHom p ∧ τ z = σ.ι z := by
  obtain ⟨τ, eq⟩ := Fields.exists_auto_eqOn σ.ι ((finite_range (glEntries p)).insert z)
  exact ⟨τ.toRingEquiv, fixes_algEquiv τ,
    Units.ext (Matrix.ext fun i j => eq (x := p i j) (.inr ⟨(false, i, j), rfl⟩)),
    eq (.inl rfl)⟩
private theorem scale_result (hG : Setting G) (p : G)
    (σ : Scale) (hS : ¬ (σ.S : Set ℂ).Countable)
    (hk : K ≤ σ.S) (h : Cancels G p.val) :
    CharObstructionAt G p σ.ι K := by
  have : Uncountable ℂ := not_countable_iff.mp (fun _ => hS (to_countable _))
  have hp : GeneralLinearGroup.map σ.ι.toRingHom p.val ∈ G := by
    obtain ⟨τ, hτ, ht, -⟩ := auto_map σ p.val 0
    rw [← ht]
    exact hG.defined τ hτ p.prop
  let q : G := ⟨_, hp⟩
  have lift (y : ℂˣ) (β : qbar) (eq : (y : ℂ) = σ.ι (Complex.exp β))
      (hy : IsAlgebraic ↥(K ⊔ matrixField qbar q.val) (y : ℂ)) :
      Lifts G K (q.val, y) := by
    apply lifts_of_no_witness hG hk hS hy
    intro M hm ν _ z hz c hc m
    apply h σ M hm z hz ((m : qbar) * β) c hc _ _ rfl
    simp [eq, Complex.exp_nat_mul]
  constructor
  · exact generic hG (lift 1 0 (by simp) isAlgebraic_one) hp
  · intro β hy
    rw [← matrixField_map] at hy
    let y := Units.mk0 (σ.ι (Complex.exp β)) ((map_ne_zero _).mpr (Complex.exp_ne_zero _))
    obtain ⟨n, hn, χ, reg, rat, alg⟩ :=
      character hG q (y := y) hy (lift y β rfl hy)
    obtain ⟨τ, hτ, ht, he⟩ := auto_map σ p.val (χ p : ℂ)
    have hc : σ.ι (χ p : ℂ) = (χ q : ℂ) :=
      he.symm.trans (congrArg (fun z : ℂˣ => (z : ℂ))
        (rat.twist_eq (x := p) (x' := q) hτ ht))
    refine ⟨n, hn, χ, reg, rat, ?_⟩
    rw [map_div₀, map_pow, hc]
    simpa [y] using alg
end Character
theorem CancelToChar.assemblyStep : CharacterInputs → CancelToChar := by
  intro input ι _ _ G P closed connected defined h p rp σ K hk
  apply Character.scale_result
    ⟨input.groups ι, closed, connected, defined⟩ p σ (input.uncountable σ) hk
  apply Character.cancel_shift _ rp
  rwa [mul_assoc, inv_mul_cancel, mul_one]
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Affine.Rational ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
open scoped TensorProduct
variable {X : Type} [HasSigma X] {K : Type} [Field K] [Algebra K ℂ]
variable {s : Set X} {ι : Type}
theorem DefinedOver.mem_span_iff (hs : DefinedOver K s)
    {f : s → ℂ} (hf : RationalOn K f)
    {u : Set (s → ℂ)} (hu : ∀ g ∈ u, RationalOn K g) :
    f ∈ Submodule.span ℂ u ↔ f ∈ Submodule.span K u := by
  refine ⟨fun h => ?_, fun h => Submodule.span_subset_span K ℂ u h⟩
  obtain ⟨b, hb, e, li⟩ := exists_linearIndependent ℂ u
  rw [← e, ← Subtype.range_val (s := b)] at h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  rw [Finsupp.sum] at hc
  rw [← hc]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hci : IsRationalPoint K (c i) := by
    intro σ hσ
    apply sub_eq_zero.mp
    refine linearIndependent_iff'.mp li _ (fun j => σ (c j) - c j) ?_ i hi
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [hc, sub_eq_zero]
    funext x
    let y : s := ⟨_, hs σ.symm hσ.symm x.prop⟩
    have hy : twist σ y.val = x.val := twist_twist_symm ..
    rw [← hf.twist_eq hσ hy, ← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, twist_complex, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← (hu _ (hb j.prop)).twist_eq hσ hy]
    rfl
  obtain ⟨a, ha⟩ := isRationalPoint_iff.mp hci
  rw [← ha, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hb i.prop))
theorem DefinedOver.linearIndependent_iff (hs : DefinedOver K s)
    {f : ι → s → ℂ} (hf : ∀ i, RationalOn K (f i)) :
    LinearIndependent ℂ f ↔ LinearIndependent K f := by
  simp only [linearIndependent_iff_notMem_span]
  refine forall_congr' fun i => not_congr (hs.mem_span_iff (hf i) ?_)
  rintro _ ⟨j,-,rfl⟩
  exact hf j
theorem DefinedOver.mem_adjoin_iff (hs : DefinedOver K s)
    {f : s → ℂ} (hf : RationalOn K f)
    {u : Set (s → ℂ)} (hu : ∀ g ∈ u, RationalOn K g) :
    f ∈ Algebra.adjoin ℂ u ↔ f ∈ Algebra.adjoin K u := by
  rw [← Subalgebra.mem_toSubmodule, ← Subalgebra.mem_toSubmodule (Algebra.adjoin K u),
    Algebra.adjoin_eq_span, Algebra.adjoin_eq_span]
  apply hs.mem_span_iff hf
  intro g hg
  exact Submonoid.closure_induction hu (rationalOn_const isRationalPoint_one)
    (fun _ _ _ _ ha hb => ha.mul hb) hg
theorem eq_zero_of_conjugates {c : ι → ℂ} (li : LinearIndependent K c)
    {I : Finset ι} {a : ι → ℂ}
    (h : ∀ σ : GalC, Fixes σ K → ∑ i ∈ I, σ (c i) * a i = 0) :
    ∀ i ∈ I, a i = 0 := by
  let s := {x | ∃ σ : GalC, Fixes σ K ∧ twist σ c = x}
  have hs : DefinedOver K s := by
    rintro τ hτ _ ⟨σ,hσ,rfl⟩
    exact ⟨σ.trans τ, hσ.trans hτ, twist_trans ..⟩
  let x : s := ⟨c, .refl _, .refl _, twist_refl c⟩
  let f (i : ι) (y : s) := y.val i
  have lf : LinearIndependent ℂ f :=
    (hs.linearIndependent_iff (fun _ _ _ _ _ _ => rfl)).mpr
      (LinearIndependent.of_comp (LinearMap.proj x) li)
  refine linearIndependent_iff'.mp lf I a ?_
  funext y
  obtain ⟨_, σ, hσ, rfl⟩ := y
  simpa [Finset.sum_apply, f, mul_comm] using h σ hσ
theorem DefinedOver.eq_zero_of_sum (hs : DefinedOver K s)
    {I : Finset ι} {c : ι → ℂ} (li : LinearIndependent K c)
    {f : ι → s → ℂ} (hf : ∀ i, RationalOn K (f i))
    (h : ∀ x, ∑ i ∈ I, c i * f i x = 0) :
    ∀ i ∈ I, f i = 0 := by
  intro i hi
  funext x
  refine eq_zero_of_conjugates li (a := fun j => f j x) ?_ i hi
  intro σ hσ
  let y : s := ⟨_, hs σ.symm hσ.symm x.prop⟩
  have hy : twist σ y.val = x.val := twist_twist_symm ..
  simp_rw [← fun j => (hf j).twist_eq hσ hy, twist_complex,
    ← map_mul, ← map_sum, h, map_zero]
theorem twist_mv_aeval {σ : GalC} (h : Fixes σ K) (x : ι → ℂ) (p : MvPolynomial ι K) :
    twist σ (MvPolynomial.aeval x p) = MvPolynomial.aeval (twist σ x) p :=
  MvPolynomial.comp_aeval_apply x h.algEquiv.toAlgHom p
theorem EquivariantOver.mv_aeval {g : X → ι → ℂ}
    (hg : EquivariantOver K g) (p : MvPolynomial ι K) :
    EquivariantOver K (fun x => MvPolynomial.aeval (g x) p) := by
  intro σ h x
  rw [twist_mv_aeval h, hg σ h]
theorem RationalOn.mv_aeval {g : s → ι → ℂ}
    (hg : RationalOn K g) (p : MvPolynomial ι K) :
    RationalOn K (fun x => MvPolynomial.aeval (g x) p) :=
  (equivariantOver_id.mv_aeval p).comp_rationalOn hg
variable [Preaffine X]
theorem mem_rcoords_iff {f : s → ℂ} :
    f ∈ rcoords K s ↔ Regular f ∧ RationalOn K f := by rw [regular_iff]; rfl
theorem Regular.mem_rcoords {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    f ∈ rcoords K s := mem_rcoords_iff.mpr ⟨hf, hr⟩
theorem regular_rcoord (f : rcoords K s) : Regular f.val :=
  (mem_rcoords_iff.mp f.prop).1
theorem rationalOn_rcoord (f : rcoords K s) : RationalOn K f.val := f.prop.2
public def Regular.rcoord {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) : rcoords K s :=
  ⟨f, hf.mem_rcoords hr⟩
@[simp] theorem Regular.rcoord_val {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    (hf.rcoord hr).val = f := rfl
theorem rcoords_complex : rcoords ℂ s = coords s := by
  ext
  simp [mem_rcoords_iff, regular_iff]
public def rcoordsMap (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    rcoords K s →ₐ[K] coords s :=
  (rcoords K s).val.codRestrict ((coords s).restrictScalars K) (fun f => f.prop.1)
@[simp] theorem rcoordsMap_val (f : rcoords K s) :
    (rcoordsMap K s f).val = f.val := rfl
theorem rcoordsMap_injective : Function.Injective (rcoordsMap K s) :=
  fun _ _ h => Subtype.ext (congrArg (fun f : coords s => f.val) h)
public def rpoint (K : Type) [Field K] [Algebra K ℂ] (x : s) :
    rcoords K s →ₐ[K] ℂ :=
  ((point x).restrictScalars K).comp (rcoordsMap K s)
@[simp] theorem rpoint_apply (x : s) (f : rcoords K s) : rpoint K x f = f.val x := rfl
theorem rcoord_mv_aeval_apply (f : ι → rcoords K s) (p : MvPolynomial ι K) (x : s) :
    (MvPolynomial.aeval f p).val x = MvPolynomial.aeval (fun i => (f i).val x) p :=
  MvPolynomial.comp_aeval_apply f (rpoint K x) p
theorem DefinedOver.adjoin_rcoords (hs : DefinedOver K s)
    {u : Set (s → ℂ)} (hu : ∀ f ∈ u, RationalOn K f) (h : Algebra.adjoin ℂ u = coords s) :
    Algebra.adjoin K u = rcoords K s := by
  apply le_antisymm
  · refine Algebra.adjoin_le (fun f hf => ⟨?_, hu _ hf⟩)
    rw [← h]
    exact Algebra.subset_adjoin hf
  · intro f hf
    apply (hs.mem_adjoin_iff hf.2 hu).mp
    rw [h]
    exact hf.1
theorem ZInducing.adjoin_rcoords {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s) :
    Algebra.adjoin K (range fun i x => g x i) = rcoords K s :=
  hs.adjoin_rcoords (forall_mem_range.mpr (rationalOn_pi_iff.mp hr))
    (zInducing_pi_complex_iff.mp hg)
theorem ZInducing.adjoin_eq_top_rcoords {f : ι → rcoords K s}
    (hf : ZInducing fun x i => (f i).val x) (hs : DefinedOver K s) :
    Algebra.adjoin K (range f) = ⊤ := by
  apply Subalgebra.map_injective (f := (rcoords K s).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← range_comp, Algebra.map_top, Subalgebra.range_val]
  exact hf.adjoin_rcoords (rationalOn_pi_iff.mpr fun _ => rationalOn_rcoord _) hs
theorem ZInducing.surjective_aeval_rcoords {f : ι → rcoords K s}
    (hf : ZInducing fun x i => (f i).val x) (hs : DefinedOver K s) :
    Function.Surjective (MvPolynomial.aeval (R := K) f) := by
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
  exact hf.adjoin_eq_top_rcoords hs
theorem ZInducing.mem_rcoords_iff {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {f : s → ℂ} :
    f ∈ rcoords K s ↔ ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x := by
  constructor
  · intro hf
    let v i := (hg.regular.apply i).rcoord (rationalOn_pi_iff.mp hr i)
    obtain ⟨p,hp⟩ := hg.surjective_aeval_rcoords (f := v) hs ⟨f,hf⟩
    exact ⟨p, fun x => (rcoord_mv_aeval_apply v p x).symm.trans
      (congrFun (congrArg Subtype.val hp) x)⟩
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact (hg.regular.mv_aeval p).mem_rcoords (hr.mv_aeval p)
theorem ZInducing.regular_rationalOn_iff {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {f : s → ℂ} :
    Regular f ∧ RationalOn K f ↔
      ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x :=
  Groups.mem_rcoords_iff.symm.trans (hg.mem_rcoords_iff hr hs)
theorem ZInducing.regular_equivariantOver_iff {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) {f : X → ℂ} :
    Regular f ∧ EquivariantOver K f ↔
      ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x := by
  constructor
  · rintro ⟨hf,he⟩
    obtain ⟨p,hp⟩ := ((hg.restrict univ).regular_rationalOn_iff
      (hr.restrict _) definedOver_univ).mp ⟨hf.restrict univ, he.restrict _⟩
    exact ⟨p, fun x => hp ⟨x,trivial⟩⟩
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact ⟨hg.regular.mv_aeval p, hr.mv_aeval p⟩
variable [RationalFrame X]
theorem Regular.exists_extend_equivariantOver (hs : DefinedOver K s)
    {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    ∃ g : X → ℂ, Regular g ∧ EquivariantOver K g ∧ ∀ x : s, g x = f x := by
  obtain ⟨ι,p,hp,hpr⟩ := exists_zInducing_rat X
  obtain ⟨q,hq⟩ := ((hp.restrict s).regular_rationalOn_iff
    ((hpr.of_rat K).restrict s) hs).mp ⟨hf,hr⟩
  exact ⟨_, hp.regular.mv_aeval q, (hpr.of_rat K).mv_aeval q, hq⟩
theorem DefinedOver.fg_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    (rcoords K s).FG := by
  obtain ⟨n,p,hp,hpr⟩ := exists_zInducing_fin_rat (ZFiniteType.fg X)
  exact Subalgebra.fg_def.mpr
    ⟨_, finite_range _, (hp.restrict s).adjoin_rcoords ((hpr.of_rat K).restrict s) hs⟩
theorem DefinedOver.finiteType_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    Algebra.FiniteType K (rcoords K s) :=
  (Subalgebra.fg_iff_finiteType _).mp hs.fg_rcoords
theorem adjoin_rcoords_eq_coords :
    Algebra.adjoin ℂ (rcoords K s : Set (s → ℂ)) = coords s := by
  refine le_antisymm (Algebra.adjoin_le fun _ hf => hf.1) ?_
  obtain ⟨ι,p,hp,hpr⟩ := exists_zInducing_rat X
  rw [← zInducing_pi_complex_iff.mp (hp.restrict s)]
  exact Algebra.adjoin_mono (range_subset_iff.mpr fun i =>
    ((hp.regular.apply i).restrict s).mem_rcoords
      ((equivariantOver_pi_iff.mp hpr i).of_rat K |>.restrict s))
theorem zInducing_rcoords :
    ZInducing (fun x (f : rcoords K s) => f.val x) :=
  zInducing_of_adjoin (adjoin_rcoords_eq_coords (K := K))
theorem adjoin_range_rcoordsMap :
    Algebra.adjoin ℂ (range (rcoordsMap K s)) = ⊤ :=
  zInducing_coord_iff.mp zInducing_rcoords
theorem span_range_rcoordsMap :
    Submodule.span ℂ (range (rcoordsMap K s)) = ⊤ := by
  rw [← show (⊤ : Subalgebra ℂ (coords s)).toSubmodule = ⊤ from rfl,
    ← adjoin_range_rcoordsMap (K := K), Algebra.adjoin_eq_span]
  exact congrArg (fun u : Submonoid (coords s) => Submodule.span ℂ (u : Set (coords s)))
    (Submonoid.closure_eq (rcoordsMap K s).range.toSubmonoid).symm
theorem span_rcoords :
    Submodule.span ℂ (rcoords K s : Set (s → ℂ)) = (coords s).toSubmodule := by
  rw [← adjoin_rcoords_eq_coords (K := K), Algebra.adjoin_eq_span]
  exact congrArg (fun u : Submonoid (s → ℂ) => Submodule.span ℂ (u : Set (s → ℂ)))
    (Submonoid.closure_eq (rcoords K s).toSubmonoid).symm
theorem surjective_baseChange_rcoordsMap :
    Function.Surjective (AlgHom.liftEquiv K ℂ _ _ (rcoordsMap K s)) := by
  rw [← AlgHom.range_eq_top]
  apply top_unique
  conv_lhs => rw [← adjoin_range_rcoordsMap (K := K)]
  exact Algebra.adjoin_le (range_subset_iff.mpr fun f =>
    ⟨1 ⊗ₜ f, (AlgHom.liftEquiv_tmul ..).trans (one_smul ..)⟩)
omit [RationalFrame X] in
theorem DefinedOver.injective_baseChange_rcoordsMap (hs : DefinedOver K s) :
    Function.Injective (AlgHom.liftEquiv K ℂ _ _ (rcoordsMap K s)) := by
  apply (injective_iff_map_eq_zero _).mpr
  let b := Module.Free.chooseBasis K ℂ
  intro z hz
  obtain ⟨f,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  rw [Finsupp.sum, map_sum] at hz
  simp_rw [AlgHom.liftEquiv_tmul] at hz
  have he (x : s) : ∑ i ∈ f.support, b i * (f i).val x = 0 := by
    simpa [smul_eq_mul] using congrArg (point x) hz
  apply Finset.sum_eq_zero
  intro i hi
  have hv := hs.eq_zero_of_sum b.linearIndependent (fun j => rationalOn_rcoord (f j)) he i hi
  rw [show f i = 0 from Subtype.ext hv]
  exact TensorProduct.tmul_zero _ _
public def DefinedOver.baseChange (hs : DefinedOver K s) :
    ℂ ⊗[K] rcoords K s ≃ₐ[ℂ] coords s :=
  AlgEquiv.ofBijective _
    ⟨hs.injective_baseChange_rcoordsMap, surjective_baseChange_rcoordsMap⟩
@[simp] theorem DefinedOver.baseChange_tmul (hs : DefinedOver K s)
    (z : ℂ) (f : rcoords K s) :
    hs.baseChange (z ⊗ₜ f) = z • rcoordsMap K s f :=
  AlgHom.liftEquiv_tmul (rcoordsMap K s) z f
@[simp] theorem DefinedOver.baseChange_symm_rcoordsMap (hs : DefinedOver K s)
    (f : rcoords K s) :
    hs.baseChange.symm (rcoordsMap K s f) = 1 ⊗ₜ f :=
  hs.baseChange.injective (by simp)
theorem exists_rcoords_sum (b : Module.Basis ι K ℂ) (f : coords s) :
    ∃ (I : Finset ι) (g : ι → rcoords K s),
      ∑ i ∈ I, b i • rcoordsMap K s (g i) = f := by
  obtain ⟨z,rfl⟩ := surjective_baseChange_rcoordsMap (K := K) f
  obtain ⟨g,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  exact ⟨g.support, g, by simp [Finsupp.sum, AlgHom.liftEquiv_tmul]⟩
theorem Regular.exists_rationalOn_sum (b : Module.Basis ι K ℂ)
    {f : s → ℂ} (hf : Regular f) :
    ∃ (I : Finset ι) (g : ι → s → ℂ), (∀ i, Regular (g i)) ∧ (∀ i, RationalOn K (g i)) ∧
      ∀ x, ∑ i ∈ I, b i * g i x = f x := by
  obtain ⟨I,g,hg⟩ := exists_rcoords_sum b hf.coord
  refine ⟨I, fun i => (g i).val, fun _ => regular_rcoord _, fun _ => rationalOn_rcoord _,
    fun x => ?_⟩
  simpa [smul_eq_mul] using congrArg (point x) hg
theorem Regular.exists_equivariantOver_sum (b : Module.Basis ι K ℂ)
    {f : X → ℂ} (hf : Regular f) :
    ∃ (I : Finset ι) (g : ι → X → ℂ), (∀ i, Regular (g i)) ∧
      (∀ i, EquivariantOver K (g i)) ∧ ∀ x, ∑ i ∈ I, b i * g i x = f x := by
  obtain ⟨I,g,hg,hr,h⟩ := (hf.restrict univ).exists_rationalOn_sum b
  have he : Regular (fun x => (⟨x,trivial⟩ : (univ : Set X))) := regular_id.subtype_mk _
  exact ⟨I, _, fun i => (hg i).comp he, fun i σ hσ x => hr i σ hσ x _ _, fun x => h _⟩
variable {x : X}
omit [RationalFrame X] in
theorem Regular.eq_zero_of_mem_zClosureOver {f : X → ℂ} (hf : Regular f)
    (he : EquivariantOver K f) (h : ∀ y ∈ s, f y = 0) (hx : x ∈ zClosureOver K s) :
    f x = 0 :=
  zClosureOver_minimal h hf.zClosed_eq_zero
    ((definedOver_singleton_iff.mpr isRationalPoint_zero).preimage he) hx
theorem ZClosed.exists_equivariantOver (hs : ZClosed s) (hd : DefinedOver K s) (hx : x ∉ s) :
    ∃ f : X → ℂ, Regular f ∧ EquivariantOver K f ∧ (∀ y ∈ s, f y = 0) ∧ f x ≠ 0 := by
  obtain ⟨f,hf,hfx⟩ := hs.exists_coord hx
  let b := Module.Free.chooseBasis K ℂ
  obtain ⟨I,g,hg,hr,h⟩ := (regular_coord f).exists_equivariantOver_sum b
  have hz := hd.eq_zero_of_sum (I := I) b.linearIndependent (fun i => (hr i).restrict s)
    (fun y => (h _).trans (hf _ y.prop))
  obtain ⟨i,hi,hix⟩ : ∃ i ∈ I, g i x ≠ 0 := by
    by_contra! hc
    exact hfx ((h x).symm.trans (Finset.sum_eq_zero fun i hi => by rw [hc i hi, mul_zero]))
  exact ⟨_,hg i,hr i,fun y hy => congrFun (hz i hi) ⟨y,hy⟩,hix⟩
theorem mem_zClosureOver_iff :
    x ∈ zClosureOver K s ↔
      ∀ f : X → ℂ, Regular f → EquivariantOver K f → (∀ y ∈ s, f y = 0) → f x = 0 := by
  refine ⟨fun hx _ hf he h => hf.eq_zero_of_mem_zClosureOver he h hx, fun h => ?_⟩
  by_contra hc
  obtain ⟨f,hf,he,hz,hn⟩ :=
    zClosed_zClosureOver.exists_equivariantOver definedOver_zClosureOver hc
  exact hn (h f hf he fun _ hy => hz _ (subset_zClosureOver hy))
theorem ZInducing.mem_zClosureOver_iff_polynomial {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) :
    x ∈ zClosureOver K s ↔
      ∀ p : MvPolynomial ι K, (∀ y ∈ s, MvPolynomial.aeval (g y) p = 0) →
        MvPolynomial.aeval (g x) p = 0 := by
  rw [mem_zClosureOver_iff]
  refine ⟨fun h p => h _ (hg.regular.mv_aeval p) (hr.mv_aeval p), fun h f hf he => ?_⟩
  obtain ⟨p,hp⟩ := (hg.regular_equivariantOver_iff hr).mp ⟨hf,he⟩
  rw [← funext hp]
  exact h p
theorem DefinedOver.mem_zClosureOver_iff_rcoords
    (hs : DefinedOver K s) {t : Set s} {y : s} :
    y.val ∈ zClosureOver K (Subtype.val '' t) ↔
      ∀ f : rcoords K s, (∀ z ∈ t, f.val z = 0) → f.val y = 0 := by
  rw [mem_zClosureOver_iff]
  constructor
  · intro h f hf
    obtain ⟨g,hg,he,e⟩ := (regular_rcoord f).exists_extend_equivariantOver hs (rationalOn_rcoord f)
    rw [← e y]
    apply h g hg he
    rintro _ ⟨z,hz,rfl⟩
    rw [e z, hf z hz]
  · intro h f hf he hf0
    exact h ((hf.restrict s).rcoord (he.restrict s)) (fun _ hz => hf0 _ (mem_image_of_mem _ hz))
theorem ZInducing.mem_zClosureOver_iff_polynomial_on {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {t : Set s} {y : s} :
    y.val ∈ zClosureOver K (Subtype.val '' t) ↔
      ∀ p : MvPolynomial ι K, (∀ z ∈ t, MvPolynomial.aeval (g z) p = 0) →
        MvPolynomial.aeval (g y) p = 0 := by
  rw [hs.mem_zClosureOver_iff_rcoords]
  refine ⟨fun h p => h ((hg.regular.mv_aeval p).rcoord (hr.mv_aeval p)), fun h f => ?_⟩
  obtain ⟨p,hp⟩ := (hg.mem_rcoords_iff hr hs).mp f.prop
  rw [← funext hp]
  exact h p
section
variable {A : Type*} [Semiring A] [Algebra K A] [Algebra ℂ A] [IsScalarTower K ℂ A]
public def DefinedOver.lift (hs : DefinedOver K s) (f : rcoords K s →ₐ[K] A) :
    coords s →ₐ[ℂ] A :=
  (AlgHom.liftEquiv K ℂ _ _ f).comp hs.baseChange.symm.toAlgHom
@[simp] theorem DefinedOver.lift_rcoordsMap (hs : DefinedOver K s)
    (f : rcoords K s →ₐ[K] A) (g : rcoords K s) :
    hs.lift f (rcoordsMap K s g) = f g := by
  simp [lift, AlgHom.liftEquiv_tmul]
end
theorem rcoordsMap_algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : coords s →ₐ[ℂ] A} (h : ∀ i, f (rcoordsMap K s i) = g (rcoordsMap K s i)) :
    f = g := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_range_rcoordsMap (K := K))
  rintro _ ⟨i,rfl⟩
  exact h i
theorem rpoint_injective [ZSeparated s] :
    Function.Injective (rpoint K : s → _) :=
  fun _ _ h => (zInducing_rcoords (K := K)).injective (funext (DFunLike.congr_fun h))
theorem DefinedOver.bijective_rpoint [Affine s] (hs : DefinedOver K s) :
    Function.Bijective (rpoint K : s → _) := by
  refine ⟨rpoint_injective, fun f => ?_⟩
  obtain ⟨x,hx⟩ := (Affine.bijective_point _).2 (hs.lift f)
  exact ⟨x, AlgHom.ext fun g =>
    (DFunLike.congr_fun hx (rcoordsMap K s g)).trans (hs.lift_rcoordsMap f g)⟩
theorem exists_extension_complex (R : Type) [CommRing R] [Algebra K R] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra ℂ A)
      (_ : IsScalarTower K ℂ A) (j : R →ₐ[K] A), Function.Injective j :=
  ⟨ℂ ⊗[K] R, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.includeRight_injective (algebraMap K ℂ).injective⟩
theorem DefinedOver.comap_map_rcoordsMap (hs : DefinedOver K s) (I : Ideal (rcoords K s)) :
    Ideal.comap (rcoordsMap K s) (I.map (rcoordsMap K s)) = I := by
  obtain ⟨A,_,_,_,_,j,hj⟩ := exists_extension_complex (K := K) (rcoords K s ⧸ I)
  let f := hs.lift (j.comp (Ideal.Quotient.mkₐ K I))
  have hf (g : rcoords K s) : rcoordsMap K s g ∈ RingHom.ker f ↔ g ∈ I := by
    rw [RingHom.mem_ker, hs.lift_rcoordsMap, AlgHom.comp_apply,
      map_eq_zero_iff j hj]
    exact Ideal.Quotient.eq_zero_iff_mem
  have le : I.map (rcoordsMap K s) ≤ RingHom.ker f :=
    Ideal.map_le_iff_le_comap.mpr fun g hg => (hf g).mpr hg
  exact le_antisymm (fun g hg => (hf g).mp (le hg)) Ideal.le_comap_map
theorem DefinedOver.rcoordsMap_mem_map_iff (hs : DefinedOver K s)
    {I : Ideal (rcoords K s)} {f : rcoords K s} :
    rcoordsMap K s f ∈ I.map (rcoordsMap K s) ↔ f ∈ I := by
  rw [← Ideal.mem_comap, hs.comap_map_rcoordsMap]
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Affine.Topology ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Topology TopologicalSpace
noncomputable local instance (priority := high) _lhinst_d60f_zariski_1 : (X : Type) → [OAI.NumberTheory.Transcendence.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI.NumberTheory.Transcendence.Groups.zariski
variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t u : Set X} {x : X}
public instance : IsReduced (coords X) := by
  constructor
  rintro f ⟨n, hn⟩
  refine Subtype.ext (funext fun x => ?_)
  change point x f = 0
  exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩
public def coordsRestrict (s : Set X) : coords X →ₐ[ℂ] coords s := regular_subtype_val.pull
@[simp] theorem coordsRestrict_apply (f : coords X) (x : s) :
    (coordsRestrict s f).val x = f.val x.val := rfl
theorem coordsRestrict_surjective (s : Set X) : Function.Surjective (coordsRestrict s) :=
  zInducing_subtype_val.surjective_pull
public def vanishingIdeal (s : Set X) : Ideal (coords X) := RingHom.ker (coordsRestrict s)
theorem mem_vanishingIdeal {f : coords X} :
    f ∈ vanishingIdeal s ↔ ∀ x ∈ s, f.val x = 0 :=
  ⟨fun h x hx => congrFun (congrArg Subtype.val (show coordsRestrict s f = 0 from h)) ⟨x, hx⟩,
    fun h => Subtype.ext (funext fun x => h x.val x.prop)⟩
theorem vanishingIdeal_anti (h : s ⊆ t) : vanishingIdeal t ≤ vanishingIdeal s :=
  fun _ hf => mem_vanishingIdeal.mpr fun x hx => mem_vanishingIdeal.mp hf x (h hx)
theorem isRadical_vanishingIdeal (s : Set X) : (vanishingIdeal s).IsRadical :=
  Ideal.isRadical_bot.comap (coordsRestrict s)
theorem vanishingIdeal_singleton (x : X) :
    vanishingIdeal {x} = RingHom.ker (point x) := by
  ext
  simp [mem_vanishingIdeal, RingHom.mem_ker]
@[simp] theorem vanishingIdeal_univ : vanishingIdeal (univ : Set X) = ⊥ :=
  eq_bot_iff.mpr fun _ hf =>
    Subtype.ext (funext fun x => mem_vanishingIdeal.mp hf x (mem_univ _))
@[simp] theorem vanishingIdeal_eq_top_iff : vanishingIdeal s = ⊤ ↔ s = ∅ := by
  rw [Ideal.eq_top_iff_one, mem_vanishingIdeal, eq_empty_iff_forall_notMem]
  simp
@[simp] theorem vanishingIdeal_empty : vanishingIdeal (∅ : Set X) = ⊤ :=
  vanishingIdeal_eq_top_iff.mpr rfl
theorem vanishingIdeal_union :
    vanishingIdeal (s ∪ t) = vanishingIdeal s ⊓ vanishingIdeal t := by
  ext
  simp [or_imp, forall_and, mem_vanishingIdeal]
@[simp] theorem vanishingIdeal_zClosure : vanishingIdeal (zClosure s) = vanishingIdeal s :=
  le_antisymm (vanishingIdeal_anti subset_zClosure) fun f hf =>
    mem_vanishingIdeal.mpr fun _ hx => mem_zClosure_iff.mp hx f (mem_vanishingIdeal.mp hf)
theorem Regular.vanishingIdeal_image {f : X → Y} (hf : Regular f) (s : Set X) :
    vanishingIdeal (f '' s) = (vanishingIdeal s).comap hf.pull := by
  ext
  simp [mem_vanishingIdeal]
theorem Regular.vanishingIdeal_range {f : X → Y} (hf : Regular f) :
    vanishingIdeal (range f) = RingHom.ker hf.pull := by
  rw [← image_univ, hf.vanishingIdeal_image, vanishingIdeal_univ]
  rfl
public def quotientVanishingIdealEquiv (s : Set X) :
    ((coords X) ⧸ vanishingIdeal s) ≃ₐ[ℂ] coords s :=
  Ideal.quotientKerAlgEquivOfSurjective (coordsRestrict_surjective s)
@[simp] theorem quotientVanishingIdealEquiv_mk (s : Set X) (f : coords X) :
    quotientVanishingIdealEquiv s (Ideal.Quotient.mk _ f) = coordsRestrict s f :=
  rfl
public def zeroLocus (I : Ideal (coords X)) : Set X := {x | ∀ f ∈ I, f.val x = 0}
variable {I J : Ideal (coords X)}
theorem mem_zeroLocus : x ∈ zeroLocus I ↔ ∀ f ∈ I, f.val x = 0 := .rfl
theorem mem_zeroLocus_iff : x ∈ zeroLocus I ↔ I ≤ RingHom.ker (point x) := .rfl
theorem zClosed_zeroLocus : ZClosed (zeroLocus I) :=
  zClosed_setOf_forall fun f => zClosed_setOf_forall fun _ => zClosed_coord_eq_zero f
public instance [Affine X] (I : Ideal (coords X)) : Affine (zeroLocus I) :=
  zClosed_zeroLocus.affine
theorem zeroLocus_anti (h : I ≤ J) : zeroLocus J ⊆ zeroLocus I :=
  fun _ hx f hf => hx f (h hf)
theorem le_vanishingIdeal_iff : I ≤ vanishingIdeal s ↔ s ⊆ zeroLocus I :=
  ⟨fun h x hx _ hf => mem_vanishingIdeal.mp (h hf) x hx,
    fun h f hf => mem_vanishingIdeal.mpr fun _ hx => h hx f hf⟩
@[simp] theorem zeroLocus_vanishingIdeal : zeroLocus (vanishingIdeal s) = zClosure s := by
  ext
  simp only [mem_zeroLocus, mem_vanishingIdeal, mem_zClosure_iff]
theorem vanishingIdeal_le_iff : vanishingIdeal s ≤ vanishingIdeal t ↔ t ⊆ zClosure s := by
  rw [le_vanishingIdeal_iff, zeroLocus_vanishingIdeal]
@[simp] theorem zeroLocus_bot : zeroLocus (⊥ : Ideal (coords X)) = univ :=
  eq_univ_of_forall fun _ => mem_zeroLocus_iff.mpr bot_le
@[simp] theorem zeroLocus_top : zeroLocus (⊤ : Ideal (coords X)) = ∅ := by
  rw [← vanishingIdeal_empty, zeroLocus_vanishingIdeal, zClosure_empty]
theorem vanishingIdeal_eq_bot_iff : vanishingIdeal s = ⊥ ↔ zClosure s = univ := by
  rw [eq_bot_iff, ← vanishingIdeal_univ, vanishingIdeal_le_iff, univ_subset_iff]
theorem zeroLocus_sup : zeroLocus (I ⊔ J) = zeroLocus I ∩ zeroLocus J := by
  ext
  simp [mem_zeroLocus_iff]
@[simp] theorem zeroLocus_radical : zeroLocus I.radical = zeroLocus I :=
  Subset.antisymm (zeroLocus_anti Ideal.le_radical)
    (le_vanishingIdeal_iff.mp ((Ideal.radical_mono (le_vanishingIdeal_iff.mpr (Subset.refl _))).trans
      (le_of_eq (isRadical_vanishingIdeal _).radical)))
theorem zeroLocus_span (S : Set (coords X)) :
    zeroLocus (Ideal.span S) = {x | ∀ f ∈ S, f.val x = 0} :=
  Set.ext fun _ => mem_zeroLocus_iff.trans Ideal.span_le
theorem Regular.zeroLocus_map {f : Y → X} (hf : Regular f) (I : Ideal (coords X)) :
    zeroLocus (I.map hf.pull) = f ⁻¹' zeroLocus I :=
  Set.ext fun _ => mem_zeroLocus_iff.trans Ideal.map_le_iff_le_comap
theorem ZClosed.vanishingIdeal_lt (hs : ZClosed s) (h : s ⊂ t) :
    vanishingIdeal t < vanishingIdeal s :=
  lt_of_le_not_ge (vanishingIdeal_anti h.1) (by
    rw [vanishingIdeal_le_iff, hs.zClosure_eq]
    exact h.2)
public instance [ZFiniteType X] : NoetherianSpace X :=
  ((noetherianSpace_TFAE X).out 0 1).mpr <|
    StrictAnti.wellFoundedLT (f := fun s : Closeds X => vanishingIdeal (s : Set X))
      (fun s _ h => ZClosed.vanishingIdeal_lt s.isClosed h)
section
variable [ZFiniteType X]
theorem isCompact_zariski (s : Set X) : IsCompact s :=
  noetherianSpace_iff_isCompact.mp inferInstance s
theorem ZClosed.induction {P : Set X → Prop} (hs : ZClosed s)
    (step : ∀ s, ZClosed s → (∀ t, ZClosed t → t ⊂ s → P t) → P s) :
    P s := by
  let S : Closeds X := ⟨s, hs⟩
  exact wellFounded_lt.induction (C := fun s : Closeds X => P s) S fun t ih =>
    step t t.isClosed (fun u hu => ih ⟨u, hu⟩)
theorem exists_minimal_zClosed {ι : Sort*} [Nonempty ι] {f : ι → Set X}
    (hf : ∀ i, ZClosed (f i)) :
    ∃ i, ∀ j, f j ⊆ f i → f i ⊆ f j := by
  let g (i : ι) : Closeds X := ⟨f i, hf i⟩
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := wellFounded_lt.has_min (range g) (range_nonempty g)
  exact ⟨i, fun j hj => of_not_not fun hj' => h (g j) (mem_range_self j) ⟨hj, hj'⟩⟩
theorem exists_least_zClosed {ι : Sort*} [Nonempty ι] {f : ι → Set X}
    (hf : ∀ i, ZClosed (f i)) (h : Directed (· ⊇ ·) f) :
    ∃ i, ∀ j, f i ⊆ f j := by
  obtain ⟨i, hi⟩ := exists_minimal_zClosed hf
  refine ⟨i, fun j => ?_⟩
  obtain ⟨k, hk, hk'⟩ := h i j
  exact (hi k hk).trans hk'
theorem exists_finite_iInter_zClosed {ι : Type*} {f : ι → Set X}
    (hf : ∀ i, ZClosed (f i)) :
    ∃ t : Finset ι, (⋂ i ∈ t, f i) = ⋂ i, f i := by
  obtain ⟨t, ht⟩ := (isCompact_zariski (⋂ i, f i)ᶜ).elim_finite_subfamily_closed f hf
    (Set.disjoint_iff_inter_eq_empty.mp disjoint_compl_left)
  refine ⟨t, Subset.antisymm ?_ (subset_iInter₂ fun i _ => iInter_subset f i)⟩
  intro x hx
  by_contra hx'
  exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr ht) hx' hx
theorem ZClosed.finite_equations (hs : ZClosed s) :
    ∃ t : Finset (coords X), s = {x | ∀ f ∈ t, f.val x = 0} := by
  obtain ⟨t, ht⟩ := Ideal.fg_of_isNoetherianRing (vanishingIdeal s)
  change Ideal.span (t : Set (coords X)) = vanishingIdeal s at ht
  refine ⟨t, (hs.zClosure_eq).symm.trans ?_⟩
  rw [← zeroLocus_vanishingIdeal, ← ht, zeroLocus_span]
  rfl
end
theorem ZConnected.isConnected (h : ZConnected s) : IsConnected s := h
theorem ZConnected.nonempty (h : ZConnected s) : s.Nonempty := h.isConnected.nonempty
theorem ZConnected.image (h : ZConnected s) {f : X → Y} (hf : Regular f) :
    ZConnected (f '' s) :=
  h.isConnected.image f hf.continuous.continuousOn
theorem ZConnected.zClosure (h : ZConnected s) : ZConnected (zClosure s) :=
  h.isConnected.closure
theorem ZInducing.zConnected_image {f : X → Y} (hf : ZInducing f) :
    ZConnected (f '' s) ↔ ZConnected s :=
  ⟨fun h => ⟨image_nonempty.mp h.nonempty,
      hf.isInducing.isPreconnected_image.mp h.isConnected.isPreconnected⟩,
    fun h => h.image hf.regular⟩
theorem ZConnected.prod {t : Set Y} (hs : ZConnected s) (ht : ZConnected t) :
    ZConnected (s ×ˢ t) := by
  refine ⟨hs.nonempty.prod ht.nonempty, isPreconnected_of_forall_pair ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
  refine ⟨(fun a => (a, y)) '' s ∪ (fun b => (x', b)) '' t, ?_,
    Or.inl ⟨_, hx, rfl⟩, Or.inr ⟨_, hy', rfl⟩, ?_⟩
  · exact union_subset (image_subset_iff.mpr fun _ ha => ⟨ha, hy⟩)
      (image_subset_iff.mpr fun _ hb => ⟨hx', hb⟩)
  · refine IsPreconnected.union (x', y) ⟨_, hx', rfl⟩ ⟨_, hy, rfl⟩ ?_ ?_
    · exact (hs.image (regular_id'.prodMk regular_const)).isConnected.isPreconnected
    · exact (ht.image (regular_const.prodMk regular_id')).isConnected.isPreconnected
theorem ZIrreducible.isIrreducible (h : ZIrreducible s) : IsIrreducible s := h
theorem ZIrreducible.nonempty (h : ZIrreducible s) : s.Nonempty := h.isIrreducible.nonempty
theorem ZIrreducible.zConnected (h : ZIrreducible s) : ZConnected s :=
  h.isIrreducible.isConnected
theorem ZIrreducible.image (h : ZIrreducible s) {f : X → Y} (hf : Regular f) :
    ZIrreducible (f '' s) :=
  h.isIrreducible.image f hf.continuous.continuousOn
@[simp] theorem zIrreducible_zClosure_iff :
    ZIrreducible (zClosure s) ↔ ZIrreducible s :=
  isIrreducible_iff_closure
theorem ZIrreducible.zClosure (h : ZIrreducible s) : ZIrreducible (zClosure s) :=
  zIrreducible_zClosure_iff.mpr h
@[simp] theorem zIrreducible_singleton : ZIrreducible ({x} : Set X) :=
  isIrreducible_singleton
theorem ZIrreducible.nonempty_inter (hs : ZIrreducible s) (ht : ZOpen t) (hu : ZOpen u)
    (h : (s ∩ t).Nonempty) (h' : (s ∩ u).Nonempty) :
    (s ∩ (t ∩ u)).Nonempty :=
  hs.isIrreducible.isPreirreducible t u ht hu h h'
theorem ZIrreducible.zClosure_inter (hs : ZIrreducible s) (ht : ZOpen t)
    (h : (s ∩ t).Nonempty) :
    Groups.zClosure (s ∩ t) = Groups.zClosure s :=
  Subset.antisymm (zClosure_mono inter_subset_left)
    (zClosure_minimal
      (subset_closure_inter_of_isPreirreducible_of_isOpen
        hs.isIrreducible.isPreirreducible ht h) zClosed_zClosure)
theorem ZIrreducible.inter (hs : ZIrreducible s) (ht : ZOpen t)
    (h : (s ∩ t).Nonempty) : ZIrreducible (s ∩ t) := by
  rwa [← zIrreducible_zClosure_iff, hs.zClosure_inter ht h, zIrreducible_zClosure_iff]
theorem zIrreducible_iff_union :
    ZIrreducible s ↔ s.Nonempty ∧
      ∀ t u : Set X, ZClosed t → ZClosed u → s ⊆ t ∪ u → s ⊆ t ∨ s ⊆ u :=
  and_congr_right' isPreirreducible_iff_isClosed_union_isClosed
theorem ZIrreducible.subset_union (hs : ZIrreducible s) (ht : ZClosed t) (hu : ZClosed u)
    (h : s ⊆ t ∪ u) : s ⊆ t ∨ s ⊆ u :=
  (zIrreducible_iff_union.mp hs).2 t u ht hu h
theorem ZIrreducible.subset_sUnion (hs : ZIrreducible s) {S : Set (Set X)} (hf : S.Finite)
    (hS : ∀ t ∈ S, ZClosed t) (h : s ⊆ ⋃₀ S) : ∃ t ∈ S, s ⊆ t := by
  simpa using isIrreducible_iff_sUnion_isClosed.mp hs hf.toFinset
    (fun t ht => hS t (by simpa using ht)) (by simpa using h)
theorem ZIrreducible.subset_iUnion (hs : ZIrreducible s)
    {ι : Type*} [Finite ι] {S : ι → Set X} (hS : ∀ i, ZClosed (S i))
    (h : s ⊆ ⋃ i, S i) : ∃ i, s ⊆ S i := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hs.subset_sUnion (finite_range S)
    (by rintro _ ⟨i, rfl⟩; exact hS i) h
  exact ⟨i, hi⟩
theorem ZInducing.zIrreducible_image {f : X → Y} (hf : ZInducing f) :
    ZIrreducible (f '' s) ↔ ZIrreducible s := by
  refine ⟨fun hs => zIrreducible_iff_union.mpr ⟨image_nonempty.mp hs.nonempty, ?_⟩,
    fun hs => hs.image hf.regular⟩
  intro t u ht hu h
  obtain ⟨t, ht', rfl⟩ := hf.zClosed_iff.mp ht
  obtain ⟨u, hu', rfl⟩ := hf.zClosed_iff.mp hu
  exact (hs.subset_union ht' hu' (image_subset_iff.mpr h)).imp
    image_subset_iff.mp image_subset_iff.mp
theorem zIrreducible_univ_subtype_iff :
    ZIrreducible (univ : Set s) ↔ ZIrreducible s := by
  rw [← zInducing_subtype_val.zIrreducible_image, image_univ, Subtype.range_val]
theorem ZIrreducible.prod {t : Set Y} (hs : ZIrreducible s) (ht : ZIrreducible t) :
    ZIrreducible (s ×ˢ t) := by
  refine ⟨hs.nonempty.prod ht.nonempty, ?_⟩
  rintro u v (hu : ZOpen u) (hv : ZOpen v)
    ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, h'⟩
  obtain ⟨a, ha, hay, hay'⟩ := hs.nonempty_inter
    (hu.preimage (regular_id'.prodMk (regular_const (y := y))))
    (hv.preimage (regular_id'.prodMk (regular_const (y := y'))))
    ⟨x, hx, h⟩ ⟨x', hx', h'⟩
  obtain ⟨b, hb, hab, hab'⟩ := ht.nonempty_inter
    (hu.preimage ((regular_const (y := a)).prodMk regular_id'))
    (hv.preimage ((regular_const (y := a)).prodMk regular_id'))
    ⟨y, hy, hay⟩ ⟨y', hy', hay'⟩
  exact ⟨(a, b), ⟨ha, hb⟩, hab, hab'⟩
theorem ZIrreducible.image_twist [HasSigma X] [RationalFrame X]
    (hs : ZIrreducible s) (σ : GalC) : ZIrreducible (twist σ '' s) :=
  hs.isIrreducible.image _ (zariski_continuous_twist σ).continuousOn
theorem zIrreducible_iff_isPrime :
    ZIrreducible s ↔ (vanishingIdeal s).IsPrime := by
  constructor
  · intro hs
    refine ⟨mt vanishingIdeal_eq_top_iff.mp hs.nonempty.ne_empty, ?_⟩
    intro f g h
    rw [mem_vanishingIdeal, mem_vanishingIdeal]
    rcases hs.subset_union (zClosed_coord_eq_zero f) (zClosed_coord_eq_zero g)
      (fun x hx => mul_eq_zero.mp (mem_vanishingIdeal.mp h x hx)) with hf|hg
    · exact .inl fun _ hx => hf hx
    · exact .inr fun _ hx => hg hx
  · intro hs
    refine ⟨nonempty_iff_ne_empty.mpr (mt vanishingIdeal_eq_top_iff.mpr hs.ne_top), ?_⟩
    rintro u v (hu : ZOpen u) (hv : ZOpen v) ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    obtain ⟨f, hfx, hf⟩ := hu.exists_coord hx'
    obtain ⟨g, hgy, hg⟩ := hv.exists_coord hy'
    have hfg : f * g ∉ vanishingIdeal s := fun h =>
      (hs.mem_or_mem h).elim (fun h => hfx (mem_vanishingIdeal.mp h _ hx))
        (fun h => hgy (mem_vanishingIdeal.mp h _ hy))
    rw [mem_vanishingIdeal] at hfg
    push Not at hfg
    obtain ⟨z, hz, he⟩ := hfg
    obtain ⟨hfz, hgz⟩ := mul_ne_zero_iff.mp (show f.val z * g.val z ≠ 0 from he)
    exact ⟨z, hz, hf hfz, hg hgz⟩
theorem zIrreducible_iff_isDomain :
    ZIrreducible s ↔ IsDomain (coords s) := by
  rw [zIrreducible_iff_isPrime, ← Ideal.Quotient.isDomain_iff_prime]
  exact (quotientVanishingIdealEquiv s).toMulEquiv.isDomain_iff
theorem ZIrreducible.isDomain (hs : ZIrreducible s) : IsDomain (coords s) :=
  zIrreducible_iff_isDomain.mp hs
public def coordsUnivEquiv (X : Type) [Preaffine X] :
    coords X ≃ₐ[ℂ] coords (univ : Set X) :=
  zInducing_subtype_val.coordsEquiv (by simp)
theorem zIrreducible_univ_iff_isDomain :
    ZIrreducible (univ : Set X) ↔ IsDomain (coords X) :=
  zIrreducible_iff_isDomain.trans (coordsUnivEquiv X).toMulEquiv.isDomain_iff.symm
theorem zIrreducible_univ_complex : ZIrreducible (univ : Set ℂ) :=
  zIrreducible_univ_iff_isDomain.mpr
    (polyEquivCoords.toMulEquiv.isDomain_iff.mp inferInstance)
theorem zIrreducible_univ_pi_complex {ι : Type} : ZIrreducible (univ : Set (ι → ℂ)) :=
  zIrreducible_univ_iff_isDomain.mpr
    ((mvPolyEquivCoords ι).toMulEquiv.isDomain_iff.mp inferInstance)
theorem Regular.zIrreducible_of_dense_image {f : X → Y} (hf : Regular f)
    (hs : ZIrreducible s) {t : Set Y} (h : MapsTo f s t) (hd : t ⊆ zClosure (f '' s)) :
    ZIrreducible t := by
  have e : zClosure t = zClosure (f '' s) :=
    Subset.antisymm (zClosure_minimal hd zClosed_zClosure) (zClosure_mono h.image_subset)
  rw [← zIrreducible_zClosure_iff, e, zIrreducible_zClosure_iff]
  exact hs.image hf
theorem zIrreducible_univ_matrix {m n : Type} :
    ZIrreducible (univ : Set (Matrix m n ℂ)) := by
  let f (x : m × n → ℂ) : Matrix m n ℂ := Matrix.of fun i j => x (i, j)
  have hs : Function.Surjective f := fun y => ⟨fun ij => y ij.1 ij.2, rfl⟩
  have hr : Regular f := regular_matrix (fun i j => regular_apply (i, j))
  rw [← hs.range_eq, ← image_univ]
  exact zIrreducible_univ_pi_complex.image hr
public structure ZIsComponent (t s : Set X) : Prop where
  irreducible : ZIrreducible t
  subset : t ⊆ s
  maximal : ∀ ⦃u⦄, ZIrreducible u → u ⊆ s → t ⊆ u → u ⊆ t
theorem ZIsComponent.eq (ht : ZIsComponent t s) (hu : ZIrreducible u)
    (hu' : u ⊆ s) (h : t ⊆ u) : t = u :=
  h.antisymm (ht.maximal hu hu' h)
public def zComponents (s : Set X) : Set (Set X) := {t | ZIsComponent t s}
theorem mem_zComponents : t ∈ zComponents s ↔ ZIsComponent t s := .rfl
theorem ZIsComponent.zClosed (h : ZIsComponent t s) (hs : ZClosed s) : ZClosed t := by
  rw [h.eq h.irreducible.zClosure (zClosure_minimal h.subset hs) subset_zClosure]
  exact zClosed_zClosure
theorem zComponents_univ :
    zComponents (univ : Set X) = irreducibleComponents X :=
  Set.ext fun _ => mem_zComponents.trans
    ⟨fun h => ⟨h.irreducible, fun _ hu => h.maximal hu (subset_univ _)⟩,
      fun h => ⟨h.1, subset_univ _, fun _ hu _ => h.2 hu⟩⟩
theorem zIsComponent_image_val {u : Set s}
    (hu : u ∈ irreducibleComponents s) :
    ZIsComponent (Subtype.val '' u) s := by
  refine ⟨ZIrreducible.image hu.1 regular_subtype_val,
    image_subset_iff.mpr (fun x _ => x.prop), ?_⟩
  intro t ht hts h
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using hts)
  have hi := zInducing_subtype_val.zIrreducible_image.mp (e.symm ▸ ht)
  exact (subset_of_eq e.symm).trans (image_mono (hu.2 hi (image_subset_iff.mp h)))
theorem ZIsComponent.preimage_val (ht : ZIsComponent t s) :
    Subtype.val ⁻¹' t ∈ irreducibleComponents s := by
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using ht.subset)
  refine ⟨zInducing_subtype_val.zIrreducible_image.mp (by rw [e]; exact ht.irreducible), ?_⟩
  intro u hu h
  exact image_subset_iff.mp (ht.maximal (ZIrreducible.image hu regular_subtype_val)
    (image_subset_iff.mpr fun x _ => x.prop)
    ((subset_of_eq e.symm).trans (image_mono h)))
theorem ZIrreducible.exists_component (ht : ZIrreducible t) (h : t ⊆ s) :
    ∃ u, ZIsComponent u s ∧ t ⊆ u := by
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using h)
  obtain ⟨u, hu, hu'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    ((Subtype.val : s → X) ⁻¹' t)
    (zInducing_subtype_val.zIrreducible_image.mp (by rw [e]; exact ht))
  exact ⟨_, zIsComponent_image_val hu, (subset_of_eq e.symm).trans (image_mono hu')⟩
theorem sUnion_zComponents : ⋃₀ zComponents s = s := by
  refine Subset.antisymm (sUnion_subset fun _ hu => (mem_zComponents.mp hu).subset) ?_
  intro x hx
  obtain ⟨u, hu, hu'⟩ := zIrreducible_singleton.exists_component (singleton_subset_iff.mpr hx)
  exact ⟨u, hu, hu' (mem_singleton _)⟩
theorem zComponents_eq_image :
    zComponents s = (fun u => Subtype.val '' u) '' irreducibleComponents s := by
  ext t
  rw [mem_zComponents]
  refine ⟨fun ht => ⟨_, ht.preimage_val,
    image_preimage_eq_of_subset (by simpa using ht.subset)⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩
  exact zIsComponent_image_val hu
theorem finite_zComponents [ZFiniteType X] : (zComponents s).Finite := by
  rw [zComponents_eq_image]
  exact NoetherianSpace.finite_irreducibleComponents.image _
theorem ZIsComponent.exists_open [ZFiniteType X] (ht : ZIsComponent t s) :
    ∃ u, ZOpen u ∧ (s ∩ u).Nonempty ∧ s ∩ u ⊆ t := by
  obtain ⟨v, hv, hv', hv''⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ ht.preimage_val
  obtain ⟨u, hu, rfl⟩ := zInducing_subtype_val.zOpen_iff.mp hv
  obtain ⟨x, hx⟩ := hv'
  exact ⟨u, hu, ⟨x.val, x.prop, hx⟩, fun y hy => @hv'' ⟨y, hy.1⟩ hy.2⟩
theorem ZClosed.finite_decomposition [ZFiniteType X] (hs : ZClosed s) :
    ∃ S : Set (Set X), S.Finite ∧
      (∀ t ∈ S, ZClosed t) ∧ (∀ t ∈ S, ZIrreducible t) ∧ s = ⋃₀ S :=
  NoetherianSpace.exists_finite_set_isClosed_irreducible hs
theorem ZIsComponent.image_twist [HasSigma X] [RationalFrame X]
    (ht : ZIsComponent t s) (σ : GalC) :
    ZIsComponent (twist σ '' t) (twist σ '' s) := by
  refine ⟨ht.irreducible.image_twist σ, image_mono ht.subset, ?_⟩
  intro u hu hus h x hx
  have h' : twist σ.symm '' u ⊆ t := by
    apply ht.maximal (hu.image_twist _)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨_, hz, rfl⟩ := hus hy
      rwa [twist_symm_twist]
    · exact fun _ hy => ⟨_, h (mem_image_of_mem _ hy), twist_symm_twist σ _⟩
  exact ⟨_, h' (mem_image_of_mem _ hx), twist_twist_symm σ _⟩
theorem ZConstructible.isConstructible (hs : ZConstructible s) : IsConstructible s := hs
@[simp] theorem zConstructible_univ : ZConstructible (univ : Set X) := IsConstructible.univ
@[simp] theorem zConstructible_empty : ZConstructible (∅ : Set X) := IsConstructible.empty
theorem ZConstructible.compl (hs : ZConstructible s) : ZConstructible sᶜ :=
  isConstructible_compl.mpr hs
theorem ZConstructible.union (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s ∪ t) :=
  hs.isConstructible.union ht
theorem ZConstructible.inter (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s ∩ t) :=
  hs.isConstructible.inter ht
theorem ZConstructible.sdiff (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s \ t) :=
  hs.isConstructible.sdiff ht
theorem zConstructible_iUnion {ι : Sort*} [Finite ι] {f : ι → Set X}
    (hf : ∀ i, ZConstructible (f i)) : ZConstructible (⋃ i, f i) :=
  IsConstructible.iUnion hf
theorem zConstructible_iInter {ι : Sort*} [Finite ι] {f : ι → Set X}
    (hf : ∀ i, ZConstructible (f i)) : ZConstructible (⋂ i, f i) :=
  IsConstructible.iInter hf
theorem ZConstructible.induction {P : Set X → Prop} (hs : ZConstructible s)
    (op : ∀ s, ZOpen s → P s)
    (union : ∀ s t, P s → P t → P (s ∪ t))
    (compl : ∀ s, P s → P sᶜ) :
    P s :=
  IsConstructible.empty_union_induction (p := fun s _ => P s)
    (fun s h _ => op s h) (fun s _ t _ => union s t) (fun s _ => compl s) hs
theorem ZConstructible.dense_compl_frontier (hs : ZConstructible s) :
    Dense (frontier s)ᶜ := by
  refine hs.induction (P := fun s => Dense (frontier s)ᶜ) ?_ ?_ ?_
  · intro u hu
    rw [hu.isOpen.frontier_eq]
    intro x
    by_cases hx : x ∈ closure u
    · refine closure_mono ?_ hx
      exact fun _ hy h => h.2 hy
    · exact subset_closure (fun h => hx h.1)
  · intro u v hu hv
    refine (hu.inter_of_isOpen_left hv isClosed_frontier.isOpen_compl).mono ?_
    exact fun _ hx h => (frontier_union_subset u v h).elim (fun h => hx.1 h.1) (fun h => hx.2 h.2)
  · intro u hu
    rwa [frontier_compl]
theorem ZConstructible.exists_dense_open (hs : ZConstructible s) (hd : zClosure s = univ) :
    ∃ t, ZOpen t ∧ zClosure t = univ ∧ t ⊆ s := by
  refine ⟨_, isOpen_interior, ?_, interior_subset⟩
  rw [← closure_sdiff_frontier, show closure s = univ from hd, sdiff_eq, univ_inter]
  exact hs.dense_compl_frontier.closure_eq
variable [ZFiniteType X]
theorem ZOpen.zConstructible (hs : ZOpen s) : ZConstructible s :=
  IsRetrocompact.isConstructible hs (fun _ _ _ => isCompact_zariski _)
theorem ZClosed.zConstructible (hs : ZClosed s) : ZConstructible s :=
  isConstructible_compl.mp hs.compl.zConstructible
theorem ZConstructible.preimage {u : Set Y} (hu : ZConstructible u)
    {f : X → Y} (hf : Regular f) : ZConstructible (f ⁻¹' u) :=
  IsConstructible.preimage hf.continuous (fun _ _ _ _ _ _ => isCompact_zariski _) hu
theorem ZInducing.zConstructible_iff [ZFiniteType Y] {f : X → Y} (hf : ZInducing f) :
    ZConstructible s ↔ ∃ t, ZConstructible t ∧ f ⁻¹' t = s := by
  constructor
  · intro hs
    refine hs.induction (P := fun s => ∃ t, ZConstructible t ∧ f ⁻¹' t = s) ?_ ?_ ?_
    · intro u hu
      obtain ⟨_, h, rfl⟩ := hf.zOpen_iff.mp hu
      exact ⟨_, h.zConstructible, rfl⟩
    · rintro _ _ ⟨_, hu, rfl⟩ ⟨_, hv, rfl⟩
      exact ⟨_, hu.union hv, rfl⟩
    · rintro _ ⟨_, hu, rfl⟩
      exact ⟨_, hu.compl, rfl⟩
  · rintro ⟨_, ht, rfl⟩
    exact ht.preimage hf.regular
theorem ZInducing.zConstructible_image [ZFiniteType Y] {f : X → Y} (hf : ZInducing f)
    (hr : ZConstructible (range f)) (hs : ZConstructible s) : ZConstructible (f '' s) := by
  obtain ⟨_, ht, rfl⟩ := hf.zConstructible_iff.mp hs
  rw [image_preimage_eq_inter_range]
  exact ht.inter hr
theorem ZConstructible.image_val (hs : ZConstructible s)
    {t : Set s} (ht : ZConstructible t) :
    ZConstructible (Subtype.val '' t) :=
  zInducing_subtype_val.zConstructible_image (by simpa using hs) ht
theorem ZConstructible.exists_relative_dense_open (hs : ZConstructible s)
    (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ∃ u, ZOpen u ∧ t ∩ u ⊆ s ∧ t ⊆ zClosure (t ∩ u) := by
  have hd' : zClosure ((Subtype.val : t → X) ⁻¹' s) = univ := by
    rw [zClosure_subtype_preimage h]
    exact eq_univ_of_forall fun x => hd x.prop
  obtain ⟨_, ho, hd, h⟩ := (hs.preimage regular_subtype_val).exists_dense_open hd'
  obtain ⟨u, hu, rfl⟩ := zInducing_subtype_val.zOpen_iff.mp ho
  refine ⟨u, hu, fun x hx => @h ⟨x, hx.1⟩ hx.2, ?_⟩
  simpa [image_preimage_eq_inter_range, inter_comm u] using zClosure_eq_univ_subtype_iff.mp hd
theorem ZConstructible.induction_piece {P : Set X → Prop} (hs : ZConstructible s)
    (piece : ∀ s, ZClosed s → ∀ f : coords X, P (s ∩ {x | f.val x ≠ 0}))
    (union : ∀ s t, P s → P t → P (s ∪ t)) : P s := by
  have : QuasiSeparatedSpace X := ⟨fun _ _ _ _ _ _ => isCompact_zariski _⟩
  let b (f : coords X) := {x | f.val x ≠ 0}
  refine IsConstructible.induction_of_isTopologicalBasis (P := fun s _ => P s)
    b isTopologicalBasis_zariski (fun _ => isCompact_zariski _) ?_
    (fun s _ t _ => union s t) s hs
  intro i t _
  rw [sdiff_eq, inter_comm]
  exact piece _ (zOpen_iUnion fun j => zOpen_iUnion fun _ => zOpen_coord_ne_zero j).compl i
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Gen ===
section
section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
lemma twist_glSum (σ : GalC) (x : GL n ℂ) (y : GL m ℂ) :
    twist σ (glSum (x, y)) = glSum (twist σ x, twist σ y) :=
  map_glSum σ.toRingHom x y
lemma twist_glTens (σ : GalC) (x : GL n ℂ) (y : GL m ℂ) :
    twist σ (glTens (x, y)) = glTens (twist σ x, twist σ y) :=
  map_glTens σ.toRingHom x y
lemma twist_glDual (σ : GalC) (x : GL n ℂ) :
    twist σ (glDual x) = glDual (twist σ x) :=
  map_glDual σ.toRingHom x
lemma twist_glReindex (σ : GalC) (e : n ≃ m) (x : GL n ℂ) :
    twist σ (glReindex e x) = glReindex e (twist σ x) :=
  map_glReindex σ.toRingHom e x
lemma TensorExpr.twist_eval (σ : GalC) (e : TensorExpr) (x : GL n ℂ) :
    twist σ (e.eval x) = e.eval (twist σ x) :=
  e.map_eval σ.toRingHom x
namespace RSys
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable (X : RSys K I n) (Y : RSys K I m)
@[simp]
lemma trivialSys_jump (σ) :
    (trivialSys K I n).jump σ = 1 := by
  simp [jump]
@[simp]
lemma unit_jump (σ) :
    (unit K I).jump σ = 1 := by
  simp [jump]
@[simp]
lemma sum_jump (σ) :
    (X.sum Y).jump σ = glSum (X.jump σ, Y.jump σ) := by
  unfold jump
  rw [sum_P, twist_glSum, ← map_inv, ← map_mul]
  rfl
@[simp]
lemma tens_jump (σ) :
    (X.tens Y).jump σ = glTens (X.jump σ, Y.jump σ) := by
  unfold jump
  rw [tens_P, twist_glTens, ← map_inv, ← map_mul]
  rfl
@[simp]
lemma dual_jump (σ) :
    X.dual.jump σ = glDual (X.jump σ) := by
  unfold jump
  rw [dual_P, twist_glDual, ← map_inv, ← map_mul]
@[simp]
lemma eval_jump (e : TensorExpr) (σ) :
    (X.eval e).jump σ = e.eval (X.jump σ) := by
  unfold jump
  rw [eval_P, TensorExpr.twist_eval, ← map_inv, ← map_mul]
@[simp]
lemma reindex_jump (e : n ≃ m) (σ) :
    (X.reindex e).jump σ = glReindex e (X.jump σ) := by
  unfold jump
  rw [reindex_P, twist_glReindex, ← map_inv, ← map_mul]
@[simp]
lemma trivialSys_gen (i) :
    (trivialSys K I n).gen i = 1 := by
  cases i
  · rfl
  · exact trivialSys_jump ..
@[simp]
lemma unit_gen (i) :
    (unit K I).gen i = 1 := by
  cases i
  · rfl
  · exact unit_jump ..
@[simp]
lemma sum_gen (i) :
    (X.sum Y).gen i = glSum (X.gen i, Y.gen i) := by
  cases i
  · rfl
  · exact sum_jump ..
@[simp]
lemma tens_gen (i) :
    (X.tens Y).gen i = glTens (X.gen i, Y.gen i) := by
  cases i
  · rfl
  · exact tens_jump ..
@[simp]
lemma dual_gen (i) :
    X.dual.gen i = glDual (X.gen i) := by
  cases i
  · rfl
  · exact dual_jump ..
@[simp]
lemma eval_gen (e : TensorExpr) (i) :
    (X.eval e).gen i = e.eval (X.gen i) := by
  cases i
  · rfl
  · exact eval_jump ..
@[simp]
lemma reindex_gen (e : n ≃ m) (i) :
    (X.reindex e).gen i = glReindex e (X.gen i) := by
  cases i
  · rfl
  · exact reindex_jump ..
@[simp]
lemma jump_refl : X.jump (.refl _) = 1 := by simp [jump]
lemma jump_trans (σ τ : GalC) :
    X.jump (σ.trans τ) = X.jump τ * twist τ (X.jump σ) := by
  simp only [jump, twist_trans, twist_mul, twist_inv, mul_assoc, mul_inv_cancel_left]
lemma jump_symm (σ : GalC) :
    X.jump σ.symm = twist σ.symm (X.jump σ)⁻¹ := by
  simp [jump]
@[simp]
lemma jump_one : X.jump 1 = 1 := X.jump_refl
lemma jump_mul (σ τ : GalC) :
    X.jump (σ * τ) = X.jump σ * twist σ (X.jump τ) :=
  X.jump_trans τ σ
lemma jump_inv (σ : GalC) :
    X.jump σ⁻¹ = twist σ⁻¹ (X.jump σ)⁻¹ :=
  X.jump_symm σ
lemma P_mul_jump (σ : GalC) :
    X.P * X.jump σ = twist σ X.P := by
  rw [jump, mul_inv_cancel_left]
lemma changeFrames_jump {b d : GL n ℂ} (hb : IsRationalPoint ℚ b)
    (hd : IsRationalPoint K d) {σ : GalC} (hσ : Fixes σ K) :
    (X.changeFrames b d).jump σ = b * X.jump σ * b⁻¹ := by
  simp only [jump, changeFrames_P, twist_mul, twist_inv, hd _ hσ, hb _ (.rat _),
    _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
lemma changeFrames_gen {b d : GL n ℂ} (hb : IsRationalPoint ℚ b)
    (hd : IsRationalPoint K d) (i : Gen K I) :
    (X.changeFrames b d).gen i = b * X.gen i * b⁻¹ := by
  cases i with
  | inl _ => rfl
  | inr σ => exact X.changeFrames_jump hb hd σ.property
public def Gen.res (hKL : K ≤ L) (r : J → I) : Gen L J → Gen K I :=
  Sum.map r (fun σ => ⟨σ, σ.property.weaken hKL⟩)
@[simp]
lemma Gen.res_inl (hKL : K ≤ L) (r : J → I) (j : J) :
    Gen.res hKL r (.inl j) = .inl (r j) := rfl
@[simp]
lemma Gen.res_inr (hKL : K ≤ L) (r : J → I) (σ : {σ : GalC // Fixes σ L}) :
    Gen.res hKL r (.inr σ) = .inr ⟨σ, σ.property.weaken hKL⟩ := rfl
lemma restrict_gen (hKL : K ≤ L) (r : J → I) (i : Gen L J) :
    (X.restrict L r).gen i = X.gen (Gen.res hKL r i) := by
  cases i <;> rfl
public structure Reads (r : Gen K I → J) (U : RSys L J n) (X : RSys K I n) : Prop where
  read (i) : U.T (r i) = X.gen i
variable {X Y} {r : Gen K I → J} {U : RSys L J n} {V : RSys L J m}
namespace Reads
lemma inl (h : Reads r U X) (i) :
    U.T (r (.inl i)) = X.T i :=
  h.read (.inl i)
lemma inr (h : Reads r U X) (σ : GalC) (hσ : Fixes σ K) :
    U.T (r (.inr ⟨σ, hσ⟩)) = X.jump σ :=
  h.read (.inr ⟨σ, hσ⟩)
lemma group_le (h : Reads r U X) : X.group ≤ U.group :=
  X.group_minimal U.zClosed_group U.definedOver_group fun i =>
    h.read i ▸ U.T_mem_group (r i)
lemma trivialSys :
    Reads r (trivialSys L J n) (trivialSys K I n) where
  read i := by rw [trivialSys_T, trivialSys_gen]
lemma unit :
    Reads r (unit L J) (unit K I) where
  read i := by rw [unit_T, unit_gen]
lemma sum (h : Reads r U X) (h' : Reads r V Y) :
    Reads r (U.sum V) (X.sum Y) where
  read i := by rw [sum_T, sum_gen, h.read, h'.read]
lemma tens (h : Reads r U X) (h' : Reads r V Y) :
    Reads r (U.tens V) (X.tens Y) where
  read i := by rw [tens_T, tens_gen, h.read, h'.read]
lemma dual (h : Reads r U X) :
    Reads r U.dual X.dual where
  read i := by rw [dual_T, dual_gen, h.read]
lemma eval (h : Reads r U X) (e : TensorExpr) :
    Reads r (U.eval e) (X.eval e) where
  read i := by rw [eval_T, eval_gen, h.read]
lemma reindex (h : Reads r U X) (e : n ≃ m) :
    Reads r (U.reindex e) (X.reindex e) where
  read i := by rw [reindex_T, reindex_gen, h.read]
lemma changeFrames (h : Reads r U X) {b d : GL n ℂ}
    (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint K d) (d') :
    Reads r (U.changeFrames b d') (X.changeFrames b d) where
  read i := by rw [changeFrames_T, changeFrames_gen _ hb hd, h.read]
variable {M : IntermediateField ℚ ℂ} {A : Type*}
lemma restrict (h : Reads r U X) (hKM : K ≤ M) (s : A → I) :
    Reads (r ∘ Gen.res hKM s) U (X.restrict M s) where
  read i := by rw [restrict_gen _ hKM, Function.comp_apply, h.read]
lemma trans {s : Gen M A → I} {Y : RSys M A n}
    (h : Reads r U X) (h' : Reads s X Y) :
    Reads (fun i => r (.inl (s i))) U Y where
  read i := (h.inl _).trans (h'.read i)
lemma restrict_iff (M : IntermediateField ℚ ℂ) (s : A → J) (r : Gen K I → A) :
    Reads r (U.restrict M s) X ↔ Reads (s ∘ r) U X :=
  ⟨fun h => ⟨h.read⟩, fun h => ⟨h.read⟩⟩
lemma congr_T {W : RSys M A n} {s : Gen K I → A} (h : Reads r U X)
    (hw : ∀ i, W.T (s i) = U.T (r i)) :
    Reads s W X where
  read i := (hw i).trans (h.read i)
end Reads
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.RectField ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective)
open MatrixApprox
variable {l m n p R K : Type*} [CommRing R] [Field K]
section
lemma basisMap_toMatrix [DecidableEq n] (e : n ≃ m) :
    basisMap R e = e.symm.toPEquiv.toMatrix := by
  classical
  ext i j
  simp only [basisMap_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_some_iff, e.symm_apply_eq]
lemma msq_basisMap [Fintype m] [Fintype p] (e : m ≃ l) (d : n ≃ p)
    (A : Matrix m n R) :
    basisMap R e * A = reindex e d A * basisMap R d := by
  rw [basisMap_mul, mul_basisMap]
  ext
  simp
lemma msq_glReindex [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : n ≃ m) (a : GL n R) :
    basisMap R e * a.val = (glReindex e a).val * basisMap R e :=
  msq_basisMap e e _
variable [Fintype m]
lemma basisMap_transpose_mulVec (f : n → m) (v : m → R) :
    (basisMap R f)ᵀ *ᵥ v = v ∘ f := by
  classical
  ext
  simp [mulVec, dotProduct, basisMap_apply]
lemma basisMap_mulVec_equiv (e : m ≃ n) (v : m → R) :
    basisMap R e *ᵥ v = v ∘ e.symm := by
  simpa only [basisMap_transpose, Equiv.symm_symm] using basisMap_transpose_mulVec e.symm v
lemma basisMap_symm_mul [DecidableEq n] (e : n ≃ m) :
    basisMap R e.symm * basisMap R e = 1 := by
  rw [← basisMap_transpose, basisMap_left_inv e.injective]
lemma basisMap_mul_symm [DecidableEq n] (e : m ≃ n) :
    basisMap R e * basisMap R e.symm = 1 :=
  basisMap_symm_mul e.symm
lemma mbij_basisMap [Fintype n] (e : m ≃ n) :
    Bijective (basisMap R e).mulVec := by
  classical
  exact ⟨minj_of_leftInverse (basisMap_symm_mul e),
    msurj_of_rightInverse (basisMap_mul_symm e)⟩
end
variable [Fintype m] [Fintype n]
lemma minj_transpose {A : Matrix m n K} :
    Injective Aᵀ.mulVec ↔ Surjective A.mulVec := by
  rw [injective_mulVec_iff_rank, surjective_mulVec_iff_rank, rank_transpose]
lemma msurj_transpose {A : Matrix m n K} :
    Surjective Aᵀ.mulVec ↔ Injective A.mulVec :=
  (minj_transpose (A := Aᵀ)).symm
lemma minj_iff_leftInverse [DecidableEq n] {A : Matrix m n K} :
    Injective A.mulVec ↔ ∃ B : Matrix n m K, B * A = 1 := by
  refine ⟨?_, fun ⟨_, h⟩ => minj_of_leftInverse h⟩
  rw [← msurj_transpose, mulVec_surjective_iff_exists_right_inverse]
  rintro ⟨C, hC⟩
  exact ⟨Cᵀ, by simpa using congrArg transpose hC⟩
section
variable [Fintype l] [Fintype p]
variable {A : Matrix m n K} {B : Matrix l p K}
lemma minj_kronecker (hA : Injective A.mulVec) (hB : Injective B.mulVec) :
    Injective (A ⊗ₖ B).mulVec := by
  rw [injective_mulVec_iff_rank] at *
  rw [rank_kronecker, hA, hB, Fintype.card_prod]
lemma msurj_kronecker (hA : Surjective A.mulVec) (hB : Surjective B.mulVec) :
    Surjective (A ⊗ₖ B).mulVec := by
  rw [surjective_mulVec_iff_rank] at *
  rw [rank_kronecker, hA, hB, Fintype.card_prod]
lemma mbij_kronecker (hA : Bijective A.mulVec) (hB : Bijective B.mulVec) :
    Bijective (A ⊗ₖ B).mulVec :=
  ⟨minj_kronecker hA.1 hB.1, msurj_kronecker hA.2 hB.2⟩
end
section
variable [Fintype p] {A : Matrix l n R} {B : Matrix m p R}
omit [Fintype m]
lemma fromBlocks_mulVec_eq (A : Matrix l n R) (B : Matrix m p R) :
    (fromBlocks A 0 0 B).mulVec =
      vecSumEquiv l m R ∘ Prod.map A.mulVec B.mulVec ∘ (vecSumEquiv n p R).symm := by
  funext x
  obtain ⟨w, rfl⟩ := (vecSumEquiv n p R).surjective x
  rw [Function.comp_apply, Function.comp_apply, LinearEquiv.symm_apply_apply]
  exact fromBlocks_mulVec_vecSumEquiv ..
lemma minj_sum (hA : Injective A.mulVec) (hB : Injective B.mulVec) :
    Injective (fromBlocks A 0 0 B).mulVec := by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).injective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.injective)
lemma msurj_sum (hA : Surjective A.mulVec) (hB : Surjective B.mulVec) :
    Surjective (fromBlocks A 0 0 B).mulVec := by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).surjective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.surjective)
lemma mbij_sum (hA : Bijective A.mulVec) (hB : Bijective B.mulVec) :
    Bijective (fromBlocks A 0 0 B).mulVec := by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).bijective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.bijective)
end
open Module (finrank)
lemma exists_minj_range (S : Submodule K (m → K)) (h : finrank K S = Fintype.card n) :
    ∃ A : Matrix m n K, Injective A.mulVec ∧ A.mulVecLin.range = S := by
  classical
  let e := LinearEquiv.ofFinrankEq (R := K) (n → K) S (by rw [Module.finrank_pi, h])
  obtain ⟨A, hA⟩ := toLin'.surjective (S.subtype.comp e.toLinearMap)
  refine ⟨A, ?_, ?_⟩
  · change Injective (toLin' A)
    rw [hA]
    exact S.subtype_injective.comp e.injective
  · rw [← toLin'_apply', hA,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
      Submodule.range_subtype]
lemma minj_exists_rows_unit [DecidableEq n] {A : Matrix m n K} (h : Injective A.mulVec) :
    ∃ f : n ↪ m, IsUnit (A.submatrix f id) := by
  obtain ⟨f, hf⟩ := A.exists_independent_rows ((injective_mulVec_iff_rank A).mp h).ge
  exact ⟨f, linearIndependent_rows_iff_isUnit.mp hf⟩
lemma exists_mat_pivot [DecidableEq n] (S : Submodule K (m → K))
    (h : finrank K S = Fintype.card n) :
    ∃ (A : Matrix m n K) (f : n ↪ m),
      Injective A.mulVec ∧ A.mulVecLin.range = S ∧ A.submatrix f id = 1 := by
  obtain ⟨B, hi, rfl⟩ := exists_minj_range S h
  obtain ⟨f, u, hu⟩ := minj_exists_rows_unit hi
  refine ⟨B * (u⁻¹).val, f, minj_mul hi (minj_gl _),
    mat_range_mul_of_surjective (msurj_gl _), ?_⟩
  change B.submatrix f id * (u⁻¹).val = 1
  rw [← hu, Units.mul_inv]
omit [Fintype m] in
lemma mat_pivot_unique [DecidableEq n] {f : n → m} {A B : Matrix m n R}
    (hA : A.submatrix f id = 1) (hB : B.submatrix f id = 1)
    (h : A.mulVecLin.range ≤ B.mulVecLin.range) : A = B := by
  obtain ⟨C, rfl⟩ := mat_range_lift h
  change B.submatrix f id * C = 1 at hA
  rw [hB, Matrix.one_mul] at hA
  rw [hA, Matrix.mul_one]
lemma finrank_glSub [DecidableEq n] (g : GL n K) (S : Submodule K (n → K)) :
    finrank K (glSub g S) = finrank K S :=
  (LinearEquiv.finrank_map_eq (glLinear g) S)
public def dotPerp (S : Submodule R (n → R)) : Submodule R (n → R) :=
  S.dualAnnihilator.comap (dotProductBilin R R)
lemma dotPerp_eq_comap [DecidableEq n] (S : Submodule R (n → R)) :
    dotPerp S = S.dualAnnihilator.comap (dotProductEquiv R n).toLinearMap := rfl
section
variable {S T : Submodule R (n → R)}
lemma mem_dotPerp {v : n → R} :
    v ∈ dotPerp S ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 :=
  Submodule.mem_dualAnnihilator _
lemma dotPerp_anti (h : S ≤ T) : dotPerp T ≤ dotPerp S :=
  fun _ hv => mem_dotPerp.mpr fun _ hw => mem_dotPerp.mp hv _ (h hw)
lemma le_dotPerp_of_le_dotPerp (h : T ≤ dotPerp S) : S ≤ dotPerp T :=
  fun _ hv => mem_dotPerp.mpr fun _ hw =>
    (dotProduct_comm ..).trans (mem_dotPerp.mp (h hw) _ hv)
lemma le_dotPerp : S ≤ dotPerp T ↔ T ≤ dotPerp S :=
  ⟨le_dotPerp_of_le_dotPerp, le_dotPerp_of_le_dotPerp⟩
lemma le_dotPerp_dotPerp (S : Submodule R (n → R)) : S ≤ dotPerp (dotPerp S) :=
  le_dotPerp_of_le_dotPerp le_rfl
lemma dotPerp_sup (S T : Submodule R (n → R)) :
    dotPerp (S ⊔ T) = dotPerp S ⊓ dotPerp T := by
  apply eq_of_forall_le_iff
  intro U
  rw [le_dotPerp, sup_le_iff, le_inf_iff]
  exact and_congr le_dotPerp le_dotPerp
lemma dotPerp_iSup {ι : Sort*} (S : ι → Submodule R (n → R)) :
    dotPerp (⨆ i, S i) = ⨅ i, dotPerp (S i) := by
  apply eq_of_forall_le_iff
  intro U
  rw [le_dotPerp, iSup_le_iff, le_iInf_iff]
  exact forall_congr' fun _ => le_dotPerp
lemma dotPerp_bot : dotPerp (⊥ : Submodule R (n → R)) = ⊤ :=
  top_unique (le_dotPerp_of_le_dotPerp bot_le)
lemma dotPerp_top : dotPerp (⊤ : Submodule R (n → R)) = ⊥ := by
  classical
  refine bot_unique fun v hv => ?_
  change v = 0
  funext i
  simpa using mem_dotPerp.mp hv (Pi.single i 1) trivial
lemma dotPerp_map (S : Submodule R (n → R)) (A : Matrix m n R) :
    dotPerp (S.map A.mulVecLin) = (dotPerp S).comap Aᵀ.mulVecLin := by
  ext v
  rw [mem_dotPerp, Submodule.mem_comap, mem_dotPerp, mulVecLin_apply]
  simp only [transpose_mulVec_dotProduct]
  refine ⟨fun h w hw => h _ ⟨w, hw, rfl⟩, ?_⟩
  rintro h _ ⟨w, hw, rfl⟩
  exact h w hw
lemma dotPerp_range (A : Matrix m n R) :
    dotPerp A.mulVecLin.range = Aᵀ.mulVecLin.ker := by
  rw [← Submodule.map_top, dotPerp_map, dotPerp_top, Submodule.comap_bot]
lemma dotPerp_glSub [DecidableEq n] (g : GL n R) (S : Submodule R (n → R)) :
    dotPerp (glSub g S) = glSub (glDual g) (dotPerp S) := by
  rw [glSub_eq_map, dotPerp_map, glSub_eq_comap, glDual_inv_val]
lemma MatStable.dotPerp_transpose {A : Matrix n n R} (h : MatStable A S) :
    MatStable Aᵀ (dotPerp S) := by
  rw [matStable_iff_le_comap, ← dotPerp_map]
  exact dotPerp_anti h.map_le
lemma MatStable.dotPerp_dual [DecidableEq n] {g : GL n R} (h : MatStable g.val S) :
    MatStable (glDual g).val (dotPerp S) :=
  h.inv.dotPerp_transpose
end
lemma finrank_add_finrank_dotPerp (S : Submodule K (n → K)) :
    finrank K S + finrank K (dotPerp S) = Fintype.card n := by
  classical
  rw [dotPerp_eq_comap, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi]
@[simp]
lemma dotPerp_dotPerp (S : Submodule K (n → K)) : dotPerp (dotPerp S) = S := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_dotPerp_dotPerp S)
  rw [← add_left_inj (finrank K (dotPerp S)), finrank_add_finrank_dotPerp,
    add_comm, finrank_add_finrank_dotPerp]
lemma dotPerp_injective : Injective (dotPerp (R := K) (n := n)) :=
  Function.Involutive.injective dotPerp_dotPerp
lemma dotPerp_le_iff {S T : Submodule K (n → K)} :
    dotPerp S ≤ dotPerp T ↔ T ≤ S := by rw [le_dotPerp, dotPerp_dotPerp]
lemma dotPerp_inf (S T : Submodule K (n → K)) :
    dotPerp (S ⊓ T) = dotPerp S ⊔ dotPerp T := by
  apply dotPerp_injective
  rw [dotPerp_dotPerp, dotPerp_sup, dotPerp_dotPerp, dotPerp_dotPerp]
lemma dotPerp_iInf {ι : Sort*} (S : ι → Submodule K (n → K)) :
    dotPerp (⨅ i, S i) = ⨆ i, dotPerp (S i) := by
  apply dotPerp_injective
  simp only [dotPerp_iSup, dotPerp_dotPerp]
lemma dotPerp_comap (S : Submodule K (m → K)) (A : Matrix m n K) :
    dotPerp (S.comap A.mulVecLin) = (dotPerp S).map Aᵀ.mulVecLin := by
  apply dotPerp_injective
  rw [dotPerp_dotPerp, dotPerp_map, dotPerp_dotPerp, transpose_transpose]
lemma dotPerp_ker (A : Matrix m n K) :
    dotPerp A.mulVecLin.ker = Aᵀ.mulVecLin.range := by
  apply dotPerp_injective
  rw [dotPerp_dotPerp, dotPerp_range, transpose_transpose]
lemma mat_ker_le_iff_exists_mul [Fintype l]
    {B : Matrix m n K} {C : Matrix l n K} :
    B.mulVecLin.ker ≤ C.mulVecLin.ker ↔ ∃ A : Matrix l m K, A * B = C := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [← dotPerp_le_iff, dotPerp_ker, dotPerp_ker] at h
    obtain ⟨A, hA⟩ := mat_range_lift h
    exact ⟨Aᵀ, by simpa using congrArg transpose hA⟩
  · rintro ⟨A, rfl⟩
    exact mat_le_ker_mul ..
open Function (Exact)
lemma mat_exact_iff {A : Matrix m n R} {B : Matrix l m R} :
    Exact A.mulVec B.mulVec ↔ B.mulVecLin.ker = A.mulVecLin.range :=
  LinearMap.exact_iff (f := A.mulVecLin) (g := B.mulVecLin)
lemma mat_exact_mul {A : Matrix m n R} {B : Matrix l m R} (h : Exact A.mulVec B.mulVec) :
    B * A = 0 :=
  (mat_range_le_ker ..).mp (mat_exact_iff.mp h).ge
lemma mat_exact_transpose [Fintype l] {A : Matrix m n K} {B : Matrix l m K} :
    Exact Bᵀ.mulVec Aᵀ.mulVec ↔ Exact A.mulVec B.mulVec := by
  rw [mat_exact_iff, mat_exact_iff, ← dotPerp_range, ← dotPerp_ker,
    dotPerp_injective.eq_iff, eq_comm]
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open scoped ComplexOrder
public def weilParam : HT :=
  let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  (i, -i)
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (h : HT → I)
public def PureWeight (w : ℤ) : Prop :=
  ∀ z : ℂˣ, X.T (h (z, z)) = (z ^ w) • 1
public structure GoodWeights : Prop where
  mhs : X.IsMHS h
  isSub_W (w : ℤ) : X.IsSub (X.W h w)
public structure Mixed (p : ℤ → Pred K I) : Prop extends X.GoodWeights h where
  prop {w : ℤ} {a : Type} [DecidableEq a] [Fintype a] [Nonempty a] {Y : RSys K I a}
    (hs : Y.Subquotient X) (hw : Y.PureWeight h w) : p w Y
public structure IsPolarization (i : I) (target : RSys K I Unit)
    (B : Matrix n n ℂ) : Prop where
  isHom : X.IsHom (X.dual.lineTwist target) B
  posDef : (B * (X.T i).val).PosDef
public def Polarizable (i : I) (target : RSys K I Unit) : Prop :=
  ∃ B, X.IsPolarization i target B
public def TateAction (t : RSys K I Unit) (h : HT → I) : Prop :=
  ∀ z, gl1 (t.T (h z)) = (z.1 * z.2)⁻¹
variable {X h} {w w' : ℤ} {t : RSys K I Unit}
variable {Y : RSys K I m}
lemma IsPolarization.isUnit {i : I} {B} (hB : X.IsPolarization i t B) : IsUnit B := by
  simpa only [Units.mul_inv_cancel_right] using
    hB.posDef.isUnit.mul (X.T i)⁻¹.isUnit
lemma IsPolarization.pos {i : I} {B} (hB : X.IsPolarization i t B)
    {x : n → ℂ} (hx : x ≠ 0) : 0 < star x ⬝ᵥ (B *ᵥ ((X.T i).val *ᵥ x)) := by
  rw [mulVec_mulVec]
  exact hB.posDef.dotProduct_mulVec_pos hx
lemma TateAction.pureWeight (ht : t.TateAction h) : t.PureWeight h (-2) := by
  intro z
  apply gl1.injective
  rw [ht, gl1_smul, map_one, mul_one, _root_.zpow_neg, zpow_ofNat, sq]
lemma TateAction.weil (ht : t.TateAction h) : t.T (h weilParam) = 1 := by
  apply gl1.injective
  rw [map_one, ht, inv_eq_one]
  apply Units.ext
  change Complex.I * -Complex.I = 1
  rw [mul_neg, Complex.I_mul_I, neg_neg]
lemma pureWeight_iff_mulVec :
    X.PureWeight h w ↔
      ∀ z : ℂˣ, ∀ x, (X.T (h (z, z))).val *ᵥ x = ((z : ℂ) ^ w) • x := by
  refine forall_congr' fun z => ?_
  rw [Units.ext_iff, ext_iff_mulVec, gl_smul_val, Units.val_one, Units.val_zpow_eq_zpow_val]
  simp_rw [smul_mulVec, one_mulVec]
lemma PureWeight.of_mono (hy : Y.PureWeight h w) {f} (hf : X.IsHom Y f)
    (hi : Function.Injective f.mulVec) : X.PureWeight h w := by
  rw [pureWeight_iff_mulVec] at *
  intro z x
  apply hi
  rw [mulVec_mulVec, hf.comm, ← mulVec_mulVec, hy, mulVec_smul]
lemma PureWeight.of_epi (hx : X.PureWeight h w) {f} (hf : X.IsHom Y f)
    (hs : Function.Surjective f.mulVec) : Y.PureWeight h w := by
  rw [pureWeight_iff_mulVec] at *
  intro z y
  obtain ⟨x, rfl⟩ := hs y
  rw [mulVec_mulVec, ← hf.comm, ← mulVec_mulVec, hx, mulVec_smul]
lemma PureWeight.subquotient (hy : Y.PureWeight h w) (hs : X.Subquotient Y) :
    X.PureWeight h w := by
  obtain ⟨_, _, _, _, hf, hi, hg, hsurj⟩ := hs
  exact (hy.of_mono hf hi).of_epi hg hsurj
variable (K h) in
lemma unit_pureWeight : (unit K I).PureWeight h 0 := by
  intro z
  rw [zpow_zero, one_smul, unit_T]
lemma PureWeight.sum (hx : X.PureWeight h w) (hy : Y.PureWeight h w) :
    (X.sum Y).PureWeight h w := by
  intro z
  rw [sum_T, hx, hy, glSum_smul, Prod.mk_one_one, map_one]
lemma PureWeight.tens (hx : X.PureWeight h w) (hy : Y.PureWeight h w') :
    (X.tens Y).PureWeight h (w + w') := by
  intro z
  rw [tens_T, hx, hy, glTens_smul_left, glTens_smul_right, Prod.mk_one_one,
    map_one, _root_.zpow_add, mul_smul]
lemma PureWeight.dual (hx : X.PureWeight h w) : X.dual.PureWeight h (-w) := by
  intro z
  rw [dual_T, hx, glDual_smul, map_one, _root_.zpow_neg]
lemma PureWeight.reindex (hx : X.PureWeight h w) (e : n ≃ m) :
    (X.reindex e).PureWeight h w := by
  intro z
  rw [reindex_T, hx, glReindex_smul, map_one]
lemma PureWeight.lineTwist (hx : X.PureWeight h w) (ht : t.PureWeight h w') :
    (X.lineTwist t).PureWeight h (w + w') := by
  rw [lineTwist_eq_tens]
  exact (hx.tens ht).reindex _
lemma PureWeight.linePow (ht : t.PureWeight h w) (a : ℤ) :
    (t.linePow a).PureWeight h (w * a) := by
  intro z
  rw [linePow_T, ht, gl_smul_zpow, _root_.one_zpow, _root_.zpow_mul]
lemma PureWeight.tateTwist (hx : X.PureWeight h w) (ht : t.TateAction h)
    (a : ℤ) : (X.tateTwist t a).PureWeight h (w - 2 * a) := by
  rw [sub_eq_add_neg, ← neg_mul]
  exact hx.lineTwist (ht.pureWeight.linePow a)
lemma PureWeight.eq_of_act (hx : X.PureWeight h w) {x : n → ℂ} (hne : x ≠ 0)
    (ha : ∀ z : ℂˣ, (X.T (h (z, z))).val *ᵥ x = ((z : ℂ) ^ w') • x) : w = w' := by
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  have he : (2 : ℂ) ^ w = 2 ^ w' :=
    smul_left_injective ℂ hne ((pureWeight_iff_mulVec.mp hx z x).symm.trans (ha z))
  exact (zpow_right_strictMono₀ one_lt_two).injective he
lemma PureWeight.unique [Nonempty n] (hx : X.PureWeight h w) (hx' : X.PureWeight h w') :
    w = w' :=
  hx.eq_of_act (one_ne_zero : (1 : n → ℂ) ≠ 0) (fun z => pureWeight_iff_mulVec.mp hx' z _)
lemma PureWeight.hodgePiece_eq_bot (hx : X.PureWeight h w) {i : ℤ × ℤ}
    (hne : w ≠ i.1 + i.2) : X.hodgePiece h i = ⊥ := by
  refine eq_bot_iff.mpr fun x hx' => ?_
  rw [Submodule.mem_bot]
  by_contra hxx
  refine hne (hx.eq_of_act hxx fun z => ?_)
  rw [mem_hodgePiece.mp hx', hodgeChar_apply, _root_.zpow_add₀ z.ne_zero]
lemma PureWeight.W_eq_bot (hx : X.PureWeight h w) (hlt : w' < w) :
    X.W h w' = ⊥ :=
  eq_bot_iff.mpr (iSup₂_le fun _ hi => (hx.hodgePiece_eq_bot (hi.trans_lt hlt).ne').le)
lemma PureWeight.W_eq_top_of_exhaustive (hx : X.PureWeight h w)
    (hw : ⨆ i, X.hodgePiece h i = ⊤) : X.W h w = ⊤ := by
  refine top_unique ?_
  rw [← hw]
  refine iSup_le fun i => ?_
  by_cases he : w = i.1 + i.2
  · rw [he]
    exact X.hodgePiece_le_W h i
  · rw [hx.hodgePiece_eq_bot he]
    exact bot_le
lemma pureWeight_of_W (hlo : X.W h (w - 1) = ⊥) (hhi : X.W h w = ⊤) : X.PureWeight h w := by
  rw [pureWeight_iff_mulVec]
  intro z
  suffices ⊤ ≤ Module.End.eigenspace (X.T (h (z, z))).val.mulVecLin ((z : ℂ) ^ w) from
    fun _ => Module.End.mem_eigenspace_iff.mp (this trivial)
  rw [← hhi]
  refine iSup₂_le fun i hi => ?_
  rcases hi.eq_or_lt with he | hlt
  · intro x hx
    rw [Module.End.mem_eigenspace_iff, ← he, zpow_add₀ z.ne_zero]
    exact mem_hodgePiece.mp hx (z, z)
  · exact le_trans (X.hodgePiece_le_W h i) <| le_trans
      (X.mono_W h (Int.le_sub_one_of_lt hlt))
      (hlo.trans_le bot_le)
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.DFT ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Fintype
variable (G : Type*) [Fintype G] [AddCommGroup G]
public def dft : Coord (AddChar G ℂ) G ℂ where
  mat := .of fun ξ x => ξ x
  inv := .of fun x ξ => ξ (-x) / card G
  mat_inv := by
    intro
    ext ξ η
    simp only [mul_apply, of_apply, one_apply, ← mul_div_assoc, ← Finset.sum_div,
      ← AddChar.sub_apply]
    rw [AddChar.sum_eq_ite]
    simp [sub_eq_zero, ite_div, card_ne_zero]
  inv_mat := by
    intro
    ext x y
    simp only [mul_apply, of_apply, one_apply, div_mul_eq_mul_div, ← Finset.sum_div,
      ← AddChar.map_add_eq_mul]
    rw [AddChar.sum_apply_eq_ite]
    simp [neg_add_eq_zero, ite_div, card_ne_zero]
theorem dft_mat_apply (ξ x) : (dft G).mat ξ x = ξ x := rfl
theorem dft_inv_apply (x : G) (ξ : AddChar G ℂ) :
    (dft G).inv x ξ = ξ (-x) / card G := rfl
theorem dft_small : (dft G).Small 0 :=
  ⟨fun ξ x => by simp [dft_mat_apply],
   fun x ξ => by
      rw [dft_inv_apply, norm_div, AddChar.norm_apply, Complex.norm_natCast, Real.exp_zero]
      exact one_div_le_one_div_of_le zero_lt_one
        (by exact_mod_cast (card_pos (α := G))) |>.trans (by simp)⟩
variable {G}
theorem dft_change_add [DecidableEq (AddChar G ℂ)] (u : G) :
    (dft G).change (dft G) (basisMap ℂ (· + u)) = diagonal (fun ξ => ξ u) := by
  rw [Coord.change_eq_iff_comm, mul_basisMap]
  ext ξ x
  simp [dft_mat_apply, AddChar.map_add_eq_mul, mul_comm]
theorem dft_change_diagonal [DecidableEq G] (χ : AddChar G ℂ) :
    (dft G).change (dft G) (diagonal (fun x => χ x)) = basisMap ℂ (· - χ) := by
  rw [Coord.change_eq_iff_comm]
  let e := Equiv.addRight χ
  have he : (· - χ) = (e.symm : AddChar G ℂ → _) := funext fun _ => sub_eq_add_neg _ _
  rw [he, basisMap_mul]
  ext ξ x
  simp [dft_mat_apply, e, AddChar.add_apply]
variable {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq (AddChar G ℂ)]
theorem dft_change_idle_weight [DecidableEq G] (u : G) (w : I → ℂ) :
    let F := (dft G).kronecker (.refl ℂ I)
    F.change F
        (basisMap ℂ (fun x : G × I => (x.1 + u, x.2)) * diagonal (fun x => w x.2)) =
      diagonal (fun x => x.1 u * w x.2) := by
  dsimp only
  rw [Coord.change_eq_iff_comm, ← Matrix.mul_assoc, mul_basisMap]
  ext ⟨ξ,i⟩ ⟨x,j⟩
  simp [dft_mat_apply, AddChar.map_add_eq_mul, one_apply]
  split_ifs with h
  · subst j; ring
  · ring
theorem dft_change_idle (u : G) :
    let F := (dft G).kronecker (.refl ℂ I)
    F.change F (basisMap ℂ (fun x : G × I => (x.1 + u, x.2))) =
      diagonal (fun x => x.1 u) := by
  classical
  simpa using dft_change_idle_weight u (fun _ : I => 1)
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Tensor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K : Type*}
section binary
variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}
theorem map_kronecker {L : Type*} [Mul K] [Mul L]
    {F : Type*} [FunLike F K L] [MulHomClass F K L]
    (A : Matrix m n K) (B : Matrix p q K) (σ : F) :
    (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _
theorem sub_kronecker [Ring K] (A A' : Matrix m n K) (B : Matrix p q K) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B :=
  Matrix.ext fun _ _ => sub_mul ..
theorem kronecker_sub [Ring K] (A : Matrix m n K) (B B' : Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
namespace LowRank
variable [Field K]
theorem kronecker (h : LowRank r A) (h' : LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B) := by
  rw [LowRank, rank_kronecker, Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg
theorem kronecker_sub_kronecker (h : LowRank r (A - A')) (h' : LowRank s (B - B')) :
    LowRank (r * Fintype.card q + Fintype.card n * s) (A ⊗ₖ B - A' ⊗ₖ B') := by
  simpa only [sub_kronecker, kronecker_sub, sub_add_sub_cancel] using
    (h.kronecker (width B)).add ((width A').kronecker h')
end LowRank
namespace Near
variable [NormedField K]
theorem kronecker_right_of_rank (h : Near r e A A') (hB : MatSmall b B) (kB : LowRank s B) :
    Near (r * s) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, hX.kronecker kB, by simpa only [sub_kronecker] using g.kronecker hB⟩
theorem kronecker_left_of_rank (h : Near s f B B') (hA : MatSmall a A) (kA : LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, kA.kronecker hX, by simpa only [kronecker_sub] using hA.kronecker g⟩
theorem kronecker_right (h : Near r e A A') (hB : MatSmall b B) :
    Near (r * Fintype.card q) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) :=
  h.kronecker_right_of_rank hB (LowRank.width B)
theorem kronecker_left (h : Near s f B B') (hA : MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)
theorem kronecker_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (a + f) + 1) (A ⊗ₖ B) (A' ⊗ₖ B') :=
  (h.kronecker_right hB).trans (h'.kronecker_left hA)
theorem kronecker (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (max (a + f) (e + f)) + 2) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.kronecker_sub_kronecker rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.kronecker hB).add (hCs.kronecker hD)
  rw [sub_kronecker, kronecker_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (by simpa only [add_zero] using error_arithmetic a b e f 0)
theorem kronecker_rel {c : ℝ}
    (h : Near (r * Fintype.card n) (a - c) A A')
    (h' : Near (s * Fintype.card q) (b - c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near ((r + s) * Fintype.card (n × q)) (a + b + 2 - c) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  refine (h.kronecker h' hA hB).mono ?_ ?_
  · rw [Fintype.card_prod, Nat.cast_mul]; exact le_of_eq (by ring)
  · rw [max_eq_left (show a - c + (b - c) ≤ a + (b - c) by linarith),
        max_eq_left (show a + (b - c) ≤ a - c + b by linarith)]
    linarith
end Near
end binary
section pi
variable {ι : Type*} [Fintype ι] {m n : ι → Type*}
variable {A B : ∀ i, Matrix (m i) (n i) K} {r a : ι → ℝ}
theorem telescoping {M : ι → Type*} {N : Type*}
    [Semiring K] [∀ i, AddCommGroup (M i)] [AddCommGroup N]
    [∀ i, Module K (M i)] [Module K N]
    (f : MultilinearMap K M N) (A B : ∀ i, M i) :
    ∃ D : ι → ∀ i, M i,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      f A - f B = ∑ i, f (D i) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have := f.map_sub_map_piecewise A B Finset.univ
  rw [Finset.piecewise_univ] at this
  refine ⟨_, ?_, ?_, this⟩
  · intro i; simp
  · intro i j hij; split <;> simp [Ne.symm hij]
theorem piKronecker_telescoping [CommRing K]
    (A B : ∀ i, Matrix (m i) (n i) K) :
    ∃ D : ι → ∀ i, Matrix (m i) (n i) K,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      piKronecker A - piKronecker B = ∑ i, piKronecker (D i) :=
  telescoping piKroneckerMulti A B
section rank
variable [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem rank_piKronecker (A : ∀ i, Matrix (m i) (n i) K) :
    (piKronecker A).rank = ∏ i, (A i).rank := by
  calc
    _ = Fintype.card (∀ i, Fin (A i).rank) := ?_
    _ = _ := by simp only [Fintype.card_pi, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (A i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (piKronecker_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (A i))
    refine (le_rank_iff_op _).mpr ⟨piKronecker L, piKronecker R, ?_⟩
    rw [← piKronecker_mul, ← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext e)
theorem LowRank.piKronecker (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∏ i, r i) (piKronecker A) := by
  rw [LowRank, rank_piKronecker, Nat.cast_prod]
  exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)
open Finset
theorem piKronecker_lowRank_diff (h : ∀ i, LowRank (r i) (A i - B i))
    (hA : ∀ i, LowRank (a i) (A i)) (hB : ∀ i, LowRank (a i) (B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, a j)
      (piKronecker A - piKronecker B) := by
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply LowRank.sum
  intro i
  rw [LowRank, rank_piKronecker, Nat.cast_prod, ← mul_prod_erase _ _ (mem_univ i), hd]
  refine mul_le_mul (h i) ?_ (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (h i).nonneg
  refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j hj => ?_)
  rcases hd' i j (mem_erase.mp hj).1 with he | he
  · rw [he]; exact hA j
  · rw [he]; exact hB j
theorem piKronecker_lowRank_width (h : ∀ i, LowRank (r i) (A i - B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (piKronecker A - piKronecker B) :=
  piKronecker_lowRank_diff h (fun _ => .width _) (fun _ => .width _)
end rank
open Finset
theorem pi_rank_cost_relative [DecidableEq ι] [∀ i, Fintype (n i)] (r : ι → ℝ) :
    (∑ i, r i * Fintype.card (n i) * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ)) =
      (∑ i, r i) * Fintype.card (∀ i, n i) := by
  rw [sum_mul, Fintype.card_pi, Nat.cast_prod]
  exact sum_congr rfl fun i hi => by
    rw [mul_assoc, mul_prod_erase _ (fun j => (Fintype.card (n j) : ℝ)) hi]
theorem piKronecker_lowRank_rel
    [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (h : ∀ i, LowRank (r i * Fintype.card (n i)) (A i - B i)) :
    LowRank ((∑ i, r i) * Fintype.card (∀ i, n i)) (piKronecker A - piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact piKronecker_lowRank_width h
section small
variable [NormedField K]
theorem MatSmall.piKronecker (h : ∀ i, MatSmall (a i) (A i)) :
    MatSmall (∑ i, a i) (piKronecker A) := by
  intro x y
  rw [piKronecker_apply, norm_prod, Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i _ _)
variable {c : ℝ}
theorem piKronecker_small_diff (h : ∀ i, MatSmall (a i - c) (A i - B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hB : ∀ i, MatSmall (a i) (B i)) :
    MatSmall ((∑ i, a i) - c + log (Fintype.card ι))
      (piKronecker A - piKronecker B) := by
  classical
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply MatSmall.sum
  intro i
  have he : (∑ j, a j) - c = ∑ j, (a j - if j = i then c else 0) := by simp
  rw [he]
  apply MatSmall.piKronecker
  intro j
  by_cases hij : j = i
  · subst j; rw [hd, if_pos rfl]; exact h i
  · rw [if_neg hij, sub_zero]
    rcases hd' i j hij with he | he
    · rw [he]; exact hA j
    · rw [he]; exact hB j
variable [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem Near.piKronecker (h : ∀ i, Near (r i) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  choose C hC kC using (fun i => (h i).corrected)
  refine of_corrected ?_ (piKronecker_lowRank_width kC)
  have e (i) : MatSmall (a i + 1) (C i) := by
    simpa [max_eq_left (sub_le_self (a i) hc)] using (hA i).sub (hC i)
  refine (piKronecker_small_diff (c := c) ?_ ?_ e).mono ?_
  · intro i; exact (hC i).mono (by linarith)
  · intro i; exact (hA i).mono (by linarith)
  · simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : log (Fintype.card ι) ≤ (Fintype.card ι : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    linarith
theorem piKronecker_near_rel (h : ∀ i, Near (r i * Fintype.card (n i)) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near ((∑ i, r i) * Fintype.card (∀ i, n i))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact Near.piKronecker h hA hc
theorem piKronecker_near {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (h : ∀ i, Near (r i) (-(p + Fintype.card ι * (u + 2))) (A i) (B i))
    (hA : ∀ i, MatSmall u (A i)) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (-p) (piKronecker A) (piKronecker B) := by
  refine (Near.piKronecker (c := p + Fintype.card ι * (u + 2))
    (fun i => (h i).mono le_rfl ?_) hA (by positivity)).mono le_rfl ?_
  · linarith
  · rw [sum_const, card_univ, nsmul_eq_mul]
    linarith
end small
namespace Coord
variable [DecidableEq ι] {p q : ι → Type*}
variable [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [∀ i, Fintype (p i)] [∀ i, Fintype (q i)]
section
variable [CommSemiring K]
public def piKronecker (G : ∀ i, Coord (m i) (n i) K) :
    Coord (∀ i, m i) (∀ i, n i) K := by
  classical
  refine of (MatrixApprox.piKronecker fun i => (G i).mat)
    (MatrixApprox.piKronecker fun i => (G i).inv) ?_ ?_
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.piKronecker_mat.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {ι : Type _su1} [inst : Fintype.{_su1} ι] {m : ι → Type _su2} {n : ι → Type _su3} [inst_1 : DecidableEq.{_su1 + 1} ι] [inst_2 : (i : ι) → Fintype.{_su2} (m i)] [inst_3 : (i : ι) → Fintype.{_su3} (n i)] [inst_4 : CommSemiring.{_su0} K] (G : (i : ι) → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} (m i) (n i) K), Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{max _su1 _su2, max _su1 _su3, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.piKronecker.{_su0, _su1, _su2, _su3} G)) (OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker.{_su0, _su1, _su2, _su3} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su3, _su0} (G i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.piKronecker_inv.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {ι : Type _su1} [inst : Fintype.{_su1} ι] {m : ι → Type _su2} {n : ι → Type _su3} [inst_1 : DecidableEq.{_su1 + 1} ι] [inst_2 : (i : ι) → Fintype.{_su2} (m i)] [inst_3 : (i : ι) → Fintype.{_su3} (n i)] [inst_4 : CommSemiring.{_su0} K] (G : (i : ι) → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} (m i) (n i) K), Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{max _su1 _su2, max _su1 _su3, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.piKronecker.{_su0, _su1, _su2, _su3} G)) (OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker.{_su0, _su1, _su3, _su2} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su3, _su0} (G i)) := by intros; rfl
theorem piKronecker_change (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (p i) (q i) K) (A : ∀ i, Matrix (n i) (q i) K) :
    (piKronecker G).change (piKronecker H) (MatrixApprox.piKronecker A) =
      MatrixApprox.piKronecker (fun i => (G i).change (H i) (A i)) := by
  rw [change, piKronecker_mat, piKronecker_inv, ← piKronecker_mul, ← piKronecker_mul]; rfl
theorem piKronecker_comp (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (n i) (p i) K) :
    piKronecker (fun i => (G i).comp (H i)) = (piKronecker G).comp (piKronecker H) :=
  ext (piKronecker_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
theorem piKronecker_small [NormedField K]
    {G : ∀ i, Coord (m i) (n i) K} (h : ∀ i, (G i).Small (a i)) :
    (piKronecker G).Small (∑ i, a i) :=
  ⟨MatSmall.piKronecker (fun i => (h i).1), MatSmall.piKronecker (fun i => (h i).2)⟩
end Coord
end pi
variable [NormedField K] [IsUltrametricDist K]
  {m n p ι : Type*} {A B : Matrix m n K} {a b : ℝ}
namespace MatSmall
theorem add_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem sub_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A - B) := by rw [sub_eq_add_neg]; exact h.add_ultra h'.neg
theorem finset_sum_ultra {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall a (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k hk => h k hk i j)
theorem sum_ultra [Fintype ι] {A : ι → Matrix m n K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (∑ i, A i) :=
  finset_sum_ultra (fun i _ => h i)
theorem mul_ultra [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A * B) := by
  intro i j; rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k _ => norm_mul_le_exp (h i k) (h' k j))
theorem list_prod_ultra [Fintype n] [DecidableEq n] {l : List ι} {A : ι → Matrix n n K}
    (h : ∀ i ∈ l, MatSmall a (A i)) :
    MatSmall (l.length * a) (l.map A).prod := by
  induction l with
  | nil => simp [one]
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
        List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul_ultra (ih (fun j hj => h j (by simp [hj])))
theorem msteps_ultra {F : Type} [NormedField F] [IsUltrametricDist F]
    {μ : ℕ → Type} [∀ i, Fintype (μ i)] [DecidableEq (μ 0)]
    {A : ∀ i, Matrix (μ (i + 1)) (μ i) F} {a : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ Finset.range k, a i) (MatrixApprox.msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, one]
  | succ k ih =>
    rw [msteps_succ, Finset.sum_range_succ, add_comm _ (a k)]
    exact (h k (by omega)).mul_ultra (ih fun i hi => h i (by omega))
end MatSmall
namespace Near
variable [Fintype n] {r s : ℝ} {C : Matrix m n K}
theorem trans_ultra (h : Near r a A B) (h' : Near s a B C) : Near (r + s) a A C := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  exact ⟨_, hX.add hY, by
    rw [show A - C - (X + Y) = (A - B - X) + (B - C - Y) by abel]; exact e.add_ultra f⟩
theorem sum_ultra [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) a (∑ i, A i) (∑ i, B i) := by
  unfold Near at h
  choose X hX e using h
  exact ⟨_, LowRank.sum hX, by simpa only [Finset.sum_sub_distrib] using MatSmall.sum_ultra e⟩
theorem mul_left_ultra [Fintype m] {L : Matrix p m K}
    (h : Near r a A B) (hL : MatSmall b L) :
    Near r (b + a) (L * A) (L * B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left L, by simpa only [Matrix.mul_sub] using hL.mul_ultra e⟩
theorem mul_right_ultra [Fintype p] {R : Matrix n p K}
    (h : Near r a A B) (hR : MatSmall b R) :
    Near r (a + b) (A * R) (B * R) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right R, by simpa only [Matrix.sub_mul] using e.mul_ultra hR⟩
theorem mul_ultra [Fintype p] {C D : Matrix n p K} {c : ℝ}
    (h : Near r (a - c) A B) (h' : Near s (b - c) C D)
    (hA : MatSmall a A) (hC : MatSmall b C) (hc : 0 ≤ c) :
    Near (r + s) (a + b - c) (A * C) (B * D) := by
  obtain ⟨X, e, hX⟩ := h.corrected
  obtain ⟨Y, f, hY⟩ := h'.corrected
  refine of_corrected ?_ (hX.mul_sub_mul hY)
  have hx : MatSmall a X := by simpa using hA.sub_ultra (e.mono (sub_le_self a hc))
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    ((e.mul_ultra hC).mono (show a - c + b ≤ a + b - c by linarith)).add_ultra
      ((hx.mul_ultra f).mono (by linarith))
end Near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Extraction ===
section
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
noncomputable section
namespace Fermion
open Finset LaurentPolynomial
private theorem sum_fock_modes {N : ℕ} (S : FockState N) (g : ℕ → LaurentPolynomial ℤ) :
    (∑ r : Fin N, if r.val ∈ S.val then g r.val else 0) = ∑ r ∈ S.val, g r := by
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ if r ∈ S.val then g r else 0), ← Finset.sum_filter]
  congr 1
  exact Finset.filter_mem_eq_inter.trans (inter_eq_right.mpr (mem_powerset.mp S.property))
theorem normal_matrix_apply (N : ℕ) (l : List FieldLabel) (α β : FockState N) :
    normal (LaurentPolynomial ℤ)
      (creationField N) (annihilationField N)
      l α β = mixedNormal l α.val β.val := by
  change normal (LaurentPolynomial ℤ)
    (fun f ↦ ∑ r : Fin N, creationCoeff f r • creation (LaurentPolynomial ℤ) r)
    (fun f ↦ ∑ r : Fin N, annihilationCoeff f r • annihilation (LaurentPolynomial ℤ) r)
    l α β = _
  induction l generalizing α β with
  | nil => simp only [normal, mixedNormal, Matrix.one_apply, Subtype.ext_iff]
  | cons f l ih =>
    simp only [normal, mixedNormal, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      creation_mul_apply, mul_annihilation_apply, mul_ite, mul_zero, ih, FockState.erase]
    rw [← sum_fock_modes α, ← sum_fock_modes β]
    congr 1
    · apply sum_congr rfl
      intro r _
      simp [mul_assoc]
    · apply sum_congr rfl
      intro r _
      simp [mul_left_comm, mul_comm]
public def fieldWord (side : Bool) (I : State) : List FieldLabel :=
  (I.sort (· ≤ ·)).map (Prod.mk side)
public def fieldMatrix (N : ℕ) (side : Bool) (I : State) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (fieldWord side I)
theorem fieldMatrix_apply (N : ℕ) (side : Bool) (I : State) (α β : FockState N) :
    fieldMatrix N side I α β =
      C (blockMode I (modeDegree (I.sort (· ≤ ·)) α.val β.val) α.val β.val) *
        T (fieldExponent side (modeDegree (I.sort (· ≤ ·)) α.val β.val)) := by
  rw [fieldMatrix, normal_matrix_apply, fieldWord, mixedNormal_one_variable]
  rfl
end Fermion
end
end
section
noncomputable section
namespace Fermion
theorem supercommutator_apply_eq_sum (N : ℕ) (l r : List FieldLabel) (α β : FockState N) :
    let n := normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N)
    (n l * n r - (-1 : LaurentPolynomial ℤ) ^ (l.length * r.length) • (n r * n l)) α β =
      ∑ p : Matching l r,
        (p.weight (contractionPolynomial N) - p.weight (fun x y ↦ -contractionPolynomial N y x)) *
          mixedNormal p.residual α.val β.val := by
  let n := normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N)
  have h lr rr : n lr * n rr = wickSum (contractionPolynomial N) n lr rr :=
    finite_normal_mul_normal N lr rr
  have hrev := wickSum_reverse _ _ (creationField_anticommute N) (annihilationField_anticommute N)
    (contractionPolynomial N) r l
  rw [Nat.mul_comm r.length l.length] at hrev
  change (n l * n r - _ • (n r * n l)) α β = _
  rw [h, h, ← hrev]
  simp only [wickSum, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  change _ * n p.residual α β - _ * n p.residual α β = _
  rw [← sub_mul, show n p.residual α β = mixedNormal p.residual α.val β.val from normal_matrix_apply ..]
theorem fieldMatrix_commutator_apply (N : ℕ) (i j : State) (α β : FockState N) :
    (fieldMatrix N false i * fieldMatrix N true j) α β -
        (-1 : LaurentPolynomial ℤ) ^ (i.card * j.card) *
          (fieldMatrix N true j * fieldMatrix N false i) α β =
      ∑ p : Matching (fieldWord false i) (fieldWord true j),
        (p.weight (contractionPolynomial N) - p.weight (fun x y ↦ -contractionPolynomial N y x)) *
          mixedNormal p.residual α.val β.val := by
  have word_length (s : Bool) (I : State) : (fieldWord s I).length = I.card := by
    simp [fieldWord]
  simpa only [fieldMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, word_length] using
    supercommutator_apply_eq_sum N (fieldWord false i) (fieldWord true j) α β
end Fermion
end
end
section
namespace Fermion
open scoped BigOperators
variable {α k : Type*} [CommRing k]
public def fullContractions (κ : α → α → k) (l r : List α) : k :=
  ∑ p : Matching l r, if p.residual.isEmpty then p.weight κ else 0
theorem fullContractions_cons (κ : α → α → k) (x : α) (l r : List α) :
    fullContractions κ (x :: l) r =
      ∑ j : Fin r.length, ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) *
        fullContractions κ l (r.eraseIdx j.val) := by
  unfold fullContractions
  change (∑ p : Matching l r ⊕ (Σ j : Fin r.length, Matching l (r.eraseIdx j.val)), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [Matching.residual, Matching.weight, Finset.mul_sum, mul_ite]
private theorem eraseIdx_ofFn {n : ℕ} (r : Fin (n+1) → α) (j : Fin (n+1)) :
    (List.ofFn r).eraseIdx j.val = List.ofFn (fun t ↦ r (j.succAbove t)) := by
  have hj : j.val < (List.ofFn r).length := by simpa using j.isLt
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt hj, List.length_ofFn, List.length_ofFn]; omega
  · intro i hi hi'
    have hin : i < n := by simpa using hi'
    let t : Fin n := ⟨i,hin⟩
    by_cases h : i < j.val
    · rw [List.getElem_eraseIdx_of_lt hi h]
      simp only [List.getElem_ofFn]
      exact congrArg r (j.succAbove_of_castSucc_lt t h).symm
    · rw [List.getElem_eraseIdx_of_ge hi (Nat.le_of_not_gt h)]
      simp only [List.getElem_ofFn]
      exact congrArg r (j.succAbove_of_le_castSucc t (Nat.le_of_not_gt h)).symm
private theorem fullContractions_step (κ : α → α → k) {n : ℕ}
    (l r : Fin (n+1) → α) :
    fullContractions κ (List.ofFn l) (List.ofFn r) =
      ∑ j : Fin (n+1), ((-1 : k)^n * ((-1 : k)^j.val * κ (l 0) (r j))) *
        fullContractions κ (List.ofFn (fun t ↦ l t.succ)) (List.ofFn (fun t ↦ r (j.succAbove t))) := by
  rw [List.ofFn_succ (f := l), fullContractions_cons]
  apply Fintype.sum_equiv (finCongr (List.length_ofFn (f := r)))
  intro j
  let s : Fin (n+1) := ⟨j.val, by simpa using j.isLt⟩
  simp only [List.length_ofFn, List.getElem_ofFn]
  rw [show (List.ofFn r).eraseIdx j.val = List.ofFn (fun t ↦ r (s.succAbove t)) from
    eraseIdx_ofFn r s]
  rfl
theorem fullContractions_eq_det (κ : α → α → k) (n : ℕ) (l r : Fin n → α) :
    fullContractions κ (List.ofFn l) (List.ofFn r) =
      (-1 : k) ^ n.choose 2 * (Matrix.of (fun i j ↦ κ (l i) (r j))).det := by
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty, Nat.choose_eq_zero_of_lt (by decide : 0 < 2), pow_zero, mul_one]
    change (∑ _ : Unit, (1 : k)) = 1
    simp
  | succ n ih =>
    rw [fullContractions_step, Matrix.det_succ_row_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, pow_add, Matrix.of_apply]
    rw [show (Matrix.of (fun i j ↦ κ (l i) (r j))).submatrix Fin.succ j.succAbove =
      Matrix.of (fun i s ↦ κ (l i.succ) (r (j.succAbove s))) from rfl]
    ring
private theorem sorted_ofFn (S : Finset ℕ) {n : ℕ} (h : S.card = n) :
    S.sort (· ≤ ·) = List.ofFn (S.orderEmbOfFin h) := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hi'
    simp [Finset.orderEmbOfFin_apply]
theorem fullContractions_kernelNumerator (I J : Finset ℕ) (h : J.card = I.card) :
    fullContractions kernelNumerator (I.sort (· ≤ ·)) (J.sort (· ≤ ·)) = pairing I J := by
  rw [sorted_ofFn I rfl, sorted_ofFn J h, fullContractions_eq_det]
  let A : Matrix (Fin I.card) (Fin I.card) ℤ :=
    Matrix.of (fun i j ↦ ((I.orderEmbOfFin rfl i + J.orderEmbOfFin h j).choose
      (I.orderEmbOfFin rfl i) : ℤ))
  let v (i : Fin I.card) : ℤ := (-1) ^ I.orderEmbOfFin rfl i
  change _ * (Matrix.of (fun i j ↦ v i * A i j)).det = _
  rw [Matrix.det_mul_column, pairing, stateMinor, dif_pos h, pairingSign, pow_add]
  have hs : (∑ i : Fin I.card, I.orderEmbOfFin rfl i) = ∑ i ∈ I, i := by
    conv_rhs => rw [← I.map_orderEmbOfFin_univ rfl]
    rw [Finset.sum_map]; rfl
  change _ * ((∏ i, (-1 : ℤ) ^ I.orderEmbOfFin rfl i) * A.det) = _ * A.det
  rw [Finset.prod_pow_eq_pow_sum, hs, mul_assoc]
end Fermion
end
section
namespace Fermion
theorem fullContractions_map {α β R : Type*} [CommRing R] (κ : β → β → R)
    (f g : α → β) (l r : List α) :
    fullContractions κ (l.map f) (r.map g) =
      fullContractions (fun x y ↦ κ (f x) (g y)) l r := by
  induction l generalizing r with
  | nil =>
    change (∑ _ : Unit, if (r.map g).isEmpty then (1 : R) else 0) =
      ∑ _ : Unit, if r.isEmpty then (1 : R) else 0
    simp
  | cons x l ih =>
    simp only [List.map_cons, fullContractions_cons]
    apply Fintype.sum_equiv (finCongr (List.length_map (f := g)))
    intro j
    simp only [List.length_map, List.getElem_map, List.eraseIdx_map, ih]
    rfl
theorem fullContractions_tagged_kernelNumerator (I J : Finset ℕ) (h : J.card = I.card)
    (first second : Bool) :
    fullContractions (fun f g : Bool × ℕ ↦ kernelNumerator f.2 g.2)
      ((I.sort (· ≤ ·)).map (fun i ↦ (first, i)))
      ((J.sort (· ≤ ·)).map (fun j ↦ (second, j))) = pairing I J := by
  rw [fullContractions_map]
  exact fullContractions_kernelNumerator I J h
end Fermion
end
section
namespace Fermion
open Filter LaurentPolynomial
open scoped BigOperators
theorem wordWeight_fieldWord (i : State) (b : Bool) :
    wordWeight Prod.snd (fieldWord b i) = weight i := by
  simp only [wordWeight, fieldWord, List.map_map]
  change (Multiset.map (fun t : ℕ ↦ 2*t+1) (i.sort (· ≤ ·) : Multiset ℕ)).sum = _
  rw [Finset.sort_eq]
  rfl
theorem eventually_cleared_wick_sum (i j α β : State) (hij : i.card = j.card)
    (s : ℤ) (L : ℕ)
    (hterm : ∀ p : Matching (fieldWord false i) (fieldWord true j),
      ∀ᶠ N : ℕ in atTop,
        ((1 - T 1)^L * (p.weight (contractionPolynomial N) * mixedNormal p.residual α β)).coeff s -
        ((1 - T 1)^L * (p.weight (fun f g ↦ -(contractionPolynomial N g f)) *
          mixedNormal p.residual α β)).coeff s =
        (if p.residual.isEmpty then p.weight (fun f g ↦ kernelNumerator f.2 g.2) else 0) *
          (if α = β then 1 else 0)) :
    ∀ᶠ N : ℕ in atTop,
      ((1 - T 1)^L * (∑ p : Matching (fieldWord false i) (fieldWord true j),
        (p.weight (contractionPolynomial N) - p.weight (fun f g ↦ -(contractionPolynomial N g f))) *
          mixedNormal p.residual α β)).coeff s = pairing i j * (if α = β then 1 else 0) := by
  filter_upwards [eventually_all.mpr hterm] with N hN
  rw [← fullContractions_tagged_kernelNumerator i j hij.symm false true]
  simp only [fullContractions, Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sub, Finsupp.finsetSum_apply, Finsupp.sub_apply]
  exact Finset.sum_congr rfl (fun p _ ↦ hN p)
end Fermion
end
section
namespace Fermion
open Filter LaurentPolynomial
public def LaurentCrossingIdentity : Prop :=
  ∀ (i j a b : State), i.Nonempty → i.card = j.card → weight a = weight b → ∀ s : ℤ,
    ∀ᶠ N : ℕ in atTop, ∀ (α β : FockState N), α.val = a → β.val = b →
      (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
        pairing i j * (if a = b then 1 else 0)
end Fermion
end
section
namespace Fermion
open Filter LaurentPolynomial
theorem laurentCrossingIdentity : LaurentCrossingIdentity := by
  intro i j a b hi hij _ s
  have hl {x : State} (c : Bool) : (fieldWord c x).length = x.card := by simp [fieldWord]
  have htag (x : State) (c : Bool) : ∀ f ∈ fieldWord c x, f.1 = c := by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    rfl
  have hne : fieldWord false i ≠ [] := by
    intro h
    have h' := hl (x := i) false
    rw [h, List.length_nil] at h'
    exact hi.card_pos.ne h'
  have het := eventually_cleared_wick_sum i j a b hij s (order (weight i) (weight j)) fun p ↦ by
    have h := p.eventually_clear_term (by simpa only [hl] using hij) hne (htag i false)
      (htag j true) a b s
    by_cases hp : p.residual = [] <;> simpa [hp, wordWeight_fieldWord] using h
  filter_upwards [het] with N hN
  intro α β ha hb
  rw [fieldMatrix_commutator_apply N i j α β]
  simpa only [ha, hb] using hN
end Fermion
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial
private lemma coeff_pair (f g : ℤ → ℤ) (d e B w : ℤ)
    (hf : ∀ b, f b ≠ 0 → d = b) (hg : ∀ b, g b ≠ 0 → e = b)
    (hs : f d ≠ 0 → g e ≠ 0 → d + e = B) :
    (C (f d) * (C (g e) * T e) : LaurentPolynomial ℤ).coeff w =
      f (B-w) * g w := by
  rw [← mul_assoc, ← map_mul, ← single_eq_C_mul_T]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases he : e = w
  · subst w
    rw [if_pos rfl]
    by_cases hg0 : g e = 0
    · simp [hg0]
    by_cases hd : d = B-e
    · rw [hd]
    have hfd : f d = 0 := by
      by_contra hn
      have := hs hn hg0
      omega
    have hfb : f (B-e) = 0 := by
      by_contra hn
      exact hd (hf _ hn)
    simp [hfd, hfb]
  · rw [if_neg he]
    have hgw : g w = 0 := by
      by_contra hn
      exact he (hg _ hn)
    simp [hgw]
theorem coeff_field_pair {N : ℕ} (i j : State) (α β γ δ : FockState N) (L : ℕ) (w : ℤ)
    (hw : (weight α.val : ℤ) - weight β.val + (weight γ.val - weight δ.val) = 0)
    (hL : 2*(L : ℤ)+2 = (weight i : ℤ)+weight j) :
    (fieldMatrix N false i α β * fieldMatrix N true j γ δ).coeff w =
      blockMode i (-1-L-w) α.val β.val * blockMode j w γ.val δ.val := by
  rw [fieldMatrix_apply, fieldMatrix_apply]
  simp only [fieldExponent, Bool.false_eq_true, ↓reduceIte, T_zero, mul_one]
  let di := modeDegree (i.sort (· ≤ ·)) α.val β.val
  let dj := modeDegree (j.sort (· ≤ ·)) γ.val δ.val
  apply coeff_pair (fun b ↦ blockMode i b α.val β.val) (fun b ↦ blockMode j b γ.val δ.val)
    di dj (-1-L) w
  · exact fun _ hn ↦ modeDegree_of_listMode_ne_zero hn
  · exact fun _ hn ↦ modeDegree_of_listMode_ne_zero hn
  · intro h₁ h₂
    have h₃ := weight_eq_of_blockMode_ne_zero h₁
    have h₄ := weight_eq_of_blockMode_ne_zero h₂
    omega
end Fermion
end
end
section
noncomputable section
namespace Fermion
open Finset Filter LaurentPolynomial
private theorem coeff_sign_mul (n : ℕ) (p : LaurentPolynomial ℤ) (w : ℤ) :
    (((-1 : LaurentPolynomial ℤ)^n) * p).coeff w = ((-1 : ℤ)^n) * p.coeff w := by
  rw [show (-1 : LaurentPolynomial ℤ)^n = C ((-1 : ℤ)^n) by simp,
    ← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp
private theorem coeff_supercomm {N : ℕ} (i j : State) (hi : i.Nonempty)
    (hij : i.card = j.card) (α β : FockState N) (hαβ : weight α.val = weight β.val)
    (s : ℤ) :
    (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
      truncatedRhs i j α.val β.val s N := by
  rw [coeff_clear_pow_multiplier]
  apply sum_congr rfl
  intro a _
  congr 1
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_sign_mul, Matrix.mul_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  let L := order (weight i) (weight j)
  have hL := two_mul_order_add hi hij
  have hb : -1-(L : ℤ)-(s-a) = -s-1-L+a := by ring
  congr 1
  · trans ∑ k : FockState N, blockMode i (-s-1-L+a) α.val k.val *
      blockMode j (s-a) k.val β.val
    · apply sum_congr rfl
      intro k _
      rw [coeff_field_pair i j α k k β L (s-a) (by omega) hL, hb]
    · exact sum_coe_sort (range N).powerset (fun k ↦
        blockMode i (-s-1-L+a) α.val k * blockMode j (s-a) k β.val)
  · congr 1
    trans ∑ k : FockState N, blockMode j (s-a) α.val k.val *
      blockMode i (-s-1-L+a) k.val β.val
    · apply sum_congr rfl
      intro k _
      rw [mul_comm (fieldMatrix N true j α k),
        coeff_field_pair i j k β α k L (s-a) (by omega) hL, hb, mul_comm]
    · exact sum_coe_sort (range N).powerset (fun k ↦
        blockMode j (s-a) α.val k * blockMode i (-s-1-L+a) k β.val)
private theorem eventually_fits (a : State) : ∀ᶠ N : ℕ in atTop, a ∈ (range N).powerset := by
  filter_upwards [eventually_ge_atTop (weight a)] with N hN
  exact mem_powerset.mpr fun i hi ↦ mem_range.mpr ((mode_lt_weight hi).trans_le hN)
theorem truncatedIdentity_of_laurent (h : LaurentCrossingIdentity) : TruncatedIdentity := by
  intro i j a b hi hij s
  change ∀ᶠ N : ℕ in atTop, pairing i j * (if a = b then 1 else 0) = truncatedRhs i j a b s N
  by_cases hab : weight a = weight b
  · filter_upwards [h i j a b hi hij hab s, eventually_fits a, eventually_fits b] with N hN ha hb
    let α : FockState N := ⟨a,ha⟩
    let β : FockState N := ⟨b,hb⟩
    exact (hN α β rfl rfl).symm.trans (coeff_supercomm i j hi hij α β hab s)
  · exact Eventually.of_forall fun N ↦ by
      rw [truncatedRhs_eq_zero_of_weight_ne hi hij hab]
      simp [show a ≠ b from fun he ↦ hab (congrArg weight he)]
end Fermion
end
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Readout.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Readout
open Probe MatrixApprox
open Arith
public abbrev Slots (B : Board) (Aux : Type) :=
  (B.Ia → ZMod B.n) × (B.Ib → ZMod B.n) × Aux
section
variable (B : Board) (a : ZMod B.n → ℂ) (D : ℝ) {S : Type} [Fintype S]
public def Reference (ga : B.RailA → Matrix S S ℂ) (gb : B.RailB → Matrix S S ℂ) : Prop :=
  let r := (B.s : ℝ)^(-2000000 : ℤ) * Nat.card S
  let h := -(D ^ (0.9 : ℝ))
  ∃ (Aux : Type) (_ : Fintype Aux) (_ : DecidableEq Aux)
      (g₀ g₁ g₂ : Coord (Slots B Aux) S ℂ),
    (∀ x, Near r h (g₁.change g₀ (ga x))
      (Matrix.diagonal (fun i => ∏ j, a (i.1 j) ^ (x j).val))) ∧
    (∀ y, Near r h (g₂.change g₁ (gb y))
      (Matrix.diagonal (fun i => ∏ j, a (i.2.1 j) ^ (y j).val)))
public def Save (ga : B.RailA → Matrix S S ℂ) (gb : B.RailB → Matrix S S ℂ) : Prop :=
  (∀ x, MatSmall ((B.s : ℝ)^200 * D) (ga x)) ∧
  (∀ y, MatSmall ((B.s : ℝ)^200 * D) (gb y)) ∧
  Braid.CleanNear B.s B.n B.payloadA B.N
    ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card S) (-((B.s : ℝ)^2000000 * D)) ga gb
end
open Filter
public def NoApprox : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Board, B.s = s → B.Valid →
    ∀ a : ZMod B.n → ℂ, Function.Injective a → (∀ z, ‖a z‖ = 1) →
    ∀ᶠ D : ℝ in atTop, ∀ (S : Type) [Fintype S] [Nonempty S],
      logCard S ≤ D ^ (0.0001 : ℝ) →
      ∀ (A : B.RailA → Matrix S S qbar) (C : B.RailB → Matrix S S qbar),
      affineHeight (fun i : B.RailA × S × S => A i.1 i.2.1 i.2.2) ≤ (B.s : ℝ)^100 * D →
      affineHeight (fun i : B.RailB × S × S => C i.1 i.2.1 i.2.2) ≤ (B.s : ℝ)^100 * D →
      Reference B a D (fun x => (A x).map (↑)) (fun y => (C y).map (↑)) →
      ¬ Often (1 / B.s) (fun σ => Save B D
        (fun x => (A x).map (fun z => (σ z : ℂ))) (fun y => (C y).map (fun z => (σ z : ℂ))))
end OAI.NumberTheory.Transcendence.Exponential.Readout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Filter Arith
public def Admits {B : Board} (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F)
    (q : ℕ) [NeZero q] (C f : ℕ) : Prop :=
  (∃ κ : (ZMod q)ˣ, S.Activates κ) ∧
  ∃ P : B.Packet q Γ, P.F.card = f ∧
    (∀ x, Often (C : ℝ)⁻¹ fun σ => ∃ h : σ ∈ Γ, P.Good ⟨σ, h⟩ x) ∧
    ∀ σ : Γ, ∃ τ : (ZMod q)ˣ, ∀ x,
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.d 1 x) (P.d σ x) ∧
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.b 1 x) (P.b σ x)
public def NoPacket : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (C : ℕ),
    ∃ᶠ s : ℕ in atTop,
      ∀ (B : Board), B.s = s → ∀ e d d', B.Model C e d d' →
      ∀ (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F), Γ ≤ GK S.K →
      (∀ p : Nat.Primes, Real.log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) →
        (E →+* ℚ_[p]) → Admits S Γ hF p C (e * d')) → False
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Probes ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
variable {k : Type} [Field k] {l : ℕ}
public structure Good (z : Coord ι ν → k) : Prop where
  d_ne : aeval z H.d ≠ 0
  unit : IsUnit (H.c.map (aeval z))
  surj : Function.Surjective (vecMul · (bFrame H.fstLane (H.c.map (aeval z))))
public def pointRow {α : Type*} (J : ℕ) (z : Coord ι ν → k) :
    (α → k) →ₗ[k] (α × Mon (Coord ι ν) J → k) where
  toFun v im := v im.1 * evalVec J z im.2
  map_add' v w := by funext; exact add_mul ..
  map_smul' c v := by funext; exact mul_assoc ..
omit [Fintype ι] [DecidableEq ι] [Fintype ν] in
lemma pointRow_apply {α : Type*} (z : Coord ι ν → k) (v : α → k) (i : α)
    (m : Mon (Coord ι ν) J) :
    pointRow J z v (i,m) = v i * evalVec J z m := rfl
public structure Sample (pt : Mon (Coord ι ν) J → Coord ι ν → k) : Prop where
  good (j) : H.Good (pt j)
  basis : ∃ b : Module.Basis (Mon (Coord ι ν) J) k (Mon (Coord ι ν) J → k),
    ∀ j, b j = evalVec J (pt j)
variable {pt : Mon (Coord ι ν) J → Coord ι ν → k} {z : Coord ι ν → k}
lemma Sample.expand {α : Type*} {H : Witness G x y} (hs : H.Sample pt)
    (r : α × Mon (Coord ι ν) J → k) :
    ∃ v : Mon (Coord ι ν) J → α → k, ∑ j, pointRow J (pt j) (v j) = r := by
  obtain ⟨b,hb⟩ := hs.basis
  refine ⟨fun j i => b.repr (fun m => r (i,m)) j, ?_⟩
  funext im
  rcases im with ⟨i,m⟩
  rw [Finset.sum_apply]
  simp only [pointRow_apply, ← hb]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    using congrFun (b.sum_repr (fun m => r (i,m))) m
public def chiSet (J N : ℕ) : Finset (H.Space J N) :=
  {none} ×ˢ Finset.univ
lemma card_chiSet :
    (H.chiSet J N).card =
    H.e * Fintype.card (Mon (Coord ι ν) (H.deg J N)) := by
  simp [chiSet, Track]
public def pullA (J N l : ℕ) :
    (H.Space J N → k) →ₗ[k] (H.ArgA J → k) :=
  vecMulLinear <| (H.matA J N l).map (Int.castRingHom k)
public def pullB (J N l : ℕ) :
    (H.Space J N → k) →ₗ[k] (H.ArgB J → k) :=
  vecMulLinear <| (H.matB J N l).map (Int.castRingHom k)
lemma pullB_zero (r : H.Space J N → k) (h : ∀ w, w ∉ H.chiSet J N → r w = 0) :
    H.pullB J N l r = 0 := by
  funext p
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : w ∈ H.chiSet J N
  · rcases w with ⟨t,a⟩
    simp [chiSet] at hw
    subst t
    exact mul_eq_zero_of_right _ (Int.cast_zero)
  · exact mul_eq_zero_of_left (h w hw) _
public def Reachable (N l : ℕ) (u : H.ArgA J → k) : Prop :=
  ∃ r, (∀ w, w ∉ H.chiSet J N → r w = 0) ∧ H.pullA J N l r = u
public def defect (z : Coord ι ν → k) : (Fin (H.e+1) → k) →ₗ[k] k where
  toFun v := v (Fin.last _) - ((v ∘ Fin.castSucc) ⬝ᵥ (aeval z ∘ H.u)) / aeval z H.d
  map_add' v w := by
    rw [Pi.add_apply, show (v+w) ∘ Fin.castSucc = v ∘ Fin.castSucc + w ∘ Fin.castSucc from rfl,
      add_dotProduct, add_div]
    ring
  map_smul' c v := by
    rw [Pi.smul_apply, show (c • v) ∘ Fin.castSucc = c • (v ∘ Fin.castSucc) from rfl,
      smul_dotProduct]
    simp only [smul_eq_mul, RingHom.id_apply]
    ring
private lemma findRow (hz : H.Good z) (N l : ℕ) (w : Fin H.e → k) :
    ∃ b, (aeval z H.d ^ (N-l+1)) • (b ᵥ* (H.c.map (aeval z) ^ l)) = w := by
  obtain ⟨b,hb⟩ := vecMul_surjective_iff_isUnit.mpr (hz.unit.pow l)
    ((aeval z H.d ^ (N-l+1))⁻¹ • w)
  beta_reduce at hb
  exact ⟨b, by rw [hb, smul_inv_smul₀ (pow_ne_zero _ hz.d_ne)]⟩
lemma reachable_of_defect (J : ℕ) (hz : H.Good z) (hl : l ≤ N)
    (v : Fin (H.e+1) → k) (h : H.defect z v = 0) :
    H.Reachable N l (pointRow J z v) := by
  obtain ⟨b,hb⟩ := H.findRow hz N l (v ∘ Fin.castSucc)
  refine ⟨H.tagRow (H.probe z b) 0 0, ?_, ?_⟩
  · rintro ⟨(_|j|j),p⟩ hw
    · simp [chiSet] at hw
    all_goals rfl
  · funext p
    rcases p with ⟨i,m⟩
    rw [pullA, vecMulLinear_apply, row_matA, probe_dot_column _ hl, pointRow_apply]
    simp only [Pi.zero_apply, zero_dotProduct, ite_self, Finset.sum_const_zero, add_zero]
    congr 1
    apply (mul_right_cancel₀ hz.d_ne)
    have HH : (v ∘ Fin.castSucc) ⬝ᵥ (aeval z ∘ H.seed i) = v i * aeval z H.d := by
      induction i using Fin.lastCases with
      | last => rw [seed_top]; exact ((eq_div_iff hz.d_ne).mp (sub_eq_zero.mp h)).symm
      | cast j => rw [aeval_seed_low, dotProduct_single]; rfl
    rw [← HH, ← hb, smul_dotProduct, smul_eq_mul, pow_succ]
    ring
public def topLane : Fin (H.e+1) → k := Pi.single (Fin.last _) 1
lemma defect_topLane : H.defect z H.topLane = 1 := by
  have hc : H.topLane ∘ Fin.castSucc = (0 : Fin H.e → k) := by
    funext j
    simp [topLane]
  change (_ : k) - (_ : k) = _
  rw [hc, zero_dotProduct, zero_div, sub_zero, topLane, Pi.single_eq_same]
private lemma defect_single (i : Fin H.e) :
    H.defect z (Pi.single i.castSucc 1) = -(aeval z (H.u i) / aeval z H.d) := by
  have hc : (Pi.single i.castSucc 1) ∘ Fin.castSucc = (Pi.single i 1 : Fin H.e → k) := by
    funext j
    simp [Pi.single_apply]
  change (_ : k) - (_ : k) = _
  rw [hc, single_dotProduct, one_mul]
  simp
public def oblique (z : Coord ι ν → k) (i : Fin H.e) : Fin (H.e+1) → k :=
  Pi.single i.castSucc 1 + (aeval z (H.u i) / aeval z H.d) • H.topLane
lemma reachable_oblique (J : ℕ) (hz : H.Good z) (hl : l ≤ N) (i : Fin H.e) :
    H.Reachable N l (pointRow J z (H.oblique z i)) := by
  apply H.reachable_of_defect J hz hl
  rw [oblique, map_add, defect_single, map_smul, defect_topLane, smul_eq_mul, mul_one,
      neg_add_cancel]
lemma reachable_shift (J N : ℕ) (i : Fin H.e) {z z' : Coord ι ν → k} (hz' : H.Good z')
    (h : aeval z (H.u i) / aeval z H.d ≠ aeval z' (H.u i) / aeval z' H.d) :
    ∃ a : k, ∀ l ≤ N, H.Reachable N l
      (pointRow J z' H.topLane + a • pointRow J z' (H.oblique z i)) := by
  have hn : H.defect z' (H.oblique z i) ≠ 0 := by
    rw [oblique, map_add, defect_single, map_smul, defect_topLane, smul_eq_mul,
      mul_one, add_comm, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr h
  use -(H.defect z' (H.oblique z i))⁻¹
  intro l hl
  rw [← map_smul, ← map_add]
  apply H.reachable_of_defect J hz' hl
  rw [map_add, defect_topLane, map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hn]
  exact add_neg_cancel 1
lemma reachable_fill (hs : H.Sample pt) (hl : l ≤ N) (r : H.ArgA J → k) :
    ∃ t : Mon (Coord ι ν) J → k,
      H.Reachable N l (r - ∑ j, t j • pointRow J (pt j) H.topLane) := by
  obtain ⟨v,rfl⟩ := hs.expand r
  let t j := H.defect (pt j) (v j)
  refine ⟨t, ?_⟩
  rw [← Finset.sum_sub_distrib]
  have hp (j) :
      H.Reachable N l (pointRow J (pt j) (v j) - t j • pointRow J (pt j) H.topLane) := by
    rw [← map_smul, ← map_sub]
    apply H.reachable_of_defect J (hs.good j) hl
    rw [map_sub, map_smul, defect_topLane, smul_eq_mul, mul_one, sub_self]
  choose u hu he using hp
  refine ⟨∑ j, u j, ?_, by simp only [map_sum, he]⟩
  intro w hw
  simp only [Finset.sum_apply, hu _ _ hw, Finset.sum_const_zero]
private lemma pull_top (J : ℕ) (hz : H.Good z) (hl : l ≤ N) :
    pointRow J z H.topLane ∈ LinearMap.range (H.pullA J N l) := by
  have := H.e_pos
  let j : Fin H.e := ⟨H.e-1, by omega⟩
  obtain ⟨b,hb⟩ := H.findRow hz N l (fun _ => 1)
  refine ⟨H.tagRow 0 (Pi.single j (H.probe z b)) 0, ?_⟩
  funext p
  rcases p with ⟨i,m⟩
  rw [pullA, vecMulLinear_apply, row_matA, zero_dotProduct, zero_add, pointRow_apply,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, topLane]
    induction i using Fin.lastCases with
    | last =>
      have hd : H.diff (Fin.last _) j = 0 := Fin.ext (by simp [diff, j])
      rw [Fin.val_last, if_pos j.isLt, hd, probe_dot_zero _ hl, Pi.single_eq_same]
      exact congrArg (· * evalVec J z m) (congrFun hb H.fstLane)
    | cast i =>
      rw [if_neg (by simp [j]; omega)]
      simp
  · intro i _ h
    rw [Pi.single_eq_of_ne h, zero_dotProduct, ite_self]
lemma surj_pullA (hs : H.Sample pt) (hl : l ≤ N) :
    Function.Surjective (H.pullA (k:=k) J N l) := by
  intro r
  obtain ⟨t,v,-,hv⟩ := H.reachable_fill hs hl r
  change r ∈ LinearMap.range (H.pullA J N l)
  rw [← (eq_sub_iff_add_eq.mp hv)]
  exact add_mem (LinearMap.mem_range_self _ _) (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (H.pull_top J (hs.good j) hl))
private lemma solveShifted {e : ℕ} (i : Fin e) {C : Matrix (Fin e) (Fin e) k}
    (hc : IsUnit C) (hf : Function.Surjective (vecMul · (bFrame i C)))
    (l : ℕ) (v : Fin (2*e) → k) :
    ∃ p q : Fin e → k, ∀ a,
      -((l+a.val : ℕ) : k) * ((p ᵥ* (C ^ (l+a.val))) i) +
        (q ᵥ* (C ^ (l+a.val))) i = v a := by
  obtain ⟨w,hw⟩ := hf v
  let p₀ := w ∘ Sum.inr
  let q₀ := w ∘ Sum.inl
  obtain ⟨p,hp⟩ := vecMul_surjective_iff_isUnit.mpr (hc.pow l) p₀
  obtain ⟨q,hq⟩ := vecMul_surjective_iff_isUnit.mpr (hc.pow l) (q₀ + (l:k) • p₀)
  beta_reduce at hp hq hw
  refine ⟨p,q,fun a => ?_⟩
  have hv : (q₀ ᵥ* (C ^ a.val)) i + (- (a.val:k)) * ((p₀ ᵥ* (C ^ a.val)) i) = v a := by
    rw [← hw]
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, bFrame, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
  rw [pow_add, ← vecMul_vecMul, hp, ← vecMul_vecMul, hq, add_vecMul, smul_vecMul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Nat.cast_add, ← hv]
  ring
private lemma pullB_point (J : ℕ) (hz : H.Good z)
    (hl : ∀ a : Fin (2*H.e), l+a.val ≤ N) (v : Fin (2*H.e) → Fin H.e → k) :
    ∃ u, ∀ a, H.pullB J N (l+a.val) u = pointRow J z (v a) := by
  choose p q hpq using fun i =>
    solveShifted H.fstLane hz.unit hz.surj l
      (fun a => v a i / (aeval z H.d ^ (N-(l+a.val)+1)))
  refine ⟨H.tagRow 0 (fun i => H.probe z (p i)) (fun i => H.probe z (q i)), ?_⟩
  intro a
  funext im
  rcases im with ⟨i,m⟩
  rw [pullB, vecMulLinear_apply, row_matB, probe_dot_zero _ (hl a), probe_dot_zero _ (hl a),
    pointRow_apply, ← (eq_div_iff (pow_ne_zero _ hz.d_ne)).mp (hpq i a)]
  ring
lemma surj_pullB (hs : H.Sample pt) (hl : ∀ a : Fin (2*H.e), l+a.val ≤ N)
    (r : Fin (2*H.e) → H.ArgB J → k) :
    ∃ u, ∀ a, H.pullB J N (l+a.val) u = r a := by
  choose v hv using fun a => hs.expand (r a)
  choose u hu using fun j => H.pullB_point J (hs.good j) hl (fun a => v a j)
  refine ⟨∑ j, u j, fun a => ?_⟩
  rw [map_sum, ← hv]
  exact Finset.sum_congr rfl (fun j _ => hu j a)
public def frameIndex : Fin (2*H.e) ≃ (Fin H.e ⊕ Fin H.e) :=
  Fintype.equivOfCardEq (by simp [two_mul])
public def frameDet : MvPolynomial (Coord ι ν) ℤ :=
  ((bFrame H.fstLane H.c).submatrix H.frameIndex id).det
public def goodPoly : MvPolynomial (Coord ι ν) ℤ :=
  H.d * H.c.det * H.frameDet
lemma aeval_frameDet :
    aeval z H.frameDet =
      ((bFrame H.fstLane (H.c.map (aeval z))).submatrix H.frameIndex id).det := by
  let f := (aeval z (R:=ℤ)).toRingHom
  rw [show bFrame H.fstLane (H.c.map (aeval z)) = _ from bFrame_map _ _ f]
  exact RingHom.map_det f _
lemma goodPoly_ne : H.goodPoly ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (fun e => H.d_ne (by rw [e, map_zero])) H.det_ne)
  suffices aeval x H.frameDet ≠ 0 from fun e => this (by rw [e, map_zero])
  rw [aeval_frameDet, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← mulVec_surjective_iff_isUnit]
  intro r
  obtain ⟨v,hv⟩ := H.frame.surjective (r ∘ H.frameIndex.symm)
  refine ⟨v, funext fun i => ?_⟩
  exact (congrFun hv (H.frameIndex i)).trans (by simp)
lemma good_of_aeval_ne (h : aeval z H.goodPoly ≠ 0) : H.Good z := by
  have hdet : aeval z H.c.det = (H.c.map (aeval z)).det :=
    RingHom.map_det (aeval z (R:=ℤ)).toRingHom H.c
  rw [goodPoly, map_mul, map_mul, hdet, aeval_frameDet] at h
  obtain ⟨h,hf⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hd,hc⟩ := mul_ne_zero_iff.mp h
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det] at hc hf
  refine ⟨hd,hc,?_⟩
  intro r
  obtain ⟨b,hb⟩ := vecMul_surjective_iff_isUnit.mpr hf r
  refine ⟨b ∘ H.frameIndex.symm, Eq.trans ?_ hb⟩
  funext i
  simp only [vecMul, dotProduct, Function.comp_apply, submatrix_apply, id_eq]
  rw [← H.frameIndex.sum_comp]
  simp
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Schedule ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction Probe Filter
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
public abbrev Island := Option (Fin (2*H.e))
public abbrev Lane (i : H.Island) := Fin (i.elim (H.e+1) (fun _ => H.e))
public abbrev Key (_H : Witness G x y) (J : ℕ) := Mon (Coord ι ν) J
public abbrev Arg (J : ℕ) (i : H.Island) := H.Lane i × H.Key J
public structure Schedule where
  s : ℕ
  b : ℕ
  L : ℕ
  stride : ℕ
  [nz_s : NeZero s]
  [nz_b : NeZero b]
  [nz_L : NeZero L]
  [nz_stride : NeZero stride]
  J : ℕ
  N : ℕ
  le : L * stride + 2*H.e ≤ N
public def mat (J N l : ℕ) (i : H.Island) : Matrix (H.Space J N) (H.Arg J i) ℤ :=
  match i with
  | none => H.matA J N l
  | some _ => H.matB J N l
variable {H}
namespace Schedule
public noncomputable instance _inst_e4eb_nz_s_1 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI.NumberTheory.Transcendence.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.s := @_root_.OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness.Schedule.nz_s
public noncomputable instance _inst_e4eb_nz_b_2 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI.NumberTheory.Transcendence.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.b := @_root_.OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness.Schedule.nz_b
public noncomputable instance _inst_e4eb_nz_L_3 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI.NumberTheory.Transcendence.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.L := @_root_.OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness.Schedule.nz_L
public noncomputable instance _inst_e4eb_nz_stride_4 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI.NumberTheory.Transcendence.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.stride := @_root_.OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness.Schedule.nz_stride
variable (S : H.Schedule)
public def time (i : H.Island) (k : Fin S.L) : ℕ :=
  k.val * S.stride + i.elim 0 (fun a => a.val + 1)
lemma time_le (i : H.Island) (k : Fin S.L) : S.time i k ≤ S.N := by
  apply le_trans _ S.le
  unfold time
  apply Nat.add_le_add (Nat.mul_le_mul_right _ k.isLt.le)
  cases i with
  | none => exact Nat.zero_le _
  | some a => exact a.isLt
lemma time_some (a : Fin (2*H.e)) (k : Fin S.L) :
    S.time (some a) k = (S.time none k + 1) + a.val := by
  simp [time]; omega
public abbrev board [DecidableEq ν] : Board where
  s := S.s
  b := S.b
  n := 1
  m := 1
  U := 1
  L := S.L
  stride := S.stride
  ib := 2*H.e
  r := 1
  c := 1
  I := H.Arg S.J
  W := H.Space S.J S.N
  M := H.Key S.J
  T i k := H.mat S.J S.N (S.time i k) i
  nz_ib := ⟨(Nat.mul_pos (by decide) H.e_pos).ne'⟩
  neI i := by
    have hl : 0 < i.elim (H.e+1) (fun _ => H.e) := by
      cases i
      · exact Nat.zero_lt_succ _
      · exact H.e_pos
    exact ⟨⟨⟨0,hl⟩,0⟩⟩
end Schedule
variable (H)
section Height
open scoped MvPolynomialNorm
private lemma column_bound {B : ℝ} (hb : 0 ≤ B)
    (hd : ‖H.d‖ ≤ B)
    (hc : ∀ i, ∑ j, ‖H.c i j‖ ≤ B)
    (hs : ∀ i j, ‖H.seed i j‖ ≤ B)
    {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : H.Key J) (p : H.Track J N) :
    ‖H.column N l i m p‖ ≤ B ^ (N+1) := by
  have hrun (k : ℕ) (r : Fin H.e) :
      ‖((H.c ^ k) *ᵥ H.seed i) r‖ ≤ B ^ (k+1) := by
    induction k generalizing r with
    | zero => simpa using hs i r
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ' B]
      apply le_trans _ (mul_le_mul_of_nonneg_right (hc r) (by positivity))
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _)))
  rw [column, coeffVec_apply, runP]
  refine (MvPolynomial.norm_coeff_le ..).trans ((norm_mul_le ..).trans ?_)
  rw [norm_monomial, norm_one, one_mul, show N+1 = (N-l)+(l+1) by omega, pow_add]
  exact (norm_mul_le ..).trans (mul_le_mul
    ((norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hd _))
    (hrun _ _) (norm_nonneg _) (by positivity))
private lemma mat_bound_of_column {B : ℝ} (hb : 0 ≤ B) (l : ℕ)
    (h : ∀ i (m : H.Key J) p, ‖H.column N l i m p‖ ≤ B)
    (i : H.Island) (w : H.Space J N) (j : H.Arg J i) :
    ‖H.mat J N l i w j‖ ≤ ((l:ℝ)+1) * B := by
  have h0 : ‖(0:ℤ)‖ ≤ ((l:ℝ)+1) * B := by rw [norm_zero]; positivity
  have hle : B ≤ ((l:ℝ)+1) * B := le_mul_of_one_le_left hb (by simp)
  cases i with
  | none =>
    change ‖H.matA J N l w j‖ ≤ _
    rcases w with ⟨(_|r|r),p⟩
    · exact (h _ _ _).trans hle
    · change ‖(if r.val < j.1.val then H.column N l (H.diff j.1 r) j.2 else 0) p‖ ≤ _
      split
      · exact (h _ _ _).trans hle
      · exact h0
    · exact h0
  | some a =>
    change ‖H.matB J N l w j‖ ≤ _
    rcases w with ⟨(_|r|r),p⟩
    · exact h0
    · let a' : Fin H.e := j.1
      change ‖Pi.single (M := fun _ : Fin H.e => H.Track J N → ℤ)
        a' ((-(l : ℤ)) • H.column N l 0 j.2) r p‖ ≤ _
      erw [Pi.single_apply]
      split
      · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Int.norm_natCast]
        exact mul_le_mul (by simp) (h _ _ _) (norm_nonneg _) (by positivity)
      · exact h0
    · let a' : Fin H.e := j.1
      change ‖Pi.single (M := fun _ : Fin H.e => H.Track J N → ℤ) a' (H.column N l 0 j.2) r p‖ ≤ _
      erw [Pi.single_apply]
      split
      · exact (h _ _ _).trans hle
      · exact h0
lemma exists_mat_bound :
    ∃ A : ℕ, ∀ J N l, l ≤ N → ∀ i w j,
      |(H.mat J N l i w j : ℝ)| ≤ Real.exp (↑((N+1)*A) : ℝ) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => ∑ j, ‖H.c i j‖)).bddAbove
  obtain ⟨s,hs⟩ := (Set.finite_range (fun ij : Fin (H.e+1) × Fin H.e => ‖H.seed ij.1 ij.2‖)).bddAbove
  obtain ⟨a,ha⟩ := exists_nat_ge (max ‖H.d‖ (max c s))
  have hb := ha.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  use 1+a
  intro J N l hl i w j
  rw [← Int.norm_eq_abs]
  refine (H.mat_bound_of_column (by positivity) l
    (H.column_bound (Real.exp_pos a).le ((le_max_left ..).trans hb)
      (fun i => (hc ⟨i,rfl⟩).trans ((le_max_of_le_right (le_max_left ..)).trans hb))
      (fun i j => (hs ⟨(i,j),rfl⟩).trans ((le_max_of_le_right (le_max_right ..)).trans hb))
      hl) i w j).trans ?_
  · rw [mul_add, mul_one, Nat.cast_add, Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.add_one_le_exp l).trans
      (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ_of_le hl))
end Height
private lemma choose_diff (n k b : ℕ) :
    (n+1) * ((n+b).choose k - n.choose k) ≤ (n+b).choose k * k * b := by
  cases k with
  | zero => simp
  | succ k =>
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, mul_add _ b 1, mul_one, add_comm (_ * b)]
      have h : (n+b+1).choose (k+1) - n.choose (k+1) =
          (n+b).choose k + ((n+b).choose (k+1) - n.choose (k+1)) := by
        rw [Nat.choose_succ_succ, Nat.add_sub_assoc]
        exact Nat.choose_le_choose _ (Nat.le_add_right ..)
      rw [h, mul_add]
      apply Nat.add_le_add
      · rw [← Nat.add_one_mul_choose_eq]
        exact Nat.mul_le_mul_right _ (by omega)
      · exact ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.choose_le_choose _ (Nat.le_succ _))))
private lemma choose_gap {n k b c : ℕ} (h : k * b * (c+1) ≤ n+1) :
    ((n+b).choose k - n.choose k) * c ≤ n.choose k := by
  have h1 : ((n+b).choose k - n.choose k) * (c+1) ≤ (n+b).choose k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ (choose_diff n k b)).trans ?_
    rw [mul_assoc _ k b, mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans_eq (mul_comm ..)
  rw [mul_add, mul_one] at h1
  omega
public def Grows (f : ℕ → ℕ) : Prop := ∃ A : ℕ, ∀ᶠ s in atTop, f s ≤ s^A
namespace Grows
lemma const (c : ℕ) : Grows (fun _ => c) :=
  ⟨1, (eventually_ge_atTop c).mono (by simp)⟩
lemma base : Grows (fun s => s) := ⟨1, by simp⟩
variable {f g : ℕ → ℕ}
lemma mono (hf : Grows f) (h : ∀ s, g s ≤ f s) : Grows g :=
  let ⟨A,hf⟩ := hf
  ⟨A,hf.mono fun s => le_trans (h s)⟩
lemma max' (hf : Grows f) (hg : Grows g) : Grows (fun s => max (f s) (g s)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use max a b
  filter_upwards [ha,hb,eventually_ge_atTop 1] with s hs ht hp
  exact max_le (hs.trans (Nat.pow_le_pow_right hp (le_max_left ..)))
    (ht.trans (Nat.pow_le_pow_right hp (le_max_right ..)))
lemma mul (hf : Grows f) (hg : Grows g) : Grows (fun s => f s * g s) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use a+b
  filter_upwards [ha,hb] with s hs ht
  rw [pow_add]
  exact Nat.mul_le_mul hs ht
lemma add (hf : Grows f) (hg : Grows g) : Grows (fun s => f s + g s) :=
  ((const 2).mul (hf.max' hg)).mono (by intro s; omega)
lemma pow (hf : Grows f) (k : ℕ) : Grows (fun s => f s ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf
lemma cardMon (hf : Grows f) (σ : Type) [Fintype σ] :
    Grows (fun s => Fintype.card (Mon σ (f s))) :=
  ((hf.add (const 1)).pow (Fintype.card σ)).mono fun _ => Mon.card_le ..
end Grows
private lemma pow_lt_exp (C : ℕ) : ∀ᶠ s : ℕ in atTop, ((s ^ C : ℕ) : ℝ) < Real.exp s := by
  have h := (Real.tendsto_exp_div_pow_atTop C).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with s hs hp
  rw [Function.comp_apply, lt_div_iff₀ (by positivity), one_mul] at hs
  rwa [Nat.cast_pow]
variable [DecidableEq ν]
public abbrev dim (_H : Witness G x y) (J : ℕ) := Fintype.card (Mon (Coord ι ν) J)
private lemma boardModel (S : H.Schedule) (C : ℕ)
    (he : H.e ≤ C)
    (hL : S.L = S.board.s ^ 100000000) (hl : S.L ≤ S.b)
    (hs : 10^1000 ≤ S.stride) (hs' : S.stride ≤ S.b) (hb : S.b ≤ S.s ^ C)
    (hg : Fintype.card (Coord ι ν) * ((S.N+1)*H.dBase) * (S.s^100 + 1) ≤ S.J)
    (hw : (2*H.e^2+H.e) * H.dim (H.deg S.J S.N) ≤ S.b)
    (ht : ∀ l ≤ S.N, ∀ i w j, |(H.mat S.J S.N l i w j : ℝ)| ≤ Real.exp S.b) :
    S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) := by
  have hc : Nat.card S.board.W = (2*H.e^2+H.e) * H.dim (H.deg S.J S.N) := by
    change Nat.card (H.Space S.J S.N) = _
    simp [Space, Track, Nat.card_eq_fintype_card, dim]
    ring
  refine {
    e_pos := H.e_pos
    e_le := he
    d_le := ?_
    d_gap := ?_
    b_low := hL.ge.trans hl
    b_high := hb
    L_eq := hL
    stride_low := hs
    stride_high := hs'
    ib_eq := rfl
    card_M := Nat.card_eq_fintype_card
    card_W := hc
    card_A := ?_
    card_B := ?_
    width := hc.le.trans hw
    T_le := fun i k => ht _ (S.time_le i k) i
  }
  · unfold dim deg
    rw [Mon.card, Mon.card]
    exact Nat.choose_le_choose _ (by omega)
  · unfold dim deg
    rw [Mon.card, Mon.card, add_right_comm S.J]
    exact choose_gap (hg.trans (by omega))
  · change Nat.card (H.ArgA _) = _
    simp [ArgA, Nat.card_eq_fintype_card, dim]
  · intro i
    change Nat.card (H.ArgB _) = _
    simp [ArgB, Nat.card_eq_fintype_card, dim]
private lemma exists_schedule_aux (stride : ℕ) (hp : 0 < stride) (hs : 10^1000 ≤ stride)
    (L : ℕ → ℕ) (hl : Grows L) (hLp : ∀ s, 0 < s → 0 < L s)
    (hL : ∀ s, L s = s ^ 100000000)
    (D : ℕ) (r : ℕ → ℕ) (hr : ∀ f, Grows f → Grows (fun s => r (f s))) :
    ∃ C, D ≤ C ∧ ∀ᶠ s in atTop, ∃ S : H.Schedule,
      S.board.s = s ∧ S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) ∧
      r S.J ≤ S.b ∧ (S.b:ℝ) < Real.exp s := by
  obtain ⟨A,ha⟩ := H.exists_mat_bound
  let N s := L s * stride + 2*H.e
  let delta s := (N s + 1) * H.dBase
  let J s := Fintype.card (Coord ι ν) * delta s * (s ^ 100 + 1)
  let width s := (2*H.e^2+H.e) * H.dim (H.deg (J s) (N s))
  have hn : Grows N := (hl.mul (.const _)).add (.const _)
  have hd : Grows delta := (hn.add (.const _)).mul (.const _)
  have hj : Grows J :=
    ((Grows.const _).mul hd).mul ((Grows.base.pow _).add (.const _))
  have hw : Grows width :=
    (Grows.const _).mul ((hj.add hd).cardMon (Coord ι ν))
  obtain ⟨a,hbudget⟩ :=
    (hl.max' (.const stride)).max' (((hn.add (.const 1)).mul (.const A)).max'
      (hw.max' (hr J hj)))
  let C := max a (max D H.e)
  refine ⟨C, le_max_of_le_right (le_max_left ..), ?_⟩
  filter_upwards [hbudget, eventually_gt_atTop 0, pow_lt_exp a] with s hbud sp hbin
  simp only [max_le_iff] at hbud
  obtain ⟨⟨hbl,hbs⟩,hbA,hbw,hbr⟩ := hbud
  let S : H.Schedule := {
    s := s
    b := s^a
    L := L s
    stride := stride
    nz_s := ⟨sp.ne'⟩
    nz_b := ⟨(pow_pos sp a).ne'⟩
    nz_L := ⟨(hLp _ sp).ne'⟩
    nz_stride := ⟨hp.ne'⟩
    J := J s
    N := N s
    le := le_rfl
  }
  refine ⟨S,rfl,?_,hbr,hbin⟩
  apply H.boardModel S C (le_max_of_le_right (le_max_right ..)) (hL S.board.s) hbl hs hbs
    (Nat.pow_le_pow_right sp (le_max_left ..)) le_rfl hbw
  intro l hl i w j
  exact (ha _ _ _ hl i w j).trans
    (Real.exp_le_exp.mpr (Nat.cast_le.mpr hbA))
lemma exists_schedule (D : ℕ) (r : ℕ → ℕ)
    (hr : ∀ f, Grows f → Grows (fun s => r (f s))) :
    ∃ C, D ≤ C ∧ ∀ᶠ s in atTop, ∃ S : H.Schedule,
      S.board.s = s ∧ S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) ∧
      r S.J ≤ S.b ∧ (S.b:ℝ) < Real.exp s :=
  H.exists_schedule_aux (10^1000) (pow_pos (by decide) _) le_rfl
    (fun s => s ^ 100000000) (Grows.base.pow _) (fun _ hs => pow_pos hs _) (fun _ => rfl)
    D r hr
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}
section Graded
variable [CommSemiring R]
lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))
lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb
lemma totalDegree_coeff_monoEval_le {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    (coeff n (monoEval m f)).totalDegree ≤ m.degree * d :=
  coeff_monoEval_graded (fun m a => totalDegree a ≤ m.degree * d)
    (by simp) (by simp)
    (fun ha hb => (totalDegree_add ..).trans (max_le ha hb))
    (fun ha hb => by rw [map_add, add_mul]; exact (totalDegree_mul ..).trans (add_le_add ha hb))
    (fun i n => by simpa using hf i n) m n
lemma totalDegree_subMat_le (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d) (i j) :
    (subMat out inp f i j).totalDegree ≤ (out i).degree * d :=
  totalDegree_coeff_monoEval_le hf _ _
lemma totalDegree_affMat_le [Fintype σ] {k : ℕ}
    {M : Matrix τ σ (MvPolynomial υ R)} {b : τ → MvPolynomial υ R}
    (hM : ∀ i j, (M i j).totalDegree ≤ k)
    (hb : ∀ i, (b i).totalDegree ≤ k)
    (m : Mon τ d) (n : Mon σ d) :
    (affMat d M b m n).totalDegree ≤ d * k :=
  (totalDegree_subMat_le Mon.val Mon.val (f := affine M b)
    (fun i => coeff_affine_prop (fun a => totalDegree a ≤ k) (by simp) (hM i) (hb i)) m n).trans
    (Nat.mul_le_mul_right k m.le)
end Graded
section Seminorm
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}
lemma seminorm_coeff_monoEval_nonarch_le (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 0 ≤ B) {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, v (coeff n (f i)) ≤ B)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add, pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n
lemma seminorm_affMat_nonarch_le [Fintype σ] (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, v (M i j) ≤ B) (hb : ∀ i, v (b i) ≤ B)
    (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)
open scoped NNReal
lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl
lemma sum_le_l1 (v : F) (r : σ → ℝ≥0) [Fintype I]
    {idx : I → σ →₀ ℕ} (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) ≤ l1 v r p := by
  classical
  let s := Finset.univ.image idx
  rw [l1_apply_of_support_subset v r (show p.support ⊆ s ∪ p.support from Finset.subset_union_right)]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => mul_nonneg (apply_nonneg ..) (radiusWeight_nonneg ..)))
  rw [Finset.sum_image hi.injOn]
lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩
lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))
lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)
lemma sum_seminorm_subMat_le [Fintype J] (h1 : v 1 ≤ 1)
    {f : τ → MvPolynomial σ R}
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} (hf : ∀ i, l1 v r (f i) ≤ s i)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, v (subMat out inp f i j) * radiusWeight r (inp j) ≤ radiusWeight s (out i) :=
  (sum_le_l1 v r hi (monoEval (out i) f)).trans
    (seminorm_monoEval_le (by simpa) hf (out i))
lemma sum_seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j) * r j) + v (b i) ≤ s i) (m : Mon τ d) :
    ∑ n, v (affMat d M b m n) * radiusWeight r n.val ≤ radiusWeight s m.val :=
  sum_seminorm_subMat_le h1 (f := affine M b)
    (by simpa only [l1_affine] using h) Mon.val Mon.val_injective m
lemma seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j)) + v (b i) ≤ B) (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (coeff_le_l1 v n.val (monoEval m.val (affine M b))).trans <|
    (seminorm_monoEval_le_pow (by simpa) (zero_le_one.trans hB)
      (fun i => by simpa [l1_affine] using h i) _).trans
      (pow_le_pow_right₀ hB m.le)
end Seminorm
section Norm
variable [SeminormedCommRing R]
lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]
lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp
lemma sum_norm_coeff_le [Fintype I] {idx : I → σ →₀ ℕ}
    (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, ‖coeff (idx i) p‖ ≤ ‖p‖ := by
  rw [norm_eq_l1]
  simpa using sum_le_l1 (SeminormedRing.toRingSeminorm R) 1 hi p
lemma sum_norm_coeffVec_le [Finite σ] (d : ℕ) (p : MvPolynomial σ R) :
    ∑ m, ‖coeffVec d p m‖ ≤ ‖p‖ :=
  sum_norm_coeff_le Mon.val_injective p
lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]
lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]
lemma norm_affine_le [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (i : τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1 : ℝ) * B := by
  rw [norm_affine, add_mul, one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)
lemma norm_affine_linear_le [Fintype σ] {M : Matrix τ σ R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (i : τ) :
    ‖affine M 0 i‖ ≤ Fintype.card σ * B := by
  rw [norm_affine]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)
variable [NormOneClass R]
lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m
lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)
lemma norm_subMat_le (hB : 0 ≤ B)
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (i : I) (j : J) :
    ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (norm_coeff_le ..).trans (norm_monoEval_le hB hf _)
lemma sum_norm_subMat_le (hB : 0 ≤ B) [Fintype J]
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (sum_norm_coeff_le hi _).trans (norm_monoEval_le hB hf _)
variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m
lemma sum_norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d :=
  sum_norm_affMat_le_of_affine hB (by simpa only [norm_affine]) m
lemma sum_norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m
lemma sum_norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  sum_norm_affMat_le_of_affine
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hB)
    (norm_affine_linear_le hM) m
lemma norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ B ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le_of_sum hB h m)
lemma norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)
lemma norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_linear_le hB hM m)
end Norm
end OAI.NumberTheory.Transcendence.PolyAction
namespace MvPolynomial
open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ τ R S : Type*} {d : ℕ} {B E : ℝ}
section Seminorm
variable [CommRing R] [CommRing S] {F G : Type*}
variable [FunLike F R ℝ] [RingSeminormClass F R ℝ] [FunLike G S ℝ] [RingSeminormClass G S ℝ]
variable {v : F} {w : G} {φ : R →+* S} {x y : σ → S}
lemma eval₂Hom_sub_le_l1 {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ r i) (hy : ∀ i, w (y i) ≤ r i)
    (hxy : ∀ i, w (x i - y i) ≤ r i * E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v r p * d * E := by
  conv_lhs => rw [p.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [l1_apply, Finset.sum_mul, Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun m hm => ?_)
  have hd : (m.degree : ℝ) ≤ d := by exact_mod_cast (degree_le_totalDegree hm).trans hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r m))) hE)
  clear hd hm hp
  change w (eval₂Hom φ x (monomial m (p.coeff m)) - eval₂Hom φ y
    (monomial m (p.coeff m))) ≤ v (p.coeff m) * radiusWeight r m * m.degree * E
  generalize p.coeff m = a
  induction m using Finsupp.induction_single_one with
  | zero =>
    change w (eval₂Hom φ x (C a) - eval₂Hom φ y (C a)) ≤ _
    simp
  | step m i ih =>
    have hh : w (eval₂Hom φ y (monomial m a)) ≤ v a * radiusWeight r m := by
      simpa using eval₂Hom_le_l1 hφ hy (monomial m a)
    rw [monomial_add_single, pow_one, map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      ← sub_add_sub_cancel _ (eval₂Hom φ y (monomial m a) * x i), ← sub_mul, ← mul_sub]
    refine (map_add_le_add w ..).trans ?_
    refine (add_le_add
      ((map_mul_le_mul ..).trans (mul_le_mul ih (hx i) (apply_nonneg ..)
        ((apply_nonneg ..).trans ih)))
      ((map_mul_le_mul ..).trans (mul_le_mul hh (hxy i) (apply_nonneg ..)
        ((apply_nonneg ..).trans hh)))).trans ?_
    apply le_of_eq
    simp only [radiusWeight_add, radiusWeight_single, pow_one, map_add, Finsupp.degree_single,
      Nat.cast_add, Nat.cast_one]
    ring
lemma eval₂Hom_sub_le_pow
    (hφ : ∀ a, w (φ a) ≤ v a) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ B) (hy : ∀ i, w (y i) ≤ B)
    (hxy : ∀ i, w (x i - y i) ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v 1 p * (d * B ^ (d - 1)) * E := by
  have hpos : 0 < B := by positivity
  let b : ℝ≥0 := ⟨B, hpos.le⟩
  have he : 0 ≤ E / B := by positivity
  calc
    _ ≤ l1 v (fun _ => b) p * d * (E / B) :=
      eval₂Hom_sub_le_l1 (r := fun _ => b) hφ he hx hy
        (fun i => (hxy i).trans_eq (mul_div_cancel₀ E hpos.ne').symm) hp
    _ ≤ (l1 v 1 p * B ^ d) * d * (E / B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((l1_const_le v (r := b) hB p).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hp) (apply_nonneg ..)))
        (Nat.cast_nonneg _)) he
    _ = _ := by
      cases d with
      | zero => simp
      | succ d =>
        rw [Nat.succ_sub_one, pow_succ]
        linear_combination (l1 v 1 p * B ^ d * (d.succ : ℝ)) * mul_div_cancel₀ E hpos.ne'
end Seminorm
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_eval₂Hom_sub_le_pow {φ : R →+* S} {x y : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval₂Hom φ x p - eval₂Hom φ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  eval₂Hom_sub_le_pow (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) hφ hB hE hx hy hxy hp
lemma norm_eval_sub_le_pow {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval x p - eval y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hE hx hy hxy hp
lemma norm_bind₁_sub_le_pow {x y : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖bind₁ x p - bind₁ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := C) (by simp) hB hE hx hy hxy hp
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ I J : Type*} {R : Type*} {d : ℕ} {B E : ℝ}
lemma affine_sub [CommRing R] [Fintype σ]
    (M N : Matrix τ σ R) (b c : τ → R) (i : τ) :
    affine M b i - affine N c i = affine (M - N) (b - c) i := by
  simp [affine, sub_mul, Finset.sum_sub_distrib, sub_add_sub_comm]
variable [SeminormedCommRing R] [NormOneClass R]
lemma norm_monoEval_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {m : σ →₀ ℕ} (hm : m.degree ≤ d) :
    ‖monoEval m x - monoEval m y‖ ≤ d * B ^ (d - 1) * E := by
  have hp : (monomial m (1 : R)).totalDegree ≤ d :=
    (totalDegree_monomial_le ..).trans hm
  simpa [monoEval, eval_monomial] using norm_eval_sub_le_pow hB hE hx hy hxy hp
lemma norm_evalVec_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    (m : Mon σ d) :
    ‖evalVec d x m - evalVec d y m‖ ≤ d * B ^ (d - 1) * E :=
  norm_monoEval_sub_le hB hE hx hy hxy m.le
lemma sum_norm_subMat_sub_le [Fintype J] {f g : τ → MvPolynomial σ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B)
    (hfg : ∀ i, ‖f i - g i‖ ≤ E)
    {out : I → τ →₀ ℕ} {inp : J → σ →₀ ℕ} (hi : Function.Injective inp)
    {i : I} (ho : (out i).degree ≤ d) :
    ∑ j, ‖subMat out inp f i j - subMat out inp g i j‖ ≤ d * B ^ (d - 1) * E := by
  simp only [subMat_apply, ← coeff_sub]
  exact (sum_norm_coeff_le hi _).trans (norm_monoEval_sub_le hB hE hf hg hfg ho)
variable [Fintype σ] {M N : Matrix τ σ R} {b c : τ → R}
lemma sum_norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E := by
  apply sum_norm_subMat_sub_le hB hE _ _ _ Mon.val_injective m.le
  · simpa only [norm_affine]
  · simpa only [norm_affine]
  · simpa only [affine_sub, norm_affine]
lemma norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E :=
  le_trans (Finset.single_le_sum (f := fun n => ‖affMat d M b m n - affMat d N c m n‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_sub_le_of_sum hB hE hM hN h m)
end OAI.NumberTheory.Transcendence.PolyAction
namespace OAI.NumberTheory.Transcendence.AGL
open PolyAction MvPolynomial
open scoped MvPolynomialNorm
variable {ι : Type*} [Fintype ι] {d : ℕ}
lemma totalDegree_symPoly_le (m n : Mon ι d) :
    (symPoly ι d m n).totalDegree ≤ d := by
  unfold symPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symPoly_le (m n : Mon ι d) :
    ‖symPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)
lemma totalDegree_symInvPoly_le (m n : Mon ι d) :
    (symInvPoly ι d m n).totalDegree ≤ d := by
  unfold symInvPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symInvPoly_le (m n : Mon ι d) :
    ‖symInvPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symInvPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)
variable {R : Type*} [SeminormedCommRing R] [NormOneClass R]
variable [DecidableEq ι] {g : AGL ι R} {B : ℝ}
lemma norm_sym_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.lin i j)) (fun i => h (.offset i)) m n
lemma norm_sym_inv_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g⁻¹).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.linInv i j)) (fun i => h (.offsetInv i)) m n
end OAI.NumberTheory.Transcendence.AGL
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Triangular ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
variable {σ τ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}
section shift
variable [DecidableEq σ]
lemma bind₁_affine_shift (b : σ → R) : bind₁ (affine 1 b) = translate b := by
  ext i
  simp [affine, Matrix.one_apply, add_comm]
lemma coeff_monoEval_affine_shift (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) = (m.choose n : R) * monoEval (m - n) b := by
  rw [← bind₁_monomial_one, bind₁_affine_shift, coeff_translate, hasse_monomial,
    mul_one, eval_monomial]
  rfl
lemma coeff_monoEval_affine_shift_prod (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) =
      ∏ i, (((m i).choose (n i) : R) * b i ^ (m i - n i)) := by
  rw [coeff_monoEval_affine_shift, monoEval_prod, Finsupp.choose_fintype, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  simp [Finsupp.tsub_apply]
lemma affMat_shift_apply (b : σ → R) (m n : Mon σ d) :
    affMat d 1 b m n = (m.val.choose n.val : R) * monoEval (m.val - n.val) b :=
  coeff_monoEval_affine_shift ..
@[simp] lemma affMat_shift_diag (b : σ → R) (m : Mon σ d) :
    affMat d 1 b m m = 1 := by
  simp [affMat_shift_apply]
lemma affMat_shift_eq_zero (b : σ → R) {m n : Mon σ d} (h : ¬ n.val ≤ m.val) :
    affMat d 1 b m n = 0 := by
  rw [affMat_shift_apply, Finsupp.choose_eq_zero_iff.mpr h, Nat.cast_zero, zero_mul]
lemma affMat_shift_of_degree_le (b : σ → R) {m n : Mon σ d}
    (h : m.val.degree ≤ n.val.degree) :
    affMat d 1 b m n = if m = n then 1 else 0 := by
  split_ifs with hmn
  · subst n; rw [affMat_shift_diag]
  apply affMat_shift_eq_zero
  intro hn
  obtain ⟨z, hz⟩ := exists_add_of_le hn
  rw [hz, map_add] at h
  have hz0 := (Finsupp.degree_eq_zero_iff z).mp (show z.degree = 0 by omega)
  rw [hz0, add_zero] at hz
  exact hmn (Mon.ext hz)
end shift
variable [Fintype τ]
lemma affMat_of_degree_le (M : Matrix τ σ R) (b : τ → R) {m : Mon τ d} {n : Mon σ d}
    (h : m.val.degree ≤ n.val.degree) :
    affMat d M b m n = affMat d M 0 m n := by
  classical
  have hmul := affMat_mul d 1 b M 0
  rw [Matrix.one_mul, Matrix.mulVec_zero, zero_add] at hmul
  rw [← hmul, Matrix.mul_apply, Finset.sum_eq_single m]
  · rw [affMat_shift_diag, one_mul]
  · intro k _ hkm
    by_cases hk : affMat d M 0 k n = 0
    · rw [hk, mul_zero]
    rw [affMat_shift_of_degree_le b (h.trans (degree_le_of_affMat hk)), if_neg (Ne.symm hkm),
      zero_mul]
  simp
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Source ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Filter
public structure HouseDen (a : qbar) (d : ℕ) (A : ℝ) : Prop where
  degree : (minpoly ℚ a).natDegree ≤ d
  one_le : 1 ≤ A
  house (σ : GQ) : ‖σ a‖ ≤ A
  den : ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ A ∧ IsIntegral ℤ ((m : qbar) * a)
public structure HeightInput : Prop where
  nonneg (a : qbar) : 0 ≤ Arith.height a
  bound (a : qbar) (d : ℕ) (hd : (minpoly ℚ a).natDegree ≤ d)
    (b : ℝ) (hb : Arith.height a ≤ b) : HouseDen a d (Real.exp ((d+1 : ℝ)*b))
lemma HeightInput.fixed (h : HeightInput) (a : qbar) :
    ∃ d : ℕ, 0 < d ∧ ∃ A, HouseDen a d A :=
  ⟨_, Nat.succ_pos _, _, h.bound a _ (Nat.le_succ _) _ le_rfl⟩
lemma integral_power {x : qbar} {m : ℕ} (h : IsIntegral ℤ ((m : qbar) * x))
    {l n : ℕ} (hn : n ≤ l) :
    IsIntegral ℤ ((m : qbar)^l * x^n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, mul_assoc, ← mul_pow]
  exact ((isIntegral_natCast m).pow k).mul (h.pow n)
namespace Param
variable (p : Param) {a κ : qbar}
lemma integral_entry (u : p.Row) (v : p.Var) {m n : ℕ}
    (ha : IsIntegral ℤ ((m : qbar) * a)) (hκ : IsIntegral ℤ ((n : qbar) * κ)) :
    IsIntegral ℤ ((n^p.D * (m:qbar)^p.L) * p.entry a κ u v) := by
  unfold entry
  rw [← mul_assoc, mul_mul_mul_comm ((n:qbar)^p.D)]
  apply IsIntegral.mul _ (isIntegral_intCast _)
  apply IsIntegral.mul (integral_power hκ (frequency_le _))
  unfold sourceJet
  rw [Finset.mul_sum]
  apply IsIntegral.sum
  intro j hj
  rw [mul_left_comm]
  exact ((isIntegral_natCast _).mul (isIntegral_natCast _)).mul
    (integral_power ha ((Nat.sub_le _ _).trans v.2.isLt.le))
lemma norm_qbar_intCast (z : ℤ) : ‖(z : qbar)‖ = |(z : ℝ)| := by
  change ‖qbar.val _‖ = _
  rw [map_intCast, Complex.norm_intCast]
lemma norm_qbar_natCast (n : ℕ) : ‖(n : qbar)‖ = (n : ℝ) := by
  change ‖qbar.val _‖ = _
  rw [map_natCast, Complex.norm_natCast]
public def jetBound (A : ℝ) : ℝ :=
  p.L * (2^p.L * ((p.src + 1 : ℝ)^p.L * (p.D + 1 : ℝ)^p.src) * A^p.L)
lemma norm_sourceJet_le {A : ℝ} (hA : 1 ≤ A) (ha : ‖a‖ ≤ A)
    {s n i : ℕ} (hs : s < p.src) (hn : n ≤ p.D) (hi : i < p.L) :
    ‖sourceJet a s n i‖ ≤ p.jetBound A := by
  unfold sourceJet jetBound
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show (Finset.range (i+1)).card ≤ p.L from by
      rwa [Finset.card_range])) (by positivity))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [norm_mul, norm_mul, norm_qbar_natCast, norm_qbar_natCast, norm_pow]
  grw [ha]
  gcongr
  · exact_mod_cast (Nat.choose_le_two_pow i j).trans (Nat.pow_le_pow_right (by decide) hi.le)
  · exact_mod_cast jet_le hs.le hn (hj'.trans hi.le)
  · omega
public def entryBound (A K : ℝ) : ℝ :=
  (K^p.D * A^p.L) *
    (K^p.D * p.jetBound A * (p.outer (p.D+1) * 2^p.M))
lemma norm_entry_le (u : p.Row) (v : p.Var) {m n : ℕ} {A K : ℝ}
    (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hm : (m:ℝ) ≤ A) (hn : (n:ℝ) ≤ K) (ha : ‖a‖ ≤ A) (hκ : ‖κ‖ ≤ K) :
    ‖(n^p.D * (m:qbar)^p.L) * p.entry a κ u v‖ ≤ p.entryBound A K := by
  unfold entry entryBound
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  simp_rw [norm_pow, norm_qbar_natCast, norm_qbar_intCast]
  have hf : frequency v.1.1 ≤ p.D := frequency_le _
  have : 0 ≤ p.jetBound A := by unfold jetBound; positivity
  grw [hκ]
  gcongr
  · exact p.norm_sourceJet_le hA ha u.1.isLt hf v.2.isLt
  · apply (v.1.abs_coeff_cuspSeries_le u.2.2 _).trans
    unfold outer D
    gcongr
    · norm_num
    · exact u.2.1.isLt.le
public def nvar := p.ncol * p.L
public def nrow := p.src * (p.M * (p.D + 1))
public def CountCondition (da dk : ℕ) (A K : ℝ) : Prop :=
  (4 * (p.nvar * (p.entryBound A K * p.size)) + 1) ^ (2 * (p.nrow * (da * dk))) <
    p.size ^ p.nvar
lemma source_exists {A K : ℝ} {da dk : ℕ} (ha : HouseDen a da A) (hκ : HouseDen κ dk K)
    (hc : p.CountCondition da dk A K) :
    ∃ P, p.Source a κ P := by
  obtain ⟨m, hm0, hm, hma⟩ := ha.den
  obtain ⟨n, hn0, hn, hnκ⟩ := hκ.den
  let d : qbar := n^p.D * (m:qbar)^p.L
  have nea : (m:qbar) ≠ 0 := by exact_mod_cast hm0.ne'
  have nek : (n:qbar) ≠ 0 := by exact_mod_cast hn0.ne'
  have dne : d ≠ 0 := mul_ne_zero (pow_ne_zero _ nek) (pow_ne_zero _ nea)
  let F (u : p.Row) (v : p.Var) : qbar := d * p.entry a κ u v
  have mapF (σ : GQ) u v : σ (F u v) = d * p.entry (σ a) (σ κ) u v := by
    have he : σ (p.entry a κ u v) = _ :=
      p.map_entry σ.toAlgHom.toRingHom a κ u v
    unfold F d
    rw [map_mul, he]
    simp
  let x : Bool → qbar := fun b => if b then a else κ
  obtain ⟨g,hg⟩ := Shared.exists_galois_list x (da * dk) (by
    simpa [x] using Nat.mul_le_mul ha.degree hκ.degree)
  have hlist (u : p.Row) : ∃ g : Fin (da*dk) → GQ,
      ∀ σ : GQ, ∃ j, ∀ v, σ (F u v) = g j (F u v) := by
    refine ⟨g, fun σ => ?_⟩
    obtain ⟨j, hj⟩ := hg σ
    refine ⟨j, fun v => ?_⟩
    rw [mapF, mapF, show σ a = g j a from hj true, show σ κ = g j κ from hj false]
  obtain ⟨P, hP, hb, hv⟩ := Shared.conjugate_siegel (A := p.entryBound A K) (B := p.size)
    F (fun u v => p.integral_entry _ _ hma hnκ) hlist (by
      have h1 := ha.one_le
      have h2 := hκ.one_le
      unfold entryBound outer jetBound
      positivity) (Real.exp_pos _).le (fun u v σ => by
        rw [mapF]
        exact p.norm_entry_le u v ha.one_le hκ.one_le hm hn (ha.house σ) (hκ.house σ)) (by
      simpa [CountCondition, Var, Row, Col, nrow, nvar, ncol] using hc)
  refine ⟨P, hP, hb, fun u => ?_⟩
  have h : ∑ v, p.entry a κ u v * P v = 0 := by
    have := hv u
    unfold F at this
    simp_rw [mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.mp this).resolve_left dne
  have := congrArg qbar.val.toRingHom h
  simp only [map_sum, map_mul, map_entry, map_intCast, map_zero] at this
  exact this
end Param
public def ArcEstimates : Prop :=
  ∀ᶠ p : Param in large, ∃ G, p.ArcConditions G
public structure AuxEstimates : Prop where
  count (da dk : ℕ) (ha : 0 < da) (hk : 0 < dk) (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ p : Param in large, p.CountCondition da dk A (Real.exp ((dk+1 : ℝ) * p.budget))
  transfer (c : ℝ) (hc : 0 < c) (V : ℕ → ℝ) (hv : ∀ z, 1 ≤ V z) (a : ℂ) :
    ∀ᶠ p : Param in large, ∃ A, ‖a‖ * (p.D+1 : ℝ) ≤ A ∧ p.TransferConditions c (V p.1) A
theorem Auxiliary.assemblyStep (height : HeightInput) (est : AuxEstimates) : Auxiliary := by
  apply auxiliary_of_source est.transfer height.nonneg
  intro a d
  obtain ⟨da, hda, A, ha⟩ := height.fixed a
  filter_upwards [est.count da (d+1) hda (Nat.succ_pos _) A ha.one_le] with p hc
  intro κ hd hb
  exact p.source_exists ha (height.bound κ (d+1) (hd.trans (Nat.le_succ _)) _ hb) hc
open scoped Real
theorem TateSeparation.assemblyStep (rank : Rank) (est : ArcEstimates) (aux : Auxiliary) :
    TateSeparation := by
  intro a
  have hne : 1/(2*π*Complex.I) ≠ 0 :=
    one_div_ne_zero (by simp [Real.pi_ne_zero])
  rw [mul_comm, ← div_inv_eq_mul, ← one_div]
  exact aux _ hne (obstruction_tate rank est) a
end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Map Map.Euler Function
namespace PanelChecker
open scoped Classical
variable {M b : ℕ} {V : Type}
public def mark (t : Option (Fin b)) (p : Port) := if p = 0 then t else none
public def key (n : Fin M) (t : Option (Fin b)) (p : Port) : Fin (8*M) :=
  ⟨4*n.val + p.val + (if mark t p = none then 4*M else 0), by
    have : p.val < 4 := p.isLt; split <;> omega⟩
public def runs (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name) :
    Runs (Dart V) (8*M) b where
  perm := face G
  mark d := mark (t d.1) d.2
  key d := key (name d.1) (t d.1) d.2
  inj := by
    rintro ⟨v,p⟩ ⟨w,q⟩ e
    have h := congrArg Fin.val e
    simp only [key] at h
    have : p.val < 4 := p.isLt
    have : q.val < 4 := q.isLt
    obtain ⟨h₁,h₂⟩ : name v = name w ∧ p.val = q.val := by split_ifs at h <;> omega
    exact Prod.ext (hi h₁) (Fin.ext h₂)
  priority := by
    intro d e hd he
    rw [Fin.le_def]
    simp [key,hd,he]
    have : d.2.val < 4 := d.2.isLt; omega
section Criterion
variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
theorem mark_eq (v : V) (p : Port) (i : Fin b) :
    ((runs G t name hi)).mark (v,p) = some i ↔ p = 0 ∧ t v = some i := by
  simp [runs,mark]
theorem each_iff (i : Fin b) :
    (∃! d, ((runs G t name hi)).mark d = some i) ↔ ∃! v, t v = some i := by
  simp [ExistsUnique, mark_eq]
public def CountEq (r : Runs (Dart V) (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1
theorem criterion [NeZero b] [Fintype V] (hr : ∃! v, t v = some 0) (conn : G.Preconn) :
    G.Panel t ↔
      (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧
      CountEq G (runs G t name hi) ∧ ((runs G t name hi)).Ordered := by
  have aux (each : ∀ i, ∃! v, t v = some i)
      (stub : ∀ v, t v ≠ none → G.flip (v,0) = (v,0))
      (f : Fin b → V) (hf : ∀ i, t (f i) = some i) :
      G.Disk (List.ofFn fun i => (f i,0)) ↔ CountEq G (runs G t name hi) ∧ ((runs G t name hi)).Ordered := by
    have inj : Injective f :=
      fun i j e => Option.some.inj (by rw [← hf i, ← hf j, e])
    let n : Net V b := {
      g := G, conn := conn
      t i := (f i,0)
      inj := fun _ _ e => inj (congrArg Prod.fst e)
      fixed i := stub _ (by simp [hf])
    }
    apply n.criterion_runs (runs G t name hi) rfl
    rintro ⟨v,p⟩ i
    rw [mark_eq]
    change _ ↔ (v,p) = (f i,(0 : Port))
    rw [Prod.mk.injEq]
    exact ⟨fun ⟨h,k⟩ => ⟨(each i).unique k (hf i),h⟩, by rintro ⟨rfl,rfl⟩; exact ⟨rfl,hf i⟩⟩
  constructor
  · intro h
    exact ⟨h.stub, (aux h.each h.stub _ h.terminal_root).mp h.disk⟩
  · rintro ⟨stub,num,ord⟩
    have each (i) : ∃! v, t v = some i :=
      (each_iff G t name hi i).mp (ord.each ((each_iff ..).mpr hr) i)
    exact ⟨conn, each, stub, fun f hf => (aux each stub f hf).mpr ⟨num,ord⟩⟩
end Criterion
public def count (P : Port → Prop) := Nat.card (Subtype P)
theorem count_le (P : Port → Prop) : count P ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p := P))
theorem sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun p => P (v,p)) = Nat.card (Subtype P) := by
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]
public abbrev Tags (M b : ℕ) := Port → Runs.Label (8*M) b
public abbrev Data (M b : ℕ) := Option (Fin b) × Fin M × Tags M b
public def code (d : Dart (Data M b)) := key d.1.2.1 d.1.1 d.2
public def nextLabel (e : Env (Data M b)) (p : Port) :=
  (e.nbr p).1.2.2 ((e.nbr p).2+1)
public def Generate (e : Env (Data M b)) :=
  ∀ p, Runs.Check (code (e.self,p)) (mark e.self.1 p) (e.self.2.2 p) (nextLabel e p)
public def left (e : Env (Data M b)) :=
  count (fun p => (e.self.2.2 p).1 = code (e.self,p)) + 1
public def right (e : Env (Data M b)) :=
  count fun p => mark e.self.1 p ≠ none ∨ code (e.self,p) < code (e.nbr p)
public def Verify [NeZero b] (e : Env (Data M b)) :=
  (e.self.1 ≠ none → code (e.nbr 0) = code (e.self,0)) ∧
  (∀ p i, mark e.self.1 p = some i → (nextLabel e p).2.2 = some (i+1))
section Data
variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)
public def view (c : V → Tags M b) (v : V) : Env (Data M b) :=
  G.env (fun x => (t x,name x,c x)) v
variable (hi : Injective name)
include hi
theorem generate_iff (c : V → Tags M b) :
    (∀ v, Generate ((view G t name) c v)) ↔ c = fun v p => ((runs G t name hi)).label (v,p) := by
  constructor
  · intro h
    exact funext fun v => funext fun p =>
      congrFun (((runs G t name hi)).unique (fun d => c d.1 d.2) (fun d => h d.1 d.2)) (v,p)
  · rintro rfl v p; exact ((runs G t name hi)).valid (v,p)
theorem gen_unique : ∃! c, ∀ v, Generate ((view G t name) c v) := by
  simp [generate_iff G t name hi]
theorem verify [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0) (conn : G.Preconn)
    (c : V → Tags M b) (hc : ∀ v, Generate ((view G t name) c v)) :
    G.Panel t ↔
      (∀ v, Verify ((view G t name) c v)) ∧
      ∑ v, left ((view G t name) c v) = ∑ v, right ((view G t name) c v) + 1 := by
  obtain rfl := (generate_iff G t name hi _).mp hc
  let e := (view G t name) (fun v p => ((runs G t name hi)).label (v,p))
  have test :
      (∀ v, Verify (e v)) ↔
        (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ ((runs G t name hi)).Ordered := by
    constructor
    · intro h
      exact ⟨fun v hv => ((runs G t name hi)).inj ((h v).1 hv), fun d => (h d.1).2 d.2⟩
    · rintro ⟨hs,ho⟩ v
      exact ⟨fun hv => congrArg ((runs G t name hi)).key (hs v hv), fun p => ho (v,p)⟩
  have cnt : (∑ v, left (e v) = ∑ v, right (e v) + 1) ↔ CountEq G (runs G t name hi) := by
    rw [CountEq, ← sum_count, ← sum_count]
    have L (v) : left (e v) = count (fun p => ((runs G t name hi)).root (v,p) = (v,p)) + 1 := by
      simp_rw [← ((runs G t name hi)).at_root]
      rfl
    simp only [L, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    rfl
  rw [criterion G t name hi hr conn, test, cnt]
  tauto
end Data
variable (N : NameScheme M) (S : SumScheme M 5)
public abbrev alphabet (b : ℕ) := N.alphabet × Tags M b × S.alphabet × S.alphabet
theorem card : Nat.card (alphabet N S b) ≤ (M+b+2)^1000 := by
  simp only [alphabet, Tags, Runs.Label, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    show Nat.card (Option (Fin b)) = b+1 by simp [Nat.card_eq_fintype_card], Port]
  let u := M+b+2
  have hu : 2 ≤ u := by omega
  have h8 : 8*u ≤ u^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (show 2^3 ≤ _ from Nat.pow_le_pow_left hu _)
  have hM : 8*M ≤ u^4 := by omega
  have hb : b+1 ≤ u^1 := by rw [pow_one]; omega
  have hN := N.card.trans (Nat.pow_le_pow_left (show M+2 ≤ u by omega) _)
  have hS := S.card.trans (Nat.pow_le_pow_left (show M+5+2 ≤ u^4 by omega) _)
  apply (Nat.mul_le_mul hN (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul hM (Nat.mul_le_mul hM hb)) 4)
    (Nat.mul_le_mul hS hS))).trans
  simp only [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)
variable [NeZero b]
public def root (t : Option (Fin b)) := decide (t = some 0)
public def project (e : (Env (Option (Fin b) × alphabet N S b))) : Env (Data M b) :=
  e.map fun x => (x.1,N.name x.2.1,x.2.2.1)
public structure Fill (e : (Env (Option (Fin b) × alphabet N S b))) : Prop where
  names : N.test (e.map fun x => x.2.1) (root e.self.1)
  tags : Generate (project N S e)
  lhs : S.test (e.map fun x => x.2.2.2.1) (root e.self.1) (left (project N S e))
  rhs : S.test (e.map fun x => x.2.2.2.2) (root e.self.1) (right (project N S e))
public def Accept (e : (Env (Option (Fin b) × alphabet N S b))) :=
  Verify (project N S e) ∧
  S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1
section Proof
variable [Fintype V] (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)
public def loc (c : V → alphabet N S b) (v : V) : (Env (Option (Fin b) × alphabet N S b)) :=
  G.env (fun x => (t x,c x)) v
include hr
omit [Fintype V] in
theorem root_unique : ∃! v, (root ∘ t) v = true := by simpa [root] using hr
theorem fill_unique (hm : Nat.card V ≤ M) (conn : G.Preconn) :
    ∃! c, ∀ v, Fill N S ((loc N S G t) c v) := by
  have hu := root_unique t hr
  obtain ⟨n, hn, un⟩ := N.valid G _ hm hu conn
  let name := N.name ∘ n
  have hi : Injective name := (N.sound G _ hu n hn).2.1
  obtain ⟨p, hp, up⟩ := gen_unique G t name hi
  let e := view G t name p
  obtain ⟨a, ha, ua⟩ := S.valid G _ hm hu conn (left ∘ e)
    (fun _ => Nat.succ_le_succ (count_le _))
  obtain ⟨b', hb, ub⟩ := S.valid G _ hm hu conn (right ∘ e)
    (fun _ => (count_le _).trans (by decide))
  refine ⟨fun v => (n v,p v,a v,b' v), fun v => ⟨hn v,hp v,ha v,hb v⟩, ?_⟩
  intro c hc
  have hn' : (fun v => (c v).1) = n := un _ fun v => (hc v).names
  subst n
  have hp' : (fun v => (c v).2.1) = p := up _ fun v => (hc v).tags
  subst p
  have ha' : (fun v => (c v).2.2.1) = a := ua _ fun v => (hc v).lhs
  have hb' : (fun v => (c v).2.2.2) = b' := ub _ fun v => (hc v).rhs
  rw [← ha', ← hb']
theorem fill_sound (c : V → alphabet N S b) (hc : ∀ v, Fill N S ((loc N S G t) c v)) :
    (G.Panel t ↔ ∀ v, Accept N S ((loc N S G t) c v)) ∧
    Injective (fun v => N.name (c v).1) ∧ Nat.card V ≤ M := by
  have hu := root_unique t hr
  obtain ⟨conn,hi,hm⟩ := N.sound G _ hu (fun v => (c v).1) (fun v => (hc v).names)
  refine ⟨?_,hi,hm⟩
  let name v := N.name (c v).1
  let p v := (c v).2.1
  let e := view G t name p
  have ha := S.sound G _ hu (left ∘ e) (fun v => (c v).2.2.1) (fun v => (hc v).lhs)
  have hb := S.sound G _ hu (right ∘ e) (fun v => (c v).2.2.2) (fun v => (hc v).rhs)
  rw [verify G t name hi hr conn p (fun v => (hc v).tags)]
  change _ ↔ ∀ v, Verify (e v) ∧ S.total (c v).2.2.1 = S.total (c v).2.2.2 + 1
  have : Nonempty V := ⟨hr.exists.choose⟩
  simp only [ha,hb,comp_apply,forall_and,forall_const]
  rfl
end Proof
public def cert : PanelCert M b where
  alphabet := alphabet N S b
  finite := inferInstance
  card := card N S
  name x := N.name x.1
  test e := Fill N S e ∧ Accept N S e
  valid := by
    intro V _ G t hm h
    let := Fintype.ofFinite V
    obtain ⟨c,hc,u⟩ := fill_unique N S G t (h.each 0) hm h.preconn
    have k := (fill_sound N S G t (h.each 0) c hc).1.mp h
    exact ⟨c, fun v => ⟨hc v,k v⟩, fun q hq => u q (fun v => (hq v).1)⟩
  sound := by
    intro V _ G t hr c hc
    let := Fintype.ofFinite V
    obtain ⟨h,k⟩ := fill_sound N S G t hr c (fun v => (hc v).1)
    exact ⟨h.mpr (fun v => (hc v).2), k⟩
  rooted := by
    intro V _ G t c hc v
    have := N.rooted G (root ∘ t) (fun w => (c w).1) (fun w => (hc w).1.names) v
    simpa [root] using this
end PanelChecker
theorem HasPanelCert.assemblyStep [HasNames] : HasPanelCert :=
  ⟨fun M _ _ => ⟨PanelChecker.cert (HasNames.names M).some (HasNames.sums M 5).some⟩⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
variable {V : Type} {G : Map V}
public abbrev pair {α : Type} (x y : α → ℚ) (a : α) : Plane := (x a,y a)
theorem Flow.pair {l : List (Dart V)} {x y : Dart V → ℚ}
    (hx : G.Flow l x) (hy : G.Flow l y) : G.Flow l (Map.pair x y) := by
  constructor
  · intro v
    ext <;> simp [Map.pair, Prod.fst_sum, Prod.snd_sum, hx.sum, hy.sum]
  · intro d hd
    simp [Map.pair, hx.neg d hd, hy.neg d hd]
theorem list_sum_pair {α : Type} (l : List α) (x y : α → ℚ) :
    (l.map (pair x y)).sum = ((l.map x).sum, (l.map y).sum) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
public structure Routing (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree (x : Dart V → ℚ) (d : Dart V) (hd : d ∈ l) : route x d = x d
  flow (x : Dart V → ℚ) (hb : (l.map x).sum = 0) : G.Flow l (route x)
  area_eq (x y : Dart V → ℚ) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))
private theorem exists_assign {α : Type} {l : List α} (hl : l.Nodup)
    (u : List Plane) (hu : u.length = l.length) : ∃ f, l.map f = u := by
  classical
  induction l generalizing u with
  | nil => cases u <;> simp_all
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    cases u with
    | nil => simp at hu
    | cons p u =>
      obtain ⟨f,rfl⟩ := ih hl u (by simpa using hu)
      refine ⟨fun b => if b = a then p else f b, ?_⟩
      rw [List.map_cons, if_pos rfl]
      exact congrArg _ (List.map_congr_left fun b hb => if_neg (by rintro rfl; contradiction))
theorem Routing.openLift {l : List (Dart V)} (r : G.Routing l) (hl : l.Nodup) :
    G.OpenLift l := by
  intro u hu hb
  obtain ⟨f,rfl⟩ := exists_assign hl u hu
  let x d := (f d).1
  let y d := (f d).2
  change (l.map (pair x y)).sum = 0 at hb
  rw [list_sum_pair] at hb
  have hx : (l.map x).sum = 0 := congrArg Prod.fst hb
  have hy : (l.map y).sum = 0 := congrArg Prod.snd hb
  exact ⟨_, (r.flow x hx).pair (r.flow y hy),
    List.map_congr_left fun d hd => Prod.ext (r.agree x d hd) (r.agree y d hd),
    r.area_eq _ _ hx hy⟩
namespace Route
public abbrev Endo (V : Type) := (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
public structure Partial (G : Map V) (s : Finset V) (l : List (Dart V)) (R : Endo V) : Prop where
  nodup : l.Nodup
  inside (d) : d ∈ l → d.1 ∈ s
  used (d : Dart V) : d.1 ∈ s → d ∉ l → (G.flip d).1 ∈ s ∧ G.flip d ≠ d
  agree (x) (d : Dart V) : d.1 ∉ s ∨ d ∈ l → R x d = x d
  neg (x) (d) : x (G.flip d) = - x d → R x (G.flip d) = - R x d
  sum (x) : (l.map x).sum = 0 → ∀ v ∈ s, ∑ p, R x (v,p) = 0
  areas (x y) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    ∑ v ∈ s, vertexArea (pair (R x) (R y)) v = area (l.map (pair x y))
private theorem partial_empty (G : Map V) : Partial G ∅ [] .id where
  nodup := by simp
  inside := by simp
  used := by simp
  agree _ _ _ := rfl
  neg _ _ h := h
  sum := by simp
  areas := by simp
private theorem partial_singleton (G : Map V) (v : V) :
    Partial G {v} (List.ofFn fun p => (v,p)) .id where
  nodup := List.nodup_ofFn.mpr fun _ _ => congrArg Prod.snd
  inside := by
    intro d hd
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hd
    exact Finset.mem_singleton_self _
  used := by
    rintro ⟨u,p⟩ h hp
    have : u = v := Finset.mem_singleton.mp h
    subst u
    exact (hp (List.mem_ofFn.mpr ⟨p,rfl⟩)).elim
  agree _ _ _ := rfl
  neg _ _ h := h
  sum x hx := by
    rw [List.map_ofFn, List.sum_ofFn] at hx
    simpa using hx
  areas x y _ _ := by rw [Finset.sum_singleton]; rfl
variable {s : Finset V} {R : Endo V}
private theorem Partial.rotate {l k : List (Dart V)}
    (h : Partial G s (l ++ k) R) : Partial G s (k ++ l) R := by
  have p : (k ++ l).Perm (l ++ k) := List.perm_append_comm
  refine ⟨p.symm.nodup h.nodup, fun d hd => h.inside d (p.mem_iff.mp hd),
    fun d i o => h.used d i (mt p.mem_iff.mpr o),
    fun x d hd => h.agree x d (hd.imp_right p.mem_iff.mp),
    h.neg, fun x hx => h.sum x ((p.map x).sum_eq.symm.trans hx), ?_⟩
  intro x y hx hy
  replace hx := (p.map x).sum_eq.symm.trans hx
  replace hy := (p.map y).sum_eq.symm.trans hy
  rw [h.areas x y hx hy, List.map_append, List.map_append]
  apply area_cycle
  rw [← List.sum_append, ← List.map_append, list_sum_pair, hx, hy]
  rfl
private theorem Partial.front {l : List (Dart V)} (h : Partial G s l R)
    (d : Dart V) (hs : d.1 ∈ s) (hcross : (G.flip d).1 ∉ s) :
    ∃ k, Partial G s (d::k) R := by
  have hd : d ∈ l := by
    by_contra hnot
    exact hcross (h.used d hs hnot).1
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hd
  exact ⟨_, h.rotate⟩
section Merge
variable [DecidableEq V]
private def setEdge (d e : Dart V) (l : List (Dart V)) : Endo V where
  toFun x a :=
    if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a
  map_add' x y := by
    have h : (l.map (x+y)).sum = (l.map x).sum + (l.map y).sum := List.sum_map_add
    funext a
    simp only [Pi.add_apply, h]
    split
    · abel
    · split <;> rfl
  map_smul' c x := by
    have h : (l.map (c • x)).sum = c • (l.map x).sum := List.sum_map_mul_left ..
    funext a
    simp only [Pi.smul_apply, h, RingHom.id_apply]
    split
    · rw [smul_neg]
    · split <;> rfl
private theorem Partial.insert (d e : Dart V) (hflip : G.flip d = e)
    (hout : e.1 ∉ s)
    (l k : List (Dart V))
    (hs : Partial G s (d::l) R)
    (he : Partial G {e.1} (e::k) .id) :
    Partial G (insert e.1 s) (l ++ k) (R.comp (setEdge d e l)) := by
  have hd : d.1 ∈ s := hs.inside d (by simp)
  have hne : e ≠ d := by rintro rfl; contradiction
  have hflip' : G.flip e = d := by rw [← hflip, flip_flip]
  obtain ⟨hdl,hnl⟩ := List.nodup_cons.mp hs.nodup
  obtain ⟨hek,hnk⟩ := List.nodup_cons.mp he.nodup
  have lin (a) (ha : a ∈ l) := hs.inside a (List.mem_cons_of_mem _ ha)
  have kin (a) (ha : a ∈ k) : a.1 = e.1 :=
    Finset.mem_singleton.mp (he.inside a (List.mem_cons_of_mem _ ha))
  have kout (a) (ha : a ∈ k) : a.1 ∉ s := by rwa [kin a ha]
  let z := setEdge d e l
  have ze x a : z x a =
      if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a := rfl
  have zl x a (ha : a ∈ l) : z x a = x a := by
    rw [ze, if_neg (by rintro rfl; contradiction), if_neg]
    rintro rfl
    exact hout (lin _ ha)
  have zk x a (ha : a ∈ k) : z x a = x a := by
    rw [ze, if_neg (by rintro rfl; exact kout _ ha hd), if_neg (by rintro rfl; contradiction)]
  let u := R.comp z
  have zld x : ((d::l).map (z x)).sum = 0 := by
    rw [List.map_cons, List.sum_cons, List.map_congr_left (zl x), ze,
      if_pos rfl, neg_add_cancel]
  have uk x a (ha : a ∈ k) : u x a = x a :=
    (hs.agree _ _ (.inl (kout _ ha))).trans (zk _ _ ha)
  have uke x (hb : ((l++k).map x).sum = 0) : ((e::k).map (u x)).sum = 0 := by
    have ue : u x e = (l.map x).sum :=
      (hs.agree (z x) e (.inl hout)).trans (by rw [ze, if_neg hne, if_pos rfl])
    simpa [List.map_congr_left (uk x), ue] using hb
  constructor
  · exact List.nodup_append.mpr ⟨hnl,hnk,fun a ha b hb eq => kout a (eq ▸ hb) (lin a ha)⟩
  · intro a ha
    rcases List.mem_append.mp ha with hl|hk
    · exact Finset.mem_insert_of_mem (lin _ hl)
    · simp [kin _ hk]
  · intro a ha hm
    by_cases had : a = d
    · subst a
      simpa [hflip] using hne
    by_cases hae : a = e
    · subst a
      exact ⟨by rw [hflip']; exact Finset.mem_insert_of_mem hd, hflip'.symm ▸ hne.symm⟩
    simp only [List.mem_append, not_or] at hm
    rcases Finset.mem_insert.mp ha with ha|ha
    · obtain ⟨i,j⟩ := he.used a (Finset.mem_singleton.mpr ha) (by simp [hae, hm.2])
      exact ⟨by simp [Finset.mem_singleton.mp i], j⟩
    · obtain ⟨i,j⟩ := hs.used a ha (by simp [had, hm.1])
      exact ⟨Finset.mem_insert_of_mem i, j⟩
  · rintro x a (ha|ha)
    · simp only [Finset.mem_insert, not_or] at ha
      exact (hs.agree (z x) a (.inl ha.2)).trans
        (by rw [ze, if_neg (by rintro rfl; exact ha.2 hd), if_neg (by rintro rfl; exact ha.1 rfl)])
    · rcases List.mem_append.mp ha with hl|hk
      · exact (hs.agree _ _ (.inr (by simp [hl]))).trans (zl _ _ hl)
      · exact uk _ _ hk
  · intro x a hx
    refine hs.neg (z x) a ?_
    rw [ze, ze]
    by_cases had : a = d
    · subst a
      simp [hflip,hne]
    by_cases hae : a = e
    · subst a
      simp [hflip',hne]
    have nd : G.flip a ≠ d := fun h => hae (G.involutive.injective (h.trans hflip'.symm))
    have ne : G.flip a ≠ e := fun h => had (G.involutive.injective (h.trans hflip.symm))
    simp [had,hae,nd,ne,hx]
  · intro x hx v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact he.sum _ (uke _ hx) _ (Finset.mem_singleton_self _)
    · exact hs.sum _ (zld _) _ h
  · intro x y hx hy
    rw [Finset.sum_insert hout, add_comm]
    have al := hs.areas _ _ (zld x) (zld y)
    have ak := he.areas _ _ (uke x hx) (uke y hy)
    have drop {p : Dart V} {L : List (Dart V)} {X Y : Dart V → ℚ}
        (hX : ((p::L).map X).sum = 0) (hY : ((p::L).map Y).sum = 0)
        (eX : ∀ a ∈ L, X a = x a) (eY : ∀ a ∈ L, Y a = y a) :
        area ((p::L).map (pair X Y)) = area (L.map (pair x y)) := by
      have h : ((p::L).map (pair X Y)).sum = 0 := by rw [list_sum_pair,hX,hY]; rfl
      rw [List.map_cons,List.sum_cons] at h
      rw [List.map_cons, area_cons_closed _ _ h,
        List.map_congr_left (g := pair x y) (fun a ha => Prod.ext (eX a ha) (eY a ha))]
    rw [drop (zld x) (zld y) (zl x) (zl y)] at al
    rw [drop (uke x hx) (uke y hy) (uk x) (uk y), Finset.sum_singleton] at ak
    rw [List.map_append, area_append_closed]
    · exact congrArg₂ _ al ak
    · rw [← List.sum_append, ← List.map_append, list_sum_pair, hx, hy]
      rfl
end Merge
private theorem partial_univ [Fintype V] (conn : G.Preconn) :
    ∃ l R, Partial G Finset.univ l R := by
  classical
  cases isEmpty_or_nonempty V
  · rw [Finset.univ_eq_empty]
    exact ⟨_,_,partial_empty G⟩
  let v : V := Classical.ofNonempty
  let T := Finset.univ.filter fun s => v ∈ s ∧ ∃ l R, Partial G s l R
  have ne : T.Nonempty := ⟨{v}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self _, _,_,partial_singleton G v⟩⟩
  obtain ⟨s,hs,hmax⟩ := T.exists_max_image Finset.card ne
  obtain ⟨hv,l,R,hp⟩ := (Finset.mem_filter.mp hs).2
  have all : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    refine (conn v w).induct (P := (· ∈ s)) hv ?_
    intro u i hu
    by_contra hout
    let d := (u,i)
    let e := G.flip d
    obtain ⟨l, hl⟩ := hp.front d hu hout
    have hx : (G.flip e).1 ∉ ({e.1} : Finset V) := by
      rw [show G.flip e = d from G.flip_flip d, Finset.mem_singleton]
      exact fun h => hout (h ▸ hu)
    obtain ⟨k,hk⟩ := (partial_singleton G e.1).front e (Finset.mem_singleton_self _) hx
    have h := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_insert_of_mem hv, _,_, Partial.insert d e rfl hout l k hl hk⟩)
    rw [Finset.card_insert_of_notMem hout] at h
    omega
  exact ⟨l,R,all ▸ hp⟩
end Route
theorem sum_map_ite_filter {α M : Type} [AddMonoid M]
    (p : α → Prop) [DecidablePred p] (l : List α) (f : α → M) :
    (l.map (fun a => if p a then f a else 0)).sum =
      ((l.filter (p ·)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]
theorem area_map_ite_filter {α : Type}
    (p : α → Prop) [DecidablePred p] (l : List α) (f : α → Plane) :
    area (l.map (fun a => if p a then f a else 0)) =
      area ((l.filter (p ·)).map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, area_cons, ih, sum_map_ite_filter]
    by_cases h : p a <;> simp [h,area_cons]
namespace Route
private def wipe (p : Dart V → Prop) [DecidablePred p] : Endo V where
  toFun x d := if p d then x d else 0
  map_add' x y := by funext d; by_cases h : p d <;> simp [h]
  map_smul' c x := by funext d; by_cases h : p d <;> simp [h]
end Route
theorem exists_routing [Finite V] (conn : G.Preconn)
    (p : Dart V → Prop) (fixed : ∀ d, p d → G.flip d = d) :
    ∃ l, l.Nodup ∧ (∀ d, d ∈ l ↔ p d) ∧ Nonempty (G.Routing l) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨l,R,h⟩ := Route.partial_univ conn
  let l' := l.filter (p ·)
  have mem d : d ∈ l' ↔ p d := by
    simp only [l', List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun pd => ⟨?_, pd⟩⟩
    by_contra hd
    exact (h.used d (Finset.mem_univ _) hd).2 (fixed d pd)
  let Z := Route.wipe p
  have Z_def x d : Z x d = if p d then x d else 0 := rfl
  have sumZ x : (l.map (Z x)).sum = (l'.map x).sum := sum_map_ite_filter p l x
  refine ⟨l', h.nodup.filter _, mem, ⟨R.comp Z, ?_, ?_, ?_⟩⟩
  · intro x d hd
    exact (h.agree _ _ (.inr (List.mem_filter.mp hd).1)).trans (if_pos ((mem d).mp hd))
  · intro x hb
    constructor
    · intro v
      exact h.sum (Z x) ((sumZ x).trans hb) _ (Finset.mem_univ _)
    · intro d hd
      have ne := mt (mem d).mpr hd
      have nf : ¬p (G.flip d) := by
        intro hf
        have : d = G.flip d := (G.flip_flip d).symm.trans (fixed _ hf)
        exact ne (by rwa [this])
      exact h.neg _ _ (by rw [Z_def, Z_def, if_neg ne, if_neg nf, neg_zero])
  · intro x y hx hy
    rw [totalArea_eq]
    refine (h.areas _ _ ((sumZ x).trans hx) ((sumZ y).trans hy)).trans ?_
    rw [show pair (Z x) (Z y) = (fun d => if p d then pair x y d else 0) by
      funext d
      unfold pair
      rw [Z_def,Z_def]
      split <;> rfl]
    exact area_map_ite_filter p l _
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem HasOpenLift.assemblyStep : HasOpenLift where
  order G h S fixed := by
    obtain ⟨l,hl,mem,⟨r⟩⟩ := Map.exists_routing h S fixed
    refine ⟨l.length, l.get, hl.injective_get, ?_, ?_⟩
    · intro d
      rw [← mem]
      exact (List.mem_iff_get).symm
    · rw [List.ofFn_get]
      exact r.openLift hl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
variable {V I : Type}
public def Skew (x : I → I → ℚ) : Prop := ∀ i j, x j i = -(x i j)
public def Balanced (l : I → List I) (x : I → I → ℚ) : Prop :=
  ∀ i, ((l i).map (x i)).sum = 0
public def LowRank [Fintype I] (l : I → List I) (k : ℕ) : Prop :=
  ∃ r : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ (x y : I → I → ℚ),
    Skew x → Skew y → Balanced l x → Balanced l y → r x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0
private theorem representatives [Finite V] (G : Map V) (p : V → I) (s : Finset I) :
    ∃ use : Dart V → Prop,
      (∀ d, use d → (p d.1, p (G.flip d).1) ∈ G.arcs p s) ∧
      (∀ d, use d → use (G.flip d)) ∧
      (∀ i j, (i, j) ∈ G.arcs p s →
        ∃! d, use d ∧ p d.1 = i ∧ p (G.flip d).1 = j) := by
  classical
  let := Fintype.ofFinite (Dart V)
  let f := Fintype.equivFin (Finset (Dart V))
  let cost (d : Dart V) := f {d,G.flip d}
  have sym d : cost (G.flip d) = cost d := by simp [cost, Finset.pair_comm]
  let src (d : Dart V) := p d.1
  let tgt (d : Dart V) := src (G.flip d)
  refine ⟨fun d => (src d,tgt d) ∈ G.arcs p s ∧
    ∀ e, src e = src d → tgt e = tgt d → cost d ≤ cost e,
    fun _ h => h.1, ?_, ?_⟩
  · rintro d ⟨ha,hm⟩
    constructor
    · obtain ⟨i,j,n,_⟩ := (mem_arcs ..).mp ha
      rw [show tgt (G.flip d) = src d by simp [tgt]]
      exact (mem_arcs ..).mpr ⟨j,i,n.symm,G.flip d,rfl,by simp [src]⟩
    · intro e h₁ h₂
      rw [sym, ← sym e]
      exact hm _ (by simpa [tgt] using h₂) (by simpa [tgt] using h₁)
  · intro i j hij
    obtain ⟨_,_,nne,h⟩ := (mem_arcs ..).mp hij
    change i ≠ j at nne
    obtain ⟨d,hd,hm⟩ :=
      (Finset.univ.filter (fun d => src d = i ∧ tgt d = j)).exists_min_image cost
        (by simpa [Finset.Nonempty, src, tgt] using h)
    obtain ⟨_,rfl,rfl⟩ := Finset.mem_filter.mp hd
    have hm' e (a : src e = src d) (b : tgt e = tgt d) :=
      hm e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩)
    refine ⟨d, ⟨⟨hij,hm'⟩,rfl,rfl⟩, ?_⟩
    rintro e ⟨⟨_,he⟩,a,b⟩
    have eq := f.injective (le_antisymm (hm' _ a b) (he _ a.symm b.symm))
    have : e ∈ ({d,G.flip d} : Finset (Dart V)) := by rw [eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_right fun he => nne (a.symm.trans (congrArg src he))
theorem contraction [Finite V] [Fintype I] {G : Map V} {k : ℕ} (hg : G.Limited k)
    (p : V → I) (hp : G.Part p) (s : Finset I) :
    ∃ l : I → List I, (∀ i, (l i).Nodup) ∧
      (∀ i j, j ∈ l i ↔ (i,j) ∈ G.arcs p s) ∧ LowRank l k := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨use,hu,hflip,he⟩ := representatives G p s
  let W i := {v // p v = i}
  let H i : Map (W i) := G.induce (p · = i)
  let emb (i) : Dart (W i) → Dart V := onDart Subtype.val
  let tgt (i) (d : Dart (W i)) := p (G.flip (emb i d)).1
  have src (i) (d) : p (emb i d).1 = i := d.1.property
  have arc (i d) (hd : use (emb i d)) : (i, tgt i d) ∈ G.arcs p s := by
    have := hu _ hd
    rwa [src] at this
  have ne (i d) (hd : use (emb i d)) : tgt i d ≠ i :=
    ((mem_arcs ..).mp (arc _ _ hd)).2.2.1.symm
  have fixed (i d) (nd : tgt i d ≠ i) : (H i).flip d = d :=
    G.induce_flip_of_neg _ _ nd
  choose b nod mem routing using fun i =>
    exists_routing (hp i) (fun d => use (emb i d)) (fun d hd => fixed i d (ne i d hd))
  let l i := (b i).map (tgt i)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i
    apply (nod i).map_on
    intro d hd e he' eq
    have de := (mem i d).mp hd
    have same := (he _ _ (arc i d de)).unique
      (show use (emb i d) ∧ _ from ⟨de,src i d,rfl⟩)
      (show use (emb i e) ∧ _ from ⟨(mem i e).mp he',src i e,eq.symm⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (congrArg (fun d : Dart V => d.2) same)
  · intro i j
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact arc _ _ ((mem _ _).mp hd)
    · intro h
      obtain ⟨d,⟨hd,eq,eq'⟩,_⟩ := he i j h
      exact List.mem_map.mpr ⟨(⟨d.1,eq⟩, d.2), (mem _ _).mpr hd, eq'⟩
  let r (i) : (H i).Routing (b i) := (routing i).some
  let inpt (i) (x : I → I → ℚ) (d) := x i (tgt i d)
  let piece (i) : (I → I → ℚ) →ₗ[ℚ] Dart (W i) → ℚ := {
    toFun := fun x => (r i).route (inpt i x)
    map_add' := fun x y => (r i).route.map_add (inpt i x) (inpt i y)
    map_smul' := fun c x => (r i).route.map_smul c (inpt i x)
  }
  let mk (d : Dart V) : Dart (W (p d.1)) := (⟨_,rfl⟩,d.2)
  let liftX : (I → I → ℚ) →ₗ[ℚ] Dart V → ℚ := {
    toFun := fun x d => piece _ x (mk d)
    map_add' := fun x y => funext fun d => congrFun ((piece _).map_add x y) (mk d)
    map_smul' := fun c x => funext fun d => congrFun ((piece _).map_smul c x) (mk d)
  }
  have restrict x i d : liftX x (emb i d) = piece i x d := by
    obtain ⟨⟨v,hv⟩,q⟩ := d
    subst i
    rfl
  have bal (x) (hx : Balanced l x) (i) : ((b i).map (inpt i x)).sum = 0 := by
    simpa only [l,List.map_map,Function.comp_def,inpt] using hx i
  have flow (x) (sk : Skew x) (hx : Balanced l x) : G.Flow [] (liftX x) := by
    have localFlow i : (H i).Flow (b i) (piece i x) := (r i).flow _ (bal _ hx _)
    have value d (hd : use d) : liftX x d = x (p d.1) (p (G.flip d).1) :=
      (r _).agree (inpt _ x) (mk d) ((mem _ _).mpr hd)
    have zer d (hd : ¬use d) (cut : p (G.flip d).1 ≠ p d.1) : liftX x d = 0 :=
      (localFlow _).zero (mk d) (mt (mem _ _).mp hd) (fixed _ _ cut)
    constructor
    · exact fun v => (localFlow _).sum ⟨v,rfl⟩
    · intro d _
      by_cases hd : use d
      · rw [value _ (hflip d hd), value d hd, flip_flip]
        exact sk _ _
      by_cases cut : p (G.flip d).1 ≠ p d.1
      · have hf : ¬use (G.flip d) := fun h => hd (by simpa using hflip _ h)
        rw [zer _ hf (by simpa using cut.symm), zer _ hd cut, neg_zero]
      have eq : emb _ ((H _).flip (mk d)) = G.flip d := by
        unfold H
        rw [G.induce_flip_of_pos _ _ (not_not.mp cut)]
      rw [← eq, restrict]
      exact (localFlow _).neg (mk d) (mt (mem _ _).mp hd)
  obtain ⟨test,htest⟩ := hg
  refine ⟨test.comp liftX, ?_⟩
  intro x y sx sy hx hy ker
  rw [← htest _ ((flow x sx hx).pair (flow y sy hy)) ker, totalArea_eq,
    ← Fintype.sum_fiberwise p]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = totalArea (pair (piece i x) (piece i y)) := by
      rw [show l i = (b i).map (tgt i) from rfl, List.map_map]
      exact ((r i).area_eq _ _ (bal _ hx i) (bal _ hy i)).symm
    _ = totalArea ((pair (liftX x) (liftX y)) ∘ emb i) := by
      congr 1
      funext d
      simp [pair,restrict]
    _ = _ := totalArea_eq _
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
variable {I : Type}
private def slots (c : I → Fin 3) (i : I) : List I → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    slots c i l + if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0
private theorem slots_vanish (c : I → Fin 3) (i : I) (h : c i ≠ 0) :
    ∀ l, slots c i l = 0
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp [slots, h, slots_vanish c i h l]
section
variable [Fintype I] [DecidableEq I]
open Finset
private theorem colors_count (i a b : I) (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) :
    Fintype.card (I → Fin 3) ≤
      27 * (∑ c : I → Fin 3, if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0) := by
  let success (c : I → Fin 3) := c i = 0 ∧ c a = 1 ∧ c b = 2
  let force (c : I → Fin 3) (j : I) :=
    if j = i then 0 else if j = a then 1 else if j = b then 2 else c j
  have forced c : success (force c) := by
    simp [success,force,ia.symm,ib.symm,ab.symm]
  let f (c : I → Fin 3) : (Fin 3 × Fin 3 × Fin 3) × Subtype success :=
    ((c i,c a,c b),⟨force c, forced c⟩)
  have inj : Function.Injective f := by
    intro c d h
    obtain ⟨⟨hi,ha,hb⟩,he⟩ :
        (c i = d i ∧ c a = d a ∧ c b = d b) ∧ force c = force d := by
      simpa [f] using h
    funext j
    by_cases ji : j = i
    · rwa [ji]
    by_cases ja : j = a
    · rwa [ja]
    by_cases jb : j = b
    · rwa [jb]
    simpa [force,ji,ja,jb] using congrFun he j
  simpa [Fintype.card_subtype, success] using Fintype.card_le_of_injective f inj
private theorem slots_many (i : I) : ∀ l : List I, l.Nodup → i ∉ l →
    Fintype.card (I → Fin 3) * l.length ≤
      54 * (∑ c : I → Fin 3, slots c i l) + Fintype.card (I → Fin 3)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: l, nod, hi => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at nod hi
    have prev := slots_many i l nod.2.2 hi.2.2
    simp only [List.length_cons, slots, sum_add_distrib]
    linarith [colors_count i a b hi.1 hi.2.1 nod.1.1]
end
private structure RowOk (c : I → Fin 3) (l : List I) {n : ℕ}
    (r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)) : Prop where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map (r t)).sum.1 = (l.map (r t)).sum.2
  area_sq t : area (l.map (r t)) = ∑ k, t k ^ 2
private theorem RowOk.skip {c : I → Fin 3} {l : List I} {n : ℕ}
    {r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)}
    (h : RowOk c l r) (a : I) (ha : a ∉ l) : RowOk c (a::l) r where
  green := h.green
  blue := h.blue
  outside t j hj := h.outside t j (fun h' => hj (.tail a h'))
  diagonal t := by simpa [h.outside t a ha] using h.diagonal t
  area_sq t := by simpa [h.outside t a ha] using h.area_sq t
private theorem row_push {c : I → Fin 3} {l : List I} {n : ℕ}
    {r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)}
    (h : RowOk c l r) (a b : I) (ha : a ∉ l) (hb : b ∉ l)
    (g : c a = 1) (bl : c b = 2) :
    ∃ r' : (Fin (n+1) → ℚ) →ₗ[ℚ] (I → Plane), RowOk c (a::b::l) r' := by
  classical
  have ab : a ≠ b := by rintro rfl; simp [g] at bl
  let tail : (Fin (n+1) → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    ⟨⟨fun t k => t k.succ, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let r' : (Fin (n+1) → ℚ) →ₗ[ℚ] (I → Plane) := {
    toFun := fun t j =>
      if j = a then (t 0,0) else if j = b then (0,t 0) else r (tail t) j
    map_add' := by
      intro t u
      funext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp [ja,jb,ab.symm,Prod.mk_add_mk]
    map_smul' := by
      intro z t
      funext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp [ja,jb,Prod.smul_mk]
  }
  have at_j t j : r' t j =
      if j = a then (t 0,0) else if j = b then (0,t 0) else r (tail t) j := rfl
  have map_eq t : (a::b::l).map (r' t) = (t 0,0) :: (0,t 0) :: l.map (r (tail t)) := by
    have : l.map (r' t) = l.map (r (tail t)) :=
      List.map_congr_left fun j hj => by
        rw [at_j, if_neg (by rintro rfl; contradiction), if_neg (by rintro rfl; contradiction)]
    simp [at_j,ab.symm,this]
  refine ⟨r', ?_, ?_, ?_, ?_, ?_⟩
  · intro t j hj
    rw [at_j, if_neg (by rintro rfl; contradiction)]
    split
    · rfl
    · exact h.green _ _ hj
  · intro t j hj
    rw [at_j, if_neg (show j ≠ b by rintro rfl; contradiction)]
    split
    · rfl
    · exact h.blue _ _ hj
  · intro t j hj
    simp only [List.mem_cons, not_or] at hj
    simp [at_j,hj.1,hj.2.1,h.outside _ _ hj.2.2]
  · intro t
    rw [map_eq]
    simp [h.diagonal]
  · intro t
    rw [map_eq, area_cons, area_cons, h.area_sq, Fin.sum_univ_succ]
    have : ∀ j, t (Fin.succ j) = tail t j := fun _ => rfl
    simp [this, wedge, h.diagonal]
    ring
private theorem rows (c : I → Fin 3) (i : I) : ∀ l : List I, l.Nodup →
    ∃ r : (Fin (slots c i l) → ℚ) →ₗ[ℚ] (I → Plane), RowOk c l r
  | [], _ => by
    rw [slots]
    exact ⟨0, by simp, by simp, by simp, by simp, by simp⟩
  | [_], _ => by
    rw [slots]
    exact ⟨0, by simp, by simp, by simp, by simp, by simp⟩
  | a::b::l, nod => by
    obtain ⟨ha,hb,nod⟩ : a ∉ b::l ∧ b ∉ l ∧ l.Nodup :=
      ⟨(List.nodup_cons.mp nod).1,List.nodup_cons.mp (List.nodup_cons.mp nod).2⟩
    obtain ⟨r,h⟩ := rows c i l nod
    rw [slots]
    by_cases success : c i = 0 ∧ c a = 1 ∧ c b = 2
    · rw [if_pos success]
      exact row_push h _ _ (fun h => ha (.tail _ h)) hb success.2.1 success.2.2
    · rw [if_neg success]
      exact ⟨r,(h.skip b hb).skip a ha⟩
private theorem area_axis {x y : I → ℚ} (l : List I) (h : x = 0 ∨ y = 0) :
    area (l.map (pair x y)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, area_cons, ih, list_sum_pair]
    rcases h with rfl|rfl <;> simp [wedge,Pi.zero_def]
private def checks (s : Finset I) (l : I → List I) :
    (I → I → ℚ) →ₗ[ℚ] (↥s → ℚ) where
  toFun x i := ((l i).map (x i)).sum
  map_add' _ _ := funext fun _ => List.sum_map_add
  map_smul' _ _ := funext fun _ => List.sum_map_mul_left ..
variable [Fintype I]
private theorem slot_bound (s : Finset I) (l : I → List I) (hn : ∀ i, (l i).Nodup)
    (off : ∀ i ∉ s, l i = []) (k : ℕ) (low : LowRank l k) (c : I → Fin 3) :
    ∑ i, slots c i (l i) ≤ s.card + s.card + k := by
  classical
  obtain ⟨test,htest⟩ := low
  choose r hr using fun i => rows c i (l i) (hn i)
  let D := (i : I) → Fin (slots c i (l i)) → ℚ
  let w (i j : I) : D →ₗ[ℚ] Plane :=
    (LinearMap.proj j).comp ((r i).comp (LinearMap.proj i))
  let X : D →ₗ[ℚ] (I → I → ℚ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => (LinearMap.fst ..).comp (w i j - w j i)
  let Y : D →ₗ[ℚ] (I → I → ℚ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => (LinearMap.snd ..).comp (w i j - w j i)
  let check := (((checks s l).comp X).prod ((checks s l).comp Y)).prod (test.comp X)
  suffices inj : Function.Injective check by
    have := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi] at this
    unfold D at this
    rw [Module.finrank_pi_fintype] at this
    simpa using this
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro t ht
  have bal x (h : checks s l x = 0) : Balanced l x := by
    intro i
    by_cases hi : i ∈ s
    · exact congrFun h ⟨i,hi⟩
    · rw [off i hi]; rfl
  have xij i j : X t i j = (r i (t i) j).1 - (r j (t j) i).1 := rfl
  have yij i j : Y t i j = (r i (t i) j).2 - (r j (t j) i).2 := rfl
  change ((checks s l (X t), checks s l (Y t)), test (X t)) = ((0,0),0) at ht
  simp only [Prod.mk.injEq] at ht
  have he := htest (X t) (Y t)
    (fun i j => by simp [xij]) (fun i j => by simp [yij])
    (bal _ ht.1.1) (bal _ ht.1.2) ht.2
  have ar i : area ((l i).map (pair (X t i) (Y t i))) = ∑ j, t i j ^ 2 := by
    by_cases hi : c i = 0
    · have eq : pair (X t i) (Y t i) = r i (t i) := by
        funext j
        unfold pair
        rw [xij,yij,(hr j).green _ _ (by simp [hi]),(hr j).blue _ _ (by simp [hi])]
        simp
      rw [eq, (hr i).area_sq]
    · have ti : t i = 0 := by
        funext j
        have := j.isLt
        have := slots_vanish c i hi (l i)
        omega
      rw [area_axis]
      · simp [ti]
      · by_cases g : c i = 1
        · right
          funext j
          simp [yij, ti, (hr j).blue _ _ (show c i ≠ 2 by simp [g])]
        · left
          funext j
          simp [xij, ti, (hr j).green _ _ g]
  simp_rw [ar] at he
  funext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp he i (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ _))
open Finset
theorem length_bound (s : Finset I) (l : I → List I) (hn : ∀ i, (l i).Nodup)
    (hloop : ∀ i, i ∉ l i)
    (off : ∀ i ∉ s, l i = []) (k : ℕ) (low : LowRank l k) :
    ∑ i, (l i).length ≤ 200*(s.card + k) := by
  classical
  rw [← sum_subset (s.subset_univ) (f := fun i => (l i).length)
    (fun i _ hi => by simp [off i hi])]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I → Fin 3))
  have lo := sum_le_sum (s := s) fun i _ => slots_many i _ (hn i) (hloop i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm, sum_const, smul_eq_mul] at lo
  have hi := sum_le_sum (s := univ) fun c _ =>
    (sum_le_sum_of_subset s.subset_univ).trans (slot_bound s l hn off k low c)
  rw [sum_const, card_univ, smul_eq_mul] at hi
  linarith [Nat.zero_le (Fintype.card (I → Fin 3) * k),
    Nat.zero_le (Fintype.card (I → Fin 3) * s.card)]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Finset Map
theorem SparseGenus.assemblyStep : SparseGenus where
  sparse := by
    intro V _ G k hg I _ p hp s
    classical
    let := Fintype.ofFinite I
    obtain ⟨l,nod,mem,low⟩ := Minor.contraction hg p hp s
    have hloop i : i ∉ l i := by simp [mem]
    have off i (hi : i ∉ s) : l i = [] := by
      simp [List.eq_nil_iff_forall_not_mem, mem, hi]
    apply le_trans _ (Minor.length_bound s l nod hloop off k low)
    apply le_of_eq
    calc
      _ = ∑ x : I × I, if x ∈ G.arcs p s then 1 else 0 := by rw [sum_ite_mem]; simp
      _ = ∑ i : I, (l i).length := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_boole, show univ.filter (fun j => (i,j) ∈ G.arcs p s) = (l i).toFinset by
            ext j; simpa only [mem_filter, mem_univ, true_and, List.mem_toFinset] using (mem i j).symm,
          List.toFinset_card_of_nodup (nod i), Nat.cast_id]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarZipper ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Function
variable {K X V W I : Type} {b : ℕ}
theorem Map.Match.transfer [Finite V] [Finite W] {G : Map V} {H : Map W}
    {sock : X → Port → Socket K} {f : V → X} {g : W → X}
    (hf : G.Match (onPorts sock f)) (hg : H.Match (onPorts sock g))
    (he : Multiset.tab f = Multiset.tab g) {terminal : X → Option (Fin b)}
    (hi : Injective (onPorts sock f)) (hp : G.Panel (terminal ∘ f)) :
    Injective (onPorts sock g) ∧ H.Panel (terminal ∘ g) := by
  obtain ⟨e, he⟩ := Multiset.tab_eq_iff.mp he.symm
  replace he := funext he
  subst g
  have hi' : Injective (onPorts sock f ∘ onDart e) := by
    refine hi.comp ?_
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    simpa [onDart] using h
  have h := hf.rename e.symm
  rw [hg.unique h hi']
  exact ⟨hi', hp.rename e.symm⟩
theorem sockets_count [DecidableEq K] [DecidableEq X] (m : Multiset X)
    {sock : X → Port → Socket K} {x : X} {p : Port}
    (hx : ∀ y q, sock y q = sock x p → y = x ∧ q = p) :
    (sockets sock m).count (sock x p) = m.count x := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  rw [sockets_tab, Multiset.count_tab, Multiset.count_tab]
  exact Nat.card_congr {
    toFun d := ⟨d.1.1,(hx _ _ d.2).1⟩
    invFun i := ⟨(i.1,p), by simp [onPorts, i.2]⟩
    left_inv d := Subtype.ext (Prod.ext rfl (hx _ _ d.2).2.symm)
    right_inv _ := rfl
  }
theorem Bal.count_eq [DecidableEq X] {sock : X → Port → Socket K}
    {m : Multiset X} (h : Bal sock m) {x y : X} {p q : Port}
    (hx : ∀ z i, sock z i = sock x p → z = x ∧ i = p)
    (hy : ∀ z i, sock z i = sock y q → z = y ∧ i = q)
    (he : sock y q = (sock x p).swap) :
    m.count x = m.count y := by
  classical
  rw [← sockets_count m hx, ← sockets_count m hy, he, inBal_count.mp h]
public def Fits (φ : I → I) (s : I → Socket K) : Prop := ∀ i, s (φ i) = (s i).swap
namespace Window
variable {k : I → ℕ}
open Map (embedDart)
public def Inside {n : ℕ} (w : Window b n) (s : Dart w.V → Socket K) : Prop :=
  ∀ d, d ∉ Set.range w.stub → s (w.G.flip d) = (s d).swap
theorem dart_cases {n : ℕ} (w : Window b n) {P : Dart w.V → Prop}
    (hs : ∀ i, P (w.stub i)) (ho : ∀ d, d ∉ Set.range w.stub → P d) (d) : P d := by
  by_cases h : d ∈ Set.range w.stub
  · obtain ⟨_,rfl⟩ := h
    exact hs _
  · exact ho d h
theorem flip_out {n : ℕ} (w : Window b n) {d : Dart w.V}
    (hd : d ∉ Set.range w.stub) : w.G.flip d ∉ Set.range w.stub := by
  rintro ⟨s,h⟩
  exact hd ⟨s, by simpa [w.fixed] using congrArg w.G.flip h⟩
public abbrev Stubs (k : I → ℕ) := (i : I) × Fin (k i)
variable (w : ∀ i, Window b (k i))
public abbrev Vert := (i : I) × (w i).V
public abbrev inc (i : I) : Dart (w i).V → Dart (Vert w) :=
  embedDart (V := fun i => (w i).V) i
theorem embedStub_injective : Injective (embedStub w) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have : i = j := congrArg (fun d => d.1.1) h
  subst j
  congr 1
  apply (w i).inj
  simpa [embedStub, Map.embedStub, embedDart, onDart, Prod.ext_iff] using h
theorem stub_bijective {p : Dart (Vert w) → Prop}
    (hp : ∀ i d, p (embedDart i d) ↔ d ∈ Set.range (w i).stub) :
    ∃ e : Stubs k ≃ Subtype p, ∀ s, ↑(e s) = embedStub w s := by
  refine ⟨Equiv.ofBijective (fun s => ⟨embedStub w s, (hp _ _).mpr ⟨_,rfl⟩⟩) ?_,
    fun _ => rfl⟩
  refine ⟨fun _ _ h => embedStub_injective w (congrArg Subtype.val h), ?_⟩
  rintro ⟨⟨⟨i,v⟩,p'⟩,h⟩
  obtain ⟨s,he⟩ := (hp i (v,p')).mp h
  exact ⟨⟨i,s⟩, Subtype.ext (congrArg (embedDart (V := fun i => (w i).V) i) he)⟩
theorem inBal_boundary [Finite I] {s : Dart (Vert w) → Socket K}
    (p : Socket K → Prop) (hp : ∀ k, p k.swap ↔ p k)
    (h : ∀ i d, p (s (embedDart i d)) ↔ d ∈ Set.range (w i).stub)
    (hb : InBal (Multiset.tab s)) :
    InBal (Multiset.tab (s ∘ embedStub w)) := by
  classical
  have bdy := hb.filter p hp
  rw [Multiset.filter_tab] at bdy
  obtain ⟨e,he⟩ := stub_bijective w (p := p ∘ s) h
  convert bdy using 1
  exact Multiset.tab_eq_iff.mpr ⟨e, fun i => congrArg s (he i).symm⟩
theorem match_glue_iff (φ : Stubs k → Stubs k) (hinv : Involutive φ)
    (s : Dart (Vert w) → Socket K) :
    (glue w φ hinv).Match s ↔
      (∀ i, (w i).Inside (s ∘ inc w i)) ∧ Fits φ (s ∘ embedStub w) := by
  constructor
  · intro h
    constructor
    · intro i d hd
      simpa only [flip_other w φ hinv i d hd] using! h (embedDart i d)
    · intro p
      simpa only [flip_stub] using! h (embedStub w p)
  · rintro ⟨hi,hf⟩
    refine Map.stub_cases (fun i => (w i).stub) ?_ ?_
    · intro p
      rw [flip_stub]
      exact hf p
    · intro i d hd
      rw [flip_other _ _ _ _ _ hd]
      exact hi i d hd
end Window
namespace Grammar.Zipper
open Window
variable {T : Type} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)
public def rows (t : T) : Multiset (Vert w) := Multiset.tab (Sigma.mk t)
public abbrev Key (K : Type) := Dart (Vert w) ⊕ K
public def external (s : Socket K) : Socket (Key w K) := (.inr s.1, .inr s.2)
theorem external_injective : Injective (external w (K := K)) := by
  simp [Injective, external]
open Classical in
public def socket (t : T) (d : Dart (w t).V) : Socket (Key w K) :=
  if h : d ∈ Set.range (w t).stub then
    external w (edge t h.choose)
  else
    (.inl (inc w t d), .inl (inc w t ((w t).G.flip d)))
public def sock (r : Vert w) (p : Port) : Socket (Key w K) :=
  socket w edge r.1 (r.2,p)
theorem socket_stub (t : T) (i : Fin (k t)) :
    socket w edge t ((w t).stub i) = external w (edge t i) := by
  have h : (w t).stub i ∈ Set.range (w t).stub := ⟨_,rfl⟩
  rw [socket, dif_pos h, (w t).inj h.choose_spec]
theorem inside (t : T) : (w t).Inside (socket w edge t) := by
  intro d hd
  simp [socket, hd, (w t).flip_out hd]
theorem socket_unique (t : T) (d : Dart (w t).V) (hd : d ∉ Set.range (w t).stub)
    (r : Vert w) (p : Port)
    (h : sock w edge r p = socket w edge t d) :
    r = ⟨t,d.1⟩ ∧ p = d.2 := by
  rw [socket, dif_neg hd, sock, socket] at h
  split at h
  · simp [external] at h
  · have he := Sum.inl.inj (congrArg Prod.fst h)
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
theorem count_eq [DecidableEq (Vert w)] {m : Multiset (Vert w)}
    (h : Bal (sock w edge) m) (t : T) (v v' : (w t).V) :
    m.count ⟨t,v⟩ = m.count ⟨t,v'⟩ := by
  refine ((w t).conn v v').const (fun v => m.count ⟨t,v⟩) ?_
  refine (w t).dart_cases (fun i => by rw [(w t).fixed]) ?_
  intro d hd
  exact h.count_eq (socket_unique w edge t d hd)
    (socket_unique w edge t _ ((w t).flip_out hd)) (inside w edge t d hd)
public def leader (t : T) : Vert w := ⟨t,Classical.ofNonempty⟩
open Classical in
public def pack (m : Multiset (Vert w)) : Multiset T :=
  (m.filter (fun r => leader w r.1 = r)).map Sigma.fst
section
open Classical
private theorem count_pack (m : Multiset (Vert w)) (t : T) :
    (pack w m).count t = m.count (leader w t) := by
  induction m using Multiset.induction_on with
  | empty => simp [pack]
  | cons r m ih =>
    rw [pack, Multiset.filter_cons]
    split
    · rename_i h
      have he : leader w t = r ↔ t = r.1 :=
        ⟨fun e => congrArg Sigma.fst e, fun e => by rw [e, h]⟩
      simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.count_cons, he, ← ih]
      rfl
    · have he : leader w t ≠ r := by rintro rfl; contradiction
      rwa [zero_add, Multiset.count_cons_of_ne he]
private theorem count_flat (m : Multiset T) (r : Vert w) :
    (m.bind (rows w)).count r = m.count r.1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.cons_bind, Multiset.count_add, ih, add_comm,
        Multiset.count_cons, Nat.add_right_inj, rows, Multiset.count_tab]
    obtain ⟨s,v⟩ := r
    split
    · rename_i h
      change s = t at h
      subst s
      simp
    · rename_i h
      have : t ≠ s := Ne.symm h
      simp [this]
@[simp] theorem pack_flat (m : Multiset T) : pack w (m.bind (rows w)) = m := by
  rw [Multiset.ext]
  intro t
  rw [count_pack, count_flat]
  rfl
theorem flat_pack {m : Multiset (Vert w)} (h : Bal (sock w edge) m) :
    (pack w m).bind (rows w) = m := by
  rw [Multiset.ext]
  rintro ⟨t,v⟩
  rw [count_flat, count_pack]
  exact count_eq w edge h t _ _
end
variable (f : I → T)
public abbrev windows (i : I) : Window b (k (f i)) := w (f i)
public abbrev present (v : Vert (windows w f)) : Vert w := ⟨f v.1,v.2⟩
theorem tab_present [Finite I] :
    Multiset.tab (present w f) = (Multiset.tab f).bind (rows w) := by
  rw [Multiset.tab_sigma, Multiset.bind, Multiset.map_tab]
  rfl
public abbrev stubs (s : Stubs (fun i => k (f i))) := edge (f s.1) s.2
theorem sock_stub (s) :
    onPorts (sock w edge) (present w f) (embedStub (windows w f) s) =
      external w (stubs edge f s) :=
  socket_stub ..
theorem matches_glue {φ : Stubs (fun i => k (f i)) → Stubs (fun i => k (f i))}
    (hinv : Involutive φ) (hφ : Fits φ (stubs edge f)) :
    (glue (windows w f) φ hinv).Match (onPorts (sock w edge) (present w f)) := by
  rw [match_glue_iff]
  refine ⟨fun i => inside w edge (f i), ?_⟩
  intro s
  simp only [comp_apply, sock_stub, hφ s]
  rfl
theorem balanced [Finite I] :
    Bal (sock w edge) ((Multiset.tab f).bind (rows w)) ↔
      InBal (Multiset.tab (stubs edge f)) := by
  rw [← tab_present]
  constructor
  · rw [Bal, sockets_tab]
    intro h
    let p (s : Socket (Key w K)) : Prop := s.1.isRight ∧ s.2.isRight
    have hstub (i : I) (d : Dart (w (f i)).V) :
        p (socket w edge (f i) d) ↔ d ∈ Set.range (w (f i)).stub := by
      by_cases hd : d ∈ Set.range (w (f i)).stub <;> simp [socket, p, external, hd]
    rw [← inBal_map (external w) (fun _ => rfl) (external_injective w),
        Multiset.map_tab, ← funext (sock_stub w edge f)]
    exact inBal_boundary (windows w f) (s := onPorts (sock w edge) (present w f))
      p (fun _ => and_comm) hstub h
  · intro h
    obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp h
    exact bal_tab.mpr ⟨_,matches_glue w edge f hinv hφ⟩
theorem injective_present (hf : Injective f) : Injective (present w f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have : i = j := hf (congrArg Sigma.fst h)
  subst j
  simpa [present] using h
theorem injective_sock (hf : Injective f) (hs : Injective (stubs edge f)) :
    Injective (onPorts (sock w edge) (present w f)) := by
  let s := onPorts (sock w edge) (present w f)
  have internal (i : I) (d : Dart (windows w f i).V)
      (hd : d ∉ Set.range (windows w f i).stub) (e : Dart (Vert (windows w f)))
      (he : s e = s (inc (windows w f) i d)) :
      e = inc (windows w f) i d := by
    obtain ⟨h₁,h₂⟩ := socket_unique w edge (f i) d hd _ _ he
    exact Prod.ext (injective_present w f hf h₁) h₂
  rw [Injective]
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_
    (fun i d h e he => (internal i d h e he.symm).symm)
  intro x
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_
    (fun i d h he => internal i d h _ he)
  intro y he
  rw [sock_stub, sock_stub] at he
  rw [hs (external_injective w he)]
end Grammar.Zipper
namespace Window
variable {k : I → ℕ} (w : ∀ i, Window b (k i))
public structure Boundary (φ : Stubs k → Stubs k) (l : ℕ) where
  msg : Stubs k → Socket ℕ
  fits : Fits φ msg
  small : ∀ s, (msg s).1 < 2^l ∧ (msg s).2 < 2^l
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.ext {I : Type} {k : I → ℕ} {φ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Stubs k → OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Stubs k} {l : ℕ} {x y : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary φ l} : Eq.{1} x.msg y.msg → Eq.{1} x y := by cases x; cases y; intros; simp_all
namespace Boundary
variable {φ : Stubs k → Stubs k} {l : ℕ}
public def get (y : Boundary φ l) (i : I) (s : Fin (k i)) := y.msg ⟨i,s⟩
public def code (φ : Stubs k → Stubs k) (l : ℕ) :
    Boundary φ l ↪ (Stubs k → Socket (Fin (2^l))) where
  toFun y s := (⟨_,(y.small s).1⟩,⟨_,(y.small s).2⟩)
  inj' := by
    intro y z h
    exact Boundary.ext <| funext fun s => congrArg
      (fun p : Socket (Fin (2^l)) => (p.1.val,p.2.val)) (congrFun h s)
public instance [Finite I] : Fintype (Boundary φ l) := by
  letI : Finite (Boundary φ l) := Finite.of_injective _ (code φ l).injective
  exact Fintype.ofFinite _
theorem card [Fintype I] (φ : Stubs k → Stubs k) (l : ℕ) :
    Fintype.card (Boundary φ l) ≤ 2^(2*l * ∑ i, k i) := by
  rw [Fintype.card_eq_nat_card]
  refine (Nat.card_le_card_of_injective _ (code φ l).injective).trans ?_
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sigma, two_mul,
    pow_mul, pow_add]
  simp only [Nat.card_fin]
  exact le_rfl
end Boundary
open Classical
private theorem match_filter [Finite I] {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {l : ℕ} (s : Dart (Vert w) → Socket ℕ)
    (hsmall : ∀ d, (s d).1 < 2^l ∧ (s d).2 < 2^l) (r : ℤ) :
    (if (glue w φ hinv).Match s then r else 0) =
      ∑ y : Boundary φ l,
        if ∀ i, (w i).G.Matched (w i).stub (y.get i) (s ∘ inc w i)
        then r else 0 := by
  have leg (y : Boundary φ l)
      (h : ∀ i, (w i).G.Matched (w i).stub (y.get i) (s ∘ inc w i)) :
      y.msg = s ∘ embedStub w :=
    funext fun d => ((h d.1).leg d.2).symm
  split
  · rename_i hm
    obtain ⟨hi,hf⟩ := (match_glue_iff ..).mp hm
    let y : Boundary φ l := ⟨_,hf,fun _ => hsmall _⟩
    rw [Fintype.sum_eq_single y]
    · exact (if_pos fun i => ⟨hi i, fun _ => rfl⟩).symm
    · exact fun z hz => if_neg fun h => hz (Boundary.ext (leg z h))
  · rename_i hm
    symm
    refine Finset.sum_eq_zero fun y _ => if_neg fun h => hm ?_
    refine (match_glue_iff ..).mpr ⟨fun i => (h i).flip, ?_⟩
    rw [← leg y h]
    exact y.fits
public def part {n : ℕ} (W : Window b n) (r : W.V → LocalRule) : (Fin n → Socket ℕ) → ℤ :=
  W.G.partition r W.stub
variable [Fintype I]
theorem factor {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {l : ℕ} (r : Vert w → LocalRule)
    (h : ∀ v, (r v).Small l) :
    (∑ᶠ s : (v : Vert w) → (r v).state,
      if (glue w φ hinv).Match (LocalRule.messages r s) then
        ∏ᶠ v, (r v).wt (s v)
      else 0)
    = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => r ⟨i,v⟩) (y.get i) := by
  let (i : I) := Fintype.ofFinite (w i).V
  let (v : Vert w) := Fintype.ofFinite (r v).state
  rw [finsum_eq_sum_of_fintype]
  simp_rw [fun s => match_filter w hinv (l := l) (LocalRule.messages r s)
    (fun d => ⟨(h d.1).fst (s d.1) d.2, (h d.1).snd (s d.1) d.2⟩)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [part, Map.partition_eq]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piCurry fun i v => (r ⟨i,v⟩).state) _ _ fun s => ?_
  rw [Fintype.prod_ite_zero, finprod_eq_prod_of_fintype, Fintype.prod_sigma]
  congr!
theorem deck_factor {D : Type} (L : Deck b D)
    {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {x : Fin b → Bool} (c : L.Cfg x) {f : Vert w → L.R}
    (hf : Multiset.tab f = c.rows)
    (hm : (glue w φ hinv).Match (onPorts L.sock f))
    {l : ℕ} (h : ∀ v, (L.rule (f v)).Small l) :
    L.weight c = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => L.rule (f ⟨i,v⟩)) (y.get i) := by
  rw [L.weight_eq c hf hm]
  exact factor w hinv (fun v => L.rule (f v)) h
end Window
variable {Y D : Type}
public def observations (terminal : X → Option (Fin b)) (bit : X → Bool) (m : Multiset X) :
    Multiset (Fin b × Bool) :=
  m.bind fun r => (terminal r).elim 0 fun i => {(i,bit r)}
section
variable (t : X → Option (Fin b)) (β : X → Bool)
theorem mem_observations (m : Multiset X) (i : Fin b) (y : Bool) :
    (i,y) ∈ observations t β m ↔ ∃ r ∈ m, t r = some i ∧ β r = y := by
  rw [observations, Multiset.mem_bind]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  cases (t r) <;> simp [@eq_comm _ i, @eq_comm _ y]
theorem observations_eq_zero (m : Multiset X) :
    observations t β m = 0 ↔ ∀ r ∈ m, t r = none := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h r hr
    cases he : t r with
    | none => rfl
    | some i => exact (h _ ((mem_observations ..).mpr ⟨r,hr,he,rfl⟩)).elim
  · rintro h ⟨i,y⟩ hi
    obtain ⟨r,hr,he,_⟩ := (mem_observations ..).mp hi
    rw [h r hr] at he
    cases he
theorem count_observations (m : Multiset X) (i : Fin b) :
    ((observations t β m).map Prod.fst).count i = (m.map t).count (some i) := by
  induction m using Multiset.induction_on with
  | empty => simp [observations]
  | cons r m ih =>
    unfold observations at ih ⊢
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.count_add, ih]
    cases he : t r <;> simp [he, Multiset.count_cons, Multiset.count_singleton, add_comm]
theorem observations_map (m : Multiset Y) (f : Y → X) :
    observations t β (m.map f) = observations (t ∘ f) (β ∘ f) m := by
  rw [observations, Multiset.bind_map]
  rfl
theorem observations_tab [Finite V] (f : V → X) :
    observations t β (Multiset.tab f) =
      observations (t ∘ f) (β ∘ f) (Multiset.tab id) := by
  rw [← observations_map, Multiset.map_tab]
  rfl
theorem observations_bind (m : Multiset Y) (f : Y → Multiset X) :
    observations t β (m.bind f) = m.bind (fun y => observations t β (f y)) :=
  Multiset.bind_assoc ..
end
namespace Knit
variable (L : Knit b D) {x : Fin b → Bool}
public def obs (m : Multiset L.R) := observations L.terminal L.bit m
public def terms (m : Multiset L.R) := (L.obs m).card
theorem roots_obs (m : Multiset L.R) :
    L.roots m = ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ :=
  (count_observations ..).symm
theorem exposes_obs (m : Multiset L.R) :
    L.Exposes x m ↔ ∀ i y, (i,y) ∈ L.obs m → y = x i := by
  simp only [obs, mem_observations]
  constructor
  · rintro h i y ⟨r,hr,he,rfl⟩
    exact h r hr i he
  · exact fun h r hr i he => h i _ ⟨r,hr,he,rfl⟩
theorem valid_obs (m : Multiset L.R) :
    L.Valid x m ↔ Bal L.sock m ∧
      ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ = 1 ∧
      ∀ i y, (i,y) ∈ L.obs m → y = x i := by
  rw [← roots_obs, ← exposes_obs]
  exact ⟨fun h => ⟨h.1,h.2,h.3⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
theorem terms_zero (m : Multiset L.R) :
    L.terms m = 0 ↔ ∀ r ∈ m, L.terminal r = none := by
  rw [terms, obs, Multiset.card_eq_zero, observations_eq_zero]
theorem Valid.terms {L} {m : Multiset (L : Knit b D).R} (h : L.Valid x m) :
    L.terms m = b := by
  suffices (L.obs m).map Prod.fst = Finset.univ.val by
    simpa [Knit.terms] using congrArg Multiset.card this
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := h.exists_match rfl
  rw [Multiset.ext]
  intro i
  rw [obs, count_observations, Multiset.map_tab, Multiset.count_tab]
  obtain ⟨v,hv,hu⟩ := (h.sound rfl hm).2.each i
  simp
  exact Fintype.card_eq_one_iff.mpr ⟨⟨v,hv⟩, fun y => Subtype.ext (hu y y.2)⟩
theorem terms_bind (m : Multiset X) (f : X → Multiset L.R) :
    L.terms (m.bind f) = (m.map (fun x => L.terms (f x))).sum := by
  rw [terms, obs, observations_bind, Multiset.card_bind]
  rfl
theorem mass_bind (q : ℕ) (m : Multiset X) (f : X → Multiset L.R) :
    L.mass q (m.bind f) = (m.map (fun x => L.mass q (f x))).sum := by
  rw [mass, Multiset.map_bind, Multiset.sum_bind]
  rfl
theorem cost_bind (m : Multiset X) (f : X → Multiset L.R) :
    L.cost (m.bind f) = (m.map (fun x => L.cost (f x))).sum := by
  rw [cost, Multiset.map_bind, Multiset.sum_bind]
  rfl
theorem card_le_mass {q : ℕ} (hq : 0 < q) (m : Multiset L.R) :
    m.card ≤ L.mass q m := by
  unfold mass
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, add_comm]
    exact Nat.add_le_add (Nat.one_le_pow _ _ hq) ih
end Knit
namespace Grammar
theorem finite_card_list [Finite X] {f : Y → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).length ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  let read (y : Y) (i : Fin n) := (f y)[i.val]?
  have hi : Injective read := by
    intro y z h
    apply hf
    refine List.ext_getElem? fun i => ?_
    by_cases he : i < n
    · exact congrFun h ⟨i,he⟩
    · simp [List.getElem?_eq_none ((hn y).trans (not_lt.mp he)),
        List.getElem?_eq_none ((hn z).trans (not_lt.mp he))]
  exact ⟨Finite.of_injective _ hi, by simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ hi⟩
theorem finite_card_soup [Finite X] {f : Y → Multiset X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).card ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  have inj : Injective (Multiset.toList (α := X)) :=
    LeftInverse.injective (g := (↑·)) (fun _ => by simp)
  exact finite_card_list (inj.comp hf) fun y => by simpa using hn y
private theorem read_list {a b : List X} {c d : List (Option X)}
    (h : a.map some ++ none :: c = b.map some ++ none :: d) :
    a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp at h
      obtain ⟨rfl,h⟩ := h
      simpa using ih h
theorem card_lists [Fintype I] [Finite X] {f : Y → I → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, ∑ i, (f y i).length ≤ n) :
    Nat.card Y ≤ (Nat.card X + 2)^(n + Fintype.card I) := by
  let enc (is : List I) (y : Y) := is.flatMap fun i => (f y i).map some ++ [none]
  have read (is : List I) (y z : Y) (h : enc is y = enc is z) :
      ∀ i ∈ is, f y i = f z i := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have he : (f y i).map some ++ none :: enc is y =
          (f z i).map some ++ none :: enc is z := by simpa [enc] using h
      obtain ⟨h₁,h₂⟩ := read_list he
      simpa using And.intro h₁ (ih h₂)
  have inj : Injective (enc Finset.univ.toList) :=
    fun y z h => hf (funext fun i => read _ y z h i (by simp))
  rw [show Nat.card X + 2 = Nat.card (Option X) + 1 by simp]
  refine (finite_card_list inj fun y => ?_).2
  simpa [enc, List.length_flatMap, Finset.sum_add_distrib] using hn y
theorem card_soups [Fintype I] {Z : I → Type} [∀ i, Finite (Z i)]
    {m : ℕ} (hm : ∀ i, Nat.card (Z i) ≤ m)
    {f : Y → ∀ i, Multiset (Z i)} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, ∑ i, (f y i).card ≤ n) :
    Nat.card Y ≤ (m + 2)^(n + Fintype.card I) := by
  let key (i : I) : Z i ↪ Fin m :=
    (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (hm i))
  have inj : Injective (fun y i => ((f y i).map (key i)).toList) := by
    intro y z h
    refine hf (funext fun i => Multiset.map_injective (key i).injective ?_)
    simpa using congrArg (fun l : List (Fin m) => (l : Multiset (Fin m))) (congrFun h i)
  simpa using card_lists inj (n := n) (fun y => by simpa using hn y)
end Grammar
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
namespace LoomGrid
variable {n m b : ℕ}
public abbrev V (n m : ℕ) := Fin (n+1) × Fin (m+1)
public def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j
@[simp] theorem turn_up_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((0,j),0) = ((0,j),0) := by simp [turn]
@[simp] theorem turn_up (i : Fin n) (j : Fin (m+1)) :
    turn ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [turn]
@[simp] theorem turn_right_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [turn]
@[simp] theorem turn_right (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [turn]
@[simp] theorem turn_down_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [turn]
@[simp] theorem turn_down (i : Fin n) (j : Fin (m+1)) :
    turn ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [turn]
@[simp] theorem turn_left_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,0),3) = ((i,0),3) := by simp [turn]
@[simp] theorem turn_left (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [turn]
public def grid (n m : ℕ) : Map (V n m) where
  flip := turn
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp
    · cases j using Fin.lastCases <;> simp
    · cases i using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp
@[simp] theorem flip : (grid n m).flip = turn := rfl
theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => exact .refl _
      | succ j ih =>
        apply ih.trans
        simpa using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')
section
open Map
theorem cell_glue (u r d l : Map.Plane) (closed : u + r + d + l = 0)
    (X : List Map.Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, h, add_comm, add_left_comm]
theorem row_sweep (u r d l : Fin (m+1) → Map.Plane)
    (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc)
    (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero =>
    simpa [List.ofFn_succ] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs
theorem area_prefix {t : ℕ} (f : Fin t → Map.Plane) (hb : b ≤ t)
    (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn (fun j => f (Fin.castLE hb j))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : List.ofFn (fun j => f (Fin.natAdd b j)) = List.replicate k 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
    rintro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact h _ (Nat.le_add_right ..)
  rw [List.ofFn_add, he, area_append]
  simp
public def start (hb : b ≤ m+1) (k : Fin b) : V n m :=
  (0, Fin.castLE hb k)
theorem disk (hb : b ≤ m+1) :
    (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by
    simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp)
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp)
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rw [sub_eq_add_neg]
    exact ha
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp))]
    simp
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp)
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  subst j
  exact Nat.not_lt_of_ge hj k.isLt
end
public def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none
theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · unfold terminal
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact Prod.ext (by rename_i h'; exact h'.1) rfl
    · simp
  · rintro rfl
    simp [terminal, start]
theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    rw [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))]
    exact disk hb
variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)
public abbrev State (v : V n m) :=
  {q : Bool × L.Word // L.ok v.1 v.2 q.1 q.2}
public def name {X : Type} [Finite X] (x : X) : ℕ := Finite.equivFin X x
theorem name_lt {X : Type} [Finite X] (x : X) : name x < Nat.card X :=
  (Finite.equivFin X x).isLt
theorem name_inj {X : Type} [Finite X] : Function.Injective (name (X:=X)) :=
  Fin.val_injective.comp (Finite.equivFin X).injective
public def label {v : V n m} (s : State L v) (p : Port) : ℕ :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1
public def rule (v : V n m) : LocalRule where
  state := State L v
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1
public def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2
public def run (a : α) : ∀ v, State L v :=
  fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩
theorem run_inj : Function.Injective (run L) := by
  intro a b h
  apply L.inj
  funext i
  exact congrArg (fun s => s.val.1) (congrFun h (i,0))
public def valid (u : ∀ v, State L v) : Prop :=
  (grid n m).Match (LocalRule.messages (rule L) u)
theorem valid_run (a : α) : valid L (run L a) := by
  rintro ⟨⟨i,j⟩,p⟩
  rw [flip]
  fin_cases p
  · cases i using Fin.cases <;> simp only [Fin.reduceFinMk, turn_up, turn_up_end] <;> rfl
  · cases j using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_right, turn_right_end] <;> rfl
  · cases i using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_down, turn_down_end] <;> rfl
  · cases j using Fin.cases <;> simp only [Fin.reduceFinMk, turn_left, turn_left_end] <;> rfl
theorem range_of_valid {u : ∀ v, State L v} (h : valid L u) :
    u ∈ Set.range (run L) := by
  let x i := (u (i,0)).val.1
  let y j := (u (0,j)).val.2
  have hx (i j) : (u (i,j)).val.1 = x i := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i,j.castSucc),1)
      rw [flip, turn_right] at he
      exact congrArg Prod.fst he
  have hy (i j) : (u (i,j)).val.2 = y j := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i.castSucc,j),2)
      rw [flip, turn_down] at he
      exact congrArg Prod.fst he
  obtain ⟨a,hx',hy'⟩ := L.onto x y (by
    intro i j
    rw [← hx i j, ← hy i j]
    exact (u (i,j)).property)
  exact ⟨a, funext (fun (i,j) => Subtype.ext (Prod.ext
    ((congrFun hx' i).trans (hx i j).symm)
    ((congrFun hy' j).trans (hy i j).symm)))⟩
theorem term_run (x : Fin b → Bool) (a : α) :
    (∀ v k, (slab L).terminal v = some k → (slab L).bit v (run L a v) = x k)
    ↔ lab a = x := by
  change (∀ v : V n m, ∀ k, terminal b v = some k → L.bit (L.col a v.2) = x k) ↔ _
  simp_rw [terminal_iff L.le]
  exact ⟨fun h => funext (fun k => (L.bit_col a k).symm.trans (h _ k rfl)),
    by rintro rfl v k rfl; exact L.bit_col a k⟩
theorem weight_run (a : α) :
    ∏ᶠ v, ((slab L).rule v).wt (run L a v) = wt a := by
  change ∏ᶠ v : V n m, (if v = (0,0) then L.score (L.col a v.2) else 1) = _
  rw [finprod_eq_single _ (0,0) (fun _ hv => if_neg hv), if_pos rfl]
  exact L.score_col a _
theorem push_sum {X Y : Type} {f : X → ℤ} {g : Y → ℤ}
    {e : Y → X} (he : Function.Injective e)
    (hz : ∀ x, x ∉ Set.range e → f x = 0)
    (hv : ∀ y, f (e y) = g y) :
    ∑ᶠ x, f x = ∑ᶠ y, g y := by
  rw [← funext hv, ← finsum_mem_range he, finsum_mem_def]
  refine finsum_congr (fun x => ?_)
  by_cases h : x ∈ Set.range e <;> simp [h, hz]
theorem value (x : Fin b → Bool) :
    (slab L).value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  rw [Slab.value]
  apply push_sum (run_inj L)
  · exact fun u hu => if_neg (fun h => hu (range_of_valid L h.1))
  · intro a
    rw [term_run L x a, weight_run L a]
    simp only [show (slab L).G.Match (LocalRule.messages (slab L).rule (run L a)) from valid_run L a,
      true_and]
theorem small {w : ℕ} (h : Nat.card L.Word ≤ 2^w) :
    (slab L).Small ((n+1)*(m+1)) (w+1) where
  size := by
    change Nat.card (V n m) ≤ _
    simp [V]
  small (v : V n m) := by
    have hl (s : State L v) (p : Port) : label L s p < 2^(w+1) := by
      unfold label
      split
      · exact (name_lt _).trans_le (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact (name_lt _).trans_le (by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ w+1 by omega)
          simpa [Nat.card_eq_fintype_card] using this)
    refine ⟨?_, hl, hl, ?_⟩
    · calc
        Nat.card (State L v) ≤ Nat.card (Bool × L.Word) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = 2 * Nat.card L.Word := by rw [Nat.card_prod]; simp [Nat.card_eq_fintype_card]
        _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ h
    · intro (s : State L v)
      change |if v = (0,0) then L.score s.val.2 else 1| ≤ 1
      split
      · have := L.small s.val.2
        rw [abs_le]
        omega
      · simp
end LoomGrid
open LoomGrid in
theorem Codec.Fast.slab {α : Type} {c : Codec α} {w k b : ℕ} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, |wt a| ≤ 1) :
    ∃ s : Slab b, s.Small ((b+k+6)^4) (w+10) ∧
      ∀ x, s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  have hs' (a) : (wt a).natAbs ≤ 1 := by
    have := abs_le.mp (hs a)
    omega
  let m := (2+b+1)*(k+1)
  have hb : b ≤ m+1 := by unfold m; rw [Nat.mul_succ]; omega
  have hm : k + (2+b)*k ≤ m+1 := by unfold m; rw [Nat.mul_succ, Nat.succ_mul (2+b)]; omega
  obtain ⟨L,hL⟩ := h.loom hl hw hs' hb hm
  refine ⟨_, (small L hL).mono ?_ (by omega), value L⟩
  have hn : 2+c.len+m+1 ≤ (b+k+6)^2 :=
    calc
      _ ≤ (2+b+2)*(k+2) := by
        have := h.len_le
        unfold m
        rw [Nat.mul_succ _ (k+1), Nat.succ_mul (2+b+1)]
        omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  rw [show 4 = 2+2 from rfl, pow_add]
  exact Nat.mul_le_mul hn (by omega)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchDecoder ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing
public abbrev Msg (w : ℕ) := Label w × Label w
public abbrev Bdy (w s : ℕ) := Fin s → Msg w
variable {w s : ℕ}
public def send (a : Msg w) : Signal := (a.1, a.2)
public def encode (x : Bdy w s) : Fin s → Signal := send ∘ x
public def diag (i : Label w) : Signal := (i,i)
theorem send_inj : Function.Injective (@send w) := by
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp [send, Fin.ext_iff]
theorem diag_inj : Function.Injective (@diag w) := fun _ _ e => Fin.ext (congrArg Prod.fst e)
@[simp] theorem diag_swap (i : Label w) : (diag i).swap = diag i := rfl
public def Fits (w : ℕ) (x : Signal) : Prop := x.1 < 2^w ∧ x.2 < 2^w
theorem Fits.mono {d} {x : Signal} (h : Fits d x) (hd : d ≤ w) : Fits w x :=
  let e := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  ⟨h.1.trans_le e, h.2.trans_le e⟩
theorem fits_diag (i : Label w) : Fits w (diag i) := ⟨i.isLt, i.isLt⟩
theorem fits_send (a : Msg w) : Fits w (send a) := ⟨a.1.isLt, a.2.isLt⟩
namespace Node
public def port (p : Port) : Dart Unit := ((),p)
public def legs (k : ℕ) : List (Dart Unit) := (List.ofFn port).take k
@[simp] theorem mem_legs {k : ℕ} (p : Port) : port p ∈ legs k ↔ p.val < k := by
  constructor
  · rintro h
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
    simp only [legs, List.getElem_take, List.getElem_ofFn, port, Prod.mk.injEq,
      true_and] at e
    subst p
    simp [legs] at hi
    exact hi.1
  · intro h
    have hl : p.val < (legs k).length := by simp [legs, h, p.isLt]
    exact List.mem_iff_getElem.mpr ⟨p.val,hl,by simp only [legs, List.getElem_take, List.getElem_ofFn, Fin.eta]⟩
variable {α : Type} [Finite α] (f : α → List Signal) (g : α → ℤ)
public def box : Network Unit where
  graph := ⟨id, fun _ => rfl⟩
  rule _ := {
    state := α
    msg a p := (f a)[p.val]?.getD (0,0)
    wt := g
  }
theorem good {k : ℕ} (hk : k ≤ 4) : (box f g).Good (legs k) where
  preconn := by rintro ⟨⟩ ⟨⟩; exact Map.reach_refl _ _
  stub _ _ := rfl
  nodup := (List.nodup_ofFn.mpr (fun _ _ e => congrArg Prod.snd e :
    Function.Injective port)).sublist (List.take_sublist _ _)
  disk := by
    intro u hu
    rw [Map.totalArea, finsum_unique]
    suffices ∀ i, k ≤ i → i ≤ 4 →
        Map.area ((legs i).map u) = Map.area ((legs k).map u) from this 4 hk le_rfl
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ i hi ih =>
      intro hi'
      let p : Port := ⟨i,hi'⟩
      have hz := hu.zero (port p) (by simpa [p] using hi) rfl
      have e : legs (i+1) = legs i ++ [port p] := by
        rw [legs, List.take_add_one,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi'),
          List.getElem_ofFn]
        rfl
      rw [e, List.map_append, List.map_singleton, hz, Map.area_concat_zero]
      exact ih (by omega)
theorem small {b : ℕ} (hc : Nat.card α ≤ 2^b) (hf : ∀ a, ∀ x ∈ f a, Fits b x)
    (hg : ∀ a, |g a| ≤ 1) (v) : ((box f g).rule v).Small b := by
  have fit (a : α) (p : Port) : Fits b ((f a)[p.val]?.getD (0,0)) := by
    by_cases h : p.val < (f a).length
    · rw [List.getElem?_eq_getElem h]; exact hf a _ (List.getElem_mem h)
    · rw [List.getElem?_eq_none (by omega)]
      exact ⟨Nat.two_pow_pos b, Nat.two_pow_pos b⟩
  exact ⟨hc, fun a p => (fit a p).1, fun a p => (fit a p).2, hg⟩
theorem eval {k : ℕ} (hk : k ≤ 4) (hl : ∀ a, (f a).length = k)
    (hf : Function.Injective f) (a : α) :
    (box f g).eval (legs k) (f a) = g a := by
  let A := box f g
  have eq (s : A.States) : (legs k).map (A.msg s) = f (s ()) := by
    apply List.ext_getElem
    · rw [List.length_map, hl (s ()), legs, List.length_take, List.length_ofFn, min_eq_left hk]
    · intro i h h'
      simp only [List.getElem_map, legs, List.getElem_take, List.getElem_ofFn]
      change (f (s ()))[i]?.getD _ = _
      rw [List.getElem?_eq_getElem h']
      rfl
  let s : A.States := fun _ => a
  have legally : A.Legal (legs k) s (f a) := by
    refine ⟨?_, eq s⟩
    rintro ⟨⟨⟩,p⟩ hp
    have h : (f a).length ≤ p.val := by
      rw [hl]
      exact not_lt.mp (fun e => hp ((mem_legs p).mpr e))
    change (f a)[p.val]?.getD (0,0) = ((f a)[p.val]?.getD (0,0)).swap
    rw [List.getElem?_eq_none h]
    rfl
  change A.eval (legs k) (f a) = _
  rw [Network.eval, finsum_eq_single _ s]
  · rw [if_pos legally, Network.weight, finprod_unique]
    rfl
  · intro t ht
    exact if_neg (fun h => ht (funext fun | () => hf ((eq t).symm.trans h.boundary)))
end Node
variable {d : ℕ}
public def Decoder (l : List (Fin s)) (M : Bdy w s → Label d → ℤ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (A : Network V) (p : Dart V) (t : List (Dart V)),
    A.Good (p::t) ∧
    (∀ v, (A.rule v).Small (3*d + 2*w)) ∧
    (∀ a, A.msg a p ∈ Set.range (@diag d)) ∧
    t.length = l.length ∧
    Nat.card V + 1 ≤ 2*l.length ∧
    ∀ x i, A.eval (p::t) (diag i :: l.map (encode x)) = M x i
namespace Decoder
open Node
open Network (left right)
theorem leaf (k : Fin s) (g : Msg w → Label d → ℤ) (hg : ∀ a i, |g a i| ≤ 1) :
    Decoder [k] (fun x i => g (x k) i) := by
  let f (p : Msg w × Label d) := [diag p.2, send p.1]
  have inj : Function.Injective f := by
    rintro ⟨_,_⟩ ⟨_,_⟩
    simp [f,diag_inj.eq_iff,send_inj.eq_iff]
    exact fun h h' => ⟨h',h⟩
  refine ⟨Unit, inferInstance, box f (Function.uncurry g), port 0, [port 1],
    good _ _ (by decide : 2 ≤ 4), small _ _ ?_ ?_ (fun _ => hg _ _),
    (fun a => ⟨(a ()).2,rfl⟩), rfl, by simp, fun x i => ?_⟩
  · rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro a b hb
    simp [f] at hb
    rcases hb with rfl|rfl
    · exact (fits_diag _).mono (by omega)
    · exact (fits_send _).mono (by omega)
  · exact eval _ _ (by decide : 2 ≤ 4) (fun _ => rfl) inj (x k,i)
variable {l r : List (Fin s)} {L R : Bdy w s → Label d → ℤ}
theorem fork (hL : Decoder l L) (hR : Decoder r R)
    (g : Label d → Label d → Label d → ℤ)
    (hg : ∀ i j k, |g i j k| ≤ 1) :
    Decoder (l ++ r) (fun x k => ∑ i, (∑ j, g i j k * R x j) * L x i) := by
  obtain ⟨V, _, A, p, t, ha, sa, ma, ht, hn, hL⟩ := hL
  obtain ⟨W, _, B, q, u, hb, sb, mb, hu, hn', hR⟩ := hR
  let f (a : Label d × Label d × Label d) := [diag a.1, diag a.2.1, diag a.2.2]
  have inj : Function.Injective f := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩
    simp [f,diag_inj.eq_iff]
  let C := box f (fun a => g a.2.1 a.2.2 a.1)
  let J : C.Joint B [port 0, port 1] (port 2) [] q u :=
    ⟨good _ _ (by decide : 3 ≤ 4), hb⟩
  let r' := u.map (right (V := Unit)) ++ []
  let I : J.graft.Joint A [left (port 0)] (left (port 1)) r' p t := ⟨J.good,ha⟩
  have sc : ∀ v, (C.rule v).Small (3*d + 2*w) := by
    refine small _ _ ?_ ?_ (fun _ => hg _ _ _)
    · rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro a b hb
      simp [f] at hb
      rcases hb with rfl|rfl|rfl <;> exact (fits_diag _).mono (by omega)
  have legsEq : I.legs = left (left (port 0)) :: (t.map right ++ r'.map left) := by
    simp [Network.Joint.legs]
  refine ⟨_, inferInstance, I.graft, left (left (port 0)), t.map right ++ r'.map left,
    legsEq ▸ I.good, I.small (J.small sc sb) sa, ?_, by simp [r',ht,hu], ?_, ?_⟩
  · intro a
    exact ⟨(a (.inl (.inl ()))).1,rfl⟩
  · simp [Nat.card_sum]
    omega
  intro x k
  rw [← legsEq, List.map_append]
  change I.graft.eval I.legs ([diag k] ++ l.map _ ++ r.map _) = _
  rw [I.eval_graft diag diag_inj ma rfl (by simp [ht])]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL, diag_swap]
  congr 1
  change J.graft.eval J.legs ([diag k, diag i] ++ r.map _) = _
  rw [← List.append_nil ([_,_] ++ _), J.eval_graft diag diag_inj mb rfl (by simp [hu])]
  apply Finset.sum_congr rfl
  intro j _
  rw [hR, diag_swap]
  congr 1
  exact eval _ _ (by decide : 3 ≤ 4) (fun _ => rfl) inj (k,i,j)
theorem finish (h : Decoder (List.ofFn id) L) (g : Label d → ℤ)
    (hg : ∀ i, |g i| ≤ 1) (z : ℤ) :
    ∃ t : Piece s, t.e = z ∧ (∀ v, (t.rule v).Small (3*d + 2*w)) ∧
      ∀ x : Bdy w s, t.eval (encode x) = ∑ i, g i * L x i := by
  obtain ⟨V, _, A, p, t, ha, sa, ma, ht, hn, hL⟩ := h
  simp only [List.length_ofFn, List.map_ofFn, Function.comp_id] at ht hn hL
  let f (i : Label d) := [diag i]
  let C := box f g
  let J : C.Joint A [] (port 0) [] p t := ⟨good _ _ (by decide : 1 ≤ 4), ha⟩
  have sc : ∀ v, (C.rule v).Small (3*d + 2*w) := by
    refine small _ _ ?_ ?_ hg
    · rw [Nat.card_fin]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro i b hb
      simp [f] at hb; subst b
      exact (fits_diag _).mono (by omega)
  have len : J.legs.length = s := by simp [Network.Joint.legs, ht]
  have size : Nat.card (Unit ⊕ V) ≤ 3*s := by simp [Nat.card_sum]; omega
  obtain ⟨u, hu, su, he⟩ := J.graft.to_piece J.good len (J.small sc sa) size z
  refine ⟨u,hu,su,fun x => ?_⟩
  rw [he, ← List.nil_append (List.ofFn _), ← List.append_nil ([] ++ _),
    J.eval_graft diag diag_inj ma rfl (by simp [ht])]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL, diag_swap]
  congr 1
  exact eval _ _ (by decide : 1 ≤ 4) (fun _ => rfl)
    (fun _ _ e => diag_inj (List.cons.inj e).1) i
end Decoder
public def splice (l : List (Fin s)) (x y : Bdy w s) : Bdy w s :=
  fun i => if i ∈ l then x i else y i
lemma splice_append (l r : List (Fin s)) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice (l ++ r) (splice l x y) z := by
  funext i
  by_cases h : i ∈ l <;> simp [splice,h]
lemma splice_comm {l r : List (Fin s)} (h : l.Disjoint r) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice r y (splice l x z) := by
  funext i
  by_cases hi : i ∈ l
  · simp [splice,hi,show i ∉ r from h hi]
  · simp [splice,hi]
public def Spanned (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ rep : Label d → Bdy w s, ∀ x, ∃ c : Label d → ℤ,
    (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * c i
public def Thin (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ (rep : Label d → Bdy w s) (M : Bdy w s → Label d → ℤ),
    Decoder l M ∧ ∀ x z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * M x i
variable {τ : Bdy w s → ℤ}
theorem Thin.leaf (k : Fin s) (h : Spanned τ d [k]) : Thin τ d [k] := by
  obtain ⟨rep,h⟩ := h
  choose g hg he using fun a => h (fun _ => a)
  refine ⟨rep, _, Decoder.leaf k g hg, fun x z => ?_⟩
  rw [show splice [k] x z = splice [k] (fun _ => x k) z by
    funext i
    by_cases hi : i = k <;> simp [splice,hi]]
  exact he _ _
theorem Thin.fork {l r} (hL : Thin τ d l) (hR : Thin τ d r)
    (hd : l.Disjoint r) (h : Spanned τ d (l ++ r)) : Thin τ d (l ++ r) := by
  obtain ⟨a,L,dL,eL⟩ := hL
  obtain ⟨b,R,dR,eR⟩ := hR
  obtain ⟨rep,h⟩ := h
  choose g hg eg using fun i j => h (splice l (a i) (b j))
  refine ⟨rep, _, dL.fork dR g hg, fun x z => ?_⟩
  have e : splice (l ++ r) x z = splice l x (splice r x z) := by
    rw [splice_append, show splice l x x = x by funext; simp [splice]]
  simp only [Finset.mul_sum]
  rw [e, eL]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [splice_comm hd, eR]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← splice_comm hd, splice_append, eg]
  simp only [Finset.sum_mul, mul_assoc]
theorem exists_digits (n : ℕ) (x : ℤ) (hx : |x| ≤ 2^n) :
    ∃ g : Fin (n+1) → ℤ, (∀ i, |g i| ≤ 1) ∧ x = ∑ i, 2^i.val * g i := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x, fun _ => by simpa using hx, by simp⟩
  | succ n ih =>
    rw [pow_succ, abs_le] at hx
    obtain ⟨g,hg,eq⟩ := ih (x/2) (by rw [abs_le]; omega)
    refine ⟨Fin.cons (x % 2) g, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero, abs_le]; omega
      | succ j => simpa using hg j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.val_succ,
        Fin.cons_succ, pow_succ', mul_assoc, ← Finset.mul_sum, ← eq]
      omega
public def Piece.small (t : Piece s) (b : ℕ) : Prop := ∀ v, (t.rule v).Small b
theorem Piece.small.mono {t : Piece s} {b c : ℕ} (h : t.small b) (hle : b ≤ c) : t.small c :=
  fun v => (h v).mono hle
public def Piece.term (t : Piece s) (x : Bdy w s) : ℝ := (2:ℝ)^t.e * (t.eval (encode x) : ℝ)
theorem Thin.expand (h : Thin τ d (List.ofFn id)) (e : ℤ)
    (n : ℕ) (hb : ∀ x, |τ x| ≤ 2^n) :
    ∃ t : Fin (n+1) → Piece s, (∀ k, (t k).small (3*d + 2*w)) ∧
      (∀ k, (t k).e = e + k.val) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ k, (t k).term x := by
  obtain ⟨a,M,hM,eq⟩ := h
  choose g hg eg using fun i => exists_digits n (τ (a i)) (hb _)
  choose t ht st et using fun k =>
    hM.finish (fun i => g i k) (fun i => hg i k) (e + k.val)
  refine ⟨t,st,ht,fun x => ?_⟩
  have decomp : τ x = ∑ k : Fin (n+1), 2^k.val * (t k).eval (encode x) := by
    have eq' := eq x x
    have sp (y : Bdy w s) : splice (List.ofFn id) y x = y := by
      funext; simp [splice]
    simp only [sp, eg, Finset.sum_mul] at eq'
    rw [eq', Finset.sum_comm]
    simp only [et, Finset.mul_sum, mul_assoc]
  rw [decomp]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.mul_sum,
    Piece.term, ht, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_natCast, mul_assoc]
theorem spanned_of_small_family {l} {I : Type} [Fintype I] (a : I → Bdy w s)
    (hI : Fintype.card I ≤ 2^d)
    (h : ∀ x, ∃ c : I → ℤ,
      (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (a i) z) * c i) :
    Spanned τ d l := by
  classical
  obtain ⟨f⟩ : Nonempty (I ↪ Label d) := Function.Embedding.nonempty_of_card_le (by
    simpa [Label] using hI)
  refine ⟨Function.extend f a (fun _ => default), fun x => ?_⟩
  obtain ⟨c,hc,ec⟩ := h x
  refine ⟨Function.extend f c 0, fun j => ?_, fun z => ?_⟩
  · by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      rw [f.injective.extend_apply]; exact hc i
    · rw [Function.extend_apply' _ _ _ hj]
      simp
  · rw [ec]
    refine Fintype.sum_of_injective f f.injective _ _ (fun j hj => ?_) (fun i => ?_)
    · rw [Function.extend_apply' c _ _ hj]
      simp
    · rw [f.injective.extend_apply, f.injective.extend_apply]
theorem card_bdy : Fintype.card (Bdy w s) = 2^(2*w*s) := by
  simp only [Bdy, Msg, Label, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    two_mul, pow_mul, pow_add]
theorem thin_wide (τ : Bdy w s → ℤ) (hs : 0 < s) :
    Thin τ (2*w*s) (List.ofFn id) := by
  classical
  have span (l) : Spanned τ (2*w*s) l :=
    spanned_of_small_family id card_bdy.le fun x =>
      ⟨fun y => if y = x then 1 else 0, fun y => by by_cases h : y=x <;> simp [h],
       fun z => by simp⟩
  suffices ∀ l : List (Fin s), l.Nodup → 0 < l.length → Thin τ (2*w*s) l from
    this _ (List.nodup_ofFn.mpr Function.injective_id) (by simpa)
  intro l
  induction l with
  | nil => simp
  | cons k l ih =>
    intro h _
    have hk := Thin.leaf k (span [k])
    by_cases hl : l = []
    · subst l; exact hk
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    exact hk.fork (ih hd (List.length_pos_iff.mpr hl))
      (fun _ hx => (List.mem_singleton.mp hx).symm ▸ hn) (span _)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorRound ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator.Round
open Function Finset
variable {M : ℕ}
public abbrev Header (M : ℕ) := Fin M × Fin (M+1) × Fin (4*M+1) × (Trial → Fin M)
public def volOf (a : Header M) : ℕ := a.2.1.val
public def degOf (a : Header M) : ℕ := a.2.2.1.val
public def targetsOf (a : Header M) := a.2.2.2
public def loadOf (Q : ℕ) (a : Header M) := Q * degOf a + volOf a
public abbrev DartStat := Option (Trial ⊕ Trial ⊕ Trial)
public abbrev Stat := Option DartStat
public abbrev less (k : Trial) : DartStat := some (.inl k)
public abbrev mass (k : Trial) : DartStat := some (.inr (.inl k))
public abbrev eligible (k : Trial) : DartStat := some (.inr (.inr k))
public def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) :
    DartStat → Prop
  | none => True
  | some (.inl k) => j < targetsOf a k
  | some (.inr (.inl k)) => j = targetsOf a k
  | some (.inr (.inr k)) => j = targetsOf a k ∧
      Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j
open Classical in
public def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0
public def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) : Prop :=
  volOf a = z none ∧ degOf a = z (some none) ∧
  (∀ k, Hit i k (degOf a) (targetsOf a k)
    (z (some (less k))) (z (some (mass k)))) ∧
  Pick i (targetsOf a) (fun k => loadOf Q a < 1024 * Q * z (some (eligible k))) a.1
public def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some s =>
      conv_rhs => rw [show 4 = ∑ _t : Port, (1:ℕ) by simp [Port]]
      exact sum_le_sum fun t _ => by split <;> omega
  check := Check Q
variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)
public abbrev total := Block.tot (system M Q) G p (h ∘ p)
theorem totalVol (i) : total G p Q h i none = vol p i := rfl
open Classical in
theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl
theorem totalDeg (i) : total G p Q h i (some none) = degree G p i := by
  simp [census, counts, degree]
theorem totalLess (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  classical
  rw [census, below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl
theorem totalMass (i k) :
    total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census, sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [if_pos]; rfl
  · exact fun _ _ e => by rw [if_neg]; exact e
theorem totalElig (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  classical
  intro j
  rw [census, sum_eq_single_of_mem j (mem_univ _)]
  · apply if_congr
    · exact and_iff_right rfl
    · rfl
    · rfl
  · intro _ _ hj
    rw [if_neg]; exact fun e => hj e.1
theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, totalDeg, totalLess, totalMass, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, degree, hit_iff, ←funext_iff]
  refine and_congr_right fun ht => ?_
  have ht (i) : targetsOf (h i) = targets G p i := congrFun ht i
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  have ok (i k) : loadOf Q (h i) < 1024 * Q * total G p Q h i (some (eligible k)) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
    rw [totalElig, ht, hl, hl, Ok, ← and_assoc]
    split
    · next h => exact (and_iff_right h).symm
    · next h => simp [h]
  simp only [ok, ht]
  rfl
theorem solved {n : V → Fin M} (hn : Injective n) :
    ∃! a, Block.Solution (system M Q) G p a := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    targets G p i)
  simp_rw [solution_iff]
  refine ⟨a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩, ?_⟩
  rintro b ⟨v, d, t, r⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))
public abbrev sums (M : ℕ) := Parent.sumScheme M 4
public abbrev Label (M : ℕ) := Block.Label (sums M) (Header M) Stat
public def merge (r : Label M) : Fin M := r.1.1
public def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (sums M) (system M Q)
variable {G p}
public def Valid (G : Map V) (n p : V → Fin M) (Q : ℕ) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u, p u, c u)) v)
variable {n : V → Fin M}
theorem valid (hn : Injective n) (hp : Led G n p) :
    ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)
theorem step (hn : Injective n) (hp : Led G n p) {c} (hc : Valid G n p Q c) :
    ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h, ok, eq⟩ := Block.Valid.solution (S := sums M) hc hn hp (solved G p Q hn).exists
  exact ⟨_, ((solution_iff ..).mp ok).2.2.2.step, fun v => congrArg Prod.fst (congrFun eq v)⟩
theorem stat_card : Nat.card Stat = 3074 := by
  simp [Nat.card_eq_fintype_card, Stat, DartStat, Trial]
public def expn := 1028 + 30 * 3074
theorem card (M : ℕ) : Nat.card (Label M) ≤ (M+2)^expn := by
  rw [Nat.card_prod, Nat.card_fun, stat_card, expn, pow_add, pow_mul]
  apply Nat.mul_le_mul
  · simp only [Header, Nat.card_prod, Nat.card_fin, Nat.card_fun, Trial]
    rw [show 1028 = 1 + (1 + (2 + 1024)) from rfl, pow_add, pow_add, pow_add, pow_one]
    generalize 1024 = z
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by rw [pow_two, mul_add, add_mul]; omega)
        (Nat.pow_le_pow_left (by omega : M ≤ M+2) z)))
  · generalize 3074 = z
    refine Nat.pow_le_pow_left ((sums M).card.trans ?_) _
    rw [show 30 = 3 * 10 from rfl, pow_mul]
    apply Nat.pow_le_pow_left
    rw [show 3=2+1 from rfl, pow_succ]
    have : 4 ≤ (M+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ M+2) 2
    exact le_trans (by omega) (Nat.mul_le_mul_right (M+2) this)
end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
section
variable {flavor : Flavor} [Working flavor]
public def PhaseA : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ F : Host s, F.Fast →
      ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x)
public def CompressionImpliesPhaseA : Prop := HasCompression → PhaseA
public def CompressionImpliesPhaseB : Prop := HasCompression → PhaseB
theorem diagonal_impossible (diag : HostDiagonal) (a : PhaseA) (b : PhaseB) : False := by
  obtain ⟨ta,a⟩ := a
  obtain ⟨tb,b⟩ := b
  obtain ⟨s,hs⟩ := Scale.exists_large (max ta tb)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  obtain ⟨F,hF,hdiag⟩ := diag s
  obtain ⟨A,As,Af,f⟩ := a s ha F hF
  obtain ⟨B,Bs,Bf,g⟩ := b s hb A As Af
  obtain ⟨x,hx⟩ := hdiag B Bs Bf
  have := ((f x).trans (g x)).diag hx
  norm_num at this
end
theorem NoCrossing.assemblyStep
    (diag : HostDiagonal) (patch : CrossingImpliesPatch)
    (compress : PatchImpliesCompression)
    (a : CompressionImpliesPhaseA)
    (b : CompressionImpliesPhaseB) :
    NoCrossing := by
  constructor
  intro crossing
  have h := compress (patch crossing)
  exact diagonal_impossible diag (a h) (b h)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCodec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Scale
open Codec
variable (s : Scale) {w : ℕ}
theorem pid_len : s.pidCodec.len = s.L := by simp [pidCodec]
theorem pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin, Nat.clog_le_iff_le_pow (by decide)]
  rw [D, N, ← pow_mul, Nat.mul_comm s.L]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
theorem header_len : s.headerCodec.len ≤ 3*s.L+2 := by
  rw [headerCodec, len_prod, len_prod, len_bool, s.pid_len]
  have := s.pin_len
  omega
theorem cables_len : s.cablesCodec.len = s.L*s.n := by simp [cablesCodec, len_pi]
theorem fast_pidCodec : s.pidCodec.Fast w s.L :=
  (fast_word _).mono (by rw [Nat.card_fin])
theorem fast_pinCodec : s.pinCodec.Fast w (s.B (10^8)) := by
  have h := s.pin_len
  rw [pinCodec, len_fin] at h
  refine (fast_fin _).mono ?_
  calc
    (Nat.clog 2 (s.D + 1) + 3) * 3 ≤ (2 * s.L + 1 + 3) * 3 := by omega
    _ = 6 * s.L + 12 := by ring
    _ ≤ 18 * s.L := by have := s.L_pos; omega
    _ ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul (s.lit_le_B (ten_pow_le_horizon (a := 2) (by decide) |>.trans' (by decide)) le_rfl) le_rfl
    _ ≤ s.B (1 + 1000000) := by rw [← s.B_add]
    _ ≤ s.B (10^8) := s.B_mono (by
      calc
        1 + 1000000 ≤ 2 * 1000000 := by omega
        _ ≤ 2 * 10^6 := Nat.mul_le_mul_left 2 (by decide)
        _ ≤ 10^7 := mul_ten_pow_le (by decide) (by decide)
        _ ≤ 10^8 := ten_pow_le (by decide))
theorem fast_headerCodec : s.headerCodec.Fast w (s.B (10^9)) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono (by
    have hL : s.L ≤ s.B (10^8) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^8) := s.B_pos _
    calc
      s.L + (1 + s.B (10^8) + 1) + 1 ≤ 5 * s.B (10^8) := by omega
      _ ≤ s.B 1 * s.B (10^8) := Nat.mul_le_mul_right _ (s.lit_le_B ((by decide : 5 ≤ 10 ^ 1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B (1 + 10^8) := (s.B_add 1 (10^8)).symm
      _ ≤ s.B (10^9) := s.B_mono (le_trans (Nat.add_le_add (ten_pow_pos 8) (le_refl (10^8))) (add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide))))
theorem fast_cablesCodec : s.cablesCodec.Fast w (s.B (peak+10^8)) :=
  (Fast.pi fun _ => fast_word _).mono (by
    simp only [Nat.card_fin]
    have hn : s.n + 1 ≤ s.B 1 * s.n := by
      have h2 := s.two_le_B (i := 1) le_rfl
      have hp := s.n_pos
      nlinarith
    calc
      s.L * (s.n + 1) ≤ s.B 1000000 * (s.B 1 * s.B peak) := Nat.mul_le_mul le_rfl hn
      _ = s.B (1000000 + (1 + peak)) := by rw [← s.B_add, ← s.B_add]
      _ ≤ s.B (peak + 10^8) := s.B_mono (by
        have h7 : 1000000 + 1 ≤ 10^8 := by
          calc
            1000000 + 1 ≤ 2 * 1000000 := by omega
            _ ≤ 2 * 10^6 := Nat.mul_le_mul_left 2 (by decide)
            _ ≤ 10^7 := mul_ten_pow_le (by decide) (by decide)
            _ ≤ 10^8 := ten_pow_le (by decide)
        calc
          1000000 + (1 + peak) = peak + (1000000 + 1) := by omega
          _ ≤ peak + 10^8 := Nat.add_le_add le_rfl h7))
theorem fast_invocCodec : s.invocCodec.Fast w (s.B (peak+10^9)) :=
  (s.fast_headerCodec.prod s.fast_cablesCodec).mono (by
    have h1 : s.B (10^9) ≤ s.B (peak + 10^8) :=
      s.B_mono ((ten_pow_le_peak (a := 9) (by decide)).trans (Nat.le_add_right _ _))
    have h2 : 1 ≤ s.B (peak + 10^8) := s.B_pos _
    calc
      s.B (10^9) + s.B (peak + 10^8) + 1 ≤ 3 * s.B (peak + 10^8) := by omega
      _ ≤ s.B 1 * s.B (peak + 10^8) := Nat.mul_le_mul_right _ (s.lit_le_B ((by decide : 3 ≤ 10 ^ 1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B (1 + (peak + 10^8)) := (s.B_add 1 _).symm
      _ ≤ s.B (peak + 10^9) := s.B_mono (by
        have h9 : 1 + 10^8 ≤ 10^9 :=
          (Nat.add_le_add (ten_pow_pos 8) (le_refl (10^8))).trans (add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide))
        rw [← Nat.add_assoc, Nat.add_comm 1 peak, Nat.add_assoc]
        exact Nat.add_le_add le_rfl h9))
theorem easy_neighbor {σ : Type} {S : Signals σ} {k : ℕ} {p : σ → s.pid}
    (h : s.pidCodec.Easy w S k p) (i : Fin s.L) :
    s.pidCodec.Easy w S (k+1) (fun x => s.neighbor (p x) i) := by
  intro j
  change Fin s.L at j
  exact (h j).map (fun b => if j = i then !b else b)
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostNetwork ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec Batcher
variable {s : Scale} {α : Type} {b h : ℕ}
public abbrev Pos (b : ℕ) := Fin (2 ^ b)
public abbrev Block (h : ℕ) (α : Type) := Pos h → α
public abbrev blockCodec (h : ℕ) (c : Codec α) : Codec (Block h α) :=
  pi fun _ => c
theorem testBit_hi (i : Pos b) {j : ℕ} (hj : b ≤ j) : i.val.testBit j = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj)
theorem pos_ext {i i' : Pos b} (e : ∀ j, j < b → i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext (Nat.eq_of_testBit_eq (fun j => (lt_or_ge j b).elim (e j)
    fun hj => by rw [testBit_hi i hj, testBit_hi i' hj]))
public def bitEquiv (b : ℕ) : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pos_ext (fun j hj => congrFun e ⟨j, hj⟩), by simp [Pos]⟩)
public def site (s : Scale) : s.pid ≃ Pos s.L := (bitEquiv _).symm
theorem site_testBit (p : s.pid) (j : ℕ) (hj : j < s.L) :
    (site s p).val.testBit j = p ⟨j, hj⟩ :=
  congrFun ((site s).symm_apply_apply p) ⟨j, hj⟩
theorem xorBit_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]
theorem site_neighbor (p : s.pid) (j : Fin s.L) :
    site s (s.neighbor p j) = xorBit j (site s p) := by
  apply pos_ext
  intro t ht
  rw [xorBit_bit, site_testBit _ _ ht, site_testBit _ _ ht]
  rcases j with ⟨j, hj⟩
  by_cases h : j = t
  · subst j; simp [Scale.neighbor]
  · simp [Scale.neighbor, Ne.symm h, h]
public def slot (s : Scale) (h : ℕ) : (s.pid × Pos h) ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)
theorem slot_val (p : s.pid) (i : Pos h) :
    (slot s h (p, i)).val = (site s p).val * 2^h + i.val := by
  rw [mul_comm, add_comm _ i.val]
  rfl
public def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))
theorem flatten_slot (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    flatten s h x (slot s h (p, i)) = x p i :=
  congrFun (congrFun ((flatten s h).symm_apply_apply x) p) i
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem bit_slot {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) (j : ℕ) :
    Bit w S k (fun x => (slot s h (p x, i)).val.testBit j) := by
  simp only [slot_val, mul_comm _ (2^h), Nat.testBit_two_pow_mul_add _ i.isLt]
  by_cases hj : j < h
  · simp only [if_pos hj]; exact Bit.const _
  · simp only [if_neg hj]
    by_cases hj' : j-h < s.L
    · simp only [site_testBit _ _ hj']
      exact hp _
    · simp only [testBit_hi _ (le_of_not_gt hj')]
      exact Bit.const _
public abbrev Dir (s : Scale) := Option (Fin s.L)
public def look (p : s.pid) : Dir s → s.pid := fun d => Option.elim d p (s.neighbor p)
theorem look_none (p : s.pid) : look p none = p := rfl
public abbrev star (x : s.pid → α) (p : s.pid) : Dir s → α := x ∘ look p
public def partnerIndex (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some ⟨j.val-h, by omega⟩, i)
theorem xorBit_slot (p : s.pid) (i : Pos h) (j : Fin (s.L+h)) :
    xorBit j (slot s h (p, i)) =
      slot s h (look p (partnerIndex s h j i).1, (partnerIndex s h j i).2) := by
  apply Fin.ext
  change partner _ _ = _
  rw [slot_val, slot_val]
  unfold partnerIndex
  split
  · rename_i hj
    exact partner_local _ i.isLt hj
  · rename_i hj
    simp only [look, Option.elim_some, site_neighbor]
    exact partner_cross _ i.isLt (le_of_not_gt hj)
theorem test_all_fin {n : ℕ} {R : Fin n → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (n*(k+1)) (fun x => ∀ i, R i x) := by
  simpa only [Nat.card_fin] using Test.all h
theorem fast_pi_fin {c : Codec α} (n : ℕ) (h : c.Fast w k) :
    (pi (fun _ : Fin n => c)).Fast w (n * (k+1)) := by
  simpa only [Nat.card_fin] using Fast.pi (fun _ : Fin n => h)
public structure Net (b : ℕ) (α : Type) where
  depth : ℕ
  dir : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block b α → Fin (depth+1) → Block b α
  zero (x) : run x 0 = x
  succ (x) (t : Fin depth) (i : Pos b) :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (xorBit (dir t) i))
namespace Net
public def output (N : Net b α) (x : Block b α) : Block b α :=
  N.run x (Fin.last _)
variable (N : Net (s.L+h) α)
public abbrev Trace := Fin (N.depth+1) → Block h α
public abbrev traceCodec (c : Codec α) : Codec N.Trace :=
  pi (fun _ => blockCodec h c)
public def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t i => N.run (flatten s h x) t (slot s h (p, i))
public def Check (p : s.pid) (x : Block h α) (v : Dir s → N.Trace) : Prop :=
  (∀ i, v none 0 i = x i) ∧
    ∀ (t : Fin N.depth) (i : Pos h),
      let a := partnerIndex s h (N.dir t) i
      v none t.succ i =
        N.upd t (slot s h (p, i)) (v none t.castSucc i) (v a.1 t.castSucc a.2)
theorem trace_check (x : s.pid → Block h α) (p : s.pid) :
    N.Check p (x p) (star (N.trace x) p) := by
  constructor
  · intro i
    change N.run _ 0 (slot s h (p, i)) = _
    rw [N.zero, flatten_slot]
  · intro t i
    dsimp only [star, Function.comp_apply, look_none, trace]
    rw [N.succ, xorBit_slot]
theorem check_iff (x : s.pid → Block h α) (v : s.pid → N.Trace) :
    (∀ p, N.Check p (x p) (star v p)) ↔ v = N.trace x := by
  refine ⟨fun hv => ?_, by rintro rfl; exact N.trace_check _⟩
  funext p t i
  induction t using Fin.induction generalizing p i with
  | zero =>
      exact ((hv p).1 i).trans ((N.trace_check x p).1 i).symm
  | succ t ih =>
      refine ((hv p).2 t i).trans (Eq.trans ?_ ((N.trace_check x p).2 t i).symm)
      exact congrArg₂ _ (ih _ _) (ih _ _)
public def last (v : N.Trace) : Block h α := v (Fin.last _)
theorem last_trace (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    N.last (N.trace x p) i = N.output (flatten s h x) (slot s h (p, i)) := rfl
public def testCost (c : Codec α) (k j : ℕ) :=
  2^h * (c.len * (k+k+2) + 1) + N.depth * (2^h * (c.len * (k+j+2)+1) + 1) + 1
variable {c : Codec α}
theorem fast_trace (hc : c.Fast w k) :
    (N.traceCodec c).Fast w ((N.depth+1) * (2^h * (k+1) + 1)) :=
  fast_pi_fin _ (fast_pi_fin _ hc)
public def Quick (c : Codec α) (w : ℕ) (S : Signals σ) (p : σ → s.pid) (k j : ℕ) : Prop :=
  ∀ t i (f g : σ → α), c.Easy w S k f → c.Easy w S k g →
    c.Easy w S j (fun x => N.upd t (slot s h (p x, i)) (f x) (g x))
theorem test {p : σ → s.pid} {x : σ → Block h α} {v : σ → Dir s → N.Trace} {j : ℕ}
    (hu : N.Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, (N.traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S (N.testCost c k j) (fun a => N.Check (p a) (x a) (v a)) := by
  have he (d t i) : c.Easy w S k (fun a => v a d t i) := ((hv d).apply t).apply i
  exact (test_all_fin fun i => (he none 0 i).eq (hx.apply i)).and (test_all_fin fun t =>
    test_all_fin fun i => (he _ _ _).eq (hu t i _ _ (he _ _ _) (he _ _ _)))
end Net
public def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  dir t := ((layers b).get t).j
  upd t i x y := if ((layers b).get t).minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun (logbook_succ x t) i
section
variable [LinearOrder α]
private theorem sorter_output (x : Block b α) :
    (sorter b α).output x = sort b true x :=
  logbook_last x
theorem sorter_depth (b : ℕ) (α : Type) [LinearOrder α] :
    (sorter b α).depth ≤ b ^ 2 :=
  length_layers _
theorem sorter_monotone (x : Block b α) : Monotone ((sorter b α).output x) := by
  rw [sorter_output]
  exact sort_monotone ..
theorem sorter_sum {A : Type*} [AddCommMonoid A] (x : Block b α) (f : α → A) :
    ∑ i, f ((sorter b α).output x i) = ∑ i, f (x i) := by
  rw [sorter_output]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using ((sort_perm b true x).map f).sum_eq
theorem sorter_eq_iff (x : Block b α) : (sorter b α).output x = x ↔ Monotone x := by
  refine ⟨fun h => h ▸ sorter_monotone x, fun hx => ?_⟩
  rw [sorter_output]
  exact List.ofFn_injective ((sort_perm b true x).eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr (fun _ _ h => sort_monotone _ _ h.le))
    (List.pairwise_ofFn.mpr (fun _ _ h => hx h.le)))
theorem sorter_quick {p : σ → s.pid} {c : Codec α} {j : ℕ}
    (hp : s.pidCodec.Easy w S k p)
    (hle : ∀ (x y : σ → α), c.Easy w S k x → c.Easy w S k y →
      Test w S j (fun a => x a ≤ y a)) :
    (sorter (s.L+h) α).Quick c w S p k (4*k+j+3) := by
  intro t i f g hf hg
  let l := (layers (s.L+h)).get t
  have hm : Test w S (k+k+1) (fun a => l.minSel (slot s h (p a, i)) = true) :=
    ((bit_slot hp i l.j).eq (bit_slot hp i l.a)).congr (by simp [Layer.minSel])
  have ht := hm.iff (hle _ _ hf hg)
  classical
  refine ((Easy.ite ht hf hg).mono (by omega)).congr ?_
  intro a
  change _ = (if l.minSel _ then min _ _ else max _ _)
  by_cases hl : f a ≤ g a
  · simp [hl]
  · simp [hl, min_eq_right (not_le.mp hl).le, max_eq_left (not_le.mp hl).le]
    cases l.minSel _ <;> simp
public def CheckSorted (p : s.pid) (x : Block h α) (v : Dir s → (sorter (s.L+h) α).Trace) : Prop :=
  (sorter (s.L+h) α).Check p x v ∧ ∀ i, (sorter (s.L+h) α).last (v none) i = x i
theorem checkSorted_iff (x : s.pid → Block h α) (v : s.pid → (sorter (s.L+h) α).Trace) :
    (∀ p, CheckSorted p (x p) (star v p)) ↔
      v = (sorter (s.L+h) α).trace x ∧ Monotone (flatten s h x) := by
  unfold CheckSorted
  rw [forall_and, Net.check_iff, ← sorter_eq_iff]
  apply and_congr_right
  rintro rfl
  simp only [star, Function.comp_apply, look_none, Net.last_trace]
  constructor
  · intro h'
    funext j
    obtain ⟨⟨p, i⟩, rfl⟩ := (slot s h).surjective j
    rw [h', flatten_slot]
  · intro e p i
    rw [e, flatten_slot]
theorem test_sorted {p : σ → s.pid} {x : σ → Block h α}
    {v : σ → Dir s → (sorter (s.L+h) α).Trace} {c : Codec α} {j : ℕ}
    (hu : (sorter (s.L+h) α).Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, ((sorter (s.L+h) α).traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S ((sorter (s.L+h) α).testCost c k j + 2^h * (c.len * (k+k+2)+1)+1)
      (fun a => CheckSorted (p a) (x a) (v a)) :=
  (Net.test _ hu hx hv).and (test_all_fin fun i =>
    (((hv none).apply (Fin.last _)).apply i).eq (hx.apply i))
end
public def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩
namespace Shift
open Classical
private def Owe (x j : ℕ) : Prop := ∀ t < j, x.testBit t = false
private theorem owe_succ (x j : ℕ) :
    Owe x (j+1) ↔ x % 2 = 0 ∧ Owe (x/2) j := by
  constructor
  · intro h
    have := h 0 (by omega)
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at this
    exact ⟨by omega, fun t ht => by rw [← Nat.testBit_add_one]; exact h _ (by omega)⟩
  · rintro ⟨hx, h⟩ (_|t) ht
    · simp [Nat.testBit_zero, hx]
    · rw [Nat.testBit_add_one]
      exact h _ (by omega)
private theorem borrow {x : ℕ} (hx : 0 < x) (j : ℕ) :
    (x-1).testBit j = (x.testBit j ^^ decide (Owe x j)) := by
  induction j generalizing x with
  | zero =>
      by_cases e : x % 2 = 1
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 0 by omega]
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 1 by omega]
  | succ j ih =>
      simp only [owe_succ, Nat.testBit_add_one]
      by_cases e : x % 2 = 0
      · rw [show (x-1)/2 = x/2 - 1 by omega]
        simpa [e] using (ih (x := x/2) (by omega))
      · rw [show (x-1)/2 = x/2 by omega]
        simp [e]
private theorem owe_xor_iff (i : Pos b) (t : Fin b) {j : ℕ} (hj : j ≤ t.val) :
    Owe (xorBit t i) j ↔ Owe i j := by
  unfold Owe
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [xorBit_bit, (ha.trans_le hj).ne']
private def source (t : ℕ) (i : Pos b) : Pos b :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)
private theorem source_test (t : ℕ) (i : Pos b) {j : ℕ} (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩
private theorem source_zero (i : Pos b) : source 0 i = i := by
  apply pos_ext; intro j hj
  simp [source_test _ _ hj]
private theorem source_last (i : Pos b) : source b i = prev i := by
  apply pos_ext
  intro j hj
  by_cases hi : i.val = 0
  · simp [source_test _ _ hj, hj, prev, hi, Owe, Nat.testBit_two_pow_sub_one]
  · simpa [source_test _ _ hj, hj, prev, hi] using (borrow (Nat.pos_of_ne_zero hi) j).symm
private theorem source_succ (t : Fin b) (i : Pos b) :
    source (t.val+1) i = if Owe i t then source t (xorBit t i) else source t i := by
  split
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj, xorBit_bit]
    rcases lt_trichotomy j t.val with h|h|h
    · simp [h, h.ne', show j < t.val+1 by omega, owe_xor_iff i t h.le]
    · subst j; simp [hi]
    · simp [h.ne, not_lt_of_ge h.le, show ¬ j < t.val+1 by omega]
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj]
    by_cases h : j = t.val
    · subst j; simp [hi]
    · simp only [show (j < t.val+1) = (j < t.val) by exact propext (by omega)]
end Shift
open Shift
open Classical in
public def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  dir t := t
  upd t i a y := if Owe i t then y else a
  run x t i := x (source t i)
  zero x := by funext i; simp [source_zero]
  succ x t i := by
    change x (source (t.val+1) i) = _
    rw [source_succ, apply_ite x]
    rfl
theorem shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := by unfold shift; rfl
theorem shift_output (x : Block b α) (i : Pos b) :
    (shift b α).output x i = x (prev i) :=
  congrArg x (source_last i)
private theorem test_owe {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p)
    (i : Pos h) (t : ℕ) :
    Test w S (t*(k+2)) (fun a => Owe (slot s h (p a, i)) t) := by
  have hm (j : Fin t) := (bit_slot hp i j.val).eq (Bit.const (k := 0) false)
  apply (test_all_fin hm).congr
  intro a
  exact ⟨fun e j hj => e ⟨j, hj⟩, fun e j => e _ j.isLt⟩
theorem shift_quick {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (c : Codec α) :
    (shift (s.L+h) α).Quick c w S p k ((s.L+h)*(k+2)+k+k+1) := by
  classical
  intro t i f g hf hg
  exact Easy.ite ((test_owe hp i t.val).mono (Nat.mul_le_mul_right _ t.isLt.le)) hg hf
theorem test_slot_zero {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) :
    Test w S ((s.L+h)*(k+2)) (fun a => (slot s h (p a, i)).val = 0) := by
  refine (test_owe hp i _).congr (fun a => ⟨fun h' => congrArg Fin.val (pos_ext (i' := 0) ?_), ?_⟩)
  · intro j hj
    rw [h' j hj]
    exact (Nat.zero_testBit _).symm
  · intro e _ _
    rw [e, Nat.zero_testBit]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoom ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
open Classical
public abbrev Scale.loomCap (s : Scale) := s.N * s.B (peak + 10^20)
public structure Loom (s : Scale) where
  R : Type
  [finite : Finite R]
  test : Env R → Prop
  mark : R → Bool
  label : R → s.pid × Bool
  D : Type
  [finiteD : Finite D]
  charge : R → D → ℤ
  exp : R → ℤ
  weight : R → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
namespace Loom
public noncomputable instance _inst_45cc_finite_1 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom s), Finite.{1} self.R := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.finite
public noncomputable instance _inst_45cc_finiteD_2 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom s), Finite.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.finiteD
variable {s : Scale} (L : Loom s) {V : Type}
public def Woven (G : Map V) (f : V → L.R) : Prop :=
  ∀ v, L.test (G.env f v)
public def Weavable (m : Multiset L.R) : Prop :=
  ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
    Multiset.tab f = m ∧ L.Woven G f
public def Inputs (x : s.Input) (m : Multiset L.R) : Prop :=
  ((m.filter fun r => L.mark r).map L.label) = Multiset.tab fun p => (p, x p)
public structure Checks (x : s.Input) (m : Multiset L.R) : Prop where
  inputs : L.Inputs x m
  charges : ∀ d, (m.map L.charge).sum d ≤ 0
  size : m.card ≤ s.loomCap
  lo : -(s.D : ℤ) ≤ (m.map L.exp).sum
  hi : (m.map L.exp).sum ≤ 0
public structure Valid (x : s.Input) (m : Multiset L.R) : Prop extends L.Checks x m where
  weavable : L.Weavable m
public abbrev Config (x : s.Input) := {m // L.Valid x m}
public instance (x : s.Input) : Finite (L.Config x) :=
  Multiset.finite_of_cardBound s.loomCap (fun _ h => h.size)
public def term (m : Multiset L.R) : ℝ :=
  cash (m.map L.exp).sum * (m.map L.weight).prod
public def val (x : s.Input) : ℝ := ∑ᶠ m : L.Config x, L.term m.val
public structure Neat (G : Map V) (f : V → L.R) : Prop where
  woven : L.Woven G f
  inj : Function.Injective f
  unique : ∀ H, L.Woven H f → H = G
  preconn : G.Preconn
  sparse : G.Sparse (s.N * s.L)
public def Regular : Prop :=
  ∀ x m, L.Valid x m →
    ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
      Multiset.tab f = m ∧ L.Neat G f
public structure CutParams where
  sep : MesoScheme s
  name : L.R ↪ Fin s.mesoNames
namespace CutParams
variable {L} (P : CutParams L)
public abbrev Alphabet := P.sep.alphabet
public abbrev Color := L.R × P.Alphabet
public def good (e : Env P.Color) : Prop :=
  L.test (e.map Prod.fst) ∧
    P.sep.test (e.map fun a => (P.name a.1, a.2))
public abbrev Row := {e : Env P.Color // P.good e}
public def base (r : P.Row) : L.R := r.val.self.1
public def key (r : P.Row) : Fin s.mesoNames :=
  P.sep.key r.val.self.2
public def sock (r : P.Row) := r.val.sock
end CutParams
public abbrev Receipt (s : Scale) := Bool × (s.pid × Bool)
public def ticket (j : ℤ) (a : s.pid × Bool) : Receipt s → ℤ :=
  postAt (true,a) j + postAt (false,a) (-j)
public def money (r : L.R) : Receipt s → ℤ :=
  ticket (if L.mark r then 1 else 0) (L.label r)
namespace CutParams
variable {L} (P : CutParams L)
public abbrev soup : Soup s where
  Row := P.Row
  Coord := Receipt s ⊕ (L.D ⊕ Socket (Dart P.Color))
  Key := Fin s.mesoNames
  charge r := Sum.elim (L.money (P.base r)) (Sum.elim (L.charge (P.base r)) (socketCharge P.sock r))
  extCharge p b := Sum.elim (ticket (-1) (p,b)) 0
  threshold _ := false
  exp := L.exp ∘ P.base
  weight := L.weight ∘ P.base
  weight_bound _ := L.weight_bound _
  cap := s.loomCap
  key := P.key
end CutParams
theorem sum_money (m : Multiset L.R) :
    (m.map L.money).sum = ((((m.filter fun r => L.mark r).map L.label).map (ticket 1)).sum) := by
  rw [Multiset.map_map, sum_filter_post]
  congr 2
  funext r
  simp only [money, Function.comp_apply]
  split
  · rfl
  · simp [ticket]
theorem sum_ticket (m : Multiset (s.pid × Bool)) (j : ℤ) (b : Bool) (a : s.pid × Bool) :
    (m.map (ticket j)).sum (b,a) = (m.count a : ℤ) * (if b then j else -j) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
      Nat.cast_add, add_mul]
    cases b <;> by_cases e : a = t <;> simp [ticket, postAt, e, add_comm]
theorem money_le_iff (x : s.Input) (m : Multiset L.R) :
    (∀ r, (m.map L.money).sum r + ∑ p, ticket (-1) (p,x p) r ≤ 0) ↔ L.Inputs x m := by
  have ext (r : Receipt s) :
      ∑ p, ticket (-1) (p,x p) r =
        ((Multiset.tab fun p => (p,x p)).map (ticket (-1))).sum r := by
    rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  simp only [sum_money, ext, Receipt, Prod.forall, sum_ticket, Inputs]
  constructor
  · intro h
    exact Multiset.ext.mpr fun a => by
      have h₁ := h true a.1 a.2
      have h₂ := h false a.1 a.2
      simp at h₁ h₂
      omega
  · rintro h (_|_) a <;> rw [h] <;> simp
namespace CutParams
variable {L} (P : CutParams L)
theorem soup_charges (m : Multiset P.Row) :
    P.soup.charges m =
      Sum.elim ((m.map P.base).map L.money).sum
        (Sum.elim ((m.map P.base).map L.charge).sum (m.map (socketCharge P.sock)).sum) := by
  rw [Soup.charges, Multiset.map_map, Multiset.map_map]
  induction m using Multiset.induction_on with
  | empty => funext c; rcases c with _ | _ | _ <;> rfl
  | cons r m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    funext c; rcases c with _ | _ | _ <;> rfl
theorem soup_exponent (m : Multiset P.Row) :
    P.soup.exponent m = ((m.map P.base).map L.exp).sum := by
  rw [Multiset.map_map]
  rfl
theorem soup_term (m : Multiset P.Row) :
    P.soup.term m = L.term (m.map P.base) := by
  rw [term, Multiset.map_map, Multiset.map_map]
  rfl
theorem soup_valid_iff (x : s.Input) (m : Multiset P.Row) :
    P.soup.Valid x m ↔ L.Checks x (m.map P.base) ∧ Bal P.sock m := by
  have c :
      (∀ a, P.soup.charges m a + ∑ p, P.soup.extCharge p (x p) a ≤
        (P.soup.threshold a).toNat) ↔
      L.Inputs x (m.map P.base) ∧
        (∀ d, ((m.map P.base).map L.charge).sum d ≤ 0) ∧ Bal P.sock m := by
    rw [P.soup_charges]
    simp only [soup, Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
      Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, money_le_iff,
      socketCharge_le_iff]
  constructor
  · rintro ⟨size, lo, hi, charge⟩
    rw [P.soup_exponent] at lo hi
    obtain ⟨i,u,b⟩ := c.mp charge
    exact ⟨⟨i, u, by rw [Multiset.card_map]; exact size, lo, hi⟩, b⟩
  · rintro ⟨⟨i,u,size,lo,hi⟩,b⟩
    rw [Multiset.card_map] at size
    rw [← P.soup_exponent] at lo hi
    exact ⟨size, lo, hi, c.mpr ⟨i,u,b⟩⟩
public def label (r : P.Row) : P.Alphabet := r.val.self.2
public def Certified (G : Map V) (f : V → L.R) (c : V → P.Alphabet) : Prop :=
  ∀ v, P.sep.test (G.env (fun u => (P.name (f u), c u)) v)
variable {P} {r : V → P.Row} {G : Map V} {f : V → L.R}
theorem of_match (hg : G.Match (onPorts P.sock r))
    (hf : ∀ v, P.base (r v) = f v) :
    (∀ v, (r v).val = G.env (fun u => (f u, P.label (r u))) v) ∧
      L.Woven G f ∧ P.Certified G f (P.label ∘ r) := by
  have he (v : V) : (r v).val = G.env (fun u => (f u, P.label (r u))) v := by
    simpa only [← hf] using! (Map.match_env (e := fun u => (r u).val)).mp hg v
  have hb (v : V) : P.good (G.env (fun u => (f u, P.label (r u))) v) := by
    rw [← he]
    exact (r v).property
  exact ⟨he, fun v => (hb v).1, fun v => (hb v).2⟩
variable {x : s.Input}
theorem flatten_valid {m : Multiset P.Row} (h : P.soup.Valid x m) :
    L.Valid x (m.map P.base) := by
  obtain ⟨W,_,g,rfl⟩ := Multiset.exists_tab m
  obtain ⟨checks,bal⟩ := (P.soup_valid_iff ..).mp h
  obtain ⟨H,hH⟩ := bal_tab.mp bal
  exact ⟨checks, W, _, _, H, (Multiset.map_tab ..).symm, (of_match hH (fun _ => rfl)).2.1⟩
public def flatten (P : CutParams L) (m : P.soup.Config x) : L.Config x :=
  ⟨m.val.map P.base, flatten_valid m.property⟩
theorem lift_neat (P : CutParams L) [Finite V]
    (h : L.Neat G f) (hchecks : L.Checks x (Multiset.tab f)) :
    ∃ r : V → P.Row,
      ((Multiset.tab r).map P.base = Multiset.tab f) ∧
      P.soup.Valid x (Multiset.tab r) ∧ G.Match (onPorts P.sock r) ∧
      Cut G (P.name ∘ f) (P.key ∘ r) s.mesoShrink s.mesoSize ∧
      ∀ m, P.soup.Valid x m → m.map P.base = Multiset.tab f → m = Multiset.tab r := by
  have hn : Function.Injective (P.name ∘ f) := P.name.injective.comp h.inj
  obtain ⟨c,hc,huniq⟩ := P.sep.valid G _ hn
  let r (v : V) : P.Row :=
    ⟨G.env (fun u => (f u, c u)) v, h.woven v, hc v⟩
  have hr : G.Match (onPorts P.sock r) := Map.match_env_of G (fun u => (f u, c u))
  have hb : (Multiset.tab r).map P.base = Multiset.tab f := Multiset.map_tab ..
  refine ⟨r, hb, ?_, hr, P.sep.cut G _ hn c hc, ?_⟩
  · rw [P.soup_valid_iff, hb]
    exact ⟨hchecks, bal_tab.mpr ⟨G, hr⟩⟩
  intro m hm hm'
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq hm'
  obtain ⟨H,hH⟩ := bal_tab.mp ((P.soup_valid_iff ..).mp hm).2
  obtain ⟨he, hw, hc'⟩ := of_match hH hg
  have := h.unique H hw
  subst H
  have hgc (v : V) : P.label (g v) = c v := congrFun (huniq _ hc') v
  congr 1
  funext v
  exact Subtype.ext (by simp only [he, hgc]; rfl)
variable (P)
theorem bijective_flatten (hL : L.Regular) (x : s.Input) :
    Function.Bijective (P.flatten (x := x)) := by
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨m,hm⟩
  obtain ⟨W,_,g,H,rfl,h⟩ := hL _ _ hm
  obtain ⟨r,hb,hv,_,_,hu⟩ := P.lift_neat h hm.toChecks
  exact ⟨⟨_,hv⟩, Subtype.ext hb, fun m' hm' =>
    Subtype.ext (hu _ m'.property (congrArg Subtype.val hm'))⟩
theorem soup_val (hL : L.Regular) (x : s.Input) :
    P.soup.val x = L.val x := by
  simp only [Soup.val, val, P.soup_term]
  exact finsum_comp_equiv (Equiv.ofBijective _ (P.bijective_flatten hL x))
    (f := fun m => L.term m.val)
end CutParams
theorem sum_key_load_le {Y K C : Type} [Finite C] [Fintype K] (m : Multiset Y)
    (key : Y → K) (q : Y → C → ℤ) :
    (∑ k, load (((m.filter fun y => key y = k).map q).sum)) ≤ (m.map (load ∘ q)).sum := by
  refine (Finset.sum_le_sum (fun k _ => load_multiset_sum_le ..)).trans ?_
  simp_rw [sum_filter_post]
  rw [← Multiset.sum_map_sum]
  simp
theorem money_sparse {x : s.Input} {m : Multiset L.R} (hm : L.Inputs x m) :
    (m.map (load ∘ L.money)).sum ≤ s.N * 2 := by
  calc
    _ ≤ (m.map (fun r => if L.mark r then 2 else 0)).sum := by
      apply Multiset.sum_map_le_sum_map
      intro r _
      rw [Function.comp_apply, money]
      split
      · exact (load_add_le ..).trans (Nat.add_le_add (load_postAt_le ..) (load_postAt_le ..))
      · simp [ticket, load_zero]
    _ = (m.filter fun r => L.mark r).card * 2 := by
      rw [← sum_filter_post]
      simp
    _ = _ := by
      rw [← Multiset.card_map L.label, hm, Multiset.card_tab]
      simp [Scale.pid, Scale.N]
namespace CutParams
variable {L} (P : CutParams L) [Finite V] {x : s.Input}
theorem sparsity_le {G : Map V} {r : V → P.Row}
    (hg : G.Match (onPorts P.sock r)) (hconn : G.Preconn)
    (hv : P.soup.Valid x (Multiset.tab r)) :
    P.soup.sparsity (Multiset.tab r) ≤
      (G.cross (P.key ∘ r) + 1) * (1 + Nat.card L.D) +
        (s.N * 2 + G.cross (P.key ∘ r) * 2) := by
  let m := Multiset.tab r
  let g := P.soup.group m
  let q := P.key ∘ r
  let money k := load (((g k).map (L.money ∘ P.base)).sum)
  let socket k := load (((g k).map (socketCharge P.sock)).sum)
  let active (k : P.soup.Key) := if k ∈ Set.range q then 1 + Nat.card L.D else 0
  have hmoney : ∑ k, money k ≤ s.N * 2 := by
    have h := L.money_sparse (flatten_valid hv).inputs
    rw [Multiset.map_map] at h
    exact (sum_key_load_le m P.key (L.money ∘ P.base)).trans h
  have hsocket : ∑ k, socket k ≤ _ := socketCharge_sparse P.key hg
  have hactive : ∑ k, active k ≤ (G.cross q + 1) * (1 + Nat.card L.D) := by
    calc
      _ = Nat.card (Set.range q) * (1 + Nat.card L.D) := by
        unfold active
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        change _ = Nat.card {k // k ∈ Set.range q}
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ _ := Nat.mul_le_mul_right _ (G.card_range_le_cross_add_one hconn _)
  refine le_trans ?_ (Nat.add_le_add hactive (Nat.add_le_add hmoney hsocket))
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  change @ite _ (g k = 0) ?_ 0 1 + load (P.soup.charges (g k)) ≤ _
  split
  next h =>
    rw [h]
    simp [Soup.charges, load_zero]
  next h =>
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero h
    unfold g Soup.group at hz
    simp only [Multiset.mem_filter] at hz
    obtain ⟨hz,hk⟩ := hz
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hz
    have he : active k = 1 + Nat.card L.D := if_pos ⟨v,hk⟩
    rw [he, P.soup_charges, load_sum_elim, load_sum_elim, Multiset.map_map]
    change 1 + (money k + (?_ + socket k)) ≤ _
    calc
      _ ≤ 1 + (money k + (Nat.card L.D + socket k)) :=
        Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add (load_le_card _) le_rfl))
      _ = _ := by ac_rfl
theorem sparse_result (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1)
    {m : Multiset P.Row} (hv : P.soup.Valid x m) :
    P.soup.sparsity m ≤ s.N * s.B (peak-gap) ∧
    ∀ k, (P.soup.group m k).card ≤ s.mesoSize := by
  have raw := flatten_valid hv
  obtain ⟨W, _, f, G, he, h⟩ := hL _ _ raw
  rw [← he] at raw
  obtain ⟨r, _, _, hg, cut, hu⟩ := P.lift_neat h raw.toChecks
  have := hu m hv he.symm
  subst m
  constructor
  · have hsize : Nat.card W ≤ s.loomCap := (Multiset.card_tab f ▸ raw.size)
    have hgap10 : 10 ^ 20 + 10 ≤ gap / 2 := by
      have h1 : 10 ^ 899 ≤ gap / 2 := by
        rw [gap_eq]
        exact le_trans (ten_pow_le_div (a := 900) (b := 1) (c := 899) (by decide))
          (Nat.div_le_div_left (by decide) (by decide))
      have h2 : 10 ^ 20 + 10 ^ 20 ≤ 10 ^ 899 := add_ten_pow_le (by decide) (by decide)
      have h3 : 10 ≤ 10 ^ 20 := (by decide : 10 ≤ 10 ^ 1).trans (ten_pow_le (by decide))
      exact (Nat.add_le_add_left h3 _).trans (h2.trans h1)
    have h950 : 10 ^ 950 + 1000000 ≤ peak := by
      rw [peak_eq]
      have h1 : 1000000 ≤ 10 ^ 950 := (by omega : 1000000 ≤ 10^6).trans (ten_pow_le (by decide))
      exact (Nat.add_le_add le_rfl h1).trans (add_ten_pow_le (a := 950) (b := 950) (c := 1000) (by decide) (by decide))
    have hgap_pk : 3 * gap / 2 ≤ peak := by
      have h1 : 3 * gap ≤ 10 ^ 901 := by rw [gap_eq]; exact mul_ten_pow_le (by decide) (by decide)
      exact (Nat.div_le_self _ _).trans (h1.trans (ten_pow_le_peak (by decide)))
    have h2g : 3 * gap / 2 + gap / 2 ≤ 2 * gap := by clear hsize hgap10 h950 hgap_pk; omega
    have hsub1 : 10 ^ 950 + 1000000 + 1 ≤ peak + 10 ^ 20 + 1 :=
      Nat.add_le_add (h950.trans (Nat.le_add_right _ _)) le_rfl
    have hsub2 : peak + 10 ^ 20 + 1 ≤ 2 * gap + (peak - 3 * gap / 2) := by
      have hg2 : 10 ^ 20 + 1 ≤ gap / 2 := (Nat.add_le_add le_rfl (by decide : 1 ≤ 10)).trans hgap10
      have h1 : peak + (10 ^ 20 + 1) ≤ peak + gap / 2 := Nat.add_le_add le_rfl hg2
      have h2 : peak + gap / 2 = (peak - 3 * gap / 2) + (3 * gap / 2 + gap / 2) := by
        have := Nat.sub_add_cancel hgap_pk
        rw [← Nat.add_assoc, this]
      have h3 : (peak - 3 * gap / 2) + (3 * gap / 2 + gap / 2) ≤ (peak - 3 * gap / 2) + 2 * gap :=
        Nat.add_le_add le_rfl h2g
      rw [Nat.add_assoc]
      exact (h1.trans (h2.le.trans h3)).trans_eq (Nat.add_comm _ _)
    have hc : G.cross (P.key ∘ r) ≤ s.N * s.B (peak - 3*gap/2) := by
      apply (Nat.mul_le_mul_left_iff (show 0 < s.mesoShrink from s.B_pos _)).mp
      refine (cut.bound _ h.sparse).trans ?_
      have ht1 : Nat.card W ≤ s.N * s.B (peak + 10^20) := hsize
      have ht2 : s.mesoSize * (s.N * s.L) ≤ s.N * s.B (10^950 + 1000000) := by
        change s.B (10^950) * (s.N * s.B 1000000) ≤ _
        rw [mul_left_comm, ← s.B_add]
      calc
        Nat.card W + s.mesoSize * (s.N * s.L)
            ≤ s.N * (s.B (peak + 10^20) + s.B (10^950 + 1000000)) := by
              rw [mul_add]; exact Nat.add_le_add ht1 ht2
        _ ≤ s.N * s.B (peak + 10^20 + 1) := Nat.mul_le_mul_left _
              (s.B_add_le le_rfl hsub1)
        _ ≤ s.N * s.B (2 * gap + (peak - 3 * gap / 2)) := Nat.mul_le_mul_left _
              (s.B_mono hsub2)
        _ = s.mesoShrink * (s.N * s.B (peak - 3 * gap / 2)) := by
              rw [s.B_add, mul_left_comm]
    refine (P.sparsity_le hg h.preconn hv).trans ?_
    have hN : 1 ≤ s.N := s.N_pos
    have hB1 : 1 ≤ s.B (peak - 3 * gap / 2) := s.B_pos _
    have h1D : 1 + Nat.card L.D ≤ s.B 2 := by
      have h1 : 1 + Nat.card L.D ≤ 2 * s.B 1 := by
        have hb := s.two_le_B (i := 1) le_rfl; clear hsize hgap10 h950 hgap_pk h2g hsub1 hsub2 hc; omega
      exact h1.trans (by rw [show (2:ℕ) = 1+1 by decide, s.B_add]; exact Nat.mul_le_mul_right _ (s.two_le_B le_rfl))
    have hc1 : G.cross (P.key ∘ r) + 1 ≤ s.N * s.B (peak - 3 * gap / 2 + 1) := by
      calc
        G.cross (P.key ∘ r) + 1 ≤ 2 * (s.N * s.B (peak - 3 * gap / 2)) := by
          have : 1 ≤ s.N * s.B (peak - 3 * gap / 2) := Nat.mul_pos hN hB1; omega
        _ ≤ s.N * (s.B 1 * s.B (peak - 3 * gap / 2)) := by
          rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (s.two_le_B le_rfl))
        _ = s.N * s.B (peak - 3 * gap / 2 + 1) := by rw [← s.B_add, add_comm 1]
    have hterm1 : (G.cross (P.key ∘ r) + 1) * (1 + Nat.card L.D) ≤
        s.N * s.B (peak - 3 * gap / 2 + 3) := by
      calc
        _ ≤ (s.N * s.B (peak - 3 * gap / 2 + 1)) * s.B 2 := Nat.mul_le_mul hc1 h1D
        _ = s.N * s.B (peak - 3 * gap / 2 + 3) := by rw [mul_assoc, ← s.B_add]
    have hterm2 : s.N * 2 + G.cross (P.key ∘ r) * 2 ≤
        s.N * s.B (peak - 3 * gap / 2 + 2) := by
      have : s.N * 2 + G.cross (P.key ∘ r) * 2 ≤ 4 * (s.N * s.B (peak - 3 * gap / 2)) := by nlinarith
      calc
        _ ≤ 4 * (s.N * s.B (peak - 3 * gap / 2)) := this
        _ ≤ s.N * (s.B 2 * s.B (peak - 3 * gap / 2)) := by
          rw [mul_left_comm]
          have h4 : 4 ≤ s.B 2 := (by decide : 4 ≤ 10 ^ 1).trans (s.lit_le_B (ten_pow_le_horizon (by decide)) (by decide))
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
        _ = s.N * s.B (peak - 3 * gap / 2 + 2) := by rw [← s.B_add, add_comm 2]
    have h4g : 4 ≤ gap / 2 := (by decide : 4 ≤ 10).trans ((Nat.le_add_left 10 _).trans hgap10)
    calc
      (G.cross (P.key ∘ r) + 1) * (1 + Nat.card L.D) + (s.N * 2 + G.cross (P.key ∘ r) * 2)
          ≤ s.N * (s.B (peak - 3 * gap / 2 + 3) + s.B (peak - 3 * gap / 2 + 2)) :=
            (Nat.mul_add s.N _ _).symm ▸ Nat.add_le_add hterm1 hterm2
      _ ≤ s.N * s.B (peak - 3 * gap / 2 + 4) := Nat.mul_le_mul_left _
            (s.B_add_le le_rfl (by exact Nat.add_le_add_left (by decide : 2 ≤ 3) _))
      _ ≤ s.N * s.B (peak - gap) := Nat.mul_le_mul_left _ (s.B_mono (by
            clear hsize hgap10 h950 hsub1 hsub2 hc h1D hc1 hterm1 hterm2; omega))
  · intro k
    simp only [Soup.group, Multiset.filter_tab, Multiset.card_tab]
    exact cut.small k
theorem smallA (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1) : P.soup.SmallA where
  cap := le_rfl
  sparse _ _ h := (P.sparse_result hL hd h).1
  group _ _ h := (P.sparse_result hL hd h).2
end CutParams
end Loom
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.View ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
variable {X Y Z : Type}
public structure View (X : Type) where
  ok : X → Prop
  rel : Plane → X → X → Prop
namespace View
variable {V W U : View X} {s t : Plane}
public def original (L : Layout Plane X) : View X := ⟨fun _ => True, L.rel⟩
public def Has (V : View X) (s : Plane) (f : X → Y) : Prop :=
  ∀ ⦃x y⦄, V.ok x → V.ok y → V.rel s x y → f x = f y
public structure More (W V : View X) : Prop where
  ok ⦃x⦄ : W.ok x → V.ok x
  rel ⦃s x y⦄ : W.rel s x y → V.rel s x y
theorem More.refl (V : View X) : V.More V :=
  ⟨fun _ => id, fun _ _ _ => id⟩
theorem More.trans (w : W.More V) (v : V.More U) : W.More U :=
  ⟨fun _ h => v.ok (w.ok h), fun _ _ _ h => v.rel (w.rel h)⟩
variable {f : X → Y} {g : X → Z}
theorem Has.more (hf : V.Has s f) (w : W.More V) : W.Has s f :=
  fun _ _ hx hy h => hf (w.ok hx) (w.ok hy) (w.rel h)
theorem Has.pair (hf : V.Has s f) (hg : V.Has s g) : V.Has s (fun x => (f x, g x)) :=
  fun _ _ hx hy h => Prod.ext (hf hx hy h) (hg hx hy h)
theorem Has.map (hf : V.Has s f) (a : Y → Z) : V.Has s (fun x => a (f x)) :=
  fun _ _ hx hy h => congrArg a (hf hx hy h)
theorem Has.fst {f : X → Y × Z} (hf : V.Has s f) : V.Has s (fun x => (f x).1) :=
  hf.map _
theorem Has.snd {f : X → Y × Z} (hf : V.Has s f) : V.Has s (fun x => (f x).2) :=
  hf.map _
theorem Has.congr (hf : V.Has s f) {g : X → Y} (h : ∀ x, V.ok x → f x = g x) :
    V.Has s g :=
  fun _ _ hx hy e => (h _ hx).symm.trans ((hf hx hy e).trans (h _ hy))
public def add (V : View X) (M : Layout Plane Y) : View (X × Y) :=
  ⟨fun z => V.ok z.1, fun s x y => V.rel s x.1 y.1 ∧ M.rel s x.2 y.2⟩
theorem Has.up (hf : V.Has s f) {M : Layout Plane Z} :
    (V.add M).Has s (fun x => f x.1) :=
  fun _ _ hx hy h => hf hx hy h.1
theorem has_of_at (V : View X) {M : Layout Plane Y} {a : Y → Z} (ha : M.At s a) :
    (V.add M).Has s (fun x => a x.2) :=
  fun _ _ _ _ h => ha _ _ h.2
theorem has_snd (V : View X) (s : Plane) (Y : Type) :
    (V.add (Layout.atom s Y)).Has s Prod.snd :=
  fun _ _ _ _ h => h.2 rfl
public def assuming (V : View X) (p : X → Prop) : View X :=
  ⟨fun x => V.ok x ∧ p x, V.rel⟩
theorem assuming_more (V : View X) (p : X → Prop) : (V.assuming p).More V :=
  ⟨fun _ h => h.1, fun _ _ _ => id⟩
public def plus (V : View X) (M : Layout Plane Y) (f : X → Y) : View X where
  ok := V.ok
  rel s x y := V.rel s x y ∧ M.rel s (f x) (f y)
theorem plus_more (V : View X) (M : Layout Plane Y) (f : X → Y) :
    (V.plus M f).More V :=
  ⟨fun _ => id, fun _ _ _ h => h.1⟩
theorem plus_has (V : View X) (s : Plane) (f : X → Y) :
    (V.plus (Layout.atom s Y) f).Has s f :=
  fun _ _ _ _ h => h.2 rfl
public structure Model (V : View X) (L : Layout Plane Y) (G : Y → ℂ) (k : Y → X) : Prop where
  ok ⦃y⦄ : G y ≠ 0 → V.ok (k y)
  rel ⦃s x y⦄ : G x ≠ 0 → G y ≠ 0 → L.rel s x y → V.rel s (k x) (k y)
end View
public structure Bill (V : View X) (F : X → ℂ) (p : ℝ) : Prop where
  bound : ∀ ⦃Y⦄ [Finite Y] {L G k} {r : ℝ}, V.Model L G k → TP L G r →
    TP L (fun y : Y => G y * F (k y)) (r + p / Real.log 2)
variable {V W : View X} {F H : X → ℂ} {p q : ℝ}
namespace Bill
theorem mono (h : Bill V F p) (hp : p ≤ q) : Bill V F q := by
  constructor
  intro _ _ _ _ _ _ hk hg
  exact (h.bound hk hg).mono (by gcongr)
theorem congr (h : Bill V F p) (e : ∀ x, V.ok x → F x = H x) : Bill V H p := by
  constructor
  intro _ _ _ G _ _ hk hg
  refine (h.bound hk hg).congr fun y => ?_
  by_cases he : G y = 0
  · rw [he, zero_mul, zero_mul]
  · rw [e _ (hk.ok he)]
theorem pull {U : View Y} (h : Bill V F p) (k : Y → X)
    (ho : ∀ y, U.ok y → V.ok (k y))
    (hr : ∀ s x y, U.ok x → U.ok y → U.rel s x y → V.rel s (k x) (k y)) :
    Bill U (fun y => F (k y)) p := by
  constructor
  intro _ _ _ _ u _ hu hg
  exact h.bound (k := k ∘ u) ⟨fun _ e => ho _ (hu.ok e), fun _ _ _ ex ey e =>
    hr _ _ _ (hu.ok ex) (hu.ok ey) (hu.rel ex ey e)⟩ hg
theorem more (h : Bill V F p) (w : W.More V) : Bill W F p :=
  h.pull id (fun _ h => w.ok h) (fun _ _ _ _ _ h => w.rel h)
theorem constant (V : View X) (a : ℂ) : Bill V (fun _ => a) 0 := by
  constructor
  intro Y _ L _ _ _ _ hg
  rw [zero_div]
  exact hg.mul (TP.const L a)
theorem mul_if (h : Bill V F p) {c : X → Prop} (hc : ∀ x, V.ok x → F x ≠ 0 → c x)
    (h' : Bill (V.assuming c) H q) : Bill V (fun x => F x * H x) (p + q) := by
  constructor
  intro _ _ L G k _ hk hg
  have hm : (V.assuming c).Model L (fun y => G y * F (k y)) k := by
    constructor
    · intro y h
      obtain ⟨hy,hf⟩ := mul_ne_zero_iff.mp h
      exact ⟨hk.ok hy, hc _ (hk.ok hy) hf⟩
    · intro _ _ _ hx hy e
      exact hk.rel (mul_ne_zero_iff.mp hx).1 (mul_ne_zero_iff.mp hy).1 e
  rw [add_div, ← add_assoc]
  exact (h'.bound hm (h.bound hk hg)).congr fun _ => mul_assoc ..
theorem mul (h : Bill V F p) (h' : Bill V H q) : Bill V (fun x => F x * H x) (p + q) :=
  h.mul_if (c := fun _ => True) (by simp) (h'.more (V.assuming_more _))
theorem prod {I : Type*} {s : Finset I} {F : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Bill V (F i) (p i)) :
    Bill V (fun x => ∏ i ∈ s, F i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on <;> simp_all
  · exact constant _ _
  · rename_i ih
    exact h.1.mul ih
theorem sum [Fintype Y] (M : Layout Plane Y) {F : X → Y → ℂ}
    (h : Bill (V.add M) (fun z => F z.1 z.2) p) :
    Bill V (fun x => ∑ y, F x y) p := by
  constructor
  intro _ _ L G k _ hk hg
  have hm : (V.add M).Model (L.prod M) (fun z => G z.1) (fun z => (k z.1, z.2)) :=
    ⟨fun _ h => hk.ok h, fun _ _ _ hx hy e => ⟨hk.rel hx hy e.1, e.2⟩⟩
  exact (h.bound hm (hg.pull (L.local_fst M))).contract.congr
    fun x => (Finset.mul_sum Finset.univ (F (k x)) (G x)).symm
open scoped Classical
theorem tell [Finite Y] (M : Layout Plane Y) (f : X → Y)
    (h : Bill (V.add M) (fun z => if f z.1 = z.2 then 1 else 0) p)
    (h' : Bill (V.plus M f) F q) :
    Bill V F (p + q) := by
  let := Fintype.ofFinite Y
  refine (sum M (F := fun x y => (if f x = y then 1 else 0) * F x) ?_).congr
    (fun x _ => by simp)
  refine h.mul_if (c := fun z => f z.1 = z.2) (by simp) ?_
  refine h'.pull Prod.fst (fun _ h => h.1) ?_
  intro _ x y hx hy e
  refine ⟨e.1, ?_⟩
  rw [hx.2, hy.2]
  exact e.2
variable {L : Layout Plane X}
private theorem extend (L : Layout Plane X) (M : Layout Plane Y) (c : X → Prop) (f : X → Y)
    (hf : ∀ s x y, c x → c y → L.rel s x y → M.rel s (f x) (f y)) :
    ∃ g, L.Local M g ∧ ∀ x, c x → g x = f x := by
  have (s) (a : L.Leg s) : ∃ y, ∀ x, c x → L.coord s x = a → M.rel s y (f x) := by
    by_cases h : ∃ x, c x ∧ L.coord s x = a
    · obtain ⟨x,hx,rfl⟩ := h
      exact ⟨f x, fun _ hy e => hf s _ _ hx hy ((L.coord_eq_iff ..).mp e.symm)⟩
    · exact ⟨f a.out, fun _ hy e => (h ⟨_, hy, e⟩).elim⟩
  choose r hr using this
  choose g hg using fun x => M.glue (f x) (fun s => r s (L.coord s x))
  refine ⟨g, ?_, ?_⟩
  · intro s x y e
    apply M.trans (hg x s)
    rw [(L.coord_eq_iff ..).mpr e]
    exact M.symm (hg y s)
  · intro x hx
    exact M.separate fun s => M.trans (hg x s) (hr s _ x hx rfl)
theorem of_tp [Finite X] (h : TP L F (p / Real.log 2)) :
    Bill (View.original L) F p := by
  constructor
  intro _ _ M G k _ hk hg
  obtain ⟨g,ha,he⟩ := extend M L (fun y => G y ≠ 0) k (fun _ _ _ hx hy e => hk.rel hx hy e)
  refine (hg.mul (h.pull ha)).congr fun y => ?_
  by_cases hy : G y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [he _ hy]
theorem tp [Finite X] (h : Bill (View.original L) F p) : TP L F (p / Real.log 2) := by
  have hm : (View.original L).Model L (fun _ => 1) id :=
    ⟨fun _ _ => trivial, fun _ _ _ _ _ => id⟩
  simpa only [one_mul, id_eq, zero_add] using h.bound hm (TP.const _ _)
theorem of_has {s : Plane} (h : V.Has s F) : Bill V F 0 := by
  constructor
  intro _ _ M G k _ hk hg
  obtain ⟨g, ha, he⟩ := extend M (Layout.atom s ℂ) (fun y => G y ≠ 0) (F ∘ k) (by
    rintro _ _ _ hx hy e rfl
    exact h (hk.ok hx) (hk.ok hy) (hk.rel hx hy e))
  rw [zero_div]
  refine (hg.mul ((M.local_atom_iff ..).mp ha).tp).congr fun y => ?_
  by_cases hy : G y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [he _ hy]; rfl
theorem mul_has (h : Bill V F p) {s : Plane} (g : V.Has s H) :
    Bill V (fun x => F x * H x) p :=
  (h.mul (of_has g)).mono (add_zero _).le
theorem eq [Finite Y] {s t : Plane} {f g : X → Y}
    (hf : V.Has s f) (hg : V.Has t g) :
    Bill V (fun x => if f x = g x then 1 else 0) (dist s t * logCard Y) := by
  have hu : Bill (View.original (Layout.wire s t Y)) (wire Y ℂ) (dist s t * logCard Y) := by
    apply of_tp
    rw [mul_div_assoc]
    exact tp_wire s t Y
  refine hu.pull (fun x => (f x, g x)) (fun _ _ => trivial) ?_
  intro _ _ _ hx hy e
  constructor
  · rintro rfl
    exact hf hx hy e
  · rintro rfl
    exact hg hx hy e
theorem send [Finite Y] {s : Plane} {f : X → Y}
    (hf : V.Has s f) (t : Plane)
    (k : ∀ W : View X, W.More V → W.Has t f → Bill W F p) :
    Bill V F (dist s t * logCard Y + p) :=
  tell (Layout.atom t Y) f (eq hf.up (V.has_snd t Y))
    (k _ (V.plus_more ..) (V.plus_has ..))
theorem kernel [Finite Y] {s t : Plane} {f : X → Y} {g : X → Z}
    (hf : V.Has s f) (hg : V.Has t g) (H : Y → Z → ℂ) :
    Bill V (fun x => H (f x) (g x)) (dist s t * logCard Y) := by
  rw [← add_zero (dist s t * _)]
  exact send hf t fun _ w h => of_has ((h.pair (hg.more w)).map fun z => H z.1 z.2)
theorem factor {I : Type} [Fintype I] {s t : Plane} {f : X → Y} {g : X → Z}
    (hf : V.Has s f) (hg : V.Has t g) (H : Y → I → ℂ) (K : Z → I → ℂ) :
    Bill V (fun x => ∑ i, H (f x) i * K (g x) i) (dist s t * logCard I) := by
  refine sum (Layout.atom s I) ?_
  rw [← zero_add (dist s t * _)]
  exact (of_has ((hf.up.pair (V.has_snd s I)).map fun z => H z.1 z.2)).mul
    (kernel (V.has_snd s I) hg.up fun i z => K z i)
theorem check {s : Plane} {c : X → Prop} (hc : V.Has s c)
    (k : ∀ W : View X, W.More V → (∀ x, W.ok x → c x) → Bill W F p) :
    Bill V (fun x => (if c x then 1 else 0) * F x) p :=
  ((of_has (hc.map fun b => if b then 1 else 0)).mul_if (by simp)
    (k _ (V.assuming_more c) (fun _ h => h.2))).mono (zero_add _).le
end Bill
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Power ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}
namespace ShortSupply
theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]
theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]
theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)
theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))
end ShortSupply
public def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)
theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)
theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)
theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)
theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))
theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))
theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Tropical.Simulation ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
variable {S S' X Y I : Type} {m : Mode}
variable {p q d k l : ℕ}
public def Dyadic (k : ℕ) (z : ℂ) : Prop :=
  ∃ a : GaussianInt, 2 ^ k * z = (GaussianInt.toComplex) a
public def Close : Mode → ℕ → ℂ → ℂ → Prop
  | .strict, _, x, y => x = y
  | .mod, p, x, y => ∃ a, ‖x - y - 2 ^ p * (GaussianInt.toComplex) a‖ ≤ (B p)⁻¹
lemma inv_B_nn (k : ℕ) : 0 ≤ (B k)⁻¹ := inv_nonneg.mpr (B_nn k)
lemma B_mul_inv (k l : ℕ) : B k * (B (l + k))⁻¹ = (B l)⁻¹ := by
  rw [add_comm, B_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (B_pos k).ne', one_mul]
lemma half_B (k : ℕ) : (B (k + 1))⁻¹ + (B (k + 1))⁻¹ = (B k)⁻¹ := by
  rw [← two_mul, show (2 : ℝ) = B 1 from (pow_one _).symm, B_mul_inv]
section Close
variable {x y z : ℂ}
lemma Close.of_norm (h : ‖x - y‖ ≤ (B p)⁻¹) : Close .mod p x y :=
  ⟨0, by simpa using h⟩
lemma Close.refl (x : ℂ) : Close m p x x := by
  cases m with
  | strict => rfl
  | mod => exact .of_norm (by rw [sub_self, norm_zero]; exact inv_B_nn _)
lemma Close.mono (h : Close m q x y) (hp : p ≤ q) : Close m p x y := by
  cases m with
  | strict => exact h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    refine ⟨2 ^ k * a, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add]
    exact ha.trans (B_inv_mono hp)
lemma Close.sum [Fintype I] {f g : I → ℂ} (hc : Nat.card I ≤ 2 ^ k)
    (h : ∀ i, Close m (p + k) (f i) (g i)) :
    Close m p (∑ i, f i) (∑ i, g i) := by
  cases m with
  | strict => exact Finset.sum_congr rfl fun i _ => h i
  | mod =>
    simp only [Close] at h
    choose a ha using h
    refine ⟨2 ^ k * ∑ i, a i, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add, map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact (norm_total_le hc (inv_B_nn _) ha).trans_eq (B_mul_inv ..)
lemma Close.trans (h : Close m (p + 1) x y) (g : Close m (p + 1) y z) :
    Close m p x z := by
  cases m with
  | strict => exact Eq.trans h g
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    refine ⟨2 * (a + b), ?_⟩
    rw [map_mul, map_ofNat, ← mul_assoc, ← pow_succ, map_add, mul_add,
      ← sub_add_sub_cancel x y z, add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add ha hb).trans_eq (half_B _))
lemma Close.mul (h : Close m (p + k) x y)
    (hz : m = .mod → Dyadic k z ∧ ‖z‖ ≤ B k) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨⟨b, hb⟩, hn⟩ := hz rfl
    refine ⟨b * a, ?_⟩
    rw [map_mul, ← hb, mul_right_comm (2 ^ k), ← mul_assoc, ← mul_assoc,
      ← pow_add, ← sub_mul, ← sub_mul, norm_mul, mul_comm]
    exact (mul_le_mul hn ha (norm_nonneg _) (B_nn _)).trans_eq (B_mul_inv ..)
lemma Close.mul_bit (h : Close m p x y) (hz : m = .mod → z = 0 ∨ z = 1) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    rcases hz rfl with rfl | rfl
    · rw [mul_zero, mul_zero]
      exact .refl _
    · rwa [mul_one, mul_one]
end Close
lemma bounded_factors [Fintype S] [Nonempty S] [Finite X]
    {L : Layout S X} {F : X → ℂ} (hp : L.Pure F) (hb : ∀ x, ‖F x‖ ≤ B k) :
    ∃ f : S → X → ℂ, (∀ s, L.At s (f s)) ∧
      (∀ s x, ‖f s x‖ ≤ B k) ∧ ∀ x, F x = ∏ s, f s x := by
  classical
  by_cases h : ∀ x, F x = 0
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro _ _; rw [norm_zero]; exact B_nn _
    · intro x; simp [h]
  obtain ⟨y, hy⟩ := not_forall.mp h
  have : Nonempty X := ⟨y⟩
  obtain ⟨g, hg, he⟩ := hp.factor_all
  choose p hmax using fun s => Finite.exists_max (fun x => ‖g s x‖)
  obtain ⟨z, hz⟩ := L.glue y p
  have hm (s x) : ‖g s x‖ ≤ ‖g s z‖ := by
    rw [hg s _ _ (hz s)]
    exact hmax s x
  have hn (s) : 0 < ‖g s z‖ := by
    change F y ≠ 0 at hy
    rw [he, Finset.prod_ne_zero_iff] at hy
    exact (norm_pos_iff.mpr (hy _ (Finset.mem_univ s))).trans_le (hm s y)
  have hz0 : F z ≠ 0 := by
    rw [he, Finset.prod_ne_zero_iff]
    exact fun s _ => norm_pos_iff.mp (hn s)
  let a := Classical.arbitrary S
  let c (s : S) := if s = a then F z else 1
  refine ⟨fun s x => c s * (g s x / g s z), ?_, ?_, ?_⟩
  · exact fun s => (hg s).then_apply (fun w => c s * (w / g s z))
  · intro s x
    rw [norm_mul, norm_div]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hn s)).mpr (hm s x))).trans ?_
    dsimp only [c]
    split
    · exact hb z
    · rw [norm_one]; exact one_le_B _
  · intro x
    have hc : ∏ s, c s = F z := by simp [c]
    rw [Finset.prod_mul_distrib, hc, Finset.prod_div_distrib, ← he x, ← he z,
      mul_div_cancel₀ _ hz0]
lemma norm_prod_B (s : Finset I) {f : I → ℂ} (hf : ∀ i, ‖f i‖ ≤ B k) :
    ‖∏ i ∈ s, f i‖ ≤ B (k * s.card) := by
  rw [norm_prod, B_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hf i)
lemma perturb_prod (s : Finset I) {f g : I → ℂ} {ε : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ B k) (hg : ∀ i, ‖g i‖ ≤ B k)
    (hε : 0 ≤ ε) (he : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ B ((k + 1) * s.card) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert i s hi ih =>
    let l := (k + 1) * s.card
    have ew : B ((k + 1) * (insert i s).card) * ε =
        B k * (B l * ε) + B (l + k) * ε := by
      rw [Finset.card_insert_of_notMem hi, mul_add, mul_one,
        ← add_assoc, B_add _ 1, show B 1 = 2 from pow_one _]
      change B (l + k) * 2 * ε = _
      rw [mul_two, add_mul, B_add, mul_comm (B l), mul_assoc]
    rw [ew, Finset.prod_insert hi, Finset.prod_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _).trans ?_
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, mul_comm ‖f i - g i‖]
    refine add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) (B_nn _))
      (mul_le_mul ?_ (he i) (norm_nonneg _) (B_nn _))
    refine (norm_prod_B s hg).trans (B_mono ?_)
    unfold l
    rw [Nat.add_mul]
    omega
lemma exists_dyadic (p : ℕ) (z : ℂ) :
    ∃ w, Dyadic p w ∧ ‖z - w‖ ≤ (B p)⁻¹ := by
  let y := 2 ^ p * z
  let a : GaussianInt := ⟨round y.re, round y.im⟩
  let w := (GaussianInt.toComplex) a / 2 ^ p
  have e : 2 ^ p * w = (GaussianInt.toComplex) a := mul_div_cancel₀ _ (by simp)
  refine ⟨w, ⟨a, e⟩, ?_⟩
  rw [← one_div, le_div_iff₀' (B_pos p)]
  rw [show B p = ‖(2:ℂ) ^ p‖ by simp [B], ← norm_mul, mul_sub, e]
  refine (Complex.norm_le_abs_re_add_abs_im (y - (GaussianInt.toComplex) a)).trans ?_
  rw [Complex.sub_re, Complex.sub_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  exact (add_le_add (abs_sub_round _) (abs_sub_round _)).trans (by norm_num)
section Round
variable [Fintype S] [Nonempty S]
  {r : Raw S} {L : Layout S X} {T : X → ℂ}
public def roundCost (S : Type) := 3 + 3 * Nat.card S
lemma Realizes.round_factors [Fintype r.X] [Finite X]
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    ∃ g : S → r.X × X → ℂ,
      (∀ s, (r.lay.prod L).At s (g s)) ∧
      (∀ s p, Dyadic (roundCost S * k) (g s p)) ∧
      (∀ s p, ‖g s p‖ ≤ B (roundCost S * k)) ∧
      ∀ x, Close .mod k (T x) (∑ i, r.val i * ∏ s, g s (i, x)) := by
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨f, hf, hfb, hfe⟩ := bounded_factors hp hb
  let q := roundCost S * k
  choose d hd de using exists_dyadic q
  let g s p := d (f s p)
  have gb (s p) : ‖g s p‖ ≤ B (k + 1) := by
    refine (norm_le_insert' (g s p) (f s p)).trans ?_
    rw [B_add, show B 1 = 2 from pow_one _, mul_two]
    rw [norm_sub_rev]
    exact add_le_add (hfb s p) ((de _).trans ((inv_le_one_of_one_le₀ (one_le_B _)).trans (one_le_B _)))
  have hq : q = 3 * k + (3 * k) * Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, mul_right_comm, ← add_mul]
    rfl
  refine ⟨g, fun s => (hf s).then_apply d, fun _ _ => hd _,
    fun s p => (gb s p).trans (B_mono (show k + 1 ≤ q by omega)), fun x => ?_⟩
  rw [he]
  refine Close.sum hr.card fun i => Close.of_norm ?_
  rw [← mul_sub, norm_mul, ← B_mul_inv k]
  refine mul_le_mul (hr.norm_le i) ?_ (norm_nonneg _) (B_nn _)
  rw [hfe]
  refine (perturb_prod Finset.univ
    (fun s => (hfb s _).trans (B_mono (Nat.le_succ k)))
    (fun s => gb s _) (inv_B_nn q) (fun _ => de _)).trans ?_
  rw [Finset.card_univ, hq, show k + k + k = 3 * k by omega, ← B_mul_inv (3 * k * Fintype.card S) (3 * k)]
  exact mul_le_mul_of_nonneg_right (B_mono (Nat.mul_le_mul_right _ (by omega))) (inv_B_nn _)
lemma Realizes.round_kernel [Fintype r.X] [Finite X] (m : Mode)
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    let d := roundCost S * k * Fintype.card S
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B d) ∧ (∀ p, m = .mod → Dyadic d (F p)) ∧
      ∀ x, Close m k (T x) (∑ i, r.val i * F (i, x)) := by
  cases m with
  | strict =>
    obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
    refine ⟨F, hp, fun p => (hb p).trans (B_mono ?_), by simp, he⟩
    exact le_trans (Nat.le_mul_of_pos_left k (by unfold roundCost; omega))
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  | mod =>
    obtain ⟨g, hg, hd, hb, he⟩ := h.round_factors hk hr
    refine ⟨_, Layout.pure_prod (fun s _ => (hg s).pure), ?_, ?_, he⟩
    · intro p
      simpa using norm_prod_B Finset.univ (fun s => hb s p)
    · intro p _
      choose a ha using fun s => hd s p
      exact ⟨∏ s, a s, by
        rw [map_prod]
        simp_rw [← ha, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        rw [pow_mul]⟩
end Round
public def Avail (A : Set (Obj S)) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ r : Raw S, r.obj ∈ A ∧ Realizes r L k T
public def Sim (m : Mode) (A : Set (Obj S)) (p h k : ℕ) (L : Layout S X) (T : X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (G : I → X → ℂ), Nat.card I ≤ 2 ^ h ∧
    (∀ i, Avail A L k (G i)) ∧ ∀ x, Close m p (T x) (∑ i, G i x)
variable {A D : Set (Obj S)} {L : Layout S X} {M : Layout S Y}
variable {T U : X → ℂ} {r s t : Raw S} {h e : ℕ}
lemma Avail.sim (ha : Avail A L k T) : Sim m A p h k L T :=
  ⟨Unit, inferInstance, fun _ => T, by rw [Nat.card_unique]; exact Nat.one_le_pow _ _ (by decide),
    fun _ => ha, fun x => by rw [Fintype.sum_unique]; exact Close.refl _⟩
lemma Realizes.sim (hr : r.obj ∈ A) (hg : Realizes r L k T) : Sim m A p h k L T :=
  Avail.sim ⟨_, hr, hg⟩
namespace Sim
lemma congr (hs : Sim m A p h k L T) (he : ∀ x, T x = U x) :
    Sim m A p h k L U :=
  funext he ▸ hs
lemma mono (hs : Sim m A p h k L T) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Sim m A q e l L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc.trans (Nat.pow_le_pow_right (by decide) hh), fun i => ?_,
    fun x => (he x).mono hp⟩
  obtain ⟨r, hr, h⟩ := hg i
  exact ⟨r, hr, h.mono hk⟩
lemma of_strict (hs : Sim .strict A q h k L T) : Sim m A p h k L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  exact ⟨I, inst, G, hc, hg, fun x => by
    rw [show T x = _ from he x]; exact Close.refl _⟩
lemma of_close (hs : Sim m A (p + 1) h k L T) (hu : ∀ x, Close m (p + 1) (U x) (T x)) :
    Sim m A p h k L U :=
  let ⟨I, inst, G, hc, hg, he⟩ := hs
  ⟨I, inst, G, hc, hg, fun x => (hu x).trans (he x)⟩
lemma pull (hs : Sim m A p h k L T) {f : Y → X} (hf : M.Local L f) :
    Sim m A p h k M (fun y => T (f y)) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => G i (f y), hc, fun i => ?_, fun _ => he _⟩
  obtain ⟨r, hr, g⟩ := hg i
  exact ⟨r, hr, g.pull hf⟩
lemma iso (hs : Sim m A p h k r.lay r.val) (eq : r.obj = t.obj) :
    Sim m A p h k t.lay t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp eq.symm
  (hs.pull hf).congr (fun _ => (hv _).symm)
lemma relocate (hs : Sim m A p h k L T) {L' : Layout S' X} {A' : Set (Obj S')}
    (hf : ∀ x ∈ A, ∃ f : S → S', L.map f = L' ∧ Obj.map f x ∈ A') :
    Sim m A' p h k L' T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc, fun i => ?_, he⟩
  obtain ⟨r, hr, g⟩ := hg i
  obtain ⟨f, rfl, h⟩ := hf _ hr
  exact ⟨r.map f, h, g.map f⟩
lemma prod (hs : Sim m A p h k L T) (r : Raw S) (hr : r.obj.Allowed m)
    (hD : ∀ x ∈ A, x * r.obj ∈ D) :
    Sim m D p h k (L.prod r.lay) (tmul T r.val) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i => tmul (G i) r.val, hc, fun i => ?_, ?_⟩
  · obtain ⟨s, hs, g⟩ := hg i
    exact ⟨s.prod r, hD _ hs, g.prod (Realizes.refl r 0)⟩
  · intro x
    simp only [tmul_apply, ← Finset.sum_mul]
    exact (he x.1).mul_bit (fun hm => Obj.allowed_obj.mp hr hm _)
lemma sum [Fintype I] {G : I → X → ℂ} (hc : Nat.card I ≤ 2 ^ e)
    (hs : ∀ i, Sim m A (p + e) h k L (G i)) :
    Sim m A p (e + h) k L (fun x => ∑ i, G i x) := by
  unfold Sim at hs
  choose J inst G' hcard hg he using hs
  refine ⟨Sigma J, inferInstance, fun ij => G' ij.1 ij.2, ?_, fun ij => hg _ _, ?_⟩
  · simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_sigma, pow_add]
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hcard i)).trans (by
      rw [Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc)
  · intro x
    rw [Fintype.sum_sigma]
    exact Close.sum hc fun i => he i x
lemma post [Fintype X] (hs : Sim m A (p + d + l) h k L T)
    (hc : Nat.card X ≤ 2 ^ d) {F : X × Y → ℂ} (hp : (L.prod M).Pure F)
    (hb : ∀ p, ‖F p‖ ≤ B l) (hd : ∀ p, m = .mod → Dyadic l (F p)) :
    Sim m A p h (d + (k + l)) M (fun y => ∑ x, T x * F (x, y)) := by
  obtain ⟨I, inst, G, hcard, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => ∑ x, G i x * F (x, y), hcard, fun i => ?_, ?_⟩
  · obtain ⟨r, hr, g⟩ := hg i
    exact ⟨r, hr, g.post hp hb hc⟩
  · intro y
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Close.sum hc (fun x => (he x).mul (fun hm => ⟨hd _ hm, hb _⟩))
lemma realize [Fintype S] [Nonempty S] [Finite Y] (hq : p + 1 ≤ q)
    (hr : r.Bounded q)
    (hs : Sim m A (q + q + roundCost S * q * Fintype.card S) h k r.lay r.val)
    {G : Y → ℂ} (hg : Realizes r M q G) :
    Sim m A p h (q + (k + roundCost S * q * Fintype.card S)) M G := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, hd, he⟩ := hg.round_kernel m (by omega) hr
  exact ((hs.post hr.card hp hb hd).mono hq le_rfl le_rfl).of_close
    (fun y => (he y).mono hq)
public def inner (S : Type) := 2 + roundCost S * Nat.card S
lemma compose [Fintype S] [Nonempty S] [Finite X]
    (hs : Sim m A (p + 1) e q L T) (hq : p + 1 + e + 1 ≤ q)
    (hb : ∀ x ∈ A, x.Bounded q)
    (hi : ∀ r : Raw S, r.obj ∈ A → Sim m D (inner S * q) h k r.lay r.val) :
    Sim m D p (e + h) (inner S * q + k) L T := by
  have eq : inner S * q = q + q + roundCost S * q * Fintype.card S := by
    rw [inner, Nat.card_eq_fintype_card, add_mul, two_mul, mul_right_comm]
  rw [eq] at hi
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine (sum hc (fun i => ?_)).of_close he
  obtain ⟨r, hr, g⟩ := hg i
  exact ((hi r hr).realize hq (Obj.bounded_obj.mp (hb _ hr)) g).mono le_rfl le_rfl (by omega)
lemma expand (hr : r.Bounded k) (ha : 1 ∈ A) : Sim m A p k k r.lay r.val := by
  classical
  let := Fintype.ofFinite r.X
  let g (i x : r.X) : ℂ := (if x = i then 1 else 0) * r.val i
  refine ⟨r.X, inferInstance, g, hr.card, fun i => ?_, fun x => ?_⟩
  · have hg : r.lay.Pure (g i) :=
      (Layout.pure_eq r.lay.local_id (r.lay.local_const r.lay i)).mul (Layout.pure_const _ _)
    have hb (x) : ‖g i x‖ ≤ B k := by
      dsimp only [g]
      split
      · rw [one_mul]; exact hr.norm_le _
      · rw [zero_mul, norm_zero]; exact B_nn _
    refine ⟨Raw.one S, ha, (Realizes.local_mul
      (r.lay.local_const (Raw.one S).lay ()) hg hb).congr ?_⟩
    exact fun x => one_mul _
  · rw [show ∑ i, g i x = r.val x by simp [g]]
    exact Close.refl _
end Sim
open scoped Pointwise
public def Play (m : Mode) (p h k : ℕ) (A D : Set (Obj S)) : Prop :=
  ∀ r : Raw S, r.obj ∈ A → Sim m D p h k r.lay r.val
namespace Play
lemma mk (hs : ∀ x ∈ A, ∃ r : Raw S, r.obj = x ∧ Sim m D p h k r.lay r.val) :
    Play m p h k A D :=
  fun _ hx =>
    let ⟨_, eq, hs⟩ := hs _ hx
    hs.iso eq
lemma singleton (hs : Sim m D p h k r.lay r.val) : Play m p h k {r.obj} D :=
  mk (by rintro _ rfl; exact ⟨_, rfl, hs⟩)
lemma mono (hs : Play m p h k A D) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Play m q e l A D :=
  fun _ hx => (hs _ hx).mono hp hh hk
lemma of_subset (hs : A ⊆ D) : Play m p h k A D :=
  fun _ hx => Realizes.sim (hs hx) (Realizes.refl _ _)
lemma of_dvd (ha : ∀ x ∈ A, x.Bounded k) (hd : ∀ y ∈ D, y.Bounded l)
    (g : ∀ x ∈ A, ∃ y ∈ D, x ∣ y) :
    Play m p h (k + l) A D := by
  intro r hr
  obtain ⟨y, hy, d⟩ := g _ hr
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact Realizes.sim hy (.of_dvd (ha _ hr) (hd _ hy) d)
lemma mul (hs : Play m p h k A D)
    (C : Set (Obj S)) (hc : ∀ z ∈ C, z.Allowed m) :
    Play m p h k (A * C) (D * C) := by
  apply mk
  intro _ hw
  obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨t, rfl⟩ := z.exists_rep
  exact ⟨r.prod t, rfl,
    (hs r hx).prod t (hc _ hz) (fun _ hy => Set.mul_mem_mul hy hz)⟩
lemma map (hs : Play m p h k A D) (f : S → S') :
    Play m p h k (Obj.map f '' A) (Obj.map f '' D) := by
  apply mk
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r.map f, rfl, (hs r hx).relocate
    (fun _ hy => ⟨f, rfl, Set.mem_image_of_mem _ hy⟩)⟩
lemma retract (f : S → S') {C : Set (Obj S')} (hs : Play m p h k (Obj.map f '' A) C)
    (move : ∀ z ∈ C, ∃ g, g ∘ f = id ∧ Obj.map g z ∈ D) :
    Play m p h k A D := by
  intro r hr
  refine (hs (r.map f) (Set.mem_image_of_mem _ hr)).relocate ?_
  intro z hz
  obtain ⟨g, he, hm⟩ := move z hz
  exact ⟨g, by change (r.lay.map f).map g = _; rw [← Layout.map_comp, he, Layout.map_id], hm⟩
end Play
open Filter
public def Run (m : Mode) (p d : ℕ) (a b : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, Play m (p * n) (n / d) (k * n) (a n) (b n)
public def ExpBound (a : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (k * n)
variable {a b c : ℕ → Set (Obj S)}
namespace Run
lemma of_subset (hs : ∀ n, a n ⊆ b n) : Run m p d a b :=
  ⟨0, Eventually.of_forall fun n => Play.of_subset (hs n)⟩
lemma of_strict (hs : Run .strict q d a b) : Run m p d a b :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono (fun _ g _ hx => (g _ hx).of_strict)⟩
lemma union (hs : Run m p d a c) (ht : Run m p d b c) :
    Run m p d (fun n => a n ∪ b n) c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' r (hr | hr)
  · exact (g r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_left ..))
  · exact (g' r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_right ..))
lemma mul (hs : Run m p d a b) (c : ℕ → Set (Obj S)) (hc : ∀ n, ∀ z ∈ c n, Obj.Allowed z m) :
    Run m p d (fun n => a n * c n) (fun n => b n * c n) :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono fun n g => g.mul _ (hc n)⟩
lemma of_dvd (ha : ExpBound a) (hb : ExpBound b)
    (g : ∀ᶠ n in atTop, ∀ x ∈ a n, ∃ y ∈ b n, x ∣ y) :
    Run m p d a b := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl, g] with n hk hl hg
  rw [add_mul]
  exact Play.of_dvd hk hl hg
lemma expand (hb : ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (n / d)) :
    Run m p d a (fun _ => 1) := by
  refine ⟨1, ?_⟩
  filter_upwards [hb] with n hn
  rw [one_mul]
  intro r hr
  exact (Sim.expand (hn _ hr) (Set.mem_one.mpr rfl)).mono le_rfl le_rfl (Nat.div_le_self ..)
lemma compose [Fintype S] [Nonempty S] (hs : Run m (p + 1) (d * 2) a b)
    (hb : ExpBound b)
    (hi : ∀ q, Run m q (d * 2) b c) : Run m p d a c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := hb
  let q := k + l + (p + 3)
  obtain ⟨u, hu⟩ := hi (Sim.inner S * q)
  refine ⟨Sim.inner S * q + u, ?_⟩
  filter_upwards [hk, hl, hu, eventually_ge_atTop 1] with n g hl gu hn
  rw [add_mul, mul_assoc]
  rw [mul_assoc] at gu
  intro r hr
  have g' := (g r hr).mono (q := p * n + 1) (by rw [add_mul]; omega) le_rfl
    (Nat.mul_le_mul_right n (show k ≤ q by dsimp [q]; omega))
  have cost : n / (d * 2) + n / (d * 2) ≤ n / d := by rw [← Nat.div_div_eq_div_mul]; omega
  refine (g'.compose ?_ ?_ gu).mono le_rfl cost le_rfl
  · have := Nat.div_le_self n (d * 2)
    unfold q
    rw [add_mul, add_mul p]
    omega
  · exact fun _ hx => (hl _ hx).mono (Nat.mul_le_mul_right _ (by dsimp [q]; omega))
end Run
lemma tendsto_divide (hk : 0 < k) : Tendsto (fun n => n / k) atTop atTop :=
  (map_div_atTop_eq_nat k hk).le
lemma Run.sample (hs : Run m (p * (2 * k)) d a b) (hk : 0 < k) :
    Run m p d (fun n => a (n / k)) (fun n => b (n / k)) := by
  obtain ⟨u, hu⟩ := hs
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu, eventually_ge_atTop k] with n g hn
  have le := Nat.div_le_self n k
  refine g.mono ?_ (Nat.div_le_div_right le) (Nat.mul_le_mul_left u le)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  have := Nat.le_mul_of_pos_right k (Nat.div_pos hn hk)
  have := Nat.div_add_mod n k
  have := Nat.mod_lt n hk
  omega
lemma ExpBound.sample (ha : ExpBound a) (hk : 0 < k) : ExpBound (fun n => a (n / k)) := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu] with n h
  exact fun _ hx => (h _ hx).mono (Nat.mul_le_mul_left u (Nat.div_le_self ..))
lemma ExpBound.union (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n ∪ b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' x (hx|hx)
  · exact (g x hx).mono (Nat.mul_le_mul_right _ (le_max_left ..))
  · exact (g' x hx).mono (Nat.mul_le_mul_right _ (le_max_right ..))
lemma ExpBound.mul (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n * b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl] with n g g'
  intro _ h
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp h
  rw [add_mul]
  exact (g x hx).mul (g' y hy)
lemma expBound_const (x : Obj S) : ExpBound (fun _ => {x}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  refine ⟨k, ?_⟩
  filter_upwards [eventually_gt_atTop 0]
  rintro n hn _ rfl
  exact hk.mono (Nat.le_mul_of_pos_right k hn)
lemma expBound_ray (x : Obj S) : ExpBound (fun n => {x ^ n}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  exact ⟨k, Eventually.of_forall (by rintro n _ rfl; exact hk.pow n)⟩
lemma ExpBound.map (ha : ExpBound a) (f : S → S') :
    ExpBound (fun n => Obj.map f '' a n) :=
  let ⟨k, hk⟩ := ha
  ⟨k, hk.mono (by rintro n g _ ⟨x, hx, rfl⟩; exact (g x hx).map f)⟩
lemma Run.power_res (hrs : r.lay.Res r.val s.lay s.val) :
    Run m p d (fun n => {s.obj ^ n}) (fun n => {r.obj ^ n}) := by
  obtain ⟨k, hk⟩ := Realizes.exists_of_res hrs
  refine ⟨k, Eventually.of_forall (fun n => ?_)⟩
  dsimp only
  rw [← Raw.power_obj, ← Raw.power_obj]
  exact Play.singleton ((hk.power n).sim (Set.mem_singleton _))
lemma ExpBound.from_star [Fintype S] (ha : ExpBound a) (s : S) (m : Mode) :
    ∃ k : ℕ, ∀ p d, Run m p d a (fun n => {(Raw.star s (Fin 2)).obj ^ (k * n)}) := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, fun p d => ⟨k, hk.mono (fun n g r hr => ?_)⟩⟩
  have hb := Obj.bounded_obj.mp (g _ hr)
  dsimp only
  rw [Raw.star_pow]
  refine Realizes.sim (Set.mem_singleton _) (.from_star s ?_ hb.norm_le)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact hb.card
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
public structure LaurentLift (I X : Type) extends EntryLift I X where
  degree : X → ℤ
namespace LaurentLift
variable {I X : Type} (E : LaurentLift I X)
public def eval (t : ℂ) (T : I → ℂ) : X → ℂ :=
  fun x => t ^ E.degree x * E.sign x * T (E.row x)
public def leading (T : I → ℂ) : X → ℂ :=
  fun x => if E.degree x = 0 then E.sign x * T (E.row x) else 0
public def Price (L : Layout Plane X) (T : I → ℂ) (p : ℝ) : Prop :=
  ∀ t : ℂ, t ≠ 0 → TP L (E.eval t T) p
end LaurentLift
public class LaurentMultiplicity : Prop where
  lift {I X : Type} [Finite I] {L : Layout Plane X}
      {E : LaurentLift I X} {Y : I → ℤ} {w : ℝ}
      (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
      (hY : IsTarget L (E.leading fun i => Y i) w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 100 ≤ B)
      (hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T : I → ℂ, E.Price L T (w + h))
      (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → I) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : I → qbar, Atom (E.Price L) B (w-g) a →
        Atom (E.Price L) B (w+d) b → PairVanishes f θ a b
theorem multiplicity_of_laurentMultiplicity [LaurentMultiplicity] : Multiplicity := by
  constructor
  intro I X _ L E Y w hY hw B h g d θ hB hI hX hg hgd hd hdh hexp hθ hθ' hrate
  let E' : LaurentLift I X := ⟨E, fun _ => 0⟩
  have lead (T) : E'.leading T = E.act T := by
    funext; simp [LaurentLift.leading, EntryLift.act, E']
  have price : E'.Price L = fun T => TP L (E.act T) := by
    have eq (t T) : E'.eval t T = E.act T := by
      funext; simp [LaurentLift.eval, EntryLift.act, E']
    funext T p
    unfold LaurentLift.Price
    simp only [eq]
    exact propext ⟨fun h => h _ one_ne_zero, fun h _ _ => h⟩
  rw [← price]
  exact LaurentMultiplicity.lift (by simp [E']) (by rwa [lead]) hw hB hI hX hg hgd hd hdh
    (by rwa [price]) hθ hθ' hrate
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.TransferSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {X : Type}
public def packet (L : Layout Plane X) (B p : ℝ) : Set (X → ℂ) :=
  zcl {U | ∃ a : X → qbar, Atom (TP L) B p a ∧ (fun x => (a x : ℂ)) = U}
public structure Saving (L : Layout Plane X) (B crude cheap H δ Q : ℝ) (T : X → qbar) : Prop where
  packet_mem : (fun x => (T x : ℂ)) ∈ packet L B crude
  height : Arith.affineHeight T ≤ H
  close : Arith.Often δ fun σ => ∃ U ∈ packet L B cheap,
    ∀ x, ‖(σ (T x) : ℂ) - U x‖ ≤ (2 : ℝ)^(-Q)
public class Transfer : Prop where
  obstruction {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
      (hY : IsTarget L Y w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 1000 ≤ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hg' : g ≤ 1) (hd : 1000 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T, TP L T (w + h))
      (hθ : 0 < θ) (hθ' : θ ≤ 1/4)
      (hrate : 10^4 * √θ * d ≤ g)
      {H δ Q P : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
      (hsaving : 10^10 * B * h/g + 10^4 * H ≤ δ * Q * θ)
      (href : 10^10 * B * h/g ≤ P * θ)
      {U : X → ℂ}
      (hU : U ∈ zcl {V | ∃ T, Saving L B (w+d) (w-g) H δ Q T ∧
        (fun x => (T x : ℂ)) = V})
      (hclose : ∀ x, ‖Y x - U x‖ ≤ (2 : ℝ)^(-P)) :
    False
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Routes ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}
public def Pays (L : Layout Plane X) (P : X → Prop) (c : ℝ) : Prop :=
  TP L (fun x => ind (P x)) c
namespace Pays
theorem tp (h : Pays L P c) : TP L (fun x => ind (P x)) c := h
theorem mono (h : Pays L P c) (hc : c ≤ c') : Pays L P c' :=
  h.tp.mono hc
theorem congr {Q : X → Prop} (h : Pays L P c) (hQ : ∀ x, P x ↔ Q x) :
    Pays L Q c := by
  simpa only [show P = Q from funext fun x => propext (hQ x)] using h
variable [Finite X]
theorem both {Q : X → Prop} (h : Pays L P c) (k : Pays L Q c') :
    Pays L (fun x => P x ∧ Q x) (c + c') :=
  (h.tp.mul k.tp).congr fun _ => (ind_and ..).symm
theorem all {I : Type} [Fintype I] {P : I → X → Prop} {c : I → ℝ}
    (h : ∀ i, Pays L (P i) (c i)) :
    Pays L (fun x => ∀ i, P i x) (∑ i, c i) :=
  (TP.prod fun i _ => (h i).tp).congr fun _ => (ind_forall _).symm
theorem both_zero {Q : X → Prop} (h : Pays L P 0) (k : Pays L Q 0) :
    Pays L (fun x => P x ∧ Q x) 0 := by
  simpa using h.both k
theorem all_zero {I : Type} [Finite I] {P : I → X → Prop}
    (h : ∀ i, Pays L (P i) 0) :
    Pays L (fun x => ∀ i, P i x) 0 := by
  let := Fintype.ofFinite I
  simpa using all h
theorem pull (h : Pays L P c) {f : X' → X} (hf : L'.Local L f) :
    Pays L' (fun x => P (f x)) c :=
  h.tp.pull hf
theorem site (s : Plane) (h : L.At s P) : Pays L P 0 :=
  (h.then_apply ind).tp
omit [Finite X] in
theorem eq {A : Type} [Finite A] {f g : X → A} {s t : Plane}
    (hf : L.At s f) (hg : L.At t g) :
    Pays L (fun x => f x = g x) (dist s t * bits A) :=
  (tp_wire s t A).pull (hf.local_atom.prod hg.local_atom)
theorem projected [Finite Z] {P : X × Z → Prop}
    (h : Pays (L.prod M) P c)
    (hu : ∀ x z z', P (x, z) → P (x, z') → z = z') :
    Pays L (fun x => ∃ z, P (x, z)) c := by
  let := Fintype.ofFinite Z
  exact h.tp.contract.congr fun x => (ind_exists (hu x)).symm
end Pays
namespace CanRoute
theorem mono (h : CanRoute L P r M Q c) (hc : c ≤ c') :
    CanRoute L P r M Q c' := by
  obtain ⟨ok, hk⟩ := h
  exact ⟨ok, { hk with tp := hk.tp.mono hc }⟩
theorem pi {I : Type} [Fintype I] {X Z : I → Type}
    [∀ i, Finite (X i)] [∀ i, Finite (Z i)]
    {L : ∀ i, Layout Plane (X i)} {M : ∀ i, Layout Plane (Z i)}
    {P : ∀ i, X i → Prop} {r : ∀ i, X i → X i → Prop} {Q : ∀ i, Z i → Prop}
    {c : I → ℝ}
    (h : ∀ i, CanRoute (L i) (P i) (r i) (M i) (Q i) (c i)) :
    CanRoute (Layout.pi L)
      (fun x => ∀ i, P i (x i)) (fun x y => ∀ i, r i (x i) (y i))
      (Layout.pi M) (fun z => ∀ i, Q i (z i)) (∑ i, c i) := by
  choose ok hk using h
  refine ⟨fun p => ∀ i, ok i (p.1 i, p.2 i), ?_, ?_, ?_⟩
  · apply Pays.tp
    apply Pays.all
    intro i
    exact (hk i).tp.pull fun _ _ _ hp => ⟨hp.1 i, hp.2 i⟩
  · intro z
    constructor
    · intro hz
      choose x hx hzx using fun i => (hk i).support _ |>.mp (hz i)
      exact ⟨x, hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩ i
      exact ((hk i).support _).mpr ⟨x i, hx i, hzx i⟩
  · intro z x x' hx hx' hxx'
    exact funext fun i => (hk i).sep (z i) (hx i) (hx' i) (hxx' i)
theorem pull [Finite X] [Finite Z]
    (h : CanRoute L P r M Q c)
    (f : X' → X) (g : Z' → Z)
    (hf : Function.Injective f) (hL : L'.Local L f) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (f x)) (him : ∀ x, P x → x ∈ Set.range f)
    (hr : ∀ x y, r' x y → r (f x) (f y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c := by
  obtain ⟨ok, hk⟩ := h
  refine ⟨fun p => ok (f p.1, g p.2), ?_, ?_, ?_⟩
  · exact hk.tp.pull fun s _ _ hp => ⟨hL s hp.1, hM s hp.2⟩
  · intro z
    rw [hQ, hk.support]
    constructor
    · rintro ⟨x, hx, hzx⟩
      obtain ⟨x, rfl⟩ := him x hx
      exact ⟨x, (hP x).mpr hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩
      exact ⟨f x, (hP x).mp hx, hzx⟩
  · intro z x y hx hy hxy
    exact hf (hk.sep _ hx hy (hr x y hxy))
theorem reindex [Finite X] [Finite Z] (h : CanRoute L P r M Q c)
    (e : X' ≃ X) (g : Z' → Z)
    (hL : L'.Local L e) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (e x))
    (hr : ∀ x y, r' x y → r (e x) (e y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c :=
  h.pull e g e.injective hL hM hP (fun x _ => e.surjective x) hr hQ
variable {A : Type} {N : Layout Plane A}
theorem additive [Finite X] [Finite Z] [Finite A]
    [AddGroup X] [AddGroup Z] [AddGroup A]
    (S : (X × Z) × A → Prop)
    (hp : Pays ((L.prod M).prod N) S c)
    (hsub : ∀ u v, S u → S v → S (u - v))
    (hsound : ∀ x z a, P x → S ((x, z), a) → Q z)
    (hcomplete : ∀ z, Q z → ∃ x a, P x ∧ S ((x, z), a))
    (hker : ∀ x a, P x → S ((x, 0), a) → x = 0 ∧ a = 0)
    (hp₀ : P 0) (hr : ∀ x y, r x y → P (x - y)) :
    CanRoute L P r M Q c := by
  have un (z x y a b) (hx : S ((x, z), a)) (hy : S ((y, z), b)) (hxy : P (x - y)) :
      x = y ∧ a = b := by
    have hk : S ((x - y, z - z), a - b) := hsub _ _ hx hy
    rw [sub_self] at hk
    obtain ⟨h₁, h₂⟩ := hker _ _ hxy hk
    exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩
  refine ⟨fun p => ∃ a, S (p, a), ?_, ?_, ?_⟩
  · apply Pays.tp
    exact hp.projected fun _ _ _ ha hb => (un _ _ _ _ _ ha hb (by simpa)).2
  · intro z
    constructor
    · intro hz
      obtain ⟨x, a, hx, ha⟩ := hcomplete z hz
      exact ⟨x, hx, a, ha⟩
    · rintro ⟨x, hx, a, ha⟩
      exact hsound x z a hx ha
  · rintro z x y ⟨a, ha⟩ ⟨b, hb⟩ hxy
    exact (un z x y a b ha hb (hr x y hxy)).1
end CanRoute
theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]
namespace Amplifier
variable {Y : X → ℂ} {w ε : ℝ} {R : ℕ} {W : Wires Plane}
theorem pow_route [Finite X] (a : Amplifier L Y r w W ε R) (n : ℕ) :
    CanRoute (Layout.pi fun u => (L.pow n).map (a.place u))
      (fun x => ∀ u, tpow Y n (x u) ≠ 0)
      (fun x y => ∀ u k, r (x u k) (y u k))
      (Layout.pi fun _ : Fin n × a.H => W.layout)
      (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
      (n * ((W.cost - w + ε) * Fintype.card a.H)) := by
  let e : (a.U → Fin n → X) ≃ (Fin n → a.U → X) :=
    ⟨fun x k u => x u k, fun x u k => x k u, fun _ => rfl, fun _ => rfl⟩
  have h := CanRoute.pi fun _ : Fin n => a.route
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply h.reindex e (fun z k h => z (k, h))
  · exact fun _ _ _ hx k u _ he => hx u _ he k
  · exact fun _ _ _ hz k h => hz (k, h)
  · intro x
    simp only [tpow, tpi_ne_zero]
    exact forall_comm
  · exact fun _ _ hxy k u => hxy u k
  · intro z
    simp only [Prod.forall]
end Amplifier
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.TablePush ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Table
variable {I J X Z : Type}
public def Controlled [Fintype J] (T : Table I J X) (r : X → X → Prop) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (code : X → C) (w : I → C → ℝ),
    (∀ x y, code x = code y → r x y) ∧
    (∀ i c, 0 ≤ w i c) ∧
    (∀ i x, ‖T.row i x‖ ≤ w i (code x)) ∧
    ∀ i, ∑ c, w i c ≤ (2 : ℝ) ^ (-T.a i)
section
variable [Fintype J] {T : Table I J X} {r : X → X → Prop}
theorem Controlled.power (h : T.Controlled r)
    (K : Type) [Fintype K] [DecidableEq K] :
    (T.power K).Controlled (fun x y => ∀ k, r (x k) (y k)) := by
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  refine ⟨K → C, inferInstance, fun x k => code (x k),
    fun i c => ∏ k, w (i k) (c k), ?_, ?_, ?_, ?_⟩
  · exact fun _ _ he k => hcode _ _ (congrFun he k)
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => hnonneg _ _
  · intro i x
    rw [power_row, norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hnorm _ _
  · intro i
    rw [← Fintype.prod_sum fun k c => w (i k) c]
    simp only [Table.power, ← Finset.sum_neg_distrib,
      Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Finset.prod_le_prod
      (fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _)
      fun _ _ => hsum _
theorem Controlled.norm_sum_le (h : T.Controlled r) (i : I) (s : Finset X)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, r x y → x = y) :
    ‖∑ x ∈ s, T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i) := by
  classical
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  calc
    _ ≤ ∑ x ∈ s, ‖T.row i x‖ := _root_.norm_sum_le _ _
    _ ≤ ∑ x ∈ s, w i (code x) := Finset.sum_le_sum fun _ _ => hnorm _ _
    _ = ∑ c ∈ s.image code, w i c := by
      rw [Finset.sum_image]
      exact fun _ hx _ hy he => hsep _ hx _ hy (hcode _ _ he)
    _ ≤ ∑ c, w i c :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => hnonneg _ _
    _ ≤ _ := hsum i
end
section
variable [Fintype X]
public def push (T : Table I J X) (ok : X × Z → Prop) : Table I J Z where
  z i j y := ∑ x, T.z i j x * ind (ok (x, y))
  a := T.a
  d := T.d
variable {T : Table I J X}
theorem Divisible.push (h : T.Divisible) (ok : X × Z → Prop) :
    (T.push ok).Divisible := by
  intro i j y
  apply DivBy.sum
  intro x _
  by_cases e : ok (x, y)
  · rw [ind_of_true e, mul_one]
    exact h i j x
  · rw [ind_of_false e, mul_zero]
    exact DivBy.zero _
variable [Fintype J]
theorem push_row (T : Table I J X) (ok : X × Z → Prop) (i : I) (y : Z) :
    (T.push ok).row i y = ∑ x, T.row i x * ind (ok (x, y)) := by
  simp only [row, push, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem push_total [Fintype I] (T : Table I J X) (ok : X × Z → Prop) (y : Z) :
    (T.push ok).total y = ∑ x, T.total x * ind (ok (x, y)) := by
  simp only [total, push_row, Finset.sum_mul]
  rw [Finset.sum_comm]
variable {L : Layout Plane X} {P : X → Prop} {r : X → X → Prop}
  {M : Layout Plane Z} {Q : Z → Prop} {c : ℝ} {ok : X × Z → Prop}
theorem Controlled.push_arch (h : T.Controlled r)
    (hk : IsRoute L P r M Q c ok) :
    (T.push ok).Arch := by
  classical
  intro i y
  rw [push_row]
  let s := Finset.univ.filter fun x => ok (x, y)
  have e : ∑ x, T.row i x * ind (ok (x, y)) = ∑ x ∈ s, T.row i x := by
    simp [ind, s, Finset.sum_filter]
  rw [e]
  apply h.norm_sum_le
  exact fun _ hx _ hx' =>
    hk.sep y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
theorem push_total_route [Fintype I]
    (hT : ∀ x, T.total x = ind (P x))
    (hk : IsRoute L P r M Q c ok) (hr : ∀ x y, P x → P y → r x y)
    (z : Z) :
    (T.push ok).total z = ind (Q z) := by
  rw [push_total, hk.support z, ind_exists]
  · simp_rw [ind_and, hT]
  · exact fun _ _ hx hy => hk.sep z hx.2 hy.2 (hr _ _ hx.1 hy.1)
end
public def splitTable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ) :
    Table Bool (Option Bool) X where
  z
    | false, none => 0
    | false, some false => Z
    | false, some true => D
    | true, none => Y
    | true, some false => -Z
    | true, some true => -D
  a
    | false => -2
    | true => n - 2
  d
    | none => 0
    | some false => b
    | some true => d
section
variable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ)
theorem splitTable_marked (x : X) :
    (splitTable Y Z D n b d).row true x = Y x - Z x - D x := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change Y x + (-D x + -Z x) = _
  ring
theorem splitTable_unmarked (x : X) :
    (splitTable Y Z D n b d).row false x = Y x - (Y x - Z x - D x) := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change 0 + (D x + Z x) = _
  ring
theorem splitTable_total (x : X) :
    (splitTable Y Z D n b d).total x = Y x := by
  rw [total, Fintype.sum_bool, splitTable_marked, splitTable_unmarked]
  ring
theorem splitTable_divisible (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (hZ : ∀ x, DivBy (Z x) b) (hD : ∀ x, DivBy (D x) d) :
    (splitTable Y Z D n b d).Divisible := by
  rintro (_ | _) (_ | (_ | _)) x
  · exact DivBy.zero _
  · exact hZ _
  · exact hD _
  · change DivBy (Y x) 0
    rcases hY x with e | e
    · rw [e]; exact DivBy.zero _
    · rw [e]; exact DivBy.one
  · exact (hZ x).neg
  · exact (hD x).neg
theorem splitTable_controlled [Fintype X]
    (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (herr : ∑ x, ‖Y x - Z x - D x‖ ≤ ((2 : ℝ) ^ n)⁻¹) :
    (splitTable Y Z D n b d).Controlled (Confusable fun x => Y x ≠ 0) := by
  classical
  let δ := ((2 : ℝ) ^ n)⁻¹
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let E := fun x => Y x - Z x - D x
  change ∑ x, ‖E x‖ ≤ δ at herr
  have hE (x : X) : ‖E x‖ ≤ δ := le_trans
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) herr
  let code (x : X) := if Y x = 0 then some x else none
  let weight (mark : Bool) : Option X → ℝ :=
    fun c => Option.elim c (if mark then δ else 1 + δ) (fun x => ‖E x‖)
  refine ⟨Option X, inferInstance, code, weight, ?_, ?_, ?_, ?_⟩
  · intro x y he
    by_cases hx : Y x = 0 <;> by_cases hy : Y y = 0 <;> simp [code, hx, hy] at he
    · exact .inl he
    · exact .inr ⟨hx, hy⟩
  · intro mark c
    cases c with
    | some _ => exact norm_nonneg _
    | none =>
      cases mark
      · exact add_nonneg zero_le_one hδ
      · exact hδ
  · intro mark x
    cases mark
    · rw [splitTable_unmarked]
      change ‖Y x - E x‖ ≤ _
      dsimp only [code]
      split
      next hx =>
        rw [hx, zero_sub, norm_neg]
        exact le_rfl
      next hx =>
        apply (norm_sub_le _ _).trans
        rw [(hY x).resolve_left hx, norm_one]
        exact add_le_add le_rfl (hE x)
    · rw [splitTable_marked]
      dsimp only [code]
      split
      · exact le_rfl
      · exact hE x
  · intro mark
    rw [Fintype.sum_option]
    cases mark
    · change 1 + δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-(-2 : ℝ))
      norm_num
      linarith only [herr, hδ']
    · change δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-((n : ℝ) - 2))
      rw [show -((n : ℝ) - 2) = 2 + -(n : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      change _ ≤ (2 : ℝ) ^ (2 : ℝ) * δ
      norm_num
      linarith only [herr, hδ]
end
end OAI.NumberTheory.Transcendence.Tensor.Robust.Table
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.LiftKit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
public class LiftKit : Prop where
  complex {L : Line ℂ} (A : Cover L) {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
      (hd : ∀ w, ‖w - z‖ < R⁻¹ → L.d.eval w ≠ 0)
      (y : A.Fiber (.id ℂ) z → ℂ) (hy : ∀ p, ‖y p‖ ≤ 1) :
    ∃ x ∈ A.W (L.d.natDegree + 1),
      (∀ p : A.Fiber (.id ℂ) z, p.val x = y p) ∧
      A.spectral (.id ℂ) x ≤
        (64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R) ^
          (64 * (L.d.natDegree + 3)^2)
  finite {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      {L : Line k} (A : Cover L) (ι : k →+* Ω)
      {g : ℕ} (hg : A.SplittingBudget g) (hu : ‖(g : Ω)‖ = 1)
      {c : k} (hc : ‖ι c‖ ≤ 1) (hd : ∀ w, ‖w - ι c‖ < 1 → L.d.eval₂ ι w ≠ 0)
      (j : ℕ) (y : A.Fiber (.id k) c × Fin j → k) (hy : ∀ i, ‖ι (y i)‖ ≤ 1) :
    ∃ x ∈ A.W (L.d.natDegree + j), A.jets c j x = y ∧ A.spectral ι x ≤ 1
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Frame ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial Module
variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}
  {a : A} {n : ℤ}
open LaurentSeries
lemma cancel_order {K : Type} [Field K] {s t : K⸨X⸩} (hs : s ≠ 0)
    {n m : ℤ} (h : HasOrder (s*t) n) (h' : s.order + m ≤ n) :
    HasOrder t m := by
  by_cases ht : t = 0
  · simp [ht, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero ht]
  rw [hasOrder_iff_of_ne_zero (mul_ne_zero hs ht), HahnSeries.order_mul hs ht] at h
  exact le_of_add_le_add_left (h'.trans h)
theorem reg_of_smul {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d)
    (ha : f • a ∈ A.reg) : a ∈ A.reg := by
  let ι := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,h⟩ := A.exists_unwinds ι (some y)
  refine ⟨e,h,fun p => ?_⟩
  have hz : f.eval₂ ι y ≠ 0 := by
    have hh : IsCoprime (f.eval₂ ι y) (L.d.eval₂ ι y) := hf.map (eval₂RingHom ι y)
    rw [hy, isCoprime_zero_right] at hh
    exact hh.ne_zero
  have ho := p.hasOrder_some ha
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at ho
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp hne) ho ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero (by simpa [IsRoot, eval_map] using hz)]
  simp
omit [CharZero k] in
theorem smul_W_iff {f : k[X]} (hf : f ≠ 0) (ha : a ∈ A.reg) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  constructor
  · intro h
    refine mem_W_iff.mpr ⟨ha, fun K _ ι e p => ?_⟩
    have ho := p.hasOrder_none h
    rw [Branch.smul] at ho
    exact cancel_order (mt (L.subst_poly_eq_zero ..).mp hf) ho
      (by rw [Line.order_subst_none]; exact le_of_eq (by ring))
  · intro h
    simpa using smul_mem_W ((L.algebraMap_mem_Bdd (p := f)).mpr (fun _ => le_rfl)) h
theorem smul_coprime_W_iff {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) :=
  ⟨fun h => (smul_W_iff hne (reg_of_smul hne hf h.1)).mp h,
   fun h => (smul_W_iff hne h.1).mpr h⟩
theorem X_sub_C_W_iff {x : k} (hx : L.d.eval x ≠ 0) :
    (X - C x) • a ∈ A.W n ↔ a ∈ A.W (n-1) := by
  rw [smul_coprime_W_iff (X_sub_C_ne_zero _)
      ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hx)),
    natDegree_X_sub_C, Int.ofNat_one]
variable {I : Type}
section
variable (b : Basis I L.R A) (wt : I → ℕ)
  (hb : ∀ i, b i ∈ A.W (wt i))
  (h : ∀ n (a : A), a ∈ A.W n → ∀ i, b.repr a i ∈ L.Bdd (n-wt i))
public def Frame.ofBasis : A.Frame I where
  toBasis := b
  wt := wt
  mem_reg_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a
    constructor
    · intro ha i
      obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
      exact ⟨_,L.algebraMap_poly (h _ a hn i)⟩
    · intro ha
      rw [← b.sum_repr a]
      refine A.reg.sum_mem fun i _ => ?_
      obtain ⟨p,hp⟩ := ha i
      rw [← hp, IsScalarTower.algebraMap_smul]
      exact A.reg.smul_mem (hb i).1 _
  mem_W_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a n
    refine ⟨h _ _, fun ha => ?_⟩
    rw [← b.sum_repr a]
    exact (A.W n).sum_mem fun i _ => by simpa using smul_mem_W (ha i) (hb i)
@[simp] theorem Frame.ofBasis_toBasis : (Frame.ofBasis b wt hb h).toBasis = b := rfl
@[simp] theorem Frame.ofBasis_wt : (Frame.ofBasis b wt hb h).wt = wt := rfl
end
variable [Fintype I]
theorem frame_of_generation (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ n (a : A), a ∈ A.W n →
      ∃ c : I → L.R, (∀ i, c i ∈ L.Bdd (n-wt i)) ∧ ∑ i, c i • g i = a) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  have hs : ⊤ ≤ Submodule.span L.R (Set.range g) := by
    intro a _
    obtain ⟨m,ha⟩ := exists_d_pow_smul_reg a
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
    obtain ⟨c,_,hc⟩ := h _ _ hn
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, _root_.map_pow] at hc
    rw [← Submodule.smul_mem_iff_of_isUnit _ (L.d_unit.pow m), ← hc]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let b := basisOfTopLeSpanOfCardEqFinrank g hs hcard
  have hb : ⇑b = g := coe_basisOfTopLeSpanOfCardEqFinrank ..
  rw [← hb] at hg h ⊢
  refine ⟨Frame.ofBasis b wt hg ?_, fun _ => rfl, rfl⟩
  intro n a ha i
  obtain ⟨c,hc,rfl⟩ := h n a ha
  classical
  simpa [Finsupp.single_apply] using hc i
theorem frame_of_specialization {x : k} (hx : L.d.eval x ≠ 0)
    (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ (n : ℕ) (a : A), a ∈ A.W n →
      ∃ c : I → k, (∀ i, n < wt i → c i = 0) ∧
        ∃ b : A, a - ∑ i, c i • g i = (X - C x) • b) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  refine frame_of_generation g wt hcard hg ?_
  intro n
  induction n using (measure (fun n : ℤ => (n+1).toNat)).wf.induction with
  | h n ih =>
    intro a ha
    rcases lt_or_ge n 0 with hn|hn
    · rw [A.W_neg hn, Submodule.mem_bot] at ha
      exact ⟨0, by simp [ha]⟩
    lift n to ℕ using hn
    obtain ⟨c,hc,b,hb⟩ := h n a ha
    have hb' : b ∈ A.W ((n:ℤ)-1) := by
      rw [← X_sub_C_W_iff hx, ← hb]
      refine (A.W n).sub_mem ha ((A.W n).sum_mem fun i _ => ?_)
      rcases le_or_gt (wt i) n with hi|hi
      · exact (A.W n).smul_mem _ (A.W_mono (Int.ofNat_le.mpr hi) (hg i))
      · simp [hc i hi]
    have lt : ((n:ℤ)-1+1).toNat < ((n:ℤ)+1).toNat := by omega
    obtain ⟨d,hd,hd'⟩ := ih ((n:ℤ)-1) lt b hb'
    refine ⟨fun i => algebraMap k[X] L.R (X-C x) * d i + algebraMap k L.R (c i), fun i => ?_, ?_⟩
    · apply Submodule.add_mem
      · have hf : algebraMap k[X] L.R (X-C x) ∈ L.Bdd 1 := by simp [-map_sub]
        convert L.mul_mem_Bdd hf (hd i) using 2
        omega
      · rcases le_or_gt (wt i) n with hi|hi
        · rw [IsScalarTower.algebraMap_apply k k[X] L.R, Polynomial.algebraMap_eq]
          simp [hi]
        · simp [hc i hi]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, IsScalarTower.algebraMap_smul]
      rw [← Finset.smul_sum, hd', ← hb, sub_add_cancel]
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence
open Module
variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Fintype I]
theorem exists_basis_weighted (s : ℕ → Set V)
    (hs : Submodule.span k (⋃ n, s n) = ⊤)
    (hI : Fintype.card I = finrank k V) :
    ∃ (b : Basis I k V) (w : I → ℕ), (∀ i, b i ∈ s (w i)) ∧
      ∀ n, ∀ x ∈ s n, ∀ i, n < w i → b.repr x i = 0 := by
  classical
  have hex : ∃ N, ∃ (b : Basis I k V) (w : I → ℕ),
      (∀ i, b i ∈ s (w i)) ∧ ∑ i, w i = N := by
    obtain ⟨t,ht,hsp,hli⟩ := exists_linearIndependent k (⋃ n, s n)
    let b := Basis.mk hli (by rw [Subtype.range_coe, hsp, hs])
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite t
    let e : I ≃ t := Fintype.equivOfCardEq (hI.trans (finrank_eq_card_basis b))
    choose w hw using fun i => Set.mem_iUnion.mp (ht (e i).property)
    exact ⟨_,b.reindex e.symm,w, by simpa [b], rfl⟩
  obtain ⟨b,w,hb,hw⟩ := Nat.find_spec hex
  refine ⟨b,w,hb,fun n x hx i hi => ?_⟩
  by_contra hne
  have : Nonempty I := ⟨i⟩
  have hli := b.linearIndependent.update i x
    ⟨1, one_mem _, b.repr x, mem_nonZeroDivisors_of_ne_zero hne, by simp⟩
  have hlt : ∑ j, Function.update w i n j < ∑ j, w j := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, by simpa⟩
    by_cases hj : j = i
    · simpa [hj] using hi.le
    · simp [hj]
  rw [hw] at hlt
  refine Nat.find_min hex hlt ⟨Basis.mk hli
    (hli.span_eq_top_of_card_eq_finrank hI).ge, Function.update w i n, fun j => ?_, rfl⟩
  by_cases hj : j = i
  · simpa [hj]
  · simpa [hj] using hb j
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
namespace Eval
variable {x : k} (hx : L.d.eval x ≠ 0)
public def point : Sol (RingHom.id k) L.R :=
  L.eval _ _ hx.isUnit
theorem point_poly (f : k[X]) :
    point hx (algebraMap k[X] L.R f) = f.eval x := by
  erw [point, Line.sol_poly, Line.eval_t]
  rfl
theorem dvd_of_point {r : L.R} (h : point hx r = 0) :
    algebraMap k[X] L.R (X - C x) ∣ r := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d r
  have hd : X - C x ∣ f :=
    dvd_iff_isRoot.mpr (by rw [IsRoot, ← point_poly hx, ← hf, _root_.map_mul, h, zero_mul])
  rw [← (L.d_unit.pow n).dvd_mul_right, hf]
  exact _root_.map_dvd _ hd
public def eval : A →ₗ[k] (Fin A.deg → k) where
  toFun a i := point hx (A.basis.repr a i)
  map_add' a b := funext fun i => by simp
  map_smul' r a := funext fun i => by
    simp only [← IsScalarTower.algebraMap_smul (R := k) L.R r a, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    simp
theorem eval_poly_smul (f : k[X]) (a : A) :
    eval A hx (f • a) = f.eval x • eval A hx a := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  funext i
  change point hx (A.basis.repr (_ • a) i) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, _root_.map_mul, point_poly]
  rfl
theorem surj : Function.Surjective (eval A hx) := by
  intro v
  exact ⟨∑ i, algebraMap k L.R (v i) • A.basis i, funext fun j => by
    change point hx (A.basis.repr (∑ i, algebraMap k L.R (v i) • A.basis i) j) = _
    simp only [map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    simp [Finsupp.single_apply, apply_ite (point hx)]⟩
theorem kernel {a : A} (h : eval A hx a = 0) :
    ∃ b : A, a = (X - C x) • b := by
  choose r hr using fun i => dvd_of_point hx (r := A.basis.repr a i) (congrFun h i)
  exact ⟨∑ i, r i • A.basis i, by
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Finset.smul_sum]
    simp_rw [← mul_smul, ← hr]
    rw [Basis.sum_repr]⟩
variable [CharZero k]
theorem exists_lift (v : Fin A.deg → k) :
    ∃ n : ℕ, ∃ a ∈ A.W n, eval A hx a = v := by
  obtain ⟨a,ha⟩ := surj A hx v
  obtain ⟨m,hm⟩ := exists_d_pow_smul_reg a
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hm
  exact ⟨n,_, (A.W n).smul_mem ((L.d.eval x)^m)⁻¹ hn, by
    rw [map_smul, eval_poly_smul, ha, eval_pow, inv_smul_smul₀ (pow_ne_zero _ hx)]⟩
end Eval
variable [CharZero k]
theorem exists_frame_mem (s : ℕ → Set A)
    (hs : ∀ n : ℕ, Submodule.span k (s n) = A.W n) :
    ∃ F : A.Frame (Fin A.deg), ∀ i, F i ∈ s (F.wt i) := by
  obtain ⟨x,hx⟩ : ∃ x, L.d.eval x ≠ 0 := by
    by_contra! h
    have : Infinite k := Infinite.of_injective _ Nat.cast_injective
    exact L.ne (Polynomial.funext fun x => by simp [h])
  let E := Eval.eval A hx
  have hall : Submodule.span k (⋃ n, E '' s n) = ⊤ := by
    refine top_unique fun v _ => ?_
    obtain ⟨n,a,ha,rfl⟩ := Eval.exists_lift A hx v
    apply Submodule.span_mono (Set.subset_iUnion _ n)
    rw [← Submodule.map_span, hs]
    exact ⟨a,ha,rfl⟩
  obtain ⟨b,w,hb,hmin⟩ := exists_basis_weighted (I := Fin A.deg) _ hall (by simp)
  choose g hg hg' using hb
  have hw (i) : g i ∈ A.W (w i) := by
    rw [← hs]
    exact Submodule.subset_span (hg i)
  obtain ⟨F,hF,hwt⟩ := frame_of_specialization hx g w (by simp) hw (by
    intro n a ha
    refine ⟨b.repr (E a), fun i hi => ?_, Eval.kernel A hx ?_⟩
    · have hk : A.W n ≤ LinearMap.ker (b.coord i ∘ₗ E) := by
        rw [← hs, Submodule.span_le]
        exact fun y hy => hmin n (E y) ⟨y,hy,rfl⟩ i hi
      exact hk ha
    · change E _ = _
      simp [hg'])
  exact ⟨F,by simpa only [hF,hwt]⟩
theorem exists_frame : Nonempty (A.Frame (Fin A.deg)) :=
  (A.exists_frame_mem (fun n => A.W n) (by simp)).nonempty
public def frame : A.Frame (Fin A.deg) := A.exists_frame.some
theorem finite_W (n : ℤ) : Module.Finite k (A.W n) :=
  A.frame.finite_W n
theorem finrank_W_le (n : ℤ) :
    finrank k (A.W n) ≤ (n+1).toNat * A.deg := by
  rw [A.frame.finrank_W n, mul_comm]
  exact (Finset.sum_le_sum (g := fun _ => (n+1).toNat) fun i _ => by omega).trans_eq
    (by simp)
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {I : Type*}
theorem exists_basis_pivot (f : I → Dual K V)
    (h : ∀ x : V, (∀ i, f i x = 0) → x = 0) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (p : Fin (finrank K V) → I),
      ∀ x j, b.repr x j = f (p j) x := by
  have hbot : (Submodule.span K (Set.range f)).dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun x hx => h x fun i =>
      (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
  have htop : Submodule.span K (Set.range f) = ⊤ := by
    have := congrArg Submodule.dualAnnihilator hbot
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.dualAnnihilator_bot] at this
  obtain ⟨d,w,hd,-⟩ := exists_basis_weighted (k := K) (I := Fin (finrank K V))
    (fun _ => Set.range f) (by simpa [Set.iUnion_const]) (by simp [Subspace.dual_finrank_eq])
  choose p hp using hd
  refine ⟨d.dualBasis.map (evalEquiv K V).symm,p,fun x j => ?_⟩
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Basis.dualBasis_repr, hp]
  rfl
theorem span_fixed_coordinates {S : Type*} (g : S → K →+* K)
    (f : I → Dual K V) (h : ∀ x : V, (∀ i, f i x = 0) → x = 0)
    (hg : ∀ s x, ∃ y, ∀ i, g s (f i x) = f i y) :
    Submodule.span K {x | ∀ s i, g s (f i x) = f i x} = ⊤ := by
  obtain ⟨b,p,hp⟩ := exists_basis_pivot f h
  apply top_unique
  rw [← b.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨j,rfl⟩ s i
  obtain ⟨y,hy⟩ := hg s (b j)
  have : y = b j := by
    apply b.repr.injective
    ext l
    rw [hp y, ← hy, ← hp]
    simp [Finsupp.single_apply]
  rw [hy,this]
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence
open scoped TensorProduct
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B] {σ : R →+* S} {f : A →+* B}
theorem IsChange.isBC (h : IsChange σ f) : IsBC σ f := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .of_equiv h.tensorEquiv.toLinearEquiv (by simp)
theorem IsBC.isChange (h : IsBC σ f) : IsChange σ f := by
  let := σ.toAlgebra
  change IsBC (algebraMap R S) f at h
  have hm (x y : S ⊗[R] A) : h.equiv (x*y) = h.equiv x * h.equiv y := by
    induction x with
    | zero => simp
    | add => simp [add_mul, *]
    | tmul s a =>
      induction y with
      | zero => simp
      | add => simp [mul_add, *]
      | tmul => simp [Algebra.smul_def, mul_mul_mul_comm]
  let e : S ⊗[R] A ≃ₐ[S] B := AlgEquiv.ofLinearEquiv h.equiv
    (show h.equiv (1 ⊗ₜ[R] 1) = 1 by simp) hm
  exact .of_tensorEquiv e h.equiv_apply
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Curves
open Module Polynomial
variable {k K E : Type} [Field k] [Field K] [Field E]
  {L : Line k} {M : Line K} {N : Line E}
  {σ : k →+* K} {τ : k →+* E}
theorem Line.Change.of_factor
    (u : Change σ L M) (v : Change τ L N)
    (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ M N :=
  ⟨by rw [u.d, Polynomial.map_map, h, v.d]⟩
namespace Cover.Change
variable {A : Cover L} {B : Cover M} {D : Cover N}
  (u : Change σ A B)
public def ofFactor (v : Change τ A D) (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ B D :=
  let g := B.changeTo (u.line.of_factor v.line ρ h)
  (ofEquiv (((g.comp u).ofEq h).compare v)).comp g
@[simp] theorem ofFactor_apply (v : Change τ A D) (ρ : K →+* E) (h) (a : A) :
    u.ofFactor v ρ h (u a) = v a :=
  compare_apply ..
public def kBasis {I : Type*} (b : Basis I k A) : Basis I K B := u.isChange.basis b
@[simp] theorem kBasis_apply {I : Type*} (b : Basis I k A) (i : I) :
    u.kBasis b i = u (b i) := u.isChange.basis_apply ..
theorem kBasis_repr {I : Type*} (b : Basis I k A) (a : A) (i : I) :
    (u.kBasis b).repr (u a) i = σ (b.repr a i) := u.isChange.basis_repr ..
theorem ofFactor_repr {I : Type*} (b : Basis I k A)
    (v : Change τ A D) (ρ : K →+* E) (h) (z : B) (i : I) :
    (v.kBasis b).repr (u.ofFactor v ρ h z) i = ρ ((u.kBasis b).repr z i) := by
  have he : (u.ofFactor v ρ h).kBasis (u.kBasis b) = v.kBasis b :=
    DFunLike.ext _ _ (by simp)
  rw [← he, kBasis_repr]
theorem mem_range_iff {I : Type*} (b : Basis I k A) (z : B) :
    z ∈ Set.range u ↔ ∀ i, (u.kBasis b).repr z i ∈ Set.range σ := by
  constructor
  · rintro ⟨a,rfl⟩ i; exact ⟨_,(u.kBasis_repr b a i).symm⟩
  · intro h
    choose c hc using h
    let d := (u.kBasis b).repr z
    refine ⟨∑ i ∈ d.support, c i • b i, ?_⟩
    simp only [map_sum, u.smul, hc, ← u.kBasis_apply]
    exact (u.kBasis b).linearCombination_repr z
variable [CharZero k] (n : ℤ)
theorem span_W_of_closed [IsAlgClosed K] :
    Submodule.span K (u '' (A.W n : Set A)) = B.W n := by
  let := σ.toAlgebra
  have := charZero_of_injective_ringHom σ.injective
  have := B.finite_W n
  let b := Basis.ofVectorSpace k A
  let c := u.kBasis b
  let g (s : K ≃ₐ[k] K) : K →+* K := s.toAlgHom.toRingHom
  let f := fun i => (c.coord i) ∘ₗ (B.W n).subtype
  have h := span_fixed_coordinates g f (fun x hx =>
    Subtype.ext (c.repr.injective (by ext i; simpa [f] using hx i))) (by
      intro s x
      let v := u.ofFactor u (g s) (DFunLike.ext _ _ s.commutes)
      exact ⟨⟨v x.val, v.W_iff.mpr x.property⟩, fun i => (u.ofFactor_repr ..).symm⟩)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact u.W_iff.mpr hx
  rw [← Submodule.map_subtype_top (B.W n), ← h, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := (u.mem_range_iff b x).mpr
    fun i => (Fields.fixed_iff k _).mp fun s => hx s i
  exact ⟨a, u.W_iff.mp (ha.symm ▸ x.property), ha⟩
omit [CharZero k] in
theorem isBC : IsBC σ u := u.isChange.isBC
theorem span_W :
    Submodule.span K (u '' (A.W n : Set A)) = B.W n := by
  let v := B.change (algebraMap K (AlgebraicClosure K))
  have := charZero_of_injective_ringHom σ.injective
  ext b
  rw [← v.isBC.apply_mem_span_image_iff, ← Set.image_comp]
  change _ ∈ Submodule.span _ ((v.comp u) '' _) ↔ _
  rw [(v.comp u).span_W_of_closed, v.W_iff]
public def WMap : A.W n →ₛₗ[σ] B.W n :=
  u.isBC.linearMap.restrict fun _ h => u.W_iff.mpr h
@[simp] theorem WMap_apply (a : A.W n) : (u.WMap n a : B) = u a := rfl
theorem isBC_W : IsBC σ (u.WMap n) :=
  ((show IsBC σ u.isBC.linearMap from u.isBC).restrict_iff_spanMap
    (fun _ h => u.W_iff.mpr h)).mpr (u.span_W n)
public def frame {I : Type} (F : A.Frame I) : B.Frame I :=
  haveI := charZero_of_injective_ringHom σ.injective
  .ofBasis (u.basis F.toBasis) F.wt
    (fun i => by rw [u.basis_apply, u.W_iff]; exact F.mem_W _)
    (by
      intro m z hz i
      rw [← u.span_W m] at hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a,ha,rfl⟩ := hx
        rw [u.basis_repr]
        obtain ⟨p,hp,he⟩ := L.mem_Bdd.mp (F.mem_W_iff.mp ha i)
        rw [← he, u.line.hom_poly, M.algebraMap_mem_Bdd, natDegree_map]
        exact fun h => hp fun hz => h (by simp [hz])
      | zero => simp
      | add => simp only [map_add, Finsupp.add_apply]; exact Submodule.add_mem _ ‹_› ‹_›
      | smul c x _ ih =>
        rw [← IsScalarTower.algebraMap_smul M.R c x, map_smul, Finsupp.smul_apply,
          IsScalarTower.algebraMap_smul]
        exact Submodule.smul_mem _ _ ih)
variable {I : Type} (F : A.Frame I)
@[simp] theorem frame_toBasis : (u.frame F).toBasis = u.basis F.toBasis := rfl
@[simp] theorem frame_apply (i : I) : u.frame F i = u (F i) := u.basis_apply ..
@[simp] theorem frame_wt : (u.frame F).wt = F.wt := rfl
theorem frame_repr (a : A) (i : I) :
    (u.frame F).repr (u a) i = u.line.hom (F.repr a i) :=
  u.basis_repr ..
theorem frame_coordPoly {a : A} (ha : a ∈ A.reg) (i : I) :
    (u.frame F).coordPoly i (u a) = (F.coordPoly i a).map σ := by
  apply M.injective
  rw [(u.frame F).algebraMap_coordPoly (u.reg_iff.mpr ha), u.frame_repr, ← u.line.hom_poly,
    F.algebraMap_coordPoly ha]
theorem WBasis_frame (s : F.WIdx n) :
    (u.frame F).WBasis n s = u.WMap n (F.WBasis n s) := by
  apply Subtype.ext
  erw [Frame.WBasis_apply, WMap_apply, Frame.WBasis_apply]
  simp
theorem WBasis_frame_repr (a : A.W n) (s : F.WIdx n) :
    ((u.frame F).WBasis n).repr (u.WMap n a) s = σ ((F.WBasis n).repr a s) := by
  calc
    _ = ((u.frame F).coordPoly s.1 (u (a : A))).coeff s.2 :=
      (u.frame F).WBasis_repr n (u.WMap n a) s
    _ = ((F.coordPoly s.1 a).map σ).coeff s.2 :=
      congrArg (fun q : Polynomial K => q.coeff s.2) (u.frame_coordPoly F a.property.1 s.1)
    _ = _ := by rw [Polynomial.coeff_map, F.WBasis_repr]
include u in
theorem finrank_W :
    finrank K (B.W n) = finrank k (A.W n) := by
  rw [(u.frame A.frame).finrank_W, A.frame.finrank_W, frame_wt]
public def regHom : A.reg →+* B.reg where
  toFun a := ⟨u a,u.reg_iff.mpr a.2⟩
  map_zero' := Subtype.ext (map_zero u)
  map_one' := Subtype.ext (map_one u)
  map_add' _ _ := Subtype.ext (map_add u _ _)
  map_mul' _ _ := Subtype.ext (map_mul u _ _)
@[simp] theorem regHom_apply (a : A.reg) :
    (u.regHom a : B) = u a := rfl
theorem isChange_reg_poly :
    IsChange (mapRingHom σ) u.regHom :=
  IsChange.of_basis A.frame.regBasis (u.frame A.frame).regBasis
    (fun p => Subtype.ext (u.map_poly p))
    (fun _ => Subtype.ext (by simp))
theorem isChange_reg : IsChange σ u.regHom := by
  have h : IsChange σ (mapRingHom σ) :=
    .of_basis (Polynomial.basisMonomials k) (Polynomial.basisMonomials K) (by simp) (by simp)
  exact h.vertical u.isChange_reg_poly
end Cover.Change
namespace Cover
open LaurentSeries
variable {A : Cover L} {a : A}
theorem divide_reg {f : k[X]} (hf : IsUnit (algebraMap k[X] L.R f))
    (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (f.map σ) : ℤ) * e)) :
    ∃ b ∈ A.reg, f • b = a := by
  have hu : IsUnit (algebraMap k[X] A f) := by
    rw [IsScalarTower.algebraMap_apply k[X] L.R A]
    exact hf.map _
  obtain ⟨b,hb⟩ := hu.dvd (a := a)
  refine ⟨b, reg_of_branch hd (fun y hy => ?_), (Algebra.smul_def ..).trans hb.symm⟩
  obtain ⟨e,he,ho⟩ := h y hy
  refine ⟨e,he,fun p => ?_⟩
  specialize ho p
  rw [hb, IsScalarTower.algebraMap_apply k[X] L.R A, _root_.map_mul,
    p.algebraMap_apply] at ho
  exact cancel_order (hf.map _ |>.ne_zero) ho (by rw [Line.order_subst_some, add_zero])
variable [CharZero k]
theorem divide_d {n : ℤ} (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (L.d.map σ) : ℤ) * e))
    {e : ℕ+} (he : A.Unwinds σ none e)
    (hi : ∀ p : A.Branch σ none e, HasOrder (p.val a) (-n * e)) :
    ∃ b ∈ A.W (n - L.d.natDegree), L.d • b = a := by
  obtain ⟨b,hb,rfl⟩ := divide_reg L.d_unit hd h
  exact ⟨b,(smul_W_iff L.ne hb).mp (he.mem_W_iff.mpr ⟨A.reg.smul_mem hb _, hi⟩),rfl⟩
variable [IsAlgClosed k] {x : k} {e : ℕ+}
theorem divide_at_puncture (hx : L.d.eval x = 0) (he : A.Unwinds (.id k) (some x) e)
    (ha : a ∈ A.reg) (h : ∀ p : A.Branch (.id k) (some x) e, HasOrder (p.val a) e) :
    ∃ b ∈ A.reg, (X-C x) • b = a := by
  have hu : IsUnit (algebraMap k[X] L.R (X-C x)) :=
    isUnit_of_dvd_unit (_root_.map_dvd _ (dvd_iff_isRoot.mpr hx)) L.d_unit
  refine divide_reg (σ := RingHom.id k) hu (IsAlgClosed.splits _) fun y hy => ?_
  classical
  rw [Polynomial.map_id, rootMultiplicity_X_sub_C]
  split
  · subst y
    exact ⟨e,he,by simpa using h⟩
  · obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) (some y)
    exact ⟨d,hd,fun p => by simpa using p.hasOrder_some ha⟩
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.TaylorSplit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open scoped Polynomial
open PowerSeries
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]
public def fiberTaylor (p : A.Fiber σ z) : A.Fiber (C.comp σ) (C z + X) :=
  ⟨A.taylor p.1, by change A.taylor p.1 A.t = _; rw [A.taylor_t, p.2]⟩
namespace IsSplitting
variable {x : I → A.Fiber σ z} (h : A.IsSplitting x)
include h
variable [Nontrivial R]
theorem taylor : A.IsSplitting (fun i => fiberTaylor (x i)) := by
  classical
  have hz : IsUnit (L.d.eval₂ (C.comp σ) (C z + X)) := by
    rw [isUnit_iff_constantCoeff, Polynomial.hom_eval₂, ← RingHom.comp_assoc]
    simpa using h.good
  let b := (Module.finBasisOfFinrankEq L.R A h.card.symm).reindex (Fintype.equivFin I).symm
  rw [iff_isUnit_det b hz, isUnit_iff_constantCoeff, RingHom.map_det]
  convert (iff_isUnit_det b h.good).mp h using 2
  ext i j
  exact A.constantCoeff_taylor _ _
end IsSplitting
theorem coe_taylor_map (f : k[X]) :
    (Polynomial.taylor z (f.map σ) : R⟦X⟧) = f.eval₂ (C.comp σ) (C z + X) := by
  suffices Polynomial.coeToPowerSeries.ringHom.comp ((Polynomial.taylorAlgHom z).toRingHom.comp
      (Polynomial.mapRingHom σ)) = Polynomial.eval₂RingHom (C.comp σ) (C z + X) from
    DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext <;> simp [add_comm]
namespace IsSplitting
variable {x : I → A.Fiber σ z} (h : A.IsSplitting x)
variable [Nontrivial R]
include h
theorem tracePoly_taylor (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) :
    (Polynomial.taylor z ((A.tracePoly u).map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u := by
  rw [coe_taylor_map]
  exact h.taylor.eval₂_tracePoly F hu
theorem trace_taylor_poly {u : A} {f : k[X]}
    (hf : algebraMap k[X] L.R f = Algebra.trace L.R A u) :
    (Polynomial.taylor z (f.map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u := by
  have := h.taylor.trace u
  rw [← hf, L.sol_poly, L.eval_t, ← coe_taylor_map] at this
  exact this
theorem coordPoly_taylor (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) (j : ι) :
    (Polynomial.taylor z ((F.coordPoly j u).map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u * A.taylor (x i).1 (A.traceDual F.toBasis j) := by
  simp_rw [← map_mul]
  apply h.trace_taylor_poly
  rw [A.trace_traceDual, F.algebraMap_coordPoly hu]
end IsSplitting
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.Disk ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Filter
open scoped Topology
theorem hasSum_translate_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {x y : K} {a b : ℕ → K} (hy : ‖y‖ ≤ ‖x‖)
    (hb : ∀ i, HasSum (fun j => j.choose i * x ^ (j - i) * a j) (b i)) (r : K) :
    HasSum (fun i => b i * y^i) r ↔ HasSum (fun j => a j * (x+y)^j) r := by
  let f : ℕ × ℕ → K := fun (i, j) => j.choose i * x ^ (j - i) * a j * y^i
  have hf : Summable f := by
    have hm : Tendsto (fun t : ℕ × ℕ => max t.1 t.2) cofinite atTop := by
      apply tendsto_atTop.mpr
      intro n
      apply Filter.eventually_cofinite.mpr
      exact ((Set.finite_Iio n).prod (Set.finite_Iio n)).subset fun t h =>
        max_lt_iff.mp (lt_of_not_ge h)
    have ht : Tendsto (fun j => ‖x ^ j * a j‖) atTop (𝓝 0) := by
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      simpa using (hb 0).summable.tendsto_atTop_zero
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    refine squeeze_zero_norm' (Filter.Eventually.of_forall ?_) (ht.comp hm)
    rintro ⟨i,j⟩
    rcases le_or_gt i j with hij | hij
    · simp only [f, Function.comp_apply, max_eq_right hij, norm_mul, norm_pow]
      calc
        _ ≤ 1 * ‖x‖^(j-i) * ‖a j‖ * ‖x‖^i := by
          gcongr
          exact IsUltrametricDist.norm_natCast_le_one K _
        _ = _ := by
          rw [one_mul, mul_right_comm, ← pow_add, Nat.sub_add_cancel hij]
    · simp [f, Nat.choose_eq_zero_of_lt hij]
      positivity
  have h₁ : HasSum (fun i => b i * y^i) (∑' t, f t) :=
    hf.hasSum.prod_fiberwise fun i => (hb i).mul_right _
  have h₂ : HasSum (fun j => a j * (x+y)^j) (∑' t, f t) := by
    apply ((Equiv.prodComm _ _).hasSum_iff.mpr hf.hasSum).prod_fiberwise
    intro j
    have e : a j * (x+y)^j = ∑ i ∈ Finset.range (j+1), f (i,j) := by
      rw [add_comm, add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [f]
      ring
    rw [e]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hij : j < i := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hi))
    show f (i,j) = 0
    simp [f, Nat.choose_eq_zero_of_lt hij]
  exact ⟨fun h => h.unique h₁ ▸ h₂, fun h => h.unique h₂ ▸ h₁⟩
namespace Curves.Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
theorem hasse_hasse [CharZero k] (i j : ℕ) (a : A) :
    A.hasse i (A.hasse j a) = (i+j).choose j * A.hasse (i+j) a := by
  have e := Function.iterate_add_apply (A.δ : A → A) i j a
  rw [iterate_δ, iterate_δ, iterate_δ, ← nsmul_eq_mul j.factorial, map_nsmul, nsmul_eq_mul] at e
  apply smul_right_injective A (show (i.factorial : k) * j.factorial ≠ 0 by simp [Nat.factorial_ne_zero])
  beta_reduce
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, map_natCast]
  rw [← Nat.add_choose_mul_factorial_mul_factorial] at e
  push_cast at e
  linear_combination -e
open PowerSeries
variable {Ω : Type} [NormedField Ω] {ι : k →+* Ω} {x y z : Ω}
public def DiskMatch (p : A.Fiber ι x) (q : A.Fiber ι y) : Prop :=
  ∀ a : A, HasSum (fun i => coeff i (A.taylor p.val a) * (y-x)^i) (q.val a)
variable {A} {p : A.Fiber ι x} {q : A.Fiber ι y} {r : A.Fiber ι z}
namespace DiskMatch
theorem unique {q' : A.Fiber ι y} (h : A.DiskMatch p q) (h' : A.DiskMatch p q') : q = q' :=
  Subtype.ext (Sol.ext fun a => (h a).unique (h' a))
theorem refl (p : A.Fiber ι x) : A.DiskMatch p p := by
  intro a
  simpa [coeff_taylor] using hasSum_single
    (f := fun i => coeff i (A.taylor p.val a) * (x-x)^i) 0 (fun i hi => by simp [hi])
theorem pull (h : A.DiskMatch p q) {B : Cover L} (f : B →ₐ[L.R] A) :
    B.DiskMatch (pullFiber f p) (pullFiber f q) := by
  intro a
  simpa only [coeff_taylor, hasse_hom, pullFiber_apply] using h (f a)
theorem coeff_shift [CharZero k] (h : A.DiskMatch p q) (a : A) (i : ℕ) :
    HasSum (fun j => j.choose i * (y-x)^(j-i) * coeff j (A.taylor p.val a))
      (coeff i (A.taylor q.val a)) := by
  simp only [coeff_taylor]
  let f := fun j : ℕ => j.choose i * (y-x)^(j-i) * p.val (A.hasse j a)
  have hf : HasSum (fun n => f (n+i)) (q.val (A.hasse i a)) := by
    simpa only [f, Nat.add_sub_cancel, coeff_taylor, hasse_hasse,
      map_mul, map_natCast, mul_right_comm] using h (A.hasse i a)
  have hz : ∑ j ∈ Finset.range i, f j = 0 := Finset.sum_eq_zero fun j hj => by
    simp [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
  simpa only [hz, add_zero] using (hasSum_nat_add_iff i).mp hf
variable [CharZero k] [IsUltrametricDist Ω] [CompleteSpace Ω]
private theorem iff_of_le (h : A.DiskMatch p q) (hle : ‖z-y‖ ≤ ‖y-x‖) :
    A.DiskMatch q r ↔ A.DiskMatch p r := by
  unfold DiskMatch
  apply forall_congr'
  intro a
  simpa only [show y-x+(z-y)=z-x by abel] using
    hasSum_translate_iff hle (h.coeff_shift a) (r.val a)
theorem symm (h : A.DiskMatch p q) : A.DiskMatch q p :=
  (h.iff_of_le (norm_sub_rev x y).le).mpr (refl p)
theorem trans (h : A.DiskMatch p q) (h' : A.DiskMatch q r) : A.DiskMatch p r := by
  rcases le_total ‖z-y‖ ‖y-x‖ with hle | hle
  · exact (h.iff_of_le hle).mp h'
  · have : ‖x-y‖ ≤ ‖y-z‖ := by rw [norm_sub_rev x y, norm_sub_rev y z]; exact hle
    exact ((h'.symm.iff_of_le this).mp h.symm).symm
end DiskMatch
variable {K : Type} [Field K] {ρ : k →+* K}
public def IsDiskEquiv (A : Cover L) (σ : K →+* Ω) {x y : K}
    (e : A.Fiber ρ x ≃ A.Fiber ρ y) : Prop :=
  ∀ p, A.DiskMatch (A.pushFiber σ p) (A.pushFiber σ (e p))
public def DiskConnected (A : Cover L) (ρ : k →+* K) (σ : K →+* Ω) (x y : K) : Prop :=
  ∃ e : A.Fiber ρ x ≃ A.Fiber ρ y, A.IsDiskEquiv σ e
section
variable {σ : K →+* Ω} {x y z : K}
variable {e e' : A.Fiber ρ x ≃ A.Fiber ρ y}
namespace IsDiskEquiv
theorem iff (he : A.IsDiskEquiv σ e) {p : A.Fiber ρ x} {q : A.Fiber ρ y} :
    A.DiskMatch (A.pushFiber σ p) (A.pushFiber σ q) ↔ e p = q :=
  ⟨fun h => A.injective_pushFiber σ ((he p).unique h), by rintro rfl; exact he p⟩
theorem unique (he : A.IsDiskEquiv σ e) (he' : A.IsDiskEquiv σ e') : e = e' :=
  Equiv.ext fun p => he.iff.mp (he' p)
theorem pull {B : Cover L} {eB : B.Fiber ρ x ≃ B.Fiber ρ y}
    (he : A.IsDiskEquiv σ e) (heB : B.IsDiskEquiv σ eB)
    (f : B →ₐ[L.R] A) (p : A.Fiber ρ x) :
    eB (pullFiber f p) = pullFiber f (e p) :=
  heB.iff.mp ((he p).pull f)
theorem refl (A : Cover L) (ρ : k →+* K) (σ : K →+* Ω) (x : K) :
    A.IsDiskEquiv σ (Equiv.refl (A.Fiber ρ x)) :=
  fun _ => DiskMatch.refl _
variable [CharZero k] [IsUltrametricDist Ω] [CompleteSpace Ω]
theorem symm (he : A.IsDiskEquiv σ e) : A.IsDiskEquiv σ e.symm := by
  intro q
  simpa using (he (e.symm q)).symm
theorem trans (he : A.IsDiskEquiv σ e) {e₂ : A.Fiber ρ y ≃ A.Fiber ρ z}
    (he₂ : A.IsDiskEquiv σ e₂) : A.IsDiskEquiv σ (e.trans e₂) :=
  fun p => (he p).trans (he₂ (e p))
end IsDiskEquiv
namespace DiskConnected
public def equiv (h : A.DiskConnected ρ σ x y) : A.Fiber ρ x ≃ A.Fiber ρ y :=
  h.choose
theorem isDiskEquiv (h : A.DiskConnected ρ σ x y) : A.IsDiskEquiv σ h.equiv :=
  h.choose_spec
theorem refl (A : Cover L) (ρ : k →+* K) (σ : K →+* Ω) (x : K) :
    A.DiskConnected ρ σ x x :=
  ⟨_, IsDiskEquiv.refl A ρ σ x⟩
theorem equiv_self (h : A.DiskConnected ρ σ x x) : h.equiv = .refl _ :=
  h.isDiskEquiv.unique (.refl A ρ σ x)
variable [CharZero k] [IsUltrametricDist Ω] [CompleteSpace Ω]
theorem symm (h : A.DiskConnected ρ σ x y) : A.DiskConnected ρ σ y x :=
  ⟨_, h.isDiskEquiv.symm⟩
theorem trans (h : A.DiskConnected ρ σ x y) (h' : A.DiskConnected ρ σ y z) :
    A.DiskConnected ρ σ x z :=
  ⟨_, h.isDiskEquiv.trans h'.isDiskEquiv⟩
theorem equiv_symm (h : A.DiskConnected ρ σ x y) :
    h.equiv.symm = h.symm.equiv :=
  h.isDiskEquiv.symm.unique h.symm.isDiskEquiv
theorem equiv_trans (h : A.DiskConnected ρ σ x y) (h' : A.DiskConnected ρ σ y z) :
    h.equiv.trans h'.equiv = (h.trans h').equiv :=
  (h.isDiskEquiv.trans h'.isDiskEquiv).unique (h.trans h').isDiskEquiv
end DiskConnected
end
theorem DiskMatch.naturality {k' : Type} [Field k'] {L' : Line k'} {B : Cover L'} {ι' : k' →+* Ω}
    {p' : B.Fiber ι' x} {q' : B.Fiber ι' y} (h : B.DiskMatch p' q')
    (τ : k →+* k') (f : A →+* B)
    (hc : ∀ c, f (algebraMap k A c) = algebraMap k' B (τ c)) (ht : f A.t = B.t)
    (hp : ∀ a, p'.val (f a) = p.val a) (hq : ∀ a, q'.val (f a) = q.val a) :
    A.DiskMatch p q := by
  intro a
  simpa only [coeff_taylor, hasse_naturality A B τ f hc ht, hp, hq] using h (f a)
theorem DiskMatch.change {k' : Type} [Field k'] {L' : Line k'} {B : Cover L'} {ι' : k' →+* Ω}
    {p' : B.Fiber ι' x} {q' : B.Fiber ι' y} (h : B.DiskMatch p' q')
    {τ : k →+* k'} (f : Change τ A B) :
    A.DiskMatch (f.fiber ι' x p') (f.fiber ι' y q') :=
  h.naturality τ _ f.map_base f.map_t (fun _ => rfl) (fun _ => rfl)
public class DiskKit : Prop where
  connected {k : Type} [Field k] [CharZero k] {L : Line k}
      {K : Type} [Field K] [IsAlgClosed K]
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
      [IsAlgClosed Ω] [CharZero Ω]
      {A : Cover L} {ρ : k →+* K} {T : Cover (L.map ρ)} {σ : K →+* Ω}
      (hs : (A.map ρ).SplitBy T) (hT : T.Regular) (hg : ‖(T.deg : Ω)‖ = 1)
      {x y : K} {R : ℝ} (h : ‖σ y - σ x‖ < R)
      (hd : ∀ z, ‖z - σ x‖ < R → L.d.eval₂ (σ.comp ρ) z ≠ 0) :
    A.DiskConnected ρ σ x y
end Curves.Cover
end OAI.NumberTheory.Transcendence
end
end
end

namespace OAI.Exp
public def _m9 : Prop := ∀ (X : Type) [OAI.NumberTheory.Transcendence.Groups.Preaffine X] (s : Set X), OAI.NumberTheory.Transcendence.Groups.vanishingIdeal s = ⊥ ↔ OAI.NumberTheory.Transcendence.Groups.zClosure s = Set.univ
end OAI.Exp

namespace OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.Exp._m9
def H2 : Prop := OAI.Exp._m1 → OAI.Exp._m2 → OAI.Exp._m3 → OAI.Exp._m4 → OAI.Exp._m5 → OAI.Exp._m6 → OAI.Exp._m7 → OAI.Exp._m8 → OAI.Exp._m9 → ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) → LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ

theorem main : H1 → H2 → OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 h1

end OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
