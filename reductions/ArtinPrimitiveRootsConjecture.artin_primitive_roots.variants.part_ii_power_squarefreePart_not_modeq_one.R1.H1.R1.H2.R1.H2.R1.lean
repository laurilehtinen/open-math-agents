import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
This closed atomic reduction tree proves the open Extended Riemann Hypothesis leaf (`H1`)
of the landed Artin primitive root reduction by partitioning the 1,005-module (~7.06 MB)
pure-Mathlib ERH proof into 14 reductions and 15 leaf proofs (29 files, each <= 490 KB).
All `scl`, `pulse_bound`, and `generic_point` calls were replaced with direct pure Mathlib
proofs, and all disallowed `set_option`, `attribute`, `notation`, and `@[...]` directives
were replaced with plain Lean 4.33.1.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Below ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]
public def pPlaces (p : ℕ) : Finset (FinPlace K) :=
  (FinPlace.finite_resPrime K p).toFinset
variable {K}
@[simp] lemma mem_pPlaces {v : FinPlace K} {p : ℕ} :
    v ∈ pPlaces K p ↔ v.resPrime.val = p :=
  Set.Finite.mem_toFinset _
variable (K) in
lemma pPlaces_nonempty (p : ℕ) [Fact p.Prime] : (pPlaces K p).Nonempty := by
  let v : PPlace K p := Classical.ofNonempty
  exact ⟨v.1, mem_pPlaces.mpr v.2⟩
variable (K) in
lemma card_pPlaces_le (p : ℕ) [Fact p.Prime] : (pPlaces K p).card ≤ Module.finrank ℚ K := by
  rw [← Embeddings.card K (PadicAlgCl p), ← Finset.card_univ]
  refine Finset.card_le_card_of_surjOn (fun σ => (PPlace.ofEmb σ).val) fun v hv => ?_
  let w : PPlace K p := ⟨v, mem_pPlaces.mp hv⟩
  exact ⟨w.embedding, Finset.mem_univ _, congrArg Subtype.val w.ofEmb_embedding⟩
public def overPlaces (f : K →+* L) (S : Finset (FinPlace K)) : Finset (FinPlace L) :=
  (S.biUnion fun v => pPlaces L v.resPrime.val).filter fun w => w.comap f ∈ S
@[simp] lemma mem_overPlaces {f : K →+* L} {S : Finset (FinPlace K)} {w : FinPlace L} :
    w ∈ overPlaces f S ↔ w.comap f ∈ S := by
  rw [overPlaces, Finset.mem_filter, Finset.mem_biUnion]
  exact and_iff_right_of_imp fun h => ⟨_, h, by simp⟩
lemma overPlaces_mono (f : K →+* L) : Monotone (overPlaces f) := by
  intro S T h w
  rw [mem_overPlaces, mem_overPlaces]
  exact fun hw => h hw
@[simp] lemma overPlaces_pPlaces (f : K →+* L) (p : ℕ) :
    overPlaces f (pPlaces K p) = pPlaces L p := by
  ext
  simp
lemma card_overPlaces_le (f : K →+* L) (S : Finset (FinPlace K)) :
    (overPlaces f S).card ≤ S.card * Module.finrank ℚ L := by
  unfold overPlaces
  refine (Finset.card_filter_le ..).trans (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => ?_)
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  exact card_pPlaces_le L v.resPrime.val
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
public def IsFrob (v : FinPlace K) (g : Gal(K/ℚ)) : Prop :=
  v.e = 1 ∧ ∀ x : 𝓞 K, g • x - x ^ v.resPrime.val ∈ v.asIdeal
public def frobPlaces (g : Gal(K/ℚ)) (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (IsFrob · g)
theorem mem_frobPlaces {g : Gal(K/ℚ)} {p : Nat.Primes} {v : FinPlace K} :
    v ∈ frobPlaces g p ↔ v.resPrime = p ∧ IsFrob v g := by
  rw [frobPlaces, Finset.mem_filter, mem_pPlaces]
  exact and_congr_left fun _ => Nat.Primes.coe_nat_injective.eq_iff
public def mass (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ v ∈ frobPlaces g p, v.place.weight
public def primeWeight (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  mass g p * dLog p
variable (K)
public def Splits (p : Nat.Primes) : Prop :=
  ∀ v : FinPlace K, v.resPrime = p → v.deg = 1
public def FrobAnalytic : Prop :=
  ∀ g : Gal(K/ℚ), ∃ r : ℂ → ℂ, PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Places ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K]
open scoped Classical in
private def places (B : Band) (g : Gal(K/ℚ)) (x : ℝ) : Finset (FinPlace K) :=
  (B.primes x).biUnion (frobPlaces g)
private lemma of_mem {B : Band} {g : Gal(K/ℚ)} {x : ℝ} {v : FinPlace K}
    (hv : v ∈ places B g x) : v.resPrime ∈ B.primes x ∧ IsFrob v g := by
  classical
  obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨rfl, h⟩ := mem_frobPlaces.mp hv
  exact ⟨hp, h⟩
private lemma accounting (B : Band) (g : Gal(K/ℚ)) (x : ℝ)
    (tag : FinPlace K → ℕ) (n : ℕ) (h : ∀ v ∈ places B g x, tag v = n) :
    ∑ v ∈ places B g x, v.place.weight * (tag v * dLog v.resPrime)
      = n * B.weight x (primeWeight g) := by
  classical
  have dis : (B.primes x : Set Nat.Primes).PairwiseDisjoint (frobPlaces g) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hi hj =>
      hne ((mem_frobPlaces.mp hi).1.symm.trans (mem_frobPlaces.mp hj).1)
  rw [places, Finset.sum_biUnion dis, Band.weight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [primeWeight, mass, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [(mem_frobPlaces.mp hv).1, h v (Finset.mem_biUnion.mpr ⟨p, hp, hv⟩)]
  ring
lemma select_places (core boost : Band) (hd : Disjoint core.carrier boost.carrier)
    (g : Gal(K/ℚ)) (m : ℕ) (x : ℝ) :
    ∃ (D : Finset (FinPlace K)) (tag : FinPlace K → ℕ),
      (∑ v ∈ D, v.place.weight * (tag v * dLog v.resPrime)) =
        m * core.weight x (primeWeight g) + boost.weight x (primeWeight (1 : Gal(K/ℚ))) ∧
      ∀ v ∈ D,
        (tag v = m ∧ v.resPrime ∈ core.primes x ∧ IsFrob v g) ∨
        (tag v = 1 ∧ v.resPrime ∈ boost.primes x ∧ IsFrob v 1) := by
  classical
  let tag (v : FinPlace K) := if v ∈ places core g x then m else 1
  have dis : Disjoint (places core g x) (places boost 1 x) :=
    Finset.disjoint_left.mpr fun _ hv hv' => Set.disjoint_left.mp hd
      (core.mem_primes.mp (of_mem hv).1) (boost.mem_primes.mp (of_mem hv').1)
  have hm : ∀ v ∈ places core g x, tag v = m := fun _ hv => if_pos hv
  have h1 : ∀ v ∈ places boost 1 x, tag v = 1 :=
    fun _ hv => if_neg (Finset.disjoint_left.mp dis.symm hv)
  refine ⟨places core g x ∪ places boost 1 x, tag, ?_, ?_⟩
  · rw [Finset.sum_union dis, accounting _ _ _ _ _ hm, accounting _ _ _ _ _ h1,
      Nat.cast_one, one_mul]
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Or.inl ⟨hm v hv, of_mem hv⟩
    · exact Or.inr ⟨h1 v hv, of_mem hv⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter
open scoped Topology
public structure Chebotarev (K : Type*) [Field K] [NumberField K] : Prop where
  band (g : Gal(K/ℚ)) (B : Band) {c : ℝ} :
    c < B.logLength / Module.finrank ℚ K →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s (primeWeight g)
  auxPrime :
    ∀ᶠ m : ℝ in atTop, ∃ p : Nat.Primes,
      m ^ 2 ≤ Real.log p.val ∧ Real.log p.val ≤ 2 * m ^ 2 ∧ Splits K p
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
public def Scale.Excess {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    (s : Scale q P) (h : Gal(K/ℚ)) : Prop :=
  BandExcess s.b s.m q s.H s.core (Module.finrank ℚ K) (primeWeight h⁻¹)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Target ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter
public def PrimeTarget : Prop :=
  ¬ CriticalLine →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Chebotarev K ∧
        ∀ q : ℕ, q.Prime → ∃ (h : Gal(K/ℚ)) (P : ScaleParams),
          ∃ᶠ s in Scale.large q P, s.Excess h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Product ===
section
section
noncomputable section
open NumberField
open scoped Classical BigOperators
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]
lemma finsum_split {M : Type*} [AddCommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ v, f v = (∑ w : InfinitePlace K, f (inf w)) + ∑ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨u, h⟩
    cases h
  rw [← finsum_mem_univ f, ← he, finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finsum_mem_range inf_injective, finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]
lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx
lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]
end Place
open Function
section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}
lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))
lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl
lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))
lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)
end
namespace Emb
noncomputable local instance _linst_56f5_primes_fact_1 : ∀ (p : Nat.Primes), Fact (Nat.Prime ↑p) := @_root_.OAI.NumberTheory.Transcendence.Arith.primes_fact
public def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place
lemma place_none (σ : K →+* ℂ) : place ⟨none, σ⟩ = .inf (.mk σ) := rfl
lemma place_some (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val) :
    place ⟨some p, σ⟩ = (PPlace.ofEmb σ).place := rfl
@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)
@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)
lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)
lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff
lemma place_surjective : Surjective (place (K := K)) := by
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩
lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim
variable {E : Type*} [Field E]
lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp
lemma light_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ => f σ.place :=
  light_comp_place (RingHom.id K) f hf
variable [CharZero E] [Algebra.IsAlgebraic ℚ E]
lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)
lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)
lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf
end Emb
namespace Place
lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v
lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm
lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (if_neg (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh
lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)
lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm
lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b
lemma hasFiniteSupport_base {M : Type*} [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun v : Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b
lemma weighted_base (K : Type*) [Field K] [NumberField K]
    {f : Option Nat.Primes → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : Place K, v.weight * f v.base) = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v : Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K := K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          change (if _ then v.weight * _ else _) = _
          split <;> simp_all
       _ = _ := by rw [sum_weight_base, one_mul]
lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (if_neg h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl
lemma inv_finrank_le_weight (v : Place K) : (Module.finrank ℚ K : ℝ)⁻¹ ≤ v.weight := by
  rw [weight, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)
lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one
@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos
@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]
lemma sum_weight_inf (K : Type*) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (inf v).weight) = 1 := by
  have hf : HasFiniteSupport (fun w : Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (if_neg h)
  rw [← sum_weight_base K none, finsum_split hf]
  simp
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]
lemma mem_pPlaces_iff {v : FinPlace K} {p : Nat.Primes} :
    v ∈ pPlaces K p.val ↔ v.resPrime = p :=
  mem_pPlaces.trans Subtype.ext_iff.symm
lemma finsum_pPlaces (p : Nat.Primes) (F : Place K → ℝ)
    (hF : ∀ v, F v ≠ 0 → v.base = some p) :
    ∑ᶠ v, F v = ∑ v ∈ pPlaces K p.val, F (.fin v) := by
  rw [finsum_eq_sum_of_support_subset F (s := (pPlaces K p.val).image Place.fin),
    Finset.sum_image]
  · exact fun _ _ _ _ => Place.fin.inj
  · rintro (v|v) hv
    · cases hF _ hv
    · exact Finset.mem_image.mpr
        ⟨v, mem_pPlaces_iff.mpr (Option.some.inj (hF _ hv)), rfl⟩
variable (K) in
lemma sum_weight_pPlaces (p : Nat.Primes) :
    ∑ v ∈ pPlaces K p.val, v.place.weight = 1 := by
  rw [← Place.sum_weight_base K (some p), finsum_pPlaces p]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [if_pos (by simp [mem_pPlaces_iff.mp hv])]
  · intro v h
    exact of_not_not fun h' => h (if_neg h')
lemma weight_fiber (i : k →+* K) {p : Nat.Primes}
    (u : FinPlace k) (hu : u ∈ pPlaces k p.val) :
    ∑ v ∈ (pPlaces K p.val).filter (fun v => v.comap i = u), v.place.weight =
      u.place.weight := by
  rw [← Place.sum_weight_comap i u.place, finsum_pPlaces p, Finset.sum_filter]
  · simp [Place.comap_fin]
  · intro v h
    split at h
    · rename_i he
      rw [← Place.base_comap i, he]
      simp [mem_pPlaces_iff.mp hu]
    · contradiction
lemma weight_push (i : k →+* K) (p : Nat.Primes) (F : FinPlace k → ℂ) :
    ∑ v ∈ pPlaces K p.val, (v.place.weight : ℂ) * F (v.comap i) =
    ∑ u ∈ pPlaces k p.val, (u.place.weight : ℂ) * F u := by
  have hm : ∀ v ∈ pPlaces K p.val, v.comap i ∈ pPlaces k p.val := by simp
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← weight_fiber i u hu, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
lemma IsFrob.pow_smul_sub_mem {v : FinPlace K} {h : Gal(K/ℚ)}
    (hf : IsFrob v h⁻¹) (x : 𝓞 K) :
    (h • x) ^ v.resPrime.val - x ∈ v.asIdeal := by
  simpa using neg_mem (hf.2 (h • x))
lemma mass_nonneg (g : Gal(K/ℚ)) (p : Nat.Primes) : 0 ≤ mass g p :=
  Finset.sum_nonneg fun v _ => v.place.weight_pos.le
lemma mass_le_one (g : Gal(K/ℚ)) (p : Nat.Primes) : mass g p ≤ 1 := by
  rw [← sum_weight_pPlaces K p]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    fun v _ _ => v.place.weight_pos.le
lemma dLog_pos (p : Nat.Primes) : 0 < dLog p := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  exact mul_pos (div_pos (sub_pos.mpr hp) (by positivity)) (Real.log_pos hp)
lemma primeWeight_nonneg (g : Gal(K/ℚ)) (p : Nat.Primes) : 0 ≤ primeWeight g p :=
  mul_nonneg (mass_nonneg ..) (dLog_pos p).le
lemma primeWeight_le (g : Gal(K/ℚ)) (p : Nat.Primes) :
    primeWeight g p ≤ Real.log p.val / p.val := by
  refine (mul_le_of_le_one_left (dLog_pos p).le (mass_le_one g p)).trans ?_
  unfold dLog
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  field_simp
  nlinarith [Real.log_pos hp]
open Polynomial in
lemma pow_fixed_iff (v : FinPlace K) :
    (∀ x : 𝓞 K, x - x ^ v.resPrime.val ∈ v.asIdeal) ↔ v.f = 1 := by
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hc : Fintype.card (𝓞 K ⧸ v.asIdeal) = v.resPrime.val ^ v.f := by
    rw [← Nat.card_eq_fintype_card]
    exact v.absNorm_eq
  simp only [← Ideal.Quotient.eq, map_pow]
  constructor
  · intro h
    by_contra hf
    have hp := v.resPrime.property.one_lt
    have heq : (X : Polynomial (𝓞 K ⧸ v.asIdeal)) = X ^ v.resPrime.val := by
      refine eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id ?_ ?_
      · intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        simpa using h x
      · rw [hc, natDegree_X, natDegree_X_pow, max_eq_right hp.le]
        simpa using Nat.pow_lt_pow_right hp
          (lt_of_le_of_ne v.f_pos (Ne.symm hf) : 1 < v.f)
    exact hp.ne (by simpa using congrArg natDegree heq)
  · intro h x
    rw [h, pow_one] at hc
    rw [← hc, FiniteField.pow_card]
lemma isFrob_one_iff (v : FinPlace K) :
    IsFrob v 1 ↔ v.deg = 1 := by
  simp [IsFrob, pow_fixed_iff, FinPlace.deg]
lemma Splits.exists_map {p : Nat.Primes} (h : Splits K p) :
    Nonempty (𝓞 K →+* ZMod p.val) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨v, hv⟩ := pPlaces_nonempty K p.val
  have he := mem_pPlaces_iff.mp hv
  have hf : v.f = 1 := (mul_eq_one.mp (h v he)).2
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hc : Fintype.card (𝓞 K ⧸ v.asIdeal) = p.val := by
    rw [← Nat.card_eq_fintype_card]
    change Ideal.absNorm v.asIdeal = _
    rw [v.absNorm_eq, hf, pow_one, he]
  exact ⟨(ZMod.ringEquivOfPrime _ p.property hc).symm.toRingHom.comp (Ideal.Quotient.mk _)⟩
variable [IsGalois ℚ K]
lemma deg_eq_of_resPrime {v w : FinPlace K}
    (h : v.resPrime = w.resPrime) :
    v.deg = w.deg := by
  have h' : v.asIdeal.under ℤ = w.asIdeal.under ℤ := by
    rw [v.under_int, w.under_int, h]
  unfold FinPlace.deg FinPlace.e FinPlace.f
  have e := fun v : FinPlace K =>
    Ideal.ramificationIdxIn_eq_ramificationIdx (v.asIdeal.under ℤ) v.asIdeal Gal(K/ℚ)
  have f := fun v : FinPlace K =>
    Ideal.inertiaDegIn_eq_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal Gal(K/ℚ)
  rw [← e v, ← f v, h', e w, f w]
lemma splits_iff_deg {p : Nat.Primes} {v : FinPlace K} (hv : v.resPrime = p) :
    Splits K p ↔ v.deg = 1 :=
  ⟨fun h => h v hv, fun h _ hw => (deg_eq_of_resPrime (hw.trans hv.symm)).trans h⟩
variable (K)
lemma mass_one (p : Nat.Primes) :
    mass (1 : Gal(K/ℚ)) p = if Splits K p then 1 else 0 := by
  rw [mass, frobPlaces, Finset.sum_filter]
  rw [← sum_weight_pPlaces K p, Finset.ite_sum_zero]
  exact Finset.sum_congr rfl fun v hv => by
    simp only [isFrob_one_iff, splits_iff_deg (mem_pPlaces_iff.mp hv)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
theorem Good.height_scale [Laws P] {g : P → V → ℝ} (hg : Good g)
    {E : P → ℝ} (hE : Light E) {x : V} (hx : x ≠ 0) :
    height (fun v x => exp (E v) * g v x) x = height g x + mean E := by
  have h v : log (exp (E v) * g v x) = log (g v x) + E v := by
    rw [log_mul (exp_pos _).ne' (hg.pos v hx).ne', log_exp, add_comm]
  unfold height
  simp_rw [h]
  exact mean_add (hg.light_log x) hE
theorem Good.height_le_add [Laws P] {g : P → V → ℝ} {h : P → W → ℝ}
    (hg : Good g) (hh : Good h)
    {E : P → ℝ} (hE : Light E) {x : V} (hx : x ≠ 0) {y : W}
    (hle : ∀ v, g v x ≤ exp (E v) * h v y) :
    height g x ≤ height h y + mean E :=
  (hg.hasMean_height x).le ((hh.hasMean_height y).add hE.hasMean)
    (fun v => log_le_of_le_exp_mul (hg.pos v hx) (hle v))
open Filter
variable [NumberField K]
theorem light_iff_eventually {f : Place K → ℝ} :
    Light f ↔ ∀ᶠ v in cofinite, f v = 0 := Iff.rfl
theorem Light.hasFiniteSupport {f : Place K → ℝ} (hf : Light f) :
    Function.HasFiniteSupport f := hf
theorem Light.hasSum {f : Place K → ℝ} (hf : Light f) :
    HasSum (fun v => v.weight * f v) (mean f) :=
  hasSum_finsum (hf.hasFiniteSupport.mul_right _)
public instance : Laws (Place K) where
  light_arch c := Place.finite_isInf.subset fun v hv =>
    of_not_not fun h => hv (arch_eq_zero h c)
  light_log x := Place.hasFiniteSupport_log x
  light_of_le {f g} hg h := light_iff_eventually.mpr
    ((light_iff_eventually.mp hg).mono fun v hv =>
      abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv, abs_zero])))
  light_add hf hg := hf.hasFiniteSupport.add hg.hasFiniteSupport
  light_mul c {_} hf := hf.hasFiniteSupport.mul_right (fun _ => c)
  mean_arch c := by
    rw [mean_place]
    refine Eq.trans ?_ ((congrArg (· * c) (Place.sum_weight_base K none)).trans (one_mul _))
    rw [finsum_mul]
    apply finsum_congr
    intro v
    by_cases h : v.base = none
    · rw [if_pos h, arch_eq h]
    · rw [if_neg h, arch_eq_zero h, mul_zero, zero_mul]
  product_formula := Place.product_formula
  mean_mono hf hg h := hasSum_le
    (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum
  mean_add hf hg := by
    simp only [mean_place, mul_add]
    exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
  mean_mul c {_} _ := by
    rw [mean_place, mean_place, mul_finsum]
    exact finsum_congr fun _ => mul_left_comm ..
theorem Light.eventually {f : Place K → ℝ} (hf : Light f) :
    ∀ᶠ v in cofinite, f v = 0 := hf
theorem exists_light_of_eventually {R : Place K → ℝ → Prop}
    (h : ∀ v, ∃ c, R v c) (he : ∀ᶠ v in cofinite, R v 0) :
    ∃ E, Light E ∧ ∀ v, R v (E v) := by
  choose c hc using h
  exact ⟨fun v => if R v 0 then 0 else c v, light_iff_eventually.mpr
    (he.mono fun v hv => if_pos hv), fun v => by beta_reduce; split <;> [assumption; exact hc v]⟩
theorem good_of_eventuallyEq {g h : Place K → V → ℝ}
    (hg : ∀ v, IsGauge v (g v)) (hh : Good h) (he : g =ᶠ[cofinite] h) : Good g where
  seminorm v := (hg v).toIsSeminorm
  upper x := by
    apply exists_light_of_eventually (R := fun v c => g v x ≤ exp c)
      (fun _ => ⟨_, le_exp_log _⟩)
    obtain ⟨E, hE, hbound⟩ := hh.upper x
    filter_upwards [he, hE.eventually] with v he' hE'
    rw [he', ← hE']
    exact hbound _
  lower f := by
    apply exists_light_of_eventually (R := fun v c => ∀ x, abv v (f x) ≤ exp c * g v x)
      (fun v => (hg v).bound_exp _)
    obtain ⟨E, hE, hbound⟩ := hh.lower f
    filter_upwards [he, hE.eventually] with v he' hE'
    rw [he', ← hE']
    exact hbound _
theorem Good.eventuallyEq [FiniteDimensional K V] {g h : Place K → V → ℝ}
    (hg : Good g) (hh : Good h) : g =ᶠ[cofinite] h := by
  obtain ⟨E, hE, he⟩ := hg.bound_map hh LinearMap.id
  obtain ⟨F, hF, hf⟩ := hh.bound_map hg LinearMap.id
  filter_upwards [hE.eventually, hF.eventually] with v he' hf'
  funext x
  exact le_antisymm (by simpa [hf'] using hf v x) (by simpa [he'] using he v x)
variable {ι : Type*} {v : Place K}
theorem isSeminorm_completion (v : Place K) : IsSeminorm v (fun x : v.Completion => ‖x‖) where
  nonneg := norm_nonneg
  add_le := norm_add_le
  smul a x := by rw [Algebra.smul_def, norm_mul, Place.norm_algebraMap, abv_place]
  nonarch hv := by
    have := v.isUltrametricDist hv
    exact IsUltrametricDist.isNonarchimedean_norm
variable [Fintype ι] [DecidableEq ι]
variable {g : V → ℝ}
theorem denseRange_evalMatrix (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) :
    DenseRange (evalMatrix (κ := ι) f) := by
  have h₁ : Function.Surjective (evalMatrix f b * ·) :=
    fun M => ⟨_, Matrix.mul_nonsing_inv_cancel_left _ M (isUnit_iff_ne_zero.mpr hd)⟩
  have h₂ : DenseRange (fun M : Matrix ι ι K => M.map (algebraMap K v.Completion)) := by
    exact DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => v.denseRange_algebraMap))
  have h := h₁.denseRange.comp h₂ (continuous_const.mul continuous_id)
  apply Dense.mono ?_ h
  rintro _ ⟨M, rfl⟩
  obtain ⟨x, rfl⟩ := b.toMatrixEquiv.surjective M
  exact ⟨x, (evalMatrix_mul b f x).symm⟩
theorem exists_basis_evalMatrix (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis ι K V, exp (-ε) < ‖(evalMatrix f a).det‖ ∧
      ∀ i j, ‖f i (a j)‖ ≤ exp (-w i) * exp (w j + ε) := by
  let U : Set (Matrix ι ι v.Completion) :=
    {M | exp (-ε) < ‖M.det‖ ∧ ∀ i j, ‖M i j‖ < exp (-w i) * exp (w j + ε)}
  have hop : IsOpen U := by
    simp only [U, Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_lt continuous_const continuous_id.matrix_det.norm).inter ?_
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_id.matrix_elem i j).norm continuous_const
  have hm : (1 : Matrix ι ι v.Completion) ∈ U := by
    refine ⟨by simpa, fun i j => ?_⟩
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, norm_one, ← exp_add, neg_add_cancel_left, one_lt_exp_iff]
      exact hε
    · rw [Matrix.one_apply_ne hij, norm_zero]
      positivity
  obtain ⟨x, hxdet, hx⟩ := (denseRange_evalMatrix b f hd).exists_mem_open hop ⟨1, hm⟩
  have hb : b.det x ≠ 0 := by
    intro h
    rw [← det_evalMatrix_mul b, h, map_zero, mul_zero, norm_zero] at hxdet
    exact (exp_pos _).not_gt hxdet
  obtain ⟨a, rfl⟩ := exists_basis_det b hb
  exact ⟨a, hxdet, fun i j => (hx i j).le⟩
theorem le_logDet_weighted
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x) :
    log ‖(evalMatrix f b).det‖ + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  tests_le_logDet (α := NormedField.toAbsoluteValue _)
    (isSeminorm_completion v) f w h b hd
theorem IsGauge.logDet_le_weighted (hg : IsGauge v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x (t : ℝ), 0 < t → (∀ i, ‖f i x‖ ≤ exp (-w i) * t) → g x ≤ t) :
    logDet v g b ≤ log ‖(evalMatrix f b).det‖ + (∑ i, w i) := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let δ := ε / (1 + Fintype.card ι)
  have hδ : 0 < δ := by unfold δ; positivity
  have eδ : δ * (1 + Fintype.card ι) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨a, ha, hf⟩ := exists_basis_evalMatrix b f hd w hδ
  have hdet := (le_log_iff_exp_le ((exp_pos _).trans ha)).mpr ha.le
  rw [← det_evalMatrix_mul b f a, norm_mul, Place.norm_algebraMap, ← abv_place,
    log_mul (norm_ne_zero_iff.mpr hd) (det_pos ..).ne'] at hdet
  have hu := hg.logDet_le_of_basis a (fun i => w i + δ)
    (fun i => h _ _ (exp_pos _) (fun j => hf j i))
  rw [hg.logDet_change b a, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hu
  linear_combination hu + hdet + eδ
theorem isGauge_of_weighted (hg : IsSeminorm v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x) : IsGauge v g := by
  let M := evalMatrix f b
  obtain ⟨c, hc⟩ := exists_exp_upper (fun ij : ι × ι => ‖M⁻¹ ij.1 ij.2‖ * exp (-w ij.2))
  refine isGauge_of_basis hg b (arch v (log (Fintype.card ι)) + c) (fun x i => ?_)
  have e : algebraMap K v.Completion (b.repr x i) = ∑ j, M⁻¹ i j * f j x := by
    have hmat := Matrix.nonsing_inv_mul_cancel_left M
      ((b.toMatrix (fun _ : Unit => x)).map (algebraMap K v.Completion))
      (isUnit_iff_ne_zero.mpr hd)
    unfold M at hmat
    rw [evalMatrix_mul] at hmat
    exact congrArg (fun N => N i ()) hmat.symm
  rw [abv_place, ← Place.norm_algebraMap, e, exp_add, mul_assoc]
  refine (isSeminorm_completion v).sum_bound' (mul_nonneg (exp_pos _).le (hg.nonneg _))
    (fun j => ?_)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (h x j) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc (i,j)) (hg.nonneg _)
theorem IsGauge.logDet_weighted (hg : IsGauge v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ) (c : ℝ)
    (hl : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x)
    (hu : ∀ x (t : ℝ), 0 < t → (∀ i, ‖f i x‖ ≤ exp (-w i) * t) → g x ≤ exp c * t) :
    logDet v g b - (log ‖(evalMatrix f b).det‖ + (∑ i, w i)) ∈
      Set.Icc (-(finrank K V * arch v (log (finrank K V)))) (finrank K V * c) := by
  constructor
  · linear_combination le_logDet_weighted b f hd w hl
  have h := (hg.scale (exp_pos (-c))).logDet_le_weighted b f hd w (by
    intro x t ht hx
    rw [exp_neg]
    exact (inv_mul_le_iff₀ (exp_pos _)).mpr (hu _ _ ht hx))
  rw [hg.logDet_scale] at h
  linear_combination h
universe u
theorem exists_roundBudget
    (s : Set (Place K)) (hs : s.Finite) :
    ∃ E, Light E ∧ (∀ v, 0 ≤ E v) ∧
      ∀ {X : Type u} (g : Place K → X → ℝ), (∀ v x, 0 ≤ g v x) →
        (∀ v ∉ s, ¬ v.IsInf → ∀ x, ∃ a : K, v.abv a = g v x) → Rounds g E := by
  let step : Place K → ℝ
    | .inf _ => 0
    | .fin w => log w.step
  let E := s.indicator step
  have hE : Light E := hs.subset (Set.support_indicator_subset ..)
  have hEn (v) : 0 ≤ E v := by
    by_cases hv : v ∈ s
    · rw [show E v = step v from Set.indicator_of_mem hv _]
      cases v with
      | inf => exact le_rfl
      | fin w => exact log_nonneg w.one_lt_step.le
    · simp [E, hv]
  refine ⟨E, hE, hEn, fun {_} g h0 hg => ⟨hE, hEn, fun v hv x => ?_⟩⟩
  by_cases hm : v ∈ s
  · rcases (h0 v x).eq_or_lt with e | e
    · exact ⟨0, by simp [← e]⟩
    cases v with
    | inf => exact (hv rfl).elim
    | fin w =>
      rw [show E _ = log w.step from Set.indicator_of_mem hm step, exp_log w.step_pos]
      obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow e w.one_lt_step
      obtain ⟨a, ha⟩ := w.exists_abv_eq_step_zpow (n+1)
      refine ⟨a, ?_⟩
      rw [Place.abv_fin, ha]
      refine ⟨h2.le, ?_⟩
      rw [zpow_add_one₀ w.step_pos.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left h1 w.step_pos.le
  · obtain ⟨a, ha⟩ := hg v hm hv x
    exact ⟨a, by simp [ha, E, hm]⟩
omit [Fintype ι] [DecidableEq ι] in
theorem sup_mem_value [Finite ι] (v : Place K) (x : ι → K) :
    ∃ a : K, v.abv a = sup v x := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, by simp [sup]⟩
  | inr h =>
    obtain ⟨i, hi⟩ := Finite.exists_max (fun j => v.abv (x j))
    exact ⟨x i, le_antisymm (le_sup v x i) (sup_le (v.abv.nonneg _) hi)⟩
theorem Good.eventually_mem_value [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) :
    ∀ᶠ v in cofinite, ∀ x, ∃ a : K, v.abv a = g v x := by
  filter_upwards [hg.eventuallyEq (good_repr (Module.finBasis K V))] with v hv x
  rw [hv]
  exact sup_mem_value _ _
theorem Good.exists_rounds [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) : ∃ E, Rounds g E := by
  obtain ⟨E, -, -, h⟩ := exists_roundBudget _ (eventually_cofinite.mp hg.eventually_mem_value)
  refine ⟨E, h g hg.nonneg (fun v hv _ => ?_)⟩
  exact of_not_not hv
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical
open Filter NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem finrank_pos : (0 : ℝ) < finrank ℚ K :=
  Nat.cast_pos.mpr Module.finrank_pos
theorem finrank_mul_mean {R : Place K → ℝ} (hR : Light R) :
    finrank ℚ K * mean R = (∑ w : InfinitePlace K, w.mult * R (.inf w)) +
      ∑ᶠ w : FinPlace K, w.deg * R (.fin w) := by
  have : finrank ℚ K * mean R = ∑ᶠ v : Place K, v.deg * R v := by
    rw [mean_place, mul_finsum]
    refine finsum_congr fun v => ?_
    rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ finrank_pos.ne']
  exact this.trans (Place.finsum_split (hR.hasFiniteSupport.mul_right _))
open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal
private theorem minkowskiBound_le (I : (FracIdeal K)ˣ) :
    (minkowskiBound K I).toReal ≤
      exp (log (FractionalIdeal.absNorm I.val) +
        |log (discr K)| + finrank ℚ K) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
    exp_add, exp_add, mixedEmbedding.finrank]
  refine mul_le_mul (mul_le_mul (le_exp_log _) ?_ (by positivity) (by positivity))
    ?_ (by positivity) (by positivity)
  · refine (mul_le_of_le_one_left (sqrt_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [log_sqrt (abs_nonneg _), log_abs]
    linarith [le_abs_self (log (discr K)), abs_nonneg (log (discr K))]
  · rw [← mul_one (finrank ℚ K : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1:ℝ)]) _
private theorem exp_le_volume (f : InfinitePlace K → ℝ) :
    exp (∑ w, w.mult * f w) ≤
      (volume (convexBodyLT K fun w => (exp (f w)).toNNReal)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp_rw [NNReal.coe_pow, Real.coe_toNNReal _ (exp_pos _).le, exp_sum, exp_nat_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor _)
theorem exists_small_scalar {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : |log (discr K)| / finrank ℚ K + 1 < mean R) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v) := by
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal (R := fun v => R (.fin v))
    (Place.eventually_iff_fin.mp hR.eventually)
    (fun v => hf (.fin v) (by simp))
  have h : (minkowskiBound K I).toReal <
      (volume (convexBodyLT K fun w => (exp (R (.inf w))).toNNReal)).toReal := by
    refine lt_of_lt_of_le ?_ (exp_le_volume (fun w => R (.inf w)))
    refine (minkowskiBound_le I).trans_lt (exp_lt_exp.mpr ?_)
    rw [hlog, finsum_neg_distrib]
    have hpos := finrank_pos (K := K)
    linear_combination ↑(finrank ℚ K) * hm + finrank_mul_mean hR -
      mul_div_cancel₀ |log (discr K)| hpos.ne'
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt K I
    (lt_of_not_ge (fun he => h.not_ge (ENNReal.toReal_mono (minkowskiBound_lt_top K I).ne he)))
  refine ⟨x, hx0, ?_⟩
  rintro (w | w)
  · exact le_trans (hx' w).le (Real.coe_toNNReal _ (exp_pos _).le).le
  · exact hI x hx w
variable (K) in
theorem exists_basis_spanLoss :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧
      ∀ w : InfinitePlace K, (∑ i, w (b i)) ≤ exp (spanLoss K + 1) := by
  have h := lt_add_one (spanLoss K)
  rw [spanLoss] at h
  refine Exists.elim (exists_lt_of_csInf_lt ?_ ((max_lt_iff.mp h).2))
    (fun t ⟨⟨_, b, hb, h'⟩, ht⟩ => ⟨b, hb, fun w => (h' w).trans (exp_le_exp.mpr ht.le)⟩)
  let e := (integralBasis K).indexEquiv (Module.finBasis ℚ K)
  let b := (integralBasis K).reindex e
  obtain ⟨c, hc⟩ := exists_exp_upper (fun w : InfinitePlace K => ∑ i, w (b i))
  refine ⟨max 0 c, le_max_left .., b, fun i => ?_,
    fun w => (hc w).trans (exp_le_exp.mpr (le_max_right ..))⟩
  rw [show b i = integralBasis K (e.symm i) from Basis.reindex_apply .., integralBasis_apply]
  exact (RingOfIntegers.basis K (e.symm i)).prop
theorem weak_approx_inf (c : InfinitePlace K → K) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) : ∃ x : K, ∀ w : InfinitePlace K, w (x - c w) < r w := by
  obtain ⟨x, hx⟩ := Place.weak_approx Place.inf_injective Set.finite_univ
    (fun w => algebraMap K _ (c w)) (ε := r) (fun w _ => hr w)
  refine ⟨x, fun w => ?_⟩
  have h := hx w trivial
  rwa [← map_sub, Place.norm_algebraMap] at h
private theorem floor_shift (q : ℚ) {t : ℝ} (ht : 1 ≤ t) (n : Fin (⌊t⌋₊+1)) :
    ‖((⌊q⌋+n : ℤ) : ℚ) - q‖ ≤ t := by
  change |((_ : ℚ) : ℝ)| ≤ _
  push_cast
  have hl : (⌊q⌋ : ℝ) ≤ q := by exact_mod_cast Int.floor_le q
  have hu : (q : ℝ) < ⌊q⌋ + 1 := by exact_mod_cast Int.lt_floor_add_one q
  have hn : (n : ℝ) ≤ t :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ n.isLt)).trans (Nat.floor_le (by linarith))
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem many_integral_near_inf (c : InfinitePlace K → K) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w (x - c w) ≤ exp (t + spanLoss K + 2) := by
  obtain ⟨b, hb, hw⟩ := exists_basis_spanLoss K
  obtain ⟨y, hy⟩ := weak_approx_inf c (fun _ => 1) (fun _ => one_pos)
  let Grid := Fin (finrank ℚ K) → Fin (⌊exp t⌋₊+1)
  let z (n : Grid) (i) : ℤ := ⌊b.repr y i⌋ + (n i)
  let x (n : Grid) := ∑ i, (z n i : ℚ) • b i
  have repr (n : Grid) (i) : b.repr (x n) i = z n i :=
    congrFun (b.repr_sum_self _) i
  have inj : Function.Injective x := by
    intro n m e
    funext i
    have : (z n i : ℚ) = z m i := by rw [← repr, e, repr]
    apply Fin.ext
    simpa [z] using this
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, exp_nat_mul]
    push_cast
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (exp_pos _).le Module.finrank_pos.ne'
  rintro _ hx
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
  constructor
  · apply IsIntegral.sum
    intro i _
    rw [Rat.smul_def, Rat.cast_intCast]
    exact (isIntegral_algebraMap).mul (hb i)
  intro w
  have h : w (x n - y) ≤ exp (t + (spanLoss K + 1)) := by
    rw [exp_add, ← b.sum_repr (x n - y)]
    refine le_trans (b := ∑ i, w _) (w.1.sum_le ..) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw w) (exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast, map_sub, Finsupp.sub_apply, repr]
    exact mul_le_mul_of_nonneg_right
      (floor_shift _ (one_le_exp ht) (n i)) (w.1.nonneg _)
  rw [← sub_add_sub_cancel (x n) y,
    show t + spanLoss K + 2 = t + (spanLoss K + 1) + 1 by ring, exp_add]
  refine le_trans (b := w (x n - y) + w (y - c w)) (w.1.add_le ..) ?_
  have h1 := one_le_exp (show 0 ≤ t + (spanLoss K + 1) by linarith [spanLoss_nonneg K])
  linear_combination h + (hy w).le + h1 + exp (t + (spanLoss K + 1)) * add_one_le_exp 1
theorem cover_fin {R : Place K → ℝ} (hR : Light R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1) :
    ∃ x : K, ∀ v, ¬ v.IsInf → v.abv (x - c v) ≤ exp (R v) := by
  have hc' : ∀ᶠ w : FinPlace K in cofinite,
      ‖algebraMap K w.place.Completion (c w.place)‖ ≤ 1 := by
    simp_rw [Place.norm_algebraMap]
    exact Place.eventually_iff_fin.mp hc
  obtain ⟨x, hx⟩ := FinPlace.strong_approx _ hc'
    (fun w => exp_pos (R (.fin w)))
    ((Place.eventually_iff_fin.mp hR.eventually).mono (fun w hw => one_le_exp hw.ge))
  refine ⟨x, ?_⟩
  rintro (w | w) h
  · exact (h rfl).elim
  · simpa only [← map_sub, Place.norm_algebraMap] using hx w
theorem cover_many {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hm : t + fieldLoss K - 50 ≤ mean R) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, ∀ v, v.abv (x - c v) ≤ exp (R v) := by
  let C := t + spanLoss K + 2
  have h := hR.hasMean.sub (hasMean_arch C)
  obtain ⟨a, ha0, ha⟩ := exists_small_scalar h.light
    (fun v hv => by rw [arch_eq_zero hv, sub_zero]; exact hf v hv)
    (by rw [h.eq]; unfold fieldLoss at hm; unfold C; linarith)
  obtain ⟨y, hy⟩ := cover_fin hR c hc
  obtain ⟨s, hcard, hs⟩ := many_integral_near_inf (fun w => (c (.inf w) - y) / a) ht
  have inj : Function.Injective (fun z => y + a * z) :=
    fun _ _ e => mul_left_cancel₀ ha0 (add_left_cancel e)
  refine ⟨s.image (fun z => y + a * z), by rw [Finset.card_image_of_injective _ inj]; exact hcard,
    fun x hx v => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  specialize ha v
  match v with
  | .inf w =>
    rw [arch_eq (show (Place.inf w).IsInf from rfl)] at ha
    have he (b : K) : y + a*z - b = a * (z - (b-y)/a) := by
      rw [mul_sub, mul_div_cancel₀ _ ha0]; abel
    rw [he, map_mul]
    refine (mul_le_mul ha ((hs z hz).2 w) (w.1.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, sub_add_cancel]
  | .fin w =>
    have hw : ¬ (Place.fin w).IsInf := by simp
    rw [arch_eq_zero hw, sub_zero] at ha
    rw [add_sub_right_comm]
    refine (w.isNonarchimedean ..).trans (max_le (hy _ hw) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _)
      ((FinPlace.isIntegral_iff z).mp (hs z hz).1 w)).trans ha
theorem cover_ne {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : fieldLoss K - 50 ≤ mean R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    (y : K) :
    ∃ a : K, a ≠ y ∧ ∀ v, v.abv (a - c v) ≤ exp (R v) := by
  obtain ⟨s, hcard, hs⟩ := cover_many hR hf c hc le_rfl (by rwa [zero_add])
  rw [mul_zero, exp_zero, Nat.one_lt_cast] at hcard
  obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp hcard
  rcases eq_or_ne x y with rfl | h
  · exact ⟨z, hxz.symm, hs z hz⟩
  · exact ⟨x, h, hs x hx⟩
theorem ScalarCover.assemblyStep : ScalarCover where
  cover hR hf hm c hc := cover_ne hR hf (by linarith) c
    ((show ∀ᶠ v in cofinite, c v = 0 from hc).mono (fun v hv => by simp [hv])) _
theorem finite_box {R : Place K → ℝ} (hR : Light R) :
    {x : K | ∀ v, v.abv x ≤ exp (R v)}.Finite := by
  have hf : Function.HasFiniteSupport (fun v : FinPlace K => -R (.fin v)) :=
    Place.eventually_iff_fin.mp hR.neg.eventually
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr
      (FinPlace.idealOfBox_ne_zero (fun v => -R (.fin v))))
  obtain ⟨C, hC⟩ := exists_exp_upper
    (fun w : InfinitePlace K => w a * exp (R (.inf w)))
  refine (Embeddings.finite_of_norm_le K ℂ (exp C)).of_injOn ?_ (mul_right_injective₀ ha0).injOn
  intro x hx
  refine ⟨(FinPlace.isIntegral_iff _).mpr (fun v => ?_), fun φ => ?_⟩
  · rw [map_mul]
    refine (mul_le_mul ((FinPlace.mem_idealOfBox hf _).mp ha v) (hx (.fin v))
      (v.abv.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, neg_add_cancel, exp_zero]
  · rw [map_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hx (.inf (.mk φ))) (norm_nonneg _)).trans (hC (.mk φ))
variable {V : Type*}
variable {g : Place K → V → ℝ} {E : Place K → ℝ}
theorem ball_mono : Monotone (ball g) :=
  fun _ _ h _ hx v => (hx v).trans (exp_le_exp.mpr (arch_mono v h))
theorem Rounds.mean_nonneg (h : Rounds g E) : 0 ≤ mean E :=
  hasMean_zero.le h.light.hasMean h.nonneg
variable [AddCommGroup V] [Module K V]
theorem Good.zero_mem_ball (hg : Good g) (t) : (0 : V) ∈ ball g t :=
  fun v => (hg.map_zero v).trans_le (exp_pos _).le
theorem Good.height_le_of_mem (hg : Good g) {x : V} {t : ℝ}
    (hx : x ∈ ball g t) (hne : x ≠ 0) : height g x ≤ t :=
  (hg.height_le hne (light_arch t) hx).trans_eq (mean_arch _)
theorem Good.finite [FiniteDimensional K V] (hg : Good g) (t : ℝ) :
    (ball g t).Finite := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, hl⟩ := hg.lower_finite b.coord
  refine (Set.Finite.pi' (fun _ => finite_box (hE.add (light_arch t)))).of_injOn
    ?_ b.equivFun.injective.injOn
  intro x hx i v
  rw [exp_add]
  exact (hl v x i).trans (mul_le_mul_of_nonneg_left (hx v) (exp_pos _).le)
theorem Good.card_pos [FiniteDimensional K V] (hg : Good g) (t : ℝ) :
    (0 : ℝ) < (ball g t).ncard :=
  Nat.cast_pos.mpr ((Set.ncard_pos (hg.finite t)).mpr ⟨_, hg.zero_mem_ball _⟩)
public def baseLoss (E : Place K → ℝ) : ℝ := fieldLoss K + mean E - 40
theorem Good.cover_smul (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t)
    (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    ∃ s : Finset K, exp (finrank ℚ K * (t - height g x - baseLoss E)) < s.card ∧
      ∀ a ∈ s, ∀ v, g v ((a - c v) • x) ≤ exp (arch v (t - 1)) := by
  have h (v) : ∃ r, log (g v x) ≤ r ∧ r ≤ log (g v x) + E v ∧
      (¬ v.IsInf → ∃ a, v.abv a = exp r) := by
    by_cases hv : v.IsInf
    · exact ⟨_, le_rfl, le_add_of_nonneg_right (hE.nonneg v), fun hf => absurd hv hf⟩
    obtain ⟨a, ha, ha'⟩ := hE.up v hv x
    have ha0 := (hg.pos v hx).trans_le ha
    exact ⟨_, log_le_log (hg.pos v hx) ha,
      log_le_of_le_exp_mul ha0 ha', fun _ => ⟨a, (exp_log ha0).symm⟩⟩
  choose r rl ru rf using h
  have hr : Light r := by
    rw [light_iff_eventually]
    filter_upwards [(hg.light_log x).eventually, hE.light.eventually] with v h₁ h₂
    linarith [rl v, ru v]
  have hR := (hasMean_arch (t - 1)).sub hr.hasMean
  have hr' := hr.hasMean.le ((hg.hasMean_height x).add hE.light.hasMean) ru
  obtain ⟨s, hcard, hs⟩ := cover_many hR.light
    (fun v hv => by
      obtain ⟨a, ha⟩ := rf v hv
      exact ⟨a⁻¹, by rw [map_inv₀, ha, arch_eq_zero hv, zero_sub, exp_neg]⟩)
    c ((show ∀ᶠ v in cofinite, c v = 0 from hc).mono (fun v hv => by simp [hv]))
    (show 0 ≤ t - height g x - baseLoss E by linarith)
    (by rw [hR.eq, baseLoss]; linarith)
  refine ⟨s, hcard, fun a ha v => ?_⟩
  rw [hg.smul]
  refine (mul_le_mul (hs a ha v)
    ((log_le_iff_le_exp (hg.pos v hx)).mp (rl v))
    (hg.nonneg v _) (exp_pos _).le).trans ?_
  rw [← exp_add, sub_add_cancel]
theorem Good.represent (hg : Good g) (hE : Rounds g E) (x : V) :
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, one_ne_zero, by rw [smul_zero]; exact hg.zero_mem_ball _⟩
  obtain ⟨s, hcard, hs⟩ := hg.cover_smul hE hx le_rfl _ (Function.hasFiniteSupport_zero)
  rw [add_sub_cancel_left, sub_self, mul_zero, exp_zero, Nat.one_lt_cast] at hcard
  obtain ⟨a, ha, hne⟩ := (Finset.one_lt_card_iff_nontrivial.mp hcard).exists_ne 0
  refine ⟨a, hne, ball_mono (a := height g x + baseLoss E - 1)
    (by unfold baseLoss; linarith) (fun v => ?_)⟩
  simpa using hs a ha v
theorem Good.discrete [FiniteDimensional K V] (hg : Good g) :
    DiscreteCost K Set.univ (height g) where
  span := Submodule.span_univ
  finite t := by
    obtain ⟨E, hE⟩ := hg.exists_rounds
    refine ((hg.finite (t + fieldLoss K + mean E)).image (height g)).subset ?_
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    obtain ⟨a, ha, ha'⟩ := hg.represent hE x
    exact ⟨_, ball_mono (by gcongr) ha', hg.height_smul ha x⟩
theorem exists_step_gap (w : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, r < t ∧ ∀ a, w.abv a < t → w.abv a ≤ r := by
  obtain ⟨i, hl, hu⟩ := exists_mem_Ico_zpow hr w.one_lt_step
  refine ⟨_, hu, fun a ha => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using hr.le
  rw [w.abv_eq_step ha0, zpow_lt_zpow_iff_right₀ w.one_lt_step, Int.lt_add_one_iff] at ha
  rw [w.abv_eq_step ha0]
  exact (zpow_right_mono₀ w.one_lt_step.le ha).trans hl
omit [NumberField K] in
theorem sub_of_mkQ_eq {x y z : V} (e : (K ∙ x).mkQ y = (K ∙ x).mkQ z) :
    ∃ a : K, a • x = y - z :=
  Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero (K ∙ x)).mp (by
    rw [← Submodule.mkQ_apply, map_sub, e, sub_self]))
theorem IsGauge.lift_eq_of_nonarch {x : V} {v : Place K} {f : V → ℝ} (hf : IsGauge v f)
    (hv : ¬ v.IsInf) (hx : x ≠ 0) (y : V ⧸ (K ∙ x)) :
    ∃ z, (K ∙ x).mkQ z = y ∧ f z = Gauge.quotient f (K ∙ x).mkQ y := by
  match v with
  | .inf _ => exact (hv rfl).elim
  | .fin w =>
    have hp := (K ∙ x).mkQ_surjective
    have hq := hf.quotient hp
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by rw [map_zero], by rw [hf.map_zero, hq.map_zero]⟩
    have hx' := hf.pos hx
    obtain ⟨t, ht, h⟩ := exists_step_gap w (div_pos (hq.pos hy) hx')
    obtain ⟨z, e, hzt⟩ := exists_lift_lt hp ((div_lt_iff₀ hx').mp ht)
    refine ⟨z, e, le_antisymm ?_ (by rw [← e]; exact hf.quotient_le ..)⟩
    by_contra! hz
    obtain ⟨u, e', hu⟩ := exists_lift_lt hp hz
    obtain ⟨a, ha⟩ := sub_of_mkQ_eq (e.trans e'.symm)
    have eaz : w.abv a * f x = f z := by
      rw [show w.abv a * f x = f (a • x) from (hf.smul ..).symm, ha, sub_eq_add_neg]
      refine le_antisymm ((hf.nonarch hv ..).trans
        (max_le le_rfl ((hf.map_neg _).trans_le hu.le))) ?_
      exact (le_max_iff.mp ((show f z = f (z + -u + u) by rw [neg_add_cancel_right]).trans_le
        (hf.nonarch hv ..))).resolve_right hu.not_ge
    have hle := (le_div_iff₀ hx').mp (h a ((mul_lt_mul_iff_left₀ hx').mp (eaz.trans_lt hzt)))
    exact hz.not_ge (eaz.symm.trans_le hle)
theorem Rounds.quotient_line (hE : Rounds g E) (hg : Good g) {x : V} (hx : x ≠ 0) :
    Rounds (fun v => quotient (g v) (K ∙ x).mkQ) E where
  light := hE.light
  nonneg := hE.nonneg
  up v hv y := by
    obtain ⟨z, -, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
    rw [← e]; exact hE.up v hv z
theorem Good.fiber_many (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r)
    {y : V ⧸ (K ∙ x)} (hy : y ∈ ball (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s) :
    ∃ u : Finset V, exp (finrank ℚ K * (t - height g x - baseLoss E)) ≤ u.card ∧
      ∀ z ∈ u, z ∈ ball g r ∧ (K ∙ x).mkQ z = y := by
  have hp := (K ∙ x).mkQ_surjective
  obtain ⟨z, hz⟩ := hp y
  let B (v : Place K) := exp (arch v s) + arch v (exp t / 2)
  have lift (v) : ∃ w, (K ∙ x).mkQ w = y ∧ g v w ≤ B v := by
    by_cases hv : IsArch v
    · obtain ⟨w, hw, h⟩ := exists_lift_lt hp (c := B v)
        ((hy v).trans_lt (lt_add_of_pos_right _ (by rw [arch_eq hv]; positivity)))
      exact ⟨w, hw, h.le⟩
    · obtain ⟨w, hw, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
      exact ⟨w, hw, e.trans_le ((hy v).trans (by simp [B, arch_eq_zero hv]))⟩
  choose a ha using (show ∀ v, ∃ a : K, g v (z + a • x) ≤ B v by
    intro v
    obtain ⟨w, hw, h⟩ := lift v
    obtain ⟨a, e⟩ := sub_of_mkQ_eq (hw.trans hz.symm)
    exact ⟨a, by rw [e, add_sub_cancel]; exact h⟩)
  let c (v) := if g v z ≤ B v then 0 else a v
  have hc (v) : g v (z + c v • x) ≤ B v := by
    unfold c; split
    · rwa [zero_smul, add_zero]
    · exact ha v
  have hcf : ∀ᶠ v in cofinite, c v = 0 := by
    obtain ⟨F, hF, h⟩ := hg.upper z
    filter_upwards [hF.eventually, (light_arch s).eventually,
      (light_arch (exp t / 2)).eventually] with v h1 h2 h3
    exact if_pos ((h v).trans (by simp [B, h1, h2, h3]))
  obtain ⟨u, hcard, hu⟩ := hg.cover_smul hE hx ht c hcf
  have inj : Function.Injective (fun b : K => z + b • x) :=
    fun _ _ h => smul_left_injective K hx (add_left_cancel h)
  refine ⟨u.image (fun b => z + b • x), by
    rw [Finset.card_image_of_injective _ inj]; exact hcard.le, ?_⟩
  intro w hw
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨fun v => ?_, ?_⟩
  · rw [show z + b • x = z + c v • x + (b - c v) • x by
      rw [sub_smul]; abel]
    by_cases hv : IsArch v
    · refine ((hg.seminorm v).add_le ..).trans
        ((add_le_add (hc v) (hu b hb v)).trans ?_)
      have hhalf : exp (t - 1) ≤ exp t / 2 := by
        rw [exp_sub]
        gcongr
        linarith [add_one_le_exp (1:ℝ)]
      simp only [B, arch_eq hv]
      linarith only [hr, hhalf]
    · exact ((hg.seminorm v).nonarch hv ..).trans
        ((max_le_max (hc v) (hu b hb v)).trans (by simp [B, arch_eq_zero hv]))
  · have : (K ∙ x).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_span_singleton_self _)
    rw [map_add, map_smul, this, smul_zero, add_zero, hz]
private theorem card_lower {X Y : Type*} [DecidableEq Y] {s : Set X} {u : Set Y}
    (hs : s.Finite) (hu : u.Finite) (f : X → Y) {C : ℝ}
    (h : ∀ y ∈ u, ∃ w : Finset X, C ≤ w.card ∧ ∀ x ∈ w, x ∈ s ∧ f x = y) :
    u.ncard * C ≤ s.ncard := by
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card u hu]
  calc
    _ = ∑ _ ∈ hu.toFinset, C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ hu.toFinset, ({x ∈ hs.toFinset | f x = y}.card : ℝ) := by
      refine Finset.sum_le_sum (fun y hy => ?_)
      obtain ⟨w, hw, hw'⟩ := h y (hu.mem_toFinset.mp hy)
      exact hw.trans (Nat.cast_le.mpr (Finset.card_le_card (fun x hx =>
        Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (hw' x hx).1, (hw' x hx).2⟩)))
    _ ≤ _ := by
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (Finset.card_filter_le ..)
public def logCount (g : Place K → V → ℝ) (t : ℝ) : ℝ :=
  log (ball g t).ncard / finrank ℚ K
variable [FiniteDimensional K V]
theorem Good.logCount_nonneg (hg : Good g) (t : ℝ) : 0 ≤ logCount g t :=
  div_nonneg (log_nonneg (by exact_mod_cast Nat.cast_pos.mp (hg.card_pos t))) finrank_pos.le
theorem Good.logCount_le_iff (hg : Good g) (t r : ℝ) :
    logCount g t ≤ r ↔ (ball g t).ncard ≤ exp (finrank ℚ K * r) := by
  rw [logCount, div_le_iff₀' finrank_pos, log_le_iff_le_exp (hg.card_pos t)]
theorem Good.le_logCount_iff (hg : Good g) (t r : ℝ) :
    r ≤ logCount g t ↔ exp (finrank ℚ K * r) ≤ (ball g t).ncard := by
  rw [logCount, le_div_iff₀' finrank_pos, le_log_iff_exp_le (hg.card_pos t)]
theorem Good.fiber_count (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r) :
    logCount (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s +
      (t - height g x - baseLoss E) ≤ logCount g r := by
  have hq := hg.quotient (K ∙ x).mkQ_surjective
  rw [hg.le_logCount_iff, mul_add, exp_add]
  exact (mul_le_mul_of_nonneg_right ((hq.le_logCount_iff s _).mp le_rfl)
    (exp_pos _).le).trans (card_lower (hg.finite r) (hq.finite s) (K ∙ x).mkQ
      (fun _ => hg.fiber_many hE hx ht hr))
theorem Good.eventually_le_logCount (hg : Good g) (hE : Rounds g E)
    {N : ℝ} (hN : finrank K V ≤ N) :
    ∀ᶠ t in atTop,
      finrank K V * (t - baseLoss E - log N) - cost g ≤
        logCount g (t + log (finrank K V + 1)) := by
  induction hr : finrank K V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases subsingleton_or_nontrivial V
    · refine Eventually.of_forall fun t => ?_
      rw [cost_subsingleton, ← hr, Module.finrank_zero_of_subsingleton,
        Nat.cast_zero, zero_mul, sub_zero]
      exact hg.logCount_nonneg _
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hq := hg.quotient (K ∙ x).mkQ_surjective
    have hE' := hE.quotient_line hg hx
    have h1 : finrank K (K ∙ x) = 1 := finrank_span_singleton hx
    have hn := (K ∙ x).finrank_quotient_add_finrank
    rw [h1] at hn
    have hN' : finrank K (V ⧸ (K ∙ x)) ≤ N :=
      le_trans (Nat.cast_le.mpr (by omega)) hN
    have ih' := ih _ (show finrank K (V ⧸ (K ∙ x)) < n by omega) hq hE' hN' rfl
    filter_upwards [ih', eventually_ge_atTop (height g x + baseLoss E)] with t hi ht
    let z : K ∙ x := ⟨x, Submodule.mem_span_singleton_self x⟩
    have hc := hg.le_cost_submodule_quotient (K ∙ x)
    rw [(hg.submodule _).cost_line h1 (show z ≠ 0 from fun h => hx (congrArg Subtype.val h)),
      h1, Nat.cast_one, one_mul] at hc
    change height g x + _ ≤ _ at hc
    rw [← hr, ← hn, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (hg.fiber_count hE hx ht (s := t + log (finrank K (V ⧸ (K ∙ x)) + 1))
      (by rw [exp_add, exp_add, exp_log (by positivity), exp_log (by positivity), mul_add _ _ 1,
        mul_one]; ring_nf; exact le_rfl))
    linear_combination hi + hc + log_le_log (Nat.cast_pos.mpr (by omega)) hN
theorem finrank_span_int {S : Set V} (hS : S.Finite)
    (W : Submodule K V) (h : S ⊆ W) :
    finrank ℤ (Submodule.span ℤ S) ≤ finrank K W * finrank ℚ K := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have := Module.Finite.span_of_finite ℤ hS
  let b := Module.finBasis ℤ (Submodule.span ℤ S)
  let f : Submodule.span ℤ S →ₗ[ℤ] W :=
    Submodule.inclusion (p' := W.restrictScalars ℤ) (Submodule.span_le.mpr h)
  have hf := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  let := Module.compHom W (algebraMap ℚ K)
  have : Module.Finite ℚ W := Module.Finite.trans K _
  rw [mul_comm, Module.finrank_mul_finrank, ← Fintype.card_fin (finrank ℤ _)]
  exact ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hf).fintype_card_le_finrank
theorem Good.finrank_ball (hg : Good g) (t) :
    finrank ℤ (Submodule.span ℤ (ball g t)) ≤
      finrank K (lowSpan K Set.univ (height g) t) * finrank ℚ K := by
  refine finrank_span_int (hg.finite t) _ (fun x hx => ?_)
  rcases eq_or_ne x 0 with rfl | h
  · exact Submodule.zero_mem _
  exact mem_lowSpan (Set.mem_univ _) (hg.height_le_of_mem hx h)
omit [FiniteDimensional K V] in
theorem Good.half (hg : Good g) (t) (x)
    (hx : x ∈ Submodule.span ℤ (ball g t)) (h : x + x ∈ ball g t) :
    x ∈ ball g (t - log 2) := by
  intro v
  by_cases hv : IsArch v
  · have h' := h v
    have h2 : abv v 2 = 2 := by
      match v with
      | .inf w =>
        change w 2 = _
        rw [← Rat.cast_ofNat, w.map_ratCast]; change |((2:ℚ):ℝ)| = 2; norm_num
      | .fin w => simp at hv
    rw [← two_smul K, hg.smul, h2, arch_eq hv] at h'
    rw [arch_eq hv, exp_sub, exp_log (by norm_num)]
    exact (le_div_iff₀' zero_lt_two).mpr h'
  · let S : AddSubgroup V :=
      { carrier := {x | g v x ≤ 1}
        zero_mem' := (hg.map_zero v).trans_le zero_le_one
        add_mem' := fun ha hb => ((hg.seminorm v).nonarch hv ..).trans (max_le ha hb)
        neg_mem' := fun ha => ((hg.seminorm v).map_neg _).trans_le ha }
    rw [arch_eq_zero hv, exp_zero]
    have hs : Submodule.span ℤ (ball g t) ≤ S.toIntSubmodule :=
      Submodule.span_le.mpr fun y hy =>
        (hy v).trans (by rw [arch_eq_zero hv, exp_zero])
    exact hs hx
public def profile (g : Place K → V → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (finrank K V), max 0 (t - minHeight g i)
theorem Good.bound (hg : Good g) (t) :
    ∀ (Y : Set V), Y.Finite → (∀ x ∈ Y, ∀ y ∈ Y, x - y ∈ ball g t) →
      Y.ncard ≤ exp (finrank ℚ K * profile g (t + log 2)) := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have hsplit := Parity.count (Finset.range (finrank K V)) (finrank ℚ K) (ball g)
    (fun s i => exp (s - minHeight g i)) (· - log 2)
    (fun s i => by
      rw [sub_right_comm, exp_sub, exp_log (by norm_num), mul_div_cancel₀ _ two_ne_zero])
    hg.finite hg.half (fun s => by
      simp only [one_le_exp_iff, sub_nonneg]
      rw [minHeight, hg.discrete.range_filter, Finset.card_range]
      exact hg.finrank_ball s) t
  intro Y hY h
  rw [exp_nat_mul, profile, exp_sum]
  refine (hsplit.ncard_le hY h).trans_eq (congrArg (· ^ finrank ℚ K)
    (Finset.prod_congr rfl (fun i _ => ?_)))
  rw [exp_monotone.map_max, exp_zero, add_comm t, add_sub_assoc, exp_add, exp_log (by norm_num)]
omit [FiniteDimensional K V] in
theorem profile_le {s t r : ℝ} (hr : 0 ≤ r) (h : s ≤ t + r) :
    profile g s ≤ profile g t + finrank K V * r := by
  have e : ∑ _ ∈ Finset.range (finrank K V), r = finrank K V * r := by simp
  rw [profile, profile, ← e, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => max_le
    (add_nonneg (le_max_left ..) hr)
    (le_trans (by linarith) (add_le_add_left (le_max_right ..) r))
theorem Good.logCount_le (hg : Good g) (t) :
    logCount g t ≤ profile g t + finrank K V * 2 := by
  have hlog : log 2 ≤ 1 := (log_le_iff_le_exp zero_lt_two).mpr (by linarith [add_one_le_exp (1:ℝ)])
  refine le_trans ?_ (profile_le (s := t + log 2 + log 2) zero_le_two (by linarith))
  refine (hg.logCount_le_iff ..).mpr (hg.bound _ _ (hg.finite t) ?_)
  intro x hx y hy v
  by_cases hv : IsArch v
  · refine ((hg.seminorm v).sub_le ..).trans ((add_le_add (hx v) (hy v)).trans ?_)
    rw [arch_eq hv, arch_eq hv, exp_add, exp_log (by norm_num), mul_two]
  · rw [sub_eq_add_neg, arch_eq_zero hv, ← arch_eq_zero hv t]
    exact ((hg.seminorm v).nonarch hv ..).trans
      (max_le (hx v) (((hg.seminorm v).map_neg y).trans_le (hy v)))
theorem Good.le_logCount (hg : Good g) (hE : Rounds g E) (t : ℝ) :
    profile g t ≤ logCount g (t + loss (finrank K V) E) := by
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  have h (i : Fin (finrank K V)) : ∃ u : Finset K,
      exp (finrank ℚ K * max 0 (t - minHeight g i)) ≤ u.card ∧
      ∀ a ∈ u, a • b i ∈ ball g (t + baseLoss E - 1) := by
    rw [show minHeight g i = _ from (he i).symm]
    rcases le_total t (height g (b i)) with hi | hi
    · rw [max_eq_left (sub_nonpos.mpr hi)]
      exact ⟨{0}, by simp, by simpa using hg.zero_mem_ball _⟩
    obtain ⟨u, hu, hu'⟩ := hg.cover_smul hE (b.ne_zero i)
      (t := t + baseLoss E) (by gcongr) _ Function.hasFiniteSupport_zero
    rw [add_sub_right_comm, add_sub_cancel_right] at hu
    rw [max_eq_right (sub_nonneg.mpr hi)]
    exact ⟨u, hu.le, fun a ha v => by simpa using hu' a ha v⟩
  choose u hu hu' using h
  rw [hg.le_logCount_iff, profile, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, exp_sum]
  refine prod_le_card_of_basis (hg.finite _) b (fun _ => (exp_pos _).le) u hu (fun a ha v => ?_)
  refine ((hg.seminorm v).sum_bound' (exp_pos _).le (fun i => hu' i _ (ha i) v)).trans ?_
  rw [← exp_add, exp_le_exp, ← arch_add, Fintype.card_fin]
  apply arch_mono
  have hlog : log (finrank K V) ≤ log (finrank K V + 1) := by
    rcases Nat.eq_zero_or_pos (finrank K V) with h | h
    · simp [h]
    exact log_le_log (by positivity) (by simp)
  unfold baseLoss loss
  linarith [log_natCast_nonneg (finrank K V)]
theorem Good.abs_logCount (hg : Good g) (hE : Rounds g E) (t : ℝ) :
    |logCount g t - profile g t| ≤ finrank K V * loss (finrank K V) E := by
  have hL : 2 ≤ loss (finrank K V) E := by
    unfold loss
    linarith [fieldLoss_ge K, hE.mean_nonneg, log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)]
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · exact (hg.logCount_le t).trans (by gcongr)
  · refine (profile_le (t := t - loss (finrank K V) E) (zero_le_two.trans hL)
      (by linarith)).trans (add_le_add ?_ le_rfl)
    simpa using hg.le_logCount hE (t - loss (finrank K V) E)
theorem Good.cost_le_sum_min (hg : Good g) :
    cost g ≤ ∑ i ∈ Finset.range (finrank K V), minHeight g i := by
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  rw [← Fin.sum_univ_eq_sum_range]
  exact (hg.cost_le_sum_height b).trans_eq (Finset.sum_congr rfl (fun i _ => he i))
theorem Good.sum_minHeight (hg : Good g) (hE : Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E) := by
  refine ⟨sub_nonneg.mpr hg.cost_le_sum_min, ?_⟩
  obtain ⟨C, hC⟩ := ((Finset.range (finrank K V)).finite_toSet.image (minHeight g)).bddAbove
  have hlog := log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)
  obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop C).and
    (hg.eventually_le_logCount hE (N := finrank K V + 1) (by simp))).exists
  have h' := h.trans (hg.logCount_le _)
  have he i (hi : i ∈ Finset.range (finrank K V)) :
      max 0 (t + log (finrank K V + 1) - minHeight g i) =
        t + log (finrank K V + 1) - minHeight g i :=
    max_eq_right (sub_nonneg.mpr ((hC ⟨i, hi, rfl⟩).trans
      (ht.trans (le_add_of_nonneg_right hlog))))
  rw [profile, Finset.sum_congr rfl he, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h'
  have he' : baseLoss E + 2 * log (finrank K V + 1) + 2 ≤ loss (finrank K V) E := by
    unfold baseLoss loss; linarith only [hlog]
  linear_combination h' + (finrank K V : ℝ) * he'
theorem MinkowskiLaws.assemblyStep : MinkowskiLaws where
  finite := Good.finite
  height_le hg := hg.height_le_of_mem
  represent hg := hg.represent
  discrete := Good.discrete
  sum_minHeight hg := hg.sum_minHeight
  log_count hg := hg.abs_logCount
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Budget ===
section
section
noncomputable section
open NumberField Function Filter
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
namespace Place
variable (v : Place K)
public def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)
lemma abvMax_nonneg (x : ι → K) : 0 ≤ v.abvMax x :=
  Real.iSup_nonneg (fun _ => v.abv.nonneg _)
@[simp] lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]
variable {x : ι → K}
lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i
lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr
lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)
lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩
lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))
lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))
lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)
lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]
lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i
lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])
lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm
lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]
lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring
end Place
lemma dvd_finprod {M : Type*} [CommMonoid M] {f : ι → M}
    (hf : HasFiniteMulSupport f) (i : ι) : f i ∣ ∏ᶠ j, f j := by
  by_cases hi : f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)
namespace FinPlace
variable (w : FinPlace K)
lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩
lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'
lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one)
end FinPlace
namespace Place
lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod fun _ _ => one_le_pow₀ (hR _)))
variable (v : Place K) {x : ι → K}
lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)
lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)
lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _
lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)
omit [Field K] [NumberField K] in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩
lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none
lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))
lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)
end Place
variable {x : ι → K}
namespace Emb
variable {E : Type*} [Field E]
lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
end Emb
lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Arithmetic ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open Real Filter NumberField
open OAI.NumberTheory.Transcendence.Arith Gauge
variable {K X : Type} [Field K] [NumberField K] [Finite X]
public def cost (K : Type) [Field K] [NumberField K] : ℝ :=
  |log (discr K)| / Module.finrank ℚ K + 1
theorem rescale {U : X → K} (hU : U ≠ 0)
    {r : Place K → ℝ} {μ : ℝ} (hr : HasMean r μ) (hμ : μ < -cost K)
    (hu : ∀ (v : FinPlace K) (x : X), v.abv (U x) ≤ exp (r (.fin v))) :
    ∃ c : K, c ≠ 0 ∧ (∀ x, IsIntegral ℤ ((c • U) x)) ∧
      ∀ w : InfinitePlace K, w c ≤ exp (-r (.inf w)) := by
  classical
  let R (v : Place K) := if v.IsInf then r v else log (v.abvMax U)
  have hR : Light R := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [Place.eventually_iff_fin.mp
      (Place.eventually_abvMax (Set.finite_range _) hU)] with v hv
    simp [R, hv]
  have pos (v : Place K) := v.abvMax_pos (Set.finite_range _) hU
  have hRle : mean R ≤ μ := hR.hasMean.le hr (by
    rintro (w | v)
    · simp [R]
    · simp only [R, Place.not_isInf_fin, ↓reduceIte]
      exact (log_le_iff_le_exp (pos _)).mpr (Place.abvMax_le _ (exp_pos _).le (hu v)))
  have hm : cost K < mean (fun v => -R v) := by rw [mean_neg hR]; linarith
  have hexp (v : Place K) (hv : ¬ v.IsInf) :
      exp (-R v) = (v.abvMax U)⁻¹ := by rw [exp_neg]; simp [R, hv, exp_log (pos v)]
  have hexact (v : Place K) (hv : ¬ v.IsInf) : ∃ a, v.abv a = exp (-R v) := by
    have : Nonempty X := (Function.ne_iff.mp hU).nonempty
    obtain ⟨x, hx⟩ := v.exists_eq_abvMax (Set.finite_range U)
    exact ⟨(U x)⁻¹, by rw [map_inv₀, hx, hexp v hv]⟩
  obtain ⟨c, hc, h⟩ := exists_small_scalar hR.neg hexact hm
  refine ⟨c, hc, fun x => ?_, fun w => by
    simpa [R, InfinitePlace.coe_apply] using h (.inf w)⟩
  rw [FinPlace.isIntegral_iff]
  intro v
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  have hv := h (.fin v)
  rw [hexp _ (by simp)] at hv
  exact (mul_le_mul hv (Place.le_abvMax _ (Set.finite_range U) x)
    (v.abv.nonneg _) (inv_nonneg.mpr (pos _).le)).trans (inv_mul_cancel₀ (pos _).ne').le
lemma abv_sum_le (v : FinPlace K) {ι : Type} {s : Finset ι} {f : ι → K} {r : ℝ}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp r) : v.abv (∑ i ∈ s, f i) ≤ exp r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using (exp_pos r).le
  · obtain ⟨i, hi, h'⟩ := v.isNonarchimedean.finset_image_add_of_nonempty f hs
    exact h'.trans (h i hi)
open scoped Classical in
private lemma cutoff {r : FinPlace K → ℝ} (hr : ∀ᶠ v in cofinite, r v = 0)
    (w : FinPlace K) (z : X → K) :
    ∃ d : K, ∀ v x, v.abv (((if v = w then 1 else 0) - d) * z x) ≤ exp (r v) := by
  let M (v : FinPlace K) := max 1 (v.place.abvMax z)
  let R v := exp (r v) / M v
  have hM v : 0 < M v := zero_lt_one.trans_le (le_max_left ..)
  have hR v : 0 < R v := div_pos (exp_pos _) (hM v)
  have event : ∀ᶠ v in cofinite, 1 ≤ R v := by
    filter_upwards [hr, Place.eventually_iff_fin.mp
      (Place.eventually_abvMax_le_one (Set.finite_range z))] with v hv hv'
    simp [R, M, hv, hv']
  obtain ⟨d, hone, hoff⟩ := FinPlace.integral_cutoff (Set.finite_singleton w)
    (fun v _ => hR v) hR event
  refine ⟨d, fun v x => ?_⟩
  rw [map_mul]
  have hx : v.abv (z x) ≤ M v :=
    (v.place.le_abvMax (Set.finite_range z) x).trans (le_max_right ..)
  refine (mul_le_mul_of_nonneg_left hx (v.abv.nonneg _)).trans ((le_div_iff₀ (hM v)).mp ?_)
  by_cases hv : v = w
  · rw [if_pos hv, ← neg_sub, map_neg_eq_map]
    exact (hone v hv).le
  · rw [if_neg hv, zero_sub, map_neg_eq_map]
    exact hoff v hv
lemma glue {s : Finset (FinPlace K)} {r : FinPlace K → ℝ} (hr : ∀ v ∉ s, r v = 0)
    {T : X → K} (hi : ∀ x, IsIntegral ℤ (T x)) {Z : s → X → K}
    (h : ∀ (w : s) x, w.val.abv ((T - Z w) x) ≤ exp (r w)) :
    ∃ d : s → K, ∀ v x, v.abv ((T - ∑ w, d w • Z w) x) ≤ exp (r v) := by
  classical
  have he := s.eventually_cofinite_notMem.mono hr
  choose d hd using fun w : s => cutoff he w (Z w)
  refine ⟨d, fun v x => ?_⟩
  rw [Pi.sub_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  let y := ∑ w : s, (if v = w then (1 : K) else 0) * Z w x
  rw [← sub_add_sub_cancel (T x) y]
  refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
  · by_cases hv : v ∈ s
    · have hy : y = Z ⟨v, hv⟩ x := by
        unfold y
        rw [Finset.sum_eq_single (⟨v, hv⟩ : s)]
        · simp
        · intro w _ hw
          rw [if_neg (fun e => hw (Subtype.ext e.symm)), zero_mul]
        · simp
      rw [hy]
      exact h ⟨v, hv⟩ x
    · have hy : y = 0 := Finset.sum_eq_zero (fun w _ => by
        rw [if_neg (show v ≠ w from fun e => hv (e ▸ w.property)), zero_mul])
      rw [hy, sub_zero, hr v hv, exp_zero]
      exact (FinPlace.isIntegral_iff _).mp (hi x) v
  · unfold y
    rw [← Finset.sum_sub_distrib]
    exact abv_sum_le v fun w _ => by rw [← sub_mul]; exact hd w v x
lemma hasMean_of_support (s : Finset (FinPlace K))
    {r : Place K → ℝ} (hr : ∀ v ∉ s, r (.fin v) = 0) :
    HasMean r ((∑ v : s, v.val.place.weight * r (.fin v)) +
      ∑ w : InfinitePlace K, (Place.inf w).weight * r (.inf w)) := by
  have h : Light r := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    exact s.eventually_cofinite_notMem.mono hr
  refine ⟨h, ?_⟩
  have hs : Function.HasFiniteSupport fun v => v.weight * r v :=
    h.hasFiniteSupport.mul_right _
  rw [mean_place, Place.finsum_split hs, add_comm,
    finsum_eq_sum_of_support_subset _ (s := s), ← Finset.sum_attach]
  · rfl
  · intro v hv
    by_contra hv'
    exact hv (by simp only [hr v hv', mul_zero])
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Relative ===
section
noncomputable section
open NumberField Function Filter
namespace OAI.NumberTheory.Transcendence.Arith
variable {F K L M : Type*} [Field F] [NumberField F]
  [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
public instance [Algebra K L] : MulAction Gal(L/K) (Place L) where
  smul g := comap (g.symm : L →+* L)
  one_smul := comap_id
  mul_smul g k w := comap_comp w (k.symm : L →+* L) (g.symm : L →+* L)
omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : Place L) :
    g • w = w.comap (g.symm : L →+* L) := rfl
end Place
namespace FinPlace
public instance [Algebra K L] : MulAction Gal(L/K) (FinPlace L) where
  smul g := comap (g.symm : L →+* L)
  one_smul v := Place.fin.inj (one_smul Gal(L/K) (Place.fin v))
  mul_smul g k v := Place.fin.inj (mul_smul g k (Place.fin v))
omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : FinPlace L) :
    g • w = w.comap (g.symm : L →+* L) := rfl
public def relE (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.ramificationIdx (𝓞 K)
public def relF (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.inertiaDeg (𝓞 K)
end FinPlace
namespace Place
public def relDeg (i : K →+* L) (w : Place L) : ℕ := w.deg / (w.comap i).deg
public def algebraUnits (v : Place K) : Kˣ →* v.Completionˣ :=
  Units.map (algebraMap _ _).toMonoidHom
@[simp] lemma coe_algebraUnits (v : Place K) (x : Kˣ) :
    (v.algebraUnits x : v.Completion) = algebraMap K v.Completion x := rfl
variable {i : K →+* L} {v : Place K} {w : Place L}
public def mapUnits (h : w.comap i = v) : v.Completionˣ →* w.Completionˣ :=
  Units.map (map i h).toMonoidHom
public def normMap (h : w.comap i = v) : w.Completionˣ →* v.Completionˣ :=
  letI := mapAlgebra i h
  Units.map (Algebra.norm v.Completion)
end Place
namespace FinPlace
open Place
variable (v : FinPlace K)
public def ord (x : (fin v).Completionˣ) : ℤ := - (v.norm_eq_step x.ne_zero).choose
lemma norm_eq (x : (fin v).Completionˣ) : ‖(x : (fin v).Completion)‖ = v.step ^ (-v.ord x) :=
  neg_neg (v.norm_eq_step x.ne_zero).choose ▸ (v.norm_eq_step x.ne_zero).choose_spec
lemma ord_eq_iff (x : (fin v).Completionˣ) (n : ℤ) :
    v.ord x = n ↔ ‖(x : (fin v).Completion)‖ = v.step ^ (-n) := by
  rw [norm_eq, (zpow_right_strictMono₀ v.one_lt_step).injective.eq_iff, neg_inj]
@[simp] lemma ord_one : v.ord 1 = 0 := by simp [ord_eq_iff]
@[simp] lemma ord_mul (x y : (fin v).Completionˣ) : v.ord (x * y) = v.ord x + v.ord y := by
  rw [ord_eq_iff, Units.val_mul, norm_mul, norm_eq, norm_eq,
    ← zpow_add₀ v.step_pos.ne', neg_add]
public def ordHom : (fin v).Completionˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (v.ord x)
  map_one' := v.ord_one
  map_mul' := v.ord_mul
lemma ord_surjective : Surjective v.ord := by
  intro n
  obtain ⟨a, ha⟩ := v.exists_norm_eq_step_zpow (-n)
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zpow_pos v.step_pos _)
  exact ⟨Units.mk0 a ha0, (v.ord_eq_iff ..).mpr ha⟩
public def uniformizer : (fin v).Completionˣ := (v.ord_surjective 1).choose
@[simp] lemma ord_uniformizer : v.ord v.uniformizer = 1 := (v.ord_surjective 1).choose_spec
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas ===
section
noncomputable section
open NumberField Function Filter Topology
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}
public abbrev Above (i : K →+* L) (v : Place K) := {w // comap i w = v}
public instance (i : K →+* L) (v : Place K) : Fintype (Above i v) :=
  (finite_comap i v).fintype
public instance (i : K →+* L) (v : Place K) : Nonempty (Above i v) := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  exact ⟨w, hw⟩
lemma finrank_eq (h : w.comap i = v) :
    letI := mapAlgebra i h
    Module.finrank v.Completion w.Completion = w.relDeg i := by
  rw [relDeg, deg_eq_mul_finrank i h, h, Nat.mul_div_cancel_left _ v.deg_pos]
lemma deg_eq (h : w.comap i = v) : w.deg = v.deg * w.relDeg i := by
  rw [deg_eq_mul_finrank i h, finrank_eq h]
lemma relDeg_pos (i : K →+* L) (w : Place L) : 0 < w.relDeg i :=
  Nat.pos_of_mul_pos_left ((deg_eq (i := i) rfl (w := w)) ▸ w.deg_pos)
@[simp] lemma relDeg_id (v : Place K) : v.relDeg (RingHom.id K) = 1 := by
  rw [relDeg, comap_id, Nat.div_self v.deg_pos]
lemma relDeg_comp (i : K →+* L) (j : L →+* M) (u : Place M) :
    u.relDeg (j.comp i) = (u.comap j).relDeg i * u.relDeg j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).deg_pos
  rw [← deg_eq (i := j.comp i) rfl, u.comap_comp, ← mul_assoc, ← deg_eq (i := i) rfl,
    ← deg_eq (i := j) rfl]
lemma relDeg_equiv (e : K ≃+* L) (w : Place L) : w.relDeg e.toRingHom = 1 := by
  have := relDeg_comp e.symm.toRingHom e.toRingHom w
  rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id L from
    RingHom.ext e.apply_symm_apply, relDeg_id] at this
  exact Nat.eq_one_of_mul_eq_one_left this.symm
lemma sum_weight_above (i : K →+* L) (v : Place K) :
    ∑ w : Above i v, w.val.weight = v.weight := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp only [finsum_eq_if]
  exact sum_weight_comap i v
lemma mul_relDeg_weight [Algebra K L] (h : w.comap (algebraMap K L) = v) :
    w.relDeg (algebraMap K L) * v.weight = Module.finrank K L * w.weight := by
  have h1 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h2 : (Module.finrank K L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [weight, weight, deg_eq h, ← Module.finrank_mul_finrank ℚ K L]
  push_cast
  field_simp
lemma sum_relDeg (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : Place K) :
    ∑ w : Above (algebraMap K L) v, w.val.relDeg (algebraMap K L) = Module.finrank K L := by
  apply_fun (Nat.cast : ℕ → ℝ)
  · apply mul_right_cancel₀ v.weight_pos.ne'
    rw [Nat.cast_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun w _ => mul_relDeg_weight w.property).trans ?_
    rw [← Finset.mul_sum, sum_weight_above]
  · exact Nat.cast_injective
lemma denseRange_algebraUnits (v : Place K) : DenseRange v.algebraUnits := by
  intro x
  rw [mem_closure_iff]
  intro s hs hx
  obtain ⟨y, z, hz, he⟩ := v.denseRange_algebraMap.exists_mem_open
    (Units.isOpenMap_val _ hs) (Set.Nonempty.image _ ⟨x, hx⟩)
  have hy : y ≠ 0 := by
    rintro rfl
    exact z.ne_zero (he.trans (map_zero _))
  exact ⟨z, hz, Units.mk0 y hy, Units.ext he.symm⟩
lemma continuous_mapUnits (h : w.comap i = v) : Continuous (mapUnits h) :=
  Units.continuous_map (continuous_map i h)
@[simp] lemma coe_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    (mapUnits h x : w.Completion) = map i h x := rfl
lemma norm_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    ‖(mapUnits h x : w.Completion)‖ = ‖(x : v.Completion)‖ := norm_map i h x
lemma mapUnits_injective (h : w.comap i = v) : Injective (mapUnits h) :=
  fun _ _ he => Units.ext ((map i h).injective (congrArg Units.val he))
@[simp] lemma mapUnits_algebraUnits (h : w.comap i = v) (x : Kˣ) :
    mapUnits h (v.algebraUnits x) = w.algebraUnits (Units.map i.toMonoidHom x) :=
  Units.ext (map_algebraMap i h x)
lemma mapUnits_comp (h : w.comap i = v) (h' : u.comap j = w) (x : v.Completionˣ) :
    mapUnits (comap_comp_eq h h') x = mapUnits h' (mapUnits h x) :=
  Units.ext (map_comp_apply i j h h' x)
lemma mapUnits_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    mapUnits h = mapUnits h' := by subst k; rfl
@[simp] lemma mapUnits_id (v : Place K) (x : v.Completionˣ) :
    mapUnits v.comap_id x = x := Units.ext (DFunLike.congr_fun (map_id v) x.val)
lemma mapUnits_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x : v.Completionˣ) :
    mapUnits (comap_symm_eq e h) (mapUnits h x) = x :=
  Units.ext (map_symm_apply_apply e h x)
lemma coe_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    letI := mapAlgebra i h
    (normMap h x : v.Completion) = Algebra.norm v.Completion (x : w.Completion) := rfl
lemma normMap_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    normMap h (mapUnits h x) = x ^ w.relDeg i := by
  let := mapAlgebra i h
  apply Units.ext
  rw [← finrank_eq h]
  exact Algebra.norm_algebraMap x.val
lemma mapAlgebra_comp_tower (h : w.comap i = v) (h' : u.comap j = w) :
    letI := mapAlgebra i h
    letI := mapAlgebra j h'
    letI := mapAlgebra (j.comp i) (comap_comp_eq h h')
    IsScalarTower v.Completion w.Completion u.Completion := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  exact IsScalarTower.of_algebraMap_eq (map_comp_apply i j h h')
lemma normMap_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    normMap h = normMap h' := by subst k; rfl
lemma normMap_comp (h : w.comap i = v) (h' : u.comap j = w) (x : u.Completionˣ) :
    normMap (comap_comp_eq h h') x = normMap h (normMap h' x) := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  have := mapAlgebra_comp_tower h h'
  exact Units.ext Algebra.norm_norm.symm
@[simp] lemma normMap_id (v : Place K) (x : v.Completionˣ) :
    normMap v.comap_id x = x := by simpa using normMap_mapUnits v.comap_id x
lemma normMap_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    normMap h = mapUnits (comap_symm_eq e h) := by
  refine MonoidHom.ext fun x => ?_
  rw [← mapUnits_symm e.symm (comap_symm_eq e h) x]
  change normMap h (mapUnits h _) = mapUnits _ (mapUnits h _)
  rw [normMap_mapUnits, mapUnits_symm e, relDeg_equiv, pow_one]
lemma mapUnits_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    mapUnits h = normMap (comap_symm_eq e h) := (normMap_equiv e.symm _).symm
lemma normMap_mapEquiv {F : Type*} [Field F] [NumberField F]
    {k : M →+* F} {z : Place F} (e : K ≃+* M) (e' : L ≃+* F)
    (hi : w.comap i = v) (hk : z.comap k = u)
    (he : u.comap e.toRingHom = v) (he' : z.comap e'.toRingHom = w)
    (h : ∀ x, k (e x) = e' (i x)) (x : w.Completionˣ) :
    normMap hk (mapUnits he' x) = mapUnits he (normMap hi x) := by
  rw [mapUnits_equiv e', mapUnits_equiv e, ← normMap_comp, ← normMap_comp]
  refine DFunLike.congr_fun (normMap_congr (RingHom.ext fun y => ?_) _ _) x
  change e'.symm (k y) = i (e.symm y)
  apply e'.injective
  rw [← h, e'.apply_symm_apply, e.apply_symm_apply]
end Place
section norm
variable (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    {E : Type*} [NormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
omit [FiniteDimensional F E] in
lemma continuous_algebraNorm : Continuous (Algebra.norm F : E →* F) :=
  ContinuousLinearMap.continuous_det.comp (ContinuousLinearMap.mul F E).continuous
lemma norm_algebraNorm (x : E) : ‖Algebra.norm F x‖ = ‖x‖ ^ Module.finrank F E := by
  have lower (y : E) (h : Algebra.norm F y = 1) : 1 ≤ ‖y‖ := by
    by_contra! hy
    have t := ((continuous_algebraNorm F).tendsto _).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy)
    simp only [Function.comp_def, map_pow, h, one_pow, Algebra.norm_zero] at t
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)
  obtain rfl | hx := eq_or_ne x 0
  · rw [Algebra.norm_zero, norm_zero, norm_zero, zero_pow Module.finrank_pos.ne']
  let y := x ^ Module.finrank F E / algebraMap F E (Algebra.norm F x)
  have h0 : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hy : Algebra.norm F y = 1 := by
    dsimp only [y]
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv,
      Algebra.norm_algebraMap, map_pow, mul_inv_cancel₀ (pow_ne_zero _ h0)]
  have hy' := lower y⁻¹ (by rw [Algebra.norm_inv, hy, inv_one])
  rw [norm_inv, one_le_inv₀ (zero_lt_one.trans_le (lower y hy))] at hy'
  have hh := le_antisymm (lower y hy) hy'
  dsimp only [y] at hh
  rw [norm_div, norm_pow, norm_algebraMap', eq_div_iff (norm_ne_zero_iff.mpr h0), one_mul] at hh
  exact hh
end norm
namespace Place
variable {i : K →+* L} {v : Place K} {w : Place L}
lemma continuous_normMap (h : w.comap i = v) : Continuous (normMap h) := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  exact Units.continuous_map (continuous_algebraNorm _)
lemma norm_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    ‖(normMap h x : v.Completion)‖ = ‖(x : w.Completion)‖ ^ w.relDeg i := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  rw [← finrank_eq h]
  exact norm_algebraNorm _ x.val
end Place
namespace FinPlace
open Place
variable (v : FinPlace K)
lemma ord_inv (x : (fin v).Completionˣ) : v.ord x⁻¹ = -v.ord x :=
  map_inv v.ordHom x
lemma ord_pow (x : (fin v).Completionˣ) (n : ℕ) : v.ord (x ^ n) = n * v.ord x :=
  map_pow v.ordHom x n
lemma ord_zpow (x : (fin v).Completionˣ) (n : ℤ) : v.ord (x ^ n) = n * v.ord x :=
  map_zpow v.ordHom x n
lemma ord_div (x y : (fin v).Completionˣ) : v.ord (x / y) = v.ord x - v.ord y :=
  map_div v.ordHom x y
lemma ord_eq_zero_iff (x : (fin v).Completionˣ) :
    v.ord x = 0 ↔ ‖(x : (fin v).Completion)‖ = 1 := by simp [ord_eq_iff]
lemma ord_nonneg_iff (x : (fin v).Completionˣ) :
    0 ≤ v.ord x ↔ ‖(x : (fin v).Completion)‖ ≤ 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).le_iff_le,
    neg_nonpos]
lemma ord_pos_iff (x : (fin v).Completionˣ) :
    0 < v.ord x ↔ ‖(x : (fin v).Completion)‖ < 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).lt_iff_lt,
    neg_neg_iff_pos]
lemma continuous_ord : Continuous v.ord := by
  rw [continuous_def]
  intro s _
  rw [show v.ord ⁻¹' s = ⋃ n ∈ s, v.ord ⁻¹' {n} by ext; simp]
  apply isOpen_biUnion
  intro n _
  rw [show v.ord ⁻¹' {n} = Units.val ⁻¹' Metric.sphere 0 (v.step ^ (-n)) by
    ext x; simp [ord_eq_iff]]
  exact (IsUltrametricDist.isOpen_sphere _ (zpow_ne_zero _ v.step_pos.ne')).preimage
    Units.continuous_val
lemma continuous_ordHom : Continuous v.ordHom := v.continuous_ord
open scoped nonZeroDivisors in
lemma ord_algebraUnits (x : Kˣ) :
    v.ord ((fin v).algebraUnits x) =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x.val) := by
  rw [ord_eq_iff, coe_algebraUnits, Place.norm_algebraMap, abv_fin, ← radius_span]
  exact radius_eq _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
lemma norm_pow_deg (x : (fin v).Completionˣ) :
    ‖(x : (fin v).Completion)‖ ^ v.deg = (v.asIdeal.absNorm : ℝ) ^ (-v.ord x) := by
  rw [norm_eq, ← step_pow_deg]
  rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]
@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  Place.fin.inj (Place.comap_id (fin v))
variable {v} {w : FinPlace L} {i : K →+* L}
lemma comap_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  Place.fin.inj ((fin u).comap_comp j i)
omit [NumberField K] [NumberField L] in
lemma over_ (h : w.comap i = v) : (fin w).comap i = fin v := congrArg fin h
omit [NumberField K] [NumberField L] in
lemma liesOver_iff [Algebra K L] :
    w.asIdeal.LiesOver v.asIdeal ↔ w.comap (algebraMap K L) = v :=
  ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.1.symm,
   fun h => ⟨congrArg _ h.symm⟩⟩
omit [NumberField L] in
lemma e_eq (h : w.comap i = v) : w.e = v.e * w.relE i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.ramificationIdx_tower v.asIdeal w.asIdeal
lemma relE_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relE i :=
  Nat.pos_of_mul_pos_left ((e_eq (i := i) (w := w) rfl) ▸ w.e_pos)
omit [NumberField K] [NumberField L] in
lemma f_eq (h : w.comap i = v) : w.f = v.f * w.relF i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.inertiaDeg_tower v.asIdeal w.asIdeal
omit [NumberField K] in
lemma relF_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relF i :=
  Nat.pos_of_mul_pos_left ((f_eq (i := i) (w := w) rfl) ▸ w.f_pos)
lemma relDeg_fin (i : K →+* L) (w : FinPlace L) :
    (fin w).relDeg i = w.relE i * w.relF i := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap i).deg_pos
  rw [show (w.comap i).deg = (fin (w.comap i)).deg from rfl,
    ← Place.deg_eq (over_ (i := i) rfl), deg_fin, deg_fin, deg, deg,
    e_eq (i := i) rfl, f_eq (i := i) rfl]
  exact mul_mul_mul_comm ..
lemma step_pow_relE (h : w.comap i = v) : w.step ^ w.relE i = v.step := by
  apply pow_left_inj₀ (pow_nonneg w.step_pos.le _) v.step_pos.le v.e_pos.ne' |>.mp
  rw [← pow_mul', ← e_eq h, step_pow_e, step_pow_e, ← h, resPrime_comap]
lemma absNorm_relF (h : w.comap i = v) :
    w.asIdeal.absNorm = v.asIdeal.absNorm ^ w.relF i := by
  rw [absNorm_eq, absNorm_eq, ← pow_mul, ← f_eq h, ← h, resPrime_comap]
lemma ord_mapUnits (h : (fin w).comap i = fin v) (x : (fin v).Completionˣ) :
    w.ord (mapUnits h x) = w.relE i * v.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_mapUnits, norm_eq, ← mul_neg, zpow_mul, zpow_natCast,
    step_pow_relE he]
lemma ord_normMap (h : (fin w).comap i = fin v) (x : (fin w).Completionˣ) :
    v.ord (normMap h x) = w.relF i * w.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_normMap, norm_eq, relDeg_fin, ← zpow_natCast, ← zpow_mul',
    Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, step_pow_relE he, mul_neg]
lemma relE_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relE (j.comp i) = (u.comap j).relE i * u.relE j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).e_pos
  rw [← e_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← e_eq (i := i) rfl, ← e_eq (i := j) rfl]
lemma relE_equiv (e : K ≃+* L) (w : FinPlace L) : w.relE e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_right this
@[simp] lemma relE_id (v : FinPlace K) : v.relE (RingHom.id K) = 1 :=
  relE_equiv (.refl _) v
lemma relF_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relF (j.comp i) = (u.comap j).relF i * u.relF j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).f_pos
  rw [← f_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← f_eq (i := i) rfl, ← f_eq (i := j) rfl]
lemma relF_equiv (e : K ≃+* L) (w : FinPlace L) : w.relF e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_left this
@[simp] lemma relF_id (v : FinPlace K) : v.relF (RingHom.id K) = 1 :=
  relF_equiv (.refl _) v
lemma eventually_relE (i : K →+* L) : ∀ᶠ w : FinPlace L in cofinite, w.relE i = 1 := by
  let := i.toAlgebra
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ from differentIdeal_ne_bot)
  have hx' : (x : L) ≠ 0 := by exact_mod_cast hx0
  filter_upwards [eventually_iff_fin.mp (eventually_one hx')] with w hw
  have hunr : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    not_dvd_differentIdeal_iff.mp fun hd =>
      (w.abv_eq_one_iff x).mp hw ((Ideal.dvd_iff_le.mp hd) hx)
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
end FinPlace
namespace Place
lemma tendsto_comap (i : K →+* L) : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)
omit [NumberField K] [NumberField L] in
lemma eventually_above (i : K →+* L) {P : Place L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Above i v, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro v hv
  change ¬ ∀ w : Above i v, P w.val at hv
  obtain ⟨w, hw⟩ := not_forall.mp hv
  exact ⟨w.val, hw, w.property⟩
public def aboveComp (i : K →+* L) (j : L →+* M) (v : Place K) :
    Above (j.comp i) v ≃ Σ w : Above i v, Above j w.val where
  toFun u := ⟨⟨u.val.comap j, (comap_comp ..).symm.trans u.property⟩, u.val, rfl⟩
  invFun z := ⟨z.2.val, comap_comp_eq z.1.property z.2.property⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨w, _⟩, u, (h : u.comap j = w)⟩; subst w; rfl
public instance (e : K ≃+* L) (v : Place K) : Subsingleton (Above e.toRingHom v) where
  allEq w z := Subtype.ext
    ((comap_symm_eq e w.property).symm.trans (comap_symm_eq e z.property))
public instance (v : Place K) : Subsingleton (Above (RingHom.id K) v) :=
  inferInstanceAs (Subsingleton (Above (RingEquiv.refl K).toRingHom v))
variable [Algebra K L] (g : Gal(L/K)) (w : Place L)
omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  show (g⁻¹ • g • w) = w from inv_smul_smul ..
omit [NumberField K] in
lemma smul_eq_iff (z : Place L) :
    g • w = z ↔ z.comap (g : L →+* L) = w :=
  (eq_comm.trans (inv_smul_eq_iff ..).symm)
omit [NumberField K] in
@[simp] lemma base_smul : (g • w).base = w.base := base_comap ..
omit [NumberField K] in
@[simp] lemma deg_smul : (g • w).deg = w.deg := by
  rw [deg_eq (comap_smul_self g w)]
  exact (congrArg (w.deg * ·) (relDeg_equiv g.toRingEquiv _)).trans (mul_one _)
omit [NumberField K] in
@[simp] lemma weight_smul : (g • w).weight = w.weight := by simp [weight]
omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := abv_comap ..
omit [NumberField K] in
@[simp] lemma abv_smul_apply (x : L) : (g • w).abv (g x) = w.abv x := by
  simp [abv_smul]
@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  ext fun x => by simp [abv_smul]
@[simp] lemma relDeg_smul :
    (g • w).relDeg (algebraMap K L) = w.relDeg (algebraMap K L) := by simp [relDeg]
public instance (v : Place K) : MulAction Gal(L/K) (Above (algebraMap K L) v) where
  smul s z := ⟨s • z.val, (comap_smul _ _).trans z.property⟩
  one_smul _ := Subtype.ext (one_smul Gal(L/K) _)
  mul_smul s t _ := Subtype.ext (mul_smul s t _)
@[simp] lemma Above.val_smul {v : Place K} (z : Above (algebraMap K L) v) :
    (g • z).val = g • z.val := rfl
omit [NumberField K] in
lemma smul_fin (z : FinPlace L) : g • fin z = fin (g • z) := rfl
omit [NumberField K] in
lemma smul_inf (z : InfinitePlace L) : g • inf z = inf (g • z) := rfl
lemma normMap_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : y.Completionˣ) :
    normMap hz (mapUnits h x) = normMap hy x :=
  (normMap_mapEquiv (.refl K) g.toRingEquiv hy hz (comap_id v) h
    (fun a => (g.commutes a).symm) x).trans (mapUnits_id ..)
lemma mapUnits_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : v.Completionˣ) :
    mapUnits h (mapUnits hy x) = mapUnits hz x := by
  rw [← mapUnits_comp, mapUnits_congr (RingHom.ext g.commutes) _ hz]
end Place
namespace FinPlace
public abbrev Above (i : K →+* L) (v : FinPlace K) := {w // comap i w = v}
open Place
variable (i : K →+* L) (v : FinPlace K)
public def aboveEquiv : Above i v ≃ Place.Above i (fin v) :=
  Equiv.ofBijective (fun w => ⟨fin w.val, over_ w.property⟩)
    ⟨fun _ _ h => Subtype.ext (Place.fin.inj (congrArg Subtype.val h)), by
      rintro ⟨_ | z, h⟩
      · cases h
      · exact ⟨⟨z, Place.fin.inj h⟩, rfl⟩⟩
public instance : Fintype (Above i v) := Fintype.ofEquiv _ (aboveEquiv i v).symm
public instance : Nonempty (Above i v) := ⟨(aboveEquiv i v).symm (Classical.arbitrary _)⟩
lemma finite_comap : {w | comap i w = v}.Finite :=
  Set.finite_coe_iff.mp (inferInstanceAs (Finite (Above i v)))
lemma comap_surjective : Surjective (comap i) := fun _ =>
  ⟨_, (Classical.arbitrary (Above i _)).property⟩
lemma tendsto_comap : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)
omit [NumberField K] [NumberField L] in
lemma eventually_above {P : FinPlace L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ a : FinPlace K in cofinite, ∀ w : Above i a, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro a ha
  obtain ⟨w, hw⟩ := not_forall.mp ha
  exact ⟨w.val, hw, w.property⟩
variable [Algebra K L] (g : Gal(L/K)) (w : FinPlace L)
omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  Place.fin.inj (Place.comap_smul_self g (fin w))
@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  Place.fin.inj (Place.comap_smul g (fin w))
omit [NumberField K] in
@[simp] lemma resPrime_smul : (g • w).resPrime = w.resPrime := resPrime_comap ..
omit [NumberField K] in
@[simp] lemma e_smul : (g • w).e = w.e := by
  rw [e_eq (comap_smul_self g w)]
  exact (congrArg _ (relE_equiv g.toRingEquiv _)).trans (mul_one _)
@[simp] lemma relE_smul :
    (g • w).relE (algebraMap K L) = w.relE (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).e_pos
  rw [← e_eq (comap_smul g w), ← e_eq (i := algebraMap K L) rfl, e_smul]
omit [NumberField K] in
@[simp] lemma f_smul : (g • w).f = w.f := by
  rw [f_eq (comap_smul_self g w)]
  exact (congrArg _ (relF_equiv g.toRingEquiv _)).trans (mul_one _)
@[simp] lemma relF_smul :
    (g • w).relF (algebraMap K L) = w.relF (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).f_pos
  rw [← f_eq (comap_smul g w), ← f_eq (i := algebraMap K L) rfl, f_smul]
omit [NumberField K] in
@[simp] lemma absNorm_smul : (g • w).asIdeal.absNorm = w.asIdeal.absNorm := by
  simp [absNorm_eq]
omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := Place.abv_smul g (fin w) x
open scoped Pointwise in
omit [NumberField K] in
lemma asIdeal_smul : (g • w).asIdeal = g • w.asIdeal :=
  Ideal.ext fun _ => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.LocalGlobal ===
section
noncomputable section
open NumberField Function
open scoped Classical TensorProduct
namespace OAI.NumberTheory.Transcendence.Arith.Place
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    {v : Place K}
section
variable [Algebra K L]
public abbrev Above.algebra (w : Above (algebraMap K L) v) :
    NormedAlgebra v.Completion w.val.Completion :=
  mapAlgebra _ w.property
local instance _inst_above_alg (w : Above (algebraMap K L) v) : NormedAlgebra v.Completion w.val.Completion := Above.algebra w
lemma Above.finite (w : Above (algebraMap K L) v) :
    FiniteDimensional v.Completion w.val.Completion := mapAlgebra_finite _ w.property
local instance _inst_above_fin (w : Above (algebraMap K L) v) : FiniteDimensional v.Completion w.val.Completion := Above.finite w
public def Above.tensorMap (w : Above (algebraMap K L) v) :
    v.Completion ⊗[K] L →ₐ[v.Completion] w.val.Completion :=
  letI := w.val.subAlgebra K
  haveI := w.val.subAlgebra_tower K
  haveI := mapAlgebra_tower w.property
  Algebra.TensorProduct.lift (Algebra.ofId ..) (IsScalarTower.toAlgHom ..)
    (fun _ _ => Commute.all ..)
variable (L v)
public def tensorMap : v.Completion ⊗[K] L →ₐ[v.Completion]
    ((w : Above (algebraMap K L) v) → w.val.Completion) :=
  AlgHom.pi <| fun w => w.tensorMap
lemma tensorMap_tmul (x : v.Completion) (y : L) (w : Above (algebraMap K L) v) :
    tensorMap L v (x ⊗ₜ[K] y) w =
      map _ w.property x * algebraMap L w.val.Completion y := by
  change w.tensorMap (x ⊗ₜ[K] y) = _
  let := w.val.subAlgebra K
  have := w.val.subAlgebra_tower K
  have := mapAlgebra_tower w.property
  unfold Above.tensorMap
  rw [Algebra.TensorProduct.lift_tmul]
  rfl
lemma span_diagonal (S : Submodule v.Completion
    ((w : Above (algebraMap K L) v) → w.val.Completion))
    (h : ∀ x : L, algebraMap L _ x ∈ S) (y) : y ∈ S :=
  (denseRange_algebraMap_pi Subtype.val_injective).induction_on y
    S.closed_of_finiteDimensional h
lemma tensorMap_bijective : Bijective (tensorMap L v) := by
  let f := (tensorMap L v).toLinearMap
  have surj : Surjective f := by
    apply span_diagonal L v (LinearMap.range f)
    intro x
    refine ⟨1 ⊗ₜ[K] x, funext fun w => ?_⟩
    exact (tensorMap_tmul ..).trans (by rw [map_one, one_mul]; rfl)
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) ?_).mpr surj, surj⟩
  rw [Module.finrank_baseChange, Module.finrank_pi_fintype, ← sum_relDeg K L v]
  exact Finset.sum_congr rfl fun w _ => (finrank_eq w.property).symm
public def tensorEquiv : v.Completion ⊗[K] L ≃ₐ[v.Completion]
    ((w : Above (algebraMap K L) v) → w.val.Completion) :=
  AlgEquiv.ofBijective _ (tensorMap_bijective L v)
@[simp] lemma tensorEquiv_tmul (x : v.Completion) (y : L) (w : Above (algebraMap K L) v) :
    tensorEquiv L v (x ⊗ₜ[K] y) w =
      map _ w.property x * algebraMap L w.val.Completion y := tensorMap_tmul ..
variable (F : Type*) [Field F] [Algebra K F] [Algebra v.Completion F]
  [IsScalarTower K v.Completion F]
public def resEmb : (Σ w : Above (algebraMap K L) v, w.val.Completion →ₐ[v.Completion] F) →
    (L →ₐ[K] F)
  | ⟨w, σ⟩ =>
    letI := w.val.subAlgebra K
    haveI := w.val.subAlgebra_tower K
    haveI := mapAlgebra_tower w.property
    (σ.restrictScalars K).comp (IsScalarTower.toAlgHom ..)
@[simp] lemma resEmb_apply (w : Above (algebraMap K L) v)
    (σ : w.val.Completion →ₐ[v.Completion] F) (x : L) :
    resEmb L v F ⟨w,σ⟩ x = σ (algebraMap L w.val.Completion x) := rfl
lemma resEmb_injective : Injective (resEmb L v F) := by
  rintro ⟨w, σ⟩ ⟨z, τ⟩ h
  have he (y : (i : Above (algebraMap K L) v) → i.val.Completion) : σ (y w) = τ (y z) :=
    span_diagonal L v
      (LinearMap.eqLocus (σ.toLinearMap.comp (LinearMap.proj w))
        (τ.toLinearMap.comp (LinearMap.proj z))) (fun x => DFunLike.congr_fun h x) y
  have hw : z = w := by
    by_contra hne
    simpa [hne] using he (Pi.single w 1)
  subst z
  congr 1
  ext y
  simpa using he (Pi.single w y)
lemma resEmb_bijective [IsAlgClosed F] : Bijective (resEmb L v F) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨resEmb_injective .., ?_⟩
  rw [Fintype.card_sigma, AlgHom.card, ← sum_relDeg K L v]
  exact Finset.sum_congr rfl fun w _ => (AlgHom.card ..).trans (finrank_eq w.property)
variable {L}
lemma prod_norm (x : L) :
    ∏ w : Above (algebraMap K L) v,
      Algebra.norm v.Completion (algebraMap L w.val.Completion x) =
    algebraMap K v.Completion (Algebra.norm K x) := by
  let E := AlgebraicClosure v.Completion
  apply (algebraMap v.Completion E).injective
  rw [map_prod, ← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings K]
  simp_rw [Algebra.norm_eq_prod_embeddings v.Completion E]
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_bijective _ (resEmb_bijective ..) _ _ (by rintro ⟨w, σ⟩; rfl)
lemma sum_trace (x : L) :
    ∑ w : Above (algebraMap K L) v,
      Algebra.trace v.Completion _ (algebraMap L w.val.Completion x) =
    algebraMap K v.Completion (Algebra.trace K L x) := by
  let E := AlgebraicClosure v.Completion
  apply (algebraMap v.Completion E).injective
  rw [map_sum, ← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings E]
  simp_rw [trace_eq_sum_embeddings E]
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_bijective _ (resEmb_bijective ..) _ _ (by rintro ⟨w, σ⟩; rfl)
lemma prod_normMap (x : Lˣ) :
    ∏ w : Above (algebraMap K L) v, normMap w.property (w.val.algebraUnits x) =
    v.algebraUnits (Units.map (Algebra.norm K) x) := by
  apply Units.ext
  rw [Units.coe_prod]
  exact prod_norm v x.val
end
variable [Algebra K L]
section
local instance _inst_above_alg2 (w : Above (algebraMap K L) v) : NormedAlgebra v.Completion w.val.Completion := Above.algebra w
local instance _inst_above_fin2 (w : Above (algebraMap K L) v) : FiniteDimensional v.Completion w.val.Completion := Above.finite w
variable [IsGalois K L]
lemma map_prod_norm (w : Above (algebraMap K L) v)
    (x : (z : Above (algebraMap K L) v) → z.val.Completion) :
    map _ w.property (∏ z, Algebra.norm v.Completion (x z)) =
      ∏ g : Gal(L/K), map (v := (g⁻¹ • w).val) (g : L →+* L) (w := w.val) rfl (x (g⁻¹ • w)) := by
  refine (denseRange_algebraMap_pi Subtype.val_injective).induction_on x (isClosed_eq ?_ ?_) ?_
  · exact (continuous_map _ _).comp (continuous_finsetProd _ fun z _ =>
      (continuous_algebraNorm _).comp (continuous_apply z))
  · exact continuous_finsetProd _ fun _ _ =>
      (continuous_map _ _).comp (continuous_apply _)
  · intro y
    simp only [Pi.algebraMap_apply, prod_norm, map_algebraMap, Algebra.norm_eq_prod_automorphisms,
      map_prod]
    refine Finset.prod_congr rfl fun g _ => ?_
    exact (map_algebraMap (g : L →+* L) (v := (g⁻¹ • w).val) (w := w.val) rfl y).symm
lemma mapUnits_prod_normMap (w : Above (algebraMap K L) v)
    (x : (z : Above (algebraMap K L) v) → z.val.Completionˣ) :
    mapUnits w.property (∏ z, normMap z.property (x z)) =
      ∏ g : Gal(L/K), mapUnits
        (show w.val.comap (g : L →+* L) = (g⁻¹ • w).val from rfl) (x (g⁻¹ • w)) := by
  apply Units.ext
  rw [coe_mapUnits, Units.coe_prod, Units.coe_prod]
  exact map_prod_norm w fun z => (x z).val
lemma card_smul (w z : Above (algebraMap K L) v) :
    Nat.card {g : Gal(L/K) // g • z.val = w.val} = z.val.relDeg (algebraMap K L) := by
  have H := map_prod_norm w (fun y => if y = z then ((2:ℕ):_) else 1)
  simp only [apply_ite (Algebra.norm v.Completion), Algebra.norm_natCast, map_one,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true, finrank_eq z.property, map_pow, map_natCast] at H
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  apply (Nat.cast_injective (R := w.val.Completion))
  rw [Nat.cast_pow, Nat.cast_pow, H, ← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro g _
  have he : g • z.val = w.val ↔ g⁻¹ • w = z :=
    (show (g • z).val = w.val ↔ _ from
      Subtype.val_injective.eq_iff.trans (eq_comm.trans inv_smul_eq_iff.symm))
  simp only [he]
  split <;> simp only [map_natCast, map_one]
public instance : MulAction.IsPretransitive Gal(L/K) (Above (algebraMap K L) v) where
  exists_smul_eq z w := by
    have hpos : 0 < Nat.card {g : Gal(L/K) // g • z.val = w.val} :=
      (card_smul w z).symm ▸ relDeg_pos ..
    obtain ⟨⟨g,hg⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨g, Subtype.ext hg⟩
lemma exists_smul {y z : Place L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    ∃ g : Gal(L/K), g • y = z := by
  let v := z.comap (algebraMap K L)
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq Gal(L/K)
    (⟨y,h⟩ : Above (algebraMap K L) v) ⟨z,rfl⟩
  exact ⟨g, congrArg Subtype.val hg⟩
lemma relDeg_eq {y z : Place L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    y.relDeg (algebraMap K L) = z.relDeg (algebraMap K L) := by
  obtain ⟨g,rfl⟩ := exists_smul h
  simp
lemma card_above_mul_relDeg {z : Place L} (h : z.comap (algebraMap K L) = v) :
    Fintype.card (Above (algebraMap K L) v) * z.relDeg (algebraMap K L) =
    Module.finrank K L := by
  rw [← sum_relDeg K L v, ← Finset.card_univ, ← Finset.sum_const_nat]
  intro y _
  exact relDeg_eq (y.property.trans h.symm)
lemma range_normMap_eq {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v) :
    (normMap hy).range = (normMap hz).range := by
  suffices ∀ (u w : Place L) (hu : u.comap (algebraMap K L) = v)
      (hw : w.comap (algebraMap K L) = v), (normMap hu).range ≤ (normMap hw).range from
    le_antisymm (this ..) (this ..)
  intro u w hu hw
  obtain ⟨g,rfl⟩ := exists_smul (hu.trans hw.symm)
  rintro _ ⟨x,rfl⟩
  exact ⟨_, normMap_gal g hu hw (comap_smul_self ..) x⟩
end
open MulAction
variable {w : Place L} (h : w.comap (algebraMap K L) = v)
omit [NumberField K] in
lemma stabilizer_comap (g : stabilizer Gal(L/K) w) :
    w.comap (g.val : L →+* L) = w := (smul_eq_iff ..).mp g.property
public def stabilizerAlgEquiv (g : stabilizer Gal(L/K) w) :
    letI := mapAlgebra _ h
    Gal(w.Completion/v.Completion) :=
  letI := mapAlgebra _ h
  { mapEquiv g.val.toRingEquiv (stabilizer_comap g) with
    commutes' x := by
      change map _ (stabilizer_comap g) (map _ h x) = map _ h x
      rw [← map_comp_apply]
      have he : (g.val : L →+* L).comp (algebraMap K L) = algebraMap K L :=
        RingHom.ext g.val.commutes
      simp only [he] }
lemma stabilizerAlgEquiv_apply (g : stabilizer Gal(L/K) w) (x) :
    letI := mapAlgebra _ h
    stabilizerAlgEquiv h g x = map _ (stabilizer_comap g) x := rfl
public def stabilizerHom :
    letI := mapAlgebra _ h
    stabilizer Gal(L/K) w →* Gal(w.Completion/v.Completion) :=
  letI := mapAlgebra _ h
  { toFun := stabilizerAlgEquiv h
    map_one' := AlgEquiv.ext (fun x => by
      rw [stabilizerAlgEquiv_apply]
      change map _ w.comap_id x = x
      rw [map_id]; rfl)
    map_mul' g k := AlgEquiv.ext (map_comp_apply _ _ (stabilizer_comap k) (stabilizer_comap g)) }
lemma stabilizerHom_apply (g : stabilizer Gal(L/K) w) (x) :
    letI := mapAlgebra _ h
    stabilizerHom h g x = map _ (stabilizer_comap g) x := rfl
lemma stabilizerHom_injective :
    letI := mapAlgebra _ h
    Injective (stabilizerHom h) := by
  let := mapAlgebra _ h
  intro g k he
  refine Subtype.ext (AlgEquiv.ext fun x => ?_)
  have hx := DFunLike.congr_fun he (algebraMap L w.Completion x)
  rw [stabilizerHom_apply, stabilizerHom_apply, map_algebraMap, map_algebraMap] at hx
  exact (algebraMap L w.Completion).injective hx
variable [IsGalois K L]
lemma card_stabilizer (K : Type*) [Field K] [NumberField K]
    [Algebra K L] [IsGalois K L] (w : Place L) :
    Nat.card (stabilizer Gal(L/K) w) = w.relDeg (algebraMap K L) :=
  card_smul (K := K) ⟨w,rfl⟩ ⟨w,rfl⟩
lemma mapAlgebra_isGalois :
    letI := mapAlgebra _ h
    IsGalois v.Completion w.Completion := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  refine IsGalois.of_card_aut_eq_finrank _ _ (le_antisymm ?_ ?_)
  · rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  · rw [finrank_eq h, ← card_stabilizer]
    exact Nat.card_le_card_of_injective _ (stabilizerHom_injective h)
lemma stabilizerHom_bijective :
    letI := mapAlgebra _ h
    Bijective (stabilizerHom h) := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨stabilizerHom_injective h, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_stabilizer,
    IsGalois.card_aut_eq_finrank, finrank_eq h]
public def stabilizerEquiv :
    letI := mapAlgebra _ h
    stabilizer Gal(L/K) w ≃* Gal(w.Completion/v.Completion) :=
  letI := mapAlgebra _ h
  MulEquiv.ofBijective _ (stabilizerHom_bijective h)
lemma stabilizerEquiv_apply (g : stabilizer Gal(L/K) w) (x) :
    letI := mapAlgebra _ h
    stabilizerEquiv h g x = map _ (stabilizer_comap g) x := rfl
lemma mapUnits_normMap (x : w.Completionˣ) :
    mapUnits h (normMap h x) =
      ∏ g : stabilizer Gal(L/K) w, mapUnits (stabilizer_comap g) x := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  apply Units.ext
  rw [Units.coe_prod]
  change algebraMap v.Completion w.Completion (Algebra.norm _ _) = _
  rw [Algebra.norm_eq_prod_automorphisms]
  exact (Fintype.prod_equiv (stabilizerEquiv h).toEquiv _ _ (fun _ => rfl)).symm
lemma mem_range_map (x : w.Completion) :
    x ∈ Set.range (map _ h) ↔ ∀ g : stabilizer Gal(L/K) w, map _ (stabilizer_comap g) x = x := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  exact (IsGalois.mem_range_algebraMap_iff_fixed x).trans (stabilizerEquiv h).surjective.forall
lemma mem_range_mapUnits (x : w.Completionˣ) :
    x ∈ (mapUnits h).range ↔ ∀ g : stabilizer Gal(L/K) w,
      mapUnits (stabilizer_comap g) x = x := by
  simp only [Units.ext_iff, coe_mapUnits, ← mem_range_map h]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val,rfl⟩
  · rintro ⟨y,hy⟩
    exact ⟨Units.mk0 y (fun h0 => x.ne_zero (by rw [← hy, h0, map_zero])), Units.ext hy⟩
end OAI.NumberTheory.Transcendence.Arith.Place
namespace OAI.NumberTheory.Transcendence.Arith.FinPlace
open Place
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
lemma exists_smul {y z : FinPlace L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    ∃ g : Gal(L/K), g • y = z := by
  have hp : (fin y).comap _ = (fin z).comap _ := over_ h
  obtain ⟨g,hg⟩ := Place.exists_smul hp
  exact ⟨g, Place.fin.inj hg⟩
lemma card_above_mul_relDeg {w : FinPlace L} {v : FinPlace K}
    (h : w.comap (algebraMap K L) = v) :
    Fintype.card (Above (algebraMap K L) v) * (fin w).relDeg (algebraMap K L) =
    Module.finrank K L := by
  rw [Fintype.card_congr (aboveEquiv ..), Place.card_above_mul_relDeg (over_ h)]
end OAI.NumberTheory.Transcendence.Arith.FinPlace
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.BaseField ===
section
noncomputable section
open NumberField Function
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
section dimOne
variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
lemma algebraMap_surjective_of_dimOne (h : Module.finrank F E = 1) :
    Surjective (algebraMap F E) := by
  have : FiniteDimensional F E := FiniteDimensional.of_finrank_pos (by simp [h])
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Algebra.linearMap F E)
    ((Module.finrank_self F).trans h.symm)).mp (algebraMap F E).injective
lemma algebraMap_equivSelf (e : E ≃ₐ[F] F) (x : E) :
    algebraMap F E (e x) = x :=
  e.injective (e.commutes (e x))
end dimOne
namespace PPlace
open Place
variable {p : ℕ} [Fact p.Prime]
lemma map_commutes {v : PPlace K p} {w : PPlace L p}
    (i : K →+* L) (h : w.place.comap i = v.place) (x : ℚ_[p]) :
    Place.map _ h (algebraMap ℚ_[p] _ x) = algebraMap ℚ_[p] _ x :=
  map_commutes_of_dense (Padic.denseRange_ratCast p) i h x
lemma map_tower {v : PPlace K p} {w : PPlace L p}
    (i : K →+* L) (h : w.place.comap i = v.place) :
    letI := mapAlgebra i h
    IsScalarTower ℚ_[p] v.place.Completion w.place.Completion :=
  letI := mapAlgebra i h
  IsScalarTower.of_algebraMap_eq (fun x => (map_commutes i h x).symm)
variable (v : PPlace ℚ p)
public def ratEquiv : v.place.Completion ≃ₐ[ℚ_[p]] ℚ_[p] :=
  (AlgEquiv.ofBijective (Algebra.ofId ..)
    ⟨(algebraMap ℚ_[p] v.place.Completion).injective, algebraMap_surjective_of_dimOne _
      (v.finrank.trans v.place.rat_deg)⟩).symm
lemma ratEquiv_symm (x : ℚ_[p]) :
    v.ratEquiv.symm x = algebraMap ℚ_[p] _ x := rfl
@[simp] lemma norm_ratEquiv (x : v.place.Completion) :
    ‖v.ratEquiv x‖ = ‖x‖ := by
  rw [← norm_algebraMap' v.place.Completion, algebraMap_equivSelf]
lemma isometry_ratEquiv : Isometry v.ratEquiv :=
  AddMonoidHomClass.isometry_of_norm _ (norm_ratEquiv v)
@[simp] lemma ratEquiv_algebraMap (q : ℚ) :
    v.ratEquiv (algebraMap ℚ _ q) = q := by
  exact map_ratCast v.ratEquiv q
omit [Fact p.Prime] in
lemma rat_comap (w : PPlace L p) : w.place.comap (algebraMap ℚ L) = v.place :=
  (comap_eq_iff _).mp (Subsingleton.elim ..)
variable {v} {i : ℚ →+* L} {w : PPlace L p}
lemma map_rat (h : w.place.comap i = v.place) (x : v.place.Completion) :
    Place.map _ h x = algebraMap ℚ_[p] _ (v.ratEquiv x) := by
  rw [← map_commutes i h, algebraMap_equivSelf]
lemma ratEquiv_norm (h : w.place.comap i = v.place) (x : w.place.Completion) :
    letI := mapAlgebra _ h
    v.ratEquiv (Algebra.norm v.place.Completion x) = Algebra.norm ℚ_[p] x :=
  letI := mapAlgebra _ h
  Algebra.norm_eq_of_ringEquiv v.ratEquiv.toRingEquiv
    (RingHom.ext fun y => (map_rat h y).symm) x
lemma ratEquiv_trace (h : w.place.comap i = v.place) (x : w.place.Completion) :
    letI := mapAlgebra _ h
    v.ratEquiv (Algebra.trace v.place.Completion _ x) =
      Algebra.trace ℚ_[p] _ x :=
  letI := mapAlgebra _ h
  Algebra.trace_eq_of_ringEquiv v.ratEquiv.toRingEquiv
    (RingHom.ext fun y => (map_rat h y).symm) x
lemma ratEquiv_normMap (h : w.place.comap i = v.place) (x : w.place.Completionˣ) :
    v.ratEquiv (normMap h x).val = Algebra.norm ℚ_[p] x.val := ratEquiv_norm h x.val
variable (L v)
omit [Fact p.Prime] in
public def aboveRatEquiv : PPlace L p ≃ Above (algebraMap ℚ L) v.place :=
  Equiv.ofBijective (fun w => ⟨w.place, rat_comap v w⟩)
    ⟨fun _ _ he => place_injective (congrArg Subtype.val he), by
      rintro ⟨_ | y, h⟩
      · cases h
      · have hy : y.comap (algebraMap ℚ L) = v.val := Place.fin.inj h
        have hz : y.resPrime.val = p := by rw [← y.resPrime_comap (algebraMap ℚ L), hy, v.property]
        exact ⟨⟨y, hz⟩, rfl⟩⟩
variable (p) {L}
lemma prod_norm (x : L) :
    ∏ w : PPlace L p, Algebra.norm ℚ_[p] (algebraMap L w.place.Completion x) =
      (Algebra.norm ℚ x : ℚ_[p]) := by
  let u : PPlace ℚ p := Classical.arbitrary _
  erw [← ratEquiv_algebraMap u, ← Place.prod_norm u.place x, map_prod]
  exact Fintype.prod_equiv (aboveRatEquiv L u) _ _
    fun w => (ratEquiv_norm (rat_comap u w) _).symm
lemma sum_trace (x : L) :
    ∑ w : PPlace L p, Algebra.trace ℚ_[p] _ (algebraMap L w.place.Completion x) =
      (Algebra.trace ℚ L x : ℚ_[p]) := by
  let u : PPlace ℚ p := Classical.arbitrary _
  erw [← ratEquiv_algebraMap u, ← Place.sum_trace u.place x, map_sum]
  exact Fintype.sum_equiv (aboveRatEquiv L u) _ _
    fun w => (ratEquiv_trace (rat_comap u w) _).symm
end PPlace
namespace Place.Infinity
variable {v : InfinitePlace K} {w : InfinitePlace L} {i : K →+* L}
lemma map_tower (h : (inf w).comap i = inf v) :
    letI := mapAlgebra i h
    IsScalarTower ℝ (inf v).Completion (inf w).Completion :=
  letI := mapAlgebra i h
  IsScalarTower.of_algebraMap_eq (fun x => (map_commutes_real i h x).symm)
lemma map_real (hv : v.IsReal) (h : (inf w).comap i = inf v) (x) :
    map i h x = algebraMap ℝ _ (equivReal hv x) := by
  rw [← map_commutes_real i h, algebraMap_equivSelf]
lemma equivReal_norm (hv : v.IsReal) (h : (inf w).comap i = inf v)
    (x : (inf w).Completion) :
    letI := mapAlgebra _ h
    equivReal hv (Algebra.norm (inf v).Completion x) = Algebra.norm ℝ x :=
  letI := mapAlgebra _ h
  Algebra.norm_eq_of_ringEquiv (equivReal hv).toRingEquiv
    (RingHom.ext fun y => (map_real hv h y).symm) x
lemma equivReal_trace (hv : v.IsReal) (h : (inf w).comap i = inf v)
    (x : (inf w).Completion) :
    letI := mapAlgebra _ h
    equivReal hv (Algebra.trace (inf v).Completion _ x) = Algebra.trace ℝ _ x :=
  letI := mapAlgebra _ h
  Algebra.trace_eq_of_ringEquiv (equivReal hv).toRingEquiv
    (RingHom.ext fun y => (map_real hv h y).symm) x
lemma norm_isReal (hv : v.IsReal) (x : (inf v).Completion) :
    Algebra.norm ℝ x = equivReal hv x := by
  rw [← Algebra.norm_eq_of_algEquiv (equivReal hv), Algebra.norm_self]
  rfl
variable (v)
lemma norm_unit_ne (x : (inf v).Completionˣ) : Algebra.norm ℝ x.val ≠ 0 :=
  (Units.map (Algebra.norm ℝ) x).ne_zero
public def sign : (inf v).Completionˣ →* ℤˣ where
  toFun x := if 0 < Algebra.norm ℝ x.val then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul, map_mul, mul_pos_iff]
    rcases (norm_unit_ne v x).lt_or_gt with h | h <;>
      rcases (norm_unit_ne v y).lt_or_gt with g | g <;>
      simp [h,g, not_lt_of_ge h.le, not_lt_of_ge g.le]
lemma sign_eq_one (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ 0 < Algebra.norm ℝ x.val := by
  simp [sign]
lemma sign_eq_neg_one (x : (inf v).Completionˣ) :
    sign v x = -1 ↔ Algebra.norm ℝ x.val < 0 := by
  simp [sign, le_iff_lt_or_eq]
lemma isOpen_ker_sign : IsOpen ((sign v).ker : Set (inf v).Completionˣ) := by
  rw [show ((sign v).ker : Set (inf v).Completionˣ) = {x | 0 < Algebra.norm ℝ x.val} from
    Set.ext (sign_eq_one v)]
  exact isOpen_lt continuous_const ((continuous_algebraNorm ℝ).comp Units.continuous_val)
lemma continuous_sign : Continuous (sign v) := by
  apply continuous_of_continuousAt_one
  refine continuousAt_const (y := 1) |>.congr ?_
  filter_upwards [(isOpen_ker_sign v).mem_nhds ((sign v).ker.one_mem)] with x hx
  exact Eq.symm hx
lemma sign_sq (x : (inf v).Completionˣ) : sign v (x ^ 2) = 1 := by
  rw [map_pow]
  rcases Int.units_eq_one_or (sign v x) with h|h <;> simp [h]
lemma exists_path (x : (inf v).Completionˣ)
    (hx : ∀ hv : v.IsReal, 0 < equivReal hv x.val) :
    ∃ f : ℝ → (inf v).Completionˣ, Continuous f ∧ f 0 = 1 ∧ f 1 = x ∧
      ∀ a b, f (a+b) = f a * f b := by
  rcases v.isReal_or_isComplex with h|h
  · let e := equivReal h
    let r := Real.log (e x.val)
    have hr : Real.exp r = e x.val :=
      Real.exp_log (hx h)
    refine ⟨fun a => Units.mk0 (e.symm (Real.exp (a * r)))
      ((map_ne_zero_iff _ e.symm.injective).mpr (Real.exp_ne_zero _)), ?_, ?_, ?_, ?_⟩
    · exact Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
        (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
          (Real.continuous_exp.comp (continuous_id.mul continuous_const)))
    · ext; simp
    · ext; simp [hr]
    · intro a b; ext; simp [add_mul, Real.exp_add]
  · let e := equivComplex h
    let r := Complex.log (e x.val)
    have hr : Complex.exp r = e x.val :=
      Complex.exp_log ((map_ne_zero_iff e e.injective).mpr x.ne_zero)
    refine ⟨fun a => Units.mk0 (e.symm (Complex.exp ((a:ℂ) * r)))
      ((map_ne_zero_iff _ e.symm.injective).mpr (Complex.exp_ne_zero _)), ?_, ?_, ?_, ?_⟩
    · exact Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
        (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
    · ext; simp
    · ext; simp [hr]
    · intro a b; ext; simp [add_mul, Complex.exp_add]
lemma sign_eq_one_iff (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ ∀ hv : v.IsReal, 0 < equivReal hv x.val := by
  constructor
  · intro hx hv
    rw [← norm_isReal]
    exact (sign_eq_one ..).mp hx
  · intro hx
    obtain ⟨f, _, _, h1, hadd⟩ := exists_path v x hx
    rw [← h1, show (1:ℝ) = 1/2 + 1/2 by norm_num, hadd, ← sq, sign_sq]
lemma exists_pow (x : (inf v).Completionˣ) (hx : sign v x = 1) {n : ℕ} (hn : n ≠ 0) :
    ∃ y, y ^ n = x := by
  obtain ⟨f, _, h0, h1, hadd⟩ := exists_path v x ((sign_eq_one_iff ..).mp hx)
  have hp (a : ℝ) (k : ℕ) : f a ^ k = f (k * a) := by
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, hadd]
  exact ⟨f (n : ℝ)⁻¹, by rw [hp, mul_inv_cancel₀ (by exact_mod_cast hn), h1]⟩
lemma sign_square_iff (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ ∃ y, y ^ 2 = x :=
  ⟨fun hx => exists_pow v x hx (by decide), by rintro ⟨y,rfl⟩; exact sign_sq ..⟩
lemma sign_ker_le {H : Subgroup (inf v).Completionˣ} (hH : IsOpen (H : Set (inf v).Completionˣ)) :
    (sign v).ker ≤ H := by
  intro x hx
  obtain ⟨f, hc, h0, h1, _⟩ := exists_path v x ((sign_eq_one_iff ..).mp hx)
  exact (isPreconnected_range hc).subset_isClopen
    ⟨H.isClosed_of_isOpen hH, hH⟩ ⟨1, ⟨0,h0⟩, H.one_mem⟩ ⟨1, h1⟩
variable {v}
lemma sign_real (hv : v.IsReal) (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ 0 < equivReal hv x.val := by rw [sign_eq_one, norm_isReal hv]
lemma sign_neg_one (hv : v.IsReal) : sign v (-1) = -1 := by
  rw [sign_eq_neg_one, norm_isReal hv]; simp
lemma sign_surjective (hv : v.IsReal) : Surjective (sign v) := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1,map_one _⟩
  · exact ⟨-1, sign_neg_one hv⟩
lemma sign_complex (hv : v.IsComplex) (x : (inf v).Completionˣ) :
    sign v x = 1 :=
  (sign_eq_one_iff ..).mpr (fun h =>
    (InfinitePlace.not_isReal_iff_isComplex.mpr hv h).elim)
lemma sign_normMap (h : (inf w).comap i = inf v) (x : (inf w).Completionˣ) :
    sign v (normMap h x) = sign w x := by
  let := mapAlgebra i h
  have := map_tower h
  have he : Algebra.norm ℝ (normMap h x).val = Algebra.norm ℝ x.val :=
    Algebra.norm_norm (S := (inf v).Completion)
  simp [sign, he]
lemma sign_mapUnits (h : (inf w).comap i = inf v) (x : (inf v).Completionˣ) :
    sign w (mapUnits h x) = sign v x ^ (inf w).relDeg i := by
  rw [← sign_normMap h, normMap_mapUnits, map_pow]
lemma ker_sign_le_range (h : (inf w).comap i = inf v) :
    (sign v).ker ≤ (normMap h).range := by
  intro x hx
  obtain ⟨y, rfl⟩ := exists_pow v x hx ((inf w).relDeg_pos i).ne'
  exact ⟨_, normMap_mapUnits h y⟩
lemma range_normMap_complex (h : (inf w).comap i = inf v) (hw : w.IsComplex) :
    (normMap h).range = (sign v).ker := by
  refine le_antisymm ?_ (ker_sign_le_range h)
  rintro _ ⟨x,rfl⟩
  exact (sign_normMap h x).trans (sign_complex hw x)
omit [NumberField K] [NumberField L] in
lemma relDeg_inf (h : (inf w).comap i = inf v) :
    (inf w).relDeg i = if v.IsReal ∧ w.IsComplex then 2 else 1 := by
  rw [relDeg, h, deg_inf, deg_inf, InfinitePlace.mult, InfinitePlace.mult]
  by_cases hw : w.IsReal
  · have hv : v.IsReal := Place.inf.inj h ▸ hw.comap i
    simp [hw,hv,← InfinitePlace.not_isReal_iff_isComplex]
  · by_cases hv : v.IsReal <;> simp [hw,hv,← InfinitePlace.not_isReal_iff_isComplex]
lemma mem_range_normMap (h : (inf w).comap i = inf v) (x : (inf v).Completionˣ) :
    x ∈ (normMap h).range ↔ (w.IsComplex → sign v x = 1) := by
  by_cases hw : w.IsComplex
  · rw [range_normMap_complex h hw, imp_iff_right hw]; rfl
  · simp only [hw, false_implies, iff_true]
    exact ⟨mapUnits h x, by rw [normMap_mapUnits, relDeg_inf h, if_neg (by simp [hw]), pow_one]⟩
lemma exists_pow_iff {n : ℕ} (hn : n ≠ 0) (x : (inf v).Completionˣ) :
    (∃ y, y ^ n = x) ↔ (Even n → sign v x = 1) := by
  constructor
  · rintro ⟨y, rfl⟩ ⟨k,hk⟩
    rw [hk, ← mul_two, pow_mul, sign_sq]
  · intro hx
    rcases Nat.even_or_odd n with he | ho
    · exact exists_pow _ _ (hx he) hn
    · have hu : sign v (x / x ^ n) = 1 := by
        rw [map_div, map_pow]
        rcases Int.units_eq_one_or (sign v x) with h|h
        · rw [h, one_pow, div_self']
        · rw [h, ho.neg_one_pow, div_self']
      obtain ⟨y,hy⟩ := exists_pow _ _ hu hn
      exact ⟨y*x, by rw [mul_pow, hy, div_mul_cancel]⟩
lemma index_ker_sign (v : InfinitePlace K) :
    (sign v).ker.index = if v.IsReal then 2 else 1 := by
  split
  · rename_i hv
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (sign_surjective hv), Subgroup.card_top]
    simp
  · rename_i hv
    rw [show (sign v).ker = ⊤ from top_unique (fun x _ =>
      sign_complex (InfinitePlace.not_isReal_iff_isComplex.mp hv) x), Subgroup.index_top]
lemma index_range_normMap (h : (inf w).comap i = inf v) :
    (normMap h).range.index = (inf w).relDeg i := by
  rw [relDeg_inf h]
  by_cases hw : w.IsComplex
  · simp [hw, range_normMap_complex h hw, index_ker_sign]
  · have htop : (normMap h).range = ⊤ :=
      top_unique fun x _ => (mem_range_normMap h x).mpr (fun hc => (hw hc).elim)
    simp [htop, hw]
lemma isOpen_range_normMap (h : (inf w).comap i = inf v) :
    IsOpen ((normMap h).range : Set (inf v).Completionˣ) :=
  Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
    ((isOpen_ker_sign v).mem_nhds (sign v).ker.one_mem)
    (ker_sign_le_range h))
end Place.Infinity
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Residue ===
section
noncomputable section
open NumberField IsLocalRing
namespace OAI.NumberTheory.Transcendence.Arith
open Local
variable {K : Type*} [Field K] [NumberField K]
namespace FinPlace
variable (v : FinPlace K)
public def intHom : 𝓞 K →+* integers v.place.Completion :=
  ((algebraMap K v.place.Completion).comp (algebraMap (𝓞 K) K)).codRestrict _
    (fun x => mem_integers.mpr (by
      rw [RingHom.comp_apply, Place.norm_algebraMap]; exact abv_le_one v x))
@[simp] lemma coe_intHom (x : 𝓞 K) :
    (v.intHom x : v.place.Completion) = algebraMap K _ (x:K) := rfl
lemma norm_intHom (x : 𝓞 K) : ‖v.intHom x‖ = v.abv (x:K) :=
  v.place.norm_algebraMap x
lemma denseRange_intHom : DenseRange v.intHom :=
  fun y => Metric.mem_closure_iff.mpr fun _ h => by
    obtain ⟨x,hx⟩ := v.approx_integer y y.prop h
    exact ⟨_, ⟨x,rfl⟩, by rw [dist_comm, dist_eq_norm_sub]; exact hx⟩
public def red : 𝓞 K →+* res v.place.Completion :=
  (residue _).comp v.intHom
lemma red_surjective : Function.Surjective v.red := by
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  obtain ⟨z,hz⟩ := v.approx_integer x x.prop zero_lt_one
  exact ⟨z,residue_eq_iff_norm.mpr hz⟩
@[simp] lemma red_eq_zero (x : 𝓞 K) : v.red x = 0 ↔ x ∈ v.asIdeal := by
  rw [red, RingHom.comp_apply, residue_eq_zero_iff_norm, norm_intHom, abv_lt_one_iff]
lemma ker_red : RingHom.ker v.red = v.asIdeal :=
  Ideal.ext fun _ => red_eq_zero ..
public def residueEquiv : 𝓞 K ⧸ v.asIdeal ≃+* res v.place.Completion :=
  (Ideal.quotEquivOfEq v.ker_red.symm).trans
    (RingHom.quotientKerEquivOfSurjective v.red_surjective)
@[simp] lemma residueEquiv_mk (x : 𝓞 K) :
    v.residueEquiv (Ideal.Quotient.mk _ x) = v.red x := by
  rw [residueEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
lemma card_res : Nat.card (res v.place.Completion) = v.asIdeal.absNorm :=
  Nat.card_congr v.residueEquiv.toEquiv.symm
end FinPlace
lemma PPlace.card_res {p : ℕ} (v : PPlace K p) :
    Nat.card (res v.place.Completion) = v.val.asIdeal.absNorm :=
  v.val.card_res
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Places ===
section
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L]
public def places (S : Set Nat.Primes) : Set (Place K) :=
  {v | v.base.elim True (· ∈ S)}
variable {K} {S : Set Nat.Primes}
@[simp] lemma inf_mem_places (v : NumberField.InfinitePlace K) :
    Place.inf v ∈ places K S := trivial
@[simp] lemma fin_mem_places (v : FinPlace K) :
    Place.fin v ∈ places K S ↔ v.resPrime ∈ S := Iff.rfl
lemma Place.IsInf.mem_places {v : Place K} (hv : v.IsInf) : v ∈ places K S := by
  cases v <;> simp_all
@[simp] lemma comap_mem_places (f : K →+* L) (w : Place L) :
    w.comap f ∈ places K S ↔ w ∈ places L S := by simp [places]
lemma places_mono : Monotone (places K) := by
  rintro _ _ h (_|_) <;> simp
  exact fun hv ↦ h hv
lemma places_finite (h : S.Finite) : (places K S).Finite := by
  refine ((Place.finite_base K none).union
    (h.biUnion fun p _ ↦ Place.finite_base K (some p))).subset ?_
  rintro (_|v) hv
  · exact Or.inl rfl
  · exact Or.inr (Set.mem_biUnion hv rfl)
end OAI.NumberTheory.Transcendence.Arith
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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.Tauberian ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian
open Filter MeasureTheory FourierTransform
open scoped Topology ComplexConjugate SchwartzMap
public structure Pair where
  K : ℝ → ℝ
  g : ℝ → ℂ
  nn (t) : 0 ≤ K t
  int : Integrable K
  pos : 0 < ∫ t, K t
  cts : Continuous g
  cpt : HasCompactSupport g
  fourier (t) : 𝓕 g t = K t
theorem kernel : Nonempty Pair := by
  obtain ⟨b, _, bp, bc, br, b0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (x := (0 : ℝ)) univ_mem
  have cp := bp.comp_left Complex.ofReal_zero
  let h := cp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bc)
  have hp : HasCompactSupport (⇑h) := cp
  have hh (x) : h x = b x := rfl
  let j := fun x => h (-x)
  have jp : HasCompactSupport j := hp.comp_homeomorph (Homeomorph.neg ℝ)
  have jc : Continuous j := h.continuous.comp continuous_neg
  have ji : Integrable j := jc.integrable_of_hasCompactSupport jp
  have fj (t) : 𝓕 j t = conj (𝓕 (⇑h) t) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg_eq_self, ← integral_conj]
    simp [j, hh, smul_eq_mul, ← Complex.exp_conj, map_ofNat]
  let K (t) := ‖(𝓕 h) t‖ ^ 2
  have nn t : 0 ≤ K t := sq_nonneg _
  have hi : Integrable K := ((𝓕 h).memLp _ volume).integrable_norm_pow (by norm_num)
  refine ⟨K, convolution (⇑h) j (ContinuousLinearMap.mul ℂ ℂ) volume, nn, hi, ?_,
    jp.continuous_convolution_right _ h.integrable.locallyIntegrable jc,
    hp.convolution _ jp, ?_⟩
  · apply integral_pos_of_integrable_nonneg_nonzero ((𝓕 h).continuous.norm.pow 2) hi nn (x := 0)
    have hb : 0 < ∫ t, b t := integral_pos_of_integrable_nonneg_nonzero bc.continuous
      (bc.continuous.integrable_of_hasCompactSupport bp)
      (fun t => (br ⟨t, rfl⟩).1) (x := 0) (by rw [b0]; simp)
    have : (𝓕 h) 0 = ((∫ t, b t : ℝ) : ℂ) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
      simp [hh, integral_complex_ofReal]
    simp [K, this, hb.ne']
  · intro t
    rw [Real.fourier_mul_convolution_eq h.integrable ji, fj,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
theorem swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ x, 𝓕 f x * g x = ∫ y, f y * 𝓕 g y := by
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg)
public structure Data (f : ℝ → ℝ) (B : ℝ) (L : ℂ → ℂ) : Prop where
  meas : Measurable f
  bound (t) : |f t| ≤ B
  neg (t) : t < 0 → f t = 0
  cts : ContinuousOn L {s | 0 ≤ s.re}
  laplace (s : ℂ) : 0 < s.re →
    L s = ∫ t : ℝ, Complex.exp (-s * t) * f t
variable {f : ℝ → ℝ} {B : ℝ} {L : ℂ → ℂ} (d : Data f B L)
public def damp (f : ℝ → ℝ) (ε t : ℝ) := Complex.exp (-(ε:ℂ) * t) * f t
public def z (ε c y : ℝ) : ℂ := ε + 2 * Real.pi * Complex.I * (y / c : ℝ)
theorem z_cts (c : ℝ) : Continuous (fun p : ℝ × ℝ => z p.1 c p.2) := by
  unfold z
  fun_prop
theorem z_re (ε c y) : (z ε c y).re = ε := by simp [z, Complex.div_re]
namespace Data
include d
theorem Bnn : 0 ≤ B := (abs_nonneg _).trans (d.bound 0)
theorem damp_norm {ε} (h : 0 ≤ ε) (t : ℝ) : ‖damp f ε t‖ ≤ B := by
  by_cases ht : t < 0
  · simpa [damp, d.neg t ht] using d.Bnn
  rw [damp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (d.bound t)
  simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (not_lt.mp ht)
theorem damp_meas (ε) : Measurable (damp f ε) := by
  unfold damp
  have := d.meas
  fun_prop
theorem damp_int {ε} (h : 0 < ε) : Integrable (damp f ε) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) (-1)).integrable_indicator
    measurableSet_Ioi
  apply (hi.mul_const B).mono' (d.damp_meas _).aestronglyMeasurable
  filter_upwards with t
  by_cases ht : -1 < t
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
    rw [damp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left (d.bound t) (Real.exp_pos (-ε*t)).le
  · simp [damp, d.neg t (by linarith), ht]
theorem transformed {ε c : ℝ} (h : 0 < ε) (hc : c ≠ 0) (x y : ℝ) :
    𝓕 (fun t => damp f ε (x + c * t)) y =
    Complex.exp ((↑(-2 * Real.pi * y * (-(x/c))) : ℂ) * Complex.I) *
      ((|c⁻¹|:ℝ) • L (z ε c y)) := by
  rw [d.laplace _ (by rwa [z_re]), ← integral_add_left_eq_self _ x,
    ← Measure.integral_comp_mul_left, ← integral_const_mul,
    Real.fourier_real_eq_integral_exp_smul]
  congr with t
  rw [damp, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  suffices (↑(-2 * Real.pi * t * y) : ℂ) * Complex.I + -(ε:ℂ) * ↑(x+c*t) =
      (↑(-2 * Real.pi * y * (-(x/c))) : ℂ) * Complex.I + -z ε c y * ↑(x+c*t) by rw [this]
  unfold z
  push_cast
  have : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp
  ring
variable (p : Pair)
theorem prelimit {ε c : ℝ} (h : 0 < ε) (hc : c ≠ 0) (x : ℝ) :
    ∫ t, (p.K t : ℂ) * damp f ε (x + c*t) =
    𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z ε c y))) (-(x/c)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [← p.fourier]
  rw [swap (p.cts.integrable_of_hasCompactSupport p.cpt)
    (((d.damp_int h).comp_add_left x).comp_mul_left' hc)]
  congr with y
  rw [d.transformed h hc, smul_eq_mul, mul_left_comm]
theorem limit {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    ((∫ t, p.K t * f (x + c*t) : ℝ) : ℂ) =
    𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z 0 c y))) (-(x/c)) := by
  have hl : Tendsto (fun ε => ∫ t, (p.K t : ℂ) * damp f ε (x + c*t))
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t, p.K t * f (x + c*t) : ℝ) : ℂ)) := by
    rw [← integral_complex_ofReal]
    apply tendsto_integral_filter_of_dominated_convergence (fun t => p.K t * B)
    · exact Eventually.of_forall fun ε => (p.int.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
        ((d.damp_meas ε).comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε h
      filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nn t)]
      exact mul_le_mul_of_nonneg_left (d.damp_norm (le_of_lt h) _) (p.nn t)
    · exact p.int.mul_const B
    · filter_upwards with t
      have : ContinuousWithinAt (fun ε => (p.K t : ℂ) * damp f ε (x+c*t)) (Set.Ioi 0) 0 := by
        unfold damp
        fun_prop
      simpa [ContinuousWithinAt, damp] using this
  have hr : ContinuousOn
      (fun ε => 𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z ε c y))) (-(x/c))) (Set.Ici 0) := by
    simp_rw [Real.fourier_real_eq_integral_exp_smul]
    apply continuousOn_integral_of_compact_support p.cpt
    · have hc' : ContinuousOn (fun w : ℝ × ℝ => L (z w.1 c w.2))
          (Set.Ici 0 ×ˢ Set.univ) := d.cts.comp' (z_cts c).continuousOn fun _ hw =>
            Set.mem_ofPred.mpr (by rw [z_re]; exact hw.1)
      have ce : Continuous (fun w : ℝ × ℝ =>
          Complex.exp ((↑(-2 * Real.pi * w.2 * (-(x/c))) : ℂ) * Complex.I)) := by fun_prop
      exact ce.continuousOn.smul ((p.cts.comp continuous_snd).continuousOn.mul
        ((continuousOn_const (c := |c⁻¹|)).smul hc'))
    · intro ε t _ ht
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, smul_zero]
  apply tendsto_nhds_unique hl
  apply ((hr 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact (d.prelimit p h hc x).symm
public def test (p : Pair) (f : ℝ → ℝ) (c x : ℝ) : ℝ := ∫ t, p.K t * f (x + c*t)
theorem tendsto_test {c : ℝ} (hc : 0 < c) :
    Tendsto (test p f c) atTop (𝓝 0) := by
  have : Tendsto (fun x => (test p f c x : ℂ)) atTop (𝓝 0) := by
    simp_rw [test, d.limit p hc.ne']
    exact (Real.zero_at_infty_fourier _).comp <| Tendsto.mono_right
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hc)) atBot_le_cocompact
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp this
theorem int_test (c x : ℝ) :
    Integrable (fun t => p.K t * f (x + c*t)) := by
  refine (p.int.mul_const B).mono'
    (p.int.aestronglyMeasurable.mul (d.meas.comp (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nn t)]
  exact mul_le_mul_of_nonneg_left (d.bound _) (p.nn t)
theorem visits {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (s : ℝ) (hs : |s| = 1) :
    ∀ᶠ x in atTop, ∃ y : ℝ, |y - x| < δ ∧ s * f y < ε := by
  obtain ⟨p⟩ := kernel
  let w (c t : ℝ) := if |c*t| < δ then ε else -B
  have wm c : Measurable (w c) := by
    unfold w
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hm c : AEStronglyMeasurable (fun t => p.K t * w c t) volume :=
    p.int.aestronglyMeasurable.mul (wm c).aestronglyMeasurable
  have hb c t : ‖p.K t * w c t‖ ≤ p.K t * (ε + B) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nn t)]
    apply mul_le_mul_of_nonneg_left _ (p.nn t)
    unfold w
    rw [abs_le]
    split <;> constructor <;> linarith [d.Bnn]
  have ht : Tendsto (fun c => ∫ t, p.K t * w c t)
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t, p.K t) * ε)) := by
    rw [← integral_mul_const]
    apply tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hm)
      (Eventually.of_forall fun c => Eventually.of_forall (hb c))
      (p.int.mul_const _)
    filter_upwards with t
    have hw : Tendsto (fun c => |c*t|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have tt : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (tt.mul_const t).abs
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.eventually (gt_mem_nhds hδ)] with c (hc : |c*t| < δ)
    simp only [w, if_pos hc]
  obtain ⟨c,hpos,hc⟩ := ((ht.eventually (lt_mem_nhds (mul_pos p.pos hε))).and self_mem_nhdsWithin).exists
  have htt : Tendsto (fun x => s * test p f c x) atTop (𝓝 0) := by
    simpa using (d.tendsto_test p hc).const_mul s
  filter_upwards [htt.eventually (gt_mem_nhds hpos)] with x hx
  by_contra! h
  apply not_le.mpr hx
  rw [test, ← integral_const_mul]
  apply integral_mono
    ((p.int.mul_const _).mono' (hm c) (Eventually.of_forall (hb c)))
    ((d.int_test p c x).const_mul _)
  intro t
  dsimp only
  rw [mul_left_comm s]
  apply mul_le_mul_of_nonneg_left _ (p.nn t)
  unfold w
  split
  · exact h _ (by rwa [add_sub_cancel_left])
  · apply (abs_le.mp ?_).1
    simpa [abs_mul, hs] using d.bound (x+c*t)
end Data
theorem tendsto_of_slowDecrease
    (meas : Measurable f)
    (bound : ∀ t, |f t| ≤ B)
    (neg : ∀ t, t < 0 → f t = 0)
    (cts : ContinuousOn L {s | 0 ≤ s.re})
    (laplace : ∀ s : ℂ, 0 < s.re → L s = ∫ t : ℝ, Complex.exp (-s * t) * f t)
    (slow : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + δ → f x ≤ f y + ε) :
    Tendsto f atTop (𝓝 0) := by
  have d : Data f B L := ⟨meas, bound, neg, cts, laplace⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := slow _ (half_pos hε)
  have v := d.visits (half_pos hδ) (half_pos hε)
  filter_upwards [eventually_ge_atTop δ,
    (tendsto_atTop_add_const_right atTop (δ/2) tendsto_id).eventually (v 1 (by simp)),
    (tendsto_atTop_add_const_right atTop (-(δ/2)) tendsto_id).eventually (v (-1) (by simp))]
    with x hx h₁ h₂
  obtain ⟨y,hxy,hy⟩ := h₁
  obtain ⟨z,hxz,hz⟩ := h₂
  simp only [id_eq, abs_lt] at hxy hxz
  rw [Real.dist_0_eq_abs, abs_lt]
  constructor
  · linarith [h z x (by linarith) (by linarith) (by linarith)]
  · linarith [h x y (by linarith) (by linarith) (by linarith)]
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open Filter MeasureTheory
open scoped Topology
open Real (log exp)
public def primes (n : ℕ) : Finset Nat.Primes :=
  (Finset.range (n+1)).subtype _
theorem mem_primes {p : Nat.Primes} {n} : p ∈ primes n ↔ p.val ≤ n := by
  rw [primes]
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)
public def Boundary (m : Nat.Primes → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, ContinuousOn F {s | 1 ≤ s.re} ∧
    ∀ s : ℂ, 1 < s.re → HasSum (fun p : Nat.Primes =>
      (m p * log p.val : ℝ) * Complex.exp (-s * log p.val)) (F s + 1 / (s - 1))
namespace Tauberian
theorem val_primes (n : ℕ) :
    (primes n).map (Function.Embedding.subtype _) = n.primesLE := by
  ext p
  erw [Nat.mem_primesLE, Finset.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨mem_primes.mp hq, q.prop⟩
  · rintro ⟨hp,hp'⟩
    exact ⟨⟨p,hp'⟩,mem_primes.mpr hp,rfl⟩
theorem cheb_eq (x : ℝ) : Chebyshev.theta x = ∑ p ∈ primes ⌊x⌋₊, log p.val := by
  erw [Chebyshev.theta_eq_sum_primesLE, ← val_primes, Finset.sum_map]
  rfl
theorem card_primes (n : ℕ) : (primes n).card = n.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← val_primes]
  exact (Finset.card_map _).symm
theorem log_nn (p : Nat.Primes) : 0 ≤ log p.val := Real.log_nonneg (by
  exact_mod_cast p.prop.pos)
public def theta (m : Nat.Primes → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ primes ⌊x⌋₊, m p * log p.val
public structure Weight (m : Nat.Primes → ℝ) (C : ℝ) : Prop where
  nn (p) : 0 ≤ m p
  bound (p) : m p ≤ C
  c : 0 ≤ C
namespace Weight
variable {m : Nat.Primes → ℝ} {C : ℝ} (w : Weight m C)
include w
theorem summand_nn (p) : 0 ≤ m p * log p.val := mul_nonneg (w.nn p) (log_nn p)
theorem theta_nn (x) : 0 ≤ theta m x := Finset.sum_nonneg fun _ _ => w.summand_nn _
theorem theta_mono : Monotone (theta m) := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_primes.mpr ((mem_primes.mp hp).trans (Nat.floor_mono hxy)))
    (fun _ _ _ => w.summand_nn _)
theorem theta_le {x} (hx : 0 ≤ x) : theta m x ≤ C * log 4 * x := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hx) w.c)
  rw [cheb_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (w.bound _) (log_nn _)
public def g (m : Nat.Primes → ℝ) (t : ℝ) := theta m (exp t) * exp (-t)
public def error (m : Nat.Primes → ℝ) (t : ℝ) :=
  g m t - (Set.Ici (0:ℝ)).indicator (fun _ => 1) t
omit w in
theorem cutoff {p : Nat.Primes} {t} : p ∈ primes ⌊exp t⌋₊ ↔ log p.val ≤ t := by
  rw [mem_primes, Nat.le_floor_iff (Real.exp_pos t).le,
    Real.log_le_iff_le_exp (Nat.cast_pos.mpr p.prop.pos)]
omit w in
theorem negative {t} (ht : t < 0) : error m t = 0 := by
  have h : theta m (exp t) = 0 := Finset.sum_eq_zero fun p hp =>
    (not_le.mpr ht ((log_nn p).trans (cutoff.mp hp))).elim
  simp [error, g, h, ht.not_ge]
theorem g_nn (t) : 0 ≤ g m t := mul_nonneg (w.theta_nn _) (Real.exp_pos _).le
theorem g_le (t) : g m t ≤ C * log 4 := by
  rw [g, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact w.theta_le (Real.exp_pos _).le
theorem upper_nn : 0 ≤ C * log 4 := (w.g_nn 0).trans (w.g_le 0)
theorem error_bound (t) : |error m t| ≤ C * log 4 + 1 := by
  rw [error, Set.indicator, abs_le]
  split <;> constructor <;> linarith [w.g_nn t, w.g_le t]
theorem error_meas : Measurable (error m) :=
  ((w.theta_mono.measurable.comp Real.measurable_exp).mul
    (Real.measurable_exp.comp measurable_id.neg)).sub
      (measurable_const.indicator measurableSet_Ici)
theorem slow (ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ x + δ → error m x ≤ error m y + ε := by
  have : ContinuousWithinAt (fun δ => C * log 4 * (exp δ - 1)) (Set.Ioi 0) 0 := by fun_prop
  obtain ⟨δ,hδ,hh⟩ := ((eventually_mem_nhdsWithin).and (this.tendsto.eventually
    (gt_mem_nhds (show C * log 4 * (exp 0 - 1) < ε by simpa)))).exists
  change C * log 4 * (exp δ - 1) < ε at hh
  refine ⟨δ,hδ,fun x y hx hxy hyd => ?_⟩
  have hb : g m x ≤ g m y * exp δ := by
    rw [g, g, mul_assoc, ← Real.exp_add]
    exact mul_le_mul (w.theta_mono (Real.exp_le_exp.mpr hxy)) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (w.theta_nn _)
  simp [error, hx, hx.trans hxy]
  have h := mul_le_mul_of_nonneg_right (w.g_le y)
    (sub_nonneg.mpr (Real.one_le_exp (show 0 < δ from hδ).le))
  linarith
public def cut (m : Nat.Primes → ℝ) (S : Finset Nat.Primes) := (S : Set Nat.Primes).indicator m
theorem cut_weight (S) : Weight (cut m S) C := by
  refine ⟨fun p => ?_, fun p => ?_, w.c⟩
  · rw [cut, Set.indicator]; split
    · exact w.nn p
    · exact le_rfl
  rw [cut, Set.indicator]; split
  · exact w.bound p
  · exact w.c
public def ray (s : ℂ) (a : ℝ) : ℝ → ℂ :=
  (Set.Ici a).indicator (fun t => Complex.exp (-s * t))
omit w in
theorem ray_int {s : ℂ} (hs : 0 < s.re) (a) : Integrable (ray s a) :=
  IntegrableOn.integrable_indicator
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) a)) measurableSet_Ici
omit w in
theorem integral_ray {s : ℂ} (hs : 0 < s.re) (a) :
    ∫ t, ray s a t = Complex.exp (-s * a) / s := by
  rw [ray, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (by simpa), neg_div_neg_eq]
omit w in
theorem cut_theta (S) (t) :
    theta (cut m S) (exp t) =
    ∑ p ∈ S, if log p.val ≤ t then m p * log p.val else 0 := by
  simp only [theta, cut, Set.indicator, Finset.mem_coe, ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext
  simp [cutoff, and_comm]
omit w in
theorem cut_error (S) (s : ℂ) (t : ℝ) :
    Complex.exp (-s * t) * error (cut m S) t =
    ∑ p ∈ S, (m p * log p.val : ℝ) * ray (s+1) (log p.val) t - ray s 0 t := by
  rw [error, g, cut_theta, Complex.ofReal_sub, mul_sub]
  congr 1
  · rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : log p.val ≤ t
    · rw [if_pos h, ray, Set.indicator_of_mem (Set.mem_Ici.mpr h)]
      rw [show -(s+1) * (t:ℂ) = -s*t + ↑(-t) by push_cast; ring, Complex.exp_add, Complex.ofReal_exp]
      ring
    · simp [h, ray]
  · by_cases h : 0 ≤ t <;> simp [ray,h]
omit w in
theorem cut_integral (S) {s : ℂ} (hs : 0 < s.re) :
    ∫ t : ℝ, Complex.exp (-s * t) * error (cut m S) t =
    (∑ p ∈ S, (m p * log p.val : ℝ) * Complex.exp (-(s+1) * log p.val)) / (s+1) - 1 / s := by
  have hp : 0 < (s+1).re := by simp; linarith
  simp_rw [cut_error]
  rw [integral_sub _ (ray_int hs _), integral_finsetSum _ (fun _ _ => (ray_int hp _).const_mul _)]
  · simp_rw [integral_const_mul, integral_ray hp, integral_ray hs, ← mul_div_assoc]
    rw [← Finset.sum_div]
    simp
  · exact integrable_finsetSum _ (fun _ _ => (ray_int hp _).const_mul _)
theorem integral_limit {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun S => ∫ t : ℝ, Complex.exp (-s * t) * error (cut m S) t)
      atTop (𝓝 (∫ t : ℝ, Complex.exp (-s * t) * error m t)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖ray s 0 t‖ * (C * log 4 + 1))
  · filter_upwards with S
    apply Measurable.aestronglyMeasurable
    exact Measurable.mul (by fun_prop) (Complex.measurable_ofReal.comp (w.cut_weight S).error_meas)
  · filter_upwards with S
    filter_upwards with t
    by_cases h : 0 ≤ t
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ray,
        Set.indicator_of_mem (Set.mem_Ici.mpr h)]
      exact mul_le_mul_of_nonneg_left ((w.cut_weight S).error_bound _) (norm_nonneg _)
    · simp [negative (lt_of_not_ge h), ray, h]
  · exact (ray_int hs _).norm.mul_const _
  · filter_upwards with t
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (primes ⌊exp t⌋₊)] with S hS
    have : theta (cut m S) (exp t) = theta m (exp t) :=
      Finset.sum_congr rfl fun p hp => by
        rw [cut, Set.indicator_of_mem (show p ∈ (S : Set Nat.Primes) from hS hp)]
    simp [error, g, this]
theorem error_tendsto (h : Boundary m) : Tendsto (error m) atTop (𝓝 0) := by
  obtain ⟨F,hF,hS⟩ := h
  have hr {s : ℂ} (hs : 0 ≤ s.re) : 1 ≤ (s+1).re := by simpa
  have hn {s : ℂ} (hs : 0 ≤ s.re) : s+1 ≠ 0 := by
    have := hr hs
    intro e
    norm_num [e] at this
  let L (s : ℂ) := (F (s+1) - 1) / (s+1)
  refine tendsto_of_slowDecrease (L := L) w.error_meas w.error_bound (fun _ => negative)
    ?_ ?_ w.slow
  · exact ((hF.comp' (continuousOn_id.add continuousOn_const)
      (fun _ hs => hr hs)).sub continuousOn_const).div
        (continuousOn_id.add continuousOn_const) (fun _ hs => hn hs)
  intro s hs
  have hl := w.integral_limit hs
  simp_rw [cut_integral _ hs] at hl
  refine tendsto_nhds_unique ?_ hl
  have nz := hn hs.le
  have sn : s ≠ 0 := by rintro rfl; simp at hs
  rw [show L s = (F (s+1) + 1/(s+1-1))/(s+1) - 1/s by
    unfold L; rw [add_sub_cancel_right]; field_simp; ring]
  exact (Tendsto.div_const (hS (s+1) (by simpa)) _).sub_const _
theorem theta_tendsto (h : Boundary m) :
    Tendsto (fun x => theta m x / x) atTop (𝓝 1) := by
  have hl := ((w.error_tendsto h).comp Real.tendsto_log_atTop).add_const 1
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp [error, g, div_eq_mul_inv, Real.log_nonneg hx,
    Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hx)]
public def diff (m : Nat.Primes → ℝ) (x : ℝ) :=
  (∑ p ∈ primes ⌊x⌋₊, m p) * log x - theta m x
omit w in
theorem diff_unit :
    Tendsto (fun x => diff (fun _ => 1) x / x) atTop (𝓝 0) := by
  apply Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hp : 0 < x := by linarith
  have hl := Real.log_pos (show 1 < x by linarith)
  simp [diff, theta, card_primes, ← cheb_eq]
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
  field_simp
  ring
theorem diff_tendsto :
    Tendsto (fun x => diff m x / x) atTop (𝓝 0) := by
  have he (m' : Nat.Primes → ℝ) x :
      diff m' x = ∑ p ∈ primes ⌊x⌋₊, m' p * (log x - log p.val) := by
    simp [diff, theta, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hp {x : ℝ} (hx : 0 ≤ x) {p} (hp : p ∈ primes ⌊x⌋₊) :
      0 ≤ log x - log p.val :=
    sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr p.prop.pos)
      ((Nat.le_floor_iff hx).mp (mem_primes.mp hp)))
  have h := diff_unit.const_mul C
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [he]
    exact div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (w.nn _) (hp hx h)) hx
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [he, he, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hx
    apply Finset.sum_le_sum
    intro p h
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (w.bound _) (hp hx h)
end Tauberian.Weight
public def HasMean (m : Nat.Primes → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => log n / n * ∑ p ∈ primes n, m p) atTop (𝓝 a)
theorem Boundary.hasMean {m : Nat.Primes → ℝ} {C : ℝ} (h : Boundary m)
    (nn : ∀ p, 0 ≤ m p) (bound : ∀ p, m p ≤ C) :
    HasMean m 1 := by
  have w : Tauberian.Weight m C := ⟨nn, bound, (nn ⟨2,Nat.prime_two⟩).trans (bound _)⟩
  have hl := ((w.theta_tendsto h).add w.diff_tendsto).comp tendsto_natCast_atTop_atTop
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards with n
  simp only [Function.comp_apply, Tauberian.Weight.diff, Nat.floor_natCast]
  ring
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter Real
open scoped Topology
open OAI.NumberTheory.Transcendence.Arith.Prime.PIT
namespace ChebAux
variable {w : Nat.Primes → ℝ} {a b t s : ℝ}
public def segment (s a : ℝ) : Finset Nat.Primes :=
  primes ⌊a / s⌋₊
lemma mem_segment {p : Nat.Primes} (hs : 0 < s) :
    p ∈ segment s a ↔ s * (p.val : ℝ) ≤ a := by
  rw [segment, mem_primes, Nat.le_floor_iff' p.prop.ne_zero, le_div_iff₀' hs]
lemma segment_mono (hs : 0 < s) (h : a ≤ b) :
    segment s a ⊆ segment s b :=
  fun _ hp ↦ (mem_segment hs).mpr (((mem_segment hs).mp hp).trans h)
public structure DensityOne (w : Nat.Primes → ℝ) : Prop where
  nn : ∀ p, 0 ≤ w p
  limit {a : ℝ} : 0 < a →
    Tendsto (fun s ↦ ∑ p ∈ segment s a, s * p.val * w p) (𝓝[>] 0) (𝓝 a)
lemma DensityOne.of_boundary (nn : ∀ p, 0 ≤ w p)
    {m : Nat.Primes → ℝ} {C : ℝ} (hm : Tauberian.Weight m C)
    (eq : ∀ p, (p.val : ℝ) * w p = m p * log p.val)
    (bd : Boundary m) : DensityOne w where
  nn := nn
  limit {a} ha := by
    have tendsto : Tendsto (fun s ↦ a / s) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop ha
    have h := ((hm.theta_tendsto bd).comp tendsto).const_mul a
    rw [mul_one] at h
    apply h.congr'
    filter_upwards with s
    simp only [Function.comp_apply, div_div_eq_mul_div, Tauberian.theta,
      segment, mul_assoc, eq, ← Finset.mul_sum]
    field_simp
lemma DensityOne.short (hw : DensityOne w) (ha : 0 < a) (hab : a < b) (ht : b * t ≤ a) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), t * (log b - log a) ≤
      ∑ p ∈ segment s b, w p - ∑ p ∈ segment s a, w p := by
  have hb := ha.trans hab
  have hlog : b * (t * (log b - log a)) < b - a := by
    rw [← mul_assoc]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht
      (sub_nonneg.mpr (log_le_log ha hab.le)))
    rw [← log_div hb.ne' ha.ne', ← lt_div_iff₀' ha, sub_div, div_self ha.ne']
    exact log_lt_sub_one_of_pos (div_pos hb ha) ((one_lt_div ha).mpr hab).ne'
  filter_upwards [self_mem_nhdsWithin, ((hw.limit hb).sub (hw.limit ha)).eventually
    (lt_mem_nhds hlog)] with s hs hs'
  rw [← mul_le_mul_iff_right₀ hb]
  apply le_trans (le_of_lt hs')
  rw [← Finset.sum_sdiff_eq_sub (segment_mono hs hab.le),
    ← Finset.sum_sdiff_eq_sub (segment_mono hs hab.le), Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right
    ((mem_segment hs).mp (Finset.mem_sdiff.mp hp).1) (hw.nn p)
lemma DensityOne.interval (hw : DensityOne w) (ha : 0 < a) (hab : a < b) (ht : t < 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), t * (log b - log a) ≤
      ∑ p ∈ segment s b, w p - ∑ p ∈ segment s a, w p := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ha (ha.trans hab)) ht
  rw [lt_div_iff₀' (ha.trans hab)] at hn
  induction n generalizing b with
  | zero => simp [not_lt_of_ge hab.le] at hn
  | succ n ih =>
    rcases le_or_gt (b * t) a with h | h
    · exact hw.short ha hab h
    have h' : b * t < b := mul_lt_of_lt_one_right (ha.trans hab) ht
    rw [pow_succ', ← mul_assoc] at hn
    filter_upwards [ih h hn, hw.short (ha.trans h) h' le_rfl] with _ h1 h2
    linarith only [h1, h2]
variable {d : ℕ} {r : ℂ → ℂ}
lemma densityOne (hd : 0 < d) (hw : PrimeAnalytic w r d) :
    DensityOne (fun p ↦ d * w p) := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have pp (p : Nat.Primes) : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.prop.pos
  have lp (p : Nat.Primes) : 0 < log p.val := log_pos (by exact_mod_cast p.prop.one_lt)
  let m (p : Nat.Primes) := p.val * (d * w p) / log p.val
  have eq (p : Nat.Primes) : m p * log p.val = p.val * (d * w p) :=
    div_mul_cancel₀ _ (lp p).ne'
  have nn (p : Nat.Primes) : 0 ≤ d * w p := mul_nonneg dp.le (hw.nonneg _)
  have hm : Tauberian.Weight m d := by
    refine ⟨fun p ↦ div_nonneg (mul_nonneg (pp p).le (nn p)) (lp p).le,
      fun p ↦ (div_le_iff₀ (lp p)).mpr ?_, dp.le⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (pp p)).mp (hw.le p)) dp.le
  apply DensityOne.of_boundary nn hm (fun p ↦ (eq p).symm)
  obtain ⟨F, hF, hsum⟩ := hw.hasResidues
  have r1 : r 1 = 1 / d := (hw.boundary 1 rfl).trans (if_pos rfl)
  refine ⟨fun z ↦ d * (F z - r 1 / (z - 1)), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · change 1 ≤ z.re at hz
    have h := (hF z ((by norm_num : (1 : ℝ) / 2 < 1).trans_le hz)).continuousAt
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.const_mul
    by_cases e : z = 1
    · subst z; exact h
    have rz : r z = 0 := by
      rcases hz.eq_or_lt with hz | hz
      · exact (hw.boundary z hz.symm).trans (if_neg e)
      exact (hsum z hz).1
    simp only [rz, zero_div, sub_zero] at h
    exact h.sub (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr e))
  · have hdz : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    dsimp only
    rw [mul_sub, ← mul_div_assoc, r1, mul_one_div_cancel hdz, sub_add_cancel]
    apply ((hsum z hz).2.mul_left (d : ℂ)).congr_fun
    intro p
    rw [eq, sub_eq_add_neg, add_mul, one_mul, Complex.exp_add, ← Complex.ofReal_exp,
      exp_log (pp p), Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast d]
    ring
lemma exists_aux_prime (hd : 0 < d) (hw : PrimeAnalytic w r d) :
    ∀ᶠ x in atTop, ∃ p : Nat.Primes, x ≤ log p.val ∧ log p.val ≤ 2 * x ∧ w p ≠ 0 := by
  have he := one_lt_exp_iff.mpr (show (0 : ℝ) < 1 from zero_lt_one)
  have hint := (densityOne hd hw).interval zero_lt_one he
    (show (1 : ℝ) / 2 < 1 from one_half_lt_one)
  have ht : Tendsto (fun x ↦ exp (-x)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
      .of_forall fun _ ↦ exp_pos _⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually hint] with x hx h
  have hs := exp_pos (-x)
  rw [log_exp, log_one, ← Finset.sum_sdiff_eq_sub (segment_mono hs he.le)] at h
  obtain ⟨p, hp, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((lt_of_lt_of_le (by norm_num) h).ne')
  rw [Finset.mem_sdiff, mem_segment hs, mem_segment hs, not_le] at hp
  have lower := log_pos hp.2
  have upper := log_le_log (zero_lt_one.trans hp.2) hp.1
  rw [log_mul hs.ne' (Nat.cast_ne_zero.mpr p.prop.ne_zero), log_exp] at lower upper
  rw [log_exp] at upper
  exact ⟨p, by linarith, by linarith, right_ne_zero_of_mul hw⟩
lemma band (hd : 0 < d) (hw : PrimeAnalytic w r d) (B : Band)
    {c : ℝ} (hc : c < B.logLength / d) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s w := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨t, ht, hct⟩ : ∃ t : ℝ, t < 1 ∧ d * c < t * B.logLength := by
    have hlim : Tendsto (fun t ↦ t * B.logLength) (𝓝[<] 1) (𝓝 B.logLength) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto id (𝓝 (1 : ℝ)) _ from tendsto_id) (s := Set.Iio 1)).mul_const B.logLength
    exact (eventually_mem_nhdsWithin.and
      (hlim.eventually (lt_mem_nhds ((lt_div_iff₀' dp).mp hc)))).exists
  have dens := densityOne hd hw
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset B.intervals).mpr
    fun i hi ↦ dens.interval (B.pos i hi) (B.lt i hi) ht] with s hs h
  let U (i : ℝ × ℝ) := segment s i.2 \ segment s i.1
  have mem {i} {p} (hp : p ∈ U i) :
      s * p.val ∈ Set.Ioc i.1 i.2 :=
    ⟨lt_of_not_ge (fun h ↦ (Finset.mem_sdiff.mp hp).2 ((mem_segment hs).mpr h)),
      (mem_segment hs).mp (Finset.mem_sdiff.mp hp).1⟩
  have disj : (B.intervals : Set _).PairwiseDisjoint U := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
    rcases B.separated i hi j hj hij with h | h
    · exact (mem hpj).1.not_ge ((mem hpi).2.trans h)
    · exact (mem hpi).1.not_ge ((mem hpj).2.trans h)
  apply (mul_le_mul_iff_right₀ dp).mp
  calc
    d * c ≤ t * B.logLength := hct.le
    _ ≤ ∑ p ∈ B.intervals.biUnion U, d * w p := by
      rw [Band.logLength, Finset.mul_sum, Finset.sum_biUnion disj]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      dsimp only [U]
      rw [Finset.sum_sdiff_eq_sub (segment_mono hs (B.lt i hi).le)]
      exact h i hi
    _ ≤ d * B.weight s w := by
      rw [Band.weight, Finset.mul_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦ dens.nn p)
      obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
      exact B.mem_primes.mpr (B.interval_subset hi (Set.Ioc_subset_Icc_self (mem hp)))
end ChebAux
theorem chebotarev (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : FrobAnalytic K) : Chebotarev K where
  band g B := by
    obtain ⟨r, hr⟩ := h g
    exact ChebAux.band Module.finrank_pos hr B
  auxPrime := by
    obtain ⟨r, hr⟩ := h 1
    filter_upwards [(tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).eventually
      (ChebAux.exists_aux_prime Module.finrank_pos hr)] with m hm
    obtain ⟨p, h₁, h₂, hp⟩ := hm
    refine ⟨p, h₁, h₂, ?_⟩
    by_contra hsplit
    exact hp (by rw [primeWeight, mass_one, if_neg hsplit, zero_mul])
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobRestrict ===
section
open Filter NumberField OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]
variable (K) in
lemma eventually_unramified :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v ∈ pPlaces K p.val, v.e = 1 := by
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_gt_atTop (discr K).natAbs)] with p hp v hv
  have hnd : ¬ (p.val : ℤ) ∣ discr K := by
    rw [Int.natCast_dvd]
    exact fun he => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) he)
  have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp p.property)).mp hnd
  exact hun.ramificationIdx_eq_one ⟨by rw [v.under_int, mem_pPlaces_iff.mp hv]⟩
variable [IsGalois ℚ K] {v : FinPlace K} {g h : Gal(K/ℚ)}
lemma exists_isFrob (hv : v.e = 1) :
    ∃ g, IsFrob v g := by
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  exact ⟨g, hv, hg⟩
lemma IsFrob.unique (hg : IsFrob v g) (hh : IsFrob v h) :
    g = h := by
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal := Ideal.ramificationIdx_eq_one_iff.mp hg.1
  have hg' : IsArithFrobAt ℤ g v.asIdeal := hg.2
  have hh' : IsArithFrobAt ℤ h v.asIdeal := hh.2
  have he := hg'.eq_of_isUnramifiedAt hh' (v.asIdeal.primeCompl_le_nonZeroDivisors)
  have : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful ℤ
  exact FaithfulSMul.eq_of_smul_eq_smul fun x : 𝓞 K => DFunLike.congr_fun he x
lemma IsFrob.eq_relative [Algebra k K] [IsGalois k K] (hg : IsFrob v g)
    (hf : (v.comap (algebraMap k K)).f = 1)
    (x : Gal(K/k)) (hx : IsArithFrobAt (𝓞 k) x v.asIdeal) :
    g = x.restrictScalars ℚ := by
  have hc : Nat.card (𝓞 k ⧸ v.asIdeal.under (𝓞 k)) = v.resPrime.val := by
    change Ideal.absNorm (v.comap (algebraMap k K)).asIdeal = _
    rw [FinPlace.absNorm_eq, hf, FinPlace.resPrime_comap, pow_one]
  refine hg.unique ⟨hg.1, fun y => ?_⟩
  rw [← hc]
  exact hx y
lemma IsFrob.fixes_iff (hg : IsFrob v g) (i : k →+* K) :
    (∀ x, g (i x) = i x) ↔ (v.comap i).f = 1 := by
  constructor
  · intro h
    rw [← pow_fixed_iff]
    intro x
    rw [FinPlace.resPrime_comap, FinPlace.mem_comap_asIdeal, map_sub, map_pow]
    let y := RingOfIntegers.mapRingHom i x
    have he : g • y = y := Subtype.ext (h _)
    simpa only [he] using hg.2 y
  · intro hf
    let := i.toAlgebra
    have : IsGalois k K := IsGalois.tower_top_of_isGalois ℚ k K
    have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    obtain ⟨g', hg'⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 k) Gal(K/k) v.asIdeal
    rw [hg.eq_relative hf g' hg']
    exact fun x => g'.commutes x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.SUnit ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField
section
variable (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)
public def SIntegers : Subalgebra (𝓞 K) K where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1}
  add_mem' hx hy v h := (v.isNonarchimedean _ _).trans (max_le (hx v h) (hy v h))
  mul_mem' hx hy v h := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (hx v h)).trans (hy v h)
  algebraMap_mem' x v _ := v.abv_le_one x
variable {K S}
lemma mem_SIntegers {x : K} :
    x ∈ SIntegers K S ↔ ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1 :=
  Iff.rfl
lemma SIntegers_mono {T : Set Nat.Primes} (h : S ⊆ T) :
    SIntegers K S ≤ SIntegers K T :=
  fun _ hx v hv => hx v (fun he => hv (h he))
lemma mem_SIntegers_empty {x : K} :
    x ∈ SIntegers K ∅ ↔ IsIntegral ℤ x := by
  simp [mem_SIntegers, FinPlace.isIntegral_iff]
lemma mem_SIntegers_of_integral {x : K} (h : IsIntegral ℤ x) : x ∈ SIntegers K S :=
  SIntegers_mono (Set.empty_subset _) (mem_SIntegers_empty.mpr h)
public def SDenoms (S : Set Nat.Primes) : Submonoid ℕ :=
  Submonoid.closure (Subtype.val '' S)
lemma prime_mem_SDenoms {p : Nat.Primes} (hp : p ∈ S) : p.val ∈ SDenoms S :=
  Submonoid.subset_closure ⟨_, hp, rfl⟩
lemma SDenoms_ne_zero {d : ℕ} (h : d ∈ SDenoms S) : d ≠ 0 := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨p, _, rfl⟩ := h; exact p.property.ne_zero
  | one => exact one_ne_zero
  | mul _ _ _ _ h₁ h₂ => exact mul_ne_zero h₁ h₂
lemma FinPlace.abv_nat_le_one' (v : FinPlace K) (d : ℕ) :
    v.abv d ≤ 1 := by
  simpa using v.abv_le_one d
lemma abv_SDenoms {v : FinPlace K} (hv : v.resPrime ∉ S) {d : ℕ} (h : d ∈ SDenoms S) :
    v.abv d = 1 := by
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨p, hp, rfl⟩ := h
    have ne : v.resPrime.val ≠ p.val := fun e => hv ((Subtype.ext e).symm ▸ hp)
    simpa using (v.abv_eq_one_iff p.val).mpr ((v.prime_mem_iff _ p.property).not.mpr ne)
  | one => simp
  | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, map_mul, h₁, h₂, one_mul]
private lemma exists_SDenominator (x : K) (hx : x ∈ SIntegers K S)
    (t : Finset (FinPlace K)) :
    ∃ d ∈ SDenoms S, ∀ v ∈ t, v.abv (d * x) ≤ 1 := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert v t _ ih =>
    obtain ⟨d, hd, hi⟩ := ih
    by_cases hle : v.abv (d * x) ≤ 1
    · exact ⟨d, hd, by simpa using And.intro hle hi⟩
    have hv : v.resPrime ∈ S := by
      by_contra h
      apply hle
      rw [map_mul, abv_SDenoms h hd, one_mul]
      exact hx v h
    have hpos := zero_lt_one.trans (not_le.mp hle)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hpos) v.abv_resPrime_lt_one
    refine ⟨_, mul_mem (pow_mem (prime_mem_SDenoms hv) n) hd, fun w hw => ?_⟩
    rw [Nat.cast_mul, mul_assoc, map_mul]
    rcases Finset.mem_insert.mp hw with he | he
    · rw [he, Nat.cast_pow, map_pow]
      exact ((lt_div_iff₀ hpos).mp hn).le
    · exact (mul_le_of_le_one_left (w.abv.nonneg _) (w.abv_nat_le_one' _)).trans (hi w he)
lemma mem_SIntegers_iff_exists {x : K} :
    x ∈ SIntegers K S ↔ ∃ d ∈ SDenoms S, IsIntegral ℤ (d * x) := by
  constructor
  · intro hx
    have hf : {v : FinPlace K | ¬v.abv x ≤ 1}.Finite :=
      Place.eventually_iff_fin.mp (Place.eventually_le_one x)
    obtain ⟨d, hd, hi⟩ := exists_SDenominator x hx hf.toFinset
    refine ⟨d, hd, (FinPlace.isIntegral_iff _).mpr fun v => ?_⟩
    by_cases h : v.abv x ≤ 1
    · rw [map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_nat_le_one' _)).trans h
    · exact hi _ (hf.mem_toFinset.mpr h)
  · rintro ⟨d, hd, hi⟩ v hv
    simpa only [map_mul, abv_SDenoms hv hd, one_mul] using (FinPlace.isIntegral_iff _).mp hi v
lemma SIntegers_eq_adjoin (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) :
    SIntegers K S = Algebra.adjoin (𝓞 K) ((fun p => (p.val : K)⁻¹) '' S) := by
  let A := Algebra.adjoin (𝓞 K) ((fun p => (p.val : K)⁻¹) '' S)
  apply le_antisymm
  · have hinv (d : ℕ) (hd : d ∈ SDenoms S) : (d : K)⁻¹ ∈ A := by
      induction hd using Submonoid.closure_induction with
      | mem _ h =>
        obtain ⟨p, hp, rfl⟩ := h
        exact Algebra.subset_adjoin ⟨p, hp, rfl⟩
      | one => simp
      | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, mul_inv]; exact mul_mem h₁ h₂
    intro x hx
    obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp hx
    rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (SDenoms_ne_zero hd)) x]
    exact mul_mem (hinv d hd) (A.algebraMap_mem ⟨_, hi⟩)
  · apply Algebra.adjoin_le
    rintro _ ⟨p, hp, rfl⟩ v hv
    rw [map_inv₀, abv_SDenoms hv (prime_mem_SDenoms hp), inv_one]
variable {L : Type*} [Field L] [NumberField L]
lemma map_mem_SIntegers (i : K →+* L) (x : K) :
    i x ∈ SIntegers L S ↔ x ∈ SIntegers K S := by
  rw [mem_SIntegers_iff_exists, mem_SIntegers_iff_exists]
  refine exists_congr (fun d => and_congr Iff.rfl ?_)
  rw [← map_natCast i, ← map_mul]
  exact isIntegral_algHom_iff i.toIntAlgHom i.injective
lemma norm_mem_SIntegers (K : Type*) [Field K] [NumberField K]
    [Algebra K L] {x : L} (h : x ∈ SIntegers L S) :
    Algebra.norm K x ∈ SIntegers K S := by
  obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp h
  refine mem_SIntegers_iff_exists.mpr ⟨_, pow_mem hd (Module.finrank K L), ?_⟩
  simpa only [map_mul, Algebra.norm_natCast, Nat.cast_pow] using Algebra.isIntegral_norm K hi
public def SUnits (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) : Subgroup Kˣ where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1}
  one_mem' _ _ := map_one _
  mul_mem' hx hy v h := by rw [Units.val_mul, map_mul, hx v h, hy v h, one_mul]
  inv_mem' hx v h := by rw [Units.val_inv_eq_inv_val, map_inv₀, hx v h, inv_one]
lemma mem_SUnits {x : Kˣ} :
    x ∈ SUnits K S ↔ ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1 :=
  Iff.rfl
lemma SUnits_mono {T : Set Nat.Primes} (h : S ⊆ T) : SUnits K S ≤ SUnits K T :=
  fun _ hx v hv => hx v (fun he => hv (h he))
lemma mem_SUnits_iff {x : Kˣ} :
    x ∈ SUnits K S ↔ (x : K) ∈ SIntegers K S ∧ ((x⁻¹ : Kˣ) : K) ∈ SIntegers K S := by
  constructor
  · intro h
    have hi := (SUnits K S).inv_mem h
    exact ⟨fun v hv => (h v hv).le, fun v hv => (hi v hv).le⟩
  · rintro ⟨h,hi⟩ v hv
    refine le_antisymm (h v hv) ((inv_le_one₀ (v.abv.pos x.ne_zero)).mp ?_)
    simpa using hi v hv
lemma map_mem_SUnits (i : K →+* L) (x : Kˣ) :
    Units.map i.toMonoidHom x ∈ SUnits L S ↔ x ∈ SUnits K S := by
  rw [mem_SUnits_iff, mem_SUnits_iff]
  exact and_congr (map_mem_SIntegers i _) (map_mem_SIntegers i _)
lemma norm_mem_SUnits (K : Type*) [Field K] [NumberField K]
    [Algebra K L] {x : Lˣ} (h : x ∈ SUnits L S) :
    Units.map (Algebra.norm K) x ∈ SUnits K S :=
  mem_SUnits_iff.mpr ⟨norm_mem_SIntegers K (mem_SUnits_iff.mp h).1,
    norm_mem_SIntegers K (mem_SUnits_iff.mp h).2⟩
namespace SUnits
lemma subgroup_eq_units (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S = A.units :=
  Subgroup.ext fun _ => mem_SUnits_iff.trans (and_congr (h _) (h _))
public def equivUnitsOf (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S ≃* Aˣ :=
  (MulEquiv.subgroupCongr (subgroup_eq_units A h)).trans A.unitsEquivUnitsType
public def equivUnits : SUnits K S ≃* (SIntegers K S)ˣ :=
  equivUnitsOf (SIntegers K S).toSubmonoid (fun _ => Iff.rfl)
public def emptyEquiv : SUnits K ∅ ≃* (𝓞 K)ˣ :=
  equivUnitsOf (integralClosure ℤ K).toSubmonoid (fun _ => mem_SIntegers_empty)
public def map (i : K →+* L) : SUnits K S →* SUnits L S :=
  ((Units.map i.toMonoidHom).comp (SUnits K S).subtype).codRestrict _
    (fun x => (map_mem_SUnits i _).mpr x.property)
public def norm (K : Type*) [Field K] [NumberField K] [Algebra K L] :
    SUnits L S →* SUnits K S :=
  ((Units.map (Algebra.norm K)).comp (SUnits L S).subtype).codRestrict _
    (fun x => norm_mem_SUnits K x.property)
end SUnits
section P
public abbrev PUnits (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :=
  SUnits K {⟨p,hp.out⟩}
public abbrev puncturedIntegers (K : Type*) [Field K] (p : ℕ) : Subalgebra (𝓞 K) K :=
  Algebra.adjoin (𝓞 K) {(p : K)⁻¹}
variable {p : ℕ} [hp : Fact p.Prime]
lemma mem_PUnits {x : Kˣ} :
    x ∈ PUnits K p ↔ ∀ v : FinPlace K, v.resPrime.val ≠ p → v.abv x = 1 := by
  exact mem_SUnits.trans (forall_congr' fun _ => imp_congr (not_congr Subtype.ext_iff) Iff.rfl)
lemma puncturedIntegers_eq (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :
    puncturedIntegers K p = SIntegers K {⟨p,hp.out⟩} := by
  rw [SIntegers_eq_adjoin]
  exact congrArg (Algebra.adjoin (𝓞 K))
    (show (fun q : Nat.Primes => (q.val : K)⁻¹) '' {⟨p, hp.out⟩} =
      {(p : K)⁻¹} from Set.image_singleton).symm
public def PUnits.equivUnits : PUnits K p ≃* (puncturedIntegers K p)ˣ :=
  SUnits.equivUnitsOf (puncturedIntegers K p).toSubmonoid (by rw [puncturedIntegers_eq]; exact fun _ => Iff.rfl)
lemma mem_puncturedIntegers {x : K} :
    x ∈ puncturedIntegers K p ↔ ∃ n : ℕ, IsIntegral ℤ ((p : K)^n * x) := by
  rw [puncturedIntegers_eq, mem_SIntegers_iff_exists]
  erw [SDenoms, Set.image_singleton]
  simp [Submonoid.mem_closure_singleton]
lemma PUnits.rat {x : ℚˣ} (hx : x ∈ PUnits ℚ p) :
    ∃ z : ℤ, (x : ℚ) = (p : ℚ)^z ∨ (x : ℚ) = -(p : ℚ)^z := by
  have num (y : ℚ) (hy : y ∈ SIntegers ℚ {⟨p,hp.out⟩}) :
      ∃ (n : ℕ) (r : ℤ), (r : ℚ) = (p : ℚ)^n * y := by
    rw [← puncturedIntegers_eq, mem_puncturedIntegers] at hy
    obtain ⟨n, hi⟩ := hy
    exact ⟨n, (isIntegrallyClosed_iff ℚ).mp (by infer_instance) hi⟩
  obtain ⟨n,r,hr⟩ := num x (mem_SUnits_iff.mp hx).1
  obtain ⟨m,s,hs⟩ := num _ (mem_SUnits_iff.mp hx).2
  have he : r.natAbs ∣ p ^ (n+m) := by
    rw [← Int.natCast_dvd_natCast, Int.natAbs_dvd]
    use s
    apply_fun (fun t : ℤ => (t : ℚ))
    · push_cast
      rw [hr, hs, mul_mul_mul_comm, Units.mul_inv, mul_one, pow_add]
    · exact Int.cast_injective
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp he
  have pne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  use (k:ℤ) - n
  rw [zpow_sub₀ pne, zpow_natCast, zpow_natCast, ← neg_div, eq_div_iff (pow_ne_zero n pne),
    eq_div_iff (pow_ne_zero n pne), mul_comm, ← hr]
  exact_mod_cast Int.natAbs_eq_iff.mp hk
lemma PUnits.norm_rat {x : Kˣ} (hx : x ∈ PUnits K p) :
    ∃ z : ℤ, Algebra.norm ℚ (x : K) = (p : ℚ)^z ∨ Algebra.norm ℚ (x : K) = -(p : ℚ)^z :=
  rat (norm_mem_SUnits ℚ hx)
end P
public def IsUniformizerPower (v : FinPlace K) (a : 𝓞 K) (n : ℕ) : Prop :=
  0 < n ∧ Ideal.span {a} = v.asIdeal ^ n
lemma FinPlace.exists_power_principal (v : FinPlace K) :
    ∃ a n, IsUniformizerPower v a n := by
  obtain ⟨n,hn,h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨a,ha⟩ := h v
  exact ⟨a,n,hn,ha⟩
namespace IsUniformizerPower
variable {v : FinPlace K} {a : 𝓞 K} {n : ℕ} (ha : IsUniformizerPower v a n)
include ha
omit [NumberField K] in
lemma ne_zero : a ≠ 0 := by
  intro he
  have := pow_ne_zero n (show v.asIdeal ≠ 0 from v.ne_bot)
  rw [← ha.2, he, Ideal.span_singleton_eq_bot.mpr rfl] at this
  exact this rfl
omit [NumberField K] in
lemma coe_ne_zero : (a : K) ≠ 0 := by exact_mod_cast ha.ne_zero
lemma abv : v.abv a = (v.step ^ n)⁻¹ :=
  v.abv_of_span_eq_pow ha.2
lemma abv_lt : v.abv a < 1 := by
  rw [ha.abv]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.one_lt_step ha.1.ne')
lemma abv_ne {w : FinPlace K} (hw : w ≠ v) : w.abv a = 1 :=
  FinPlace.abv_of_span_eq_pow_ne ha.2 hw
lemma mem_SUnits (h : v.resPrime ∈ S) : Units.mk0 _ ha.coe_ne_zero ∈ SUnits K S :=
  fun _ hw => ha.abv_ne (fun e => hw (e.symm ▸ h))
lemma mem_PUnits {p : ℕ} [Fact p.Prime] (h : v.resPrime.val = p) :
    Units.mk0 _ ha.coe_ne_zero ∈ PUnits K p :=
  ha.mem_SUnits (Set.mem_singleton_iff.mpr (Subtype.ext h))
end IsUniformizerPower
end
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adele.Ray ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Filter Topology NumberField
open scoped RestrictedProduct Classical
variable {K : Type*} [Field K] [NumberField K]
namespace RProd
open RestrictedProduct
variable {ι : Type*} {X : ι → Type*} {A : (i : ι) → Set (X i)}
public def pi (U : (i : ι) → Set (X i)) : Set (Πʳ i, [X i, A i]) := {x | ∀ i, x i ∈ U i}
variable [∀ i, TopologicalSpace (X i)] {U : (i : ι) → Set (X i)}
    {x : Πʳ i, [X i, A i]}
lemma mem_nhds_pi (ha : ∀ i, IsOpen (A i))
    (hU : ∀ i, U i ∈ 𝓝 (x i)) (he : ∀ᶠ i in cofinite, A i ⊆ U i) :
    pi U ∈ 𝓝 x := by
  obtain ⟨hc, S, hs, hx⟩ := (tendsto_iff ha).mp (tendsto_id (x := 𝓝 x))
  let T := S ∩ {i | A i ⊆ U i}
  have ht : Tᶜ.Finite := inter_mem hs he
  have hu : ∀ᶠ y in 𝓝 x, ∀ i ∈ Tᶜ, y i ∈ U i :=
    (eventually_all_finite ht).mpr fun i _ => hc i (hU i)
  filter_upwards [hx, hu] with y hy hu' i
  by_cases hi : i ∈ T
  · exact hi.2 (hy i hi.1)
  exact hu' i hi
lemma isOpen_pi (ha : ∀ i, IsOpen (A i))
    (hU : ∀ i, IsOpen (U i)) (he : ∀ᶠ i in cofinite, A i ⊆ U i) :
    IsOpen (pi U : Set (Πʳ i, [X i, A i])) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => mem_nhds_pi ha (fun i => (hU i).mem_nhds (hx i)) he
lemma exists_pi (ha : ∀ i, IsOpen (A i)) {s : Set (Πʳ i, [X i, A i])} (hs : s ∈ 𝓝 x) :
    ∃ U, (∀ i, U i ∈ 𝓝 (x i)) ∧ (∀ᶠ i in cofinite, U i = A i) ∧ pi U ⊆ s := by
  let S := {i | x i ∈ A i}
  let x' : Πʳ i, [X i, A i]_[𝓟 S] := ⟨x, fun _ hi => hi⟩
  have h : cofinite ≤ 𝓟 S := le_principal_iff.mpr x.2
  have h' : inclusion X A h ⁻¹' s ∈ 𝓝 x' := (continuous_inclusion h).tendsto x' hs
  rw [isEmbedding_coe_of_principal.isInducing.nhds_eq_comap, nhds_pi, mem_comap] at h'
  obtain ⟨t, ht, hts⟩ := h'
  obtain ⟨I, hI, u, hu, hut⟩ := Filter.mem_pi.mp ht
  let U i := {y | (i ∈ S → y ∈ A i) ∧ (i ∈ I → y ∈ u i)}
  refine ⟨U, fun i => ?_, ?_, fun y hy => ?_⟩
  · dsimp only [U]
    refine inter_mem ?_ (mem_of_superset (hu i) (fun _ h' _ => h'))
    by_cases hi : i ∈ S
    · exact mem_of_superset ((ha i).mem_nhds hi) (fun _ ha' _ => ha')
    exact mem_of_superset univ_mem (fun _ _ hi' => (hi hi').elim)
  · have : Iᶜ ∈ cofinite := by simpa
    filter_upwards [le_principal_iff.mp h, this] with i hi hi'
    ext
    simp [U, hi, show i ∉ I from hi']
  · let y' : Πʳ i, [X i, A i]_[𝓟 S] := ⟨y, fun i hi => (hy i).1 hi⟩
    exact @hts y' (hut fun i => (hy i).2)
lemma isCompact_pi (ha : ∀ i, IsOpen (A i)) (hU : ∀ i, IsCompact (U i))
    (he : ∀ᶠ i in cofinite, U i ⊆ A i) :
    IsCompact (pi U : Set (Πʳ i, [X i, A i])) := by
  have (i : ι) : CompactSpace (U i) := isCompact_iff_compactSpace.mp (hU i)
  let f (y : Π i, U i) : Πʳ i, [X i, A i] :=
    ⟨fun i => y i, he.mono fun i hi => hi (y i).2⟩
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ => (tendsto_iff ha).mpr
      ⟨fun i => (continuous_subtype_val.comp (continuous_apply i)).tendsto _,
        _, he, .of_forall fun y i hi => hi (y i).2⟩
  have hr : Set.range f = pi U := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, rfl⟩ i; exact (y i).2
    exact fun y hy => ⟨fun i => ⟨y i, hy i⟩, rfl⟩
  exact hr ▸ isCompact_range hc
end RProd
namespace Adele
public def pi (U : ∀ v : Place K, Set v.Completion) : Set (Adele K) := RProd.pi U
variable {U : ∀ v : Place K, Set v.Completion}
lemma mem_pi (x : Adele K) : x ∈ pi U ↔ ∀ v, x v ∈ U v := Iff.rfl
lemma pi_mem_nhds {x : Adele K}
    (h : ∀ v, U v ∈ 𝓝 (x v)) (he : ∀ᶠ v in cofinite, (v.subring : Set _) ⊆ U v) :
    pi U ∈ 𝓝 x :=
  RProd.mem_nhds_pi Place.isOpen_subring h he
lemma exists_pi {x : Adele K} {s : Set (Adele K)} (hs : s ∈ 𝓝 x) :
    ∃ U, (∀ v, U v ∈ 𝓝 (x v)) ∧
      (∀ᶠ v in cofinite, U v = (v.subring : Set _)) ∧ pi U ⊆ s :=
  RProd.exists_pi Place.isOpen_subring hs
lemma isOpen_pi (h : ∀ v, IsOpen (U v))
    (he : ∀ᶠ v in cofinite, (v.subring : Set _) ⊆ U v) :
    IsOpen (pi U) := RProd.isOpen_pi Place.isOpen_subring h he
lemma isCompact_pi (h : ∀ v, IsCompact (U v))
    (he : ∀ᶠ v in cofinite, U v ⊆ (v.subring : Set _)) :
    IsCompact (pi U) := RProd.isCompact_pi Place.isOpen_subring h he
end Adele
namespace Idele
public def pi (U : ∀ v : Place K, Set v.Completionˣ) : Set (Idele K) := RProd.pi U
variable {U : ∀ v : Place K, Set v.Completionˣ}
lemma mem_pi (x : Idele K) : x ∈ pi U ↔ ∀ v, x v ∈ U v := Iff.rfl
lemma pi_mem_nhds {x : Idele K}
    (h : ∀ v, U v ∈ 𝓝 (x v)) (he : ∀ᶠ v in cofinite, (v.subgroup : Set _) ⊆ U v) :
    pi U ∈ 𝓝 x :=
  RProd.mem_nhds_pi Place.isOpen_subgroup h he
lemma exists_pi {x : Idele K} {s : Set (Idele K)} (hs : s ∈ 𝓝 x) :
    ∃ U, (∀ v, U v ∈ 𝓝 (x v)) ∧
      (∀ᶠ v in cofinite, U v = (v.subgroup : Set _)) ∧ pi U ⊆ s :=
  RProd.exists_pi Place.isOpen_subgroup hs
lemma isOpen_pi (h : ∀ v, IsOpen (U v))
    (he : ∀ᶠ v in cofinite, (v.subgroup : Set _) ⊆ U v) :
    IsOpen (pi U) := RProd.isOpen_pi Place.isOpen_subgroup h he
lemma isCompact_pi (h : ∀ v, IsCompact (U v))
    (he : ∀ᶠ v in cofinite, U v ⊆ (v.subgroup : Set _)) :
    IsCompact (pi U) := RProd.isCompact_pi Place.isOpen_subgroup h he
end Idele
namespace Idele
variable {v : Place K} {x : Idele K} {U : ∀ v : Place K, Subgroup v.Completionˣ}
    {H : Subgroup (Idele K)}
public def box (V : ∀ v : Place K, Subgroup v.Completionˣ) : Subgroup (Idele K) where
  carrier := pi fun v => V v
  one_mem' := fun v => (V v).one_mem
  mul_mem' hx hy v := (V v).mul_mem (hx v) (hy v)
  inv_mem' hx v := (V v).inv_mem (hx v)
lemma mem_box : x ∈ box U ↔ ∀ v, x v ∈ U v := Iff.rfl
lemma box_mono : Monotone (box (K := K)) :=
  fun _ _ h _ hx v => h v (hx v)
lemma single_mem_box {y : v.Completionˣ} : single v y ∈ box U ↔ y ∈ U v := by
  constructor
  · intro h; simpa using h v
  intro h w
  rcases eq_or_ne w v with rfl | hne
  · simpa
  simp [single_ne hne]
lemma isOpen_box (h : ∀ w, IsOpen (U w : Set w.Completionˣ)) (he : ∀ᶠ w in cofinite, w.subgroup ≤ U w) :
    IsOpen (box U : Set (Idele K)) := isOpen_pi h he
lemma prod_single_apply (s : Finset (Place K)) (x : ∀ v : Place K, v.Completionˣ)
    (w : Place K) :
    (∏ v ∈ s, single v (x v)) w = if w ∈ s then x w else 1 := by
  rw [prod_apply]
  split
  · rw [Finset.prod_eq_single_of_mem w ‹_› (by intro a _ h; simp [single_ne h.symm]),
      single_same]
  · apply Finset.prod_eq_one
    exact fun a ha => single_ne (by rintro rfl; contradiction) _
lemma hasProd_single (x : Idele K) : HasProd (fun w => single w (x w)) x := by
  change Tendsto _ atTop (𝓝 x)
  refine tendsto_iff.mpr ⟨fun w => ?_, _, x.2, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({w} : Finset (Place K))] with s hs
    rw [prod_single_apply, if_pos (hs (by simp))]
  · exact .of_forall fun s w hw => by rw [prod_single_apply]; split; exact hw; simp
lemma mem_of_single (hH : IsClosed (H : Set (Idele K)))
    (hx : ∀ w, single w (x w) ∈ H) : x ∈ H :=
  hH.mem_of_tendsto (hasProd_single x) (.of_forall fun _ => H.prod_mem (fun w _ => hx w))
lemma box_le (hH : IsClosed (H : Set (Idele K)))
    (hx : ∀ w, U w ≤ H.comap (single w)) : box U ≤ H :=
  fun _ hy => mem_of_single hH (fun w => hx w (hy w))
lemma hom_ext {G : Type*} [CommMonoid G] [TopologicalSpace G] [T2Space G]
    {f g : Idele K →* G} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ w y, f (single w y) = g (single w y)) : f = g := by
  apply MonoidHom.ext
  intro x
  refine ((hasProd_single x).map f hf).unique ?_
  simpa only [Function.comp_def, h] using (hasProd_single x).map g hg
lemma eventually_single_le (hH : IsOpen (H : Set (Idele K))) :
    ∀ᶠ w in cofinite, w.subgroup ≤ H.comap (single w) := by
  obtain ⟨V, hV, he, hVH⟩ := exists_pi (hH.mem_nhds H.one_mem)
  filter_upwards [he] with w hw y hy
  apply hVH
  intro v
  rcases eq_or_ne v w with rfl | hne
  · rw [single_same, hw]
    exact hy
  rw [single_ne hne]
  exact mem_of_mem_nhds (hV v)
lemma isOpen_iff_single : IsOpen (H : Set (Idele K)) ↔
    IsClosed (H : Set (Idele K)) ∧
    (∀ w, IsOpen (H.comap (single w) : Set w.Completionˣ)) ∧
    (∀ᶠ w in cofinite, w.subgroup ≤ H.comap (single w)) := by
  constructor
  · exact fun h => ⟨H.isClosed_of_isOpen h,
      fun w => h.preimage (continuous_single w), eventually_single_le h⟩
  · rintro ⟨hc, ho, he⟩
    exact H.isOpen_of_mem_nhds (mem_of_superset
      ((isOpen_box ho he).mem_nhds (box _).one_mem)
      (box_le hc (fun _ => le_rfl)))
variable {S : Set (Place K)}
public def block (S : Set (Place K)) : Idele K →* ((v : S) → v.val.Completionˣ) where
  toFun y w := y w
  map_one' := rfl
  map_mul' _ _ := rfl
@[simp] lemma block_apply (y : Idele K) (w : S) : block S y w = y w := rfl
lemma continuous_block (S : Set (Place K)) : Continuous (block S) :=
  continuous_pi fun w => continuous_eval w.val
lemma denseRange_diag (hS : S.Finite) : DenseRange ((block S).comp diag) := by
  have := hS.fintype
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  rcases isEmpty_or_nonempty S with h | ⟨⟨w⟩⟩
  · exact ⟨y, hy, 1, Subsingleton.elim _ _⟩
  let f (z : (w : S) → w.val.Completionˣ) (w : S) := (z w : w.val.Completion)
  have hf : IsOpenMap f := IsOpenMap.piMap (f := fun v : S => @Units.val v.val.Completion _)
    (fun _ => Units.isOpenEmbedding_val.isOpenMap) (by simp)
  obtain ⟨a, z, hz, he⟩ := (Place.denseRange_algebraMap_pi (v := fun v : S => v.val)
    Subtype.val_injective).exists_mem_open (hf s hs) ⟨f y, y, hy, rfl⟩
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    exact (z w).ne_zero (congrFun he w)
  exact ⟨z, hz, Units.mk0 a ha, funext fun v => Units.ext (congrFun he.symm v)⟩
public def packs (S : Set (Place K)) (hS : S.Finite) :
    ((v : S) → v.val.Completionˣ) →* Idele K where
  toFun y := ⟨fun w => if hw : w ∈ S then y ⟨w, hw⟩ else 1, by
    filter_upwards [show Sᶜ ∈ cofinite by simpa] with w hw
    simp [show w ∉ S from hw]⟩
  map_one' := ext fun w => by change (if _ : w ∈ S then (1 : w.Completionˣ) else 1) = 1; split <;> rfl
  map_mul' y z := ext fun w => by
    change (if h : w ∈ S then y ⟨w, h⟩ * z ⟨w, h⟩ else (1 : w.Completionˣ)) =
      (if h : w ∈ S then y ⟨w, h⟩ else (1 : w.Completionˣ)) *
        (if h : w ∈ S then z ⟨w, h⟩ else (1 : w.Completionˣ))
    split
    · rfl
    · simp
section
variable (hS : S.Finite) (y : (v : S) → v.val.Completionˣ)
lemma packs_of_mem (hv : v ∈ S) : packs S hS y v = y ⟨v, hv⟩ := dif_pos hv
lemma packs_of_notMem (hv : v ∉ S) : packs S hS y v = 1 := dif_neg hv
@[simp] lemma block_packs : block S (packs S hS y) = y := funext fun w => packs_of_mem hS y w.property
lemma block_surjective (hS : S.Finite) : Function.Surjective (block S) :=
  fun z => ⟨_, block_packs hS z⟩
lemma continuous_packs : Continuous (packs S hS) := by
  apply continuous_of_eventually
  · intro w
    by_cases hw : w ∈ S
    · simp only [packs_of_mem _ _ hw]; exact continuous_apply _
    · simp only [packs_of_notMem _ _ hw]; exact continuous_const
  · filter_upwards [show Sᶜ ∈ cofinite by simpa] with w hw z
    rw [packs_of_notMem _ _ hw]; exact w.subgroup.one_mem
include hS in
lemma isOpenMap_block : IsOpenMap (block S) := by
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one, Filter.le_map_iff]
  intro U hU
  have : (packs S hS) ⁻¹' U ∈ 𝓝 1 :=
    (continuous_packs hS).tendsto 1 (by simpa)
  exact mem_of_superset this (fun z hz => ⟨_, hz, block_packs hS z⟩)
end
lemma ker_block_le (hH : IsClosed (H : Set (Idele K)))
    (hs : ∀ w ∉ S, (single w).range ≤ H) : (block S).ker ≤ H := by
  intro y hy
  refine mem_of_single hH (fun w => ?_)
  by_cases hw : w ∈ S
  · have : y w = 1 := congrFun (show block S y = 1 from hy) ⟨w, hw⟩
    rw [this, map_one]
    exact H.one_mem
  exact hs w hw ⟨_, rfl⟩
lemma eq_top (hH : IsClosed (H : Set (Idele K))) (hd : diag.range ≤ H)
    (hs : ∀ᶠ w in cofinite, (single w).range ≤ H) : H = ⊤ := by
  let S : Set (Place K) := {w | ¬(single w).range ≤ H}
  have hS : S.Finite := hs
  have he : (H.map (block S)).comap (block S) = H :=
    Subgroup.comap_map_eq_self (ker_block_le hH (fun _ hw => not_not.mp hw))
  have hc : IsClosed (H.map (block S) : Set ((v : S) → v.val.Completionˣ)) := by
    apply ((isOpenMap_block hS).isQuotientMap (continuous_block S)
      (block_surjective hS)).isClosed_preimage.mp
    change IsClosed ((H.map (block S)).comap (block S) : Set (Idele K))
    rwa [he]
  rw [← he]
  apply top_unique
  intro y _
  apply closure_minimal _ hc (denseRange_diag hS (block S y))
  rintro _ ⟨a, rfl⟩
  exact ⟨diag a, hd ⟨a, rfl⟩, rfl⟩
lemma mem_subgroup_ord {v : FinPlace K} {y : (Place.fin v).Completionˣ} :
    v.ord y = 0 ↔ y ∈ (Place.fin v).subgroup := by
  simp [FinPlace.ord_eq_iff]
lemma single_range_le_of_ord {v : FinPlace K} {y : (Place.fin v).Completionˣ}
    (huge : (Place.fin v).subgroup ≤ H.comap (single (.fin v)))
    (ho : v.ord y = 1) (hy : single (.fin v) y ∈ H) :
    (single (.fin v)).range ≤ H := by
  rintro _ ⟨z, rfl⟩
  have hy' : single (.fin v) (y ^ v.ord z) ∈ H := by
    rw [map_zpow]; exact H.zpow_mem hy _
  rw [← div_mul_cancel (single (.fin v) z) (single (.fin v) (y ^ v.ord z))]
  refine H.mul_mem ?_ hy'
  rw [← map_div]
  apply huge
  rw [← mem_subgroup_ord]
  change v.ordHom (z / y ^ v.ord z) = 1
  rw [map_div, div_eq_one, map_zpow, show v.ordHom y = Multiplicative.ofAdd 1 from ho]
  apply Multiplicative.toAdd.injective
  simp
  rfl
lemma eq_top_of_uniformizers (hH : IsOpen (H : Set (Idele K))) (hd : diag.range ≤ H)
    (hs : ∀ᶠ w : FinPlace K in cofinite,
      ∃ y, w.ord y = 1 ∧ single (.fin w) y ∈ H) : H = ⊤ := by
  apply eq_top (H.isClosed_of_isOpen hH) hd
  rw [Place.eventually_iff_fin]
  filter_upwards [hs, Place.eventually_iff_fin.mp (eventually_single_le hH)]
    with w ⟨y, ho, hy⟩ huge
  exact single_range_le_of_ord huge ho hy
public def level (S : Set (Place K)) : Subgroup (Idele K) :=
  box fun w => if w ∈ S then ⊤ else w.subgroup
lemma mem_level : x ∈ level S ↔ ∀ v ∉ S, x v ∈ v.subgroup := by
  rw [level, mem_box]
  exact forall_congr' fun v => by split <;> simp [*]
lemma level_mono : Monotone (level (K := K)) :=
  fun _ _ h _ hx => mem_level.mpr fun v hv => (mem_level.mp hx) _ (mt (@h v) hv)
lemma isOpen_level (S : Set (Place K)) : IsOpen (level S : Set (Idele K)) := by
  apply isOpen_box
  · intro w
    split
    · exact isOpen_univ
    · exact w.isOpen_subgroup
  · exact .of_forall fun w => by split <;> simp
lemma single_mem_level (y : v.Completionˣ) :
    single v y ∈ level S ↔ (v ∉ S → y ∈ v.subgroup) := by
  rw [level, single_mem_box]
  split <;> simp [*]
lemma packs_mem_level (hS : S.Finite) (y : (v : S) → v.val.Completionˣ) :
    packs S hS y ∈ level S :=
  mem_level.mpr fun w hw => by rw [packs_of_notMem _ _ hw]; simp
public def tail (S : Set (Place K)) : Subgroup (Idele K) :=
  level S ⊓ (block S).ker
lemma mem_tail : x ∈ tail S ↔ x ∈ level S ∧ block S x = 1 := Iff.rfl
lemma mem_tail_iff : x ∈ tail S ↔ (∀ w, x w ∈ w.subgroup) ∧ ∀ w ∈ S, x w = 1 := by
  rw [mem_tail, mem_level, funext_iff]
  simp only [Subtype.forall, block_apply, Pi.one_apply]
  refine ⟨fun ⟨h, hh⟩ => ⟨fun w => ?_, hh⟩,
    fun ⟨h, hh⟩ => ⟨fun w _ => h w, hh⟩⟩
  by_cases hw : w ∈ S
  · rw [hh w hw]; simp
  exact h w hw
lemma tail_eq_box (S : Set (Place K)) :
    tail S = box (fun w => if w ∈ S then ⊥ else w.subgroup) := by
  apply Subgroup.ext
  intro x
  rw [mem_tail_iff, mem_box, ← forall_and]
  exact forall_congr' fun w => by
    by_cases hw : w ∈ S
    · simp [hw]
      intro h; simp [h]
    simp [hw]
lemma tail_anti : Antitone (tail (K := K)) := by
  intro s t h x hx
  rw [mem_tail_iff] at hx ⊢
  exact ⟨hx.1, fun w hw => hx.2 w (h hw)⟩
lemma tail_le_level (S T : Set (Place K)) : tail S ≤ level T :=
  fun _ hx => mem_level.mpr fun w _ => (mem_tail_iff.mp hx).1 w
lemma div_packs_block_mem_tail (hS : S.Finite) (hx : x ∈ level S) :
    x / packs S hS (block S x) ∈ tail S :=
  mem_tail.mpr ⟨(level S).div_mem hx (packs_mem_level _ _), by simp⟩
lemma isCompact_tail (hs : ∀ v : Place K, v.IsInf → v ∈ S) :
    IsCompact (tail S : Set (Idele K)) := by
  rw [tail_eq_box]
  apply isCompact_pi
  · intro w
    dsimp only
    split
    · exact isCompact_singleton
    · exact w.isCompact_subgroup (mt (hs w) ‹_›)
  · refine .of_forall fun w => ?_
    exact show (if w ∈ S then ⊥ else w.subgroup) ≤ w.subgroup from by split <;> simp
lemma tail_le_iff (hH : IsClosed (H : Set (Idele K))) :
    tail S ≤ H ↔ ∀ w ∉ S, w.subgroup ≤ H.comap (single w) := by
  rw [tail_eq_box]
  constructor
  · intro h w hw y hy
    apply h
    rw [single_mem_box, if_neg hw]; exact hy
  · intro h
    exact box_le hH (fun w => by split; exact bot_le; exact h w ‹_›)
lemma exists_places (hS : S.Finite) :
    ∃ s : Set Nat.Primes, s.Finite ∧ S ⊆ places K s :=
  ⟨_, (hS.image Place.base).preimage (Option.some_injective _).injOn, by
    rintro (_|v) hv
    · exact inf_mem_places _
    exact ⟨_, hv, rfl⟩⟩
lemma exists_tail_le (hH : IsOpen (H : Set (Idele K))) :
    ∃ s : Set Nat.Primes, s.Finite ∧ tail (places K s) ≤ H := by
  have h : {w | ¬w.subgroup ≤ H.comap (single w)}.Finite := eventually_single_le hH
  obtain ⟨s, hs, h⟩ := exists_places h
  exact ⟨s, hs, (tail_le_iff (H.isClosed_of_isOpen hH)).mpr fun _ hw => of_not_not (fun hx => hw (h hx))⟩
variable (K) in
public abbrev restricted (s : Set Nat.Primes) : Subgroup (Idele K) :=
  level (places K s)
lemma restricted_mono : Monotone (restricted K) :=
  level_mono.comp places_mono
lemma exists_restricted (x : Idele K) :
    ∃ s : Set Nat.Primes, s.Finite ∧ x ∈ restricted K s := by
  have h : {w | x w ∉ w.subgroup}.Finite := x.2
  obtain ⟨s, hs, h⟩ := exists_places h
  exact ⟨s, hs, mem_level.mpr fun w hw => of_not_not (fun hx => hw (h hx))⟩
@[simp] lemma diag_mem_restricted (s : Set Nat.Primes) (a : Kˣ) :
    diag a ∈ restricted K s ↔ a ∈ SUnits K s := by
  rw [mem_level, mem_SUnits]
  constructor
  · exact fun h v hv => by simpa using h (.fin v) hv
  · rintro h (_ | v) hv
    · exact (hv (inf_mem_places _)).elim
    · simpa using h v hv
variable (K) in
public def Clears (s : Set Nat.Primes) : Prop :=
  restricted K s ⊔ diag.range = ⊤
lemma Clears.mono {s t : Set Nat.Primes} (h : Clears K s) (hle : s ⊆ t) :
    Clears K t := by
  unfold Clears at *
  apply top_unique
  exact h.ge.trans (sup_le_sup (restricted_mono hle) le_rfl)
public def clearsPow (S : Set (Place K)) (m : ℕ) : Prop :=
  ∀ x : Idele K, x ^ m ∈ level S ⊔ diag.range
lemma Clears.clearsPow {s : Set Nat.Primes} (h : Clears K s) :
    Idele.clearsPow (places K s) 1 := fun _ => h.symm ▸ Subgroup.mem_top _
section Extend
variable {m : ℕ} (h : clearsPow S m) {G : Type*} [CommGroup G] (f : level S →* G)
    (hf : ∀ a (ha : diag a ∈ level S), f ⟨diag a, ha⟩ = 1)
public def represents (S : Set (Place K)) (m : ℕ) (x : Idele K) (y : level S) : Prop :=
  x ^ m / (y : Idele K) ∈ diag.range
lemma clearsPow.represents (h : clearsPow S m) (x : Idele K) :
    ∃ y, represents S m x y := by
  obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup.mp (h x)
  refine ⟨⟨y, hy⟩, ?_⟩
  change x ^ m / y ∈ diag.range
  rwa [← e, mul_div_cancel_left]
public def extendFun (h : clearsPow S m) (f : level S →* G) (x : Idele K) : G :=
  f (h.represents x).choose
include hf
lemma extendFun_eq {x : Idele K} {y : level S} (hy : represents S m x y) :
    extendFun h f x = f y := by
  let z := (h.represents x).choose
  change f z = f y
  have hz : represents S m x z := (h.represents x).choose_spec
  have hh : (z : Idele K) / y ∈ diag.range := by
    have he := diag.range.div_mem hy hz
    rwa [div_div_div_cancel_left] at he
  obtain ⟨a, ha⟩ := hh
  have ha' : diag a ∈ level S := ha ▸ (level S).div_mem z.2 y.2
  rw [← div_eq_one, ← map_div, show z / y = ⟨diag a, ha'⟩ from Subtype.ext ha.symm, hf]
public def extend (h : clearsPow S m) (f : level S →* G)
    (hf : ∀ a (ha : diag a ∈ level S), f ⟨diag a, ha⟩ = 1) :
    Idele K →* G where
  toFun := extendFun h f
  map_one' := by
    have : represents S m 1 1 := by simp [represents]
    rw [extendFun_eq h f hf this, map_one]
  map_mul' x y := by
    obtain ⟨u, hu⟩ := h.represents x
    obtain ⟨v, hv⟩ := h.represents y
    rw [extendFun_eq h f hf hu, extendFun_eq h f hf hv, ← map_mul]
    apply extendFun_eq h f hf
    rw [represents, mul_pow, Subgroup.coe_mul, mul_div_mul_comm]
    exact diag.range.mul_mem hu hv
@[simp] lemma extend_apply (y : level S) : extend h f hf y = f y ^ m := by
  rw [← map_pow]
  exact extendFun_eq h f hf (by simp [represents])
@[simp] lemma extend_diag (a : Kˣ) : extend h f hf (diag a) = 1 := by
  rw [← map_one f]
  exact extendFun_eq h f hf (by
    simp only [represents, Subgroup.coe_one, div_one, ← map_pow]
    exact ⟨_, rfl⟩)
lemma continuous_extend [TopologicalSpace G] [IsTopologicalGroup G] (hc : Continuous f) :
    Continuous (extend h f hf) := by
  apply continuous_of_continuousAt_one
  refine ContinuousWithinAt.continuousAt ?_ ((isOpen_level S).mem_nhds (level S).one_mem)
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ (level S).one_mem]
  exact ((hc.pow m).congr (fun y => (extend_apply h f hf y).symm)).continuousAt
lemma isOpen_ker_extend (hc : IsOpen (f.ker : Set (level S))) :
    IsOpen ((extend h f hf).ker : Set (Idele K)) := by
  have ho := ((isOpen_level S).isOpenMap_subtype_val _ hc)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine mem_of_superset (ho.mem_nhds ⟨1, f.ker.one_mem, rfl⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  change extend h f hf x = 1
  rw [extend_apply, show f x = 1 from hx, one_pow]
end Extend
variable {s : Set Nat.Primes}
lemma Clears.factor (h : Clears K s) (x : Idele K) :
    ∃ y ∈ restricted K s, ∃ a, x = y * diag a := by
  obtain ⟨y, hy, _, ⟨a, rfl⟩, e⟩ := Subgroup.mem_sup.mp
    (show x ∈ restricted K s ⊔ diag.range from h.symm ▸ Subgroup.mem_top _)
  exact ⟨y, hy, a, e.symm⟩
lemma Clears.packs_surjective (h : Clears K s) (hs : s.Finite)
    (ht : tail (places K s) ≤ H) (hd : diag.range ≤ H) :
    Function.Surjective
      ((QuotientGroup.mk' H).comp (packs (places K s) (places_finite hs))) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
  obtain ⟨y, hy, a, rfl⟩ := h.factor x
  use block (places K s) y
  rw [MonoidHom.comp_apply]
  symm
  apply QuotientGroup.eq_iff_div_mem.mpr
  rw [mul_comm y, mul_div_assoc]
  exact H.mul_mem (hd ⟨a, rfl⟩) (ht (div_packs_block_mem_tail _ hy))
lemma Clears.index_comap_packs (h : Clears K s) (hs : s.Finite)
    (ht : tail (places K s) ≤ H) (hd : diag.range ≤ H) :
    (H.comap (packs (places K s) (places_finite hs))).index = H.index := by
  let f := (QuotientGroup.mk' H).comp (packs (places K s) (places_finite hs))
  have : f.ker = H.comap (packs (places K s) (places_finite hs)) :=
    Subgroup.ext fun _ => QuotientGroup.eq_one_iff _
  rw [← this, Subgroup.index_ker, f.range_eq_top.mpr (h.packs_surjective hs ht hd)]
  simp [Subgroup.index]
lemma packs_block_mem (hS : S.Finite) (ht : tail S ≤ H) (hx : x ∈ level S) :
    packs S hS (block S x) ∈ H ↔ x ∈ H := by
  rw [← H.mul_mem_cancel_left (ht (div_packs_block_mem_tail hS hx)),
    div_mul_cancel]
lemma comap_packs_ray (hs : s.Finite)
    (h₁ : tail (places K s) ≤ H) (h₂ : H ≤ restricted K s) :
    (H ⊔ diag.range).comap (packs (places K s) (places_finite hs)) =
      H.comap (packs (places K s) (places_finite hs)) ⊔
        (SUnits K s).map ((block (places K s)).comp diag) := by
  let T := places K s
  have ht := places_finite (K := K) hs
  apply le_antisymm
  · intro y hy
    change packs T ht y ∈ H ⊔ diag.range at hy
    obtain ⟨x, hx, _, ⟨a, rfl⟩, e⟩ := Subgroup.mem_sup.mp hy
    have ha : a ∈ SUnits K s :=
      (diag_mem_restricted ..).mp (((restricted K s).mul_mem_cancel_left (h₂ hx)).mp
        (e.symm ▸ packs_mem_level ht y))
    refine Subgroup.mem_sup.mpr ⟨block T x, (packs_block_mem ht h₁ (h₂ hx)).mpr hx,
      block T (diag a), ⟨a, ha, rfl⟩, ?_⟩
    rw [← map_mul, e, block_packs]
  · refine sup_le (Subgroup.comap_mono le_sup_left) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (packs_block_mem ht (h₁.trans le_sup_left)
      ((diag_mem_restricted ..).mpr ha)).mpr (Subgroup.mem_sup_right ⟨a, rfl⟩)
lemma Clears.ray_index (h : Clears K s) (hs : s.Finite)
    (h₁ : tail (places K s) ≤ H) (h₂ : H ≤ restricted K s) :
    (H ⊔ diag.range).index =
      (H.comap (packs (places K s) (places_finite hs)) ⊔
        (SUnits K s).map ((block (places K s)).comp diag)).index := by
  rw [← comap_packs_ray hs h₁ h₂]
  exact (h.index_comap_packs hs (h₁.trans le_sup_left) le_sup_right).symm
end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adele.Norm ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Filter Topology NumberField
open scoped RestrictedProduct Classical
variable {K : Type*} [Field K] [NumberField K]
variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
variable {v : Place K} {w : Place L}
namespace Place
variable {i : K →+* L}
lemma mapUnits_mem (h : w.comap i = v) (x : v.Completionˣ) :
    mapUnits h x ∈ w.subgroup ↔ x ∈ v.subgroup := by
  subst v
  rw [mem_subgroup, mem_subgroup, isInf_comap, norm_mapUnits]
lemma normMap_mem (h : w.comap i = v) (y : w.Completionˣ) :
    normMap h y ∈ v.subgroup ↔ y ∈ w.subgroup := by
  subst v
  rw [mem_subgroup, mem_subgroup, isInf_comap, norm_normMap,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) (relDeg_pos _ _).ne']
end Place
namespace Idele
variable (i : K →+* L)
public def map : Idele K →* Idele L :=
  RestrictedProduct.mapAlongMonoidHom (fun v : Place K => v.Completionˣ)
    (fun w : Place L => w.Completionˣ) (Place.comap i) (Place.tendsto_comap i)
    (fun _ => Place.mapUnits rfl)
    (.of_forall fun _ _ => (Place.mapUnits_mem rfl _).mpr)
lemma map_apply (x : Idele K) (w : Place L) :
    map i x w = Place.mapUnits (i := i) rfl (x (w.comap i)) := rfl
variable {i} in
lemma map_apply_of (h : w.comap i = v) (x : Idele K) :
    map i x w = Place.mapUnits h (x v) := by subst v; rfl
lemma map_injective : Function.Injective (map i) := by
  intro x y he
  apply ext
  intro v
  let z := Classical.ofNonempty (α := Place.Above i v)
  apply Place.mapUnits_injective z.property
  rw [← map_apply_of, ← map_apply_of, he]
lemma continuous_map : Continuous (map i) :=
  RestrictedProduct.mapAlong_continuous
    (fun v : Place K => v.Completionˣ) (fun w : Place L => w.Completionˣ)
    (A₁ := fun v : Place K => v.subgroup) (A₂ := fun w : Place L => w.subgroup)
    (Place.comap i) (Place.tendsto_comap i)
    (fun _ => Place.mapUnits rfl)
    (.of_forall fun _ _ => (Place.mapUnits_mem rfl _).mpr)
    (fun _ => Place.continuous_mapUnits rfl)
@[simp] lemma map_diag (a : Kˣ) :
    map i (diag a) = diag (Units.map i.toMonoidHom a) :=
  ext fun w => Place.mapUnits_algebraUnits (i := i) (w := w) rfl a
@[simp] lemma map_id : map (RingHom.id K) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  apply ext
  intro v
  rw [map_apply_of v.comap_id, Place.mapUnits_id]
  rfl
lemma map_comp (j : L →+* M) : map (j.comp i) = (map j).comp (map i) := by
  apply MonoidHom.ext
  intro x
  apply ext
  intro u
  rw [map_apply_of (Place.comap_comp ..), MonoidHom.comp_apply, map_apply, map_apply]
  exact Place.mapUnits_comp rfl rfl _
lemma map_single (v : Place K) (a : v.Completionˣ) :
    map i (single v a) = ∏ z : Place.Above i v, single z.val (Place.mapUnits z.property a) := by
  apply ext
  intro w
  rw [prod_apply]
  by_cases hw : w.comap i = v
  · rw [map_apply_of hw, single_same,
      Finset.prod_eq_single_of_mem (⟨w, hw⟩ : Place.Above i v) (Finset.mem_univ _)]
    · exact (single_same w _).symm
    intro z _ hne
    exact single_ne (fun e => hne (Subtype.ext e.symm)) _
  · rw [map_apply, single_ne hw, map_one]
    refine (Finset.prod_eq_one (fun z _ => single_ne ?_ _)).symm
    rintro rfl
    exact hw z.property
public def normMap : Idele L →* Idele K where
  toFun y := ⟨fun v => ∏ z : Place.Above i v, Place.normMap z.property (y z.val),
    (Place.eventually_above i y.2).mono fun v hv =>
      v.subgroup.prod_mem (fun z _ => (Place.normMap_mem _ _).mpr (hv z))⟩
  map_one' := ext fun _ => Finset.prod_eq_one (fun _ _ => map_one _)
  map_mul' y z := ext fun v => by
    change (∏ w : Place.Above i v, Place.normMap w.property ((y * z) w.val)) = _ * _
    simp only [RestrictedProduct.mul_apply, map_mul, Finset.prod_mul_distrib]
    rfl
lemma normMap_apply (y : Idele L) (v : Place K) :
    normMap i y v = ∏ z : Place.Above i v, Place.normMap z.property (y z.val) := rfl
lemma normMap_apply_fin (y : Idele L) (v : FinPlace K) :
    normMap i y (.fin v) =
      ∏ z : FinPlace.Above i v, Place.normMap (FinPlace.over_ z.property) (y (.fin z.val)) :=
  ((FinPlace.aboveEquiv i v).prod_comp (fun w => Place.normMap w.property (y w.val))).symm
variable {i} in
lemma normMap_apply_of (h : w.comap i = v) (uniq : ∀ z, z.comap i = v → z = w) (y : Idele L) :
    normMap i y v = Place.normMap h (y w) := by
  rw [normMap_apply, Finset.prod_eq_single_of_mem (⟨w, h⟩ : Place.Above i v)
    (Finset.mem_univ _)]
  exact fun z _ hne => (hne (Subtype.ext (uniq _ z.property))).elim
variable {i} in
lemma normMap_single (h : w.comap i = v) (y : w.Completionˣ) :
    normMap i (single w y) = single v (Place.normMap h y) := by
  apply ext
  intro u
  rw [normMap_apply]
  rcases eq_or_ne u v with rfl | hne
  · rw [Finset.prod_eq_single_of_mem (⟨w, h⟩ : Place.Above i u) (Finset.mem_univ _)]
    · simp
    intro z _ hne
    rw [single_ne (fun e => hne (Subtype.ext e)), map_one]
  rw [single_ne hne]
  refine Finset.prod_eq_one fun z _ => ?_
  have : z.val ≠ w := by rintro rfl; exact hne (z.property.symm.trans h)
  rw [single_ne this, map_one]
lemma normMap_apply_mem (y : Idele L) {v : Place K}
    (hy : ∀ w : Place.Above i v, y w.val ∈ w.val.subgroup) :
    normMap i y v ∈ v.subgroup :=
  v.subgroup.prod_mem (fun w _ => (Place.normMap_mem w.property _).mpr (hy w))
lemma continuous_normMap : Continuous (normMap i) := by
  refine continuous_iff_continuousAt.mpr fun y => tendsto_iff.mpr ⟨fun v => ?_, ?_⟩
  · simp only [normMap_apply]
    exact (continuous_finsetProd _ (fun w _ =>
      (Place.continuous_normMap _).comp (continuous_eval w.val))).tendsto y
  · obtain ⟨-, S, hs, he⟩ := tendsto_iff.mp (tendsto_id (x := 𝓝 y))
    exact ⟨_, Place.eventually_above i (show ∀ᶠ w in cofinite, w ∈ S from hs),
      he.mono fun z hz _ hv => normMap_apply_mem i z (fun w => hz _ (hv w))⟩
@[simp] lemma normMap_id : normMap (RingHom.id K) = MonoidHom.id _ := by
  refine hom_ext (continuous_normMap _) continuous_id ?_
  intro v x
  rw [normMap_single v.comap_id, Place.normMap_id]; rfl
lemma normMap_comp (j : L →+* M) :
    normMap (j.comp i) = (normMap i).comp (normMap j) := by
  refine hom_ext (continuous_normMap _) ((continuous_normMap _).comp (continuous_normMap _)) ?_
  intro v x
  rw [MonoidHom.comp_apply, normMap_single (Place.comap_comp ..), normMap_single rfl,
    normMap_single rfl, ← Place.normMap_comp]
lemma normMap_equiv (e : K ≃+* L) :
    normMap e.toRingHom = map e.symm.toRingHom := by
  apply MonoidHom.ext
  intro y
  apply ext
  intro v
  let w : Place.Above e.toRingHom v := Classical.ofNonempty
  have hu (z) (hz : Place.comap e.toRingHom z = v) : z = w.val :=
    congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : Place.Above e.toRingHom v) w)
  rw [normMap_apply_of w.property hu, Place.normMap_equiv e,
    map_apply_of (Place.comap_symm_eq e w.property)]
lemma map_equiv (e : K ≃+* L) :
    map e.toRingHom = normMap e.symm.toRingHom :=
  (normMap_equiv e.symm).symm
lemma normMap_mapEquiv {F : Type*} [Field F] [NumberField F]
    (j : M →+* F) (e : K ≃+* M) (e' : L ≃+* F)
    (h : ∀ x, j (e x) = e' (i x)) (y : Idele L) :
    normMap j (map e'.toRingHom y) = map e.toRingHom (normMap i y) := by
  have he : e'.symm.toRingHom.comp j = i.comp e.symm.toRingHom := by
    refine RingHom.ext fun z => e'.injective ?_
    change e' (e'.symm (j z)) = e' (i (e.symm z))
    rw [← h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rw [map_equiv, map_equiv e, ← MonoidHom.comp_apply, ← normMap_comp, he, normMap_comp]
  rfl
lemma normMap_map (L : Type*) [Field L] [NumberField L] [Algebra K L] (x : Idele K) :
    normMap (algebraMap K L) (map (algebraMap K L) x) =
      x ^ Module.finrank K L := by
  apply ext
  intro v
  rw [normMap_apply, pow_apply, ← Place.sum_relDeg K L v, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_apply_of w.property, Place.normMap_mapUnits]
lemma map_mem_level (S : Set (Place K)) (x : Idele K) :
    map i x ∈ level (Place.comap i ⁻¹' S) ↔ x ∈ level S := by
  simp only [mem_level, Set.mem_preimage, map_apply, Place.mapUnits_mem]
  symm
  exact (Place.comap_surjective i).forall
lemma normMap_mem_level {S : Set (Place K)} {y : Idele L}
    (hy : y ∈ level (Place.comap i ⁻¹' S)) : normMap i y ∈ level S :=
  mem_level.mpr fun _ hv => normMap_apply_mem i y
    (fun w => mem_level.mp hy w.val (fun h => hv (w.property ▸ h)))
lemma map_mem_tail (S : Set (Place K)) (x : Idele K) :
    map i x ∈ tail (Place.comap i ⁻¹' S) ↔ x ∈ tail S := by
  simp only [mem_tail_iff, Set.mem_preimage, map_apply, Place.mapUnits_mem,
    map_eq_one_iff _ (Place.mapUnits_injective _)]
  symm
  exact and_congr (Place.comap_surjective i).forall (Place.comap_surjective i).forall
lemma normMap_mem_tail {S : Set (Place K)} {y : Idele L}
    (hy : y ∈ tail (Place.comap i ⁻¹' S)) : normMap i y ∈ tail S := by
  rw [mem_tail_iff] at hy ⊢
  refine ⟨fun v => normMap_apply_mem i y (fun w => hy.1 _), fun v hv => ?_⟩
  rw [normMap_apply]
  refine Finset.prod_eq_one fun w _ => ?_
  rw [hy.2 w.val (show _ ∈ S by rw [w.property]; exact hv), map_one]
lemma preimage_places (s : Set Nat.Primes) :
    Place.comap i ⁻¹' (places K s) = places L s :=
  Set.ext fun w => comap_mem_places i w
lemma map_mem_restricted (s : Set Nat.Primes) (x : Idele K) :
    map i x ∈ restricted L s ↔ x ∈ restricted K s := by
  rw [restricted, ← preimage_places i s, map_mem_level]
lemma normMap_mem_restricted {s : Set Nat.Primes} {y : Idele L}
    (hy : y ∈ restricted L s) : normMap i y ∈ restricted K s :=
  normMap_mem_level i (preimage_places i s ▸ hy)
section Galois
variable [Algebra K L]
public instance : MulDistribMulAction Gal(L/K) (Idele L) where
  smul g := map (g : L →+* L)
  one_smul _ := DFunLike.congr_fun map_id _
  mul_smul g h y := DFunLike.congr_fun (map_comp (h : L →+* L) (g : L →+* L)) y
  smul_mul g := map_mul (map (g : L →+* L))
  smul_one g := map_one (map (g : L →+* L))
public instance : ContinuousConstSMul Gal(L/K) (Idele L) where
  continuous_const_smul g := continuous_map (g : L →+* L)
variable (g : Gal(L/K))
omit [NumberField K] in
lemma smul_def (y : Idele L) : g • y = map (g : L →+* L) y := rfl
omit [NumberField K] in
lemma smul_apply (y : Idele L) (w : Place L) :
    (g • y) (g • w) = Place.mapUnits (Place.comap_smul_self g w) (y w) :=
  map_apply_of _ _
omit [NumberField K] in
lemma smul_diag (a : Lˣ) : g • diag a = diag (g • a) :=
  map_diag (g : L →+* L) a
omit [NumberField K] in
lemma smul_mem_restricted (s : Set Nat.Primes) (y : Idele L) :
    g • y ∈ restricted L s ↔ y ∈ restricted L s :=
  map_mem_restricted (g : L →+* L) s y
lemma smul_map (x : Idele K) :
    g • map (algebraMap K L) x = map (algebraMap K L) x := by
  have he : (g : L →+* L).comp (algebraMap K L) = algebraMap K L := RingHom.ext g.commutes
  rw [smul_def, ← MonoidHom.comp_apply, ← map_comp, he]
lemma normMap_smul (y : Idele L) :
    normMap (algebraMap K L) (g • y) = normMap (algebraMap K L) y := by
  have he : g.toRingEquiv.symm.toRingHom.comp (algebraMap K L) = algebraMap K L :=
    RingHom.ext g.symm.commutes
  change normMap _ (map g.toRingEquiv.toRingHom y) = _
  rw [map_equiv, ← MonoidHom.comp_apply, ← normMap_comp, he]
end Galois
lemma map_single_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v)
    (a : v.Completionˣ) :
    map e.toRingHom (single v a) = single w (Place.mapUnits h a) := by
  rw [map_equiv, normMap_single (Place.comap_symm_eq e h), Place.mapUnits_equiv e h]
omit [NumberField K] in
lemma smul_single [Algebra K L] (g : Gal(L/K)) (w : Place L) (a : w.Completionˣ) :
    g • single w a = single (g • w) (Place.mapUnits (Place.comap_smul_self g w) a) :=
  map_single_equiv g.toRingEquiv _ _
end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adele.Ideal ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Filter Topology NumberField
open scoped RestrictedProduct Classical
variable {K : Type*} [Field K] [NumberField K]
namespace Idele
open FractionalIdeal
open scoped nonZeroDivisors
lemma ideal_ext {I J : (FracIdeal K)ˣ} (h : ∀ v, count K v I.val = count K v J.val) :
    I = J := by
  apply Units.ext
  exact (finprod_heightOneSpectrum_factorization' K I.ne_zero).symm.trans
    (by simp_rw [h]; exact finprod_heightOneSpectrum_factorization' K J.ne_zero)
public def idealFn (x : Idele K) : (FracIdeal K)ˣ :=
  Units.mk0 (∏ᶠ v : FinPlace K, (v.asIdeal : FracIdeal K) ^ v.ord (x (.fin v))) (by
    apply finprod_ne_zero
    intro v
    exact zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot))
lemma count_idealFn (x : Idele K) (v : FinPlace K) :
    count K v (idealFn x).val = v.ord (x (.fin v)) :=
  count_finprod K v _ ((Place.eventually_iff_fin.mp x.2).mono fun _ hv => mem_subgroup_ord.mpr hv)
public def ideal : Idele K →* (FracIdeal K)ˣ where
  toFun := idealFn
  map_one' := ideal_ext (fun _ => by rw [count_idealFn, Units.val_one, count_one]; simp)
  map_mul' x y := ideal_ext (fun _ => by
    rw [count_idealFn, Units.val_mul,
      count_mul _ _ (idealFn x).ne_zero (idealFn y).ne_zero, count_idealFn, count_idealFn]; simp)
@[simp] lemma count_ideal (x : Idele K) (v : FinPlace K) :
    count K v (ideal x).val = v.ord (x (.fin v)) :=
  count_idealFn _ _
lemma ideal_surjective : Function.Surjective (ideal (K := K)) := by
  intro I
  choose u hu using fun v : FinPlace K => v.ord_surjective (count K v I.val)
  let y (w : Place K) : w.Completionˣ :=
    match w with
    | .fin v => u v
    | .inf _ => 1
  have he : ∀ᶠ w in cofinite, y w ∈ w.subgroup :=
    Place.eventually_iff_fin.mpr ((finite_factors I.val).mono fun v hv =>
      mem_subgroup_ord.mp ((hu v).trans hv))
  exact ⟨⟨y, he⟩, ideal_ext fun v => (count_ideal _ v).trans (hu v)⟩
@[simp] lemma ideal_diag (a : Kˣ) :
    ideal (diag a) = toPrincipalIdeal (𝓞 K) K a := by
  apply ideal_ext
  intro v
  rw [count_ideal, coe_toPrincipalIdeal]
  exact FinPlace.ord_algebraUnits _ _
lemma ideal_eq_one (x : Idele K) : ideal x = 1 ↔ x ∈ level ∅ := by
  rw [mem_level]
  constructor
  · intro h w _
    cases w with
    | fin v =>
      rw [← mem_subgroup_ord, ← count_ideal, h]
      exact count_one ..
    | inf => simp
  · intro h
    refine ideal_ext (fun v => ?_)
    rw [count_ideal, Units.val_one, count_one, mem_subgroup_ord]
    exact h _ (by simp)
lemma ker_ideal : (ideal (K := K)).ker = level ∅ := Subgroup.ext ideal_eq_one
lemma ideal_single (v : FinPlace K) (a : (Place.fin v).Completionˣ) :
    ideal (single (.fin v) a) =
      mk0 K ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ v.ord a := by
  apply ideal_ext
  intro w
  rw [count_ideal, Units.val_zpow_eq_zpow_val, coe_mk0, count_zpow,
    count_maximal]
  split
  · subst w; simp
  next h => rw [single_ne (mt Place.fin.inj (Ne.symm h)), FinPlace.ord_one, mul_zero]
public def classMap : Idele K →* ClassGroup (𝓞 K) :=
  (ClassGroup.mk K).comp ideal
lemma classMap_surjective : Function.Surjective (classMap (K := K)) := by
  refine ClassGroup.induction K (fun I => ?_)
  obtain ⟨x, rfl⟩ := ideal_surjective I
  exact ⟨x, rfl⟩
lemma classMap_eq_one (x : Idele K) :
    classMap x = 1 ↔ ideal x ∈ (toPrincipalIdeal (𝓞 K) K).range := by
  rw [classMap, MonoidHom.comp_apply, ClassGroup.mk_eq_one_iff,
    FractionalIdeal.isPrincipal_iff, mem_principal_ideals_iff]
  exact exists_congr fun _ => eq_comm
@[simp] lemma classMap_diag (a : Kˣ) : classMap (diag a) = 1 :=
  (classMap_eq_one _).mpr ⟨a, (ideal_diag a).symm⟩
lemma classMap_single (v : FinPlace K) (a : (Place.fin v).Completionˣ) :
    classMap (single (.fin v) a) =
      ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ v.ord a := by
  rw [classMap, MonoidHom.comp_apply, ideal_single, map_zpow, ClassGroup.mk_mk0]
lemma ker_classMap : (classMap (K := K)).ker = level ∅ ⊔ diag.range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha⟩ := (classMap_eq_one x).mp hx
    have : ideal (x / diag a) = 1 := by rw [map_div, ideal_diag, ha, div_self']
    exact Subgroup.mem_sup.mpr ⟨_, (ideal_eq_one _).mp this, _, ⟨a, rfl⟩, div_mul_cancel ..⟩
  · refine sup_le (fun x hx => ?_) ?_
    · change classMap x = 1
      rw [classMap, MonoidHom.comp_apply, (ideal_eq_one x).mpr hx, map_one]
    rintro _ ⟨a, rfl⟩
    exact classMap_diag a
lemma ker_classMap_le (S : Set (Place K)) :
    classMap.ker ≤ level S ⊔ diag.range := by
  rw [ker_classMap]
  exact sup_le_sup (level_mono (Set.empty_subset _)) le_rfl
lemma clearsPow_classNumber (S : Set (Place K)) :
    clearsPow S (classNumber K) := by
  intro x
  apply ker_classMap_le S
  change classMap (x ^ _) = 1
  rw [map_pow]
  exact pow_card_eq_one
variable (K) in
lemma exists_clears : ∃ s, s.Finite ∧ Clears K s := by
  choose x hx using (classMap_surjective (K := K))
  choose s hs hu using fun c => exists_restricted (x c)
  refine ⟨⋃ c, s c, Set.finite_iUnion hs, top_unique ?_⟩
  intro y _
  have he : y / x (classMap y) ∈ classMap.ker := by
    change classMap _ = 1
    rw [map_div, hx, div_self']
  rw [← div_mul_cancel y (x (classMap y))]
  exact mul_mem (ker_classMap_le _ he)
    (Subgroup.mem_sup_left (restricted_mono (Set.subset_iUnion _ _) (hu (classMap y))))
lemma eventually_clears :
    ∀ᶠ s : Finset Nat.Primes in atTop, Clears K s := by
  obtain ⟨s, hs, hc⟩ := exists_clears K
  filter_upwards [eventually_ge_atTop hs.toFinset] with t ht
  exact hc.mono (fun _ h => ht (hs.mem_toFinset.mpr h))
public def unitBall (K : Type*) [Field K] [NumberField K] : Set (Idele K) :=
  pi fun v => {y | ‖(y : v.Completion)‖ = 1}
variable (K) in
lemma isCompact_unitBall : IsCompact (unitBall K) := by
  apply isCompact_pi
  · intro v
    rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
    have : Units.val '' {y : v.Completionˣ | ‖(y : v.Completion)‖ = 1}
        = Metric.sphere 0 1 := by
      ext a
      rw [Metric.mem_sphere, dist_zero_right]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
        fun h => ⟨Units.mk0 a (norm_pos_iff.mp (by rw [h]; norm_num)), h, rfl⟩⟩
    rw [this]
    exact isCompact_sphere ..
  · exact .of_forall fun v y h => (v.mem_subgroup y).mpr fun _ => h
private def radial (x : Idele K) (t : ℝ) (v : Place K) : v.Completionˣ :=
  match v with
  | .inf w =>
    let u := Place.inf w
    Units.map (algebraMap ℝ u.Completion).toMonoidHom
      (Units.mk0 _ (Real.exp_ne_zero (t * Real.log ‖(x u : u.Completion)‖)))
  | .fin _ => 1
lemma exists_unitBall {x : Idele K} (hx : x ∈ level ∅) :
    ∃ y ∈ unitBall K, ∀ H : Subgroup (Idele K), IsOpen (H : Set (Idele K)) →
      x / y ∈ H := by
  have hm t v : radial x t v ∈ v.subgroup := by cases v <;> simp [radial]
  let f (t : ℝ) : Idele K := ⟨radial x t, .of_forall (hm t)⟩
  have hc : Continuous f := by
    refine continuous_of_eventually ?_ (.of_forall fun v t => hm t v)
    intro v
    change Continuous fun t => radial x t v
    cases v with
    | fin => exact continuous_const
    | inf w =>
      rw [Units.isOpenEmbedding_val.isEmbedding.isInducing.continuous_iff]
      simp only [Function.comp_def, radial, Units.coe_map, Units.val_mk0,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      fun_prop
  have h0 : f 0 = 1 := by
    apply ext; intro v
    change radial x 0 v = 1
    cases v with
    | fin => rfl
    | inf => ext; simp [radial]
  refine ⟨x / f 1, fun v => ?_, fun H hH => ?_⟩
  · change ‖(x v / radial x 1 v : v.Completionˣ).val‖ = 1
    cases v with
    | fin w =>
      simpa [radial] using (mem_level.mp hx (.fin w) (by simp))
    | inf w =>
      have hp := norm_pos_iff.mpr (x (.inf w)).ne_zero
      simp [radial, norm_algebraMap', Real.exp_log hp, hp.ne']
  · rw [div_div_cancel]
    have he : f ⁻¹' (H : Set (Idele K)) = Set.univ :=
      (IsClopen.preimage ⟨H.isClosed_of_isOpen hH, hH⟩ hc).eq_univ
        ⟨0, by simp [h0]⟩
    exact Set.eq_univ_iff_forall.mp he 1
open scoped Pointwise in
variable (K) in
lemma compact_reps :
    ∃ s, IsCompact s ∧ ∀ x : Idele K, ∃ y ∈ s, ∀ H : Subgroup (Idele K),
      IsOpen (H : Set (Idele K)) → diag.range ≤ H → x / y ∈ H := by
  choose g hg using (classMap_surjective (K := K))
  refine ⟨Set.range g * unitBall K, (Set.finite_range _).isCompact.mul (isCompact_unitBall K),
    fun x => ?_⟩
  have : x / g (classMap x) ∈ classMap.ker := by
    change classMap _ = 1
    rw [map_div, hg, div_self']
  rw [ker_classMap] at this
  obtain ⟨u, hu, a, ha, e⟩ := Subgroup.mem_sup.mp this
  obtain ⟨y, hy, h⟩ := exists_unitBall hu
  exact ⟨_, Set.mul_mem_mul (Set.mem_range_self (classMap x)) hy, fun H hH hd => by
    rw [← div_div, ← e, mul_div_right_comm]
    exact H.mul_mem (h H hH) (hd ha)⟩
lemma finiteIndex {H : Subgroup (Idele K)} (hH : IsOpen (H : Set (Idele K)))
    (hd : diag.range ≤ H) : H.FiniteIndex := by
  have : DiscreteTopology (Idele K ⧸ H) := QuotientGroup.discreteTopology_iff.mpr hH
  obtain ⟨s, hc, hs⟩ := compact_reps K
  have : CompactSpace (Idele K ⧸ H) := by
    have he : QuotientGroup.mk '' s = (Set.univ : Set (Idele K ⧸ H)) := by
      refine Set.eq_univ_of_forall fun q => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
      obtain ⟨y, hy, hy'⟩ := hs x
      exact ⟨y, hy, (QuotientGroup.eq_iff_div_mem.mpr (hy' H hH hd)).symm⟩
    exact ⟨he ▸ hc.image QuotientGroup.continuous_mk⟩
  have : Finite (Idele K ⧸ H) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩
end Idele
namespace Adele
variable (K) in
public abbrev principal := (algebraMap K (Adele K)).range.toAddSubgroup
lemma trivial_of_small (a : K) (ha : ∀ v : Place K, v.abv a ≤ 1)
    (ha' : ∃ v : Place K, v.abv a < 1) : a = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ := ha'
  let f (v : Place K) := v.weight * Real.log (v.abv a)
  have hn v : f v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le
    (Real.log_nonpos (v.abv.nonneg _) (ha v))
  have hw' : f w < 0 := mul_neg_of_pos_of_neg w.weight_pos (Real.log_neg (w.abv.pos hne) hw)
  have hf : (Function.support f).Finite :=
    (Place.hasFiniteSupport_log a).subset (fun v hv h => hv (by simp [f, h]))
  have : ∑ᶠ v, f v < 0 := by
    rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by simp)]
    exact Finset.sum_neg' (fun v _ => hn v) ⟨w, hf.mem_toFinset.mpr hw'.ne, hw'⟩
  exact this.ne (Place.product_formula a)
public instance : DiscreteTopology (principal K) := by
  apply discreteTopology_of_isOpen_singleton_zero
  let U (v : Place K) := if v.IsInf then Metric.ball (0 : v.Completion) 1 else (v.subring : Set _)
  have ho : IsOpen (pi U) := by
    refine isOpen_pi (fun v => ?_) ?_
    · by_cases h : v.IsInf
      · simp [U, h]
      · simpa [U, h] using v.isOpen_subring
    · exact Place.eventually_not_isInf.mono fun v hv => by simp [U, hv]
  have he : Subtype.val ⁻¹' pi U = ({0} : Set (principal K)) := by
    apply Set.Subset.antisymm
    · rintro ⟨_, a, rfl⟩ hx
      have hv v : algebraMap K v.Completion a ∈ U v := hx v
      have : a = 0 := by
        apply trivial_of_small
        · intro v
          cases v with
          | fin w => simpa [U] using hv (.fin w)
          | inf w => exact le_of_lt (by simpa [U] using hv (.inf w))
        · let w : InfinitePlace K := Classical.ofNonempty
          exact ⟨.inf w, by simpa [U] using hv (.inf w)⟩
      exact Set.mem_singleton_iff.mpr (Subtype.ext (by simp [this]))
    · rw [Set.singleton_subset_iff]
      intro v
      change 0 ∈ U v
      cases v <;> simp [U]
  exact he ▸ ho.preimage continuous_subtype_val
end Adele
namespace Idele
public instance : DiscreteTopology (diag (K := K)).range := by
  let f (x : (diag (K := K)).range) : Adele.principal K :=
    ⟨toAdele x, by obtain ⟨_, a, rfl⟩ := x; exact ⟨_, (toAdele_diag a).symm⟩⟩
  have hc : Continuous f := (continuous_toAdele.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (toAdele_injective (congrArg Subtype.val e))
  apply discreteTopology_of_isOpen_singleton_one
  rw [← Set.preimage_image_eq ({1} : Set (diag (K := K)).range) hi]
  exact (isOpen_discrete _).preimage hc
end Idele
end OAI.NumberTheory.Transcendence.Arith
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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Integration ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.RProd
open scoped RestrictedProduct ENNReal
variable {ι : Type*} {X : ι → Type*}
lemma eventually_outside {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ S : Finset ι in atTop, ∀ i ∉ S, P i := by
  have hf : {i | ¬ P i}.Finite := h
  filter_upwards [eventually_ge_atTop hf.toFinset] with S hS i hi
  by_contra h'
  exact hi (hS (hf.mem_toFinset.mpr h'))
variable [∀ i, MeasurableSpace (X i)]
section Projective
variable {A : ∀ i, Set (X i)}
public def block (S : Finset ι) (x : Πʳ i, [X i, A i]) : (i : S) → X i := fun i => x i
public def slice (S : Finset ι) : Set (Πʳ i, [X i, A i]) := {x | ∀ i ∉ S, x i ∈ A i}
variable [MeasurableSpace (Πʳ i, [X i, A i])]
public structure Projective (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop where
  slice (S : Finset ι) : MeasurableSet (slice (A := A) S)
  eventually : ∀ᶠ S in atTop,
    MeasurePreserving (block S) (μ.restrict (RProd.slice S)) (.pi (fun i => ν i))
variable {μ : Measure (Πʳ i, [X i, A i])} {ν : ∀ i, Measure (X i)}
  [∀ i, SigmaFinite (ν i)] {k : Type*} [RCLike k]
lemma Projective.integral [Countable ι] (h : Projective μ ν)
    (f : ∀ i, X i → k)
    (hf : ∀ i, Integrable (f i) (ν i))
    (he : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1)
    (hp : Multipliable (fun i => ∫ x, ‖f i x‖ ∂ν i)) :
    let F (x : Πʳ i, [X i, A i]) := ∏ᶠ i, f i (x i)
    Integrable F μ ∧
    HasProd (fun i => ∫ x, f i x ∂ν i) (∫ x, F x ∂μ) ∧
    HasProd (fun i => ∫ x, ‖f i x‖ ∂ν i) (∫ x, ‖F x‖ ∂μ) := by
  intro F
  have e : ∀ᶠ S in atTop,
      IntegrableOn F (RProd.slice S) μ ∧
      (∫ x in RProd.slice S, F x ∂μ) = (∏ i ∈ S, ∫ x, f i x ∂ν i) ∧
      (∫ x in RProd.slice S, ‖F x‖ ∂μ) = ∏ i ∈ S, ∫ x, ‖f i x‖ ∂ν i := by
    filter_upwards [h.eventually, eventually_outside he] with S hm he'
    let g (x : (i : S) → X i) := ∏ i : S, f i (x i)
    have hg : Integrable g (.pi fun i => ν i) :=
      .fintype_prod_dep fun i => hf i
    have eq : F =ᵐ[μ.restrict (RProd.slice S)] fun x => g (block S x) := by
      filter_upwards [ae_restrict_mem (h.slice S)] with x hx
      refine Eq.trans ?_ (S.prod_attach fun i => f i (x i)).symm
      refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
      by_contra hi'
      exact hi (he' i hi' _ (hx i hi'))
    refine ⟨((hm.integrable_comp hg.1).mpr hg).congr eq.symm, ?_, ?_⟩
    · rw [integral_congr_ae eq, ← integral_map hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hg.1), hm.map_eq]
      exact (integral_fintype_prod_eq_prod fun i : S => f i).trans
        (S.prod_attach fun i => ∫ x, f i x ∂ν i)
    · have eq' : (fun x => ‖F x‖) =ᵐ[μ.restrict (RProd.slice S)] fun x => ‖g (block S x)‖ :=
        eq.mono fun _ h' => congrArg norm h'
      rw [integral_congr_ae eq', ← integral_map (f := fun y => ‖g y‖) hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hg.norm.1), hm.map_eq]
      simp_rw [g, norm_prod]
      exact (integral_fintype_prod_eq_prod fun (i : S) x => ‖f i x‖).trans
        (S.prod_attach fun i => ∫ x, ‖f i x‖ ∂ν i)
  have hc : AECover μ atTop RProd.slice :=
    ⟨.of_forall fun x => eventually_outside x.2, h.slice⟩
  have hfi : Integrable F μ := by
    obtain ⟨I, hI⟩ := hp
    refine hc.integrable_of_integral_norm_tendsto I (fun S => ?_) ?_
    · obtain ⟨T, hT, hST⟩ := (e.and (eventually_ge_atTop S)).exists
      exact hT.1.mono_set fun _ hx i hi => hx i (mt (@hST i) hi)
    · exact hI.congr' (e.mono fun _ hS => hS.2.2.symm)
  exact ⟨hfi,
    (hc.integral_tendsto_of_countably_generated hfi).congr' (e.mono fun _ hS => hS.2.1),
    (hc.integral_tendsto_of_countably_generated hfi.norm).congr' (e.mono fun _ hS => hS.2.2)⟩
lemma Projective.integral_basic [Countable ι] (h : Projective μ ν)
    (f : ∀ i, X i → k) (hf : ∀ i, Integrable (f i) (ν i))
    (he : ∀ᶠ i in cofinite, MeasurableSet (A i) ∧ ν i (A i) = 1 ∧
        f i = (A i).indicator fun _ => 1) :
    let F (x : Πʳ i, [X i, A i]) := ∏ᶠ i, f i (x i)
    Integrable F μ ∧
    (∫ x, F x ∂μ) = (∏ᶠ i, ∫ x, f i x ∂ν i) ∧
    (∫ x, ‖F x‖ ∂μ) = ∏ᶠ i, ∫ x, ‖f i x‖ ∂ν i := by
  have hn : ∀ᶠ i in cofinite, (∫ x, ‖f i x‖ ∂ν i) = 1 := by
    filter_upwards [he] with i ⟨ha, hv, hi⟩
    simp [hi, norm_indicator_eq_indicator_norm, integral_indicator ha, Measure.real, hv]
  have hp : ∀ᶠ i in cofinite, (∫ x, f i x ∂ν i) = 1 := by
    filter_upwards [he] with i ⟨ha, hv, hi⟩
    simp [hi, integral_indicator ha, Measure.real, hv]
  obtain ⟨hi, h1, h2⟩ := h.integral f hf
    (he.mono fun i he x hx => by rw [he.2.2, indicator_of_mem hx])
    (multipliable_of_hasFiniteMulSupport hn)
  exact ⟨hi, h1.tprod_eq.symm.trans (tprod_eq_finprod hp),
    h2.tprod_eq.symm.trans (tprod_eq_finprod hn)⟩
end Projective
section Haar
lemma invariant_eq_haar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (μ ν : Measure G) [μ.IsMulLeftInvariant] [ν.IsHaarMeasure]
    (B : Set G) (hc : IsCompact B) (hn : B ∈ 𝓝 1) (he : μ B = ν B) : μ = ν := by
  have hi : (interior B).Nonempty := ⟨_, mem_interior_iff_mem_nhds.mpr hn⟩
  have := μ.isHaarMeasure_of_isCompact_nonempty_interior B hc hi
    (he.symm ▸ (ν.measure_pos_of_mem_nhds hn).ne')
    (he.symm ▸ hc.measure_lt_top (μ := ν) |>.ne)
  let k : TopologicalSpace.PositiveCompacts G := ⟨⟨B, hc⟩, hi⟩
  exact (μ.haarMeasure_unique k).trans
    ((congrArg (· • Measure.haarMeasure k) he).trans (ν.haarMeasure_unique k).symm)
variable [∀ i, TopologicalSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, Group (X i)] [∀ i, IsTopologicalGroup (X i)]
  {A : ∀ i, Subgroup (X i)}
  [Fact (∀ i, IsOpen (A i : Set (X i)))]
  [MeasurableSpace (Πʳ i, [X i, A i])] [BorelSpace (Πʳ i, [X i, A i])]
public def Normalized (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop :=
  ∃ B : ∀ i, Set (X i), (∀ i, IsCompact (B i)) ∧ (∀ i, B i ∈ 𝓝 1) ∧
    (∀ᶠ i in cofinite, B i = A i) ∧ μ (RProd.pi B) = ∏ᶠ i, ν i (B i)
omit [∀ i, BorelSpace (X i)] in
lemma exists_normalized_haar [∀ i, LocallyCompactSpace (X i)]
    (hc : ∀ᶠ i in cofinite, IsCompact (A i : Set (X i)))
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsHaarMeasure] :
    ∃ μ : Measure (Πʳ i, [X i, A i]), μ.IsHaarMeasure ∧ Normalized μ ν := by
  have ho : ∀ i, IsOpen (A i : Set (X i)) := Fact.out
  have this (i) : ∃ B : Set (X i), IsCompact B ∧ B ∈ 𝓝 1 ∧
      (IsCompact (A i : Set (X i)) → B = A i) := by
    by_cases hi : IsCompact (A i : Set (X i))
    · exact ⟨_, hi, (ho i).mem_nhds (A i).one_mem, fun _ => rfl⟩
    obtain ⟨B, hB, hn⟩ := exists_compact_mem_nhds (1 : X i)
    exact ⟨_, hB, hn, fun h => (hi h).elim⟩
  choose B hcB hn he using this
  have he' : ∀ᶠ i in cofinite, B i = A i := hc.mono he
  have hg : RProd.pi B ∈ 𝓝 (1 : Πʳ i, [X i, A i]) :=
    RProd.mem_nhds_pi ho hn (he'.mono fun _ h => h.ge)
  let k : TopologicalSpace.PositiveCompacts (Πʳ i, [X i, A i]) :=
    ⟨⟨_, RProd.isCompact_pi ho hcB (he'.mono fun _ h => h.le)⟩,
      ⟨_, mem_interior_iff_mem_nhds.mpr hg⟩⟩
  let r := ∏ᶠ i, ν i (B i)
  refine ⟨r • Measure.haarMeasure k, Measure.IsHaarMeasure.smul _ ?_ ?_, B, hcB, hn, he', ?_⟩
  · exact finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
      (fun i => ((ν i).measure_pos_of_mem_nhds (hn i)).ne')
  · exact finprod_induction (· ≠ ⊤) ENNReal.one_ne_top (fun _ _ => ENNReal.mul_ne_top)
      (fun i => (hcB i).measure_lt_top.ne)
  · change r * Measure.haarMeasure k k = r
    rw [Measure.haarMeasure_self, mul_one]
lemma slice_mul_invariant (μ : Measure (Πʳ i, [X i, A i])) [μ.IsMulLeftInvariant]
    (S : Finset ι) :
    ((μ.restrict (slice S)).map (block S)).IsMulLeftInvariant := by
  have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
    measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
  have hs : MeasurableSet (slice (A := fun i => (A i : Set (X i))) S) :=
    (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  refine ⟨fun x => ?_⟩
  let y : Πʳ i, [X i, A i] :=
    ⟨fun i => if hi : i ∈ S then x ⟨i, hi⟩ else 1, by
      filter_upwards [show (S : Set ι)ᶜ ∈ cofinite by simp] with i hi
      rw [dif_neg (show i ∉ S from hi)]
      exact (A i).one_mem⟩
  have he : (y * ·) ⁻¹' slice S = slice S := by
    ext z
    apply forall₂_congr
    intro i hi
    change y i * z i ∈ _ ↔ _
    rw [show y i = 1 from dif_neg hi, one_mul]
  have he' : (x * ·) ∘ block S = block S ∘ (y * ·) := by
    have : x = block S y := Eq.symm (funext fun i => dif_pos i.property)
    rw [this]; rfl
  have h := (measurePreserving_mul_left μ y).restrict_preimage hs
  rw [he] at h
  rw [Measure.map_map (measurable_const_mul x) hm, he',
    ← Measure.map_map hm h.measurable, h.map_eq]
variable [∀ i, SecondCountableTopology (X i)] [∀ i, T2Space (X i)]
  [∀ i, LocallyCompactSpace (X i)]
lemma projective_of_haar (μ : Measure (Πʳ i, [X i, A i])) [μ.IsMulLeftInvariant]
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsHaarMeasure]
    (hν : ∀ᶠ i in cofinite, ν i (A i) = 1) (h : Normalized μ ν) :
    Projective μ ν where
  slice _ := (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  eventually := by
    obtain ⟨B, hc, hn, he, hB⟩ := h
    filter_upwards [eventually_outside hν, eventually_outside he] with S hv hs
    have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
      measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
    have := slice_mul_invariant μ S
    have hC := isCompact_univ_pi (s := fun i : S => B i) (fun i => hc _)
    refine ⟨hm, invariant_eq_haar _ _ _ hC ?_ ?_⟩
    · rw [nhds_pi]
      exact pi_mem_pi (finite_univ) (fun i _ => hn _)
    have hpre : (block S) ⁻¹' (univ.pi fun i : S => B i) ∩ slice S =
        RProd.pi (A := fun i => (A i : Set (X i))) B := by
      ext x; constructor
      · rintro ⟨hx, hx'⟩ i
        by_cases hi : i ∈ S
        · exact hx ⟨i, hi⟩ trivial
        rw [hs i hi]; exact hx' i hi
      · intro hx
        refine ⟨fun i _ => hx _, fun i hi => ?_⟩
        exact (hs i hi).le (hx _)
    rw [Measure.map_apply hm hC.measurableSet,
      Measure.restrict_apply (hm hC.measurableSet), hpre, hB, Measure.pi_pi]
    refine Eq.trans ?_ (S.prod_attach fun i => ν i (B i)).symm
    refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
    by_contra h'
    exact hi (by dsimp only; rw [hs i h', hv i h'])
end Haar
section AddHaar
lemma invariant_eq_addHaar {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (μ ν : Measure G) [μ.IsAddLeftInvariant] [ν.IsAddHaarMeasure]
    (B : Set G) (hc : IsCompact B) (hn : B ∈ 𝓝 0) (he : μ B = ν B) : μ = ν := by
  have hi : (interior B).Nonempty := ⟨_, mem_interior_iff_mem_nhds.mpr hn⟩
  have := μ.isAddHaarMeasure_of_isCompact_nonempty_interior B hc hi
    (he.symm ▸ (ν.measure_pos_of_mem_nhds hn).ne')
    (he.symm ▸ hc.measure_lt_top (μ := ν) |>.ne)
  let k : TopologicalSpace.PositiveCompacts G := ⟨⟨B, hc⟩, hi⟩
  exact (μ.addHaarMeasure_unique k).trans
    ((congrArg (· • Measure.addHaarMeasure k) he).trans (ν.addHaarMeasure_unique k).symm)
variable [∀ i, TopologicalSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, AddGroup (X i)] [∀ i, IsTopologicalAddGroup (X i)]
  {A : ∀ i, AddSubgroup (X i)}
  [Fact (∀ i, IsOpen (A i : Set (X i)))]
  [MeasurableSpace (Πʳ i, [X i, A i])] [BorelSpace (Πʳ i, [X i, A i])]
public def AddNormalized (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop :=
  ∃ B : ∀ i, Set (X i), (∀ i, IsCompact (B i)) ∧ (∀ i, B i ∈ 𝓝 0) ∧
    (∀ᶠ i in cofinite, B i = A i) ∧ μ (RProd.pi B) = ∏ᶠ i, ν i (B i)
omit [∀ i, BorelSpace (X i)] in
lemma exists_normalized_addHaar [∀ i, LocallyCompactSpace (X i)]
    (hc : ∀ᶠ i in cofinite, IsCompact (A i : Set (X i)))
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsAddHaarMeasure] :
    ∃ μ : Measure (Πʳ i, [X i, A i]), μ.IsAddHaarMeasure ∧ AddNormalized μ ν := by
  have ho : ∀ i, IsOpen (A i : Set (X i)) := Fact.out
  have this (i) : ∃ B : Set (X i), IsCompact B ∧ B ∈ 𝓝 0 ∧
      (IsCompact (A i : Set (X i)) → B = A i) := by
    by_cases hi : IsCompact (A i : Set (X i))
    · exact ⟨_, hi, (ho i).mem_nhds (A i).zero_mem, fun _ => rfl⟩
    obtain ⟨B, hB, hn⟩ := exists_compact_mem_nhds (0 : X i)
    exact ⟨_, hB, hn, fun h => (hi h).elim⟩
  choose B hcB hn he using this
  have he' : ∀ᶠ i in cofinite, B i = A i := hc.mono he
  have hg : RProd.pi B ∈ 𝓝 (0 : Πʳ i, [X i, A i]) :=
    RProd.mem_nhds_pi ho hn (he'.mono fun _ h => h.ge)
  let k : TopologicalSpace.PositiveCompacts (Πʳ i, [X i, A i]) :=
    ⟨⟨_, RProd.isCompact_pi ho hcB (he'.mono fun _ h => h.le)⟩,
      ⟨_, mem_interior_iff_mem_nhds.mpr hg⟩⟩
  let r := ∏ᶠ i, ν i (B i)
  refine ⟨r • Measure.addHaarMeasure k, Measure.IsAddHaarMeasure.smul _ ?_ ?_, B, hcB, hn, he', ?_⟩
  · exact finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
      (fun i => ((ν i).measure_pos_of_mem_nhds (hn i)).ne')
  · exact finprod_induction (· ≠ ⊤) ENNReal.one_ne_top (fun _ _ => ENNReal.mul_ne_top)
      (fun i => (hcB i).measure_lt_top.ne)
  · change r * Measure.addHaarMeasure k k = r
    rw [Measure.addHaarMeasure_self, mul_one]
lemma slice_add_invariant (μ : Measure (Πʳ i, [X i, A i])) [μ.IsAddLeftInvariant]
    (S : Finset ι) :
    ((μ.restrict (slice S)).map (block S)).IsAddLeftInvariant := by
  have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
    measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
  have hs : MeasurableSet (slice (A := fun i => (A i : Set (X i))) S) :=
    (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  refine ⟨fun x => ?_⟩
  let y : Πʳ i, [X i, A i] :=
    ⟨fun i => if hi : i ∈ S then x ⟨i, hi⟩ else 0, by
      filter_upwards [show (S : Set ι)ᶜ ∈ cofinite by simp] with i hi
      rw [dif_neg (show i ∉ S from hi)]
      exact (A i).zero_mem⟩
  have he : (y + ·) ⁻¹' slice S = slice S := by
    ext z
    apply forall₂_congr
    intro i hi
    change y i + z i ∈ _ ↔ _
    rw [show y i = 0 from dif_neg hi, zero_add]
  have he' : (x + ·) ∘ block S = block S ∘ (y + ·) := by
    have : x = block S y := Eq.symm (funext fun i => dif_pos i.property)
    rw [this]; rfl
  have h := (measurePreserving_add_left μ y).restrict_preimage hs
  rw [he] at h
  rw [Measure.map_map (measurable_const_add x) hm, he',
    ← Measure.map_map hm h.measurable, h.map_eq]
variable [∀ i, SecondCountableTopology (X i)] [∀ i, T2Space (X i)]
  [∀ i, LocallyCompactSpace (X i)]
lemma projective_of_addHaar (μ : Measure (Πʳ i, [X i, A i])) [μ.IsAddLeftInvariant]
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsAddHaarMeasure]
    (hν : ∀ᶠ i in cofinite, ν i (A i) = 1) (h : AddNormalized μ ν) :
    Projective μ ν where
  slice _ := (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  eventually := by
    obtain ⟨B, hc, hn, he, hB⟩ := h
    filter_upwards [eventually_outside hν, eventually_outside he] with S hv hs
    have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
      measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
    have := slice_add_invariant μ S
    have hC := isCompact_univ_pi (s := fun i : S => B i) (fun i => hc _)
    refine ⟨hm, invariant_eq_addHaar _ _ _ hC ?_ ?_⟩
    · rw [nhds_pi]
      exact pi_mem_pi (finite_univ) (fun i _ => hn _)
    have hpre : (block S) ⁻¹' (univ.pi fun i : S => B i) ∩ slice S =
        RProd.pi (A := fun i => (A i : Set (X i))) B := by
      ext x; constructor
      · rintro ⟨hx, hx'⟩ i
        by_cases hi : i ∈ S
        · exact hx ⟨i, hi⟩ trivial
        rw [hs i hi]; exact hx' i hi
      · intro hx
        refine ⟨fun i _ => hx _, fun i hi => ?_⟩
        exact (hs i hi).le (hx _)
    rw [Measure.map_apply hm hC.measurableSet,
      Measure.restrict_apply (hm hC.measurableSet), hpre, hB, Measure.pi_pi]
    refine Eq.trans ?_ (S.prod_attach fun i => ν i (B i)).symm
    refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
    by_contra h'
    exact hi (by dsimp only; rw [hs i h', hv i h'])
end AddHaar
end OAI.NumberTheory.Transcendence.Arith.RProd
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Local ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace Thesis
public def phase : AddChar ℝ ℂ where
  toFun x := Real.fourierChar x
  map_zero_eq_one' := by simp
  map_add_eq_mul' _ _ := by rw [AddChar.map_add_eq_mul]; rfl
lemma phase_def (x : ℝ) : phase x = Complex.exp ((2 * Real.pi * x : ℝ) * (Complex.I : ℂ)) :=
  Real.fourierChar_apply x
lemma continuous_phase : Continuous phase := by
  simp_rw [show (phase : ℝ → ℂ) = _ from funext phase_def]
  fun_prop
@[simp] lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Circle.norm_coe _
lemma phase_eq_one (x : ℝ) : phase x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [phase_def, Complex.exp_eq_one_iff]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine exists_congr fun n => ?_
  rw [← mul_assoc _ _ Complex.I, mul_left_inj' Complex.I_ne_zero,
    mul_comm (n:ℂ), mul_right_inj' (mul_ne_zero (by norm_num) hπ)]
  exact_mod_cast Iff.rfl
@[simp] lemma phase_ne_zero (x : ℝ) : phase x ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)
public def Congruent (y : K) (x : ∀ v : FinPlace K, (Place.fin v).Completion) : Prop :=
  ∀ w, ‖algebraMap K _ y - x w‖ ≤ 1
variable {y z : K} {x x' : ∀ v : FinPlace K, (Place.fin v).Completion}
lemma Congruent.add (h : Congruent y x) (h' : Congruent z x') :
    Congruent (y+z) (x+x') := fun w => by
  rw [Pi.add_apply, map_add, add_sub_add_comm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h w) (h' w))
lemma Congruent.neg (h : Congruent y x) : Congruent (-y) (-x) := fun w => by
  rw [Pi.neg_apply, map_neg, ← neg_sub', norm_neg]
  exact h w
lemma Congruent.sub (h : Congruent y x) (h' : Congruent z x') :
    Congruent (y-z) (x-x') :=
  by rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg
lemma Congruent.phase_eq (h : Congruent y x) (h' : Congruent z x) :
    phase (-(Algebra.trace ℚ K y:ℝ)) = phase (-(Algebra.trace ℚ K z:ℝ)) := by
  have d := h'.sub h
  rw [sub_self] at d
  have hd : IsIntegral ℤ (z-y) := (FinPlace.isIntegral_iff _).mpr fun v => by simpa [-map_sub] using d v
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hd)
  rw [← div_eq_one_iff_eq (phase_ne_zero _), ← AddChar.map_sub_eq_div, phase_eq_one]
  refine ⟨n, ?_⟩
  rw [neg_sub_neg, ← Rat.cast_sub, ← map_sub, ← hn]
  simp
lemma exists_congruent (x : ∀ v : FinPlace K, (Place.fin v).Completion)
    (h : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) :
    ∃ y, Congruent y x :=
  FinPlace.strong_approx _ h (R := fun _ => 1) (fun _ => zero_lt_one) (by simp)
variable (v : FinPlace K)
theorem exists_representative (x : (Place.fin v).Completion) :
    ∃ y : K, Congruent y (Pi.single v x) :=
  exists_congruent _
    (by filter_upwards [eventually_cofinite_ne v] with w hw; simp [hw])
public def psiFin (x : (Place.fin v).Completion) : ℂ :=
  phase (-(Algebra.trace ℚ K (exists_representative v x).choose : ℝ))
lemma psiFin_eq (x : (Place.fin v).Completion) (h : Congruent y (Pi.single v x)) :
    psiFin v x = phase (-(Algebra.trace ℚ K y : ℝ)) :=
  Congruent.phase_eq (exists_representative v x).choose_spec h
lemma psiFin_eq_one (x : (Place.fin v).Completion) (h : ‖x‖ ≤ 1) :
    psiFin v x = 1 := by
  rw [psiFin_eq v x (y := 0)]
  · simp
  intro w
  by_cases hw : w = v
  · subst w; simpa
  simp [hw]
lemma psiFin_add (x x' : (Place.fin v).Completion) :
    psiFin v (x+x') = psiFin v x * psiFin v x' := by
  obtain ⟨y, hy⟩ := exists_representative v x
  obtain ⟨z, hz⟩ := exists_representative v x'
  rw [psiFin_eq v x hy, psiFin_eq v x' hz, psiFin_eq (y := y+z)]
  · rw [map_add,Rat.cast_add,neg_add,phase.map_add_eq_mul]
  rw [Pi.single_add]; exact hy.add hz
end Thesis
open Thesis
namespace Place
variable (v : Place K)
public def Infinity.localTrace (w : InfinitePlace K) : (inf w).Completion →+ ℝ where
  toFun x := (w.mult : ℝ) * (Infinity.embedding w x).re
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]
lemma Infinity.continuous_localTrace (w : InfinitePlace K) :
    Continuous (localTrace w) :=
  continuous_const.mul (Complex.continuous_re.comp (isometry_embedding w).continuous)
public def psi : AddChar v.Completion ℂ :=
  match v with
  | .inf w => phase.compAddMonoidHom (Infinity.localTrace w)
  | .fin w => ⟨psiFin w, psiFin_eq_one w 0 (by simp), psiFin_add w⟩
lemma psi_inf (w : InfinitePlace K) (x) :
    (inf w).psi x = phase (Infinity.localTrace w x) := rfl
lemma psi_inf_real {w : InfinitePlace K} (hw : w.IsReal) (x) :
    (inf w).psi x = phase (Infinity.equivReal hw x) := by
  rw [psi_inf]
  congr 1
  change _ * (Infinity.embedding w x).re = _
  rw [← Infinity.coe_equivReal hw, Complex.ofReal_re]
  simp [InfinitePlace.mult, hw]
lemma psi_fin_eq_one (w : FinPlace K) (x : (fin w).Completion) (hx : ‖x‖ ≤ 1) :
    (fin w).psi x = 1 :=
  psiFin_eq_one w x hx
@[simp] lemma norm_psi (x) : ‖v.psi x‖ = 1 := by
  cases v <;> exact norm_phase _
@[simp] lemma psi_ne_zero (x) : v.psi x ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)
lemma locallyConstant_psi_fin (w : FinPlace K) : IsLocallyConstant (fin w).psi := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [← div_eq_one_iff_eq (psi_ne_zero _ _), ← AddChar.map_sub_eq_div]
  exact psi_fin_eq_one _ _ (le_of_lt (by rwa [← dist_eq_norm]))
lemma continuous_psi : Continuous v.psi := by
  cases v with
  | inf w => exact continuous_phase.comp (Infinity.continuous_localTrace w)
  | fin w => exact (locallyConstant_psi_fin w).continuous
public instance : MeasurableSpace v.Completion := borel _
public instance : BorelSpace v.Completion := ⟨rfl⟩
lemma unitsBorelSpace (F : Type*) [GroupWithZero F] [TopologicalSpace F] [ContinuousInv₀ F]
    [MeasurableSpace F] [BorelSpace F] : BorelSpace Fˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace F› = _
  rw [BorelSpace.measurable_eq (α := F), ← borel_comap, ← Units.isEmbedding_val₀.eq_induced]
public instance : BorelSpace v.Completionˣ := unitsBorelSpace _
public def moduleCharacter : v.Completion →*₀ ℝ where
  toFun x := ‖x‖ ^ v.deg
  map_mul' _ _ := by rw [norm_mul, mul_pow]
  map_one' := by simp
  map_zero' := by simp [v.deg_pos.ne']
lemma moduleCharacter_def (x) : v.moduleCharacter x = ‖x‖ ^ v.deg := rfl
lemma moduleCharacter_nonneg (x) : 0 ≤ v.moduleCharacter x := by
  rw [moduleCharacter_def]; positivity
lemma moduleCharacter_pos (x : v.Completionˣ) : 0 < v.moduleCharacter x := by
  rw [moduleCharacter_def]; exact pow_pos (norm_pos_iff.mpr x.ne_zero) _
lemma continuous_moduleCharacter : Continuous v.moduleCharacter :=
  continuous_norm.pow _
public def dualBall : Set v.Completion :=
  {x | ∀ y : v.Completion, ‖y‖ ≤ 1 → v.psi (x*y) = 1}
public def positiveOrOne (x : ℝ) : ℝ :=
  if 0 < x then x else 1
lemma positiveOrOne_pos (x : ℝ) : 0 < positiveOrOne x := by
  unfold positiveOrOne
  split <;> simp [*]
public def finDx : Measure v.Completion :=
  let μ : Measure v.Completion := Measure.addHaar
  let c := (Real.sqrt (μ.real (Metric.closedBall 0 1) * μ.real v.dualBall))⁻¹
  ENNReal.ofReal (positiveOrOne c) • μ
public def dx : Measure v.Completion :=
  match v with
  | .fin w => (fin w).finDx
  | .inf w =>
    if h : w.IsReal then
      Measure.map (Infinity.equivReal h).symm volume
    else
      Measure.map (Infinity.equivComplex (InfinitePlace.not_isReal_iff_isComplex.mp h)).symm
        ((2 : ENNReal) • volume)
lemma dx_real {w : InfinitePlace K} (h : w.IsReal) :
    (inf w).dx = Measure.map (Infinity.equivReal h).symm volume := by
  simp [dx, h]
lemma dx_complex {w : InfinitePlace K} (h : w.IsComplex) :
    (inf w).dx = Measure.map (Infinity.equivComplex h).symm ((2 : ENNReal) • volume) := by
  simp [dx, show ¬w.IsReal from InfinitePlace.not_isReal_iff_isComplex.mpr h]
public instance : Measure.IsAddHaarMeasure v.dx := by
  cases v with
  | fin w =>
    rw [dx]
    unfold finDx
    apply Measure.IsAddHaarMeasure.smul
    · exact (ENNReal.ofReal_pos.mpr (positiveOrOne_pos _)).ne'
    · exact ENNReal.ofReal_ne_top
  | inf w =>
    by_cases h : w.IsReal
    · rw [dx_real h]
      let e := (Infinity.equivReal h).symm.toLinearEquiv.toContinuousLinearEquiv
      exact Measure.isAddHaarMeasure_map volume e.toLinearMap.toAddMonoidHom
        e.continuous e.surjective e.toHomeomorph.map_cocompact.le
    · have h' := InfinitePlace.not_isReal_iff_isComplex.mp h
      rw [dx_complex h']
      let e := (Infinity.equivComplex h').symm.toLinearEquiv.toContinuousLinearEquiv
      have : Measure.IsAddHaarMeasure ((2 : ENNReal) • (volume : Measure ℂ)) :=
        Measure.IsAddHaarMeasure.smul _ (by norm_num) (by simp)
      exact Measure.isAddHaarMeasure_map ((2 : ENNReal) • volume) e.toLinearMap.toAddMonoidHom
        e.continuous e.surjective e.toHomeomorph.map_cocompact.le
public def densityDmul : Measure v.Completionˣ :=
  (Measure.comap Units.val v.dx).withDensity
    (fun x => ENNReal.ofReal ((v.moduleCharacter x)⁻¹))
public def dmul : Measure v.Completionˣ :=
  if v.IsInf then
    if Measure.IsHaarMeasure v.densityDmul then v.densityDmul else Measure.haar
  else
    let μ : Measure v.Completionˣ := Measure.haar
    let c := (μ.real {x : v.Completionˣ | ‖x.val‖ = 1})⁻¹
    ENNReal.ofReal (positiveOrOne c) • μ
public instance : Measure.IsHaarMeasure v.dmul := by
  unfold dmul
  split
  · split <;> infer_instance
  · apply Measure.IsHaarMeasure.smul
    · exact (ENNReal.ofReal_pos.mpr (positiveOrOne_pos _)).ne'
    · exact ENNReal.ofReal_ne_top
public def fourier (f : v.Completion → ℂ) (x : v.Completion) : ℂ :=
  ∫ y, f y * v.psi (-(x * y)) ∂v.dx
public def Test : (v.Completion → ℂ) → Prop :=
  match v with
  | .fin _ => fun f => IsLocallyConstant f ∧ HasCompactSupport f
  | .inf w => fun f => ∃ g : SchwartzMap (inf w).Completion ℂ, (g : _ → ℂ) = f
public def basic : v.Completion → ℂ :=
  {x | ‖x‖ ≤ 1}.indicator (fun _ => 1)
lemma test_zero : v.Test (fun _ => 0) := by
  cases v with
  | inf w => exact ⟨0,rfl⟩
  | fin w => exact ⟨.const 0, .zero⟩
variable {v} {f g : v.Completion → ℂ}
lemma Test.add (hf : v.Test f) (hg : v.Test g) : v.Test (fun x => f x + g x) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    obtain ⟨g,rfl⟩ := hg
    exact ⟨f+g,rfl⟩
  | fin w => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
lemma Test.const_mul (hf : v.Test f) (z : ℂ) : v.Test (fun x => z * f x) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact ⟨z • f,rfl⟩
  | fin w =>
    exact ⟨hf.1.comp (z * ·), hf.2.mul_left (f := fun _ => z)⟩
lemma Test.continuous (hf : v.Test f) : Continuous f := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact f.continuous
  | fin w => exact hf.1.continuous
lemma Test.integrable (hf : v.Test f) : Integrable f v.dx := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact f.integrable
  | fin w => exact hf.continuous.integrable_of_hasCompactSupport hf.2
lemma Test.dilate (hf : v.Test f) (a : v.Completionˣ) :
    v.Test (fun x => f (a * x)) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    let e := ((LinearEquiv.smulOfUnit (M := (inf w).Completion) a).restrictScalars ℝ).toContinuousLinearEquiv
    exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e f, rfl⟩
  | fin w =>
    let e := Homeomorph.mulLeft₀ _ a.ne_zero
    exact ⟨hf.1.comp_continuous e.continuous, hf.2.comp_homeomorph e⟩
lemma test_indicator {w : FinPlace K} {s : Set (fin w).Completion}
    (hc : IsCompact s) (ho : IsOpen s) (z : ℂ) :
    (fin w).Test (s.indicator (fun _ => z)) := by
  refine ⟨?_, .of_support_subset_isCompact hc support_indicator_subset⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ s
  · filter_upwards [ho.mem_nhds hx] with y hy
    simp [hx,hy]
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
  simp [hx, show y ∉ s from hy]
lemma test_basic (w : FinPlace K) : (fin w).Test (fin w).basic := by
  rw [basic, show {x : (fin w).Completion | ‖x‖ ≤ 1} = Metric.closedBall 0 1 by
    ext; simp]
  exact test_indicator (isCompact_closedBall ..)
    (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).isOpen _
lemma Test.norm_decay (hf : v.Test f) (n : ℕ) :
    ∃ C, ∀ x, ‖x‖ ^ n * ‖f x‖ ≤ C := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    simpa using! f.decay' n 0
  | fin w =>
    let g (x : (fin w).Completion) := ‖x‖ ^ n
    have h : HasCompactSupport (fun x => g x * ‖f x‖) :=
      hf.2.norm.mul_left (f := g)
    obtain ⟨C,hC⟩ := h.exists_bound_of_continuous
      ((continuous_norm.pow _).mul hf.continuous.norm)
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩
lemma Test.decay (hf : v.Test f) (n : ℕ) :
    ∃ C, 0 < C ∧ ∀ x, max 1 (v.moduleCharacter x) ^ n * ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hf.norm_decay (v.deg*n)
  obtain ⟨D,hD⟩ := hf.norm_decay 0
  refine ⟨max 1 (max C D), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x => ?_⟩
  refine le_trans ?_ (le_max_right ..)
  rcases le_total 1 (v.moduleCharacter x) with h|h
  · rw [max_eq_right h, moduleCharacter_def, ← pow_mul]
    exact (hC x).trans (le_max_left ..)
  · rw [max_eq_left h]
    refine le_trans ?_ (le_max_right ..)
    simpa using hD x
lemma basic_eq_one (x : v.Completion) (hx : ‖x‖ ≤ 1) : v.basic x = 1 :=
  indicator_of_mem (s := {x : v.Completion | ‖x‖ ≤ 1}) hx _
lemma basic_dilate (a : v.Completion) (ha : ‖a‖ = 1) (x) :
    v.basic (a*x) = v.basic x := by
  simp only [basic, indicator, mem_ofPred, norm_mul, ha, one_mul]
lemma basic_decay (n : ℕ) (x : v.Completion) :
    max 1 (v.moduleCharacter x) ^ n * ‖v.basic x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [moduleCharacter_def, max_eq_left (pow_le_one₀ (norm_nonneg x) hx), basic_eq_one x hx]
    simp
  simp [basic,hx]
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Mero ===
section
section
open Filter Set
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
variable {f g : ℂ → ℂ} {x : ℂ}
lemma mero_eq_on {U : Set ℂ} (hc : IsPreconnected U) (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hx : x ∈ U) (h : f =ᶠ[𝓝[≠] x] g)
    {y} (hy : y ∈ U) : f =ᶠ[𝓝[≠] y] g := by
  suffices e : meromorphicOrderAt (f-g) y = ⊤ by
    simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using meromorphicOrderAt_eq_top_iff.mp e
  by_contra n
  exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hc hy hx n
    (meromorphicOrderAt_eq_top_iff.mpr (by simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using h))
lemma mero_eq (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) (y : ℂ) : f =ᶠ[𝓝[≠] y] g :=
  mero_eq_on isPreconnected_univ hf hg (mem_univ _) h (mem_univ _)
lemma mero_eval (hf : MeromorphicNFAt f x) (hg : MeromorphicNFAt g x)
    (h : f =ᶠ[𝓝[≠] x] g) : f x = g x :=
  ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp h).eq_of_nhds
lemma meroNF_ext (hf : MeromorphicNFOn f univ) (hg : MeromorphicNFOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f = g := by
  funext y
  exact mero_eval (hf (mem_univ y)) (hg (mem_univ y))
    (mero_eq hf.meromorphicOn hg.meromorphicOn h y)
lemma mero_analytic (hf : MeromorphicNFAt f x) (hg : AnalyticAt ℂ g x)
    (h : f =ᶠ[𝓝[≠] x] g) : AnalyticAt ℂ f x :=
  hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((meromorphicOrderAt_congr h).symm ▸ hg.meromorphicOrderAt_nonneg)
lemma codiscrete_iff (p : ℂ → Prop) :
    (∀ᶠ z in codiscrete ℂ, p z) ↔ ∀ x, ∀ᶠ z in 𝓝[≠] x, p z := by
  change {z | p z} ∈ codiscreteWithin univ ↔ ∀ x, {z | p z} ∈ 𝓝[≠] x
  simp [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
lemma mero_extend (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f =ᶠ[codiscrete ℂ] g :=
  (codiscrete_iff _).mpr (mero_eq hf hg h)
lemma mero_at (h : f =ᶠ[codiscrete ℂ] g) (x) : f =ᶠ[𝓝[≠] x] g :=
  (codiscrete_iff _).mp h x
lemma mero_nonzero (hf : MeromorphicOn f univ) (h : meromorphicOrderAt f x ≠ ⊤) :
    ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
  (codiscrete_iff _).mpr fun y =>
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf _ (mem_univ y))).mp
      (hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
        (mem_univ x) (mem_univ y) h)
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Uniqueness ===
section
section
open Filter Topology NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace IsContinuation
variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg
theorem meromorphic_unique (hf : MeromorphicOn f Set.univ)
    (hf' : ∀ z : ℂ, 1 < z.re → f z = dedekindZeta K z) (s : ℂ) :
    meromorphicZeta g =ᶠ[𝓝[≠] s] f := by
  apply OAI.NumberTheory.Transcendence.Arith.Thesis.mero_eq hg.meromorphicOn hf (x := 2)
  refine EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hg.meromorphicZeta_eq hz, hf' z hz]
end IsContinuation
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Positive ===
section
noncomputable section
open Set Filter
open scoped ComplexOrder Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis.Landau
public abbrev Ray := Ioi (1:ℝ)
public def term (c : ℂ) (q : ℝ) : Ray → ℂ :=
  fun x => c * (q ^ (-(x:ℝ)) : ℝ)
public def cone : AddSubmonoid (Ray → ℂ) :=
  (AddSubmonoid.closure {f | ∃ c q, 0 ≤ c ∧ 1 ≤ q ∧ term c q = f}).topologicalClosure
variable {f g : Ray → ℂ}
lemma cone_closed : IsClosed (cone : Set (Ray → ℂ)) :=
  AddSubmonoid.isClosed_topologicalClosure _
lemma term_mem {c : ℂ} {q : ℝ} (hc : 0 ≤ c) (hq : 1 ≤ q) : term c q ∈ cone := by
  apply AddSubmonoid.le_topologicalClosure
  exact AddSubmonoid.subset_closure ⟨_,_,hc,hq,rfl⟩
lemma cone_induction (P : (Ray → ℂ) → Prop) (hc : IsClosed {f | P f}) (hz : P 0)
    (ha : ∀ f g, P f → P g → P (f + g))
    (ht : ∀ c q, 0 ≤ c → 1 ≤ q → P (term c q)) (hf : f ∈ cone) : P f := by
  let S := AddSubmonoid.closure {f | ∃ c q, 0 ≤ c ∧ 1 ≤ q ∧ term c q = f}
  change f ∈ closure (S : Set (Ray → ℂ)) at hf
  refine closure_minimal ?_ hc hf
  intro g hg
  refine AddSubmonoid.closure_induction (motive := fun x _ => P x)
    ?_ hz (fun x y _ _ => ha x y) hg
  rintro _ ⟨c,q,hc,hq,rfl⟩
  exact ht _ _ hc hq
lemma cone_nonneg (hf : f ∈ cone) (x) : 0 ≤ f x := by
  refine cone_induction (fun f => 0 ≤ f x) (isClosed_le continuous_const (continuous_apply x))
    le_rfl (fun _ _ => add_nonneg) ?_ hf
  intro c q hc hq
  exact mul_nonneg hc (by positivity)
lemma cone_const {c : ℂ} (hc : 0 ≤ c) : (fun _ => c) ∈ cone := by
  rw [show (fun _ => c) = term c 1 by ext x; simp [term]]
  exact term_mem hc le_rfl
lemma cone_mul (hf : f ∈ cone) (hg : g ∈ cone) : f * g ∈ cone := by
  refine cone_induction (fun f => f * g ∈ cone)
    (cone_closed.preimage (continuous_id.mul continuous_const)) (by simp)
    (fun x y hx hy => by rw [add_mul]; exact cone.add_mem hx hy) ?_ hf
  intro c q hc hq
  refine cone_induction (fun g => term c q * g ∈ cone)
    (cone_closed.preimage (continuous_const.mul continuous_id)) (by simp)
    (fun x y hx hy => by rw [mul_add]; exact cone.add_mem hx hy) ?_ hg
  intro d p hd hp
  convert term_mem (mul_nonneg hc hd) (one_le_mul_of_one_le_of_one_le hq hp) using 1
  ext x
  simp only [Pi.mul_apply, term, Real.mul_rpow (by positivity : 0 ≤ q) (by positivity : 0 ≤ p),
    Complex.ofReal_mul]
  ring
public def ringCone : Subsemiring (Ray → ℂ) where
  toAddSubmonoid := cone
  one_mem' := cone_const zero_le_one
  mul_mem' := cone_mul
lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Ray → ℂ}
    (ht : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) (hf : ∀ᶠ i in l, F i ∈ ringCone) :
    f ∈ ringCone :=
  cone_closed.mem_of_tendsto (tendsto_pi_nhds.mpr ht) hf
lemma geometric (hf : f ∈ ringCone) (hn : ∀ x, ‖f x‖ < 1) :
    (fun x => (1 - f x)⁻¹) ∈ ringCone := by
  refine limit (F := fun S => ∑ n ∈ S, f ^ n) (l := (atTop : Filter (Finset ℕ))) ?_
    (Eventually.of_forall fun S => ringCone.sum_mem fun n _ => ringCone.pow_mem hf n)
  intro x
  simp only [Finset.sum_apply, Pi.pow_apply]
  exact hasSum_geometric_of_norm_lt_one (hn x)
lemma difference (hf : f ∈ cone) {h : ℝ} (hh : 0 ≤ h) (g : Ray → Ray)
    (hg : ∀ x, (g x:ℝ) = x + h) : (fun x => f x - f (g x)) ∈ cone := by
  refine cone_induction (fun f => (fun x => f x - f (g x)) ∈ cone) ?_ ?_ ?_ ?_ hf
  · exact cone_closed.preimage (f := fun (f : Ray → ℂ) x => f x - f (g x)) (by fun_prop)
  · simpa only [Pi.zero_apply, sub_self] using! cone.zero_mem
  · intro a b ha hb
    convert cone.add_mem ha hb using 1
    ext x; simp only [Pi.add_apply]; ring
  · intro c q hc hq
    have hn : 0 ≤ c * (1 - (q ^ (-h) : ℝ)) :=
      mul_nonneg hc (sub_nonneg.mpr (by
        exact_mod_cast Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr hh)))
    convert term_mem hn hq using 1
    ext x
    simp only [term, hg, neg_add, Real.rpow_add (by positivity : 0 < q), Complex.ofReal_mul]
    ring
variable {F : ℂ → ℂ}
lemma neg_deriv (hF : (fun x : Ray => F x) ∈ cone) (hd : Differentiable ℂ F) :
    (fun x : Ray => -deriv F x) ∈ cone := by
  refine limit (l := 𝓝[>] (0:ℝ)) (F := fun h x => h⁻¹ • (F x - F ((x:ℝ) + h : ℝ))) ?_ ?_
  · intro x
    simpa only [← smul_neg, neg_sub] using
      (hd x).hasDerivAt.comp_ofReal.tendsto_slope_zero_right.neg
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 := (show 0 < h from hh).le
    simp only [Complex.real_smul]
    exact cone_mul (cone_const (by positivity))
      (difference hF hh0 (fun x => ⟨x + h, lt_add_of_lt_of_nonneg x.2 hh0⟩) (fun _ => rfl))
lemma alternating (hF : (fun x : Ray => F x) ∈ ringCone) (hd : Differentiable ℂ F) (n : ℕ) :
    (fun x : Ray => (-1)^n * iteratedDeriv n F x) ∈ cone := by
  have ha (n) : Differentiable ℂ (iteratedDeriv n F) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  induction n with
  | zero => simpa using! hF
  | succ n ih =>
    simpa only [iteratedDeriv_succ, pow_succ', deriv_const_mul_field, neg_mul, one_mul]
      using neg_deriv (F := fun x => (-1)^n * iteratedDeriv n F x) ih ((ha n).const_mul _)
lemma zero_ne (hF : (fun x : Ray => F x) ∈ ringCone) (hd : Differentiable ℂ F) (hn : F 2 ≠ 0) :
    F 0 ≠ 0 := by
  let two : Ray := ⟨2,show (1:ℝ) < 2 by norm_num⟩
  have ha (n) : 0 ≤ (-1)^n * iteratedDeriv n F 2 := by
    simpa [two] using cone_nonneg (alternating hF hd n) two
  have hpos : 0 < F 2 := lt_of_le_of_ne (by simpa using ha 0) (Ne.symm hn)
  exact (hpos.trans_le (hd.apply_le_of_iteratedDeriv_alternating
    (fun n _ => ha n) (show (0:ℂ) ≤ 2 by norm_num))).ne'
end OAI.NumberTheory.Transcendence.Arith.Thesis.Landau
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Basic ===
section
namespace OAI.NumberTheory.Transcendence
public noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ
public instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
public instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Galois ===
section
section
noncomputable section
open IntermediateField Filter
open scoped Topology
namespace OAI.NumberTheory.Transcendence
section Krull
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
theorem eventually_krull_apply_eq {x : E} (hx : IsAlgebraic F x)
    (g : Gal(E/F)) : ∀ᶠ h : Gal(E/F) in 𝓝 g, h x = g x := by
  let L := adjoin F {x}
  have : FiniteDimensional F L := adjoin.finiteDimensional hx.isIntegral
  have ht : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using
      (continuous_id'.const_mul g⁻¹).tendsto g
  filter_upwards [ht.eventually (L.fixingSubgroup_isOpen.mem_nhds (L.fixingSubgroup.one_mem))]
    with h hh
  have hfix : g.symm (h x) = x :=
    (L.mem_fixingSubgroup_iff _).mp hh x (mem_adjoin_simple_self F x)
  exact g.symm.injective (by rw [hfix, g.symm_apply_apply])
theorem tendsto_krull_iff {X : Type*} {l : Filter X}
    {f : X → Gal(E/F)} {g : Gal(E/F)} :
    Tendsto f l (𝓝 g) ↔
    ∀ x : E, IsAlgebraic F x → ∀ᶠ i in l, f i x = g x := by
  refine ⟨fun h _ hx => h.eventually (eventually_krull_apply_eq hx g), fun h => ?_⟩
  suffices ht : Tendsto (fun i => g⁻¹ * f i) l (𝓝 1) by
    simpa using ht.const_mul g
  intro s hs
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff F E s).mp hs
  let b := Module.finBasis F L
  have hb : ∀ᶠ i in l, ∀ j, f i (b j) = g (b j) := by
    refine eventually_all.mpr fun j => h _ ?_
    exact (Algebra.IsAlgebraic.isAlgebraic (b j)).algHom L.val
  change ∀ᶠ i in l, g⁻¹ * f i ∈ s
  filter_upwards [hb] with i hi
  apply hs
  refine (L.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
  have hfg : ((f i).toAlgHom.comp L.val).toLinearMap = (g.toAlgHom.comp L.val).toLinearMap :=
    b.ext hi
  have hx' : f i x = g x := DFunLike.congr_fun hfg ⟨x, hx⟩
  change g.symm (f i x) = x
  rw [hx', g.symm_apply_apply]
theorem continuous_krull_iff {X : Type*} [TopologicalSpace X]
    {f : X → Gal(E/F)} :
    Continuous f ↔
    ∀ x : E, IsAlgebraic F x → ∀ i, ∀ᶠ j in 𝓝 i, f j x = f i x := by
  rw [continuous_iff_continuousAt]
  simp only [ContinuousAt, tendsto_krull_iff]
  exact ⟨fun h x hx i => h i x hx, fun h i x hx => h x hx i⟩
end Krull
public abbrev GQ := Gal(qbar/ℚ)
public def galRes : Gal(ℂ/ℚ) →* GQ :=
  AlgEquiv.restrictNormalHom qbar
@[simp]
theorem coe_galRes (g : Gal(ℂ/ℚ)) (x : qbar) : (galRes g x : ℂ) = g x :=
  AlgEquiv.restrictNormalHom_apply _ _ _
theorem continuous_galRes : Continuous galRes := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (show IsAlgebraic ℚ (x : ℂ) from hx.algHom qbar.val) g]
    with h hh
  apply Subtype.ext
  rwa [coe_galRes, coe_galRes]
variable (K : IntermediateField ℚ ℂ)
public def qPart : IntermediateField ℚ qbar := K.comap qbar.val
@[simp]
theorem mem_qPart {x : qbar} : x ∈ qPart K ↔ (x : ℂ) ∈ K := Iff.rfl
public def GK : Subgroup GQ := (qPart K).fixingSubgroup
theorem mem_GK {g : GQ} : g ∈ GK K ↔ ∀ x : qbar, (x : ℂ) ∈ K → g x = x :=
  (qPart K).mem_fixingSubgroup_iff _
theorem GK_antitone : Antitone GK := by
  intro S T h g hg
  exact (mem_GK S).mpr fun x hx => (mem_GK T).mp hg x (h hx)
theorem isClosed_GK : IsClosed (GK K : Set GQ) :=
  InfiniteGalois.fixingSubgroup_isClosed (qPart K)
public instance compactSpace_GK : CompactSpace (GK K) :=
  isCompact_iff_compactSpace.mp (isClosed_GK K).isCompact
@[simp]
theorem fixedField_GK : fixedField (GK K) = qPart K :=
  InfiniteGalois.fixedField_fixingSubgroup _
theorem forall_GK_apply_eq_iff {x : qbar} :
    (∀ g ∈ GK K, g x = x) ↔ (x : ℂ) ∈ K := by
  rw [← mem_qPart, ← fixedField_GK]
  exact (mem_fixedField_iff ..).symm
@[simp]
theorem qPart_map (L : IntermediateField ℚ qbar) : qPart (L.map qbar.val) = L :=
  IntermediateField.comap_map ..
@[simp]
theorem GK_map (L : IntermediateField ℚ qbar) : GK (L.map qbar.val) = L.fixingSubgroup := by
  rw [GK, qPart_map]
@[simp]
theorem qPart_bot : qPart ⊥ = ⊥ := by
  ext x
  simp only [mem_qPart, IntermediateField.mem_bot]
  exact ⟨fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩, fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩⟩
@[simp]
theorem GK_bot : GK ⊥ = ⊤ := by simp [GK]
@[simp]
theorem qPart_qbar : qPart qbar = ⊤ := by
  exact top_unique (fun x _ => x.prop)
@[simp]
theorem GK_qbar : GK qbar = ⊥ := by simp [GK]
section Instances
variable {L M : Type*} [Field L] [CharZero L] [Field M] [CharZero M]
  (S T : IntermediateField ℚ L) [NumberField S] [NumberField T]
public instance numberField_bot : NumberField (⊥ : IntermediateField ℚ L) :=
  NumberField.of_module_finite ℚ _
public instance numberField_sup : NumberField ↥(S ⊔ T) :=
  NumberField.of_module_finite ℚ _
public instance numberField_map (i : L →ₐ[ℚ] M) : NumberField (S.map i) :=
  NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv
end Instances
section Finite
variable [NumberField K]
theorem nf_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K
public def inclQbar : K →ₐ[ℚ] qbar := inclusion (nf_le_qbar K)
@[simp]
theorem coe_inclQbar (x : K) : (inclQbar K x : ℂ) = x := rfl
theorem inclQbar_injective : Function.Injective (inclQbar K) := (inclQbar K).injective
public def equivQPart : K ≃ₐ[ℚ] qPart K where
  __ := (inclQbar K).codRestrict (qPart K).toSubalgebra (fun x => x.prop)
  invFun x := ⟨x.1.1, x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
theorem coe_equivQPart (x : K) : (equivQPart K x : qbar) = inclQbar K x := rfl
public instance numberField_qPart : NumberField (qPart K) :=
  NumberField.of_ringEquiv _ _ (equivQPart K).toRingEquiv
theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _
theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm
public instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'
theorem normal_GK_iff : (GK K).Normal ↔ IsGalois ℚ K :=
  (InfiniteGalois.normal_iff_isGalois (qPart K)).trans (equivQPart K).transfer_galois.symm
public instance normal_GK [IsGalois ℚ K] : (GK K).Normal := (normal_GK_iff K).mpr inferInstance
theorem mem_GK_iff_incl {g : GQ} :
    g ∈ GK K ↔ ∀ x, g (inclQbar K x) = inclQbar K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩
@[simp]
theorem apply_inclQbar (g : GK K) (x : K) : (g : GQ) (inclQbar K x) = inclQbar K x :=
  (mem_GK_iff_incl K).mp g.prop x
theorem galRes_mem_GK {g : Gal(ℂ/ℚ)} :
    galRes g ∈ GK K ↔ ∀ x ∈ K, g x = x := by
  simp_rw [mem_GK_iff_incl, Subtype.ext_iff, coe_galRes, coe_inclQbar]
  exact Subtype.forall
theorem comap_galRes_GK : (GK K).comap galRes = K.fixingSubgroup := by
  ext g
  rw [Subgroup.mem_comap, galRes_mem_GK, K.mem_fixingSubgroup_iff]
variable (L : IntermediateField ℚ ℂ) [NumberField L]
omit [NumberField K] in
theorem GK_le_iff : GK K ≤ GK L ↔ L ≤ K := by
  refine ⟨fun h x hx => ?_, fun h => GK_antitone h⟩
  exact (forall_GK_apply_eq_iff K (x := inclQbar L ⟨x, hx⟩)).mp fun _ hg =>
    (mem_GK_iff_incl L).mp (h hg) _
@[simp]
theorem map_qPart : (qPart K).map qbar.val = K := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
    fun hx => ⟨inclQbar K ⟨x, hx⟩, hx, rfl⟩⟩
theorem qPart_sup : qPart (K ⊔ L) = qPart K ⊔ qPart L := by
  have h : (qPart K ⊔ qPart L).map qbar.val = K ⊔ L :=
    (IntermediateField.map_sup (qPart K) (qPart L) qbar.val).trans
      (congrArg₂ (· ⊔ ·) (map_qPart K) (map_qPart L))
  exact (congrArg qPart h).symm.trans (qPart_map (qPart K ⊔ qPart L))
theorem GK_sup : GK (K ⊔ L) = GK K ⊓ GK L := by
  unfold GK
  rw [qPart_sup, IntermediateField.fixingSubgroup_sup]
end Finite
theorem exists_galois_GK_subset [NumberField K] {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ K ≤ L ∧
      (GK L : Set GQ) ⊆ s := by
  obtain ⟨L, hL, hLn, hLs⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ qbar _).mp
    (inter_mem hs ((isOpen_GK K).mem_nhds (GK K).one_mem))
  haveI : FiniteDimensional ℚ L := hL
  haveI : Normal ℚ L := hLn
  haveI hnf : NumberField L := NumberField.of_module_finite ℚ _
  have hnf_map : NumberField (L.map qbar.val) :=
    NumberField.of_ringEquiv _ _ (L.equivMap qbar.val).toRingEquiv
  have hgal_map : IsGalois ℚ (L.map qbar.val) := by
    have : IsGalois ℚ L := { to_isSeparable := inferInstance, to_normal := hLn }
    exact @IsGalois.of_algEquiv ℚ _ _ _ _ _ _ _ this (L.equivMap qbar.val)
  have hex : (GK (L.map qbar.val) : Set GQ) ⊆ s ∩ (GK K : Set GQ) := by
    rw [GK_map]
    exact hLs
  exact ⟨L.map qbar.val, hnf_map, hgal_map,
    (GK_le_iff _ _).mp (hex.trans Set.inter_subset_right), hex.trans Set.inter_subset_left⟩
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  haveI : NumberField L := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, NumberField.of_ringEquiv _ _ (L.equivMap qbar.val).toRingEquiv,
    (GK_map L).trans he⟩
theorem exists_galois_GK_subset' [NumberField K] {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧
      ∃ h : K ≤ L, ∀ g : GK L, Subgroup.inclusion (GK_antitone h) g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨L, hL, hG, hK, hLt⟩ := exists_galois_GK_subset K ht
  exact ⟨L, hL, hG, hK, fun g => hts (hLt g.prop)⟩
section Restrict
variable [NumberField K] [Normal ℚ K]
public def restrictK : GQ →* Gal(K/ℚ) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom K
@[simp]
theorem inclQbar_restrictK (g : GQ) (x : K) :
    inclQbar K (restrictK K g x) = g (inclQbar K x) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormal_commutes g K x
@[simp]
theorem coe_restrictK (g : GQ) (x : K) :
    (restrictK K g x : ℂ) = g (inclQbar K x) :=
  congrArg Subtype.val (inclQbar_restrictK K g x)
theorem restrictK_surjective : Function.Surjective (restrictK K) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom_surjective _
@[simp]
theorem ker_restrictK : (restrictK K).ker = GK K := by
  ext g
  rw [MonoidHom.mem_ker, mem_GK_iff_incl, AlgEquiv.ext_iff]
  simp_rw [← inclQbar_restrictK, (inclQbar_injective K).eq_iff]
  rfl
theorem continuous_restrictK : Continuous (restrictK K) := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (hx.algHom (inclQbar K)) g] with h hh
  apply inclQbar_injective K
  rwa [inclQbar_restrictK, inclQbar_restrictK]
end Restrict
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Arch ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField
open scoped ComplexConjugate
public def conjQ : GQ :=
  galRes (Complex.conjAe.restrictScalars ℚ)
@[simp] theorem coe_conjQ (x : qbar) : (conjQ x : ℂ) = conj (x : ℂ) := by
  rw [conjQ, coe_galRes]
  rfl
@[simp] theorem conjQ_mul_self : conjQ * conjQ = 1 := by ext; simp
public def archConj (g : GQ) : GQ :=
  g⁻¹ * conjQ * g
@[simp] theorem apply_archConj (g : GQ) (x : qbar) :
    g (archConj g x) = conjQ (g x) := by
  simp [archConj]
@[simp] theorem archConj_one : archConj 1 = conjQ := by simp [archConj]
theorem archConj_mul (g h : GQ) :
    archConj (g * h) = h⁻¹ * archConj g * h := by simp [archConj, mul_assoc]
@[simp] theorem archConj_mul_self (g : GQ) :
    archConj g * archConj g = 1 := by simp [archConj, mul_assoc, ← mul_assoc conjQ conjQ]
variable (K : IntermediateField ℚ ℂ) [NumberField K]
public def archEmb (g : GQ) : K →+* ℂ :=
  (qbar.val.comp (g.toAlgHom.comp (inclQbar K))).toRingHom
theorem archEmb_apply (g : GQ) (x : K) :
    archEmb K g x = (g (inclQbar K x) : ℂ) := rfl
theorem archEmb_surjective : Function.Surjective (archEmb K) := by
  intro f
  let := f.toAlgebra
  let := (inclQbar K).toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K qbar := .tower_top (K := ℚ) _
  let F : qbar →ₐ[K] ℂ := IsAlgClosed.lift
  let φ := F.toRingHom.toRatAlgHom
  refine ⟨φ.restrictNormal' qbar, RingHom.ext fun x => ?_⟩
  exact (φ.restrictNormal_commutes qbar (inclQbar K x)).trans (F.commutes x)
theorem archConj_mem_GK_iff (g : GQ) :
    archConj g ∈ GK K ↔ ComplexEmbedding.IsReal (archEmb K g) := by
  rw [mem_GK_iff_incl, ComplexEmbedding.isReal_iff, RingHom.ext_iff]
  apply forall_congr'
  intro x
  rw [← g.injective.eq_iff, apply_archConj, Subtype.ext_iff, coe_conjQ]
  rfl
theorem archConj_mem_GK [IsTotallyReal K] (g : GQ) :
    archConj g ∈ GK K :=
  (archConj_mem_GK_iff K g).mpr (IsTotallyReal.complexEmbedding_isReal _)
theorem totallyReal_iff_archConj :
    IsTotallyReal K ↔ ∀ g, archConj g ∈ GK K := by
  refine ⟨fun _ => archConj_mem_GK K, fun h => ⟨fun v => ?_⟩⟩
  obtain ⟨g,hg⟩ := archEmb_surjective K v.embedding
  rw [InfinitePlace.isReal_iff, ← hg, ← archConj_mem_GK_iff]
  exact h g
theorem totallyComplex_iff_archConj :
    IsTotallyComplex K ↔ ∀ g, archConj g ∉ GK K := by
  rw [isTotallyComplex_iff]
  simp_rw [← InfinitePlace.not_isReal_iff_isComplex, archConj_mem_GK_iff]
  constructor
  · intro h g
    rw [← InfinitePlace.isReal_mk_iff]
    exact h _
  · intro h v
    obtain ⟨g,hg⟩ := archEmb_surjective K v.embedding
    rw [InfinitePlace.isReal_iff, ← hg]
    exact h g
variable [IsTotallyReal K]
public def archConjK (g : GQ) : GK K :=
  ⟨archConj g, archConj_mem_GK K g⟩
@[simp] theorem coe_archConjK (g : GQ) :
    (archConjK K g : GQ) = archConj g := rfl
@[simp] theorem archConjK_mul_self (g : GQ) :
    archConjK K g * archConjK K g = 1 :=
  Subtype.ext (archConj_mul_self g)
theorem archConjK_mul (g : GQ) (h : GK K) :
    archConjK K (g * h) = h⁻¹ * archConjK K g * h :=
  Subtype.ext (archConj_mul g h)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Char ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter Topology
public structure Char (G : Type*) [Group G] [TopologicalSpace G] extends G →* qbar where
  isOpen_ker : IsOpen (toMonoidHom.ker : Set G)
public abbrev GalChar (K : IntermediateField ℚ ℂ) := Char (GK K)
namespace Char
variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
lemma injective_toMonoidHom : Function.Injective (toMonoidHom (G := G)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl
public instance : FunLike (Char G) G qbar where
  coe χ := χ.toMonoidHom
  coe_injective _ _ h := injective_toMonoidHom (DFunLike.coe_injective h)
public instance : MonoidHomClass (Char G) G qbar where
  map_one χ := map_one χ.toMonoidHom
  map_mul χ := map_mul χ.toMonoidHom
variable (χ : Char G)
@[simp] lemma coe_toMonoidHom : (χ.toMonoidHom : G → qbar) = χ := rfl
lemma ext {χ ψ : Char G} (h : ∀ g, χ g = ψ g) : χ = ψ :=
  DFunLike.ext _ _ h
public def toUnits : G →* (↥qbar)ˣ := χ.toMonoidHom.toHomUnits
@[simp] lemma coe_toUnits (g : G) : (χ.toUnits g : qbar) = χ g := rfl
@[simp] lemma ker_toUnits : χ.toUnits.ker = χ.ker := by
  ext; simp [Units.ext_iff]
@[simp] lemma ne_zero (g : G) : χ g ≠ 0 := (χ.toUnits g).ne_zero
lemma mem_ker {g : G} : g ∈ χ.ker ↔ χ g = 1 := Iff.rfl
public def comp (f : H →* G) (hf : Continuous f) : Char H where
  toMonoidHom := χ.toMonoidHom.comp f
  isOpen_ker := χ.isOpen_ker.preimage hf
@[simp] lemma comp_apply (f : H →* G) (hf : Continuous f) (g : H) :
    χ.comp f hf g = χ (f g) := rfl
variable [IsTopologicalGroup G]
lemma locallyConstant_aux {M : Type*} [MulOneClass M] (χ : G →* M)
    (h : IsOpen (χ.ker : Set G)) : IsLocallyConstant χ := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x =>
    ⟨_, h.preimage (continuous_const (y := x⁻¹) |>.mul continuous_id), ?_, fun x' hx => ?_⟩
  · change x⁻¹ * x ∈ χ.ker
    simp
  · change χ (x⁻¹ * x') = 1 at hx
    calc χ x' = χ (x * (x⁻¹ * x')) := by simp
         _ = χ x := by rw [map_mul, hx, mul_one]
lemma locallyConstant : IsLocallyConstant χ :=
  locallyConstant_aux χ.toMonoidHom χ.isOpen_ker
lemma locallyConstant_toUnits : IsLocallyConstant χ.toUnits :=
  locallyConstant_aux _ (by rw [ker_toUnits]; exact χ.isOpen_ker)
lemma continuous : Continuous χ := χ.locallyConstant.continuous
lemma finite_range [CompactSpace G] : (Set.range χ).Finite := χ.locallyConstant.range_finite
public instance : One (Char G) := ⟨⟨1, by simp⟩⟩
public instance : Mul (Char G) :=
  ⟨fun χ ψ => ⟨χ.toMonoidHom * ψ.toMonoidHom, (χ.locallyConstant.mul ψ.locallyConstant) {1}⟩⟩
public instance : Inv (Char G) :=
  ⟨fun χ => ⟨(invMonoidHom : qbar →* qbar).comp χ.toMonoidHom, χ.locallyConstant.inv {1}⟩⟩
omit [IsTopologicalGroup G] in
@[simp] lemma one_apply (g : G) : (1 : Char G) g = 1 := rfl
@[simp] lemma mul_apply (ψ : Char G) (g : G) : (χ * ψ) g = χ g * ψ g := rfl
@[simp] lemma inv_apply (g : G) : (χ⁻¹) g = (χ g)⁻¹ := rfl
public instance : CommGroup (Char G) where
  mul_assoc _ _ _ := ext fun _ => mul_assoc ..
  one_mul _ := ext fun _ => one_mul _
  mul_one _ := ext fun _ => mul_one _
  inv_mul_cancel χ := ext fun g => inv_mul_cancel₀ (χ.ne_zero g)
  mul_comm _ _ := ext fun _ => mul_comm ..
public def eval (g : G) : Char G →* qbar where
  toFun χ := χ g
  map_one' := one_apply g
  map_mul' χ ψ := χ.mul_apply ψ g
@[simp] lemma eval_apply (g : G) : eval g χ = χ g := rfl
@[simp] lemma div_apply (ψ : Char G) (g : G) : (χ / ψ) g = χ g / ψ g := map_div (eval g) ..
@[simp] lemma pow_apply (n : ℕ) (g : G) : (χ ^ n) g = χ g ^ n := map_pow (eval g) ..
@[simp] lemma zpow_apply (n : ℤ) (g : G) : (χ ^ n) g = χ g ^ n := map_zpow (eval g) ..
@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Char G) (g : G) :
    (∏ i ∈ s, f i) g = ∏ i ∈ s, f i g := map_prod (eval g) ..
lemma finiteIndex_ker [CompactSpace G] : χ.ker.FiniteIndex := by
  let := QuotientGroup.discreteTopology_iff.mpr χ.isOpen_ker
  have : Finite (G ⧸ χ.ker) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩
omit [IsTopologicalGroup G] in
lemma isCyclic_quotient (h : χ.ker.FiniteIndex) : IsCyclic (G ⧸ χ.ker) := by
  apply isCyclic_of_injective_ringHom (QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl)
  rw [injective_iff_map_eq_one]
  rintro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact (QuotientGroup.eq_one_iff (N := χ.ker) g).mpr
lemma orderOf_eq (h : χ.ker.FiniteIndex) : orderOf χ = χ.ker.index := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    refine ext fun g => ?_
    rw [one_apply, pow_apply, ← map_pow]
    exact χ.ker.pow_index_mem g
  have := χ.isCyclic_quotient h
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ χ.ker)
  rw [Subgroup.index, ← hx]
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [χ.mem_ker, map_pow, ← pow_apply, pow_orderOf_eq_one, one_apply]
lemma orderOf_pos [CompactSpace G] : 0 < orderOf χ :=
  (χ.orderOf_eq χ.finiteIndex_ker).symm ▸ Nat.pos_of_ne_zero χ.finiteIndex_ker.index_ne_zero
omit [IsTopologicalGroup G] in
public def twist (σ : GQ) : Char G where
  toMonoidHom := σ.toMonoidHom.comp χ.toMonoidHom
  isOpen_ker := by
    convert χ.isOpen_ker using 1
    ext g
    change σ (χ g) = 1 ↔ _
    rw [← map_one σ, σ.injective.eq_iff]
    rfl
omit [IsTopologicalGroup G] in
@[simp] lemma twist_apply (σ : GQ) (g : G) : χ.twist σ g = σ (χ g) := rfl
omit [IsTopologicalGroup G] in
@[simp] lemma ker_twist (σ : GQ) : (χ.twist σ).ker = χ.ker := by
  ext; simp
omit [IsTopologicalGroup G] in
public def restrict (S : Subgroup G) : Char S :=
  χ.comp S.subtype continuous_subtype_val
omit [IsTopologicalGroup G] in
@[simp] lemma restrict_apply (S : Subgroup G) (g : S) : χ.restrict S g = χ g := rfl
end Char
namespace GalChar
variable {K L : IntermediateField ℚ ℂ}
public def baseChange (χ : GalChar K) (h : K ≤ L) : GalChar L :=
  χ.comp (Subgroup.inclusion (GK_antitone h)) (continuous_subtype_val.subtype_mk _)
@[simp] lemma baseChange_apply (χ : GalChar K) (h : K ≤ L) (g : GK L) :
    χ.baseChange h g = χ (Subgroup.inclusion (GK_antitone h) g) := rfl
end GalChar
end OAI.NumberTheory.Transcendence.Arith.CFT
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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Hecke ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter Topology NumberField
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]
public structure Hecke extends Char (Idele K) where
  principal : ∀ x, toChar (Idele.diag x) = 1
namespace Hecke
variable {K} (ψ : Hecke K)
lemma injective_toChar : Function.Injective (toChar (K := K)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl
public instance : FunLike (Hecke K) (Idele K) qbar where
  coe ψ := ψ.toChar
  coe_injective _ _ h := injective_toChar (DFunLike.coe_injective h)
public instance : MonoidHomClass (Hecke K) (Idele K) qbar where
  map_one ψ := map_one ψ.toChar
  map_mul ψ := map_mul ψ.toChar
@[simp] lemma coe_toChar : (ψ.toChar : Idele K → qbar) = ψ := rfl
lemma ext {ψ η : Hecke K} (h : ∀ x, ψ x = η x) : ψ = η := DFunLike.ext _ _ h
@[simp] lemma apply_diag (x : Kˣ) : ψ (Idele.diag x) = 1 := ψ.principal x
lemma mem_ker {x : Idele K} : x ∈ ψ.ker ↔ ψ x = 1 := Iff.rfl
@[simp] lemma ne_zero (x : Idele K) : ψ x ≠ 0 := ψ.toChar.ne_zero x
lemma locallyConstant : IsLocallyConstant ψ := ψ.toChar.locallyConstant
lemma continuous : Continuous ψ := ψ.locallyConstant.continuous
public instance : One (Hecke K) := ⟨⟨1, by simp⟩⟩
public instance : Mul (Hecke K) := ⟨fun ψ η => ⟨ψ.toChar * η.toChar, by simp⟩⟩
public instance : Inv (Hecke K) := ⟨fun ψ => ⟨ψ.toChar⁻¹, by simp⟩⟩
public instance : Div (Hecke K) := ⟨fun ψ η => ⟨ψ.toChar / η.toChar, by simp⟩⟩
public instance : Pow (Hecke K) ℕ := ⟨fun ψ n => ⟨ψ.toChar ^ n, by simp⟩⟩
public instance : Pow (Hecke K) ℤ := ⟨fun ψ n => ⟨ψ.toChar ^ n, by simp⟩⟩
public instance : CommGroup (Hecke K) :=
  injective_toChar.commGroup toChar rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
public def toCharHom : Hecke K →* Char (Idele K) where
  toFun := toChar
  map_one' := rfl
  map_mul' _ _ := rfl
@[simp] lemma orderOf_toChar : orderOf ψ.toChar = orderOf ψ :=
  orderOf_injective toCharHom injective_toChar _
@[simp] lemma one_apply (x : Idele K) : (1 : Hecke K) x = 1 := rfl
@[simp] lemma mul_apply (η : Hecke K) (x : Idele K) : (ψ * η) x = ψ x * η x := rfl
@[simp] lemma inv_apply (x : Idele K) : (ψ⁻¹) x = (ψ x)⁻¹ := rfl
@[simp] lemma div_apply (η : Hecke K) (x : Idele K) : (ψ / η) x = ψ x / η x :=
  ψ.toChar.div_apply η.toChar x
@[simp] lemma pow_apply (n : ℕ) (x : Idele K) : (ψ ^ n) x = ψ x ^ n :=
  ψ.toChar.pow_apply n x
@[simp] lemma zpow_apply (n : ℤ) (x : Idele K) : (ψ ^ n) x = ψ x ^ n :=
  ψ.toChar.zpow_apply n x
public def eval (x : Idele K) : Hecke K →* qbar := (Char.eval x).comp toCharHom
@[simp] lemma eval_apply (x : Idele K) : eval x ψ = ψ x := rfl
@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Hecke K) (x : Idele K) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := map_prod (eval x) ..
public def component (v : Place K) : Char v.Completionˣ :=
  ψ.toChar.comp (Idele.single v) (Idele.continuous_single v)
lemma component_apply (v : Place K) (x) : ψ.component v x = ψ (Idele.single v x) := rfl
public def componentHom (v : Place K) : Hecke K →* Char v.Completionˣ where
  toFun ψ := ψ.component v
  map_one' := Char.ext fun _ => rfl
  map_mul' _ _ := Char.ext fun _ => rfl
section
variable (η : Hecke K) (v : Place K)
@[simp] lemma component_one : (1 : Hecke K).component v = 1 := map_one (componentHom v)
@[simp] lemma component_mul :
    (ψ * η).component v = ψ.component v * η.component v := map_mul (componentHom v) ..
@[simp] lemma component_inv : (ψ⁻¹).component v = (ψ.component v)⁻¹ :=
  map_inv (componentHom v) ψ
@[simp] lemma component_div :
    (ψ / η).component v = ψ.component v / η.component v := map_div (componentHom v) ..
@[simp] lemma component_pow (n : ℕ) :
    (ψ ^ n).component v = ψ.component v ^ n := map_pow (componentHom v) ..
@[simp] lemma component_zpow (n : ℤ) :
    (ψ ^ n).component v = ψ.component v ^ n := map_zpow (componentHom v) ..
end
public def parity (v : InfinitePlace K) : qbar := ψ.component (.inf v) (-1)
lemma parity_eq_or (v : InfinitePlace K) :
    ψ.parity v = 1 ∨ ψ.parity v = -1 := by
  rw [parity, ← mul_self_eq_one_iff, ← map_mul]
  simp
open Place
public def Unramified (v : FinPlace K) : Prop :=
  ∀ x ∈ (fin v).subgroup, ψ.component (fin v) x = 1
public def euler (v : FinPlace K) : qbar :=
  if ψ.Unramified v then ψ.component (fin v) v.uniformizer else 0
section
variable {ψ} {v : FinPlace K}
lemma unramified_iff :
    ψ.Unramified v ↔ ∀ x, v.ord x = 0 → ψ.component (fin v) x = 1 := by
  simp [Unramified, FinPlace.ord_eq_iff]
lemma euler_ne_zero : ψ.euler v ≠ 0 ↔ ψ.Unramified v := by simp [euler]
lemma Unramified.euler_eq (h : ψ.Unramified v) :
    ψ.euler v = ψ.component (fin v) v.uniformizer := if_pos h
lemma Unramified.component_eq (h : ψ.Unramified v) (x) :
    ψ.component (fin v) x = ψ.euler v ^ v.ord x := by
  rw [h.euler_eq, ← map_zpow, ← div_eq_one_iff_eq ((ψ.component _).ne_zero _), ← map_div]
  apply unramified_iff.mp h
  change Multiplicative.toAdd (v.ordHom _) = 0
  rw [map_div, map_zpow, toAdd_div, toAdd_zpow]
  change v.ord x - _ • v.ord v.uniformizer = 0
  simp
@[simp] lemma unramified_one : (1 : Hecke K).Unramified v := by simp [Unramified]
@[simp] lemma euler_one : (1 : Hecke K).euler v = 1 := by simp [euler]
@[simp] lemma unramified_inv : (ψ⁻¹).Unramified v ↔ ψ.Unramified v := by simp [Unramified]
lemma Unramified.mul {η : Hecke K} (h : ψ.Unramified v) (k : η.Unramified v) :
    (ψ * η).Unramified v := by intro x hx; simp [h x hx, k x hx]
lemma Unramified.mul_iff (h : ψ.Unramified v) (η : Hecke K) :
    (ψ * η).Unramified v ↔ η.Unramified v :=
  ⟨fun h' => inv_mul_cancel_left ψ η ▸ (unramified_inv.mpr h).mul h', h.mul⟩
lemma Unramified.euler_mul (h : ψ.Unramified v) (η : Hecke K) :
    (ψ * η).euler v = ψ.euler v * η.euler v := by
  by_cases k : η.Unramified v <;> simp [euler, h.mul_iff, h, k]
@[simp] lemma euler_inv : (ψ⁻¹).euler v = (ψ.euler v)⁻¹ := by
  by_cases h : ψ.Unramified v <;> simp [euler, h]
lemma Unramified.pow (h : ψ.Unramified v) (n : ℕ) : (ψ ^ n).Unramified v := by
  intro x hx; simp [h x hx]
lemma Unramified.euler_pow (h : ψ.Unramified v) (n : ℕ) :
    (ψ ^ n).euler v = ψ.euler v ^ n := by simp [euler, h, h.pow]
end
public def twist (σ : GQ) : Hecke K where
  toChar := ψ.toChar.twist σ
  principal := by simp
@[simp] lemma twist_apply (σ : GQ) (x : Idele K) : ψ.twist σ x = σ (ψ x) := rfl
@[simp] lemma component_twist (σ : GQ) (v : Place K) :
    (ψ.twist σ).component v = (ψ.component v).twist σ := Char.ext fun _ => rfl
@[simp] lemma unramified_twist (σ : GQ) (v : FinPlace K) :
    (ψ.twist σ).Unramified v ↔ ψ.Unramified v := by simp [Unramified]
@[simp] lemma euler_twist (σ : GQ) (v : FinPlace K) :
    (ψ.twist σ).euler v = σ (ψ.euler v) := by
  by_cases h : ψ.Unramified v <;> simp [euler, h]
end Hecke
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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.HeckeExt ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
open Filter NumberField Place
variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)
lemma le_ker_diag : Idele.diag.range ≤ ψ.ker := by
  rintro _ ⟨x, rfl⟩
  exact ψ.principal x
lemma eventually_unramified : ∀ᶠ v : FinPlace K in cofinite, ψ.Unramified v :=
  (Place.eventually_iff_fin.mp (Idele.eventually_single_le ψ.isOpen_ker)).mono
    (fun _ h _ hx => h hx)
lemma tail_le_ker_iff (S : Set (Place K)) (hs : ∀ v : InfinitePlace K, .inf v ∈ S) :
    Idele.tail S ≤ ψ.ker ↔ ∀ v : FinPlace K, .fin v ∉ S → ψ.Unramified v := by
  rw [Idele.tail_le_iff (ψ.ker.isClosed_of_isOpen ψ.isOpen_ker)]
  constructor
  · intro h v hv x hx
    exact h _ hv hx
  · rintro h (v|v) hv x hx
    · exact (hv (hs v)).elim
    · exact h v hv x hx
lemma hasProd_component (x : Idele K) :
    HasProd (fun v => ψ.component v (x v)) (ψ x) :=
  (Idele.hasProd_single x).map ψ ψ.continuous
lemma component_finsupp (x : Idele K) :
    Function.HasFiniteMulSupport (fun v => ψ.component v (x v)) := by
  change ∀ᶠ v in cofinite, ψ.component v (x v) = 1
  filter_upwards [Idele.eventually_single_le ψ.isOpen_ker, Idele.eventually_mem x]
    with v h hx using h hx
lemma finprod_component (x : Idele K) :
    ∏ᶠ v, ψ.component v (x v) = ψ x := by
  simpa only [tprod_eq_finprod (ψ.component_finsupp x)] using (ψ.hasProd_component x).tprod_eq
variable {ψ η : Hecke K}
lemma ext_uniformizer
    (h : ∀ᶠ v : FinPlace K in cofinite,
      ∃ x, v.ord x = 1 ∧ ψ.component (.fin v) x = η.component (.fin v) x) : ψ = η := by
  rw [← div_eq_one]
  suffices he : (ψ / η).ker = ⊤ from
    ext (fun _ => (ψ / η).mem_ker.mp <| he ▸ Subgroup.mem_top _)
  refine Idele.eq_top_of_uniformizers (ψ / η).isOpen_ker (ψ / η).le_ker_diag ?_
  filter_upwards [h] with v ⟨x,hx,h⟩
  refine ⟨x,hx, ?_⟩
  change (ψ/η).component _ x = 1
  simp [h]
lemma ext_euler (h : ∀ᶠ v in cofinite, ψ.euler v = η.euler v) : ψ = η := by
  apply ext_uniformizer
  filter_upwards [h, ψ.eventually_unramified, η.eventually_unramified] with v h hψ hη
  exact ⟨_, v.ord_uniformizer, (hψ.euler_eq.symm.trans h).trans hη.euler_eq⟩
end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.HeckeFinite ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
open Place NumberField
variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)
lemma finiteIndex_ker : ψ.ker.FiniteIndex :=
  Idele.finiteIndex ψ.isOpen_ker ψ.le_ker_diag
lemma orderOf_eq : orderOf ψ = ψ.ker.index :=
  (orderOf_toChar ψ).symm.trans (ψ.toChar.orderOf_eq ψ.finiteIndex_ker)
lemma orderOf_pos : 0 < orderOf ψ := by
  rw [orderOf_eq]
  exact Nat.pos_of_ne_zero ψ.finiteIndex_ker.index_ne_zero
lemma apply_pow_orderOf (x : Idele K) : ψ x ^ orderOf ψ = 1 := by
  rw [← pow_apply, pow_orderOf_eq_one, one_apply]
lemma norm_map_apply {k : Type*} [NormedField k] (i : qbar →+* k) (x : Idele K) :
    ‖i (ψ x)‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one ψ.orderOf_pos.ne' |>.mp
  rw [← norm_pow, ← map_pow, apply_pow_orderOf, map_one, norm_one, one_pow]
lemma norm_apply (x : Idele K) : ‖ψ x‖ = 1 :=
  ψ.norm_map_apply (RingHom.id _) x
@[simp] lemma norm_coe_apply (x : Idele K) : ‖(ψ x : ℂ)‖ = 1 :=
  ψ.norm_apply x
lemma norm_component (v : Place K) (x) : ‖ψ.component v x‖ = 1 :=
  ψ.norm_apply _
@[simp] lemma norm_coe_component (v : Place K) (x) : ‖(ψ.component v x : ℂ)‖ = 1 :=
  ψ.norm_component v x
lemma norm_euler_le (v : FinPlace K) : ‖ψ.euler v‖ ≤ 1 := by
  by_cases h : ψ.Unramified v <;> simp [euler, h]
open Infinity
lemma component_inf (v : InfinitePlace K) (x) :
    ψ.component (.inf v) x = if sign v x = 1 then 1 else ψ.parity v := by
  have h := sign_ker_le v (ψ.component (.inf v)).isOpen_ker
  rcases Int.units_eq_one_or (sign v x) with h' | h'
  · rw [if_pos h']; exact h h'
  have hr : v.IsReal := by
    by_contra hn
    have := sign_complex (InfinitePlace.not_isReal_iff_isComplex.mp hn) x
    simp [h'] at this
  rw [if_neg (by simp [h']), parity,
    ← div_eq_one_iff_eq ((ψ.component (.inf v)).ne_zero _), ← map_div]
  apply h
  rw [MonoidHom.mem_ker, map_div, sign_neg_one hr, h', div_self']
lemma parity_complex {v : InfinitePlace K} (h : v.IsComplex) : ψ.parity v = 1 := by
  rw [parity, component_inf, if_pos (sign_complex h _)]
end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Action ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Filter IsLocalRing
open scoped Topology
variable (p : ℕ) [Fact p.Prime]
public abbrev GQp := Gal(Qpbar p/ℚ_[p])
section Spectral
variable {K L M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [NormedField M] [NormedAlgebra K M]
theorem norm_eq_spectralNorm {x : L} (hx : IsAlgebraic K x) :
    ‖x‖ = spectralNorm K L x := by
  let E := IntermediateField.adjoin K {x}
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  exact (NormedAlgebra.norm_eq_spectralNorm K y).trans (spectralNorm.eq_of_tower y)
theorem norm_algHom_of_isAlgebraic (f : L →ₐ[K] M) {x : L} (hx : IsAlgebraic K x) :
    ‖f x‖ = ‖x‖ := by
  rw [norm_eq_spectralNorm hx, norm_eq_spectralNorm (hx.algHom f)]
  rw [spectralNorm, spectralNorm, minpoly.algHom_eq f f.injective]
theorem isometry_algHom [Algebra.IsAlgebraic K L] (f : L →ₐ[K] M) : Isometry f :=
  AddMonoidHomClass.isometry_of_norm f fun x =>
    norm_algHom_of_isAlgebraic f (Algebra.IsAlgebraic.isAlgebraic x)
scoped instance [Algebra.IsAlgebraic K L] : IsIsometricSMul Gal(L/K) L :=
  ⟨fun g => isometry_algHom g.toAlgHom⟩
end Spectral
section Completion
open UniformSpace Completion
theorem continuousSMul_of_denseRange {G X I : Type*} [TopologicalSpace G]
    [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    {f : I → X} (hd : DenseRange f)
    (hc : ∀ i, Continuous (fun g : G => g • f i)) :
    ContinuousSMul G X := by
  refine ⟨continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := hd.exists_dist_lt x.2 (show 0 < ε / 3 by positivity)
  filter_upwards [
    Metric.tendsto_nhds.mp (((hc i).comp continuous_fst).tendsto x) (ε / 3) (by positivity),
    (continuous_snd.tendsto x).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi))]
    with y hy hy'
  apply (dist_triangle4 _ (y.1 • f i) (x.1 • f i) _).trans_lt
  rw [(isometry_smul X y.1).dist_eq, (isometry_smul X x.1).dist_eq, dist_comm (f i)]
  exact (add_lt_add (add_lt_add hy' hy) hi).trans_le (by linarith)
variable (G X : Type*)
scoped instance [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X] :
    IsIsometricSMul G (Completion X) :=
  ⟨fun g => (isometry_smul X g).completion_map⟩
scoped instance [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    [TopologicalSpace G] [ContinuousSMul G X] : ContinuousSMul G (Completion X) := by
  refine continuousSMul_of_denseRange denseRange_coe fun x => ?_
  let : UniformContinuousConstSMul G X :=
    ⟨fun g => (isometry_smul X g).uniformContinuous⟩
  simp_rw [← coe_smul]
  exact (continuous_coe X).comp (continuous_id'.smul continuous_const)
scoped instance [Monoid G] [NormedRing X] [MulSemiringAction G X]
    [UniformContinuousConstSMul G X] :
    MulSemiringAction G (Completion X) where
  smul_one g := by rw [← coe_one, ← coe_smul, smul_one]
  smul_mul g x y := by
    refine induction_on₂ x y ?_ (fun x y => ?_)
    · exact isClosed_eq ((continuous_fst.mul continuous_snd).const_smul g)
        ((continuous_fst.const_smul g).mul (continuous_snd.const_smul g))
    rw [← coe_mul, ← coe_smul, smul_mul', coe_mul, coe_smul, coe_smul]
end Completion
section
variable (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]
scoped instance : UniformContinuousConstSMul Gal(L/K) L :=
  ⟨fun g => (isometry_smul L g).uniformContinuous⟩
scoped instance : ContinuousSMul Gal(L/K) L :=
  continuousSMul_of_denseRange (f := id) (denseRange_id) fun x =>
    continuous_iff_continuousAt.mpr fun g =>
      tendsto_const_nhds.congr'
        (EventuallyEq.symm (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) g))
theorem norm_gal_apply (g : Gal(L/K)) (x : L) : ‖g x‖ = ‖x‖ :=
  (isometry_smul L g).norm_map_of_map_zero (smul_zero g) x
end
variable {p}
@[simp]
theorem norm_gqp_apply (g : GQp p) (x : Qpbar p) : ‖g x‖ = ‖x‖ :=
  norm_gal_apply _ _ g x
theorem norm_smul_cp (g : GQp p) (x : ℂ_[p]) : ‖g • x‖ = ‖x‖ :=
  (isometry_smul ℂ_[p] g).norm_map_of_map_zero (smul_zero g) x
@[simp]
theorem coe_gqp_apply (g : GQp p) (x : Qpbar p) :
    (g x : ℂ_[p]) = g • (x : ℂ_[p]) :=
  UniformSpace.Completion.coe_smul g x
@[simp]
theorem algebraMap_gqp_apply (g : GQp p) (x : Qpbar p) :
    algebraMap (Qpbar p) ℂ_[p] (g x) = g • algebraMap (Qpbar p) ℂ_[p] x :=
  coe_gqp_apply ..
scoped instance {G X : Type*} [Group G] [PseudoEMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    (H : Subgroup G) : IsIsometricSMul H X :=
  ⟨fun g => isometry_smul X (g : G)⟩
section Integers
variable {G K : Type*} [Group G] [NormedField K] [IsUltrametricDist K]
  [MulSemiringAction G K] [IsIsometricSMul G K]
scoped instance : MulSemiringAction G (integers K) where
  smul g x := ⟨g • x.1,
    ((isometry_smul K g).norm_map_of_map_zero (smul_zero g) x.val).le.trans (norm_coe_le_one x)⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g x.val y.val)
theorem coe_action (g : G) (x : integers K) :
    (↑(g • x) : K) = g • (x : K) := rfl
scoped instance : IsIsometricSMul G (integers K) :=
  ⟨fun g x y => isometry_smul K g x.val y.val⟩
scoped instance [TopologicalSpace G] [ContinuousSMul G K] : ContinuousSMul G (integers K) :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := integers K) continuous_id (fun {_ _} => rfl)
scoped instance {R : Type*} [NormedField R] [IsUltrametricDist R] [NormedAlgebra R K]
    [SMulCommClass G R K] : SMulCommClass G (integers R) (integers K) :=
  ⟨fun g r x => Subtype.ext (smul_comm g r.val x.val)⟩
scoped instance [NormedAlgebra ℚ_[p] K] [SMulCommClass G ℚ_[p] K] :
    SMulCommClass G ℤ_[p] (integers K) :=
  ⟨fun g r x => Subtype.ext (smul_comm g (r : ℚ_[p]) x.val)⟩
theorem eventually_smul_res [TopologicalSpace G] [ContinuousSMul G K] (g : G) (x : res K) :
    ∀ᶠ h in 𝓝 g, h • x = g • x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  filter_upwards [
    Metric.tendsto_nhds.mp ((continuous_id.smul (continuous_const (y := x))).tendsto g) 1
      zero_lt_one]
    with h hh
  rw [← ResidueField.residue_smul, ← ResidueField.residue_smul, residue_eq_iff_norm,
    ← dist_eq_norm]
  exact hh
end Integers
variable (p) in
public def inertia : Subgroup (GQp p) :=
  (MulAction.toPermHom (GQp p) (res (Qpbar p))).ker
theorem mem_inertia {g : GQp p} :
    g ∈ inertia p ↔ ∀ x : res (Qpbar p), g • x = x := by
  rw [inertia, MonoidHom.mem_ker, Equiv.ext_iff]
  rfl
public instance : (inertia p).Normal := by unfold inertia; infer_instance
public def IsGeoFrob (g : GQp p) (q : ℕ) : Prop :=
  ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x ^ q - x‖ < 1
variable {g h : GQp p} {q r : ℕ}
theorem isGeoFrob_iff_res :
    IsGeoFrob g q ↔ ∀ x : res (Qpbar p), (g • x) ^ q = x := by
  rw [residue_surjective.forall]
  simp_rw [← ResidueField.residue_smul, ← map_pow, residue_eq_iff_norm]
  exact ⟨fun h x => h x x.prop, fun h x hx => h ⟨x, hx⟩⟩
@[simp]
theorem isGeoFrob_one : IsGeoFrob g 1 ↔ g ∈ inertia p := by
  simp [isGeoFrob_iff_res, mem_inertia]
theorem mem_inertia_iff_norm :
    g ∈ inertia p ↔ ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := by
  rw [← isGeoFrob_one, IsGeoFrob]
  simp
theorem isClosed_setOf_isGeoFrob (p : ℕ) [Fact p.Prime] (q : ℕ) :
    IsClosed {g : GQp p | IsGeoFrob g q} := by
  refine isClosed_iff_frequently.mpr fun g hg => isGeoFrob_iff_res.mpr fun x => ?_
  obtain ⟨h, hh, he⟩ := (hg.and_eventually (eventually_smul_res g x)).exists
  rw [← he]
  exact isGeoFrob_iff_res.mp hh x
variable (p) in
theorem isClosed_inertia : IsClosed (inertia p : Set (GQp p)) := by
  simpa using isClosed_setOf_isGeoFrob p 1
namespace IsGeoFrob
theorem res_eq (hg : IsGeoFrob g q) (x : res (Qpbar p)) :
    (g • x) ^ q = x := isGeoFrob_iff_res.mp hg x
theorem inv_res (hg : IsGeoFrob g q) (x : res (Qpbar p)) :
    g⁻¹ • x = x ^ q := by simpa using (hg.res_eq (g⁻¹ • x)).symm
theorem mul (hg : IsGeoFrob g q) (hh : IsGeoFrob h r) :
    IsGeoFrob (g * h) (q * r) :=
  isGeoFrob_iff_res.mpr fun x => by rw [mul_smul, pow_mul, hg.res_eq, hh.res_eq]
theorem pow (hg : IsGeoFrob g q) (n : ℕ) :
    IsGeoFrob (g ^ n) (q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hg
theorem conj (hg : IsGeoFrob g q) (h : GQp p) :
    IsGeoFrob (h * g * h⁻¹) q :=
  isGeoFrob_iff_res.mpr fun x => by
    rw [mul_smul, mul_smul, ← smul_pow', hg.res_eq, smul_inv_smul]
theorem inv_mul_mem_inertia (hg : IsGeoFrob g q) (hh : IsGeoFrob h q) :
    g⁻¹ * h ∈ inertia p :=
  mem_inertia.mpr fun x => by rw [mul_smul, hg.inv_res, hh.res_eq]
theorem mul_inertia (hg : IsGeoFrob g q) (hh : h ∈ inertia p) :
    IsGeoFrob (g * h) q := by simpa using hg.mul (isGeoFrob_one.mpr hh)
end IsGeoFrob
section Completed
variable (F : IntermediateField ℚ_[p] (Qpbar p))
public def completed : IntermediateField ℚ_[p] ℂ_[p] :=
  let S := (IsScalarTower.toAlgHom ℚ_[p] F ℂ_[p]).fieldRange
  let T := S.toSubfield.topologicalClosure
  { T with
    algebraMap_mem' := fun x => S.toSubfield.le_topologicalClosure (S.algebraMap_mem x)
    inv_mem' := fun _ hx => T.inv_mem hx }
theorem coe_completed :
    (completed F : Set ℂ_[p]) = closure (Set.range (algebraMap F ℂ_[p])) := rfl
theorem algebraMap_mem_completed (x : F) : algebraMap F ℂ_[p] x ∈ completed F :=
  subset_closure (Set.mem_range_self x)
theorem isClosed_completed : IsClosed (completed F : Set ℂ_[p]) := by
  rw [coe_completed]
  exact isClosed_closure
public instance : CompleteSpace (completed F) :=
  letI := isClosed_completed F
  IsClosed.completeSpace_coe
scoped instance : NormedAlgebra F (completed F) where
  algebraMap := (algebraMap F ℂ_[p]).codRestrict (completed F) (algebraMap_mem_completed F)
  smul x y := ⟨x • y.1, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_completed F x) y.prop⟩
  smul_def' x y := Subtype.ext (Algebra.smul_def x y.1)
  commutes' _ _ := mul_comm ..
  norm_smul_le x y := norm_smul_le x y.1
scoped instance : IsScalarTower F (completed F) ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
@[simp]
theorem coe_algebraMap_completed (x : F) :
    (algebraMap F (completed F) x : ℂ_[p]) = algebraMap F ℂ_[p] x := rfl
theorem denseRange_completed : DenseRange (algebraMap F (completed F)) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  exact x.prop
end Completed
section Action
variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
  [MulSemiringAction (GQp p) L] (F : IntermediateField ℚ_[p] L)
  [IsInvariantSubfield (GQp p) F.toSubfield]
scoped instance : MulSemiringAction (GQp p) F :=
  IsInvariantSubfield.toMulSemiringAction (GQp p) F.toSubfield
theorem coe_smul_gqp (g : GQp p) (x : F) : (↑(g • x) : L) = g • (x : L) := rfl
scoped instance [IsIsometricSMul (GQp p) L] : IsIsometricSMul (GQp p) F :=
  ⟨fun g x y => isometry_smul L g x.1 y.1⟩
scoped instance [ContinuousSMul (GQp p) L] : ContinuousSMul (GQp p) F :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := F) continuous_id (fun {_ _} => rfl)
scoped instance [SMulCommClass (GQp p) ℚ_[p] L] : SMulCommClass (GQp p) ℚ_[p] F :=
  ⟨fun g r x => Subtype.ext (smul_comm g r x.1)⟩
scoped instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    [SMulCommClass (GQp p) ℤ_[p] L] : SMulCommClass (GQp p) ℤ_[p] F :=
  ⟨fun g r x => Subtype.ext (smul_comm g r x.1)⟩
end Action
section
variable (F : IntermediateField ℚ_[p] (Qpbar p))
scoped instance [Normal ℚ_[p] F] : IsInvariantSubfield (GQp p) F.toSubfield where
  smul_mem g x hx := by
    change g (algebraMap F (Qpbar p) ⟨x, hx⟩) ∈ F
    rw [← AlgEquiv.restrictNormal_commutes]
    exact Subtype.property _
variable [IsInvariantSubfield (GQp p) F.toSubfield]
theorem algebraMap_cp_smul (x : F) (g : GQp p) :
    algebraMap F ℂ_[p] (g • x) = g • algebraMap F ℂ_[p] x :=
  algebraMap_gqp_apply g x
scoped instance : IsInvariantSubfield (GQp p) (completed F).toSubfield where
  smul_mem g := by
    have h : Set.MapsTo (g • ·) (Set.range (algebraMap F ℂ_[p])) (Set.range (algebraMap F ℂ_[p])) :=
      by rintro _ ⟨x, rfl⟩; exact ⟨g • x, algebraMap_cp_smul F x g⟩
    exact h.closure (continuous_const_smul g)
theorem algebraMap_completed_smul (x : F) (g : GQp p) :
    algebraMap F (completed F) (g • x) = g • algebraMap F (completed F) x :=
  Subtype.ext (algebraMap_cp_smul F x g)
end
open IntermediateField
variable (p)
public def unram : IntermediateField ℚ_[p] (Qpbar p) :=
  fixedField (inertia p)
theorem mem_unram {x : Qpbar p} :
    x ∈ unram p ↔ ∀ g ∈ inertia p, g x = x :=
  mem_fixedField_iff ..
@[simp]
theorem fixingSubgroup_unram : (unram p).fixingSubgroup = inertia p :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_inertia p⟩
public instance : IsGalois ℚ_[p] (unram p) :=
  (InfiniteGalois.normal_iff_isGalois _).mp (by rw [fixingSubgroup_unram]; infer_instance)
public abbrev completedUnram := completed (unram p)
theorem cyclotomicCharacter_eq {K L : Type*} [Field K] [Field L]
    [∀ i, HasEnoughRootsOfUnity K (p ^ i)]
    [∀ i, HasEnoughRootsOfUnity L (p ^ i)]
    (ι : K →+* L) (g : K ≃+* K) (h : L ≃+* L) (H : ∀ x, ι (g x) = h (ι x)) :
    cyclotomicCharacter K p g = cyclotomicCharacter L p h := by
  refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ZMod.val_injective _ ?_)
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (p ^ n)
  have hy := hx.map_of_injective ι.injective
  apply hy.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← cyclotomicCharacter.spec _ _ _ hy.pow_eq_one, ← map_pow,
    ← cyclotomicCharacter.spec _ _ _ hx.pow_eq_one, H]
public def cyc : GQp p →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (Qpbar p) p).comp (MulSemiringAction.toRingAut _ _)
theorem continuous_cyc : Continuous (cyc p) :=
  cyclotomicCharacter.continuous ..
variable {p} in
theorem cyc_spec (g : GQp p) {n : ℕ} {x : Qpbar p} (hx : x ^ p ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cyc p g).val).val :=
  cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ g) _ hx
variable {p} in
theorem cyc_cp (g : GQp p) :
    cyc p g = cyclotomicCharacter ℂ_[p] p (MulSemiringAction.toRingAut _ _ g) :=
  cyclotomicCharacter_eq p (algebraMap (Qpbar p) ℂ_[p]) (MulSemiringAction.toRingAut _ _ g)
    _ (algebraMap_gqp_apply g)
variable {p} in
theorem cyc_spec_cp (g : GQp p) {n : ℕ} {x : ℂ_[p]} (hx : x ^ p ^ n = 1) :
    g • x = x ^ (PadicInt.toZModPow n (cyc p g).val).val := by
  rw [cyc_cp]
  exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ g) _ hx
end OAI.NumberTheory.Transcendence.Arith.Local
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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.CpEmb ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [Field K]
lemma exists_qpbar_comp [CharZero K] [Algebra.IsAlgebraic ℚ K] (i : K →+* ℂ_[p]) :
    ∃ j : K →+* Qpbar p, (algebraMap (Qpbar p) ℂ_[p]).comp j = i := by
  obtain ⟨j,hj⟩ := (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits ℂ_[p] (Qpbar p)
    (fun _ => IsAlgClosed.splits _)).surjective i.toRatAlgHom
  exact ⟨j.toRingHom, RingHom.ext fun x => DFunLike.congr_fun hj x⟩
variable [NumberField K]
lemma ofHom_cp_comp (j : K →+* Qpbar p) :
    PPlace.ofHom p ((algebraMap (Qpbar p) ℂ_[p]).comp j) = PPlace.ofHom p j :=
  PPlace.ofHom_postcomp j (IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p])
lemma ofHom_cp_eq_iff (i i' : K →+* ℂ_[p]) :
    PPlace.ofHom p i = PPlace.ofHom p i' ↔ ∃ g : GQp p, ∀ x, g • i x = i' x := by
  obtain ⟨j,rfl⟩ := exists_qpbar_comp i
  obtain ⟨j',rfl⟩ := exists_qpbar_comp i'
  simp only [ofHom_cp_comp, PPlace.ofHom_eq_iff_exists_aut, RingHom.comp_apply,
    ← algebraMap_gqp_apply, (algebraMap (Qpbar p) ℂ_[p]).injective.eq_iff]
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime]
section
variable (ι : qbar →+* Qpbar p)
public def resQ : GQp p →* GQ :=
  letI := ι.toAlgebra
  (AlgEquiv.restrictNormalHom qbar).comp (AlgEquiv.restrictScalarsHom ℚ)
@[simp]
theorem resQ_apply (g : GQp p) (x : qbar) : ι (resQ ι g x) = g (ι x) :=
  letI := ι.toAlgebra
  AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) qbar x
theorem comp_resQ (g : GQp p) :
    ι.comp (resQ ι g).toRingHom = g.toRingHom.comp ι :=
  RingHom.ext (resQ_apply ι g)
theorem continuous_resQ : Continuous (resQ ι) := by
  refine continuous_krull_iff.mpr fun x _ g => ?_
  filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (ι x)) g] with h hh
  apply ι.injective
  rwa [resQ_apply, resQ_apply]
theorem resQ_pre (σ : GQ) (g : GQp p) :
    resQ (ι.comp σ.toRingHom) g = σ⁻¹ * resQ ι g * σ := by
  apply AlgEquiv.ext
  intro x
  apply (ι.comp σ.toRingHom).injective
  rw [resQ_apply]
  change g (ι (σ x)) = ι (σ (σ.symm (resQ ι g (σ x))))
  rw [σ.apply_symm_apply, resQ_apply]
theorem resQ_post (g h : GQp p) :
    resQ (g.toRingHom.comp ι) h = resQ ι (g⁻¹ * h * g) := by
  rw [← comp_resQ, resQ_pre, map_mul, map_mul, map_inv]
theorem exists_gq_comp (ι' : qbar →+* Qpbar p) :
    ∃ σ : GQ, ι.comp σ.toRingHom = ι' :=
  letI := ι.toAlgebra
  ⟨ι'.toRatAlgHom.restrictNormal' qbar,
    RingHom.ext (ι'.toRatAlgHom.restrictNormal_commutes qbar)⟩
scoped instance : Nonempty (qbar →+* Qpbar p) :=
  ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩
variable (p)
public def cycQ : GQ →* ℤ_[p]ˣ :=
  (cyclotomicCharacter qbar p).comp (MulSemiringAction.toRingAut _ _)
theorem continuous_cycQ : Continuous (cycQ p) :=
  cyclotomicCharacter.continuous ..
theorem cycQ_spec (g : GQ) {n : ℕ} {x : qbar} (hx : x ^ p ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cycQ p g).val).val :=
  cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ g) _ hx
variable {p}
@[simp]
theorem cycQ_resQ (g : GQp p) : cycQ p (resQ ι g) = cyc p g :=
  cyclotomicCharacter_eq p ι (MulSemiringAction.toRingAut _ _ (resQ ι g))
    (MulSemiringAction.toRingAut _ _ g) (resQ_apply ι g)
end
variable (K L : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)
public def localField : IntermediateField ℚ_[p] (Qpbar p) :=
  adjoin ℚ_[p] (ι '' qPart K)
public def localGal : Subgroup (GQp p) :=
  (GK K).comap (resQ ι)
public def localInertia : Subgroup (GQp p) :=
  inertia p ⊓ localGal K ι
theorem mem_localGal {g : GQp p} :
    g ∈ localGal K ι ↔ resQ ι g ∈ GK K := Iff.rfl
@[simp]
theorem mem_localInertia {g : GQp p} :
    g ∈ localInertia K ι ↔ g ∈ inertia p ∧ g ∈ localGal K ι := Iff.rfl
public def resK : localGal K ι →* GK K :=
  ((resQ ι).comp (localGal K ι).subtype).codRestrict (GK K) fun g => g.prop
@[simp]
theorem coe_resK (g : localGal K ι) : (resK K ι g : GQ) = resQ ι g := rfl
theorem continuous_resK : Continuous (resK K ι) :=
  ((continuous_resQ ι).comp continuous_subtype_val).subtype_mk _
theorem isClosed_localGal : IsClosed (localGal K ι : Set (GQp p)) :=
  (isClosed_GK K).preimage (continuous_resQ ι)
public instance : CompactSpace (localGal K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_localGal K ι).isCompact
theorem isClosed_localInertia : IsClosed (localInertia K ι : Set (GQp p)) :=
  (isClosed_inertia p).inter (isClosed_localGal K ι)
public instance : CompactSpace (localInertia K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_localInertia K ι).isCompact
theorem localGal_antitone : Antitone (localGal · ι) :=
  fun _ _ h _ hg => GK_antitone h hg
theorem localInertia_antitone : Antitone (localInertia · ι) :=
  fun _ _ h => inf_le_inf le_rfl (localGal_antitone ι h)
theorem emb_mem_localField (x : qbar) (hx : (x : ℂ) ∈ K) :
    ι x ∈ localField K ι :=
  subset_adjoin _ _ ⟨x, hx, rfl⟩
theorem localField_le {F : IntermediateField ℚ_[p] (Qpbar p)} :
    localField K ι ≤ F ↔ ∀ x : qbar, (x : ℂ) ∈ K → ι x ∈ F := by
  rw [localField, adjoin_le_iff, Set.image_subset_iff]
  rfl
theorem localField_monotone : Monotone (localField · ι) :=
  fun _ _ h => (localField_le _ _).mpr fun x hx => emb_mem_localField _ _ x (h hx)
@[simp]
theorem fixingSubgroup_localField : (localField K ι).fixingSubgroup = localGal K ι := by
  apply le_antisymm
  · intro g hg
    refine (mem_localGal K ι).mpr ((mem_GK K).mpr fun x hx => ι.injective ?_)
    rw [resQ_apply]
    exact ((localField K ι).mem_fixingSubgroup_iff _).mp hg _ (emb_mem_localField K ι x hx)
  · rw [← IntermediateField.le_iff_le, localField_le]
    refine fun x hx => (mem_fixedField_iff ..).mpr fun g hg => ?_
    rw [← resQ_apply, (mem_GK K).mp ((mem_localGal K ι).mp hg) x hx]
@[simp]
theorem fixedField_localGal : fixedField (localGal K ι) = localField K ι := by
  rw [← fixingSubgroup_localField, InfiniteGalois.fixedField_fixingSubgroup]
theorem mem_localField {x : Qpbar p} :
    x ∈ localField K ι ↔ ∀ g ∈ localGal K ι, g x = x := by
  rw [← fixedField_localGal, mem_fixedField_iff]
theorem localField_eq_bot :
    localField K ι = ⊥ ↔ localGal K ι = ⊤ := by
  constructor
  · intro h; rw [← fixingSubgroup_localField, h, fixingSubgroup_bot]
  · intro h
    rw [← fixedField_localGal, h, ← fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup]
@[simp]
theorem localGal_bot : localGal ⊥ ι = ⊤ := by simp [localGal]
@[simp]
theorem localField_bot : localField ⊥ ι = ⊥ := by simp [localField_eq_bot]
section Normal
variable [(GK K).Normal]
public instance : (localGal K ι).Normal := by unfold localGal; infer_instance
public instance : (localInertia K ι).Normal := by unfold localInertia; infer_instance
public instance : IsGalois ℚ_[p] (localField K ι) :=
  (InfiniteGalois.normal_iff_isGalois _).mp (by rw [fixingSubgroup_localField]; infer_instance)
end Normal
section Finite
variable [NumberField K]
theorem isOpen_localGal : IsOpen (localGal K ι : Set (GQp p)) :=
  (isOpen_GK K).preimage (continuous_resQ ι)
public instance : FiniteDimensional ℚ_[p] (localField K ι) :=
  (InfiniteGalois.isOpen_iff_finite _).mp (by
    rw [fixingSubgroup_localField]; exact isOpen_localGal K ι)
omit [NumberField K] in
theorem index_localGal :
    (localGal K ι).index = Module.finrank ℚ_[p] (localField K ι) := by
  rw [← fixingSubgroup_localField, finrank_eq_fixingSubgroup_index]
theorem finrank_localField_le :
    Module.finrank ℚ_[p] (localField K ι) ≤ Module.finrank ℚ K := by
  rw [← index_localGal, ← index_GK, localGal, Subgroup.index_comap,
    ← Subgroup.relIndex_top_right]
  exact Subgroup.relIndex_le_of_le_right le_top
    (by rw [Subgroup.relIndex_top_right]; exact Subgroup.FiniteIndex.index_ne_zero)
public instance : (localGal K ι).FiniteIndex :=
  ⟨by rw [index_localGal]; exact Module.finrank_pos.ne'⟩
public def emb (ι : qbar →+* Qpbar p) : K →+* Qpbar p :=
  ι.comp (inclQbar K).toRingHom
@[simp]
theorem emb_apply (x : K) : emb K ι x = ι (inclQbar K x) := rfl
public def toLocal (ι : qbar →+* Qpbar p) : K →+* localField K ι :=
  (emb K ι).codRestrict _ fun x => emb_mem_localField K ι _ x.prop
@[simp]
theorem coe_toLocal (x : K) :
    (toLocal K ι x : Qpbar p) = ι (inclQbar K x) := rfl
theorem localField_le_emb {F : IntermediateField ℚ_[p] (Qpbar p)} :
    localField K ι ≤ F ↔ ∀ x, emb K ι x ∈ F := by
  rw [localField_le]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩
theorem localField_adjoin : localField K ι = adjoin ℚ_[p] (Set.range (emb K ι)) :=
  eq_of_forall_ge_iff fun _ => by
    rw [localField_le_emb, adjoin_le_iff, Set.range_subset_iff]
    rfl
end Finite
theorem isClosed_localField : IsClosed (localField K ι : Set (Qpbar p)) := by
  have : (localField K ι : Set (Qpbar p)) = ⋂ g ∈ localGal K ι, {x | g x = x} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred, SetLike.mem_coe, mem_localField]
  rw [this]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const_smul g) continuous_id
theorem localField_eq_closure :
    (localField K ι : Set (Qpbar p)) = closure (ι '' qPart K) := by
  refine Set.Subset.antisymm ?_ (closure_minimal (subset_adjoin _ _) (isClosed_localField K ι))
  let S := (qPart K).toSubfield.map ι
  have ha (x : ℚ_[p]) : algebraMap ℚ_[p] (Qpbar p) x ∈ S.topologicalClosure := by
    refine (Padic.denseRange_ratCast p).induction_on x
      (S.isClosed_topologicalClosure.preimage (continuous_algebraMap ..)) fun r => ?_
    exact S.le_topologicalClosure ⟨algebraMap ℚ qbar r, (qPart K).algebraMap_mem r, by simp⟩
  let T : IntermediateField ℚ_[p] (Qpbar p) :=
    { S.topologicalClosure with
      algebraMap_mem' := ha
      inv_mem' := fun _ hx => S.topologicalClosure.inv_mem hx }
  change localField K ι ≤ T
  exact adjoin_le_iff.mpr S.le_topologicalClosure
section
variable [NumberField K]
theorem localField_eq_closure_emb :
    (localField K ι : Set (Qpbar p)) = closure (Set.range (emb K ι)) := by
  rw [localField_eq_closure]
  congr 1
  exact Set.ext fun _ =>
    ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩,
      by rintro ⟨x, rfl⟩; exact ⟨_, x.prop, rfl⟩⟩
theorem denseRange_toLocal : DenseRange (toLocal K ι) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  change (x : Qpbar p) ∈ closure (Set.range (emb K ι))
  rw [← localField_eq_closure_emb]
  exact x.prop
variable (p) in
theorem emb_surjective : Function.Surjective (emb K (p := p)) := by
  intro f
  let := (inclQbar K).toRingHom.toAlgebra
  let := f.toAlgebra
  have : Algebra.IsAlgebraic K qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let j : qbar →ₐ[K] Qpbar p := IsAlgClosed.lift
  refine ⟨j.toRingHom, ?_⟩
  apply RingHom.ext
  exact j.commutes
variable [NumberField L]
theorem localGal_sup : localGal (K ⊔ L) ι = localGal K ι ⊓ localGal L ι := by
  simp only [localGal, GK_sup, Subgroup.comap_inf]
theorem localField_sup : localField (K ⊔ L) ι = localField K ι ⊔ localField L ι := by
  rw [← fixedField_localGal, localGal_sup, ← fixingSubgroup_localField, ← fixingSubgroup_localField,
    ← fixingSubgroup_sup, InfiniteGalois.fixedField_fixingSubgroup]
end
public abbrev localResCard (F : IntermediateField ℚ_[p] (Qpbar p)) : ℕ :=
  Nat.card (res F)
public def resCard : ℕ :=
  localResCard (localField K ι)
public def resDeg : ℕ :=
  Nat.log p (resCard K ι)
section Finite
variable [NumberField K]
theorem resCard_eq_pow_finrank :
    resCard K ι = p ^ Module.finrank (res ℚ_[p]) (res (localField K ι)) := by
  rw [resCard, localResCard, Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]
theorem resDeg_eq_finrank :
    resDeg K ι = Module.finrank (res ℚ_[p]) (res (localField K ι)) := by
  rw [resDeg, resCard_eq_pow_finrank, Nat.log_pow (Fact.out : p.Prime).one_lt]
theorem resCard_eq_pow :
    resCard K ι = p ^ resDeg K ι := by rw [resDeg_eq_finrank, resCard_eq_pow_finrank]
theorem resDeg_pos : 0 < resDeg K ι := by
  rw [resDeg_eq_finrank]
  exact Module.finrank_pos
theorem one_lt_resCard : 1 < resCard K ι :=
  Finite.one_lt_card
theorem p_dvd_resCard : p ∣ resCard K ι := by
  rw [resCard_eq_pow]
  exact dvd_pow_self _ (resDeg_pos K ι).ne'
variable {K L} [NumberField L]
theorem resDeg_dvd (h : K ≤ L) : resDeg K ι ∣ resDeg L ι := by
  let := inclusionAlgebra (localField_monotone ι h)
  haveI : Module.Free (res (localField K ι)) (res (localField L ι)) := Module.Free.of_divisionRing _ _
  rw [resDeg_eq_finrank, resDeg_eq_finrank]
  exact ⟨_, (Module.finrank_mul_finrank _ (res (localField K ι)) _).symm⟩
theorem resCard_eq_pow_div (h : K ≤ L) :
    resCard L ι = resCard K ι ^ (resDeg L ι / resDeg K ι) := by
  rw [resCard_eq_pow, resCard_eq_pow, ← pow_mul,
    Nat.mul_div_cancel' (resDeg_dvd ι h)]
end Finite
theorem card_res_congr {F L : Type*} [NormedField F] [NormedField L]
    [IsUltrametricDist F] [IsUltrametricDist L]
    (e : F ≃+* L) (he : Isometry e) :
    Nat.card (res F) = Nat.card (res L) := by
  let f := mapRes e.toRingHom he
  refine Nat.card_congr (Equiv.ofBijective f ⟨f.injective, fun x => ?_⟩)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  have h : ‖e.symm x‖ ≤ 1 := by
    rw [← he.norm_map_of_map_zero (map_zero e), e.apply_symm_apply]
    exact x.prop
  exact ⟨IsLocalRing.residue _ ⟨e.symm x, h⟩,
    congrArg (IsLocalRing.residue _) (show mapInt e.toRingHom he _ = x from
      Subtype.ext (e.apply_symm_apply x))⟩
@[simp]
theorem resCard_bot : resCard ⊥ ι = p := by
  rw [resCard, localField_bot]
  let e := botEquiv ℚ_[p] (Qpbar p)
  exact (card_res_congr e.toRingEquiv (isometry_algHom e.toAlgHom)).trans (card_res_qp p)
@[simp]
theorem resDeg_bot : resDeg ⊥ ι = 1 := by
  rw [resDeg, resCard_bot]
  simpa only [pow_one] using Nat.log_pow (Fact.out : p.Prime).one_lt 1
public def IsGeoFrobAt (g : GQp p) : Prop :=
  g ∈ localGal K ι ∧ IsGeoFrob g (resCard K ι)
public def IsGeoFrobK (σ : GK K) : Prop :=
  ∃ g, IsGeoFrobAt K ι g ∧ resQ ι g = (σ : GQ)
theorem isGeoFrobK_iff {σ : GK K} :
    IsGeoFrobK K ι σ ↔
      ∃ g : localGal K ι, IsGeoFrob (g : GQp p) (resCard K ι) ∧ resK K ι g = σ := by
  constructor
  · rintro ⟨g, ⟨hm, hg⟩, he⟩
    exact ⟨⟨g, hm⟩, hg, Subtype.ext he⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, ⟨g.prop, hg⟩, rfl⟩
@[simp]
theorem isGeoFrobAt_bot {g : GQp p} :
    IsGeoFrobAt ⊥ ι g ↔ IsGeoFrob g p := by simp [IsGeoFrobAt]
theorem isClosed_isGeoFrobAt : IsClosed {g | IsGeoFrobAt K ι g} :=
  (isClosed_localGal K ι).inter (isClosed_setOf_isGeoFrob ..)
theorem isClosed_isGeoFrobK : IsClosed {σ | IsGeoFrobK K ι σ} :=
  ((isClosed_isGeoFrobAt K ι).isCompact.image (continuous_resQ ι)).isClosed.preimage
    continuous_subtype_val
public def SamePlace (ι' : qbar →+* Qpbar p) : Prop :=
  ∀ x : qbar, (x : ℂ) ∈ K → ‖ι x‖ = ‖ι' x‖
theorem SamePlace.refl : SamePlace K ι ι := fun _ _ => rfl
theorem samePlace_iff [NumberField K] (ι' : qbar →+* Qpbar p) :
    SamePlace K ι ι' ↔ ∀ x, ‖emb K ι x‖ = ‖emb K ι' x‖ :=
  ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩
variable {K L ι} {ι' ι'' : qbar →+* Qpbar p}
theorem SamePlace.symm (h : SamePlace K ι ι') :
    SamePlace K ι' ι := fun x hx => (h x hx).symm
theorem SamePlace.trans (h : SamePlace K ι ι') (h' : SamePlace K ι' ι'') :
    SamePlace K ι ι'' := fun x hx => (h x hx).trans (h' x hx)
public instance : Trans (SamePlace K (p := p)) (SamePlace K) (SamePlace K) :=
  ⟨SamePlace.trans⟩
theorem SamePlace.of_le (h : SamePlace K ι ι') (hle : L ≤ K) :
    SamePlace L ι ι' := fun x hx => h x (hle hx)
scoped instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
public class FrobeniusDensity : Prop where
  dense (K : IntermediateField ℚ ℂ) [NumberField K]
    (P : Nat.Primes → Prop) (h : ∀ᶠ p in cofinite, P p) :
    Dense {σ : GK K | ∃ p, P p ∧ ∃ (ι : qbar →+* Qpbar p),
      localField K ι = ⊥ ∧ IsGeoFrobK K ι σ}
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Place ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField
variable (K L : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime]
section
variable [NumberField K] (ι ι' : qbar →+* Qpbar p)
public def pPlace : PPlace K p := PPlace.ofEmb (emb K ι)
public def finPlace : FinPlace K := (pPlace K ι).val
@[simp]
theorem val_pPlace : (pPlace K ι).val = finPlace K ι := rfl
@[simp]
theorem resPrime_finPlace : ((finPlace K ι).resPrime : ℕ) = p :=
  (pPlace K ι).prop
@[simp]
theorem abv_finPlace (x : K) : (finPlace K ι).abv x = ‖emb K ι x‖ :=
  PPlace.abv_ofHom p (emb K ι) x
variable (p) in
theorem pPlace_surjective : Function.Surjective (pPlace K (p := p)) := by
  intro v
  obtain ⟨ι, h⟩ := emb_surjective _ _ v.embedding
  exact ⟨ι, by rw [pPlace, h, v.ofEmb_embedding]⟩
theorem exists_finPlace (v : FinPlace K) :
    ∃ ι : qbar →+* Qpbar v.resPrime, finPlace K ι = v := by
  obtain ⟨ι, h⟩ := pPlace_surjective K v.resPrime ⟨v, rfl⟩
  exact ⟨ι, congrArg Subtype.val h⟩
theorem pPlace_eq_iff : pPlace K ι = pPlace K ι' ↔ SamePlace K ι ι' := by
  simp only [pPlace, PPlace.ofEmb, PPlace.ofHom_eq_iff, PPlace.abv_ofHom, samePlace_iff]
theorem finPlace_eq_iff : finPlace K ι = finPlace K ι' ↔ SamePlace K ι ι' := by
  rw [← pPlace_eq_iff, Subtype.ext_iff]
  rfl
variable {K L} in
theorem comap_pPlace [NumberField L] (h : K ≤ L) :
    (pPlace L ι).comap (inclusion h).toRingHom = pPlace K ι :=
  PPlace.comap_ofHom _ _
variable {K L} in
theorem comap_finPlace [NumberField L] (h : K ≤ L) :
    (finPlace L ι).comap (inclusion h).toRingHom = finPlace K ι :=
  congrArg Subtype.val (comap_pPlace ι h)
theorem ofHom_toLocal : PPlace.ofHom p (toLocal K ι) = pPlace K ι :=
  (PPlace.ofHom_eq_iff ..).mpr fun x => (abv_finPlace K ι x).symm
public def completionEquiv : (pPlace K ι).place.Completion ≃ₐ[ℚ_[p]] localField K ι :=
  let f := (pPlace K ι).extension _ (ofHom_toLocal K ι)
  AlgEquiv.ofBijective f ⟨f.injective, fun x =>
    (denseRange_toLocal K ι).induction_on x
      (isometry_algHom f).isClosedEmbedding.isClosed_range
      fun _ => ⟨_, PPlace.extension_apply ..⟩⟩
@[simp]
theorem completionEquiv_apply (x : K) :
    completionEquiv K ι (algebraMap K _ x) = toLocal K ι x :=
  PPlace.extension_apply ..
theorem isometry_completionEquiv : Isometry (completionEquiv K ι) :=
  isometry_algHom (completionEquiv K ι).toAlgHom
@[simp]
theorem norm_completionEquiv (x) : ‖completionEquiv K ι x‖ = ‖x‖ :=
  (isometry_completionEquiv K ι).norm_map_of_map_zero (map_zero _) x
theorem finrank_localField : Module.finrank ℚ_[p] (localField K ι) = (finPlace K ι).deg := by
  rw [← (completionEquiv K ι).toLinearEquiv.finrank_eq, PPlace.finrank, val_pPlace]
theorem resCard_eq_absNorm : resCard K ι = (finPlace K ι).asIdeal.absNorm :=
  (card_res_congr (completionEquiv K ι).toRingEquiv (isometry_completionEquiv K ι)).symm.trans
    (pPlace K ι).card_res
theorem resDeg_eq_f : resDeg K ι = (finPlace K ι).f := by
  rw [resDeg, resCard_eq_absNorm, FinPlace.absNorm_eq,
    resPrime_finPlace, Nat.log_pow (Fact.out : p.Prime).one_lt]
theorem finrank_localField_eq : Module.finrank ℚ_[p] (localField K ι) =
    (finPlace K ι).e * resDeg K ι := by
  rw [finrank_localField, resDeg_eq_f]
  rfl
theorem resDeg_le_finrank_localField :
    resDeg K ι ≤ Module.finrank ℚ_[p] (localField K ι) := by
  rw [finrank_localField_eq]
  exact Nat.le_mul_of_pos_left _ (finPlace K ι).e_pos
theorem resDeg_le_finrank : resDeg K ι ≤ Module.finrank ℚ K :=
  (resDeg_le_finrank_localField ..).trans (finrank_localField_le ..)
theorem localField_eq_bot_iff : localField K ι = ⊥ ↔ (finPlace K ι).deg = 1 := by
  rw [← finrank_localField, IntermediateField.finrank_eq_one_iff]
theorem samePlace_iff_orbit_emb :
    SamePlace K ι ι' ↔ ∃ g : GQp p, ∀ x, g (emb K ι x) = emb K ι' x :=
  (pPlace_eq_iff ..).symm.trans (PPlace.ofHom_eq_iff_exists_aut ..)
end
variable {K} {ι ι' : qbar →+* Qpbar p}
theorem SamePlace.exists_post_eq (h : SamePlace K ι ι') :
    ∃ g : GQp p, ∀ x : qbar, (x : ℂ) ∈ K → g (ι x) = ι' x := by
  suffices (Set.univ ∩ ⋂ x : qPart K, {g : GQp p | g (ι x) = ι' x}).Nonempty by
    obtain ⟨g, _, hg⟩ := this
    exact ⟨g, fun x hx => Set.mem_iInter.mp hg ⟨x, hx⟩⟩
  apply isCompact_univ.inter_iInter_nonempty
  · intro x; exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  · intro s
    let S := (fun x : qPart K => ((x : qbar) : ℂ)) '' (s : Set (qPart K))
    have hS : S.Finite := s.finite_toSet.image _
    let L := adjoin ℚ S
    have le : L ≤ K := adjoin_le_iff.mpr <| by rintro _ ⟨x, -, rfl⟩; exact x.prop
    have : Finite S := hS
    have : FiniteDimensional ℚ L := finiteDimensional_adjoin <| by
      rintro _ ⟨x, -, rfl⟩
      exact (mem_algebraicClosure_iff.mp (x : qbar).prop).isIntegral
    have : NumberField L := NumberField.of_module_finite ℚ _
    obtain ⟨g, hg⟩ := (samePlace_iff_orbit_emb L ..).mp (h.of_le le)
    exact ⟨g, trivial, Set.mem_iInter₂.mpr fun x hx =>
      hg ⟨_, subset_adjoin ℚ S ⟨x, hx, rfl⟩⟩⟩
theorem samePlace_pre (ι : qbar →+* Qpbar p) (σ : GK K) :
    SamePlace K ι (ι.comp (σ : GQ).toRingHom) := by
  intro x hx
  change ‖ι x‖ = ‖ι ((σ : GQ) x)‖
  rw [(mem_GK K).mp σ.prop x hx]
theorem samePlace_post (K) (ι : qbar →+* Qpbar p) (g : GQp p) :
    SamePlace K ι (g.toRingHom.comp ι) :=
  fun x _ => (norm_gqp_apply g (ι x)).symm
theorem samePlace_iff_orbit :
    SamePlace K ι ι' ↔ ∃ g : GQp p, ∃ σ : GK K,
      g.toRingHom.comp (ι.comp (σ : GQ).toRingHom) = ι' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_post_eq
    obtain ⟨σ, hσ⟩ := exists_gq_comp (g.toRingHom.comp ι) ι'
    refine ⟨g, ⟨σ, (mem_GK K).mpr fun x hx => ι.injective (g.injective ?_)⟩, hσ⟩
    exact (DFunLike.congr_fun hσ x).trans (hg x hx).symm
  · rintro ⟨g, σ, rfl⟩
    exact (samePlace_pre ι σ).trans (samePlace_post K _ g)
variable (K) (ι : qbar →+* Qpbar p)
theorem mem_range_resQ (σ : GQ) :
    σ ∈ (resQ ι).range ↔ ∀ x : qbar, ‖ι (σ x)‖ = ‖ι x‖ := by
  constructor
  · rintro ⟨g, rfl⟩ x
    rw [resQ_apply, norm_gqp_apply]
  · intro h
    have : SamePlace ⊤ ι (ι.comp σ.toRingHom) := fun x _ => (h x).symm
    obtain ⟨g, hg⟩ := this.exists_post_eq
    exact ⟨g, AlgEquiv.ext fun x => ι.injective ((resQ_apply ..).trans (hg x mem_top))⟩
theorem mem_range_resK (σ : GK K) :
    σ ∈ (resK K ι).range ↔ ∀ x : qbar, ‖ι ((σ : GQ) x)‖ = ‖ι x‖ := by
  rw [← mem_range_resQ]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, (mem_localGal K ι).mpr (hg.symm ▸ σ.prop)⟩, Subtype.ext hg⟩
theorem localField_pre (σ : GK K) :
    localField K (ι.comp (σ : GQ).toRingHom) = localField K ι := by
  apply eq_of_forall_ge_iff
  intro F
  simp only [localField_le]
  apply forall₂_congr
  intro x hx
  change ι ((σ : GQ) x) ∈ F ↔ _
  rw [(mem_GK K).mp σ.prop x hx]
theorem localField_post (g : GQp p) :
    localField K (g.toRingHom.comp ι) = (localField K ι).map g.toAlgHom := by
  refine eq_of_forall_ge_iff fun F => ?_
  rw [map_le_iff_le_comap, localField_le, localField_le]
  rfl
theorem localGal_pre (σ : GK K) :
    localGal K (ι.comp (σ : GQ).toRingHom) = localGal K ι := by
  rw [← fixingSubgroup_localField, localField_pre, fixingSubgroup_localField]
theorem localInertia_pre (σ : GK K) :
    localInertia K (ι.comp (σ : GQ).toRingHom) = localInertia K ι := by
  simp only [localInertia, localGal_pre]
theorem mem_localGal_post (g h : GQp p) :
    h ∈ localGal K (g.toRingHom.comp ι) ↔ g⁻¹ * h * g ∈ localGal K ι := by
  simp only [mem_localGal, resQ_post]
theorem mem_localInertia_post (g h : GQp p) :
    h ∈ localInertia K (g.toRingHom.comp ι) ↔ g⁻¹ * h * g ∈ localInertia K ι := by
  rw [mem_localInertia, mem_localInertia, mem_localGal_post]
  exact and_congr (Subgroup.mem_normalizer_iff''.mp (by rw [Subgroup.normalizer_eq_top]; trivial) h) Iff.rfl
theorem resCard_pre (σ : GK K) :
    resCard K (ι.comp (σ : GQ).toRingHom) = resCard K ι := by
  simp only [resCard, localField_pre]
theorem resCard_post (g : GQp p) : resCard K (g.toRingHom.comp ι) = resCard K ι := by
  simp only [resCard, localField_post]
  let e := (localField K ι).equivMap g.toAlgHom
  exact (card_res_congr e.toRingEquiv (isometry_algHom e.toAlgHom)).symm
theorem isGeoFrobAt_pre (σ : GK K) (g : GQp p) :
    IsGeoFrobAt K (ι.comp (σ : GQ).toRingHom) g ↔ IsGeoFrobAt K ι g := by
  simp only [IsGeoFrobAt, localGal_pre, resCard_pre]
theorem isGeoFrobAt_post (g h : GQp p) :
    IsGeoFrobAt K (g.toRingHom.comp ι) h ↔ IsGeoFrobAt K ι (g⁻¹ * h * g) := by
  simp only [IsGeoFrobAt, mem_localGal_post, resCard_post]
  refine and_congr Iff.rfl ⟨fun hh => ?_, fun hh => ?_⟩
  · simpa only [inv_inv] using hh.conj g⁻¹
  · simpa [← mul_assoc] using hh.conj g
theorem isGeoFrobK_pre (σ τ : GK K) :
    IsGeoFrobK K (ι.comp (σ : GQ).toRingHom) τ ↔
    IsGeoFrobK K ι (σ * τ * σ⁻¹) := by
  simp only [IsGeoFrobK, isGeoFrobAt_pre, resQ_pre]
  refine exists_congr fun g => and_congr Iff.rfl ?_
  rw [← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← mul_assoc]
  rfl
theorem isGeoFrobK_post (g : GQp p) (σ : GK K) :
    IsGeoFrobK K (g.toRingHom.comp ι) σ ↔ IsGeoFrobK K ι σ := by
  simp only [IsGeoFrobK, isGeoFrobAt_post, resQ_post]
  constructor
  · rintro ⟨h, hh⟩; exact ⟨_, hh⟩
  · rintro ⟨h, hh⟩; exact ⟨g * h * g⁻¹, by simpa [← mul_assoc]⟩
variable {K ι}
theorem SamePlace.resCard_eq (h : SamePlace K ι ι') : resCard K ι = resCard K ι' := by
  obtain ⟨_, _, rfl⟩ := samePlace_iff_orbit.mp h
  rw [resCard_post, resCard_pre]
theorem SamePlace.isGeoFrobK (h : SamePlace K ι ι') :
    ∃ σ : GK K, ∀ τ, IsGeoFrobK K ι' τ ↔ IsGeoFrobK K ι (σ * τ * σ⁻¹) := by
  obtain ⟨_, σ, rfl⟩ := samePlace_iff_orbit.mp h
  exact ⟨σ, fun τ => (isGeoFrobK_post ..).trans (isGeoFrobK_pre ..)⟩
theorem denseRange_qbar_cp (f : qbar →+* ℂ_[p]) : DenseRange f := by
  let S := f.fieldRange
  have ha (x : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] x ∈ S.topologicalClosure := by
    refine (Padic.denseRange_ratCast p).induction_on x
      (S.isClosed_topologicalClosure.preimage (continuous_algebraMap ..)) fun r => ?_
    rw [map_ratCast]
    exact S.le_topologicalClosure ⟨r, map_ratCast f r⟩
  let F : IntermediateField ℚ_[p] ℂ_[p] :=
    { S.topologicalClosure with
      algebraMap_mem' := ha
      inv_mem' := fun _ hx => S.topologicalClosure.inv_mem hx }
  have hc : IsClosed (F : Set ℂ_[p]) := S.isClosed_topologicalClosure
  let := (f.codRestrict F (fun x => S.le_topologicalClosure ⟨x, rfl⟩)).toAlgebra
  have : CompleteSpace F := hc.completeSpace_coe
  have : IsAlgClosed F := IsAlgClosed.of_denseRange (K := qbar) (L := F) <| by
    intro x
    rw [closure_subtype, ← Set.range_comp]
    exact x.prop
  intro x
  change x ∈ F
  refine UniformSpace.Completion.denseRange_coe.induction_on x hc fun y => ?_
  let g := IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p]
  change g y ∈ F
  have h : g y ∈ algebraicClosure F ℂ_[p] :=
    mem_algebraicClosure_iff.mpr
      (((Algebra.IsAlgebraic.isAlgebraic y).algHom g).tower_top _)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F ℂ_[p]), mem_bot] at h
  obtain ⟨z, hz⟩ := h
  exact hz ▸ z.prop
variable (K ι)
theorem denseRange_qbar : DenseRange ι := by
  intro x
  rw [UniformSpace.Completion.isDenseInducing_coe.isInducing.closure_eq_preimage_closure_image,
    ← Set.range_comp]
  exact denseRange_qbar_cp ((algebraMap (Qpbar p) ℂ_[p]).comp ι) _
theorem resQ_injective : Function.Injective (resQ ι) := by
  intro g h e
  refine AlgEquiv.ext fun x => (denseRange_qbar ι).induction_on x
    (isClosed_eq (continuous_const_smul g) (continuous_const_smul h)) ?_
  show ∀ x : qbar, g (ι x) = h (ι x)
  intro x; rw [← resQ_apply, ← resQ_apply, e]
theorem resK_injective : Function.Injective (resK K ι) :=
  fun _ _ h => Subtype.ext (resQ_injective ι (congrArg Subtype.val h))
theorem isClosedEmbedding_resQ : Topology.IsClosedEmbedding (resQ ι) :=
  (continuous_resQ ι).isClosedEmbedding (resQ_injective ι)
theorem isClosedEmbedding_resK : Topology.IsClosedEmbedding (resK K ι) :=
  (continuous_resK K ι).isClosedEmbedding (resK_injective K ι)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Spec ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter NumberField Local Place
variable {K : IntermediateField ℚ ℂ} [NumberField K]
public def Match (χ : GalChar K) (ψ : Hecke K) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : GK K), IsGeoFrobK K ι g⁻¹ →
    ∀ x, (finPlace K ι).ord x = 1 → χ g = ψ.component (fin (finPlace K ι)) x
public structure LocalInfo (χ : GalChar K) (ψ : Hecke K) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) : Prop where
  frobenius :
    χ '' {g | IsGeoFrobK K ι g⁻¹} =
    ψ.component (fin (finPlace K ι)) '' {x | (finPlace K ι).ord x = 1}
  ramification :
    (fun g : localGal K ι => χ (resK K ι g)) '' {g | (g : GQp p) ∈ inertia p} =
    ψ.component (fin (finPlace K ι)) '' ((fin (finPlace K ι)).subgroup : Set _)
  decomposition :
    Set.range (fun g : localGal K ι => χ (resK K ι g)) =
    Set.range (ψ.component (fin (finPlace K ι)))
public structure ReciprocityAt (K : IntermediateField ℚ ℂ) [NumberField K] : Prop where
  unique_left {χ χ' ψ} : Match (K := K) χ ψ → Match χ' ψ → χ = χ'
  unique_right {χ ψ ψ'} : Match (K := K) χ ψ → Match χ ψ' → ψ = ψ'
  exists_match (χ : GalChar K) : ∃ ψ, Match χ ψ
  fin_loc {χ ψ} : Match (K := K) χ ψ →
    ∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p), LocalInfo χ ψ ι
  arch_loc {χ ψ} : Match (K := K) χ ψ → ∀ g (h : archConj g ∈ GK K),
    ψ.parity (.mk (archEmb K g)) = χ ⟨_, h⟩
public class Reciprocity : Prop where
  atField (K : IntermediateField ℚ ℂ) [NumberField K] : ReciprocityAt K
public class Existence : Prop where
  exists_match {K : IntermediateField ℚ ℂ} [NumberField K] (ψ : Hecke K) : ∃ χ, Match χ ψ
public class Full : Prop extends Reciprocity, Existence
lemma Full.assemblyStep [Reciprocity] [Existence] : Full := {}
namespace Match
variable {χ χ' : GalChar K} {ψ ψ' : Hecke K}
lemma one : Match (K := K) 1 1 := by simp [Match]
lemma mul (h : Match χ ψ) (h' : Match χ' ψ') : Match (χ * χ') (ψ * ψ') := by
  filter_upwards [h, h'] with p h h' ι g hg x hx
  simp [h ι g hg x hx, h' ι g hg x hx]
lemma inv (h : Match χ ψ) : Match χ⁻¹ ψ⁻¹ := by
  filter_upwards [h] with p h ι g hg x hx
  simp [h ι g hg x hx]
lemma div (h : Match χ ψ) (h' : Match χ' ψ') : Match (χ / χ') (ψ / ψ') := by
  simpa only [div_eq_mul_inv] using h.mul h'.inv
lemma pow (h : Match χ ψ) (n : ℕ) : Match (χ ^ n) (ψ ^ n) := by
  filter_upwards [h] with p h ι g hg x hx
  simp [h ι g hg x hx]
lemma twist (h : Match χ ψ) (σ : GQ) : Match (χ.twist σ) (ψ.twist σ) := by
  filter_upwards [h] with p h ι g hg x hx
  simp [h ι g hg x hx]
variable [Reciprocity]
lemma unique_left (h : Match χ ψ) (h' : Match χ' ψ) : χ = χ' :=
  (Reciprocity.atField K).unique_left h h'
lemma unique_right (h : Match χ ψ) (h' : Match χ ψ') : ψ = ψ' :=
  (Reciprocity.atField K).unique_right h h'
lemma localInfo (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    LocalInfo χ ψ ι := (Reciprocity.atField K).fin_loc h ι
lemma parity (h : Match χ ψ) (g : GQ) (hg : archConj g ∈ GK K) :
    ψ.parity (.mk (archEmb K g)) = χ ⟨_, hg⟩ := (Reciprocity.atField K).arch_loc h ..
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
lemma unramified_iff (h : Match χ ψ) :
    ψ.Unramified (finPlace K ι) ↔
    ∀ g : localGal K ι, (g : GQp p) ∈ inertia p → χ (resK K ι g) = 1 := by
  have h' := (h.localInfo ι).ramification
  exact (Set.image_subset_iff (t := {1})).symm.trans
    ((h' ▸ Set.image_subset_iff))
lemma euler (h : Match χ ψ) (hu : ψ.Unramified (finPlace K ι)) {g : GK K}
    (hg : IsGeoFrobK K ι g⁻¹) : ψ.euler (finPlace K ι) = χ g := by
  obtain ⟨x,hx,he⟩ := ((h.localInfo ι).frobenius).le ⟨g,hg,rfl⟩
  simpa [hu.component_eq, show (finPlace K ι).ord x = 1 from hx] using he
end Match
public def GalChar.hecke (χ : GalChar K) : Hecke K :=
  open Classical in if h : ∃ ψ, Match χ ψ then h.choose else 1
public def Hecke.galois (ψ : Hecke K) : GalChar K :=
  open Classical in if h : ∃ χ, Match χ ψ then h.choose else 1
lemma GalChar.match_hecke [Reciprocity] (χ : GalChar K) : Match χ χ.hecke := by
  have h := (Reciprocity.atField K).exists_match χ
  rw [GalChar.hecke, dif_pos h]; exact h.choose_spec
lemma Hecke.match_galois [Existence] (ψ : Hecke K) : Match ψ.galois ψ := by
  have h := Existence.exists_match ψ
  rw [Hecke.galois, dif_pos h]; exact h.choose_spec
variable [Reciprocity] (χ : GalChar K) (ψ : Hecke K)
lemma match_iff : Match χ ψ ↔ χ.hecke = ψ :=
  ⟨fun h => χ.match_hecke.unique_right h, fun h => h ▸ χ.match_hecke⟩
lemma GalChar.injective_hecke : Function.Injective (hecke (K := K)) :=
  fun χ _ h => χ.match_hecke.unique_left ((match_iff _ _).mpr h.symm)
public def heckeHom : GalChar K →* Hecke K where
  toFun := GalChar.hecke
  map_one' := (match_iff _ _).mp Match.one
  map_mul' χ χ' := (match_iff _ _).mp (χ.match_hecke.mul χ'.match_hecke)
lemma Match.orderOf {χ : GalChar K} {ψ : Hecke K} (h : Match χ ψ) :
    orderOf ψ = orderOf χ := by
  rw [← (match_iff ..).mp h]
  exact orderOf_injective heckeHom GalChar.injective_hecke χ
@[simp] lemma heckeHom_apply : heckeHom χ = χ.hecke := rfl
lemma GalChar.hecke_one : (1 : GalChar K).hecke = 1 := map_one heckeHom
lemma GalChar.hecke_mul (χ' : GalChar K) :
    (χ * χ').hecke = χ.hecke * χ'.hecke := map_mul heckeHom ..
lemma GalChar.hecke_inv : (χ⁻¹).hecke = χ.hecke⁻¹ := map_inv heckeHom _
lemma GalChar.hecke_pow (n : ℕ) : (χ ^ n).hecke = χ.hecke ^ n := map_pow heckeHom ..
lemma GalChar.hecke_twist (σ : GQ) :
    GalChar.hecke (χ.twist σ) = χ.hecke.twist σ := (match_iff ..).mp (χ.match_hecke.twist σ)
variable [Existence]
lemma match_iff' : Match χ ψ ↔ ψ.galois = χ :=
  ⟨fun h => ψ.match_galois.unique_left h, fun h => h ▸ ψ.match_galois⟩
lemma GalChar.galois_hecke : χ.hecke.galois = χ := (match_iff' ..).mp χ.match_hecke
lemma Hecke.hecke_galois : ψ.galois.hecke = ψ := (match_iff ..).mp ψ.match_galois
public def heckeEquiv : GalChar K ≃* Hecke K where
  __ := heckeHom
  invFun := Hecke.galois
  left_inv x := GalChar.galois_hecke x
  right_inv x := Hecke.hecke_galois x
@[simp] lemma heckeEquiv_apply : heckeEquiv χ = χ.hecke := rfl
@[simp] lemma heckeEquiv_symm_apply : heckeEquiv.symm ψ = ψ.galois := rfl
end OAI.NumberTheory.Transcendence.Arith.CFT
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open NumberField Place
public class CycloAux : Prop where
  exists_cyclo (K : IntermediateField ℚ ℂ) [NumberField K] (m : ℕ) [NeZero m]
    (φ : (ZMod m)ˣ →* qbar) :
    ∃ ψ : Hecke K,
      (∀ v : FinPlace K, ¬ v.resPrime.val ∣ m → ∀ x, v.ord x = 1 →
        ∀ z : (ZMod m)ˣ, z.val = v.asIdeal.absNorm → ψ.component (fin v) x = φ z) ∧
      (∀ v : InfinitePlace K, v.IsReal → ψ.parity v = φ (-1))
end OAI.NumberTheory.Transcendence.Arith.CFT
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

namespace OAI.ERH
public def _m3 : Prop := ∀ g h : OAI.NumberTheory.Transcendence.GQ, OAI.NumberTheory.Transcendence.Arith.archConj (g * h) = h⁻¹ * OAI.NumberTheory.Transcendence.Arith.archConj g * h
end OAI.ERH

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1
def H1 : Prop := OAI.ERH._m3
def H2 : Prop := OAI.ERH._m1 → OAI.ERH._m2 → OAI.ERH._m3 → ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 => h2 hm1 hm2 h1

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1
