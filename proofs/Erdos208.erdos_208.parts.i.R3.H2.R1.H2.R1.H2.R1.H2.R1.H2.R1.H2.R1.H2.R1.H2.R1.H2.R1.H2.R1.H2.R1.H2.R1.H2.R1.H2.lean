import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0a7d702,
path lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms, license Apache-2.0) and Max Guillabert / CRX, max-otc/crx-erdos-208 (https://github.com/max-otc/crx-erdos-208, license Apache-2.0).
This closed atomic reduction tree partitions the 636-module (~4.49 MB stripped)
proof of `Erdos208.erdos_208.parts.i` into 14 reductions and 15 leaf proofs,
each <= 450 KB and <= 250 local definitions per reduction.
(All `set_option`, `attribute`, `notation`, `scl`/`diag_bound` tactics, and
disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

-- === MOD: OAI.NumberTheory.ABC.Polar.DualPairing ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open MvPolynomial
variable {K V σ : Type*} [Field K] [AddCommGroup V] [Module K V]
def PerfectOn (b : V →ₗ[K] V →ₗ[K] K) (S : Submodule K V) : Prop :=
  (b.compl₁₂ S.subtype S.subtype).IsPerfPair
namespace PerfectOn
variable {b : V →ₗ[K] V →ₗ[K] K} {S : Submodule K V}
lemma flip (h : PerfectOn b S) : PerfectOn b.flip S :=
  LinearMap.IsPerfPair.flip h
lemma of_right [FiniteDimensional K S]
    (h : ∀ x ∈ S, (∀ y ∈ S, b y x = 0) → x = 0) : PerfectOn b S := by
  let f := (b.compl₁₂ S.subtype S.subtype).flip
  suffices f.IsPerfPair from this.flip
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => Subtype.ext ?_
    exact h x x.property fun y hy => LinearMap.congr_fun hx ⟨y, hy⟩
  exact LinearMap.IsPerfPair.of_bijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi⟩
lemma ext_right (h : PerfectOn b S) {x x' : V} (hx : x ∈ S) (hx' : x' ∈ S)
    (e : ∀ y ∈ S, b y x = b y x') : x = x' := by
  let f := b.compl₁₂ S.subtype S.subtype
  let : f.IsPerfPair := h
  have he : (⟨x, hx⟩ : S) = ⟨x', hx'⟩ :=
    (LinearMap.IsPerfPair.bijective_right f).injective (LinearMap.ext fun y => e y y.property)
  exact congrArg Subtype.val he
def response (h : PerfectOn b S) : Module.Dual K V →ₗ[K] V :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI : f.IsPerfPair := h
  S.subtype.comp (f.flip.toPerfPair.symm.toLinearMap.comp S.dualRestrict)
lemma mem_response (h : PerfectOn b S) (l : Module.Dual K V) :
    h.response l ∈ S := (show ∀ x : S, (x : V) ∈ S from Subtype.property) _
lemma apply_response (h : PerfectOn b S) (l : Module.Dual K V) {y : V} (hy : y ∈ S) :
    b y (h.response l) = l y :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI : f.IsPerfPair := h
  f.apply_toPerfPair_flip (S.dualRestrict l) ⟨y, hy⟩
end PerfectOn
lemma detect_monomial (f : MvPolynomial σ K →ₗ[K] V) {x : MvPolynomial σ K} (h : f x ≠ 0) :
    ∃ m ∈ x.support, f (monomial m 1) ≠ 0 := by
  contrapose! h
  rw [x.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  simpa only [← map_smul, smul_zero, smul_monomial, smul_eq_mul, mul_one] using
    congrArg ((x.coeff m) • ·) (h m hm)
variable {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
variable {M : Type*} [AddCommMonoid M]
def GradedPair (b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K)
    (w : σ → M) : Prop :=
  ∀ ⦃m n : σ →₀ ℕ⦄, b (monomial m 1) (monomial n 1) ≠ 0 →
    Finsupp.weight w m = Finsupp.weight w n
namespace GradedPair
variable {w : σ → M}
lemma flip (h : GradedPair b w) : GradedPair b.flip w := fun _ _ h' => (h h').symm
lemma detect_overlap (h : GradedPair b w) {x y : MvPolynomial σ K} (hxy : b x y ≠ 0) :
    ∃ m ∈ x.support, ∃ n ∈ y.support, Finsupp.weight w m = Finsupp.weight w n := by
  obtain ⟨m, hm, h'⟩ := detect_monomial (b.flip y) hxy
  obtain ⟨n, hn, h''⟩ := detect_monomial (b (monomial m 1)) h'
  exact ⟨m, hm, n, hn, h h''⟩
lemma detect_support (h : GradedPair b w) {S : Set (σ →₀ ℕ)}
    (hp : PerfectOn b (restrictSupport K S))
    {x : MvPolynomial σ K} (hx : x ∈ restrictSupport K S) {m : σ →₀ ℕ}
    (hm : m ∈ x.support) :
    ∃ n ∈ S, Finsupp.weight w n = Finsupp.weight w m ∧ b (monomial n 1) x ≠ 0 := by
  classical
  let x' := weightedHomogeneousComponent w (Finsupp.weight w m) x
  have hx' : x' ∈ restrictSupport K S := by
    rw [mem_restrictSupport_iff, support_weightedHomogeneousComponent]
    exact Set.Subset.trans (Finset.coe_subset.mpr (Finset.filter_subset ..)) hx
  have hex : ∃ y ∈ restrictSupport K S, b y x' ≠ 0 := by
    by_contra! hc
    have e : x' = 0 := hp.ext_right hx' (Submodule.zero_mem _) fun y hy =>
      (hc y hy).trans (map_zero _).symm
    exact mem_support_iff.mp hm (by
      have := congrArg (fun q => MvPolynomial.coeff m q) e
      simpa [x', coeff_weightedHomogeneousComponent] using this)
  obtain ⟨y, hy, h'⟩ := hex
  obtain ⟨n, hn, hn'⟩ := detect_monomial (b.flip x') h'
  change b (monomial n 1) x' ≠ 0 at hn'
  obtain ⟨a, ha, hna⟩ := detect_monomial _ hn'
  rw [support_weightedHomogeneousComponent] at ha
  have e := (h hna).trans (Finset.mem_filter.mp ha).2
  refine ⟨n, hy hn, e, fun hc => ?_⟩
  obtain ⟨a', ha', hna'⟩ := detect_monomial (b (monomial n 1)) (x := x' - x)
    (by rw [map_sub, hc, sub_zero]; exact hn')
  exact mem_support_iff.mp ha' (by simp [x', coeff_weightedHomogeneousComponent, ← h hna', e])
end GradedPair
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Homogeneous ===
section
section
namespace OAI.NumberTheory.ABC.Homogeneous
open MvPolynomial
variable {R S M σ τ : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
variable {w : σ → M} {v : τ → M} {m : M} {f : MvPolynomial σ R}
lemma induction_on_C_add_X
    {motive : (m : M) → (p : MvPolynomial σ R) → IsWeightedHomogeneous w p m → Prop}
    (hf : IsWeightedHomogeneous w f m)
    (zero : ∀ n, motive n 0 (isWeightedHomogeneous_zero R w n))
    (C : ∀ a : R, motive 0 (C a) (isWeightedHomogeneous_C w a))
    (add : ∀ n p q hp hq, motive n p hp → motive n q hq → motive n (p + q) (hp.add hq))
    (mul_X : ∀ n p i hp, motive n p hp →
      motive (n + w i) (p * X i) (hp.mul (isWeightedHomogeneous_X R w i))) :
    motive m f hf := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact zero _
  | add p q hp hq ihp ihq => exact add _ _ _ _ _ ihp ihq
  | monomial d r hr =>
    have hm := isWeightedHomogeneous_monomial w d r hr
    obtain ⟨n, hn, ih⟩ : ∃ n hn, motive n (monomial d r) hn := by
      refine induction_on_monomial (motive := fun p => ∃ n hn, motive n p hn) ?_ ?_ d r
      · exact fun a => ⟨_, _, C a⟩
      · rintro p i ⟨n, hp, H⟩
        exact ⟨_, _, mul_X n p i hp H⟩
    change motive _ _ hm
    generalize monomial d r = p at *
    by_cases hp : p = 0
    · subst p; exact zero _
    obtain rfl := IsWeightedHomogeneous.inj_right hp hm hn
    exact ih
lemma smul (hf : IsWeightedHomogeneous w f m) (r : R) :
    IsWeightedHomogeneous w (r • f) m :=
  (weightedHomogeneousSubmodule R w m).smul_mem _ hf
lemma aeval [Algebra R S] (hf : IsWeightedHomogeneous w f m)
    {g : σ → MvPolynomial τ S}
    (hg : ∀ i, IsWeightedHomogeneous v (g i) (w i)) :
    IsWeightedHomogeneous v (aeval g f) m := by
  induction hf using induction_on_C_add_X with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | C => rw [aeval_C, MvPolynomial.algebraMap_apply]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ _ i _ hp => rw [map_mul, aeval_X]; exact hp.mul (hg i)
lemma bind₁ (hf : IsWeightedHomogeneous w f m)
    {g : σ → MvPolynomial τ R}
    (hg : ∀ i, IsWeightedHomogeneous v (g i) (w i)) :
    IsWeightedHomogeneous v (bind₁ g f) m :=
  Homogeneous.aeval hf hg
lemma rename (hf : IsWeightedHomogeneous w f m) {g : σ → τ}
    (hg : ∀ i, v (g i) = w i) :
    IsWeightedHomogeneous v (rename g f) m := by
  rw [rename_eq_aeval]
  exact Homogeneous.aeval hf (g := fun i => X (g i)) (fun i =>
    (hg i) ▸ isWeightedHomogeneous_X R v (g i))
lemma map (hf : IsWeightedHomogeneous w f m) (g : R →+* S) :
    IsWeightedHomogeneous w (map g f) m := by
  intro d hd
  rw [coeff_map] at hd
  exact hf (fun h => hd (by rw [h, map_zero]))
lemma reweight {N : Type*} [AddCommMonoid N] (hf : IsWeightedHomogeneous w f m)
    (φ : M →+ N) {w' : σ → N} (hw : ∀ i, w' i = φ (w i)) :
    IsWeightedHomogeneous w' f (φ m) := by
  induction hf using induction_on_C_add_X with
  | zero => exact isWeightedHomogeneous_zero ..
  | C => rw [map_zero]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => exact hp.add hq
  | mul_X _ _ i _ hp =>
    rw [map_add, ← hw i]
    exact hp.mul (isWeightedHomogeneous_X ..)
lemma neg {T : Type*} [CommRing T] {p : MvPolynomial σ T}
    (hp : IsWeightedHomogeneous w p m) :
    IsWeightedHomogeneous w (-p) m :=
  (weightedHomogeneousSubmodule T w m).neg_mem hp
lemma sub {T : Type*} [CommRing T] {p q : MvPolynomial σ T}
    (hp : IsWeightedHomogeneous w p m) (hq : IsWeightedHomogeneous w q m) :
    IsWeightedHomogeneous w (p - q) m :=
  (weightedHomogeneousSubmodule T w m).sub_mem hp hq
end OAI.NumberTheory.ABC.Homogeneous
end

-- === MOD: OAI.NumberTheory.ABC.Polar.DualAction ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial
abbrev Action (σ K : Type*) [Field K] :=
  MvPolynomial σ K →ₐ[K] Module.End K (MvPolynomial σ K)
namespace Action
variable {σ K : Type*} [Field K]
open scoped IsMulCommutative in
lemma exists_of_commute (op : σ → Module.End K (MvPolynomial σ K))
    (h : ∀ i j, Commute (op i) (op j)) : ∃ a : Action σ K, ∀ i, a (X i) = op i := by
  let S := Algebra.adjoin K (Set.range op)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  let f : σ → S := fun i => ⟨op i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨S.val.comp (aeval f), fun i => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl
variable (a : Action σ K)
theorem C_apply (r : K) (x : MvPolynomial σ K) : a (C r) x = r • x := by
  rw [← algebraMap_eq, a.commutes]; rfl
def pair : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K :=
  a.toLinearMap.compr₂ (lcoeff K 0)
lemma pair_apply (u x : MvPolynomial σ K) : a.pair u x = constantCoeff (a u x) := by rfl
lemma pair_mul (u v x : MvPolynomial σ K) : a.pair (u * v) x = a.pair u (a v x) := by
  rw [pair_apply, map_mul]; rfl
lemma pair_one (x : MvPolynomial σ K) : a.pair 1 x = constantCoeff x := by
  rw [pair_apply, map_one]; rfl
def Lowers (w : σ → ℝ) : Prop :=
  ∀ (i : σ) {g : MvPolynomial σ K} {d : ℝ}, Homog w d g → Homog w (d - w i) (a (X i) g)
namespace Lowers
variable {a} {w : σ → ℝ}
lemma homog (ha : a.Lowers w) {u g : MvPolynomial σ K} {e d : ℝ}
    (hu : Homog w e u) (hg : Homog w d g) : Homog w (d - e) (a u g) := by
  have hu' : IsWeightedHomogeneous w u e := fun _ h => hu _ (mem_support_iff.mpr h)
  clear hu
  induction hu' using Homogeneous.induction_on_C_add_X generalizing g d with
  | zero => simp
  | C => rw [C_apply, sub_zero]; exact hg.smul _
  | add _ _ _ _ _ hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact (hp hg).add (hq hg)
  | mul_X _ _ i _ ih =>
    rw [mul_comm, map_mul, ← sub_sub]
    exact ha i (ih hg)
lemma graded (ha : a.Lowers w) : GradedPair a.pair w := by
  intro m n h
  apply (sub_eq_zero.mp ?_).symm
  by_contra hn
  exact h (by
    rw [pair_apply]
    exact (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).constantCoeff_eq_zero (Ne.symm hn))
lemma deg (ha : a.Lowers w) {u g : MvPolynomial σ K} {e d : ℝ}
    (hu : Low w e u) (hg : Deg w d g) : Deg w (d - e) (a u g) := by
  rw [u.as_sum, map_sum, LinearMap.sum_apply]
  refine Deg.sum fun m hm => ?_
  rw [g.as_sum, map_sum]
  exact Deg.sum fun n hn =>
    (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).deg.mono
      (sub_le_sub (hg n hn) (hu m hm))
end Lowers
end Action
 lemma weight_induction {P : ℝ → Prop} (d : ℝ)
    (neg : ∀ e, e < 0 → P e)
    (step : ∀ e, 0 ≤ e → (∀ t, t ≤ e - 1 → P t) → P e) : P d := by
  obtain ⟨n, hn⟩ := exists_nat_gt d
  induction n generalizing d with
  | zero => exact neg d (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge d 0 with h | h
    · exact neg d h
    rw [Nat.cast_succ, ← sub_lt_iff_lt_add] at hn
    exact step d h fun t ht => ih t (ht.trans_lt hn)
variable {σ K : Type*} [Field K]
abbrev through (K : Type*) [Field K] (w : σ → ℝ) (d : ℝ) :=
  restrictSupport K {m | Finsupp.weight w m ≤ d}
lemma Action.Lowers.perfect [Finite σ] {a : Action σ K} {w : σ → ℝ}
    (ha : a.Lowers w) (hw : ∀ i, 1 ≤ w i) {d : ℝ}
    (kernel : ∀ g, Deg w d g → constantCoeff g = 0 → (∀ i, a (X i) g = 0) → g = 0) :
    PerfectOn a.pair (through K w d) := by
  have hw' (i : σ) := lt_of_lt_of_le zero_lt_one (hw i)
  have : Finite ↥({m | Finsupp.weight w m ≤ d} : Set _) := finite_weight_le hw' d
  have : FiniteDimensional K (through K w d) := Module.Finite.of_basis (basisRestrictSupport ..)
  suffices ∀ e ≤ d, ∀ g, Deg w e g → (∀ u, Deg w e u → a.pair u g = 0) → g = 0 from
    PerfectOn.of_right (this d le_rfl)
  intro e
  induction e using weight_induction with
  | neg e he =>
    exact fun _ _ hg _ => ((Low.any fun i => (hw' i).le).high he).eq_zero hg
  | step e he ih =>
    intro hed g hg h
    apply kernel _ (hg.mono hed)
    · rw [← a.pair_one]
      exact h _ (Deg.one he)
    intro i
    refine ih (e - w i) (sub_le_sub_left (hw i) _)
      ((sub_le_self _ (hw' i).le).trans hed) _ (ha.deg (Low.X le_rfl) hg) ?_
    intro u hu
    rw [← a.pair_mul]
    exact h _ (by simpa using hu.mul (Deg.X (le_refl (w i))))
lemma intertwine {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (a : MvPolynomial σ K →ₐ[K] Module.End K V) (b : MvPolynomial σ K →ₐ[K] Module.End K W)
    (f : V →ₗ[K] W) (hf : ∀ i v, f (a (X i) v) = b (X i) (f v)) (u) (v) :
    f (a u v) = b u (f v) := by
  induction u using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [← algebraMap_eq, a.commutes, b.commutes]
    exact map_smul f r v
  | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, Module.End.mul_apply, ih, hf]
    rfl
lemma Action.commutes_with (a : Action σ K) (f : Module.End K (MvPolynomial σ K))
    (h : ∀ i x, f (a (X i) x) = a (X i) (f x)) (u x : MvPolynomial σ K) :
    f (a u x) = a u (f x) :=
  intertwine a a f h u x
lemma GradedPair.apply_response_all {w : σ → ℝ} {d : ℝ}
    {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    (h : GradedPair b w)
    (hp : PerfectOn b (through K w d)) (l : Module.Dual K (MvPolynomial σ K))
    (hvanish : ∀ m, d < Finsupp.weight w m → l (monomial m 1) = 0)
    (y : MvPolynomial σ K) : b y (hp.response l) = l y := by
  by_contra hc
  obtain ⟨m, _, hm⟩ := detect_monomial (b.flip (hp.response l) - l) (x := y) (sub_ne_zero.mpr hc)
  have hm' : b (monomial m 1) (hp.response l) ≠ l (monomial m 1) := sub_ne_zero.mp hm
  rcases le_or_gt (Finsupp.weight w m) d with e | e
  · exact hm' (hp.apply_response _ (Deg.monomial e))
  rw [hvanish m e] at hm'
  obtain ⟨n, hn, h'⟩ := detect_monomial _ hm'
  rw [h h'] at e
  exact e.not_ge (hp.mem_response l hn)
lemma PerfectOn.ext_monomial {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w : σ → ℝ} {d : ℝ} (hp : PerfectOn b (through K w d))
    {g f : MvPolynomial σ K} (hg : Deg w d g) (hf : Deg w d f)
    (h : ∀ m, Finsupp.weight w m ≤ d → b (monomial m 1) g = b (monomial m 1) f) :
    g = f := by
  refine hp.ext_right hg hf fun y hy => ?_
  by_contra hc
  obtain ⟨m, hm, e⟩ := detect_monomial (b.flip g - b.flip f) (x := y) (sub_ne_zero.mpr hc)
  exact sub_ne_zero.mp e (h m (hy hm))
lemma GradedPair.zero_of_deg_lt {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w : σ → ℝ} {d e : ℝ} (hb : GradedPair b w)
    {u f : MvPolynomial σ K} (hu : Homog w e u) (hf : Deg w d f) (h : d < e) : b u f = 0 := by
  by_contra hc
  obtain ⟨m, hm, n, hn, e'⟩ := hb.detect_overlap hc
  exact h.not_ge (((hu m hm).symm.trans e').le.trans (hf n hn))
lemma Action.Lowers.deg' {a : Action σ K} {w : σ → ℝ} (ha : a.Lowers w) (hw : ∀ i, 0 ≤ w i)
    (u) {d : ℝ} {g} (hg : Deg w d g) : Deg w d (a u g) := by
  simpa using ha.deg (u := u) (Low.any hw) hg
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.RingTheory.AdditivePolynomial ===
section
section
namespace OAI.RingTheory
open Polynomial
variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] {f g : R[X]} {h : S[X]}
def IsAdditivePolynomial (p : ℕ) (f : R[X]) : Prop :=
  ∀ i, f.coeff i ≠ 0 → ∃ n : ℕ, i = p ^ n
theorem IsAdditivePolynomial.zero : IsAdditivePolynomial p (0 : R[X]) := by
  simp [IsAdditivePolynomial]
theorem IsAdditivePolynomial.coeff_eq_zero (hf : IsAdditivePolynomial p f) {i : ℕ}
    (hi : ¬ ∃ n : ℕ, i = p ^ n) : f.coeff i = 0 :=
  not_ne_iff.mp (mt (hf i) hi)
theorem IsAdditivePolynomial.of_support_subset (hf : IsAdditivePolynomial p f)
    (hs : h.support ⊆ f.support) : IsAdditivePolynomial p h :=
  fun _ hi => hf _ (mem_support_iff.mp (hs (mem_support_iff.mpr hi)))
theorem IsAdditivePolynomial.map (hf : IsAdditivePolynomial p f) (φ : R →+* S) :
    IsAdditivePolynomial p (f.map φ) :=
  hf.of_support_subset (support_map_subset ..)
theorem IsAdditivePolynomial.add (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f + g) := by
  intro i hi
  by_contra h
  exact hi (by rw [coeff_add, hf.coeff_eq_zero h, hg.coeff_eq_zero h, add_zero])
theorem IsAdditivePolynomial.neg (hf : IsAdditivePolynomial p f) : IsAdditivePolynomial p (-f) :=
  hf.of_support_subset (by simp)
theorem IsAdditivePolynomial.sub (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
theorem IsAdditivePolynomial.C_mul (hf : IsAdditivePolynomial p f) (a : R) :
    IsAdditivePolynomial p (C a * f) := by
  intro i hi
  exact hf _ fun h => hi (by rw [coeff_C_mul, h, mul_zero])
theorem IsAdditivePolynomial.sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ i ∈ s, IsAdditivePolynomial p (f i)) :
    IsAdditivePolynomial p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => IsAdditivePolynomial.add) .zero hf
theorem IsAdditivePolynomial.X_pow (p n : ℕ) : IsAdditivePolynomial p ((X : R[X]) ^ p ^ n) := by
  intro i hi
  rw [coeff_X_pow] at hi
  exact ⟨n, by_contra fun h => hi (if_neg h)⟩
theorem IsAdditivePolynomial.X : IsAdditivePolynomial p (X : R[X]) := by
  simpa using IsAdditivePolynomial.X_pow (R := R) p 0
theorem IsAdditivePolynomial.natDegree (hf : IsAdditivePolynomial p f) (hf0 : f ≠ 0) :
    ∃ n : ℕ, f.natDegree = p ^ n :=
  hf _ (leadingCoeff_ne_zero.mpr hf0)
theorem IsAdditivePolynomial.coeff_zero [NeZero p] (hf : IsAdditivePolynomial p f) :
    f.coeff 0 = 0 :=
  hf.coeff_eq_zero (by rintro ⟨_, h⟩; exact pow_ne_zero _ (NeZero.ne p) h.symm)
theorem IsAdditivePolynomial.eval_zero [NeZero p] (hf : IsAdditivePolynomial p f) : f.eval 0 = 0 :=
  (coeff_zero_eq_eval_zero f).symm.trans hf.coeff_zero
theorem IsAdditivePolynomial.induction {P : R[X] → Prop} (hf : IsAdditivePolynomial p f)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (monomial : ∀ a (n : ℕ), P (C a * Polynomial.X ^ p ^ n)) : P f := by
  rw [f.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ _ add zero fun i hi => ?_
  obtain ⟨_, rfl⟩ := hf i (mem_support_iff.mp hi)
  exact monomial ..
variable [Fact p.Prime]
section
variable [CharP R p]
theorem IsAdditivePolynomial.pow (hf : IsAdditivePolynomial p f) (n : ℕ) :
    IsAdditivePolynomial p (f ^ p ^ n) := by
  refine IsAdditivePolynomial.induction (P := fun h => IsAdditivePolynomial p (h ^ p ^ n)) hf ?_ ?_ ?_
  · rw [zero_pow (pow_ne_zero _ (NeZero.ne p))]
    exact .zero
  · intro _ _ hi hj
    rw [add_pow_char_pow]
    exact hi.add hj
  · intro a i
    rw [mul_pow, ← pow_mul, ← pow_add, ← map_pow]
    exact (IsAdditivePolynomial.X_pow _ _).C_mul _
theorem IsAdditivePolynomial.comp (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f.comp g) := by
  refine IsAdditivePolynomial.induction (P := fun h => IsAdditivePolynomial p (h.comp g)) hf ?_ ?_ ?_
  · rw [zero_comp]
    exact .zero
  · intro _ _ hi hj
    rw [add_comp]
    exact hi.add hj
  · intro a i
    rw [mul_comp, C_comp, X_pow_comp]
    exact (hg.pow i).C_mul _
omit [Fact p.Prime] in
theorem IsAdditivePolynomial.derivative (hf : IsAdditivePolynomial p f) :
    derivative f = C (f.coeff 1) := by
  ext i
  rw [coeff_derivative, coeff_C]
  cases i with
  | zero => simp
  | succ i =>
    rw [if_neg (Nat.succ_ne_zero i)]
    by_cases hi : f.coeff (i + 1 + 1) = 0
    · rw [hi, zero_mul]
    obtain ⟨n, hn⟩ := hf _ hi
    rw [← Nat.cast_add_one, hn, (CharP.cast_eq_zero_iff R p _).mpr ?_, mul_zero]
    exact dvd_pow_self p (by rintro rfl; rw [pow_zero] at hn; omega)
omit [Fact p.Prime] in
theorem IsAdditivePolynomial.coeff_one_comp (hf : IsAdditivePolynomial p f) (g : R[X]) :
    (f.comp g).coeff 1 = f.coeff 1 * g.coeff 1 := by
  have h := congrArg (fun f : R[X] => f.coeff 0) (derivative_comp f g)
  rw [mul_comm]
  simpa only [coeff_derivative, hf.derivative, C_comp, coeff_mul_C, Nat.cast_zero,
    zero_add, mul_one] using h
theorem IsAdditivePolynomial.eval_add (hf : IsAdditivePolynomial p f) (x y : R) :
    f.eval (x + y) = f.eval x + f.eval y := by
  refine IsAdditivePolynomial.induction (P := fun h => h.eval (x + y) = h.eval x + h.eval y) hf ?_ ?_ ?_
  · simp
  · intro _ _ hi hj
    rw [Polynomial.eval_add, hi, hj, add_add_add_comm, Polynomial.eval_add, Polynomial.eval_add]
  · intro a i
    simp only [eval_mul, eval_C, eval_pow, eval_X, add_pow_char_pow, mul_add]
theorem IsAdditivePolynomial.eval_neg (hf : IsAdditivePolynomial p f) (x : R) :
    f.eval (-x) = -f.eval x :=
  eq_neg_of_add_eq_zero_left (by rw [← hf.eval_add, neg_add_cancel, hf.eval_zero])
theorem IsAdditivePolynomial.eval_sub (hf : IsAdditivePolynomial p f) (x y : R) :
    f.eval (x - y) = f.eval x - f.eval y :=
  eq_sub_of_add_eq (by rw [← hf.eval_add, sub_add_cancel])
theorem IsAdditivePolynomial.eval_sum (hf : IsAdditivePolynomial p f) {ι : Type*} (s : Finset ι) (x : ι → R) :
    f.eval (∑ i ∈ s, x i) = ∑ i ∈ s, f.eval (x i) :=
  map_sum (⟨⟨fun x => f.eval x, hf.eval_zero⟩, hf.eval_add⟩ : R →+ R) x s
end
theorem IsAdditivePolynomial.eval₂_add [CharP S p] (hf : IsAdditivePolynomial p f)
    (φ : R →+* S) (x y : S) :
    f.eval₂ φ (x + y) = f.eval₂ φ x + f.eval₂ φ y := by
  simpa only [eval_map] using (hf.map φ).eval_add x y
theorem IsAdditivePolynomial.aeval_add [Algebra R S] [CharP S p]
    (hf : IsAdditivePolynomial p f) (x y : S) :
    aeval (x + y) f = aeval x f + aeval y f :=
  hf.eval₂_add _ x y
variable [CharP R p] [IsDomain R] [Infinite R]
theorem IsAdditivePolynomial.of_eval_add
    (h : ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y) :
    IsAdditivePolynomial p f := by
  have ht (x : R) : taylor x f = f + C (f.eval x) := by
    apply Polynomial.funext
    intro y
    rw [taylor_apply, eval_comp, Polynomial.eval_add, eval_X, eval_C,
      Polynomial.eval_add, eval_C, h]
  have hd (i : ℕ) (hi : i ≠ 0) : hasseDeriv i f = C (f.coeff i) := by
    apply Polynomial.funext
    intro x
    rw [← taylor_coeff, ht, eval_C, coeff_add, coeff_C, if_neg hi, add_zero]
  intro n hn
  have hpos : n ≠ 0 := by
    rintro rfl
    exact hn ((coeff_zero_eq_eval_zero _).trans (by simpa using (h 0 0).symm))
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat
    (Nat.pos_of_ne_zero hpos) ?_⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hcoeff := hasseDeriv_coeff i f (n - i)
  rw [hd i (by omega), coeff_C, if_neg (by omega),
      Nat.sub_add_cancel (by omega)] at hcoeff
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R p _).mp
    ((mul_eq_zero.mp hcoeff.symm).resolve_right hn))
theorem isAdditivePolynomial_iff :
    IsAdditivePolynomial p f ↔ ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y :=
  ⟨IsAdditivePolynomial.eval_add, IsAdditivePolynomial.of_eval_add⟩
theorem IsAdditivePolynomial.aeval_zero {p : ℕ} [NeZero p] {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] {f : R[X]} (hf : IsAdditivePolynomial p f) :
    aeval (0 : S) f = 0 := by
  simpa [aeval_def,eval_map] using (hf.map (algebraMap R S)).eval_zero
theorem IsAdditivePolynomial.natDegree_pos {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] {f : Polynomial R} (hf : IsAdditivePolynomial p f) (hne : f ≠ 0) :
    0 < f.natDegree := by
  obtain ⟨n,hn⟩ := hf.natDegree hne
  rw [hn]
  exact pow_pos (Fact.out : p.Prime).pos _
end OAI.RingTheory
end

-- === MOD: OAI.NumberTheory.ABC.Polar.DualPrimitives ===
section
namespace OAI.NumberTheory.ABC.Polar
open MvPolynomial OAI.RingTheory
variable {K σ : Type*} [Field K] [Infinite K] [Finite σ]
lemma single_of_eval_add (p : ℕ) [Fact p.Prime] [CharP K p]
    {base : Set σ} {f : MvPolynomial σ K}
    (h : ∀ x y z : σ → K, (∀ i ∈ base, z i = x i + y i) → eval z f = eval x f + eval y f)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i ∈ base, ∃ e : ℕ, m = Finsupp.single i (p ^ e) := by
  classical
  let := Fintype.ofFinite σ
  let F : (σ → K) →+ K := .mk' (fun x => eval x f) fun x y => h _ _ _ (fun _ _ => rfl)
  let g (i : σ) : Polynomial K := aeval (Pi.single i Polynomial.X) f
  have axis i t : Polynomial.aeval t (g i) = F (Pi.single i t) := by
    unfold g; rw [← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    refine congrArg (fun x => eval x f) (_root_.funext fun j => ?_)
    by_cases hj : j = i <;> simp [hj]
  have add (i) : IsAdditivePolynomial p (g i) := by
    refine .of_eval_add fun x y => ?_
    change Polynomial.aeval (x + y) (g i) = Polynomial.aeval x (g i) + Polynomial.aeval y (g i)
    rw [axis, axis, axis, Pi.single_add, map_add]
  have repr : f = ∑ i ∈ base.toFinset, Polynomial.aeval (X i) (g i) := by
    apply MvPolynomial.funext
    intro x
    simp_rw [map_sum, ← aeval_eq_eval x, ← Polynomial.aeval_algHom_apply, aeval_X, axis]
    rw [← map_sum, ← add_zero (F _), ← map_zero F]
    exact h _ _ _ fun i hi => by simp [Pi.single_apply, hi]
  rw [repr, mem_support_iff, coeff_sum] at hm
  obtain ⟨i, hi, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Polynomial.aeval_eq_sum_range, coeff_sum] at hm
  obtain ⟨n, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_smul, smul_eq_mul, coeff_X_pow] at hm
  obtain ⟨e, rfl⟩ := add i n (left_ne_zero_of_mul hm)
  exact ⟨i, Set.mem_toFinset.mp hi, e, by symm; simpa using right_ne_zero_of_mul hm⟩
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.DualWittAction ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {I : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
variable (p) in
def tests (i : I × Fin s) : I × Fin s →₀ ℕ :=
  Finsupp.single (i.1, 0) (p ^ i.2.val)
lemma tests_ne_zero (i : I × Fin s) : tests p i ≠ 0 := by
  simp [tests, (Fact.out (p := p.Prime)).ne_zero]
private lemma additive_monomials [Finite I] [CharP K p] (f : WP I s K)
    (h : ∀ x y : I → W p s (AlgebraicClosure K),
      waeval (x + y) f = waeval x f + waeval y f)
    {m : I × Fin s →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i : I, ∃ e : ℕ, m = Finsupp.single (i, 0) (p ^ e) := by
  let L := AlgebraicClosure K
  let F : (I → W p s L) →+ L := AddMonoidHom.mk' (fun x => waeval x f) h
  have hF (x y : I → W p s L) (hx : ∀ i, W.base (x i) = W.base (y i)) : F x = F y := by
    have hex (i) : (p : W p s L) ∣ (x - y) i :=
      (W.p_dvd_iff _).mpr (by simp [hx])
    choose z hz using hex
    have : x - y = p • z := funext fun i => by rw [hz, Pi.smul_apply, nsmul_eq_mul]
    rw [← sub_eq_zero, ← map_sub, this, map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let g := map (algebraMap K L) f
  let pack (x : I × Fin s → L) (i : I) : W p s L := W.mk fun j => x (i, j)
  have he x : eval x g = F (pack x) := by unfold g; rw [eval_map]; rfl
  have h' (x y z : I × Fin s → L) (hz : ∀ i ∈ {i | i.2 = 0}, z i = x i + y i) :
      eval z g = eval x g + eval y g := by
    rw [he, he, he, ← map_add]
    exact hF _ _ fun i => by rw [Pi.add_apply, map_add]; exact hz (i, 0) rfl
  have hm' : m ∈ g.support := by
    rw [mem_support_iff, coeff_map]
    exact (map_ne_zero _).mpr (mem_support_iff.mp hm)
  obtain ⟨⟨i, j⟩, hj, e, he⟩ := single_of_eval_add p h' hm'
  exact ⟨i, e, (show j = 0 from hj) ▸ he⟩
omit [NeZero s] in
private lemma additive_of_invDeriv_constant (f : WP I s K)
    (h : ∀ m ≠ 0, invDeriv p m f = C (f.coeff m))
    {L : Type} [Field L] [Algebra K L] (x y : I → W p s L) :
    let g := f - C (constantCoeff f)
    waeval (x + y) g = waeval x g + waeval y g := by
  suffices waeval (x + y) f - waeval (x + 0) f =
      waeval (0 + y) f - waeval (0 + 0 : I → W p s L) f by
    rw [add_zero, zero_add, zero_add, waeval_zero] at this
    simp only [map_sub, waeval_C]
    rw [sub_eq_iff_eq_add.mp this, add_comm]
    abel
  simp only [waeval_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m = 0
  · subst m
    simp
  · rw [h m hm, waeval_C, waeval_C]
private lemma exists_wlower :
    ∃ a : Action (I × Fin s) K, ∀ i, a (X i) = invDeriv p (tests p i) := by
  refine Action.exists_of_commute _ fun i j => LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, invDeriv_comm]
variable (p) in
def wlower : Action (I × Fin s) K := (exists_wlower (p := p)).choose
variable (p) in
lemma wlower_X (i : I × Fin s) :
    wlower (K := K) p (X i) = invDeriv p (tests p i) :=
  (exists_wlower (p := p)).choose_spec i
lemma shift_wlower (z : I → W p s K) (u f : WP I s K) :
    shift z (wlower p u f) = wlower p u (shift z f) := by
  apply Action.commutes_with _ (shift z).toLinearMap _ u f
  intro i g; rw [wlower_X]; exact shift_invDeriv ..
variable (p) in
lemma invDeriv_wlower (m : I × Fin s →₀ ℕ) (u f : WP I s K) :
    invDeriv p m (wlower p u f) = wlower p u (invDeriv p m f) := by
  apply Action.commutes_with
  intro i g; rw [wlower_X]; exact invDeriv_comm ..
variable (p) in
lemma coeff_wlower (m : I × Fin s →₀ ℕ) (u f : WP I s K) :
    (wlower p u f).coeff m = (wlower p).pair u (invDeriv p m f) := by
  rw [← constantCoeff_invDeriv p, invDeriv_wlower, Action.pair_apply]
variable (p)
omit [NeZero s] in
lemma slot_weight_ge_one {m : I × Fin s →₀ ℕ} (hm : m ≠ 0) :
    1 ≤ Finsupp.weight (wt p) m := by
  refine le_trans (b := Finsupp.weight (1 : I × Fin s → ℝ) m) ?_
    (Witt.weight_mono (one_le_wt p) m)
  rw [Witt.weight_one]
  have : 1 ≤ m.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hm)
  exact_mod_cast this
omit [Fact p.Prime] in
lemma wt_tests (i : I × Fin s) : Finsupp.weight (wt p) (tests p i) = wt p i := by
  simp [tests, wt, Finsupp.weight_single]
lemma wlower_scaled (v : I → ℝ) :
    (wlower (s := s) (K := K) p).Lowers (scaledWt p v) := by
  intro i g d hg
  rw [wlower_X]
  simpa [tests, Finsupp.weight_single, scaledWt, wt, mul_comm] using
    Homog.invDeriv_scaled hg (tests p i)
lemma wlower_lowers :
    (wlower (I := I) (s := s) (K := K) p).Lowers (wt p) := by
  have e : scaledWt p (1 : I → ℝ) (s := s) = wt p := funext fun i => one_mul _
  rw [← e]
  exact wlower_scaled p 1
variable [CharP K p]
lemma wlower_kernel [Finite I] {d : ℝ} (hd : d < (p : ℝ) ^ s)
    (g : WP I s K) (hg : Deg (wt p) d g)
    (h : ∀ i, wlower p (X i) g = 0) : g = C (constantCoeff g) := by
  classical
  induction d using weight_induction generalizing g with
  | neg e he =>
    rw [((Low.any (wt_nonneg p)).high he).eq_zero hg]
    simp
  | step e _ ih =>
    have hi (m : I × Fin s →₀ ℕ) (hm : m ≠ 0) : invDeriv p m g = C (g.coeff m) := by
      rw [← constantCoeff_invDeriv p]
      refine ih (e - Finsupp.weight (wt p) m) (sub_le_sub_left (slot_weight_ge_one p hm) e)
        ((sub_le_self e (Witt.weight_nonneg (wt_nonneg p) m)).trans_lt hd) _
        (Deg.invDeriv hg m) (fun i => ?_)
      rw [← invDeriv_wlower, h i, map_zero]
    ext m
    by_cases hm : m = 0
    · simp [hm, ← constantCoeff_eq]
    rw [coeff_C, if_neg (Ne.symm hm)]
    by_contra h0
    have hm' : m ∈ (g - C (constantCoeff g)).support := by
      simpa [mem_support_iff, coeff_C, Ne.symm hm] using h0
    obtain ⟨i, n, rfl⟩ := additive_monomials (p := p) _ (additive_of_invDeriv_constant g hi) hm'
    have hn : n < s := (pow_lt_pow_iff_right₀ (show 1 < (p : ℝ) from by
      exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).mp (by
        simpa [wt, Finsupp.weight_single] using (hg _ (mem_support_iff.mpr h0)).trans_lt hd)
    apply h0
    change g.coeff (tests p (i, ⟨n, hn⟩)) = _
    rw [← constantCoeff_invDeriv p, ← wlower_X, h, map_zero]
lemma wlower_perfect [Finite I] {d : ℝ} (hd : d < (p : ℝ) ^ s) :
    PerfectOn (wlower (I := I) (s := s) (K := K) p).pair (through K (wt p) d) :=
  (wlower_lowers p).perfect (one_le_wt p) fun g hg h0 h => by
    rw [wlower_kernel p hd g hg h, h0, map_zero]
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.DualPush ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {I J : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
variable (p)
def additive (i : I × Fin s) : WP I s K :=
  X (i.1, 0) ^ (p ^ i.2.val)
lemma tests_injective : Function.Injective (tests (I := I) (s := s) p) := by
  intro i j h
  have hw : wt p i = wt p j := by rw [← wt_tests, ← wt_tests, h]
  have e : i.2.val = j.2.val := (pow_right_strictMono₀ (show 1 < (p : ℝ) from by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).injective hw
  refine Prod.ext (by_contradiction fun he => ?_) (Fin.ext e)
  have := DFunLike.congr_fun h (i.1, 0)
  simp [tests, ne_comm.mp he, (Fact.out (p := p.Prime)).ne_zero] at this
lemma coeff_tests_additive (i j : I × Fin s) [Decidable (i = j)] :
    (additive (K := K) p i).coeff (tests p j) = if i = j then 1 else 0 := by
  classical
  rw [additive, coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl
lemma pair_unit (u : WP I s K) : (wlower p).pair u 1 = constantCoeff u := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r => rw [Action.pair_apply, Action.C_apply, ← C_mul', mul_one]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X u i _ =>
    have : wlower p (X i) (1 : WP I s K) = 0 := by
      rw [wlower_X, ← C_1, invDeriv_C, if_neg (Ne.symm (tests_ne_zero i))]
    rw [Action.pair_mul, this]
    simp
variable [CharP K p]
lemma wlower_X_additive (i j : I × Fin s) [Decidable (i = j)] :
    wlower p (X j) (additive (K := K) p i) = if i = j then 1 else 0 := by
  classical
  rw [wlower_X, ← waeval_wx (p := p) (invDeriv p _ _), waeval_invDeriv, additive]
  rw [map_pow, waeval_X, ← W.base_apply, map_add, W.base_map, base_wx, base_wx,
      add_pow_char_pow, ← C_pow, coeff_add_apply, coeff_C_apply,
      if_neg (Ne.symm (tests_ne_zero j)), zero_add,
      coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl
lemma pair_additive (u : WP I s K) (i : I × Fin s) :
    (wlower p).pair u (additive p i) = u.coeff (Finsupp.single i 1) := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r =>
    rw [Action.pair_apply, Action.C_apply, ← C_mul']
    simp [additive, (Fact.out (p := p.Prime)).ne_zero]
    simp [eq_comm]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, coeff_add_apply, h₁, h₂]
  | mul_X u j _ =>
    rw [Action.pair_mul, wlower_X_additive, coeff_mul_X']
    by_cases h : i = j
    · subst j; simp [pair_unit, ← constantCoeff_eq]
    · simp [h, Ne.symm h]
variable [Fintype I] [Fintype J]
omit [Fintype I] in
lemma pull_additive (A : I → J → ℤ) (i : I × Fin s) :
    pull p A (additive (K := K) p i) =
      ∑ j, C (A i.1 j : K) * additive p (j, i.2) := by
  rw [additive, pull, map_pow, waeval_X, ← W.base_apply, map_encode, encode_apply, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, base_wx, map_intCast, ← iterateFrobenius_def, map_intCast]
  rfl
variable (A : I → J → ℤ)
def image (j : J × Fin s) : WP I s K :=
  have h : wt p j < (p : ℝ) ^ s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  (wlower_perfect p h).flip.response ((lcoeff K (tests p j)).comp (pull p A).toLinearMap)
lemma pair_image (j : J × Fin s) (f : WP I s K) :
    (wlower p).pair (image p A j) f = (pull p A f).coeff (tests p j) := by
  refine (wlower_lowers p).graded.flip.apply_response_all _ _ (fun m hm => ?_) f
  change (pull p A _).coeff _ = 0
  exact (pull_homog A (Homog.monomial rfl)).coeff_eq_zero (by rw [wt_tests]; exact hm.ne)
lemma image_homog (j : J × Fin s) :
    Homog (wt p) (wt p j) (image (K := K) p A j) := by
  have h : wt p j < (p : ℝ) ^ s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  intro m hm
  obtain ⟨n, -, e, hn⟩ :=
    (wlower_lowers p).graded.flip.detect_support (wlower_perfect p h).flip
      ((wlower_perfect p h).flip.mem_response _) hm
  change (wlower p).pair (image (K := K) p A j) (monomial n 1) ≠ 0 at hn
  rw [pair_image] at hn
  rw [← e, ← wt_tests]
  exact (pull_homog A (Homog.monomial rfl) _ (mem_support_iff.mpr hn)).symm
lemma image_coeff (i : I) (j : J) (h : Fin s) :
    (image p A (j, h)).coeff (Finsupp.single (i, h) 1) = (A i j : K) := by
  classical
  rw [← pair_additive p, pair_image, pull_additive, coeff_sum_apply]
  simp only [coeff_C_mul_apply, coeff_tests_additive]
  simp
lemma chain_image (j : J × Fin s) (f : WP I s K) :
    pull p A (wlower p (image p A j) f) = wlower p (X j) (pull p A f) := by
  classical
  rw [wlower_X, invDeriv_pull]
  apply congrArg
  ext m
  change coeff m _ = coeff m _
  rw [coeff_wlower, pair_image, coeff_sum_apply]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq', mem_invSupport_iff]
  split <;> rename_i hm
  · rfl
  simp [not_not.mp hm]
lemma chain_poly (u : WP J s K) (f : WP I s K) :
    pull p A (wlower p (aeval (image p A) u) f) = wlower p u (pull p A f) := by
  refine intertwine ((wlower p).comp (aeval (image p A))) (wlower p)
    (pull p A).toLinearMap ?_ u f
  intro i g
  rw [AlgHom.comp_apply, aeval_X]
  exact chain_image ..
lemma pair_pull (u : WP J s K) (f : WP I s K) :
    (wlower p).pair u (pull p A f) = (wlower p).pair (aeval (image p A) u) f := by
  rw [Action.pair_apply, ← chain_poly, constantCoeff_pull, Action.pair_apply]
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.Retraction ===
section
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
structure Retraction {I J K : Type*} [CommSemiring K]
    (wI : I → ℕ) (wJ : J → ℕ) (E : J → MvPolynomial I K) (D : ℕ) (cap : I → ℕ) where
  L : MvPolynomial I K →ₗ[K] MvPolynomial J K
  one : L 1 = 1
  homog {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d) :
    IsWeightedHomogeneous wJ (L g) d
  intertwines (j : J) {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d)
      (hD : wJ j + d ≤ D) :
    L (E j * g) = X j * L g
  kill (i : I) (g : MvPolynomial I K) : L (X i ^ cap i * g) = 0
def linForm {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (j : J) : MvPolynomial I K :=
  ∑ i, A i j • X i
abbrev LineRetraction {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (d q : ℕ) :=
  Retraction (fun _ => 1) (fun _ => 1) (linForm A) d (fun _ => q)
def genWeight {I : Type*} {s : ℕ} (p : ℕ) (x : I × Fin s) : ℕ := p ^ x.2.val
def genCap {I : Type*} {s : ℕ} (p q : ℕ) (x : I × Fin s) : ℕ :=
  q * p ^ (s - 1 - x.2.val)
abbrev TriRetraction {I J : Type*} {p s : ℕ}
    (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)) (D q : ℕ) :=
  Retraction (genWeight p) (genWeight p) E D (genCap p q)
def TriRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {p s d q D : ℕ} [Fact p.Prime]
    {A : I → J → ZMod p} {b : J → I → ZMod p}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)},
  (∀ j l, ∑ i, b j i * A i l = if j = l then 1 else 0) →
  (∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x)) →
  (∀ i j h, (E (j, h)).coeff (Finsupp.single (i, h) 1) = A i j) →
  LineRetraction A d q →
  D / (p ^ (s - 1)) ≤ d →
  Nonempty (TriRetraction E D q)
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.RetractionAPI ===
section
section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
variable {I J : Type*}
namespace Retraction
variable {K : Type*} [CommSemiring K]
  {wI : I → ℕ} {wJ : J → ℕ} {E : J → MvPolynomial I K}
  {D : ℕ} {cap : I → ℕ} (r : Retraction wI wJ E D cap)
lemma aeval_mul (hE : ∀ j, IsWeightedHomogeneous wI (E j) (wJ j))
    {f : MvPolynomial J K} {g : MvPolynomial I K} {m n : ℕ}
    (hf : IsWeightedHomogeneous wJ f m) (hg : IsWeightedHomogeneous wI g n)
    (hD : m + n ≤ D) :
    r.L (aeval E f * g) = f * r.L g := by
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => simp
  | C => rw [aeval_C, algebraMap_eq, C_mul', C_mul', map_smul]
  | add _ _ _ _ _ hp hq => rw [map_add, add_mul, add_mul, map_add, hp hD, hq hD]
  | mul_X _ _ i hp ih =>
    rw [mul_comm _ (X i), map_mul (aeval E), aeval_X, mul_assoc,
      r.intertwines i ((Homogeneous.aeval hp hE).mul hg) (by omega), ih (by omega), mul_assoc]
lemma kill_support {g : MvPolynomial I K}
    (hg : ∀ d ∈ g.support, ∃ i, cap i ≤ d i) :
    r.L g = 0 := by
  rw [g.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨i, hi⟩ := hg d hd
  rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi), monomial_add_single,
    mul_comm, r.kill]
end Retraction
lemma TriRetraction.kill_channel {p s D q : ℕ}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)}
    (r : TriRetraction E D q) (i : I)
    {g : MvPolynomial (I × Fin s) (ZMod p)}
    (hg : ∀ d ∈ g.support, s * q * p ^ (s - 1) < ∑ h : Fin s, d (i, h) * p ^ h.val) :
    r.L g = 0 := by
  apply r.kill_support
  intro d hd
  by_contra! h
  apply (hg d hd).not_ge
  calc
    _ ≤ ∑ _ : Fin s, q * p ^ (s - 1) := Finset.sum_le_sum fun a _ => by
        calc
          _ ≤ genCap p q (i, a) * p ^ a.val := Nat.mul_le_mul_right _ (h _).le
          _ = q * p ^ (s - 1) := by
            unfold genCap
            rw [mul_assoc, ← pow_add]
            exact congrArg (fun k => q * p ^ k) (Nat.sub_add_cancel (by omega))
    _ = _ := by simp [mul_assoc]
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.DualTransfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} {I J : Type}
lemma weight_wt (m : I × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m = (Finsupp.weight (genWeight p) m : ℝ) := by
  have : wt (σ := I) (s := s) p = fun i => (genWeight p i : ℝ) := by
    ext; simp [wt, genWeight]
  rw [this, Witt.weight_natCast]
lemma homog_wt_iff {K : Type*} [Field K] {g : WP I s K} {n : ℕ} :
    Homog (wt p) n g ↔ IsWeightedHomogeneous (genWeight p) g n := by
  simp [Homog, OnSupp, weight_wt, mem_support_iff, IsWeightedHomogeneous]
variable [Fintype I] [Fintype J] [Fact p.Prime] [NeZero s]
lemma image_isWeightedHomogeneous (A : I → J → ℤ) (j : J × Fin s) :
    IsWeightedHomogeneous (genWeight p) (image (K := ZMod p) p A j) (genWeight p j) := by
  apply homog_wt_iff.mp; simpa [genWeight, wt] using image_homog p A j
variable {A : I → J → ℤ} {D q : ℕ}
    (r : TriRetraction (s := s) (image (K := ZMod p) (s := s) p A) D q)
    (hD : (D : ℝ) < (p : ℝ) ^ s)
def transfer : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p) :=
  (wlower_perfect p hD).response.comp
    (r.L.dualMap.comp (wlower p).pair.flip)
lemma transfer_deg (g : WP J s (ZMod p)) : Deg (wt p) D (transfer r hD g) :=
  (wlower_perfect p hD).mem_response _
lemma pair_transfer (g : WP J s (ZMod p)) {u : WP I s (ZMod p)} (hu : Deg (wt p) D u) :
    (wlower p).pair u (transfer r hD g) = (wlower p).pair (r.L u) g :=
  (wlower_perfect p hD).apply_response _ hu
lemma ret_monomial_homog (m : I × Fin s →₀ ℕ) :
    Homog (wt p) (Finsupp.weight (wt p) m) (r.L (monomial m 1)) := by
  rw [weight_wt, homog_wt_iff]
  exact r.homog (isWeightedHomogeneous_monomial _ _ _ rfl)
lemma support_transfer (g : WP J s (ZMod p)) {m}
    (hm : m ∈ (transfer r hD g).support) :
    ∃ n ∈ g.support, Finsupp.weight (wt p) n = Finsupp.weight (wt p) m := by
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_lowers p).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  obtain ⟨k, hk, n, hn', e'⟩ := (wlower_lowers p).graded.detect_overlap hn
  exact ⟨n, hn', by rw [← e', ret_monomial_homog r m' _ hk, e]⟩
lemma transfer_one : transfer r hD 1 = 1 := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m
    rw [← constantCoeff_eq, ← (wlower p).pair_one,
      pair_transfer r hD _ (Deg.one (Nat.cast_nonneg D)), r.one, Action.pair_one]
    simp
  rw [coeff_one, if_neg (Ne.symm hm)]
  by_contra h
  obtain ⟨n, hn, e⟩ := support_transfer r hD 1 (mem_support_iff.mpr h)
  simp only [support_one, Finset.mem_singleton] at hn
  exact (slot_weight_ge_one p hm).not_gt (by rw [← e, hn, map_zero]; exact zero_lt_one)
lemma transfer_axis [DecidableEq I] (g : WP J s (ZMod p)) (i : I) :
    Deg (fun x => if x.1 = i then wt p x else 0)
      ((s : ℝ) * q * (p : ℝ) ^ (s - 1)) (transfer r hD g) := by
  intro m hm
  let v (j : I) : ℝ := if j = i then 1 else 0
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_scaled p v).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  have ec : Finsupp.weight (scaledWt p v) m' =
      (↑(∑ h : Fin s, m' (i, h) * p ^ h.val) : ℝ) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · rw [Fintype.sum_prod_type]
      simp [scaledWt, v, wt]
    · simp
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  rw [show (fun x : I × Fin s => if x.1 = i then wt p x else 0) =
    scaledWt p v from funext fun x => by simp [scaledWt, v], ← e, ec]
  suffices (∑ h : Fin s, m' (i, h) * p ^ h.val) ≤ s * q * p ^ (s - 1) by exact_mod_cast this
  by_contra! h
  exact hn (by
    rw [r.kill_channel i]
    · simp
    · simpa using h)
lemma pull_wlower_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    {m : ℕ} {u : WP I s (ZMod p)} (hu : IsWeightedHomogeneous (genWeight p) u m) :
    pull p A (wlower p u (transfer r hD g)) = wlower p (r.L u) g := by
  refine (wlower_perfect p hD).ext_monomial
    (pull_deg A ((wlower_lowers p).deg' (wt_nonneg p) _ (transfer_deg r hD g)))
    ((wlower_lowers p).deg' (wt_nonneg p) _ hg) ?_
  intro d _
  rw [pair_pull, ← Action.pair_mul, ← Action.pair_mul]
  let n := Finsupp.weight (genWeight p) d
  have hv : IsWeightedHomogeneous (genWeight p) (monomial d (1 : ZMod p)) n :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have h₁ := homog_wt_iff.mpr ((Homogeneous.aeval hv (image_isWeightedHomogeneous A)).mul hu)
  rcases le_or_gt (n + m) D with h | h
  · rw [pair_transfer r hD _ (h₁.deg.mono (by exact_mod_cast h)),
        r.aeval_mul (image_isWeightedHomogeneous A) hv hu h]
  · have h₂ := homog_wt_iff.mpr (hv.mul (r.homog hu))
    rw [(wlower_lowers p).graded.zero_of_deg_lt h₁ (transfer_deg r hD g) (by exact_mod_cast h),
        (wlower_lowers p).graded.zero_of_deg_lt h₂ hg (by exact_mod_cast h)]
lemma pull_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g) :
    pull p A (transfer r hD g) = g := by
  simpa [r.one] using pull_wlower_transfer r hD hg (isWeightedHomogeneous_one _ _)
lemma shift_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    (z : J → W p s (ZMod p)) :
    shift (encode A z) (transfer r hD g) = transfer r hD (shift z g) := by
  refine (wlower_perfect p hD).ext_monomial (Deg.shift (transfer_deg r hD g) _)
    (transfer_deg r hD _) ?_
  intro m hm
  rw [pair_transfer r hD _ (Deg.monomial hm), Action.pair_apply, Action.pair_apply,
    ← shift_wlower, ← shift_wlower, constantCoeff_shift, constantCoeff_shift,
    ← waeval_pull, pull_wlower_transfer r hD hg (isWeightedHomogeneous_monomial _ _ _ rfl)]
lemma jet_transfer {f g : WP J s (ZMod p)} (hf : Deg (wt p) D f) (hg : Deg (wt p) D g)
    {z : J → W p s (ZMod p)} {b : ℝ}
    (h : Jet z b f g) :
    Jet (encode A z) b (transfer r hD f) (transfer r hD g) := by
  rw [Jet, ← map_sub, shift_transfer r hD (hf.sub hg)]
  intro m hm
  obtain ⟨n, hn, e⟩ := support_transfer r hD _ hm
  exact (h _ hn).trans_eq e
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.RetractionExtend ===
section
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar.OpExtension
variable {I Ω K : Type*} [CommSemiring K]
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight tmul_mul_tmul)
variable (ι : I → Ω) (L : MvPolynomial I K →ₗ[K] MvPolynomial Ω K)
private def separate : (MvPolynomial Ω K) →ₐ[K] (MvPolynomial I K) ⊗[K] (MvPolynomial Ω K) :=
  aeval (Function.extend ι (fun i => (includeLeft : MvPolynomial I K →ₐ[K] MvPolynomial I K ⊗[K] MvPolynomial Ω K) (X i)) (fun j => (includeRight : MvPolynomial Ω K →ₐ[K] MvPolynomial I K ⊗[K] MvPolynomial Ω K) (X j)))
private lemma separate_rename (hι : Function.Injective ι) (g : (MvPolynomial I K)) :
    separate (K := K) ι (rename ι g) = g ⊗ₜ[K] (1 : (MvPolynomial Ω K)) := by
  have : (separate (K := K) ι).comp (rename ι) = includeLeft := by
    ext i : 1
    rw [AlgHom.comp_apply, rename_X, separate, aeval_X, hι.extend_apply]
  exact DFunLike.congr_fun this g
private lemma separate_outside {h : (MvPolynomial Ω K)} (hh : h ∈ supported K (Set.range ι)ᶜ) :
    separate (K := K) ι h = (1 : (MvPolynomial I K)) ⊗ₜ[K] h := by
  let e := rename (R := K) (Subtype.val : ↥((Set.range ι)ᶜ) → Ω)
  have : (separate ι).comp e = includeRight.comp e := by
    ext j : 1
    dsimp [e]
    rw [rename_X, separate, aeval_X, Function.extend_apply' _ _ _ j.property]
    rfl
  rw [supported_eq_range_rename] at hh
  obtain ⟨g, rfl⟩ := hh
  exact DFunLike.congr_fun this g
def extend (ι : I → Ω) (L : (MvPolynomial I K) →ₗ[K] (MvPolynomial Ω K)) : (MvPolynomial Ω K) →ₗ[K] (MvPolynomial Ω K) :=
  TensorProduct.lift ((LinearMap.mul K (MvPolynomial Ω K)).comp L) ∘ₗ (separate ι).toLinearMap
lemma extend_rename_mul (hι : Function.Injective ι) (g : (MvPolynomial I K))
    {h : (MvPolynomial Ω K)} (hh : h ∈ supported K (Set.range ι)ᶜ) :
    extend ι L (rename ι g * h) = L g * h := by
  rw [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_rename ι hι, separate_outside ι hh,
    tmul_mul_tmul, mul_one, one_mul, TensorProduct.lift.tmul]
  rfl
lemma extend_one (hι : Function.Injective ι) (hL : L 1 = 1) :
    extend ι L 1 = 1 := by
  simpa only [map_one, hL, mul_one] using extend_rename_mul ι L hι 1 (one_mem _)
lemma extend_mul_outside {h : (MvPolynomial Ω K)} (hh : h ∈ supported K (Set.range ι)ᶜ) (f : (MvPolynomial Ω K)) :
    extend ι L (h * f) = h * extend ι L f := by
  simp only [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_outside ι hh]
  induction separate (K := K) ι f with
  | zero => simp
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | tmul g q =>
    rw [tmul_mul_tmul, one_mul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact mul_left_comm (L g) h q
lemma extend_kill (hι : Function.Injective ι) {x : (MvPolynomial I K)}
    (hL : ∀ g, L (x * g) = 0) (f : (MvPolynomial Ω K)) :
    extend ι L (rename ι x * f) = 0 := by
  simp only [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_rename ι hι]
  induction separate (K := K) ι f with
  | zero => simp
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | tmul g q =>
    rw [tmul_mul_tmul, TensorProduct.lift.tmul]
    change L (x * g) * _ = _
    rw [hL, zero_mul]
variable {w : Ω → ℕ} {wi : I → ℕ} {s : ℕ}
private lemma separate_induction (hscale : ∀ i, w (ι i) = s * wi i)
    (P : (MvPolynomial Ω K) → ℕ → Prop)
    (zero : ∀ n, P 0 n)
    (add : ∀ f g n, P f n → P g n → P (f + g) n)
    (mul : ∀ (g : (MvPolynomial I K)) a (h : (MvPolynomial Ω K)) b, IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (rename ι g * h) (s * a + b))
    {f : (MvPolynomial Ω K)} {n : ℕ} (hf : IsWeightedHomogeneous w f n) :
    P f n := by
  suffices ∀ (g : (MvPolynomial I K)) a (h : (MvPolynomial Ω K)) b, IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (f * (rename ι g * h)) (n + (s * a + b)) from by
    simpa using this 1 0 1 0 (isWeightedHomogeneous_one K wi)
      (isWeightedHomogeneous_one K w) (one_mem _)
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => intros; rw [zero_mul]; exact zero _
  | add _ _ _ _ _ hp hq =>
    intro g a h b hg hh hs
    rw [add_mul]
    exact add _ _ _ (hp _ _ _ _ hg hh hs) (hq _ _ _ _ hg hh hs)
  | C k =>
    intro g a h b hg hh hs
    simpa only [map_mul, rename_C, mul_assoc, zero_add] using
      mul _ _ _ _ (hg.C_mul k) hh hs
  | mul_X _ _ x _ hp =>
    intro g a h b hg hh hs
    rw [mul_assoc, add_assoc]
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hx
      rw [hscale, ← add_assoc (s * _), ← mul_add, ← rename_X (f := ι) i,
        ← mul_assoc (rename ι (X i)), ← map_mul]
      exact hp _ _ _ _ ((isWeightedHomogeneous_X ..).mul hg) hh hs
    · have hm : X x ∈ supported K (Set.range ι)ᶜ :=
        Algebra.subset_adjoin ⟨_, hx, rfl⟩
      rw [mul_left_comm (X x), add_left_comm (w x)]
      exact hp _ _ _ _ hg ((isWeightedHomogeneous_X ..).mul hh) (mul_mem hm hs)
lemma extend_homog (hι : Function.Injective ι)
    (hscale : ∀ i, w (ι i) = s * wi i)
    (hL : ∀ {g a}, IsWeightedHomogeneous wi g a → IsWeightedHomogeneous w (L g) (s * a))
    {f : (MvPolynomial Ω K)} {n : ℕ} (hf : IsWeightedHomogeneous w f n) :
    IsWeightedHomogeneous w (extend ι L f) n := by
  refine separate_induction ι hscale
    (fun f n => IsWeightedHomogeneous w (extend ι L f) n) ?_ ?_ ?_ hf
  · intro; rw [map_zero]; exact isWeightedHomogeneous_zero ..
  · intro _ _ _ hp hq; rw [map_add]; exact hp.add hq
  · intro _ _ _ _ hg hh hs
    rw [extend_rename_mul ι L hι _ hs]
    exact (hL hg).mul hh
lemma extend_intertwines (hι : Function.Injective ι)
    (hscale : ∀ i, w (ι i) = s * wi i)
    {x : (MvPolynomial I K)} {y : (MvPolynomial Ω K)} {f : (MvPolynomial Ω K)} {n : ℕ} (hf : IsWeightedHomogeneous w f n)
    (hL : ∀ {g a}, IsWeightedHomogeneous wi g a → s * a ≤ n → L (x * g) = y * L g) :
    extend ι L (rename ι x * f) = y * extend ι L f := by
  refine separate_induction ι hscale
    (fun f m => m ≤ n → extend ι L (rename ι x * f) = y * extend ι L f)
    ?_ ?_ ?_ hf le_rfl
  · simp
  · intro _ _ _ hp hq hm
    rw [mul_add, map_add, hp hm, hq hm, map_add, mul_add]
  · intro _ _ _ _ hg _ hs hm
    rw [← mul_assoc, ← map_mul, extend_rename_mul ι L hι _ hs,
      extend_rename_mul ι L hι _ hs, hL hg (by omega), mul_assoc]
end OAI.NumberTheory.ABC.Polar.OpExtension
end

-- === MOD: OAI.NumberTheory.ABC.Polar.RetractionDigit ===
section
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar.Digit
variable {I J K : Type*} [CommSemiring K]
private def lo (t : ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· % t) (Nat.zero_mod t)
private def hi (t : ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· / t) (Nat.zero_div t)
private lemma split {t : ℕ} (ht : 0 < t) (d : I →₀ ℕ) :
    ∃ l h, (∀ i, l i < t) ∧ d = l + t • h :=
  ⟨lo t d, hi t d, fun _ => Nat.mod_lt _ ht, by
    ext i; simp [lo, hi, Nat.mod_add_div]⟩
variable (t : ℕ) (u : I → MvPolynomial J K)
  (L : MvPolynomial I K →ₗ[K] MvPolynomial J K)
def splice : MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K fun d =>
    aeval u (monomial (lo t d) (1 : K)) * expand t (L (monomial (hi t d) 1))
variable {t}
private lemma splice_monomial_one (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t) (h : I →₀ ℕ) :
    splice t u L (monomial (l + t • h) 1) =
      aeval u (monomial l (1 : K)) * expand t (L (monomial h 1)) := by
  have hlo : lo t (l + t • h) = l := by
    ext; simp [lo, Nat.mod_eq_of_lt (hl _)]
  have hhi : hi t (l + t • h) = h := by
    ext; simp [hi, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (hl _)]
  rw [show monomial (l + t • h) (1 : K) = basisMonomials I K (l + t • h)
    by rw [coe_basisMonomials]]
  rw [splice, Module.Basis.constr_basis, hlo, hhi]
private lemma splice_monomial (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t)
    (h : I →₀ ℕ) (c : K) :
    splice t u L (monomial (l + t • h) c) =
      aeval u (monomial l (1 : K)) * expand t (L (monomial h c)) := by
  have hscale (d : I →₀ ℕ) : monomial d c = c • monomial d (1 : K) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hscale, map_smul, splice_monomial_one u L ht hl,
    hscale h, map_smul, map_smul, mul_smul_comm]
lemma splice_mul_expand (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t)
    (g : MvPolynomial I K) :
    splice t u L (monomial l 1 * expand t g) =
      aeval u (monomial l (1 : K)) * expand t (L g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial h c =>
    rw [expand_monomial, monomial_mul, one_mul, splice_monomial u L ht hl]
  | add _ _ ha hb => simp only [map_add, mul_add, ha, hb]
lemma splice_one (ht : 0 < t) (hL : L 1 = 1) :
    splice t u L 1 = 1 := by
  have h0 : monomial (0 : I →₀ ℕ) (1 : K) = 1 := rfl
  simpa only [h0, hL, map_one, one_mul] using
    splice_mul_expand u L ht (l := 0) (fun _ => ht) 1
private lemma monomial_split (l h : I →₀ ℕ) (c : K) :
    monomial (l + t • h) c = monomial l 1 * expand t (monomial h c) := by
  rw [expand_monomial, monomial_mul, one_mul]
lemma splice_kill (ht : 0 < t) {f : MvPolynomial I K}
    (hL : ∀ g, L (f * g) = 0) (g : MvPolynomial I K) :
    splice t u L (expand t f * g) = 0 := by
  induction g using MvPolynomial.induction_on' with
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | monomial d c =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    rw [monomial_split, mul_left_comm, ← map_mul (expand t),
      splice_mul_expand u L ht hl, hL, map_zero, mul_zero]
variable {wI : I → ℕ} {wJ : J → ℕ}
private lemma expand_homog {g : MvPolynomial I K} {a : ℕ}
    (hg : IsWeightedHomogeneous wI g a) :
    IsWeightedHomogeneous wI (expand t g) (t * a) := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    rw [expand_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, hd, smul_eq_mul])
lemma splice_homog (ht : 0 < t) (hu : ∀ i, IsWeightedHomogeneous wJ (u i) (wI i))
    (hL : ∀ {f a}, IsWeightedHomogeneous wI f a → IsWeightedHomogeneous wJ (L f) a)
    {g : MvPolynomial I K} {b : ℕ} (hg : IsWeightedHomogeneous wI g b) :
    IsWeightedHomogeneous wJ (splice t u L g) b := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    rw [splice_monomial u L ht hl, ← hd, map_add, map_nsmul, smul_eq_mul]
    exact (Homogeneous.aeval (isWeightedHomogeneous_monomial _ _ _ rfl) hu).mul
      (expand_homog (hL (isWeightedHomogeneous_monomial _ _ _ rfl)))
private lemma low_carry {l : I →₀ ℕ} (hl : ∀ i, l i < t) (i : I) :
    (∀ k, (l + Finsupp.single i 1 : I →₀ ℕ) k < t) ∨
      ∃ l' : I →₀ ℕ, (∀ k, l' k < t) ∧
        l + Finsupp.single i 1 = l' + Finsupp.single i t := by
  classical
  by_cases h : l i + 1 < t
  · left
    intro k
    by_cases hk : k = i
    · simpa [hk] using h
    · simpa [Finsupp.single_eq_of_ne hk] using hl k
  · right
    have h' : l i + 1 = t := by have := hl i; omega
    refine ⟨l.erase i, ?_, ?_⟩
    · intro k; rw [Finsupp.erase_apply]; split <;> have := hl k <;> omega
    · ext k
      by_cases hk : k = i
      · simp [hk, h']
      · simp [Finsupp.single_eq_of_ne hk, hk]
lemma splice_X_mul (ht : 0 < t) {i : I} {j : J} (hu : u i = X j) {D : ℕ}
    (hL : ∀ {f a}, IsWeightedHomogeneous wI f a → wI i + a ≤ D →
      L (X i * f) = X j * L f)
    {g : MvPolynomial I K} {b : ℕ} (hg : IsWeightedHomogeneous wI g b)
    (hb : (wI i + b) / t ≤ D) :
    splice t u L (X i * g) = X j * splice t u L g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial d r hd =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    have hX : X i * monomial l (1 : K) = monomial (l + Finsupp.single i 1) 1 := by
      rw [monomial_add_single, pow_one, mul_comm]
    rw [monomial_split, splice_mul_expand u L ht hl, ← mul_assoc, ← mul_assoc,
      ← hu, ← aeval_X (R := K) u i, ← map_mul (aeval u), hX]
    rcases low_carry hl i with hlow | ⟨l', hl', he⟩
    · exact splice_mul_expand u L ht hlow _
    · have hw : wI i + Finsupp.weight wI h ≤ D := by
        apply le_trans _ hb
        rw [Nat.le_div_iff_mul_le ht, mul_comm, mul_add, ← hd, map_add, map_nsmul,
          smul_eq_mul, ← add_assoc]
        have hw := congrArg (Finsupp.weight wI) he
        simp only [map_add, Finsupp.weight_single, smul_eq_mul] at hw
        omega
      rw [he, monomial_add_single, ← expand_X, mul_assoc, ← map_mul (expand t),
        splice_mul_expand u L ht hl',
        hL (isWeightedHomogeneous_monomial _ _ _ rfl) hw,
        map_mul (expand t), expand_X, expand_X,
        map_mul (aeval u), map_pow, aeval_X, hu, mul_assoc]
end OAI.NumberTheory.ABC.Polar.Digit
end

-- === MOD: OAI.NumberTheory.ABC.Polar.RetractionDilate ===
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
variable {I J K : Type*} [Fintype I] [CommRing K]
lemma linForm_homog (A : I → J → K) (j : J) (w : ℕ) :
    IsWeightedHomogeneous (fun _ => w) (linForm A j) w :=
  IsWeightedHomogeneous.sum _ _ _ (fun _ _ => Homogeneous.smul (isWeightedHomogeneous_X ..) _)
namespace Split
open Sum
variable (A : I → J → K)
def π : MvPolynomial (I ⊕ J) K →ₐ[K] MvPolynomial I K :=
  aeval (Sum.elim X (linForm A))
lemma π_inr (j : J) : π A (X (inr j)) = linForm A j := by simp [π]
lemma π_inl (g : MvPolynomial I K) : π A (rename inl g) = g := by
  have : (π A).comp (rename inl) = .id _ _ := by ext; simp [π]
  exact DFunLike.congr_fun this g
lemma π_homog {w n : ℕ} {g : MvPolynomial (I ⊕ J) K}
    (hg : IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (π A g) n := by
  apply Homogeneous.aeval hg
  rintro (i | j)
  · exact isWeightedHomogeneous_X ..
  · exact linForm_homog ..
def error (j : J) : MvPolynomial (I ⊕ J) K :=
  X (inr j) - rename inl (linForm A j)
lemma π_error (j : J) : π A (error A j) = 0 := by rw [error, map_sub, π_inr, π_inl, sub_self]
variable [Fintype J] (b : J → I → K)
def ψ : MvPolynomial I K →ₐ[K] MvPolynomial (I ⊕ J) K :=
  aeval (fun i => X (inl i) + ∑ j, b j i • error A j)
lemma ψ_homog {w n : ℕ} {g : MvPolynomial I K}
    (hg : IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (ψ A b g) n := by
  apply Homogeneous.aeval hg
  intro i
  refine (isWeightedHomogeneous_X ..).add (IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_)
  exact Homogeneous.smul (Homogeneous.sub (isWeightedHomogeneous_X ..)
    (Homogeneous.rename (linForm_homog A j w) (fun _ => rfl))) _
lemma ψ_X (i : I) : ψ A b (X i) = X (inl i) + ∑ j, b j i • error A j :=
  aeval_X _ _
lemma π_ψ (g : MvPolynomial I K) : π A (ψ A b g) = g := by
  have : (π A).comp (ψ A b) = .id _ _ := by
    ext i : 1
    rw [AlgHom.comp_apply, ψ_X, map_add, map_sum]
    simp only [map_smul, π_error, smul_zero, Finset.sum_const_zero, add_zero]
    simp [π]
  exact DFunLike.congr_fun this g
lemma ψ_form [DecidableEq J]
    (hb : ∀ j k, ∑ i, b j i * A i k = if j = k then 1 else 0) (j : J) :
    ψ A b (linForm A j) = X (inr j) := by
  have hb' (k : J) : ∑ i, A i j * b k i = if k = j then 1 else 0 := by
    rw [← hb]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [linForm, map_sum]
  simp only [map_smul, ψ_X, smul_add, Finset.smul_sum, smul_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, hb', ite_smul, error, linForm]
end Split
open Split Sum
variable {p : ℕ} [Fact p.Prime]
private lemma expand_eq (k : ℕ) (f : MvPolynomial J (ZMod p)) :
    f ^ (p ^ k) = expand (p ^ k) f := by
  have h : iterateFrobenius (ZMod p) p k = RingHom.id _ := by exact Subsingleton.elim _ _
  rw [← map_iterateFrobenius_expand, h, map_id]
theorem LineRetraction.dilate [Fintype J] [DecidableEq J]
    {A : I → J → ZMod p} {d q : ℕ} (r : LineRetraction A d q)
    {b : J → I → ZMod p}
    (hb : ∀ j l, ∑ i, b j i * A i l = if j = l then 1 else 0)
    (k : ℕ) {D : ℕ} (hD : D / (p ^ k) ≤ d) :
    Nonempty (LineRetraction A D (q * p ^ k)) := by
  have ht : 0 < p ^ k := pow_pos (Fact.out (p := p.Prime)).pos _
  let L := r.L ∘ₗ (π A).toLinearMap
  let u : I ⊕ J → MvPolynomial J (ZMod p) := Sum.elim (fun _ => 0) X
  refine ⟨⟨Digit.splice (p ^ k) u L ∘ₗ (ψ A b).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change Digit.splice _ _ _ (ψ A b 1) = 1
    rw [map_one]
    apply Digit.splice_one u L ht
    change r.L (π A 1) = 1
    rw [map_one, r.one]
  · intro g n hg
    apply Digit.splice_homog u L ht _ _ (ψ_homog A b hg)
    · rintro (i | j)
      · exact isWeightedHomogeneous_zero ..
      · exact isWeightedHomogeneous_X ..
    · exact fun {_ _} hf => r.homog (π_homog A hf)
  · intro j g n hg hn
    change Digit.splice _ _ _ (ψ A b (linForm A j * g)) = _
    rw [map_mul (ψ A b), ψ_form A b hb]
    refine Digit.splice_X_mul u L ht rfl ?_ (ψ_homog A b hg)
      ((Nat.div_le_div_right hn).trans hD)
    intro f a hf ha
    change r.L (π A (X (inr j) * f)) = _
    rw [map_mul (π A), π_inr]
    exact r.intertwines j (π_homog A hf) ha
  · intro i g
    change Digit.splice _ _ _ (ψ A b (X i ^ (q * p ^ k) * g)) = 0
    rw [map_mul (ψ A b), pow_mul, map_pow (ψ A b), expand_eq]
    apply Digit.splice_kill u L ht
    intro h
    change r.L (π A (ψ A b (X i ^ q) * h)) = 0
    rw [map_mul (π A), π_ψ]
    exact r.kill i _
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.RetractionSlot ===
section
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
variable {I J Ω K : Type*} [CommRing K]
lemma supported_of_high_vars {w : Ω → ℕ} (hw : ∀ x, 0 < w x) {v : Set Ω}
    {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n)
    (hv : ∀ x ∈ v, n ≤ w x)
    (hc : ∀ x ∈ v, n = w x → g.coeff (Finsupp.single x 1) = 0) :
    g ∈ supported K vᶜ := by
  rw [mem_supported]
  intro x hx hxv
  obtain ⟨d, hd, hdx⟩ := (mem_vars_iff_mem_support x).mp hx
  obtain ⟨a, rfl⟩ : ∃ a, d = Finsupp.single x 1 + a :=
    exists_add_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hdx)))
  rw [mem_support_iff] at hd
  have h := hg hd
  rw [map_add, Finsupp.weight_single, one_smul] at h
  have h0 : Finsupp.weight w a = 0 := by have := hv x hxv; omega
  have ha : a = 0 := by
    have hw' := nonTorsionWeight_of (fun x => (hw x).ne')
    exact Finsupp.ext ((weightedDegree_eq_zero_iff hw').mp h0)
  rw [ha, add_zero] at hd
  exact hd (hc x hxv (by omega))
variable [Fintype I]
private lemma coeff_insert {ι : I → Ω} (hι : Function.Injective ι)
    (A : I → J → K) (i : I) (j : J) :
    (rename ι (linForm A j)).coeff (Finsupp.single (ι i) 1) = A i j := by
  classical
  simp [linForm, coeff_sum, coeff_smul, coeff_X, Finsupp.single_left_inj, hι.eq_iff]
structure SlotOp (ι : I → Ω) (w : Ω → ℕ) (s : ℕ)
    (A : I → J → K) (E : J → MvPolynomial Ω K) (D c : ℕ) where
  F : MvPolynomial Ω K →ₗ[K] MvPolynomial Ω K
  one : F 1 = 1
  homog {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n) :
    IsWeightedHomogeneous w (F g) n
  intertwines (j : J) {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n)
      (hD : s + n ≤ D) :
    F (E j * g) = rename ι (linForm A j) * F g
  kill (i : I) (g : MvPolynomial Ω K) : F (X (ι i) ^ c * g) = 0
  outside {h : MvPolynomial Ω K} (hh : h ∈ supported K (Set.range ι)ᶜ)
      (g : MvPolynomial Ω K) :
    F (h * g) = h * F g
open OpExtension
lemma slotOp_nonempty {ι : I → Ω} (hι : Function.Injective ι)
    {w : Ω → ℕ} (hw : ∀ x, 0 < w x) {s : ℕ} (hs : 0 < s)
    (hwι : ∀ i, w (ι i) = s)
    {A : I → J → K} {E : J → MvPolynomial Ω K}
    (hE : ∀ j, IsWeightedHomogeneous w (E j) s)
    (hA : ∀ i j, (E j).coeff (Finsupp.single (ι i) 1) = A i j)
    {D c : ℕ} (r : LineRetraction A (D / s) c) :
    Nonempty (SlotOp ι w s A E D c) := by
  let M (j) := rename ι (linForm A j)
  have hM (j) : IsWeightedHomogeneous w (M j) s :=
    Homogeneous.rename (linForm_homog A j s) hwι
  let e (j) := E j - M j
  have he (j) : IsWeightedHomogeneous w (e j) s := Homogeneous.sub (hE j) (hM j)
  have hout (j) : e j ∈ supported K (Set.range ι)ᶜ := by
    apply supported_of_high_vars hw (he j)
    · rintro _ ⟨i, rfl⟩; exact (hwι i).ge
    · rintro _ ⟨i, rfl⟩ _
      exact (coeff_sub _ _ _ _).trans (sub_eq_zero.mpr ((hA i j).trans
        (coeff_insert hι A i j).symm))
  let y (j) := M j - e j
  have hy (j) : IsWeightedHomogeneous w (y j) s := Homogeneous.sub (hM j) (he j)
  let L := (aeval y).toLinearMap ∘ₗ r.L
  have hscale (i) : w (ι i) = s * (fun _ : I => 1) i := by simp [hwι]
  refine ⟨⟨extend ι L, ?_, ?_, ?_, ?_, fun hh g => extend_mul_outside ι L hh g⟩⟩
  · apply extend_one ι L hι
    change aeval y (r.L 1) = _
    rw [r.one, map_one]
  · intro g n hg
    apply extend_homog ι L hι (wi := fun _ => 1) hscale _ hg
    intro f a hf
    have hre : IsWeightedHomogeneous (fun _ => s) (r.L f) (s * a) :=
      Homogeneous.reweight (r.homog hf) (AddMonoidHom.mulLeft s) (fun _ => (mul_one s).symm)
    exact Homogeneous.aeval hre hy
  · intro j g n hg hD
    have hlin : extend ι L (M j * g) = y j * extend ι L g := by
      apply extend_intertwines ι L hι (wi := fun _ => 1) hscale hg
      intro f a hf ha
      have hd : 1 + a ≤ D / s := (Nat.le_div_iff_mul_le hs).mpr (by
        rw [mul_comm, mul_add, mul_one]; omega)
      change aeval y (r.L _) = _
      rw [r.intertwines j hf hd, map_mul, aeval_X]
      rfl
    have heq : E j = M j + e j := (add_sub_cancel ..).symm
    have hye : y j + e j = M j := sub_add_cancel ..
    rw [heq, add_mul, map_add, hlin, extend_mul_outside ι L (hout j),
      ← add_mul, hye]
  · intro i g
    rw [← rename_X, ← map_pow]
    apply extend_kill ι L hι
    intro f
    change aeval y (r.L _) = _
    rw [r.kill, map_zero]
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.RetractionTriangular ===
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
namespace Triangular
variable {I J : Type} [Fintype I] {p s : ℕ}
def slot (h : Fin s) (i : I) : I × Fin s := (i, h)
variable (A : I → J → ZMod p)
def linear (x : J × Fin s) : (MvPolynomial (I × Fin s) (ZMod p)) :=
  rename (slot x.2) (linForm A x.1)
variable (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p))
def system (m : ℕ) (x : J × Fin s) : (MvPolynomial (I × Fin s) (ZMod p)) :=
  if x.2.val < m then E x else linear A x
structure PartialRetraction (D q m : ℕ) where
  L : (MvPolynomial (I × Fin s) (ZMod p)) →ₗ[ZMod p] (MvPolynomial (J × Fin s) (ZMod p))
  one : L 1 = 1
  homog {g : (MvPolynomial (I × Fin s) (ZMod p))} {n : ℕ} (hg : IsWeightedHomogeneous (genWeight p) g n) :
    IsWeightedHomogeneous (genWeight p) (L g) n
  intertwines (x : J × Fin s) {g : (MvPolynomial (I × Fin s) (ZMod p))} {n : ℕ}
      (hg : IsWeightedHomogeneous (genWeight p) g n)
      (hD : genWeight p x + n ≤ D) :
    L (system A E m x * g) = X x * L g
  kill (x : I × Fin s) (hx : x.2.val < m) (g : (MvPolynomial (I × Fin s) (ZMod p))) :
    L (X x ^ genCap p q x * g) = 0
lemma start [Fintype J] [DecidableEq J]
    {b : J → I → ZMod p}
    (hb : ∀ j k, ∑ i, b j i * A i k = if j = k then 1 else 0)
    (D q : ℕ) :
    Nonempty (PartialRetraction A E D q 0) := by
  let y (x : I × Fin s) : (MvPolynomial (J × Fin s) (ZMod p)) := ∑ j, b j x.1 • X (j, x.2)
  let φ : (MvPolynomial (I × Fin s) (ZMod p)) →ₐ[ZMod p] (MvPolynomial (J × Fin s) (ZMod p)) := aeval y
  have hφ (x : J × Fin s) : φ (linear A x) = X x := by
    rcases x with ⟨k, h⟩
    have hb' (j : J) : ∑ i, A i k * b j i = if j = k then 1 else 0 := by
      rw [← hb]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [linear, linForm, φ, map_sum, map_smul, rename_X, aeval_X, y, slot,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, hb', ite_smul]
  refine ⟨⟨φ.toLinearMap, φ.map_one, ?_, ?_, ?_⟩⟩
  · intro g n hg
    apply Homogeneous.aeval hg
    intro i
    exact IsWeightedHomogeneous.sum _ _ _ fun _ _ =>
      Homogeneous.smul (isWeightedHomogeneous_X ..) _
  · intro x g n _ _
    change φ (_ * g) = X x * φ g
    rw [system, if_neg (Nat.not_lt_zero _), map_mul, hφ]
  · intro x hx
    exact absurd hx (Nat.not_lt_zero _)
variable [Fact p.Prime]
omit [Fintype I] in
lemma outside_X (h : Fin s) (x : I × Fin s) (hx : x.2 ≠ h) :
    X x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  rw [X_mem_supported]
  rintro ⟨i, rfl⟩
  exact hx rfl
lemma outside_system
    (hE : ∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h : Fin s) (x : J × Fin s) (hx : x.2 ≠ h) :
    system A E h.val x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  unfold system
  split
  · rename_i hlt
    have hw (i : I) : genWeight p x < genWeight p (slot h i) :=
      Nat.pow_lt_pow_right (Fact.out (p := p.Prime)).one_lt hlt
    apply supported_of_high_vars _ (hE x)
    · rintro _ ⟨i, rfl⟩; exact (hw i).le
    · rintro _ ⟨i, rfl⟩ heq; exact absurd heq (hw i).ne
    · intro; exact pow_pos (Fact.out (p := p.Prime)).pos _
  · simp only [linear, linForm, map_sum, map_smul, rename_X]
    exact sum_mem fun i _ => (supported _ _).smul_mem (outside_X h (slot x.2 i) hx) _
lemma step {D q : ℕ}
    (hE : ∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h : Fin s) (r : PartialRetraction A E D q h.val)
    (op : SlotOp (slot h) (genWeight p) (p ^ h.val)
      A (fun j => E (j, h)) D (q * p ^ (s - 1 - h.val))) :
    Nonempty (PartialRetraction A E D q (h.val + 1)) := by
  refine ⟨⟨r.L ∘ₗ op.F, ?_, ?_, ?_, ?_⟩⟩
  · rw [LinearMap.comp_apply, op.one, r.one]
  · exact fun hg => r.homog (op.homog hg)
  · intro x g n hg hD
    suffices op.F (system A E (h.val + 1) x * g) = system A E h.val x * op.F g from by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, this,
        r.intertwines x (op.homog hg) hD]
    by_cases hx : x.2 = h
    · rcases x with ⟨j, h'⟩
      change h' = h at hx
      subst h'
      rw [system, if_pos (Nat.lt_succ_self _), system, if_neg (Nat.lt_irrefl _)]
      exact op.intertwines j hg hD
    · have hiff : x.2.val < h.val + 1 ↔ x.2.val < h.val := by omega
      have heq : system A E (h.val + 1) x = system A E h.val x := by
        simp only [system, hiff]
      rw [heq]
      exact op.outside (outside_system A E hE h x hx) g
  · intro x hx g
    rw [LinearMap.comp_apply]
    by_cases hxe : x.2 = h
    · rcases x with ⟨i, h'⟩
      change h' = h at hxe
      subst h'
      change r.L (op.F (X (slot h i) ^ (q * _) * g)) = 0
      rw [op.kill i g, map_zero]
    · rw [op.outside (pow_mem (outside_X h x hxe) _)]
      exact r.kill x (by omega) _
omit [Fact p.Prime] in
lemma finish {D q : ℕ} (r : PartialRetraction A E D q s) :
    Nonempty (TriRetraction E D q) := by
  refine ⟨⟨r.L, r.one, r.homog, ?_, fun x => r.kill x x.2.isLt⟩⟩
  intro x g n hg hD
  simpa only [system, if_pos x.2.isLt] using r.intertwines x hg hD
end Triangular
theorem triRetraction_theorem : TriRetractionStatement := by
  intro I J _ _ _ p s d q D _ A b E hb hE hA r hD
  have build (m : ℕ) (hm : m ≤ s) :
      Nonempty (Triangular.PartialRetraction A E D q m) := by
    induction m with
    | zero => exact Triangular.start A E hb D q
    | succ m ih =>
      obtain ⟨r'⟩ := ih (by omega)
      let h : Fin s := ⟨m, hm⟩
      have hd : D / p ^ h.val / p ^ (s - 1 - h.val) ≤ d := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le
          (show h.val ≤ s - 1 by omega)]
        exact hD
      obtain ⟨rh⟩ := r.dilate hb _ hd
      have hι : Function.Injective (Triangular.slot (I := I) h) :=
        fun _ _ he => congrArg Prod.fst he
      have hp := (Fact.out (p := p.Prime)).pos
      have hw : ∀ x : I × Fin s, 0 < genWeight p x := fun _ => pow_pos hp _
      obtain ⟨op⟩ := slotOp_nonempty hι hw (pow_pos hp h.val) (fun _ => rfl)
        (fun j => hE (j, h)) (fun i j => hA i j h) rh
      exact Triangular.step A E hE h r' op
  obtain ⟨r'⟩ := build s le_rfl
  exact Triangular.finish A E r'
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearStatement ===
section
section
namespace OAI.NumberTheory.ABC.Polar
open Fintype Filter
def LineRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq J]
    {A : I → J → ℤ}, Moments A →
    ∀ {q : ℕ}, 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∃ b : J → I → ZMod p, ∀ j l,
        ∑ i, b j i * (A i l : ZMod p) = if j = l then 1 else 0) ∧
      Nonempty (LineRetraction (fun i j ↦ (A i j : ZMod p)) (card I * q / 10000) q)
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearCube ===
section
section
namespace OAI.NumberTheory.ABC.Polar.Cube
variable {I J M : Type*}
def Pure [Zero M] (d : ℕ) (v : Finset I → M) : Prop :=
  ∀ s, s.card ≠ d → v s = 0
variable [DecidableEq I] [AddCommGroup M]
def lower (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then 0 else v (insert i s)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp
def raise (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then v (s.erase i) else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp
lemma lower_apply (i : I) (v : Finset I → M) (s) :
    lower i v s = if i ∈ s then 0 else v (insert i s) :=
  rfl
lemma raise_apply (i : I) (v : Finset I → M) (s) :
    raise i v s = if i ∈ s then v (s.erase i) else 0 :=
  rfl
lemma lower_comm (i k : I) (v : Finset I → M) :
    lower i (lower k v) = lower k (lower i v) := by
  by_cases he : i = k
  · subst k; rfl
  ext s
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ s <;>
    simp [lower_apply, hi, hk, he, Ne.symm he, Finset.insert_comm]
lemma lower_raise_comm {i k : I} (h : i ≠ k) (v : Finset I → M) :
    lower i (raise k v) = raise k (lower i v) := by
  ext s
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ s <;>
    simp [lower_apply, raise_apply, hi, hk, h, h.symm, Finset.mem_erase,
      Finset.erase_insert_of_ne h]
lemma commutator (i : I) (v : Finset I → M) (s : Finset I) :
    lower i (raise i v) s - raise i (lower i v) s =
    (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  by_cases hi : i ∈ s
  · simp [lower_apply, raise_apply, hi, Finset.insert_erase hi]
  · simp [lower_apply, raise_apply, hi, Finset.erase_insert hi]
variable [Fintype I]
def down (A : I → J → ℤ) (j : J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i, A i j • lower i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]
def up (A : I → J → ℤ) (j : J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i, A i j • raise i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]
variable (A : I → J → ℤ)
lemma down_apply (j : J) (v : Finset I → M) :
    down A j v = ∑ i, A i j • lower i v := rfl
lemma up_apply (j : J) (v : Finset I → M) :
    up A j v = ∑ i, A i j • raise i v := rfl
lemma down_apply_apply (j : J) (v : Finset I → M) (s : Finset I) :
    down A j v s = ∑ i, A i j • (if i ∈ s then 0 else v (insert i s)) := by
  simp [down_apply, Finset.sum_apply, lower_apply]
lemma up_apply_apply (j : J) (v : Finset I → M) (s : Finset I) :
    up A j v s = ∑ i, A i j • (if i ∈ s then v (s.erase i) else 0) := by
  simp [up_apply, Finset.sum_apply, raise_apply]
lemma map_down {N H : Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f : H) (j : J) (v : Finset I → M) (s : Finset I) :
    f (down A j v s) = down A j (fun t ↦ f (v t)) s := by
  simp [down_apply_apply, apply_ite f]
lemma map_up {N H : Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f : H) (j : J) (v : Finset I → M) (s : Finset I) :
    f (up A j v s) = up A j (fun t ↦ f (v t)) s := by
  simp [up_apply_apply]
lemma down_congr (j : J) (s : Finset I) {v w : Finset I → M}
    (h : ∀ t, t.card = s.card + 1 → v t = w t) :
    down A j v s = down A j w s := by
  rw [down_apply_apply, down_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  · rfl
  · rename_i hi
    rw [h _ (Finset.card_insert_of_notMem hi)]
lemma down_zero (j : J) (s : Finset I) {v : Finset I → M}
    (h : ∀ t, t.card = s.card + 1 → v t = 0) :
    down A j v s = 0 := by
  rw [down_congr A j s (w := 0) h, map_zero, Pi.zero_apply]
lemma pure_down {d : ℕ} (j : J) {v : Finset I → M} (h : Pure (d + 1) v) :
    Pure d (down A j v) :=
  fun s hs ↦ down_zero A j s fun t ht ↦ h t (by omega)
lemma pure_up {d : ℕ} (j : J) {v : Finset I → M} (h : Pure d v) :
    Pure (d + 1) (up A j v) := by
  intro s hs
  rw [up_apply_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split
  · rename_i hi
    have hcard := Finset.card_erase_add_one hi
    rw [h _ (by omega), smul_zero]
  · exact smul_zero _
lemma down_comm (j l : J) (v : Finset I → M) :
    down A j (down A l v) = down A l (down A j v) := by
  simp only [down_apply, map_sum, map_zsmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lower_comm, smul_comm]
lemma down_raise (j : J) (i : I) (v : Finset I → M) (s : Finset I) :
    down A j (raise i v) s - raise i (down A j v) s =
      A i j • (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  simp only [down_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← smul_sub, commutator]
  · intro k _ hk
    rw [lower_raise_comm hk, sub_self]
lemma down_up (j l : J) (v : Finset I → M) (s : Finset I) :
    down A j (up A l v) s - up A l (down A j v) s =
      ∑ i, A i l • A i j • (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  simp only [up_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, down_raise]
end OAI.NumberTheory.ABC.Polar.Cube
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearLaplacian ===
section
namespace OAI.NumberTheory.ABC.Polar.Cube
open Fintype
variable {I J : Type*} [Fintype I] [DecidableEq I]
private theorem raise_adjoint (i : I) (v w : Finset I → ℝ) :
    v ⬝ᵥ raise i w = lower i v ⬝ᵥ w := by
  simp only [dotProduct, raise_apply, lower_apply, ite_mul, mul_ite, mul_zero, zero_mul]
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  refine Finset.sum_bij' (fun s _ ↦ s.erase i) (fun s _ ↦ insert i s)
    (by simp) (by simp) ?_ ?_ ?_
  · exact fun _ hs ↦ Finset.insert_erase (Finset.mem_filter.mp hs).2
  · exact fun _ hs ↦ Finset.erase_insert (Finset.mem_filter.mp hs).2
  · intro s hs
    rw [Finset.insert_erase (Finset.mem_filter.mp hs).2]
variable (A : I → J → ℤ)
private theorem up_adjoint (j : J) (v w : Finset I → ℝ) :
    v ⬝ᵥ up A j w = down A j v ⬝ᵥ w := by
  simp only [up_apply, down_apply, dotProduct_sum, sum_dotProduct, dotProduct_smul,
    smul_dotProduct, raise_adjoint]
variable [Fintype J]
private noncomputable def Q (s : Finset I) (v : J → ℝ) : ℝ :=
  ∑ i, (if i ∈ s then (-1 : ℤ) else 1) • (∑ j, (A i j : ℝ) * v j) ^ 2
private theorem Q_zero (s : Finset I) : Q A s 0 = 0 := by simp [Q]
private theorem sum_Q (y : J → Finset I → ℝ) :
    ∑ s, Q A s (fun j ↦ y j s) =
      ∑ j, ∑ l, y j ⬝ᵥ (down A j (up A l (y l)) - up A l (down A j (y l))) := by
  unfold dotProduct
  simp only [Pi.sub_apply, down_up]
  simp_rw [Finset.mul_sum]
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  unfold Q
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pow_two, Finset.sum_mul_sum, Finset.smul_sum, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ac_rfl
private theorem laplacian (y : J → Finset I → ℝ)
    (hc : ∀ j l, down A j (y l) = down A l (y j)) :
    ∑ j, y j ⬝ᵥ down A j (∑ l, up A l (y l)) =
      (∑ s, Q A s (fun j ↦ y j s)) +
      ∑ j, ∑ l, down A l (y j) ⬝ᵥ down A l (y j) := by
  rw [sum_Q]
  simp only [map_sum, dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dotProduct_sub, up_adjoint, hc j l, sub_add_cancel]
private theorem Q_pos [Nonempty I] (h : Moments A) (s : Finset I)
    (hs : 100 * s.card ≤ card I) (v : J → ℝ) (hv : v ≠ 0) :
    0 < Q A s v := by
  let b := ∑ j, v j ^ 2
  let x i := ∑ j, (A i j : ℝ) * v j
  have hb : 0 < b := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hz
      exact hv (funext hz)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  have hsum :
      (10 * b * ∑ i, x i ^ 2) - (∑ i, x i ^ 4) -
        (∑ i, if i ∈ s then 100 * b ^ 2 else (0 : ℝ)) ≤
      10 * b * Q A s v := by
    change _ ≤ 10 * b * ∑ i, (if i ∈ s then (-1 : ℤ) else 1) • x i ^ 2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    conv => rhs; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split
    · rw [neg_smul, one_smul]
      linear_combination sq_nonneg (10 * b - x i ^ 2)
    · rw [one_smul]
      linear_combination sq_nonneg (x i ^ 2)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, show (∑ i, x i ^ 2) = card I * b from h.second v] at hsum
  have hcard : 100 * (s.card : ℝ) ≤ card I := by exact_mod_cast hs
  have h4 : (∑ i, x i ^ 4) ≤ 3 * (card I : ℝ) * b ^ 2 := h.fourth v
  apply pos_of_mul_pos_right _ (show 0 ≤ 10 * b by positivity)
  have hp : 0 < 6 * (card I : ℝ) * b ^ 2 := by positivity
  linear_combination hsum + h4 + b ^ 2 * hcard + hp
theorem harmonic [Nonempty I] (h : Moments A) {d : ℕ} (hd : 100 * d ≤ card I)
    (y : J → Finset I → ℝ) (hy : ∀ j, Pure d (y j))
    (hc : ∀ j l, down A j (y l) = down A l (y j))
    (hz : ∀ j, down A j (∑ l, up A l (y l)) = 0) : y = 0 := by
  let z (s : Finset I) : J → ℝ := fun j ↦ y j s
  have pos (s) (hs : z s ≠ 0) : 0 < Q A s (z s) := by
    have hs' : s.card = d := by
      by_contra hne
      exact hs (funext fun j ↦ hy j s hne)
    exact Q_pos A h s (hs'.symm ▸ hd) (z s) hs
  have nn (s) : 0 ≤ Q A s (z s) := by
    by_cases hs : z s = 0
    · rw [hs, Q_zero]
    · exact (pos s hs).le
  funext j s
  by_contra hne
  have hpos : 0 < ∑ t, Q A t (z t) := Finset.sum_pos' (fun t _ ↦ nn t)
    ⟨s, Finset.mem_univ s, pos s (fun h0 ↦ hne (congrFun h0 j))⟩
  suffices 0 < ∑ j, y j ⬝ᵥ down A j (∑ l, up A l (y l)) by
    simp [hz] at this
  rw [laplacian A y hc]
  exact add_pos_of_pos_of_nonneg hpos (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
end OAI.NumberTheory.ABC.Polar.Cube
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearPotential ===
section
namespace OAI.NumberTheory.ABC.Polar.Cube
variable {I J M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M]
variable (A : I → J → ℤ)
private def closed [Module ℚ M] (d : ℕ) : Submodule ℚ (J → Finset I → M) where
  carrier := {y | (∀ j, Pure d (y j)) ∧ (∀ j l, down A j (y l) = down A l (y j))}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hx j s hs, hy j s hs]
    · intro j l
      simp [hx' j l, hy' j l]
  smul_mem' := by
    rintro q y ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hy j s hs]
    · intro j l
      simp [map_rat_smul, hy' j l]
variable [Fintype J]
private def divergence : (J → Finset I → M) →+ (Finset I → M) where
  toFun y := ∑ l, up A l (y l)
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]
private lemma pure_divergence {d : ℕ} {y : J → Finset I → M} (hy : ∀ j, Pure d (y j)) :
    Pure (d + 1) (divergence A y) := by
  intro s hs
  change (∑ l, up A l (y l)) s = 0
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l _ ↦ pure_up A l (hy l) s hs
private lemma map_divergence {N : Type*} [AddCommGroup N] (f : M →+ N)
    (y : J → Finset I → M) (s : Finset I) :
    f (divergence A y s) = divergence A (fun l t ↦ f (y l t)) s := by
  simp [divergence, Finset.sum_apply, map_up]
private def lap : (J → Finset I → M) →+ (J → Finset I → M) where
  toFun y j := down A j (divergence A y)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp
variable [Module ℚ M]
private lemma closed_lap {d : ℕ} (y : J → Finset I → M) (hy : y ∈ closed A d) :
    lap A y ∈ closed A d :=
  ⟨fun j ↦ pure_down A j (pure_divergence A hy.1), fun j l ↦ down_comm A j l _⟩
variable [Nonempty I]
private lemma injective_lap (h : Moments A) {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    (y : J → Finset I → M) (hy : y ∈ closed A d) (hz : lap A y = 0) : y = 0 := by
  funext j s
  change y j s = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  let f : M →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp φ.toAddMonoidHom
  let x l t := f (y l t)
  have hx : x = 0 := by
    apply harmonic A h hd
    · intro l t ht
      exact show f (y l t) = 0 from (congrArg f (hy.1 l t ht)).trans (map_zero _)
    · intro i l
      funext t
      dsimp only [x]
      rw [← map_down, ← map_down, hy.2]
    · intro i
      funext t
      change down A i (divergence A x) t = 0
      have hdiv : divergence A x = fun u ↦ f (divergence A y u) :=
        funext fun _ ↦ (map_divergence A f y _).symm
      rw [hdiv, ← map_down]
      change f (lap A y i t) = 0
      rw [hz]
      exact map_zero _
  exact (Rat.castHom ℝ).injective (by rw [map_zero]; exact congrFun (congrFun hx j) s)
theorem potential [FiniteDimensional ℚ M] (h : Moments A)
    {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    (y : J → Finset I → M) (hp : ∀ j, Pure d (y j))
    (hc : ∀ j l, down A j (y l) = down A l (y j)) :
    ∃ v, Pure (d + 1) v ∧ ∀ j, down A j v = y j := by
  let S := closed (M := M) A d
  let T : S →ₗ[ℚ] S := (lap A).toRatLinearMap.restrict (closed_lap A)
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (injective_lap A h hd x.val x.property (congrArg Subtype.val hx))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj ⟨y, hp, hc⟩
  exact ⟨divergence A x.val, pure_divergence A x.property.1,
    fun j ↦ congrFun (congrArg Subtype.val hx) j⟩
end OAI.NumberTheory.ABC.Polar.Cube
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearRecurrence ===
section
namespace OAI.NumberTheory.ABC.Polar.Cube
open MvPolynomial
variable {I J : Type*} [Fintype I] [DecidableEq I]
structure Solves {K : Type*} [CommRing K] (A : I → J → ℤ) (D : ℕ)
    (w : Finset I → MvPolynomial J K) : Prop where
  homog (s : Finset I) : (w s).IsHomogeneous s.card
  equation (j : J) (s : Finset I) (hs : s.card < D) : down A j w s = X j * w s
variable [Nonempty I] [Fintype J] {A : I → J → ℤ}
private theorem nextLayer (h : Moments A) {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    {w : Finset I → MvPolynomial J ℚ} (hw : Solves A d w) :
    ∃ v : Finset I → MvPolynomial J ℚ,
      (∀ s, (v s).IsHomogeneous (d + 1)) ∧
      (∀ j s, s.card = d → down A j v s = X j * w s) := by
  let H := homogeneousSubmodule J ℚ (d + 1)
  have : FiniteDimensional ℚ H := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  let u j (s : Finset I) := if s.card = d then X j * w s else 0
  have hu j s : (u j s).IsHomogeneous (d + 1) := by
    dsimp only [u]
    split
    · rename_i hs
      rw [add_comm, ← hs]
      exact (isHomogeneous_X ℚ j).mul (hw.homog s)
    · exact isHomogeneous_zero ..
  let y (j : J) (s : Finset I) : H := ⟨u j s, hu j s⟩
  have hyp (j : J) : Pure d (y j) := fun _ hs ↦ Subtype.ext (if_neg hs)
  have hy (j l : J) (s : Finset I) (hs : s.card + 1 = d) :
      H.subtype (down A j (y l) s) = X l * (X j * w s) := by
    rw [map_down, ← hw.equation j s (by omega)]
    change down A j (u l) s = AddMonoidHom.mulLeft (X l) (down A j w s)
    rw [map_down]
    exact down_congr A j s fun _ ht ↦ if_pos (ht.trans hs)
  have hyc (j l : J) : down A j (y l) = down A l (y j) := by
    funext s
    by_cases hs : s.card + 1 = d
    · apply H.subtype_injective
      rw [hy j l s hs, hy l j s hs, mul_left_comm]
    · rw [down_zero A j s (fun _ ht ↦ hyp l _ (ht.symm ▸ hs)),
          down_zero A l s (fun _ ht ↦ hyp j _ (ht.symm ▸ hs))]
  obtain ⟨v, _, hv⟩ := potential A h hd y hyp hyc
  refine ⟨fun s ↦ H.subtype (v s), fun s ↦ (v s).property, ?_⟩
  intro j s hs
  rw [← map_down, hv]
  exact if_pos hs
theorem recurrence_rat (h : Moments A) (D : ℕ) (hD : 100 * D ≤ Fintype.card I) :
    ∃ w : Finset I → MvPolynomial J ℚ, Solves A D w ∧ w ∅ = 1 := by
  induction D with
  | zero =>
    refine ⟨fun s ↦ if s.card = 0 then 1 else 0, ⟨?_, by simp⟩, if_pos rfl⟩
    intro s
    split
    · rename_i hs
      rw [hs]
      exact isHomogeneous_one ..
    · exact isHomogeneous_zero ..
  | succ d ih =>
    have hd : 100 * d ≤ Fintype.card I := by omega
    obtain ⟨w, hw, hw0⟩ := ih hd
    obtain ⟨v, hvh, hv⟩ := nextLayer h hd hw
    let r (s : Finset I) := if s.card = d + 1 then v s else w s
    refine ⟨r, ⟨?_, ?_⟩, by simp [r, hw0]⟩
    · intro s
      dsimp only [r]
      split
      · rename_i hs
        rw [hs]
        exact hvh s
      · exact hw.homog s
    · intro j s hs
      rw [show r s = w s from if_neg (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
      · rw [← hw.equation j s hs]
        exact down_congr A j s fun _ ht ↦ if_neg (by omega)
      · rw [← hv j s hs]
        exact down_congr A j s fun _ ht ↦ if_pos (by omega)
end OAI.NumberTheory.ABC.Polar.Cube
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearReduction ===
section
namespace OAI.NumberTheory.ABC.Polar.Cube
open MvPolynomial
variable {I J : Type*} [Fintype I] [DecidableEq I] {A : I → J → ℤ} {D : ℕ}
section
variable {K L : Type*} [CommRing K] [CommRing L] {w : Finset I → MvPolynomial J K}
private lemma Solves.scale (hw : Solves A D w) (a : K) :
    Solves A D (fun s ↦ C a * w s) where
  homog s := (hw.homog s).C_mul _
  equation j s hs := by
    have h := map_down A (AddMonoidHom.mulLeft (C a)) j w s
    rw [hw.equation j s hs] at h
    exact h.symm.trans (mul_left_comm _ _ _)
private lemma Solves.reduce (hw : Solves A D w) (f : K →+* L) :
    Solves A D (fun s ↦ map f (w s)) where
  homog s := (hw.homog s).map f
  equation j s hs := by
    rw [← map_down, hw.equation j s hs, _root_.map_mul, map_X]
private lemma Solves.reflect {f : K →+* L} (hf : Function.Injective f)
    (hw : Solves A D (fun s ↦ map f (w s))) :
    Solves A D w where
  homog s := IsHomogeneous.of_map hf (hw.homog s)
  equation j s hs := by
    apply map_injective f hf
    rw [map_down, hw.equation j s hs, _root_.map_mul, map_X]
end
private lemma clear {T : Type*} [Finite T] (w : T → MvPolynomial J ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ v : T → MvPolynomial J ℤ,
      (fun s ↦ map (algebraMap ℤ ℚ) (v s)) = (fun s ↦ C (d : ℚ) * w s) := by
  letI := MvPolynomial.algebraMvPolynomial (R := ℤ) (S := ℚ) (σ := J)
  obtain ⟨⟨_, d, hd, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((nonZeroDivisors ℤ).map (C (σ := J))) w
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  have hh (s) : ∃ b, map (algebraMap ℤ ℚ) b = C (d : ℚ) * w s := by
    obtain ⟨b, hb⟩ := h s
    change algebraMap _ _ b = C d • w s at hb
    rw [Algebra.smul_def, MvPolynomial.algebraMap_def, map_C] at hb
    exact ⟨b, hb⟩
  choose v hv using hh
  exact ⟨v, funext hv⟩
open Filter
theorem recurrence_mod [Nonempty I] [Fintype J] (h : Moments A)
    (D : ℕ) (hD : 100 * D ≤ Fintype.card I) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∃ w : Finset I → MvPolynomial J (ZMod p), Solves A D w ∧ w ∅ = 1 := by
  obtain ⟨w, hw, hw0⟩ := recurrence_rat h D hD
  obtain ⟨d, hd, v, heq⟩ := clear w
  have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  have hv : Solves A D v := by
    apply Solves.reflect hinj
    rw [heq]
    exact hw.scale d
  have hv0 : v ∅ = C d := by
    apply map_injective _ hinj
    rw [map_C]
    exact (congrFun heq ∅).trans (by rw [hw0, mul_one]; rfl)
  filter_upwards [eventually_gt_atTop d.natAbs] with p hp
  intro _
  have hdp : (d : ZMod p) ≠ 0 := by
    intro hz
    have hdiv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz)
    rw [Int.natAbs_natCast] at hdiv
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdiv).not_gt hp
  refine ⟨_, (hv.reduce (algebraMap ℤ (ZMod p))).scale (d : ZMod p)⁻¹, ?_⟩
  rw [hv0, map_C, ← _root_.map_mul]
  change C ((d : ZMod p)⁻¹ * (d : ZMod p)) = _
  simp [hdp]
end OAI.NumberTheory.ABC.Polar.Cube
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearSquare ===
section
namespace OAI.NumberTheory.ABC.Polar.Cube
open MvPolynomial
noncomputable section
variable {I J K : Type*} [Fintype I] [CommRing K]
private def val (w : Finset I → MvPolynomial J K) (m : I →₀ ℕ) : MvPolynomial J K :=
  if ∀ i, m i ≤ 1 then w m.support else 0
private def extend (w : Finset I → MvPolynomial J K) :
    MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K (val w)
section Basis
variable (w : Finset I → MvPolynomial J K)
private theorem extend_monomial (m : I →₀ ℕ) (a : K) :
    extend w (monomial m a) = a • val w m := by
  have he : monomial m a = a • basisMonomials I K m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [he, map_smul, extend, Module.Basis.constr_basis]
private theorem extend_one : extend w 1 = w ∅ := by
  rw [show (1 : MvPolynomial I K) = monomial 0 1 from rfl, extend_monomial]
  simp [val]
private theorem extend_kill (i : I) (g : MvPolynomial I K) :
    extend w (X i ^ 2 * g) = 0 := by
  induction g using induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial m a =>
    have h : ¬ ∀ j, (m + Finsupp.single i 2 : I →₀ ℕ) j ≤ 1 := by
      intro h
      specialize h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h
      omega
    rw [mul_comm, ← monomial_add_single, extend_monomial, val, if_neg h, smul_zero]
variable [DecidableEq I]
private theorem val_succ (i : I) (m : I →₀ ℕ) :
    val w (m + Finsupp.single i 1) = if ∀ k, m k ≤ 1 then
      (if i ∈ m.support then 0 else w (insert i m.support)) else 0 := by
  have h : (∀ k, (m + Finsupp.single i 1 : I →₀ ℕ) k ≤ 1) ↔ (∀ k, m k ≤ 1) ∧ i ∉ m.support := by
    simp only [Finsupp.add_apply, Finsupp.mem_support_iff, not_not]
    constructor
    · intro h
      refine ⟨fun k ↦ le_trans (Nat.le_add_right ..) (h k), ?_⟩
      simpa using h i
    · rintro ⟨h, hi⟩ k
      by_cases hik : i = k
      · subst k; simp [hi]
      · simpa [Finsupp.single_apply, hik] using h k
  simp only [val, h, ite_and]
  rw [Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero]
  simp
end Basis
omit [Fintype I] in
private theorem card_eq {m : I →₀ ℕ} (hm : ∀ i, m i ≤ 1) :
    m.support.card = Finsupp.weight (fun _ ↦ (1 : ℕ)) m := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have h : m i = 1 := le_antisymm (hm i)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  rw [h, one_smul]
variable [DecidableEq I] {A : I → J → ℤ} {D : ℕ} {w : Finset I → MvPolynomial J K}
private theorem extend_homog (hw : Solves A D w) {g : MvPolynomial I K} {d : ℕ}
    (hg : IsWeightedHomogeneous (fun _ ↦ 1) g d) :
    IsWeightedHomogeneous (fun _ ↦ 1) (extend w g) d := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial m a hm =>
    rw [extend_monomial]
    apply Homogeneous.smul
    unfold val
    split
    · rename_i hs
      rw [← hm, ← card_eq hs]
      exact hw.homog _
    · exact isWeightedHomogeneous_zero ..
private theorem val_equation (hw : Solves A D w) (j : J) (m : I →₀ ℕ)
    (hm : Finsupp.weight (fun _ ↦ (1 : ℕ)) m < D) :
    ∑ i, A i j • val w (m + Finsupp.single i 1) = X j * val w m := by
  simp only [val_succ]
  conv => rhs; unfold val
  by_cases hs : ∀ i, m i ≤ 1
  · simp only [if_pos hs]
    rw [← down_apply_apply, hw.equation j _ (by rwa [card_eq hs])]
  · simp only [if_neg hs, smul_zero, mul_zero, Finset.sum_const_zero]
private theorem extend_intertwines (hw : Solves A D w)
    (j : J) {g : MvPolynomial I K} {d : ℕ}
    (hg : IsWeightedHomogeneous (fun _ ↦ 1) g d)
    (hd : 1 + d ≤ D) :
    extend w (linForm (fun i j ↦ (A i j : K)) j * g) = X j * extend w g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial m a hm =>
    rw [linForm, Finset.sum_mul, map_sum]
    rw [extend_monomial, mul_smul_comm, ← val_equation hw j m (by omega),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, map_smul, Int.cast_smul_eq_zsmul, smul_comm a,
      mul_comm, ← pow_one (X i : MvPolynomial I K), ← monomial_add_single,
      extend_monomial]
theorem square (hw : Solves A D w) (hw0 : w ∅ = 1) :
    Nonempty (LineRetraction (fun i j ↦ (A i j : K)) D 2) :=
  ⟨{ L := extend w
     one := (extend_one w).trans hw0
     homog := extend_homog hw
     intertwines := extend_intertwines hw
     kill := extend_kill w }⟩
end
end OAI.NumberTheory.ABC.Polar.Cube
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearFold ===
section
namespace OAI.NumberTheory.ABC.Polar
private lemma sum_pow_mem {T R : Type*} [CommSemiring R] (I : Ideal R)
    (x : T → R) (hx : ∀ t, x t ^ 2 ∈ I) (s : Finset T) :
    (∑ t ∈ s, x t) ^ (s.card + 1) ∈ I := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.card_insert_of_notMem ht]
    exact I.add_pow_mem_of_pow_mem_of_le (hx t) ih (by omega)
private def annihilator {R S : Type*} [CommSemiring R] [AddCommMonoid S]
    (L : R →+ S) : Ideal R where
  carrier := {x | ∀ y, L (x * y) = 0}
  zero_mem' y := by rw [zero_mul, map_zero]
  add_mem' := by
    intro x x' hx hx' y
    rw [add_mul, map_add, hx, hx', add_zero]
  smul_mem' := by
    intro r x hx y
    rw [smul_eq_mul, mul_comm r, mul_assoc, hx]
open MvPolynomial
variable {T I J K : Type*} [Fintype T] [Fintype I] [CommSemiring K]
theorem foldRetraction (A : I → J → K) {D q : ℕ}
    (r : LineRetraction (fun i : T × I ↦ A i.2) D 2)
    (hq : q = Fintype.card T + 1) :
    Nonempty (LineRetraction A D q) := by
  let Y (i : I) : MvPolynomial (T × I) K := ∑ t, X (t, i)
  have hY (i) : IsWeightedHomogeneous (fun _ ↦ (1 : ℕ)) (Y i) 1 :=
    IsWeightedHomogeneous.sum _ _ _ fun t _ ↦
      isWeightedHomogeneous_X K (fun _ ↦ 1) (t, i)
  refine ⟨⟨r.L.comp (aeval Y).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change r.L (aeval Y 1) = _
    rw [_root_.map_one, r.one]
  · intro g d hg
    exact r.homog (Homogeneous.aeval hg hY)
  · intro j g d hg hd
    have he : aeval Y (linForm A j) = linForm (fun i : T × I ↦ A i.2) j := by
      simp only [linForm, map_sum, map_smul, aeval_X, Y, Finset.smul_sum]
      rw [Fintype.sum_prod_type_right]
    change r.L (aeval Y (linForm A j * g)) = _
    rw [map_mul (aeval Y), he]
    exact r.intertwines j (Homogeneous.aeval hg hY) hd
  · intro i g
    change r.L (aeval Y (X i ^ q * g)) = 0
    rw [map_mul (aeval Y), map_pow, aeval_X, hq]
    let B := annihilator r.L.toAddMonoidHom
    have hmem := sum_pow_mem B (fun t ↦ X (t, i)) (fun t ↦ r.kill (t, i)) Finset.univ
    exact hmem _
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.Linear ===
section
namespace OAI.NumberTheory.ABC.Polar
open Fintype Filter
section Inverse
variable {I J : Type*} [Fintype I] [Fintype J] {A : I → J → ℤ}
private lemma polar_aux {f : I → ℝ} {g : I → ℝ} {v w : J → ℝ} {c : ℝ}
    (hfg : ∑ i, (f i + g i) ^ 2 = c * ∑ j, (v j + w j) ^ 2)
    (hf : ∑ i, f i ^ 2 = c * ∑ j, v j ^ 2)
    (hg : ∑ i, g i ^ 2 = c * ∑ j, w j ^ 2) :
    ∑ i, f i * g i = c * ∑ j, v j * w j := by
  simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at hfg
  linear_combination hfg / 2 - hf / 2 - hg / 2
private lemma mixed (h : Moments A) (v w : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) * (∑ j, (A i j : ℝ) * w j) =
    (card I : ℝ) * ∑ j, v j * w j := by
  refine polar_aux ?_ (h.second v) (h.second w)
  simpa only [mul_add, Finset.sum_add_distrib] using h.second (fun j ↦ v j + w j)
variable [DecidableEq J]
private lemma orthogonal (h : Moments A) (j l : J) :
    ∑ i, A i j * A i l = (card I : ℤ) * if j = l then 1 else 0 := by
  apply (Int.cast_injective (α := ℝ))
  simpa [eq_comm (a := l) (b := j)] using
    mixed h (fun k ↦ if k = j then 1 else 0) (fun k ↦ if k = l then 1 else 0)
private lemma inverse [Nonempty I] (h : Moments A) (p : ℕ) [Fact p.Prime] (hp : card I < p) :
    ∃ b : J → I → ZMod p, ∀ j l,
      ∑ i, b j i * (A i l : ZMod p) = if j = l then 1 else 0 := by
  have hi : (card I : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp
      (fun hd ↦ hp.not_ge (Nat.le_of_dvd Fintype.card_pos hd))
  refine ⟨fun j i ↦ (card I : ZMod p)⁻¹ * A i j, fun j l ↦ ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [inv_mul_eq_iff_eq_mul₀ hi]
  simpa using congrArg (fun n : ℤ ↦ (n : ZMod p)) (orthogonal h j l)
end Inverse
theorem lineRetraction : LineRetractionStatement := by
  intro I J _ _ _ _ A h q hq
  classical
  let D := card I * q / 10000
  let T := Fin (q - 1)
  have : Nonempty T := ⟨⟨0, by omega⟩⟩
  have ht : q = card T + 1 := by
    rw [show card T = q - 1 from Fintype.card_fin _]
    omega
  have hD : 100 * D ≤ card (T × I) := by
    rw [card_prod]
    have hq' : q ≤ card T * 2 := by omega
    have hb : card I * q ≤ card T * card I * 2 :=
      calc
        _ ≤ card I * (card T * 2) := Nat.mul_le_mul_left _ hq'
        _ = _ := by ac_rfl
    unfold D
    omega
  filter_upwards [Cube.recurrence_mod h.replicate D hD,
    eventually_gt_atTop (card I)] with p hp hi
  intro _
  refine ⟨inverse h p hi, ?_⟩
  obtain ⟨w, hw, hw0⟩ := hp
  obtain ⟨r⟩ := Cube.square hw hw0
  exact foldRetraction _ r ht
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar ===
section
section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt Filter Fintype
theorem polar : PolarStatement := by
  intro I J _ _ _ _ A s q hA hs hq
  classical
  filter_upwards [lineRetraction hA hq, eventually_gt_atTop (card I * q)] with p hp hb
  intro hp'
  let : NeZero s := ⟨hs.ne'⟩
  obtain ⟨⟨b, hb'⟩, ⟨r⟩⟩ := hp
  let D := card I * q * p ^ (s - 1) / 10000
  have hpow : 0 < p ^ (s - 1) := pow_pos hp'.out.pos _
  have hdiv : D / p ^ (s - 1) ≤ card I * q / 10000 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_div_mul_right _ _ hpow]
  obtain ⟨r'⟩ := triRetraction_theorem hb' (image_isWeightedHomogeneous A)
    (image_coeff p A) r hdiv
  have hD : (D : ℝ) < (p : ℝ) ^ s := by
    have h : D < p ^ s :=
      calc D ≤ card I * q * p ^ (s - 1) := Nat.div_le_self _ _
           _ < p * p ^ (s - 1) := Nat.mul_lt_mul_of_pos_right hb hpow
           _ = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
    exact_mod_cast h
  have hdeg (f : WP J s (ZMod p))
      (h : Deg (wt p) ((card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000) f) :
      Deg (wt p) D f := by
    intro m hm
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp (h m hm)
    rw [weight_wt] at this ⊢
    rw [Nat.cast_le, Nat.le_div_iff_mul_le (by decide : 0 < 10000)]
    exact_mod_cast this
  exact ⟨{
    T := transfer r' hD
    one := transfer_one r' hD
    deg := transfer_axis r' hD
    jet := fun hf hg h => jet_transfer r' hD (hdeg _ hf) (hdeg _ hg) h
  }⟩
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.MatchedScales ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open HorizontalPacket NumberField OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt Real Filter OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Assembly (Fits)
variable {σ : Scale} {d T q : ℕ}
private theorem degree [Fact OAI.JR._milestoneProp_6] (f : Fits σ T q) :
    σ.Cstar * T ≤ σ.n * (q : ℝ) / 10000 := by
  have hS := σ.S_pos
  have h : σ.Cstar * (2 * σ.gamma) ≤ 1 / 10000 := by
    unfold Scale.Cstar Scale.gamma
    field_simp
    linarith [σ.hS]
  calc
    _ ≤ σ.Cstar * (2 * σ.gamma * σ.n * q) :=
      mul_le_mul_of_nonneg_left f.hi ((Fact.out (p := OAI.JR._milestoneProp_6)) σ).le
    _ = σ.Cstar * (2 * σ.gamma) * (σ.n * (q : ℝ)) := by ring
    _ ≤ (1 / 10000) * (σ.n * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring
private theorem radius (hd : d ≤ σ.S) (f : Fits σ T q) :
    (σ.a + σ.beta * (4 * (d : ℝ)^2)) * σ.n * q ≤ σ.rho * T := by
  have hS := σ.S_pos
  have h₁ : σ.a + σ.beta * (4 * (d : ℝ)^2) ≤
      σ.a + σ.beta * (4 * σ.S^2) := by
    have := σ.beta_pos
    gcongr
  have h₂ : σ.a + σ.beta * (4 * σ.S^2) ≤ σ.rho * σ.gamma := by
    unfold Scale.a Scale.beta Scale.rho Scale.gamma
    field_simp
    nlinarith [σ.hS]
  calc
    _ ≤ σ.rho * σ.gamma * σ.n * q := by
      gcongr
      exact h₁.trans h₂
    _ = σ.rho * (σ.gamma * σ.n * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f.lo σ.rho_pos.le
variable {s : ℕ} [NeZero s] {S : Shape d s}
theorem packet_aspect {p : ℕ} [Fact p.Prime] [NeZero d] {P : Packet (Reduct d s p) p}
    (hd : d ≤ σ.S) (strong : Supports S P σ.a q) :
    log (Fintype.card P.V) ≤ σ.S^5 + log (Fintype.card P.B) := by
  have hV : 0 < (Fintype.card P.V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB : 0 < (Fintype.card P.B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS := σ.S_pos
  have ha := σ.a_pos
  have hs : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have bound : log (8 * (d : ℝ)^2 / σ.a) ≤ σ.S^2 := by
    calc
      _ ≤ log (σ.S^10) := by
        apply log_le_log (by positivity)
        rw [div_eq_mul_one_div, σ.inv_a]
        calc
          _ ≤ 8 * σ.S^2 * σ.S^7 := by gcongr
          _ = 8 * σ.S^9 := by ring
          _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
      _ = 10 * log σ.S := by rw [log_pow]; norm_num
      _ ≤ 10 * σ.S^1 := by rw [pow_one]; linarith [log_le_sub_one_of_pos hS]
      _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
  apply le_trans (log_le_log hV strong.dim)
  rw [log_mul (by positivity) hB.ne', log_pow, Nat.cast_pow]
  gcongr
  calc
    _ ≤ (d : ℝ)^3 * σ.S^2 := by
      exact mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ σ.S^3 * σ.S^2 := by gcongr
    _ = _ := by ring
theorem packet_size {P : Families d s} (strong : P.Strong S σ.a q) :
    ∃ e : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Fintype.card (P p).V ≤ p^e := by
  use (d + 1) * d^3
  filter_upwards [eventually_ge_atTop (4 * d^2 * q + 1)] with p hp
  intro inst
  apply (strong p).pop.trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ' p d]
  calc
    _ ≤ (4 * d^2 * q + 1) * p^d := by
      rw [add_mul, one_mul]
      gcongr
      exact one_le_pow₀ (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ hp
theorem masked_decode [Fact OAI.JR._milestoneProp_6] [NeZero d] {Axis K M : Type} [Fintype Axis] [Field K] [NumberField K]
    {A : Fin σ.n → Axis → ℤ} {z : Fin σ.N → Axis → 𝓞 K}
    {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s}
    (mom : Polar.Moments A) (expr : ∀ i j, y i j = ∑ x, (A j x : 𝓞 K) * z i x)
    (hd : d ≤ σ.S) (f : Fits σ T q)
    (robust : ∀ (p : ℕ) [Fact p.Prime], Robust (P p) σ.a q)
    (mask : M → G d (𝓞 K)) (probes : ProbeData K σ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* W p s (ZMod p)),
      Certified σ s z T probes red →
      HasDecode σ.beta (fun i l => (probes.probe i l).map (W.base.comp red)) probes.first
        (P p).π (fun i j m => (P p).F (Unitriangular.map red (mask m * central d (y i j)))) := by
  filter_upwards [Polar.polar mom (NeZero.pos s) f.two_le_q] with p hp
  intro inst red cert
  simp_rw [map_mul, map_central, expr, map_sum, map_mul, map_intCast]
  intro target m
  obtain ⟨pol⟩ := @hp inst
  rw [Fintype.card_fin] at pol
  exact robust p pol cert (by positivity) (by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (degree f) (by positivity))
    σ.beta_pos.le
    (mul_le_mul_of_nonneg_right (radius hd f) (by positivity))
    target (fun j => Unitriangular.map red (mask (m j)))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.ErrorBounds ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Cost NumberField HorizontalPacket AlgebraicTransport Filter
open OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_mul)
open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker
theorem split_of_leaks {ι I G' : Type} [Fintype ι] {p n : ℕ} [Fact p.Prime]
    {lam κ B : ℝ} {P : Packet G' p}
    {x y : ι → G'} {z : I → Fin n → ι → G'}
    {R : Matrix ι ι (ZMod p)} {S : I → Fin n → Matrix ι ι (ZMod p)}
    (h : Leaks P x y R (Real.exp (-lam * B)))
    (k : ∀ i j, Leaks P y (z i j) (S i j) (Real.exp (-κ * B))) :
    HasSplit lam κ B (fun i j => discrepancy (P.F ∘ x) (P.F ∘ z i j) (S i j * R)) := by
  intro j
  let δ := discrepancy (P.F ∘ x) (P.F ∘ y) R
  let δ' (i : I) := discrepancy (P.F ∘ y) (P.F ∘ z i j) (S i j)
  let L (i : I) := S i j ⊗ₖ (1 : Matrix P.V P.V (ZMod p))
  refine ⟨(fun i => L i * δ),
    (fun i => δ' i * (R ⊗ₖ (1 : Matrix P.B P.B (ZMod p)))),
    fun i => discrepancy_mul _ (P.F ∘ y) _ _ _, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    change LowRank _ (vcat L * δ)
    exact LowRank.mul_left h _
  · intro i
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact LowRank.mul_right (k i j) _
variable {d s q : ℕ} [NeZero d] [NeZero s] {K : Type} [Field K] {σ : Scale}
    {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s}
theorem Network.split (net : Network σ H y P q) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* W p s (ZMod p)),
      HasSplit σ.lam σ.kappa σ.B
        (fun i j => discrepancy
          ((P p).F ∘ (fun x => Unitriangular.map red (net.start (net.minus x))))
          ((P p).F ∘ (fun x => Unitriangular.map red (net.hub (net.plus x) * central d (y i j))))
          ((net.leg i j * net.via).map (W.base.comp red))) := by
  filter_upwards [net.via_good.eventually_leaks, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (net.leg_good i j).eventually_leaks] with p hv hl
  intro inst red
  have h := hv red
  have k := fun i j => hl i j red
  simp only [Matrix.map_mul]
  exact split_of_leaks h k
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Incompatibility ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt NumberField
open HorizontalPacket Filter Real OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Assembly (Fits)
variable {σ : Scale} {K : Type} [Field K] [NumberField K]
section Height
open Asymptotics
private theorem eventual_bound (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      |h₀| * (1 + u * log T + u * log T + v * log T) ≤ T := by
  have a := isLittleO_log_id_atTop.const_mul_left (u : ℝ)
  have b := isLittleO_log_id_atTop.const_mul_left (v : ℝ)
  have c := isLittleO_const_id_atTop (1 : ℝ)
  have h := ((((c.add a).add a).add b).const_mul_left |h₀|).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T hT
  exact le_trans (le_abs_self _) (by simpa using hT)
private theorem log_bound {m T e : ℕ} (hm : 0 < m) (h : m ≤ T ^ e) :
    log m ≤ e * log T := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)
private theorem tall (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ d : TransportPrice.Data K σ,
      Fintype.card d.Row ≤ T ^ u → Fintype.card d.Col ≤ T ^ u →
      Fintype.card d.D ≤ T ^ v → (∀ i, T ≤ d.h i) →
      d.Tall h₀ := by
  filter_upwards [eventual_bound h₀ u v] with T hT
  intro d hr hc hD hh i
  apply le_trans _ (hT.trans (hh i))
  have hr₀ : 0 ≤ log (Fintype.card d.Row) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hc₀ : 0 ≤ log (Fintype.card d.Col) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hD₀ : 0 ≤ log (Fintype.card d.D) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  gcongr
  · exact le_abs_self _
  · exact log_bound Fintype.card_pos hr
  · exact log_bound Fintype.card_pos hc
  · exact log_bound Fintype.card_pos hD
end Height
variable {s d : ℕ} [NeZero s] [NeZero d] {Axis : Type} [Fintype Axis]
  {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K}
  {A : Fin σ.n → Axis → ℤ} {z : Fin σ.N → Axis → 𝓞 K}
  {shape : Shape d s}
section
variable {T q : ℕ} {P : Families d s}
  (net : Network σ H y P q) (fit : Fits σ T q)
  (probes : ProbeData K σ) (scaled : ∀ i, probes.h i = T * H i) (hH : ∀ i, 1 ≤ H i)
open Classical in
private def build : TransportPrice.Data K σ where
  toProbeData := probes
  D := net.D
  Minus := net.Minus
  Plus := net.Plus
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := net.minus_log
  size_plus := net.plus_log
  R i j := net.leg i j * net.via
  det_ne i j := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (net.leg_good i j).det_ne net.via_good.det_ne
  small i j y' x v := by
    refine (((net.leg_good i j).row.mul net.via_good.row).entry_le v y' x).trans ?_
    rw [scaled, exp_le_exp]
    apply (net.cheap i).trans
    have := σ.n_pos
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = σ.zeta * (σ.gamma * σ.n * q * H i) := by ring
      _ ≤ _ := by
        gcongr
        · exact σ.zeta_pos.le
        · exact zero_le_one.trans (hH i)
        · exact fit.lo
private theorem decodable [Fact OAI.JR._milestoneProp_6]
    (hd : d ≤ σ.S)
    (mom : Polar.Moments A) (expr : ∀ i j, y i j = ∑ x, (A j x : 𝓞 K) * z i x)
    (strong : P.Strong shape σ.a q)
    (robust : ∀ (p : ℕ) [Fact p.Prime], Robust (P p) σ.a q)
    (certs : ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
      Certified σ s z T probes red) :
    (build net fit probes scaled hH).Decodable := by
  obtain ⟨e, size⟩ := packet_size strong
  have decode := masked_decode mom expr hd fit robust net.hub probes
  refine ⟨e, (certs.and_eventually (size.and (decode.and net.split))).mono ?_⟩
  rintro p ⟨⟨inst, red, cert⟩, sz, dec, split⟩
  let witness : (build net fit probes scaled hH).Residue p := {
    red := W.base.comp red
    V := (P p).V
    B := (P p).B
    aspect := packet_aspect hd (strong p)
    «π» := (P p).π
    Fminus := fun m => (P p).F (Unitriangular.map red (net.start m))
    Fplus := fun i j m => (P p).F (Unitriangular.map red (net.hub m * central d (y i j)))
    proj_minus := fun _ => (P p).left_inv _
    proj_plus := fun _ _ _ => (P p).left_inv _
    split := split red
    decode := dec red cert }
  exact ⟨inst, witness, sz⟩
end
theorem clash [Fact OAI.JR._milestoneProp_6] (price : TransportPrice.NoTransport) (pack : HorizontalPacket.RobustPacketExistence)
    (hs : 2 ≤ s) (hd : d ≤ σ.S) (hH : ∀ i, 1 ≤ H i)
    (mom : Polar.Moments A) (expr : ∀ i j, y i j = ∑ x, (A j x : 𝓞 K) * z i x)
    (conn : Connected σ H y shape) :
    ¬ GivesProbes σ s z H := by
  obtain ⟨h₀, price⟩ := price σ
  obtain ⟨e, nets⟩ := conn
  have packets := pack shape hs σ.a σ.a_pos σ.a_le
  have joint := Assembly.eventually_fit σ (packets.and nets)
  rintro ⟨u, probes⟩
  obtain ⟨T, ⟨d', hd', hr, hc, certs⟩, ⟨q, fit, ⟨P, strong, robust⟩, make⟩, high⟩ :=
    (probes.and_eventually (joint.and (tall (K := K) (σ := σ) h₀ u (2 * e)))).exists
  obtain ⟨net, sz⟩ := make P strong
  refine price K _ ?_ (decodable net fit d' hd' hH hd mom expr strong robust certs)
  refine high _ hr hc ?_ ?_
  · rw [pow_mul]
    exact sz.trans (Nat.pow_le_pow_left fit.q_le e)
  · intro i
    change (T : ℝ) ≤ d'.h i
    rw [hd']
    exact le_mul_of_one_le_right (by positivity) (hH i)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Extension ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open NumberField MvPolynomial Encoding
open scoped nonZeroDivisors
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
private theorem extend (f : 𝓞 L →+* 𝓞 K) :
    ∃ g : L →+* K, ∀ x : 𝓞 L, g x = f x := by
  let h := (algebraMap (𝓞 K) K).comp f
  have hh : ∀ x : Algebra.algebraMapSubmonoid (𝓞 L) ℤ⁰, IsUnit (h x) := by
    rintro ⟨x, hx⟩
    change IsUnit (h x)
    obtain ⟨n, hn, rfl⟩ := hx
    rw [eq_intCast, map_intCast]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn))
  exact ⟨IsLocalization.lift hh, IsLocalization.lift_eq hh⟩
theorem encoded_map {s r : ℕ} {y : 𝓞 L} {J B : ℝ} (hy : Encoded s r y J B)
    (f : 𝓞 L →+* 𝓞 K) : Encoded s r (f y) J B := by
  obtain ⟨g, hg⟩ := extend f
  obtain ⟨D, hs, H, hl, hu, p, hd, hn, a, ha, hj⟩ := hy
  refine ⟨D, hs, H, hl, hu, p, hd, hn, fun i => g (a i), ?_, ?_⟩
  · intro i
    obtain ⟨b, c, hc, e, arch⟩ := ha i
    refine ⟨f b, f c, ?_, ?_, ?_⟩
    · have h : (c : L) ≠ 0 := fun he => hc (Subtype.ext he)
      have hf : (f c : K) ≠ 0 := by rw [← hg]; exact (map_ne_zero g).mpr h
      exact fun he => hf (by rw [he]; rfl)
    · rw [← hg, ← hg, ← map_mul, e]
    · intro v
      let w := InfinitePlace.mk (v.embedding.comp g)
      rw [← hg, ← hg, ← v.norm_embedding_eq, ← v.norm_embedding_eq]
      exact arch w
  · intro α hα
    rw [Subsingleton.elim (Int.castRingHom K) (g.comp (Int.castRingHom L)),
      ← hg, ← map_eval₂Hom, hj α hα]
    split <;> simp
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.SignedSums ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open Encoding Real NumberField
private theorem signed_house {L Axis : Type} [Field L] [NumberField L] [Fintype Axis]
    {B : ℝ} {z : Axis → 𝓞 L} {α : Axis → ℤ}
    (hc : Fintype.card Axis ≤ B) (ha : ∀ x, |α x| = 1)
    (hz : ∀ x (v : InfinitePlace L), v (z x : L) ≤ exp (2 * B)) (v : InfinitePlace L) :
    v (((∑ x, (α x : 𝓞 L) * z x : 𝓞 L) : L)) ≤ exp (3 * B) := by
  rw [← v.norm_embedding_eq]
  change ‖(v.embedding.comp (algebraMap (𝓞 L) L)) _‖ ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ _x : Axis, exp (2 * B) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, ← Int.cast_abs, ha,
        Int.cast_one, one_mul]
      exact (v.norm_embedding_eq _).le.trans (hz x v)
    _ = (Fintype.card Axis : ℝ) * exp (2 * B) := by simp
    _ ≤ exp B * exp (2 * B) :=
      mul_le_mul_of_nonneg_right (hc.trans (by linarith [add_one_le_exp B])) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring
private theorem bump {L : Type} [Field L] [NumberField L]
    {s r : ℕ} {y : 𝓞 L} {J A B : ℝ} (e : Encoded s r y J A) (h : A ≤ B) :
    Encoded s r y J B := by
  obtain ⟨D, hs, H, hl, hu, p, hd, hn, rest⟩ := e
  exact ⟨D, hs, H, hl, hu.trans h, p, hd, hn.trans (by gcongr), rest⟩
theorem light [Fact OAI.JR._milestoneProp_2] (h : Encoding.ConstantJetBound) {s : ℕ} (hs : 2 ≤ s) {u : ℝ} (hu : 0 < u) :
    ∃ r : ℕ, 0 < r ∧
    ∀ (k : ℝ), 0 < k → ∀ (Axis : Type) [Fintype Axis] [Nonempty Axis],
      ∃ C : ℝ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
        (f : 𝓞 L →+* 𝓞 K) (y : Axis → 𝓞 L) (z : Axis → 𝓞 K) (H : ℝ),
        (∀ x, f (y x) = z x) →
        (∀ x (v : InfinitePlace L), v (y x : L) ≤ exp (2 * H / k)) →
        C * cost u L ≤ H →
        1 ≤ H / k ∧
          ∀ α : Axis → ℤ, (∀ x, |α x| = 1) →
            Encoded s r (∑ x, (α x : 𝓞 K) * z x) (3 * (H / k)) (H / k) := by
  obtain ⟨r, hr, A, hA, encode⟩ := h s hs u hu
  refine ⟨r, hr, ?_⟩
  intro k hk Axis _ _
  let n : ℝ := Fintype.card Axis
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := Axis)
  refine ⟨(A + n) * k, ?_⟩
  intro K L _ _ _ _ f y z H e house hh
  have cost₁ : 1 ≤ cost u L := (Fact.out (p := OAI.JR._milestoneProp_2)) L hu.le
  have hb : (A + n) * cost u L ≤ H / k := by
    rwa [le_div_iff₀ hk, mul_right_comm]
  have ha : A * cost u L ≤ H / k :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by linarith)) (by positivity)) hb
  have hc : n ≤ H / k :=
    (show n ≤ A + n by linarith).trans
      ((le_mul_of_one_le_right (by positivity) cost₁).trans hb)
  refine ⟨hn.trans hc, ?_⟩
  intro α hα
  simp_rw [← e, ← map_intCast f, ← map_mul, ← map_sum]
  apply encoded_map
  apply bump _ ha
  exact encode L _ _ (by linarith)
    (signed_house hc hα (by rwa [← mul_div_assoc]))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Synchronization ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket AlgebraicTransport Real Filter
open OAI.NumberTheory.ABC.Transport (EvenFibers)
variable {d s : ℕ} [NeZero s] {K : Type} [Field K]
def Served (shape : Shape d s) (a : ℝ)
    {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → G d (𝓞 K)) (y : κ → G d (𝓞 K))
    (fee : ℕ → ℝ) (ℓ : ℝ) : Prop :=
  ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong shape a q →
    ∃ D ≤ q ^ e, Shuttle K P x y (fee q) ℓ D
theorem connect [NeZero d]
    {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K}
    {shape : Shape d s}
    {Minus Plus : Type} [Fintype Minus] [Fintype Plus] [Nonempty Minus] [Nonempty Plus]
    {start : Minus → G d (𝓞 K)} {hub : Plus → G d (𝓞 K)}
    {feeStart : ℕ → ℝ} {feeHub : Fin σ.N → ℕ → ℝ}
    (h₁ : Served shape σ.a start hub feeStart (exp (-σ.lam * σ.B)))
    (h₂ : ∀ i j, Served shape σ.a hub (fun x => hub x * central d (y i j))
      (feeHub i) (exp (-σ.kappa * σ.B)))
    (budget₁ : log (Fintype.card Minus) ≤ σ.B)
    (budget₂ : log (Fintype.card Plus) ≤ σ.cmask * σ.B)
    (budget : ∀ i q, feeHub i q + feeStart q ≤ σ.zeta * σ.gamma / 4 * q * H i) :
    Connected σ H y shape := by
  obtain ⟨e₀, h₁⟩ := h₁
  choose e he using fun ij : Fin σ.N × Fin σ.n => h₂ ij.1 ij.2
  refine ⟨e₀ + ∑ ij, e ij, ?_⟩
  filter_upwards [h₁, eventually_all.mpr he] with q h₁ he P hp
  obtain ⟨d₀, le₀, sh₀⟩ := h₁ P hp
  choose len le sh using fun ij => he ij P hp
  let D := d₀ * ∏ ij, len ij
  have hD : 0 < D := mul_pos sh₀.pos (Finset.prod_pos fun ij _ => (sh ij).pos)
  have : NeZero D := ⟨hD.ne'⟩
  have dv : d₀ ∣ Fintype.card (Fin D) := by rw [Fintype.card_fin]; exact dvd_mul_right ..
  have dl (ij) : len ij ∣ Fintype.card (Fin D) := by
    rw [Fintype.card_fin]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ ij)) _
  obtain ⟨minus, hm⟩ := EvenFibers.exists_of_dvd (sh₀.left.trans dv)
  obtain ⟨plus, hp⟩ := EvenFibers.exists_of_dvd (sh₀.right.trans dv)
  obtain ⟨via, hv⟩ := (sh₀.ride dv hm hp).forward
  choose leg hl using fun i j => ((sh (i, j)).ride (dl (i, j)) hp hp).forward
  refine ⟨{
    D := Fin D
    Minus, Plus, minus, plus, start, hub, via, leg
    minus_even := hm
    plus_even := hp
    minus_log := budget₁
    plus_log := budget₂
    feeStart := feeStart q
    feeHub := fun i => feeHub i q
    via_good := hv
    leg_good := hl
    cheap := fun i => budget i q }, ?_⟩
  change Fintype.card (Fin D) ≤ _
  rw [Fintype.card_fin, pow_add, ← Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul le₀ (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun ij _ => le ij)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Scales ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC Real
structure Pair (d : ℕ) (S X Y : ℝ) : Prop where
  pos : 0 < d
  plenty : 64 * d ≤ S
  start : X = S ^ 196
  grid : ∃ r : ℕ, Y = (1 + 1 / (8 * d : ℝ)) ^ r * X
  lo : S ^ 214 ≤ Y
  hi : Y ≤ S ^ 215
theorem exists_pair {d : ℕ} {S : ℝ} (hd : 0 < d) (h : 64 * d ≤ S) :
    ∃ X Y, Pair d S X Y := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hS : 1 ≤ S := by linarith
  set c := 1 + 1 / (8 * d : ℝ)
  have hc : 1 < c := lt_add_of_pos_right _ (by positivity)
  have hc' : c ≤ S := by
    have : 1 / (8 * d : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    dsimp [c]
    linarith
  obtain ⟨r, hl, hu⟩ := exists_nat_pow_near (one_le_pow₀ (n := 18) hS) hc
  refine ⟨S ^ 196, c ^ (r+1) * S ^ 196, hd, h, rfl, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [show 214 = 18 + 196 from rfl, pow_add]
    gcongr
  · rw [show 215 = 18 + 1 + 196 from rfl, pow_add S (18+1) 196, pow_succ S 18, pow_succ c]
    gcongr
namespace Pair
variable {d : ℕ} {S X Y : ℝ} {σ : Scale}
theorem inScale (p : Pair d S X Y) : d ≤ S := by
  linarith [p.plenty]
theorem one_le (p : Pair d S X Y) : 1 ≤ S :=
  le_trans (by exact_mod_cast p.pos) p.inScale
theorem thresholdX (p : Pair d S X Y) : (S ^ 7) ^ 8 ≤ X := by
  rw [p.start, ← pow_mul]
  exact pow_le_pow_right₀ p.one_le (by decide)
theorem thresholdY (p : Pair d S X Y) : (S ^ 7) ^ 8 ≤ Y := by
  rw [← pow_mul]
  exact (pow_le_pow_right₀ p.one_le (by decide : 7*8 ≤ 214)).trans p.lo
theorem cardThreshold (p : Pair d S X Y) : (d : ℝ) ^ 4 ≤ (S ^ 7) ^ 8 := by
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (by positivity) p.inScale _).trans
    (pow_le_pow_right₀ p.one_le (by decide))
theorem d_le (p : Pair d S X Y) : d ≤ S ^ 7 :=
  p.inScale.trans (le_self_pow₀ p.one_le (by decide))
theorem Y_nonneg (p : Pair d S X Y) : 0 ≤ Y :=
  le_trans (by have := p.one_le; positivity) p.lo
theorem budgetX (p : Pair d σ.S X Y) : 4 * d ^ 3 * X ≤ σ.B := by
  calc
    _ = 4 * ((d : ℝ) ^ 3 * σ.S ^ 196) := by rw [p.start, mul_assoc]
    _ ≤ 4 * (σ.S ^ 3 * σ.S ^ 196) := by
      have := σ.S_pos
      gcongr
      exact p.inScale
    _ ≤ σ.S ^ 200 := by
      rw [← pow_add]
      exact σ.mul_power_le (by norm_num) (by decide)
theorem budgetY (p : Pair d σ.S X Y) : 4 * d ^ 3 * Y ≤ σ.cmask * σ.B := by
  rw [mul_assoc, Scale.cmask, Scale.B]
  calc
    _ ≤ 4 * (σ.S ^ 3 * σ.S ^ 215) := by
      have := σ.S_pos
      have := p.Y_nonneg
      gcongr
      · exact p.inScale
      · exact p.hi
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact σ.mul_power_le (by norm_num) (by decide)
theorem leakageX (p : Pair d σ.S X Y) :
    exp (-X / (64 * d)) ≤ exp (-σ.lam * σ.B) := by
  rw [exp_le_exp, neg_div, neg_mul, neg_le_neg_iff]
  have := p.pos
  have := σ.S_pos
  rw [le_div_iff₀ (by positivity), p.start]
  calc
    _ ≤ σ.lam * σ.B * σ.S :=
      mul_le_mul_of_nonneg_left p.plenty (mul_nonneg σ.lam_pos.le σ.B_pos.le)
    _ = _ := by
      rw [Scale.lam, Scale.B]
      field_simp
theorem leakageY (p : Pair d σ.S X Y) :
    8 * exp (-Y / (64 * d)) ≤ exp (-σ.kappa * σ.B) := by
  have c : 8 ≤ exp 7 := by linarith [add_one_le_exp 7]
  apply (mul_le_mul_of_nonneg_right c (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp, neg_div, neg_mul, ← sub_eq_add_neg,
    sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
  have := p.pos
  have := σ.S_pos
  rw [le_div_iff₀ (by positivity), Scale.kappa, Scale.B, ← pow_add]
  apply le_trans _ p.lo
  calc
    _ ≤ 8 * σ.S ^ 211 * σ.S := by
      gcongr
      · change 7 + σ.S ^ 211 ≤ _
        linarith only [one_le_pow₀ (n := 211) p.one_le]
      · exact p.plenty
    _ ≤ σ.S ^ 214 := by
      rw [mul_assoc, ← pow_succ]
      exact σ.mul_power_le (by norm_num) (by decide)
end Pair
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.EncodedShifts ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket Filter Real
open Central (box)
open OAI.NumberTheory.ABC.Transport (boxTheorems)
variable {s r : ℕ} [NeZero s]
private theorem fee_budget (z : ℝ) (hz : 0 < z) {X Y C : ℝ} (hY : 0 ≤ Y) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℕ, ∀ H : ℝ, 1 ≤ H / k →
      q * C * (3 * (H / k) + H / k) + q * Y * exp X ≤ z * q * H := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((4 * C + Y * exp X) / z))] with k hk ratio q H h
  have hk' : (k : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ q * C * (3 * (H / k) + H / k) + q * Y * exp X * (H / k) := by
      gcongr 1
      exact le_mul_of_one_le_right (by positivity) h
    _ = q * (4 * C + Y * exp X) * (H / k) := by ring
    _ ≤ q * (k * z) * (H / k) := by
      gcongr
      exact (div_le_iff₀ hz).mp ratio
    _ = z * q * H := by field_simp
private theorem expand {σ : Scale} {d : ℕ} (hd : 10 ^ 6 ≤ d)
    (shape : Shape d s) {X Y : ℝ} (p : Pair d σ.S X Y)
    (K : Type) [Field K] [NumberField K] :
    Served shape σ.a (box (𝓞 K) d X) (box _ d Y)
      (fun q => q * Y * exp X) (exp (-σ.lam * σ.B)) := by
  obtain ⟨j, grid⟩ := p.grid
  obtain ⟨e, go⟩ := Transport.Expansion.proved hd σ.a_pos σ.a_le p.d_le σ.inv_a.le
    p.thresholdX j grid
  refine ⟨e, ?_⟩
  filter_upwards [go] with q hq P hp
  obtain ⟨D, le, sh⟩ := hq P.onInt hp.onInt
  exact ⟨D, le, (AlgebraicTransport.Shuttle.of_int K (𝓞 K) sh).mono le_rfl p.leakageX⟩
theorem reach (shift : Central.ShiftBound) (hs : 10 ^ 6 ≤ s) (hr : 0 < r) :
    ∃ d : ℕ, ∃ shape : Shape d s, ∃ _ : NeZero d,
      ∀ᶠ S : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
        ∀ σ : Scale, σ.S = S → d ≤ σ.S ∧
          ∀ (K : Type) [Field K] [NumberField K]
            (H : Fin σ.N → ℝ) (y : Fin σ.N → Fin σ.n → 𝓞 K),
            (∀ i, 1 ≤ H i / k) →
            (∀ i j, Encoding.Encoded s r (y i j) (3 * (H i / k)) (H i / k)) →
            Connected σ H y shape := by
  obtain ⟨d, hd, shape, translate⟩ := shift s r hs hr
  have : NeZero d := ⟨by omega⟩
  have hd' : 1000 ≤ d := by omega
  refine ⟨d, shape, inferInstance, ?_⟩
  filter_upwards [eventually_ge_atTop (10 ^ 10), eventually_ge_atTop (64 * d : ℝ)]
    with S hS plenty
  let σ₀ : Scale := ⟨S, hS, 1, le_rfl⟩
  obtain ⟨X, Y, p⟩ := exists_pair (NeZero.pos d) plenty
  obtain ⟨C, _, shift⟩ := translate σ₀.a_pos σ₀.a_le p.d_le σ₀.inv_a.le p.thresholdY
  filter_upwards [fee_budget (X := X) (C := C) (σ₀.zeta * σ₀.gamma / 4)
    (div_pos (mul_pos σ₀.zeta_pos σ₀.gamma_pos) (by norm_num)) p.Y_nonneg] with k hk
  intro σ hσ
  subst S
  refine ⟨p.inScale, ?_⟩
  intro K _ _ H y hH hy
  apply connect (feeHub := fun i q => q * C * (3 * (H i / k) + H i / k))
    (expand (hs.trans hd) shape p K)
  · intro i j
    obtain ⟨e, he⟩ := shift (mul_nonneg (by norm_num) (zero_le_one.trans (hH i))) (hH i) (hy i j)
    refine ⟨e, ?_⟩
    filter_upwards [he] with q hq P hp
    obtain ⟨D, le, sh⟩ := hq P hp
    exact ⟨D, le, sh.mono le_rfl p.leakageY⟩
  · exact (boxTheorems.log_card hd' (p.cardThreshold.trans p.thresholdX)).trans p.budgetX
  · exact (boxTheorems.log_card hd' (p.cardThreshold.trans p.thresholdY)).trans p.budgetY
  · exact fun i q => hk q _ (hH i)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Exclusion ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC NumberField Filter
private theorem signs {S : ℝ} (hS : 10 ^ 10 ≤ S) (Axis : Type) [Fintype Axis] (n₀ : ℕ) :
    ∃ σ : Scale, σ.S = S ∧ n₀ ≤ σ.n ∧
      ∃ A : Fin σ.n → Axis → ℤ, (∀ i x, |A i x| = 1) ∧ Polar.Moments A := by
  let Q := 2 ^ (1 + Fintype.card Axis + n₀)
  have hQ : 1 + Fintype.card Axis + n₀ < Q := Nat.lt_two_pow_self
  have : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) _
  refine ⟨⟨S, hS, Q ^ 2, by omega⟩, rfl, show n₀ ≤ Q ^ 2 by omega, ?_⟩
  exact Polar.signs Q (by omega) ⟨_, rfl⟩ Axis _ (by omega) (dvd_refl _)
theorem combine [Fact OAI.JR._milestoneProp_2] [Fact OAI.JR._milestoneProp_6] (enc : Encoding.ConstantJetBound) (shift : Central.ShiftBound)
    (decks : HorizontalPacket.RobustPacketExistence) (price : TransportPrice.NoTransport) :
    ListObstruction := by
  intro s _ hs u hu
  have hs' : 2 ≤ s := by omega
  obtain ⟨r, hr, boot⟩ := light enc hs' hu
  obtain ⟨d, shape, inst, reach⟩ := reach shift hs hr
  filter_upwards [eventually_ge_atTop (10 ^ 10), reach] with S hS reach
  filter_upwards [eventually_ge_atTop 1, reach] with k hk reach
  intro Axis _ _ _ n₀
  obtain ⟨σ, hσ, hn, A, hA, mom⟩ := signs hS Axis n₀
  obtain ⟨hd, connect⟩ := reach σ hσ
  have hk' : 0 < (k : ℝ) := by positivity
  obtain ⟨C, boot⟩ := boot k hk' Axis
  refine ⟨σ, hσ, hn, C, ?_⟩
  intro K _ _ z H _ lifts
  let y (i : Fin σ.N) (j : Fin σ.n) := ∑ x, (A j x : 𝓞 K) * z i x
  have hh (i) : 1 ≤ H i / k ∧
      ∀ j, Encoding.Encoded s r (y i j) (3 * (H i / k)) (H i / k) := by
    obtain ⟨L, _, _, f, t, e, small, high⟩ := lifts i
    obtain ⟨h, sum⟩ := boot K L f t _ _ e small high
    exact ⟨h, fun j => sum _ (hA j)⟩
  have hH (i) : 1 ≤ H i :=
    le_trans (by exact_mod_cast hk) ((one_le_div hk').mp (hh i).1)
  exact clash price decks hs' hd hH mom (fun _ _ => rfl)
    (connect K H y (fun i => (hh i).1) (fun i => (hh i).2))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Nonexistence ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
theorem listObstruction [Fact OAI.JR._milestoneProp_2] [Fact OAI.JR._milestoneProp_4] [Fact OAI.JR._milestoneProp_5] [Fact OAI.JR._milestoneProp_6] [Fact OAI.JR._milestoneProp_14] : ListObstruction :=
  combine (Fact.out (p := OAI.JR._milestoneProp_4)) Central.shiftBound
    (Fact.out (p := OAI.JR._milestoneProp_5)) (Fact.out (p := OAI.JR._milestoneProp_14))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith
open Gauge hiding height
open MvPolynomial
open Fintype (card)
variable {ι K : Type} [Field K]
namespace JointRadicalBound
private def a (z : ι → K) : Option (ι × Bool) → K
  | none => 1
  | some (i, false) => z i
  | some (i, true) => 1 - z i
private lemma a_ne {z : ι → K} (h₀ : ∀ i, z i ≠ 0) (h₁ : ∀ i, z i ≠ 1) :
    ∀ i, a z i ≠ 0 := by
  rintro (_ | ⟨i, _|_⟩)
  · exact one_ne_zero
  · exact h₀ i
  · exact sub_ne_zero.mpr (Ne.symm (h₁ i))
private def idx (b : ι → Bool) : Option ι → Option (ι × Bool)
  | none => none
  | some i => some (i, b i)
private def base : ι → Bool := fun _ => false
section
variable [DecidableEq ι] {R : Type} [Ring R]
private def mat (R : Type) [Ring R] (b : ι → Bool) : Matrix (Option ι) (Option ι) R :=
  Matrix.of fun i j => if i.elim false b then
    (if none = j then 1 else 0) - (if i = j then 1 else 0)
  else (if i = j then 1 else 0)
private lemma mat_map (b : ι → Bool) :
    (mat ℤ b).map (Int.castRingHom R) = mat R b := by
  ext
  simp only [Matrix.map_apply, mat, Matrix.of_apply]
  split_ifs <;> simp
variable [Fintype ι]
private lemma mat_mulVec (b : ι → Bool) (x : Option ι → R) (i : Option ι) :
    (mat R b).mulVec x i = if i.elim false b then x none - x i else x i := by
  cases h : i.elim false b <;>
    simp [mat, Matrix.mulVec, dotProduct, h, sub_mul, ite_mul, Finset.sum_sub_distrib]
private lemma mat_mul (b : ι → Bool) :
    mat ℤ b * mat ℤ b = 1 := by
  refine Matrix.ext_of_mulVec_single fun _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  ext i
  simp only [mat_mulVec]
  cases h : i.elim false b <;> simp
private def frame (b : ι → Bool) : (Matrix (Option ι) (Option ι) ℤ)ˣ :=
  ⟨_, _, mat_mul b, mat_mul b⟩
private lemma relation (z : ι → K) (b : ι → Bool) :
    ((frame b).val.map (Int.castRingHom K)).mulVec (a z ∘ idx b) = a z ∘ idx base := by
  rw [show (frame b).val = mat ℤ b from rfl, mat_map]
  funext i
  rw [mat_mulVec]
  cases i with
  | none => rfl
  | some i => cases h : b i <;> simp [idx, h, base, a]
end
private def chart (P : MvPolynomial (Option ι) ℚ) : MvPolynomial ι ℚ :=
  bind₁ (fun i => i.elim 1 X) P
private lemma aeval_chart [Algebra ℚ K] (P : MvPolynomial (Option ι) ℚ) (z : ι → K) :
    aeval z (chart P) = aeval (a z ∘ idx base) P := by
  rw [chart, aeval_bind₁]
  have : (fun i : Option ι => aeval z (i.elim 1 X : MvPolynomial ι ℚ)) = a z ∘ idx base := by
    funext i
    cases i <;> simp [idx, base, a]
  rw [this]
private lemma chart_ne {P : MvPolynomial (Option ι) ℚ} {d : ℕ}
    (hp : P ≠ 0) (hd : P.IsHomogeneous d) :
    chart P ≠ 0 := by
  intro h
  apply mul_ne_zero hp (X_ne_zero none)
  apply (hd.mul (isHomogeneous_X _ _)).eq_zero_of_forall_eval_eq_zero
  intro x
  rw [map_mul, eval_X, ← aeval_eq_eval]
  rcases eq_or_ne (x none) 0 with h₀|h₀
  · rw [h₀, mul_zero]
  let z (i : ι) := x (some i) / x none
  have hx : x none • (a z ∘ idx base) = x := by
    funext i
    cases i <;> simp [idx, base, a, z, mul_div_cancel₀ _ h₀]
  nth_rw 1 [← hx]
  rw [OAI.NumberTheory.ABC.Curve.aeval_smul hd, ← aeval_chart, h, map_zero, mul_zero, zero_mul]
variable [NumberField K]
private lemma radical_a (z : ι → K) :
    radical (a z) = mean (jointRad z) := by
  classical
  rw [radical_eq_mean]
  congr 1
  funext v
  unfold localRad jointRad
  refine if_congr ⟨fun h i => ?_, fun h => ?_⟩ rfl rfl
  · have ht := h (some (i, true)) none
    have hf := h (some (i, false)) none
    simp only [a, map_one] at ht hf
    exact ⟨hf, ht⟩
  · have hall : ∀ i, v.abv (a z i) = 1 := by
      rintro (_ | ⟨i, _|_⟩)
      · exact map_one _
      · exact (h i).1
      · exact (h i).2
    exact fun i j => (hall i).trans (hall j).symm
variable [Fintype ι]
private def sel (z : ι → K) (v : Place K) (i : ι) : Bool :=
  decide (v.abv (1 - z i) ≤ v.abv (z i))
private lemma hasMean_sel [Fact OAI.JR._milestoneProp_1] (z : ι → K) (i : ι) :
    HasMean (fun v => lam (a z) v (idx (sel z v) (some i)))
      (projectiveHeight (a z) + height ((1 - z i) / z i)) := by
  have eq : (fun v => lam (a z) v (idx (sel z v) (some i))) = fun v =>
      Real.log (v.abvMax (a z)) + Real.log (max (v.abv (1 - z i)) (v.abv (z i)))
        - Real.log (v.abv (z i)) - Real.log (v.abv (1 - z i)) := by
    funext v
    rw [lam, idx, sel]
    by_cases h : v.abv (1 - z i) ≤ v.abv (z i)
    · rw [decide_eq_true h, a, max_eq_right h]
      ring
    · rw [decide_eq_false h, a, max_eq_left (le_of_not_ge h)]
      ring
  rw [eq]
  simpa only [abv_place, sub_zero] using
    ((((OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range (a z))).add
      ((Fact.out (p := OAI.JR._milestoneProp_1)) (1 - z i) (z i))).sub (hasMean_log (z i))).sub
        (hasMean_log (1 - z i)))
private lemma mean_sel [Fact OAI.JR._milestoneProp_1] (z : ι → K) :
    mean (fun v => ∑ j, lam (a z) v (idx (sel z v) j)) =
      card (Option ι) * projectiveHeight (a z) + ∑ i, height ((1 - z i) / z i) := by
  simp_rw [Fintype.sum_option]
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, add_comm _ 1, add_mul, one_mul, add_assoc]
  apply HasMean.eq
  refine (hasMean_lam (a z) none).add ?_
  simpa [Finset.sum_add_distrib] using
    hasMean_sum (s := Finset.univ) (fun i _ => hasMean_sel z i)
private lemma pair_height {z : ι → K} (h₀ : ∀ i, z i ≠ 0) :
    ∑ i, height (z i) ≤ card ι * Real.log 2 + ∑ i, height ((1 - z i) / z i) := by
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have heq : 1 + (1 - z i) / z i = (z i)⁻¹ := by field_simp [h₀]; ring
  simpa [heq] using height_add_le 1 ((1 - z i) / z i)
private lemma height_a (z : ι → K) :
    projectiveHeight (a z) ≤ card ι * Real.log 2 + 2 * ∑ i, height (z i) := by
  refine (projectiveHeight_le_affineHeight _).trans ((affineHeight_le_sum _).trans ?_)
  rw [Fintype.sum_option, a, height_one, zero_add, Fintype.sum_prod_type, Finset.mul_sum,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool, a, a, two_mul, ← add_assoc]
  exact add_le_add (by simpa using height_sub_le 1 (z i)) le_rfl
private lemma arith {η h H l n h' f R C B : ℝ}
    (ηpos : 0 < η) (H0 : 0 ≤ H) (l0 : 0 ≤ l) (B1 : 1 ≤ B)
    (comp₁ : h ≤ l + h') (comp₂ : H ≤ l + 2 * h) (factor : f ≤ n + η / 2)
    (bound : n * H + h' ≤ f * H + R + C * B) :
    (1 - η) * h ≤ R + (C + (1 + η / 2) * l) * B := by
  linear_combination comp₁ + (η / 2) * comp₂ + H * factor + bound +
    ((1 + η / 2) * l) * B1
open Filter in
private lemma exists_E (α γ : Type) [Fintype α] [Fintype γ] {η : ℝ} (hp : 0 < η) :
    ∃ E : ℕ, 10 * card α ≤ E ∧ factor α γ E ≤ card α + η / 2 := by
  simp only [factor, add_le_add_iff_left]
  exact ((eventually_ge_atTop _).and <|
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (by positivity)).exists
theorem of_forms [Fact OAI.JR._milestoneProp_1] [Fact OAI.JR._milestoneProp_2] {deg} (forms : UniformFormsBound deg) : JointRadicalBound := by
  classical
  intro ι _ η hp
  cases isEmpty_or_nonempty ι
  · refine ⟨1, one_ne_zero, fun _ _ => ⟨0, ?_⟩⟩
    intro K _ _ z _ _ _
    simp [← radical_a, radical_nonneg]
  obtain ⟨E, hE, hf⟩ := exists_E (Option ι) (Option (ι × Bool)) hp
  obtain ⟨_, hforms⟩ := forms (Option ι) (ι → Bool)
  obtain ⟨P, hP, hd, bound⟩ := hforms _ idx base frame E hE
  refine ⟨chart P, chart_ne hP hd, fun u hu => ?_⟩
  obtain ⟨C, hC⟩ := bound u hu
  refine ⟨C + (1 + η / 2) * (card ι * Real.log 2), ?_⟩
  intro K _ _ z hz h₀ h₁
  rw [aeval_chart] at hz
  have h := hC K (a z) hz (a_ne h₀ h₁) (relation z) (sel z)
  rw [mean_sel, radical_a] at h
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact arith hp (projectiveHeight_nonneg _) (by positivity) ((Fact.out (p := OAI.JR._milestoneProp_2)) _ hu.le)
    (pair_height h₀) (height_a z) hf h
end JointRadicalBound
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
theorem uniformFormsBound [Fact OAI.JR._milestoneProp_2] [Fact OAI.JR._milestoneProp_3] [Fact OAI.JR._milestoneProp_4] [Fact OAI.JR._milestoneProp_5] [Fact OAI.JR._milestoneProp_6] [Fact OAI.JR._milestoneProp_14] : UniformFormsBound JetCount.exceptionalDegree :=
  (Fact.out (p := OAI.JR._milestoneProp_3)) JetCount.wittPolynomialBound
    ProbePlan.savingsBound FiniteObstruction.listObstruction
theorem jointRadicalBound [Fact OAI.JR._milestoneProp_1] [Fact OAI.JR._milestoneProp_2] [Fact OAI.JR._milestoneProp_3] [Fact OAI.JR._milestoneProp_4] [Fact OAI.JR._milestoneProp_5] [Fact OAI.JR._milestoneProp_6] [Fact OAI.JR._milestoneProp_14] : JointRadicalBound :=
  JointRadicalBound.of_forms uniformFormsBound
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end


namespace Erdos145
def ShortIntervals : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ y : ℕ in Filter.atTop,
  ∃ m : ℕ, Squarefree m ∧ y < m ∧ (m : ℝ) ≤ y + (y : ℝ) ^ δ
end Erdos145
namespace Erdos145

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

noncomputable section

private lemma height_nat {a : ℕ} (ha : 0 < a) : height (a : ℚ) = Real.log a := by
  have h : 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ha
  rw [← Int.cast_natCast a, height_intCast, Int.norm_natCast, max_eq_right h]

private lemma unit_of_dvd (v : FinPlace ℚ) {m n : ℕ} (h : m ∣ n)
    (hn : v.abv n = 1) : v.abv m = 1 := by
  have hle (a : ℕ) : v.abv a ≤ 1 :=
    v.isNonarchimedean.apply_natCast_le_one
  obtain ⟨q, rfl⟩ := h
  rw [Nat.cast_mul, map_mul] at hn
  exact le_antisymm (hle _) (hn.symm.trans_le (mul_le_of_le_one_right (v.abv.nonneg _) (hle q)))

/-- A single positive integer covering all bad primes pays the joint radical. -/
private lemma marker [Fact OAI.JR._milestoneProp_1] {k r : ℕ} {z : Fin k → ℚ}
    (hr : 0 < r) (h0 : ∀ i, z i ≠ 0) (h1 : ∀ i, z i ≠ 1)
    (h : ∀ v : FinPlace ℚ, v.abv r = 1 → ∀ i,
      v.abv (z i) = 1 ∧ v.abv (1 - z i) = 1) :
    Gauge.mean (jointRad z) ≤ Real.log r := by
  have hm : Gauge.HasMean (fun v : Place ℚ => Real.log (max (v.abv (r : ℚ)⁻¹) 1))
      (Real.log r) := by
    simpa only [map_one, div_one, height_inv, height_nat hr] using
      (Fact.out (p := OAI.JR._milestoneProp_1)) (r : ℚ)⁻¹ 1
  refine (light_jointRad h0 h1).hasMean.le hm fun v => ?_
  have hp := Real.log_nonneg (le_max_right (v.abv (r : ℚ)⁻¹) 1)
  unfold jointRad
  split
  · exact hp
  rename_i hbad
  cases v with
  | inf v => exact hp
  | fin v =>
    have hlt : v.abv r < 1 := lt_of_le_of_ne
      (v.isNonarchimedean.apply_natCast_le_one)
      (fun he => hbad (h v he))
    have hd : v.step ≤ v.abv (r : ℚ)⁻¹ := by
      rw [← not_lt, v.abv_lt_step_iff, not_le, map_inv₀]
      exact one_lt_inv₀ (v.abv.pos (by exact_mod_cast hr.ne')) |>.mpr hlt
    rw [ArithmeticJacobian.step_eq_log]
    exact Real.log_le_log v.step_pos (hd.trans (le_max_left _ _))

/-- Escape the exceptional polynomial on independent choices of nearby offsets. -/
private lemma grid {k u : ℕ} (hu : 0 < u) {P : MvPolynomial (Fin k) ℚ}
    (hp : P ≠ 0) {T : Finset ℕ} (hT : P.totalDegree < T.card) :
    ∃ t : Fin k → ℕ, (∀ i, t i ∈ T) ∧
      MvPolynomial.aeval (fun i => -(u : ℚ) / t i) P ≠ 0 := by
  let f (t : ℕ) := -(u : ℚ) / t
  have hf : Function.Injective f := by
    intro a b hab
    have hu' : -(u : ℚ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hu.ne')
    simp only [f, div_eq_mul_inv, mul_right_inj' hu', inv_inj, Nat.cast_inj] at hab
    exact hab
  by_contra! he
  apply hp
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => T.image f)
  · intro i
    rw [Finset.card_image_of_injective _ hf]
    exact (P.degreeOf_le_totalDegree i).trans_lt hT
  · intro x hx
    choose t ht htx using fun i => Finset.mem_image.mp (hx i)
    rw [← show f ∘ t = x from funext htx]
    exact he t ht

private lemma cost [Fact OAI.JR._milestoneProp_1] {k u : ℕ} (hu : 0 < u) {t m : Fin k → ℕ}
    (ht : ∀ i, 0 < t i) (hm : ∀ i, 0 < m i)
    (hd : ∀ i, u + t i ∣ m i ^ 2) :
    Gauge.mean (jointRad (fun i => -(u : ℚ) / t i)) ≤
      Real.log u + ∑ i, (Real.log (t i) + Real.log (m i)) := by
  let f (i : Fin k) := t i * m i
  let r := u * ∏ i, f i
  have hf (i) : 0 < f i := Nat.mul_pos (ht i) (hm i)
  have hr : 0 < r := Nat.mul_pos hu (Finset.prod_pos fun i _ => hf i)
  have hx (i) : 0 < (t i : ℚ) := Nat.cast_pos.mpr (ht i)
  have hz (i) : -(u : ℚ) / t i < 0 := div_neg_of_neg_of_pos (by simp [hu]) (hx i)
  have he : Real.log r = Real.log u + ∑ i, (Real.log (t i) + Real.log (m i)) := by
    have hf' (i) : (f i : ℝ) ≠ 0 := by exact_mod_cast (hf i).ne'
    unfold r
    rw [ Nat.cast_mul, Nat.cast_prod,
      Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun i _ => hf' i)),
      Real.log_prod (fun i _ => hf' i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (ht i).ne') (by exact_mod_cast (hm i).ne')]
  rw [← he]
  apply marker hr (fun i => (hz i).ne) (fun i => ((hz i).trans zero_lt_one).ne)
  intro v hv i
  have hfi : f i ∣ r := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) _
  have htu := unit_of_dvd v (dvd_mul_right u (∏ i, f i)) hv
  have htt := unit_of_dvd v ((dvd_mul_right (t i) (m i)).trans hfi) hv
  have htm := unit_of_dvd v ((dvd_mul_left (m i) (t i)).trans hfi) hv
  have hva : v.abv ((u + t i : ℕ) : ℚ) = 1 :=
    unit_of_dvd v (hd i) (by rw [Nat.cast_pow, map_pow, htm, one_pow])
  constructor
  · rw [map_div₀, map_neg_eq_map, htu, htt, div_one]
  · have hdiv : 1 - -(u : ℚ) / t i = ((u + t i : ℕ) : ℚ) / t i := by
      rw [Nat.cast_add]
      field_simp [(hx i).ne']
      ring
    rw [hdiv, map_div₀, hva, htt, div_one]

private lemma compressed {u t p : ℕ} (hu : 0 < u) (ht : t ≤ u)
    {δ : ℝ} (hp : (u : ℝ)^δ ≤ (p : ℝ)) (hd : p^2 ∣ u+t) :
    ∃ m : ℕ, 0 < m ∧ u+t ∣ m^2 ∧
      Real.log m ≤ Real.log 2 + (1-δ) * Real.log u := by
  have xu : 0 < (u : ℝ) := by positivity
  have xp : 0 < (p : ℝ) := (Real.rpow_pos_of_pos xu _).trans_le hp
  obtain ⟨q, hq⟩ := hd
  let m := p * q
  have he : u+t = p*m := by rw [hq, pow_two, mul_assoc]
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (show m ∣ u+t by rw [he]; exact dvd_mul_left ..)
    (by omega)
  refine ⟨m, hm, ?_, ?_⟩
  · refine ⟨q, ?_⟩
    rw [hq]
    exact mul_pow p q 2 |>.trans (by ring)
  · have hl := Real.log_le_log (Real.rpow_pos_of_pos xu _) hp
    rw [Real.log_rpow xu] at hl
    have hu' : ((p * m : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by
      rw [← he, Nat.cast_add]
      linarith [Nat.cast_le (α := ℝ) |>.mpr ht]
    rw [Nat.cast_mul] at hu'
    have hlog := Real.log_le_log (by positivity) hu'
    rw [Real.log_mul xp.ne' (by positivity), Real.log_mul (by norm_num) xu.ne'] at hlog
    linarith

open Filter
open OAI.NumberTheory.Vojta.Unbounded

/-- For every positive exponent there is a bound independent of the fixed width. -/
theorem sparse_large_squares [Fact OAI.JR._milestoneProp_1] [Fact OAI.JR._milestoneProp_2] [Fact OAI.JR._milestoneProp_3] [Fact OAI.JR._milestoneProp_4] [Fact OAI.JR._milestoneProp_5] [Fact OAI.JR._milestoneProp_6] [Fact OAI.JR._milestoneProp_14] (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ W : ℕ, ∀ᶠ u : ℕ in atTop, ∀ T : Finset ℕ,
      (∀ t ∈ T, 0 < t ∧ t ≤ W ∧ ∃ p : ℕ, (u : ℝ)^δ ≤ p ∧ p^2 ∣ u+t) →
      T.card ≤ D := by
  let η := min (δ/2) (1/2)
  have hη : 0 < η := by unfold η; positivity
  have he : 0 < δ - η := by have := min_le_left (δ/2) (1/2); unfold η; linarith
  have hη' : 0 ≤ 1-η := by have := min_le_right (δ/2) (1/2); unfold η; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (δ-η))
  have hpos : 0 < (k : ℝ) * (δ-η) - 1 := sub_pos.mpr ((div_lt_iff₀ he).mp hk)
  obtain ⟨P, hp, hb⟩ := jointRadicalBound (Fin k) η hη
  obtain ⟨C, hC⟩ := hb 1 zero_lt_one
  refine ⟨P.totalDegree, fun W => ?_⟩
  let B := (1-η)*k*Real.log W + k*(Real.log W + Real.log 2) + C * OAI.NumberTheory.Vojta.Unbounded.cost 1 ℚ
  have htend : Tendsto (fun u : ℕ => Real.log u) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop W, htend.eventually
    (eventually_gt_atTop (B / ((k : ℝ)*(δ-η)-1)))] with u huW hbig
  have hu : 0 < u := (Nat.zero_le W).trans_lt huW
  intro T hT
  by_contra! hcard
  obtain ⟨t, hmt, htP⟩ := grid hu hp hcard
  have ht (i) := (hT (t i) (hmt i)).1
  have hw (i) := (hT (t i) (hmt i)).2.1
  have hlog (i) := Real.log_le_log (Nat.cast_pos.mpr (ht i)) (Nat.cast_le.mpr (hw i))
  have hsq (i) : ∃ m : ℕ, 0 < m ∧ u+t i ∣ m^2 ∧
      Real.log m ≤ Real.log 2 + (1-δ) * Real.log u := by
    obtain ⟨p, hpd, hdiv⟩ := (hT _ (hmt i)).2.2
    exact compressed hu ((hw i).trans huW.le) hpd hdiv
  choose m hm hd hsmall using hsq
  let z (i : Fin k) := -(u : ℚ) / t i
  have hneg (i) : z i < 0 :=
    div_neg_of_neg_of_pos (by simp [hu]) (Nat.cast_pos.mpr (ht i))
  have hj := hC ℚ z htP (fun i => (hneg i).ne) (fun i => ((hneg i).trans zero_lt_one).ne)
  have hh (i) : Real.log u - Real.log W ≤ height (z i) := by
    have ha := height_mul_le (z i) (t i : ℚ)
    have hi : (t i : ℚ) ≠ 0 := by exact_mod_cast (ht i).ne'
    rw [show z i * t i = -(u : ℚ) from div_mul_cancel₀ _ hi,
      height_neg, height_nat hu, height_nat (ht i)] at ha
    linarith [hlog i]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  have hupp := Finset.sum_le_sum (s := Finset.univ) (fun i _ => add_le_add (hlog i) (hsmall i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum hupp
  have hmj := Erdos145.cost hu ht hm hd
  have hlow := (mul_le_mul_of_nonneg_left hsum hη').trans hj
  have hhigh := hmj.trans (add_le_add_right hupp _)
  have hfinal := (div_lt_iff₀ hpos).mp hbig
  unfold B at hfinal
  change Gauge.mean (jointRad z) ≤ _ at hhigh
  linarith only [hlow, hhigh, hfinal]

end
end Erdos145


namespace Erdos145
open Filter Finset

private def multiples (y H d : ℕ) : Finset ℕ :=
  (Ioc y (y+H)).filter (fun m => d^2 ∣ m)

private lemma count_multiples (y H d : ℕ) (hd : 0 < d) :
    ((multiples y H d).card : ℚ) ≤ H / (d : ℚ)^2 + 1 := by
  have h := Nat.Ioc_filter_modEq_card y (y+H) (show 0 < d^2 by positivity) 0
  simp only [Nat.modEq_zero_iff_dvd, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_pow] at h
  have hc := congrArg (fun a : ℤ => (a : ℚ)) h
  simp only [Int.cast_natCast, Int.cast_max, Int.cast_sub, Int.cast_zero] at hc
  unfold multiples
  rw [hc]
  apply max_le _ (by positivity)
  refine (sub_le_sub (Int.floor_le _) (sub_le_iff_le_add.mpr (Int.lt_floor_add_one _).le)).trans ?_
  rw [add_div]
  exact le_of_eq (by ring)

private lemma small_sieve (y H N : ℕ) (hN : 2 ≤ N) :
    (((Icc 2 N).biUnion (multiples y H)).card : ℚ) ≤ 3 * H / 4 + N - H / (N : ℚ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Icc_self, singleton_biUnion]
    have h := count_multiples y H 2 (by decide)
    norm_num at h ⊢
    linarith
  | succ N hN ih =>
    have he : Icc 2 (N+1) = insert (N+1) (Icc 2 N) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, biUnion_insert]
    have hh : (H : ℚ) / (N+1 : ℚ)^2 ≤ H / (N : ℚ) - H / (N+1 : ℚ) := by
      have hn : 0 < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
      field_simp
      nlinarith
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add, Nat.cast_succ]
    have h := count_multiples y H (N+1) (by omega)
    rw [Nat.cast_succ] at h
    linarith only [h, hh, ih]

private lemma interval_sieve (y W N D : ℕ) (hW : W = 8*(D+1)) (hN : 2 ≤ N)
    (hb : ∀ j < N, ∀ T : Finset ℕ,
      (∀ t ∈ T, 0 < t ∧ t ≤ W ∧ ∃ p : ℕ, N < p ∧ p^2 ∣ y+j*W+t) → T.card ≤ D) :
    ∃ m : ℕ, Squarefree m ∧ y < m ∧ m ≤ y+N*W := by
  classical
  by_contra hno
  have hw : 0 < W := by omega
  let T := fun j => (Icc 1 W).filter (fun t => ∃ p : ℕ, N < p ∧ p^2 ∣ y+j*W+t)
  let F := fun j => (T j).image (fun t => y+j*W+t)
  have hf : ((range N).biUnion F).card ≤ N*D := by
    refine (card_biUnion_le_card_mul (range N) F D ?_).trans_eq (by rw [card_range])
    exact (fun j hj => card_image_le.trans <|
      hb j (mem_range.mp hj) (T j) (fun t ht => by
        obtain ⟨ha, hc⟩ := mem_filter.mp ht
        exact ⟨(mem_Icc.mp ha).1, (mem_Icc.mp ha).2, hc⟩))
  have hs : Ioc y (y+N*W) ⊆
      ((Icc 2 N).biUnion (multiples y (N*W))) ∪ (range N).biUnion F := by
    intro m hm
    obtain ⟨hmy, hml⟩ := mem_Ioc.mp hm
    have hns : ¬ Squarefree m := fun h => hno ⟨m, h, hmy, hml⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hd⟩ := hns
    rw [← pow_two] at hd
    by_cases hpn : p ≤ N
    · exact mem_union.mpr <| Or.inl <| mem_biUnion.mpr
        ⟨p, mem_Icc.mpr ⟨hp.two_le, hpn⟩, mem_filter.mpr ⟨hm, hd⟩⟩
    let a := m-y-1
    let j := a/W
    let t := a%W+1
    have hj : j < N := (Nat.div_lt_iff_lt_mul hw).mpr (by unfold a; omega)
    have ht : t ∈ Icc 1 W := mem_Icc.mpr ⟨by unfold t; omega, Nat.mod_lt a hw⟩
    have he : y+j*W+t = m := by
      have eq : a%W + j*W = a := by rw [mul_comm]; exact Nat.mod_add_div _ _
      unfold t
      have ha : a = m-y-1 := rfl
      omega
    exact mem_union.mpr <| Or.inr <| mem_biUnion.mpr
      ⟨j, mem_range.mpr hj, mem_image.mpr
        ⟨t, mem_filter.mpr ⟨ht, p, lt_of_not_ge hpn, he.symm ▸ hd⟩, he⟩⟩
  have hcard := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hf _))
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at hcard
  have hr := Nat.cast_le (α := ℚ) |>.mpr hcard
  rw [Nat.cast_add] at hr
  have hh := small_sieve y (N*W) N hN
  have hz : 0 ≤ ((N*W : ℕ) : ℚ) / (N : ℚ) := by positivity
  have hp : 0 < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  rw [hW] at hr hh hz
  push_cast at hr hh hz
  linarith only [hr, hh, hz, hp, show 0 ≤ (N : ℚ)*D by positivity]

/-- Granville's Theorem 3 via the rational joint radical bound. -/
theorem granville_short_intervals [Fact OAI.JR._milestoneProp_1] [Fact OAI.JR._milestoneProp_2] [Fact OAI.JR._milestoneProp_3] [Fact OAI.JR._milestoneProp_4] [Fact OAI.JR._milestoneProp_5] [Fact OAI.JR._milestoneProp_6] [Fact OAI.JR._milestoneProp_14] : ShortIntervals := by
  intro δ hδ
  let ε := min δ 1 / 2
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε+ε ≤ 1 := by
    unfold ε
    linarith [min_le_right δ 1]
  have hed : ε+ε ≤ δ := by
    unfold ε
    linarith [min_le_left δ 1]
  obtain ⟨D, hs⟩ := sparse_large_squares ε he
  let W := 8 * (D+1)
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hs W)
  have ht : Tendsto (fun y : ℕ => (y : ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop U, eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (3*(W : ℝ)+2))] with y hy hy1 hbig
  have hy' : 1 ≤ (y : ℝ) := by exact_mod_cast hy1
  let N := ⌈(2 * (y : ℝ)) ^ ε⌉₊
  have hbase : (y : ℝ)^ε ≤ (2 * (y : ℝ)) ^ ε :=
    Real.rpow_le_rpow (by positivity) (by linarith) he.le
  have hN : 2 ≤ N := by
    have h : (2 : ℝ) ≤ N := (show (2 : ℝ) ≤ (y : ℝ)^ε by linarith).trans
      (hbase.trans (Nat.le_ceil _))
    exact_mod_cast h
  have hN' : (N : ℝ) ≤ 3*(y : ℝ)^ε := by
    have h2 : (2 : ℝ)^ε ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show ε ≤ 1 by linarith)
    have h := Nat.ceil_lt_add_one (show 0 ≤ (2 * (y : ℝ)) ^ ε by positivity)
    change (N : ℝ) < (2 * (y : ℝ)) ^ ε + 1 at h
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h
    linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (y : ℝ)^ε by positivity)]
  have hwidth : ((N*W : ℕ) : ℝ) ≤ (y : ℝ) ^ (ε+ε) := by
    rw [Nat.cast_mul, Real.rpow_add (by linarith : 0 < (y : ℝ))]
    calc
      _ ≤ 3*(y : ℝ)^ε * W := mul_le_mul_of_nonneg_right hN' (by positivity)
      _ = (3*W : ℝ) * (y : ℝ)^ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hwy : N*W ≤ y := by
    have h : ((N*W : ℕ) : ℝ) ≤ (y : ℝ) :=
      hwidth.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hy' he1)
    exact_mod_cast h
  have hb (j : ℕ) (hj : j < N) (T : Finset ℕ)
      (hT : ∀ t ∈ T, 0 < t ∧ t ≤ W ∧ ∃ p : ℕ, N < p ∧ p^2 ∣ y+j*W+t) :
      T.card ≤ D := by
    apply hU (y+j*W) (by omega) T
    intro t hmem
    obtain ⟨ht, hw, p, hp, hd⟩ := hT t hmem
    refine ⟨ht, hw, p, ?_, hd⟩
    have hle : ((y+j*W : ℕ) : ℝ) ≤ 2 * (y : ℝ) := by
      exact_mod_cast (show y+j*W ≤ 2*y by have := Nat.mul_le_mul_right W hj.le; omega)
    exact (Real.rpow_le_rpow (by positivity) hle he.le).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hp.le))
  obtain ⟨m, hm, hy, hm'⟩ := interval_sieve y W N D rfl hN hb
  refine ⟨m, hm, hy, ?_⟩
  refine (Nat.cast_le.mpr hm').trans ?_
  rw [Nat.cast_add]
  exact add_le_add_right (hwidth.trans (Real.rpow_le_rpow_of_exponent_le hy' hed)) _


end Erdos145


theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14
  haveI : Fact OAI.JR._milestoneProp_1 := ⟨hm1⟩
  haveI : Fact OAI.JR._milestoneProp_2 := ⟨hm2⟩
  haveI : Fact OAI.JR._milestoneProp_3 := ⟨hm3⟩
  haveI : Fact OAI.JR._milestoneProp_4 := ⟨hm4⟩
  haveI : Fact OAI.JR._milestoneProp_5 := ⟨hm5⟩
  haveI : Fact OAI.JR._milestoneProp_6 := ⟨hm6⟩
  haveI : Fact OAI.JR._milestoneProp_7 := ⟨hm7⟩
  haveI : Fact OAI.JR._milestoneProp_8 := ⟨hm8⟩
  haveI : Fact OAI.JR._milestoneProp_9 := ⟨hm9⟩
  haveI : Fact OAI.JR._milestoneProp_10 := ⟨hm10⟩
  haveI : Fact OAI.JR._milestoneProp_11 := ⟨hm11⟩
  haveI : Fact OAI.JR._milestoneProp_12 := ⟨hm12⟩
  haveI : Fact OAI.JR._milestoneProp_13 := ⟨hm13⟩
  haveI : Fact OAI.JR._milestoneProp_14 := ⟨hm14⟩
  intro ε hε
  have hinf : Set.Infinite { n : ℕ | Squarefree n } :=
    Set.Infinite.mono (fun _ hp ↦ hp.squarefree) Nat.infinite_setOfPred_prime
  have mono : StrictMono Erdos208.erdos208.s := Nat.nth_strictMono hinf
  apply Asymptotics.IsBigO.of_bound'
  filter_upwards [mono.tendsto_atTop.eventually
    (Erdos145.granville_short_intervals ε hε)] with n h
  obtain ⟨m, hm, hlt, hle⟩ := h
  have hnext : Erdos208.erdos208.s (n + 1) ≤ m :=
    (Nat.isLeast_nth_of_infinite hinf (n + 1)).2
      ⟨hm, fun k hk => (mono.monotone (Nat.le_of_lt_succ hk)).trans_lt hlt⟩
  have hnonneg : 0 ≤ (Erdos208.erdos208.s (n + 1) : ℝ) - Erdos208.erdos208.s n :=
    sub_nonneg.mpr (Nat.cast_le.mpr (mono.monotone (Nat.le_succ n)))
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact sub_le_iff_le_add'.mpr ((Nat.cast_le.mpr hnext).trans hle)
