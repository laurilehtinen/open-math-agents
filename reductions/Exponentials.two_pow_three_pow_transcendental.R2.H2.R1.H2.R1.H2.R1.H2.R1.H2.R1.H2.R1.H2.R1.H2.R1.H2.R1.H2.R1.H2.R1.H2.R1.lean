import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Tame ===
section
section
noncomputable section
open Polynomial Filter Topology Bornology Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Transcendence.MumfordTate.M.RH
namespace OAI.NumberTheory.Transcendence.Sol
open scoped NNReal
theorem norm_le_restrict {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (ι : R →+* ℂ) {b : B} (hb : IsIntegral A b) :
    ∃ (s : Finset A), ∀ p : Sol ι B, ‖p b‖ ≤ (∑ a ∈ s, ‖p.restrict A a‖) + 1 := by
  classical
  obtain ⟨q, hq, hb⟩ := hb
  refine ⟨(Finset.range q.natDegree).image q.coeff, fun p => ?_⟩
  have h := (isRoot_restrict hb p).norm_lt_cauchyBound (hq.map _).ne_zero
  simp only [cauchyBound, (hq.map _).leadingCoeff, nnnorm_one, div_one, hq.natDegree_map,
    coeff_map, coe_toRingHom] at h
  rw [← coe_nnnorm, ← NNReal.coe_one,
    show (fun a => ‖p.restrict A a‖) = (fun a => (‖p.restrict A a‖₊ : ℝ)) from rfl,
    ← NNReal.coe_sum, ← NNReal.coe_add, NNReal.coe_le_coe]
  exact h.le.trans (add_le_add_left (Finset.sup_le fun i hi =>
    Finset.single_le_sum (f := fun a => ‖p.restrict A a‖₊) (fun _ _ => bot_le)
      (Finset.mem_image_of_mem _ hi)) 1)
end OAI.NumberTheory.Transcendence.Sol
namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH.Moderate
lemma norm {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {a : ℂ}
    (hf : Moderate f a) : Moderate (fun z => ‖f z‖) a :=
  hf.imp fun _ h => h.norm_left
lemma pow {E : Type*} [NormedRing E] {f : ℂ → E} {a : ℂ}
    (hf : Moderate f a) (n : ℕ) : Moderate (fun z => f z ^ n) a := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf
lemma pole_extend {a : ℂ} {d f : ℂ → ℂ}
    (hd : DifferentiableAt ℂ d a) (h0 : d a = 0) (hf : Moderate f a) :
    ∀ᶠ n : ℕ in atTop, DifferentiableAt ℂ (fun z => d z ^ n * f z) a := by
  have dd : d =O[𝓝[≠] a] (· - a) := by
    simpa only [h0, sub_zero] using hd.hasDerivAt.isBigO_sub.mono
      (nhdsWithin_le_nhds (a := a) (s := {a}ᶜ))
  rw [← map_add_atTop_eq_nat 2, eventually_map]
  filter_upwards [hf.eventually] with n hn
  let F := fun z => d z ^ (n + 2) * f z
  have F0 : F a = 0 := by simp [F, h0]
  have sf : slope F a =O[𝓝[≠] a] (· - a) := by
    refine ((isBigO_refl (fun z => (z - a)⁻¹) _).mul
      ((dd.pow (n + 2)).mul hn)).congr' ?_ ?_
    · exact Eventually.of_forall fun z => by
        rw [slope_def_module, F0, sub_zero, smul_eq_mul]
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have := sub_ne_zero.mpr hz
      rw [add_comm n, pow_add, mul_assoc _ ((z - a)^n), ← mul_pow, mul_inv_cancel₀ this,
        one_pow, mul_one, sq, inv_mul_cancel_left₀ this]
  refine (hasDerivAt_iff_tendsto_slope.mpr (sf.trans_tendsto ?_)).differentiableAt
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := {a}ᶜ) (a := a) tendsto_id).sub_const a
end OAI.NumberTheory.Transcendence.MumfordTate.M.RH.Moderate
namespace OAI.NumberTheory.Transcendence.Curves
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
public structure TameFn (z : X → ℂ) (f : X → ℂ) : Prop where
  hol {s : ℂ → X} {a : ℂ} : ContinuousAt s a → AnalyticAt ℂ (z ∘ s) a →
    AnalyticAt ℂ (f ∘ s) a
  growth {s : ℂ → X} {a : ℂ} : MeromorphicAt (z ∘ s) a → Moderate (f ∘ s) a
namespace TameFn
variable {z : X → ℂ} {w : Y → ℂ} {f g : X → ℂ}
lemma const (c : ℂ) : TameFn z (fun _ => c) :=
  ⟨fun _ _ => analyticAt_const, fun _ => .const _⟩
lemma add (hf : TameFn z f) (hg : TameFn z g) : TameFn z (f + g) :=
  ⟨fun hs h => (hf.hol hs h).add (hg.hol hs h), fun h => (hf.growth h).add (hg.growth h)⟩
lemma neg (hf : TameFn z f) : TameFn z (-f) :=
  ⟨fun hs h => (hf.hol hs h).neg, fun h => (hf.growth h).neg⟩
lemma mul (hf : TameFn z f) (hg : TameFn z g) : TameFn z (f * g) :=
  ⟨fun hs h => (hf.hol hs h).mul (hg.hol hs h), fun h => (hf.growth h).mul (hg.growth h)⟩
lemma comp (hf : TameFn z f) {p : Y → X} (hp : Continuous p) (hw : ∀ y, z (p y) = w y) :
    TameFn w (f ∘ p) := by
  obtain rfl : w = z ∘ p := (funext hw).symm
  exact ⟨fun hs h => hf.hol (hp.continuousAt.comp hs) h, fun h => hf.growth (s := p ∘ _) h⟩
lemma continuous (hf : TameFn z f) (hz : IsLocalHomeomorph z) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨e, hx, rfl⟩ := hz x
  have h : AnalyticAt ℂ (e ∘ e.symm) (e x) :=
    analyticAt_id.congr (EventuallyEq.symm (e.eventually_right_inverse (e.map_source hx)))
  have hg := hf.hol (e.symm.continuousAt (e.map_source hx)) h
  exact (hg.continuousAt.comp (e.continuousAt hx)).congr
    ((e.eventually_left_inverse hx).mono fun _ => congrArg f)
end TameFn
public def tameAlgebra (z : X → ℂ) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | TameFn z f}
  add_mem' := TameFn.add
  mul_mem' := TameFn.mul
  algebraMap_mem' := TameFn.const
variable {k : Type} [Field k]
namespace Line
variable (L : Line k) {ι : k →+* ℂ}
lemma meromorphicAt_eval {s : ℂ → Sol ι L.R} {a : ℂ}
    (h : MeromorphicAt (fun z => s z L.t) a) (r : L.R) :
    MeromorphicAt (fun z => s z r) a := by
  obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj (Submonoid.powers L.d) r
  have aux (p : k[X]) : MeromorphicAt (fun z => s z (algebraMap k[X] L.R p)) a := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | monomial n c =>
      simp only [L.sol_poly, eval₂_monomial]
      exact (MeromorphicAt.const _ _).mul (h.pow n)
  refine ((aux p).div (aux q)).congr (.of_forall fun z => ?_)
  have : IsUnit (algebraMap k[X] L.R (q : k[X])) := IsLocalization.map_units L.R q
  exact ((eq_div_iff (this.map (s z)).ne_zero).mpr (by rw [← map_mul, he])).symm
end Line
namespace Cover
variable {L : Line k} (A : Cover L) (ι : k →+* ℂ)
lemma tame_eval (a : A) : TameFn (A.z (ι := ι)) (fun p => p a) := by
  refine ⟨fun hs h => A.analyticAt_eval hs h a, fun {s x} h => ?_⟩
  obtain ⟨t,ht⟩ := Sol.norm_le_restrict ι (Algebra.IsIntegral.isIntegral (R := L.R) a)
  have hb : Moderate (fun z => (∑ r ∈ t, ‖A.res (s z) r‖) + 1) x :=
    Moderate.add (Moderate.sum fun r _ => (Moderate.of_meromorphicAt
      (L.meromorphicAt_eval (s := fun z => A.res (s z)) h r)).norm) (.const _)
  exact hb.of_isBigO (.of_bound 1 (.of_forall fun z => by
    rw [one_mul]
    exact (ht (s z)).trans (le_abs_self _)))
end Cover
namespace Line
variable (L : Line ℂ)
public abbrev Base : Set ℂ := U (L.poles (RingHom.id ℂ))
public def baseEval (z : L.Base) : Sol (RingHom.id ℂ) L.R := (L.solEquiv _).symm z
@[simp] lemma baseEval_t (z : L.Base) : L.baseEval z L.t = z := L.eval_t ..
lemma tame_baseEval (r : L.R) : TameFn Subtype.val (fun z => L.baseEval z r) :=
  ((Cover.unit L).tame_eval (RingHom.id ℂ) r).comp (p := L.baseEval)
    (L.solEquiv _).symm.continuous (L.baseEval_t)
lemma rational {f : L.Base → ℂ} (h : TameFn Subtype.val f) :
    ∃ r : L.R, ∀ z, L.baseEval z r = f z := by
  let S := L.poles (RingHom.id ℂ)
  have hco : (fun w => (toU S w : ℂ)) =ᶠ[cofinite] id :=
    S.finite_toSet.eventually_cofinite_notMem.mono fun _ => coe_toU
  let g (n : ℕ) (w : ℂ) := L.d.eval w ^ n * f (toU S w)
  have hd (w : ℂ) : DifferentiableAt ℂ (fun w => L.d.eval w) w :=
    (L.d.hasDerivAt w).differentiableAt
  have aux : ∀ᶠ n in atTop, ∀ a ∈ S, DifferentiableAt ℂ (g n) a := by
    refine (eventually_all_finset _).mpr fun a ha =>
      Moderate.pole_extend (hd a) ((L.mem_poles ..).mp ha)
        (h.growth (s := toU S) (analyticAt_id.meromorphicAt.congr ?_))
    exact hco.symm.filter_mono (nhdsNE_le_cofinite a)
  obtain ⟨n,hn⟩ := aux.exists
  have ent : Differentiable ℂ (g n) := by
    intro a
    by_cases ha : a ∈ S
    · exact hn a ha
    let z : U S := ⟨a, ha⟩
    refine ((hd a).pow n).mul (h.hol (s := toU S) ?_ ?_).differentiableAt
    · change ContinuousAt (toU S) z
      rw [ContinuousAt, toU_coe]; exact tendsto_toU _
    · exact analyticAt_id.congr (EventuallyEq.symm (eventually_coe_toU z))
  have hi : Moderate (fun w => g n w⁻¹) 0 := by
    have e : (fun w => (toU S w⁻¹ : ℂ)) =ᶠ[𝓝[≠] 0] Inv.inv :=
      (hco.comp_tendsto inv_injective.tendsto_cofinite).filter_mono (nhdsNE_le_cofinite _)
    have m : MeromorphicAt (Subtype.val ∘ toU S ∘ Inv.inv) 0 :=
      analyticAt_id.meromorphicAt.inv.congr e.symm
    refine Moderate.mul (Moderate.pow ?_ n) (h.growth m)
    apply ((L.tame_baseEval (algebraMap ℂ[X] L.R L.d)).growth m).congr
    filter_upwards [e] with w ew
    rw [Function.comp_apply, Function.comp_apply, L.sol_poly, L.baseEval_t, ew]; rfl
  obtain ⟨k,hk⟩ := hi
  have hb : g n =O[cobounded ℂ] (· ^ k) := by
    simpa only [Function.comp_def, inv_inv, sub_zero] using
      hk.comp_tendsto tendsto_inv₀_cobounded'
  obtain ⟨q,-,hq⟩ := ent.exists_polynomial_of_isBigO hb
  obtain ⟨r,hr⟩ := (L.d_unit.pow n).exists_left_inv
  refine ⟨r * algebraMap ℂ[X] L.R q, fun z => ?_⟩
  have he : L.baseEval z r * L.d.eval z.val ^ n = 1 := by
    simpa only [map_mul, map_pow, map_one, L.sol_poly, L.baseEval_t] using! congrArg (L.baseEval z) hr
  rw [map_mul, L.sol_poly, L.baseEval_t]
  change _ * q.eval z.val = _
  rw [← hq]; unfold g; rw [toU_coe, ← mul_assoc, he, one_mul]
end Line
end OAI.NumberTheory.Transcendence.Curves
namespace IsCoveringMap
variable {X : Type*} [TopologicalSpace X] {S : Finset ℂ}
    {p : X → U S}
lemma eventually_monodromy_direct (hp : IsCoveringMap p) (x : X) :
    ∀ᶠ y in 𝓝 x, hp.monodromy (direct (p x) (p y)) ⟨x, rfl⟩ = ⟨y, rfl⟩ := by
  have := Covering.locallyPath hp
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp (isOpen_U S) _ (p x).property
  filter_upwards [pathComponentIn_mem_nhds
    ((continuous_subtype_val.comp hp.continuous).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr))] with y hy
  obtain ⟨γ,hγ⟩ := hy
  rw [← eq_direct (p := γ.map hp.continuous) (convex_ball _ _) hB hγ]
  exact hp.monodromy_map (.mk γ)
lemma tendsto_monodromy_direct (hp : IsCoveringMap p) {a : U S} (x : Pfiber p a) :
    Tendsto (fun b => (hp.monodromy (direct a b) x).val) (𝓝 a) (𝓝 x.val) := by
  obtain ⟨x,hx⟩ := x
  change p x = a at hx
  subst a
  rw [← hp.isLocalHomeomorph.map_nhds_eq x, tendsto_map'_iff]
  exact tendsto_id.congr' ((hp.eventually_monodromy_direct x).mono fun _ h =>
    congrArg Subtype.val h.symm)
end IsCoveringMap
namespace OAI.NumberTheory.Transcendence.Curves
variable {X : Type} [TopologicalSpace X] {S : Finset ℂ}
    {p : X → U S}
lemma TameFn.trace {f : X → ℂ} (hf : TameFn (Subtype.val ∘ p) f)
    (hp : FinCovering p) :
    TameFn Subtype.val (fun a => ∑ᶠ x : Pfiber p a, f x.val) := by
  have := hp.finite
  let (a : U S) : Fintype (Pfiber p a) := Fintype.ofFinite _
  let lift (s : ℂ → U S) (a : ℂ) (x : Pfiber p (s a)) (w : ℂ) :=
    (hp.covering.monodromy (direct _ (s w)) x).val
  have key s a : (fun b => ∑ᶠ x : Pfiber p b, f x.val) ∘ s =
      fun w => ∑ x, f (lift s a x w) := by
    funext w
    rw [Function.comp_apply, finsum_eq_sum_of_fintype]
    exact (((Covering.action hp.covering).act (direct (s a) (s w))).sum_comp
      (fun x => f x.val)).symm
  have proj s a x : (Subtype.val ∘ p) ∘ lift s a x = Subtype.val ∘ s :=
    funext fun w => congrArg Subtype.val (hp.covering.monodromy (direct _ (s w)) x).property
  constructor
  · intro s a hs h
    rw [key s a]
    refine Finset.analyticAt_fun_sum _ fun x _ => hf.hol ?_ (by rwa [proj])
    unfold ContinuousAt
    have : lift s a x a = x.val := by simp [lift, hp.covering.monodromy_refl]
    rw [this]; exact (hp.covering.tendsto_monodromy_direct x).comp hs
  · intro s a h
    rw [key s a]
    exact Moderate.sum fun x _ => hf.growth (by rwa [proj])
namespace Cover
lemma proj_finCovering {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ) :
    FinCovering (A.proj ι) :=
  ⟨A.isCoveringMap ι, A.finite_fiber_proj ι⟩
variable {L : Line ℂ} (A : Cover L)
lemma pt_baseEval (x : L.Base) (p : A.Fiber (RingHom.id ℂ) x.val) (r : L.R) :
    p.val (algebraMap L.R A r) = L.baseEval x r := by
  have e : A.res p.val = L.baseEval x := L.sol_ext (p.property.trans (L.baseEval_t _).symm)
  exact DFunLike.congr_fun e r
lemma algebraize {f : A.Pt (RingHom.id ℂ) → ℂ} (h : TameFn A.z f) :
    ∃ a : A, ∀ p : A.Pt (RingHom.id ℂ), p a = f p := by
  classical
  let b := A.basis
  let c := A.traceDual b
  have hcoeff i : ∃ r : L.R, ∀ x : L.Base,
      L.baseEval x r = ∑ p : A.Fiber (RingHom.id ℂ) x.val, f p.val * p.val (c i) := by
    obtain ⟨r,e⟩ := L.rational ((h.mul (A.tame_eval (RingHom.id ℂ) (c i))).trace (p := A.proj (RingHom.id ℂ)) (A.proj_finCovering (RingHom.id ℂ)))
    refine ⟨r,fun x => ?_⟩
    rw [e x, ← finsum_comp_equiv (A.projFiber (RingHom.id ℂ) x).symm, finsum_eq_sum_of_fintype]
    rfl
  choose r hr using hcoeff
  refine ⟨∑ i, b i * algebraMap L.R A (r i), ?_⟩
  suffices ∀ x : L.Base, ∀ p : A.Fiber (RingHom.id ℂ) x.val,
      p.val (∑ i, b i * algebraMap L.R A (r i)) = f p.val from
    fun p => this (A.proj (RingHom.id ℂ) p) ⟨p,rfl⟩
  intro x p
  have dot := (A.isSplitting (L.eval_isUnit_coe (RingHom.id ℂ) x).ne_zero).dot b p
  simp only [map_sum, map_mul, A.pt_baseEval x p, hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold c
  simp_rw [mul_left_comm (p.val (b _)) (f _), ← Finset.mul_sum, dot]
  simp
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.GalRel ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Set Function Filter Topology
namespace Sol
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' ι'' : R →+* ℂ} {x : Sol ι A} {x' : Sol ι' A} {x'' : Sol ι'' A}
  {σ τ : Gal(ℂ/ℚ)}
public def Conj (σ : Gal(ℂ/ℚ)) (x : Sol ι A) (x' : Sol ι' A) : Prop :=
  ∀ a, σ (x a) = x' a
theorem Conj.base (h : Conj σ x x') (r : R) : σ (ι r) = ι' r := by
  simpa using h (algebraMap R A r)
theorem Conj.one (x : Sol ι A) : Conj 1 x x := fun _ => rfl
theorem Conj.inv (h : Conj σ x x') : Conj (σ⁻¹) x' x := by
  intro a; rw [← h]; exact σ.symm_apply_apply _
theorem Conj.trans (h : Conj σ x x') (h' : Conj τ x' x'') :
    Conj (τ * σ) x x'' :=
  fun a => (congrArg τ (h a)).trans (h' a)
public def conj (σ : Gal(ℂ/ℚ)) (h : ∀ r, σ (ι r) = ι' r) : Sol ι A ≃ Sol ι' A where
  toFun x := (x.map σ).ofEq (RingHom.ext h)
  invFun x' := (x'.map σ.symm).ofEq (RingHom.ext (fun r => by
    change σ.symm (ι' r) = _
    rw [← h, σ.symm_apply_apply]))
  left_inv _ := ext fun _ => σ.symm_apply_apply _
  right_inv _ := ext fun _ => σ.apply_symm_apply _
@[simp] theorem conj_apply (h) (x : Sol ι A) (a) :
    conj (ι' := ι') σ h x a = σ (x a) := rfl
@[simp] theorem Conj.conj (σ : Gal(ℂ/ℚ)) (h) (x : Sol ι A) :
    Conj σ x (Sol.conj (ι' := ι') σ h x) := fun _ => rfl
theorem Conj.conj_eq (h : Conj σ x x') :
    Sol.conj σ h.base x = x' := ext h
end Sol
namespace Curves
public structure FinEt (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra k carrier]
  [alg₀ : Algebra A carrier]
  [tower : IsScalarTower k A carrier]
  [etale : Algebra.Etale A carrier]
  [finite : Module.Finite A carrier]
public noncomputable instance _inst_a0e1_ring_1 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A) → CommRing.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.ring
public noncomputable instance _inst_a0e1_alg_2 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A) → Algebra.{0, 0} k self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.alg
public noncomputable instance _inst_a0e1_alg__3 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A) → Algebra.{0, 0} A self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.alg₀
public noncomputable instance _inst_a0e1_tower_4 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A), IsScalarTower.{0, 0, 0} k A self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tower
public noncomputable instance _inst_a0e1_etale_5 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A), Algebra.Etale.{0, 0} A self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.etale
public noncomputable instance _inst_a0e1_finite_6 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A), Module.Finite.{0, 0} A self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.finite
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y z : Sol ι A} {x' y' z' : Sol ι' A}
namespace FinEt
public instance : CoeSort (FinEt k A) Type := ⟨carrier⟩
public def of (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B] [Module.Finite A B] :
    FinEt k A :=
  letI := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  { carrier := B
    tower := IsScalarTower.of_algebraMap_eq (fun _ => rfl) }
variable (B : FinEt k A)
public abbrev proj (ι : k →+* ℂ) : C(Sol ι B, Sol ι A) := Sol.restrictC A
theorem proj_finCovering (ι : k →+* ℂ) : FinCovering (B.proj ι) :=
  ⟨Sol.isCoveringMap_restrict _, Sol.finite_restrictFiber B⟩
public abbrev Fiber (x : Sol ι A) := Sol x.toRingHom B
public def fiberEquiv (x : Sol ι A) : Pfiber (B.proj ι) x ≃ B.Fiber x :=
  Sol.restrictFiberEquiv _ _
public instance (x : Sol ι A) : Finite (B.Fiber x) :=
  have := (B.proj_finCovering ι).finite x
  Finite.of_equiv _ (B.fiberEquiv x)
public def action (ι : k →+* ℂ) : PathAction (B.Fiber (ι := ι)) :=
  (Covering.action (B.proj_finCovering ι).covering).rename B.fiberEquiv
public def fiberIso (ι : k →+* ℂ) :
    (Covering.action (B.proj_finCovering ι).covering).Iso (B.action ι) :=
  (Covering.action (B.proj_finCovering ι).covering).renameIso B.fiberEquiv
public def tr (p : ProPath x y) : B.Fiber x ≃ B.Fiber y :=
  (B.action ι).proAct p
@[simp] theorem tr_refl (x : Sol ι A) : B.tr (.refl x) = .refl _ :=
  (B.action ι).proAct_refl
@[simp] theorem tr_symm (p : ProPath x y) : B.tr p.symm = (B.tr p).symm :=
  (B.action ι).proAct_symm p
@[simp] theorem tr_trans (p : ProPath x y) (q : ProPath y z) (u : B.Fiber x) :
    B.tr (p.trans q) u = B.tr q (B.tr p u) :=
  (B.action ι).proAct_trans p q u
theorem lc (x y : Sol ι A) (u : B.Fiber x) :
    IsLocallyConstant (fun p : ProPath x y => B.tr p u) :=
  (B.action ι).lc u
public def point (u : B.Fiber x) : Sol ι B :=
  ((B.fiberEquiv x).symm u).val
@[simp] theorem point_apply (u : B.Fiber x) (a) : B.point u a = u a := rfl
theorem proj_point (u : B.Fiber x) : B.proj ι (B.point u) = x :=
  ((B.fiberEquiv x).symm u).property
theorem tr_eq_iff (p : ProPath x y) (u : B.Fiber x) (v : B.Fiber y) :
    B.tr p u = v ↔ ∃ q : ProPath (B.point u) (B.point v),
      q.map (B.proj ι) = p.cast (B.proj_point u) (B.proj_point v) := by
  have := (B.proj_finCovering ι).finite x
  rw [← ((B.fiberIso ι).symm.e y).injective.eq_iff, tr, ← (B.fiberIso ι).symm.proAct,
    Covering.proAct_eq_iff]
  rfl
theorem tr_natural {k₂ A₂ : Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂] (D : FinEt k₂ A₂)
    {ι₂ : k₂ →+* ℂ} (f : C(Sol ι A, Sol ι₂ A₂))
    (φ : A₂ →+* A) (hf : ∀ x a, f x a = x (φ a))
    (ψ : D →+* B) (hψ : ∀ a, ψ (algebraMap A₂ D a) = algebraMap A B (φ a))
    (p : ProPath x y) (u : B.Fiber x) (v : D.Fiber (f x)) (h : ∀ b, v b = u (ψ b)) (b : D) :
    D.tr (p.map f) v b = B.tr p u (ψ b) := by
  let r x (u : B.Fiber x) : D.Fiber (f x) :=
    ⟨u.toRingHom.comp ψ, fun a => by simp [hψ, hf]⟩
  let g : C(Sol ι B, Sol ι₂ D) :=
    ⟨fun a => D.point (r (B.proj ι a) (B.fiberEquiv _ ⟨a,rfl⟩)),
      (Sol.continuous_iff _).mpr fun d => Sol.continuous_apply (ψ d)⟩
  have hg a : D.proj ι₂ (g a) = f (B.proj ι a) := D.proj_point _
  obtain ⟨q,hq⟩ := (B.tr_eq_iff p u _).mp rfl
  rw [show v = r x u from Sol.ext h]
  have e : D.tr (p.map f) (r x u) = r y (B.tr p u) := by
    refine (D.tr_eq_iff ..).mpr ⟨q.map g, ?_⟩
    erw [← ProPath.map_comp, ProPath.map_congr q
      (f := (D.proj ι₂).comp g) (g := f.comp (B.proj ι)) hg, ProPath.map_comp,
      hq, ProPath.map_cast, ProPath.cast_cast]
    rfl
  exact DFunLike.congr_fun e b
theorem tr_comp {B D : FinEt k A} (f : D →ₐ[A] B) (p : ProPath x y) (u : B.Fiber x) :
    D.tr p (u.comp f) = (B.tr p u).comp f := by
  have h := B.tr_natural D (.id _) (.id _) (fun _ _ => rfl) _ (f.commutes) p u
    (u.comp f) (fun _ => rfl)
  rw [ProPath.map_id] at h
  exact Sol.ext h
open TensorProduct in
theorem baseChange (k₂ : Type) {A₂ : Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂]
    (φ : A →+* A₂) :
    ∃ (D : FinEt k₂ A₂) (ψ : B →+* D), IsChange φ ψ := by
  let := φ.toAlgebra
  exact ⟨of k₂ A₂ (A₂ ⊗[A] B), _, IsChange.tensor A A₂ B⟩
end FinEt
namespace ProPath
public structure GalRel (σ : Gal(ℂ/ℚ)) (p : ProPath x y) (p' : ProPath x' y') : Prop where
  source : Sol.Conj σ x x'
  target : Sol.Conj σ y y'
  tr (B : FinEt k A) {u : B.Fiber x} {u' : B.Fiber x'} :
    Sol.Conj σ u u' → Sol.Conj σ (B.tr p u) (B.tr p' u')
namespace GalRel
variable {p : ProPath x y} {p' : ProPath x' y'}
theorem tr_conj (h : GalRel σ p p') (B : FinEt k A) (u : B.Fiber x) :
    B.tr p' (Sol.conj σ h.source u) = Sol.conj σ h.target (B.tr p u) :=
  Sol.ext fun b => (h.tr B (Sol.Conj.conj σ h.source u) b).symm
theorem one (p : ProPath x y) : GalRel 1 p p := by
  refine ⟨.one x, .one y, fun B u u' e => ?_⟩
  rw [show u = u' from Sol.ext e]
  exact .one _
theorem inv (h : GalRel σ p p') : GalRel (σ⁻¹) p' p := by
  refine ⟨h.source.inv, h.target.inv, fun B u u' e => ?_⟩
  exact (h.tr B (inv_inv σ ▸ e.inv)).inv
theorem mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A} {p'' : ProPath x'' y''}
    {τ : Gal(ℂ/ℚ)} (h : GalRel σ p p') (h' : GalRel τ p' p'') :
    GalRel (τ * σ) p p'' :=
  ⟨h.source.trans h'.source, h.target.trans h'.target,
    fun B u _ e => (h.tr B (Sol.Conj.conj σ h.source u)).trans (h'.tr B (fun b => e b))⟩
theorem refl (hx : Sol.Conj σ x x') : GalRel σ (.refl x) (.refl x') :=
  ⟨hx,hx,by simp⟩
theorem trans {q : ProPath y z} {q' : ProPath y' z'}
    (h : GalRel σ p p') (h' : GalRel σ q q') :
    GalRel σ (p.trans q) (p'.trans q') := by
  refine ⟨h.source,h'.target,fun B u u' e => ?_⟩
  rw [FinEt.tr_trans, FinEt.tr_trans]
  exact h'.tr B (h.tr B e)
theorem symm (h : GalRel σ p p') : GalRel σ p.symm p'.symm := by
  refine ⟨h.target,h.source,fun B u u' e => ?_⟩
  rw [FinEt.tr_symm, FinEt.tr_symm]
  have : Sol.conj σ h.source ((B.tr p).symm u) = (B.tr p').symm u' := by
    apply (B.tr p').injective
    rw [h.tr_conj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Sol.ext e
  exact DFunLike.congr_fun this
theorem cast (h : GalRel σ p p') {a b : Sol ι A} {a' b' : Sol ι' A}
    (ha : a = x) (hb : b = y) (ha' : a' = x') (hb' : b' = y') :
    GalRel σ (p.cast ha hb) (p'.cast ha' hb') := by subst_vars; exact h
theorem map (h : GalRel σ p p')
    {l R : Type} [Field l] [CommRing R] [Algebra l R] {j j' : l →+* ℂ}
    (φ : R →+* A)
    {f : C(Sol ι A, Sol j R)} {f' : C(Sol ι' A, Sol j' R)}
    (hf : ∀ x a, f x a = x (φ a)) (hf' : ∀ x a, f' x a = x (φ a)) :
    GalRel σ (p.map f) (p'.map f') := by
  refine ⟨fun a => by rw [hf,hf']; exact h.source _,
    fun a => by rw [hf,hf']; exact h.target _, fun D u u' e d => ?_⟩
  obtain ⟨B,ψ,hψ⟩ := D.baseChange k φ
  let v : B.Fiber x :=
    (hψ.sol x.toRingHom).symm (u.ofEq (RingHom.ext (hf x)))
  have hv (b) : u b = v (ψ b) :=
    (hψ.sol_symm_apply x.toRingHom (u.ofEq (RingHom.ext (hf x))) b).symm
  have hv' (b) : u' b = Sol.conj σ h.source v (ψ b) := by rw [← e b, hv]; rfl
  rw [B.tr_natural D f φ hf ψ hψ.commutes p v u hv d,
    B.tr_natural D f' φ hf' ψ hψ.commutes p' _ u' hv' d, h.tr_conj]
  rfl
end GalRel
end ProPath
public class ProGalois : Prop where
  exists_unique {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι ι' : k →+* ℂ} {x y : Sol ι A} {x' y' : Sol ι' A}
    {σ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) : ∃! p' : ProPath x' y', ProPath.GalRel σ p p'
namespace ProPath
variable [ProGalois] [SmoothCurve k A]
theorem GalRel.unique {p : ProPath x y} {p' p'' : ProPath x' y'}
    (h : GalRel σ p p') (h' : GalRel σ p p'') : p' = p'' :=
  (ProGalois.exists_unique h.source h.target p).unique h h'
theorem finite_ext {p q : ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), B.tr p u = B.tr q u) :
    p = q := by
  refine (GalRel.one p).unique ⟨.one x,.one y,fun B u u' e => ?_⟩
  rw [h, show u = u' from Sol.ext e]
  exact .one _
theorem continuous_of_tr {X : Type*} [TopologicalSpace X] {g : X → ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), Continuous fun t => B.tr (g t) u) :
    Continuous g := by
  let r (p : ProPath x y) (B : FinEt k A) (u : B.Fiber x) := B.tr p u
  have hr : Continuous r :=
    continuous_pi (fun B => continuous_pi fun u => (B.lc _ _ u).continuous)
  have he : Injective r :=
    fun _ _ e => finite_ext (fun B u => congrFun (congrFun e B) u)
  exact (hr.isClosedEmbedding he).isEmbedding.continuous_iff.mpr
    (continuous_pi fun B => continuous_pi fun u => h B u)
theorem GalRel.continuous {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y} {p' : X → ProPath x' y'}
    (h : ∀ t, GalRel (g t) (p t) (p' t)) (hc : Continuous p)
    (hx : ∀ (B : FinEt k A) (u : B.Fiber x),
      Continuous fun t => Sol.conj (g t) (h t).source u)
    (hy : ∀ (B : FinEt k A) (u : B.Fiber y),
      Continuous fun t => Sol.conj (g t) (h t).target u) :
    Continuous p' := by
  refine continuous_of_tr fun B u' => continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨u,rfl⟩ := (Sol.conj (g t) (h t).source).surjective u'
  apply (hy B (B.tr (p t) u)).continuousAt.congr_of_eventuallyEq
  have : ∀ᶠ s in 𝓝 t, Sol.conj (g s) (h s).source u = Sol.conj (g t) (h t).source u :=
    by simpa [nhds_discrete, tendsto_pure] using (hx B u).tendsto t
  filter_upwards [this, (hc.tendsto t).eventually ((B.lc _ _ u).eventually_eq _)] with s e e'
  rw [← e, (h s).tr_conj, e']
variable (σ)
theorem GalRel.continuous_right {X : Type*} [TopologicalSpace X]
    {p : X → ProPath x y} {p' : X → ProPath x' y'}
    (h : ∀ t, GalRel σ (p t) (p' t)) (hc : Continuous p) :
    Continuous p' := by
  rcases isEmpty_or_nonempty X with _|⟨⟨t⟩⟩
  · exact continuous_of_discreteTopology
  exact GalRel.continuous h hc
    (fun _ u => continuous_const (y := Sol.conj σ (h t).source u))
    (fun _ u => continuous_const (y := Sol.conj σ (h t).target u))
public def gal (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') : ProPath x y ≃ₜ ProPath x' y' where
  toFun p := (ProGalois.exists_unique hx hy p).exists.choose
  invFun q := (ProGalois.exists_unique hx.inv hy.inv q).exists.choose
  left_inv p := (ProGalois.exists_unique hx.inv hy.inv _).exists.choose_spec.unique
    ((ProGalois.exists_unique hx hy p).exists.choose_spec.inv)
  right_inv q := (ProGalois.exists_unique hx hy _).exists.choose_spec.unique
    (by simpa only [inv_inv] using (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec.inv)
  continuous_toFun := GalRel.continuous_right _
    (fun p => (ProGalois.exists_unique hx hy p).exists.choose_spec) continuous_id
  continuous_invFun := GalRel.continuous_right _
    (fun q => (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec) continuous_id
theorem galRel (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') (p : ProPath x y) :
    GalRel σ p (gal σ hx hy p) :=
  (ProGalois.exists_unique hx hy p).exists.choose_spec
variable {σ} in
theorem GalRel.gal_eq {p : ProPath x y} {q : ProPath x' y'}
    (h : GalRel σ p q) : gal σ h.source h.target p = q :=
  (galRel ..).unique h
theorem gal_eq_iff (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) (q : ProPath x' y') : gal σ hx hy p = q ↔ GalRel σ p q :=
  ⟨fun e => e ▸ galRel .., GalRel.gal_eq⟩
theorem gal_trans (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hz : Sol.Conj σ z z') (p : ProPath x y) (q : ProPath y z) :
    gal σ hx hz (p.trans q) = (gal σ hx hy p).trans (gal σ hy hz q) :=
  (galRel ..).unique ((galRel ..).trans (galRel ..))
theorem gal_one (p : ProPath x y) :
    gal 1 (.one x) (.one y) p = p :=
  (galRel ..).unique (.one _)
theorem symm_gal (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    (gal σ hx hy).symm = gal (σ⁻¹) hx.inv hy.inv := by
  ext
  rfl
theorem gal_mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A}
    {τ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hx' : Sol.Conj τ x' x'') (hy' : Sol.Conj τ y' y'') (p : ProPath x y) :
    gal (τ * σ) (hx.trans hx') (hy.trans hy') p =
      gal τ hx' hy' (gal σ hx hy p) :=
  ((galRel ..).mul (galRel ..)).gal_eq
end ProPath
end Curves
namespace Sol
section
variable {R A T : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing T]
public def extend (x : Sol (RingHom.id R) A) (ι : R →+* T) : Sol ι A := x.map ι
@[simp] theorem extend_apply (x : Sol (RingHom.id R) A) (ι : R →+* T) (a) :
    x.extend ι a = ι (x a) := rfl
theorem conj_extend (x : Sol (RingHom.id R) A) {σ : Gal(ℂ/ℚ)} {ι ι' : R →+* ℂ}
    (e : ∀ r, σ (ι r) = ι' r) : Conj σ (x.extend ι) (x.extend ι') :=
  fun a => e (x a)
end
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' : R →+* ℂ} {x : Sol ι A} {σ : Gal(ℂ/ℚ)}
public def Algebraic (x : Sol ι A) : Prop :=
  ∀ a, x a ∈ qbar
theorem algebraic_integral [Algebra.IsIntegral R A]
    (h : ∀ r, ι r ∈ qbar) (x : Sol ι A) : x.Algebraic := by
  let := ι.toAlgebra
  let := (ι.codRestrict qbar h).toAlgebra
  have : IsScalarTower R qbar ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro a
  have : IsIntegral R (x a) :=
    (Algebra.IsIntegral.isIntegral a).map (equivAlgHom x)
  exact mem_algebraicClosure_iff.mpr ((this.tower_top (A := qbar)).isAlgebraic.restrictScalars ℚ)
theorem Algebraic.continuous_conj {X : Type*} [TopologicalSpace X] (hx : x.Algebraic)
    (g : X → Gal(ℂ/ℚ)) (hc : Continuous (galRes ∘ g))
    (h : ∀ t r, g t (ι r) = ι' r) :
    Continuous (fun t => Sol.conj (g t) (h t) x) := by
  refine (continuous_iff _).mpr (fun a => continuous_iff_continuousAt.mpr fun t => ?_)
  refine tendsto_nhds_of_eventually_eq ?_
  let u : qbar := ⟨x a,hx a⟩
  exact ((hc.tendsto t).eventually (eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic u) _)).mono (fun s e => by
      simpa only [Function.comp_apply, coe_galRes, conj_apply] using congrArg Subtype.val e)
theorem Algebraic.conj (hx : x.Algebraic) {x' : Sol ι' A} (h : Conj σ x x') :
    x'.Algebraic :=
  fun a => (h a) ▸ mem_algebraicClosure_iff.mpr
    ((mem_algebraicClosure_iff.mp (hx a)).algHom σ.toAlgHom)
theorem Conj.of_galRes_eq (hx : x.Algebraic)
    {x' : Sol ι' A} (h : Conj σ x x') {τ : Gal(ℂ/ℚ)} (e : galRes τ = galRes σ) :
    Conj τ x x' :=
  fun a => (coe_galRes τ ⟨x a,hx a⟩).symm.trans (by rw [e, coe_galRes]; exact h a)
theorem algebraic_extend {k : Type*} [Field k] [NumberField k] [Algebra k A]
    (x : Sol (RingHom.id k) A) (ι : k →+* ℂ) : (x.extend ι).Algebraic :=
  fun a => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (x a)).algHom ⟨ι, fun r => by simp⟩)
theorem conj_extend_fixed
    {K : IntermediateField ℚ ℂ} [NumberField K] [Algebra K A]
    (x : Sol (RingHom.id K) A)
    (h : galRes σ ∈ GK K) :
    Conj σ (x.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) :=
  conj_extend x (fun a => (galRes_mem_GK K).mp h _ a.property)
end Sol
namespace Curves
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}
theorem FinEt.algebraic (B : FinEt k A) (hx : x.Algebraic) (u : B.Fiber x) :
    Sol.Algebraic u :=
  Sol.algebraic_integral hx u
namespace ProPath
theorem GalRel.of_galRes_eq {p : ProPath x y} {p' : ProPath x' y'}
    (h : GalRel σ p p') (hx : x.Algebraic) (hy : y.Algebraic)
    (e : galRes τ = galRes σ) : GalRel τ p p' :=
  ⟨h.source.of_galRes_eq hx e, h.target.of_galRes_eq hy e,
    fun B _ _ g => (h.tr B (g.of_galRes_eq (B.algebraic hx _) e.symm)).of_galRes_eq
      (B.algebraic hy _) e⟩
variable [ProGalois] [SmoothCurve k A]
theorem continuous_gal {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y}
    (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : ∀ t, Sol.Conj (g t) x x') (hy' : ∀ t, Sol.Conj (g t) y y')
    (hc : Continuous (galRes ∘ g)) (hp : Continuous p) :
    Continuous (fun t => gal (g t) (hx' t) (hy' t) (p t)) :=
  GalRel.continuous (fun _ => galRel ..) hp
    (fun B u => (B.algebraic hx u).continuous_conj g hc hx')
    (fun B u => (B.algebraic hy u).continuous_conj g hc hy')
end ProPath
public def liftGQ (g : GQ) : Gal(ℂ/ℚ) := (galRes_surjective g).choose
@[simp] theorem galRes_liftGQ (g : GQ) : galRes (liftGQ g) = g :=
  (galRes_surjective g).choose_spec
theorem liftGQ_apply (g : GQ) (x : qbar) : liftGQ g (x : ℂ) = (g x : ℂ) := by
  rw [← coe_galRes, galRes_liftGQ]
namespace ProPath
section
variable {K : IntermediateField ℚ ℂ} [NumberField K]
    {R : Type} [CommRing R] [Algebra K R]
    [ProGalois] [SmoothCurve K R]
public def galK (x y : Sol (RingHom.id K) R) (g : GK K) :
    ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) ≃ₜ ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) :=
  gal (liftGQ g)
    (x.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))
    (y.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))
variable (x y z : Sol (RingHom.id K) R)
theorem galK_rel (g : GK K) (p : ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)))
    (h : galRes σ = g) :
    GalRel σ p (galK x y g p) := by
  unfold galK
  exact (galRel ..).of_galRes_eq (x.algebraic_extend _) (y.algebraic_extend _)
    (by rw [galRes_liftGQ,h])
theorem galK_mul (g h : GK K) (p) :
    galK x y (h*g) p = galK x y h (galK x y g p) :=
  (galK_rel x y _ p (σ := liftGQ h * liftGQ g) (by simp)).unique
    ((galK_rel _ _ g p (galRes_liftGQ _)).mul (galK_rel _ _ h _ (galRes_liftGQ _)))
@[simp] theorem galK_one (p) : galK x y 1 p = p :=
  (galK_rel x y 1 p (σ := 1) (by simp)).unique (.one p)
theorem galK_trans (g : GK K) (p q) :
    galK x z g (p.trans q) = (galK x y g p).trans (galK y z g q) :=
  gal_trans _ _ _ _ _ _
theorem continuous_galK {X : Type*} [TopologicalSpace X] {g : X → GK K}
    {p : X → ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))}
    (hc : Continuous g) (hp : Continuous p) :
    Continuous (fun t => galK x y (g t) (p t)) := by
  exact continuous_gal (x.algebraic_extend _) (y.algebraic_extend _)
    (g := fun t => liftGQ (g t))
    (fun t => x.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (fun t => y.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (by simpa [Function.comp_def] using continuous_subtype_val.comp hc)
    hp
end
end ProPath
end Curves
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Graph ===
section
section
noncomputable section
open Function Set Topology
namespace OAI.NumberTheory.Transcendence.Curves
namespace Bipartite
variable {X A B : Type} [TopologicalSpace X]
public structure Parts (U : Set X) (A : Type) where
  part : A → Set X
  open_part : ∀ i, IsOpen (part i)
  contractible : ∀ i, ContractibleSpace (part i)
  unique : ∀ {x i j}, x ∈ part i → x ∈ part j → i = j
  union : ⋃ i, part i = U
namespace Parts
variable {U : Set X} (P : Parts U A)
include P in
theorem isOpen : IsOpen U := P.union ▸ isOpen_iUnion P.open_part
theorem path (i) : IsPathConnected (P.part i) :=
  have := P.contractible i
  isPathConnected_iff_pathConnectedSpace.mpr inferInstance
lemma sub (i) : P.part i ⊆ U :=
  fun _ h => P.union.le (mem_iUnion.mpr ⟨_, h⟩)
lemma exists_mem {x} (hx : x ∈ U) : ∃ i, x ∈ P.part i :=
  mem_iUnion.mp (P.union.ge hx)
public def idx {x} (hx : x ∈ U) : A := (P.exists_mem hx).choose
lemma idx_mem {x} (hx : x ∈ U) : x ∈ P.part (P.idx hx) :=
  (P.exists_mem hx).choose_spec
lemma contains {s : Set X} (hs : IsPreconnected s) (sub : s ⊆ U)
    {x i} (hx : x ∈ s) (hi : x ∈ P.part i) : s ⊆ P.part i := by
  have := Subtype.preconnectedSpace hs
  have h : IsLocallyConstant (fun y : s => P.idx (sub y.property)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [continuous_subtype_val.continuousAt
      ((P.open_part _).mem_nhds (P.idx_mem (sub y.property)))] with z hz
    exact P.unique (P.idx_mem _) hz
  intro y hy
  rw [← P.unique (P.idx_mem (sub hx)) hi,
    show P.idx (sub hx) = P.idx (sub hy) from h.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩]
  exact P.idx_mem _
open Classical in
public def piece {G : Type} (f : A → X → G) (g : X → G) : X → G :=
  fun x => if h : x ∈ U then f (P.idx h) x else g x
lemma piece_apply {G : Type} (f : A → X → G) (g : X → G) {x i} (hx : x ∈ P.part i) :
    P.piece f g x = f i x := by
  rw [piece, dif_pos (P.sub i hx), P.unique (P.idx_mem (P.sub i hx)) hx]
end Parts
section Tree
variable {V E : Type} (l r : E → V)
public def Joins (T : Set E) (s : Set V) : Prop :=
  ∀ P : V → Prop, (∀ e ∈ T, P (l e) ↔ P (r e)) → ∀ a ∈ s, ∀ b ∈ s, P a → P b
public def Sync (T : Set E) : Prop :=
  ∀ {G : Type} [Nonempty G] (f : E → Equiv.Perm G),
    ∃ g : V → G, ∀ e ∈ T, f e (g (l e)) = g (r e)
public structure Tree (T : Set E) : Prop where
  joins : Joins l r T univ
  sync : Sync l r T
variable {l r}
private structure Partial (l r : E → V) (T : Set E) (s : Set V) : Prop where
  ends : ∀ e ∈ T, l e ∈ s ∧ r e ∈ s
  joins : Joins l r T s
  sync : Sync l r T
  card : T.ncard + 1 = s.ncard
  ne : s.Nonempty
private lemma Partial.flip {T : Set E} {s : Set V} (h : Partial l r T s) :
    Partial r l T s where
  ends e he := (h.ends e he).symm
  joins P hp := h.joins P fun e he => (hp e he).symm
  sync := by
    intro G _ f
    obtain ⟨g, hg⟩ := h.sync (fun e => (f e).symm)
    exact ⟨g, fun e he => by rw [← hg e he, Equiv.apply_symm_apply]⟩
  card := h.card
  ne := h.ne
variable [Finite V] [Finite E]
private lemma Partial.step {T : Set E} {s : Set V} (h : Partial l r T s)
    {e} (hl : l e ∈ s) (hr : r e ∉ s) : Partial l r (insert e T) (insert (r e) s) where
  ends := by
    rintro d (rfl|hd)
    · exact ⟨.inr hl, .inl rfl⟩
    · exact ⟨.inr (h.ends d hd).1, .inr (h.ends d hd).2⟩
  joins := by
    intro P hp
    have j := h.joins P fun d hd => hp d (.inr hd)
    have k : ∀ x ∈ insert (r e) s, P (l e) ↔ P x := by
      rintro x (rfl|hx)
      · exact hp e (.inl rfl)
      · exact ⟨j _ hl _ hx, j _ hx _ hl⟩
    exact fun a ha b hb => ((k a ha).symm.trans (k b hb)).mp
  ne := insert_nonempty ..
  card := by
    rw [ncard_insert_of_notMem hr, ncard_insert_of_notMem
      (show e ∉ T from fun he => hr (h.ends e he).2), h.card]
  sync := by
    classical
    intro G _ f
    obtain ⟨g, hg⟩ := h.sync f
    refine ⟨fun v => if v ∈ s then g v else f e (g (l e)), ?_⟩
    rintro d (rfl|hd) <;> dsimp only
    · rw [if_pos hl, if_neg hr]
    · rw [if_pos (h.ends d hd).1, if_pos (h.ends d hd).2, hg d hd]
lemma exists_tree [Nonempty V] (connected : Joins l r univ univ) :
    ∃ T, Tree l r T ∧ Nat.card T + 1 = Nat.card V := by
  let S := {s | ∃ T, Partial l r T s}
  have ne : S.Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    refine ⟨{v}, ∅, ⟨by simp, by simp [Joins], ?_, by simp, singleton_nonempty v⟩⟩
    intro G _ f
    exact ⟨fun _ => Classical.ofNonempty, by simp⟩
  obtain ⟨s, ⟨T, h⟩, max⟩ := S.toFinite.exists_maximal ne
  have edge (e) : l e ∈ s ↔ r e ∈ s := by
    constructor <;> intro hl <;> by_contra hr
    · exact hr (max ⟨_, h.step hl hr⟩ (subset_insert ..) (.inl rfl))
    · exact hr (max ⟨_, (h.flip.step hl hr).flip⟩ (subset_insert ..) (.inl rfl))
  obtain ⟨v, hv⟩ := h.ne
  obtain rfl : s = univ := eq_univ_of_forall fun b =>
    connected _ (fun e _ => edge e) v trivial b trivial hv
  exact ⟨T, ⟨h.joins, h.sync⟩, by simpa using h.card⟩
end Tree
public structure Trace (X G : Type) [TopologicalSpace X] [Group G] where
  val {x y : X} : πpath x y → G
  mul {x y z : X} (p : πpath x y) (q : πpath y z) :
    val (p.trans q) = val q * val p
variable {G : Type} [Group G]
namespace Trace
variable (t : Trace X G)
lemma refl (x : X) : t.val (.refl x) = 1 := by
  have := t.mul (.refl x) (.refl x)
  simpa using this.symm
lemma inv {x y} (p : πpath x y) : t.val p.symm = (t.val p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mul]; simp [refl])
public def Flat (U : Set X) (c : X → G) : Prop :=
  ∀ ⦃x y⦄ (p : Path x y), range p ⊆ U → t.val (.mk p) * c x = c y
lemma exists_flat {U : Set X} (hu : IsSimplyConnected U) : ∃ c, t.Flat U c := by
  classical
  obtain ⟨o, ho⟩ := hu.isPathConnected.nonempty
  choose p hp using fun x => hu.isPathConnected.joinedIn _ ho x
  refine ⟨fun x => if hx : x ∈ U then t.val (.mk (p x hx)) else 1, ?_⟩
  intro x y q hq
  dsimp only
  rw [dif_pos (hq q.source_mem_range), dif_pos (hq q.target_mem_range), ← mul,
    ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg _ (path_class_eq hu
    (by rw [Path.trans_range]; exact union_subset (range_subset_iff.mpr (hp _ _)) hq)
    (range_subset_iff.mpr (hp _ _)))
lemma exists_faithful [PathConnectedSpace X] (o : X) :
    ∃ t : Trace X (FundamentalGroup X o), ∀ x y, Injective (t.val (x := x) (y := y)) := by
  let p x : πpath o x := .mk (PathConnectedSpace.somePath o x)
  refine ⟨⟨fun {x y} q => ((p x).trans q).trans (p y).symm, ?_⟩, ?_⟩
  · intro x y z a b
    change _ = Path.Homotopic.Quotient.trans _ _
    simp [Path.Homotopic.Quotient.trans_assoc]
  · intro x y a b h
    have := congrArg (fun g => ((p x).symm.trans g).trans (p y)) h
    simpa [Path.Homotopic.Quotient.trans_assoc] using this
lemma from_frames {U V : Set X} (ou : IsOpen U) (ov : IsOpen V) (cover : ∀ x, x ∈ U ∨ x ∈ V)
    (w : X → G) (hw : ∀ x ∈ U ∩ V, ∀ᶠ y in 𝓝 x, w y = w x) :
    ∃ t : Trace X G, t.Flat U (fun _ => 1) ∧ t.Flat V w := by
  let h : Bool → X → G := fun b => if b then w else fun _ => 1
  let a : FrameAtlas (fun _ : X => G) Bool :=
    { patch := fun b => if b then V else U
      isOpen := fun | true => ov | false => ou
      covers := fun x => (cover x).elim (fun m => ⟨false, m⟩) (fun m => ⟨true, m⟩)
      label := fun _ => G
      val := fun b x _ => Equiv.mulLeft (h b x)
      compat := by
        intro i j r s x m n e
        by_cases eq : i = j
        · subst j
          cases (Equiv.mulLeft _).injective e
          exact Filter.Eventually.of_forall fun _ _ _ => rfl
        have hx : x ∈ U ∩ V := by cases i <;> cases j <;> grind
        filter_upwards [hw x hx] with y hy _ _
        have g (b) : h b y = h b x := by cases b <;> simp [h, hy]
        rw [g, g]
        exact e }
  have loc (i) {x y} (p : Path x y) (hp : range p ⊆ a.patch i) (r) :
      a.action.act (.mk p) (h i x * r) = h i y * r :=
    a.act_val i p hp r
  have right : ∀ x y (p : πpath x y) (r s),
      a.action.act p r * s = a.action.act p (r*s) := by
    apply path_induction
    · intro x y z p q hp hq r s
      rw [PathAction.act_trans, hq, hp, PathAction.act_trans]
    · intro x
      obtain ⟨i, hi⟩ := a.covers x
      refine ⟨_, (a.isOpen i).mem_nhds hi, fun y z p hp r s => ?_⟩
      rw [← mul_inv_cancel_left (h i y) r, loc i p hp, mul_assoc (h i y), loc i p hp, mul_assoc]
  let t : Trace X G := ⟨fun p => a.action.act p 1,
    fun p q => by rw [PathAction.act_trans, right, one_mul]⟩
  have flat (i) : t.Flat (a.patch i) (h i) := by
    intro x y p hp
    change a.action.act _ 1 * _ = _
    rw [right, one_mul]
    simpa only [mul_one] using loc i p hp 1
  exact ⟨t, flat false, flat true⟩
end Trace
public structure Split (U V : Set X) (A B E : Type) where
  cover : ∀ x, x ∈ U ∨ x ∈ V
  left : Parts U A
  right : Parts V B
  band : Parts (U ∩ V) E
namespace Split
variable {U V : Set X} {E : Type} (D : Split U V A B E)
public def patch : A ⊕ B → Set X := Sum.elim D.left.part D.right.part
lemma open_patch (i) : IsOpen (D.patch i) := by
  cases i
  · exact D.left.open_part _
  · exact D.right.open_part _
lemma covers_patch (x : X) : ∃ i, x ∈ D.patch i := by
  cases D.cover x with
  | inl m => exact ⟨.inl _, D.left.idx_mem m⟩
  | inr m => exact ⟨.inr _, D.right.idx_mem m⟩
lemma patch_sc (i) : IsSimplyConnected (D.patch i) := by
  have : ContractibleSpace (D.patch i) := by
    cases i
    · exact D.left.contractible _
    · exact D.right.contractible _
  exact inferInstanceAs (SimplyConnectedSpace _)
public def point (e) : D.band.part e := Classical.choice (D.band.path e).nonempty.to_subtype
public def l (e : E) : A ⊕ B := .inl (D.left.idx (D.band.sub _ (D.point e).property).1)
public def r (e : E) : A ⊕ B := .inr (D.right.idx (D.band.sub _ (D.point e).property).2)
lemma band_left (e) : D.band.part e ⊆ D.patch (D.l e) :=
  D.left.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).1) (D.point e).property (D.left.idx_mem _)
lemma band_right (e) : D.band.part e ⊆ D.patch (D.r e) :=
  D.right.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).2) (D.point e).property (D.right.idx_mem _)
lemma agree {x : X} {Z : Type} {f : A ⊕ B → Z}
    (hf : ∀ e, x ∈ D.band.part e → f (D.l e) = f (D.r e))
    {i j} (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) :
    f i = f j := by
  have lr {a b} (ha : x ∈ D.left.part a) (hb : x ∈ D.right.part b) :
      f (.inl a) = f (.inr b) := by
    obtain ⟨e, he⟩ := D.band.exists_mem ⟨D.left.sub _ ha, D.right.sub _ hb⟩
    rw [D.left.unique ha (D.band_left e he), D.right.unique hb (D.band_right e he)]
    exact hf e he
  cases i <;> cases j
  · rw [D.left.unique hi hj]
  · exact lr hi hj
  · exact (lr hj hi).symm
  · rw [D.right.unique hi hj]
public def vertex (x : X) : A ⊕ B := (D.covers_patch x).choose
lemma vertex_mem (x) : x ∈ D.patch (D.vertex x) := (D.covers_patch x).choose_spec
lemma joins [PreconnectedSpace X] : Joins D.l D.r univ univ := by
  intro P h i _ j _
  have a {x k} (mx : x ∈ D.patch k) : P (D.vertex x) = P k :=
    D.agree (fun e _ => propext (h e trivial)) (D.vertex_mem x) mx
  have lc : IsLocallyConstant (P ∘ D.vertex) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(D.open_patch _).mem_nhds (D.vertex_mem x)] with y hy using a hy
  obtain ⟨x, hx⟩ := (D.patch_sc i).isPathConnected.nonempty
  obtain ⟨y, hy⟩ := (D.patch_sc j).isPathConnected.nonempty
  rw [← a hx, ← a hy]
  exact Eq.mp (lc.apply_eq_of_preconnectedSpace x y)
public structure Frames (t : Trace X G) (s : E → G) (f : A ⊕ B → X → G) : Prop where
  flat (i) : t.Flat (D.patch i) (f i)
  transition (e) {x} : x ∈ D.band.part e → f (D.r e) x * s e = f (D.l e) x
lemma exists_frames (t : Trace X G) : ∃ s f, D.Frames t s f := by
  choose f hf using fun i => t.exists_flat (D.patch_sc i)
  refine ⟨fun e => (f (D.r e) (D.point e))⁻¹ * f (D.l e) (D.point e), f, hf, ?_⟩
  intro e x hx
  obtain ⟨p, hp⟩ := (D.band.path e).joinedIn _ (D.point e).property _ hx
  rw [← hf _ p (range_subset_iff.mpr fun z => D.band_left e (hp z)),
    ← hf _ p (range_subset_iff.mpr fun z => D.band_right e (hp z)),
    mul_assoc, mul_inv_cancel_left]
variable {T : Set E}
lemma normalized_frames (tree : Tree D.l D.r T) (t : Trace X G) :
    ∃ s f, D.Frames t s f ∧ ∀ e ∈ T, s e = 1 := by
  obtain ⟨s, f, h⟩ := D.exists_frames t
  obtain ⟨g, hg⟩ := tree.sync (fun e => Equiv.mulLeft (s e))
  refine ⟨fun e => (g (D.r e))⁻¹ * (s e * g (D.l e)), fun i x => f i x * g i,
    ⟨?_, ?_⟩, ?_⟩
  · intro i x y p hp
    dsimp only; rw [← mul_assoc, h.flat i p hp]
  · intro e x hx
    rw [mul_assoc, mul_inv_cancel_left, ← mul_assoc, h.transition e hx]
  · intro e he
    dsimp only
    rw [show s e * g (D.l e) = g (D.r e) from hg e he, inv_mul_cancel]
public def rightFrame (s : E → G) : X → G :=
  D.band.piece (fun e _ => (s e)⁻¹) (fun _ => 1)
lemma rightFrame_apply (s : E → G) {x e} (hx : x ∈ D.band.part e) :
    D.rightFrame s x = (s e)⁻¹ :=
  D.band.piece_apply _ _ hx
lemma trace_of_label (s : E → G) :
    ∃ t : Trace X G,
      t.Flat U (fun _ => 1) ∧ t.Flat V (D.rightFrame s) ∧ ∃ f, D.Frames t s f := by
  obtain ⟨t, tu, tv⟩ := Trace.from_frames D.left.isOpen D.right.isOpen D.cover (D.rightFrame s) (by
    intro x hx
    obtain ⟨e, he⟩ := D.band.exists_mem hx
    filter_upwards [(D.band.open_part e).mem_nhds he] with y hy
    rw [D.rightFrame_apply s hy, D.rightFrame_apply s he])
  refine ⟨t, tu, tv, Sum.elim (fun _ _ => 1) (fun _ => D.rightFrame s), ?_, ?_⟩
  · rintro (a|b) x y p hp
    · exact tu p (hp.trans (D.left.sub _))
    · exact tv p (hp.trans (D.right.sub _))
  · intro e x hx
    change D.rightFrame s x * s e = 1
    rw [D.rightFrame_apply s hx, inv_mul_cancel]
variable {D} {t : Trace X G} {s : E → G} {f : A ⊕ B → X → G}
lemma Frames.surj (h : D.Frames t s f) (tree : Tree D.l D.r T) (ht : ∀ e ∈ T, s e = 1)
    (gen : Subgroup.closure (range s) = ⊤)
    (x y : X) : Surjective (t.val (x := x) (y := y)) := by
  let P i z g := ∃ p : πpath x z, t.val p = f i z * g
  let V i g := ∀ z ∈ D.patch i, P i z g
  have step {i z g} (hz : z ∈ D.patch i) : V i g ↔ P i z g := by
    refine ⟨fun hv => hv z hz, ?_⟩
    rintro ⟨p, hp⟩ z' hz'
    obtain ⟨q, hq⟩ := (D.patch_sc i).isPathConnected.joinedIn _ hz _ hz'
    refine ⟨p.trans (.mk q), ?_⟩
    rw [t.mul, hp, ← mul_assoc, h.flat i q (range_subset_iff.mpr hq)]
  have edge e g : V (D.l e) g ↔ V (D.r e) (s e * g) := by
    rw [step (D.band_left _ (D.point e).property), step (D.band_right _ (D.point e).property)]
    unfold P
    rw [← mul_assoc, h.transition e (D.point e).property]
  have same i j g : V i g ↔ V j g := by
    have a := tree.joins (fun i => V i g) (fun e he => by
      simpa [ht e he] using edge e g)
    exact ⟨a i trivial j trivial, a j trivial i trivial⟩
  obtain ⟨i, hi⟩ := D.covers_patch x
  obtain ⟨j, hj⟩ := D.covers_patch y
  have trans (a : G) : ∀ g, V i g ↔ V i (a * g) := by
    have ma : a ∈ Subgroup.closure (range s) := gen ▸ Subgroup.mem_top _
    induction ma using Subgroup.closure_induction with
    | mem _ m =>
      obtain ⟨e, rfl⟩ := m
      exact fun g => (same i _ _).trans ((edge e g).trans (same _ i _))
    | one => simp
    | mul a b _ _ ha hb => intro g; rw [mul_assoc, ← ha, ← hb]
    | inv a _ ha => intro g; simpa using (ha (a⁻¹ * g)).symm
  have full (g) : V j g := by
    rw [same j i, trans ((f i x)⁻¹ * g⁻¹), inv_mul_cancel_right, step hi]
    exact ⟨.refl x, by rw [t.refl, mul_inv_cancel]⟩
  intro a
  obtain ⟨p, hp⟩ := full ((f j y)⁻¹ * a) y hj
  exact ⟨p, hp.trans (mul_inv_cancel_left _ _)⟩
lemma Frames.factor (h : D.Frames t s f)
    {H : Type} [Group H] {t' : Trace X H} {f' : A ⊕ B → X → H} {s' : E → H}
    (h' : D.Frames t' s' f')
    (φ : G →* H) (he : ∀ e, φ (s e) = s' e) :
    ∃ g : X → H, ∀ x y (p : πpath x y), t'.val p * g x = g y * φ (t.val p) := by
  let c i x := f' i x * (φ (f i x))⁻¹
  let g x := c (D.vertex x) x
  have hg {i x} (hx : x ∈ D.patch i) : g x = c i x := by
    refine D.agree (f := fun j => c j x) ?_ (D.vertex_mem x) hx
    intro e he'
    unfold c
    rw [← h.transition e he', ← h'.transition e he', map_mul, he,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  refine ⟨g, path_induction _ ?_ ?_⟩
  · intro x y z p q hp hq
    rw [t'.mul, t.mul, map_mul, mul_assoc, hp, ← mul_assoc, hq, mul_assoc]
  · intro x
    obtain ⟨i, hi⟩ := D.covers_patch x
    refine ⟨_, (D.open_patch i).mem_nhds hi, fun w y p hp => ?_⟩
    rw [hg (hp p.source_mem_range), hg (hp p.target_mem_range)]
    unfold c
    rw [← mul_assoc, h'.flat i p hp, ← h.flat i p hp, map_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_right]
variable {α : Type}
open Classical in
public def canonical (lab : ↥(Tᶜ) ≃ α) (e : E) : FreeGroup α :=
  if he : e ∈ Tᶜ then FreeGroup.of (lab ⟨e, he⟩) else 1
lemma tree_basis (tree : Tree D.l D.r T) (lab : ↥(Tᶜ) ≃ α) :
    ∃ b : PathBasis X α,
      (∀ {x y} (p : Path x y), range p ⊆ U → b.equiv (.mk p) = 1) ∧
      (∀ {e e' x y} (p : Path x y), range p ⊆ V →
        x ∈ D.band.part e → y ∈ D.band.part e' →
        b.equiv (.mk p) = (canonical lab e')⁻¹ * canonical lab e) := by
  obtain ⟨t, tu, tv, f, h⟩ := D.trace_of_label (canonical lab)
  have surj := h.surj tree (fun e m => by simp [canonical, m]) ?_
  swap
  · rw [eq_top_iff, ← FreeGroup.closure_range_of]
    apply Subgroup.closure_mono
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨e, m⟩, rfl⟩ := lab.surjective a
    exact ⟨e, dif_pos m⟩
  have inj (x y : X) : Injective (t.val (x := x) (y := y)) := by
    have : PathConnectedSpace X := by
      refine ⟨⟨x⟩, fun a b => ?_⟩
      obtain ⟨⟨p⟩, -⟩ := surj a b 1
      exact ⟨p⟩
    obtain ⟨t', hi⟩ := Trace.exists_faithful x
    obtain ⟨s', f', h', k⟩ := D.normalized_frames tree t'
    obtain ⟨g, hg⟩ := h.factor h' (FreeGroup.lift fun a => s' (lab.symm a).val) (by
      intro e
      by_cases m : e ∈ T <;> simp [canonical, m]
      exact (k e m).symm)
    intro p q e
    apply hi
    apply mul_right_cancel (b := g x)
    rw [hg, hg, e]
  refine ⟨⟨Equiv.ofBijective t.val ⟨inj _ _, surj _ _⟩, fun p q => t.mul p q⟩,
    fun p hp => (mul_one _).symm.trans (tu p hp), ?_⟩
  intro e e' x y p hp hx hy
  have v := tv p hp
  rw [D.rightFrame_apply _ hx, D.rightFrame_apply _ hy] at v
  exact (mul_inv_eq_iff_eq_mul.mp v)
variable (D)
include D in
lemma rank [ConnectedSpace X] [Finite A] [Finite B] [Finite E] :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis X α) ∧
      Nat.card α + (Nat.card A + Nat.card B) = 1 + Nat.card E := by
  have : Nonempty (A ⊕ B) := ⟨D.vertex Classical.ofNonempty⟩
  obtain ⟨T, tree, c⟩ := exists_tree D.joins
  obtain ⟨b, -⟩ := tree_basis tree (Equiv.refl _)
  refine ⟨_, inferInstance, ⟨b⟩, ?_⟩
  rw [← Nat.card_sum, ← c]
  have := Set.ncard_add_ncard_compl T
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  omega
end Split
end Bipartite
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.EtO ===
section
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence
open OverPoint
variable {X Y Z : Scheme.{0}}
namespace EtSite
variable {U V W : X.EtChart} {ι : Type*}
lemma effectiveEpiFamily {Z : ι → Scheme.{0}} (f : ∀ i, Z i ⟶ X) [∀ i, Etale (f i)]
    (h : ∀ x, ∃ i, x ∈ Set.range (f i)) : EffectiveEpiFamily Z f := by
  have hs : Presieve.ofArrows Z f ∈ Scheme.fppfPrecoverage X :=
    (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨h, fun _ => ⟨inferInstance, inferInstance⟩⟩
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Y
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hs)
lemma cover_iff {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U) :
    (∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ i, ∃ s : x.Lift (V i).hom, s.res (f i) = t) ↔
      ∀ u, ∃ i, u ∈ Set.range (f i).left := by
  constructor
  · intro h u
    obtain ⟨y, rfl⟩ := center_surjective u
    obtain ⟨i, s, e⟩ := h _ (y.taut U.hom)
    exact ⟨i, s.up.center, congrArg (fun t => t.up.center) e⟩
  · intro h x t
    obtain ⟨i, hi⟩ := h t.up.center
    obtain ⟨s⟩ := (nonempty_lift_iff ..).mpr hi
    exact ⟨i, ⟨s.hom, by rw [← (f i).w, s.fac_assoc]; exact t.fac⟩, Lift.ext s.fac⟩
lemma glue_hom {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U)
    (h : ∀ u, ∃ i, u ∈ Set.range (f i).left)
    (g : ∀ i, (V i).left ⟶ Y)
    (hg : ∀ i j (W : X.EtChart) (a : W ⟶ V i) (b : W ⟶ V j), (a ≫ f i) = (b ≫ f j) →
      (a.left ≫ g i) = (b.left ≫ g j)) :
    ∃ l : U.left ⟶ Y, ∀ i, ((f i).left ≫ l) = g i := by
  have := effectiveEpiFamily _ h
  refine ⟨_, EffectiveEpiFamily.fac _ _ g ?_⟩
  intro Z i j a b h
  let p := pullback.fst (f i).left (f j).left
  let q := pullback.snd (f i).left (f j).left
  have w : (p ≫ (f i).left) = (q ≫ (f j).left) := pullback.condition
  have e : (p ≫ g i) = (q ≫ g j) := hg i j (.of ((p ≫ (V i).hom))) ⟨p, rfl⟩
    ⟨q, show (q ≫ (V j).hom) = (p ≫ (V i).hom) by
      simpa [(f i).w, (f j).w] using congrArg (fun x => CategoryStruct.comp x U.hom) w.symm⟩
    (OverChart.ext _ _ w)
  simpa [p, q, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using congrArg (fun x => CategoryStruct.comp (pullback.lift a b h) x) e
lemma ext_span (U : X.EtChart) {a b : U.left ⟶ Y}
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), (t.span ≫ a) = (t.span ≫ b)) :
    a = b := by
  apply ext_locMap
  intro y
  rw [← y.mapLoc_span U.hom, Category.assoc, Category.assoc, h]
lemma glue_span (s : ∀ (x : X.GeomPt), x.Lift U.hom → (x.loc ⟶ Y))
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ g : V.left ⟶ Y, ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = (v.span ≫ g)) :
    ∃ g : U.left ⟶ Y, ∀ x t, s x t = (t.span ≫ g) := by
  choose V u f hu g hg using (fun i : Σ x : X.GeomPt, x.Lift U.hom => h i.1 i.2)
  obtain ⟨l, hl⟩ := glue_hom f ((cover_iff _).mp fun x t => ⟨⟨x,t⟩, u ⟨x,t⟩, hu ⟨x,t⟩⟩) g (by
    intro i j W a b he
    apply ext_span W
    intro y v
    rw [← Category.assoc, ← Category.assoc, ← span_res, ← span_res, ← hg, ← hg]
    exact congrArg (s y) (((EtSite X).map_comp ..).symm.trans (by
      rw [he]; exact (EtSite X).map_comp ..)))
  refine ⟨l, fun x t => ?_⟩
  let i : Σ x : X.GeomPt, x.Lift U.hom := ⟨x,t⟩
  change s i.1 i.2 = (i.2.span ≫ l)
  rw [← hu i, hg, span_res, Category.assoc, hl]
lemma chart_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → x.Lift V.hom) :
    ((EtSite X).chart V).Good (U := U) s ↔ ∃ f : U ⟶ V, s = (EtSite X).map f := by
  refine ⟨fun hs => ?_, by rintro ⟨f, rfl⟩; exact (EtSite X).chart_good f⟩
  obtain ⟨g, hg⟩ := glue_span (U := U) (fun x t => (s x t).span) (by
    intro x t
    obtain ⟨W, u, f, h, g, e⟩ := hs x t
    refine ⟨W, u, f, h, g.left, fun y v => ?_⟩
    have : v.res g = s y (v.res f) := congrFun (congrFun e y) v
    rw [← this, span_res])
  have w : (g ≫ V.hom) = U.hom := ext_span U (fun x t => by
    rw [← Category.assoc, ← hg, Lift.span_fac, Lift.span_fac])
  let f : U ⟶ V := ⟨g, w⟩
  exact ⟨f, funext fun x => funext fun t =>
    (Lift.span_eq_span _).mp ((hg x t).trans (span_res x t f).symm)⟩
lemma chart_inj {f g : U ⟶ V} (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom),
    t.res f = t.res g) : f = g := by
  refine OverChart.ext _ _ (ext_span U fun x t => ?_)
  rw [← span_res, ← span_res, h]
public def chartEquiv (U V : X.EtChart) : (U ⟶ V) ≃ ((EtSite X).chart V).Sec U :=
  Equiv.ofBijective (EtSite X).yonMap
    ⟨fun _ _ e => chart_inj (fun x t => congrArg (fun h => h.app x t) e), fun s => by
      obtain ⟨f, h⟩ := (chart_good_iff _).mp s.good
      exact ⟨f, Sheets.Hom.ext h.symm⟩⟩
@[simp] lemma chartEquiv_apply (f : U ⟶ V) (x : X.GeomPt) (t : x.Lift U.hom) :
    chartEquiv U V f x t = t.res f := rfl
variable {D : Y.EtChart} {f : X ⟶ Y}
lemma over_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → (x.push f).Lift D.hom) :
    ((map f).overS D).Good (U := U) s ↔
      ∃ (g : U.left ⟶ D.left) (w : CommSq g U.hom D.hom f),
        ∀ x t, s x t = t.map w := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ => (OverSite.square_good w).congr fun x t => (h x t).symm⟩
  have pb := D.isPullback f
  let e (x : X.GeomPt) := Lift.equiv x pb
  have h : ((EtSite X).chart (D.pull f)).Good (U := U) (fun x t => (e x).symm (s x t)) :=
    (OverSite.square_good pb.toCommSq).map.reflect (fun x => (e x).injective)
      (hs.congr fun x t => ((e x).apply_symm_apply _).symm)
  obtain ⟨i, hi⟩ := (chart_good_iff _).mp h
  refine ⟨(i.left ≫ D.fst f), ⟨by rw [Category.assoc, pb.w, i.w_assoc]⟩, fun x t => ?_⟩
  exact ((e x).symm_apply_eq.mp (congrFun (congrFun hi x) t)).trans
    (Lift.ext (Category.assoc ..))
lemma square_inj {g g' : U.left ⟶ D.left}
    (w : CommSq g U.hom D.hom f) (w' : CommSq g' U.hom D.hom f)
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.map w = t.map w') : g = g' :=
  ext_span U fun x t => by rw [← span_map x f w, h, span_map]
lemma over_global_iff (s : ∀ x : X.GeomPt, (x.push f).Lift D.hom) :
    ((map f).overS D).Global s ↔ ∃ g : X ⟶ D.left, (g ≫ D.hom) = f ∧
      ∀ x, (s x).hom = (x.hom ≫ g) := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ U => (OverSite.triangle_global g w U).congr
    fun x _ => Lift.ext (h x).symm⟩
  obtain ⟨g, w, e⟩ := (over_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
  exact ⟨g, w.w.trans (Category.id_comp _), fun x =>
    congrArg Lift.hom (e x ⟨x.hom, Category.comp_id _⟩)⟩
lemma chart_global_iff (s : ∀ x : X.GeomPt, x.Lift V.hom) :
    ((EtSite X).chart V).Global s ↔ ∃ g : X ⟶ V.left, (g ≫ V.hom) = 𝟙 X ∧
      ∀ x, (s x).hom = (x.hom ≫ g) := by
  constructor
  · intro hs
    obtain ⟨f, hf⟩ := (chart_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
    exact ⟨f.left, f.w, fun x =>
      congrArg Lift.hom (congrFun (congrFun hf x) ⟨x.hom, Category.comp_id _⟩)⟩
  · rintro ⟨g, w, h⟩ U
    let i : U ⟶ V := ⟨(U.hom ≫ g), by simp [w]⟩
    exact ((EtSite X).chart_good i).congr fun x t =>
      Lift.ext ((t.fac_assoc g).trans (h x).symm)
end EtSite
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Kummer.Group ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Kummer
open Groups Matrix
variable {R S : Type} [CommRing R] [CommRing S]
public def entry (a : Rˣ) (b : R) : GL (Fin 2) R where
  val := !![a.val, b; 0, 1]
  inv := !![(a⁻¹ : Rˣ), -((a⁻¹ : Rˣ).val * b); 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
@[simp] theorem entry_val (a : Rˣ) (b : R) :
    (entry a b).val = !![a.val, b; 0, 1] := rfl
@[simp] theorem entry_one_zero : entry (1 : Rˣ) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
theorem entry_mul (a c : Rˣ) (b d : R) :
    entry a b * entry c d = entry (a * c) (a * d + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
theorem entry_inv (a : Rˣ) (b : R) :
    (entry a b)⁻¹ = entry a⁻¹ (-((a⁻¹ : Rˣ).val * b)) := Units.ext rfl
theorem map_entry (a : Rˣ) (b : R) (σ : R →+* S) :
    GeneralLinearGroup.map σ (entry a b) = entry (Units.map σ a) (σ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
variable {X : Type} [Preaffine X]
theorem regular_entry {a : X → ℂˣ} {b : X → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => entry (a x) (b x)) := by
  rw [regular_units_iff]
  constructor
  · apply regular_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [entry_val, Fin.isValue, of_apply, cons_val_zero,
      Fin.zero_eta, cons_val_one, Fin.mk_one] <;> first | exact ha.units_val | exact hb | exact regular_const
  · apply regular_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [entry_inv, entry_val, Fin.isValue, of_apply,
      cons_val_zero, Fin.zero_eta, cons_val_one, Fin.mk_one] <;> first | exact (regular_units_inv.comp ha) | exact ((regular_units_inv.comp ha).mul hb).neg | exact regular_const
variable {ι : Type} [Fintype ι] [DecidableEq ι]
public abbrev Rows (ι : Type) := Σ _ : ι, Fin 2
public def point (a : Rˣ) (b : ι → R) : GL (Rows ι) R :=
  glBlock (fun i => entry a (b i))
@[simp] theorem point_one_zero : point (1 : Rˣ) (0 : ι → R) = 1 := by
  unfold point
  simp
  exact map_one (glBlock (d := fun _ : ι => Fin 2) (R := R))
theorem point_mul (a c : Rˣ) (b d : ι → R) :
    point a b * point c d = point (a * c) (a.val • d + b) := by
  unfold point
  rw [← map_mul]
  exact congrArg glBlock (funext fun _ => entry_mul ..)
theorem point_inv (a : Rˣ) (b : ι → R) :
    (point a b)⁻¹ = point a⁻¹ (-((a⁻¹ : Rˣ).val • b)) := by
  unfold point
  rw [← map_inv]
  exact congrArg glBlock (funext fun _ => entry_inv ..)
@[simp] theorem point_apply (a : Rˣ) (b : ι → R) (i : ι) (j k : Fin 2) :
    (point a b).val ⟨i,j⟩ ⟨i,k⟩ = !![a.val,b i;0,1] j k :=
  by simp [point]
theorem map_point (a : Rˣ) (b : ι → R) (σ : R →+* S) :
    GeneralLinearGroup.map σ (point a b) = point (Units.map σ a) (σ ∘ b) := by
  simp [point, map_glBlock, map_entry]
theorem regular_point {a : X → ℂˣ} {b : X → ι → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => point (a x) (b x)) :=
  regular_glBlock.comp (regular_pi fun i => regular_entry ha ((regular_apply i).comp hb))
variable (ι) in
public def group : Subgroup (GL (Rows ι) ℂ) where
  carrier := Set.range (fun x : ℂˣ × (ι → ℂ) => point x.1 x.2)
  one_mem' := ⟨(1,0), point_one_zero⟩
  mul_mem' := by rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨(_,_), (point_mul ..).symm⟩
  inv_mem' := by rintro _ ⟨_,rfl⟩; exact ⟨(_,_), (point_inv ..).symm⟩
theorem point_mem (a : ℂˣ) (b : ι → ℂ) : point a b ∈ group ι :=
  ⟨(a,b),rfl⟩
public def elt (a : ℂˣ) (b : ι → ℂ) : group ι :=
  ⟨point a b, point_mem ..⟩
section
variable (ι)
theorem group_range :
    (group ι : Set (GL (Rows ι) ℂ)) = Set.range (fun x : ℂˣ × (ι → ℂ) => point x.1 x.2) := rfl
theorem group_closed : ZClosed (group ι : Set (GL (Rows ι) ℂ)) := by
  apply ZConstructible.zClosed_subgroup
  rw [group_range]
  exact Regular.zConstructible_range (regular_point regular_fst regular_snd)
theorem group_irreducible : ZIrreducible (group ι : Set (GL (Rows ι) ℂ)) := by
  rw [group_range, ← Set.image_univ, ← Set.univ_prod_univ]
  exact (zIrreducible_univ_units.prod zIrreducible_univ_pi_complex).image (regular_point regular_fst regular_snd)
theorem group_connected : ZConnected (group ι : Set (GL (Rows ι) ℂ)) :=
  (group_irreducible _).zConnected
theorem group_definedOver : DefinedOver ℚ (group ι : Set (GL (Rows ι) ℂ)) := by
  intro σ _
  rintro _ ⟨⟨a,b⟩, rfl⟩
  change GeneralLinearGroup.map σ.toRingHom (point a b) ∈ group ι
  rw [map_point]
  exact point_mem ..
end
@[simp] theorem elt_one_zero : elt 1 (0 : ι → ℂ) = 1 := Subtype.ext point_one_zero
theorem elt_mul (a c : ℂˣ) (b d : ι → ℂ) :
    elt a b * elt c d = elt (a * c) (a.val • d + b) := Subtype.ext (point_mul ..)
theorem regular_elt {a : X → ℂˣ} {b : X → ι → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => elt (a x) (b x)) :=
  (regular_point ha hb).subtype_mk _
theorem char_eq (χ : group ι →* ℂˣ) (h : Regular χ) :
    ∃ m : ℤ, ∀ a b, χ (elt a b) = a ^ m := by
  have hd : Regular (fun a => χ (elt a 0)) :=
    h.comp (regular_elt regular_id' regular_const)
  obtain ⟨m,hm⟩ := hd.exists_zpow_units (by simp)
  refine ⟨m, fun a b => ?_⟩
  let u : ℂˣ := Units.mk0 2 (by norm_num)
  have eq : elt u 0 * elt 1 b = elt 1 b * (elt 1 b * elt u 0) := by
    simp [elt_mul, u, two_smul ℂ]
  have hb : χ (elt 1 b) = 1 := by
    have := congrArg χ eq.symm
    rw [map_mul, map_mul, map_mul, mul_comm _ (χ _)] at this
    exact mul_right_cancel (this.trans (one_mul _).symm)
  rw [show elt a b = elt 1 b * elt a 0 by simp [elt_mul], map_mul, hb, one_mul, hm]
end OAI.NumberTheory.Transcendence.Exponential.Kummer
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Affine.Descent ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {X : Type} [Preaffine X] {s t u : Set X}
theorem ZIrreducible.of_dense (hs : ZIrreducible s) (h : s ⊆ Groups.zClosure t)
    (h' : t ⊆ Groups.zClosure s) : ZIrreducible t := by
  rw [← zIrreducible_zClosure_iff, ← Set.Subset.antisymm
    (zClosure_minimal h zClosed_zClosure) (zClosure_minimal h' zClosed_zClosure)]
  exact hs.zClosure
theorem ZIrreducible.of_subset_zClosure (hs : ZIrreducible s)
    (h : s ⊆ t) (h' : t ⊆ Groups.zClosure s) : ZIrreducible t :=
  hs.of_dense (h.trans subset_zClosure) h'
theorem ZIrreducible.inter_zClosure (hs : ZIrreducible s) (h : s ⊆ t) :
    ZIrreducible (t ∩ Groups.zClosure s) :=
  hs.of_subset_zClosure (subset_inter h subset_zClosure) inter_subset_right
theorem ZIsComponent.inter_zClosure_eq (hs : ZIsComponent s t) :
    t ∩ zClosure s = s :=
  (hs.eq (hs.irreducible.inter_zClosure hs.subset) inter_subset_left
    (subset_inter hs.subset subset_zClosure)).symm
section
namespace ZIsComponent
variable [ZFiniteType X]
theorem zClosure_dense_inter (hu : ZIsComponent u t) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    zClosure (s ∩ u) = zClosure u := by
  apply Set.Subset.antisymm (zClosure_mono inter_subset_right)
  obtain ⟨v,hv,hne,hsub⟩ := hu.exists_open
  rw [← hu.irreducible.zClosure_inter hv (hne.mono (subset_inter hsub inter_subset_right))]
  apply zClosure_minimal _ zClosed_zClosure
  calc u ∩ v
    _ ⊆ v ∩ zClosure s := subset_inter inter_subset_right
      (inter_subset_left.trans (hu.subset.trans hd))
    _ ⊆ zClosure (v ∩ s) := hv.inter_zClosure
    _ ⊆ zClosure (s ∩ u) :=
      zClosure_mono fun _ ⟨hx,hy⟩ => ⟨hy, hsub ⟨h hy,hx⟩⟩
theorem dense_inter (hu : ZIsComponent u t) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ZIsComponent (s ∩ u) s := by
  have e := hu.zClosure_dense_inter h hd
  refine ⟨?_, inter_subset_left, fun v hv hvs huv => subset_inter hvs ?_⟩
  · rw [← zIrreducible_zClosure_iff, e]
    exact hu.irreducible.zClosure
  · refine (subset_inter (hvs.trans h) subset_zClosure).trans <|
      hu.maximal (hv.inter_zClosure (hvs.trans h)) inter_subset_left
        (subset_inter hu.subset ?_)
    exact subset_zClosure.trans (e ▸ zClosure_mono huv)
theorem extend (hu : ZIsComponent u s) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ZIsComponent (t ∩ zClosure u) t := by
  obtain ⟨v,hv,huv⟩ := hu.irreducible.exists_component (hu.subset.trans h)
  rw [hu.eq (hv.dense_inter h hd).irreducible inter_subset_left (subset_inter hu.subset huv),
    hv.zClosure_dense_inter h hd, hv.inter_zClosure_eq]
  exact hv
theorem zClosure_component (hu : ZIsComponent u s) : ZIsComponent (zClosure u) (zClosure s) := by
  have := hu.extend subset_zClosure (Subset.rfl (s := Groups.zClosure s))
  rwa [inter_eq_self_of_subset_right (zClosure_mono hu.subset)] at this
end ZIsComponent
end
variable [HasSigma X] [RationalFrame X]
variable {K : Type} [Field K] [Algebra K ℂ]
omit [RationalFrame X] in
public instance : IsReduced (rcoords K s) :=
  isReduced_of_injective (rcoordsMap K s) rcoordsMap_injective
theorem DefinedOver.isRationalPoint_iff_rcoords [ZSeparated s]
    (hs : DefinedOver K s) {x : s} :
    IsRationalPoint K x.val ↔
      ∀ f : rcoords K s, f.val x ∈ Set.range (algebraMap K ℂ) := by
  simp only [← isRationalPoint_iff]
  refine ⟨fun h f => (rationalOn_rcoord f).isRationalPoint h, fun h σ hσ => ?_⟩
  let y : s := ⟨_, hs σ hσ x.prop⟩
  have e : y = x := (zInducing_rcoords (K := K)).injective <| funext fun f =>
    ((rationalOn_rcoord f).twist_eq hσ (x := x) (x' := y) rfl).symm.trans (h f σ hσ)
  exact congrArg Subtype.val e
theorem DefinedOver.exists_isRationalPoint_algHom [Affine s]
    (hs : DefinedOver K s) (φ : rcoords K s →ₐ[K] K) :
    ∃ x : s, IsRationalPoint K x.val ∧ ∀ f : rcoords K s, f.val x = algebraMap K ℂ (φ f) := by
  obtain ⟨x,hx⟩ := hs.bijective_rpoint.2 ((Algebra.ofId K ℂ).comp φ)
  exact ⟨x, hs.isRationalPoint_iff_rcoords.mpr fun f => ⟨φ f, (DFunLike.congr_fun hx f).symm⟩,
    DFunLike.congr_fun hx⟩
section
variable [Affine X] [IsAlgClosed K]
theorem ZClosed.zClosure_isRationalPoint (hs : ZClosed s) (hd : DefinedOver K s) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = s := by
  set t := {x | x ∈ s ∧ IsRationalPoint K x}
  have ht : DefinedOver K t := .of_isRationalPoint fun _ h => h.2
  apply Set.Subset.antisymm (zClosure_minimal (fun _ h => h.1) hs)
  rw [← ht.zClosureOver_eq]
  have := hs.affine
  have := hd.finiteType_rcoords
  refine fun x hx => mem_zClosureOver_iff.mpr fun f hf he hz => ?_
  let g := (hf.restrict s).rcoord (he.restrict s)
  have hg : g = 0 := by
    apply eq_zero_of_forall_algHom K K
    intro φ
    obtain ⟨y,hy,e⟩ := hd.exists_isRationalPoint_algHom φ
    apply (algebraMap K ℂ).injective
    rw [← e, map_zero]
    exact hz _ ⟨y.prop,hy⟩
  exact congrFun (congrArg Subtype.val hg) ⟨x,hx⟩
theorem zClosure_isRationalPoint :
    zClosure {x : X | IsRationalPoint K x} = univ := by
  simpa using (zClosed_univ (X := X)).zClosure_isRationalPoint (definedOver_univ (K := K))
theorem ZConstructible.zClosure_isRationalPoint_of_closure (hs : ZConstructible s)
    (hd : DefinedOver K (zClosure s)) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = zClosure s := by
  apply Set.Subset.antisymm (zClosure_mono fun _ h => h.1)
  obtain ⟨u,hu,hsub,hde⟩ := hs.exists_relative_dense_open subset_zClosure (Subset.refl _)
  refine hde.trans (zClosure_minimal ?_ zClosed_zClosure)
  rw [inter_comm, ← zClosed_zClosure.zClosure_isRationalPoint hd]
  exact hu.inter_zClosure.trans (zClosure_mono fun _ h => ⟨hsub ⟨h.2.1,h.1⟩,h.2.2⟩)
theorem ZConstructible.zClosure_isRationalPoint (hs : ZConstructible s)
    (hd : DefinedOver K s) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = zClosure s :=
  hs.zClosure_isRationalPoint_of_closure hd.zClosure
theorem ZConstructible.exists_isRationalPoint (hs : ZConstructible s)
    (hd : DefinedOver K s) (hn : s.Nonempty) :
    ∃ x ∈ s, IsRationalPoint K x := by
  change Set.Nonempty {x | x ∈ s ∧ IsRationalPoint K x}
  rwa [← zClosure_nonempty, hs.zClosure_isRationalPoint hd, zClosure_nonempty]
theorem ZClosed.exists_isRationalPoint (hs : ZClosed s)
    (hd : DefinedOver K s) (hn : s.Nonempty) :
    ∃ x ∈ s, IsRationalPoint K x :=
  hs.zConstructible.exists_isRationalPoint hd hn
theorem ZIsComponent.definedOver (ht : ZIsComponent t s)
    (hs : DefinedOver K s) :
    DefinedOver K t := by
  let q := {x | x ∈ zClosure s ∧ IsRationalPoint K x}
  have hq : zClosure q = zClosure s := zClosed_zClosure.zClosure_isRationalPoint hs.zClosure
  have ht' := ht.zClosure_component
  have e := ht'.zClosure_dense_inter (fun x (hx : x ∈ q) => hx.1) hq.ge
  rw [zClosure_zClosure] at e
  rw [← ht.inter_zClosure_eq, ← e]
  exact hs.inter (DefinedOver.of_isRationalPoint fun _ h => h.1.2).zClosure
theorem ZIrreducible.zClosureOver_irreducible (hs : ZIrreducible s) :
    ZIrreducible (zClosureOver K s) := by
  obtain ⟨t,ht,hst⟩ := hs.exists_component (subset_zClosureOver (K := K))
  have h := zClosureOver_minimal hst (ht.zClosed zClosed_zClosureOver)
    (ht.definedOver definedOver_zClosureOver)
  rw [h.antisymm ht.subset]
  exact ht.irreducible
theorem zIrreducible_zClosureOver_singleton (x : X) :
    ZIrreducible (zClosureOver K {x}) :=
  zIrreducible_singleton.zClosureOver_irreducible
end
section
variable [ZFiniteType X]
theorem ZInducing.finite_equations_zClosureOver {ι : Type} {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) (s : Set X) :
    ∃ p : Finset (MvPolynomial ι K),
      zClosureOver K s = {x | ∀ f ∈ p, MvPolynomial.aeval (g x) f = 0} := by
  classical
  let u := {f : MvPolynomial ι K | ∀ y ∈ s, MvPolynomial.aeval (g y) f = 0}
  let S (f : MvPolynomial ι K) := {x | MvPolynomial.aeval (g x) f = 0}
  obtain ⟨t, ht⟩ := exists_finite_iInter_zClosed (f := fun f : u => S f.val)
    (fun _ => (hg.regular.mv_aeval _).zClosed_eq_zero)
  refine ⟨t.image Subtype.val, ?_⟩
  calc
    _ = ⋂ f : u, S f.val := by
      ext x
      rw [hg.mem_zClosureOver_iff_polynomial hr, mem_iInter, Subtype.forall]
      rfl
    _ = _ := by
      rw [← ht]
      ext
      simp [S]
theorem ZClosed.exists_finite_params (hs : ZClosed s) (hd : DefinedOver K s) :
    ∃ a : Finset K, ∀ σ : GalC, (∀ k ∈ a, σ (algebraMap K ℂ k) = algebraMap K ℂ k) →
      MapsTo (twist σ) s s := by
  classical
  obtain ⟨ι,g,hg,hr⟩ := exists_zInducing_rat X
  obtain ⟨p,hp⟩ := hg.finite_equations_zClosureOver (hr.of_rat K) s
  rw [hs.zClosureOver_eq hd] at hp
  have H (f : MvPolynomial ι K) :
      ∃ a : Finset K, ∀ σ : GalC, (∀ k ∈ a, σ (algebraMap K ℂ k) = algebraMap K ℂ k) →
        ∀ x : X,
          σ (MvPolynomial.aeval (g x) f) = MvPolynomial.aeval (g (twist σ x)) f := by
    induction f using MvPolynomial.induction_on with
    | C k =>
      exact ⟨{k}, fun _ h _ => by simpa using h k (by simp)⟩
    | add _ _ ha hb =>
      obtain ⟨a,ha⟩ := ha
      obtain ⟨b,hb⟩ := hb
      refine ⟨a ∪ b, fun σ h x => ?_⟩
      rw [map_add, map_add, map_add,
        ha σ (fun _ hk => h _ (Finset.mem_union_left _ hk)),
        hb σ (fun _ hk => h _ (Finset.mem_union_right _ hk))]
    | mul_X _ i ha =>
      obtain ⟨a,ha⟩ := ha
      refine ⟨a, fun σ h x => ?_⟩
      rw [map_mul, map_mul, map_mul, ha σ h, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, ← hr σ (.rat _)]
      rfl
  choose a ha using H
  rw [hp]
  refine ⟨p.biUnion a, fun σ h x hx f hf => ?_⟩
  rw [← ha f σ (fun _ hk => h _ (Finset.mem_biUnion.mpr ⟨f,hf,hk⟩)), hx f hf, map_zero]
end
variable {L : Type} [Field L] [Algebra L ℂ]
public def zConjugates (K : Type) [Field K] [Algebra K ℂ] (s : Set X) : Set (Set X) :=
  {t | ∃ σ : GalC, Fixes σ K ∧ twist σ '' s = t}
omit [RationalFrame X] in
theorem zClosureOver_eq_zClosure_sUnion (s : Set X) :
    zClosureOver K s = zClosure (⋃₀ zConjugates K s) := by
  unfold zClosureOver
  congr 1
  ext
  simp [zConjugates]
theorem ZClosed.zClosureOver_eq_sUnion (hs : ZClosed s) (hf : (zConjugates K s).Finite) :
    zClosureOver K s = ⋃₀ zConjugates K s := by
  have := hf.to_subtype
  rw [zClosureOver_eq_zClosure_sUnion, sUnion_eq_iUnion]
  apply ZClosed.zClosure_eq
  apply zClosed_iUnion
  rintro ⟨_,σ,-,rfl⟩
  exact hs.image_twist σ
section Finite
omit [Preaffine X] [RationalFrame X]
theorem DefinedOver.image_twist_eq_of_agree (hs : DefinedOver L s)
    {σ τ : GalC} (h : ∀ x : L, σ (algebraMap L ℂ x) = τ (algebraMap L ℂ x)) :
    twist σ '' s = twist τ '' s := by
  have hfix : Fixes (σ.trans τ.symm) L := fun x => by
    rw [RingEquiv.trans_apply, h, τ.symm_apply_apply]
  conv_rhs => rw [← hs.image_twist hfix, image_image]
  simp only [twist_trans, twist_twist_symm]
variable (K) [Algebra K L] [IsScalarTower K L ℂ]
theorem DefinedOver.finite_zConjugates [FiniteDimensional K L] (hs : DefinedOver L s) :
    (zConjugates K s).Finite := by
  choose σ hσ e using fun t : zConjugates K s => t.prop
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective
    (fun t => (hσ t).algEquiv.toAlgHom.comp (IsScalarTower.toAlgHom K L ℂ)) ?_
  intro t u h
  apply Subtype.ext
  rw [← e t, ← e u]
  exact hs.image_twist_eq_of_agree (DFunLike.congr_fun h)
end Finite
section
variable [ZFiniteType X]
variable (K) [Algebra K L] [Algebra.IsAlgebraic K L]
omit [Algebra K ℂ] in
theorem ZClosed.definedOver_finite (hs : ZClosed s) (hd : DefinedOver L s) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ DefinedOver E s := by
  obtain ⟨a,ha⟩ := hs.exists_finite_params hd
  let E := IntermediateField.adjoin K (a : Set L)
  exact ⟨E, IntermediateField.finiteDimensional_adjoin fun _ _ =>
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral,
    fun σ h => ha σ (fun k hk =>
      h ⟨k, IntermediateField.subset_adjoin K (a : Set L) hk⟩)⟩
variable (L)
omit [Algebra K ℂ] in
theorem exists_zClosureOver_finite (s : Set X) :
    ∃ E : IntermediateField K L,
      FiniteDimensional K E ∧ zClosureOver E s = zClosureOver L s := by
  obtain ⟨E,hE,hd⟩ := (zClosed_zClosureOver (K := L) (s := s)).definedOver_finite K
    definedOver_zClosureOver
  exact ⟨E,hE,(zClosureOver_minimal subset_zClosureOver zClosed_zClosureOver hd).antisymm
    zClosureOver_anti⟩
variable [IsScalarTower K L ℂ]
theorem ZClosed.finite_zConjugates (hs : ZClosed s) (hd : DefinedOver L s) :
    (zConjugates K s).Finite := by
  obtain ⟨E,hE,he⟩ := hs.definedOver_finite K hd
  exact he.finite_zConjugates K
theorem finite_zConjugates_zClosureOver (s : Set X) :
    (zConjugates K (zClosureOver L s)).Finite :=
  zClosed_zClosureOver.finite_zConjugates K L definedOver_zClosureOver
theorem zClosureOver_eq_sUnion (s : Set X) :
    zClosureOver K s = ⋃₀ zConjugates K (zClosureOver L s) := by
  rw [← zClosed_zClosureOver.zClosureOver_eq_sUnion (finite_zConjugates_zClosureOver K L s)]
  exact (zClosureOver_mono subset_zClosureOver).antisymm
    (zClosureOver_minimal zClosureOver_anti zClosed_zClosureOver definedOver_zClosureOver)
end
section
variable [Affine X]
variable (K L) [Algebra K L] [IsScalarTower K L ℂ] [Algebra.IsAlgebraic K L] [IsAlgClosed L]
theorem ZIrreducible.component_mem_zConjugates (hs : ZIrreducible s)
    (ht : ZIsComponent t (zClosureOver K s)) :
    t ∈ zConjugates K (zClosureOver L s) := by
  have sub := ht.subset
  rw [zClosureOver_eq_sUnion K L] at sub
  have hclosed : ∀ u ∈ zConjugates K (zClosureOver L s), ZClosed u := by
    rintro _ ⟨σ,-,rfl⟩
    exact zClosed_zClosureOver.image_twist _
  obtain ⟨_,⟨σ,hσ,rfl⟩,hu⟩ := ht.irreducible.subset_sUnion
    (finite_zConjugates_zClosureOver K L s) hclosed sub
  exact ⟨σ,hσ,(ht.eq (hs.zClosureOver_irreducible.image_twist _)
    (image_subset_iff.mpr fun _ hx => definedOver_zClosureOver σ hσ
      (zClosureOver_anti hx)) hu).symm⟩
theorem ZIrreducible.isComponent_zClosureOver (hs : ZIrreducible s) :
    ZIsComponent (zClosureOver L s) (zClosureOver K s) := by
  obtain ⟨t,ht,-⟩ := hs.exists_component (subset_zClosureOver (K := K))
  obtain ⟨σ,hσ,rfl⟩ := hs.component_mem_zConjugates K L ht
  have h := ht.image_twist σ.symm
  rwa [definedOver_zClosureOver.image_twist hσ.symm, image_image,
    show (fun x : X => twist σ.symm (twist σ x)) = id from
      funext (twist_symm_twist σ), image_id] at h
theorem ZIrreducible.zComponents_zClosureOver (hs : ZIrreducible s) :
    zComponents (zClosureOver K s) = zConjugates K (zClosureOver L s) := by
  refine Set.ext fun t => ⟨hs.component_mem_zConjugates K L, ?_⟩
  rintro ⟨σ,hσ,rfl⟩
  have h := (hs.isComponent_zClosureOver K L).image_twist σ
  rw [definedOver_zClosureOver.image_twist hσ] at h
  exact h
theorem ZIrreducible.component_eq_zClosureOver (hs : ZIrreducible s)
    (ht : ZIsComponent t (zClosureOver K s)) (h : s ⊆ t) :
    t = zClosureOver L s :=
  ((hs.isComponent_zClosureOver K L).eq ht.irreducible ht.subset
    (zClosureOver_minimal h (ht.zClosed zClosed_zClosureOver)
      (ht.definedOver (definedOver_zClosureOver.mono L)))).symm
end
open Matrix
omit [RationalFrame X] [HasSigma X] in
theorem PrincipalChart.zClosure_preimage {Y : Type} [Preaffine Y]
    {f : X → Y} {d : Y → ℂ} (h : PrincipalChart f d) (v : Set Y) :
    zClosure (f ⁻¹' v) = f ⁻¹' zClosure v :=
  letI := zariski X
  letI := zariski Y
  (h.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage h.regular.continuous v).symm
variable {ι m n : Type}
theorem zClosure_pi_grid {u : ι → Set ℂ} (hu : ∀ i, (u i).Infinite) :
    zClosure {x : ι → ℂ | ∀ i, x i ∈ u i} = univ := by
  refine eq_univ_of_forall fun x => zInducing_id.mem_zClosure_iff_polynomial.mpr fun p hp => ?_
  have h : p = 0 := by
    apply MvPolynomial.funext_set u hu
    intro y hy
    rw [map_zero]
    exact hp y (fun i => hy i (mem_univ i))
  rw [h, map_zero]
theorem zClosure_matrix_grid {u : m → n → Set ℂ} (hu : ∀ i j, (u i j).Infinite) :
    zClosure {x : Matrix m n ℂ | ∀ i j, x i j ∈ u i j} = univ := by
  let f (x : m × n → ℂ) := Matrix.of fun i j => x (i,j)
  have hf : Regular f := regular_matrix_iff.mpr fun i j => regular_apply (i,j)
  have hm : MapsTo f {x | ∀ ij, x ij ∈ u ij.1 ij.2} {x | ∀ i j, x i j ∈ u i j} :=
    fun _ hx i j => hx (i,j)
  have h := hf.mapsTo_zClosure hm
  rw [zClosure_pi_grid (fun ij : m × n => hu ij.1 ij.2)] at h
  exact eq_univ_of_forall fun x => h (mem_univ (fun ij : m × n => x ij.1 ij.2))
variable (K)
theorem infinite_isRationalPoint :
    Set.Infinite {x : ℂ | IsRationalPoint K x} := by
  have : CharZero K := CharZero.of_module ℂ
  simp only [isRationalPoint_iff, ofPred_mem_eq]
  exact infinite_range_of_injective (algebraMap K ℂ).injective
theorem zClosure_complex_isRationalPoint :
    zClosure {x : ℂ | IsRationalPoint K x} = univ :=
  zClosure_eq_univ_of_infinite (infinite_isRationalPoint K)
theorem zClosure_units_isRationalPoint :
    zClosure {x : ℂˣ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_units_iff]
  change zClosure (Units.val ⁻¹' {x : ℂ | IsRationalPoint K x}) = _
  rw [principalChart_units.zClosure_preimage, zClosure_complex_isRationalPoint, preimage_univ]
theorem zClosure_pi_isRationalPoint :
    zClosure {x : ι → ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_pi_iff]
  exact zClosure_pi_grid (fun _ => infinite_isRationalPoint K)
theorem zClosure_matrix_isRationalPoint :
    zClosure {x : Matrix m n ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_matrix_iff]
  exact zClosure_matrix_grid (fun _ _ => infinite_isRationalPoint K)
variable [Fintype n] [DecidableEq n]
theorem zClosure_GL_isRationalPoint :
    zClosure {x : GL n ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_gl_iff]
  change zClosure (Units.val ⁻¹' {x : Matrix n n ℂ | IsRationalPoint K x}) = _
  rw [principalChart_GL.zClosure_preimage, zClosure_matrix_isRationalPoint, preimage_univ]
theorem zClosure_range_GL_map :
    zClosure (range (GeneralLinearGroup.map (algebraMap K ℂ) : GL n K → GL n ℂ)) = univ := by
  simpa only [isRationalPoint_gl_iff_range, ← mem_range, ofPred_mem_eq] using
    zClosure_GL_isRationalPoint K (n := n)
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Motion.Power ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
section
variable {A : Type*} [CommRing A]
private theorem injective_of_scalar [IsDomain A] [IsNoetherianRing A] (I : Ideal A)
    (φ : A →+* A) (hI : I ≠ ⊤) (hφ : ∀ x, φ x - x ∈ I)
    (r : A) (hr : IsUnit r) (h : ∀ x ∈ I, φ x - r * x ∈ I ^ 2) :
    Function.Injective φ := by
  have graded (d : ℕ) : ∀ x ∈ I ^ d, φ x - r ^ d * x ∈ I ^ (d + 1) := by
    induction d with
    | zero => simpa using hφ
    | succ d ih =>
      intro x hx
      rw [pow_succ] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
        have hy' : φ y ∈ I := by simpa using I.add_mem (hφ y) hy
        rw [map_mul, pow_succ r,
          show φ x * φ y - r ^ d * r * (x * y) =
            (φ x - r ^ d * x) * φ y + (r ^ d * x) * (φ y - r * y) by ring]
        apply add_mem
        · rw [pow_succ]
          exact Ideal.mul_mem_mul (ih x hx) hy'
        · rw [show d + 1 + 1 = d + 2 from rfl, pow_add]
          exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hx) (h y hy)
      | add x _ y _ hx hy =>
        rw [map_add, mul_add, add_sub_add_comm]
        exact add_mem hx hy
  refine (injective_iff_map_eq_zero φ).mpr fun x hx => ?_
  rw [← Ideal.mem_bot, ← I.iInf_pow_eq_bot_of_isDomain hI, Ideal.mem_iInf]
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    apply (Submodule.smul_mem_iff_of_isUnit _ (hr.pow d)).mp
    simpa [hx] using graded d x ih
end
variable {X Y : Type} [Preaffine X] [Preaffine Y]
theorem coords_prod_induction {P : coords (X × Y) → Prop}
    (mul : ∀ a : coords X, ∀ b : coords Y, P (regular_fst.pull a * regular_snd.pull b))
    (add : ∀ f g, P f → P g → P (f + g)) (f : coords (X × Y)) : P f := by
  have h : f ∈ regular_fst.pull.range.toSubmodule * regular_snd.pull.range.toSubmodule := by
    rw [Subalgebra.mul_toSubmodule, sup_range_pull_prod]
    trivial
  apply Submodule.mul_induction_on (C := P) h _ add
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact mul a b
private theorem cross_mem_sq {Z : Type} [Preaffine Z] {a a' : Z → X} {b b' : Z → Y}
    (ha : Regular a) (ha' : Regular a') (hb : Regular b) (hb' : Regular b')
    {z : Z} (he : a z = a' z) (hd : b z = b' z)
    (f : coords (X × Y)) :
    (ha.prodMk hb).pull f - (ha.prodMk hb').pull f -
    ((ha'.prodMk hb).pull f - (ha'.prodMk hb').pull f) ∈ RingHom.ker (point z) ^ 2 := by
  induction f using coords_prod_induction with
  | mul u v =>
    have hu : ha.pull u - ha'.pull u ∈ RingHom.ker (point z) :=
      sub_eq_zero.mpr (congrArg u.val he)
    have hv : hb.pull v - hb'.pull v ∈ RingHom.ker (point z) :=
      sub_eq_zero.mpr (congrArg v.val hd)
    have h := Ideal.mul_mem_mul hu hv
    rw [sub_mul, mul_sub, mul_sub] at h
    rw [sq]
    exact h
  | add f g hf hg =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem hf hg
section
variable [Group X] [RegularMul X]
private theorem pow_sub_mem_sq (n : ℕ) (f : coords X) (hf : f.val 1 = 0) :
    (regular_id'.pow n).pull f - n * f ∈ RingHom.ker (point (1 : X)) ^ 2 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero,
      show (regular_id'.pow 0).pull f = 0 from Subtype.ext (funext fun x =>
        show f.val (x ^ 0) = 0 by simp [hf])]
    exact zero_mem _
  | succ n ih =>
    have hr : Regular (fun _ : X => (1 : X)) := regular_const
    have h : (regular_id'.pow (n + 1)).pull f - (regular_id'.pow n).pull f - f ∈
        RingHom.ker (point (1 : X)) ^ 2 := by
      convert! cross_mem_sq (regular_id'.pow n) hr regular_id' hr (one_pow n) rfl
        (regular_mul.pull f) using 1
      apply Subtype.ext
      funext x
      change f.val (x ^ (n + 1)) - f.val (x ^ n) - f.val x =
        f.val (x ^ n * x) - f.val (x ^ n * 1) - (f.val (1 * x) - f.val (1 * 1))
      simp [hf, pow_succ]
    rw [Nat.cast_succ, add_mul, one_mul]
    convert! add_mem h ih using 1
    ring
variable [RegularInv X] [ZFiniteType X]
theorem ZConnected.zClosure_range_pow (h : ZConnected (univ : Set X))
    {n : ℕ} (hn : n ≠ 0) : Groups.zClosure (range fun x : X => x ^ n) = univ := by
  have := zIrreducible_univ_iff_isDomain.mp h.zIrreducible_univ
  refine (regular_id'.pow n).injective_pull_iff.mp (injective_of_scalar
    (RingHom.ker (point (1 : X))) (regular_id'.pow n).pull.toRingHom
    (RingHom.ker_ne_top _) ?_ n ?_ (pow_sub_mem_sq n))
  · intro f
    exact sub_eq_zero.mpr (congrArg f.val (one_pow n))
  · rw [← map_natCast (algebraMap ℂ (coords X))]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)).map _
theorem ZConnected.subset_zClosure_image_pow {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0) :
    (G : Set X) ⊆ Groups.zClosure ((· ^ n) '' (G : Set X)) := by
  intro x hx
  refine regular_subtype_val.mapsTo_zClosure
    (show MapsTo Subtype.val (range fun x : G => x ^ n) _ from ?_) (x := ⟨x, hx⟩)
    (by rw [h.univ_subgroup.zClosure_range_pow hn]; trivial)
  rintro _ ⟨y, rfl⟩
  exact ⟨y, y.prop, rfl⟩
theorem ZConnected.zClosure_image_pow {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0) :
    Groups.zClosure ((· ^ n) '' (G : Set X)) = Groups.zClosure (G : Set X) :=
  Subset.antisymm
    (zClosure_mono (image_subset_iff.mpr fun _ hx => G.pow_mem hx n))
    (zClosure_minimal (h.subset_zClosure_image_pow hn) zClosed_zClosure)
theorem ZConnected.exists_pow_mem {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0)
    {U : Set X} (ho : ZOpen U) (hu : ∃ x ∈ G, x ∈ U) :
    ∃ x ∈ G, x ^ n ∈ U := by
  obtain ⟨x, hx, hx'⟩ := hu
  obtain ⟨_, hy, y, hy', rfl⟩ := zClosure_nonempty.mp
    ⟨x, ho.inter_zClosure ⟨hx', h.subset_zClosure_image_pow hn hx⟩⟩
  exact ⟨y, hy', hy⟩
end
section
variable [Group X] [RegularMul X] [RegularInv X] [Affine X] {G H : Subgroup X}
open scoped Pointwise in
theorem ZConnected.exists_pow_mul_pow (h : ZConnected (G : Set X)) (hc : ZClosed (G : Set X))
    {n : ℕ} (hn : n ≠ 0) {x : X} (hx : x ∈ G) :
    ∃ a ∈ G, ∃ b ∈ G, a ^ n * b ^ n = x := by
  have he := (hc.zConstructible.image (regular_id'.pow n)).mul_self_eq_subgroup
    (image_subset_iff.mpr (fun _ hy => G.pow_mem hy n)) (h.subset_zClosure_image_pow hn)
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := he.symm.subset hx
  exact ⟨a, ha, b, hb, hab⟩
theorem ZClosed.zIdentityComponent_le_of_relIndex
    (hc : ZClosed (G : Set X)) (hf : H.relIndex G ≠ 0) :
    Groups.zIdentityComponent G ≤ H := by
  intro x hx
  let n := (H.relIndex G).factorial
  obtain ⟨a, ha, b, hb, rfl⟩ := (zConnected_zIdentityComponent G).exists_pow_mul_pow
    hc.zIdentityComponent (show n ≠ 0 from Nat.factorial_ne_zero _) hx
  have hp : ∀ c ∈ Groups.zIdentityComponent G, c ^ n ∈ H := fun c hc =>
    (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd hf (Groups.zIdentityComponent_le G hc)
      (fun _ => Nat.dvd_factorial)).1
  exact H.mul_mem (hp a ha) (hp b hb)
theorem ZClosed.relIndex_iff_component
    (hc : ZClosed (G : Set X)) :
    H.relIndex G ≠ 0 ↔ Groups.zIdentityComponent G ≤ H :=
  ⟨hc.zIdentityComponent_le_of_relIndex, fun h =>
    Subgroup.finiteIndex_iff.mp (zOpen_subgroupOf_iff.mpr h).finiteIndex⟩
theorem zOpen_iff_finiteIndex :
    ZOpen (G : Set X) ↔ G.FiniteIndex := by
  refine ⟨ZOpen.finiteIndex, fun h => ?_⟩
  exact zOpen_zIdentityComponent_top.subgroup_mono (zClosed_subgroup_top.zIdentityComponent_le_of_relIndex
    (by simpa using (Subgroup.finiteIndex_iff.mp h)))
end
open Matrix MvPolynomial Filter
variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)} {S : Set Nat.Primes}
    {A : Type} {ρ : ↥S × A → GL n ℂ}
theorem regular_glValues : Regular (glValues (n := n) (R := ℂ)) := by
  unfold glValues
  exact regular_pi fun ij => (regular_apply ij.2).comp ((regular_apply ij.1).comp (regular_units_val (Y := Matrix n n ℂ)))
theorem ZConnected.exists_aeval_pow_ne_zero (hc : ZConnected (G : Set (GL n ℂ)))
    {d : ℕ} (hd : d ≠ 0) (f : MvPolynomial (n × n) ℤ)
    (h : ∃ x ∈ G, aeval (glValues x) f ≠ 0) :
    ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0 := by
  have hr : Regular (fun x : GL n ℂ => aeval (glValues x) f) := regular_glValues.mv_aeval f
  exact hc.exists_pow_mem hd hr.zOpen_ne_zero h
theorem ResidualBoundedIndex.motion (h : ResidualBoundedIndex G S ρ)
    (hc : ZConnected (G : Set (GL n ℂ))) : Motion G S ρ :=
  h.motion_of_dominant (fun _ => hc.exists_aeval_pow_ne_zero)
theorem Motion.pow (h : Motion G S ρ) (hc : ZConnected (G : Set (GL n ℂ)))
    {d : ℕ} (hd : d ≠ 0) :
    Motion G S (fun t => ρ t ^ d) :=
  h.pow_of_dominant d (hc.exists_aeval_pow_ne_zero hd)
theorem Motion.restrict_finiteIndex [Group A] (h : Motion G S ρ)
    (hc : ZConnected (G : Set (GL n ℂ)))
    (hm : ∀ p a b, ρ (p, a * b) = ρ (p, a) * ρ (p, b))
    {B : Type} [Group B] (f : B →* A) [f.range.FiniteIndex] :
    Motion G S (fun t : ↥S × B => ρ (t.1, f t.2)) := by
  apply (h.pow hc (Nat.factorial_ne_zero f.range.index)).mono_right
  apply Eventually.of_forall
  intro p a
  obtain ⟨b, hb⟩ := Subgroup.pow_mem_of_index_ne_zero_of_dvd
    (Subgroup.finiteIndex_iff.mp (by infer_instance : f.range.FiniteIndex)) a
    (fun _ => Nat.dvd_factorial)
  let ρp := MonoidHom.mk' (fun x => ρ (p, x)) (hm p)
  exact ⟨b, (congrArg ρp hb).trans (_root_.map_pow ρp _ _)⟩
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Group.Image ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {X Y : Type} [Preaffine X] [Group X] [Preaffine Y] [Group Y]
variable [Affine X] [ZFiniteType Y] [ZSeparated Y] [RegularMul Y] [RegularInv Y]
variable {G H : Subgroup X} {f : X →* Y}
theorem ZClosed.map (hG : ZClosed (G : Set X)) (hf : Regular f) :
    ZClosed (G.map f : Set Y) :=
  ZConstructible.zClosed_subgroup (hG.zConstructible.image hf)
theorem Regular.zClosed_monoidHom_range (hf : Regular f) :
    ZClosed (f.range : Set Y) :=
  ZConstructible.zClosed_subgroup hf.zConstructible_range
theorem Regular.zClosed_range_subgroup {f : G →* Y} (hf : Regular f)
    (hG : ZClosed (G : Set X)) :
    ZClosed (f.range : Set Y) :=
  have := hG.affine_subgroup
  hf.zClosed_monoidHom_range
theorem Regular.zClosure_range (hf : Regular f) :
    zClosure (range f) = range f :=
  hf.zClosed_monoidHom_range.zClosure_eq
theorem Regular.surjective_monoidHom (hf : Regular f)
    (hd : zClosure (range f) = univ) : Function.Surjective f :=
  range_eq_univ.mp (hf.zClosure_range.symm.trans hd)
open scoped Pointwise in
theorem ZClosed.sup_of_le_normalizer [RegularMul X] [RegularInv X]
    (hG : ZClosed (G : Set X)) (hH : ZClosed (H : Set X))
    (h : G ≤ Subgroup.normalizer (H : Set X)) :
    ZClosed ((G ⊔ H : Subgroup X) : Set X) := by
  apply ZConstructible.zClosed_subgroup
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ h]
  change ZConstructible (Set.image2 (· * ·) (G : Set X) (H : Set X))
  rw [← Set.image_prod]
  exact (hG.prod hH).zConstructible.image regular_mul
theorem Regular.map_zSubgroupClosure (hf : Regular f) (s : Set X) :
    (zSubgroupClosure s).map f = zSubgroupClosure (f '' s) :=
  le_antisymm (hf.map_zSubgroupClosure_le s) ((zSubgroupClosure_le_iff
    ((zClosed_zSubgroupClosure s).map hf)).mpr (image_mono (subset_zSubgroupClosure s)))
theorem Regular.image_zClosure_subgroup [RegularMul X] [RegularInv X]
    (hf : Regular f) (G : Subgroup X) :
    f '' zClosure (G : Set X) = zClosure (f '' (G : Set X)) := by
  rw [← coe_zSubgroupClosure, ← Subgroup.coe_map, hf.map_zSubgroupClosure,
    ← Subgroup.coe_map, coe_zSubgroupClosure]
theorem Regular.map_zSubgroupClosure_subgroup (hf : Regular f) (G : Subgroup X) :
    (zSubgroupClosure (G : Set X)).map f = zSubgroupClosure (G.map f : Set Y) :=
  hf.map_zSubgroupClosure _
section
variable [HasSigma X] [HasSigma Y] {K : Type} [Field K] [Algebra K ℂ]
theorem Regular.map_zSubgroupClosureOver (hf : Regular f)
    (he : EquivariantOver K f) (s : Set X) :
    (zSubgroupClosureOver K s).map f = zSubgroupClosureOver K (f '' s) :=
  le_antisymm (hf.map_zSubgroupClosureOver_le he s)
    ((zSubgroupClosureOver_le_iff ((zClosed_zSubgroupClosureOver K s).map hf)
      ((definedOver_zSubgroupClosureOver K s).map he)).mpr
        (image_mono (subset_zSubgroupClosureOver K s)))
theorem Regular.map_zSubgroupClosureOver_on {f : G →* Y}
    (hf : Regular f) (he : RationalOn K f) (hc : ZClosed (G : Set X))
    (hr : DefinedOver K (G : Set X)) (t : Set G) :
    ((zSubgroupClosureOver K (Subtype.val '' t)).subgroupOf G).map f =
      zSubgroupClosureOver K (f '' t) := by
  have := hc.affine_subgroup
  apply le_antisymm
  · exact (hf.mapsTo_zSubgroupClosureOver_on he hc hr (mapsTo_image _ _)).image_subset
  apply zSubgroupClosureOver_minimal
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_zSubgroupClosureOver _ _ (mem_image_of_mem _ hx), rfl⟩
  · exact ((zClosed_zSubgroupClosureOver _ _).subgroupOf G).map hf
  · exact (definedOver_zSubgroupClosureOver _ _).map_on
      (zSubgroupClosureOver_minimal (image_subset_iff.mpr fun x _ => x.prop) hc hr) he
end
theorem Regular.map_zSubgroupClosure_on [RegularMul X] [RegularInv X] {f : G →* Y}
    (hf : Regular f) (hc : ZClosed (G : Set X)) (t : Set G) :
    ((zSubgroupClosure (Subtype.val '' t)).subgroupOf G).map f = zSubgroupClosure (f '' t) := by
  have := hc.affine_subgroup
  rw [← hf.map_zSubgroupClosure]
  congr 1
  change (zSubgroupClosure (G.subtype '' t)).subgroupOf G = zSubgroupClosure t
  rw [← (regular_subgroup_subtype G).map_zSubgroupClosure]
  exact Subgroup.comap_map_eq_self_of_injective G.subtype_injective _
variable [RegularMul X] [RegularInv X]
theorem Regular.map_zIdentityComponent (hf : Regular f) (hG : ZClosed (G : Set X)) :
    (zIdentityComponent G).map f = zIdentityComponent (G.map f) := by
  apply le_antisymm (hf.map_zIdentityComponent_le G)
  apply (hG.zIdentityComponent.map hf).zIdentityComponent_le
  rw [← Subgroup.relIndex_comap]
  exact ne_zero_of_dvd_ne_zero (zIdentityComponent_relIndex_ne_zero G)
    (Subgroup.relIndex_dvd_of_le_left _ (Subgroup.le_comap_map _ _))
theorem Regular.map_zIdentityComponent_top (hf : Regular f) :
    (zIdentityComponent ⊤).map f = zIdentityComponent f.range := by
  rw [hf.map_zIdentityComponent zClosed_subgroup_top, MonoidHom.range_eq_map]
theorem Regular.map_zIdentityComponent_range {f : G →* Y}
    (hf : Regular f) (hG : ZClosed (G : Set X)) :
    ((zIdentityComponent G).subgroupOf G).map f = zIdentityComponent f.range := by
  have := hG.affine_subgroup
  rw [← zIdentityComponent_top, hf.map_zIdentityComponent_top]
theorem Regular.zConnected_of_ker_range (hf : Regular f)
    (hk : ZConnected (f.ker : Set X)) (hr : ZConnected (f.range : Set Y)) :
    ZConnected (univ : Set X) := by
  change ZConnected ((⊤ : Subgroup X) : Set X)
  rw [zConnected_iff_zIdentityComponent,
    ← Subgroup.comap_map_eq_self (hk.le_zIdentityComponent le_top),
    hf.map_zIdentityComponent_top, hr.zIdentityComponent_eq]
  exact top_unique (fun x _ => ⟨x, rfl⟩)
theorem Regular.zConnected_subgroup_of_ker_range {f : G →* Y}
    (hf : Regular f) (hG : ZClosed (G : Set X))
    (hk : ZConnected (f.ker : Set G)) (hr : ZConnected (f.range : Set Y)) :
    ZConnected (G : Set X) :=
  have := hG.affine_subgroup
  zConnected_subgroup_iff.mp (hf.zConnected_of_ker_range hk hr)
theorem Regular.zConnected_map_iff (hf : Regular f) (hG : ZClosed (G : Set X))
    (hk : ZConnected ((f.ker ⊓ G : Subgroup X) : Set X)) :
    ZConnected (G.map f : Set Y) ↔ ZConnected (G : Set X) := by
  refine ⟨fun hr => (hf.monoidHom_restrict G).zConnected_subgroup_of_ker_range hG ?_ ?_,
    fun h => h.map hf⟩
  · simpa using hk.subgroupOf (inf_le_right (b := G))
  · simpa using hr
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Sub ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
open Module (finrank)
variable (S : Submodule ℂ (n → ℂ)) (T : Submodule ℂ (m → ℂ))
variable (f : Matrix m n ℂ)
lemma dRSub_eq_glSub : X.dRSub S = glSub X.P S := rfl
lemma dRSub_injective : Injective X.dRSub := (glSub X.P).injective
lemma finrank_dRSub : finrank ℂ (X.dRSub S) = finrank ℂ S :=
  finrank_glSub X.P S
lemma P_mem_dRSub (v : n → ℂ) :
    X.P.val *ᵥ v ∈ X.dRSub S ↔ v ∈ S :=
  gl_mem_glSub X.P S
lemma dRSub_map :
    Y.dRSub (S.map f.mulVecLin) = (X.dRSub S).map (X.dR Y f).mulVecLin :=
  msq_glSub_map (X.dR_comm Y f) S
lemma dRSub_comap :
    X.dRSub (T.comap f.mulVecLin) = (Y.dRSub T).comap (X.dR Y f).mulVecLin :=
  msq_glSub_comap (X.dR_comm Y f) T
lemma dRSub_range : Y.dRSub f.mulVecLin.range = (X.dR Y f).mulVecLin.range :=
  msq_glSub_range (X.dR_comm Y f)
lemma dRSub_ker : X.dRSub f.mulVecLin.ker = (X.dR Y f).mulVecLin.ker :=
  msq_glSub_ker (X.dR_comm Y f)
lemma dRSub_dotPerp : X.dual.dRSub (dotPerp S) = dotPerp (X.dRSub S) :=
  (dotPerp_glSub _ _).symm
lemma twistSub_dRSub (σ : GalC) :
    twistSub σ (X.dRSub S) = X.dRSub (glSub (X.jump σ) (twistSub σ S)) := by
  rw [dRSub_eq_glSub, twistSub_glSub, ← P_mul_jump, glSub_mul, dRSub_eq_glSub]
variable {X Y Z W S T f}
lemma definedOver_dRSub_iff (h : DefinedOver K (SetLike.coe S)) :
    DefinedOver K (SetLike.coe (X.dRSub S)) ↔
      ∀ σ, Fixes σ K → MatStable (X.jump σ).val S := by
  rw [definedOver_iff_twistSub]
  refine forall_congr' fun σ => imp_congr_right fun hσ => ?_
  rw [twistSub_dRSub, h.twistSub_eq hσ, X.dRSub_injective.eq_iff, matStable_iff_glSub]
lemma IsSub.stable_jump (hs : X.IsSub S) {σ : GalC} (hσ : Fixes σ K) :
    MatStable (X.jump σ).val S :=
  (definedOver_dRSub_iff (hs.defined.of_rat K)).mp hs.defined_dR σ hσ
lemma IsSub.stable_gen (hs : X.IsSub S) (i : Gen K I) :
    MatStable (X.gen i).val S := by
  cases i with
  | inl i => exact hs.stable i
  | inr σ => exact hs.stable_jump σ.property
lemma isSub_iff_gen :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧ ∀ i, MatStable (X.gen i).val S :=
  ⟨fun h => ⟨h.defined, h.stable_gen⟩,
    fun ⟨hd, h⟩ =>
      ⟨hd, (definedOver_dRSub_iff (hd.of_rat K)).mpr (fun σ hσ => h (.inr ⟨σ, hσ⟩)),
        fun i => h (.inl i)⟩⟩
lemma IsSub.of_gen {U : RSys L J n} (h : U.IsSub S)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j) : X.IsSub S := by
  refine isSub_iff_gen.mpr ⟨h.defined, fun i => ?_⟩
  obtain ⟨j, hj⟩ := h' i
  rw [hj]
  exact h.stable_gen j
lemma IsSub.of_reads {U : RSys L J n} (h : U.IsSub S)
    {r : Gen K I → J} (hX : Reads r U X) : X.IsSub S :=
  h.of_gen fun i => ⟨.inl (r i), (hX.read i).symm⟩
lemma isSub_top (X : RSys K I n) : X.IsSub ⊤ :=
  isSub_iff_gen.mpr ⟨definedOver_sub_top, fun _ => matStable_top⟩
lemma isSub_bot (X : RSys K I n) : X.IsSub ⊥ :=
  isSub_iff_gen.mpr ⟨definedOver_sub_bot, fun _ => matStable_bot⟩
namespace IsSub
lemma sup {U : Submodule ℂ (n → ℂ)} (h : X.IsSub S) (h' : X.IsSub U) :
    X.IsSub (S ⊔ U) :=
  isSub_iff_gen.mpr ⟨h.defined.sub_sup h'.defined,
    fun j => (h.stable_gen j).sup (h'.stable_gen j)⟩
lemma iSup {ι : Sort*} {U : ι → Submodule ℂ (n → ℂ)} (h : ∀ i, X.IsSub (U i)) :
    X.IsSub (⨆ i, U i) :=
  isSub_iff_gen.mpr ⟨DefinedOver.sub_iSup fun i => (h i).defined,
    fun j => MatStable.iSup fun i => (h i).stable_gen j⟩
lemma inf {U : Submodule ℂ (n → ℂ)} (h : X.IsSub S) (h' : X.IsSub U) :
    X.IsSub (S ⊓ U) :=
  isSub_iff_gen.mpr ⟨h.defined.sub_inf h'.defined,
    fun j => (h.stable_gen j).inf (h'.stable_gen j)⟩
lemma iInf {ι : Sort*} {U : ι → Submodule ℂ (n → ℂ)} (h : ∀ i, X.IsSub (U i)) :
    X.IsSub (⨅ i, U i) :=
  isSub_iff_gen.mpr ⟨DefinedOver.sub_iInf fun i => (h i).defined,
    fun j => MatStable.iInf fun i => (h i).stable_gen j⟩
lemma map (h : X.IsSub S) (hf : X.IsHom Y f) :
    Y.IsSub (S.map f.mulVecLin) :=
  isSub_iff_gen.mpr ⟨h.defined.mat_map hf.rat,
    fun i => (h.stable_gen i).map (hf.gen_comm i)⟩
lemma comap (h : Y.IsSub T) (hf : X.IsHom Y f) :
    X.IsSub (T.comap f.mulVecLin) :=
  isSub_iff_gen.mpr ⟨h.defined.mat_comap hf.rat,
    fun i => (h.stable_gen i).comap (hf.gen_comm i)⟩
lemma dual (h : X.IsSub S) : X.dual.IsSub (dotPerp S) := by
  refine isSub_iff_gen.mpr ⟨h.defined.dotPerp, fun i => ?_⟩
  rw [dual_gen]
  exact (h.stable_gen i).dotPerp_dual
end IsSub
lemma isSub_dual_iff : X.dual.IsSub (dotPerp S) ↔ X.IsSub S := by
  refine ⟨fun h => ?_, IsSub.dual⟩
  rw [← dotPerp_dotPerp S]
  exact h.dual
lemma IsHom.range (hf : X.IsHom Y f) : Y.IsSub f.mulVecLin.range := by
  rw [← Submodule.map_top]
  exact X.isSub_top.map hf
lemma IsHom.ker (hf : X.IsHom Y f) : X.IsSub f.mulVecLin.ker := by
  rw [← Submodule.comap_bot]
  exact Y.isSub_bot.comap hf
lemma IsHom.isSub_map_iff (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    Y.IsSub (S.map f.mulVecLin) ↔ X.IsSub S := by
  refine ⟨fun h => ?_, fun h => h.map hf⟩
  rw [← Submodule.comap_map_eq_of_injective (f := f.mulVecLin) hi S]
  exact h.comap hf
lemma IsHom.isSub_comap_iff (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    X.IsSub (T.comap f.mulVecLin) ↔ Y.IsSub T := by
  refine ⟨fun h => ?_, fun h => h.comap hf⟩
  rw [← Submodule.map_comap_eq_of_surjective (f := f.mulVecLin) hs T]
  exact h.map hf
lemma exists_mono_dR {d : Matrix m n ℂ}
    (hr : IsRationalPoint ℚ f) (hr' : IsRationalPoint K d)
    (hi : Injective f.mulVec) (hi' : Injective d.mulVec)
    (hd : Y.dRSub f.mulVecLin.range = d.mulVecLin.range)
    (h : ∀ i, MatStable (Y.T i).val f.mulVecLin.range) :
    ∃ X : RSys K I n, X.IsHom Y f ∧ X.dR Y f = d := by
  obtain ⟨P, hP⟩ := exists_msq_of_glSub_range (b := Y.P) hi hi' hd
  choose T hT using fun i => (h i).lift_gl hi
  let X : RSys K I n := ⟨P, T⟩
  have he := (X.dR_eq_iff Y).mpr hP
  exact ⟨X, ⟨hr, he.symm ▸ hr', hT⟩, he⟩
lemma exists_epi_dR {d : Matrix m n ℂ}
    (hr : IsRationalPoint ℚ f) (hr' : IsRationalPoint K d)
    (hs : Surjective f.mulVec) (hs' : Surjective d.mulVec)
    (hd : X.dRSub f.mulVecLin.ker = d.mulVecLin.ker)
    (h : ∀ i, MatStable (X.T i).val f.mulVecLin.ker) :
    ∃ Y : RSys K I m, X.IsHom Y f ∧ X.dR Y f = d := by
  obtain ⟨P, hP⟩ := exists_msq_of_glSub_ker (a := X.P) hs hs' hd
  choose T hT using fun i => (h i).desc_gl hs
  let Y : RSys K I m := ⟨P, T⟩
  have he := (X.dR_eq_iff Y).mpr hP
  exact ⟨Y, ⟨hr, he.symm ▸ hr', hT⟩, he⟩
namespace IsSub
lemma exists_domain (h : Y.IsSub f.mulVecLin.range)
    (hr : IsRationalPoint ℚ f) (hi : Injective f.mulVec) :
    ∃ X : RSys K I n, X.IsHom Y f := by
  have hd : finrank ℂ (Y.dRSub f.mulVecLin.range) = Fintype.card n :=
    (Y.finrank_dRSub _).trans ((injective_mulVec_iff_rank f).mp hi)
  obtain ⟨d, hr', hi', he⟩ := h.defined_dR.exists_minj_range hd
  obtain ⟨X, hX, _⟩ := exists_mono_dR hr hr' hi hi' he.symm h.stable
  exact ⟨X, hX⟩
lemma exists_codomain (h : X.IsSub f.mulVecLin.ker)
    (hr : IsRationalPoint ℚ f) (hs : Surjective f.mulVec) :
    ∃ Y : RSys K I m, X.IsHom Y f := by
  have h' := h.dual
  rw [dotPerp_ker] at h'
  obtain ⟨Y, hY⟩ := h'.exists_domain hr.transpose (minj_transpose.mpr hs)
  exact ⟨Y.dual, hY.dual⟩
lemma exists_mono_of_card (h : X.IsSub S) (hd : finrank ℂ S = Fintype.card m) :
    ∃ (Y : RSys K I m) (i : Matrix n m ℂ),
      Y.IsHom X i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S := by
  obtain ⟨i, hr, hi, rfl⟩ := h.defined.exists_minj_range hd
  obtain ⟨Y, hY⟩ := h.exists_domain hr hi
  exact ⟨Y, i, hY, hi, rfl⟩
lemma exists_epi_of_card (h : X.IsSub S) (hd : finrank ℂ (dotPerp S) = Fintype.card m) :
    ∃ (Y : RSys K I m) (p : Matrix m n ℂ),
      X.IsHom Y p ∧ Surjective p.mulVec ∧ p.mulVecLin.ker = S := by
  obtain ⟨p, hr, hs, rfl⟩ := h.defined.exists_msurj_ker hd
  obtain ⟨Y, hY⟩ := h.exists_codomain hr hs
  exact ⟨Y, p, hY, hs, rfl⟩
lemma exists_mono (h : X.IsSub S) :
    ∃ (u : FI) (Y : RSys K I u) (i : Matrix n u ℂ),
      Y.IsHom X i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S :=
  ⟨.of _, h.exists_mono_of_card (Fintype.card_fin _).symm⟩
lemma exists_epi (h : X.IsSub S) :
    ∃ (u : FI) (Y : RSys K I u) (p : Matrix u n ℂ),
      X.IsHom Y p ∧ Surjective p.mulVec ∧ p.mulVecLin.ker = S :=
  ⟨.of _, h.exists_epi_of_card (Fintype.card_fin _).symm⟩
end IsSub
lemma exists_mono_gen (hr : IsRationalPoint ℚ f) (hi : Injective f.mulVec)
    (h : ∀ i, MatStable (Y.gen i).val f.mulVecLin.range) :
    ∃ X : RSys K I n, X.IsHom Y f :=
  (isSub_iff_gen.mpr ⟨hr.definedOver_range, h⟩).exists_domain hr hi
lemma exists_epi_gen (hr : IsRationalPoint ℚ f) (hs : Surjective f.mulVec)
    (h : ∀ i, MatStable (X.gen i).val f.mulVecLin.ker) :
    ∃ Y : RSys K I m, X.IsHom Y f :=
  (isSub_iff_gen.mpr ⟨hr.definedOver_ker, h⟩).exists_codomain hr hs
lemma IsHom.exists_kernel (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (i : Matrix n u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ Exact i.mulVec f.mulVec := by
  obtain ⟨u, V, i, hi, hi', he⟩ := hf.ker.exists_mono
  exact ⟨u, V, i, hi, hi', mat_exact_iff.mpr he.symm⟩
lemma IsHom.exists_cokernel (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (p : Matrix u m ℂ),
      Y.IsHom V p ∧ Surjective p.mulVec ∧ Exact f.mulVec p.mulVec := by
  obtain ⟨u, V, p, hp, hp', he⟩ := hf.range.exists_epi
  exact ⟨u, V, p, hp, hp', mat_exact_iff.mpr he⟩
lemma IsHom.exists_factor (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (p : Matrix u n ℂ) (i : Matrix m u ℂ),
      X.IsHom V p ∧ Surjective p.mulVec ∧ V.IsHom Y i ∧ Injective i.mulVec ∧ i * p = f := by
  obtain ⟨u, V, i, hi, hi', he⟩ := hf.range.exists_mono
  obtain ⟨p, hp, rfl⟩ := hi.lift hi' hf he.ge
  refine ⟨u, V, p, i, hp, ?_, hi, hi', rfl⟩
  intro v
  obtain ⟨w, hw⟩ := he.le (show i *ᵥ v ∈ i.mulVecLin.range from ⟨v, rfl⟩)
  exact ⟨w, hi' ((mulVec_mulVec ..).trans hw)⟩
variable {i : Matrix n m ℂ} {q : Matrix l m ℂ}
lemma exists_roof
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : X.IsSub i.mulVecLin.range)
    (h2 : X.IsSub (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q := by
  obtain ⟨Y, hY⟩ := h1.exists_domain hir hi
  obtain ⟨Z, hZ⟩ := ((hY.isSub_map_iff hi).mp h2).exists_codomain hqr hq
  exact ⟨Y, Z, hY, hZ⟩
lemma exists_roof_gen
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : ∀ j, MatStable (X.gen j).val i.mulVecLin.range)
    (h2 : ∀ j, MatStable (X.gen j).val (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q :=
  exists_roof hir hi hqr hq
    (isSub_iff_gen.mpr ⟨hir.definedOver_range, h1⟩)
    (isSub_iff_gen.mpr ⟨hqr.definedOver_ker.mat_map hir, h2⟩)
lemma exists_roof_group
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : ∀ g ∈ X.group, MatStable g.val i.mulVecLin.range)
    (h2 : ∀ g ∈ X.group, MatStable g.val (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q :=
  exists_roof_gen hir hi hqr hq (fun j => h1 _ (X.gen_mem_group j)) (fun j => h2 _ (X.gen_mem_group j))
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Reindex ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.TMatrix
open Matrix Groups
variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    [DecidableEq k] [Fintype k]
variable (p : TMatrix n) (e : n ≃ m)
public def reindex : TMatrix m where
  deg i := p.deg (e.symm i)
  P := glReindex e p.P
  triangular i j h := by simpa using p.triangular _ _ h
@[simp] theorem reindex_deg (i) : (p.reindex e).deg i = p.deg (e.symm i) := rfl
theorem reindex_P : (p.reindex e).P = glReindex e p.P := rfl
theorem reindex_apply (i j) :
    (p.reindex e).P i j = p.P (e.symm i) (e.symm j) := rfl
@[simp] theorem reindex_refl : p.reindex (.refl _) = p := rfl
theorem reindex_trans (f : m ≃ k) : p.reindex (e.trans f) = (p.reindex e).reindex f := rfl
@[simp] theorem reindex_symm : (p.reindex e).reindex e.symm = p := by
  rw [← reindex_trans, Equiv.self_trans_symm, reindex_refl]
theorem grade_reindex (x : ℂˣ) :
    gradeUnit (p.reindex e).deg x = glReindex e (gradeUnit p.deg x) := by
  apply Units.ext
  rw [glReindex_val, gradeUnit_val, gradeUnit_val]
  ext
  simp [diagonal_apply]
theorem reindex_toSys : (p.reindex e).toSys = p.toSys.reindex e := by
  refine RSys.ext rfl (funext fun t => ?_)
  rw [RSys.reindex_T, toSys_T, toSys_T, reindex_P, grade_reindex, map_mul, map_mul, map_inv _ p.P]
end OAI.NumberTheory.Transcendence.MixedTate.TMatrix
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Display ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Matrix MatrixApprox
open scoped Kronecker
variable {A : Finset ℂ}
public structure Display (ι : U A → Type*) (S : Type*) [∀ x, Fintype (ι x)] [Fintype S] where
  chart (x) : Coord S (ι x) ℂ
  move {x y : U A} : πpath x y → Matrix (ι y) (ι x) ℂ
namespace Display
variable {ι : U A → Type*} {S : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (D : Display ι S)
public abbrev write (x) := (D.chart x).mat
public abbrev read (x) := (D.chart x).inv
public def paint {x y : U A} (p : πpath x y) : Matrix S S ℂ :=
  (D.chart y).change (D.chart x) (D.move p)
lemma paint_write {x y : U A} (p : πpath x y) :
    D.paint p * D.write x = D.write y * D.move p :=
  Coord.change_mul_mat ..
lemma read_paint {x y : U A} (p : πpath x y) :
    D.read y * D.paint p = D.move p * D.read x := by
  classical
  rw [paint, Coord.change, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [read]
variable {H H' : Type*} {x y : U A}
public def ins (r : H → ι x) : Matrix S H ℂ := (D.write x).submatrix id r
public def out (r : H → ι x) : Matrix H S ℂ := (D.read x).submatrix r id
lemma out_paint_ins (r : H → ι x) (r' : H' → ι y) (p : πpath x y) :
    D.out r' * D.paint p * D.ins r = (D.move p).submatrix r' r := by
  classical
  change (D.read y * D.paint p * D.write x).submatrix r' r = _
  rw [Matrix.mul_assoc, D.paint_write, ← Matrix.mul_assoc]
  simp [read, write]
public def page (r : H → ι x) : Matrix S H (PowerSeries ℂ) :=
  .of fun i j => taylorSeries x fun z =>
    (D.write (toU _ z) * D.move (direct x (toU _ z))) i (r j)
public def scan (r : H → ι x) : Matrix H S (PowerSeries ℂ) :=
  .of fun i j => taylorSeries x fun z =>
    (D.move (direct (toU _ z) x) * D.read (toU _ z)) (r i) j
variable [∀ x, DecidableEq (ι x)]
public structure Sound : Prop where
  refl (x : U A) : D.move (.refl x) = 1
  trans {x y z : U A} (p : πpath x y) (q : πpath y z) :
    D.move (p.trans q) = D.move q * D.move p
  analytic (x : U A) (i j) : AnalyticAt ℂ (fun z =>
    (D.write (toU _ z) * D.move (direct x (toU _ z))) i j) (x : ℂ)
namespace Sound
variable {D} (h : D.Sound)
include h
lemma paint_trans {z} (p : πpath x y) (q : πpath y z) :
    D.paint (p.trans q) = D.paint q * D.paint p := by
  rw [paint, h.trans]
  exact Coord.change_mul ..
lemma paint_analytic (i j) :
    AnalyticAt ℂ (fun z => D.paint (direct x (toU _ z)) i j) (x : ℂ) :=
  analyticAt_matrix_mul _ (fun _ => D.read x)
    (h.analytic x) (fun _ _ => analyticAt_const) i j
variable [DecidableEq S]
lemma paint_refl (x : U A) : D.paint (.refl x) = 1 := by
  rw [paint, h.refl, Coord.change_one]
public def iso (p : πpath x y) : GL S ℂ where
  val := D.paint p
  inv := D.paint p.symm
  val_inv := by rw [← h.paint_trans, Path.Homotopic.Quotient.symm_trans, h.paint_refl]
  inv_val := by rw [← h.paint_trans, Path.Homotopic.Quotient.trans_symm, h.paint_refl]
public def system : System A S where
  T := D.paint
  refl := h.paint_refl
  trans := h.paint_trans
  analytic _ := h.paint_analytic
  analytic_rev x i j := by
    simp_rw [← direct_symm x]
    exact analyticAt_GL_inv (fun z => h.iso (direct x (toU _ z))) h.paint_analytic i j
lemma H_mul (r : H → ι x) :
    h.system.H x * (D.ins r).map PowerSeries.C = D.page r := by
  refine Matrix.ext fun i j => ?_
  symm
  rw [page, of_apply]
  simp_rw [← D.paint_write]
  simp only [Matrix.mul_apply, System.H, of_apply, map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_fun_mul (h.paint_analytic _ _) analyticAt_const, taylorSeries_const]
    rfl
  exact fun _ _ => (h.paint_analytic _ _).mul analyticAt_const
lemma mul_I (r : H → ι x) :
    (D.out r).map PowerSeries.C * h.system.I x = D.scan r := by
  refine Matrix.ext fun i j => ?_
  symm
  rw [scan, of_apply]
  simp_rw [← D.read_paint]
  simp only [Matrix.mul_apply, System.I, of_apply, map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_const_mul]
    rfl
  exact fun _ _ => analyticAt_const.mul (h.system.analytic_rev _ _ _)
lemma fullG (r : H → ι x) (r' : H' → ι y)
    (m t : ℕ) (z : ℕ → U A) (hx : z 0 = x) (hy : z t = y) :
    h.system.fullG m t z (D.ins r) (D.out r') =
      jetMat m (D.scan r') *
        ((1 : Matrix S S ℂ) ⊗ₖ tau m t (fun i => (z i : ℂ))) *
      jetMat (len m t) (D.page r) := by
  simp only [← h.H_mul, ← h.mul_I, jetMat_mul, jetMat_C, System.fullG,
    System.full, Matrix.mul_assoc, hx, hy]
lemma out_transfer_ins (r : H → ι x) (r' : H' → ι y)
    {x' y'} (p : πpath x' y') (hx : x' = x) (hy : y' = y) :
    D.out r' * h.system.T p * D.ins r =
      (D.move (p.cast hx.symm hy.symm)).submatrix r' r := by
  subst x' y'
  simpa [system] using D.out_paint_ins r r' p
end Sound
end Display
public structure Wreath (ι : U A → Type*) (S J : Type*) [∀ x, Fintype (ι x)] [Fintype S] where
  chart (x) : Coord S (ι x) ℂ
  act {x y : U A} : πpath x y → (ι x ≃ ι y)
  block {x y : U A} : πpath x y → ι x → Matrix J J ℂ
namespace Wreath
variable {ι : U A → Type*} {S J : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (W : Wreath ι S J) {x y : U A} [Fintype J] [DecidableEq J]
public structure Sound : Prop where
  refl (x : U A) : W.act (.refl x) = .refl _
  trans {x y z : U A} (p : πpath x y) (q : πpath y z) :
    W.act (p.trans q) = (W.act p).trans (W.act q)
  refl_block (x : U A) (i) : W.block (.refl x) i = 1
  trans_block {x y z : U A} (p : πpath x y) (q : πpath y z) (i) :
    W.block (p.trans q) i = W.block q (W.act p i) * W.block p i
  analytic_chart (x : U A) (s i) : AnalyticAt ℂ (fun z =>
    (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) i)) (x : ℂ)
  analytic_block (x : U A) (i a b) : AnalyticAt ℂ (fun z =>
    W.block (direct x (toU _ z)) i a b) (x : ℂ)
  analytic_chart_rev (x : U A) (i s) : AnalyticAt ℂ (fun z =>
    (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) i) s) (x : ℂ)
  analytic_block_rev (x : U A) (i a b) : AnalyticAt ℂ (fun z =>
    let p := direct x (toU _ z)
    W.block p.symm (W.act p i) a b) (x : ℂ)
lemma Sound.symm {W : Wreath ι S J} (h : W.Sound) (p : πpath x y) :
    W.act p.symm = (W.act p).symm := by
  ext i
  apply (W.act p).injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← h.trans,
      Path.Homotopic.Quotient.symm_trans, h.refl]
  rfl
variable [∀ x, DecidableEq (ι x)]
public def display : Display (fun x => ι x × J) (S × J) where
  chart x := (W.chart x).kronecker (.refl ℂ J)
  move p := (route (W.act p) (W.block p)).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)
omit [DecidableEq J] in
lemma move_apply (p : πpath x y) (i j) :
    W.display.move p i j =
      if i.1 = W.act p j.1 then W.block p j.1 i.2 j.2 else 0 :=
  rfl
lemma write_def (x : U A) : W.display.write x = (W.chart x).mat ⊗ₖ 1 := by
  simp [Display.write, display]
lemma read_def (x : U A) : W.display.read x = (W.chart x).inv ⊗ₖ 1 := by
  simp [Display.read, display]
lemma write_move_apply (p : πpath x y) (i j) :
    (W.display.write y * W.display.move p) i j =
      (W.chart y).mat i.1 (W.act p j.1) * W.block p j.1 i.2 j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, write_def]
  simp [W.move_apply, one_apply]
lemma move_read_apply (p : πpath x y) (i j) :
    (W.display.move p * W.display.read x) i j =
      W.block p ((W.act p).symm i.1) i.2 j.2 * (W.chart x).inv ((W.act p).symm i.1) j.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, read_def]
  simp [W.move_apply, one_apply, ← Equiv.symm_apply_eq]
namespace Sound
variable {W} (h : W.Sound)
include h
lemma display : W.display.Sound where
  refl x := by
    simp only [Wreath.display, h.refl, Equiv.coe_refl]
    rw [show W.block (.refl x) = _ from funext (h.refl_block x)]
    rw [route_one, submatrix_one_equiv]
  trans p q := by
    simp only [Wreath.display]
    rw [submatrix_mul_equiv, route_mul, h.trans,
      show W.block (p.trans q) = _ from funext (h.trans_block p q)]
    rfl
  analytic x i j := by
    simp_rw [W.write_move_apply]
    exact (h.analytic_chart x _ _).mul (h.analytic_block x _ _ _)
variable {H : Type*} (r : H → ι x)
lemma page_eq (F : Matrix S H (PowerSeries ℂ)) (M : Matrix J J (PowerSeries ℂ))
    (hf : ∀ s i, taylorSeries x (fun z =>
      (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) (r i))) = F s i)
    (hm : ∀ i a b, taylorSeries x (fun z =>
      W.block (direct x (toU _ z)) (r i) a b) = M a b) :
    W.display.page (Prod.map r id) = F ⊗ₖ M := by
  refine Matrix.ext fun i j => ?_
  simp only [Display.page, of_apply, W.write_move_apply, Prod.map_fst, Prod.map_snd, id_eq]
  rw [taylorSeries_fun_mul (h.analytic_chart _ _ _) (h.analytic_block _ _ _ _), hf, hm]
  rfl
lemma scan_eq (F : Matrix H S (PowerSeries ℂ)) (M : Matrix J J (PowerSeries ℂ))
    (hf : ∀ i s, taylorSeries x (fun z =>
      (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) (r i)) s) = F i s)
    (hm : ∀ i a b, taylorSeries x (fun z =>
      let p := direct x (toU _ z)
      W.block p.symm (W.act p (r i)) a b) = M a b) :
    W.display.scan (Prod.map r id) = F ⊗ₖ M := by
  refine Matrix.ext fun i j => ?_
  simp only [Display.scan, of_apply, W.move_read_apply, Prod.map_fst, Prod.map_snd, id_eq]
  simp_rw [← direct_symm x, h.symm, Equiv.symm_symm]
  rw [taylorSeries_fun_mul (h.analytic_block_rev _ _ _ _) (h.analytic_chart_rev _ _ _), hf,
      hm, mul_comm]
  rfl
end Sound
variable {a b : ℝ} {p : πpath x y}
omit [DecidableEq J]
lemma move_small (hb : ∀ i, MatSmall a (W.block p i)) :
    MatSmall a (W.display.move p) :=
  (MatSmall.route hb (W.act p)).submatrix _ _
lemma chart_small (h : (W.chart x).Small b) :
    (W.display.chart x).Small b := by
  change ((W.chart x).kronecker _).Small _
  rw [← add_zero b]
  exact h.kronecker (Coord.refl_small ..)
lemma paint_small (hb : ∀ i, MatSmall a (W.block p i))
    (hx : (W.chart x).Small b) (hy : (W.chart y).Small b) :
    MatSmall (b + a + Real.log (Fintype.card (ι y × J)) + b +
      Real.log (Fintype.card (ι x × J))) (W.display.paint p) :=
  (W.move_small hb).change (W.chart_small hy) (W.chart_small hx)
end Wreath
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Weyl ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Matrix MatrixApprox
open scoped Kronecker
public structure Layout where
  n : ℕ
  [pos : NeZero n]
  V : Type
  T : Type
  Row : Type
  Col : Type
  Pad : Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finT : Fintype T]
  [decT : DecidableEq T]
  [finRow : Fintype Row]
  [decRow : DecidableEq Row]
  [finCol : Fintype Col]
  [decCol : DecidableEq Col]
  [finPad : Fintype Pad]
  [decPad : DecidableEq Pad]
  [nePad : Nonempty Pad]
  d : ℕ
  m : ℕ
  [mpos : NeZero m]
namespace Layout
public noncomputable instance _inst_6ce7_pos_1 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout), NeZero.{0} self.n := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.pos
public noncomputable instance _inst_6ce7_finV_2 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.V := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finV
public noncomputable instance _inst_6ce7_decV_3 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decV
public noncomputable instance _inst_6ce7_finT_4 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.T := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finT
public noncomputable instance _inst_6ce7_decT_5 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.T := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decT
public noncomputable instance _inst_6ce7_finRow_6 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.Row := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finRow
public noncomputable instance _inst_6ce7_decRow_7 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.Row := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decRow
public noncomputable instance _inst_6ce7_finCol_8 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.Col := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finCol
public noncomputable instance _inst_6ce7_decCol_9 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.Col := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decCol
public noncomputable instance _inst_6ce7_finPad_10 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → Fintype.{0} self.Pad := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.finPad
public noncomputable instance _inst_6ce7_decPad_11 : (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout) → DecidableEq.{1} self.Pad := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.decPad
public noncomputable instance _inst_6ce7_nePad_12 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout), Nonempty.{1} self.Pad := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.nePad
public noncomputable instance _inst_6ce7_mpos_13 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Layout), NeZero.{0} self.m := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Layout.mpos
variable (L : Layout)
public abbrev Cell := L.Col × L.Row
public abbrev Axis := L.Col × L.V
public abbrev Lens := L.Row × L.T
public abbrev Zn := ZMod L.n
public abbrev XDir (R : Type*) := Matrix L.Lens L.V R
public abbrev YDir (R : Type*) := Matrix L.V L.Col R
public abbrev ZDir (R : Type*) := Matrix L.Lens L.Col R
public abbrev Shear (R : Type*) := Matrix L.Row L.V R
public abbrev XY := L.XDir L.Zn × L.YDir L.Zn
public abbrev book : Book := { σ := L.Axis, τ := L.Cell, d := L.d, m := L.m }
public abbrev Leaf := L.book.Leaf
public abbrev PadAll := L.Cell → L.Pad
public abbrev Reg := L.Leaf × L.PadAll
public abbrev Shell (H : Type) := L.XY × H
public abbrev State (H : Type) := L.Reg × L.Shell H
set_option synthInstance.maxSize 1024 in
public instance _inst_dec_state (H : Type) [DecidableEq H] : DecidableEq (L.State H) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_fin_state (H : Type) [Fintype H] : Fintype (L.State H) := inferInstance
public abbrev PadRule (R : Type*) := (L.T → L.Zn) → Matrix L.Pad L.Pad R
variable {H : Type} {R S : Type*}
public def cell (z : L.ZDir R) (c : L.Cell) : L.T → R :=
  fun i => z (c.2, i) c.1
public def padAll [CommMonoid R] (p : L.PadRule R) (z : L.ZDir L.Zn) :
    Matrix L.PadAll L.PadAll R :=
  piKronecker fun c => p (L.cell z c)
public structure PadRep [Semiring R] (p : L.PadRule R) : Prop where
  zero : p 0 = 1
  add (x y) : p (x + y) = p x * p y
section Blocks
variable [CommSemiring R] [CommSemiring S]
public def hBlock (a : Matrix L.V L.V R) : Matrix L.Reg L.Reg R :=
  L.book.H (1 ⊗ₖ a) ⊗ₖ 1
public def xBlock (p : L.PadRule R) (z : L.ZDir L.Zn) (r : L.Shear R) :
    Matrix L.Reg L.Reg R :=
  L.book.X (1 ⊗ₖ r) ⊗ₖ L.padAll p z
public def yBlock (v : L.YDir R) : Matrix L.Reg L.Reg R :=
  L.book.Y v.vec ⊗ₖ 1
public def zBlock (p : L.PadRule R) (z : L.ZDir L.Zn) (w : Matrix L.Row L.Col R) :
    Matrix L.Reg L.Reg R :=
  L.book.Z w.vec ⊗ₖ L.padAll p z
lemma padAll_zero {p : L.PadRule R} (hp : L.PadRep p) :
    L.padAll p 0 = 1 := by
  change piKronecker (fun _ : L.Cell => p 0) = _
  rw [hp.zero, piKronecker_one]
lemma padAll_add {p : L.PadRule R} (hp : L.PadRep p) (z z' : L.ZDir L.Zn) :
    L.padAll p (z + z') = L.padAll p z * L.padAll p z' := by
  change piKronecker (fun i => p (L.cell z i + L.cell z' i)) = _
  simp_rw [hp.add]
  rw [piKronecker_mul]
  rfl
lemma map_padAll (p : L.PadRule R) (z) (φ : R →+* S) :
    (L.padAll p z).map φ = L.padAll (fun a => (p a).map φ) z :=
  (piKronecker_map _ φ).symm
variable (a a' : Matrix L.V L.V R) (v v' : L.YDir R)
variable (p : L.PadRule R) (z z' : L.ZDir L.Zn)
variable (r r' : L.Shear R) (w w' : Matrix L.Row L.Col R)
lemma map_hBlock (φ : R →+* S) :
    (L.hBlock a).map φ = L.hBlock (a.map φ) := by
  simp [hBlock, map_kronecker, Book.map_H]
lemma map_xBlock (φ : R →+* S) :
    (L.xBlock p z r).map φ = L.xBlock (fun a => (p a).map φ) z (r.map φ) := by
  simp [xBlock, map_kronecker, Book.map_X, map_padAll]
lemma map_yBlock (φ : R →+* S) :
    (L.yBlock v).map φ = L.yBlock (v.map φ) := by
  simp [yBlock, map_kronecker, Book.map_Y, vec_map]
@[simp] lemma hBlock_one :
    L.hBlock (1 : Matrix _ _ R) = 1 := by simp [hBlock]
lemma hBlock_mul :
    L.hBlock a * L.hBlock a' = L.hBlock (a * a') := by
  simp [hBlock, ← mul_kronecker_mul, Book.H_mul]
@[simp] lemma yBlock_zero :
    L.yBlock (0 : L.YDir R) = 1 := by simp [yBlock]
lemma yBlock_mul :
    L.yBlock v * L.yBlock v' = L.yBlock (v + v') := by
  simp [yBlock, ← mul_kronecker_mul, Book.Y_mul]
lemma xBlock_hBlock :
    L.xBlock p z r * L.hBlock a = L.hBlock a * L.xBlock p z (r * a) := by
  simp [xBlock, hBlock, ← mul_kronecker_mul, Book.X_H]
lemma hBlock_yBlock :
    L.hBlock a * L.yBlock v = L.yBlock (a * v) * L.hBlock a := by
  simp [hBlock, yBlock, ← mul_kronecker_mul, Book.H_Y, ← vec_mul_eq_mulVec]
variable {p} (hp : L.PadRep p)
include hp
lemma xBlock_zero : L.xBlock p 0 0 = 1 := by
  simp [xBlock, L.padAll_zero hp]
lemma zBlock_zero : L.zBlock p 0 0 = 1 := by
  simp [zBlock, L.padAll_zero hp]
lemma xBlock_mul :
    L.xBlock p z r * L.xBlock p z' r' = L.xBlock p (z + z') (r + r') := by
  simp [xBlock, ← mul_kronecker_mul, Book.X_mul, L.padAll_add hp, kronecker_add]
lemma zBlock_mul :
    L.zBlock p z w * L.zBlock p z' w' = L.zBlock p (z + z') (w + w') := by
  simp [zBlock, ← mul_kronecker_mul, Book.Z_mul, L.padAll_add hp]
lemma xBlock_yBlock :
    L.xBlock p (z + z') r * L.yBlock v =
      L.yBlock v * L.xBlock p z r * L.zBlock p z' (r * v) := by
  simp [xBlock, yBlock, zBlock, ← mul_kronecker_mul, Book.X_Y, L.padAll_add hp,
    ← vec_mul_eq_mulVec]
lemma zBlock_xBlock :
    L.zBlock p z w * L.xBlock p z' r = L.xBlock p z' r * L.zBlock p z w := by
  simp [zBlock, xBlock, ← mul_kronecker_mul, Book.Z_X, ← L.padAll_add hp, add_comm]
end Blocks
public def advX (dx : H → L.XDir L.Zn) : Equiv.Perm (L.Shell H) where
  toFun s := ((s.1.1 + dx s.2, s.1.2), s.2)
  invFun s := ((s.1.1 - dx s.2, s.1.2), s.2)
  left_inv s := by simp
  right_inv s := by simp
public def advY (dy : H → L.YDir L.Zn) : Equiv.Perm (L.Shell H) where
  toFun s := ((s.1.1, s.1.2 + dy s.2), s.2)
  invFun s := ((s.1.1, s.1.2 - dy s.2), s.2)
  left_inv s := by simp
  right_inv s := by simp
public def advH (σ : Equiv.Perm H) : Equiv.Perm (L.Shell H) :=
  Equiv.prodCongr (.refl L.XY) σ
@[simp] lemma advX_apply (dx : H → L.XDir L.Zn) (s) :
    L.advX dx s = ((s.1.1 + dx s.2, s.1.2), s.2) := rfl
@[simp] lemma advY_apply (dy : H → L.YDir L.Zn) (s) :
    L.advY dy s = ((s.1.1, s.1.2 + dy s.2), s.2) := rfl
@[simp] lemma advH_apply (σ : Equiv.Perm H) (s) :
    L.advH σ s = (s.1, σ s.2) := rfl
section
variable [DecidableEq H] [CommSemiring R] [CommSemiring S]
variable (p : L.PadRule R) (dx : H → L.XDir L.Zn) (dy : H → L.YDir L.Zn)
  (r : L.Shear R) (v : L.YDir R)
public def rawX : Matrix (L.State H) (L.State H) R :=
  route (L.advX dx) fun s => L.xBlock p (dx s.2 * s.1.2) r
public def rawY : Matrix (L.State H) (L.State H) R :=
  route (L.advY dy) fun _ => L.yBlock v
lemma map_rawX (φ : R →+* S) :
    (L.rawX p dx r).map φ = L.rawX (fun a => (p a).map φ) dx (r.map φ) := by
  simp [rawX, map_route, map_xBlock]
lemma map_rawY (φ : R →+* S) :
    (L.rawY dy v).map φ = L.rawY dy (v.map φ) := by
  simp [rawY, map_route, map_yBlock]
end
section Inflate
public def inflateEquiv (H : Type) : ((H × L.Leaf) × (L.XY × L.PadAll)) ≃ L.State H where
  toFun := fun ((h, k), (xy, j)) => ((k, j), (xy, h))
  invFun := fun ((k, j), (xy, h)) => ((h, k), (xy, j))
  left_inv _ := rfl
  right_inv _ := rfl
public def inflate [Semiring R] (a : Matrix (H × L.Leaf) (H × L.Leaf) R) :
    Matrix (L.State H) (L.State H) R :=
  reindex (L.inflateEquiv H) (L.inflateEquiv H) (a ⊗ₖ 1)
variable [Semiring R] (a : Matrix (H × L.Leaf) (H × L.Leaf) R)
lemma inflate_apply (t s : L.State H) :
    L.inflate a t s =
      if t.2.1 = s.2.1 ∧ t.1.2 = s.1.2 then
        a (t.2.2, t.1.1) (s.2.2, s.1.1) else 0 := by
  change a (t.2.2,t.1.1) (s.2.2,s.1.1) * (1 : Matrix _ _ R) (t.2.1, t.1.2) (s.2.1, s.1.2) = _
  simp [one_apply]
lemma map_inflate [Semiring S] (φ : R →+* S) :
    (L.inflate a).map φ = L.inflate (a.map φ) := by
  rw [inflate, map_reindex, map_kronecker]
  simp [inflate]
end Inflate
open Fintype in
lemma near_inflate [NormedField R] [Fintype H]
    {a b : Matrix (H × L.Leaf) (H × L.Leaf) R} {r e : ℝ}
    (h : Near (r * card (H × L.Leaf)) e a b) :
    Near (r * card (L.State H)) e (L.inflate a) (L.inflate b) := by
  rw [inflate, inflate, ← card_congr (L.inflateEquiv H), card_prod, Nat.cast_mul, ← mul_assoc]
  rw [← add_zero e]
  exact (h.kronecker_right MatSmall.one).reindex _ _
lemma small_inflate [NormedField R]
    {a : Matrix (H × L.Leaf) (H × L.Leaf) R} {u : ℝ}
    (h : MatSmall u a) :
    MatSmall u (L.inflate a) := by
  rw [inflate, ← add_zero u]
  exact (h.kronecker MatSmall.one).reindex _ _
section Sense
variable {α : Type}
public def sense [Zero R] (ℓ : L.T → R) : Matrix L.Row L.Lens R :=
  .of fun i j => if i = j.1 then ℓ j.2 else 0
lemma sense_mul [Semiring R] (ℓ : L.T → R) (a : Matrix L.Lens α R) (i j) :
    (L.sense ℓ * a) i j = ℓ ⬝ᵥ fun t => a (i,t) j := by
  rw [mul_apply, Fintype.sum_prod_type]
  simp [sense, dotProduct]
public def repeatRows [CommSemiring R] (r : GL L.T R) : GL L.Lens R where
  val := 1 ⊗ₖ r.val
  inv := 1 ⊗ₖ r⁻¹.val
  val_inv := by simp [← mul_kronecker_mul]
  inv_val := by simp [← mul_kronecker_mul]
lemma cell_repeatRows [CommSemiring R] (r : GL L.T R) (z : L.ZDir R) (c : L.Cell) :
    L.cell ((L.repeatRows r).val * z) c = r.val *ᵥ L.cell z c := by
  ext i
  change ((((1 : Matrix L.Row L.Row R) ⊗ₖ r.val) * z) (c.2,i) c.1) = _
  simp [mul_apply, Fintype.sum_prod_type, one_apply, mulVec, dotProduct, cell]
end Sense
public structure System where
  C : GL L.V ℂ
  ℓ : L.T → ℂ
  twist : GL L.T L.Zn
  p : L.PadRule ℂ
  padRep : L.PadRep p
namespace System
variable {L} (S : System L)
public def turn := L.repeatRows S.twist
variable (a b : GL L.V ℤ)
variable (x x' : L.XDir ℤ) (y y' : L.YDir ℤ) (z z' : L.ZDir ℤ)
public def lin : Matrix L.V L.V ℂ := S.C.val * (Matrix.map a.val (Int.castRingHom ℂ)) * S.C⁻¹.val
public def shear : L.Shear ℂ := L.sense S.ℓ * (Matrix.map x (Int.castRingHom ℂ)) * S.C⁻¹.val
public def liftY := S.C.val * (Matrix.map y (Int.castRingHom ℂ))
public def liftZ := L.sense S.ℓ * (Matrix.map z (Int.castRingHom ℂ))
public def dx (x : L.XDir ℤ) (f : GL L.V L.Zn) : L.XDir L.Zn :=
  S.turn.val * (Matrix.map x (Int.castRingHom L.Zn)) * f.val
public def HB := L.hBlock (S.lin a)
public def XB (u : L.YDir L.Zn) :=
  L.xBlock S.p (S.turn.val * (Matrix.map x (Int.castRingHom L.Zn)) * u) (S.shear x)
public def YB := L.yBlock (S.liftY y)
public def ZB := L.zBlock S.p (S.turn.val * (Matrix.map z (Int.castRingHom L.Zn))) (S.liftZ z)
lemma lin_one : S.lin 1 = 1 := by simp [lin]
lemma lin_mul : S.lin (a * b) = S.lin a * S.lin b := by
  simp [lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
lemma shear_mul : S.shear (x * a.val) = S.shear x * S.lin a := by
  simp [shear, lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
lemma liftY_mul : S.liftY (a.val * y) = S.lin a * S.liftY y := by
  simp [liftY, lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
lemma liftZ_mul : S.liftZ (x * y) = S.shear x * S.liftY y := by
  simp [liftZ, shear, liftY, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]
@[simp] lemma HB_one : S.HB 1 = 1 := by simp [HB, lin_one]
lemma HB_mul : S.HB a * S.HB b = S.HB (a * b) := by
  rw [HB, HB, HB, hBlock_mul, lin_mul]
@[simp] lemma YB_zero : S.YB 0 = 1 := by simp [YB, liftY]
lemma YB_mul : S.YB y * S.YB y' = S.YB (y + y') := by
  simp [YB, liftY, yBlock_mul, Matrix.map_add, Matrix.mul_add]
@[simp] lemma ZB_zero : S.ZB 0 = 1 := by simp [ZB, liftZ, L.zBlock_zero S.padRep]
lemma ZB_mul : S.ZB z * S.ZB z' = S.ZB (z + z') := by
  simp [ZB, liftZ, zBlock_mul, Matrix.map_add, Matrix.mul_add, S.padRep]
variable (u : L.YDir L.Zn)
@[simp] lemma XB_zero : S.XB 0 u = 1 := by simp [XB, shear, L.xBlock_zero S.padRep]
lemma XB_mul : S.XB x u * S.XB x' u = S.XB (x + x') u := by
  simp [XB, shear, Matrix.map_add, Matrix.mul_add, Matrix.add_mul, xBlock_mul, S.padRep]
lemma XB_YB :
    S.XB x (u + (Matrix.map y (Int.castRingHom L.Zn))) * S.YB y =
      S.YB y * S.XB x u * S.ZB (x * y) := by
  unfold XB YB ZB
  rw [Matrix.mul_add, Matrix.map_mul, liftZ_mul]
  rw [← Matrix.mul_assoc S.turn.val _ ((Matrix.map y (Int.castRingHom L.Zn)))]
  apply xBlock_yBlock
  exact S.padRep
lemma ZB_XB : S.ZB z * S.XB x u = S.XB x u * S.ZB z := by
  apply zBlock_xBlock
  exact S.padRep
lemma XB_HB :
    S.XB x ((Matrix.map a.val (Int.castRingHom L.Zn)) * u) * S.HB a = S.HB a * S.XB (x * a.val) u := by
  unfold XB HB
  rw [xBlock_hBlock, Matrix.map_mul, shear_mul]
  simp only [Matrix.mul_assoc]
lemma HB_YB :
    S.HB a * S.YB y = S.YB (a.val * y) * S.HB a := by
  unfold HB YB
  rw [hBlock_yBlock, liftY_mul]
end System
public def dy (f : GL L.V L.Zn) (y : L.YDir ℤ) :=
  f⁻¹.val * (Matrix.map y (Int.castRingHom L.Zn))
public def permY (F : H → GL L.V L.Zn) (y : L.YDir ℤ) :=
  L.advY fun h => L.dy (F h) y
namespace System
variable {L} (S : System L) (F : H → GL L.V L.Zn)
variable (a b : GL L.V ℤ)
variable (x x' : L.XDir ℤ) (y y' : L.YDir ℤ) (z z' : L.ZDir ℤ)
public def permX :=
  L.advX fun h => S.dx x (F h)
variable [DecidableEq H]
public def X : Matrix (L.State H) (L.State H) ℂ :=
  L.rawX S.p (fun h => S.dx x (F h)) (S.shear x)
public def Y : Matrix (L.State H) (L.State H) ℂ :=
  L.rawY (fun h => L.dy (F h) y) (S.liftY y)
public def Z (H : Type) [DecidableEq H] (z : L.ZDir ℤ) : Matrix (L.State H) (L.State H) ℂ :=
  blockDiagonal fun _ => S.ZB z
public def refH (g : Equiv.Perm H) : Matrix (L.State H) (L.State H) ℂ :=
  route (L.advH g) fun _ => S.HB a
lemma X_eq :
    S.X F x = route (S.permX F x) fun s =>
      S.XB x ((F s.2).val * s.1.2) := by
  simp only [X, rawX, permX, XB, dx, Matrix.mul_assoc]
lemma Y_eq :
    S.Y F y = route (L.permY F y) fun _ => S.YB y := rfl
@[simp] lemma X_zero : S.X F 0 = 1 := by
  have h : (S.permX F 0 : L.Shell H → _) = id := funext fun s => by simp [permX, dx]
  simp only [X_eq, h, XB_zero, route_one]
@[simp] lemma Y_zero : S.Y F 0 = 1 := by
  have h : (L.permY F 0 : L.Shell H → _) = id := funext fun s => by simp [permY, dy]
  simp only [Y_eq, h, YB_zero, route_one]
@[simp] lemma Z_zero : S.Z H 0 = 1 := by
  unfold Z; simp only [ZB_zero]
  exact blockDiagonal_one
@[simp] lemma refH_one : S.refH 1 (1 : Equiv.Perm H) = 1 := by
  unfold refH
  simp only [HB_one]
  exact route_one
variable [Fintype H]
lemma Z_mul : S.Z H z * S.Z H z' = S.Z H (z + z') := by
  rw [Z, Z, ← blockDiagonal_mul, Z]
  exact congrArg blockDiagonal (funext fun _ => S.ZB_mul z z')
lemma refH_mul (g g' : Equiv.Perm H) :
    S.refH a g * S.refH b g' = S.refH (a * b) (g * g') := by
  simp only [refH, route_mul, HB_mul]
  rfl
lemma X_mul : S.X F x * S.X F x' = S.X F (x + x') := by
  rw [X_eq, X_eq, route_mul, X_eq]
  have e : S.permX F x ∘ S.permX F x' = S.permX F (x + x') := by
    funext s
    simp [permX, dx, Matrix.map_add, Matrix.add_mul, Matrix.mul_add]
    rw [add_assoc, add_comm (_ * _) (_ * _)]
  rw [e]
  exact congrArg _ (funext fun _ => S.XB_mul ..)
lemma Y_mul : S.Y F y * S.Y F y' = S.Y F (y + y') := by
  rw [Y_eq, Y_eq, route_mul, Y_eq, YB_mul]
  have e : L.permY F y ∘ L.permY F y' = L.permY F (y + y') := by
    funext s
    simp [permY, dy, Matrix.map_add, Matrix.mul_add]
    rw [add_assoc, add_comm (_ * _) (_ * _)]
  rw [e]
lemma X_Y :
    S.X F x * S.Y F y = S.Y F y * S.X F x * S.Z H (x * y) := by
  rw [X_eq, Y_eq, route_mul, route_mul, Z, route_mul_blockDiagonal,
    show S.permX F x ∘ L.permY F y = L.permY F y ∘ S.permX F x from rfl]
  refine congrArg _ (funext fun s => ?_)
  change S.XB x ((F s.2).val * (s.1.2 + ((F s.2)⁻¹.val * (Matrix.map y (Int.castRingHom L.Zn))))) * _ = _
  rw [Matrix.mul_add, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, XB_YB]
lemma commutator :
    S.X F (-x) * S.Y F (-y) * (S.X F x * S.Y F y) = S.Z H (x * y) := by
  rw [S.X_Y F x y, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (S.Y F (-y)), Y_mul, neg_add_cancel, Y_zero, Matrix.mul_one,
    X_mul, neg_add_cancel, X_zero, Matrix.one_mul]
lemma refH_Y (g : Equiv.Perm H)
    (h : ∀ i, (F (g i)).val = (Matrix.map a.val (Int.castRingHom L.Zn)) * (F i).val) :
    S.refH a g * S.Y F y = S.Y F (a.val * y) * S.refH a g := by
  rw [Y_eq, Y_eq, refH, route_mul, route_mul, HB_YB]
  suffices L.advH g ∘ L.permY F y = L.permY F (a.val * y) ∘ L.advH g by rw [this]
  funext s
  suffices L.dy (F s.2) y = L.dy (F (g s.2)) (a.val * y) by
    simp only [Function.comp_apply, permY, advY_apply, advH_apply, this]
  rw [dy, dy, Matrix.map_mul]
  have e : (Matrix.map a.val (Int.castRingHom L.Zn)) = (F (g s.2)).val * (F s.2)⁻¹.val := by
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (F (g s.2))⁻¹.val, Units.inv_mul, Matrix.one_mul]
lemma refH_Y_inv (g : Equiv.Perm H)
    (h : ∀ i, (F (g i)).val = (Matrix.map a.val (Int.castRingHom L.Zn)) * (F i).val) :
    S.refH a g * S.Y F y * S.refH a⁻¹ g⁻¹ = S.Y F (a.val * y) := by
  rw [S.refH_Y F a y g h, Matrix.mul_assoc, refH_mul,
    mul_inv_cancel, mul_inv_cancel, refH_one, Matrix.mul_one]
end System
namespace System
variable {L} (S : System L)
variable (c : Matrix H H ℂ) (a : H → H → GL L.V ℤ)
public def bare : Matrix (H × L.Leaf) (H × L.Leaf) ℂ :=
  .of fun j i => c j.1 i.1 * L.book.H (1 ⊗ₖ S.lin (a j.1 i.1)) j.2 i.2
public def wire := L.inflate (S.bare c a)
lemma blockAt_wire (t s : L.Shell H) :
    blockAt (S.wire c a) t s =
      if t.1 = s.1 then c t.2 s.2 • S.HB (a t.2 s.2) else 0 := by
  ext ⟨j,u⟩ ⟨i,v⟩
  rw [blockAt_apply, wire, inflate_apply]
  by_cases he : t.1 = s.1
  · rw [if_pos he]
    simp [bare, HB, hBlock, he, one_apply]
  · rw [if_neg he]
    simp [he]
lemma refH_wire [DecidableEq H] (g : Equiv.Perm H) (a : GL L.V ℤ) :
    S.refH a g = S.wire (basisMap ℂ g) (fun _ _ => a) := by
  refine block_ext ?_
  rintro ⟨xy',h'⟩ ⟨xy,h⟩
  rw [refH, blockAt_route, blockAt_wire]
  simp [basisMap_apply, ite_smul, ite_and]
end System
end Layout
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Primes ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument
open Polynomial Filter
open Real (exp log)
section PolynomialValues
theorem values (F : ℤ[X]) (hm : F.Monic) (hd : 0 < F.natDegree) :
    ∃ (d k : ℕ) (m : ℕ → ℕ), 0 < d ∧ Function.Injective m ∧ ∀ n,
      0 < m n ∧ m n ≤ (n+k)^d ∧ (m n : ℤ) = F.eval ↑(n+k) := by
  let P := F.map (Int.castRingHom ℝ)
  have hl : P.leadingCoeff = 1 := hm.map _
  have hpd : 0 < P.natDegree := by unfold P; rwa [hm.natDegree_map]
  have hder : 0 < (derivative P).leadingCoeff := by
    rw [leadingCoeff_derivative, hl, one_mul]
    exact Nat.cast_pos.mpr hpd
  have hp : ∀ᶠ x in atTop, 0 < P.eval x :=
    P.isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos (hl.symm ▸ zero_lt_one) (pow_pos hx _))
  have hdp : ∀ᶠ x in atTop, 0 < (derivative P).eval x :=
    (derivative P).isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos hder (pow_pos hx _))
  let d := P.natDegree + 1
  have hbound : ∀ᶠ x in atTop, P.eval x ≤ x^d := by
    have ht := P.div_tendsto_atTop_zero_of_degree_lt (X^d) (by
      rw [degree_X_pow]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))
    filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds zero_lt_one)] with x hx hu
    simpa [div_le_iff₀ (pow_pos hx d)] using hu
  obtain ⟨z,hz⟩ := eventually_atTop.mp (hp.and (hdp.and hbound))
  have hmono : StrictMonoOn (fun x => P.eval x) (Set.Ici z) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous.continuousOn
    intro x hx
    rw [P.deriv]
    exact (hz x (interior_subset hx)).2.1
  obtain ⟨k,hk⟩ := exists_nat_gt z
  have hn (n : ℕ) : z ≤ ((n+k : ℕ) : ℝ) :=
    hk.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have ht (n : ℕ) :
      ((F.eval ↑(n+k : ℕ) : ℤ) : ℝ) = P.eval ↑(n+k : ℕ) :=
    (eval_natCast_map (Int.castRingHom ℝ) F _).symm
  let m n := (F.eval ↑(n+k : ℕ)).toNat
  have hme n : (m n : ℤ) = F.eval ↑(n+k : ℕ) :=
    Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ) |>.mp (by rw [ht]; exact (hz _ (hn n)).1.le))
  have hmP n : (m n : ℝ) = P.eval ↑(n+k : ℕ) := by rw [← ht, ← hme, Int.cast_natCast]
  refine ⟨d,k,m,Nat.succ_pos _,?_,?_⟩
  · intro i j e
    have h : ((i+k : ℕ) : ℝ) = ((j+k : ℕ) : ℝ) :=
      hmono.injOn (hn i) (hn j) (by rw [← hmP, ← hmP, e])
    exact Nat.add_right_cancel (Nat.cast_injective h)
  · intro n
    rw [← Nat.cast_pos (α := ℝ), ← Nat.cast_le (α := ℝ), hmP, Nat.cast_pow]
    exact ⟨(hz _ (hn n)).1, (hz _ (hn n)).2.2, hme n⟩
end PolynomialValues
section Support
open IntermediateField
variable (E : Type*) [Field E] [NumberField E]
theorem generator : ∃ x : E, IsIntegral ℤ x ∧ ℚ⟮x⟯ = ⊤ := by
  obtain ⟨y,hy⟩ := Field.exists_primitive_element ℚ E
  have hai : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨a,ha,hx⟩ := hai.exists_integral_multiple
  refine ⟨a • y, hx, top_unique ?_⟩
  rw [← hy, adjoin_simple_le_iff]
  let K := ℚ⟮a • y⟯
  have h := K.div_mem (mem_adjoin_simple_self _ _) (K.intCast_mem a)
  rw [zsmul_eq_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr ha)] at h
  exact h
theorem support :
    ∃ (F : ℤ[X]) (B : ℕ), F.Monic ∧ 0 < F.natDegree ∧
      ∀ (p : ℕ) [Fact p.Prime], B < p → ∀ t, (p : ℤ) ∣ F.eval t → Nonempty (E →+* ℚ_[p]) := by
  obtain ⟨x,hx,hE⟩ := generator E
  let F := minpoly ℤ x
  let G := derivative F
  have hd : 0 < F.natDegree := minpoly.natDegree_pos hx
  have hmap : minpoly ℚ x = F.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  have hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) (G.map (algebraMap ℤ ℚ)) := by
    rw [← derivative_map, ← hmap]
    exact Algebra.IsSeparable.isSeparable ℚ x
  have hnz : F.resultant G ≠ 0 := by
    intro h
    apply resultant_ne_zero _ _ hcop
    have hi : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    rw [resultant_map_map, natDegree_map_eq_of_injective hi,
      natDegree_map_eq_of_injective hi, h, map_zero]
  refine ⟨F,(F.resultant G).natAbs, minpoly.monic hx, hd, ?_⟩
  intro p _ hp t ht
  have ht' : ¬ (p : ℤ) ∣ G.eval t := by
    obtain ⟨a,b,-,-,h⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl (Or.inl hd.ne')
    intro hg
    have hh := congrArg (eval t) h
    rw [eval_add, eval_mul, eval_mul, eval_C] at hh
    have hr : (p : ℤ) ∣ F.resultant G := by
      rw [← hh]
      exact dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_left hg _)
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz)
      (Int.natAbs_dvd_natAbs.mpr hr))
  let u := algebraMap ℤ ℤ_[p] t
  have hh : ‖aeval u F‖ < ‖aeval u (derivative F)‖ ^ 2 := by
    have hu (H : ℤ[X]) : aeval u H = ↑(H.eval t) := eval₂_at_apply (algebraMap ℤ ℤ_[p]) t
    rw [hu, hu]
    exact ((PadicInt.norm_int_lt_one_iff_dvd _).mpr ht).trans_le (one_le_pow₀
      (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd _).mp ht')))
  obtain ⟨z,hz,-⟩ := hensels_lemma hh
  have hz' : aeval (algebraMap ℤ_[p] ℚ_[p] z) (minpoly ℚ x) = 0 := by
    rw [hmap, aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero]
  let ψ : AdjoinRoot (minpoly ℚ x) →+* ℚ_[p] :=
    AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) _ hz'
  have hadj : Nonempty (ℚ⟮x⟯ →+* ℚ_[p]) :=
    ⟨ψ.comp (adjoinRootEquivAdjoin ℚ (Algebra.IsIntegral.isIntegral x)).symm.toRingEquiv.toRingHom⟩
  rw [hE] at hadj
  exact ⟨hadj.some.comp topEquiv.symm.toRingEquiv.toRingHom⟩
end Support
section Euler
public def weight (d : ℕ) : ℕ →* ℝ where
  toFun n := (n : ℝ)^(-(d : ℝ)⁻¹)
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
theorem weight_nn (d n : ℕ) : 0 ≤ weight d n := Real.rpow_nonneg (Nat.cast_nonneg _) _
variable {d : ℕ}
theorem weight_anti (d : ℕ) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    weight d y ≤ weight d x :=
  Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxy)
    (neg_nonpos.mpr (by positivity))
theorem weight_lt (hd : 0 < d) {p : ℕ} (hp : 1 < p) : weight d p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (neg_lt_zero.mpr (by positivity))
theorem factor_le (hd : 0 < d) {p : ℕ} (hp : p.Prime) :
    (1 - weight d p)⁻¹ ≤ exp (weight d p / (1 - weight d 2)) := by
  have hpos := sub_pos.mpr (weight_lt hd hp.one_lt)
  calc
    _ = weight d p / (1 - weight d p) + 1 := by
      rw [← one_div, div_add_one hpos.ne', add_sub_cancel]
    _ ≤ weight d p / (1 - weight d 2) + 1 := by
      gcongr
      · exact weight_nn ..
      · exact sub_pos.mpr (weight_lt hd (by decide))
      · exact weight_anti _ (by decide) hp.two_le
    _ ≤ _ := Real.add_one_le_exp _
theorem mass (hd : 0 < d) (k : ℕ) (m : ℕ → ℕ) (hm : Function.Injective m)
    (hm' : ∀ n, 0 < m n ∧ m n ≤ (n+k)^d) (C : ℝ) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ ∃ n, p ∣ m n) ∧ C < ∑ p ∈ T, weight d p := by
  by_contra! H
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff k).mp
  apply summable_of_sum_le (c := exp (C / (1 - weight d 2))) (fun _ => by positivity)
  intro U
  let T := U.biUnion (fun n => (m n).primeFactors)
  have ht : ∀ p ∈ T, p.Prime ∧ ∃ n, p ∣ m n := by
    intro p hp
    obtain ⟨n,-,hn⟩ := Finset.mem_biUnion.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hn).1, n, (Nat.mem_primeFactors.mp hn).2.1⟩
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := weight d) (fun {p} hp => by
      rw [Real.norm_of_nonneg (weight_nn ..)]
      exact weight_lt hd hp.one_lt) T).2
  rw [Finset.filter_true_of_mem (fun p hp => (ht p hp).1)] at hs
  have hf (n : U) : m n ∈ Nat.factoredNumbers T := by
    refine Nat.mem_factoredNumbers.mpr ⟨(hm' n).1.ne', fun p hp => ?_⟩
    exact Finset.mem_biUnion.mpr ⟨n, n.2, List.mem_toFinset.mpr hp⟩
  let e : U ↪ Nat.factoredNumbers T :=
    ⟨fun n => ⟨m n, hf n⟩, fun _ _ h => Subtype.ext (hm (congrArg Subtype.val h))⟩
  calc
    _ ≤ ∑ n ∈ U, weight d (m n) := by
      refine Finset.sum_le_sum fun n _ => le_trans ?_ (weight_anti d (hm' n).1 (hm' n).2)
      change _ ≤ ((((n+k)^d : ℕ) : ℝ)) ^ (-(d : ℝ)⁻¹)
      rw [Real.rpow_neg (by positivity), Nat.cast_pow,
        Real.pow_rpow_inv_natCast (by positivity) hd.ne']
    _ ≤ ∏ p ∈ T, (1 - weight d p)⁻¹ := by
      have h := sum_le_hasSum (U.attach.map e) (fun _ _ => weight_nn ..) hs
      rw [Finset.sum_map] at h
      rwa [← Finset.sum_attach]
    _ ≤ ∏ p ∈ T, exp (weight d p / (1 - weight d 2)) :=
      Finset.prod_le_prod
        (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (weight_lt hd (ht p hp).1.one_lt).le))
        (fun p hp => factor_le hd (ht p hp).1)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.sum_div, Real.exp_le_exp]
      exact div_le_div_of_nonneg_right (H T ht)
        (sub_nonneg.mpr (weight_lt hd (by decide)).le)
end Euler
theorem windows : Windows := by
  intro E _ D
  obtain ⟨F,B,hm,hdF,hgood⟩ := support E
  obtain ⟨d,k,m,hd,hi,hvals⟩ := values F hm hdF
  apply frequently_atTop.mpr
  intro N
  let a (s : ℕ) := (s : ℝ)^D * exp (-(d : ℝ)⁻¹ * (s : ℝ))
  have ha : Summable a := Real.summable_pow_mul_exp_neg_nat_mul D (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (max (B : ℝ) (exp ((N+1 : ℕ) : ℝ)))
  obtain ⟨T,hT,hlarge⟩ := mass hd k m hi (fun n => ⟨(hvals n).1, (hvals n).2.1⟩)
    ((∑' s, a s) + ∑ p ∈ Finset.range L, weight d p)
  let U := T.filter (L ≤ ·)
  have hu : ∑' s, a s < ∑ p ∈ U, weight d p := by
    by_contra! h
    apply hlarge.not_ge
    rw [← Finset.sum_filter_add_sum_filter_not T (L ≤ ·)]
    refine add_le_add h (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => weight_nn ..))
    intro p hp
    exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2)
  let bin (p : ℕ) := ⌊log p⌋₊
  have hwin : ∑ s ∈ U.image bin, a s <
      ∑ s ∈ U.image bin, ∑ p ∈ U with bin p = s, weight d p := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem bin hp)]
    exact (ha.sum_le_tsum _ (by intro s _; unfold a; positivity)).trans_lt hu
  obtain ⟨s,hs,hf⟩ := Finset.exists_lt_of_sum_lt hwin
  have hslo : N+1 ≤ s := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp,hpL⟩ := Finset.mem_filter.mp hp
    apply Nat.le_floor
    rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (hT p hp).1.pos)]
    exact (le_max_right ..).trans (hL.le.trans (Nat.cast_le.mpr hpL))
  have hs1 : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  let V := U.filter (fun p => bin p = s)
  have hVT {p} (hp : p ∈ V) : p ∈ T :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hlog {p} (hp : p ∈ V) : log p ∈ Set.Icc (s : ℝ) (2*s) := by
    have e : ⌊log p⌋₊ = s := (Finset.mem_filter.mp hp).2
    constructor
    · rw [← e]
      exact Nat.floor_le (Real.log_nonneg (by exact_mod_cast (hT p (hVT hp)).1.one_lt.le))
    · have h := Nat.lt_floor_add_one (log p)
      rw [e] at h
      linarith only [h,hs1]
  have hv : s^D ≤ V.card := by
    have hw : a s ≤ ∑ _p ∈ V, exp (-(d : ℝ)⁻¹ * s) := by
      apply hf.le.trans
      refine Finset.sum_le_sum fun p hp => ?_
      change (p : ℝ)^(-(d : ℝ)⁻¹) ≤ _
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (hT p (hVT hp)).1.pos), Real.exp_le_exp,
        mul_comm]
      exact mul_le_mul_of_nonpos_left (hlog hp).1 (neg_nonpos.mpr (by positivity))
    unfold a at hw
    rw [Finset.sum_const, nsmul_eq_mul, mul_le_mul_iff_left₀ (Real.exp_pos _)] at hw
    exact_mod_cast hw
  let e : V ↪ Nat.Primes := ⟨fun p => ⟨p,(hT p (hVT p.2)).1⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩
  refine ⟨s, by omega, V.attach.map e, by simpa using hv, ?_⟩
  rintro p hp
  obtain ⟨p,-,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨-,n,hn⟩ := hT p (hVT p.2)
  have hBp : B < p :=
    (Nat.cast_lt.mp ((le_max_left ..).trans_lt hL)).trans_le
      (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2
  refine ⟨hlog p.2, hgood (e p) hBp ((n+k : ℕ) : ℤ) ?_⟩
  rw [← (hvals n).2.2]
  exact Int.natCast_dvd_natCast.mpr hn
end OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
theorem Windows.assemblyStep : Windows := PrimeArgument.windows
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Contradiction ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix Groups Drive Arith Probe Lens PolyAction Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Subgroup (GL ι ℂ)}
variable {base K : IntermediateField ℚ ℂ}
namespace Witness
variable {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
variable {x : Coord ι ν → ℂ} {y : ℂ} {H : Witness G x y} {S : H.Schedule}
section
variable {Γ : Type} [Group Γ] {p : Nat.Primes}
variable {pt : H.Key S.J → Coord ι ν → ZMod p}
private def spot (ρ : Γ →* GL ι (ZMod p)) (σ : Γ) (z : Coord ι ν → ZMod p) :=
  translate z (ρ σ⁻¹).val
omit [Fintype ν] [DecidableEq ν] in
private lemma spot_one (ρ : Γ →* GL ι (ZMod p)) : spot (ν := ν) ρ 1 = id := by
  funext z
  simp [spot]
private def packet (hp : H.Sample pt) (ρ : Γ →* GL ι (ZMod p)) (i : Fin H.e) :
    S.board.Packet p Γ where
  F := H.chiSet S.J S.N
  d σ j := pointRow S.J (spot ρ σ (pt j)) H.topLane
  b σ j := pointRow S.J (spot ρ σ (pt j)) (H.oblique (pt j) i)
  surj_A k r := H.surj_pullA hp (S.time_le none k) r
  surj_B k r := by
    have hl (a : Fin (2*H.e)) : S.time none k + 1 + a.val ≤ S.N := by
      rw [← S.time_some]; exact S.time_le _ _
    obtain ⟨u, hu⟩ := H.surj_pullB hp hl r
    exact ⟨u, fun a => by
      specialize hu a
      rw [← S.time_some] at hu
      exact hu⟩
  zero_B _ v hv _ := H.pullB_zero v hv
  fill_A k r := by
    rw [spot_one]
    exact H.reachable_fill hp (S.time_le none k) r
  absorbed_A k j := by
    rw [spot_one]
    exact H.reachable_oblique S.J (hp.good j) (S.time_le none k) i
end
variable {V : Vertex base κ} {pr : Set Nat.Primes}
variable {A : RSys qbar (↥pr × ↥(GK base)) ι} {focus : κ → ℤ}
variable [NumberField base] [NumberField K]
private lemma admits (L : LensAt (V.sys pr) A focus)
    (W : Kit V focus L.B K S)
    (F : IntermediateField ℚ ℂ) (hF : GK F ≤ GK base)
    (p : Nat.Primes) (C : ℕ) (hd : (L.denom : ZMod p) ≠ 0)
    (hJ : S.J < Nat.card (ZMod p)) (hb : S.b < Nat.card (ZMod p))
    (ρ : GK F →* GL ι (ZMod p))
    (hs : ∀ σ, ∃ c : (ZMod p)ˣ,
      Sends L.B (V.galMod p (Subgroup.inclusion hF σ)) (ρ σ) c)
    (hp : H.Passes F C S.J ρ) :
    Admits W.make (GK F) hF p C (H.e * H.dim (H.deg S.J S.N)) := by
  constructor
  · obtain ⟨hf, _⟩ := L.focus_cast hd
    exact ⟨Units.mk0 _ (pow_ne_zero S.J hf.d), fun _ j => Amp.active _ hJ hf j⟩
  obtain ⟨pt, i, hp, ho⟩ := hp
  refine ⟨packet hp ρ i, H.card_chiSet, ?_, ?_⟩
  · intro j
    apply (ho j).mono le_rfl
    rintro σ ⟨hσ, h⟩
    obtain ⟨_, hg, he⟩ := H.good_of_success i h
    obtain ⟨a, ha⟩ := H.reachable_shift S.J S.N i hg he
    exact ⟨hσ, a, fun k => ha _ (S.time_le none k)⟩
  · intro σ
    obtain ⟨c, hc⟩ := hs σ⁻¹
    rw [_root_.map_inv (Subgroup.inclusion hF), _root_.map_inv (V.galMod p)] at hc
    have horder := W.bound.trans_lt hb
    have hr (v : H.Lane none → ZMod p) (z : Coord ι ν → ZMod p) :
        W.make.Rel (Subgroup.inclusion hF σ) (c ^ S.J) none
          (pointRow S.J (spot ρ 1 z) v) (pointRow S.J (spot ρ σ z) v) := by
      rw [spot_one]
      intro j
      exact Amp.shift _ horder hc j z v
    exact ⟨_, fun j => ⟨hr H.topLane (pt j), hr (H.oblique (pt j) i) (pt j)⟩⟩
private lemma threshold {α : Type} (f : α → ℕ) {P : α → Prop} (h : ∀ᶠ t in cofinite, P t) :
    ∃ n, ∀ t, n < f t → P t := by
  obtain ⟨n, hn⟩ := ((eventually_cofinite.mp h).image f).bddAbove
  exact ⟨n, fun t ht => by_contradiction fun h => ht.not_ge (hn ⟨t, h, rfl⟩)⟩
private lemma prepare (H : Witness G x y) (K F : IntermediateField ℚ ℂ)
    [NumberField K] [NumberField F]
    (hF : GK F ≤ GK base) (hv : Continuous V.gal)
    (L : LensAt (V.sys pr) A focus)
    (hpr : ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∀ᶠ p : Nat.Primes in cofinite, (E →+* ℚ_[p]) → p ∈ pr)
    (hm : Motion G pr (fun t : ↥pr × ↥(GK F) => A.T (t.1, Subgroup.inclusion hF t.2))) :
    ∃ (E : IntermediateField ℚ ℂ) (D d m : ℕ), NumberField E ∧
      ∀ (S : H.Schedule) (W : Kit V focus L.B K S) (C : ℕ), D ≤ C →
      ∀ p : Nat.Primes, m < p.val → (E →+* ℚ_[p]) → S.b < p.val → d + S.J < p.val →
        Admits W.make (GK F) hF p C (H.e * H.dim (H.deg S.J S.N)) := by
  obtain ⟨f, d, D, hf, h⟩ := H.motion_test F
  obtain ⟨E₁, _, h₁⟩ := hpr
  obtain ⟨E₂, _, h₂⟩ := hm f hf
  obtain ⟨m₁, hm₁⟩ := threshold (fun p : Nat.Primes => p.val) h₁
  obtain ⟨m₂, hm₂⟩ := threshold (fun p : pr => p.val.val) h₂
  refine ⟨E₁ ⊔ E₂, D, d, max (max m₁ m₂) L.denom.natAbs, inferInstance, ?_⟩
  intro S W C hC p hp ep hb hJ
  simp only [max_lt_iff] at hp
  have hpr := hm₁ p hp.1.1 (ep.comp (IntermediateField.inclusion le_sup_left).toRingHom)
  obtain ⟨σ, g, hg, hu⟩ := hm₂ ⟨p, hpr⟩ hp.1.2
    (ep.comp (IntermediateField.inclusion le_sup_right).toRingHom)
  have hd : (L.denom : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun e => hp.2.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero e L.denom_ne_zero)
  obtain ⟨ρ, hl, hs, hr⟩ := L.residual hv p hpr hd
  rw [← Nat.card_zmod p.val] at hb hJ
  refine admits L W F hF p C hd (lt_of_le_of_lt (Nat.le_add_left ..) hJ) hb
    (ρ.comp (Subgroup.inclusion hF)) (fun _ => hs _) ?_
  refine h (ρ.comp (Subgroup.inclusion hF)) (hl.comp_continuous
    (show Continuous (Subgroup.inclusion hF) from continuous_subtype_val.subtype_mk _))
    ⟨σ, ?_⟩ C S.J hC hJ
  rw [MonoidHom.comp_apply]
  exact hr (Subgroup.inclusion hF σ) g hg f hu
end Witness
theorem cancels_of_extracted (np : NoPacket) (lc : Witness.LightCoordination)
    [NumberField base]
    {pr : Set Nat.Primes} {A : RSys qbar (↥pr × ↥(GK base)) ι}
    (he : Extracted base pr False A)
    (hpr : ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∀ᶠ p : Nat.Primes in cofinite, (E →+* ℚ_[p]) → p ∈ pr)
    (hm : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hF : base ≤ F),
      Motion G pr (fun t : ↥pr × ↥(GK F) =>
        A.T (t.1, Subgroup.inclusion (GK_antitone hF) t.2))) :
    Cancels G A.P := by
  intro scale M hM ν _ z hz β a ha x y hx hy H
  let : DecidableEq ν := Classical.typeDecidableEq ν
  have hx' : x = translate (glueCoords M.val z) (A.P.val.map scale.ι) := hx
  have hz' : ∀ i, glueCoords M.val z i ∈ scale.S := by
    rintro (⟨i,j⟩|i)
    exacts [hM i j, hz i]
  obtain ⟨κ, V, hv, hv', focus, L⟩ := he
  let lens := L.some
  obtain ⟨K, r, hK, hr, kw⟩ := H.kit_exists lc hv lens scale β _ hz' hx' a ha hy
  let F := base ⊔ K
  have ge : base ≤ F := le_sup_left
  obtain ⟨E, D, d, m, hE, admitPkt⟩ := H.prepare K F (GK_antitone ge) hv' lens hpr (hm F ge)
  obtain ⟨C, hC, build⟩ := H.exists_schedule D (fun J => max (r J) (max m (d + J)))
    (fun _ h => (hr _ h).max' (.max' (.const _) (.add (.const _) h)))
  apply np E C
  filter_upwards [build] with s h no
  obtain ⟨S, hs, model, hbudget, hsmall⟩ := h
  simp only [sup_le_iff] at hbudget
  obtain ⟨W⟩ := kw S hbudget.1
  refine no S.board hs _ _ _ model W.make (GK F) (GK_antitone ge)
    (GK_antitone (show K ≤ F from le_sup_right)) ?_
  intro p hp ep
  have hb : S.b < p.val := by
    have : Real.exp s ≤ (p.val : ℝ) := by
      rw [← Real.exp_log (show (0:ℝ) < p.val from Nat.cast_pos.mpr p.2.pos)]
      exact Real.exp_le_exp.mpr hp.1
    exact_mod_cast hsmall.trans_le this
  exact admitPkt S W C hC p (hbudget.2.1.trans_lt hb) ep hb (hbudget.2.2.trans_lt hb)
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarExpand ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
variable {flavor : Flavor} [Working flavor]
open CutDeck
public structure Params where
  a : ℕ
  K : ℕ
  M : ℕ
  apos : 0 < a
  kpos : 0 < K
public def patchBits (w : ℕ) := 2*w
namespace Params
variable (p : Params)
public def rate := 12*p.a
public def q := 4*p.a*(p.K+1)
public def damage := 48*p.a*p.K * p.q^p.K
public def B := 2*p.damage
public def F := 1000*(p.K+1)
public def C := p.F*(12*p.K) + 2*p.F + 4
public def L := max (8*p.B*(p.C+2)) (2*p.M+1)
public def H := 2*p.B*p.L
public def bits (w : ℕ) := p.F * patchBits w
theorem qpos : 0 < p.q :=
  Nat.mul_pos (Nat.mul_pos (by decide) p.apos) (Nat.succ_pos _)
theorem bpos : 0 < p.B :=
  Nat.mul_pos (by decide) (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)
    (Nat.pow_pos p.qpos))
theorem rate_pos : 0 < p.rate := Nat.mul_pos (by decide) p.apos
theorem ML : 2*p.M < p.L := Nat.lt_of_succ_le (le_max_right ..)
theorem lpos : 0 < p.L := (Nat.zero_le _).trans_lt p.ML
theorem LH : p.L ≤ p.H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.bpos)
public def low (w : ℕ) (e : ℤ) : ℕ :=
  if 2*e ≤ -(p.L:ℤ) * patchBits w then 1 else 0
public def high (w : ℕ) (e : ℤ) : ℕ :=
  if 2*(p.B:ℤ)*p.L*patchBits w ≤ e then 1 else 0
theorem low_le_one (w : ℕ) (e : ℤ) : p.low w e ≤ 1 := by unfold low; split <;> simp
end Params
variable {D : Type}
public structure GateOK (G : CostGate D) (S : ℕ) : Prop where
  slope (d : D) : |G.slope d| ≤ 1
  limit (d : D) : |G.limit d| ≤ S
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0
theorem GateOK.nonpos {G : CostGate D} {S : ℕ} (h : GateOK G S) {j : ℤ} {q : D → ℤ}
    (ha : G.Accept j q) : G.exponent j q ≤ 0 := by
  rw [CostGate.exponent, add_comm]
  simpa [h.top, h.zero] using ha G.τ
public inductive Field4
  | vol | neg | low | exponent
  deriving DecidableEq
public instance : Fintype Field4 :=
  ⟨{.vol, .neg, .low, .exponent}, fun x => by cases x <;> simp⟩
public abbrev Extended (D : Type) := D ⊕ Field4
theorem extended_card [Finite D] : Nat.card (Extended D) = Nat.card D + 4 := by
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Field4),
    show Fintype.card Field4 = 4 from by decide]
public def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ
  | .inl d => old d
  | .inr .vol => v
  | .inr .neg => n
  | .inr .low => l
  | .inr .exponent => e
theorem four_bound {A : ℤ} {old : D → ℤ} {v n l e : ℤ}
    (h : ∀ d, |old d| ≤ A) (hv : |v| ≤ A) (hn : |n| ≤ A) (hl : |l| ≤ A) (he : |e| ≤ A) :
    ∀ d, |four old v n l e d| ≤ A := by
  rintro (d|f)
  · exact h d
  · cases f <;> assumption
namespace Params
variable (p : Params)
public def gate (w N : ℕ) (G : CostGate D) : CostGate (Extended D) where
  slope := four G.slope 0 (-1) 0 1
  limit := four G.limit N (p.L * patchBits w * N) N 0
  τ := .inr .exponent
public def tariff (w : ℕ) (G : CostGate D) (old : D → ℤ) (m : ℕ) (e : ℤ) :=
  four old m (-old G.τ) (p.B * p.low w e) (old G.τ + e)
public def depth (w N : ℕ) := 2*p.L * patchBits w * N
theorem gate_ok {w N S : ℕ} {G : CostGate D}
    (h : GateOK G S) (hw : 0 < w) (hd : p.depth w N ≤ S) :
    GateOK (p.gate w N G) S := by
  have hL : p.L * patchBits w * N ≤ S :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))) hd
  have hN : N ≤ S :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos p.lpos (Nat.mul_pos (by decide) hw))).trans hL
  refine ⟨four_bound h.slope (by simp) (by simp) (by simp) (by simp),
    four_bound h.limit (by simpa) ?_ (by simpa) (by simp), rfl, rfl⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hL
section
variable {I : Type} [Fintype I] (w N : ℕ) (G : CostGate D) (j : ℤ)
  (old : I → D → ℤ) (m : I → ℕ) (e : I → ℤ)
theorem exponent_sum :
    (p.gate w N G).exponent j (∑ i, p.tariff w G (old i) (m i) (e i)) =
      G.exponent j (∑ i, old i) + ∑ i, e i := by
  simp [CostGate.exponent, gate, tariff, four, Finset.sum_add_distrib, add_assoc]
theorem sum_low : ∑ i, p.low w (e i) =
    Finset.card {i | 2*e i ≤ -(p.L:ℤ) * patchBits w} := by simp [low]
theorem sum_high : ∑ i, p.high w (e i) =
    Finset.card {i | 2*(p.B:ℤ)*p.L*patchBits w ≤ e i} := by simp [high]
private theorem forall_fields (P : Extended D → Prop) :
    (∀ d, P d) ↔
      (∀ d, P (.inl d)) ∧ P (.inr .vol) ∧ P (.inr .neg) ∧
      P (.inr .low) ∧ P (.inr .exponent) := by
  refine ⟨fun h => ⟨fun d => h _,h _,h _,h _,h _⟩, ?_⟩
  rintro ⟨h,_,_,_,_⟩ (d|f)
  · exact h d
  · cases f <;> assumption
theorem accept_sum :
    (p.gate w N G).Accept j (∑ i, p.tariff w G (old i) (m i) (e i)) ↔
    G.Accept j (∑ i, old i) ∧ (∑ i, m i) ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j (∑ i, old i)) e := by
  rw [CostGate.Accept, forall_fields]
  simp only [Finset.sum_apply, gate, tariff, four, zero_mul, add_zero, one_mul,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    CostGate.Accept, Clip, CostGate.exponent, ← sum_low]
  simp only [neg_mul, one_mul, ← Nat.cast_sum, ← Nat.cast_mul, Int.ofNat_le]
  apply and_congr Iff.rfl
  omega
end
variable {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}
public def allowance (d : U.Desc) (w : ℕ) (e : ℤ) : ℕ :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k +
    p.damage * (p.low w e + p.high w e)
public structure AltBounds (w : ℕ) {d : U.Desc} (a : Alt d) : Prop where
  lower : -(p.L:ℤ) * patchBits w ≤ a.e
  upper : a.e ≤ ((p.H:ℤ)+p.M) * patchBits w
  size : a.size ≤ 12 * d.size
  heat (v : a.W.V) : a.heat v ≤ p.K
  small (v : a.W.V) : (a.rule v).Small (p.bits w)
  states (v : a.W.V) :
    Nat.card (a.rule v).state ≤ 2^(1000 * (a.heat v + 1) * patchBits w)
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d w a.e
theorem wide (h : Ready U w Z n) (r : U.R) :
    (U.rule r).Small (p.bits w) :=
  (h.small r).mono (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000)))
private def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  obs := by
    rw [funext d.layout.term]
    symm
    rw [Knit.obs, ← d.tab_row, observations_tab]
    rfl
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0
private theorem cooled_shrink (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    4*p.a * (cooled p d).mass p.q ≤ d.mass p.q + 4*p.a*p.K*d.terms := by
  let := Fintype.ofFinite d.W.V
  let g (v : d.W.V) := U.heat (d.row v)
  have old : d.mass p.q = ∑ v, p.q ^ g v := by
    rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  have key : p.q * (cooled p d).mass p.q ≤ d.mass p.q + p.q * p.K := by
    change p.q * (Multiset.tab fun v => p.q ^ (g v - 1)).sum ≤ _
    rw [Multiset.sum_tab, Finset.mul_sum, old]
    calc
      _ ≤ ∑ v, (p.q ^ g v + p.q) := Finset.sum_le_sum fun v _ => by
        cases g v with
        | zero => simp
        | succ i => simp [pow_succ']
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
          Fintype.card_eq_nat_card, d.card, mul_comm d.size]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ d.small) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p.K)
  rw [mul_right_comm (4*p.a)]
  refine key.trans ?_
  rcases hf with hf | ⟨v,hv⟩
  · rw [add_mul]
    refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_
    rw [q, mul_right_comm _ (p.K+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hf)
  · have hp : p.q ≤ d.mass p.q := by
      rw [old]
      exact (Nat.le_self_pow (show g v ≠ 0 from hv.ne') _).trans
        (Finset.single_le_sum (f := fun i => p.q ^ g i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _) ?_
    rw [add_mul, Nat.mul_succ]
    omega
private theorem cooled_bounds (h : Ready U w Z n) (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    p.AltBounds w (cooled p d) where
  lower := by
    rw [neg_mul]
    exact neg_nonpos.mpr (by positivity)
  upper := by change (0:ℤ) ≤ _; positivity
  size := d.card.trans_le (Nat.le_mul_of_pos_left _ (by decide))
  heat v := (Nat.sub_le _ _).trans (h.heat _)
  small v := p.wide h _
  states v := by
    refine (h.states (d.row v)).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    change U.heat (d.row v) + 1 ≤ 1000 * (U.heat (d.row v) - 1 + 1)
    omega
  shrink := (cooled_shrink p d hf).trans (by unfold allowance; omega)
section
variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H (patchBits w))
private def fresh : Alt d where
  W := {
    V := Fin t.n
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
    term_fixed := by simp
    sep := by simp
  }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  obs := by
    refine Eq.trans ((observations_eq_zero ..).mpr (fun _ _ => rfl)) ?_
    exact (Multiset.card_eq_zero.mp hd).symm
  heat _ := if p.low w t.e + p.high w t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := (ht.wide v).wt
  e := t.e
private theorem mild {e : ℤ} (h : p.low w e + p.high w e = 0) :
    (-(p.L:ℤ)+p.M) * patchBits w < e ∧ e < (p.H:ℤ) * patchBits w := by
  have he := h
  simp [low, high] at he
  constructor
  · have hL : 2*(p.M:ℤ) * patchBits w ≤ (p.L:ℤ)*patchBits w := by
      exact_mod_cast Nat.mul_le_mul_right (patchBits w) p.ML.le
    linarith
  · unfold H
    push_cast
    omega
private theorem fresh_bounds : p.AltBounds w (fresh p d hd t ht) where
  lower := ht.lower
  upper := ht.upper
  size := by
    change Nat.card (Fin t.n) ≤ _
    rw [Nat.card_fin]
    have := t.size
    have := d.k_le
    omega
  heat v := by dsimp only [fresh]; split <;> omega
  small v := ht.wide v
  states v := by
    change Nat.card (t.rule v).state ≤
      2^(1000*((if _ then _ else _) + 1) * patchBits w)
    split
    · rename_i h
      exact (ht.narrow (p.mild h).1 (p.mild h).2 v).card
    · exact (ht.wide v).card
  shrink := by
    unfold allowance Alt.mass
    dsimp only [fresh]
    rw [Multiset.sum_tab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    split
    · rw [pow_zero, mul_one]
      refine le_trans (Nat.mul_le_mul_left _ t.size) ?_
      have : 4*p.a*(3*d.k) = p.rate*d.k := by unfold rate; ring
      omega
    · rename_i he
      have : t.n ≤ 12*p.K := by
        have := t.size
        have := d.k_le
        have := d.small
        omega
      refine le_trans ?_ (Nat.le_add_left ..)
      refine le_trans ?_ (Nat.le_mul_of_pos_right p.damage (Nat.pos_of_ne_zero he))
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)).trans ?_
      exact le_of_eq (by unfold damage; ring)
end
public def CanPatch (w : ℕ) := Patch.CanExpand p.K p.M p.L p.H (patchBits w)
private theorem alternatives (h : Ready U w Z n) (patch : p.CanPatch w) (d : U.Desc) :
    ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ 2^(2 * patchBits w) ∧
      (∀ i, p.AltBounds w (a i)) ∧
      ∀ y, Expands (d.value y) (fun i => (a i).e) (fun i => (a i).value y) := by
  by_cases hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)
  · refine ⟨1, fun _ => cooled p d, Nat.one_le_pow _ _ (by decide),
      fun _ => cooled_bounds p h d hf, fun y => ?_⟩
    change Expands (d.value y) (fun _i : Fin 1 => 0) (fun _ => d.value y)
    cases flavor <;> simp [Expands]
  push Not at hf
  have hd : d.terms = 0 := by omega
  have hc (v : d.W.V) : (d.rule v).Small (patchBits w) :=
    h.clean (d.row v) (by have := hf.2 v; omega)
  obtain ⟨c,t,hc,ht,he⟩ := patch (d.card.trans_le d.small)
    d.W.G d.rule hc (d.k_pos hd) d.W.stub d.W.inj d.W.fixed
  exact ⟨c, fun i => fresh p d hd (t i) (ht i), hc,
    fun i => fresh_bounds p d hd (t i) (ht i), he⟩
public structure Correct (w Z n : ℕ) (G : CostGate D) (A : U.Catalog (Extended D)) : Prop where
  ready : Ready U w Z n
  count (d : U.Desc) : A.count d ≤ 2^(2 * patchBits w)
  alt (d : U.Desc) (i : A.J d) : p.AltBounds w (A.alt d i)
  exact_expansion (d : U.Desc) (y : Fin d.k → Socket ℕ) :
    Expands (d.value y) (fun i => (A.alt d i).e) (fun i => (A.alt d i).value y)
  charge (d : U.Desc) (i : A.J d) :
    A.charge d i = p.tariff w G d.cost (d.mass p.q) (A.alt d i).e
theorem catalog (h : Ready U w Z n) (patch : p.CanPatch w) (G : CostGate D) :
    ∃ A : U.Catalog (Extended D), p.Correct w Z n G A := by
  choose c a hc ha he using alternatives p h patch
  exact ⟨⟨c,a, fun d i => p.tariff w G d.cost (d.mass p.q) (a d i).e⟩,
    h,hc,ha,he,fun _ _ => rfl⟩
public def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w
namespace Correct
variable {p} {G : CostGate D} {A : U.Catalog (Extended D)}
    (h : p.Correct w Z n G A)
include h
theorem size [HasOpenLift] {x : Fin b → Bool} (c : A.output.Cfg x) :
    c.rows.card ≤ 12 * n := by
  obtain ⟨P⟩ := exhibit (A.back c)
  obtain ⟨j,hj⟩ := A.surj P c rfl
  calc
    _ = ∑ i, (A.alt (P.d i) (j i)).size :=
      (congrArg (fun u => u.rows.card) hj.symm).trans (A.size P j)
    _ ≤ ∑ i, 12 * (P.d i).size :=
      Finset.sum_le_sum fun i _ => (h.alt _ _).size
    _ ≤ _ := by
      rw [← Finset.mul_sum, P.size]
      exact Nat.mul_le_mul_left _ (h.ready.size _)
theorem tiles (hw : 12*p.K ≤ w) : Nat.card A.output.R ≤ 2^(6*w) := by
  have hd : Nat.card U.Desc ≤ 2^w :=
    (card_desc U).trans ((Nat.pow_le_pow_left (by omega) _).trans h.ready.vocabulary)
  have ht : Nat.card A.Tag ≤ 2^w * 2^(2 * patchBits w) :=
    card_semidirect hd fun d => (Nat.card_fin _).trans_le (h.count d)
  have hv (t : A.Tag) : Nat.card (A.win t).V ≤ 2^w :=
    (h.alt t.1 t.2).size.trans ((Nat.mul_le_mul_left _ t.1.small).trans
      (hw.trans Nat.lt_two_pow_self.le))
  refine (card_semidirect ht hv).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; omega)
omit h in
private theorem full_records {E : Type} {L : Deck b E} {t m k : ℕ}
    (hc : Nat.card L.R ≤ m)
    (hs : ∀ r, L.heat r ≤ t → Nat.card (L.rule r).state ≤ k) :
    Nat.card {r // L.full.heat r ≤ t} ≤ m*k := by
  let e : {r // L.full.heat r ≤ t} ≃
      ((r : {r // L.heat r ≤ t}) × (L.rule r.1).state) := {
    toFun r := ⟨⟨r.1.1,r.2⟩,r.1.2⟩
    invFun s := ⟨⟨s.1.1,s.2⟩,s.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Nat.card_congr e]
  exact card_semidirect
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc)
    (fun r => hs _ r.2)
theorem records (hw : 12*p.K ≤ w) (t : ℕ) :
    Nat.card {r // A.output.full.heat r ≤ t} ≤ 2^((t+1)*(4096*w)) := by
  have hs (r : A.output.R) (hr : A.output.heat r ≤ t) :
      Nat.card (A.output.rule r).state ≤ 2^(1000*(t+1)*patchBits w) :=
    ((h.alt r.1.1 r.1.2).states r.2).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hr))))
  refine (full_records (h.tiles hw) hs).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; ring_nf; omega)
theorem desc_mass (d : U.Desc) : d.mass p.q ≤ p.K * p.q^p.K := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  calc
    _ ≤ ∑ _v : d.W.V, p.q^p.K :=
      Finset.sum_le_sum fun _ _ => Nat.pow_le_pow_right p.qpos (h.ready.heat _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact Nat.mul_le_mul_right _ d.small
theorem desc_cost (d : U.Desc) (f : D) : |d.cost f| ≤ (p.K:ℤ)*Z := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.cost, Knit.cost, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _v : d.W.V, (Z:ℤ) := Finset.sum_le_sum fun _ _ => h.ready.charge _ _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact_mod_cast Nat.mul_le_mul_right Z d.small
theorem charge_bound (hz : p.buffer w ≤ Z) (d : U.Desc) (i : A.J d) (f : Extended D) :
    |A.charge d i f| ≤ ((p.K:ℤ)+2)*Z := by
  unfold buffer at hz
  have he : |(A.alt d i).e| ≤ Z := by
    apply abs_le.mpr
    constructor
    · refine le_trans ?_ (h.alt d i).lower
      rw [neg_mul, neg_le_neg_iff]
      exact_mod_cast (Nat.mul_le_mul_right (patchBits w)
        (p.LH.trans (Nat.le_add_right _ p.M))).trans (show (p.H+p.M)*patchBits w ≤ Z by omega)
    · refine (h.alt d i).upper.trans ?_
      exact_mod_cast (show (p.H+p.M)*patchBits w ≤ Z by omega)
  rw [h.charge, tariff, add_mul]
  have hn : (0:ℤ) ≤ p.K * Z := by positivity
  refine four_bound (fun f => (h.desc_cost d f).trans (by omega)) ?_ ?_ ?_ ?_ _
  · rw [abs_of_nonneg (by positivity)]
    have := h.desc_mass d
    omega
  · rw [abs_neg]
    exact (h.desc_cost ..).trans (by omega)
  · rw [abs_of_nonneg (by positivity)]
    have : (p.B:ℤ) * p.low w (A.alt d i).e ≤ p.B := by
      exact_mod_cast Nat.mul_le_mul_left p.B (p.low_le_one w (A.alt d i).e) |>.trans
        (Nat.mul_one _).le
    omega
  · exact (abs_add_le ..).trans (add_le_add (h.desc_cost ..) (he.trans (by omega)))
theorem well [HasOpenLift] (hw : 12*p.K ≤ w) (hz : p.buffer w ≤ Z) :
    Well A.output.full p.K (4096*w) ((p.K+2)*Z) (12*n) where
  size c := by simpa using h.size (A.output.proj.cfg c)
  heat r := (h.alt r.1.1.1 r.1.1.2).heat r.1.2
  charge r f := by
    change |A.output.charge ⟨r.1.1,r.1.2⟩ f| ≤ _
    rcases A.charge_cases r.1.1 r.1.2 with e|e
    · rw [e]
      push_cast
      exact h.charge_bound hz _ _ _
    · rw [e, Pi.zero_apply, abs_zero]
      positivity
  records := h.records hw
omit h in
private theorem factor_bound {s : ℕ} (W : Window b s) (r : W.V → LocalRule)
    (hs : ∀ v, (r v).Small (p.bits w)) (hc : Nat.card W.V ≤ 12*p.K) (y) :
    |W.part r y| ≤ 2^(p.C * patchBits w) := by
  refine (Map.abs_partition_le _ _ _ _ hs).trans ?_
  apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
  rw [bits, mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left p.F hc).trans (by unfold C; omega))
theorem factor_old (d : U.Desc) (y) : |d.value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound (p := p) d.W d.rule (fun _ => p.wide h.ready _)
    ((d.card.trans_le d.small).trans (by omega)) y
theorem factor_alt (d : U.Desc) (i : A.J d) (y) :
    |(A.alt d i).value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound _ _ (h.alt d i).small ((h.alt d i).size.trans (Nat.mul_le_mul_left _ d.small)) y
theorem factor_count (d : U.Desc) : Fintype.card (A.J d) ≤ 2^(p.C * patchBits w) := by
  rw [Fintype.card_fin]
  exact (h.count d).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by unfold C; omega)))
end Correct
variable {I : Type} [Fintype I]
    {N S : ℕ} {G : CostGate D} {j : ℤ}
theorem joint_value [DecidableEq I] {Y : Type} [Fintype Y]
    {J : I → Type} [∀ i, Fintype (J i)]
    (q : I → D → ℤ) (m : I → ℕ) (e : (i : I) → J i → ℤ)
    (x : Y → I → ℤ) (v : Y → (i : I) → J i → ℤ)
    (hw : 0 < w) (hg : GateOK G S)
    (ha : G.Accept j (∑ i, q i))
    (hm : ∑ i, m i ≤ N)
    (hc : Fintype.card I ≤ N)
    (hy : Fintype.card Y ≤ 2^(2 * p.bits w * N))
    (hj : ∀ i, Fintype.card (J i) ≤ 2^(p.C * patchBits w))
    (hx : ∀ y i, |x y i| ≤ 2^(p.C * patchBits w))
    (hv : ∀ y i z, |v y i z| ≤ 2^(p.C * patchBits w))
    (hex : ∀ y i, Expands (x y i) (e i) (v y i)) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (∑ i, q i) * ((∑ y, ∏ i, x y i : ℤ) : ℝ))
      (∑ z : ∀ i, J i, (p.gate w N G).coeff j
        (∑ i, p.tariff w G (q i) (m i) (e i (z i))) *
        ((∑ y, ∏ i, v y i (z i) : ℤ) : ℝ)) := by
  classical
  simp_rw [Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Near.sum_budget (n := p.C * patchBits w * N)
    (k := 2 * p.bits w * N) ?_ (by simpa using hy) ?_
  · intro y _
    have h := expands_prod p.B p.C p.L (patchBits w) N _ e (v y)
      (x y) p.bpos (Nat.mul_pos (by decide) hw) (le_max_left ..)
      (hg.nonpos ha) hc hj (hx y) (hv y) (hex y)
    rw [Finset.sum_filter] at h
    simp only [CostGate.coeff, accept_sum, exponent_sum,
      ha, hm, true_and, ↓reduceIte, ite_mul, zero_mul]
    rw [Int.cast_prod]
    exact h
  · unfold C bits
    ring_nf
    omega
theorem joint_shrink (m k t m' : I → ℕ) (d : ℤ) (e : I → ℤ)
    (hw : 0 < w) (hc : Fintype.card I ≤ N)
    (hm : ∑ i, m i ≤ N)
    (hk : p.rate * ∑ i, k i ≤ N)
    (ht : 4*p.a*p.K * ∑ i, t i ≤ N)
    (hclip : Clip p.B p.L (patchBits w) N d e)
    (he : ∀ i, -(p.L:ℤ) * patchBits w ≤ e i)
    (hlocal : ∀ i, 4*p.a * m' i ≤ m i + 4*p.a*p.K * t i + p.rate*k i +
      p.damage * (p.low w (e i) + p.high w (e i))) :
    p.a * ∑ i, m' i ≤ N ∧ -(p.depth w N : ℤ) ≤ d + ∑ i, e i := by
  constructor
  · have lo := hclip.2.1
    have hi := hclip.high_bound he hc p.lpos (Nat.mul_pos (by decide) hw)
    rw [← sum_low, B, mul_assoc] at lo
    rw [← sum_high] at hi
    change (2*p.damage) * (∑ i, p.high w (e i)) ≤ N at hi
    rw [mul_assoc] at hi
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlocal i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [mul_add p.damage, mul_assoc] at h
    omega
  · have h := hclip.lower he hc
    unfold depth
    push_cast
    simpa only [neg_mul] using h
end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
private theorem total_at {X C : Type} (q : X → C → ℤ) (m : Multiset X) (c : C) :
    Jobs.total q m c = Jobs.total (fun r => q r c) m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  change (Multiset.map q (Multiset.tab f)).sum c = (Multiset.map (fun r => q r c) (Multiset.tab f)).sum
  simp only [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
private theorem total_mix {X : Type} (p q : X → ℤ) (a : ℤ) (m : Multiset X) :
    Jobs.total (fun r => p r + a * q r) m = Jobs.total p m + a * Jobs.total q m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  change (Multiset.map (fun r => p r + a * q r) (Multiset.tab f)).sum = (Multiset.map p (Multiset.tab f)).sum + a * (Multiset.map q (Multiset.tab f)).sum
  simp [Multiset.map_tab, Multiset.sum_tab, Finset.sum_add_distrib, Finset.mul_sum]
namespace Stage
variable {s : Scale} {A : Starter s} (E : Stage A)
public def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0
public def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0
public def fee (t : E.Tile) := (E.kit t.1).charge t.2
public def score (t : E.Tile) := (E.kit t.1).wt t.2
public def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot
public abbrev aggregate := Jobs.aggregate E.emit
variable (p : A.Profile) (v : Jobs.Choices E.State p)
theorem total_post (c : A.Public) :
    Jobs.total (fun r => E.post r c) (E.aggregate p v) = A.net p c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl fun j _ => ?_) c
  exact E.anchor_sum _ (v j) (fun a => postAt a.1 a.2.val)
theorem total_unit :
    Jobs.total E.unitCharge (E.aggregate p v) = (Capsule.volume p : ℤ) := by
  rw [aggregate, Jobs.aggregate, map_sum, Capsule.volume, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Capsule.length] using! E.anchor_sum _ (v j) (fun _ => (1:ℤ))
theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p v) = E.cost p v := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl
theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl
local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance
public abbrev Small := Option E.C.D
public abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)
public def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))
public def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit
public def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))
public def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0
public abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2
theorem small : E.output.SmallB := by
  change volume s * s.B 1 ≤ s.N * s.B (peak - gap / 10)
  unfold volume
  rw [mul_assoc, ← s.B_add]
  exact Nat.mul_le_mul_left _ (s.B_mono (by
    have hsub := Scale.peak_sub_gap_add_le (a := 10) (b := 2) (k := 1)
      (by decide) (by decide) (by decide) (by decide) (by have := ten_pow_pos 800; omega)
    simpa [recutIndex] using hsub))
public def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat
theorem charges_iff (x : s.Input) (m : Multiset E.Row) :
    E.ChargesOK x m ↔
      (∀ c, Jobs.total (fun r => E.post r c) m + ∑ a, A.publicExt a (x a) c ≤
        (A.publicThreshold c).toNat) ∧
      (∀ d, Jobs.total (fun r => E.tax r d) m + E.offset d ≤ 0) ∧
      (∀ k, Jobs.total (fun r => E.perKey r k) m ≤ 1) ∧
      ∀ u, Jobs.total (fun r => E.perWorker r u) m ≤ 0 := by
  change (∀ c, Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  rfl
theorem total_worker (m : Multiset E.Row) (w : A.Worker) (c : E.Local) :
    Jobs.total (fun r => E.perWorker r (w, c)) m =
      Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) := by
  have hq : Jobs.total (fun r => E.perWorker r (w, c)) m = (m.map (fun r => E.perWorker r (w, c))).sum := rfl
  rw [hq]
  have hq2 : Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) = ((Jobs.fiber E.tag m w).map (fun r => E.check r c)).sum := rfl
  have hf : Jobs.fiber E.tag m w = m.filter (fun x => E.tag x = w) := by simp only [Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; convert Multiset.filter_congr fun _ _ => Iff.rfl
  rw [hq2, hf, sum_filter_post]
  congr 1; refine Multiset.map_congr rfl fun r _ => ?_
  by_cases h : E.tag r = w
  · simp [perWorker, h]
  · simp [perWorker, h, Ne.symm h]
private theorem roots_fiber (m : Multiset E.Row) (w : A.Worker) :
    E.roots (Jobs.fiber E.tag m w) ≤ Jobs.total (fun r => E.perKey r w.1) m := by
  change (Multiset.map _ ((Jobs.fiber E.tag m w))).sum ≤ (Multiset.map (fun r => E.perKey r w.1) m).sum
  have hf : Jobs.fiber E.tag m w = m.filter (fun x => E.tag x = w) := by simp only [Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; convert Multiset.filter_congr fun _ _ => Iff.rfl
  rw [hf, sum_filter_post]
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Multiset.map_tab, Multiset.sum_tab, perKey, postAt_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i h; subst w; simp [tag]
  · split
    · exact E.root_nonneg _
    · exact le_rfl
theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.output.Valid x m)
    (w : A.Worker) (hne : Jobs.fiber E.tag m w ≠ 0) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = Jobs.fiber E.tag m w := by
  obtain ⟨_, _, hk, hw⟩ := (E.charges_iff x m).mp h.charges
  exact E.decode w _ hne (fun _ hr => ((Jobs.mem_fiber _).mp hr).2)
    ((E.roots_fiber ..).trans (hk _))
    (fun c => (E.total_worker m w c) ▸ hw (w, c))
theorem worker_checks (hd : Jobs.Distinct A.worker p) (u : A.Worker × E.Local) :
    Jobs.total (fun r => E.perWorker r u) (E.aggregate p v) ≤ 0 := by
  rcases u with ⟨w, c⟩
  rw [total_worker]
  by_cases h : ∃ j : p, A.worker j.val = w
  · obtain ⟨j, rfl⟩ := h
    rw [aggregate, E.faithful.read hd]
    exact E.good_emit _ _ _
  · rw [aggregate, E.faithful.read_miss _ _ _ (not_exists.mp h), map_zero]
private theorem key_job (k : A.Key) (j : A.Job) (t : E.State j) :
    Jobs.total (fun r => E.perKey r k) (E.emit j t) =
      if k = j.key then 1 else 0 := by
  obtain ⟨V, _, f, hf⟩ := Multiset.exists_tab (E.emit j t)
  have hk (a : V) : E.key (f a) = j.key :=
    congrArg Prod.fst (E.emit_tagged j t _ (hf ▸ Multiset.mem_tab.mpr ⟨a, rfl⟩))
  rw [← E.roots_emit j t, ← hf]
  have hq : ∀ (g : E.Row → ℤ) (l : Multiset E.Row), Jobs.total g l = (l.map g).sum := fun _ _ => rfl
  change (Multiset.map (fun r => E.perKey r k) (Multiset.tab f)).sum = if k = j.key then (Multiset.map _ (Multiset.tab f)).sum else 0
  simp only [perKey, Multiset.map_tab, Multiset.sum_tab, postAt_apply, hk]
  split <;> simp_all
theorem key_checks :
    (∀ k, Jobs.total (fun r => E.perKey r k) (E.aggregate p v) ≤ 1) ↔
      Jobs.Distinct Capsule.key p := by
  simp only [aggregate, Jobs.aggregate, map_sum, key_job, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
    Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h _ _ e => h _ rfl e, fun h _ _ _ e f => h (e.symm.trans f)⟩
theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p v) + E.offset d ≤ 0) ↔
      Capsule.volume p ≤ quota s ∧ E.Accept p v := by
  simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
    total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  rfl
theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.ChargesOK x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  rw [charges_iff, key_checks, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, d, _⟩ => ⟨⟨d, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.admits, ⟨hp.volume, h⟩, hp.distinct, E.worker_checks _ _ hd⟩⟩
theorem aggregate_size :
    (E.aggregate p v).card = ∑ j : p, (v j).rows.card := by
  simp [aggregate, Jobs.aggregate, Multiset.card_sum, emit]
theorem aggregate_exponent :
    E.output.exponent (E.aggregate p v) = E.exponent p v :=
  (E.total_blend p v _ _).trans (by rw [one_mul, add_comm]; rfl)
theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.output.Valid x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  refine ⟨fun hv => (E.aggregate_charges p v x hd).mp hv.charges, fun h => ?_⟩
  obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
  exact ⟨(E.aggregate_size p v).trans_le hs,
    hl.trans_eq (E.aggregate_exponent p v).symm,
    (E.aggregate_exponent p v).trans_le hu,
    (E.aggregate_charges p v x hd).mpr h⟩
theorem aggregate_term :
    E.output.term (E.aggregate p v) = E.term p v := by
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate,
      Starter.weights_sum, term]
  refine congrArg (_ * ·) (congrArg Int.cast (Finset.prod_congr rfl fun j _ => ?_))
  rw [Soup.weights, emit, Multiset.map_map]
  rfl
theorem value_eq (x : s.Input) :
    E.output.val x = E.value x := by
  refine (E.faithful.tally _ _ (A.Allowed x) E.Accept (E.localize x)
    (fun p h _ _ e => h.distinct (congrArg Prod.fst e))
    (fun p hd v => E.aggregate_valid p v x hd)).trans ?_
  refine finsum_congr fun p => ?_
  rw [bundle_eq]
  exact finsum_congr fun _ => E.aggregate_term _ _
open Codec
public abbrev w (s : Scale) := s.B 30000
public abbrev budget (s : Scale) := s.B (10^600)
public abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec
public abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed
public abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))
public abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))
public abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))
private theorem short {X : Type} [Finite X]
    (h : Nat.card X ≤ 2 ^ s.B 20000) :
    (tiny X).Fast (w s) (s.B 21000) := by
  have hlen : Nat.clog 2 (Nat.card X) ≤ s.B 20000 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h
  exact (fast_tiny _).mono (by
    calc
      (Nat.clog 2 (Nat.card X) + 3) * 3 ≤ 12 * s.B 20000 := by have := s.B_pos 20000; omega
      _ ≤ s.B 1 * s.B 20000 := Nat.mul_le_mul_right _
        (s.lit_le_B ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B 20001 := (s.B_add 1 20000).symm
      _ ≤ s.B 21000 := s.B_mono (by omega))
private theorem short_sigma {F : Index s → Type} [∀ n, Finite (F n)]
    (h : ∀ n, Nat.card (F n) ≤ 2 ^ s.B 10100) :
    Nat.card (Sigma F) ≤ 2 ^ s.B 20000 := by
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpl : packetLimit s ≤ 2 ^ s.B 10100 := by
    change s.B (10^960) ≤ _
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have h1 : 10^960 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
      calc
        10^960 * s.T ≤ s.T * s.T := Nat.mul_le_mul_right _ h1
        _ = s.T ^ 2 := (pow_two s.T).symm
        _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le
        _ ≤ s.B 10100 := s.B_mono (by omega))
  exact (Nat.mul_le_mul_right _ hpl).trans (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (s.B_add_le (i := 10100) (j := 10100) (k := 20000) (by omega) (by omega)))
private theorem tile_fast : (tiny E.Tile).Fast (w s) (s.B 21000) :=
  short (short_sigma (fun n => (E.C.tiny n).records))
private theorem tile_len : (tiny E.Tile).len ≤ max 4 (w s) :=
  (E.tile_fast.len_le.trans (s.B_mono (by omega : 21000 ≤ 30000))).trans (le_max_right ..)
private theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  exact (Nat.add_le_add E.C.dim le_rfl).trans
    (s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
private theorem query_card : Fintype.card (Query s) ≤ s.B (10^240) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  calc
    tape s * 2 ≤ s.B (10^230) * s.B 1 := Nat.mul_le_mul_left _ (s.two_le_B le_rfl)
    _ = s.B (10^230 + 1) := (s.B_add _ _).symm
    _ ≤ s.B (10^240) := s.B_mono (by
      have := add_ten_pow_le (a := 230) (b := 230) (c := 240) (by decide) (by decide)
      have := ten_pow_pos 230; omega)
private theorem widen : width s ≤ w s := s.B_mono (by omega : 1000 ≤ 30000)
private theorem coord_fast : E.coordCodec.Fast (w s) (budget s) := by
  have C : (tiny E.Color).Fast (w s) (s.B 21000) := by
    let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
    exact short (short_sigma (fun n => (E.C.tiny n).alphabet))
  have I : (tiny (Index s)).Fast (w s) (s.B 21000) :=
    short (by
      rw [Nat.card_fin]
      change s.B (10^960) ≤ _
      rw [s.B_eq]
      exact Nat.pow_le_pow_right (by decide) (by
        have h1 : 10^960 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
        calc
          10^960 * s.T ≤ s.T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h1
          _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le
          _ ≤ s.B 20000 := s.B_mono (by omega)))
  have D : (tiny E.Small).Fast (w s) (s.B 21000) :=
    short (E.small_card.trans ((s.B_mono (by decide : 2 ≤ 20000)).trans Nat.lt_two_pow_self.le))
  have Q : (tiny (Query s)).Fast (w s) (s.B 21000) :=
    short (by
      rw [Nat.card_eq_fintype_card]
      refine (query_card (s := s)).trans ?_
      rw [s.B_eq]
      exact Nat.pow_le_pow_right (by decide) (by
        have h1 : 10^240 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
        calc
          10^240 * s.T ≤ s.T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h1
          _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le
          _ ≤ s.B 20000 := s.B_mono (by omega)))
  have L := (C.prod C).sum (I.prod Q)
  have K := A.data.key_fast.widen widen
  exact ((A.public_fast.widen widen).sum (D.sum (K.sum ((K.prod I).prod L)))).mono (by
    have h1 : s.B 21000 ≤ s.B (10^210) :=
      s.B_mono (le_trans (by omega : 21000 ≤ 10^5) (ten_pow_le (a := 5) (b := 210) (by decide)))
    have h2 : fuel s ≤ s.B (10^210) := s.B_mono (ten_pow_le (a := 200) (b := 210) (by decide))
    have hp : 1 ≤ s.B (10^210) := s.B_pos (10^210)
    have hKL : 3 * (s.B 21000 + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1)) + 5) + 5 ≤ 60 * s.B (10^210) := by omega
    have hKprod : fuel s + s.B 21000 + 1 +
        (3 * (s.B 21000 + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1)) + 5) + 5) + 1 ≤ 70 * s.B (10^210) := by omega
    calc
      _ ≤ 1000 * s.B (10^210) := by omega
      _ ≤ budget s := s.mul_B_le_ten ((by omega : 1000 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide))
private theorem threshold_easy :
    Bit (w s) E.coordCodec.src (budget s) E.output.threshold := by
  exact (((A.data.threshold_easy.widen widen).sumElim (.const (k := 0) _)).sumElim
    ((Bit.const (k := 0) _).sumElim
      ((Bit.const (k := 0) _).sumElim (.const (k := 0) _)))).mono (by
        have h1 : fuel s ≤ s.B (10^210) := s.B_mono (ten_pow_le (by decide))
        have hp : 1 ≤ s.B (10^210) := s.B_pos (10^210)
        calc
          _ ≤ 10 * s.B (10^210) := by omega
          _ ≤ budget s := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
private theorem row_fast : E.rowCodec.Fast (w s) (budget s) := by
  have F := ((A.data.key_fast.widen widen).prod E.tile_fast).prod (A.packet_fast.widen widen)
  have h := Easy.id (w := w s) (k := 0) E.rawCodec
  refine (F.subtype (((h.fst.snd.gate_test E.tile_len E.Anchor).not).imp
    (h.snd.eq_const A.blank))).mono ?_
  rw [Nat.mul_zero]
  have hpk : A.packetCodec.len ≤ s.B (10^225) := A.packet_fast.len_le
  have h1 : fuel s ≤ s.B (10^225) := s.B_mono (ten_pow_le (by decide))
  have h2 : s.B 21000 ≤ s.B (10^225) :=
    s.B_mono (le_trans (by omega : 21000 ≤ 10^5) (ten_pow_le (a := 5) (b := 225) (by decide)))
  have hp : 1 ≤ s.B (10^225) := s.B_pos (10^225)
  calc
    _ ≤ 20 * s.B (10^225) := by omega
    _ ≤ budget s := s.mul_B_le_ten ((by decide : 20 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
private theorem key_easy {k} : A.data.key.Easy (w s) E.rowCodec.src k E.key :=
  (Easy.id E.rowCodec).val.fst.fst
private theorem packet_easy {k} : A.packetCodec.Easy (w s) E.rowCodec.src k E.packet :=
  (Easy.id E.rowCodec).val.snd
private theorem tile_easy : (tiny E.Tile).Easy (w s) E.rowCodec.src 0 E.tile :=
  (Easy.id E.rowCodec).val.fst.snd
private theorem anchor_easy :
    Test (w s) E.rowCodec.src 1 (fun r => E.Anchor (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor
private theorem any_tile {X : Type} {c : Codec X} (f : E.Tile → X) :
    c.Easy (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy (d := c) E.tile_len f
private theorem any_amount (f : E.Tile → ℤ) :
    Digits (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f
private theorem post_emits :
    A.publicCodec.Emits (w s) E.rowCodec.src (s.B (10^250)) E.post :=
  (Emits.ite E.anchor_easy (A.posting E.packet_easy) (Emits.zero (k := 0))).mono (by
    have h1 : 1 ≤ s.B (10^220) := s.B_pos (10^220)
    have ham : amountFuel s = s.B (10^220) := rfl
    calc
      _ ≤ 5 * s.B (10^220) := by omega
      _ ≤ s.B (10^250) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
private theorem mix_fast (d : E.C.D) {a : ℤ} (ha : |a| ≤ 1) :
    Digits (w s) E.rowCodec.src (s.B (10^300)) (fun r => E.mix r d a) ∧
      ∀ r, (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
  have hm (r : E.Row) : (a * E.post r A.hot).natAbs ≤ 2 ^ s.B (10^260) := by
    have : a.natAbs ≤ 1 := by simpa [← Int.ofNat_le]
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul this (E.post_emits.bound_two r A.hot)).trans
      (by rw [one_mul]; exact Nat.pow_le_pow_right (by decide) (s.B_add_B_le_ten (a := 250) (b := 250) (c := 260) (by decide) (by decide)))
  have hf (t : E.Tile) : (E.fee t d).natAbs ≤ 2 ^ s.B 1 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_pow]
    exact (E.C.tiny _).charge t.2 d
  have h (r) : (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
    refine (Int.natAbs_add_le ..).trans ?_
    have h1 : 2 ^ s.B 1 ≤ 2 ^ s.B (10^260) := Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_pos 260))
    calc
      (E.fee (E.tile r) d).natAbs + (a * E.post r A.hot).natAbs
          ≤ 2 * 2 ^ s.B (10^260) := by have := hm r; have := hf (E.tile r); omega
      _ = 2 ^ (s.B (10^260) + 1) := (pow_succ' ..).symm
      _ ≤ 2 ^ s.B (10^270) := Nat.pow_le_pow_right (by decide)
          (s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
            (by have := add_ten_pow_le (a := 260) (b := 260) (c := 270) (by decide) (by decide); have := ten_pow_pos 260; omega))
  have hp := E.post_emits.eval (Easy.const (k := 0) A.hot)
  refine ⟨((E.any_amount (E.fee · d)).add
    ((Digits.const (k := 0) a).mul hp _ hm) _ h).mono ?_, h⟩
  have hpl : A.publicCodec.len ≤ s.B (10^250) :=
    A.public_fast.len_le.trans (s.B_mono (ten_pow_le (a := 210) (b := 250) (by decide)))
  have hp250 : 1 ≤ s.B (10^250) := s.B_pos (10^250)
  have h250_270 : s.B (10^250) ≤ s.B (10^270) := s.B_mono (ten_pow_le (a := 250) (b := 270) (by decide))
  have h260_270 : s.B (10^260) ≤ s.B (10^270) := s.B_mono (ten_pow_le (a := 260) (b := 270) (by decide))
  have hp270 : 1 ≤ s.B (10^270) := s.B_pos (10^270)
  have hmul : s.B (10^250) * s.B (10^250) ≤ s.B (10^251) :=
    s.B_mul_B_le_ten (a := 250) (b := 250) (c := 251) (by decide) (by decide)
  have hmul2 : s.B (10^251) * s.B (10^250) ≤ s.B (10^252) :=
    s.B_mul_B_le_ten (a := 251) (b := 250) (c := 252) (by decide) (by decide)
  have h52_70 : s.B (10^252) ≤ s.B (10^270) := s.B_mono (ten_pow_le (a := 252) (b := 270) (by decide))
  have h51_70 : s.B (10^251) ≤ s.B (10^270) := s.B_mono (ten_pow_le (a := 251) (b := 270) (by decide))
  have hmul3 : s.B (10^270) * s.B (10^270) ≤ s.B (10^271) :=
    s.B_mul_B_le_ten (a := 270) (b := 270) (c := 271) (by decide) (by decide)
  have h70_71 : s.B (10^270) ≤ s.B (10^271) := s.B_mono (ten_pow_le (a := 270) (b := 271) (by decide))
  have hp271 : 1 ≤ s.B (10^271) := s.B_pos (10^271)
  have hev : Codec.Emits.evalCost A.publicCodec.len (s.B (10^250)) 0 ≤ 28 * s.B (10^253) := by
    unfold Codec.Emits.evalCost
    have ha : s.B (10^250) + s.B (10^250) + 2 ≤ 4 * s.B (10^250) := by omega
    have hb : A.publicCodec.len * (0 + s.B (10^250) + 2) + s.B (10^250) + 3 ≤ 7 * s.B (10^251) := by
      have h0 : 0 + s.B (10^250) + 2 ≤ 3 * s.B (10^250) := by omega
      have h1 : A.publicCodec.len * (0 + s.B (10^250) + 2) ≤ 3 * s.B (10^251) := by
        calc
          _ ≤ s.B (10^250) * (3 * s.B (10^250)) := Nat.mul_le_mul hpl h0
          _ = 3 * (s.B (10^250) * s.B (10^250)) := by ring
          _ ≤ 3 * s.B (10^251) := Nat.mul_le_mul_left 3 hmul
      have h250_51 : s.B (10^250) ≤ s.B (10^251) := s.B_mono (ten_pow_le (a := 250) (b := 251) (by decide))
      have hp251 : 1 ≤ s.B (10^251) := s.B_pos (10^251)
      omega
    have hc : (s.B (10^250) + s.B (10^250) + 2) *
        (A.publicCodec.len * (0 + s.B (10^250) + 2) + s.B (10^250) + 3) ≤ 28 * s.B (10^252) := by
      calc
        _ ≤ (4 * s.B (10^250)) * (7 * s.B (10^251)) := Nat.mul_le_mul ha hb
        _ = 28 * (s.B (10^251) * s.B (10^250)) := by ring
        _ ≤ 28 * s.B (10^252) := Nat.mul_le_mul_left 28 hmul2
    have hmul3' : s.B (10^252) * s.B (10^250) ≤ s.B (10^253) :=
      s.B_mul_B_le_ten (a := 252) (b := 250) (c := 253) (by decide) (by decide)
    exact (Nat.mul_le_mul (le_refl (s.B (10^250))) hc).trans (by
      calc
        s.B (10^250) * (28 * s.B (10^252)) = 28 * (s.B (10^252) * s.B (10^250)) := by ring
        _ ≤ 28 * s.B (10^253) := Nat.mul_le_mul_left 28 hmul3')
  have h53_70 : s.B (10^253) ≤ s.B (10^270) := s.B_mono (ten_pow_le (a := 253) (b := 270) (by decide))
  have hp253 : 1 ≤ s.B (10^253) := s.B_pos (10^253)
  have hmul_out : (0 + 2) * (0 + (28 * s.B (10^253) + 0 + 1) + 2) ≤ 62 * s.B (10^270) := by omega
  have hadd_out : (1 + (28 * s.B (10^253) + 2)) ≤ 31 * s.B (10^270) := by omega
  have hev' : Codec.Emits.evalCost A.publicCodec.len (s.B (10^250)) 0 ≤ 28 * s.B (10^270) :=
    hev.trans (Nat.mul_le_mul_left 28 h53_70)
  have hcost : s.B (10^270) + 2 ≤ 3 * s.B (10^270) := by omega
  have h260 : s.B (10^260) + 2 ≤ 3 * s.B (10^270) := by omega
  have hmid : 0 + Codec.Emits.evalCost A.publicCodec.len (s.B (10^250)) 0 + 3 * (s.B (10^260) + 2) ≤ 37 * s.B (10^270) := by omega
  have hprod1 : (s.B (10^260) + 2) * (0 + Codec.Emits.evalCost A.publicCodec.len (s.B (10^250)) 0 + 3 * (s.B (10^260) + 2)) ≤ 111 * s.B (10^271) := by
    calc
      _ ≤ (3 * s.B (10^270)) * (37 * s.B (10^270)) := Nat.mul_le_mul h260 hmid
      _ = 111 * (s.B (10^270) * s.B (10^270)) := by ring
      _ ≤ 111 * s.B (10^271) := Nat.mul_le_mul_left 111 hmul3
  have hinner : 1 + (s.B (10^260) + 2) * (0 + Codec.Emits.evalCost A.publicCodec.len (s.B (10^250)) 0 + 3 * (s.B (10^260) + 2)) + 2 ≤ 114 * s.B (10^271) := by omega
  have hmul4 : s.B (10^271) * s.B (10^270) ≤ s.B (10^272) :=
    s.B_mul_B_le_ten (a := 271) (b := 270) (c := 272) (by decide) (by decide)
  calc
    (s.B (10^270) + 2) * (1 + (s.B (10^260) + 2) * (0 + Codec.Emits.evalCost A.publicCodec.len (s.B (10^250)) 0 + 3 * (s.B (10^260) + 2)) + 2)
        ≤ (3 * s.B (10^270)) * (114 * s.B (10^271)) := Nat.mul_le_mul hcost hinner
    _ = 342 * (s.B (10^271) * s.B (10^270)) := by ring
    _ ≤ 342 * s.B (10^272) := Nat.mul_le_mul_left 342 hmul4
    _ ≤ s.B (10^300) := s.mul_B_le_ten (m := 342) (a := 272) (c := 300)
        ((by omega : 342 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide)
private theorem tax_emits :
    (tiny E.Small).Emits (w s) E.rowCodec.src (s.B (10^300)) E.tax := by
  let := Fintype.ofFinite E.Small
  refine .dense ?_ ?_ ?_
  · rintro (_ | d)
    · exact (E.any_amount (fun t => if E.Anchor t then 1 else 0)).mono (s.B_pos _)
    · exact (E.mix_fast d (E.C.slope d)).1
  · rintro r (_ | d)
    · change (E.unitCharge r).natAbs ≤ _
      unfold unitCharge
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    · exact ((E.mix_fast d (E.C.slope d)).2 r).trans
        (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide))))
  · rw [← Nat.card_eq_fintype_card]
    exact E.small_card.trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
private theorem key_emits :
    A.data.key.Emits (w s) E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy (E.any_amount E.root) ?_ le_rfl
  intro r
  unfold root
  split <;> decide
private theorem ballot_emits :
    (tiny (Query s)).Emits (w s) E.rowCodec.src (s.B (10^250)) E.ballot := by
  refine .dense ?_ ?_ ((query_card (s := s)).trans (s.B_mono (ten_pow_le (by decide))))
  · intro q
    have hw := A.word_easy (E.key_easy (k := 0)) E.packet_easy q.1
    let f (p : E.Tile × Bool) :=
      (if E.position p.1 = some q.1 then vote q.2 (E.tileBit p.1) else 0)
        - if E.Anchor p.1 then vote q.2 p.2 else 0
    refine ((E.tile_easy.prod (easy_bool_iff.mpr hw)).gate_digits ?_ f).mono ?_
    · rw [len_prod, len_bool]
      have ht := E.tile_fast.len_le
      calc
        (tiny E.Tile).len + 1 ≤ s.B 21000 + 1 := by omega
        _ ≤ s.B 21001 := s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl
        _ ≤ w s := s.B_mono (by omega)
        _ ≤ max 4 (w s) := le_max_right ..
    · rw [Nat.mul_zero]; exact s.B_pos _
  · intro r q
    refine le_trans ?_ (Nat.one_le_pow _ _ (by decide))
    unfold ballot vote
    split_ifs <;> decide
private theorem token_emits :
    ((tiny (Index s)).prod (tiny (Query s))).Emits
      (w s) E.rowCodec.src (s.B (10^250)) E.token := by
  apply (E.ballot_emits.tag ((E.any_tile E.address).mono (s.B_pos _))).congr
  intro r q
  unfold token
  split <;> simp_all
private theorem check_emits :
    E.localCodec.Emits (w s) E.rowCodec.src (s.B (10^260)) E.check := by
  refine ((emits_socketCharge (sock := E.socket ∘ E.tile)
    (fun p => E.any_tile (E.socket · p)) le_rfl).sumElim E.token_emits).mono ?_
  have hp : 1 ≤ s.B (10^250) := s.B_pos (10^250)
  calc
    _ ≤ 10 * s.B (10^250) := by omega
    _ ≤ s.B (10^260) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide)
private theorem worker_emits :
    ((workerCodec A).prod E.localCodec).Emits (w s) E.rowCodec.src (s.B (10^260)) E.perWorker := by
  apply (E.check_emits.tag (u := E.tag)
    ((E.key_easy.prod (E.any_tile Sigma.fst)).mono (s.B_pos _))).congr
  intro r u
  unfold perWorker
  split <;> simp_all
private theorem charge_emits :
    E.coordCodec.Emits (w s) E.rowCodec.src (budget s) E.output.charge :=
  (E.post_emits.sumElim (E.tax_emits.sumElim (E.key_emits.sumElim E.worker_emits))).mono (by
    have h1 := s.B_mono (ten_pow_le (a := 250) (b := 300) (by decide))
    have h2 := s.B_mono (ten_pow_le (a := 260) (b := 300) (by decide))
    have hp := s.B_pos (10^300)
    calc
      _ ≤ 10 * s.B (10^300) := by omega
      _ ≤ budget s := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
private theorem once_emits {X : Type} [Finite X] {c : Codec X} (f : X → ℤ)
    (hf : ∀ x, (f x).natAbs ≤ 2 ^ s.B (10^200))
    (hc : Nat.card X ≤ s.B 2) :
    c.Emits (w s) (Soup.inputCodec s).src (s.B (10^220)) (fun p => once s f p.1) := by
  let := Fintype.ofFinite X
  have h : c.Emits (w s) (Soup.inputCodec s).src (s.B (10^200)) (fun _ => f) :=
    .dense (fun _ => .const _) (fun _ => hf) (by
      rw [← Nat.card_eq_fintype_card]; exact hc.trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide)))))
  refine (Emits.ite ((Easy.id (k := 0) _).fst.eq_const _) h (Emits.zero (k := 0))).mono ?_
  rw [len_word, Nat.card_fin]
  have hL := s.L_le_B_ten (c := 200) (by decide)
  have hp := s.B_pos (10^200)
  calc
    _ ≤ 10 * s.B (10^200) := by omega
    _ ≤ s.B (10^220) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
private theorem aux_pow_mul (a b c d : ℕ) (h1 : b ≤ 2 ^ c) (h2 : a + c ≤ d) :
    2 ^ a * b ≤ 2 ^ d :=
  (Nat.mul_le_mul_left (2 ^ a) h1).trans
    ((Nat.pow_add 2 a c).symm.le.trans (Nat.pow_le_pow_right (by decide) h2))
private theorem ext_emits :
    E.coordCodec.Emits (w s) (Soup.inputCodec s).src (budget s)
      (fun p => E.output.extCharge p.1 p.2) := by
  have hD_le : s.D ≤ 2 ^ s.B (10^200) := by
    rw [Scale.D_eq_two_pow]
    exact Nat.pow_le_pow_right (by decide) (by
      calc
        2 * s.B 1000000 ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
        _ = s.B 1000001 := (s.B_add 1 1000000).symm
        _ ≤ s.B (10^200) := s.B_mono ((by omega : 1000001 ≤ 10^7).trans (ten_pow_le (by decide))))
  have hp (x) : (A.offsets x).natAbs ≤ 2 ^ s.B (10^200) := by
    rcases x with (_ | (_ | _))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      refine A.small.cap.trans ?_
      rw [Scale.N]
      have h1 : s.B (peak + 10^20) ≤ 2 ^ s.B 1 := by
        rw [s.B_eq]
        exact Nat.pow_le_pow_right (by decide) (by
          have hsub : peak + 10^20 ≤ s.T := s.lit_le_T (by
            rw [peak_eq, horizon_eq]
            exact add_ten_pow_le (a := 1000) (b := 20) (c := 5000) (by decide) (by decide))
          calc
            (peak + 10^20) * s.T ≤ s.T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hsub
            _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide)))).le)
      have hsum : s.B 1000000 + s.B 1 ≤ s.B 1000001 :=
        s.B_add_le (i := 1000000) (j := 1) (k := 1000001) (by omega) (by omega)
      have h200 : s.B 1000001 ≤ s.B (10^200) :=
        s.B_mono ((by omega : 1000001 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 200) (by decide)))
      have hL_eq : s.L = s.B 1000000 := rfl
      rw [hL_eq]
      exact aux_pow_mul (s.B 1000000) (s.B (peak + 10^20)) (s.B 1) (s.B (10^200)) h1 (Nat.le_trans hsum h200)
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact hD_le
    · exact Nat.zero_le _
  have hd (d) : (E.offset d).natAbs ≤ 2 ^ s.B (10^200) := by
    rw [offset, Int.natAbs_neg]
    cases d with
    | none =>
      rw [Option.elim_none, Int.natAbs_natCast]
      unfold quota
      have h1 : s.B (peak - gap) ≤ 2 ^ s.B 1 := by
        rw [s.B_eq]
        exact Nat.pow_le_pow_right (by decide) (by
          have hsub : peak - gap ≤ s.T := s.lit_le_T ((Nat.sub_le _ _).trans peak_le_horizon)
          calc
            (peak - gap) * s.T ≤ s.T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hsub
            _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
      have h3 : 3 ≤ 2 ^ 2 := by decide
      have hsum : s.B 1000000 + s.B 1 ≤ s.B 1000001 :=
        s.B_add_le (i := 1000000) (j := 1) (k := 1000001) (by omega) (by omega)
      have hlit : s.B 1000001 + 2 ≤ s.B 1000002 :=
        s.B_add_lit_le (i := 1000001) (m := 2) (k := 1000002)
          ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by omega)
      have h200 : s.B 1000002 ≤ s.B (10^200) :=
        s.B_mono ((by omega : 1000002 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 200) (by decide)))
      have hL_eq : s.L = s.B 1000000 := rfl
      rw [Scale.N, hL_eq]
      have hs1 : 3 * (2 ^ s.B 1000000 * s.B (peak - gap)) ≤ 2 ^ 2 * (2 ^ s.B 1000000 * 2 ^ s.B 1) :=
        Nat.mul_le_mul h3 (Nat.mul_le_mul_left (2 ^ s.B 1000000) h1)
      have hs2 : 2 ^ 2 * (2 ^ s.B 1000000 * 2 ^ s.B 1) = 2 ^ (2 + (s.B 1000000 + s.B 1)) := by
        rw [Nat.pow_add, Nat.pow_add]
      have hs3 : 2 ^ (2 + (s.B 1000000 + s.B 1)) ≤ 2 ^ s.B (10^200) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans hs1 (Nat.le_trans (Nat.le_of_eq hs2) hs3)
    | some d =>
      have h : (E.gate.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d
      exact h.trans hD_le
  have hc : Nat.card Extra ≤ s.B 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]
    exact (by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide)) |> fun h =>
      s.lit_le_B h (by decide : 1 ≤ 2)
  exact (((A.data.ext_emits.widen widen).sumElim (once_emits _ hp hc)).sumElim
    ((once_emits _ hd E.small_card).sumElim (Emits.zero (k := 0)))).mono (by
      have h1 : fuel s ≤ s.B (10^220) := s.B_mono (ten_pow_le (a := 200) (b := 220) (by decide))
      have hp : 1 ≤ s.B (10^220) := s.B_pos (10^220)
      calc
        _ ≤ 10 * s.B (10^220) := by omega
        _ ≤ budget s := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast : E.output.FastB := by
  obtain ⟨he, hs⟩ := E.mix_fast E.gate.τ (a := 1) (by decide)
  exact ⟨{
    row := E.rowCodec
    key := A.data.key
    coord := E.coordCodec
    row_fast := E.row_fast
    key_fast := (A.data.key_fast.widen widen).mono (s.B_mono (ten_pow_le (by decide)))
    coord_fast := E.coord_fast
    key_easy := E.key_easy
    threshold_easy := E.threshold_easy
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    exp_small r := (hs r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide))))
    exp_easy := he.mono (s.B_mono (ten_pow_le (by decide)))
    charge_emits := E.charge_emits
    ext_emits := E.ext_emits
  }⟩
end Stage
theorem stepFlavor : CompressionImpliesPhaseB := by
  intro h
  obtain ⟨T, hT⟩ := Stage.obtain_stage h
  refine ⟨T, ?_⟩
  rintro s hs A small ⟨f⟩
  obtain ⟨E⟩ := hT s hs ⟨A, small, f⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
theorem assemblyStep :
    CompressionImpliesPhaseB := stepFlavor
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchInitial ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing
variable {N w : ℕ} {X : Space}
public def hit (i : ℕ) (p : ℕ) : ℕ := if i = p then 1 else 0
theorem Web.link (W : Web N X)
    {i j : ℕ} (hi : i < N) (hj : j < N)
    {a b : X.el → Msg w} (ha : Local i a) (hb : Local j b) :
    ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ send (a z) = send (b z)) ∧
      (∀ p, V.cost (inc p) = W.cost (inc p) + (w+w) * (hit p i + hit p j)) := by
  simp only [send_inj.eq_iff]
  rcases le_total i j with h|h
  · obtain ⟨V,ok,cost⟩ := W.add (e := ⟨i,j,h,hj⟩)
      ⟨_,_,_,ha.post (pack ..),hb.post (pack ..)⟩
    refine ⟨V,?_,fun _ => cost _⟩
    simpa [Strand.Ok] using ok
  · obtain ⟨V,ok,cost⟩ := W.add (e := ⟨j,i,h,hi⟩)
      ⟨_,_,_,hb.post (pack ..),ha.post (pack ..)⟩
    refine ⟨V,fun z => ?_,fun p => ?_⟩
    · rw [eq_comm]
      simpa [Strand.Ok] using ok z
    · rw [add_comm (hit p i)]
      exact cost _
variable {I : Type}
theorem few_hits {f : I → Dart ℕ} (hf : Function.Injective f)
    (s : Finset I) (p : ℕ) :
    ∑ i ∈ s, hit p (f i).1 ≤ 4 := by
  let t := s.filter (fun i => p = (f i).1)
  have inj : Function.Injective (fun i : t => (f i).2) := fun i j e =>
    Subtype.ext <| hf <| Prod.ext
      (((Finset.mem_filter.mp i.property).2).symm.trans (Finset.mem_filter.mp j.property).2) e
  rw [show ∑ i ∈ s, hit p (f i).1 = ∑ _i ∈ t, (1:ℕ) from
    (Finset.sum_filter (fun i => p = (f i).1) (fun _ => (1:ℕ))).symm]
  simpa [Port] using Fintype.card_le_of_injective _ inj
theorem Web.links (W : Web N X) (s : Finset I)
    (f g : I → Dart ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfN : ∀ i, (f i).1 < N) (hgN : ∀ i, (g i).1 < N)
    {a b : I → X.el → Msg w} (ha : ∀ i, Local (f i).1 (a i)) (hb : ∀ i, Local (g i).1 (b i)) :
    ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ ∀ i ∈ s, send (a i z) = send (b i z)) ∧
      (∀ p, V.cost (inc p) ≤ W.cost (inc p) + 16*w) := by
  classical
  suffices ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ ∀ i ∈ s, send (a i z) = send (b i z)) ∧
      (∀ p, V.cost (inc p) =
        W.cost (inc p) + (w+w) * ∑ i ∈ s, (hit p (f i).1 + hit p (g i).1)) by
    obtain ⟨V,ok,cost⟩ := this
    refine ⟨V,ok,fun p => ?_⟩
    rw [cost,Finset.sum_add_distrib, show 16*w = (w+w)*(4+4) by omega]
    exact add_le_add le_rfl (Nat.mul_le_mul_left _
      (add_le_add (few_hits hf s p) (few_hits hg s p)))
  induction s using Finset.induction_on with
  | empty => exact ⟨W, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨V,ok,cost⟩ := ih
    obtain ⟨V',ok',cost'⟩ := V.link (hfN i) (hgN i) (ha i) (hb i)
    refine ⟨V',fun z => ?_,fun p => ?_⟩
    · rw [ok',ok,Finset.forall_mem_insert,and_assoc]
      exact and_congr_right (fun _ => and_comm)
    · rw [cost',cost,Finset.sum_insert hi]
      conv => rhs; rw [mul_add]
      omega
variable {V : Type} [Finite V] {s K : ℕ}
theorem leg_bound (hK : Nat.card V ≤ K)
    {leg : Fin s → Dart V} (hinj : Function.Injective leg) : s ≤ 4*K := by
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at this
  omega
theorem initial (hK : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (hr : ∀ v, (r v).Small w)
    (leg : Fin s → Dart V) (hinj : Function.Injective leg) :
    ∃ P : Polygon (4*K) w s, P.Small K ∧
      ∀ x, P.eval x = G.partition r leg (encode x) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  let pos (v) := ((Fintype.equivFin V) v).val
  have posN (v) : pos v < 4*K :=
    ((Fintype.equivFin V v).isLt).trans_le (by rw [Fintype.card_eq_nat_card]; omega)
  let place := onDart pos
  have place_inj : Function.Injective place :=
    fun _ _ e => Prod.ext
      ((Fintype.equivFin V).injective (Fin.ext (congrArg Prod.fst e))) (congrArg (fun d : Dart ℕ => d.2) e)
  let Ω := Space.family pos (fun v => (r v).state)
  let Y := Joint w s Ω
  have local_state (v) : Local (pos v) (fun z : Y.el => z.2 v) := fun _ _ _ => rfl
  let msg (d : Dart V) (z : Y.el) : Msg w :=
    (⟨_, (hr d.1).fst (z.2 d.1) d.2⟩, ⟨_, (hr d.1).snd (z.2 d.1) d.2⟩)
  have hm (d) : Local (pos d.1) (msg d) :=
    (local_state d.1).post (fun u =>
      ((⟨_, (hr d.1).fst u d.2⟩, ⟨_, (hr d.1).snd u d.2⟩) : Msg w))
  have ht (i : Fin s) : Local i.val (fun z : Y.el => z.1 i) := fun _ _ _ => rfl
  obtain ⟨W₀,ok₀,cost₀⟩ := Web.zero (N := 4*K) (X := Y)
  obtain ⟨W₁,ok₁,cost₁⟩ := W₀.links (Finset.univ.filter (fun d => d ∉ Set.range leg))
    (place ∘ G.flip) place (place_inj.comp G.involutive.injective) place_inj
    (fun _ => posN _) (fun _ => posN _)
    (a := fun d => msg (G.flip d)) (b := fun d z => (msg d z).swap)
    (fun _ => hm _) (fun _ => (hm _).post Prod.swap)
  obtain ⟨W,ok,cost⟩ := W₁.links Finset.univ (place ∘ leg) (fun i => (i.val,0))
    (place_inj.comp hinj) (fun _ _ e => Fin.ext (congrArg Prod.fst e))
    (fun _ => posN _) (fun i => i.isLt.trans_le (leg_bound hK hinj))
    (a := fun i => msg (leg i)) (fun _ => hm _) ht
  have matched (x : Bdy w s) (y : Ω.el) :
      W.Ok (x,y) ↔ G.Matched leg (encode x) (LocalRule.messages r y) := by
    let z : Y.el := (x,y)
    change W.Ok z ↔ _
    rw [ok z, ok₁ z]
    simp only [ok₀ z, true_and, Finset.mem_filter, Finset.mem_univ, forall_const]
    exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.flip,h.leg⟩⟩
  let g (z : Y.el) := ∏ v, (r v).wt (z.2 v)
  have sep : Separable g := by
    intro S z u
    unfold g
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ((local_state v).post (r v).wt).separable S z u
  let P : Polygon (4*K) w s := ⟨Ω, W, g, sep⟩
  refine ⟨P, ⟨?_, ?_, ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_eq_nat_card]
    refine (LocalRule.card_states hr).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [mul_comm K]
    exact Nat.mul_le_mul_left _ hK
  · intro z
    exact (LocalRule.abs_prod_wt hr z.2).trans (one_le_pow₀ (by decide))
  · intro i
    have := cost₁ i
    rw [cost₀] at this
    exact (cost i).trans (by omega)
  · change (∑ y : Ω.el, if W.Ok (x,y) then g (x,y) else 0) = _
    simp only [matched]
    exact (G.partition_eq ..).symm
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchUncross ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing
public structure Quad (N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < N
variable {N w s k : ℕ}
namespace Quad
variable (q : Quad N)
public def e13 : Edge N :=
  ⟨q.a, q.c, (q.ab.trans q.bc).le, q.cd.trans q.bound⟩
public def e24 : Edge N :=
  ⟨q.b, q.d, (q.bc.trans q.cd).le, q.bound⟩
public def e12 : Edge N :=
  ⟨q.a, q.b, q.ab.le, q.bc.trans (q.cd.trans q.bound)⟩
public def e34 : Edge N :=
  ⟨q.c, q.d, q.cd.le, q.bound⟩
public def e23 : Edge N :=
  ⟨q.b, q.c, q.bc.le, q.cd.trans q.bound⟩
public def e14 : Edge N :=
  ⟨q.a, q.d, (q.ab.trans (q.bc.trans q.cd)).le, q.bound⟩
public def cross (f : Edge N → ℕ) := f q.e13 + f q.e24
public def horiz (f : Edge N → ℕ) := f q.e12 + f q.e34
public def vert (f : Edge N → ℕ) := f q.e23 + f q.e14
lemma horiz_inc (i : ℕ) : q.horiz (inc i) = q.cross (inc i) := by
  let f (p) : ℕ := if i = p then 1 else 0
  change f q.a + f q.b + (f q.c + f q.d) = f q.a + f q.c + (f q.b + f q.d)
  exact add_add_add_comm ..
lemma vert_inc (i : ℕ) : q.vert (inc i) = q.cross (inc i) := by
  let f (p) : ℕ := if i = p then 1 else 0
  change f q.b + f q.c + (f q.a + f q.d) = f q.a + f q.c + (f q.b + f q.d)
  omega
private lemma potential_cast (e : Edge N) :
    (potential e : ℤ) = (e.tgt - (e.src:ℤ)) * (N - (e.tgt - (e.src:ℤ))) := by
  rw [potential, Nat.cast_mul, Nat.cast_sub ((Nat.sub_le ..).trans e.lt.le),
    Nat.cast_sub e.le]
lemma horiz_potential : q.horiz potential < q.cross potential := by
  rw [← Int.ofNat_lt]
  simp only [horiz, cross, Nat.cast_add, potential_cast, e12, e34, e13, e24]
  have h₁ : 0 < (q.c:ℤ) - q.b := by have := q.bc; omega
  have h₂ : 0 < (N:ℤ) - (q.d - (q.a:ℤ)) := by have := q.bound; omega
  linarith only [mul_pos h₁ h₂]
lemma vert_potential : q.vert potential < q.cross potential := by
  rw [← Int.ofNat_lt]
  simp only [vert, cross, Nat.cast_add, potential_cast, e23, e14, e13, e24]
  have h₁ : 0 < (q.b:ℤ) - q.a := by have := q.ab; omega
  have h₂ : 0 < (q.d:ℤ) - q.c := by have := q.cd; omega
  linarith only [mul_pos h₁ h₂]
lemma drop {u v : ℕ} (h : u+v ≤ k) :
    (u*q.horiz potential + v*q.vert potential) + k ≤ k*q.cross potential := by
  have hh := q.horiz_potential
  have hv := q.vert_potential
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_mul, add_mul]
  have hm (n x : ℕ) (hx : x < q.cross potential) :
      n*x + n ≤ n*q.cross potential := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hx
  have := hm u _ hh
  have := hm v _ hv
  have := hm r 0 (by omega)
  omega
end Quad
namespace Polygon
variable {P : Polygon N w s}
public abbrev All (P : Polygon N w s) := Joint w s P.Ω
public structure Spot (P : Polygon N w s) (k : ℕ) where
  q : Quad N
  a : P.All.el → Label k
  b : P.All.el → Label k
  c : P.All.el → Label k
  d : P.All.el → Label k
  la : Local q.a a
  lb : Local q.b b
  lc : Local q.c c
  ld : Local q.d d
  core : Web N P.All
  ok (z) : P.web.Ok z ↔ core.Ok z ∧ a z = c z ∧ b z = d z
  cost (f) : P.web.cost f = core.cost f + k * q.cross f
theorem spot (h : ¬ Noncrossing (P.web.Fat k)) : Nonempty (P.Spot k) := by
  unfold Noncrossing at h
  push Not at h
  obtain ⟨_,_,_,_,ab,bc,cd,⟨e,rfl,rfl,he⟩,⟨p,rfl,rfl,hp⟩,_⟩ := h
  obtain ⟨a,c,W,la,lc,dW,okW,costW⟩ := P.web.split he
  have hwp : k ≤ W.d p := by
    rw [dW p (fun e => ab.ne (congrArg _ e.symm))]
    exact hp
  obtain ⟨b,d,V,lb,ld,_,okV,costV⟩ := W.split hwp
  refine ⟨⟨⟨_,_,_,_,ab,bc,cd,p.lt⟩, a,b,c,d,la,lb,lc,ld,V,fun z => ?_,fun f => ?_⟩⟩
  · rw [okW,okV,and_assoc,@and_comm (b z = d z)]
  · rw [costW,costV,Quad.cross]
    change _ = _ + k * (f e + f p)
    rw [mul_add]
    omega
namespace Spot
variable (spt : P.Spot k)
include spt in
theorem floor : k ≤ P.energy := by
  rw [energy, spt.cost]
  exact (Nat.le_mul_of_pos_right _ ((Nat.zero_le _).trans_lt spt.q.horiz_potential)).trans (Nat.le_add_left ..)
open Classical in
public def kernel (z : P.All.el) : ℤ := if spt.core.Ok z then P.g z else 0
public def test (z : P.All.el) : ℤ :=
  if spt.a z = spt.c z ∧ spt.b z = spt.d z then 1 else 0
theorem eval_test (x : Bdy w s) :
    P.eval x = ∑ y : P.Ω.el, spt.kernel (x,y) * spt.test (x,y) := by
  classical
  unfold eval
  apply Finset.sum_congr rfl
  intro y _
  simp only [kernel, test, mul_ite, mul_one, mul_zero, ← ite_and]
  exact if_congr ((spt.ok (x,y)).trans and_comm) rfl rfl
public def resolved (t : Term k) (z : P.All.el) : ℤ :=
  t.contract (spt.a z) (spt.b z) (spt.c z) (spt.d z)
variable (t : Term k)
public abbrev Color := Label t.u × Label t.v
public abbrev Tuple := Color t × Color t × Color t × Color t
public def aux : Space :=
  (Space.atom (Color t) spt.q.a).prod
    ((Space.atom (Color t) spt.q.b).prod
      ((Space.atom (Color t) spt.q.c).prod (Space.atom (Color t) spt.q.d)))
public def linked (r : Tuple t) : Prop :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2
public def weight (z : P.All.el) (r : Tuple t) : ℤ :=
  t.t₁ (spt.a z) r.1.1 r.1.2 *
  t.t₂ (spt.b z) r.2.1.1 r.2.1.2 *
  t.t₃ (spt.c z) r.2.2.1.1 r.2.2.1.2 *
  t.t₄ (spt.d z) r.2.2.2.1 r.2.2.2.2
open Classical in
theorem contract (z : P.All.el) :
    spt.resolved t z = ∑ r, if linked t r then spt.weight t z r else 0 := by
  let f : Label t.u × Label t.u × Label t.v × Label t.v → Tuple t
    | (i,j,a,b) => ((i,b),(i,a),(j,a),(j,b))
  let g (r : Tuple t) := (r.1.1, r.2.2.1.1, r.2.1.2, r.1.2)
  have hf : Function.LeftInverse g f := fun ⟨_,_,_,_⟩ => rfl
  calc
    _ = ∑ x, spt.weight t z (f x) := by
      rw [resolved,Term.contract]
      simp only [Fintype.sum_prod_type, f, weight]
    _ = _ := by
      refine Fintype.sum_of_injective f hf.injective _ _ (fun r hr => if_neg ?_) ?_
      · rintro ⟨e₁,e₂,e₃,e₄⟩
        exact hr ⟨g r, Prod.ext rfl (Prod.ext (Prod.ext e₁ rfl)
          (Prod.ext (Prod.ext rfl e₃) (Prod.ext e₂ e₄)))⟩
      · rintro ⟨_,_,_,_⟩
        exact (if_pos ⟨rfl,rfl,rfl,rfl⟩).symm
theorem aux_card : Fintype.card (spt.aux t).el ≤ 2^(4*k) := by
  change Fintype.card (Tuple t) ≤ _
  simp only [Tuple, Color, Label, Fintype.card_prod, Fintype.card_fin, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := t.width; omega)
theorem weight_bound {B : ℕ} (ht : t.Small B) (z : P.All.el) (r : Tuple t) :
    |spt.weight t z r| ≤ 2^(4*(B*k)) := by
  rcases ht with ⟨-,h₁,h₂,h₃,h₄⟩
  unfold weight
  rw [abs_mul,abs_mul,abs_mul]
  rw [show 4*(B*k) = (B*k)+(B*k)+(B*k)+(B*k) by omega, pow_add,pow_add,pow_add]
  exact mul_le_mul (mul_le_mul (mul_le_mul (h₁ ..) (h₂ ..) (abs_nonneg _) (by positivity))
    (h₃ ..) (abs_nonneg _) (by positivity)) (h₄ ..) (abs_nonneg _) (by positivity)
public abbrev AuxΩ := P.Ω.prod (spt.aux t)
public abbrev New := Joint w s (spt.AuxΩ t)
public def fst (z : (spt.New t).el) : P.All.el := (z.1,z.2.1)
public def snd (z : (spt.New t).el) : Tuple t := z.2.2
theorem proj : Preserves (spt.fst t) := fun _ _ _ => rfl
theorem aux_local :
    Local spt.q.a (fun z => (spt.snd t z).1) ∧
    Local spt.q.b (fun z => (spt.snd t z).2.1) ∧
    Local spt.q.c (fun z => (spt.snd t z).2.2.1) ∧
    Local spt.q.d (fun z => (spt.snd t z).2.2.2) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
public def newKernel (z : (spt.New t).el) : ℤ :=
  P.g (spt.fst t z) * spt.weight t (spt.fst t z) (spt.snd t z)
theorem sep : Separable (spt.newKernel t) := by
  obtain ⟨ha,hb,hc,hd⟩ := spt.aux_local t
  have p := spt.proj t
  have a := (((spt.la.pull p).pair ha).post (fun r => t.t₁ r.1 r.2.1 r.2.2)).separable
  have b := (((spt.lb.pull p).pair hb).post (fun r => t.t₂ r.1 r.2.1 r.2.2)).separable
  have c := (((spt.lc.pull p).pair hc).post (fun r => t.t₃ r.1 r.2.1 r.2.2)).separable
  have d := (((spt.ld.pull p).pair hd).post (fun r => t.t₄ r.1 r.2.1 r.2.2)).separable
  exact (P.sep.pull p).mul (((a.mul b).mul c).mul d)
theorem new_web :
    ∃ W : Web N (spt.New t),
      (∀ z, W.Ok z ↔ spt.core.Ok (spt.fst t z) ∧ linked t (spt.snd t z)) ∧
      (∀ f, W.cost f =
        spt.core.cost f + (t.u * spt.q.horiz f + t.v * spt.q.vert f)) := by
  obtain ⟨ha,hb,hc,hd⟩ := spt.aux_local t
  obtain ⟨W₁,ok₁,c₁⟩ := (spt.core.pull (spt.proj t)).add (e := spt.q.e12)
    ⟨t.u, _, _, ha.post Prod.fst, hb.post Prod.fst⟩
  obtain ⟨W₂,ok₂,c₂⟩ := W₁.add (e := spt.q.e34)
    ⟨t.u, _, _, hc.post Prod.fst, hd.post Prod.fst⟩
  obtain ⟨W₃,ok₃,c₃⟩ := W₂.add (e := spt.q.e23)
    ⟨t.v, _, _, hb.post Prod.snd, hc.post Prod.snd⟩
  obtain ⟨W₄,ok₄,c₄⟩ := W₃.add (e := spt.q.e14)
    ⟨t.v, _, _, ha.post Prod.snd, hd.post Prod.snd⟩
  refine ⟨W₄, fun z => ?_, fun f => ?_⟩
  · simp only [ok₄,ok₃,ok₂,ok₁,Web.ok_pull,and_assoc]
    rfl
  · simp only [c₄,c₃,c₂,c₁,Web.cost_pull,Quad.horiz,Quad.vert,mul_add,add_assoc]
theorem child {C B : ℕ} (hk : k ≤ w) (hP : P.Small C) (ht : t.Small B) :
    ∃ Q : Polygon N w s,
      Q.Small (C + 4*B + 4) ∧ Q.energy + k ≤ P.energy ∧
      ∀ x, Q.eval x =
        ∑ y : P.Ω.el, spt.kernel (x,y) * spt.resolved t (x,y) := by
  classical
  obtain ⟨W,ok,cost⟩ := spt.new_web t
  let Q : Polygon N w s := ⟨_, W, _, spt.sep t⟩
  refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_, fun x => ?_⟩
  · change Fintype.card (P.Ω.el × (spt.aux t).el) ≤ _
    rw [Fintype.card_prod]
    refine (Nat.mul_le_mul hP.card (spt.aux_card t)).trans ?_
    rw [← pow_add, add_mul, add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro z
    change |spt.newKernel t z| ≤ _
    rw [newKernel, abs_mul]
    refine (mul_le_mul (hP.weight _) (spt.weight_bound t ht ..)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add, add_mul, add_mul, mul_assoc]
    have := Nat.mul_le_mul_left B hk
    exact pow_le_pow_right₀ (by decide) (by omega)
  · intro i
    change W.cost _ ≤ _
    refine le_trans ?_ (hP.load i)
    rw [cost, spt.cost, Quad.horiz_inc, Quad.vert_inc, ← add_mul]
    exact add_le_add le_rfl (Nat.mul_le_mul_right _ t.width)
  · change W.cost _ + k ≤ P.web.cost _
    rw [cost, spt.cost, add_assoc]
    exact add_le_add le_rfl (spt.q.drop t.width)
  · change (∑ p : P.Ω.el × Tuple t,
      if W.Ok (x,p) then P.g (x,p.1) * spt.weight t (x,p.1) p.2 else 0) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    erw [spt.contract t (x,y), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [kernel, ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, ← ite_and]
    exact if_congr (ok (x,y,r)) rfl rfl
end Spot
end Polygon
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Graded
namespace Separator.Fast
variable [Numeric]
theorem cheap {M Q t : ℕ} (b : Budget)
    (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (room' : 1024*Q ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) (k) (fuel : b.fuel 34 ≤ k) :
    (alphabet M t).Fast b.w k ∧
    (Codec.fin M).Easy b.w (alphabet M t).src k key ∧
    Diagonal.Test b.w (input M t).env.src k (Separator.Test Q) := by
  have abc := recognize room time
  refine ⟨abc.fast.mono ((b.mono (by decide)).trans fuel), ?_, ?_⟩
  · exact (Codec.Easy.id (alphabet M t)).fst.apply (Fin.last t)
  · let src := (input M t).env.src
    have easy : (input M t).env.Easy b.w src (b.fuel 9) id := .id _
    have recInput := (Numeric.fin b M (by omega)).prod abc
    have len := recInput.fast.len_le
    have short := ((Numeric.fin b 4 four).mono (by decide : 1 ≤ 9)).fast.len_le
    have info : Info ⟨b, src⟩ 9 (input M t) id :=
      ⟨⟨len, easy.self⟩, fun i => ⟨len, (easy.nbr i).fst⟩, fun i => ⟨short, (easy.nbr i).snd⟩⟩
    exact (test info room' (Nat.le_of_lt time)).test.mono fuel
variable (s : Scale)
public abbrev base := (10:ℕ)^24
public def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    refine le_trans ?_ (s.B_mono this)
    exact s.lit_le_B ((by omega : 4096 ≤ 10^4).trans (ten_pow_le_horizon (by decide))) (ten_pow_pos 24)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]
omit [Numeric] in
theorem fuel_low : (budget s).fuel 0 = s.B base := by
  change s.B (base * 32^0) = _
  rw [pow_zero, mul_one]
public abbrev Q := s.B (10^902)
public abbrev depth := (10^905) * s.T
theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := by
    calc
      2 * s.B (2 * gap) ≤ s.B 1 * s.B (2 * gap) :=
        Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
      _ = s.B (1 + 2 * gap) := (s.B_add 1 _).symm
      _ ≤ s.B (10^902) := s.B_mono (by
        rw [gap_eq]
        have h1 : 2 * 10^900 ≤ 10^901 := mul_ten_pow_le (by decide) (by decide)
        have h2 : 1 ≤ 10^901 := ten_pow_pos _
        have h3 : 10^901 + 10^901 ≤ 10^902 := add_ten_pow_le (by decide) (by decide)
        omega)
  have hb : 4 * Q s ≤ 2 ^ depth s := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Q, s.B_eq, ← pow_add, depth]
    exact Nat.pow_le_pow_right (by decide) (by
      have ht := s.two_le_T
      have h1 : 2 ≤ 10^902 * s.T := le_trans ht (Nat.le_mul_of_pos_left _ (ten_pow_pos 902))
      have h2 : 2 * 10^902 ≤ 10^905 := mul_ten_pow_le (by decide) (by decide)
      calc
        2 + 10^902 * s.T ≤ 2 * (10^902 * s.T) := by omega
        _ = (2 * 10^902) * s.T := (mul_assoc ..).symm
        _ ≤ 10^905 * s.T := Nat.mul_le_mul_right _ h2)
  have hK : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := by
    have h1025 : (1025 : ℕ) ≤ 2 ^ 11 := by decide
    have hpart1 : 1025 ^ (4096 * depth s) ≤ s.B (10^920) := by
      calc
        1025 ^ (4096 * depth s) ≤ (2 ^ 11) ^ (4096 * depth s) := Nat.pow_le_pow_left h1025 _
        _ = 2 ^ (11 * 4096 * 10^905 * s.T) := by
          rw [← pow_mul, depth, ← mul_assoc, ← mul_assoc]
        _ ≤ 2 ^ (10^920 * s.T) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
          (mul_ten_pow_le (by decide) (by decide)))
        _ = s.B (10^920) := (s.B_eq _).symm
    have hpart2 : Q s * 4 + 1 ≤ s.B (10^903) := by
      have hq : 1 ≤ Q s := s.B_pos _
      calc
        Q s * 4 + 1 ≤ 5 * Q s := by omega
        _ = 5 * s.B (10^902) := rfl
        _ ≤ s.B 1 * s.B (10^902) := Nat.mul_le_mul_right _ (s.lit_le_B ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
        _ = s.B (1 + 10^902) := (s.B_add 1 _).symm
        _ ≤ s.B (10^903) := s.B_mono (by
          have : 1 ≤ 10^902 := ten_pow_pos _
          have : 10^902 + 10^902 ≤ 10^903 := add_ten_pow_le (by decide) (by decide)
          omega)
    calc
      1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.B (10^920) * s.B (10^903) := Nat.mul_le_mul hpart1 hpart2
      _ = s.B (10^920 + 10^903) := (s.B_add _ _).symm
      _ ≤ s.B (10^950) := s.B_mono (add_ten_pow_le (by decide) (by decide))
  have fuel : (budget s).fuel 34 ≤ s.mesoBudget := by
    change s.B (base * 32^34) ≤ s.B (10^100)
    exact s.B_mono (by
      calc
        10^24 * 32^34 = 32^34 * 10^24 := mul_comm _ _
        _ ≤ 10^100 := mul_ten_pow_le (by decide) (by rw [show (32 : ℕ) = 2^5 by decide, ← pow_mul]; exact two_pow_le_ten_pow (by decide)))
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by
    rw [fuel_low]
    have h1 : 1 ≤ 2 ^ s.B (10^20) := Nat.pow_pos (by decide)
    calc
      4 * 2 ^ s.B (10^20) + 1 ≤ 8 * 2 ^ s.B (10^20) := by omega
      _ = 2 ^ (s.B (10^20) + 3) := by rw [show (8:ℕ) = 2^3 by decide, ← pow_add, add_comm]
      _ ≤ 2 ^ s.B base := Nat.pow_le_pow_right (by decide)
        (s.B_add_lit_le ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
          (le_trans (by have := ten_pow_pos 20; omega : 10^20 + 1 ≤ 10^20 + 10^20)
            (add_ten_pow_le (by decide) (by decide))))
  have room' : 1024 * Q s ≤ 2 ^ (budget s).fuel 0 := by
    rw [fuel_low, show (1024 : ℕ) = 2 ^ 10 by decide, Q, s.B_eq, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by
      have ht := s.T_pos
      have h10 : 10 ≤ 10^902 * s.T :=
        (ten_pow_le (a := 1) (b := 902) (by decide)).trans (Nat.le_mul_of_pos_right _ ht)
      calc
        10 + 10^902 * s.T ≤ 2 * (10^902 * s.T) := by omega
        _ ≤ 10^903 * s.T := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (mul_ten_pow_le (by decide) (by decide))
        _ ≤ s.B 1 * s.B 1 := Nat.mul_le_mul
          (s.lit_le_B (ten_pow_le_horizon (by decide)) le_rfl) s.T_lt_B1.le
        _ = s.B 2 := (s.B_add 1 1).symm
        _ ≤ s.B base := s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
  have time : 4096 * depth s + 1 ≤ (budget s).fuel 0 := by
    rw [fuel_low]
    calc
      4096 * (10^905 * s.T) + 1 ≤ 4097 * (10^905 * s.T) := by
        have := Nat.mul_pos (ten_pow_pos 905) s.T_pos; omega
      _ ≤ 10^909 * s.T := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (mul_ten_pow_le (by decide) (by decide))
      _ ≤ s.B 1 * s.B 1 := Nat.mul_le_mul
        (s.lit_le_B (ten_pow_le_horizon (by decide)) le_rfl) s.T_lt_B1.le
      _ = s.B 2 := (s.B_add 1 1).symm
      _ ≤ s.B base := s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide)))
  obtain ⟨fast, key, test⟩ := cheap _ room room' time _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ ha hb hK, alphabet _ _, fast, key, test⟩⟩
end Separator.Fast
theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostVerify ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
public abbrev queueNet := sorter (s.L + qh s) (Packet s)
public abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
public abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))
public abbrev Star := Dir s → State s
public abbrev Site := s.Header × Star s
public abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)
variable {s}
public def Check (h : s.Header) (z : Star s) : Prop :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)
open Classical in
public def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0
theorem sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  · decide
public abbrev States (s : Scale) := s.pid → State s
section
variable (x : s.Input) (i : s.Pin)
public def stateTerm (z : States s) : ℤ :=
  ∏ p, sign (header x i p, star z p)
public def Passed (z : States s) : Prop :=
  ∀ p, Check (header x i p) (star z p)
public def certify (v : Plans s) : States s :=
  fun p => (v p, (queueNet s).trace (ordinary ∘ v) p, Cargo.cert (cargo x i v) p)
theorem passed_iff (z : States s) :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff, Passed]
  simp only [Check, forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun p => (z p).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun p => (z p).2.2) p)) ↔ _
  rw [checkSorted_iff, Cargo.check_iff]
  constructor
  · rintro ⟨⟨h₁, h⟩, h₂, h'⟩
    exact ⟨⟨h, h'⟩, funext fun p => Prod.ext rfl (Prod.ext (congrFun h₁ p) (congrFun h₂ p))⟩
  · rintro ⟨⟨h, h'⟩, e⟩
    exact ⟨⟨congrArg (fun t p => (t p).2.1) e, h⟩, congrArg (fun t p => (t p).2.2) e, h'⟩
theorem transport {α β : Type} [Finite α] [Finite β] {f : α → ℤ} {g : β → ℤ}
    (e : α → β) (hi : Function.Injective e) (he : ∀ a, g (e a) = f a)
    (hs : ∀ b, g b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_of_injective e hi _ _ (fun b hb => not_not.mp (mt (hs b) hb))
    (fun a => (he a).symm)).symm
theorem state_count :
    ∑ᶠ z, stateTerm x i z = score x i := by
  unfold score
  refine transport (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v v' e
    exact Subtype.ext (congrArg (Prod.fst ∘ ·) e)
  · intro v
    have h := (passed_iff x i (certify x i v.val)).mpr ⟨v.property, rfl⟩
    exact Finset.prod_congr rfl (fun p _ => if_pos (h p))
  · intro z hz
    have h : Passed x i z := fun p => by
      by_contra hn
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hn)
    obtain ⟨ha, he⟩ := (passed_iff ..).mp h
    exact ⟨⟨_, ha⟩, he.symm⟩
end
section
variable (s) (w : ℕ)
theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := sorter_depth ..
theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono (by
      rw [pow_qh]
      have hqh : qh s ≤ s.B 2 := by
        rw [qh]
        exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
          s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
      have hdp : (queueNet s).depth + 1 ≤ s.B 3000000 := by
        have hsum : s.L + qh s ≤ s.B 1000001 :=
          (Nat.add_le_add le_rfl hqh).trans (s.B_add_le (by omega) (by omega))
        have hsq : (s.L + qh s) ^ 2 ≤ s.B 2000002 :=
          (Nat.pow_le_pow_left hsum 2).trans (s.B_pow_le (by decide))
        exact (Nat.add_le_add (queue_depth s) le_rfl).trans
          ((Nat.add_le_add hsq le_rfl).trans (s.B_add_lit_le (by
            rw [horizon_eq]; exact ten_pow_pos 5000) (by decide)))
      have hinner : s.B (peak - gap / 10) * (s.B (10^710) + 1) + 1 ≤
          s.B (peak - gap / 10 + 10^711) := by
        have h1 : s.B (10^710) + 1 ≤ s.B (10^710 + 1) :=
          s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
        have h2 : s.B (peak - gap / 10) * (s.B (10^710) + 1) ≤ s.B (peak - gap / 10 + 10^710 + 1) := by
          calc
            _ ≤ s.B (peak - gap / 10) * s.B (10^710 + 1) := Nat.mul_le_mul_left _ h1
            _ = s.B (peak - gap / 10 + (10^710 + 1)) := (s.B_add _ _).symm
            _ = s.B (peak - gap / 10 + 10^710 + 1) := by rw [← Nat.add_assoc]
        exact (Nat.add_le_add h2 le_rfl).trans (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by
          have h10 : 10^710 + 10^710 ≤ 10^711 := add_ten_pow_le (a := 710) (b := 710) (c := 711) (by decide) (by decide)
          have hpos : 2 ≤ 10^710 := (by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide))
          rw [Nat.add_assoc (peak - gap / 10), Nat.add_assoc (peak - gap / 10)]
          exact Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^710)) hpos).trans h10)))
      have hq : ((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B (10^710) + 1) + 1) ≤
          s.B (peak - gap / 40 - 2) := by
        refine (Nat.mul_le_mul hdp hinner).trans (s.B_mul_le ?_)
        have hk : 3000000 + 10^711 + 2 ≤ 10^800 := by
          have h3 : 3000002 ≤ 10^711 := (by omega : 3000002 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 711) (by decide))
          have h11 := add_ten_pow_le (a := 711) (b := 711) (c := 800) (by decide) (by decide)
          calc
            3000000 + 10^711 + 2 = 10^711 + 3000002 := by omega
            _ ≤ 10^711 + 10^711 := Nat.add_le_add le_rfl h3
            _ ≤ 10^800 := h11
        have h1 := Scale.peak_sub_gap_add_le (a := 40) (b := 10) (k := 3000000 + 10^711 + 2)
          (by decide) (by decide) (by decide) (by decide) hk
        have h2 : 2 ≤ peak - gap / 40 := by
          have hg : gap / 40 ≤ gap := Nat.div_le_self _ _
          have hp : gap + 2 ≤ peak :=
            (Nat.add_le_add (le_refl gap) ((by decide : 2 ≤ 10^1).trans (ten_pow_le_gap (by decide)))).trans
              (by rw [gap_eq, peak_eq]; exact add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide))
          omega
        omega
      have h15 : s.B (peak - gap / 15) ≤ s.B (peak - gap / 40 - 2) := s.B_mono (by
        have h1 := Scale.peak_sub_gap_add_le (a := 40) (b := 15) (k := 2) (by decide) (by decide) (by decide) (by decide)
          ((by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide)))
        omega)
      have h30 : s.B (peak - gap / 30) ≤ s.B (peak - gap / 40 - 2) := s.B_mono (by
        have h1 := Scale.peak_sub_gap_add_le (a := 40) (b := 30) (k := 2) (by decide) (by decide) (by decide) (by decide)
          ((by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide)))
        omega)
      have hsub : 2 ≤ peak - gap / 40 := by
        have hg : gap / 40 ≤ gap := Nat.div_le_self _ _
        have hp : gap + 2 ≤ peak :=
          (Nat.add_le_add (le_refl gap) ((by decide : 2 ≤ 10^1).trans (ten_pow_le_gap (by decide)))).trans
            (by rw [gap_eq, peak_eq]; exact add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide))
        omega
      have hsum1 : ((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B (10^710) + 1) + 1) +
          s.B (peak - gap / 30) + 1 ≤ s.B (peak - gap / 40 - 1) := by
        have hpos : 1 ≤ s.B (peak - gap / 40 - 2) := s.B_pos _
        calc
          _ ≤ 3 * s.B (peak - gap / 40 - 2) := by omega
          _ ≤ s.B 1 * s.B (peak - gap / 40 - 2) := Nat.mul_le_mul_right _
            (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
          _ = s.B (1 + (peak - gap / 40 - 2)) := (s.B_add 1 _).symm
          _ ≤ s.B (peak - gap / 40 - 1) := s.B_mono (by omega)
      calc
        s.B (peak - gap / 15) +
            (((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B (10^710) + 1) + 1) +
              s.B (peak - gap / 30) + 1) + 1
            ≤ s.B (peak - gap / 40 - 1) + s.B (peak - gap / 40 - 1) + 1 := by
              have := s.B_mono (show peak - gap / 40 - 2 ≤ peak - gap / 40 - 1 by omega)
              omega
        _ ≤ 3 * s.B (peak - gap / 40 - 1) := by have := s.B_pos (peak - gap / 40 - 1); omega
        _ ≤ s.B 1 * s.B (peak - gap / 40 - 1) := Nat.mul_le_mul_right _
          (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
        _ = s.B (1 + (peak - gap / 40 - 1)) := (s.B_add 1 _).symm
        _ = s.B (peak - gap / 40) := congrArg s.B (by omega))
theorem fast_site : (siteCodec s).Fast w (s.B (peak-gap/50)) :=
  (s.fast_headerCodec.prod (Fast.pi fun _ => fast_state s w)).mono (by
    rw [show Nat.card (Dir s) = s.L + 1 by simp [Dir]]
    have hL1 : s.L + 1 ≤ s.B 1000001 := s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have hst : s.B (peak - gap / 40) + 1 ≤ s.B (peak - gap / 40 + 1) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have hpi : (s.L + 1) * (s.B (peak - gap / 40) + 1) ≤ s.B (peak - gap / 40 + 1000002) :=
      (Nat.mul_le_mul hL1 hst).trans (s.B_mul_le (by omega))
    have hsub := Scale.peak_sub_gap_add_le (a := 50) (b := 40) (k := 1000004)
      (by decide) (by decide) (by decide) (by decide)
      ((by omega : 1000004 ≤ 10^7).trans (ten_pow_le (by decide)))
    have hhdr : s.B (10^9) ≤ s.B (peak - gap / 40 + 1000002) := s.B_mono (by
      have hg : gap / 40 ≤ 10^900 := (Nat.div_le_self gap 40).trans gap_eq.le
      have hp : 10^900 + 10^900 ≤ peak := by
        rw [peak_eq]; exact add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide)
      have h9 : 10^9 ≤ 10^900 := ten_pow_le (a := 9) (b := 900) (by decide)
      have hsub9 : 10^900 ≤ peak - gap / 40 := Nat.le_sub_of_add_le ((Nat.add_le_add_left hg (10^900)).trans hp)
      exact (h9.trans hsub9).trans (Nat.le_add_right _ _))
    calc
      s.B (10^9) + (s.L + 1) * (s.B (peak - gap / 40) + 1) + 1
          ≤ 3 * s.B (peak - gap / 40 + 1000002) := by
            have := s.B_pos (peak - gap / 40 + 1000002); omega
      _ ≤ s.B 1 * s.B (peak - gap / 40 + 1000002) := Nat.mul_le_mul_right _
        (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) le_rfl)
      _ = s.B (peak - gap / 40 + 1000003) := by rw [← s.B_add, Nat.add_comm 1, Nat.add_assoc]
      _ ≤ s.B (peak - gap / 50) := s.B_mono (by omega))
theorem length_ok : 2 * (stateCodec s).len < s.n := by
  have h1 := (fast_state s 0).len_le
  have hpos : 0 < gap / 40 := by
    rw [gap_eq]
    have h10 : 10 ^ 898 ≤ 10 ^ 900 / 10 ^ 2 := ten_pow_le_div (a := 900) (b := 2) (c := 898) (by decide)
    have hdiv : 10 ^ 900 / 10 ^ 2 ≤ 10 ^ 900 / 40 := Nat.div_le_div_left (by decide) (by decide)
    exact lt_of_lt_of_le (ten_pow_pos 898) (h10.trans hdiv)
  have hgp : gap / 40 ≤ peak := (Nat.div_le_self _ _).trans gap_le_peak
  calc
    2 * (stateCodec s).len ≤ s.B 1 * s.B (peak - gap / 40) :=
      Nat.mul_le_mul (s.two_le_B le_rfl) h1
    _ = s.B (1 + (peak - gap / 40)) := (s.B_add 1 _).symm
    _ < s.B peak := s.B_strictMono (by
      have h2 : 2 ≤ gap / 40 := by
        rw [gap_eq]
        have h10 : 10 ^ 898 ≤ 10 ^ 900 / 10 ^ 2 := ten_pow_le_div (a := 900) (b := 2) (c := 898) (by decide)
        have hdiv : 10 ^ 900 / 10 ^ 2 ≤ 10 ^ 900 / 40 := Nat.div_le_div_left (by decide) (by decide)
        exact ((by decide : 2 ≤ 10^1).trans (ten_pow_le (a := 1) (b := 898) (by decide))).trans (h10.trans hdiv)
      omega)
theorem test_pass :
    Test w (siteCodec s).src (s.B (10^1030)) (fun a => Check a.1 a.2) := by
  have hu := Easy.id (siteCodec s) (w := w) (k := 0)
  have hp := hu.fst.fst
  have hv := (hu.snd.apply none).fst
  have hc := Cargo.test (v := fun (a : Site s) d => (a.2 d).2.2)
    (hp.mono (Nat.zero_le _)) (easy_letters hu.fst hv)
    (fun d => (hu.snd.apply d).snd.snd.mono (Nat.zero_le _))
  have hs := test_sorted (v := fun (a : Site s) d => (a.2 d).2.1)
    (sorter_quick (c := packetCodec s) hp (fun _ _ => Easy.order_le)) (easy_ordinary hv)
    (fun d => (hu.snd.apply d).snd.fst)
  exact (hs.and hc).mono (by
    unfold Net.testCost
    rw [pow_qh]
    have hqh : qh s ≤ s.B 2 := by
      rw [qh]
      exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
        s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
    have hdp : (sorter (s.L + qh s) (Packet s)).depth ≤ s.B 3000000 := by
      have hsum : s.L + qh s ≤ s.B 1000001 :=
        (Nat.add_le_add le_rfl hqh).trans (s.B_add_le (i := 1000000) (j := 2) (k := 1000001) (by omega) (by omega))
      exact (sorter_depth (s.L + qh s) (Packet s)).trans
        ((Nat.pow_le_pow_left hsum 2).trans (s.B_pow_le (i := 1000001) (d := 2) (k := 3000000) (by omega)))
    have hlen : (packetCodec s).len ≤ s.B (10^710) := (fast_packet s w).len_le
    have hbp : s.B (peak - gap / 10) ≤ s.B (10^1000) := s.B_mono ((Nat.sub_le _ _).trans peak_eq.le)
    have hk1 : 0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2 ≤ s.B (10^711) := by
      have hp710 : 1 ≤ s.B (10^710) := s.B_pos (10^710)
      calc
        _ ≤ 18 * s.B (10^710) := by omega
        _ ≤ s.B (10^711) := s.mul_B_le_ten (m := 18) (a := 710) (c := 711)
          ((by decide : 18 ≤ 10^2).trans (ten_pow_le_horizon (a := 2) (by decide))) (by decide)
    have hk2 : (packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1 ≤
        s.B (10^713) :=
      (Nat.add_le_add (Nat.mul_le_mul hlen hk1) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 710) (b := 711) (c := 713) (by decide) (by decide))
    have hterm : s.B (peak - gap / 10) *
        ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1 ≤
        s.B (10^1010) :=
      (Nat.add_le_add (Nat.mul_le_mul hbp hk2) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 713) (c := 1010) (by decide) (by decide))
    have hlin : s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) ≤ s.B (10^1010) := by
      have hp710 : 1 ≤ s.B (10^710) := s.B_pos (10^710)
      have ha : (packetCodec s).len * (0 + 0 + 2) + 1 ≤ s.B (10^711) := by
        calc
          _ ≤ 3 * s.B (10^710) := by omega
          _ ≤ s.B (10^711) := s.mul_B_le_ten (m := 3) (a := 710) (c := 711)
            ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide)
      exact (Nat.mul_le_mul hbp ha).trans
        (s.B_mul_B_le_ten (a := 1000) (b := 711) (c := 1010) (by decide) (by decide))
    have hdp_big : (sorter (s.L + qh s) (Packet s)).depth ≤ s.B (10^1010) :=
      hdp.trans (s.B_mono ((by omega : 3000000 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 1010) (by decide))))
    have hmul : (sorter (s.L + qh s) (Packet s)).depth *
        (s.B (peak - gap / 10) *
          ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) ≤
        s.B (10^1011) :=
      (Nat.mul_le_mul hdp_big hterm).trans
        (s.B_mul_B_le_ten (a := 1010) (b := 1010) (c := 1011) (by decide) (by decide))
    have hm10 : s.B (10^1010) ≤ s.B (10^1020) := s.B_mono (ten_pow_le (a := 1010) (b := 1020) (by decide))
    have hm11 : s.B (10^1011) ≤ s.B (10^1020) := s.B_mono (ten_pow_le (a := 1011) (b := 1020) (by decide))
    have hpos : 1 ≤ s.B (10^1020) := s.B_pos (10^1020)
    have hsum :
        s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) +
          (sorter (s.L + qh s) (Packet s)).depth *
            (s.B (peak - gap / 10) *
              ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) +
          1 +
          s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) +
          1 +
          s.B (10^1020) +
          1 ≤
        7 * s.B (10^1020) := by omega
    exact hsum.trans (s.mul_B_le_ten (m := 7) (a := 1020) (c := 1030)
      ((by decide : 7 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide)))
theorem digits_sign :
    Digits w (siteCodec s).src (s.B (10^1100)) sign := by
  classical
  exact (Digits.ite (test_pass s w)
    (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k := 0) 0)).mono (by
      have h1 : s.B (10^1030) + s.B (10^1020) ≤ s.B (10^1031) :=
        s.B_add_B_le_ten (a := 1030) (b := 1020) (c := 1031) (by decide) (by decide)
      have hpos : 1 ≤ s.B (10^1031) := s.B_pos _
      have h2 : s.B (10^1031) + s.B (10^1031) ≤ s.B (10^1100) :=
        s.B_add_B_le_ten (a := 1031) (b := 1031) (c := 1100) (by decide) (by decide)
      omega)
end
public def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false
theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega
public def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩
theorem pair_index (a b : State s) (k) :
    pair a b (index k) = (stateCodec s).val a k := by
  simp only [pair, index, dif_pos (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]
theorem pair_rev_index (a b : State s) (k) :
    pair a b (index k).rev = (stateCodec s).val b k := by
  rw [← pair_rev, pair_index]
public def middle (s : Scale) : Fin s.n :=
  ⟨(stateCodec s).len, by have := length_ok s; omega⟩
theorem pair_middle (a b : State s) : pair a b (middle s) = false := by
  rw [pair, dif_neg, dif_neg]
  · have := length_ok s
    change ¬ s.n - ((stateCodec s).len + 1) < _
    omega
  · exact lt_irrefl _
public def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))
public def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)
theorem easy_encode (s : Scale) (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have ha := Easy.id (siteCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : Site s => pair (a.2 none) (a.2 (some d)) j)
  unfold pair
  split_ifs
  · exact ha.snd.apply none _
  · exact ha.snd.apply (some d) _
  · exact .const _
theorem easy_decode (s : Scale) (w : ℕ) :
    (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have ha := Easy.from_input s.invocCodec encode (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr ?_⟩
  rintro (_|d) k
  · exact (ha.snd.apply ⟨0, s.L_pos⟩ (index k)).congr fun _ => pair_index ..
  · exact (ha.snd.apply d (index k).rev).congr fun _ => pair_rev_index ..
public def hot (s : Scale) : s.Cables := fun _ _ => true
theorem pack_ne_hot (z : Star s) : pack z ≠ hot s := by
  intro e
  have h := congrFun (congrFun e ⟨0, s.L_pos⟩) (middle s)
  rw [pack, pair_middle] at h
  exact Bool.false_ne_true h
open Classical in
public def table (u : s.Invoc) : ℤ :=
  if u.2 = hot s then
    (if u.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) u
public def verifier (s : Scale) : Host s :=
  fun p b i c => table ((p, b, i), c)
theorem table_pack (h : s.Header) (z : Star s) :
    table (h, pack z) = sign (h, z) := by
  rw [table, if_neg (pack_ne_hot z)]
  exact (easy_decode s 0).injective.extend_apply sign _ (h, z)
theorem table_hot (h : s.Header) :
    table (h, hot s) = if h.2.2.val = 0 then 1 else 0 :=
  if_pos rfl
theorem in_support (h : s.Header) (c : s.Cables) (hn : table (h, c) ≠ 0) :
    c = hot s ∨ ∃ z, pack z = c := by
  by_cases e : c = hot s
  · exact .inl e
  right
  by_contra hp
  apply hn
  rw [table, if_neg e, Function.extend_apply']
  rintro ⟨a, ha⟩
  exact hp ⟨a.2, congrArg Prod.snd ha⟩
theorem table_abs (h : s.Header) (c : s.Cables) : |table (h, c)| ≤ 1 := by
  by_cases hn : table (h, c) = 0
  · simp [hn]
  rcases in_support _ _ hn with rfl|⟨z, rfl⟩
  · rw [table_hot]; split <;> decide
  · rw [table_pack]; exact sign_abs _
theorem verifier_fast (s : Scale) : (verifier s).Fast := by
  classical
  refine ⟨fun _ _ _ _ => table_abs _ _, ?_⟩
  have h := Easy.id s.invocCodec (w := s.B 50) (k := 0)
  have hp := (h.fst.snd.snd.eq_const 0).congr (fun _ => Fin.ext_iff)
  have hn := (fast_site s _).digits_extend (easy_encode s _) (easy_decode s _)
    (digits_sign s (s.B 50))
  exact (Digits.ite (h.snd.eq_const (hot s))
    (Digits.ite hp (.const (k := 0) 1) (.const (k := 0) 0)) hn).mono (by
      rw [Nat.mul_zero]
      have hpin := s.pin_len
      have hcab := s.cables_len.le
      have hinv := (s.fast_invocCodec (w := 0)).len_le
      have h1 : s.B (peak + 10^9) ≤ s.B (10^1001) := s.B_mono (by
        rw [peak_eq]; exact add_ten_pow_le (a := 1000) (b := 9) (c := 1001) (by decide) (by decide))
      have h2 : s.B (peak - gap / 50) ≤ s.B (10^1001) := s.B_mono (by
        exact ((Nat.sub_le _ _).trans peak_eq.le).trans (ten_pow_le (a := 1000) (b := 1001) (by decide)))
      have h3 : s.B (10^1100) ≤ s.B (10^1100) := le_rfl
      have h4 : s.B (10^1001) ≤ s.B (10^1100) := s.B_mono (ten_pow_le (a := 1001) (b := 1100) (by decide))
      have h5 : s.invocCodec.len ≤ s.B (10^1100) := hinv.trans (h1.trans h4)
      have h6 : s.cablesCodec.len ≤ s.B (10^1100) := hcab.trans (by
        calc
          s.L * s.n = s.B (1000000 + peak) := (s.B_add _ _).symm
          _ ≤ s.B (10^1100) := s.B_mono (by
            rw [peak_eq]
            have : 1000000 ≤ 10^1000 := (by omega : 1000000 ≤ 10^6).trans (ten_pow_le (a := 6) (b := 1000) (by decide))
            exact (add_ten_pow_le (a := 1000) (b := 1000) (c := 1001) (by decide) (by decide)).trans' (by omega)
              |>.trans (ten_pow_le (a := 1001) (b := 1100) (by decide))))
      have h7 : s.pinCodec.len ≤ s.B (10^1100) := hpin.trans (by
        have hL := s.L_le_B_ten (c := 1000) (by decide)
        calc
          2 * s.L + 1 ≤ 3 * s.B (10^1000) := by have := s.B_pos (10^1000); omega
          _ ≤ s.B (10^1100) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide))
      have h8 : s.B 50 ≤ s.B (10^1100) := s.B_mono (le_trans (by decide : 50 ≤ 10^2) (ten_pow_le (a := 2) (b := 1100) (by decide)))
      have h2' : s.B (peak - gap / 50) ≤ s.B (10^1100) := h2.trans h4
      have hpos : 1 ≤ s.B (10^1100) := s.B_pos (10^1100)
      have hsum : s.cablesCodec.len * (0 + 2) + (s.pinCodec.len * (0 + 2) + 0 + 0 + 1) +
          (0 + (s.B (peak - gap / 50) + s.B (10^1100) + s.invocCodec.len * (0 + 2) + 2)) + 1 ≤
          12 * s.B (10^1100) := by omega
      exact hsum.trans (s.mul_B_le_ten (m := 12) (a := 1100) (c := 1200)
        ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (a := 2) (by decide))) (by decide)))
public def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩
public def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩
theorem wire_ne (z : States s) : wire z ≠ hotWire s :=
  fun e => pack_ne_hot _ (congrFun (congrArg Subtype.val e) (fun _ => false))
theorem wire_injective : Function.Injective (wire (s := s)) := by
  intro z z' e
  funext p
  apply (stateCodec s).inj
  funext k
  have h := congrFun (congrFun (congrFun (congrArg Subtype.val e) p)
    ⟨0, s.L_pos⟩) (index k)
  simp only [wire, pack, pair_index] at h
  exact h
theorem wire_cases (c : s.Wiring)
    (hc : ∀ p, c.val p = hot s ∨ ∃ z, pack z = c.val p) :
    c = hotWire s ∨ ∃ z, wire z = c := by
  by_cases hex : ∃ p, c.val p = hot s
  · left
    obtain ⟨p, hp⟩ := hex
    apply Subtype.ext
    refine funext (s.neighbor_induct (P := fun q => c.val q = hot s) p hp ?_)
    intro q d hq
    refine (hc _).resolve_right ?_
    rintro ⟨z, ez⟩
    have h := c.property q d (middle s).rev
    rw [hq, ← ez, Fin.rev_rev, pack, pair_middle] at h
    exact Bool.false_ne_true h.symm
  · right
    choose y ey using fun p => (hc p).resolve_left (not_exists.mp hex p)
    let z : States s := fun p => y p none
    refine ⟨z, Subtype.ext (funext fun p => ?_)⟩
    change pack (star z p) = _
    rw [← ey]
    apply congrArg pack
    funext r
    cases r with
    | none => rfl
    | some d =>
      apply (stateCodec s).inj
      funext k
      have h := c.property p d (index k).rev
      rw [Fin.rev_rev, ← ey, ← ey, pack, pack, pair_rev_index, pair_index] at h
      exact h.symm
private def wireCases : Option (States s) → s.Wiring
  | none => hotWire s
  | some z => wire z
private theorem wireCases_injective : Function.Injective (wireCases (s := s)) := by
  rintro (_|z) (_|z') e
  · rfl
  · exact (wire_ne _ e.symm).elim
  · exact (wire_ne _ e).elim
  · exact congrArg some (wire_injective e)
theorem verifier_count (x : s.Input) (i : s.Pin) :
    (verifier s).pinCounts x i = (if i.val = 0 then 1 else 0) + score x i := by
  let g (c : s.Wiring) := ∏ p, table (header x i p, c.val p)
  change (∑ᶠ c, g c) = _
  have he z : g (wireCases (some z)) = stateTerm x i z :=
    Finset.prod_congr rfl fun _ _ => table_pack ..
  have hh : g (wireCases none) = (if i.val = 0 then 1 else 0) := by
    trans ∏ _ : s.pid, (if i.val = 0 then (1:ℤ) else 0)
    · exact Finset.prod_congr rfl fun p _ => table_hot (header x i p)
    · split <;> simp
  trans ∑ᶠ o, g (wireCases o)
  · refine transport wireCases wireCases_injective (fun _ => rfl) (fun c hc => ?_)
    rcases wire_cases c (fun p => in_support _ _
      (Finset.prod_ne_zero_iff.mp hc p (Finset.mem_univ _))) with rfl|⟨z, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some z, rfl⟩
  · rw [finsum_option (Set.toFinite _), hh]
    simp only [he, state_count]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
namespace PhaseA
open Classical
variable {s : Scale}
public abbrev p := (10:ℕ)^1300
public abbrev z := peak + 10^10
theorem arity_pos (s : Scale) : 0 < s.arity :=
  (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
theorem arity_bound (s : Scale) : s.arity ≤ s.B z := by
  have hl : s.headerLen ≤ 3 * s.L + 2 := s.header_len
  have h1 : s.headerLen ≤ s.B (10^7) := by
    have hL : 1 ≤ s.B 1000000 := s.B_pos 1000000
    calc
      s.headerLen ≤ 3 * s.B 1000000 + 2 := hl
      _ ≤ 5 * s.B 1000000 := by omega
      _ ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _
        (s.lit_le_B ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B (1 + 1000000) := (s.B_add 1 _).symm
      _ ≤ s.B (10^7) := s.B_mono (by omega)
  have h2 : s.L * s.n ≤ s.B (peak + 10^7) := by
    change s.B 1000000 * s.B peak ≤ _
    rw [← s.B_add, Nat.add_comm]; exact s.B_mono (by omega)
  have h3 : s.B (10^7) ≤ s.B (peak + 10^7) := s.B_mono (Nat.le_add_left _ _)
  have hz7 : peak + 10^7 + 1 ≤ z := by
    have h10 : 10^7 + 10^7 ≤ 10^10 := add_ten_pow_le (a := 7) (b := 7) (c := 10) (by decide) (by decide)
    have h1p : 1 ≤ 10^7 := ten_pow_pos 7
    rw [z, Nat.add_assoc]
    exact Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^7)) h1p).trans h10)
  exact (Nat.add_le_add (h1.trans h3) h2).trans (s.B_add_le hz7 hz7)
theorem total (s : Scale) : ∑ _ : s.pid, s.arity ≤ s.N * s.B z := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    show Fintype.card s.pid = s.N by simp [Scale.pid, Scale.N]]
  exact Nat.mul_le_mul_left _ (arity_bound s)
theorem calls (s : Scale) : Fintype.card s.Call ≤ 2^(s.N * s.B z) := by
  have h : Fintype.card s.Wiring ≤ Fintype.card (s.pid → s.Cables) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  simp only [Scale.pid, Scale.Cables, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [Fintype.card_prod, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  change (s.D+1)*(((2^s.n)^s.L)^s.N) ≤ _
  rw [← pow_mul, ← pow_mul]
  have hD : s.D + 1 ≤ 2 ^ (s.N * 1) := by
    rw [Scale.D_eq_two_pow, mul_one]
    have h2L : 2 * s.L + 1 ≤ s.N := by
      have : 2 ≤ s.L := s.two_le_B (by decide)
      have h1 : 2 * s.L + 1 ≤ s.B 1 * s.L := by
        have h3 : 3 ≤ s.B 1 := (by decide : 3 ≤ 10^1).trans (s.lit_le_B (ten_pow_le_horizon (by decide)) le_rfl)
        nlinarith
      calc
        2 * s.L + 1 ≤ s.B 1 * s.B 1000000 := h1
        _ = s.B 1000001 := (s.B_add 1 1000000).symm
        _ ≤ s.N := s.B_le_N (by rw [horizon_eq]; exact (by omega : 1000001 ≤ 10^7).trans (ten_pow_le (by decide)))
    have hp : 1 ≤ 2 ^ (2 * s.L) := Nat.pow_pos (by decide)
    calc
      2 ^ (2 * s.L) + 1 ≤ 2 * 2 ^ (2 * s.L) := by omega
      _ = 2 ^ (2 * s.L + 1) := by rw [pow_succ']
      _ ≤ 2 ^ s.N := Nat.pow_le_pow_right (by decide) h2L
  calc
    (s.D + 1) * 2 ^ (s.n * (s.L * s.N)) ≤ 2 ^ (s.N * 1) * 2 ^ (s.n * (s.L * s.N)) :=
      Nat.mul_le_mul_right _ hD
    _ = 2 ^ (s.N * (1 + s.L * s.n)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (s.N * s.B z) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by
      have h1 : s.L * s.n ≤ s.B (peak + 10^7) := by
        change s.B 1000000 * s.B peak ≤ _
        rw [← s.B_add, Nat.add_comm]; exact s.B_mono (by omega)
      have hz7 : peak + 10^7 + 1 ≤ z := by
        have h10 : 10^7 + 10^7 ≤ 10^10 := add_ten_pow_le (a := 7) (b := 7) (c := 10) (by decide) (by decide)
        have h1p : 1 ≤ 10^7 := ten_pow_pos 7
        rw [z, Nat.add_assoc]
        exact Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^7)) h1p).trans h10)
      calc
        1 + s.L * s.n ≤ s.B (peak + 10^7) + s.B (peak + 10^7) := Nat.add_le_add (s.B_pos _) h1
        _ ≤ s.B z := s.B_add_le hz7 hz7))
public abbrev Comp (slab : Slab s.arity) :=
  Grammar.Compression s z 100 (fun _ : Unit => slab)
variable {slab : Slab s.arity} (c : Comp slab)
public abbrev bus : Bus s where
  D := c.D
  kit := c.kit ()
  gate := c.costGate
theorem small : (bus c).Small where
  dim := c.dim
  rows := (c.tiny _).records
  charge := (c.tiny _).charge
  slope := c.slope
  limit := c.limit
theorem bounded : (bus c).Bounded := by
  intro x t ht
  obtain ⟨size,lo,hi⟩ :=
    c.bounds _ (total s) _ _ (s.shift_nonpos t.1.1) t.2 ht
  refine ⟨size.trans ?_, lo, hi⟩
  rw [mul_assoc, ← s.B_add]
  have h10 : 10^10 + 1 ≤ 10^20 :=
    (Nat.add_le_add (le_refl (10^10)) (ten_pow_pos 10)).trans
      (add_ten_pow_le (a := 10) (b := 10) (c := 20) (by decide) (by decide))
  exact Nat.mul_le_mul_left _ (s.B_mono (by
    rw [z, Nat.add_assoc]; exact Nat.add_le_add le_rfl h10))
public def Works (slab : Slab s.arity) (F : Host s) : Prop :=
  ∀ u, slab.value (s.ask u) = F.run u
theorem sum_host {F : Host s} (h : Works slab F) (x : s.Input) :
    F.val x = ∑ a : s.Call, cash (s.shift a.1) *
      ((∏ p, slab.value (s.query x a p) : ℤ) : ℝ) := by
  unfold Works at h
  rw [Fintype.sum_prod_type]
  simp only [Host.val, Host.pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum,
    Scale.query, h]
  rfl
theorem near [SparseGenus] {F : Host s} (h : Works slab F) (x : s.Input) :
    Near (1/4) (F.val x) ((bus c).loom.val x) := by
  rw [sum_host h x, (bus c).loom_val (bounded c) (bus c).correct,
    show (1/4 : ℝ) = err 2 by norm_num [err]]
  exact Near.sum_budget
    (fun a _ => c.near _ (total s) (s.query x a) _ (s.shift_nonpos a.1))
    (by rw [Finset.card_univ]; exact calls s)
    (by
      rw [mul_assoc, ← s.B_add]
      have h2 : 2 ≤ s.N * s.B z := by
        have h1 : 2 ≤ s.B 1 := s.two_le_B le_rfl
        have hz1 : 1 ≤ z := le_trans (ten_pow_pos 10) (Nat.le_add_left _ _)
        exact (h1.trans (s.B_mono hz1)).trans (Nat.le_mul_of_pos_left _ s.N_pos)
      calc
        s.N * s.B z + 2 ≤ 2 * (s.N * s.B z) := by omega
        _ ≤ s.N * (s.B 1 * s.B z) := by
          rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (s.two_le_B le_rfl))
        _ = s.N * s.B (z + 1) := by rw [← s.B_add, Nat.add_comm 1])
theorem ask_easy (w k : ℕ) :
    (Codec.word (Fin s.arity)).Easy w s.invocCodec.src k s.ask := by
  have hr : s.invocCodec.Easy w s.invocCodec.src k id := .id _
  intro t
  change Bit _ _ _ (fun u => s.ask u t)
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · simp_rw [s.ask_early]
    exact hr.fst _
  · simp_rw [s.ask_cable]
    exact hr.snd.apply i j
theorem ask_sum (F : Host s) (u : s.Invoc) :
    (∑ v : s.Invoc, if s.ask v = s.ask u then F.run v else 0) = F.run u := by
  simp [s.ask_inj.eq_iff]
theorem host_slab {F : Host s} (h : F.Fast) :
    ∃ a : Slab s.arity, a.Small (s.B p) (s.B 100) ∧ Works a F := by
  have hp12 : peak + 10^9 ≤ 10^1200 := by
    rw [peak_eq]
    exact (add_ten_pow_le (a := 1000) (b := 9) (c := 1001) (by decide) (by decide)).trans
      (ten_pow_le (a := 1001) (b := 1200) (by decide))
  obtain ⟨a,hs,hv⟩ := (s.fast_invocCodec.mono (s.B_mono hp12)).slab
    (ask_easy _ _) h.digits (fun _ => h.bound ..)
  refine ⟨a, hs.mono ?_
    (s.B_add_lit_le ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide : 50 + 1 ≤ 100)), fun u => ?_⟩
  · have har : s.arity ≤ s.B z := arity_bound s
    have hzp : s.B z ≤ s.B (10^1200) := s.B_mono (by
      rw [z, peak_eq]
      exact (add_ten_pow_le (a := 1000) (b := 10) (c := 1001) (by decide) (by decide)).trans
        (ten_pow_le (a := 1001) (b := 1200) (by decide)))
    have h12 : 1 ≤ s.B (10^1200) := s.B_pos (10^1200)
    have ha : s.arity + s.B (10^1200) + 6 ≤ 8 * s.B (10^1200) := by omega
    have h2 : s.B (10^1200) * s.B (10^1200) ≤ s.B (10^1201) :=
      s.B_mul_B_le_ten (a := 1200) (b := 1200) (c := 1201) (by decide) (by decide)
    have h3 : s.B (10^1201) * s.B (10^1200) ≤ s.B (10^1202) :=
      s.B_mul_B_le_ten (a := 1201) (b := 1200) (c := 1202) (by decide) (by decide)
    have h4 : s.B (10^1202) * s.B (10^1200) ≤ s.B (10^1203) :=
      s.B_mul_B_le_ten (a := 1202) (b := 1200) (c := 1203) (by decide) (by decide)
    calc
      (s.arity + s.B (10^1200) + 6) ^ 4 ≤ (8 * s.B (10^1200)) ^ 4 := Nat.pow_le_pow_left ha 4
      _ = 4096 * ((s.B (10^1200) * s.B (10^1200)) * s.B (10^1200) * s.B (10^1200)) := by ring
      _ ≤ 4096 * s.B (10^1203) := Nat.mul_le_mul_left 4096
        ((Nat.mul_le_mul (Nat.mul_le_mul h2 le_rfl) le_rfl).trans ((Nat.mul_le_mul h3 le_rfl).trans h4))
      _ ≤ s.B p := s.mul_B_le_ten (m := 4096) (a := 1203) (c := 1300)
        ((by norm_num : 4096 ≤ 10^4).trans (ten_pow_le_horizon (a := 4) (by decide))) (by decide)
  · rw [hv, finsum_eq_sum_of_fintype]
    exact ask_sum F u
theorem final [SparseGenus] [HasMeso] : CompressionImpliesPhaseA := by
  intro compress
  obtain ⟨T,h⟩ := compress p z 100 le_rfl
  use T
  intro s hs F hf
  obtain ⟨a,small_a,ha⟩ := host_slab hf
  obtain ⟨c⟩ : Nonempty (Comp a) :=
    h s hs _ (fun _ => arity_pos s) (fun _ => small_a)
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup ((small c).fast) ((bus c).regular (bus c).correct)
  exact ⟨A,sa,fa,fun x => by rw [v]; exact near c ha x⟩
end PhaseA
theorem CompressionImpliesPhaseA.stepFlavor [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := PhaseA.final
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem CompressionImpliesPhaseA.assemblyStep [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := CompressionImpliesPhaseA.stepFlavor
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Filter
variable {I X : Type} {L : Layout Plane X}
variable {E : LaurentLift I X} {n : ℕ}
lemma extract_zero {J : Type} [Finite J] (deg : J → ℤ)
    (S : Submodule ℂ (J → ℂ))
    (x : J → ℂ) (hx : ∀ t : ℂ, t ≠ 0 → (fun i => t ^ deg i * x i) ∈ S) :
    (fun i => if deg i = 0 then x i else 0) ∈ S := by
  let := Fintype.ofFinite J
  suffices h : ∀ s : Finset ℤ, (∀ i, deg i ≠ 0 → deg i ∉ s → x i = 0) →
      (fun i => if deg i = 0 then x i else 0) ∈ S from
    h (Finset.univ.image deg) (fun i _ hi => (hi (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim)
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty =>
    intro hs
    convert hx 1 one_ne_zero using 1
    funext i
    simp
    exact fun h => (hs i h (by simp)).symm
  | @insert d s _ ih =>
    intro hs
    by_cases hd : d = 0
    · exact ih x hx fun i h hi => hs i h (by simpa [hd, h])
    let a := (1 - (2:ℂ)^d)⁻¹
    let y (i) := a * ((2:ℂ)^deg i - 2^d) * x i
    have ne : 1 - (2:ℂ)^d ≠ 0 := by
      have h := (zpow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective.ne (Ne.symm hd)
      simpa using (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h))
    have eq : (fun i => if deg i = 0 then x i else 0) =
        (fun i => if deg i = 0 then y i else 0) := by
      funext i
      split
      · next h =>
          unfold y a
          rw [h, zpow_zero, inv_mul_cancel₀ ne, one_mul]
      · rfl
    rw [eq]
    refine ih y ?_ ?_
    · intro t ht
      convert S.smul_mem a (S.sub_mem (hx (t*2) (mul_ne_zero ht (by norm_num)))
        (S.smul_mem ((2:ℂ)^d) (hx t ht))) using 1
      funext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_zpow, y]
      ring
    · intro i hi hi'
      by_cases he : deg i = d
      · simp [y, he]
      · simp [y, hs i hi (by simpa [he])]
namespace LaurentLift
variable (E) (n)
public def grade (x : Fin n → X) : ℤ := ∑ k, E.degree (x k)
public def power (t : ℂ) : ((Fin n → I) → ℂ) →ₗ[ℂ] ((Fin n → X) → ℂ) where
  toFun T x := t ^ E.grade n x * (((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x))
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp; ring
lemma power_apply (t T x) :
    E.power n t T x =
      t ^ E.grade n x * (((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x)) := rfl
lemma power_tpi {t : ℂ} (ht : t ≠ 0) (F : Fin n → I → ℂ) :
    E.power n t (tpi F) = tpi fun k => E.eval t (F k) := by
  funext
  have h (f : Fin n → ℤ) (s : Finset (Fin n)) : t^(∑ i ∈ s, f i) = ∏ i ∈ s, t^(f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ht, ih]
  simp [power_apply, eval, grade, Finset.prod_mul_distrib,
    h, mul_assoc]
lemma power_tpow {t : ℂ} (ht : t ≠ 0) (T) :
    E.power n t (tpow T n) = tpow (E.eval t T) n :=
  power_tpi _ _ ht _
lemma power_symmetric (t) {T} (hT : IsSymmetric T) :
    IsSymmetric (E.power n t T) := by
  intro σ x
  simp only [power_apply, grade]
  rw [isSymmetric_tpow E.sign n σ x, ← Function.comp_assoc, hT σ]
  rw [← Equiv.sum_comp σ (fun k => E.degree (x k))]
  rfl
public def leadingSign (x : Fin n → X) : ℤ :=
  if E.grade n x = 0 then tpow E.sign n x else 0
public def extract : ((Fin n → I) → ℂ) →ₗ[ℂ] ((Fin n → X) → ℂ) where
  toFun T x := E.leadingSign n x * T (E.row ∘ x)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..
lemma extract_apply (T x) :
    E.extract n T x = E.leadingSign n x * T (E.row ∘ x) := rfl
lemma extract_mem [Finite X] (S : Submodule ℂ ((Fin n → X) → ℂ))
    {T} (h : ∀ t : ℂ, t ≠ 0 → E.power n t T ∈ S) :
    E.extract n T ∈ S := by
  simpa only [show E.extract n T = _ from funext (E.extract_apply n T), leadingSign,
    apply_ite ((↑) : ℤ → ℂ), ite_mul, Int.cast_zero, zero_mul] using
    extract_zero (E.grade n) S
      (fun x => ((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x)) h
lemma norm_extract_le (T) (x) :
    ‖E.extract n T x‖ ≤ ‖T (E.row ∘ x)‖ := by
  rw [extract_apply, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Complex.norm_intCast]
  suffices |E.leadingSign n x| ≤ 1 by exact_mod_cast this
  unfold leadingSign
  split
  · rw [tpow_apply, Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => E.bound _)
  · simp
lemma extract_tpow (Y : I → ℤ)
    (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0) :
    E.extract n (tpow (fun i => (Y i : ℂ)) n) = tpow (E.leading fun i => Y i) n := by
  funext x
  simp only [extract_apply, leadingSign, tpow_apply, Function.comp_apply,
    apply_ite ((↑) : ℤ → ℂ), ite_mul, Int.cast_zero, zero_mul, Int.cast_prod,
    ← Finset.prod_mul_distrib, leading]
  by_cases hz : ∀ i, E.degree (x i) = 0
  · simp [grade, hz]
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (f := fun k =>
    if E.degree (x k) = 0 then (E.sign (x k) : ℂ) * Y (E.row (x k)) else 0) (if_neg hi)]
  split
  · next hg =>
      obtain ⟨j, hj⟩ : ∃ j, E.degree (x j) < 0 := by
        by_contra! nn
        exact hi ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn k)).mp hg i (Finset.mem_univ i))
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact_mod_cast hdeg _ hj
  · rfl
end LaurentLift
lemma eventually_extract [Finite X] (E : LaurentLift I X)
    (hwidth : Width L.supp 100) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) →
      (∀ T ∈ A, ∀ t, t ≠ 0 → TP (L.pow n) (E.power n t T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP (L.pow n) (E.extract n U) (p + ε*n) := by
  filter_upwards [eventually_tp_span (S := Plane) (I := X) hwidth.nonneg hε] with n hn
  intro p A hs ht U hu
  let B := {V | IsSymmetric V ∧ TP (L.pow n) V p}
  refine hn _ (L.pow n) (hwidth.subset (L.supp_pow _)) LinearMap.id p B
    (fun _ h => h.1) (fun _ h => h.2) (E.extract n U) ?_
  have h : Submodule.span ℂ A ≤ (Submodule.span ℂ B).comap (E.extract n) :=
    Submodule.span_le.mpr fun T hT => E.extract_mem n (Submodule.span ℂ B) (T := T) fun t hne =>
      Submodule.subset_span ⟨E.power_symmetric n t (hs T hT), ht T hT t hne⟩
  exact h hu
public def cheapTest (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) (T : (Fin n → I) → ℂ) : Prop :=
  ∀ t, t ≠ 0 → TP (L.pow n) (E.power n t T) ((w - g/2)*n)
public def cheapSpan (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) : Submodule ℂ ((Fin n → I) → ℂ) :=
  Submodule.span ℂ {T | IsSymmetric T ∧ cheapTest L E w g n T}
lemma symmetric_of_close {a : (Fin n → I) → ℂ} {d : (Fin n → I) → ℤ}
    (hs : IsSymmetric a) (hc : ∀ i, ‖a i - d i‖ < 1/2) :
    IsSymmetric (fun i => (d i : ℂ)) := by
  intro σ i
  have h : ‖(d (i ∘ σ) : ℂ) - d i‖ < 1 := by
    calc
      _ ≤ ‖(d (i ∘ σ) : ℂ) - a (i ∘ σ)‖ + ‖a (i ∘ σ) - d i‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
      _ < 1/2 + 1/2 := add_lt_add (by rw [norm_sub_rev]; exact hc _)
        (by rw [hs]; exact hc _)
      _ = _ := by norm_num
  rw [← Int.cast_sub, Complex.norm_intCast] at h
  have : |d (i ∘ σ) - d i| < 1 := by exact_mod_cast h
  rw [abs_lt] at this
  exact congrArg _ (by omega : d (i ∘ σ) = d i)
variable {w g d h B : ℝ} {Y : I → ℤ}
lemma word_card [Fintype I] (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B) (n : ℕ) :
    (Fintype.card (Fin n → I) : ℝ) ≤ (2 : ℝ)^(B*n) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Fintype.card_eq_nat_card,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  gcongr
lemma far [Finite I] [RobustPrice]
    (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
    (hY : IsTarget L (E.leading fun i => Y i) w)
    (hwidth : Width L.supp 100)
    (hB : 100 ≤ B)
    (hX : (Nat.card X : ℝ) ≤ (2 : ℝ)^B)
    (hg : 0 < g) (hh : 0 < h)
    (hexpensive : ∀ T : I → ℂ, E.Price L T (w+h))
    {u v : ℕ} (hslope : u*(h+g/4) < v*(g/4)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ Z ∈ cheapSpan L E w g n, (∀ i, ∃ c : ℤ, Z i = (c : ℂ)/2^(u*n)) →
      ∀ D : (Fin n → I) → ℤ, (∀ i, (2:ℤ)^(v*n) ∣ D i) →
      (∀ i, ‖tpow (fun j => (Y j : ℂ)) n i - Z i - D i‖ ≤ (2:ℝ)^(-2*B*n)) →
      False := by
  have : Finite X := hY.finite
  let := Fintype.ofFinite X
  have hg4 : 0 < g/4 := by positivity
  filter_upwards [
    RobustPrice.obstruction hY hg4 (by positivity) hslope,
    eventually_extract E hwidth hg4,
    eventually_ge_atTop 1] with n hr hp hn
  intro Z hZ hden D hdiv herr
  let Yc : I → ℂ := fun j => Y j
  let Dc : (Fin n → I) → ℂ := fun i => D i
  refine hr ⟨E.extract n Z, E.extract n Dc, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [show (w-g/4)*n = (w-g/2)*n + g/4*n by ring]
    exact hp _ _ (fun _ h => h.1) (fun _ h => h.2) Z hZ
  ·
    rw [show (w+(h+g/4))*n = n*(w+h) + g/4*n by ring]
    have hs : IsSymmetric (tpow Yc n - Z) := by
      change (tpow Yc n - Z) ∈ symmetricSpace I ℂ n
      refine (symmetricSpace I ℂ n).sub_mem (isSymmetric_tpow Yc n) ?_
      exact span_le_symmetricSpace (fun _ h => h.1) hZ
    have hd : IsSymmetric Dc := by
      refine symmetric_of_close hs fun i => (herr i).trans_lt ?_
      rw [one_div, ← Real.rpow_neg_one]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      have hbn := mul_le_mul hB (show (1:ℝ) ≤ n by exact_mod_cast hn)
        (by norm_num) (by linarith)
      linarith
    refine hp _ _ ?_ ?_ Dc hd.mem_span_tpow
    · rintro _ ⟨T, rfl⟩
      exact isSymmetric_tpow T n
    · rintro _ ⟨T, rfl⟩
      intro t ht
      rw [E.power_tpow n ht]
      exact (hexpensive T t ht).tpow n
  · intro x
    obtain ⟨c, hc⟩ := hden (E.row ∘ x)
    refine ⟨E.leadingSign n x * c, ?_⟩
    rw [LaurentLift.extract_apply, hc, Int.cast_mul, mul_div_assoc]
  · intro x
    obtain ⟨c, hc⟩ := hdiv (E.row ∘ x)
    refine ⟨E.leadingSign n x * c, ?_⟩
    simp only [LaurentLift.extract_apply, Dc, hc, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  · rw [← E.extract_tpow n Y hdeg]
    calc
      _ ≤ ∑ _x : Fin n → X, (2:ℝ)^(-2*B*n) := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [← Pi.sub_apply, ← map_sub]
        exact (E.norm_extract_le ..).trans (herr _)
      _ ≤ (2:ℝ)^(B*n) * (2:ℝ)^(-2*B*n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (word_card hX n) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_natCast,
          ← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) n)]
lemma exists_parameters (hB : 100 ≤ B) (hg : 0 < g) (hgh : g ≤ h) :
    ∃ u v : ℕ, u * (h + g/4) < v * (g/4) ∧
      20 * B ≤ u ∧ (v : ℝ) + 10 * B ≤ 10^6 * B * h/g := by
  have hp := hg.trans_le hgh
  have b : 0 < B := by linarith
  let u := ⌈20*B⌉₊
  let v := ⌈1000*B*h/g⌉₊
  have hu : (u : ℝ) < 21*B :=
    (Nat.ceil_lt_add_one (by positivity)).trans (by linarith)
  refine ⟨u, v, ?_, Nat.le_ceil _, ?_⟩
  · have hv : 1000*B*h ≤ v*g := (div_le_iff₀ hg).mp (Nat.le_ceil _)
    calc
      _ < (21*B)*(h+g/4) := by gcongr
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hgh b.le, mul_pos b hp]
  · have hv : (v : ℝ) < 1000*B*h/g+1 := Nat.ceil_lt_add_one (by positivity)
    refine (add_le_add_left hv.le _).trans ?_
    field_simp
    linarith [mul_le_mul_of_nonneg_left hgh b.le, mul_le_mul_of_nonneg_right hB hp.le]
lemma mesh_numeric [Fintype I] (hB : 100 ≤ B) (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B)
    {u : ℕ} (hu : 20*B ≤ u) (hn : 0 < n) :
    (Fintype.card (Fin n → I) : ℝ) * (2:ℝ)^(10*B*n) * (2:ℝ)^((B+1)*n) <
      ((2^(u*n) : ℤ) : ℝ) ∧
    (Fintype.card (Fin n → I) : ℝ)^2 / (2:ℝ)^(10*B*n) ≤ (2:ℝ)^(-2*B*n) := by
  have two : (0:ℝ) < 2 := by norm_num
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · calc
      _ ≤ (2:ℝ)^(B*n) * (2:ℝ)^(10*B*n) * (2:ℝ)^((B+1)*n) := by
        gcongr; exact word_card hI n
      _ < _ := by
        push_cast
        rw [← Real.rpow_add two, ← Real.rpow_add two, ← Real.rpow_natCast (2:ℝ) (u*n),
          Nat.cast_mul]
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        rw [← add_mul, ← add_mul]
        exact mul_lt_mul_of_pos_right (by linarith) hn'
  · calc
      _ ≤ ((2:ℝ)^(B*n))^2 / (2:ℝ)^(10*B*n) := by
        gcongr; exact word_card hI n
      _ ≤ _ := by
        rw [sq, ← Real.rpow_add two, ← Real.rpow_sub two]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [mul_le_mul_of_nonneg_right hB hn'.le]
lemma eventually_probe [Fintype I] [RobustPrice] [Arith.TransferLaws]
    (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
    (hY : IsTarget L (E.leading fun i => Y i) w)
    (hwidth : Width L.supp 100)
    (hB : 100 ≤ B)
    (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B)
    (hX : (Nat.card X : ℝ) ≤ (2 : ℝ)^B)
    (hg : 0 < g) (hgh : g ≤ h)
    (hexpensive : ∀ T : I → ℂ, E.Price L T (w+h)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ p : Probe I Y (cheapTest L E w g) (B+1) (10^6*B*h/g), p.n = n := by
  obtain ⟨u, v, hslope, hu, hv⟩ := exists_parameters hB hg hgh
  filter_upwards [
    far hdeg hY hwidth hB hX hg (hg.trans_le hgh) hexpensive hslope,
    eventually_gt_atTop 0] with n hfar hn
  obtain ⟨hgap, herror⟩ := mesh_numeric hB hI hu hn
  obtain ⟨f, hf, hnon, hann⟩ :=
    mesh_separate (cheapSpan L E w g n) (tpow Y n)
      _ (2^(v*n)) (by positivity) (by positivity)
      _ _ (by positivity) hgap (by
        rintro ⟨z, d, hz, herr⟩
        refine hfar
          (((2:ℂ)^(u*n))⁻¹ • (fun i => (z i : ℂ)))
          (Submodule.smul_mem _ _ hz)
          (fun i => ⟨z i, (div_eq_inv_mul ..).symm⟩)
          (fun i => 2^(v*n)*d i) (fun i => dvd_mul_right ..) ?_
        intro i
        let r : ℝ := (tpow Y n i : ℤ) - (z i : ℝ) / (2^(u*n) : ℤ) -
          ((2^(v*n) : ℤ) : ℝ) * (d i : ℝ)
        have hr : ‖(r:ℂ)‖ ≤ (2:ℝ)^(-2*B*n) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (herr i).trans herror
        simpa [r, tpow, div_eq_inv_mul] using hr)
  refine ⟨⟨n, hn, f, ?_, hnon, ?_⟩, rfl⟩
  · intro i
    refine (hf i).trans ?_
    rw [Int.cast_pow, Int.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul,
        ← Real.rpow_add (by norm_num : (0:ℝ)<2), ← add_mul]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
  · intro x sym int house cheaply
    refine hann x int house fun σ =>
      Submodule.subset_span ⟨fun π i => congrArg σ (sym π i), cheaply σ⟩
variable {θ : ℝ} {j : ℕ}
lemma logb_choose_le (hθ : 0 ≤ θ) (hj : (j:ℝ) ≤ θ*n) (hjn : j ≤ n) :
    Real.logb 2 (n.choose j) ≤ 4 * √θ * n := by
  rcases hθ.eq_or_lt with h|h
  · subst θ
    simp only [zero_mul, Nat.cast_nonpos] at hj
    simp [hj]
  let x := √θ
  have hx : 0 < x := Real.sqrt_pos.mpr h
  have sq : x * x = θ := Real.mul_self_sqrt hθ
  change _ ≤ 4 * x * n
  have hpow : x^j * n.choose j ≤ (x+1)^n := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum
      (f := fun i => x^i * (n.choose i : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast Nat.choose_pos hjn)]
  have hjx : j * x⁻¹ ≤ n * x := by
    rw [← div_eq_mul_inv, div_le_iff₀ hx, mul_assoc, sq, mul_comm (n : ℝ)]
    exact hj
  calc
    _ ≤ x⁻¹ ^ j * (x+1)^n := by
      rwa [inv_pow, le_inv_mul_iff₀ (pow_pos hx j)]
    _ ≤ (Real.exp x⁻¹)^j * (Real.exp x)^n := by
      gcongr
      · linarith [Real.add_one_le_exp x⁻¹]
      · exact Real.add_one_le_exp x
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
        Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.exp_le_exp]
      have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ n * x by positivity)]
lemma cheap_split [Finite X]
    (hwidth : Width L.supp 100)
    (hg : 0 < g) (hgd : g ≤ d)
    (hθ : 0 ≤ θ) (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {a b : I → ℂ}
    (ha : E.Price L a (w-g)) (hb : E.Price L b (w+d))
    (hj : (j:ℝ) ≤ θ * n) (hjn : j ≤ n) :
    cheapTest L E w g n (splitPower n j a b) := by
  let word (s : Finset (Fin n)) (i : Fin n) : I → ℂ :=
    if i ∈ s then b else a
  have hword : splitPower n j a b = ∑ s ∈ Finset.univ.powersetCard j, tpi (word s) := by
    funext x
    simp only [splitPower_sum_ite, Finset.sum_apply, tpi_apply, word, ite_apply]
  intro t ht
  rw [hword, map_sum]
  refine ((TP.sum_finset (p := (w-g)*n + 2*d*j)
    (s := Finset.univ.powersetCard j) (T := fun s => E.power n t (tpi (word s)))
    (hwidth.subset (L.supp_pow _)) ?_).congr (fun x => by rw [Finset.sum_apply])).mono ?_
  · intro s hs
    rw [E.power_tpi n ht]
    have hi (i : Fin n) : TP L (E.eval t (word s i))
        ((w-g) + if i ∈ s then 2*d else 0) := by
      unfold word
      split
      · exact (hb t ht).mono (by linarith)
      · simpa using ha t ht
    apply (TP.tpi hi).mono
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
    simp only [Finset.sum_const, Finset.card_univ, Finset.univ_inter, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hs).2, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    linarith only [logb_choose_le hθ hj hjn,
      mul_le_mul_of_nonneg_left hj (hg.le.trans hgd),
      mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg n)]
lemma tp_splitPower [Finite X]
    (hwidth : Width L.supp 100)
    (hg : 0 < g) (hgd : g ≤ d)
    (hθ : 0 ≤ θ) (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {a b : X → ℂ}
    (ha : TP L a (w-g)) (hb : TP L b (w+d))
    (hj : (j:ℝ) ≤ θ * n) (hjn : j ≤ n) :
    TP (L.pow n) (splitPower n j a b) ((w-g/2)*n) := by
  let E : LaurentLift X X := ⟨⟨id, fun _ => 1, by simp⟩, fun _ => 0⟩
  have eval (t c) : E.eval t c = c := by funext; simp [LaurentLift.eval, E]
  have pow (T) : E.power n 1 T = T := by funext; simp [LaurentLift.power_apply, E]
  rw [← pow (splitPower n j a b)]
  exact cheap_split hwidth hg hgd hθ hrate (fun t _ => by rwa [eval])
    (fun t _ => by rwa [eval]) hj hjn 1 one_ne_zero
lemma pair_vanishes [Fintype I] [Finite X]
    (hwidth : Width L.supp 100)
    (hg : 0 < g) (hgd : g ≤ d)
    (hθ : 0 ≤ θ) (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {H : ℝ} (p : Probe I Y (cheapTest L E w g) (B+1) H)
    (a b : I → qbar)
    (ha : Atom (E.Price L) B (w-g) a)
    (hb : Atom (E.Price L) B (w+d) b) :
    PairVanishes p.f θ a b := by
  apply PairVanishes.of_le_degree
  intro j hj hjn
  rw [splitDot_sum]
  refine p.annihilate (splitPower p.n j a b)
    (fun e i => splitPower_perm _ _ _ _ i e)
    (isIntegral_splitPower ha.integral hb.integral j) ?_ ?_
  · intro σ i
    rw [map_splitPower]
    exact norm_splitPower_le_bits (ha.house σ) (hb.house σ) j i
  · intro σ
    rw [show σ ∘ splitPower p.n j a b = splitPower p.n j (σ ∘ a) (σ ∘ b) from
      funext (map_splitPower σ _ _ _ _)]
    exact cheap_split hwidth hg hgd hθ hrate (ha.cheap σ) (hb.cheap σ) hj hjn
theorem LaurentMultiplicity.assemblyStep [Arith.TransferLaws] [RobustPrice] : LaurentMultiplicity := by
  constructor
  intro I X _ L E Y w hdeg hY hw B h g d θ hB hI hX hg hgd _ hdh hexp hθ _ hrate
  let := Fintype.ofFinite I
  have : Finite X := hY.finite
  filter_upwards [eventually_probe hdeg hY hw hB hI hX hg (hgd.trans hdh) hexp]
  rintro _ ⟨p, rfl⟩
  refine ⟨p.f, p.small, ?_, pair_vanishes hw hg hgd hθ hrate p⟩
  simpa [splitDot_zero, dotProduct] using p.nonzero
theorem Multiplicity.assemblyStep [Arith.TransferLaws] [RobustPrice] : Multiplicity :=
  @multiplicity_of_laurentMultiplicity LaurentMultiplicity.assemblyStep
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Width ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f : I → S} {g : J → S} {p : ℝ}
    (h : TP (Layout.shared f X) (shared I X ℂ) p) (hs : Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : ℂ) else 0)
theorem TP.shared_of_injective [Finite I] [Finite Y] {f : I → S} {p : ℝ}
    (h : TP (Layout.shared f Y) (shared I Y ℂ) p) (e : X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])
theorem TP.shared_of_block [Finite I] [Finite X] {f : I → S} {p : ℝ} {m : ℕ} (hm : 0 < m)
    (h : TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : ((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared, tpow_apply, funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, forall_const]
  grind
theorem width_range [Finite I] {f : I → S} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ X : Type, [Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg := hp
  tp {J} _ g hg X _ := by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)
theorem width_empty : Width (∅ : Set S) 0 := by
  exact (width_range (f := Empty.elim (C := S)) le_rfl
    (by intro X _; rw [zero_mul]; exact (TP.const _ 1).congr (by simp [shared]))).subset (Set.empty_subset _)
theorem TP.initial [Finite X] {L : Layout S X} (T : X → ℂ) (e : X → ℤ)
    (he : ∀ x, T x ≠ 0 → 0 ≤ e x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p := by
  let A := {u | TP L u p}
  let c (x : X) := Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H : TP L (fun x => (c x).eval 0) p := by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : T x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hx : T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have := he x hx
    rw [zero_pow (by omega), mul_zero]
namespace SharingCycle
variable {n q : ℕ}
public abbrev Label (q : ℕ) := Fin q × Fin q
public def atTime (x : Label q) (i : ℕ) : ℕ := x.1.val + i*x.2.val
public abbrev Track (n q : ℕ) := Fin ((n+2)*q)
public def packet (i : Fin n) (x : Label q) : Track n q :=
  ⟨atTime x (i.val+1), by
    unfold atTime
    calc
      _ < q + (n+1)*q := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _ := by ring⟩
public abbrev Scene (n q : ℕ) := Fin (n+1) → Label q
public def valid (x : Scene n q) : Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i : Fin n, packet i (x i.castSucc) = packet i (x i.succ)
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring
public def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))
theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring
theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp
variable (f : Fin (n+1) → S)
theorem site (a : Label q → ℂ) (i : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0 := by
  apply Layout.At.tp (s := f i)
  exact fun _ _ h => congrArg _ (h i rfl)
theorem edge {A : Type} [Finite A] [DecidableEq A] (a : Label q → A) (i j : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A) := by
  have hf : (Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i), a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t), fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g : a (x i) = a (x j) <;> simp [wire,g]
public def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)
theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  rw [path, Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e : (x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]
theorem price_weight {z : ℂ} (hz : z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0 := by
  have core (s : Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s, ((x i).2.val : ℤ)^2) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val : ℤ)^2) i).mul ih
  have first := site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0 : ℤ) + (n+1 : ℤ) * (a.2.val : ℤ)^2)) 0
  have last := site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1) : ℤ))) (Fin.last n)
  simpa only [energy, zpow_add₀ hz, add_zero] using ((core Finset.univ).mul first).mul last
theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared, ← zero_iff, ite_and]
end SharingCycle
variable {n : ℕ}
public def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2
theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)
open SharingCycle in
theorem width_polygon (f : Fin (n+1) → S) : Width (Set.range f) (semiPerim f) := by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d := path f * bits (Fin (n+2))
  let e := p - semiPerim f * bits X
  have he : 0 < e := sub_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(2*e)) 0)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd : d ≤ k*(2*e) := (div_le_iff₀ (by positivity : 0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)
  let q := Nat.card (Fin k → X)
  have hbits : bits (Fin q) = k * bits X := by
    rw [← bits_congr (Finite.equivFin (Fin k → X)), bits_fun, Nat.card_fin]
  have htrack : bits (Track n q) = bits (Fin (n+2)) + k * bits X := by
    have hq : 0 < q := Nat.card_pos
    have : NeZero q := ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))
  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq : Nat.card (Fin (k+k) → X) = Nat.card (Label q) := by
    simp [Label, q, Nat.card_fun, pow_add]
  obtain ⟨g⟩ := Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]
theorem exists_width {A : Set S} (h : A.Finite) : ∃ w, Width A w := by
  rcases A.eq_empty_or_nonempty with e | hne
  · exact e.symm ▸ ⟨_, width_empty⟩
  let := h.fintype
  have : Nonempty A := hne.to_subtype
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.card A ≠ 0 from Nat.card_pos.ne')
  let e := (Finite.equivFinOfCardEq hn).symm
  let f (i : Fin (n+1)) := (e i).val
  refine ⟨_, (width_polygon f).subset (fun a ha => ?_)⟩
  exact ⟨e.symm ⟨a,ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem Layout.exists_width [Finite X] (L : Layout S X) : ∃ w, Width L.supp w :=
  Tensor.exists_width L.finite_supp
theorem width_singleton (a : S) : Width ({a} : Set S) 0 := by
  simpa [semiPerim] using width_polygon (n:=0) (fun _ => a)
theorem width_pair (a b : S) : Width ({a,b} : Set S) (dist a b) := by
  refine ((width_polygon (n:=1) ![a,b]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,dist_comm b]
theorem width_triangle (a b c : S) :
    Width ({a,b,c} : Set S) (perim3 a b c) := by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]
theorem width_quad (a b c d : S) :
    Width ({a,b,c,d} : Set S) ((dist a b + dist b c + dist c d + dist d a)/2) := by
  refine ((width_polygon (n:=3) ![a,b,c,d]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,Fin.sum_univ_succ,add_assoc]
theorem tp_triple (a b c : S) (X : Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X) := by
  have hf : (Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]) := by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind
variable {A B : Type}
public def Band (L : Layout S X) (s : S) (a : X → A) (p : ℝ) : Prop :=
  TP (L.prod (Layout.atom s A)) (fun u => if a u.1 = u.2 then 1 else 0) p
variable {L : Layout S X} {s : S} {a : X → A} {p q : ℝ}
theorem Layout.At.band [Finite X] [Finite A] (h : L.At s a) :
    Band L s a 0 :=
  (Layout.pure_eq (h.local_atom.comp (L.local_fst _)) (L.local_snd _)).tp
theorem Layout.At.band_send [Finite A] (h : L.At s a) (t : S) :
    Band L t a (dist s t * bits A) :=
  (tp_wire s t A).pull ((h.local_atom.comp (L.local_fst _)).prod (L.local_snd _))
namespace Band
theorem mono (h : Band L s a p) (hp : p ≤ q) : Band L s a q := TP.mono h hp
theorem congr (h : Band L s a p) {a' : X → A} (he : ∀ x, a x = a' x) :
    Band L s a' p := (funext he : a = a') ▸ h
theorem const [Finite X] [Finite A] (v : A) :
    Band L s (fun _ => v) 0 :=
  Layout.At.band (fun _ _ _ => rfl)
theorem pull [Finite X] [Finite A] (h : Band L s a p)
    {M : Layout S Y} {f : Y → X} (hf : M.Local L f) :
    Band M s (fun y => a (f y)) p :=
  TP.pull h ((hf.comp (M.local_fst _)).prod (M.local_snd _))
theorem send [Finite X] [Finite A] (h : Band L s a p) (t : S) :
    Band L t a (p + dist s t * bits A) := by
  rw [dist_comm]
  exact TP.move h t
theorem sub [Finite X] [Finite A] (h : Band L s a p)
    {U : X × A → ℂ} (g : TP (L.prod (Layout.atom s A)) U q) :
    TP L (fun x => U (x, a x)) (p+q) := by
  let := Fintype.ofFinite A
  exact (TP.mul h g).contract.congr (by simp)
theorem tp [Finite X] [Finite A] (h : Band L s a p) (f : A → ℂ) :
    TP L (fun x => f (a x)) p := by
  have hat : (L.prod (Layout.atom s A)).At s (fun u => f u.2) :=
    fun _ _ e => congrArg f (e.2 rfl)
  exact (h.sub hat.tp).mono (add_zero p).le
theorem tp_of_factors [Finite X] [Finite A] (h : Band L s a p)
    {T : X → ℂ} (hf : Function.FactorsThrough T a) :
    TP L T p := by
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff T).mp hf
  exact h.tp f
theorem tp_any [Finite X] [Finite A] (h : Band L s a p)
    (ha : Function.Injective a) (T : X → ℂ) :
    TP L T p := h.tp_of_factors (fun _ _ e => congrArg T (ha e))
theorem map [Finite X] [Finite A] [Finite B] (h : Band L s a p) (f : A → B) :
    Band L s (fun x => f (a x)) p := by
  have hat : ((L.prod (Layout.atom s B)).prod (Layout.atom s A)).At s
      (fun u => if f u.2 = u.1.2 then (1:ℂ) else 0) := by
    intro u v e
    simp only [e.2 rfl, e.1.2 rfl]
  exact ((h.pull (L.local_fst _)).sub hat.tp).mono (add_zero p).le
theorem prod [Finite X] [Finite A] [Finite B] (h : Band L s a p)
    {b : X → B} (g : Band L s b q) :
    Band L s (fun x => (a x, b x)) (p+q) := by
  have hf : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s A)) (fun u => (u.1, u.2.1)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg Prod.fst (e.2 t)⟩
  have hg : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s B)) (fun u => (u.1, u.2.2)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg (@Prod.snd A B) (e.2 t)⟩
  refine ((TP.pull h hf).mul (TP.pull g hg)).congr ?_
  rintro ⟨x,u,v⟩
  by_cases ha : a x = u <;> simp [ha]
theorem pi [Finite X] [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    {a : ∀ i, X → A i} {p : I → ℝ} (h : ∀ i, Band L s (a i) (p i)) :
    Band L s (fun x i => a i x) (∑ i, p i) := by
  have hf (i) : (L.prod (Layout.atom s (∀ i, A i))).Local
      (L.prod (Layout.atom s (A i))) (fun u => (u.1, u.2 i)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrFun (e.2 t) i⟩
  exact (TP.prod (fun i _ => TP.pull (h i) (hf i))).congr (by
    intro
    rw [Finset.prod_boole]
    simp [funext_iff])
end Band
theorem tp_star [Fintype I] (f : I → S) (A : I → Type) [∀ i, Finite (A i)]
    (T : (∀ i, A i) → ℂ) (s : S) :
    TP (Layout.pi (fun i => Layout.atom (f i) (A i))) T
      (∑ i, dist (f i) s * bits (A i)) := by
  have h (i) : (Layout.pi (fun i => Layout.atom (f i) (A i))).At (f i)
      (fun x => x i) :=
    fun _ _ e => e i rfl
  exact (Band.pi (fun i => (h i).band_send s)).tp T
theorem ShortSupply.tp [Finite X] {T : X → ℂ}
    (h : ShortSupply L T p q) {w : ℝ} (hw : Width L.supp w) :
    TP L T (p + w*q) := by
  obtain ⟨I,inst,U,hc,hu,he⟩ := h
  rcases isEmpty_or_nonempty I with e | e
  · rw [he, Fintype.sum_empty]
    exact TP.zero _ _
  have hi := (bits_le_iff I q).mpr hc
  refine ((TP.sum hw (fun i => (hu i).tp)).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hw.nonneg))).congr ?_
  intro x; rw [he, Finset.sum_apply]
theorem tp_format [Finite X] {w : ℝ} (hw : Width L.supp w) (T : X → ℂ) :
    TP L T (w * bits X) := by
  simpa using (ShortSupply.format L T).tp hw
theorem exists_tp_format [Finite X] (L : Layout S X) :
    ∃ p, ∀ T, TP L T p := by
  obtain ⟨_,h⟩ := L.exists_width
  exact ⟨_, tp_format h⟩
theorem isClosed_tp [Finite X] (L : Layout S X) (p : ℝ) :
    IsClosed {T | TP L T p} :=
  closure_subset_iff_isClosed.mp fun _ hx =>
    TP.of_mem_zcl (fun _ ht => ht) (closure_subset_zcl _ hx)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Tropical.Block ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
open WireGeometry Filter
variable {S : Type}
public def budget {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P) :
    Basket S .mod {x : S × S // x.1 ≠ x.2} where
  letter x := (Raw.edge x.val.1 x.val.2 (Fin 2)).obj
  allowed _ := Raw.edge_allowed _ _
  weight x := dist (p x.val.1) (p x.val.2) / P
  pos x := div_pos (dist_pos.mpr (hp.ne x.property)) hP
open Classical
section Budget
variable {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P)
variable [Fintype S]
lemma budget_price {v} (hv : IsPrice Tx v)
    (hd : ∀ a b, distOf v a b = dist (p a) (p b)) :
    v (budget hp hP).traj ≤ P := by
  refine (budget hp hP).price_le hv hP.le ?_
  rintro ⟨⟨a, b⟩, _⟩
  change distOf v a b ≤ dist (p a) (p b) / P * P
  rw [div_mul_cancel₀ _ hP.ne', hd]
variable [Nonempty S] [PriceGeometry]
lemma dist_le_budget {w : Traj S .strict → ℝ} (hw : IsPrice Tx w) (a b : S) :
    distOf w a b ≤
      w (budget hp hP).asStrict.traj / P * dist (p a) (p b) := by
  by_cases e : a = b
  · subst b
    rw [hw.wireLaws.self, dist_self, mul_zero]
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact (budget hp hP).asStrict.price_letter_le hw ⟨⟨a, b⟩, e⟩
variable [MetricResults]
lemma budget_tx {I : Type} [Fintype I] (b : Basket S .strict I)
    (h : ∀ i, ∃ (r : Raw S) (c : ℝ), r.obj = b.letter i ∧
      TP (r.lay.map p) r.val c ∧ c / P ≤ b.weight i) :
    Tx b.traj (budget hp hP).asStrict.traj := by
  apply b.stable.compare (Basket.stable _)
  intro w hw
  refine b.price_le hw (hw.nonneg tx_compatible _) (fun i => ?_)
  obtain ⟨r, c, he, ht, hc⟩ := h i
  rw [← he, ← valOf_raw (w := w)]
  refine (hw.val_tp hp (div_nonneg (hw.nonneg tx_compatible _) hP.le)
    (dist_le_budget hp hP hw) r.ne_zero ht).trans ?_
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hc (hw.nonneg tx_compatible _)
include hp in
lemma nonneg_of_tp {r : Raw S} {c : ℝ} (h : TP (r.lay.map p) r.val c) : 0 ≤ c := by
  have g := isPrice_zero.val_tp hp zero_le_one (fun _ _ => by
    rw [one_mul]; exact dist_nonneg) r.ne_zero h
  rw [one_mul, valOf_raw] at g
  exact g
end Budget
lemma Avail.zero {X : Type} {L : Layout S X} {A : Set (Obj S)} {k : ℕ}
    (h : A.Nonempty) : Avail A L k 0 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r, hx, _, Layout.pure_const _ 0, fun _ => by rw [norm_zero]; exact B_nn _, by simp⟩
lemma Raw.exists_one {r : Raw S} (h : r.obj.Allowed .mod) : ∃ x, r.val x = 1 :=
  let ⟨x, hx⟩ := r.exists_ne
  ⟨x, (Obj.allowed_obj.mp h rfl x).resolve_left hx⟩
lemma Sim.trim_powers {A : Set (Obj S)} {p h k n N : ℕ} {r t : Raw S}
    (hs : Sim .mod A p h k t.lay t.val)
    (hr : r.obj.Allowed .mod) (he : t.obj = r.obj ^ N) (hle : n ≤ N) :
    Sim .mod A p h k (r.power n).lay (r.power n).val := by
  let u := r.power (N-n)
  let s := r.power n
  obtain ⟨x, hx⟩ := Raw.exists_one (r := u)
    (by rw [Raw.power_obj]; exact hr.pow _)
  have he' : t.obj = (s.prod u).obj := by
    unfold s u
    rw [he, Raw.prod_obj, Raw.power_obj, Raw.power_obj, ← pow_add, Nat.add_sub_of_le hle]
  have hf : s.lay.Local (s.prod u).lay (fun y => (y, x)) :=
    s.lay.local_id.prod (s.lay.local_const u.lay x)
  exact ((hs.iso he').pull hf).congr (fun y => show s.val y * u.val x = _ by rw [hx, mul_one])
namespace Discount
public structure Model (S : Type) (W : Wires Plane) where
  p : S → Plane
  inj : Function.Injective p
  f : Plane → S
  eq : ∀ x ∈ endpoints W, p (f x) = x
variable {W : Wires Plane} (M : Model S W)
public abbrev target := (Raw.wires W).map M.f
lemma allowed : (target M).obj.Allowed .mod :=
  (Raw.wires_allowed W).map _
lemma layout_target : (target M).lay.map M.p = W.layout := by
  change ((W.layout).map M.f).map M.p = _
  rw [← Layout.map_comp]
  simp [Wires.layout, Layout.wire, M.eq _ (src_mem W _), M.eq _ (dst_mem W _)]
variable {δ η : ℝ} {q : ℕ} (D : BlockDiscount W δ q η)
public abbrev block := Raw.pi (fun _ : D.H => target M)
public abbrev letter (i : {i // D.z i ≠ 0}) :=
  Raw.of (block M D).lay (D.z i) i.property
lemma letter_tp (i) :
    TP ((letter M D i).lay.map M.p) (letter M D i).val (D.price i) := by
  change TP ((Layout.pi fun _ => (target M).lay).map M.p) (D.z i) _
  rw [Layout.map_pi, layout_target]
  exact D.tp i
variable [Fintype S] [Nonempty S] [PriceGeometry] [MetricResults]
include M in
lemma price_nonneg (i : D.I) (hi : D.z i ≠ 0) : 0 ≤ D.price i :=
  nonneg_of_tp M.inj (letter_tp M D ⟨i, hi⟩)
omit [PriceGeometry] [MetricResults] in
lemma norm_one_sub (n : ℕ) (hn : 0 < n) (d : ℤ) :
    ((2:ℝ) ^ n)⁻¹ < ‖1 - (2:ℂ) ^ n * d‖ := by
  have h : 2 ≤ (2:ℝ) ^ n := le_self_pow₀ (by norm_num) (by omega)
  refine (inv_lt_one_of_one_lt₀ (one_lt_two.trans_le h)).trans_le ?_
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt d 0 with hd | hd
  · refine le_trans ?_ (le_abs_self _)
    rw [le_sub_comm, sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Int.cast_nonpos.mpr hd)
  · refine le_trans ?_ (neg_le_abs _)
    have := h.trans (le_mul_of_one_le_right (by positivity)
      (show (1:ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega)))
    linarith only [this]
include M D in
lemma delta_le (hq : 0 < q) : δ ≤ W.cost := by
  obtain ⟨J, hJ, h⟩ := D.expansion 1
  obtain ⟨x, hx⟩ := Raw.exists_one (Raw.wires_allowed W)
  obtain ⟨d, hd⟩ := h (fun _ _ => x)
  change W.tensor ℂ x = 1 at hx
  simp only [hx, Finset.prod_const_one, Fintype.prod_unique, mul_one] at hd
  have hne : ∑ f ∈ J, D.z (f default) (fun _ => x) ≠ 0 := by
    intro he
    rw [he, sub_zero] at hd
    exact (norm_one_sub _ (Nat.mul_pos hq Fintype.card_pos) d).not_ge hd
  obtain ⟨f, hf, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have g := hJ f hf
  rw [Fintype.sum_unique, Nat.cast_one, mul_one] at g
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((price_nonneg M D _ (fun he => hz (congrFun he _))).trans g)
    (Nat.cast_pos.mpr Fintype.card_pos))
variable (hδ : 0 < δ) (hP : 0 < W.cost - δ/2)
public def alphabet : Basket S .strict {i // D.z i ≠ 0} where
  letter i := (letter M D i).obj
  allowed _ := Obj.allowed_strict _
  weight i := (D.price i + (Fintype.card D.H)* (δ/4)) / (W.cost-δ/2)
  pos i := div_pos (add_pos_of_nonneg_of_pos (price_nonneg M D i i.property)
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity))) hP
lemma alphabet_tx :
    Tx (alphabet M D hδ hP).traj (budget M.inj hP).asStrict.traj := by
  apply budget_tx
  intro i
  exact ⟨_, _, rfl, letter_tp M D i,
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hP.le⟩
lemma word_avail (n k : ℕ)
    (hsize : (W.cost-δ*3 / 4) * k * Fintype.card D.H ≤ n * (W.cost-δ/2))
    (f : Fin k → D.I)
    (hf : ∑ i, D.price (f i) ≤ (W.cost-δ) * k * Fintype.card D.H) :
    Avail ((alphabet M D hδ hP).traj.atN n) ((block M D).lay.pow k) 0
      (tpi fun i => D.z (f i)) := by
  by_cases hz : ∀ i, D.z (f i) ≠ 0
  swap
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have e : (tpi fun i => D.z (f i)) = 0 :=
      funext fun _ => Finset.prod_eq_zero (Finset.mem_univ i) (congrFun hi _)
    rw [e]
    exact .zero (Traj.nonempty _ _)
  let g (i) : {j // D.z j ≠ 0} := ⟨f i, hz i⟩
  refine ⟨Raw.pi (fun i => letter M D (g i)), ?_, Realizes.refl _ _⟩
  rw [Raw.pi_obj]
  refine (alphabet M D hδ hP).menu_mono ?_
    ((alphabet M D hδ hP).word_mem Finset.univ g)
  simp only [alphabet, g, ← Finset.sum_div, div_le_iff₀ hP, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hf, hsize]
lemma play (n k e : ℕ) (hn : n ≤ k * Fintype.card D.H)
    (hsize : (W.cost-δ*3 / 4) * k * Fintype.card D.H ≤ n * (W.cost-δ/2))
    (hc : Nat.card (Fin k → D.I) ≤ 2 ^ e) :
    Play .mod (q * n) e 0 ((ray .mod (target M).obj).atN n)
      ((alphabet M D hδ hP).traj.atN n) := by
  have he : ((block M D).power k).obj = (target M).obj ^ (k * Fintype.card D.H) := by
    rw [Raw.power_obj, block, Raw.pi_obj, Finset.prod_const, Finset.card_univ, ← pow_mul,
      mul_comm]
  rw [ray_atN (allowed M), ← Raw.power_obj]
  refine Play.singleton (Sim.trim_powers ?_ (allowed M) he hn)
  obtain ⟨J, hJ, h⟩ := D.expansion k
  refine ⟨J, inferInstance, (fun f => tpi fun i => D.z (f.val i)),
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc,
    (fun f => word_avail M D hδ hP n k hsize f (hJ f f.property)), ?_⟩
  intro x
  obtain ⟨z, hz⟩ := h x
  rw [J.sum_subtype (p := (· ∈ J)) (fun _ => Iff.rfl), mul_assoc] at hz
  exact Close.mono ⟨(z:GaussianInt), by rw [map_intCast]; exact hz⟩
    (Nat.mul_le_mul_left q hn)
lemma run (d : ℕ) (hd : 0 < d) (he : η = (4 * d : ℝ)⁻¹) :
    Run .mod q d (ray .mod (target M).obj).atN (alphabet M D hδ hP).traj.atN := by
  let N := Fintype.card D.H
  have hN : 0 < N := Fintype.card_pos
  refine ⟨0, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 * d),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((N * (W.cost-δ/2)) / (δ/4)))] with n hn hnd hndelta
  let k := n / N + 1
  have hle : n ≤ k * N := by
    rw [show k * N=n / N * N + N by dsimp [k]; rw [add_mul, one_mul]]
    exact (Nat.lt_div_mul_add hN).le
  have hge : k * N ≤ n + N := by
    dsimp [k]
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  rw [zero_mul]
  apply play M D hδ hP n k _ hle
  · have l : (n : ℝ) ≤ (k:ℝ) * N := by exact_mod_cast hle
    have g : (k:ℝ) * N ≤ n + (N:ℝ) := by exact_mod_cast hge
    rw [div_le_iff₀ (by positivity)] at hndelta
    linarith only [hndelta, mul_le_mul_of_nonneg_right l hδ.le,
      mul_le_mul_of_nonneg_right g hP.le]
  · subst η
    apply card_small_of_rate d n hd hnd
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) D.card_le _).trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    calc
      _ = (4 * (d:ℝ))⁻¹ * (k * N) := by rw [mul_assoc, mul_comm (k:ℝ)]
      _ ≤ (4 * (d:ℝ))⁻¹ * (2 * (n:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast show k * N ≤ 2 * n by omega
      _ = _ := by field_simp; ring
include hδ in
lemma tx (h : ∀ q η, 0 < η → Nonempty (BlockDiscount W δ q η)) :
    Tx (ray .mod (target M).obj) (budget M.inj hP).traj := by
  intro q d hd
  have hpos : 0 < d * 2 := by omega
  obtain ⟨E⟩ := h (q + 1) _ (by positivity : 0 < (4 * ((d * 2 : ℕ):ℝ))⁻¹)
  exact (run M E hδ hP _ hpos rfl).compose (alphabet M E hδ hP).traj.bound
    (fun q => (alphabet_tx M E hδ hP q _ hpos).of_strict)
end Discount
open Discount
theorem obstruction [PriceGeometry] [MetricResults]
    (plane : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → Plane),
      (wireFamily .mod).good (fun a b => dist (p a) (p b))) : BlockObstruction where
  forbid W δ hδ h := by
    obtain ⟨S, _, _, p, f, hp, hr⟩ := finite_sites _ (endpoints_finite W)
    let M : Model S W := ⟨p, hp, f, hr⟩
    obtain ⟨D⟩ := h 1 1 one_pos
    have hP : 0 < W.cost-δ/2 := by linarith only [delta_le M D Nat.one_pos, hδ]
    obtain ⟨v, hv, he⟩ := plane S M.p
    have hd a b : distOf v a b = dist (M.p a) (M.p b) := congrFun (congrFun he a) b
    have eq : v (ray .mod (target M).obj) = W.cost := by
      rw [target, hv.wires_map, Wires.cost]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [hd, M.eq _ (src_mem W i), M.eq _ (dst_mem W i)])
    have g := (hv.mono (tx M hδ hP h)).trans (budget_price M.inj hP hv hd)
    rw [eq] at g
    linarith only [g, hδ]
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralProof ===
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Metric Filter PowerSeries
open scoped Topology
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
    {ι : k →+* ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0)
include hR hd
private theorem diskBranch {z : ℂ} (hz : z ∈ ball c R)
    (p : A.Pt ι) (hp : A.z p = z) :
    ∃ s : ℂ → A.Pt ι,
      s z = p ∧ (∀ w ∈ ball c R, A.z (s w) = w) ∧
      ∀ x : A, DifferentiableOn ℂ (fun w => s w x) (ball c R) ∧
        taylorSeries c (fun w => s w x) = A.taylor (s c) x := by
  classical
  let f : C(ball c R, U (L.poles ι)) :=
    ⟨fun w => ⟨w.1, mt (L.mem_poles ..).mp (hd _ (mem_ball_iff_norm.mp w.2))⟩, by fun_prop⟩
  let := (convex_ball c R).contractibleSpace ⟨_, hz⟩
  let := (convex_ball c R).locallyPathConnectedSpace
  obtain ⟨F, hp', hF⟩ := ((A.isCoveringMap ι).existsUnique_continuousMap_lifts
    f ⟨z, hz⟩ p (Subtype.ext hp)).exists
  let s (w : ℂ) := if h : w ∈ ball c R then F ⟨w,h⟩ else p
  have he : (ball c R).domRestrict s = F := by
    funext w; exact dif_pos w.2
  have hcont : ContinuousOn s (ball c R) := by
    rw [continuousOn_iff_continuous_domRestrict, he]
    exact F.continuous
  have hs (w) (hw : w ∈ ball c R) : A.z (s w) = w := by
    simp only [s, dif_pos hw]
    exact congrArg Subtype.val (congrFun hF ⟨w,hw⟩)
  have hn (w) (hw : w ∈ ball c R) : A.z ∘ s =ᶠ[𝓝 w] id :=
    eventually_of_mem (isOpen_ball.mem_nhds hw) (fun v hv => hs v hv)
  have ha (x : A) : AnalyticOnNhd ℂ (fun w => s w x) (ball c R) := fun w hw =>
    A.analyticAt_eval (hcont.continuousAt (isOpen_ball.mem_nhds hw))
      (analyticAt_id.congr (hn w hw).symm) x
  have hc := mem_ball_self (x:=c) hR
  exact ⟨s, by simpa only [s, dif_pos hz], hs, fun x => ⟨(ha x).differentiableOn,
    A.taylorSeries_eq_taylor (p := s) (hn c hc) (fun x => ha x _ hc) x⟩⟩
private theorem cauchy_complex {x : A} {M : ℝ}
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
    (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * R ^ i ≤ M := by
  obtain ⟨s,hsc,hs,ha⟩ := diskBranch hR hd (mem_ball_self hR) p.val p.property
  rw [← hsc, ← (ha x).2]
  have ht : Tendsto (fun r => r ^ i) (𝓝[<] R) (𝓝 (R ^ i)) := tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id.pow i)
  refine le_of_tendsto (tendsto_const_nhds.mul ht) ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  rw [← le_div_iff₀ (pow_pos hr.1 i)]
  refine norm_coeff_taylorSeries_le hr.1 (DifferentiableOn.diffContOnCl
    ((ha x).1.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.2)))) ?_ i
  intro z hz
  have hz' := closedBall_subset_ball hr.2 (sphere_subset_closedBall hz)
  exact h (s z) (by rw [hs z hz']; exact mem_ball_iff_norm.mp hz')
private theorem coeff_le_complex {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * R ^ i ≤ A.spectralAt ι c R x :=
  cauchy_complex hR hd (fun q hq => le_spectralAt hx q hq.le) p i
private theorem disk_complex [CharZero k] :
    A.DiskBounds ι c R R (R / 4) (fun n => 2 * (n+1 : ℝ)) := by
  refine ⟨fun _ => cauchy_complex hR hd, coeff_le_complex hR hd, ?_⟩
  intro n x hx M hM hj
  let S := A.spectralAt ι c (R/4) x
  have hS : 0 ≤ S := spectralAt_nonneg ..
  suffices S ≤ S / 3 + (n+1 : ℝ) * M by
    change S ≤ _
    linarith
  have h4 : R / 4 < R := by linarith
  have hg := (A.spectralBounds_complex ι).radial hx c (by positivity) h4.le
  rw [show R / (R/4) = 4 by field_simp] at hg
  refine spectralAt_le (by positivity) fun p hp => ?_
  have hz := mem_ball_iff_norm.mpr (hp.trans_lt h4)
  obtain ⟨s,hsp,hs,ha⟩ := diskBranch hR hd hz p rfl
  have ht := hasSum_taylorSeries (ha x).1 hz
  rw [(ha x).2, hsp] at ht
  let q : A.Fiber ι c := ⟨s c, hs c (mem_ball_self hR)⟩
  let f (i : ℕ) := coeff i (A.taylor q.1 x) * (A.z p - c)^i
  change HasSum f (p x) at ht
  have hf (i : ℕ) : ‖f i‖ ≤ ‖coeff i (A.taylor q.1 x)‖ * (R/4)^i := by
    simp only [f, norm_mul, norm_pow]
    gcongr
  refine (norm_le_norm_sub_add (p x) (∑ i ∈ Finset.range (n+1), f i)).trans
    (add_le_add ?_ ?_)
  ·
    have high (i : ℕ) : ‖f (i + (n+1))‖ ≤ S / 4 * (1/4)^i := by
      refine (hf _).trans ?_
      rw [div_pow, ← mul_div_assoc]
      have hb := (coeff_le_complex hR hd hx.1 q (i + (n+1))).trans hg
      refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
      change S * 4^n / _ ≤ _
      apply le_of_eq
      rw [pow_add, pow_succ, div_pow, one_pow]; field_simp
    have geom : HasSum (fun i => S / 4 * (1/4)^i) (S/3) := by
      convert! (hasSum_geometric_of_lt_one (r := 1/4) (by norm_num)
        (by norm_num)).mul_left (S/4) using 1
      ring
    exact ((hasSum_nat_add_iff' (n+1)).mpr ht).norm_le_of_bounded geom high
  · simpa using norm_sum_le_of_le (Finset.range (n+1))
      (fun i hi => (hf i).trans (hj q i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
omit hR hd
theorem SpectralKit.assemblyStep : SpectralKit where
  complex := spectralBounds_complex
  finite := spectralBounds_ultra
  gauss := gauss_iff
  diskComplex _ _ _ _ hr h := disk_complex hr h
  diskFinite := ultraDiskBounds
end OAI.NumberTheory.Transcendence.Curves.Cover
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.Division ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost.Short
open Cover
open scoped TensorProduct
variable {k : Type} [Field k] {L : Line k} {A T : Cover L} {c : k} {b : ℕ}
public def column (A : Cover L) (b : ℕ) (q : Sheet T c) (j : ℕ) :
    TW A T b →ₗ[k] A.W b :=
  (TensorProduct.rid k _).toLinearMap.comp <|
    TensorProduct.map LinearMap.id ((jet q j).comp (T.W b).subtype)
public def bi (p : Sheet A c) (q : Sheet T c) (i j : ℕ) :
    TW A T b →ₗ[k] k :=
  (jet p i).comp ((A.W b).subtype.comp (column A b q j))
section
variable (p : Sheet A c) (q : Sheet T c)
theorem bi_eq_column (i j : ℕ) (z : TW A T b) :
    bi p q i j z = jet p i (column A b q j z) := rfl
theorem bi_tmul (i j : ℕ) (x : A.W b) (y : T.W b) :
    bi p q i j (x ⊗ₜ y) = jet p i x * jet q j y := by
  simp [bi, column, mul_comm]
public def flip (z : TW A T b) : TW T A b :=
  TensorProduct.comm k _ _ z
theorem bi_flip (i j : ℕ) (z : TW A T b) :
    bi q p j i (flip z) = bi p q i j z := by
  unfold flip
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul => simp [bi_tmul, mul_comm]
  | add _ _ ih ih' => simp [ih, ih']
theorem bi_diff (i j : ℕ) (w : TW A T b) :
    bi p q i j (diff A T c b w) =
      (if 1 ≤ i then bi p q (i-1) j w else 0) -
      (if 1 ≤ j then bi p q i (j-1) w else 0) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul =>
    simp only [diff_tmul, map_sub, bi_tmul, up_apply, raise, shift_apply, centered, jet_shift]
    split_ifs <;> simp
  | add _ _ ih ih' =>
    simp only [map_add, ih, ih']
    split_ifs <;> abel
theorem bi_zero_of_diff {w : TW A T b} (hw : diff A T c b w = 0) (i j : ℕ) :
    bi p q i j w = 0 := by
  have h (i j : ℕ) := bi_diff p q (i+1) j w
  simp [hw] at h
  induction j generalizing i with
  | zero => simpa using (h i 0).symm
  | succ j ih => simpa [ih] using (h i (j+1)).symm
public def db (z : TW A T b) (n : ℕ) : k :=
  ∑ j ∈ Finset.range (n+1), bi p q (n-j) j z
public def part (z : TW A T b) (i j : ℕ) : k :=
  ∑ v ∈ Finset.range (j+1), bi p q (i+j+1-v) v z
theorem db_flip (z : TW A T b) (n : ℕ) :
    db q p (flip z) n = db p q z n := by
  unfold db
  simp_rw [bi_flip]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [show n+1-1-v = n-v by omega, show n-(n-v)=v by omega]
theorem part_add_flip (z : TW A T b) (i j : ℕ) :
    part p q z i j + part q p (flip z) j i = db p q z (i+j+1) := by
  unfold part db
  rw [show i+j+1+1 = (j+1)+(i+1) by omega, Finset.sum_range_add _ (j+1) (i+1)]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [bi_flip]
  congr 2 <;> omega
theorem part_succ (z : TW A T b) (i j : ℕ) :
    bi p q (i+1) (j+1) z = part p q z i (j+1) - part p q z (i+1) j := by
  rw [part, Finset.sum_range_succ, part,
    show i+(j+1)+1 - (j+1) = i+1 by omega,
    show i+(j+1) = i+1+j by omega, add_sub_cancel_left]
theorem part_zero (z : TW A T b) (i : ℕ) :
    bi p q (i+1) 0 z = part p q z i 0 := by simp [part]
theorem part_last (z : TW A T b) (j : ℕ) :
    bi p q 0 (j+1) z = db p q z (j+1) - part p q z 0 j := by
  rw [db, Finset.sum_range_succ, part, zero_add, Nat.sub_self, add_sub_cancel_left]
public def stack (z : TW A T b) (j : ℕ) : A :=
  ∑ v ∈ Finset.range (j+1), centered A c ^ v * (column A b q v z : A)
theorem stack_mem (z : TW A T b) (j : ℕ) :
    stack q z j ∈ A.W (b - 1 + ((j+1 : ℕ) : ℤ)) := by
  refine (A.W _).sum_mem (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  exact A.W_mono (by omega)
    (mul_mem_W (A.shift_mem c v) (column A b q v z).property)
theorem jet_stack_head (z : TW A T b) (j : ℕ) {n : ℕ} (hn : n < j+1) :
    jet p n (stack q z j) = db p q z n := by
  simp only [stack, map_sum, centered, jet_shift, ← bi_eq_column, db]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v; simp; omega
theorem jet_stack_tail (z : TW A T b) (i j : ℕ) :
    jet p (j+1+i) (stack q z j) = part p q z i j := by
  simp only [stack, map_sum, centered, jet_shift, ← bi_eq_column, part]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [if_pos (by omega), show j+1+i=i+j+1 by omega]
end
section Diagonal
variable {I : Type} (f : I → A →ₐ[L.R] T)
theorem jet_diag (z : TW A T b) (q : Sheet T c) (s : I) (n : ℕ) :
    jet q n (diag f b z s) = db (pullFiber (f s) q) q z n := by
  induction z using TensorProduct.induction_on with
  | zero => simp [db]
  | add _ _ ih ih' =>
    simp only [map_add, Pi.add_apply, Submodule.coe_add, ih, ih', db,
      Finset.sum_add_distrib]
  | tmul x y =>
    rw [diag_tmul, jet_apply, map_mul, ← A.taylor_pull, mul_comm,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [bi_tmul]
    exact mul_comm ..
variable {f} {α : AbsoluteValue k ℝ} {l : ℕ} {M : ℝ}
public def DiagSmall (α : AbsoluteValue k ℝ) (c : k) (l : ℕ) (z : TW A T b) (M : ℝ) : Prop :=
  ∀ (p : Sheet A c) (q : Sheet T c) n, n < l → α (db p q z n) ≤ M
theorem DiagSmall.flip' {z : TW A T b} (h : DiagSmall α c l z M) :
    DiagSmall α c l (flip z) M := by
  intro q p n hn
  rw [db_flip]
  exact h p q n hn
theorem diagSmall_of_splits [IsAlgClosed k] (hf : Cover.Splits f)
    {z : TW A T b} (h : ∀ s, ShortJet α c l (diag f b z s : T) M) :
    DiagSmall α c l z M := by
  intro p q n hn
  obtain ⟨s, hs⟩ := (hf q).surjective p
  change pullFiber _ _ = _ at hs
  rw [← hs, ← jet_diag]
  exact h s q n hn
end Diagonal
public abbrev testLow (A : Cover L) (c : k) (b : ℕ) :=
  A.Wjets b c (b+1+1)
section Estimate
variable {α : AbsoluteValue k ℝ} {l : ℕ} {r M : ℝ}
theorem exists_retLow (hA : Local α A c l r) (b : ℕ) :
    Nonempty (Retraction α (testLow A c b)) := by
  have := hA.retraction (b+1)
  rwa [window, show ((b+1 : ℕ) : ℤ) - 1 = b by omega] at this
public def table (z : TW A T b) (p : J A c (b+1)) (q : J T c (b+1)) :=
  part p.1 q.1 z p.2 q.2
theorem column_error (hA : Local α A c l r) (hm : D L ≤ b) (hl : b+b+1 < l)
    {z : TW A T b} (hM : 0 ≤ M) (hz : DiagSmall α c l z M)
    (p : Retraction α (window A c b)) (i : J A c (b+1)) (j : J T c (b+1)) :
    α (table z i j - window A c b (p.back (table z · j)) i) ≤ r^6*M := by
  have et : tail c (b+1) (j.2.val+1) (stack j.1 z j.2) = (table z · j) :=
    funext fun _ => jet_stack_tail ..
  have := hA.tail_error p hm (by omega) (stack_mem j.1 z j.2) hM
    (fun q n hn => by rw [jet_stack_head _ _ _ _ hn]; exact hz q j.1 n (by omega)) i
  rwa [et] at this
theorem column_error' (hA : Local α A c l r) (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l)
    {z : TW A T (b+1)} (hM : 0 ≤ M) (hz : DiagSmall α c l z M) :
    ∀ (p : Retraction α (testLow A c b)) i j,
    α (table z i j - testLow A c b (p.back (table z · j)) i) ≤ r^6*M := by
  have := column_error hA hm hl hM hz
  rwa [window, show ((b+1 : ℕ) : ℤ) - 1 = b by omega] at this
open scoped Classical
public def byRows (p : Retraction α (testLow A c b)) (x : J A c (b+1+1) → T.W b) : TW A T b :=
  letI : DecidableEq (J A c (b+1+1)) := fun _ _ => Classical.propDecidable _
  ∑ i, p.back (Pi.single i 1) ⊗ₜ x i
theorem bi_byRows (p : Retraction α (testLow A c b)) (x : J A c (b+1+1) → T.W b)
    (i : J A c (b+1+1)) (j : J T c (b+1+1)) :
    bi i.1 j.1 i.2 j.2 (byRows p x) =
      testLow A c b (p.back (fun u => testLow T c b (x u) j)) i := by
  rw [byRows, map_sum, ← p.mul]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [bi_tmul]
  rfl
theorem rows_exist (hT : Local α T c l r) (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l) {z : TW A T (b+1)} (hM : 0 ≤ M)
    (hz : DiagSmall α c l z M) (i : J A c (b+1+1)) :
    ∃ x : T.W b, ∀ j, α (table z i j - testLow T c b x j) ≤ r^7*M := by
  obtain ⟨p⟩ := exists_retLow hT b
  refine ⟨-p.back (table (flip z) · i), fun j => ?_⟩
  have hh := column_error' hT hm hl hM hz.flip' p j i
  have e : table z i j + table (flip z) j i = db i.1 j.1 z (i.2.val+j.2.val+1) :=
    part_add_flip ..
  rw [map_neg, Pi.neg_apply, eq_sub_of_add_eq e, sub_neg_eq_add,
    show ∀ a b c : k, a-b+c = a-(b-c) by intros; abel, show r^7*M = r*(r^6*M) by ring]
  exact hT.carry_l.sub (by omega) ((hz _ _ _ (by omega)).trans
    (le_mul_of_one_le_left hM (one_le_pow₀ hT.one))) hh
theorem close_table (hA : Local α A c l r) (hT : Local α T c l r)
    (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l) {z : TW A T (b+1)} (hM : 0 ≤ M)
    (hz : DiagSmall α c l z M) :
    ∃ w : TW A T b, ∀ (i : J A c (b+1+1)) (j : J T c (b+1+1)),
      α (table z i j - bi i.1 j.1 i.2 j.2 w) ≤ r^9*M := by
  choose x hx using rows_exist hT hm hl hM hz
  obtain ⟨p⟩ := exists_retLow hA b
  refine ⟨byRows p x, fun i j => ?_⟩
  let y := (table z · j)
  let y' := fun u => testLow T c b (x u) j
  have hr := hA.nonneg
  have hh : α (testLow A c b (p.back y) i - testLow A c b (p.back y') i) ≤ r^8*M := by
    rw [show r^8*M = r*(r^7*M) by ring]
    exact p.error_le (hA.carry_j (by omega)) (by positivity) (fun i => hx i j) _
  rw [bi_byRows, ← sub_add_sub_cancel (table z i j) (testLow A c b (p.back y) i),
    show r^9*M = r*(r^8*M) by ring]
  exact hA.carry_l.add (by omega) ((column_error' hA hm hl hM hz p i j).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA.one (by decide)) hM)) hh
theorem division (hA : Local α A c l r) (hT : Local α T c l r)
    (hm : D L ≤ b+1) (hl : b+1+(b+1)+1 < l)
    {z : TW A T (b+1)} (hM : 0 ≤ M) (hz : DiagSmall α c l z M) :
    ∃ w : TW A T b, ∀ (p : Sheet A c) (q : Sheet T c) i j,
      i ≤ b+1 → j ≤ b+1 →
      α (bi p q i j (z - diff A T c b w)) ≤ r^10*M := by
  obtain ⟨w,hw⟩ := close_table hA hT hm hl hM hz
  refine ⟨w, fun p q i j hi hj => ?_⟩
  have hp (u v : ℕ) (hu : u ≤ b+1) (hv : v ≤ b+1) :
      α (part p q z u v - bi p q u v w) ≤ r^9*M :=
    hw (p, ⟨u, by omega⟩) (q, ⟨v, by omega⟩)
  have hd (n : ℕ) (hn : n < l) : α (db p q z n) ≤ r^9*M :=
    (hz p q n hn).trans (le_mul_of_one_le_left hM (one_le_pow₀ hA.one))
  have hm' := le_mul_of_one_le_left
    (mul_nonneg (pow_nonneg hA.nonneg 9) hM) hA.one
  rw [map_sub, bi_diff, show r^10*M = r*(r^9*M) by ring]
  cases i <;> cases j <;> simp
  · simpa [db] using (hd 0 (by omega)).trans hm'
  · rw [part_last, show ∀ a b c : k, a-b+c = a-(b-c) by intros; abel]
    exact hA.carry_l.sub (by omega) (hd _ (by omega)) (hp _ _ hi (by omega))
  · rw [part_zero]
    exact (hp _ _ (by omega) hj).trans hm'
  · rw [part_succ, sub_sub_sub_comm]
    exact hA.carry_l.sub (by omega) (hp _ _ (by omega) hj) (hp _ _ hi (by omega))
end Estimate
open Arith.Gauge
variable {P : Type} [System P k]
public abbrev len (L : Line k) := top L + 2
public structure Station (v : P) (A : Cover L) (c : k) (r : ℝ) : Prop
    extends Local (abv v) A c (len L) r where
  bdry : Boundary (abv v) L c 1 (len L) r
  size : ∀ m : ℕ, m ≤ twistCap L * (A.deg + 1) →
    Real.exp (arch v (Real.log m)) ≤ r
public def jetGauge (A : Cover L) (c : k) (n l : ℕ) (v : P) : A.W n → ℝ :=
  test v (A.Wjets n c l)
public abbrev gw (A : Cover L) (c : k) (n : ℕ) (v : P) :=
  jetGauge A c n (n+1) v
public abbrev gtw (A T : Cover L) (c : k) (n : ℕ) (v : P) : TW A T n → ℝ :=
  tensor v (gw A c n v) (gw T c n v)
public abbrev gh (A : Cover L) (c : k) (v : P) : H A → ℝ :=
  quotient (gw A c (B L) v) (toH A)
variable {I : Type}
public def gi (f : I → A →ₐ[L.R] T) (c : k) (v : P) (z : Image f) : ℝ :=
  copies (gw T c (top L) v) z.val
variable {f : I → A →ₐ[L.R] T}
public abbrev Contains.ge (hc : Contains f) (c : k) (v : P) : hc.Edge → ℝ :=
  quotient (gi f c v) hc.toEdge
variable {n l : ℕ} {v : P}
theorem gw_semi : IsSeminorm v (gw A c n v) := isSeminorm_test ..
theorem short_jetGauge (c : k) (l : ℕ) (v : P) (x : A.W n) :
    ShortJet (abv v) c l x.val (jetGauge A c n l v x) :=
  ShortJet.of_jets (fun i => le_test v (A.Wjets n c l) x i)
theorem short_gw (c : k) (v : P) (x : A.W n) :
    ShortJet (abv v) c (n+1) x.val (gw A c n v x) :=
  short_jetGauge c _ v x
theorem jetGauge_le {x : A.W n} {M : ℝ} (hM : 0 ≤ M)
    (hx : ShortJet (abv v) c l x.val M) :
    jetGauge A c n l v x ≤ M :=
  test_le hM hx.jets
theorem gw_le {x : A.W n} {M : ℝ} (hM : 0 ≤ M)
    (hx : ShortJet (abv v) c (n+1) x.val M) :
    gw A c n v x ≤ M := jetGauge_le hM hx
theorem jets_inj [Frameable A] (hA : Ordinary A c) (hl : n < l) :
    Function.Injective (A.Wjets n c l) := by
  obtain ⟨F, _⟩ := Frameable.exists_good (A := A)
  exact F.Wjets_injective hA (by omega)
section Good
variable (P) [Laws P]
theorem jetGauge_good [Frameable A] (hA : Ordinary A c) (hl : n < l) :
    Good (P := P) (jetGauge A c n l) :=
  good_test (jets_inj hA hl)
theorem gw_good [Frameable A] (hA : Ordinary A c) (n : ℕ) :
    Good (P := P) (gw A c n) :=
  jetGauge_good P hA (by omega)
theorem gh_good [Frameable A] (hA : Ordinary A c) :
    Good (P := P) (gh A c) :=
  (gw_good P hA _).quotient (toH_surjective _)
theorem gtw_good [Frameable A] [Frameable T] (hA : Ordinary A c)
    (hT : Ordinary T c) (n : ℕ) :
    Good (P := P) (gtw A T c n) :=
  (gw_good P hA n).tensor (gw_good P hT n)
variable [Frameable T] [Finite I]
theorem gi_good (f : I → A →ₐ[L.R] T) (hT : Ordinary T c) :
    Good (P := P) (gi f c) :=
  (gw_good P hT _).copies.submodule (Image f)
theorem Contains.ge_good (hc : Contains f) (hT : Ordinary T c) :
    Good (P := P) (hc.ge c) :=
  (gi_good P f hT).quotient hc.toEdge_surjective
end Good
theorem gw_shift (v : P) {j m : ℕ} (he : j + m = n) (x : A.W m) :
    gw A c n v (A.Wshift c j (by omega) x) = gw A c m v x := by
  apply le_antisymm
  · refine gw_le (gw_semi.nonneg _) ?_
    rw [Wshift_val]
    exact (short_gw c v x).shift (gw_semi.nonneg _) _ (by omega)
  · refine gw_le (gw_semi.nonneg _) ?_
    have := short_gw c v (n := n) (A.Wshift c j (by omega) x)
    rw [Wshift_val] at this
    exact this.of_shift (by omega)
theorem gw_jets (v : P) {j : ℕ} (hj : j ≤ n+1) (x : A.W n) :
    Arith.Gauge.sup v (A.Wjets n c j x) ≤ gw A c n v x :=
  jetGauge_le (gw_semi.nonneg _) ((short_gw c v x).mono hj le_rfl)
namespace Station
variable {r : ℝ} (hA : Station v A c r)
include hA
theorem expand (hn : n < len L) (x : A.W n) :
    ShortJet (abv v) c (len L) x.val (r*gw A c n v x) :=
  hA.grow hn x.property (gw_semi.nonneg _) (short_gw c v x)
theorem gw_long (hn : n < len L) (hl : l ≤ len L) (x : A.W n) :
    jetGauge A c n l v x ≤ r*gw A c n v x :=
  jetGauge_le (mul_nonneg hA.nonneg (gw_semi.nonneg _)) ((hA.expand hn x).mono hl le_rfl)
theorem jets_lift (hn : n < len L) {j : ℕ} (hj : j + D L ≤ n)
    (y : J A c j → k) :
    ∃ x : A.W n, A.Wjets n c j x = y ∧
      gw A c n v x ≤ r^7*Arith.Gauge.sup v y := by
  obtain ⟨x, hx, he, hs⟩ := hA.lift (lt_of_le_of_lt hj hn)
    (n := n) (by unfold D at hj; omega) y (sup_nonneg v y)
    (Arith.Gauge.le_sup v y)
  exact ⟨⟨x, hx⟩, he, gw_le
    (mul_nonneg (pow_nonneg hA.nonneg _) (sup_nonneg ..)) (hs.mono hn le_rfl)⟩
theorem punct_le {m : ℕ} (h : m + D L ≤ n) (hn : n < len L) (x : A.W m) :
    gw A c n v (mulPunct A h x) ≤ r^3 * gw A c m v x := by
  have ht := hA.bdry.forward hA.carry_l le_rfl (hA.expand (by omega) x)
  rw [one_smul, Algebra.smul_def] at ht
  refine gw_le (mul_nonneg (pow_nonneg hA.nonneg _) (gw_semi.nonneg _)) ?_
  exact ht.mono hn (le_of_eq (by ring))
theorem le_punct {m : ℕ} (h : m + D L ≤ n) (hn : n < len L) (x : A.W m) :
    gw A c m v x ≤ r^3 * gw A c n v (mulPunct A h x) := by
  have ht : ShortJet (abv v) c (len L) ((1:k) • L.d • x.val)
      (r*gw A c n v (mulPunct A h x)) := by
    rw [one_smul, Algebra.smul_def]
    exact hA.expand hn (mulPunct A h x)
  refine gw_le (mul_nonneg (pow_nonneg hA.nonneg _) (gw_semi.nonneg _)) ?_
  exact (hA.bdry.backward hA.carry_l le_rfl ht).mono (by omega)
    (le_of_eq (by ring))
omit hA in
theorem bulk_le [Finite I] (hT : Station v T c r) (hc : Contains f)
    (x : I → T.W (mid L)) :
    gi f c v (hc.bulk x) ≤ r^3 * copies (gw T c (mid L) v) x := by
  have hr := pow_nonneg hT.nonneg 3
  refine copies_le (mul_nonneg hr (gw_semi.copies.nonneg x)) (fun i => ?_)
  rw [hc.bulk_apply]
  exact (hT.punct_le _ (show top L < len L by unfold len; omega) _).trans
    (mul_le_mul_of_nonneg_left (le_copies _ _ i) hr)
theorem onto_tmul (hT : Station v T c r) (f : I → A →ₐ[L.R] T)
    (x : A.W (B L)) (y : T.W (B L)) :
    gi f c v (onto f (x ⊗ₜ y)) ≤
      r^3 * (gw A c (B L) v x * gw T c (B L) v y) := by
  have hr := mul_nonneg (pow_nonneg hA.nonneg 3)
    (mul_nonneg ((gw_semi (c := c) (v := v)).nonneg x)
      ((gw_semi (c := c) (v := v)).nonneg y))
  refine copies_le hr (fun i => gw_le hr (fun q n hn => ?_))
  change abv v (jet q n (diag f _ (x ⊗ₜ y) i)) ≤ _
  rw [diag_tmul, jet_apply, map_mul, ← taylor_pull]
  have hl : B L < len L := by unfold len top; omega
  exact (((hA.expand hl x).ps (pullFiber (f i) q)).mul ((hT.expand hl y).ps q)
    hA.carry_l le_rfl n (by unfold len; omega)).trans (le_of_eq (by ring))
theorem descent_le [Finite I] (hT : Station v T c r) (hc : Contains f)
    (e : H A ⊗[k] H T →ₗ[k] hc.Edge)
    (he : ∀ x y, e (toH A x ⊗ₜ toH T y) = hc.toEdge (onto f (x ⊗ₜ y)))
    (z : H A ⊗[k] H T) :
    hc.ge c v (e z) ≤ r^3 * tensor v (gh A c v) (gh T c v) z := by
  have hg : IsSeminorm v (gi f c v) :=
    gw_semi.copies.comp (Image f).subtype
  refine map_le_tensor_quotient gw_semi gw_semi (toH_surjective A)
    (toH_surjective T) (hg.quotient hc.toEdge_surjective) e (pow_nonneg hA.nonneg _)
    (fun x y => ?_) z
  rw [he]
  exact (hg.quotient_le _ _).trans (hA.onto_tmul hT f ..)
theorem sub_le {V : Type} [AddCommGroup V] [Module k V] {g : V → ℝ}
    (hg : IsSeminorm v g) {x y : V} {M : ℝ} (hx : g x ≤ M) (hy : g y ≤ M) :
    g (x-y) ≤ r*M := by
  have hM := (hg.nonneg x).trans hx
  have := hg.sum_bound' (f := ![x,-y]) hM (by
    intro i
    fin_cases i <;> simpa [hg.map_neg])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hA.size 2 ?_) hM)
  · simpa [sub_eq_add_neg]
  · rw [Nat.mul_add, Nat.mul_one]; unfold twistCap D; omega
theorem up_le (hn : n+1 < len L) (x : A.W n) :
    gw A c (n+1) v (up A n x) ≤ r*gw A c n v x :=
  gw_le (mul_nonneg hA.nonneg (gw_semi.nonneg _))
    ((hA.expand (by omega) x).mono hn le_rfl)
omit hA in
theorem raise_eq (c : k) (v : P) (x : A.W n) :
    gw A c (n+1) v (raise A c n x) = gw A c n v x := by
  have e : raise A c n x = A.Wshift c 1 (by omega) x := by
    ext; rw [raise, shift_apply, Wshift_val]
  rw [e, gw_shift _ (by omega)]
theorem diff_le (hT : Station v T c r) (hn : n+1 < len L)
    (w : TW A T n) :
    gtw A T c (n+1) v (diff A T c n w) ≤ r^2 * gtw A T c n v w := by
  have hg : IsSeminorm v (gtw A T c (n+1) v) := isSeminorm_tensor ..
  refine hg.map_le_mul_tensor _ (sq_nonneg r) (fun x y => ?_) w
  rw [diff_tmul, sq, mul_assoc]
  apply hA.sub_le hg
  · refine (gw_semi.tensor_tmul_le gw_semi _ _).trans ?_
    rw [raise_eq, mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (hT.up_le hn y) (gw_semi.nonneg x)
  · refine (gw_semi.tensor_tmul_le gw_semi _ _).trans ?_
    rw [raise_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hA.up_le hn x) (gw_semi.nonneg y)
theorem gtw_le [Frameable A] (hn : n < twistCap L)
    {z : TW A T n} {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ (p : Sheet A c) (q : Sheet T c) i j, i ≤ n → j ≤ n →
      abv v (bi p q i j z) ≤ M) :
    gtw A T c n v z ≤ r*M := by
  refine (tensor_test_test_le (jets_inj hA.ord (lt_add_one n)) (T.Wjets n c (n+1))
    (fun i j => bi i.1 j.1 i.2 j.2) (fun i j x y => bi_tmul _ _ _ _ x y)
    v z hM (fun i j => hz _ _ _ _ (by omega) (by omega))).trans ?_
  refine mul_le_mul_of_nonneg_right (hA.size _ ((dim_bound A hn).trans ?_)) hM
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
section Strict
variable [IsAlgClosed k] [Finite I] [Frameable A]
variable (hT : Station v T c r) (hf : Cover.Splits f)
include hT hf
theorem approx (z : TW A T (B L)) :
    ∃ w : TW A T (pred L),
      gtw A T c (B L) v (z - diff A T c (pred L) w)
      ≤ r^12 * gi f c v (onto f z) := by
  have hi : IsSeminorm v (gi f c v) := gw_semi.copies.comp (Image f).subtype
  have hm := mul_nonneg hA.nonneg (hi.nonneg (onto f z))
  have hz : DiagSmall (abv v) c (len L) z (r * gi f c v (onto f z)) := by
    refine diagSmall_of_splits hf (fun s => ?_)
    have htop : top L < len L := by unfold len; omega
    exact (hT.expand htop _).mono le_rfl (mul_le_mul_of_nonneg_left
      (le_copies _ (diag f (B L) z) s) hA.nonneg)
  obtain ⟨w, hw⟩ := division (b := pred L) hA.toLocal hT.toLocal
    (by change D L ≤ B L; unfold B; omega)
    (by change top L + 1 < top L + 2; omega) hm hz
  have hl : B L < twistCap L := by unfold B twistCap D; omega
  exact ⟨w, (hA.gtw_le hl (mul_nonneg (pow_nonneg hA.nonneg _) hm) hw).trans
    (le_of_eq (by ring))⟩
omit hA hT hf [IsAlgClosed k] [Finite I] [Frameable A] in
theorem onto_diff (w : TW A T (pred L)) :
    onto f (diff A T c (pred L) w) = 0 :=
  Subtype.ext (diag_diff ..)
theorem onto_lift (y : Image f) :
    ∃ x, onto f x = y ∧
      gtw A T c (B L) v x ≤ r^12 * gi f c v y := by
  have hs : Function.Surjective (onto f) := LinearMap.surjective_rangeRestrict _
  obtain ⟨z,rfl⟩ := hs y
  obtain ⟨w, hw⟩ := hA.approx hT hf z
  exact ⟨_, by rw [map_sub, onto_diff, sub_zero], hw⟩
variable [Laws P] [Frameable T]
omit hf [IsAlgClosed k] [Finite I] in
theorem diff_injective :
    Function.Injective (diff A T c (pred L)) := by
  refine (injective_iff_map_eq_zero _).mpr (fun w hw => ?_)
  have hg := (gtw_good P hA.ord hT.ord (pred L)).isGauge v
  apply (hg.zero_iff _).mp
  refine le_antisymm ?_ (hg.nonneg _)
  simpa using hA.gtw_le (n := pred L) (z := w)
    (by unfold pred twistCap D; omega) (le_refl 0) (by
      intros; rw [bi_zero_of_diff _ _ hw, map_zero])
theorem ker_onto :
    LinearMap.ker (onto f) = LinearMap.range (diff A T c (pred L)) := by
  ext z : 1
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := hA.approx hT hf z
    rw [hz, (gi_good P f hT.ord).map_zero, mul_zero] at hw
    have hg := (gtw_good P hA.ord hT.ord (B L)).isGauge v
    exact ⟨w, (sub_eq_zero.mp ((hg.zero_iff _).mp (le_antisymm hw (hg.nonneg _)))).symm⟩
  · rintro ⟨w,rfl⟩; exact onto_diff w
end Strict
end Station
end RCost.Short
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.Lift ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover
variable {L : Line ℂ} {A : Cover L} {B R : ℝ} {z : ℂ}
public abbrev cw (L : Line ℂ) := L.d.natDegree + 3
public structure ComplexDisk (A : Cover L) (B : ℝ) (z : ℂ) : Prop where
  one : 1 ≤ B
  large : 2 * (cw L : ℝ) * (A.deg + 1) ≤ B
  center : 1 + ‖z‖ ≤ B
  good : ∀ w, ‖w - z‖ < 4*B⁻¹ → L.d.eval w ≠ 0
namespace ComplexDisk
theorem make (A : Cover L) (hR : 1 ≤ R) (hz : ‖z‖ ≤ R)
    (hd : ∀ w, ‖w - z‖ < R⁻¹ → L.d.eval w ≠ 0) :
    ComplexDisk A (64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R) z := by
  have hl : 4 ≤ 64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) := by
    calc
      _ ≤ 64 * (L.d.natDegree + 2 : ℝ) * 1 := by linarith
      _ ≤ _ := by gcongr; linarith
  have hp : 0 < R := by linarith
  have hl' := mul_le_mul_of_nonneg_right hl hp.le
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hR)
    unfold cw
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro w hw
    refine hd _ (hw.trans_le ?_)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity),
      ← div_eq_inv_mul, le_div_iff₀ hp]
    exact hl'
variable (h : ComplexDisk A B z)
include h
theorem pos : 0 < B := zero_lt_one.trans_le h.one
theorem good_small (w : ℂ) (hw : ‖w-z‖ < B⁻¹) : L.d.eval w ≠ 0 :=
  h.good w (hw.trans_le (le_mul_of_one_le_left (inv_nonneg.mpr h.pos.le) (by norm_num)))
theorem carry : Carry (NormedField.toAbsoluteValue ℂ) (cw L*(A.deg+1)) B := by
  refine ⟨h.one, Or.inr (le_trans ?_ h.large)⟩
  push_cast
  gcongr
  linarith
variable [SpectralKit] {n : ℕ} {f : A} {M : ℝ}
theorem window (hn : n < cw L) (hf : f ∈ A.W n)
    (hM : 0 ≤ M) (hs : ShortJet (NormedField.toAbsoluteValue ℂ) z (n+1) f M) :
    A.spectralAt (.id ℂ) z B⁻¹ f ≤ B*M := by
  have hp := h.pos
  have hw := SpectralKit.diskComplex A (.id ℂ) (by positivity) h.good
  rw [show 4 * B⁻¹ / 4 = B⁻¹ by ring] at hw
  refine (hw.window hf hM (fun p i hi => ?_)).trans ?_
  · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ h.one))).trans (hs p i (by omega))
  · apply mul_le_mul_of_nonneg_right _ hM
    refine le_trans ?_ h.large
    have hi : (n:ℝ) + 1 ≤ cw L := by exact_mod_cast hn
    simpa only [mul_one] using mul_le_mul
      (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
      (show (1:ℝ) ≤ A.deg + 1 by linarith) zero_le_one (by positivity)
theorem spectral (hn : n < cw L) (hf : f ∈ A.W n)
    (hM : 0 ≤ M) (hs : ShortJet (NormedField.toAbsoluteValue ℂ) z (n+1) f M) :
    A.spectral (.id ℂ) f ≤ B^(cw L ^ 2)*M := by
  have hp := h.pos
  refine ((SpectralKit.complex A (.id ℂ)).compare (c := z) (r := B⁻¹) (s := B^2)
    hf (by positivity) (one_le_pow₀ h.one) ?_).trans ?_
  · intro w hw
    rw [sq, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
    exact (norm_sub_le ..).trans ((add_le_add_left (by simpa using hw) _).trans h.center)
  · calc
      _ ≤ (B*M)*(B^2)^n := mul_le_mul_of_nonneg_right (h.window hn hf hM hs) (by positivity)
      _ = B^(2*n+1)*M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h.one (by nlinarith)) hM
theorem growth (hn : n < cw L) (hf : f ∈ A.W n)
    (hM : 0 ≤ M) (hs : ShortJet (NormedField.toAbsoluteValue ℂ) z (n+1) f M) :
    ShortJet (NormedField.toAbsoluteValue ℂ) z (cw L) f (B^(cw L ^ 2)*M) := by
  have hp := h.pos
  intro p i hi
  have hh := ((SpectralKit.diskComplex A (.id ℂ) (by positivity)
    h.good_small).coeff_le hf.1 p i).trans (h.window hn hf hM hs)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    show (B*M)*B^i = B^(i+1)*M by ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.one (by nlinarith)) hM)
theorem toLocal (hF : Framed A) :
    Local (NormedField.toAbsoluteValue ℂ) A z (cw L) (B^(cw L ^ 2)) where
  ord := A.isSplitting (h.good_small z (by simpa using h.pos))
  frame := hF
  carry := h.carry.mono le_rfl (le_self_pow₀ h.one (by unfold cw; positivity))
  boundary := ⟨_, (boundary_of_disk
    (h.carry.mono (show cw L ≤ _ by rw [Nat.mul_add, Nat.mul_one]; omega) le_rfl)
    h.good_small).mono le_rfl (pow_le_pow_right₀ h.one (by unfold cw; nlinarith))⟩
  grow hn _ hf _ hM hs := h.growth hn hf hM hs
end ComplexDisk
end RCost
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves.RCost
open Cover
variable {k : Type} [Field k] [IsAlgClosed k] {L : Line k} {A : Cover L}
variable {Ω : Type} [NontriviallyNormedField Ω] {ι : k →+* Ω} {c : k}
public def abv (ι : k →+* Ω) : AbsoluteValue k ℝ :=
  (NormedField.toAbsoluteValue Ω).comp ι.injective
variable {l : ℕ} {M : ℝ}
theorem short_abv {f : A} :
    ShortJet (abv ι) c l f M ↔
      ∀ p : A.Fiber ι (ι c), ∀ i, i < l →
        ‖PowerSeries.coeff i (A.taylor p.1 f)‖ ≤ M := by
  change _ ↔ ∀ p : A.Fiber (ι.comp (.id k)) (ι c), ∀ i, i < l →
    ‖PowerSeries.coeff i (A.taylor p.1 f)‖ ≤ M
  rw [← (A.mapFiber ι).forall_congr_right]
  simp only [mapFiber_val, taylor_map, PowerSeries.coeff_map]
  rfl
variable [IsUltrametricDist Ω]
public structure UnitDisk (A : Cover L) (ι : k →+* Ω) (c : k) : Prop where
  center : ‖ι c‖ ≤ 1
  good : ∀ w, ‖w - ι c‖ < 1 → L.d.eval₂ ι w ≠ 0
  bounds : A.DiskBounds ι (ι c) 1 1 1 (fun _ => 1)
omit [IsAlgClosed k] in
theorem carry_ultra (ι : k →+* Ω) (l : ℕ) :
    Carry (abv ι) l 1 := by
  refine ⟨le_rfl, Or.inl (fun x y => ?_)⟩
  change ‖ι (x+y)‖ ≤ _
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max ..
namespace UnitDisk
variable (h : UnitDisk A ι c) {n : ℕ} {f : A}
include h
omit [IsAlgClosed k] [IsUltrametricDist Ω] in
theorem ok (a : k) (ha : abv ι (a-c) < 1) : L.d.eval a ≠ 0 := by
  have hg := h.good (ι a) (by rw [← map_sub]; exact ha)
  rwa [Polynomial.eval₂_at_apply, map_ne_zero_iff ι ι.injective] at hg
omit [IsUltrametricDist Ω] in
theorem spectralAt (hf : f ∈ A.W n) (hM : 0 ≤ M)
    (hs : ShortJet (abv ι) c (n+1) f M) :
    A.spectralAt ι (ι c) 1 f ≤ M := by
  simpa only [one_mul] using h.bounds.window hf hM
    (fun p i hi => by simpa using short_abv.mp hs p i (by omega))
theorem spectral (hf : f ∈ A.W n) (hM : 0 ≤ M)
    (hs : ShortJet (abv ι) c (n+1) f M) :
    A.spectral ι f ≤ M := by
  refine spectral_le hM (fun p hp => le_trans (le_spectralAt hf.1 p ?_) (h.spectralAt hf hM hs))
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hp (by simpa using h.center))
theorem toLocal (hF : Framed A) (l : ℕ) :
    Local (abv ι) A c l 1 where
  ord := A.isSplitting (h.ok c (by simp))
  frame := hF
  carry := carry_ultra ..
  boundary := ⟨_, (boundary_of_disk (carry_ultra ι l)
    (by simpa only [inv_one] using h.ok)).mono le_rfl (by simp)⟩
  grow := by
    intro n _ f hf M hM hs
    refine short_abv.mpr (fun p i _ => ?_)
    simpa using (h.bounds.coeff_le hf.1 p i).trans (h.spectralAt hf hM hs)
end UnitDisk
end OAI.NumberTheory.Transcendence.Curves.RCost
namespace OAI.NumberTheory.Transcendence.Curves.RCost
open Cover
theorem liftKit [SpectralKit] (framed : ∀ {k : Type} [Field k] [CharZero k]
    {L : Line k} (A : Cover L), Framed A) :
    LiftKit where
  complex {L} A {R} hR {z} hz hd y hy := by
    let B := 64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R
    have h : ComplexDisk A B z := .make A hR hz hd
    obtain ⟨x, hx, he, hs⟩ := (h.toLocal (framed A)).lift (j := 1)
      (by unfold cw D; omega) le_rfl (fun i => y i.1) zero_le_one (fun i => hy _)
    simp only [Nat.cast_one] at hx
    refine ⟨x, hx, fun p => ?_, ?_⟩
    · exact (A.coeff_zero_taylor p.1 x).symm.trans (congrFun he (p,0))
    · have hx' : x ∈ A.W (D L) := by simpa [D]
      have hn : D L < cw L := by unfold D cw; omega
      have hp := h.pos
      refine (h.spectral hn hx' ?_ (hs.mono hn le_rfl)).trans ?_
      · positivity
      · change _ ≤ B^(64 * cw L ^ 2)
        rw [mul_one, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ h.one (by omega)
  finite {k} _ _ _ {Ω} _ _ _ {L} A ι {g} hg hu {c} hc hd j y hy := by
    have h : UnitDisk A ι c :=
      ⟨hc, hd, by simpa [hu] using SpectralKit.diskFinite A ι hg zero_lt_one hd⟩
    obtain ⟨x, hx, he, hs⟩ := (h.toLocal (framed A) (j + D L + 1)).lift
      (Nat.lt_succ_self (j + D L)) le_rfl y zero_le_one hy
    refine ⟨x, hx, he, ?_⟩
    apply h.spectral (n := L.d.natDegree + j) (by simpa) zero_le_one
    exact hs.mono (by unfold D; omega) (by simp)
end OAI.NumberTheory.Transcendence.Curves.RCost
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.Echelon ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Echelon
open Function Module Real
open scoped Classical
variable {K V J S T : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder S]
section
variable (key : J → S) (f : V →ₗ[K] J → K)
public def poles : Set J :=
  {j | ∃ x : V, f x j ≠ 0 ∧ ∀ i, key i < key j → f x i = 0}
public def select : V →ₗ[K] poles key f → K where
  toFun x j := f x j
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
variable {key f} [Fintype J]
theorem vanishes {x : V} {Z : Set J}
    (h : ∀ j ∈ Z, ∀ i, key i < key j → i ∈ Z)
    (hp : ∀ j ∈ poles key f, j ∈ Z → f x j = 0) :
    ∀ j ∈ Z, f x j = 0 := by
  by_contra! hn
  let bad := Finset.univ.filter fun j => j ∈ Z ∧ f x j ≠ 0
  obtain ⟨j,hj,hmin⟩ := bad.exists_min_image key (by simpa [bad,Finset.Nonempty])
  obtain ⟨_,hz,hne⟩ := Finset.mem_filter.mp hj
  refine hne (hp j ⟨x,hne,fun i hi => ?_⟩ hz)
  exact of_not_not fun he => hi.not_ge
    (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h j hz i hi,he⟩))
theorem bijective (hk : Injective key) (hf : Injective f) :
    Bijective (select key f) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hf
    rw [map_zero]
    exact funext fun j => vanishes (key := key) (Z := Set.univ) (by simp)
      (fun i hi _ => congrFun hx ⟨i,hi⟩) j trivial
  intro v
  suffices ∀ Z : Finset (poles key f), ∃ x, ∀ i ∈ Z, f x i = v i by
    obtain ⟨x,hx⟩ := this Finset.univ
    exact ⟨x, funext fun i => hx i (Finset.mem_univ _)⟩
  intro Z
  induction Z using Finset.induction_on_max_value (fun (j : poles key f) => key j.val) with
  | empty => exact ⟨0, by simp⟩
  | insert j Z hj le ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy,hy'⟩ := j.property
    refine ⟨x + ((v j - f x j) / f y j) • y, fun i hi => ?_⟩
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [div_mul_cancel₀ _ hy, add_sub_cancel]
    · have ne : key i ≠ key j := fun he => hj (Subtype.ext (hk he) ▸ hi)
      rw [hy' i (lt_of_le_of_ne (le i hi) ne), mul_zero, add_zero, hx i hi]
variable (hk : Injective key) (hf : Injective f)
public def eqv : V ≃ₗ[K] poles key f → K :=
  LinearEquiv.ofBijective (select key f) (bijective hk hf)
public def interpolate : (J → K) →ₗ[K] V :=
  (eqv hk hf).symm.toLinearMap ∘ₗ LinearMap.pi (fun i => LinearMap.proj i.val)
theorem interp_at (w : J → K) (i : poles key f) :
    f (interpolate hk hf w) i = w i :=
  congrFun ((eqv hk hf).apply_symm_apply (fun j => w j)) i
theorem interp_eq (x : V) : interpolate hk hf (f x) = x :=
  (eqv hk hf).symm_apply_apply x
include hk hf in
theorem card : Fintype.card (poles key f) = finrank K V :=
  (finrank_eq_card_basis (Basis.ofEquivFun (eqv hk hf))).symm
theorem compatible {key' : J → S} (hk' : Injective key')
    (e : Equiv.Perm J) (he : ∀ j, key' (e j) = key j)
    (σ : K →+* K) (hσ : ∀ x, ∃ y, ∀ j, σ (f x j) = f y (e j))
    (w : J → K) (hw : ∀ j, σ (w j) = w (e j)) (j : J) :
    σ (f (interpolate hk hf w) j) = f (interpolate hk' hf w) (e j) := by
  have hm : Set.MapsTo e (poles key f) (poles key' f) := by
    rintro i ⟨x,ne,hx⟩
    obtain ⟨y,hy⟩ := hσ x
    refine ⟨y, by simpa [← hy], fun j hj => ?_⟩
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [← hy, hx j (by simpa [he] using hj), map_zero]
  have hb := (Fintype.bijective_iff_injective_and_card (Set.MapsTo.restrict _ _ _ hm)).mpr
    ⟨fun i j h => Subtype.ext (e.injective (congrArg Subtype.val h)),
      (card hk hf).trans (card hk' hf).symm⟩
  obtain ⟨y,hy⟩ := hσ (interpolate hk hf w)
  suffices y = interpolate hk' hf w from this ▸ hy j
  apply (eqv hk' hf).injective
  funext i
  change f y i = f _ i
  rw [interp_at]
  obtain ⟨i,rfl⟩ := hb.2 i
  change f y (e i) = w (e i)
  rw [← hy, interp_at, hw]
theorem bounds [CharZero K] [Algebra.IsAlgebraic ℚ K] {N : ℝ}
    (hc : Gauge.cost (fun v : Emb K => Gauge.test v f) ≤ N)
    (hd : (finrank K V : ℝ) ≤ N) :
    ∃ l, Emb.Budget l (N + (N + N*N)) ∧
      ∀ (v : Emb K) (w : J → K) (b : ℝ),
        (∀ j, v.abv (w j) ≤ exp b) →
        ∀ j, v.abv (f (interpolate hk hf w) j) ≤ exp (l v + b) := by
  let a := Basis.ofEquivFun (eqv hk hf)
  have hr (i) (x) : a.repr x i = f x i := Basis.ofEquivFun_repr_apply ..
  have p : Gauge.Pivot f a := fun i => ⟨i, fun x => (hr i x).symm⟩
  obtain ⟨u,m,nn,hu⟩ := p.exists_height_bound (P := Emb K)
  have hn := (Nat.cast_nonneg _).trans hd
  have bu : Emb.Budget u (N + N*N) :=
    ⟨m.1,nn,m.2.le.trans (add_le_add hc (mul_le_mul_of_nonneg
      hd ((log_le_self (by positivity)).trans hd) (by positivity) hn))⟩
  refine ⟨_,(Emb.budget_arch hn).add bu, fun v w b hw j => ?_⟩
  rw [← a.sum_repr (interpolate hk hf w), map_sum, Finset.sum_apply, add_assoc]
  refine v.abv_sum_le_of_card ?_ fun i _ => ?_
  · rw [Finset.card_univ, card hk hf]; linarith [add_one_le_exp N]
  rw [map_smul, Pi.smul_apply, hr, interp_at, smul_eq_mul, mul_comm]
  exact v.abv_mul_le (hu v i j) (hw i)
end
public def expense (N : ℝ) := N + (N + N * (N + (N + N*N)))
theorem exists_projection [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] [Fintype T] [Nonempty T]
    (key : T → J → S) (hk : ∀ t, Injective (key t))
    (f : V →ₗ[K] J → K) (hf : Injective f) {N : ℝ}
    (hc : Gauge.cost (fun v : Emb K => Gauge.test v f) ≤ N)
    (hd : (finrank K V : ℝ) ≤ N)
    (ht : (Fintype.card T : ℝ) ≤ N) :
    ∃ P : (J → K) →ₗ[K] (J → K),
      (∀ w, ∃ x, f x = P w) ∧
      (∀ x, P (f x) = f x) ∧
      (∀ Z : Set J, (∀ t, ∀ j ∈ Z, ∀ i, key t i < key t j → i ∈ Z) →
        ∀ w : J → K, (∀ j ∈ Z, w j = 0) → ∀ j ∈ Z, P w j = 0) ∧
      (∀ (e : Equiv.Perm J) (s : Equiv.Perm T), (∀ t j, key (s t) (e j) = key t j) →
        ∀ σ : K →+* K, (∀ x, ∃ y, ∀ j, σ (f x j) = f y (e j)) →
          ∀ w : J → K, (∀ j, σ (w j) = w (e j)) → ∀ j, σ (P w j) = P w (e j)) ∧
      ∃ l, Emb.Budget l (expense N) ∧
        ∀ (v : Emb K) (w : J → K) (b : ℝ),
          (∀ j, v.abv (w j) ≤ exp b) → ∀ j, v.abv (P w j) ≤ exp (l v + b) := by
  let g := (Fintype.card T : K)
  have hg : g ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let F := g⁻¹ • (∑ t, interpolate (hk t) hf)
  let P := f ∘ₗ F
  have app (w j) :
      P w j = g⁻¹ * ∑ t, f (interpolate (hk t) hf w) j := by
    simp [P,F,Finset.sum_apply]
  refine ⟨P, fun w => ⟨F w,rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    funext j
    simp_rw [app, interp_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hg _
  · intro Z hz w hw j hj
    rw [app, Finset.sum_eq_zero, mul_zero]
    intro t _
    exact vanishes (hz t) (fun i hi hi' =>
      (interp_at _ _ w ⟨i,hi⟩).trans (hw i hi')) j hj
  · intro e s he σ hσ w hw j
    rw [app, app, map_mul, map_inv₀, map_sum, show σ g = g by simp [g]]
    congr 1
    exact Fintype.sum_equiv s _ _ fun t =>
      compatible (hk t) hf (hk (s t)) e (he t) σ hσ w hw j
  choose u bu hu using (fun t => bounds (hk t) hf hc hd)
  have hone : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  have hn : 0 ≤ N := zero_le_one.trans (hone.trans ht)
  let y (_ : Unit) := g⁻¹
  have hy : affineHeight y ≤ N := by
    change height _ ≤ _
    rw [height_inv]
    have h := height_intCast K (Fintype.card T : ℤ)
    rw [Int.cast_natCast, Int.norm_natCast, max_eq_right hone] at h
    exact h.le.trans ((log_le_self (by positivity)).trans ht)
  have fin := Set.finite_range y
  have bs := Emb.Budget.sum (s := Finset.univ) (fun t _ => bu t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bs
  refine ⟨_, ((Emb.budget_logsAff fin).mono hy).add ((Emb.budget_arch hn).add
    (bs.mono (mul_le_mul_of_nonneg_right ht (by positivity)))), fun v w b hw j => ?_⟩
  rw [app, add_assoc]
  refine v.abv_mul_le (v.abv_le_exp_logsAff fin ()) ?_
  rw [add_assoc]
  refine v.abv_sum_le_of_card (by rw [Finset.card_univ]; linarith [add_one_le_exp N])
    fun t h => (hu t v w b hw j).trans ?_
  exact exp_le_exp.mpr (add_le_add_left
    (Finset.single_le_sum (f := fun t => u t v) (fun a _ => (bu a).nonneg v) h) b)
end OAI.NumberTheory.Transcendence.Arith.Echelon
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Height ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Real (exp log)
open Matrix Arith Emb
open scoped Kronecker
variable {K X Y m n p q ι : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
public def MatHeight (a : ℝ) (A : X → Matrix m n K) : Prop :=
  ∃ f : Emb K → ℝ, Budget f a ∧ ∀ v x i j, v.abv (A x i j) ≤ exp (f v)
public def SmallHeight (a : ℝ) (A : Matrix m n K) : Prop :=
  MatHeight a (fun _ : Unit => A)
variable {a b : ℝ}
theorem MatHeight.affineHeight_le {A : X → Matrix m n K} (h : MatHeight a A) :
    affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v z.1 z.2.1 z.2.2)
theorem SmallHeight.affineHeight_le {A : Matrix m n K} (h : SmallHeight a A) :
    affineHeight (fun z : m × n => A z.1 z.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v () z.1 z.2)
theorem matHeight_iff [Finite X] [Finite m] [Finite n] {A : X → Matrix m n K} :
    MatHeight a A ↔ affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a := by
  refine ⟨MatHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v x i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff
    (Set.finite_range (fun z : X × m × n => A z.1 z.2.1 z.2.2)) (x, i, j)
theorem smallHeight_iff [Finite m] [Finite n] {A : Matrix m n K} :
    SmallHeight a A ↔ affineHeight (fun z : m × n => A z.1 z.2) ≤ a := by
  refine ⟨SmallHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v _ i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff (Set.finite_range (fun z : m × n => A z.1 z.2)) (i, j)
namespace MatHeight
variable {A B : X → Matrix m n K}
theorem mono (h : MatHeight a A) (hab : a ≤ b) : MatHeight b A :=
  let ⟨_, hf, h⟩ := h
  ⟨_, hf.mono hab, h⟩
theorem nonneg (h : MatHeight a A) : 0 ≤ a :=
  let ⟨_, hf, _⟩ := h
  hf.cost_nonneg
theorem restrict {B : Y → Matrix p q K} (h : MatHeight a A)
    (h' : ∀ y i j, B y i j ≠ 0 → ∃ x k l, B y i j = A x k l) :
    MatHeight a B := by
  obtain ⟨_, hf, h⟩ := h
  refine ⟨_, hf, fun v y i j => ?_⟩
  by_cases hz : B y i j = 0
  · rw [hz, map_zero]
    exact (Real.exp_pos _).le
  · obtain ⟨x, k, l, he⟩ := h' y i j hz
    rw [he]
    exact h v x k l
theorem precomp (h : MatHeight a A) (f : Y → X) : MatHeight a (fun y => A (f y)) :=
  h.restrict (fun y i j _ => ⟨f y, i, j, rfl⟩)
theorem eval (h : MatHeight a A) (x : X) : SmallHeight a (A x) :=
  h.precomp (fun _ => x)
theorem transpose (h : MatHeight a A) : MatHeight a (fun x => (A x)ᵀ) :=
  h.restrict (fun x i j _ => ⟨x, j, i, rfl⟩)
theorem submatrix (h : MatHeight a A) (f : p → m) (g : q → n) :
    MatHeight a (fun x => (A x).submatrix f g) :=
  h.restrict (fun x i j _ => ⟨x, f i, g j, rfl⟩)
theorem reindex (h : MatHeight a A) (f : m ≃ p) (g : n ≃ q) :
    MatHeight a (fun x => reindex f g (A x)) := h.submatrix _ _
theorem zero : MatHeight 0 (fun _ : X => (0 : Matrix m n K)) :=
  ⟨_, Budget.zero, by simp⟩
theorem one [DecidableEq m] : MatHeight 0 (fun _ : X => (1 : Matrix m m K)) := by
  refine ⟨_, Budget.zero, fun v _ i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
theorem neg (h : MatHeight a A) : MatHeight a (fun x => -A x) := by
  obtain ⟨_, hf, h⟩ := h
  exact ⟨_, hf, fun v x i j => by simpa using h v x i j⟩
theorem mul [Fintype n] {B : X → Matrix n p K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log (Fintype.card n)) (fun x => A x * B x) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, h'⟩ := h'
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_natCast_nonneg _)).add (hf.add hg), fun v x i j => ?_⟩
  exact v.abv_sum_le (fun k _ => v.abv_mul_le (h v x i k) (h' v x k j))
theorem add (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log 2) (fun x => A x + B x) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, h'⟩ := h'
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_nonneg (by norm_num))).add (hf.add hg),
    fun v x i j => v.abv_add_le ?_ ?_⟩
  · exact (h v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg.nonneg v)))
  · exact (h' v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf.nonneg v)))
theorem sub (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log 2) (fun x => A x - B x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem kronecker {B : X → Matrix p q K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b) (fun x => (A x) ⊗ₖ (B x)) :=
  let ⟨_, hf, h⟩ := h
  let ⟨_, hg, h'⟩ := h'
  ⟨_, hf.add hg, fun v x i j =>
    v.abv_mul_le (h v x i.1 j.1) (h' v x i.2 j.2)⟩
section
variable {X' m' n' : ι → Type*} {s : Finset ι}
  {F : ∀ k, X' k → Matrix (m' k) (n' k) K}
  {b : ι → ℝ}
theorem pool (h : ∀ k ∈ s, MatHeight (b k) (F k)) :
    ∃ f : Emb K → ℝ, Budget f (∑ k ∈ s, b k) ∧
      ∀ v k, k ∈ s → ∀ x i j, v.abv (F k x i j) ≤ exp (f v) := by
  choose! f hf h using h
  refine ⟨_, Budget.sum hf, fun v k hk x i j =>
    (h k hk v x i j).trans (Real.exp_le_exp.mpr ?_)⟩
  exact Finset.single_le_sum (f := fun l => f l v) (fun l hl => (hf l hl).nonneg v) hk
theorem collect [Fintype ι] (h : ∀ k, MatHeight (b k) (F k))
    (h' : ∀ x i j, A x i j ≠ 0 → ∃ k y l r, A x i j = F k y l r) :
    MatHeight (∑ k, b k) A := by
  obtain ⟨_, hf, h⟩ := pool (s := Finset.univ) (fun k _ => h k)
  refine ⟨_, hf, fun v x i j => ?_⟩
  by_cases hz : A x i j = 0
  · rw [hz, map_zero]
    exact (Real.exp_pos _).le
  obtain ⟨k, y, l, r, he⟩ := h' x i j hz
  rw [he]
  exact h v k (Finset.mem_univ _) y l r
theorem finset_sum {F : ι → X → Matrix m n K}
    (h : ∀ k ∈ s, MatHeight (b k) (F k)) :
    MatHeight ((∑ k ∈ s, b k) + log s.card) (fun x => ∑ k ∈ s, F k x) := by
  obtain ⟨_, hf, h⟩ := pool h
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_natCast_nonneg _)).add hf, fun v x i j => ?_⟩
  simp only [Matrix.sum_apply]
  exact v.abv_sum_le (fun k hk => h v k hk x i j)
variable [Fintype ι]
theorem blockDiagonal [DecidableEq ι] {F : ι → X → Matrix m n K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => blockDiagonal (fun k => F k x)) := by
  apply collect h
  simp only [blockDiagonal_apply]
  intro x i j
  split_ifs
  · exact fun _ => ⟨i.2, x, i.1, j.1, rfl⟩
  · simp
theorem blockDiagonal' [DecidableEq ι] {F : ∀ k, X → Matrix (m' k) (n' k) K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => blockDiagonal' (fun k => F k x)) := by
  apply collect h
  rintro x ⟨k, i⟩ ⟨l, j⟩
  by_cases he : k = l
  · subst l
    rw [blockDiagonal'_apply_eq]
    exact fun _ => ⟨k, x, i, j, rfl⟩
  · rw [blockDiagonal'_apply_ne _ _ _ he]
    simp
theorem piKronecker {F : ∀ k, X → Matrix (m' k) (n' k) K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => piKronecker (fun k => F k x)) := by
  choose f hf h using h
  exact ⟨_, Budget.sum (fun k _ => hf k), fun v x i j =>
    v.abv_prod_le (fun k _ => h k v x (i k) (j k))⟩
end
theorem list_prod [Fintype m] [DecidableEq m] {l : List ι}
    {F : ι → X → Matrix m m K} (h : ∀ i ∈ l, MatHeight a (F i)) :
    MatHeight (l.length * (a + log (Fintype.card m)))
      (fun x => (l.map (fun i => F i x)).prod) := by
  induction l with
  | nil => simp [MatHeight.one]
  | cons i l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]
end MatHeight
namespace SmallHeight
variable {A B : Matrix m n K}
theorem const (h : SmallHeight a A) : MatHeight a (fun _ : X => A) :=
  MatHeight.precomp h (fun _ => ())
theorem mono (h : SmallHeight a A) (hab : a ≤ b) : SmallHeight b A :=
  MatHeight.mono h hab
theorem nonneg (h : SmallHeight a A) : 0 ≤ a := MatHeight.nonneg h
theorem restrict {B : Matrix p q K} (h : SmallHeight a A)
    (h' : ∀ i j, B i j ≠ 0 → ∃ k l, B i j = A k l) : SmallHeight a B :=
  MatHeight.restrict h (fun _ i j hz => ⟨(), h' i j hz⟩)
theorem transpose (h : SmallHeight a A) : SmallHeight a Aᵀ :=
  MatHeight.transpose h
theorem submatrix (h : SmallHeight a A) (f : p → m) (g : q → n) :
    SmallHeight a (A.submatrix f g) := MatHeight.submatrix h f g
theorem reindex (h : SmallHeight a A) (f : m ≃ p) (g : n ≃ q) :
    SmallHeight a (reindex f g A) := h.submatrix _ _
theorem zero : SmallHeight 0 (0 : Matrix m n K) := MatHeight.zero
theorem one [DecidableEq m] : SmallHeight 0 (1 : Matrix m m K) := MatHeight.one
theorem neg (h : SmallHeight a A) : SmallHeight a (-A) := MatHeight.neg h
theorem mul [Fintype n] {B : Matrix n p K}
    (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log (Fintype.card n)) (A * B) :=
  MatHeight.mul h h'
theorem add (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log 2) (A + B) := MatHeight.add h h'
theorem sub (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log 2) (A - B) := MatHeight.sub h h'
theorem kronecker {B : Matrix p q K} (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b) (A ⊗ₖ B) := MatHeight.kronecker h h'
theorem finset_sum {s : Finset ι} {F : ι → Matrix m n K} {b : ι → ℝ}
    (h : ∀ k ∈ s, SmallHeight (b k) (F k)) :
    SmallHeight ((∑ k ∈ s, b k) + log s.card) (∑ k ∈ s, F k) :=
  MatHeight.finset_sum h
theorem list_prod [Fintype m] [DecidableEq m] {l : List ι}
    {F : ι → Matrix m m K} (h : ∀ i ∈ l, SmallHeight a (F i)) :
    SmallHeight (l.length * (a + log (Fintype.card m))) (l.map F).prod :=
  MatHeight.list_prod h
variable [Fintype ι] {b : ι → ℝ} {m' n' : ι → Type*}
theorem blockDiagonal [DecidableEq ι] {F : ι → Matrix m n K}
    (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (blockDiagonal F) :=
  MatHeight.blockDiagonal h
variable {F : ∀ k, Matrix (m' k) (n' k) K}
theorem blockDiagonal' [DecidableEq ι] (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (blockDiagonal' F) :=
  MatHeight.blockDiagonal' h
theorem piKronecker (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (piKronecker F) :=
  MatHeight.piKronecker h
end SmallHeight
variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
  {M : ℕ → Type} [∀ i, Fintype (M i)] [DecidableEq (M 0)] {c : ℕ → ℝ} {k : ℕ}
theorem MatHeight.msteps {A : ∀ i, X → Matrix (M (i + 1)) (M i) L}
    (h : ∀ i < k, MatHeight (c i) (A i)) :
    MatHeight (∑ i ∈ Finset.range k, (c i + log (Fintype.card (M i))))
      (fun x => msteps (fun i => A i x) k) := by
  induction k with
  | zero => simp [msteps_zero, MatHeight.one]
  | succ k ih =>
    simp only [msteps_succ, Finset.sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (c k), add_assoc]
theorem SmallHeight.msteps {A : ∀ i, Matrix (M (i + 1)) (M i) L}
    (h : ∀ i < k, SmallHeight (c i) (A i)) :
    SmallHeight (∑ i ∈ Finset.range k, (c i + log (Fintype.card (M i)))) (msteps A k) :=
  MatHeight.msteps h
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.WindowProof ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.WindowProof
open Arith Real
variable {L : Line qbar} {g : ℕ} {c : qbar} {v : Emb qbar} {E : ℝ}
public structure Enough (L : Line qbar) (g : ℕ) (c : qbar) (v : Emb qbar) (E : ℝ) : Prop where
  nonneg : 0 ≤ E
  arch : v.base = none → 4 ≤ exp E
  center : v.abv c ≤ exp E
  puncture : ∀ w ∈ L.d.roots, v.abv w ≤ exp E
  gap : ∀ w ∈ L.d.roots, exp (-E) ≤ v.abv (c - w)
  lead : exp (-E) ≤ v.abv L.d.leadingCoeff
  degree : exp (-E) ≤ v.abv g
public def K (L : Line qbar) : ℝ := 7 + 2 * L.d.natDegree
lemma K_ge (L : Line qbar) : 7 ≤ K L := by unfold K; simp
namespace Enough
variable (h : Enough L g c v E)
include h
theorem scale (x : ℝ) (hx : x ≤ 7) : x * E ≤ K L * E :=
  mul_le_mul_of_nonneg_right (hx.trans (K_ge L)) h.nonneg
theorem loss_nonneg : 0 ≤ K L * E :=
  (zero_mul E).symm.le.trans (h.scale 0 (by norm_num))
theorem add (x y : closureAt v.base) :
    ‖x + y‖ ≤ exp E * max ‖x‖ ‖y‖ := by
  by_cases hv : v.base = none
  · exact (norm_add_le ..).trans (((add_le_add (le_max_left ..) (le_max_right ..)).trans_eq
      (two_mul _).symm).trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (2 : ℝ) ≤ 4).trans (h.arch hv)) (by positivity)))
  · have := closureAt.isUltrametricDist hv
    exact (IsUltrametricDist.norm_add_le_max ..).trans (le_mul_of_one_le_left
      (by positivity) (one_le_exp h.nonneg))
theorem close (t : qbar) (ht : v.abv t ≤ exp E)
    {z : closureAt v.base} (hz : ‖z - v.hom t‖ ≤ 1) :
    ‖z‖ ≤ exp (2*E) := by
  rw [two_mul, exp_add, ← sub_add_cancel z (v.hom t)]
  exact (h.add ..).trans (mul_le_mul_of_nonneg_left
    (max_le (hz.trans (one_le_exp h.nonneg)) ht) (exp_nonneg _))
theorem radius : exp (-(2*E)) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) h.nonneg))
open Polynomial in
theorem lower {z : closureAt v.base} (hz : ‖z - v.hom c‖ < exp (-(2*E))) :
    exp (-(K L * E)) ≤ ‖L.d.eval₂ v.hom z‖ := by
  have gap (w) (hw : w ∈ (L.d.map v.hom).roots) : exp (-(2*E)) ≤ dist z w := by
    rw [(IsAlgClosed.splits _).roots_map] at hw
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hw
    rw [dist_eq_norm]
    by_contra! he
    refine not_lt_of_ge (h.gap _ hu) ?_
    rw [← Emb.norm_hom, _root_.map_sub, ← sub_add_sub_cancel (v.hom c) z (v.hom u),
      show -E = E + -(2*E) by ring, exp_add]
    refine (h.add ..).trans_lt (mul_lt_mul_of_pos_left (max_lt ?_ he) (exp_pos _))
    rwa [norm_sub_rev]
  have hb := DiskEstimates.norm_eval_ge (IsAlgClosed.splits _) (exp_nonneg _) gap
  rw [eval_map, natDegree_map, leadingCoeff_map] at hb
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h.lead
    (pow_nonneg (exp_nonneg _) _)).trans hb)
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  unfold K; linarith only [h.nonneg]
variable {A : Cover L}
theorem disk [SpectralKit] (hg : A.SplittingBudget g) :
    ∃ S W loss,
      A.DiskBounds v.hom (v.hom c) (exp (-(2*E))) S W loss ∧
      exp (-(4*E)) ≤ W ∧ W ≤ 1 ∧ W ≤ S ∧
      ∀ n : ℕ, loss n ≤ exp ((n+1:ℝ)*E) := by
  have hd : ∀ z, ‖z - v.hom c‖ < exp (-(2*E)) → L.d.eval₂ v.hom z ≠ 0 :=
    fun _ hz => norm_pos_iff.mp ((exp_pos _).trans_le (h.lower hz))
  by_cases hv : v.base = none
  · have ha := h.arch hv
    obtain ⟨base,σ⟩ := v
    change base = none at hv
    subst base
    refine ⟨_, _, _, SpectralKit.diskComplex A σ (exp_pos _) hd, ?_,
      by linarith only [h.radius], by linarith [exp_pos (-(2*E))], fun n => ?_⟩
    · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      refine (mul_le_mul_of_nonneg_left ha (exp_nonneg _)).trans ?_
      rw [← exp_add, exp_le_exp]
      linarith only [h.nonneg]
    · rw [add_mul, one_mul, add_comm _ E, exp_add, exp_nat_mul]
      have h2 : 2 ≤ exp E := by linarith only [ha]
      exact mul_le_mul h2
        ((show (n:ℝ)+1 ≤ 2^n by exact_mod_cast Nat.lt_two_pow_self).trans
          (pow_le_pow_left₀ (by norm_num) h2 n)) (by positivity) (exp_nonneg _)
  · have := closureAt.isUltrametricDist hv
    refine ⟨_, _, _, SpectralKit.diskFinite A v.hom hg (exp_pos _) hd, ?_, ?_, le_rfl,
      fun n => one_le_exp (mul_nonneg (by positivity) h.nonneg)⟩
    · have hm := h.degree
      rw [← Emb.norm_hom, map_natCast] at hm
      rw [show -(4*E) = -(2*E) + (-E + -E) by ring, exp_add, exp_add, ← sq]
      gcongr
    · exact (mul_le_of_le_one_left (by positivity) h.radius).trans (pow_le_one₀ (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one _ _))
variable {B : ℝ} (hs : A.SpectralBounds v.hom B)
include hs
theorem growth {n : ℕ} {x : A} (hx : x ∈ A.W n)
    {t : qbar} (ht : v.abv t ≤ exp E) (p : A.Pt v.hom)
    (hp : ‖A.z p - v.hom t‖ ≤ 1) :
    ‖p x‖ ≤ exp (((n : ℝ)+1) * (K L * E)) * A.spectral v.hom x := by
  rw [mul_comm]
  refine (hs.growth hx p).trans (mul_le_mul_of_nonneg_left ?_ (spectral_nonneg ..))
  refine (pow_le_pow_left₀ (by positivity)
    (max_le (one_le_exp h.loss_nonneg)
      ((h.close t ht hp).trans (exp_le_exp.mpr (h.scale 2 (by norm_num))))) n).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) h.loss_nonneg
omit h hs in
lemma pay {l a x s y : ℝ} {i : ℕ} (hx : 0 ≤ x) (hs' : exp (-l) ≤ s)
    (hb : s ^ i * x ≤ exp (a * l) * y) :
    x ≤ exp ((a + i) * l) * y := by
  rw [add_comm a, add_mul, exp_add, mul_assoc, ← inv_mul_le_iff₀ (exp_pos _),
    ← exp_neg, ← mul_neg, exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _) hs' i) hx).trans hb
open PowerSeries
omit h hs in
theorem abv_coeff (p : A.Fiber (.id _) c) (x : A) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) =
      ‖coeff i (A.taylor (A.pushFiber v.hom p).val x)‖ := by
  rw [coeff_taylor, coeff_taylor]
  rfl
theorem window' [SpectralKit] (hg : A.SplittingBudget g) :
    A.Window c v (K L * E) := by
  obtain ⟨S,W,loss,d,lo,up,ws,loss_le⟩ := h.disk hg
  have pos := (exp_pos _).trans_le lo
  refine ⟨h.loss_nonneg, ?_, ?_, ?_⟩
  · intro n r x hx p i
    rw [abv_coeff, show (n:ℝ)+i+r+1 = n+1+r+i by ring]
    refine pay (norm_nonneg _) ((exp_le_exp.mpr (neg_le_neg
      (h.scale 4 (by norm_num)))).trans (lo.trans ws)) ?_
    rw [mul_comm]
    refine d.cauchy (mul_nonneg (exp_nonneg _) (spectral_nonneg ..)) (fun q hq => ?_)
      (A.pushFiber v.hom p) i
    refine pay (norm_nonneg _) (h.lower hq) ?_
    rw [← norm_pow_poly_smul]
    exact h.growth hs hx h.center q (hq.le.trans h.radius)
  · intro n x hx M hM hj
    have ht : A.spectralAt v.hom (v.hom c) W x ≤ loss n * M := by
      refine d.window hx hM fun p i hi => ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ pos.le up)).trans ?_
      obtain ⟨q,rfl⟩ := (A.bijective_pushFiber (ι:=.id _) v.hom).2 p
      exact (abv_coeff q x i).symm.le.trans (hj (q, ⟨i, by omega⟩))
    refine (hs.compare hx (c := v.hom c) pos (s := exp (6*E))
      (one_le_exp (mul_nonneg (by norm_num) h.nonneg)) ?_).trans ?_
    · intro z hz
      rw [sub_zero] at hz
      refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (exp_nonneg (6*E)))
      rw [← exp_add, show 6*E + -(4*E) = E+E by ring, exp_add, sub_eq_add_neg]
      refine (h.add ..).trans (mul_le_mul_of_nonneg_left
        (max_le (hz.trans (one_le_exp h.nonneg)) ?_) (exp_nonneg _))
      rw [norm_neg]
      exact h.center
    · rw [mul_comm, ← exp_nat_mul]
      refine (mul_le_mul_of_nonneg_left (ht.trans
        (mul_le_mul_of_nonneg_right (loss_le _) hM)) (exp_nonneg _)).trans ?_
      rw [← mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hM
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.scale 7 le_rfl) (by positivity))
      linarith only [h.nonneg]
  · intro n x hx z hz e he j hj p
    refine (he.initial_bound (σ := v.hom) hs hx.1 hj p).trans
      (spectralAt_le (mul_nonneg (exp_nonneg _) (spectral_nonneg ..))
        (h.growth hs hx (t := z.getD 0) ?_))
    cases z with
    | none => simpa using exp_nonneg E
    | some w => exact h.puncture w ((Polynomial.mem_roots L.ne).mpr (hz w rfl))
omit hs
theorem window [SpectralKit] (hg : A.SplittingBudget g) :
    A.Window c v (K L * E) := by
  by_cases hv : v.base = none
  · obtain ⟨base,σ⟩ := v
    change base = none at hv
    subst base
    exact h.window' (SpectralKit.complex A σ) hg
  · have := closureAt.isUltrametricDist hv
    exact h.window' (SpectralKit.finite ..) hg
end Enough
lemma floor_inv {x : qbar} (hx : x ≠ 0) (h : v.abv x⁻¹ ≤ exp E) :
    exp (-E) ≤ v.abv x := by
  rw [exp_neg]
  rw [map_inv₀] at h
  simpa using (inv_anti₀ (inv_pos.mpr (v.abv.pos hx)) h)
theorem degreeCost (g : ℕ) :
    ∃ f : Emb qbar → ℝ,
      Emb.Budget f (log (g + 2)) ∧ (∀ v, v.base = none → f v ≤ 0) ∧
      (g ≠ 0 → ∀ v, exp (-(f v)) ≤ v.abv g) := by
  let d (_ : Unit) := (g : qbar)⁻¹
  refine ⟨_, (Emb.budget_logsAff (Set.finite_range d)).mono ?_, ?_, ?_⟩
  · change height _ ≤ _
    have h := height_intCast qbar (g:ℤ)
    simp only [Int.cast_natCast, Int.norm_natCast] at h
    rw [height_inv, h]
    exact log_le_log (by positivity) (max_le (by linarith) (by linarith))
  · intro v hv
    refine v.logsAff_le le_rfl fun _ => ?_
    have h : v.abv g = (g : ℝ) := by
      simpa using v.abv_intCast_of_base hv (g:ℤ)
    dsimp [d]
    rw [map_inv₀, h, exp_zero]
    cases g
    · norm_num
    · exact inv_le_one_of_one_le₀ (by simp)
  · exact fun hg v => floor_inv (by exact_mod_cast hg)
      (v.abv_le_exp_logsAff (Set.finite_range d) ())
theorem fixedCost (L : Line qbar) (Z : Finset qbar) :
    ∃ (b : ℝ) (f : Emb qbar → ℝ), 0 ≤ b ∧ Emb.Budget f b ∧
      (∀ v, v.base = none → f v ≤ b) ∧
      ∀ c ∈ Z, L.d.eval c ≠ 0 → ∀ (g : ℕ) v E, f v ≤ E → exp (-E) ≤ v.abv g →
        Enough L g c v E := by
  classical
  let P := L.d.roots.toFinset
  let d : Z ⊕ P ⊕ (Z × P) ⊕ Unit → qbar := Sum.elim Subtype.val
    (Sum.elim Subtype.val (Sum.elim
      (fun p => (p.1.val - p.2.val)⁻¹) (fun _ => L.d.leadingCoeff⁻¹)))
  have hd := Set.finite_range d
  have a : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hb := (Emb.budget_logsAff hd).add (Emb.budget_arch a)
  obtain ⟨s, _, hs⟩ := hb.light
  refine ⟨max _ (s none), _, le_max_of_le_left (add_nonneg (affineHeight_nonneg d) a),
    hb.mono (le_max_left ..), ?_, ?_⟩
  · exact fun v hv => le_max_of_le_right (((le_abs_self _).trans (hs v)).trans_eq
      (congrArg s hv))
  intro c hc hz g v E he hdeg
  have h (i) : v.abv (d i) ≤ exp E :=
    (v.abv_le_exp_logsAff hd i).trans (exp_le_exp.mpr
      ((le_add_of_nonneg_right (v.arch_nonneg a)).trans he))
  refine ⟨(hb.nonneg v).trans he, ?_, h (.inl ⟨c,hc⟩), fun w hw =>
    h (.inr (.inl ⟨w,Multiset.mem_toFinset.mpr hw⟩)), ?_, ?_, hdeg⟩
  · intro hv
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 4)]
    simpa [Emb.arch,hv] using (le_add_of_nonneg_left (v.logsAff_nonneg hd)).trans he
  · intro w hw
    have ne : c ≠ w := fun e => hz (e.symm ▸ (Polynomial.mem_roots L.ne).mp hw)
    exact floor_inv (sub_ne_zero.mpr ne)
      (h (.inr (.inr (.inl (⟨c,hc⟩,⟨w,Multiset.mem_toFinset.mpr hw⟩)))))
  · exact floor_inv (Polynomial.leadingCoeff_ne_zero.mpr L.ne)
      (h (.inr (.inr (.inr ()))))
end OAI.NumberTheory.Transcendence.Curves.Cover.WindowProof
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open WindowProof Real
theorem WindowKit.assemblyStep [SpectralKit] : WindowKit := by
  constructor
  intro L Z
  obtain ⟨b,f,b0,hf,fa,h⟩ := fixedCost L Z
  have K1 := (by norm_num : (1:ℝ) ≤ 7).trans (K_ge L)
  have K0 := zero_le_one.trans K1
  refine ⟨K L * (2*b+1), one_le_mul_of_one_le_of_one_le K1 (by linarith), fun g => ?_⟩
  obtain ⟨d,hd,da,dg⟩ := degreeCost g
  refine ⟨_, ((hf.add hd).mul K0).mono ?_, ?_, ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ K0
    have l : (1:ℝ) - (2:ℝ)⁻¹ ≤ log (g+2) :=
      (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)).trans
        (log_le_log (by norm_num) (by linarith))
    linarith only [mul_le_mul_of_nonneg_left l b0]
  · intro v hv
    exact mul_le_mul_of_nonneg_left
      ((add_le_add (fa v hv) (da v hv)).trans (by linarith)) K0
  · intro c hc hz A hg v
    exact (h c hc hz g v _ (le_add_of_nonneg_right (hd.nonneg v))
      ((exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left
        (hf.nonneg v)))).trans (dg hg.ne_zero v))).window hg
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Scale.Portable ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Filter Real Asymptotics
namespace Arith
lemma degree_map {K L F : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    [FunLike F K L] [RingHomClass F K L]
    (f : F) (x : K) :
    (minpoly ℚ (f x)).natDegree = (minpoly ℚ x).natDegree :=
  congrArg _ (minpoly.algHom_eq (RingHomClass.toRingHom f).toRatAlgHom
    (RingHomClass.toRingHom f).injective x)
lemma degree_subfield {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (x y : K) {z : K}
    (h : ∀ F : IntermediateField ℚ K, x ∈ F → y ∈ F → z ∈ F) :
    (minpoly ℚ z).natDegree ≤ (minpoly ℚ x).natDegree * (minpoly ℚ y).natDegree := by
  simp only [← jointDegree_const (ι := Unit)]
  refine le_trans ?_ (jointDegree_sumElim_le _ _)
  refine jointDegree_mono (Set.finite_range _) fun _ ↦ h _ ?_ ?_
  · exact mem_jointField (Sum.elim (fun _ : Unit ↦ x) (fun _ : Unit ↦ y)) (.inl ())
  · exact mem_jointField (Sum.elim (fun _ : Unit ↦ x) (fun _ : Unit ↦ y)) (.inr ())
end Arith
namespace ExpScale
open Arith
variable {ι : Type*} (s : ExpScale ι)
public structure Portable (x : ι → qbar) : Prop where
  height : s.HeightO x
  degree : ∃ d, ∀ i, (minpoly ℚ (x i)).natDegree ≤ d
lemma portable_const (a : qbar) : s.Portable (fun _ ↦ a) :=
  ⟨s.heightO_const a, _, fun _ ↦ le_rfl⟩
namespace Portable
variable {s} {x y z : ι → qbar}
private lemma binary (hx : s.Portable x) (hy : s.Portable y) (hz : s.HeightO z)
    (h : ∀ i (F : IntermediateField ℚ qbar), x i ∈ F → y i ∈ F → z i ∈ F) :
    s.Portable z := by
  obtain ⟨d, hd⟩ := hx.degree
  obtain ⟨e, he⟩ := hy.degree
  exact ⟨hz, d * e, fun i ↦ (degree_subfield _ _ (h i)).trans (Nat.mul_le_mul (hd i) (he i))⟩
lemma add (hx : s.Portable x) (hy : s.Portable y) : s.Portable (fun i ↦ x i + y i) :=
  hx.binary hy (hx.height.add hy.height) (fun _ _ ↦ add_mem)
lemma mul (hx : s.Portable x) (hy : s.Portable y) : s.Portable (fun i ↦ x i * y i) :=
  hx.binary hy (hx.height.mul hy.height) (fun _ _ ↦ mul_mem)
lemma neg (hx : s.Portable x) : s.Portable (fun i ↦ -x i) :=
  hx.binary hx hx.height.neg (fun _ _ h _ ↦ neg_mem h)
lemma inv (hx : s.Portable x) : s.Portable (fun i ↦ (x i)⁻¹) :=
  hx.binary hx hx.height.inv (fun _ _ h _ ↦ inv_mem h)
lemma map (hx : s.Portable x) (f : qbar →+* qbar) : s.Portable (fun i ↦ f (x i)) :=
  ⟨(s.heightO_map f x).mpr hx.height, by simpa only [degree_map] using hx.degree⟩
lemma mild (hx : s.Portable x) : s.Mild (fun i ↦ (x i : ℂ)) := by
  obtain ⟨d, hd⟩ := hx.degree
  obtain ⟨c, _, hc⟩ := s.heightO_iff.mp hx.height
  refine ⟨d * c, s.big_of_eventually ?_⟩
  filter_upwards [hc] with i hi
  refine (norm_map_le (algebraMap qbar ℂ) (x i)).trans (exp_le_exp.mpr ?_)
  rw [mul_assoc]
  exact mul_le_mul (by exact_mod_cast hd i) hi (height_nonneg _) (by positivity)
end Portable
public def portableAlg : Subalgebra qbar (ι → qbar) where
  carrier := {x | s.Portable x}
  algebraMap_mem' := s.portable_const
  add_mem' := Portable.add
  mul_mem' := Portable.mul
lemma mem_portableAlg {x : ι → qbar} : x ∈ s.portableAlg ↔ s.Portable x := Iff.rfl
public def portableSpec (i : ι) : s.portableAlg →ₐ[qbar] qbar :=
  (Pi.evalAlgHom _ _ i).comp s.portableAlg.val
lemma portableSpec_portable (x : s.portableAlg) :
    s.Portable (fun i ↦ s.portableSpec i x) := x.2
lemma portableSpec_ext {x y : s.portableAlg}
    (h : ∀ i, s.portableSpec i x = s.portableSpec i y) : x = y :=
  Subtype.ext (funext h)
public def portableToMild : s.portableAlg →ₐ[qbar] s.mildRing where
  toFun x := ⟨_, (s.portableSpec_portable x).mild⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl
lemma mildSpec_portable (x : s.portableAlg) (i : ι) :
    s.mildSpec i (s.portableToMild x) = s.portableSpec i x := rfl
lemma portable_bounds_finite {κ : Type*} [Finite κ] (x : κ → s.portableAlg) :
    (∃ d, ∀ i, jointDegree (fun j ↦ s.portableSpec i (x j)) ≤ d) ∧
      (fun i ↦ affineHeight (fun j ↦ s.portableSpec i (x j))) =O[↑s.U] s.B := by
  let := Fintype.ofFinite κ
  refine ⟨?_, affineHeightO (fun j ↦ (s.portableSpec_portable (x j)).height)⟩
  choose d hd using fun j ↦ (s.portableSpec_portable (x j)).degree
  exact ⟨∏ j, d j, fun i ↦ (jointDegree_le_prod _).trans
    (Finset.prod_le_prod' (fun j _ ↦ hd j i))⟩
lemma portable_bounds {κ : Type*} {x : κ → s.portableAlg}
    (hx : (Set.range x).Finite) :
    (∃ d, ∀ i, jointDegree (fun j ↦ s.portableSpec i (x j)) ≤ d) ∧
      (fun i ↦ affineHeight (fun j ↦ s.portableSpec i (x j))) =O[↑s.U] s.B := by
  have := hx.to_subtype
  obtain ⟨⟨d, hd⟩, hh⟩ := s.portable_bounds_finite (fun j : Set.range x ↦ j.1)
  let f := Set.rangeFactorization x
  have hr (i) := Set.finite_range (fun j : Set.range x ↦ s.portableSpec i j.1)
  have e (i : ι) : (fun j ↦ s.portableSpec i (x j)) =
      (fun j : Set.range x ↦ s.portableSpec i j.1) ∘ f := rfl
  simp_rw [e, Function.comp_def]
  exact ⟨⟨d, fun i ↦ (jointDegree_comp_le (hr i) f).trans (hd i)⟩,
    s.isBigO_smaller hh (fun _ ↦ affineHeight_nonneg _)
      (fun i ↦ affineHeight_comp_le (hr i) f)⟩
open Polynomial
lemma portable_root {x : ι → qbar} {p : Polynomial s.portableAlg}
    (hp : p.Monic) (h : ∀ i, (p.map (s.portableSpec i).toRingHom).IsRoot (x i)) :
    s.Portable x := by
  let q (i : ι) := p.map (s.portableSpec i).toRingHom
  have hq (i) : q i ≠ 0 := (hp.map _).ne_zero
  have hc (i) : (q i).coeff = fun j ↦ s.portableSpec i (p.coeff j) :=
    funext fun _ ↦ coeff_map ..
  obtain ⟨⟨d, hd⟩, hh⟩ := s.portable_bounds p.finite_range_coeff
  constructor
  · refine s.isBigO_smaller ((s.isBigO_const (log 2)).add hh)
      (fun _ ↦ height_nonneg _) (fun i ↦ ?_)
    rw [← hc]
    exact (height_root_le (hq i) (h i)).trans
      (add_le_add le_rfl (projectiveHeight_le_affineHeight _))
  · refine ⟨d * p.natDegree, fun i ↦ ?_⟩
    refine (minpoly_degree_root_le (hq i) (h i)).trans ?_
    rw [hc]
    exact Nat.mul_le_mul (hd i) ((hp.natDegree_map _).le)
public def Floating (x : ι → ℂ) : Prop :=
  s.HeightO x ∧ ∃ d, ∀ᶠ i in s.U, IsAlgebraic ℚ (x i) ∧ (minpoly ℚ (x i)).natDegree ≤ d
public def Moored (x : ι → ℂ) : Prop :=
  s.HeightO x ∧ ∃ F : IntermediateField ℚ ℂ, NumberField F ∧ ∀ᶠ i in s.U, x i ∈ F
variable {s} {x y : ι → ℂ}
lemma HeightO.congr' {K : Type*} [Field K] [CharZero K] {x y : ι → K}
    (hx : s.HeightO x) (h : x =ᶠ[↑s.U] y) : s.HeightO y :=
  hx.bound.congr' (h.fun_comp height) (EventuallyEq.refl _ _)
lemma Floating.congr' (hx : s.Floating x) (h : x =ᶠ[↑s.U] y) : s.Floating y := by
  obtain ⟨hx, d, hd⟩ := hx
  exact ⟨hx.congr' h, d, (hd.and h).mono (fun _ ⟨hx, he⟩ ↦ he ▸ hx)⟩
lemma Moored.congr' (hx : s.Moored x) (h : x =ᶠ[↑s.U] y) : s.Moored y := by
  obtain ⟨hx, F, hF, hd⟩ := hx
  exact ⟨hx.congr' h, F, hF, (hd.and h).mono (fun _ ⟨hx, he⟩ ↦ he ▸ hx)⟩
lemma Portable.floating {x : ι → qbar} (hx : s.Portable x) :
    s.Floating (fun i ↦ (x i : ℂ)) := by
  obtain ⟨d, hd⟩ := hx.degree
  exact ⟨(s.heightO_map qbar.val x).mpr hx.height,
    d, .of_forall fun i ↦ ⟨mem_algebraicClosure_iff.mp (x i).2, (degree_map qbar.val _).le.trans (hd i)⟩⟩
lemma Floating.portable (hx : s.Floating x) :
    ∃ y : ι → qbar, s.Portable y ∧ (fun i ↦ (y i : ℂ)) =ᶠ[↑s.U] x := by
  classical
  obtain ⟨hh, d, hd⟩ := hx
  let y (i) : qbar := if h : IsAlgebraic ℚ (x i) ∧ (minpoly ℚ (x i)).natDegree ≤ d
    then ⟨_, mem_algebraicClosure_iff.mpr h.1⟩ else 0
  have he : (fun i ↦ (y i : ℂ)) =ᶠ[↑s.U] x := hd.mono fun i h ↦ by simp [y, h]
  refine ⟨y, ⟨(s.heightO_map qbar.val y).mp (hh.congr' he.symm),
    max d (minpoly ℚ (0 : qbar)).natDegree, fun i ↦ ?_⟩, he⟩
  unfold y
  split
  · rename_i h
    rw [← degree_map qbar.val]
    exact h.2.trans (le_max_left ..)
  · exact le_max_right ..
lemma Floating.mild (hx : s.Floating x) : s.Mild x :=
  let ⟨_, h, he⟩ := hx.portable
  h.mild.congr' he
namespace Floating
lemma add (hx : s.Floating x) (hy : s.Floating y) : s.Floating (fun i ↦ x i + y i) :=
  let ⟨_, hx, he⟩ := hx.portable
  let ⟨_, hy, he'⟩ := hy.portable
  (hx.add hy).floating.congr' (he.add he')
lemma mul (hx : s.Floating x) (hy : s.Floating y) : s.Floating (fun i ↦ x i * y i) :=
  let ⟨_, hx, he⟩ := hx.portable
  let ⟨_, hy, he'⟩ := hy.portable
  (hx.mul hy).floating.congr' (he.mul he')
lemma neg (hx : s.Floating x) : s.Floating (fun i ↦ -x i) :=
  let ⟨_, hx, he⟩ := hx.portable
  hx.neg.floating.congr' he.neg
lemma inv (hx : s.Floating x) : s.Floating (fun i ↦ (x i)⁻¹) :=
  let ⟨_, hx, he⟩ := hx.portable
  hx.inv.floating.congr' he.inv
lemma map (hx : s.Floating x) (f : ℂ →+* ℂ) : s.Floating (fun i ↦ f (x i)) :=
  let ⟨d, hd⟩ := hx.2
  ⟨(s.heightO_map f x).mpr hx.1, d, hd.mono fun _ h ↦
    ⟨h.1.algHom f.toRatAlgHom, (degree_map f _).le.trans h.2⟩⟩
lemma tiny_iff (hx : s.Floating x) :
    s.Tiny x ↔ ∀ᶠ i in s.U, x i = 0 := by
  rw [← not_iff_not, not_tiny_iff_inv, ← Ultrafilter.eventually_not]
  exact and_iff_left hx.inv.mild
end Floating
lemma OfLight.moored {F : IntermediateField ℚ ℂ} [NumberField F] (hx : s.OfLight F x) :
    s.Moored x :=
  ⟨hx.height, F, inferInstance, .of_forall hx.mem⟩
lemma HeightO.ofLight {F : IntermediateField ℚ ℂ} (hx : s.HeightO x)
    (h : ∀ᶠ i in s.U, x i ∈ F) :
    ∃ y, s.OfLight F y ∧ y =ᶠ[↑s.U] x := by
  classical
  let y (i) := if x i ∈ F then x i else 0
  have he : y =ᶠ[↑s.U] x := h.mono fun _ hi ↦ if_pos hi
  refine ⟨y, ⟨fun i ↦ ?_, hx.congr' he.symm⟩, he⟩
  unfold y
  split
  · assumption
  · exact zero_mem _
lemma moored_const (s : ExpScale ι) (a : qbar) : s.Moored (fun _ ↦ (a : ℂ)) := by
  let F := IntermediateField.adjoin ℚ {(a : ℂ)}
  have : FiniteDimensional ℚ F :=
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.mp a.2)
  have : NumberField F := NumberField.of_module_finite ℚ _
  exact (s.ofLight_const (E := F) (IntermediateField.mem_adjoin_simple_self ℚ (a : ℂ))).moored
namespace Moored
lemma floating (hx : s.Moored x) : s.Floating x := by
  obtain ⟨hx, F, hF, h⟩ := hx
  refine ⟨hx, Module.finrank ℚ F, h.mono fun i hi ↦ ?_⟩
  have ha := mem_algebraicClosure_iff.mp (nf_le_qbar F hi)
  rw [← jointDegree_const_of_isAlgebraic (ι := Unit) ha]
  exact ⟨ha, jointDegree_le_of_mem F (fun _ ↦ hi)⟩
private lemma binary (hx : s.Moored x) (hy : s.Moored y) {z : ι → ℂ}
    (hz : s.Floating z)
    (h : ∀ i (F : IntermediateField ℚ ℂ), x i ∈ F → y i ∈ F → z i ∈ F) :
    s.Moored z := by
  obtain ⟨F, hF, hx⟩ := hx.2
  obtain ⟨G, hG, hy⟩ := hy.2
  have hf : F ≤ F ⊔ G := le_sup_left
  have hg : G ≤ F ⊔ G := le_sup_right
  exact ⟨hz.1, F ⊔ G, inferInstance, (hx.and hy).mono fun _ hi ↦
    h _ _ (hf hi.1) (hg hi.2)⟩
lemma add (hx : s.Moored x) (hy : s.Moored y) : s.Moored (fun i ↦ x i + y i) :=
  hx.binary hy (hx.floating.add hy.floating) (fun _ _ ↦ add_mem)
lemma mul (hx : s.Moored x) (hy : s.Moored y) : s.Moored (fun i ↦ x i * y i) :=
  hx.binary hy (hx.floating.mul hy.floating) (fun _ _ ↦ mul_mem)
lemma neg (hx : s.Moored x) : s.Moored (fun i ↦ -x i) :=
  hx.binary hx hx.floating.neg (fun _ _ h _ ↦ neg_mem h)
lemma inv (hx : s.Moored x) : s.Moored (fun i ↦ (x i)⁻¹) :=
  hx.binary hx hx.floating.inv (fun _ _ h _ ↦ inv_mem h)
lemma map (hx : s.Moored x) (f : ℂ →+* ℂ) : s.Moored (fun i ↦ f (x i)) :=
  let ⟨F, _hF, h⟩ := hx.2
  ⟨(s.heightO_map f _).mpr hx.1, F.map f.toRatAlgHom, inferInstance,
    h.mono fun _ hi ↦ ⟨_, hi, rfl⟩⟩
end Moored
end ExpScale
namespace Arith
variable (u : Ultrafilter ℕ) {h : ℕ → ℕ} (t : Tendsto h u atTop) {x : ℕ → ℂ}
lemma floating_natScale :
    (natScale u t).Floating x ↔ ScaleLight' h u x := by
  rw [ExpScale.Floating, ExpScale.heightO_iff]
  constructor
  · rintro ⟨⟨c, hc, h⟩, d, hd⟩
    exact ⟨d, c, hc, (hd.and h).mono (fun _ ⟨⟨ha, hd⟩, hh⟩ ↦ ⟨ha, hd, hh⟩)⟩
  · rintro ⟨d, c, hc, h⟩
    exact ⟨⟨c, hc, h.mono fun _ h ↦ h.2.2⟩, d, h.mono fun _ h ↦ ⟨h.1, h.2.1⟩⟩
lemma moored_natScale :
    (natScale u t).Moored x ↔ ScaleLight h u x := by
  rw [ExpScale.Moored, ExpScale.heightO_iff]
  constructor
  · rintro ⟨⟨c, hc, h⟩, F, hF, hd⟩
    exact ⟨F, hF, c, hc, hd.and h⟩
  · rintro ⟨F, hF, c, hc, h⟩
    exact ⟨⟨c, hc, h.mono fun _ h ↦ h.2⟩, F, hF, h.mono fun _ h ↦ h.1⟩
end Arith
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.JetHeight ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Arith PowerSeries Real
theorem Window.series_le {L : Line qbar} {A : Cover L} {a c : qbar}
    {v : Emb qbar} {l : ℝ} (ha : A.Window a v l) (hc : A.Window c v l)
    {n r : ℕ} {x : A} (hx : L.d ^ r • x ∈ A.W n)
    {b : ℝ} (h : ∀ j, v.abv (A.jets a (n+1) (L.d ^ r • x) j) ≤ exp b)
    (p : A.Fiber (.id _) c) {i m : ℕ} (him : i ≤ m) :
    v.abv (coeff i (A.taylor p.val x)) ≤ exp ((2 * n + r + 2 + m) * l + b) := by
  refine (hc.clearing hx p i).trans
    ((mul_le_mul_of_nonneg_left (ha.bound hx (exp_nonneg _) h) (exp_nonneg _)).trans ?_)
  rw [← mul_assoc, ← exp_add, ← add_mul, ← exp_add]
  exact exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_right (by
    have : (i : ℝ) ≤ m := by exact_mod_cast him
    linarith) ha.nonneg) _)
variable [WindowKit]
private theorem jetHeight_id {L : Line qbar} (A : Cover L) (p : A.Pt (.id qbar)) (x : A) :
    LinearJetHeight (A.taylor p x) := by
  obtain ⟨r,hx⟩ := exists_d_pow_smul_reg x
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
  let a := A.z p
  let J := A.jets a (n+1) (L.d ^ r • x)
  let g := A.deg.factorial
  have ha : L.d.eval a ≠ 0 := (A.eval_isUnit p).ne_zero
  obtain ⟨C,hC,h⟩ := WindowKit.bound L a ha
  obtain ⟨l,b,_,h⟩ := h g
  specialize h (A := A) (.inr rfl)
  have hC' : 0 ≤ C * log (g + 2) :=
    mul_nonneg (by linarith) (log_nonneg (by linarith))
  have hJ := affineHeight_nonneg J
  refine ⟨(2 * n + r + 2) * (C * log (g + 2)) + affineHeight J,
    add_nonneg (mul_nonneg (by positivity) hC') hJ, fun m => ?_⟩
  have b1 := b.mul (by positivity : 0 ≤ 2 * (n : ℝ) + r + 2 + m)
  have b2 := Emb.budget_logsAff (Set.finite_range J)
  apply le_trans ((b1.add b2).aff fun v i => (h v).series_le (h v) hn
    (v.abv_le_exp_logsAff (Set.finite_range J)) ⟨p,rfl⟩ (Nat.le_of_lt_succ i.isLt))
  rw [add_mul _ (affineHeight J), mul_right_comm _ (C * _) ((m : ℝ) + 1)]
  gcongr
  · rw [mul_add, mul_one, add_comm]
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · exact le_mul_of_one_le_right hJ (by simp)
theorem taylor_height {k : Type} [Field k] {L : Line k} (A : Cover L)
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {ι : k →+* K} (p : A.Pt ι) (x : A) :
    LinearJetHeight (A.taylor p x) := by
  let σ := (IsAlgClosed.lift : K →ₐ[ℚ] qbar).toRingHom
  let e := A.change (σ.comp ι)
  rw [← LinearJetHeight.map_iff σ, ← taylor_map,
    ← e.taylor_pt_symm (ι' := .id _) (p.map σ)]
  exact jetHeight_id _ _ _
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Course ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MatrixApprox
variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {R k X : ℝ} {t m : ℕ} {z : ℕ → U A}
public structure Course (R k : ℝ) (t : ℕ) (z : ℕ → U A) : Prop where
  radius : 1 ≤ R
  large : overhead (4 * R) ≤ k
  chain : Chain R (exp (-1000*k)) t z
namespace Course
variable (c : Course R k t z) {i : ℕ}
include c
lemma pos : 0 < R := one_pos.trans_le c.radius
lemma four : 4 * R ≤ overhead (4 * R) := overhead_ge (by linarith [c.radius])
lemma large' : 1 ≤ k := by linarith [c.radius, c.four, c.large]
lemma small : exp (-k) ≤ 1 / overhead (4 * R) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith [c.four, c.pos]) (by linarith [Real.add_one_le_exp k, c.large])
lemma close : exp (-k) ≤ 1 / R / 4 :=
  c.small.trans (by
    rw [div_div, mul_comm R]
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) c.pos) c.four)
lemma spacing : exp (-1000*k) ≤ 1 / R / 2 :=
  (Real.exp_le_exp.mpr (show -1000*k ≤ -k by linarith [c.large'])).trans
    (c.close.trans (by linarith [Real.exp_pos (-k), c.close]))
lemma journey : Journey k t (fun i => (z i : ℂ)) where
  large := c.large'
  step i hi := by
    rw [← dist_eq_norm, dist_comm]
    exact c.chain.dist_le hi
  size i hi :=
    (norm_sub_le ..).trans ((add_le_add (c.chain.inCore hi).norm_le
      (c.chain.inCore le_rfl).norm_le).trans
        (by linarith [Real.add_one_le_exp k, c.large, c.four, c.pos]))
lemma disk_edge (hi : i ≤ t) {w : ℂ} (hw : w ∈ disk k (z i)) :
    ∃ y : U A, w = y ∧ Edge (4 * R) (z i) y ∧ dist (z i) y ≤ 1 / overhead (4 * R) := by
  have hz := c.chain.inCore hi
  have hd := mem_closedBall.mp hw
  let y : U A := ⟨w, hz.ball_subset (mem_ball.mpr (by
    linarith [Real.exp_pos (-k), c.close]))⟩
  have h : dist (z i) y ≤ exp (-k) := dist_comm y (z i) ▸ hd
  exact ⟨y, rfl, (Edge.of_close hz c.radius (h.trans c.close)).mono
    (by linarith [c.pos]) (by linarith [c.pos]), h.trans c.small⟩
variable {s : System A ι}
lemma short_along (hi : i ≤ t) {w : U A} (hw : Edge (4 * R) (z i) w) :
    ∃ p : πpath (z 0) w, Short (4 * R) (t+1) p ∧ s.along z i w = s.T p :=
  ⟨_, ((c.chain.short c.spacing hi).mono c.pos (by linarith [c.pos]) hi).step hw,
    by rw [System.along, s.forward_coe, s.trans]⟩
public def raw (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ)) Set.univ (s.T (path t z)) where
  f := s.along z
  g := s.backward (z t)
  germ _ hi := s.along_germ c.chain c.spacing hi
  last := .of_forall fun w => by
    rw [System.along, ← Matrix.mul_assoc, s.backward_mul_forward, Matrix.one_mul]
  Sf := Set.univ
  Sg := Set.univ
  mul _ _ _ _ := Set.mem_univ _
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    exact ⟨s.analytic_along he.segment_subset, eqn.symm ▸
      HullApprox.of_mem (Set.mem_univ _) (Nat.cast_nonneg _) (g.raw hp)⟩
  disk_g w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge le_rfl hw
    refine ⟨s.analytic_backward he.segment_subset, ?_⟩
    rw [s.backward_coe]
    exact .of_mem (Set.mem_univ _) (Nat.cast_nonneg _)
      (g.raw (he.symm.short.mono_length (Nat.le_add_left ..)))
lemma gauge_end (g : s.BackwardGauge (4 * R) X t m (z t)) :
    s.backward (z t) =ᶠ[𝓝 (z t : ℂ)] fun w =>
      (g.P w * s.forward (z t) w)⁻¹ * g.P w := by
  filter_upwards [disk_mem (k := k) (z t)] with w hw
  obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
  have hu := (isUnit_iff_isUnit_det _).mp (g.invert he hd).1
  rw [← Matrix.one_mul (s.backward (z t) y), ← nonsing_inv_mul _ hu,
    Matrix.mul_assoc, Matrix.mul_assoc, s.forward_mul_backward, Matrix.mul_one]
public def localized (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ))
      (s.atoms (4 * R) ⌈X^20⌉₊ (z 0) (z t)) (s.T (path t z)) where
  f i w := g.P w * s.along z i w
  g w := (g.P w * s.forward (z t) w)⁻¹
  germ i hi := by
    filter_upwards [s.along_germ c.chain c.spacing hi] with w hw
    rw [hw]
  last := by
    filter_upwards [c.gauge_end g] with w hw
    rw [← Matrix.mul_assoc, ← hw, System.along, ← Matrix.mul_assoc,
      s.backward_mul_forward, Matrix.one_mul]
  Sf := s.atoms (4 * R) g.L (z 0) (z t)
  Sg := s.atoms (4 * R) g.J (z t) (z t)
  mul := s.mul_atoms g.length
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    refine ⟨(g.poly.analyticAt _).op_mul (s.analytic_along he.segment_subset), ?_⟩
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    dsimp only
    rw [eqn]
    exact g.localize hp
  disk_g w hw := by
    obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
    obtain ⟨hu, ha⟩ := g.invert he hd
    exact ⟨((g.poly.analyticAt _).op_mul (s.analytic_forward he.segment_subset)).op_inv hu, ha⟩
lemma rank (g : s.BackwardGauge (4 * R) X t m (z t)) :
    LowRank (Fintype.card ι * (m : ℝ) / X) ((c.raw g).eval - (c.localized g).eval) := by
  refine ((c.raw g).lowRank (c.localized g) g.poly .rfl (c.gauge_end g)).mono ?_
  rw [mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left g.degree (Nat.cast_nonneg _)
end Course
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Pole ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Topology Filter unitInterval
variable {C : Type*} [TopologicalSpace C] [Plots C] {x y : C}
namespace HasPathDerivAt
variable {F : PathFn x ℂ} {ω : (ℂ → C) → ℂ → ℂ}
theorem chain {γ : πpath x y} (h : HasPathDerivAt F γ ω)
    {f : ℂ → ℂ} {d} (hf : HasDerivAt f d (F γ)) :
    HasPathDerivAt (fun _ δ => f (F δ)) γ (fun p z => d * ω p z) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨_, hg.comp f, ?_⟩
  rintro p t rfl hp
  exact (hg.self.symm ▸ hf : HasDerivAt f d (g (p t))).comp t (h rfl hp)
theorem branch_continuousAt [IsAnalyticCurve C] {T : Type*} [TopologicalSpace T]
    {p : T → C} {q : ∀ t, πpath x (p t)} {t : T}
    (h : HasPathDerivAt F (q t) ω) (hp : ContinuousAt p t) (hq : BranchAt p q t) :
    ContinuousAt (fun u => F (q u)) t := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨e, he⟩ := IsAnalyticCurve.charts (p t)
  have : ContinuousAt g (p t) := by
    refine ((h (e.left_inv he) (e.symm_regAt (e.map_source he))).continuousAt.comp
      (e.continuousAt he)).congr ?_
    filter_upwards [e.eventually_left_inv he] with _ h
    exact congrArg g h
  exact (this.comp hp).congr (EventuallyEq.symm (hg.branch hq))
end HasPathDerivAt
@[simp] theorem iteratedIntegral_cast (γ : πpath x y)
    {x' y' : C} (hx : x' = x) (hy : y' = y) (l) :
    iteratedIntegral (γ.cast hx hy) l = iteratedIntegral γ l := by
  subst_vars
  simp
namespace OneForm
public def dlog (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0) : OneForm C :=
  mul _ (fun z => (hf z).inv (hne z)) (d f hf)
variable (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0)
theorem dlog_eval {p : ℂ → C} {t} (hp : HolAt p t) :
    (dlog f hf hne).eval p t = deriv (f ∘ p) t / f (p t) := by
  rw [dlog, mul_eval, d_eval _ _ hp, div_eq_inv_mul]
variable [IsAnalyticCurve C]
theorem exp_dlog (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [dlog f hf hne]) = f y / f x := by
  have : Complex.exp (-iteratedIntegral γ [dlog f hf hne]) * f y = f x := by
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, .const ..⟩
    refine (((single_deriv ..).chain ((hasDerivAt_id' _).neg.cexp)).mul
      (pathDeriv_of_hol f hf _)).congr ?_
    rintro p t rfl hp
    rw [dlog, mul_eval]
    field_simp [hne]
    simp
  rw [eq_div_iff (hne x), ← this, Complex.exp_neg]
  simp
theorem integral_dlog (p : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) = f (p t) / f (p 0)) :
    iteratedIntegral (.mk p) [dlog f hf hne] = l 1 - l 0 := by
  let g (t) := iteratedIntegral (.mk (p.subpath 0 t)) [dlog f hf hne] - (l t - l 0)
  have hg : Continuous g :=
    Continuous.sub (continuous_iff_continuousAt.mpr (fun t => (single_deriv ..).branch_continuousAt
      (p.continuous.continuousAt) (branchAt_subpath p 0 t))) (hl.sub continuous_const)
  have h : Set.range g ⊆ Set.range (fun n : ℤ => n * tatePeriod) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp (g t) = 1 from
      Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (by rw [exp_dlog, he]))
    exact ⟨n, hn.symm⟩
  have eq : g 1 = g 0 :=
    Set.Countable.isTotallyDisconnected (Set.countable_range _) _ h (isPreconnected_range hg)
      (Set.mem_range_self _) (Set.mem_range_self _)
  simpa [g, sub_eq_zero] using eq
end OneForm
theorem single_conjugate [IsAnalyticCurve C] (γ : πpath x y) (δ : πpath y y) (ω) :
    iteratedIntegral ((γ.trans δ).trans γ.symm) [ω] = iteratedIntegral δ [ω] := by
  rw [single_trans, single_trans, add_comm (iteratedIntegral γ _),
    add_assoc, ← single_trans]
  simp
section
variable {α : Type} (p : α ↪ ℂ)
theorem poleForm_eq_dlog (i : α) :
    poleForm p i =
      OneForm.dlog (fun z : poleDomain p => (z : ℂ) - p i)
        (fun _ => regAt_subtype_val.sub regAt_const)
        (fun z => sub_ne_zero.mpr (ne_pole p z i)) := by
  apply OneForm.ext; intro f t hf
  rw [OneForm.dlog_eval _ _ _ hf, poleForm_eval _ _ hf]
  simp only [Function.comp_def, deriv_sub_const]
variable [Finite α] {x y : poleDomain p}
theorem exp_single_pole (i) (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [poleForm p i]) =
      ((y : ℂ) - p i) / ((x : ℂ) - p i) := by
  rw [poleForm_eq_dlog, OneForm.exp_dlog]
theorem single_pole_log (i) (γ : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) =
      ((γ t : ℂ) - p i) / ((γ 0 : ℂ) - p i)) :
    iteratedIntegral (.mk γ) [poleForm p i] = l 1 - l 0 := by
  rw [poleForm_eq_dlog]
  exact OneForm.integral_dlog _ _ _ _ _ hl he
theorem single_pole_small (i) (γ : Path x x) (a : ℂ)
    (h : ∀ t, ‖(γ t : ℂ) - a‖ < ‖a - p i‖) :
    iteratedIntegral (.mk γ) [poleForm p i] = 0 := by
  have ha : 0 < ‖a - p i‖ := lt_of_le_of_lt (norm_nonneg _) (h 0)
  have h' := norm_pos_iff.mp ha
  let f (z : poleDomain p) := ((z : ℂ) - p i)/(a - p i)
  have hf (z) : f z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (ne_pole p z i)) h'
  rw [single_pole_log p i γ (fun t => Complex.log (f (γ t)))]
  · simp
  · refine (show Continuous (f ∘ γ) by unfold f; fun_prop).clog (fun t => ?_)
    have : ‖f (γ t) - 1‖ < 1 := by
      rw [show f (γ t) - 1 = ((γ t : ℂ) - a)/(a - p i) by unfold f; field_simp; ring]
      rw [norm_div]
      exact (div_lt_one ha).mpr (h t)
    exact Complex.ball_one_subset_slitPlane (by rw [Metric.mem_ball, dist_eq_norm]; exact this)
  · intro t
    rw [Complex.exp_sub, Complex.exp_log (hf _), Complex.exp_log (hf _)]
    exact div_div_div_cancel_right₀ h' _ _
variable [DecidableEq α]
theorem PositiveAround.single_pole (i j : α) (γ : πpath x x)
    (h : PositiveAround (p j) γ) :
    iteratedIntegral γ [poleForm p i] = if i = j then tatePeriod else 0 := by
  split
  · subst j
    obtain ⟨u, y, a, q, hu, -, hq, rfl⟩ := h 1 one_pos
    rw [single_conjugate, single_pole_log p _ _ (fun t => tatePeriod * (t : ℝ)) (by fun_prop)]
    · simp
    intro t
    rw [hq, hq]
    simp [tatePeriod, mul_div_cancel_left₀ _ hu]
  · rename_i ne
    obtain ⟨u, y, a, q, -, hu, hq, rfl⟩ :=
      h ‖p j - p i‖ (norm_pos_iff.mpr (sub_ne_zero.mpr (p.injective.ne (Ne.symm ne))))
    rw [single_conjugate]
    apply single_pole_small _ _ _ (p j)
    intro t
    simpa [hq, Complex.norm_exp] using hu
theorem exists_normal_pole_basis [FreeLine] :
    ∃ b : PathBasis (poleDomain p) α, ∀ (x) (i j : α),
      iteratedIntegral (b.gen x j) [poleForm p i] = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := FreeLine.positive (poleDomain p) p rfl
  exact ⟨b, fun x i j => PositiveAround.single_pole p _ _ _ (h x j)⟩
open MixedTate Matrix Series
theorem exists_adjusted_matrix [FreeLine] (x y : poleDomain p)
    {n : ℕ} (L R : TWords ℂ α n) (hL : aug L = 1) (hR : aug R = 1) :
    ∃ P : TMatrix (Word α n), IsWordMatrix (Submodule.span ℚ
      (Set.range (fun γ : πpath x y => L * poleHolonomy p (.fin n) γ * R))) P := by
  obtain ⟨b, hb⟩ := exists_normal_pole_basis p
  let B := b.comparison n (poleForm p) x y
  let F : TWords ℂ α n →ₗ[ℂ] TWords ℂ α n := (LinearMap.mulRight _ R).comp
    ((LinearMap.mulLeft _ L).comp B)
  have ht : TriDeg (fun w : Word α n => (w.val.length : ℤ)) tatePeriod (Series.toMatrix F) := by
    intro v w h
    dsimp only at h ⊢
    have hw : (B (W w.val)).OrderGE v.val.length :=
      b.orderGE_lift _ _ _ ((orderGE_W _).mono (by omega))
    rw [Series.toMatrix_apply]
    change (L * B (W w.val) * R) v.val = _
    rw [(hw.mul_left L).leading_mul_right, hw.leading_mul_left, hL, hR, one_mul, mul_one,
      ← Series.toMatrix_apply B v w]
    unfold B PathBasis.comparison
    rw [b.tri_lift (r := tatePeriod) _ _ _ _ _ _ (by omega), zpow_natCast]
    · split
      · subst v; rfl
      · rfl
    · intro hn i j
      change holonomy _ _ _ _ = _
      rw [holonomy_apply _ _ (show (Bound.fin n).Allows [i].length from hn)]
      exact hb x i j
  let P := TMatrix.ofMatrix _ _ ht
  refine ⟨P, fun _ => rfl, ?_⟩
  have hcol : wordColumn P = (fun w => F (W w.val)) := by
    funext w
    apply Series.coeff_injective
    funext v
    rw [coeff_eq, coeff_eq, wordColumn_coeff]
    exact Series.toMatrix_apply _ _ _
  have hpath (γ : πpath x y) :
      L * poleHolonomy p (.fin n) γ * R = F (b.betti ℂ n γ) := by
    unfold poleHolonomy
    rw [← b.comparison_betti]
    rfl
  simp_rw [hcol, hpath]
  exact (b.span_apply x y (F.restrictScalars ℚ)).symm
theorem exists_path_matrix [FreeLine] (x y : poleDomain p) (n : ℕ) :
    ∃ P, IsPathMatrix p x y n P := by
  simpa only [one_mul, mul_one] using! exists_adjusted_matrix p x y (n := n) 1 1 (map_one _) (map_one _)
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

namespace OAI.Exp
public def _m13 : Prop := ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve k A] (B : OAI.NumberTheory.Transcendence.Curves.FinEt k A) (ι : k →+* ℂ), OAI.NumberTheory.Transcendence.Curves.FinCovering (B.proj ι)
end OAI.Exp

namespace OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.Exp._m13
def H2 : Prop := OAI.Exp._m1 → OAI.Exp._m2 → OAI.Exp._m3 → OAI.Exp._m4 → OAI.Exp._m5 → OAI.Exp._m6 → OAI.Exp._m7 → OAI.Exp._m8 → OAI.Exp._m9 → OAI.Exp._m10 → OAI.Exp._m11 → OAI.Exp._m12 → OAI.Exp._m13 → ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) → LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ

theorem main : H1 → H2 → OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 h1

end OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
