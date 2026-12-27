import OMAReductions.R_ERH_extended_riemann_hypothesis_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
This closed atomic reduction tree partitions the 1,005-module (~6.95 MB stripped)
proof of the Extended Riemann Hypothesis into 15 reductions and 16 leaf proofs,
each <= 460 KB. All `scl`, `pulse_bound`, and `generic_point` calls were replaced
with direct pure Mathlib proofs, and all disallowed `set_option`, `attribute`,
`notation`, and `@[...]` directives were replaced with plain Lean 4.33.1.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Compare ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
open scoped Matrix.Module
variable {k : Type} [Field k] {C : Type} {p : Params} {A : SpectralAlgebra k p.m} {s : Scene C}
public def safeHold (s : Scene C) {m : ℕ} (A : SpectralAlgebra k m) (i : C) (x : A) : Prop :=
  A.spec m x ⊆ s.safe i
namespace Speed
variable (w : Speed p s) (A)
private def errors (n : ℕ) : Submodule k A :=
  confined A p.m (w.target n)ᶜ
private lemma errors_mono : Monotone (w.errors A) :=
  fun _ _ hn _ hx _ hp ht ↦ hx hp (w.target_anti hn ht)
variable {A} [Fintype C] (D : Cuts A s.cone)
private lemma split_error {y : A} {ys : C → A}
    (hs : IsSplit (safeHold s A) y ys) (i : C) :
    D.proj i y - ys i ∈ w.errors A 0 := by
  classical
  have off {a b : C} (hne : b ≠ a) :
      D.proj a (ys b) ∈ w.errors A 0 := by
    intro P hp ht
    obtain ⟨hp', ha⟩ := D.spec_proj a _ _ hp
    exact hne (w.unique ht (hs.held b hp') ha)
  rw [← D.sum_proj (ys i), ← hs.sum_eq, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases h : j = i
  · rw [h, sub_self]
    exact Submodule.zero_mem _
  exact Submodule.sub_mem _ (off h) (off (Ne.symm h))
private lemma block_error {x v u : A} {ys : C → A}
    (hs : IsSplit (safeHold s A) (u * x) ys)
    (hu : A.spec p.m u ⊆ s.letter)
    {n : ℕ} (hn : n < 2 * p.k) (hx : v - x ∈ w.errors A n) (i : C) :
    D.proj i (u * v) - ys i ∈ w.errors A (n + 1) := by
  rw [← sub_add_sub_cancel (D.proj i (u * v)) (D.proj i (u * x)), ← map_sub, ← mul_sub]
  refine Submodule.add_mem _ ?_
    (w.errors_mono A (Nat.zero_le _) (w.split_error D hs i))
  intro R hr ht
  have hprod := (D.spec_proj i _ _ hr).1
  obtain ⟨Q, hQ, P, hP, ha, -⟩ := A.spec_mul hprod
  exact hx hP ((w.step hn ha (hu hQ)).2 ht)
variable [DecidableEq C] {L : Type}
private lemma run_error {u : L → A} (hu : ∀ l, A.spec p.m (u l) ⊆ s.letter)
    {e : Expr C L} {x y : C → A} (run : Run (safeHold s A) u e x y)
    {v : C → A} {n : ℕ} (hn : n + e.deg (fun _ ↦ 1) ≤ 2 * p.k)
    (hx : ∀ i, v i - x i ∈ w.errors A n) (i : C) :
    (e.eval (fun l ↦ D.mat (u l)) • v) i - y i ∈ w.errors A (n + e.deg (fun _ ↦ 1)) := by
  induction run generalizing n v i with
  | diag z keep x =>
    rw [Expr.eval, Expr.deg, add_zero, Matrix.Module.smul_apply,
      Fintype.sum_eq_single i, Matrix.diagonal_apply_eq]
    · dsimp only
      by_cases h : keep i = true
      · rw [if_pos h, if_pos h, Int.cast_smul_eq_zsmul, ← smul_sub]
        exact zsmul_mem (hx i) _
      · rw [if_neg h, if_neg h, zero_smul, zero_smul, sub_self]
        exact Submodule.zero_mem _
    · intro j h
      rw [Matrix.diagonal_apply_ne _ (Ne.symm h), zero_smul]
  | @block dst src l x ys hs =>
    rw [Expr.eval, Expr.deg, Matrix.Module.single_smul, ← Pi.sub_apply, ← Pi.single_sub,
      Pi.single_apply]
    split
    · exact w.block_error D hs (hu l) hn (hx src) _
    · exact Submodule.zero_mem _
  | add _ _ ihF ihG =>
    rw [Expr.deg] at hn
    rw [Expr.eval, Expr.deg, add_smul, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact Submodule.add_mem _
      (w.errors_mono A (Nat.add_le_add_left (le_max_left _ _) n) (ihF (by omega) hx i))
      (w.errors_mono A (Nat.add_le_add_left (le_max_right _ _) n) (ihG (by omega) hx i))
  | @mul F G _ _ _ _ _ ihF ihG =>
    rw [Expr.eval, mul_smul]
    rw [Expr.deg, add_comm (F.deg _) (G.deg _), ← add_assoc] at hn ⊢
    exact ihF hn (ihG (by omega) hx) i
include w D in
theorem trace_tag {u : Letter p.B → A} {γ : k} (hγ : γ ≠ 0)
    (h : LetterConditions p s γ u) {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {f : Expr C (Letter p.B)} (hf : IsCorrection p s.time f)
    {r : A} (ht : Trace (safeHold s A) u y f s.ends r) :
    A.spec p.m (γ ^ p.d • (u .bit * y) - r) ⊆ s.endpointᶜ ∧
      A.spec p.m r ⊆ s.restᶜ := by
  obtain ⟨x, z, hs, run, rfl⟩ := ht
  let g := γ ^ p.d • (u .bit * y)
  constructor
  · change g - (∑ i ∈ s.ends, z i) ∈ confined A p.m _
    rw [← D.sum_proj g, ← Finset.univ_inter s.ends, ← Finset.filter_mem_eq_inter,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s.ends
    · let v := (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i
      rw [if_pos hi, ← sub_add_sub_cancel _ v]
      refine Submodule.add_mem _ (w.correction D hf hγ h hy i) ?_
      have hn : 0 + f.deg (fun _ ↦ 1) ≤ 2 * p.k := by rw [zero_add]; exact hf.deg
      have herr : v - z i ∈ w.errors A (2 * p.k) :=
        w.errors_mono A hn (w.run_error D h.letter_spec run hn (w.split_error D hs) i)
      intro P hp he
      exact herr hp (w.endpoint_target he)
    · rw [if_neg hi, sub_zero]
      intro P hp he
      exact hi (w.mem_ends he (D.spec_proj _ _ _ hp).2)
  · have held : ∀ i, safeHold s A i (z i) :=
      run.held hs.held
        (fun i ↦ (confined A p.m (s.safe i)).zero_mem)
        (fun i _ _ ↦ (confined A p.m (s.safe i)).add_mem)
        (fun i n _ ↦ (confined A p.m (s.safe i)).smul_of_tower_mem n)
    change (∑ i ∈ s.ends, z i) ∈ confined A p.m _
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    intro P hp hr
    exact w.not_safe hr hi (held i hp)
end Speed
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Aperture ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory
public def aperture : Set Plane :=
  {P | 0 < P 0 ∧ 2 * P 0 ≤ P 1 ∧ P 1 ≤ 3 * P 0}
public def aperturePlus : Set Plane :=
  {P | 0 < P 0 ∧ 1.9 * P 0 ≤ P 1 ∧ P 1 ≤ 3.1 * P 0}
public def apertureMass : ℝ := ∫ P in aperture, P 0 ∂angular
public structure ApertureProfile (F : Plane → ℝ) : Prop where
  le (P : Plane) : F P ≤ max (P 0) 0
  eqOn {P : Plane} : P ∈ aperture → F P = P 0
  outside {P : Plane} : P ∉ aperturePlus → F P = 0
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
namespace View
variable {E : Type}
public inductive Holds (V : View Plane E) : Plane → {X : Type} → (E → X) → Prop
  | actual {s : Plane} {X : Type} {x : E → X} (h : V.Has s x) : V.Holds s x
  | combine {s : Plane} {X Y Z : Type} {x : E → X} {y : E → Y} {z : E → Z}
      (hx : V.Holds s x) (hy : V.Holds s y)
      (h : ∀ e e', x e = x e' → y e = y e' → z e = z e') : V.Holds s z
  | segment {s t : Plane} {X : Type} {x : E → X}
      (hs : V.Holds s x) (ht : V.Holds t x)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      V.Holds (a • s + b • t) x
variable {E' X Y Z : Type}
public def HoldsOn (V : View Plane E) (S : Set Plane) (x : E → X) : Prop :=
  ∀ s ∈ S, V.Holds s x
variable {V W : View Plane E} {s : Plane} {x : E → X} {y : E → Y}
lemma Has.holds (h : V.Has s x) : V.Holds s x :=
  .actual h
namespace Holds
lemma pair (hx : V.Holds s x) (hy : V.Holds s y) :
    V.Holds s (fun e => (x e, y e)) :=
  hx.combine hy fun _ _ ex ey => Prod.ext ex ey
lemma of_fiber (hx : V.Holds s x) (h : ∀ e e', x e = x e' → y e = y e') :
    V.Holds s y :=
  hx.combine hx fun _ _ e _ => h _ _ e
lemma map (hx : V.Holds s x) (f : X → Y) : V.Holds s (fun e => f (x e)) :=
  hx.of_fiber fun _ _ e => congrArg f e
lemma map₂ (hx : V.Holds s x) (hy : V.Holds s y) (f : X → Y → Z) :
    V.Holds s (fun e => f (x e) (y e)) :=
  (hx.pair hy).map (fun z => f z.1 z.2)
lemma congr (hx : V.Holds s x) {x' : E → X} (h : ∀ e, x e = x' e) :
    V.Holds s x' :=
  funext h ▸ hx
lemma mono (hx : V.Holds s x) (h : V ≤ W) : W.Holds s x := by
  induction hx with
  | actual hx => exact .actual fun _ _ e => hx (h e)
  | combine _ _ hz hx hy => exact hx.combine hy hz
  | segment _ _ ha hb hab hs ht => exact hs.segment ht ha hb hab
lemma comap (hx : V.Holds s x) (f : E' → E) :
    (V.comap f).Holds s (fun e => x (f e)) := by
  induction hx with
  | actual hx => exact .actual fun _ _ e => hx e
  | combine _ _ hz hx hy => exact hx.combine hy fun _ _ => hz _ _
  | segment _ _ ha hb hab hs ht => exact hs.segment ht ha hb hab
lemma pull {f : E' → E} {W : View Plane E'}
    (hx : V.Holds s x) (h : V.comap f ≤ W) :
    W.Holds s (fun e => x (f e)) :=
  (hx.comap f).mono h
lemma pi {ι : Type} [Finite ι] {X : ι → Type} {x : ∀ i, E → X i}
    (hx : ∀ i, V.Holds s (x i)) :
    V.Holds s (fun e i => x i e) := by
  classical
  cases nonempty_fintype ι
  have aux (t : Finset ι) : V.Holds s (fun e (i : t) => x i e) := by
    induction t using Finset.induction_on with
    | empty =>
      apply actual
      intro _ _ _
      funext i
      exact (Finset.notMem_empty _ i.property).elim
    | @insert i t _ ih =>
      apply combine (hx i) ih
      intro e e' hi ht
      funext j
      obtain ⟨j, hj⟩ := j
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hi
      · exact congrFun ht ⟨j, h⟩
  exact (aux Finset.univ).map fun u i => u ⟨i, Finset.mem_univ _⟩
lemma pull_center {f : E' → E} {W : View Plane E'}
    (hx : V.center.Holds s x) (h : V.comap f ≤ W.center) :
    W.center.Holds s (fun e => x (f e)) :=
  hx.pull fun _ _ _ hw => ⟨h hw, fun hs => congrArg f (hw.2 hs)⟩
end Holds
lemma holds_const (V : View Plane E) (s : Plane) (x : X) : V.Holds s (fun _ => x) :=
  .actual fun _ _ _ => rfl
lemma holds_zero (V : View Plane E) (x : E → X) : V.center.Holds 0 x :=
  .actual fun _ _ h => congrArg x (h.2 rfl)
lemma convex_holds (V : View Plane E) (x : E → X) :
    Convex ℝ {s | V.Holds s x} :=
  fun _ hs _ ht _ _ => Holds.segment hs ht
namespace HoldsOn
variable {S : Set Plane}
lemma pair (hx : V.HoldsOn S x) (hy : V.HoldsOn S y) :
    V.HoldsOn S (fun e => (x e, y e)) :=
  fun s hs => (hx s hs).pair (hy s hs)
lemma of_fiber (hx : V.HoldsOn S x) (h : ∀ e e', x e = x e' → y e = y e') :
    V.HoldsOn S y :=
  fun s hs => (hx s hs).of_fiber h
lemma map (hx : V.HoldsOn S x) (f : X → Y) : V.HoldsOn S (fun e => f (x e)) :=
  fun s hs => (hx s hs).map f
lemma map₂ (hx : V.HoldsOn S x) (hy : V.HoldsOn S y) (f : X → Y → Z) :
    V.HoldsOn S (fun e => f (x e) (y e)) :=
  fun s hs => (hx s hs).map₂ (hy s hs) f
lemma congr (hx : V.HoldsOn S x) {x' : E → X} (h : ∀ e, x e = x' e) :
    V.HoldsOn S x' :=
  funext h ▸ hx
lemma mono (hx : V.HoldsOn S x) (h : V ≤ W) : W.HoldsOn S x :=
  fun s hs => (hx s hs).mono h
lemma comap (hx : V.HoldsOn S x) (f : E' → E) :
    (V.comap f).HoldsOn S (fun e => x (f e)) :=
  fun s hs => (hx s hs).comap f
lemma pull {f : E' → E} {W : View Plane E'}
    (hx : V.HoldsOn S x) (h : V.comap f ≤ W) :
    W.HoldsOn S (fun e => x (f e)) :=
  (hx.comap f).mono h
lemma subset {T : Set Plane} (hx : V.HoldsOn S x) (h : T ⊆ S) : V.HoldsOn T x :=
  fun s hs => hx s (h hs)
lemma union {T : Set Plane} (hs : V.HoldsOn S x) (ht : V.HoldsOn T x) :
    V.HoldsOn (S ∪ T) x :=
  fun s h => Or.elim h (hs s) (ht s)
lemma convexHull (hx : V.HoldsOn S x) : V.HoldsOn (convexHull ℝ S) x :=
  fun _ hs => convexHull_min (fun {_} h => hx _ h) (V.convex_holds x) hs
lemma pi {ι : Type} [Finite ι] {X : ι → Type} {x : ∀ i, E → X i}
    (hx : ∀ i, V.HoldsOn S (x i)) :
    V.HoldsOn S (fun e i => x i e) :=
  fun s hs => Holds.pi fun i => hx i s hs
lemma pull_center {f : E' → E} {W : View Plane E'}
    (hx : V.center.HoldsOn S x) (h : V.comap f ≤ W.center) :
    W.center.HoldsOn S (fun e => x (f e)) :=
  fun _ hs => (hx _ hs).pull_center h
lemma insert_zero (hx : V.center.HoldsOn S x) :
    V.center.HoldsOn (insert 0 S) x := by
  rintro s (rfl | hs)
  · exact V.holds_zero _
  · exact hx s hs
end HoldsOn
end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CoreTest ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
public structure CoreTest (K : Type) [Field K] [NumberField K]
    {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) (E : Type) where
  red : 𝓞 K →+* k
  φ : (E → k) →ₐ[k] A
namespace CoreTest
variable {K k : Type} [Field K] [NumberField K] [Field k] {m : ℕ}
variable {A : SpectralAlgebra k m} {E : Type} (t : CoreTest K A E)
public def eval : (E → 𝓞 K) →+* A :=
  t.φ.toRingHom.comp (RingHom.pi fun e => t.red.comp (Pi.evalRingHom _ e))
public def Available (V : View Plane E) : Prop :=
  ∀ ⦃u : Plane⦄ ⦃x : E → k⦄, V.center.Holds u x →
    ∀ ⦃P : Momentum⦄, ((3 / 4 : ℝ) : EReal) < P.coord u →
      A.Pass m (t.φ x) P
lemma eval_apply (x : E → 𝓞 K) : t.eval x = t.φ (t.red ∘ x) := rfl
lemma eval_const (c : 𝓞 K) : t.eval (fun _ => c) = algebraMap k A (t.red c) :=
  t.φ.commutes (t.red c)
lemma eval_smul (c : 𝓞 K) (x : E → 𝓞 K) :
    t.eval (c • x) = (t.red c) • t.eval x := by
  change t.eval ((fun _ => c) * x) = _
  rw [map_mul, eval_const, Algebra.smul_def]
variable {F : Type}
public def project (f : E → F) : CoreTest K A F where
  red := t.red
  φ := t.φ.comp (AlgHom.pi (fun e => Pi.evalAlgHom k _ (f e)))
@[simp]
lemma project_eval (f : E → F) (x : F → 𝓞 K) :
    (t.project f).eval x = t.eval (x ∘ f) := rfl
variable {t : CoreTest K A E} {V : View Plane E}
lemma Available.pass (h : t.Available V) {u : Plane} {x : E → 𝓞 K}
    (hx : V.center.Holds u x)
    {P : Momentum} (hP : ((3 / 4 : ℝ) : EReal) < P.coord u) :
    A.Pass m (t.eval x) P :=
  h (hx.map t.red) hP
lemma Available.project (h : t.Available V) {W : View Plane F} {f : E → F}
    (hf : W.comap f ≤ V.center) : (t.project f).Available W :=
  fun _ _ hx _ hP => h (hx.pull_center hf) hP
lemma Available.mono (h : t.Available V) {W : View Plane E} (hw : W ≤ V.center) :
    t.Available W :=
  fun _ _ hx _ hP => h (hx.pull_center (f := id) hw) hP
end CoreTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace BoseMeasure
public def kernel (t r : ℝ) : ℝ :=
  cosh (r / (2 * t)) / (8 * π * t ^ 3 * r * sinh (r / (2 * t)) ^ 3)
public def density (t : ℝ) (p : Plane) : ENNReal :=
  ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(‖p‖ ^ 2 + z ^ 2)))
end BoseMeasure
public def bose (t : ℝ) : Measure Plane :=
  if 0 < t then volume.withDensity (BoseMeasure.density t) else 0
theorem BoseMeasure.bose_def {t : ℝ} (ht : 0 < t) :
    bose t = volume.withDensity (BoseMeasure.density t) :=
  if_pos ht
theorem bose_of_nonpos {t : ℝ} (ht : t ≤ 0) : bose t = 0 :=
  if_neg ht.not_gt
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hyperbolic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real Filter Set
open scoped Topology
public def axis (t x : ℝ) : ℝ := 1 / (4 * t ^ 2 * sinh (x / (2 * t)) ^ 2)
public def tail (t x : ℝ) : ℝ := (1 / (exp (x / t) - 1)) / t
public def potential (t x : ℝ) : ℝ := -log (1 - exp (-(x / t)))
variable {t x : ℝ}
theorem kernel_nonneg (ht : 0 < t) (hx : 0 ≤ x) : 0 ≤ kernel t x := by
  unfold kernel
  have : 0 ≤ sinh (x / (2 * t)) := sinh_nonneg_iff.mpr (by positivity)
  positivity
theorem hasDerivAt_neg_axis (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -axis t x) (2 * π * x * kernel t x) x := by
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! ((hasDerivAt_const x (1 : ℝ)).div
    (((((hasDerivAt_id' x).div_const (2 * t)).sinh).fun_pow 2).const_mul (4 * t ^ 2))
    (by dsimp; positivity)).neg using 1
  unfold kernel
  field_simp
  ring
theorem hasDerivAt_neg_tail (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -tail t x) (axis t x) x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hs : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! (((hasDerivAt_const x (1 : ℝ)).div
    (((hasDerivAt_id' x).div_const t).exp.sub_const 1) he.ne').div_const t).neg using 1
  unfold axis
  field_simp
  rw [sinh_eq, exp_neg, show exp (x / t) = exp (x / (2 * t)) ^ 2 by
    rw [← exp_nat_mul]; congr 1; ring]
  field_simp
  ring
theorem tail_nonneg (ht : 0 < t) (hx : 0 < x) : 0 ≤ tail t x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  unfold tail
  positivity
theorem hasDerivAt_neg_potential (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -potential t x) (tail t x) x := by
  have h : 0 < x / t := by positivity
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have he' : 0 < 1 - exp (-(x / t)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
  simp only [potential, neg_neg]
  convert! (((hasDerivAt_id' x).div_const t).neg.exp.const_sub 1).log he'.ne' using 1
  unfold tail
  dsimp
  field_simp
  rw [exp_neg]
  field_simp
theorem tendsto_axis (ht : 0 < t) : Tendsto (axis t) atTop (𝓝 0) := by
  have hs : Tendsto sinh atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact self_le_sinh_iff.mpr hx
  refine tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) ?_)
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (hs.comp (tendsto_id.atTop_div_const (by positivity)))
theorem tendsto_tail (ht : 0 < t) : Tendsto (tail t) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_right _ (-1) (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const ht)))
  unfold tail
  simpa [sub_eq_add_neg] using h.div_const t
theorem tendsto_potential (ht : 0 < t) : Tendsto (potential t) atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const ht))
  unfold potential
  simpa using ((h.const_sub 1).log (by norm_num)).neg
private theorem mul_cosh_le (hx : 0 ≤ x) : x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  let r (x : ℝ) := cosh x ^ (1 / 3 : ℝ)
  have rc (x) : r x ^ 3 = cosh x := by
    unfold r
    rw [← rpow_mul_natCast (cosh_pos x).le]; norm_num
  have rp (x) : 0 < r x := rpow_pos_of_pos (cosh_pos x) _
  have rd (x) : HasDerivAt r (sinh x * (1 / 3) * (r x / cosh x)) x := by
    convert! (hasDerivAt_cosh x).rpow_const (p := 1 / 3) (.inl (cosh_pos x).ne') using 1
    rw [rpow_sub_one (cosh_pos x).ne']
  have d (x) : HasDerivAt (fun x => sinh x / r x - x)
      ((r x ^ 2 - 1) ^ 2 * (2 * r x ^ 2 + 1) / (3 * cosh x * r x)) x := by
    convert! ((hasDerivAt_sinh x).div (rd x) (rp x).ne').sub (hasDerivAt_id' x) using 1
    rw [← rc]
    have := rp x
    field_simp
    have h := cosh_sq_sub_sinh_sq x
    rw [← rc] at h
    linear_combination -h
  have h := monotone_of_hasDerivAt_nonneg d (fun x => by have := rp x; dsimp; positivity) hx
  simp only [sinh_zero, zero_div, sub_zero, sub_nonneg] at h
  rw [← rc, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hx (rp x).le) ((le_div_iff₀ (rp x)).mp h) _
theorem kernel_le (ht : 0 < t) (hx : 0 < x) :
    kernel t x ≤ 1 / (π * x ^ 4) := by
  have hy : 0 < x / (2 * t) := by positivity
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr hy
  have h := mul_cosh_le hy.le
  unfold kernel
  field_simp at h ⊢
  linear_combination h
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Projection ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {t a x : ℝ}
private theorem ftc {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt (fun x => -f x) (g x) x)
    (hp : ∀ x ∈ Ioi a, 0 ≤ g x) (hl : Tendsto f atTop (𝓝 0)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (g x) = ENNReal.ofReal (f a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hd hp hl.neg)
    ((ae_restrict_mem measurableSet_Ioi).mono hp), integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl.neg]
  simp
private theorem radial_sq {f : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (f (y ^ 2 + z ^ 2)) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (2 * π * r * f (r ^ 2)) := by
  rw [← lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (f (p.1 ^ 2 + p.2 ^ 2))) (by fun_prop),
    ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm, polarCoord_target]
  simp only [polarCoord_symm_apply, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, smul_eq_mul]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  dsimp only
  rw [setLIntegral_const, volume_Ioo, sub_neg_eq_add, ← two_mul,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π * r), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π)]
  ac_rfl
private theorem measurable_kernel (t) : Measurable (kernel t) := by
  unfold kernel
  fun_prop
private theorem lintegral_kernel (ht : 0 < t) (hx : x ≠ 0) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(x ^ 2 + y ^ 2 + z ^ 2))) =
      ENNReal.ofReal (axis t |x|) := by
  simp_rw [add_assoc]
  rw [radial_sq (f := fun r => kernel t (√(x ^ 2 + r))) ((measurable_kernel t).comp (by fun_prop)),
    ftc (f := fun r => axis t (√(x ^ 2 + r ^ 2)))]
  · simp [sqrt_sq_eq_abs]
  · intro r hr
    have h : 0 < x ^ 2 + r ^ 2 := by positivity
    convert! (hasDerivAt_neg_axis ht (sqrt_pos_of_pos h)).comp r
      ((((hasDerivAt_id' r).fun_pow 2).const_add (x ^ 2)).sqrt h.ne') using 1
    dsimp
    field_simp
  · intro r (hr : 0 < r)
    exact mul_nonneg (by positivity) (kernel_nonneg ht (sqrt_nonneg _))
  · exact (tendsto_axis ht).comp (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_pow_atTop (by decide))))
variable {u : Plane}
private theorem coordinates (hu : ‖u‖ = 1) {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ P, f ⟪u, P⟫ (‖P‖ ^ 2) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x (x ^ 2 + y ^ 2) := by
  obtain ⟨e, he⟩ : ∃ e : Plane ≃ₗᵢ[ℝ] ℂ, e u = 1 := by
    let e := Complex.orthonormalBasisOneI.repr.symm
    exact ⟨e.trans (ℝ ∙ (e u - 1))ᗮ.reflection, Submodule.reflection_sub (by simp [hu])⟩
  have hm : Measurable (fun p : ℝ × ℝ => f p.1 (p.1 ^ 2 + p.2 ^ 2)) :=
    hf.comp (f := fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
  rw [← lintegral_prod _ hm.aemeasurable, ← Measure.volume_eq_prod,
    ← (Complex.volume_preserving_equiv_real_prod.comp e.measurePreserving).lintegral_comp hm]
  refine lintegral_congr fun P => ?_
  rw [← e.inner_map_map, he, Complex.inner, map_one, mul_one, ← e.norm_map P,
    Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  rfl
private theorem measurable_int_kernel (t : ℝ) :
    Measurable (fun r : ℝ => ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(r + z ^ 2)))) :=
  Measurable.lintegral_prod_right'
    (f := fun p : ℝ × ℝ => ENNReal.ofReal (kernel t (√(p.1 + p.2 ^ 2))))
    (ENNReal.measurable_ofReal.comp ((measurable_kernel t).comp
      (Real.continuous_sqrt.measurable.comp (measurable_fst.add (measurable_snd.pow_const 2)))))
theorem measurable_density (t) : Measurable (density t) :=
  (measurable_int_kernel t).comp (continuous_norm.measurable.pow_const 2)
theorem projection (ht : 0 < t) (hu : ‖u‖ = 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ P, f ⟪u, P⟫ ∂(bose t) = ∫⁻ x, ENNReal.ofReal (axis t |x|) * f x := by
  rw [bose_def ht, lintegral_withDensity_eq_lintegral_mul _ (measurable_density t) (by fun_prop)]
  apply (coordinates hu (f := fun x r =>
    (∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(r + z ^ 2)))) * f x)
    (((measurable_int_kernel t).comp measurable_snd).mul (hf.comp measurable_fst))).trans
  apply lintegral_congr_ae
  have : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with x hx
  have hm_y : Measurable (fun y : ℝ => ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(x ^ 2 + y ^ 2 + z ^ 2)))) :=
    (measurable_int_kernel t).comp (measurable_const.add (measurable_id.pow_const 2))
  rw [lintegral_mul_const _ hm_y, lintegral_kernel ht hx]
theorem mass (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    bose t {P | a < ⟪u, P⟫} = ENNReal.ofReal (tail t a) := by
  have h := projection ht hu (f := (Ioi a).indicator 1) (measurable_one.indicator measurableSet_Ioi)
  simp only [← indicator_comp_right (fun P => ⟪u, P⟫),
    ← indicator_mul_right _ (fun x => ENNReal.ofReal (axis t |x|)), Pi.one_apply, mul_one] at h
  rw [lintegral_indicator measurableSet_Ioi] at h
  refine (lintegral_indicator_one (by measurability)).symm.trans (h.trans ?_)
  apply ftc _ _ (tendsto_tail ht)
  · intro x hx
    rw [abs_of_pos (ha.trans_le hx)]
    exact hasDerivAt_neg_tail ht (ha.trans_le hx)
  · intro x _
    unfold axis
    positivity
private theorem unit_hinge (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (potential t a) := by
  rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop)]
  calc
    _ = ∫⁻ x in Ioi 0, ENNReal.ofReal (tail t (x + a)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      simp only [posPart_def, lt_sup_iff, lt_sub_iff_add_lt, hx.not_gt, or_false]
      exact mass ht hu (by positivity)
    _ = _ := by
      rw [ftc (f := fun x => potential t (x + a)), zero_add]
      · intro x hx
        exact (hasDerivAt_neg_potential ht (add_pos_of_nonneg_of_pos hx ha)).comp_add_const x a
      · exact fun _ hx => tail_nonneg ht (add_pos hx ha)
      · exact (tendsto_potential ht).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
theorem lintegral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (‖u‖ * potential t (a / ‖u‖)) := by
  by_cases h : u = 0
  · simp [h, posPart_eq_zero.mpr (neg_nonpos.mpr ha.le)]
  have hu : 0 < ‖u‖ := by positivity
  have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hu.ne']
  rw [ENNReal.ofReal_mul hu.le, ← unit_hinge ht h1 (div_pos ha hu), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun P => ?_
  simp only [← ENNReal.ofReal_mul hu.le, posPart_def, real_inner_smul_left]
  rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub, mul_inv_cancel_left₀ hu.ne',
    mul_div_cancel₀ _ hu.ne']
theorem integrable_hinge (t : ℝ) (u : Plane) (ha : 0 < a) :
    Integrable (fun P => (⟪u, P⟫ - a)⁺) (bose t) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [bose_of_nonpos ht]
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => posPart_nonneg _)).mpr ?_⟩
  rw [lintegral_hinge ht u ha]
  exact ENNReal.ofReal_lt_top
theorem potential_nonneg (ht : 0 < t) (ha : 0 ≤ a) : 0 ≤ potential t a :=
  neg_nonneg.mpr (log_nonpos
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (sub_le_self _ (by positivity)))
theorem integral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫ P, (⟪u, P⟫ - a)⁺ ∂(bose t) = ‖u‖ * potential t (a / ‖u‖) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop),
    lintegral_hinge ht u ha, ENNReal.toReal_ofReal
      (mul_nonneg (norm_nonneg _) (potential_nonneg ht (by positivity)))]
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Radial ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real Set Filter MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure
private theorem vertical {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : ℝ, ENNReal.ofReal (1 / (π * (r ^ 2 + x ^ 2) ^ 2)) =
      ENNReal.ofReal (1 / (2 * r ^ 3)) := by
  have hd x := ((hasDerivAt_id' x).div_const r).arctan
  have hm := monotone_of_hasDerivAt_nonneg hd (fun x => by dsimp; positivity)
  have hs : Function.Surjective (fun x => x/r) := fun y => ⟨y*r, mul_div_cancel_right₀ _ hr.ne'⟩
  calc
    _ = ∫⁻ θ in (fun x => arctan (x/r)) '' univ, ENNReal.ofReal (cos θ ^ 2 / (π * r ^ 3)) := by
      rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
        (fun x _ => (hd x).hasDerivWithinAt) (hm.monotoneOn _), Measure.restrict_univ]
      refine lintegral_congr (fun x => ?_)
      rw [cos_sq_arctan, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ = _ := by
      rw [image_univ, show range (fun x => arctan (x/r)) = _ from hs.range_comp arctan, range_arctan,
        restrict_Ioo_eq_restrict_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal ((show Continuous _ from ?_).integrableOn_Ioc)
          (Eventually.of_forall fun _ => by dsimp; positivity), integral_div,
        ← intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_cos_sq]
      · congr 1
        rw [cos_neg, cos_pi_div_two]
        field_simp
        ring
      · fun_prop
theorem bose_le_radial (t : ℝ) : bose t ≤ radial := by
  rcases le_or_gt t 0 with ht | ht
  · rw [bose_of_nonpos ht]
    exact bot_le
  rw [bose_def ht, radial_eq_density]
  apply withDensity_mono
  have : ∀ᵐ p : Plane ∂volume, p ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with p hp
  rw [← one_div, ← vertical (norm_pos_iff.mpr hp)]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((kernel_le ht (by positivity)).trans ?_)
  rw [show 4 = 2*2 from rfl, pow_mul, sq_sqrt (by positivity)]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Unique ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {t : ℝ} {μ : Measure Plane}
private def cost (t : ℝ) (v : Plane) (a : ℝ) : ℝ := ‖v‖ * potential t (a / ‖v‖)
private theorem integrable_cost (ht : 0 < t) (v : Plane) : IntegrableOn (cost t v) (Ioi 0) := by
  by_cases hv : v = 0
  · unfold cost; simp [hv, IntegrableOn]
  apply Integrable.const_mul
  simp only [potential, div_eq_inv_mul, ← mul_assoc]
  rw [← IntegrableOn, integrableOn_Ioi_comp_mul_left_iff (fun x => -log (1 - exp (-x))) _ (by positivity),
    mul_zero]
  refine Integrable.mono' ((integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (by norm_num)
    (zero_lt_one : 0 < (1 : ℝ)) one_half_pos).const_mul 2) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have h : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hx' : x * exp (-x) ≤ 1 - exp (-x) := by
    rw [exp_neg]
    field_simp
    linarith [add_one_le_exp x]
  rw [rpow_one, rpow_neg hx.le, ← sqrt_eq_rpow, Real.norm_of_nonneg
    (neg_nonneg.mpr (log_nonpos h.le (by linarith [exp_pos (-x)])))]
  calc
    _ ≤ 2 * ((√(1 - exp (-x)))⁻¹ - 1) := by
      have := one_sub_inv_le_log_of_pos (sqrt_pos_of_pos h)
      rw [log_sqrt h.le] at this
      linarith
    _ ≤ 2 * (exp (-x) / √(1 - exp (-x))) := by
      field_simp
      nlinarith [sq_sqrt h.le, sqrt_nonneg (1 - exp (-x)), exp_pos (-x)]
    _ ≤ 2 * (exp (-x) / √(x * exp (-x))) := by gcongr
    _ = _ := by
      rw [sqrt_mul hx.le, show exp (-x) = exp (-(1 / 2) * x) ^ 2 by rw [← exp_nat_mul]; congr 1; ring,
        sqrt_sq (exp_pos _).le]
      field_simp
open Complex (I)
open scoped ComplexConjugate
private def phase (x : ℝ) : ℂ := Complex.exp (x * I)
private def compExp (x : ℝ) : ℂ := 1 + x * I - phase x
private def half (x : ℝ) : ℂ := ∫ a in Ioi 0, phase a * ((x - a)⁺ : ℝ)
private theorem half_zero {x : ℝ} (h : x ≤ 0) : half x = 0 := by
  unfold half
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro a (ha : 0 < a)
  simp [posPart_eq_zero.mpr (sub_nonpos.mpr (h.trans ha.le))]
private theorem half_pos {x : ℝ} (h : 0 ≤ x) : half x = compExp x := by
  rw [half, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 x)
      measurableSet_Ioi Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le h]
  swap
  · rintro a ⟨ha, hax⟩
    have : x ≤ a := le_of_not_ge (fun h => hax ⟨ha, h⟩)
    simp [posPart_eq_zero.mpr (sub_nonpos.mpr this)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun a : ℝ => phase a * (-1 - (x - (a : ℂ)) * I))]
  · simp [phase, compExp]
    ring
  · intro a ha
    rw [uIcc_of_le h] at ha
    rw [posPart_eq_self.mpr (sub_nonneg.mpr ha.2)]
    have d := (hasDerivAt_id' a).ofReal_comp
    convert! (d.mul_const I).cexp.mul (((d.const_sub (x : ℂ)).mul_const I).const_sub (-1)) using 1
    simp only [phase, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination Complex.exp ((a : ℂ) * I) * ((x : ℂ) - a) * Complex.I_sq
  · apply Continuous.intervalIntegrable
    unfold phase
    fun_prop
private theorem compExp_half (x) : compExp x = half x + conj (half (-x)) := by
  rcases le_total 0 x with h | h
  · rw [half_zero (neg_nonpos.mpr h), half_pos h, map_zero, add_zero]
  · rw [half_zero h, half_pos (neg_nonneg.mpr h)]
    simp [compExp, phase, ← Complex.exp_conj]
private def Law (μ : Measure Plane) (t : ℝ) : Prop :=
  ∀ (v : Plane) (a : ℝ), 0 < a →
    Integrable (fun P => (⟪v, P⟫ - a)⁺) μ ∧
    ∫ P, (⟪v, P⟫ - a)⁺ ∂μ = cost t v a
variable [SFinite μ]
private def halfCost (t : ℝ) (v : Plane) : ℂ :=
  ∫ a in Ioi 0, phase a * (cost t v a : ℂ)
private theorem half_formula (ht : 0 < t) (hμ : Law μ t) (v : Plane) :
    Integrable (fun P => half ⟪v, P⟫) μ ∧ ∫ P, half ⟪v, P⟫ ∂μ = halfCost t v := by
  have h : Integrable (Function.uncurry (fun a P => phase a * ((⟪v, P⟫ - a)⁺ : ℝ)))
      ((volume.restrict (Ioi 0)).prod μ) := by
    apply (integrable_prod_iff (by unfold phase; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      exact (hμ v a ha).1.ofReal.const_mul (phase a)
    · apply (integrable_cost ht v).integrable.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      simp only [Function.uncurry_apply_pair, norm_mul, phase, Complex.norm_exp_ofReal_mul_I,
        one_mul, Complex.norm_real, Real.norm_of_nonneg (posPart_nonneg _)]
      exact (hμ v a ha).2.symm
  refine ⟨h.integral_prod_right, (integral_integral_swap h).symm.trans ?_⟩
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a ha
  dsimp only
  rw [integral_const_mul, integral_complex_ofReal, (hμ v a ha).2]
private def transform (t : ℝ) (v : Plane) : ℂ := halfCost t v + conj (halfCost t (-v))
private theorem compExp_formula (ht : 0 < t) (hμ : Law μ t) (v : Plane) :
    Integrable (fun P => compExp ⟪v, P⟫) μ ∧
    ∫ P, compExp ⟪v, P⟫ ∂μ = transform t v := by
  simp only [compExp_half, ← inner_neg_left]
  obtain ⟨h, eh⟩ := half_formula ht hμ v
  obtain ⟨k, ek⟩ := half_formula ht hμ (-v)
  have k' : Integrable (fun P => conj (half ⟪-v, P⟫)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp k
  exact ⟨h.add k', by rw [integral_add h k', integral_conj, eh, ek]; rfl⟩
private def weight (s P : Plane) : NNReal :=
  ⟨2 * (1 - cos ⟪s, P⟫), mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))⟩
private theorem continuous_weight (s) : Continuous (weight s) := by
  unfold weight
  fun_prop
private theorem weight_eq (s P) : (weight s P : ℝ) = 2 * (compExp ⟪s, P⟫).re := by
  simp [weight, compExp, phase]
  rfl
private theorem weight_mul_phase (s v P : Plane) :
    weight s P • phase ⟪P, v⟫ =
      compExp ⟪v + s, P⟫ + compExp ⟪v - s, P⟫ - 2 * compExp ⟪v, P⟫ := by
  rw [real_inner_comm v P, inner_add_left, inner_sub_left]
  change (↑(2 * (1 - cos ⟪s, P⟫)) : ℂ) * _ = _
  unfold compExp phase
  push_cast
  rw [sub_eq_add_neg (↑⟪v, P⟫ : ℂ), add_mul (↑⟪v, P⟫ : ℂ), add_mul (↑⟪v, P⟫ : ℂ)]
  rw [Complex.exp_add, Complex.exp_add]
  linear_combination -(Complex.exp (↑⟪v, P⟫ * I)) * Complex.two_cos (↑⟪s, P⟫)
private def weighted (μ : Measure Plane) (s : Plane) : Measure Plane :=
  μ.withDensity fun P => weight s P
private theorem finite_weighted (ht : 0 < t) (hμ : Law μ t) (s : Plane) :
    IsFiniteMeasure (weighted μ s) := by
  have h : Integrable (fun P => (weight s P : ℝ)) μ := by
    simp_rw [weight_eq]
    exact (compExp_formula ht hμ s).1.re.const_mul 2
  apply isFiniteMeasure_withDensity
  simpa only [ENNReal.ofReal_coe_nnreal] using h.lintegral_lt_top.ne
private theorem char_weighted (ht : 0 < t) (hμ : Law μ t) (s v : Plane) :
    charFun (weighted μ s) v = transform t (v + s) + transform t (v - s) - 2 * transform t v := by
  change ∫ P, phase ⟪P, v⟫ ∂(weighted μ s) = _
  rw [weighted, integral_withDensity_eq_integral_smul (continuous_weight s).measurable]
  simp_rw [weight_mul_phase]
  obtain ⟨h, eh⟩ := compExp_formula ht hμ (v + s)
  obtain ⟨k, ek⟩ := compExp_formula ht hμ (v - s)
  obtain ⟨l, el⟩ := compExp_formula ht hμ v
  rw [integral_sub, integral_add h k, eh, ek, integral_const_mul, el]
  · exact h.add k
  · exact l.const_mul _
theorem unique (ht : 0 < t) (h0 : μ {0} = 0)
    (h : ∀ (v : Plane) (a : ℝ), 0 < a →
      Integrable (fun P => (⟪v, P⟫ - a)⁺) μ ∧
      ∫ P, (⟪v, P⟫ - a)⁺ ∂μ = ∫ P, (⟪v, P⟫ - a)⁺ ∂(bose t)) :
    μ = bose t := by
  have : SFinite (bose t) := by rw [bose_def ht]; infer_instance
  have hμ : Law μ t := fun v a ha =>
    ⟨(h v a ha).1, (h v a ha).2.trans (integral_hinge ht v ha)⟩
  have hb : Law (bose t) t := fun v a ha =>
    ⟨integrable_hinge t v ha, integral_hinge ht v ha⟩
  have hw (s) : weighted μ s = weighted (bose t) s := by
    have := finite_weighted ht hμ s
    have := finite_weighted ht hb s
    exact Measure.ext_of_charFun
      (funext fun v => (char_weighted ht hμ s v).trans (char_weighted ht hb s v).symm)
  let U (s) := {P | weight s P ≠ 0}
  have hU (s) : IsOpen (U s) := isOpen_ne_fun (continuous_weight s) continuous_const
  have hcover {ν : Measure Plane} (hz : ν {0} = 0) : ν.restrict (⋃ s, U s) = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    have : ∀ᵐ P ∂ν, P ≠ 0 := by simpa [ae_iff] using hz
    filter_upwards [this] with P hP
    apply mem_iUnion.mpr
    refine ⟨(π / ‖P‖ ^ 2) • P, (NNReal.coe_pos.mp ?_).ne'⟩
    change 0 < 2 * (1 - cos _)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity), cos_pi]
    norm_num
  have hb0 : bose t {0} = 0 := by
    rw [bose_def ht]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  rw [← hcover h0, ← hcover hb0, ← hTU, Measure.restrict_biUnion_congr hT]
  intro s _
  have undo (ν : Measure Plane) :
      ((weighted ν s).restrict (U s)).withDensity (fun P => (weight s P : ENNReal)⁻¹)
      = ν.restrict (U s) := by
    rw [weighted, restrict_withDensity (hU s).measurableSet]
    exact withDensity_inv_same (by have := continuous_weight s; fun_prop)
      ((ae_restrict_mem (hU s).measurableSet).mono fun _ => ENNReal.coe_ne_zero.mpr)
      (Eventually.of_forall fun _ => ENNReal.coe_ne_top)
  rw [← undo, ← undo (bose t), hw]
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Pair ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure Pair where
  site : Plane
  b : ℝ
namespace Pair
theorem ext {a b : Pair} (h1 : a.site = b.site) (h2 : a.b = b.b) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl
public def toProd : Pair ≃ Plane × ℝ where
  toFun p := (p.site, p.b)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public instance : NormedAddCommGroup Pair := toProd.normedAddCommGroup
public instance : NormedSpace ℝ Pair := toProd.addEquiv.normedSpace ℝ
public def prodIso : Pair ≃ₗᵢ[ℝ] Plane × ℝ where
  toLinearEquiv := toProd.addEquiv.linearEquiv ℝ
  norm_map' _ := rfl
public instance : FiniteDimensional ℝ Pair :=
  prodIso.symm.toLinearEquiv.finiteDimensional
@[simp] lemma prodIso_apply (p : Pair) : prodIso p = (p.site, p.b) := rfl
@[simp] lemma prodIso_symm_apply (x) : prodIso.symm x = ⟨x.1,x.2⟩ := rfl
variable (p q : Pair) (r : ℝ) (P : Plane)
@[simp] lemma zero_site : (0 : Pair).site = 0 := rfl
@[simp] lemma zero_b : (0 : Pair).b = 0 := rfl
@[simp] lemma add_site : (p + q).site = p.site + q.site := rfl
@[simp] lemma add_b : (p + q).b = p.b + q.b := rfl
@[simp] lemma neg_site : (-p).site = -p.site := rfl
@[simp] lemma neg_b : (-p).b = -p.b := rfl
@[simp] lemma sub_site : (p - q).site = p.site - q.site := rfl
@[simp] lemma sub_b : (p - q).b = p.b - q.b := rfl
@[simp] lemma smul_site : (r • p).site = r • p.site := rfl
@[simp] lemma smul_b : (r • p).b = r • p.b := rfl
section
variable {X : Type*} [TopologicalSpace X]
lemma continuous_site {f : X → Pair} (hf : Continuous f) :
    Continuous (fun x => (f x).site) := (prodIso.continuous.comp hf).fst
lemma continuous_b {f : X → Pair} (hf : Continuous f) :
    Continuous (fun x => (f x).b) := (prodIso.continuous.comp hf).snd
lemma continuous_mk {f : X → Plane} {g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Pair.mk (f x) (g x)) :=
  prodIso.symm.continuous.comp (hf.prodMk hg)
end
public def eval (p : Pair) (P : Plane) : ℝ := ⟪p.site, P⟫ + p.b
public instance : CoeFun Pair (fun _ => Plane → ℝ) := ⟨eval⟩
lemma apply_def : p P = ⟪p.site, P⟫ + p.b := rfl
@[simp] lemma mk_apply (x : Plane) (b : ℝ) (P : Plane) :
    Pair.mk x b P = ⟪x, P⟫ + b := rfl
@[simp] lemma apply_zero : p 0 = p.b := by simp [apply_def]
@[simp] lemma zero_apply : (0 : Pair) P = 0 := by simp [apply_def]
@[simp] lemma add_apply : (p + q) P = p P + q P := by
  simp only [apply_def, add_site, add_b, inner_add_left]
  ring
@[simp] lemma neg_apply : (-p) P = -p P := by
  simp only [apply_def, neg_site, neg_b, inner_neg_left]
  ring
@[simp] lemma sub_apply : (p - q) P = p P - q P := by simp [sub_eq_add_neg]
@[simp] lemma smul_apply : (r • p) P = r * p P := by
  simp [apply_def, real_inner_smul_left, mul_add]
lemma continuous_apply {X : Type*} [TopologicalSpace X]
    {f : X → Pair} {g : X → Plane} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x (g x)) := by
  simp_rw [apply_def]
  exact ((continuous_site hf).inner hg).add (continuous_b hf)
public def evalLinear (P : Plane) : Pair →ₗ[ℝ] ℝ where
  toFun p := p P
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..
public def siteLinear : Pair →ₗ[ℝ] Plane where
  toFun := site
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def bLinear : Pair →ₗ[ℝ] ℝ where
  toFun := b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] lemma evalLinear_apply : evalLinear P p = p P := rfl
@[simp] lemma siteLinear_apply : siteLinear p = p.site := rfl
@[simp] lemma bLinear_apply : bLinear p = p.b := rfl
variable {ι : Type*}
@[simp] lemma sum_apply (s : Finset ι) (p : ι → Pair) (P : Plane) :
    (∑ i ∈ s, p i) P = ∑ i ∈ s, p i P := map_sum (evalLinear P) p s
@[simp] lemma sum_site (s : Finset ι) (p : ι → Pair) :
    (∑ i ∈ s, p i).site = ∑ i ∈ s, (p i).site := map_sum siteLinear p s
@[simp] lemma sum_b (s : Finset ι) (p : ι → Pair) :
    (∑ i ∈ s, p i).b = ∑ i ∈ s, (p i).b := map_sum bLinear p s
public def rescale (p : Pair) (t : ℝ) : Pair := ⟨p.site, p.b / t⟩
@[simp] lemma rescale_site : (p.rescale r).site = p.site := rfl
@[simp] lemma rescale_b : (p.rescale r).b = p.b / r := rfl
lemma rescale_apply {t : ℝ} (ht : t ≠ 0) (P : Plane) :
    p.rescale t P = p (t • P) / t := by
  simp only [apply_def, rescale_site, rescale_b, real_inner_smul_right]
  field_simp
@[simp] lemma rescale_one : p.rescale 1 = p := by
  exact Pair.ext rfl (div_one _)
lemma rescale_rescale (s t : ℝ) :
    (p.rescale s).rescale t = p.rescale (s * t) :=
  Pair.ext rfl (div_div ..)
lemma lipschitz : LipschitzWith ‖p.site‖₊ p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [apply_def, add_sub_add_right_eq_sub, ← inner_sub_right,
    dist_eq_norm]
  exact abs_real_inner_le_norm ..
end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Basic ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public inductive IsPL : (Plane → ℝ) → Prop
  | pair (p : Pair) : IsPL p
  | sup {f g} : IsPL f → IsPL g → IsPL (f ⊔ g)
  | inf {f g} : IsPL f → IsPL g → IsPL (f ⊓ g)
namespace IsPL
variable {f g : Plane → ℝ}
lemma zero : IsPL 0 := by
  convert pair 0
  ext; simp
lemma add (hf : IsPL f) (hg : IsPL g) : IsPL (f + g) := by
  induction hf with
  | pair p =>
    induction hg with
    | pair q =>
      convert pair (p + q)
      ext; simp
    | sup _ _ h k => rw [add_sup]; exact h.sup k
    | inf _ _ h k => rw [add_inf]; exact h.inf k
  | sup _ _ h k => rw [sup_add]; exact h.sup k
  | inf _ _ h k => rw [inf_add]; exact h.inf k
lemma neg (hf : IsPL f) : IsPL (-f) := by
  induction hf with
  | pair p =>
    convert pair (-p)
    ext; simp
  | sup _ _ h k => rw [neg_sup]; exact h.inf k
  | inf _ _ h k => rw [neg_inf]; exact h.sup k
lemma smul_nonneg (hf : IsPL f) {c : ℝ} (hc : 0 ≤ c) : IsPL (c • f) := by
  induction hf with
  | pair p =>
    convert pair (c • p)
    ext; simp
  | sup _ _ h k =>
    convert h.sup k
    ext; exact mul_max_of_nonneg _ _ hc
  | inf _ _ h k =>
    convert h.inf k
    ext; exact mul_min_of_nonneg _ _ hc
lemma smul (hf : IsPL f) (c : ℝ) : IsPL (c • f) := by
  rcases le_total 0 c with h | h
  · exact hf.smul_nonneg h
  · simpa using (hf.smul_nonneg (neg_nonneg.mpr h)).neg
lemma sub (hf : IsPL f) (hg : IsPL g) : IsPL (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
lemma exists_lipschitz (hf : IsPL f) : ∃ K, LipschitzWith K f := by
  induction hf with
  | pair p => exact ⟨_, p.lipschitz⟩
  | sup _ _ h k => exact ⟨_, h.choose_spec.max k.choose_spec⟩
  | inf _ _ h k => exact ⟨_, h.choose_spec.min k.choose_spec⟩
end IsPL
public structure PL where
  toFun : Plane → ℝ
  prop : IsPL toFun
public instance : FunLike PL Plane ℝ where
  coe := PL.toFun
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl
public def Pair.pl (p : Pair) : PL := ⟨p, .pair p⟩
@[simp] lemma Pair.pl_apply (p : Pair) (P : Plane) : p.pl P = p P := rfl
namespace PL
variable (f g : PL) (c : ℝ) (P : Plane)
lemma ext {f g : PL} (h : ∀ P, f P = g P) : f = g := DFunLike.ext _ _ h
@[simp] lemma mk_apply (g : Plane → ℝ) (h) (P) : PL.mk g h P = g P := rfl
lemma isPL : IsPL f := f.prop
public instance : Zero PL := ⟨⟨0, .zero⟩⟩
public instance : Add PL := ⟨fun f g => ⟨_, f.isPL.add g.isPL⟩⟩
public instance : Neg PL := ⟨fun f => ⟨_, f.isPL.neg⟩⟩
public instance : Sub PL := ⟨fun f g => ⟨_, f.isPL.sub g.isPL⟩⟩
public instance : SMul ℝ PL := ⟨fun c f => ⟨_, f.isPL.smul c⟩⟩
public instance : SMul ℕ PL :=
  ⟨fun n f => ⟨n • ⇑f, by simpa only [Nat.cast_smul_eq_nsmul] using f.isPL.smul n⟩⟩
public instance : SMul ℤ PL :=
  ⟨fun n f => ⟨n • ⇑f, by simpa only [Int.cast_smul_eq_zsmul] using f.isPL.smul n⟩⟩
public instance : AddCommGroup PL :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
public instance : Module ℝ PL :=
  Function.Injective.module ℝ
    (⟨⟨DFunLike.coe, rfl⟩, fun _ _ => rfl⟩ : PL →+ (Plane → ℝ))
    DFunLike.coe_injective (fun _ _ => rfl)
public instance : Max PL := ⟨fun f g => ⟨_, f.isPL.sup g.isPL⟩⟩
public instance : Min PL := ⟨fun f g => ⟨_, f.isPL.inf g.isPL⟩⟩
public instance : LE PL := ⟨fun f g => ∀ P, f P ≤ g P⟩
public instance : LT PL := ⟨fun f g => ⇑f < ⇑g⟩
public instance : DistribLattice PL :=
  DFunLike.coe_injective.distribLattice DFunLike.coe Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
lemma le_def : f ≤ g ↔ ∀ P, f P ≤ g P := Iff.rfl
@[simp] lemma zero_apply : (0 : PL) P = 0 := rfl
@[simp] lemma add_apply : (f + g) P = f P + g P := rfl
@[simp] lemma neg_apply : (-f) P = -f P := rfl
@[simp] lemma sub_apply : (f - g) P = f P - g P := rfl
@[simp] lemma smul_apply : (c • f) P = c * f P := rfl
@[simp] lemma nsmul_apply (n : ℕ) : (n • f) P = n • f P := rfl
@[simp] lemma zsmul_apply (n : ℤ) : (n • f) P = n • f P := rfl
@[simp] lemma sup_apply : (f ⊔ g) P = max (f P) (g P) := rfl
@[simp] lemma inf_apply : (f ⊓ g) P = min (f P) (g P) := rfl
public instance : IsOrderedAddMonoid PL where
  add_le_add_left _ _ h c P := add_le_add_left (h P) (c P)
public instance : IsOrderedModule ℝ PL where
  smul_le_smul_of_nonneg_left _ ha _ _ h P := mul_le_mul_of_nonneg_left (h P) ha
  smul_le_smul_of_nonneg_right _ hf _ _ h P := mul_le_mul_of_nonneg_right h (hf P)
public def evalLinear (P : Plane) : PL →ₗ[ℝ] ℝ where
  toFun f := f P
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def evalLat (P : Plane) : LatticeHom PL ℝ where
  toFun f := f P
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
@[simp] lemma evalLinear_apply : evalLinear P f = f P := rfl
@[simp] lemma evalLat_apply : evalLat P f = f P := rfl
section
variable {ι : Type*}
@[simp] lemma sum_apply (s : Finset ι) (f : ι → PL) (P : Plane) :
    (∑ i ∈ s, f i) P = ∑ i ∈ s, f i P := map_sum (evalLinear P) f s
@[simp] lemma sup'_apply (s : Finset ι) (hs : s.Nonempty) (f : ι → PL) (P : Plane) :
    s.sup' hs f P = s.sup' hs (fun i => f i P) := map_finset_sup' (evalLat P) hs f
@[simp] lemma inf'_apply (s : Finset ι) (hs : s.Nonempty) (f : ι → PL) (P : Plane) :
    s.inf' hs f P = s.inf' hs (fun i => f i P) := map_finset_inf' (evalLat P) hs f
end
public def const (c : ℝ) : PL := ⟨fun _ => c, by
  convert IsPL.pair ⟨0, c⟩ using 1
  ext; simp⟩
@[simp] lemma const_apply : const c P = c := rfl
@[simp] lemma const_zero : const 0 = 0 := rfl
lemma exists_lipschitz : ∃ K, LipschitzWith K f := f.isPL.exists_lipschitz
lemma continuous : Continuous f := f.exists_lipschitz.choose_spec.continuous
public instance : ContinuousMapClass PL Plane ℝ where
  map_continuous := continuous
lemma induction {motive : PL → Prop} (f : PL)
    (pair : ∀ p : Pair, motive p.pl)
    (sup : ∀ f g, motive f → motive g → motive (f ⊔ g))
    (inf : ∀ f g, motive f → motive g → motive (f ⊓ g)) : motive f := by
  rcases f with ⟨f, h⟩
  induction h with
  | pair p => exact pair p
  | sup _ _ h k => exact sup _ _ h k
  | inf _ _ h k => exact inf _ _ h k
public def preScale (f : PL) (t : ℝ) : PL := ⟨fun P => f (t • P), by
  induction f using PL.induction with
  | pair p =>
    convert IsPL.pair ⟨t • p.site, p.b⟩ using 1
    ext; simp [Pair.apply_def, real_inner_smul_right, real_inner_smul_left]
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k⟩
@[simp] lemma preScale_apply : f.preScale c P = f (c • P) := rfl
public def rescale (f : PL) (t : ℝ) : PL := t⁻¹ • f.preScale t
@[simp] lemma rescale_apply : f.rescale c P = f (c • P) / c :=
  (div_eq_inv_mul ..).symm
@[simp] lemma rescale_one : f.rescale 1 = f := by apply PL.ext; intro _; simp
lemma rescale_rescale (s t : ℝ) : (f.rescale s).rescale t = f.rescale (s * t) := by
  apply PL.ext; intro _
  simp only [rescale_apply, smul_smul, div_div]
lemma rescale_mono (hc : 0 ≤ c) : Monotone (fun f : PL => f.rescale c) := by
  intro f g h P
  simp only [rescale_apply]
  exact div_le_div_of_nonneg_right (h _) hc
public def Cvx (f : PL) : Prop :=
  ∃ (s : Finset Pair) (hs : s.Nonempty), f = s.sup' hs Pair.pl
public def Homog (f : PL) : Prop :=
  ∀ (a : ℝ), 0 ≤ a → ∀ P, f (a • P) = a * f P
public def FiniteConv (f g : PL) : Prop :=
  ∃ M, ∀ P, M ≤ f P + g (-P)
public instance : Inhabited PL := ⟨0⟩
public def «conv» (f g : PL) : PL :=
  Classical.epsilon fun h =>
    (∀ P Q, h (P + Q) ≤ f P + g Q) ∧
    (∀ X, ∃ P Q, P + Q = X ∧ h X = f P + g Q)
end PL
namespace Pair
variable (p q : Pair) (r : ℝ)
lemma cvx : p.pl.Cvx :=
  ⟨{p}, Finset.singleton_nonempty _, by simp⟩
lemma homog (h : p.b = 0) : p.pl.Homog := by
  intro a _ P
  simp [apply_def, h, real_inner_smul_right]
@[simp] lemma pl_zero : (0 : Pair).pl = 0 := by apply PL.ext; intro _; simp
lemma pl_add : (p + q).pl = p.pl + q.pl := by apply PL.ext; intro _; simp
lemma pl_neg : (-p).pl = -p.pl := by apply PL.ext; intro _; simp
lemma pl_sub : (p - q).pl = p.pl - q.pl := by apply PL.ext; intro _; simp
lemma pl_smul : (r • p).pl = r • p.pl := by apply PL.ext; intro _; simp
lemma pl_rescale {r : ℝ} (hr : r ≠ 0) : (p.rescale r).pl = p.pl.rescale r := by
  apply PL.ext; intro _; simp [rescale_apply p hr]
end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Profile ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PL
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Momentum Filter
private lemma cont_add (c : ℝ) : Continuous (fun x : EReal => x + c) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (EReal.continuousAt_add (p := (x,c)) (by simp) (by simp)).tendsto.comp
    (continuousAt_id.prodMk_nhds tendsto_const_nhds)
private lemma exists_extension (f : PL) :
    ∃ g : Momentum → EReal, Continuous g ∧ ∀ x, g (of x) = f x := by
  induction f using PL.induction with
  | pair a =>
    refine ⟨fun P => P.coord a.site + a.b,
      (cont_add _).comp (continuous_coord _), fun x => ?_⟩
    simp [Pair.apply_def]
  | sup f g hf hg =>
    obtain ⟨F,cF,hF⟩ := hf
    obtain ⟨G,cG,hG⟩ := hg
    exact ⟨_, cF.sup cG, by simp [hF,hG, EReal.coe_strictMono.monotone.map_max]⟩
  | inf f g hf hg =>
    obtain ⟨F,cF,hF⟩ := hf
    obtain ⟨G,cG,hG⟩ := hg
    exact ⟨_, cF.inf cG, by simp [hF,hG, EReal.coe_strictMono.monotone.map_min]⟩
public def eval (f : PL) : Momentum → EReal := (exists_extension f).choose
lemma continuous_eval (f : PL) : Continuous f.eval :=
  (exists_extension f).choose_spec.1
@[simp] lemma eval_of (f : PL) (x : Plane) : f.eval (of x) = f x :=
  (exists_extension f).choose_spec.2 x
lemma eval_origin (f : PL) : f.eval 0 = f 0 := eval_of _ _
lemma eval_eq (f : PL) {g : Momentum → EReal} (cg : Continuous g) (h : ∀ x, (f x : EReal) = g (of x))
    (P : Momentum) : f.eval P = g P :=
  denseRange_of.induction_on P (isClosed_eq f.continuous_eval cg) fun x => (eval_of f x).trans (h x)
@[simp] lemma eval_pair (a : Pair) (P : Momentum) :
    a.pl.eval P = P.coord a.site + a.b :=
  eval_eq _ ((cont_add _).comp (continuous_coord _)) (by simp [Pair.apply_def]) P
@[simp] lemma eval_const (c : ℝ) (P : Momentum) : (PL.const c).eval P = c :=
  eval_eq _ continuous_const (by simp) P
@[simp] lemma eval_zero (P : Momentum) : (0 : PL).eval P = 0 := eval_const 0 P
lemma eval_mono {f g : PL} (h : f ≤ g) (P : Momentum) : f.eval P ≤ g.eval P := by
  refine denseRange_of.induction_on P (isClosed_le f.continuous_eval g.continuous_eval) ?_
  simpa only [eval_of, EReal.coe_le_coe_iff]
@[simp] lemma eval_sup (f g : PL) (P : Momentum) :
    (f ⊔ g).eval P = max (f.eval P) (g.eval P) :=
  eval_eq _ (f.continuous_eval.sup g.continuous_eval)
    (by simp [EReal.coe_strictMono.monotone.map_max]) P
@[simp] lemma eval_inf (f g : PL) (P : Momentum) :
    (f ⊓ g).eval P = min (f.eval P) (g.eval P) :=
  eval_eq _ (f.continuous_eval.inf g.continuous_eval)
    (by simp [EReal.coe_strictMono.monotone.map_min]) P
@[simp] lemma eval_neg (f : PL) (P : Momentum) : (-f).eval P = - f.eval P :=
  eval_eq _ f.continuous_eval.neg (by simp) P
@[simp] lemma eval_smul (f : PL) (c : ℝ) (P : Momentum) :
    (c • f).eval P = c * f.eval P := by
  have hc : Continuous fun X => (c : EReal) * f.eval X :=
    continuous_iff_continuousAt.mpr fun X =>
      EReal.Tendsto.const_mul (f.continuous_eval.tendsto X) (by simp) (by simp)
  exact eval_eq _ hc (by simp) P
lemma eval_add_const (f : PL) (c : ℝ) (P : Momentum) :
    (f + PL.const c).eval P = f.eval P + c :=
  eval_eq _ ((cont_add _).comp f.continuous_eval) (by simp) P
end OAI.NumberTheory.ExtendedRiemannHypothesis.PL
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hinge ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure
section
variable {p : Pair} {t : ℝ}
theorem eventually_hinge_eq_zero (hb : p.b < 0) : ∀ᶠ P in 𝓝 0, (p P)⁺ = 0 :=
  (p.lipschitz.continuous.continuousAt.eventually
    (gt_mem_nhds (by simpa using hb))).mono fun _ h => posPart_eq_zero.mpr (le_of_lt h)
theorem integrable_pair_bose (t : ℝ) (hb : p.b < 0) :
    Integrable (fun P => (p P)⁺) (bose t) := by
  simpa only [Pair.apply_def, sub_neg_eq_add] using
    integrable_hinge t p.site (neg_pos.mpr hb)
theorem integral_pair_bose (ht : 0 < t) (hb : p.b < 0) :
    ∫ P, (p P)⁺ ∂(bose t) = ‖p.site‖ * log (1 / (1 - exp (p.b / t / ‖p.site‖))) := by
  simpa only [Pair.apply_def, sub_neg_eq_add, potential, neg_div, neg_neg, one_div, log_inv,
    div_right_comm p.b t] using integral_hinge ht p.site (neg_pos.mpr hb)
public def hinges (s : List Pair) : PL := (s.map fun p => p.pl⁺).sum
@[simp] theorem hinges_nil : hinges [] = 0 := by simp [hinges]
@[simp] theorem hinges_cons (p : Pair) (s : List Pair) :
    hinges (p :: s) = p.pl⁺ + hinges s := by simp [hinges]
@[simp] theorem hinges_append (s t : List Pair) :
    hinges (s ++ t) = hinges s + hinges t := by simp [hinges]
namespace BoseMeasure
public inductive IsSum : PL → Prop
| zero : IsSum 0
| hinge {p : Pair} : p.b < 0 → IsSum p.pl⁺
| add {f g} : IsSum f → IsSum g → IsSum (f + g)
namespace IsSum
variable {f : PL}
theorem of_list {s : List Pair} (h : ∀ p ∈ s, p.b < 0) : IsSum (hinges s) := by
  induction s with
  | nil => rw [hinges_nil]; exact zero
  | cons p s ih =>
    simp only [List.forall_mem_cons] at h
    rw [hinges_cons]
    exact (hinge h.1).add (ih h.2)
theorem exists_list (hf : IsSum f) : ∃ s, (∀ p : Pair, p ∈ s → p.b < 0) ∧ f = hinges s := by
  induction hf with
  | zero => exact ⟨[], by simp⟩
  | @hinge p hp => exact ⟨[p], by simp [hp]⟩
  | add _ _ ih jh =>
    obtain ⟨s, hs, rfl⟩ := ih
    obtain ⟨t, ht, rfl⟩ := jh
    exact ⟨s ++ t, fun p h => (List.mem_append.mp h).elim (hs p) (ht p), (hinges_append ..).symm⟩
theorem smul (hf : IsSum f) {c : ℝ} (hc : 0 ≤ c) : IsSum (c • f) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul]
    exact zero
  induction hf with
  | zero => rw [smul_zero]; exact zero
  | @hinge p hp =>
    convert hinge (p := c • p) (mul_neg_of_pos_of_neg hc hp) using 1
    apply PL.ext; intro P
    simp [posPart_def, mul_max_of_nonneg _ _ hc.le]
  | add _ _ ih jh => rw [smul_add]; exact ih.add jh
theorem nonneg (hf : IsSum f) : 0 ≤ f := by
  induction hf with
  | zero => exact le_rfl
  | hinge _ => exact posPart_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh
theorem eventually_eq_zero (hf : IsSum f) : ∀ᶠ P in 𝓝 0, f P = 0 := by
  induction hf with
  | zero => simp
  | hinge hp => exact eventually_hinge_eq_zero hp
  | add _ _ ih jh =>
    filter_upwards [ih, jh] with P h k
    simp [h, k]
theorem integrable (hf : IsSum f) (t : ℝ) : Integrable f (bose t) := by
  induction hf with
  | zero => exact integrable_zero _ _ _
  | hinge hp => exact integrable_pair_bose t hp
  | add _ _ ih jh => exact ih.add jh
end IsSum
public def buffer (a : ℝ) : PL := ∑ i, ((Pair.mk ((EuclideanSpace.basisFun (Fin 2) ℝ) i) (-a)).pl⁺ + (Pair.mk (-(EuclideanSpace.basisFun (Fin 2) ℝ) i) (-a)).pl⁺)
private theorem buffer_apply (a : ℝ) (P : Plane) :
    buffer a P = ∑ i, ((⟪(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ - a)⁺ + (⟪-(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ - a)⁺) := by
  rw [buffer, PL.sum_apply]
  simp [posPart_def, sub_eq_add_neg]
variable {a : ℝ} {P : Plane}
theorem buffer_sum (ha : 0 < a) : IsSum (buffer a) := by
  rw [buffer, Fin.sum_univ_two]
  exact .add (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
    (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
theorem buffer_antitone : Antitone buffer := by
  intro a b hab P
  simp only [buffer_apply, posPart_def]
  gcongr
theorem buffer_zero (h : ‖P‖ ≤ a) : buffer a P = 0 := by
  have key (u : Plane) (hu : ‖u‖ = 1) : (⟪u, P⟫ - a)⁺ = 0 :=
    posPart_eq_zero.mpr (sub_nonpos.mpr ((real_inner_le_norm ..).trans (by rwa [hu, one_mul])))
  rw [buffer_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [key _ (((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one i), key _ (by rw [norm_neg, ((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one]), add_zero]
theorem buffer_bound (h : 4 * a ≤ ‖P‖) : ‖P‖ ≤ 2 * buffer a P := by
  have : ‖P‖ ≤ buffer a P + 2 * a := by
    nth_rw 1 [← ((EuclideanSpace.basisFun (Fin 2) ℝ)).sum_repr' P]
    refine (norm_sum_le ..).trans ?_
    rw [buffer_apply, show 2*a = ∑ _i : Fin 2, a by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, ((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one, mul_one, Real.norm_eq_abs, inner_neg_left]
    generalize ⟪(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ = x
    exact abs_le'.mpr ⟨by linarith [le_posPart (x-a), posPart_nonneg (-x-a)],
      by linarith [le_posPart (-x-a), posPart_nonneg (x-a)]⟩
  linarith
theorem integral_buffer (ht : 0 < t) (ha : 0 < a) :
    ∫ P, buffer a P ∂(bose t) = 4 * potential t a := by
  simp_rw [buffer_apply]
  rw [integral_finsetSum]
  swap
  · exact fun i _ => (integrable_hinge t _ ha).add (integrable_hinge t _ ha)
  calc
    _ = ∑ _i : Fin 2, (potential t a + potential t a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_add (integrable_hinge t _ ha) (integrable_hinge t _ ha),
        integral_hinge ht _ ha, integral_hinge ht _ ha, norm_neg, ((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one, one_mul, div_one]
    _ = _ := by rw [Fin.sum_univ_two]; ring
theorem exists_buffer {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ a > 0, ∃ c ≥ 0, ∀ P, f P ≤ c * buffer a P := by
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ C := by simpa [hz.self_of_nhds] using hC 0
  obtain ⟨r, hr, hz⟩ := Metric.eventually_nhds_iff.mp hz
  have ha : 0 < r/4 := by positivity
  refine ⟨r/4, ha, C * (1/r + 1) * 2, by positivity, fun P => ?_⟩
  rcases lt_or_ge ‖P‖ r with h | h
  · rw [hz (by simpa using h)]
    exact mul_nonneg (by positivity) ((buffer_sum ha).nonneg P)
  calc
    f P ≤ C * (1 + ‖P‖) := hC _
    _ ≤ C * ((1/r + 1) * ‖P‖) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      field_simp
      linarith
    _ ≤ C * ((1/r + 1) * (2 * buffer (r/4) P)) := by
      gcongr
      exact buffer_bound (by linarith)
    _ = _ := by ring
theorem exists_sum {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ s, IsSum s ∧ f ≤ s := by
  obtain ⟨_, ha, _, hc, h⟩ := exists_buffer hz hg
  exact ⟨_, (buffer_sum ha).smul hc, h⟩
theorem norm_le (f : PL) (hz : f 0 = 0) :
    ∃ C ≥ 0, ∀ P, ‖f P‖ ≤ C * ‖P‖ := by
  obtain ⟨C, h⟩ := f.exists_lipschitz
  exact ⟨C, C.coe_nonneg, fun P => by simpa [hz] using h.dist_le_mul P 0⟩
theorem linear_growth (f : PL) (hz : f 0 = 0) :
    ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖) := by
  obtain ⟨C, hc, h⟩ := norm_le f hz
  exact ⟨C, fun P => (h P).trans (by gcongr; linarith)⟩
end BoseMeasure
theorem integrable_bose_of_le {f : Plane → ℝ} (hm : Measurable f)
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖)) (t : ℝ) :
    Integrable f (bose t) := by
  obtain ⟨_, hs, h⟩ := exists_sum (f := fun P => ‖f P‖)
    (hz.mono fun _ h => norm_eq_zero.mpr h) hg
  exact (hs.integrable t).mono' hm.aestronglyMeasurable (Eventually.of_forall h)
theorem PL.integrable_bose (h : PL) (h0 : ∀ᶠ P in 𝓝 0, h P = 0) (t : ℝ) :
    Integrable h (bose t) :=
  integrable_bose_of_le h.continuous.measurable h0 (linear_growth h h0.self_of_nhds) t
theorem integrable_hinges {s : List Pair} (hs : ∀ p ∈ s, p.b < 0) (t : ℝ) :
    Integrable (hinges s) (bose t) :=
  (IsSum.of_list hs).integrable t
end
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Sandwich ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace BoseMeasure
private structure Market where
  t : ℝ
  pos : 0 < t
  f : PL
  hz : ∀ᶠ P in 𝓝 0, f P = 0
  r : ℝ
  test (p q : PL) : IsSum p → IsSum q →
    (f + p ≤ q → r + (∫ P, p P ∂(bose t)) ≤ ∫ P, q P ∂(bose t)) ∧
    (q ≤ f + p → (∫ P, q P ∂(bose t)) ≤ r + ∫ P, p P ∂(bose t))
namespace Market
variable (M : Market)
private def Trade (a : ℝ) (h : PL) (y : ℝ) : Prop :=
  ∃ p q, IsSum p ∧ IsSum q ∧ h = a • M.f + p - q ∧
    y = a * M.r + (∫ P, p P ∂(bose M.t)) - ∫ P, q P ∂(bose M.t)
private theorem of_sum {p} (hp : IsSum p) : M.Trade 0 p (∫ P, p P ∂(bose M.t)) :=
  ⟨_, _, hp, .zero, by simp⟩
private theorem zero : M.Trade 0 0 0 := by simpa using M.of_sum IsSum.zero
private theorem target : M.Trade 1 M.f M.r := ⟨_, _, .zero, .zero, by simp⟩
namespace Trade
variable {M} {a b y z : ℝ} {h k : PL}
private theorem vanishes (t : M.Trade a h y) : ∀ᶠ P in 𝓝 0, h P = 0 := by
  obtain ⟨p, q, hp, hq, rfl, -⟩ := t
  filter_upwards [M.hz, hp.eventually_eq_zero, hq.eventually_eq_zero] with P hf hp hq
  simp [hf, hp, hq]
private theorem neg (t : M.Trade a h y) : M.Trade (-a) (-h) (-y) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  exact ⟨_, _, hq, hp, by rw [neg_smul]; abel, by ring⟩
private theorem add (t : M.Trade a h y) (u : M.Trade b k z) : M.Trade (a + b) (h + k) (y + z) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  obtain ⟨p', q', hp', hq', rfl, rfl⟩ := u
  refine ⟨_, _, hp.add hp', hq.add hq', by rw [add_smul]; abel, ?_⟩
  simp only [PL.add_apply, integral_add (hp.integrable _) (hp'.integrable _),
    integral_add (hq.integrable _) (hq'.integrable _)]
  ring
private theorem smul (t : M.Trade a h y) (hb : 0 ≤ b) : M.Trade (b * a) (b • h) (b * y) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  refine ⟨_, _, hp.smul hb, hq.smul hb, by rw [smul_sub, smul_add, smul_smul], ?_⟩
  simp only [PL.smul_apply, integral_const_mul]
  ring
private theorem nonneg_unit (t : M.Trade 1 h y) (nh : 0 ≤ h) : 0 ≤ y := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  rw [one_smul] at nh
  rw [one_mul]
  exact sub_nonneg.mpr ((M.test p q hp hq).2 (sub_nonneg.mp nh))
private theorem nonpos_unit (t : M.Trade 1 h y) (nh : h ≤ 0) : y ≤ 0 := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  rw [one_smul] at nh
  rw [one_mul]
  exact sub_nonpos.mpr ((M.test p q hp hq).1 (sub_nonpos.mp nh))
private theorem nonneg (t : M.Trade a h y) (nh : 0 ≤ h) : 0 ≤ y := by
  rcases lt_trichotomy 0 a with ha | rfl | ha
  · have s := inv_pos.mpr ha
    have u := t.smul s.le
    rw [inv_mul_cancel₀ ha.ne'] at u
    exact nonneg_of_mul_nonneg_right (u.nonneg_unit (smul_nonneg s.le nh)) s
  · obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
    rw [zero_smul, zero_add] at nh
    rw [zero_mul, zero_add]
    exact sub_nonneg.mpr (integral_mono (hq.integrable _) (hp.integrable _) (sub_nonneg.mp nh))
  · have s := inv_pos.mpr (neg_pos.mpr ha)
    have u := (t.smul s.le).neg
    rw [← mul_neg, inv_mul_cancel₀ (neg_pos.mpr ha).ne'] at u
    exact nonneg_of_mul_nonneg_right
      (neg_nonpos.mp (u.nonpos_unit (neg_nonpos.mpr (smul_nonneg s.le nh)))) s
end Trade
private theorem minorant {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] (C : PointedCone ℝ (E × ℝ))
    (all : ∀ x, ∃ y, (x, y) ∈ C)
    (pos : ∀ y, (0, y) ∈ C → 0 ≤ y)
    (neg : ∀ x, x ≤ 0 → (x, 0) ∈ C) :
    ∃ L : E →ₚ[ℝ] ℝ, ∀ x y, (x, y) ∈ C → L x ≤ y := by
  let p := (LinearMap.snd ℝ E ℝ).toPMap (LinearMap.ker (LinearMap.fst ℝ E ℝ))
  obtain ⟨g, hg, hgC⟩ := riesz_extension C p
    (by rintro ⟨⟨x, y⟩, (hx : x = 0)⟩; subst x; exact pos y)
    (by
      rintro ⟨x, y⟩
      obtain ⟨z, hz⟩ := all x
      refine ⟨⟨(0, z - y), rfl⟩, ?_⟩
      change (0 + x, z - y + y) ∈ C
      simpa)
  let f := -(g.comp (LinearMap.inl ℝ E ℝ))
  have h x y (hc : (x, y) ∈ C) : f x ≤ y := by
    have hv : g (0, y) = y := hg ⟨_, rfl⟩
    change -g (x, 0) ≤ y
    rw [← hv, neg_le_iff_add_nonneg, ← map_add]
    apply hgC
    simpa using hc
  refine ⟨PositiveLinearMap.mk₀ f ?_, h⟩
  intro x hx
  simpa using h _ _ (neg _ (neg_nonpos.mpr hx))
open CompactlySupported
private abbrev X := ↥(({0} : Set Plane)ᶜ)
local instance : LocallyCompactSpace X := isClosed_singleton.isOpen_compl.locallyCompactSpace
private theorem majorize (g : (C_c(X, ℝ))) : ∃ p : PL, IsSum p ∧ ∀ x : X, g x ≤ p x := by
  let f := Function.extend Subtype.val g 0
  have hz : f =ᶠ[𝓝 0] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro h
    obtain ⟨x, _, hx⟩ := g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val h
    exact x.prop hx
  have hc : Continuous f :=
    g.hasCompactSupport.continuous_extend_zero isClosed_singleton.isOpen_compl g.continuous
  have hs : HasCompactSupport f := g.hasCompactSupport.extend_zero continuous_subtype_val
  obtain ⟨c, hu⟩ := (hs.isCompact_range hc).bddAbove
  obtain ⟨p, hp, h⟩ := exists_sum hz ⟨|c|, fun x =>
    (hu (mem_range_self x)).trans ((le_abs_self c).trans
      (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))))⟩
  exact ⟨p, hp, fun x => (Subtype.val_injective.extend_apply g 0 x).symm.trans_le (h x)⟩
private def limits : PointedCone ℝ ((C_c(X, ℝ)) × ℝ) where
  carrier := {b | ∃ a h, M.Trade a h b.2 ∧ ∀ x : X, b.1 x ≤ h x}
  zero_mem' := ⟨_, _, M.zero, fun _ => le_rfl⟩
  add_mem' := by
    rintro _ _ ⟨_, _, t, ht⟩ ⟨_, _, u, hu⟩
    exact ⟨_, _, t.add u, fun x => add_le_add (ht x) (hu x)⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ _ ⟨_, _, t, ht⟩
    exact ⟨_, _, t.smul hc, fun x => mul_le_mul_of_nonneg_left (ht x) hc⟩
private def Fits (μ : Measure X) : Prop :=
  ∀ ⦃a h y⦄, M.Trade a h y → ∀ g : (C_c(X, ℝ)), (∀ x : X, g x ≤ h x) → ∫ x, g x ∂μ ≤ y
private theorem represent : ∃ μ : Measure X, IsFiniteMeasureOnCompacts μ ∧ M.Fits μ := by
  obtain ⟨L, hL⟩ := minorant M.limits
    (by
      intro g
      obtain ⟨p, hp, h⟩ := majorize g
      exact ⟨_, _, _, M.of_sum hp, h⟩)
    (by
      rintro _ ⟨_, h, t, ht⟩
      apply t.nonneg
      intro P
      by_cases hp : P = 0
      · subst P
        exact t.vanishes.self_of_nhds.ge
      · exact ht ⟨P, hp⟩)
    (fun _ hg => ⟨_, _, M.zero, hg⟩)
  exact ⟨RealRMK.rieszMeasure L, inferInstance, fun _ _ _ t g hg =>
    (RealRMK.integral_rieszMeasure L g).trans_le (hL _ _ ⟨_, _, t, hg⟩)⟩
variable {M} {a y : ℝ} {h : PL} {μ : Measure X}
private theorem cutoff_compact {C b : ℝ}
    (hz : ∀ᶠ P in 𝓝 0, h P = 0)
    (hc : 0 ≤ C) (hb : 0 < b) (hg : ∀ P, ‖h P‖ ≤ C * ‖P‖) :
    HasCompactSupport (fun x : X => (h x - C * 2 * buffer b x)⁺) := by
  let f P := (h P - C * 2 * buffer b P)⁺
  have hf : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 (4 * b))
    intro P hP
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hP
    apply posPart_eq_zero.mpr
    rw [sub_nonpos, mul_assoc]
    exact (le_trans (le_abs_self _) (hg P)).trans
      (mul_le_mul_of_nonneg_left (buffer_bound hP.le) hc)
  have hz' : (0 : Plane) ∉ tsupport f := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hz, (buffer_sum hb).eventually_eq_zero] with P h0 hb
    simp [f, h0, hb]
  have : IsCompact ((Subtype.val : X → Plane) ⁻¹' tsupport f) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hf
    rw [Subtype.range_val]
    rintro P h (rfl : P = 0)
    exact hz' h
  exact .of_support_subset_isCompact this (fun _ h => subset_tsupport f h)
private theorem cutoff_bounds (hμ : M.Fits μ) (t : M.Trade a h y) (nh : 0 ≤ h)
    {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b) {g : (C_c(X, ℝ))} (hg : ∀ x, g x = (h x - c * buffer b x)⁺) :
    ∫ x, g x ∂μ ∈ Icc (y - c * (4 * potential M.t b)) y := by
  constructor
  · have tb := (M.of_sum (buffer_sum hb)).smul hc
    rw [integral_buffer M.pos hb] at tb
    have bound := hμ (tb.add t.neg) (-g) (by
      intro x
      rw [CompactlySupportedContinuousMap.neg_apply, hg, PL.add_apply, PL.neg_apply,
        PL.smul_apply, ← sub_eq_add_neg, ← neg_sub (h x)]
      exact neg_le_neg (le_posPart _))
    simp only [CompactlySupportedContinuousMap.neg_apply, integral_neg] at bound
    linarith
  · apply hμ t
    intro x
    rw [hg]
    exact sup_le (sub_le_self _ (mul_nonneg hc ((buffer_sum hb).nonneg _))) (nh _)
variable [IsFiniteMeasureOnCompacts μ]
private theorem recover (hμ : M.Fits μ) (t : M.Trade a h y) (nh : 0 ≤ h) :
    Integrable (fun x : X => h x) μ ∧ ∫ x : X, h x ∂μ = y := by
  obtain ⟨C, hc, hg⟩ := norm_le h t.vanishes.self_of_nhds
  let b (n : ℕ) := (n : ℝ) + 1
  have hb n : 0 < b n := by unfold b; positivity
  have hb' : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let g (n : ℕ) : (C_c(X, ℝ)) :=
    ⟨⟨_, by fun_prop⟩, cutoff_compact t.vanishes hc (hb n) hg⟩
  have e n x : g n x = (h x - C * 2 * buffer (b n) x)⁺ := rfl
  have hl : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 y) := by
    have low : Tendsto (fun n => y - C * 2 * (4 * potential M.t (b n))) atTop (𝓝 y) := by
      simpa using (((tendsto_potential M.pos).comp hb').const_mul 4 |>.const_mul (C * 2)).const_sub y
    have h n := cutoff_bounds hμ t nh (by positivity) (hb n) (e n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun n => (h n).1) (fun n => (h n).2)
  have enh : 0 ≤ᵐ[μ] fun x : X => h x := .of_forall fun x => nh x
  have eq : ∫⁻ x : X, ENNReal.ofReal (h x) ∂μ = ENNReal.ofReal y := by
    apply tendsto_nhds_unique (f := fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) (l := atTop)
    · apply lintegral_tendsto_of_tendsto_of_monotone (by fun_prop)
      · refine Eventually.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal ?_
        simp only [e, posPart_def]
        gcongr
        apply buffer_antitone
        dsimp [b]
        gcongr
      · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
        filter_upwards [hb'.eventually (eventually_ge_atTop ‖(x : Plane)‖)] with n hn
        simp [e, buffer_zero hn, posPart_eq_self.mpr (nh x)]
    · apply (ENNReal.tendsto_ofReal hl).congr
      intro n
      exact ofReal_integral_eq_lintegral_ofReal (g n).integrable
        (Eventually.of_forall fun _ => posPart_nonneg _)
  refine ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal enh).mpr (eq ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae enh (by fun_prop), eq,
    ENNReal.toReal_ofReal (t.nonneg nh)]
private theorem recover_map (hμ : M.Fits μ) (t : M.Trade a h y) (nh : 0 ≤ h) :
    Integrable h (μ.map Subtype.val) ∧ ∫ P, h P ∂(μ.map Subtype.val) = y := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  exact recover hμ t nh
private theorem identify (hμ : M.Fits μ) : μ.map Subtype.val = bose M.t := by
  apply unique M.pos
  · rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    rw [show Subtype.val ⁻¹' {0} = (∅ : Set X) from Set.eq_empty_iff_forall_notMem.mpr
          (fun x => (show (x : Plane) ≠ 0 from x.prop)), measure_empty]
  · intro v a ha
    have hh := IsSum.hinge (p := ⟨v, -a⟩) (neg_neg_of_pos ha)
    simp only [sub_eq_add_neg]
    exact recover_map hμ (M.of_sum hh) hh.nonneg
private theorem result (M : Market) : M.r = ∫ P, M.f P ∂(bose M.t) := by
  obtain ⟨μ, _, hμ⟩ := M.represent
  obtain ⟨p, hp, h⟩ := exists_sum (f := fun P => ‖M.f P‖)
    (M.hz.mono fun _ h => norm_eq_zero.mpr h) (linear_growth M.f M.hz.self_of_nhds)
  have nh : 0 ≤ M.f + p :=
    neg_le_iff_add_nonneg'.mp fun P => (neg_le_abs _).trans (h P)
  have eq := (recover_map hμ (M.target.add (M.of_sum hp)) nh).2
  simp only [identify hμ, PL.add_apply, integral_add (M.f.integrable_bose M.hz _) (hp.integrable _)]
    at eq
  exact add_right_cancel eq.symm
end Market
end BoseMeasure
theorem eq_integral_bose {t : ℝ} (ht : 0 < t)
    (f : PL) (hz : ∀ᶠ P in 𝓝 0, f P = 0) (r : ℝ)
    (h : ∀ s s' : List Pair, (∀ p ∈ s, p.b < 0) → (∀ p ∈ s', p.b < 0) →
      (f + hinges s ≤ hinges s' →
        r + (∫ P, hinges s P ∂(bose t)) ≤ ∫ P, hinges s' P ∂(bose t)) ∧
      (hinges s' ≤ f + hinges s →
        (∫ P, hinges s' P ∂(bose t)) ≤ r + ∫ P, hinges s P ∂(bose t))) :
    r = ∫ P, f P ∂(bose t) := by
  refine BoseMeasure.Market.result ⟨t, ht, f, hz, r, ?_⟩
  intro p q hp hq
  obtain ⟨s, hs, rfl⟩ := hp.exists_list
  obtain ⟨s', hs', rfl⟩ := hq.exists_list
  exact h s s' hs hs'
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Cvx ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL
variable {ι : Type*} {f g : PL} {a : ℝ}
lemma cvx_zero : Cvx 0 := Pair.pl_zero ▸ (0 : Pair).cvx
lemma cvx_const (a) : (const a).Cvx := by
  convert (Pair.mk 0 a).cvx
  apply PL.ext; intro _; simp
lemma Cvx.sup (hf : f.Cvx) (hg : g.Cvx) : (f ⊔ g).Cvx := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf
  obtain ⟨t, ht, rfl⟩ := hg
  exact ⟨s ∪ t, hs.mono Finset.subset_union_left, (Finset.sup'_union hs ht _).symm⟩
lemma cvx_sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (hf : ∀ i ∈ s, (f i).Cvx) : (s.sup' hs f).Cvx :=
  Finset.sup'_induction hs _ (fun _ h _ k => h.sup k) hf
lemma cvx_sup'_pl {s : Finset Pair} (hs : s.Nonempty) :
    (s.sup' hs Pair.pl).Cvx := ⟨_, _, rfl⟩
lemma Cvx.induction {motive : ∀ f : PL, f.Cvx → Prop} (hf : f.Cvx)
    (pair : ∀ p : Pair, motive p.pl p.cvx)
    (sup : ∀ f g hf hg, motive f hf → motive g hg → motive (f ⊔ g) (hf.sup hg)) :
    motive f hf := by
  obtain ⟨s, hs, rfl⟩ := hf
  have : ∃ h, motive (s.sup' hs Pair.pl) h := by
    apply Finset.sup'_induction hs _ (p := fun f => ∃ h, motive f h)
    · rintro f ⟨hf, hf'⟩ g ⟨hg, hg'⟩
      exact ⟨_, sup f g hf hg hf' hg'⟩
    · exact fun i _ => ⟨_, pair i⟩
  exact this.choose_spec
lemma Cvx.add (hf : f.Cvx) (hg : g.Cvx) : (f + g).Cvx := by
  induction hf using Cvx.induction with
  | pair p =>
    induction hg using Cvx.induction with
    | pair q => rw [← Pair.pl_add]; exact Pair.cvx _
    | sup _ _ _ _ h k => rw [add_sup]; exact h.sup k
  | sup _ _ _ _ h k => rw [sup_add]; exact h.sup k
lemma cvx_sum {s : Finset ι} {f : ι → PL} (hf : ∀ i ∈ s, (f i).Cvx) :
    (∑ i ∈ s, f i).Cvx :=
  Finset.sum_induction _ _ (fun _ _ => Cvx.add) cvx_zero hf
lemma Cvx.sub_pair (hf : f.Cvx) (p : Pair) : (f - p.pl).Cvx := by
  rw [sub_eq_add_neg, ← Pair.pl_neg]
  exact hf.add (Pair.cvx _)
lemma Cvx.sub_const (hf : f.Cvx) (a) : (f - const a).Cvx := by
  rw [sub_eq_add_neg]
  exact hf.add (cvx_const (-a))
lemma Cvx.smul (hf : f.Cvx) (ha : 0 ≤ a) : (a • f).Cvx := by
  induction hf using Cvx.induction with
  | pair p => rw [← Pair.pl_smul]; exact Pair.cvx _
  | sup _ _ _ _ h k =>
    convert h.sup k
    apply PL.ext; intro _; exact mul_max_of_nonneg _ _ ha
lemma Cvx.preScale (hf : f.Cvx) (a) : (f.preScale a).Cvx := by
  induction hf using Cvx.induction with
  | pair p =>
    convert (Pair.mk (a • p.site) p.b).cvx
    apply PL.ext; intro _
    simp [Pair.apply_def, real_inner_smul_left, real_inner_smul_right]
  | sup _ _ _ _ h k => exact h.sup k
lemma Cvx.rescale (hf : f.Cvx) (ha : 0 ≤ a) : (f.rescale a).Cvx :=
  (hf.preScale a).smul (inv_nonneg.mpr ha)
lemma Cvx.exists_pair_le (hf : f.Cvx) (P : Plane) :
    ∃ p : Pair, p.pl ≤ f ∧ p P = f P := by
  obtain ⟨s, hs, rfl⟩ := hf
  rw [sup'_apply]
  obtain ⟨p,hp,e⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
  exact ⟨p, Finset.le_sup' _ hp, e.symm⟩
lemma Cvx.le_iff (hf : f.Cvx) : f ≤ g ↔ ∀ p : Pair, p.pl ≤ f → p.pl ≤ g := by
  refine ⟨fun h _ k => k.trans h, fun h P => ?_⟩
  obtain ⟨p,hp,e⟩ := hf.exists_pair_le P
  exact e ▸ (h _ hp P : p P ≤ g P)
lemma Cvx.convexOn (hf : f.Cvx) : ConvexOn ℝ Set.univ f := by
  induction hf using Cvx.induction with
  | pair p =>
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ e
    simp only [Pair.pl_apply, Pair.apply_def, inner_add_right, real_inner_smul_right, smul_eq_mul]
    apply le_of_eq
    linear_combination -p.b * e
  | sup _ _ _ _ h k => exact h.sup k
lemma exists_cvx_add (f : PL) : ∃ g : PL, g.Cvx ∧ (f + g).Cvx := by
  have join {f g u v : PL} (hu : u.Cvx) (hv : v.Cvx) (hf : (f + u).Cvx) (hg : (g + v).Cvx) :
      ((f ⊔ g) + (u + v)).Cvx := by
    rw [sup_add, ← add_assoc f, add_comm u v, ← add_assoc g]
    exact (hf.add hv).sup (hg.add hu)
  induction f using PL.induction with
  | pair p => exact ⟨0, cvx_zero, by simpa using p.cvx⟩
  | sup _ _ h k =>
    obtain ⟨u,hu,hf⟩ := h
    obtain ⟨v,hv,hg⟩ := k
    exact ⟨u + v, hu.add hv, join hu hv hf hg⟩
  | inf f g h k =>
    obtain ⟨u,hu,hf⟩ := h
    obtain ⟨v,hv,hg⟩ := k
    refine ⟨(f ⊔ g) + (u + v), join hu hv hf hg, ?_⟩
    rw [← add_assoc, inf_add_sup, add_add_add_comm]
    exact hf.add hg
lemma exists_cvx_sub (f : PL) : ∃ g h : PL, g.Cvx ∧ h.Cvx ∧ f = g - h := by
  obtain ⟨g,hg,hf⟩ := f.exists_cvx_add
  exact ⟨_, _, hf, hg, (add_sub_cancel_right ..).symm⟩
lemma exists_inf'_cvx (f : PL) :
    ∃ (s : Finset PL) (hs : s.Nonempty), (∀ g ∈ s, Cvx g) ∧ f = s.inf' hs id := by
  classical
  obtain ⟨g,h,hg,hh,rfl⟩ := f.exists_cvx_sub
  obtain ⟨s,hs,rfl⟩ := hh
  refine ⟨s.image (fun p => g - p.pl), hs.image _, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact hg.sub_pair p
  · rw [Finset.inf'_image, Function.id_comp]
    apply le_antisymm
    · refine Finset.le_inf' _ _ (fun p hp => sub_le_sub_left ?_ _)
      exact Finset.le_sup' _ hp
    · rw [le_sub_comm, Finset.sup'_le_iff]
      intro p hp
      rw [le_sub_comm]
      exact Finset.inf'_le (fun p => g - p.pl) hp
lemma inf_induction {motive : PL → Prop} (f : PL)
    (base : ∀ f : PL, f.Cvx → motive f)
    (inf : ∀ f g, motive f → motive g → motive (f ⊓ g)) : motive f := by
  obtain ⟨s, hs, h, rfl⟩ := f.exists_inf'_cvx
  exact Finset.inf'_induction _ _ (fun _ h _ k => inf _ _ h k) (fun _ hi => base _ (h _ hi))
lemma homog_zero : Homog 0 := fun _ _ _ => by simp
namespace Homog
lemma apply_zero (hf : f.Homog) : f 0 = 0 := by simpa using hf 0 le_rfl 0
lemma add (hf : f.Homog) (hg : g.Homog) : (f + g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_add]
lemma neg (hf : f.Homog) : (-f).Homog := by
  intro c hc P; simp [hf c hc]
lemma sub (hf : f.Homog) (hg : g.Homog) : (f - g).Homog := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg
lemma smul (hf : f.Homog) (a : ℝ) : (a • f).Homog := by
  intro c hc P; simp only [smul_apply, hf c hc]; ring
lemma sup (hf : f.Homog) (hg : g.Homog) : (f ⊔ g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_max_of_nonneg _ _ hc]
lemma inf (hf : f.Homog) (hg : g.Homog) : (f ⊓ g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_min_of_nonneg _ _ hc]
lemma rescale_eq (hf : f.Homog) (ha : 0 < a) : f.rescale a = f := by
  apply PL.ext; intro _
  simp only [rescale_apply, hf _ ha.le]
  field_simp
end Homog
lemma homog_sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (hf : ∀ i ∈ s, (f i).Homog) : (s.sup' hs f).Homog :=
  Finset.sup'_induction hs _ (fun _ h _ k => h.sup k) hf
lemma homog_inf' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (hf : ∀ i ∈ s, (f i).Homog) : (s.inf' hs f).Homog :=
  Finset.inf'_induction hs _ (fun _ h _ k => h.inf k) hf
lemma homog_sum {s : Finset ι} {f : ι → PL} (hf : ∀ i ∈ s, (f i).Homog) :
    (∑ i ∈ s, f i).Homog :=
  Finset.sum_induction _ _ (fun _ _ => Homog.add) homog_zero hf
open Filter Topology
public def IsRec (f g : PL) : Prop :=
  ∀ P, Tendsto (fun t => f.rescale t P) atTop (𝓝 (g P))
lemma Homog.isRec (hf : f.Homog) : IsRec f f := by
  intro P
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [hf.rescale_eq ht]
lemma isRec_pair (p : Pair) : IsRec p.pl (Pair.mk p.site 0).pl := by
  intro P
  simp only [rescale_apply, Pair.pl_apply, Pair.apply_def,
    real_inner_smul_right]
  refine (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (a := p.b) tendsto_id)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [id_eq]
  field_simp
lemma IsRec.sup {h k : PL} (hf : IsRec f g) (hh : IsRec h k) :
    IsRec (f ⊔ h) (g ⊔ k) := by
  intro P
  refine ((hf P).max (hh P)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [rescale_apply, sup_apply, max_div_div_right ht]
lemma IsRec.inf {h k : PL} (hf : IsRec f g) (hh : IsRec h k) :
    IsRec (f ⊓ h) (g ⊓ k) := by
  intro P
  refine ((hf P).min (hh P)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [rescale_apply, inf_apply, min_div_div_right ht]
lemma exists_isRec (f : PL) : ∃ g, IsRec f g := by
  induction f using PL.induction with
  | pair p => exact ⟨_, isRec_pair p⟩
  | sup _ _ h k => exact ⟨_, h.choose_spec.sup k.choose_spec⟩
  | inf _ _ h k => exact ⟨_, h.choose_spec.inf k.choose_spec⟩
public def recession (f : PL) : PL := f.exists_isRec.choose
lemma isRec_recession (f : PL) : IsRec f f.recession := f.exists_isRec.choose_spec
lemma IsRec.recession_eq (h : IsRec f g) : f.recession = g :=
  PL.ext fun P => tendsto_nhds_unique (f.isRec_recession P) (h P)
lemma Homog.recession_eq (hf : f.Homog) : f.recession = f := hf.isRec.recession_eq
lemma recession_pair (p : Pair) : p.pl.recession = (Pair.mk p.site 0).pl :=
  (isRec_pair p).recession_eq
lemma recession_sup (f g : PL) : (f ⊔ g).recession = f.recession ⊔ g.recession :=
  (f.isRec_recession.sup g.isRec_recession).recession_eq
lemma recession_inf (f g : PL) : (f ⊓ g).recession = f.recession ⊓ g.recession :=
  (f.isRec_recession.inf g.isRec_recession).recession_eq
lemma recession_add (f g : PL) : (f + g).recession = f.recession + g.recession := by
  apply IsRec.recession_eq
  intro P
  simpa only [rescale_apply, add_apply, add_div] using
    (f.isRec_recession P).add (g.isRec_recession P)
public def recessionLat : LatticeHom PL PL where
  toFun := recession
  map_sup' := recession_sup
  map_inf' := recession_inf
lemma recession_sup' {s : Finset ι} (hs : s.Nonempty) (f : ι → PL) :
    (s.sup' hs f).recession = s.sup' hs (fun i => (f i).recession) :=
  map_finset_sup' recessionLat hs f
lemma recession_inf' {s : Finset ι} (hs : s.Nonempty) (f : ι → PL) :
    (s.inf' hs f).recession = s.inf' hs (fun i => (f i).recession) :=
  map_finset_inf' recessionLat hs f
lemma homog_recession (f : PL) : f.recession.Homog := by
  induction f using PL.induction with
  | pair p => rw [recession_pair]; exact Pair.homog _ rfl
  | sup _ _ h k => rw [recession_sup]; exact h.sup k
  | inf _ _ h k => rw [recession_inf]; exact h.inf k
lemma Cvx.recession (hf : f.Cvx) : f.recession.Cvx := by
  induction hf using Cvx.induction with
  | pair p => rw [recession_pair]; exact Pair.cvx _
  | sup _ _ _ _ h k => rw [recession_sup]; exact h.sup k
lemma Homog.exists_cvx_add (hf : f.Homog) :
    ∃ g : PL, g.Cvx ∧ g.Homog ∧ (f + g).Cvx := by
  obtain ⟨g,hg,hfg⟩ := f.exists_cvx_add
  refine ⟨_, hg.recession, g.homog_recession, ?_⟩
  simpa only [recession_add, hf.recession_eq] using hfg.recession
lemma Cvx.exists_lin (hf : f.Cvx) (hf' : f.Homog) :
    ∃ (s : Finset Plane) (hs : s.Nonempty), f = s.sup' hs (fun x => (Pair.mk x 0).pl) := by
  classical
  obtain ⟨s,hs,rfl⟩ := hf
  refine ⟨s.image Pair.site, hs.image _, ?_⟩
  rw [← hf'.recession_eq, recession_sup', Finset.sup'_image]
  simp only [recession_pair, Function.comp_def]
lemma Homog.exists_inf'_cvx (hf : f.Homog) :
    ∃ (s : Finset PL) (hs : s.Nonempty), (∀ g ∈ s, Cvx g ∧ Homog g) ∧ f = s.inf' hs id := by
  classical
  obtain ⟨s,hs,h,rfl⟩ := f.exists_inf'_cvx
  refine ⟨s.image recession, hs.image _, ?_, ?_⟩
  · intro _ hg
    obtain ⟨g,hg',rfl⟩ := Finset.mem_image.mp hg
    exact ⟨(h _ hg').recession, g.homog_recession⟩
  · rw [← hf.recession_eq, recession_inf', Finset.inf'_image]
    rfl
end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.FinSup ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {α ι : Type*}
public def finSup [SemilatticeSup α] [Finite ι] [Nonempty ι] (f : ι → α) : α :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup' Finset.univ_nonempty f
lemma finSup_eq_sup' [SemilatticeSup α] [Fintype ι] [Nonempty ι] (f : ι → α) :
    finSup f = Finset.univ.sup' Finset.univ_nonempty f := by
  exact congrArg (fun (inst : Fintype ι) => Finset.univ.sup' Finset.univ_nonempty f)
    (Subsingleton.elim (Fintype.ofFinite ι) ‹Fintype ι›)
section Semilattice
variable [SemilatticeSup α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}
@[simp]
lemma finSup_le_iff : finSup f ≤ a ↔ ∀ i, f i ≤ a := by
  let := Fintype.ofFinite ι
  simp [finSup_eq_sup']
lemma finSup_le (h : ∀ i, f i ≤ a) : finSup f ≤ a := finSup_le_iff.mpr h
lemma le_finSup (f : ι → α) (i : ι) : f i ≤ finSup f :=
  finSup_le_iff.mp le_rfl i
lemma le_finSup_of_le (i : ι) (h : a ≤ f i) : a ≤ finSup f :=
  h.trans (le_finSup f i)
lemma finSup_mono {g : ι → α} (h : ∀ i, f i ≤ g i) : finSup f ≤ finSup g :=
  finSup_le fun i => le_finSup_of_le i (h i)
@[simp]
lemma finSup_const (a : α) : (finSup fun _ : ι => a) = a :=
  le_antisymm (finSup_le fun _ => le_rfl) (le_finSup (fun _ => a) (Classical.arbitrary ι))
lemma finSup_induction {P : α → Prop}
    (hs : ∀ a b, P a → P b → P (a ⊔ b)) (hf : ∀ i, P (f i)) : P (finSup f) := by
  let := Fintype.ofFinite ι
  rw [finSup_eq_sup']
  exact Finset.sup'_induction _ f (fun a ha b hb => hs a b ha hb) (fun i _ => hf i)
lemma apply_finSup {β : Type*} [SemilatticeSup β]
    (g : α → β) (hg : ∀ a b, g (a ⊔ b) = g a ⊔ g b) :
    g (finSup f) = finSup (fun i => g (f i)) := by
  let := Fintype.ofFinite ι
  rw [finSup_eq_sup', finSup_eq_sup']
  exact Finset.apply_sup'_eq_sup'_comp _ _ hg
lemma finSup_equiv {κ : Type*} [Finite κ] [Nonempty κ]
    (e : ι ≃ κ) {g : κ → α} (h : ∀ i, f i = g (e i)) : finSup f = finSup g := by
  apply eq_of_forall_ge_iff
  intro a
  rw [finSup_le_iff, finSup_le_iff]
  simp_rw [h]
  exact ⟨fun H y => by simpa using H (e.symm y), fun H x => H (e x)⟩
end Semilattice
section LinearOrder
variable [LinearOrder α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}
lemma exists_eq_finSup (f : ι → α) : ∃ i, f i = finSup f :=
  finSup_induction (P := fun b => ∃ i, f i = b)
    (fun a b ha hb => (le_total a b).elim
      (fun h => (sup_of_le_right h).symm ▸ hb)
      (fun h => (sup_of_le_left h).symm ▸ ha))
    (fun i => ⟨i, rfl⟩)
lemma le_finSup_iff : a ≤ finSup f ↔ ∃ i, a ≤ f i := by
  constructor
  · obtain ⟨i, hi⟩ := exists_eq_finSup f
    exact fun h => ⟨i, hi.symm ▸ h⟩
  · rintro ⟨i, hi⟩
    exact le_finSup_of_le i hi
lemma lt_finSup_iff : a < finSup f ↔ ∃ i, a < f i := by
  rw [← not_le, finSup_le_iff]
  simp only [not_forall, not_le]
lemma finSup_lt_iff : finSup f < a ↔ ∀ i, f i < a := by
  rw [← not_le, le_finSup_iff]
  simp only [not_exists, not_le]
lemma monotone_finSup {β : Type*} [SemilatticeSup β] {g : α → β}
    (hg : Monotone g) : g (finSup f) = finSup (fun i => g (f i)) :=
  apply_finSup g hg.map_sup
end LinearOrder
public def finInf [SemilatticeInf α] [Finite ι] [Nonempty ι] (f : ι → α) : α :=
  letI := Fintype.ofFinite ι
  Finset.univ.inf' Finset.univ_nonempty f
lemma finInf_eq_inf' [SemilatticeInf α] [Fintype ι] [Nonempty ι] (f : ι → α) :
    finInf f = Finset.univ.inf' Finset.univ_nonempty f := by
  exact congrArg (fun (inst : Fintype ι) => Finset.univ.inf' Finset.univ_nonempty f)
    (Subsingleton.elim (Fintype.ofFinite ι) ‹Fintype ι›)
section SemilatticeInf
variable [SemilatticeInf α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}
@[simp]
lemma le_finInf_iff : a ≤ finInf f ↔ ∀ i, a ≤ f i := by
  let := Fintype.ofFinite ι
  simp [finInf_eq_inf']
lemma le_finInf (h : ∀ i, a ≤ f i) : a ≤ finInf f := le_finInf_iff.mpr h
lemma finInf_le (f : ι → α) (i : ι) : finInf f ≤ f i :=
  le_finInf_iff.mp le_rfl i
lemma finInf_le_of_le (i : ι) (h : f i ≤ a) : finInf f ≤ a :=
  (finInf_le f i).trans h
lemma finInf_mono {g : ι → α} (h : ∀ i, f i ≤ g i) : finInf f ≤ finInf g :=
  le_finInf fun i => finInf_le_of_le i (h i)
@[simp]
lemma finInf_const (a : α) : (finInf fun _ : ι => a) = a :=
  le_antisymm (finInf_le (fun _ => a) (Classical.arbitrary ι)) (le_finInf fun _ => le_rfl)
lemma finInf_induction {P : α → Prop}
    (hs : ∀ a b, P a → P b → P (a ⊓ b)) (hf : ∀ i, P (f i)) : P (finInf f) := by
  let := Fintype.ofFinite ι
  rw [finInf_eq_inf']
  exact Finset.inf'_induction _ f (fun a ha b hb => hs a b ha hb) (fun i _ => hf i)
lemma apply_finInf {β : Type*} [SemilatticeInf β]
    (g : α → β) (hg : ∀ a b, g (a ⊓ b) = g a ⊓ g b) :
    g (finInf f) = finInf (fun i => g (f i)) := by
  let := Fintype.ofFinite ι
  rw [finInf_eq_inf', finInf_eq_inf']
  exact Finset.apply_inf'_eq_inf'_comp _ _ hg
lemma finInf_equiv {κ : Type*} [Finite κ] [Nonempty κ]
    (e : ι ≃ κ) {g : κ → α} (h : ∀ i, f i = g (e i)) : finInf f = finInf g := by
  apply eq_of_forall_le_iff
  intro a
  rw [le_finInf_iff, le_finInf_iff]
  simp_rw [h]
  exact ⟨fun H y => by simpa using H (e.symm y), fun H x => H (e x)⟩
end SemilatticeInf
section LinearOrderInf
variable [LinearOrder α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}
lemma exists_eq_finInf (f : ι → α) : ∃ i, f i = finInf f :=
  finInf_induction (P := fun b => ∃ i, f i = b)
    (fun a b ha hb => (le_total a b).elim
      (fun h => (inf_of_le_left h).symm ▸ ha)
      (fun h => (inf_of_le_right h).symm ▸ hb))
    (fun i => ⟨i, rfl⟩)
lemma finInf_le_iff : finInf f ≤ a ↔ ∃ i, f i ≤ a := by
  constructor
  · obtain ⟨i, hi⟩ := exists_eq_finInf f
    exact fun h => ⟨i, hi.symm ▸ h⟩
  · rintro ⟨i, hi⟩
    exact finInf_le_of_le i hi
lemma finInf_lt_iff : finInf f < a ↔ ∃ i, f i < a := by
  rw [← not_le, le_finInf_iff]
  simp only [not_forall, not_le]
lemma lt_finInf_iff : a < finInf f ↔ ∀ i, a < f i := by
  rw [← not_le, finInf_le_iff]
  simp only [not_exists, not_le]
lemma monotone_finInf {β : Type*} [SemilatticeInf β] {g : α → β}
    (hg : Monotone g) : g (finInf f) = finInf (fun i => g (f i)) :=
  apply_finInf g hg.map_inf
end LinearOrderInf
open OAI.NumberTheory.Transcendence.Tensor
variable [Finite ι] [Nonempty ι]
@[simp] theorem PL.finSup_apply (f : ι → PL) (x : Plane) :
    finSup f x = finSup (fun i => f i x) :=
  apply_finSup (fun g : PL => g x) (fun _ _ => rfl)
@[simp] theorem PL.finInf_apply (f : ι → PL) (x : Plane) :
    finInf f x = finInf (fun i => f i x) :=
  apply_finInf (fun g : PL => g x) (fun _ _ => rfl)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure Mask where
  Y : Type
  I : Type
  J : Y → Type
  [fintypeY : Fintype Y]
  [finiteI : Finite I]
  [finiteJ : ∀ y, Finite (J y)]
  [nonemptyI : Nonempty I]
  row : Y → Pair
  head : I → Pair
  side : ∀ y, J y → Pair
  head_lt : ∀ i y, (head i).b < (row y).b
  side_lt : ∀ y j, (side y j).b < (row y).b
public noncomputable instance _inst_mask_fY (m : Mask) : Fintype m.Y := m.fintypeY
public noncomputable instance _inst_mask_fI (m : Mask) : Finite m.I := m.finiteI
public noncomputable instance _inst_mask_fJ (m : Mask) (y : m.Y) : Finite (m.J y) := m.finiteJ y
public noncomputable instance _inst_mask_neI (m : Mask) : Nonempty m.I := m.nonemptyI
namespace Mask
variable (M : Mask)
public def sideFacet (y : M.Y) : Option (M.J y) → Pair :=
  fun i => i.elim (M.row y) (M.side y)
@[simp] lemma sideFacet_none (y : M.Y) :
    M.sideFacet y none = M.row y := rfl
@[simp] lemma sideFacet_some (y : M.Y) (j : M.J y) :
    M.sideFacet y (some j) = M.side y j := rfl
public def headProfile : PL := finSup fun i => (M.head i).pl
public def sideProfile (y : M.Y) : PL := finSup fun j => (M.sideFacet y j).pl
public def clause : Option M.Y → PL :=
  fun i => i.elim M.headProfile M.sideProfile
@[simp] lemma clause_none : M.clause none = M.headProfile := rfl
@[simp] lemma clause_some (y : M.Y) :
    M.clause (some y) = M.sideProfile y := rfl
public def profile : PL := finInf M.clause
lemma profile_le_head : M.profile ≤ M.headProfile :=
  finInf_le M.clause none
lemma profile_le_side (y : M.Y) : M.profile ≤ M.sideProfile y :=
  finInf_le M.clause (some y)
lemma head_le (i : M.I) : (M.head i).pl ≤ M.headProfile :=
  le_finSup (fun i => (M.head i).pl) i
lemma side_le (y : M.Y) (j : M.J y) :
    (M.side y j).pl ≤ M.sideProfile y :=
  le_finSup (fun j => (M.sideFacet y j).pl) (some j)
lemma row_le (y : M.Y) : (M.row y).pl ≤ M.sideProfile y :=
  le_finSup (fun j => (M.sideFacet y j).pl) none
lemma headProfile_lt (y : M.Y) :
    M.headProfile 0 < (M.row y).b := by
  rw [headProfile, PL.finSup_apply, finSup_lt_iff]
  intro i
  simpa using M.head_lt i y
@[simp] lemma sideProfile_zero (y : M.Y) :
    M.sideProfile y 0 = (M.row y).b := by
  apply le_antisymm
  · rw [sideProfile, PL.finSup_apply]
    apply finSup_le
    rintro (_ | j)
    · simp
    · simpa using (M.side_lt y j).le
  · simpa using M.row_le y 0
@[simp] lemma profile_zero :
    M.profile 0 = M.headProfile 0 := by
  apply le_antisymm (M.profile_le_head 0)
  rw [profile, PL.finInf_apply]
  apply le_finInf
  rintro (_ | y)
  · exact le_rfl
  · simpa using (M.headProfile_lt y).le
public def dummyProfile : PL :=
  M.headProfile - M.profile + ∑ y, (M.sideProfile y - (M.row y).pl)
public abbrev Tap := M.I ⊕ (Σ y : M.Y, M.J y)
public def tapLoc : M.Tap → Pair :=
  Sum.elim M.head fun p => M.side p.1 p.2
public abbrev shift (c : ℝ) : Mask :=
  { M with
    row y := M.row y + ⟨0, c⟩
    head i := M.head i + ⟨0, c⟩
    side y j := M.side y j + ⟨0, c⟩
    head_lt i y := by simpa using M.head_lt i y
    side_lt y j := by simpa using M.side_lt y j }
public abbrev scale (r : ℝ) (hr : 0 < r) : Mask :=
  { M with
    row y := r • M.row y
    head i := r • M.head i
    side y j := r • M.side y j
    head_lt i y := by simpa using mul_lt_mul_of_pos_left (M.head_lt i y) hr
    side_lt y j := by simpa using mul_lt_mul_of_pos_left (M.side_lt y j) hr }
end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cap ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
variable (M : Mask) (a : Pair) (ha : M.profile 0 < a.b)
public def cap (ha : M.profile 0 < a.b) : Mask where
  Y := Option M.Y
  I := M.I
  J y := y.elim Empty M.J
  finiteJ
    | none => inferInstanceAs (Finite Empty)
    | some y => M.finiteJ y
  row y := y.elim a M.row
  head := M.head
  side
    | none => Empty.elim
    | some y => M.side y
  head_lt i
    | none => by
        have h : (M.head i).b ≤ M.profile 0 := by simpa using M.head_le i 0
        exact h.trans_lt ha
    | some y => M.head_lt i y
  side_lt
    | none => fun j => Empty.elim j
    | some y => M.side_lt y
theorem sideProfile_cap_none :
    (M.cap a ha).sideProfile none = a.pl := by
  refine le_antisymm ?_ ((M.cap a ha).row_le none)
  have : Finite ((M.cap a ha).J none) := inferInstanceAs (Finite Empty)
  apply finSup_le
  rintro (_ | j)
  · exact le_rfl
  · exact Empty.elim j
theorem profile_cap : (M.cap a ha).profile = M.profile ⊓ a.pl := by
  apply eq_of_forall_le_iff
  intro f
  simp only [profile, le_finInf_iff, Option.forall, clause_none, clause_some, le_inf_iff]
  change (f ≤ M.headProfile ∧ ∀ _y : Option M.Y, _) ↔ _
  rw [Option.forall, sideProfile_cap_none, @and_comm (f ≤ a.pl), ← and_assoc]
  rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.SimpleMask ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
open OAI.NumberTheory.Transcendence.Tensor
public structure SimpleMask where
  Y : Type
  [fintype : Fintype Y]
  head : Pair
  row : Y → Pair
  head_lt : ∀ y, head.b < (row y).b
public noncomputable instance _inst_sm_fin (m : SimpleMask) : Fintype m.Y := m.fintype
namespace SimpleMask
variable (F : SimpleMask)
public abbrev mask : Mask where
  Y := F.Y
  I := Unit
  J := fun _ => Empty
  row := F.row
  head := fun _ => F.head
  side := fun _ => Empty.elim
  head_lt := fun _ => F.head_lt
  side_lt := fun _ j => Empty.elim j
public abbrev profile := F.mask.profile
lemma headProfile : F.mask.headProfile = F.head.pl :=
  finSup_const (ι := F.mask.I) F.head.pl
lemma sideProfile (y : F.Y) : F.mask.sideProfile y = (F.row y).pl :=
  le_antisymm
    (finSup_le (by
      rintro (_ | j)
      · exact le_rfl
      · exact Empty.elim j))
    (F.mask.row_le _)
lemma profile_zero : F.profile 0 = F.head.b := by
  rw [profile, Mask.profile_zero, headProfile, Pair.pl_apply, Pair.apply_zero]
lemma le_profile (P : Plane) (r : ℝ) :
    r ≤ F.profile P ↔ r ≤ F.head P ∧ ∀ y, r ≤ F.row y P := by
  rw [profile, Mask.profile, PL.finInf_apply, le_finInf_iff, Option.forall]
  change (r ≤ F.mask.headProfile P ∧ ∀ y, r ≤ F.mask.sideProfile y P) ↔ _
  simp [headProfile, sideProfile]
private lemma facets (f : PL) (hf : f.Cvx) :
    ∃ s : Finset Pair, (∀ a : s, ∀ P, a.val P ≤ f P) ∧ (∀ P, ∃ a : s, a.val P = f P) := by
  obtain ⟨s, hs, rfl⟩ := hf
  refine ⟨s, fun a => Finset.le_sup' Pair.pl a.prop, fun P => ?_⟩
  obtain ⟨a, ha, e⟩ := s.exists_mem_eq_sup' hs (fun a => a P)
  exact ⟨⟨a, ha⟩, by rw [PL.sup'_apply]; exact e.symm⟩
lemma cover (f : PL) (hf : f 0 < 0) :
    ∃ (ι : Type) (_ : Finite ι) (F : ι → SimpleMask),
      (∀ i, (F i).profile ≤ f) ∧
        ∀ P, 0 < f P → ∃ i, f P ≤ (F i).profile P := by
  obtain ⟨g, h, hg, hh, rfl⟩ := f.exists_cvx_sub
  simp only [PL.sub_apply] at *
  obtain ⟨s, hs, es⟩ := facets g hg
  obtain ⟨t, ht, et⟩ := facets h hh
  obtain ⟨b₀, hb₀⟩ := et 0
  let F (a : s) : SimpleMask := {
    Y := t
    row b := a.val - b.val
    head := (2 : ℝ) • (a.val - b₀.val)
    head_lt b := by
      rw [← Pair.apply_zero, ← Pair.apply_zero (a.val - _), Pair.smul_apply,
        Pair.sub_apply, Pair.sub_apply, hb₀]
      linarith only [hf, hs a 0, ht b 0]
  }
  refine ⟨s, inferInstance, F, fun a P => ?_, fun P hp => ?_⟩
  · obtain ⟨b, eb⟩ := et P
    apply le_trans (((F a).le_profile P _).mp le_rfl |>.2 b)
    change (a.val - b.val) P ≤ g P - h P
    rw [Pair.sub_apply, eb]
    exact sub_le_sub_right (hs a P) _
  · obtain ⟨a, ea⟩ := es P
    refine ⟨a, ((F a).le_profile P _).mpr ?_⟩
    dsimp only [F]
    simp only [Pair.smul_apply, Pair.sub_apply, ea]
    exact ⟨by linarith only [hp, ht b₀ P], fun b => sub_le_sub_left (ht b P) _⟩
end SimpleMask
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Affine ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
variable (M : Mask)
@[simp]
lemma shift_headProfile_apply (c : ℝ) (x : Plane) :
    (M.shift c).headProfile x = M.headProfile x + c := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp
@[simp]
lemma scale_headProfile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).headProfile x = r * M.headProfile x := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp
lemma shift_sideFacet (c : ℝ) (y : M.Y) (j : Option (M.J y)) :
    (M.shift c).sideFacet y j = M.sideFacet y j + ⟨0, c⟩ := by
  cases j <;> rfl
lemma scale_sideFacet (r : ℝ) (hr : 0 < r) (y : M.Y) (j : Option (M.J y)) :
    (M.scale r hr).sideFacet y j = r • M.sideFacet y j := by
  cases j <;> rfl
@[simp]
lemma shift_sideProfile_apply (c : ℝ) (y : M.Y) (x : Plane) :
    (M.shift c).sideProfile y x = M.sideProfile y x + c := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp [shift_sideFacet]
@[simp]
lemma shift_clause_apply (c : ℝ) (k : Option M.Y) (x : Plane) :
    (M.shift c).clause k x = M.clause k x + c := by
  cases k with
  | none => exact M.shift_headProfile_apply c x
  | some y => exact M.shift_sideProfile_apply c y x
@[simp]
lemma shift_profile_apply (c : ℝ) (x : Plane) :
    (M.shift c).profile x = M.profile x + c := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp
lemma shift_row (c : ℝ) (y : M.Y) :
    (M.shift c).row y = M.row y + ⟨0, c⟩ := rfl
@[simp]
lemma scale_sideProfile_apply (r : ℝ) (hr : 0 < r) (y : M.Y) (x : Plane) :
    (M.scale r hr).sideProfile y x = r * M.sideProfile y x := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp [scale_sideFacet]
@[simp]
lemma scale_clause_apply (r : ℝ) (hr : 0 < r) (k : Option M.Y) (x : Plane) :
    (M.scale r hr).clause k x = r * M.clause k x := by
  cases k with
  | none => exact M.scale_headProfile_apply r hr x
  | some y => exact M.scale_sideProfile_apply r hr y x
@[simp]
lemma scale_profile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).profile x = r * M.profile x := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp
lemma scale_row (r : ℝ) (hr : 0 < r) (y : M.Y) :
    (M.scale r hr).row y = r • M.row y := rfl
lemma dummyProfile_apply (x : Plane) :
    M.dummyProfile x =
      M.headProfile x - M.profile x + ∑ y, (M.sideProfile y x - M.row y x) := by
  simp [dummyProfile]
@[simp]
lemma shift_dummyProfile (c : ℝ) :
    (M.shift c).dummyProfile = M.dummyProfile := by
  apply PL.ext; intro x
  simp [dummyProfile_apply]
@[simp]
lemma scale_dummyProfile (r : ℝ) (hr : 0 < r) :
    (M.scale r hr).dummyProfile = r • M.dummyProfile := by
  apply PL.ext; intro x
  simp [dummyProfile_apply, mul_add, mul_sub, Finset.mul_sum]
lemma shift_tapLoc (c : ℝ) (k : M.Tap) :
    (M.shift c).tapLoc k = M.tapLoc k + ⟨0, c⟩ := by
  cases k <;> rfl
lemma scale_tapLoc (r : ℝ) (hr : 0 < r) (k : M.Tap) :
    (M.scale r hr).tapLoc k = r • M.tapLoc k := by
  cases k <;> rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Approx ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
variable {ι : Type} [Finite ι] [Nonempty ι] {ε : ℝ}
private theorem exists_approx_cvx (f : ι → PL) (hf : ∀ i, (f i).Cvx) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  choose p hp hzero using fun i => (hf i).exists_pair_le 0
  simp only [Pair.apply_zero] at hzero
  choose s hs heq using fun i => (hf i).sub_const ε
  have bound i (j : s i) : j.val.pl ≤ f i - PL.const ε := by
    rw [heq]
    exact Finset.le_sup' _ j.prop
  obtain ⟨a, ha⟩ := exists_eq_finInf (fun i => f i 0)
  let := Fintype.ofFinite ι
  let M : Mask :=
    { Y := ι
      I := s a
      J := fun y => s y
      nonemptyI := (hs a).to_subtype
      row := fun y => p y - ⟨0, ε / 2⟩
      head := fun j => j
      side := fun _ j => j
      head_lt := by
        intro j y
        have hj := bound a j 0
        simp only [Pair.pl_apply, Pair.apply_zero, PL.sub_apply, PL.const_apply] at hj
        simp only [Pair.sub_b, hzero]
        linarith [finInf_le (fun i => f i 0) y]
      side_lt := by
        intro y j
        have hj := bound y j 0
        simp only [Pair.pl_apply, Pair.apply_zero, PL.sub_apply, PL.const_apply] at hj
        simp only [Pair.sub_b, hzero]
        linarith }
  refine ⟨M, fun c => c.elim a id, ?_, ?_⟩
  · intro c
    suffices f (c.elim a id) - PL.const ε ≤ M.clause c by exact this
    cases c with
    | none =>
      change f a - PL.const ε ≤ M.headProfile
      rw [heq]
      exact Finset.sup'_le _ _ fun j hj => M.head_le ⟨j, hj⟩
    | some y =>
      change f y - PL.const ε ≤ M.sideProfile y
      rw [heq]
      exact Finset.sup'_le _ _ fun j hj => M.side_le y ⟨j, hj⟩
  · intro i x
    refine (M.profile_le_side i x).trans_lt ?_
    rw [sideProfile, PL.finSup_apply, finSup_lt_iff]
    rintro (_ | j)
    · change (p i - ⟨0, ε / 2⟩) x < f i x
      simpa using (sub_lt_self (p i x) (half_pos hε)).trans_le (hp i x)
    · exact (bound i j x).trans_lt (sub_lt_self _ hε)
theorem exists_approx (f : ι → PL) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  choose s hs hc heq using fun i => (f i).exists_inf'_cvx
  have : Nonempty (Σ i, s i) := by
    let i := Classical.arbitrary ι
    exact ⟨⟨i, (hs i).to_subtype.some⟩⟩
  let g : (Σ i, s i) → PL := fun j => j.2
  obtain ⟨M, π, hlo, hhi⟩ := exists_approx_cvx g (fun j => hc j.1 _ j.2.prop) hε
  refine ⟨M, fun c => (π c).1, ?_, ?_⟩
  · have h (j : Σ i, s i) : f j.1 ≤ g j := by
      rw [heq]
      exact Finset.inf'_le id j.2.prop
    exact fun c x => le_trans (sub_le_sub_right (h (π c) x) ε) (hlo c x)
  · intro i x
    rw [heq, PL.inf'_apply, Finset.lt_inf'_iff]
    exact fun k hk => hhi ⟨i, k, hk⟩ x
theorem exists_profile (f : PL) (hε : 0 < ε) :
    ∃ M : Mask, (∀ x, f x - ε ≤ M.profile x) ∧ (∀ x, M.profile x < f x) := by
  obtain ⟨M, _, hlo, hhi⟩ := exists_approx (fun _ : Unit => f) hε
  refine ⟨M, ?_, hhi ()⟩
  intro x
  rw [profile, PL.finInf_apply]
  exact le_finInf fun c => hlo c x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Integrable ===
section
section
open Filter MeasureTheory
open scoped Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma PL.eventually_lt {f g : PL} {x : OAI.NumberTheory.Transcendence.Tensor.Plane} (h : f x < g x) :
    ∀ᶠ p in 𝓝 x, f p < g p :=
  f.continuous.continuousAt.eventually_lt g.continuous.continuousAt h
lemma PL.integrable_excess {f g : PL} (h : f 0 < g 0) (t : ℝ) :
    Integrable (fun p => (f p - g p)⁺) (bose t) := by
  apply ((f - g) ⊔ 0).integrable_bose _ t
  filter_upwards [eventually_lt h] with p hp
  exact posPart_eq_zero.mpr (sub_nonpos.mpr hp.le)
namespace Mask
variable (M : Mask)
lemma eventually_sideProfile (y : M.Y) :
    ∀ᶠ p in 𝓝 0, M.sideProfile y p = M.row y p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ j, (M.side y j).pl p < (M.row y).pl p :=
    eventually_all.mpr fun j => PL.eventually_lt (by simpa using M.side_lt y j)
  filter_upwards [h] with p hp
  refine le_antisymm ?_ (M.row_le y p)
  rw [sideProfile, PL.finSup_apply]
  apply finSup_le
  rintro (_|j)
  · exact le_rfl
  · exact (hp j).le
lemma eventually_profile : ∀ᶠ p in 𝓝 0, M.profile p = M.headProfile p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ y, M.headProfile p < M.sideProfile y p :=
    eventually_all.mpr fun y => PL.eventually_lt (by simpa using M.headProfile_lt y)
  filter_upwards [h] with p hp
  refine le_antisymm (M.profile_le_head p) ?_
  rw [profile, PL.finInf_apply]
  apply le_finInf
  rintro (_|y)
  · exact le_rfl
  · exact (hp y).le
lemma integrable_dummyProfile (t : ℝ) : Integrable M.dummyProfile (bose t) := by
  apply M.dummyProfile.integrable_bose _ t
  filter_upwards [M.eventually_profile, eventually_all.mpr M.eventually_sideProfile]
    with p hp hs
  simp [dummyProfile_apply, hp, hs]
end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Match ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Motzkin
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
private lemma between (s t : Finset ℝ) (h : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) :
    ∃ c, (∀ x ∈ s, x ≤ c) ∧ (∀ y ∈ t, c ≤ y) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain ⟨c, hc⟩ := t.bddBelow
    exact ⟨c, by simp, fun _ hy => hc hy⟩
  · exact ⟨s.max' hs, s.le_max', h _ (s.max'_mem _)⟩
lemma one (s : Finset E) (D : E →ₗ[ℝ] ℝ) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ a, ∀ x ∈ s, L x + D x * a ≤ r := by
  classical
  let flat := s.filter (fun x => D x = 0)
  let lo := s.filter (fun x => D x < 0)
  let hi := s.filter (fun x => 0 < D x)
  let mix (x y : E) :=
    (D y / (D y - D x)) • x + (-D x / (D y - D x)) • y
  refine ⟨flat ∪ Finset.image₂ mix lo hi, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hz, hD⟩ := Finset.mem_filter.mp hz
      exact ⟨subset_convexHull ℝ _ hz, hD⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_image₂.mp hz
      obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      dsimp [mix]
      constructor
      · apply convex_convexHull ℝ _ (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
        · exact div_nonneg hy'.le hd.le
        · exact div_nonneg (neg_nonneg.mpr hx'.le) hd.le
        · rw [← add_div, ← sub_eq_add_neg, div_self hd.ne']
      · simp only [map_add, map_smul, smul_eq_mul]
        ring
  · intro L r h
    let bound (x : E) := (r - L x) / D x
    have hb : ∀ u ∈ lo.image bound, ∀ v ∈ hi.image bound, u ≤ v := by
      intro _ hu _ hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      specialize h _ (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨_, hx, _, hy, rfl⟩))
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      simp only [mix, map_add, map_smul, smul_eq_mul] at h
      field_simp at h
      dsimp only [bound]
      rw [← neg_div_neg_eq (r - L x), div_le_div_iff₀ (neg_pos.mpr hx') hy']
      linarith only [h]
    obtain ⟨a, hlo, hhi⟩ := between _ _ hb
    refine ⟨a, fun x hx => ?_⟩
    rcases lt_trichotomy (D x) 0 with hD | hD | hD
    · have := hlo _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((div_le_iff_of_neg' hD).mp this)
    · simpa [hD] using h x (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hD⟩))
    · have := hhi _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((le_div_iff₀' hD).mp this)
lemma plane (s : Finset E) (D : E →ₗ[ℝ] Plane) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ P, ∀ x ∈ s, L x + ⟪D x, P⟫ ≤ r := by
  let d (i : Fin 2) := (EuclideanSpace.projₗ i).comp D
  obtain ⟨s', hs', elim₀⟩ := one s (d 0)
  obtain ⟨t, ht, elim₁⟩ := one s' (d 1)
  refine ⟨t, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, h₁⟩ := ht x hx
    have h₀ : d 0 x = 0 :=
      convexHull_min (fun y hy => (hs' y hy).2)
        ((convex_singleton _).linear_preimage (d 0)) hx
    refine ⟨convexHull_min (fun y hy => (hs' y hy).1) (convex_convexHull ..) hx, ?_⟩
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  · intro L r h
    obtain ⟨b, hb⟩ := elim₁ L r h
    obtain ⟨a, ha⟩ := elim₀ (L + b • d 1) r fun x hx => by
      simpa [mul_comm] using hb x hx
    refine ⟨!₂[a, b], fun x hx => ?_⟩
    specialize ha x hx
    change L x + b * D x 1 + D x 0 * a ≤ r at ha
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    linarith only [ha]
end Motzkin
namespace Pair
lemma matching (s t : Finset Pair) :
    ∃ u : Finset (Pair × Pair),
      (∀ x ∈ u, x.1 ∈ convexHull ℝ (s : Set Pair) ∧
        x.2 ∈ convexHull ℝ (t : Set Pair) ∧ x.1.site = x.2.site) ∧
      ∀ (X : Plane) (r : ℝ), (∀ x ∈ u, x.1 X + x.2.b ≤ r) →
        ∃ P Q, P + Q = X ∧ ∀ p ∈ s, ∀ q ∈ t, p P + q Q ≤ r := by
  let D := siteLinear.comp (LinearMap.snd ℝ Pair Pair) -
    siteLinear.comp (LinearMap.fst ℝ Pair Pair)
  obtain ⟨u, hu, elim⟩ := Motzkin.plane (s ×ˢ t) D
  refine ⟨u, ?_, ?_⟩
  · have h : convexHull ℝ ((s ×ˢ t : Finset _) : Set (Pair × Pair)) ⊆
        convexHull ℝ (s : Set Pair) ×ˢ convexHull ℝ (t : Set Pair) := by
      refine convexHull_min ?_ ((convex_convexHull ..).prod (convex_convexHull ..))
      rw [Finset.coe_product]
      apply Set.prod_mono (subset_convexHull ..) (subset_convexHull ..)
    intro x hx
    obtain ⟨hx, he⟩ := hu _ hx
    exact ⟨(h hx).1, (h hx).2, (sub_eq_zero.mp he).symm⟩
  · intro X r h
    obtain ⟨Q, hQ⟩ := elim ((evalLinear X).comp (LinearMap.fst ..) +
      bLinear.comp (LinearMap.snd ..)) r h
    refine ⟨X-Q, Q, sub_add_cancel .., fun p hp q hq => ?_⟩
    specialize hQ (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    change p X + q.b + ⟪q.site - p.site, Q⟫ ≤ r at hQ
    simp only [apply_def, inner_sub_left, inner_sub_right] at hQ ⊢
    linarith only [hQ]
variable {s : Finset Pair}
lemma dominated_of_le {a : Pair} (hs : s.Nonempty) (ha : a.pl ≤ s.sup' hs Pair.pl) :
    ∃ p ∈ convexHull ℝ (s : Set Pair), p.site = a.site ∧ a.b ≤ p.b := by
  let q : Pair := ⟨a.site, -a.b⟩
  obtain ⟨u, hu, elim⟩ := matching s {q}
  have h (r) (hr : ∀ x ∈ u, x.1 0 + x.2.b ≤ r) : 0 ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim 0 r hr
    have he : Q = -P := by linear_combination (norm := abel) e
    subst Q
    have hp := ha P
    rw [PL.sup'_apply] at hp
    obtain ⟨p, hp', hp⟩ := (Finset.le_sup'_iff hs).mp hp
    specialize h p hp' q (Finset.mem_singleton_self _)
    have : q (-P) = -a P := by simp [q, apply_def]; ring
    rw [this] at h
    change a P ≤ p P at hp
    linarith only [h, hp]
  have hn : u.Nonempty := by
    by_contra hempty
    specialize h (-1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    linarith
  obtain ⟨x, hx, hmax⟩ := u.exists_max_image (fun x => x.1 0 + x.2.b) hn
  specialize h _ hmax
  obtain ⟨h₁, h₂, he⟩ := hu x hx
  have hq : x.2 = q := by simpa using h₂
  rw [hq] at h he
  exact ⟨_, h₁, he, sub_nonneg.mp (by simpa [q, sub_eq_add_neg] using h)⟩
lemma mem_of_le {A : Set Pair} (hA : Convex ℝ A)
    (down : ∀ x a b, b ≤ a → Pair.mk x a ∈ A → Pair.mk x b ∈ A)
    (hs : s.Nonempty) (h : (s : Set Pair) ⊆ A)
    {p : Pair} (hp : p.pl ≤ s.sup' hs Pair.pl) : p ∈ A := by
  obtain ⟨q, hq, e, hb⟩ := dominated_of_le hs hp
  apply down p.site q.b p.b hb
  rw [← e]
  exact convexHull_min h hA hq
lemma convex_setOf_pl_le (f : PL) : Convex ℝ {p : Pair | p.pl ≤ f} := by
  intro p hp q hq a b ha hb e P
  simp only [pl_apply, add_apply, smul_apply]
  calc
    _ ≤ a * f P + b * f P :=
      add_le_add (mul_le_mul_of_nonneg_left (hp P) ha)
        (mul_le_mul_of_nonneg_left (hq P) hb)
    _ = _ := by rw [← add_mul, e, one_mul]
lemma pl_le_of_mem_convexHull (hs : s.Nonempty) {p : Pair}
    (hp : p ∈ convexHull ℝ (s : Set Pair)) : p.pl ≤ s.sup' hs Pair.pl :=
  convexHull_min (fun _ h => Finset.le_sup' Pair.pl h) (convex_setOf_pl_le _) hp
lemma pl_le_iff (p q : Pair) :
    p.pl ≤ q.pl ↔ p.site = q.site ∧ p.b ≤ q.b := by
  constructor
  · intro h
    obtain ⟨r, hr, he, hb⟩ := dominated_of_le (a := p) (Finset.singleton_nonempty q) (by simpa)
    have : r = q := by simpa using hr
    subst r
    exact ⟨he.symm, hb⟩
  · rintro ⟨he, hb⟩ P
    simpa [apply_def, he]
end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Conv ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL
variable {f g h k l : PL}
lemma FiniteConv.symm (h : f.FiniteConv g) : g.FiniteConv f := by
  obtain ⟨M, h⟩ := h
  exact ⟨M, fun P => by simpa [add_comm] using h (-P)⟩
lemma FiniteConv.mono (hc : f.FiniteConv g) (hf : f ≤ h) (hg : g ≤ k) :
    h.FiniteConv k := by
  obtain ⟨M, h⟩ := hc
  exact ⟨M, fun P => (h P).trans (add_le_add (hf _) (hg _))⟩
lemma finiteConv_of_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : f.FiniteConv g :=
  ⟨0, fun _ => add_nonneg (hf _) (hg _)⟩
public def IsConv (f g h : PL) : Prop :=
  (∀ P Q, h (P + Q) ≤ f P + g Q) ∧
  (∀ X, ∃ P Q, P + Q = X ∧ h X = f P + g Q)
lemma isConv_of_le (lower : ∀ P Q, h (P + Q) ≤ f P + g Q)
    (upper : ∀ X, ∃ P Q, P + Q = X ∧ f P + g Q ≤ h X) : IsConv f g h := by
  refine ⟨lower, fun X => ?_⟩
  obtain ⟨P, Q, rfl, e⟩ := upper X
  exact ⟨P, Q, rfl, (lower _ _).antisymm e⟩
lemma IsConv.finiteConv (hc : IsConv f g h) : f.FiniteConv g :=
  ⟨h 0, fun P => by simpa using hc.1 P (-P)⟩
lemma IsConv.le_iff (hc : IsConv f g h) :
    k ≤ h ↔ ∀ P Q, k (P + Q) ≤ f P + g Q := by
  refine ⟨fun e P Q => (e _).trans (hc.1 P Q), fun e X => ?_⟩
  obtain ⟨P, Q, rfl, he⟩ := hc.2 X
  rw [he]
  exact e _ _
lemma IsConv.unique (hc : IsConv f g h) (hc' : IsConv f g k) : h = k :=
  le_antisymm (hc'.le_iff.mpr hc.1) (hc.le_iff.mpr hc'.1)
lemma IsConv.symm (hc : IsConv f g h) : IsConv g f h := by
  constructor
  · intro P Q
    simpa [add_comm] using hc.1 Q P
  · intro X
    obtain ⟨P, Q, rfl, e⟩ := hc.2 X
    exact ⟨Q, P, add_comm .., e.trans (add_comm ..)⟩
lemma IsConv.inf_left (hf : IsConv f h k) (hg : IsConv g h l) :
    IsConv (f ⊓ g) h (k ⊓ l) := by
  apply isConv_of_le
  · intro P Q
    rw [inf_apply, inf_apply, min_add]
    exact min_le_min (hf.1 _ _) (hg.1 _ _)
  · intro X
    simp only [inf_apply]
    rcases le_total (k X) (l X) with h | h
    · rw [min_eq_left h]
      obtain ⟨P, Q, rfl, e⟩ := hf.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_left ..) le_rfl⟩
    · rw [min_eq_right h]
      obtain ⟨P, Q, rfl, e⟩ := hg.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_right ..) le_rfl⟩
lemma IsConv.inf_right (hf : IsConv h f k) (hg : IsConv h g l) :
    IsConv h (f ⊓ g) (k ⊓ l) :=
  (hf.symm.inf_left hg.symm).symm
lemma exists_cvx_isConv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    ∃ h, h.Cvx ∧ IsConv f g h := by
  obtain ⟨s, hs, ef⟩ := hf
  obtain ⟨t, ht, eg⟩ := hg
  obtain ⟨u, hu, elim⟩ := Pair.matching s t
  let F (x : Pair × Pair) := x.1.pl + const x.2.b
  have upper (X r) (h : ∀ x ∈ u, F x X ≤ r) :
      ∃ P Q, P + Q = X ∧ f P + g Q ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim X r h
    refine ⟨P, Q, e, ?_⟩
    rw [ef, eg, sup'_apply, sup'_apply]
    obtain ⟨p, hp, ep⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
    obtain ⟨q, hq, eq⟩ := t.exists_mem_eq_sup' ht (fun q => q.pl Q)
    rw [ep, eq]
    exact h p hp q hq
  have hn : u.Nonempty := by
    by_contra hempty
    obtain ⟨M, hM⟩ := hc
    obtain ⟨P, Q, e, h⟩ := upper 0 (M - 1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    have : Q = -P := by linear_combination (norm := abel) e
    subst Q
    linarith [hM P]
  refine ⟨u.sup' hn F, cvx_sup' hn (fun x _ => x.1.cvx.add (cvx_const _)), ?_⟩
  apply isConv_of_le
  · intro P Q
    rw [sup'_apply]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨hsx, htx, e⟩ := hu _ hx
    calc
      _ = x.1.pl P + x.2.pl Q := by
        simp only [F, add_apply, const_apply, Pair.pl_apply, Pair.apply_def, e, inner_add_right]
        ring
      _ ≤ _ := by
        rw [ef, eg]
        exact add_le_add (Pair.pl_le_of_mem_convexHull hs hsx P)
          (Pair.pl_le_of_mem_convexHull ht htx Q)
  · exact fun X => upper _ _ (fun x hx => Finset.le_sup' F hx X)
lemma exists_isConv (hc : f.FiniteConv g) : ∃ h, IsConv f g h := by
  induction f using PL.inf_induction with
  | base f hf =>
    induction g using PL.inf_induction with
    | base g hg =>
      obtain ⟨_, _, h⟩ := exists_cvx_isConv hf hg hc
      exact ⟨_, h⟩
    | inf _ _ h k =>
      obtain ⟨_, h⟩ := h (hc.mono le_rfl inf_le_left)
      obtain ⟨_, k⟩ := k (hc.mono le_rfl inf_le_right)
      exact ⟨_, h.inf_right k⟩
  | inf _ _ h k =>
    obtain ⟨_, h⟩ := h (hc.mono inf_le_left le_rfl)
    obtain ⟨_, k⟩ := k (hc.mono inf_le_right le_rfl)
    exact ⟨_, h.inf_left k⟩
lemma FiniteConv.isConv (hc : f.FiniteConv g) : IsConv f g (f.conv g) :=
  Classical.epsilon_spec (exists_isConv hc)
lemma IsConv.conv_eq (hc : IsConv f g h) : f.conv g = h :=
  hc.finiteConv.isConv.unique hc
lemma Cvx.conv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    (f.conv g).Cvx := by
  obtain ⟨_, h, h'⟩ := exists_cvx_isConv hf hg hc
  rwa [h'.conv_eq]
namespace FiniteConv
variable (hc : f.FiniteConv g)
include hc
lemma le_add (P Q) : f.conv g (P + Q) ≤ f P + g Q := hc.isConv.1 _ _
lemma attain (X) : ∃ P Q, P + Q = X ∧ f.conv g X = f P + g Q := hc.isConv.2 _
lemma le_iff : h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := hc.isConv.le_iff
lemma le_apply_iff (X : Plane) (r : ℝ) :
    r ≤ f.conv g X ↔ ∀ P Q, P + Q = X → r ≤ f P + g Q := by
  constructor
  · rintro h P Q rfl
    exact h.trans (hc.le_add P Q)
  · intro h
    obtain ⟨P, Q, e, e'⟩ := hc.attain X
    exact (h _ _ e).trans e'.ge
lemma conv_comm : f.conv g = g.conv f := hc.isConv.symm.conv_eq.symm
lemma conv_mono (hf : f ≤ h) (hg : g ≤ k) : f.conv g ≤ h.conv k :=
  (hc.mono hf hg).le_iff.mpr (fun P Q => (hc.le_add P Q).trans (add_le_add (hf _) (hg _)))
end FiniteConv
lemma le_conv_iff :
    f.FiniteConv g ∧ h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := by
  refine ⟨fun ⟨hc, h⟩ => hc.le_iff.mp h, fun H => ?_⟩
  have hc : f.FiniteConv g := ⟨h 0, fun P => by simpa using H P (-P)⟩
  exact ⟨hc, hc.le_iff.mpr H⟩
lemma conv_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ f.conv g :=
  (finiteConv_of_nonneg hf hg).le_iff.mpr (fun _ _ => add_nonneg (hf _) (hg _))
lemma finiteConv_of_bound (X : Plane) (b : ℝ)
    (H : ∀ P Q, P + Q = X → b ≤ f P + g Q) : f.FiniteConv g := by
  obtain ⟨K, hK⟩ := g.exists_lipschitz
  refine ⟨b - K * ‖X‖, fun P => ?_⟩
  have h : g (X + -P) - g (-P) ≤ K * ‖X‖ := by
    apply (le_abs_self _).trans
    simpa [Real.dist_eq, dist_eq_norm] using hK.dist_le_mul (X + -P) (-P)
  linarith [H P (X + -P) (by abel)]
lemma finiteConv_inf_left :
    (f ⊓ g).FiniteConv h ↔ f.FiniteConv h ∧ g.FiniteConv h :=
  ⟨fun hc => ⟨hc.mono inf_le_left le_rfl, hc.mono inf_le_right le_rfl⟩,
    fun ⟨hf, hg⟩ => (hf.isConv.inf_left hg.isConv).finiteConv⟩
lemma finiteConv_inf_right :
    h.FiniteConv (f ⊓ g) ↔ h.FiniteConv f ∧ h.FiniteConv g :=
  ⟨fun hc => ⟨hc.mono le_rfl inf_le_left, hc.mono le_rfl inf_le_right⟩,
    fun ⟨hf, hg⟩ => (hf.isConv.inf_right hg.isConv).finiteConv⟩
lemma conv_inf_left (hf : f.FiniteConv h) (hg : g.FiniteConv h) :
    (f ⊓ g).conv h = f.conv h ⊓ g.conv h :=
  (hf.isConv.inf_left hg.isConv).conv_eq
lemma conv_inf_right (hf : h.FiniteConv f) (hg : h.FiniteConv g) :
    h.conv (f ⊓ g) = h.conv f ⊓ h.conv g :=
  (hf.isConv.inf_right hg.isConv).conv_eq
section
variable {ι : Type*} {s : Finset ι}
lemma isConv_inf' (hs : s.Nonempty) {f g : ι → PL}
    (hc : ∀ i ∈ s, IsConv (f i) h (g i)) :
    IsConv (s.inf' hs f) h (s.inf' hs g) := by
  apply isConv_of_le
  · intro P Q
    rw [inf'_apply, inf'_apply]
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_inf' hs (fun i => f i P)
    rw [e]
    exact (Finset.inf'_le _ hi).trans ((hc _ hi).1 P Q)
  · intro X
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_inf' hs (fun i => g i X)
    obtain ⟨P, Q, hx, e'⟩ := (hc i hi).2 X
    refine ⟨P, Q, hx, ?_⟩
    rw [inf'_apply, inf'_apply, e, e']
    exact add_le_add (Finset.inf'_le (fun i => f i P) hi) le_rfl
lemma conv_inf'_left (hs : s.Nonempty) {f : ι → PL}
    (hc : ∀ i ∈ s, (f i).FiniteConv h) :
    (s.inf' hs f).conv h = s.inf' hs (fun i => (f i).conv h) :=
  (isConv_inf' hs (fun i hi => (hc i hi).isConv)).conv_eq
lemma conv_inf'_right (hs : s.Nonempty) {f : ι → PL}
    (hc : ∀ i ∈ s, h.FiniteConv (f i)) :
    h.conv (s.inf' hs f) = s.inf' hs (fun i => h.conv (f i)) :=
  (isConv_inf' hs (fun i hi => (hc i hi).isConv.symm)).symm.conv_eq
lemma finiteConv_inf'_left (hs : s.Nonempty) (f : ι → PL) :
    (s.inf' hs f).FiniteConv h ↔ ∀ i ∈ s, (f i).FiniteConv h :=
  ⟨fun hc _ hi => hc.mono (Finset.inf'_le _ hi) le_rfl,
    fun hc => (isConv_inf' hs (fun i hi => (hc i hi).isConv)).finiteConv⟩
lemma finiteConv_inf'_right (hs : s.Nonempty) (f : ι → PL) :
    h.FiniteConv (s.inf' hs f) ↔ ∀ i ∈ s, h.FiniteConv (f i) :=
  ⟨fun hc _ hi => hc.mono le_rfl (Finset.inf'_le _ hi),
    fun hc => (isConv_inf' hs (fun i hi => (hc i hi).isConv.symm)).symm.finiteConv⟩
end
lemma FiniteConv.split_iff (hc : f.FiniteConv g) (p : Pair) :
    p.pl ≤ f.conv g ↔ ∃ a b : ℝ, a + b = p.b ∧
      (Pair.mk p.site a).pl ≤ f ∧ (Pair.mk p.site b).pl ≤ g := by
  rw [hc.le_iff]
  constructor
  · intro H
    let F (P : Plane) := f P - ⟪p.site, P⟫
    let G (Q : Plane) := g Q - ⟪p.site, Q⟫
    have h (Q P) : p.b - G Q ≤ F P := by
      specialize H P Q
      rw [Pair.pl_apply, Pair.apply_def, inner_add_right] at H
      dsimp [F, G]
      linarith
    let a := ⨅ P, F P
    refine ⟨a, p.b - a, by ring, fun P => ?_, fun Q => ?_⟩
    · have ha : a ≤ F P := by
        apply ciInf_le
        exact ⟨_, Set.forall_mem_range.mpr (h 0)⟩
      exact add_le_of_le_sub_left ha
    · have ha : p.b - G Q ≤ a := le_ciInf (h Q)
      rw [Pair.pl_apply, Pair.mk_apply]
      dsimp [G] at ha
      linarith
  · rintro ⟨a, b, e, h, k⟩ P Q
    refine le_trans ?_ (add_le_add (h P) (k Q))
    simp only [Pair.pl_apply, Pair.apply_def, inner_add_right]
    linarith
lemma FiniteConv.split (hc : f.FiniteConv g) {p : Pair} (hp : p.pl ≤ f.conv g) :
    ∃ a b : ℝ, a + b = p.b ∧ (Pair.mk p.site a).pl ≤ f ∧ (Pair.mk p.site b).pl ≤ g :=
  (hc.split_iff p).mp hp
lemma IsConv.smul (hc : IsConv f g h) {a : ℝ} (ha : 0 ≤ a) :
    IsConv (a • f) (a • g) (a • h) := by
  constructor
  · intro P Q
    rw [smul_apply, smul_apply, smul_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hc.1 P Q) ha
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 X
    exact ⟨P, Q, e, by simp only [smul_apply, e', mul_add]⟩
lemma IsConv.preScale (hc : IsConv f g h) {a : ℝ} (ha : a ≠ 0) :
    IsConv (f.preScale a) (g.preScale a) (h.preScale a) := by
  constructor
  · intro P Q
    rw [preScale_apply, smul_add]
    exact hc.1 _ _
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 (a • X)
    refine ⟨a⁻¹ • P, a⁻¹ • Q, ?_, ?_⟩
    · rw [← smul_add, e, inv_smul_smul₀ ha]
    · simp only [preScale_apply, smul_inv_smul₀ ha, e']
lemma IsConv.rescale (hc : IsConv f g h) {a : ℝ} (ha : 0 < a) :
    IsConv (f.rescale a) (g.rescale a) (h.rescale a) :=
  (hc.preScale ha.ne').smul (inv_nonneg.mpr ha.le)
lemma FiniteConv.rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).FiniteConv (g.rescale a) :=
  (hc.isConv.rescale ha).finiteConv
lemma FiniteConv.conv_rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).conv (g.rescale a) = (f.conv g).rescale a :=
  (hc.isConv.rescale ha).conv_eq
lemma Homog.conv (hf : f.Homog) (hg : g.Homog) (hc : f.FiniteConv g) :
    (f.conv g).Homog := by
  have H (a : ℝ) (ha : 0 < a) (P) : f.conv g (a • P) = a * f.conv g P := by
    have h := hc.conv_rescale ha
    rw [hf.rescale_eq ha, hg.rescale_eq ha] at h
    have hp := DFunLike.congr_fun h P
    rw [rescale_apply, eq_div_iff_mul_eq ha.ne'] at hp
    rw [← hp, mul_comm]
  intro a ha P
  rcases ha.eq_or_lt with rfl | ha
  · have h := H 2 (by norm_num) 0
    simp only [smul_zero] at h
    rw [zero_smul, zero_mul]
    linarith
  · exact H a ha P
end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Perturb ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Pair
open Filter Topology Function
variable {ι : Type*} [Finite ι]
lemma exists_b_injective_approx (f : ι → Pair) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ι → Pair, Injective (fun i => (g i).b) ∧
      ∀ i P, f i P - ε < g i P ∧ g i P < f i P := by
  classical
  let := Fintype.ofFinite ι
  let k (i : ι) : ℝ := (Fintype.equivFin ι i).val + 1
  have hk (i) : 0 < k i := by unfold k; positivity
  have hinj : Injective k := fun i j e =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective (add_right_cancel e)))
  let b (t : ℝ) (i : ι) := (f i).b - t * k i
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t * k i < ε := by
    rw [eventually_all]
    intro i
    exact (continuousWithinAt_id.mul continuousWithinAt_const).eventually
      (gt_mem_nhds (by simpa using hε))
  have hsep : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, b t i = b t j → i = j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : (f i).b = (f j).b
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h
      simp only [b, e] at h
      exact hinj (mul_left_cancel₀ ht.ne' (sub_right_inj.mp h))
    · have hc : Continuous (fun t => b t i - b t j) := by unfold b; fun_prop
      have h0 : b 0 i - b 0 j ≠ 0 := by simpa [b, sub_eq_zero]
      filter_upwards [hc.continuousWithinAt.eventually (eventually_ne_nhds h0)] with t h h'
      exact (h (sub_eq_zero.mpr h')).elim
  obtain ⟨t, ⟨hsmall, hsep⟩, ht⟩ :=
    ((hsmall.and hsep).and (eventually_mem_nhdsWithin)).exists
  refine ⟨fun i => ⟨(f i).site, b t i⟩, fun _ _ => hsep _ _, fun i P => ?_⟩
  have := mul_pos (show 0 < t from ht) (hk i)
  specialize hsmall i
  simp only [apply_def, b]
  constructor <;> linarith
end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Axis ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
public def axis : Plane := !₂[1, 0]
@[simp] lemma axis_zero : axis 0 = 1 := rfl
@[simp] lemma axis_one : axis 1 = 0 := rfl
lemma plane_inner (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
lemma plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simpa [real_inner_self_eq_norm_sq, ← sq] using plane_inner x x
@[simp] lemma axis_inner (x : Plane) : ⟪axis, x⟫ = x 0 := by simp [plane_inner]
@[simp] lemma inner_axis (x : Plane) : ⟪x, axis⟫ = x 0 := by simp [plane_inner]
@[simp] lemma norm_axis : ‖axis‖ = 1 := by
  have h : ‖axis‖ ^ 2 = 1 := by rw [plane_norm_sq]; simp
  nlinarith [norm_nonneg axis]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Mask ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.Transcendence.Tensor
public def Line.pair (l : Line) : Pair := ⟨l.a • axis, l.b⟩
@[simp] lemma Line.pair_apply (l : Line) (P : Plane) : l.pair P = l (P 0) := by
  simp [pair, apply, real_inner_smul_left]
@[simp] lemma Line.pair_site (l : Line) : l.pair.site = l.a • axis := rfl
@[simp] lemma Line.pair_b (l : Line) : l.pair.b = l.b := rfl
lemma Line.pair_lower (l : Line) (r : ℝ) :
    (l.lower r).pair = l.pair + ⟨0, -r⟩ := by
  apply Pair.ext <;> simp [sub_eq_add_neg]
namespace Tent
variable (t : Tent)
public abbrev mask : Mask where
  Y := Unit
  I := t.I
  J _ := t.J
  row _ := t.row.pair
  head i := (t.head i).pair
  side _ j := (t.side j).pair
  head_lt i _ := t.head_lt i
  side_lt _ j := t.side_lt j
@[simp] lemma mask_headProfile (P : Plane) :
    t.mask.headProfile P = t.f (P 0) := by
  simp [Mask.headProfile, mask, f, finSup_eq_sup']
@[simp] lemma mask_sideProfile (y) (P : Plane) :
    t.mask.sideProfile y P = t.g (P 0) := by
  apply eq_of_forall_ge_iff
  intro
  simp [Mask.sideProfile, Option.forall, g_le, mask, Mask.sideFacet]
@[simp] lemma mask_profile (P : Plane) :
    t.mask.profile P = t.W (P 0) := by
  apply eq_of_forall_le_iff
  intro
  simp [Mask.profile, Option.forall, W, Mask.clause]
lemma mask_neg : t.mask.profile 0 < 0 := by simpa using t.f_neg
lemma mask_lower (r : ℝ) : (t.lower r).mask = t.mask.shift (-max r 0) := by
  simp [Mask.shift, mask, lower, Line.pair_lower]
end Tent
namespace Sensors
variable {R L : Type} (S : Sensors R L)
public abbrev masks (i : S.I) : Mask := (S.tent i).mask
lemma neg (i : S.I) : (S.masks i).profile 0 < 0 :=
  (S.tent i).mask_neg
end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Base ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise NNReal Classical
public structure Cell where
  carrier : Set Plane
  zero_mem' : 0 ∈ carrier
  fg' : ∃ s : Finset Plane, convexHull ℝ (s : Set Plane) = carrier
namespace Cell
public instance : SetLike Cell Plane where
  coe := carrier
  coe_injective K L h := by cases K; cases L; congr
public instance : PartialOrder Cell := .ofSetLike _ _
variable (K L : Cell)
lemma ext {K L : Cell} (h : ∀ x, x ∈ K ↔ x ∈ L) : K = L :=
  SetLike.ext h
@[simp] lemma zero_mem : 0 ∈ K := K.zero_mem'
lemma nonempty : (K : Set Plane).Nonempty := ⟨_, K.zero_mem⟩
lemma fg : ∃ s : Finset Plane, convexHull ℝ (s : Set Plane) = K := K.fg'
lemma convex : Convex ℝ (K : Set Plane) := by
  obtain ⟨_, h⟩ := K.fg
  exact h ▸ convex_convexHull ..
lemma isCompact : IsCompact (K : Set Plane) := by
  obtain ⟨s, h⟩ := K.fg
  exact h ▸ s.finite_toSet.isCompact_convexHull ℝ
lemma isClosed : IsClosed (K : Set Plane) := K.isCompact.isClosed
lemma finite_extremePoints : ((K : Set Plane).extremePoints ℝ).Finite := by
  obtain ⟨s, h⟩ := K.fg
  rw [← h]
  exact s.finite_toSet.subset extremePoints_convexHull_subset
public def vertices : Finset Plane := K.finite_extremePoints.toFinset
lemma coe_vertices : (K.vertices : Set Plane) = (K : Set Plane).extremePoints ℝ :=
  Set.Finite.coe_toFinset _
lemma vertices_subset : (K.vertices : Set Plane) ⊆ K := by
  rw [K.coe_vertices]
  exact extremePoints_subset
lemma convexHull_vertices : convexHull ℝ (K.vertices : Set Plane) = K := by
  rw [K.coe_vertices, ← (K.finite_extremePoints.isClosed_convexHull ℝ).closure_eq]
  exact closure_convexHull_extremePoints K.isCompact K.convex
lemma vertices_nonempty : K.vertices.Nonempty := by
  rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), K.convexHull_vertices]
  exact K.nonempty
lemma vertices_min {s : Finset Plane} (h : convexHull ℝ (s : Set Plane) = K) :
    K.vertices ⊆ s := by
  rw [← Finset.coe_subset, K.coe_vertices, ← h]
  exact extremePoints_convexHull_subset
lemma vertices_subset_iff {S : Set Plane} (hS : Convex ℝ S) :
    (K.vertices : Set Plane) ⊆ S ↔ (K : Set Plane) ⊆ S :=
  ⟨fun h => K.convexHull_vertices ▸ convexHull_min h hS, K.vertices_subset.trans⟩
public def radius : ℝ := K.vertices.sup' K.vertices_nonempty (‖·‖)
lemma radius_le {R : ℝ} : K.radius ≤ R ↔ ∀ x ∈ K, ‖x‖ ≤ R := by
  simpa [radius, Finset.sup'_le_iff, Set.subset_def, Metric.mem_closedBall] using
    K.vertices_subset_iff (convex_closedBall (0 : Plane) R)
lemma norm_le_radius {x : Plane} (hx : x ∈ K) : ‖x‖ ≤ K.radius := K.radius_le.mp le_rfl _ hx
lemma radius_mono : Monotone radius :=
  fun _ L h => (radius_le _).mpr fun _ hx => L.norm_le_radius (h hx)
lemma radius_nonneg : 0 ≤ K.radius := by simpa using K.norm_le_radius K.zero_mem
public instance : Zero Cell := ⟨⟨{0}, rfl, {0}, by simp⟩⟩
@[simp] lemma coe_zero : ((0 : Cell) : Set Plane) = {0} := rfl
@[simp] lemma mem_zero {x : Plane} : x ∈ (0 : Cell) ↔ x = 0 := Iff.rfl
lemma zero_le : 0 ≤ K := Set.singleton_subset_iff.mpr K.zero_mem
public instance : OrderBot Cell where
  bot := 0
  bot_le := zero_le
public instance : Inhabited Cell := ⟨0⟩
@[simp] lemma bot_eq_zero : (⊥ : Cell) = 0 := rfl
@[simp] lemma radius_zero : radius 0 = 0 :=
  le_antisymm (by simp [radius_le]) (radius_nonneg _)
lemma merge_vertices :
    convexHull ℝ ((K.vertices ∪ L.vertices : Finset Plane) : Set Plane) =
      convexHull ℝ ((K : Set Plane) ∪ L) := by
  rw [Finset.coe_union]
  conv_rhs => rw [← K.convexHull_vertices, ← L.convexHull_vertices]
  exact ((convexHull ℝ).closure_sup_closure ..).symm
public instance : SemilatticeSup Cell where
  sup K L := {
    carrier := convexHull ℝ ((K : Set Plane) ∪ L)
    zero_mem' := subset_convexHull _ _ (Or.inl K.zero_mem)
    fg' := ⟨_, merge_vertices K L⟩
  }
  le_sup_left _ _ _ h := subset_convexHull _ _ (Or.inl h)
  le_sup_right _ _ _ h := subset_convexHull _ _ (Or.inr h)
  sup_le _ _ M h h' := convexHull_min (Set.union_subset h h') M.convex
lemma coe_sup : ((K ⊔ L : Cell) : Set Plane) = convexHull ℝ ((K : Set Plane) ∪ L) := rfl
lemma radius_sup : (K ⊔ L).radius = max K.radius L.radius := by
  refine le_antisymm ?_ (max_le (radius_mono le_sup_left) (radius_mono le_sup_right))
  rw [radius_le]
  simp only [← mem_closedBall_zero_iff, ← SetLike.mem_coe, ← Set.subset_def, coe_sup]
  refine convexHull_min (Set.union_subset ?_ ?_) (convex_closedBall ..)
  · exact fun _ hx => mem_closedBall_zero_iff.mpr ((K.norm_le_radius hx).trans (le_max_left ..))
  · exact fun _ hx => mem_closedBall_zero_iff.mpr ((L.norm_le_radius hx).trans (le_max_right ..))
lemma vertices_sup_subset : (K ⊔ L).vertices ⊆ K.vertices ∪ L.vertices :=
  vertices_min _ (merge_vertices K L)
public def hull (s : Finset Plane) : Cell where
  carrier := convexHull ℝ (insert 0 (s : Set Plane))
  zero_mem' := subset_convexHull _ _ (Set.mem_insert _ _)
  fg' := ⟨insert 0 s, by rw [Finset.coe_insert]⟩
lemma coe_hull (s : Finset Plane) :
    (hull s : Set Plane) = convexHull ℝ (insert 0 (s : Set Plane)) := rfl
lemma mem_hull {s : Finset Plane} {x} (hx : x ∈ s) : x ∈ hull s :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hx)
lemma vertices_hull_subset (s : Finset Plane) : (hull s).vertices ⊆ insert 0 s :=
  vertices_min _ (by rw [Finset.coe_insert, coe_hull])
lemma hull_le {s : Finset Plane} {K : Cell} : hull s ≤ K ↔ ∀ x ∈ s, x ∈ K :=
  ⟨fun h _ hx => h (mem_hull hx),
   fun h => convexHull_min (Set.insert_subset K.zero_mem fun _ => h _) K.convex⟩
@[simp] lemma hull_vertices : hull K.vertices = K :=
  le_antisymm (hull_le.mpr fun _ hx => K.vertices_subset hx)
    ((K.vertices_subset_iff (hull _).convex).mp (fun _ hx => mem_hull hx))
public def seg (x : Plane) : Cell := hull {x}
lemma coe_seg (x : Plane) : (seg x : Set Plane) = segment ℝ 0 x := by
  rw [seg, coe_hull, Finset.coe_singleton, convexHull_pair]
@[simp] lemma mem_seg (x : Plane) : x ∈ seg x := mem_hull (Finset.mem_singleton_self _)
@[simp] lemma seg_le {x : Plane} {K : Cell} : seg x ≤ K ↔ x ∈ K := by simp [seg, hull_le]
lemma hull_eq_sup (s : Finset Plane) : hull s = s.sup seg :=
  eq_of_forall_ge_iff fun _ => by simp [hull_le]
@[simp] lemma hull_insert (x : Plane) (s : Finset Plane) : hull (insert x s) = seg x ⊔ hull s := by
  rw [hull_eq_sup, Finset.sup_insert, hull_eq_sup]
@[simp] lemma hull_singleton (x : Plane) : hull {x} = seg x := rfl
@[simp] lemma hull_empty : hull ∅ = 0 := by simp [hull_eq_sup]
@[simp] lemma seg_zero : seg 0 = 0 := le_antisymm (by simp) (Cell.zero_le _)
@[simp] lemma radius_seg (x : Plane) : (seg x).radius = ‖x‖ := by
  refine le_antisymm (Finset.sup'_le _ _ ?_) ((seg x).norm_le_radius (mem_seg x))
  intro y hy
  have := vertices_hull_subset {x} hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl|rfl <;> simp
lemma sum_vertices :
    convexHull ℝ ((K.vertices + L.vertices : Finset Plane) : Set Plane) =
      (K : Set Plane) + L := by
  rw [Finset.coe_add, convexHull_add, convexHull_vertices, convexHull_vertices]
public instance : Add Cell where
  add K L := {
    carrier := (K : Set Plane) + L
    zero_mem' := by simpa using Set.add_mem_add (s := (K : Set Plane)) (t := L) K.zero_mem L.zero_mem
    fg' := ⟨_, sum_vertices K L⟩
  }
lemma coe_add : ((K + L : Cell) : Set Plane) = (K : Set Plane) + L := rfl
public instance : AddCommMonoid Cell where
  nsmul := nsmulRec
  zero_add K := SetLike.ext' (zero_add (K : Set Plane))
  add_zero K := SetLike.ext' (add_zero (K : Set Plane))
  add_assoc K L M := SetLike.ext' (add_assoc (K : Set Plane) L M)
  add_comm K L := SetLike.ext' (add_comm (K : Set Plane) L)
public instance : IsOrderedAddMonoid Cell where
  add_le_add_left _ _ h _ := Set.add_subset_add_right h
lemma vertices_add_subset : (K + L).vertices ⊆ K.vertices + L.vertices :=
  vertices_min _ (sum_vertices K L)
lemma radius_add_le : (K + L).radius ≤ K.radius + L.radius := by
  rw [radius_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (norm_add_le ..).trans (add_le_add (K.norm_le_radius hx) (L.norm_le_radius hy))
lemma scaled_vertices (r : ℝ) :
    convexHull ℝ ((K.vertices.image (r • ·) : Finset Plane) : Set Plane) =
      r • (K : Set Plane) := by
  rw [Finset.coe_image]
  change convexHull ℝ (r • _) = _
  rw [convexHull_smul, convexHull_vertices]
public instance : SMul ℝ Cell where
  smul r K := {
    carrier := r • (K : Set Plane)
    zero_mem' := ⟨0, K.zero_mem, smul_zero _⟩
    fg' := ⟨_, K.scaled_vertices r⟩
  }
lemma coe_smul (r : ℝ) : ((r • K : Cell) : Set Plane) = r • (K : Set Plane) := rfl
public instance : DistribMulAction ℝ Cell where
  one_smul K := SetLike.ext' (one_smul ℝ (K : Set Plane))
  mul_smul a b K := SetLike.ext' (mul_smul a b (K : Set Plane))
  smul_add a K L := SetLike.ext' (smul_add a (K : Set Plane) L)
  smul_zero a := SetLike.ext' (smul_zero a (A := Set Plane))
public instance : SMulWithZero ℝ Cell where
  zero_smul K := SetLike.ext' (Set.zero_smul_set K.nonempty)
public instance : Module ℝ≥0 Cell where
  add_smul a b K := SetLike.ext' (K.convex.add_smul a.coe_nonneg b.coe_nonneg)
  zero_smul K := zero_smul ℝ K
lemma vertices_smul_subset (r : ℝ) : (r • K).vertices ⊆ K.vertices.image (r • ·) :=
  vertices_min _ (K.scaled_vertices r)
end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Cell ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
namespace View
variable {E X : Type} {V : View Plane E} {x : E → X}
lemma holdsOn_hull_iff {s : Finset Plane} :
    V.center.HoldsOn (Cell.hull s) x ↔ V.center.HoldsOn s x :=
  ⟨fun h => h.subset (fun _ => Cell.mem_hull), fun h => h.insert_zero.convexHull⟩
lemma holdsOn_vertices_iff {K : Cell} :
    V.HoldsOn K.vertices x ↔ V.HoldsOn K x := by
  refine ⟨fun h => ?_, fun h => h.subset K.vertices_subset⟩
  simpa only [K.convexHull_vertices] using h.convexHull
lemma holdsOn_seg_iff {s : Plane} :
    V.center.HoldsOn (Cell.seg s) x ↔ V.center.Holds s x := by
  rw [Cell.seg, holdsOn_hull_iff]
  simp [HoldsOn]
lemma holdsOn_sup_iff {K L : Cell} :
    V.HoldsOn (↑(K ⊔ L : Cell)) x ↔ V.HoldsOn K x ∧ V.HoldsOn L x :=
  ⟨fun h => ⟨h.subset (show K ≤ _ from le_sup_left), h.subset (show L ≤ _ from le_sup_right)⟩,
   fun h => (h.1.union h.2).convexHull⟩
lemma holdsOn_zero (V : View Plane E) (x : E → X) : V.center.HoldsOn (0 : Cell) x := by
  rintro s (h : s = 0)
  subst s
  exact V.holds_zero _
lemma holdsOn_of_copies {s : Finset Plane} (h : copies s x ≤ V.center) :
    V.center.HoldsOn (Cell.hull s) x :=
  holdsOn_hull_iff.mpr (fun _ hs => .actual (fun _ _ ht => h ht hs))
lemma holdsOn_copies (s : Finset Plane) (x : E → X) :
    (copies s x).center.HoldsOn (Cell.hull s) x :=
  holdsOn_of_copies le_sup_left
end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Generate ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell
open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise Classical
lemma hull_union (s t : Finset Plane) : hull (s ∪ t) = hull s ⊔ hull t := by
  simp only [hull_eq_sup, Finset.sup_union]
lemma hull_image_smul (r : ℝ) (s : Finset Plane) :
    hull (s.image (r • ·)) = r • hull s := by
  apply SetLike.ext'
  rw [coe_hull, Finset.coe_image, coe_smul, coe_hull, ← convexHull_smul]
  rw [Set.smul_set_insert, smul_zero]
  rfl
lemma coe_hull_of_zero_mem {s : Finset Plane} (hs : 0 ∈ s) :
    (hull s : Set Plane) = convexHull ℝ (s : Set Plane) := by
  rw [coe_hull, Set.insert_eq_of_mem hs]
lemma hull_add (s t : Finset Plane) (hs : 0 ∈ s) (ht : 0 ∈ t) :
    hull (s + t) = hull s + hull t := by
  have h : 0 ∈ s + t := by simpa using Finset.add_mem_add hs ht
  apply SetLike.ext'
  rw [coe_hull_of_zero_mem h, Finset.coe_add, convexHull_add,
    coe_add, coe_hull_of_zero_mem hs, coe_hull_of_zero_mem ht]
end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Certificates ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable {E D : Type}
public inductive Knows (V : View Plane E) (q : ℕ) :
    {G : Type} → [AddCommGroup G] → (E → G) → (Plane → ℝ) → Prop where
  | zero {G : Type} [AddCommGroup G] {f : Plane → ℝ} :
      Knows V q (0 : E → G) f
  | of_holds {G : Type} [AddCommGroup G] {x : E → G} {f : Plane → ℝ}
      (s : Finset Plane) (hx : ∀ a ∈ s, V.center.Holds a x)
      (hf : ∀ P, f P ≤ 0 ∨ ∃ a ∈ s, f P ≤ ⟪a, P⟫) :
      Knows V q x f
  | weaken_homogeneous {G : Type} [AddCommGroup G] {x : E → G} {f g : Plane → ℝ}
      (hx : Knows V q x f) (hg : ∀ P, g P ≤ 0 ∨ ∃ t : ℝ, 0 < t ∧ t * g P ≤ f (t • P)) :
      Knows V q x g
  | add {G : Type} [AddCommGroup G] {x y : E → G} {f : Plane → ℝ}
      (hx : Knows V q x f) (hy : Knows V q y f) : Knows V q (x + y) f
  | neg {G : Type} [AddCommGroup G] {x : E → G} {f : Plane → ℝ}
      (hx : Knows V q x f) : Knows V q (-x) f
  | map {G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G]
      {x : E → G} {f : Plane → ℝ} (hx : Knows V q x f)
      (u : G →+ H) : Knows V q (fun e => u (x e)) f
  | bilinear {G H I : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup I]
      [Finite G] [Finite H] {x : E → G} {y : E → H} {f g h : Plane → ℝ}
      (hx : Knows V q x f) (hy : Knows V q y g)
      (u : G →+ H →+ I)
      (hh : ∀ P Q, h (P + Q) ≤ f P + g Q) :
      Knows V q (fun e => u (x e) (y e)) h
  | sup {n : ℕ} {x : E → ZMod (q ^ n)} {f g : Plane → ℝ}
      (hf : Knows V q x f) (hg : Knows V q x g) : Knows V q x (f ⊔ g)
namespace Knows
variable {V : View Plane E} {q : ℕ}
  {G : Type} [AddCommGroup G] {x y : E → G} {f g h : Plane → ℝ}
lemma congr (hx : V.Knows q x f) (heq : ∀ e, x e = y e) : V.Knows q y f :=
  (funext heq : x = y) ▸ hx
lemma weaken_pos (hx : V.Knows q x f) (hg : ∀ P, g P ≤ max (f P) 0) : V.Knows q x g := by
  refine hx.weaken_homogeneous fun P => ?_
  rcases le_sup_iff.mp (hg P) with h | h
  · exact Or.inr ⟨1, zero_lt_one, by simpa using h⟩
  · exact Or.inl h
lemma weaken (hx : V.Knows q x f) (hfg : ∀ P, g P ≤ f P) : V.Knows q x g :=
  hx.weaken_pos (fun P => le_sup_of_le_left (hfg P))
lemma sub (hx : V.Knows q x f) (hy : V.Knows q y f) : V.Knows q (x - y) f := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma at_zero : V.Knows q x 0 :=
  .of_holds ∅ (by simp) (fun _ => Or.inl le_rfl)
lemma of_holds_single {a : Plane} (hx : V.center.Holds a x) :
    V.Knows q x (fun P => max ⟪a, P⟫ 0) :=
  .of_holds {a} (by simpa using hx) (by
    intro P
    rcases le_total ⟪a, P⟫ 0 with h | h
    · exact Or.inl (max_le h le_rfl)
    · exact Or.inr ⟨a, by simp, max_le le_rfl h⟩)
lemma add_inf (hx : V.Knows q x f) (hy : V.Knows q y g) : V.Knows q (x + y) (f ⊓ g) :=
  (hx.weaken (fun _ => inf_le_left)).add (hy.weaken (fun _ => inf_le_right))
lemma sum {ι : Type*} {x : ι → E → G} {s : Finset ι}
    (hx : ∀ i ∈ s, V.Knows q (x i) f) :
    V.Knows q (∑ i ∈ s, x i) f :=
  s.sum_induction x (fun y => V.Knows q y f) (fun _ _ => Knows.add) zero hx
lemma sum_apply {ι : Type*} {x : ι → E → G} {s : Finset ι}
    (hx : ∀ i ∈ s, V.Knows q (x i) f) :
    V.Knows q (fun e => ∑ i ∈ s, x i e) f :=
  (sum hx).congr (fun _ => Finset.sum_apply ..)
lemma pi {ι : Type} [Finite ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (G i)] {x : E → ∀ i, G i}
    (hx : ∀ i, V.Knows q (fun e => x e i) f) : V.Knows q x f := by
  classical
  let := Fintype.ofFinite ι
  refine (sum_apply (s := Finset.univ)
    (fun i _ => (hx i).map (AddMonoidHom.single G i))).congr ?_
  intro e
  exact Finset.univ_sum_single _
lemma sup_base {x : E → ZMod q} (hf : V.Knows q x f) (hg : V.Knows q x g) :
    V.Knows q x (f ⊔ g) := by
  have hs := fun {x : E → ZMod (q ^ 1)} => Knows.sup (V := V) (x := x) (f := f) (g := g)
  rw [pow_one] at hs
  exact hs hf hg
lemma mul {R : Type} [Ring R] [Finite R] {x y : E → R}
    (hx : V.Knows q x f) (hy : V.Knows q y g)
    (hh : ∀ P Q, h (P + Q) ≤ f P + g Q) :
    V.Knows q (x * y) h :=
  hx.bilinear hy AddMonoidHom.mul hh
lemma const_mul {R : Type} [Ring R] [Finite R] {x : E → R}
    (hx : V.Knows q x f) (a : R) : V.Knows q (fun e => a * x e) f :=
  hx.map (AddMonoidHom.mul a)
lemma zsmul [Finite G] (hx : V.Knows q x f) (n : ℤ) :
    V.Knows q (n • x) f :=
  hx.map (n • AddMonoidHom.id G)
lemma comap_of_le (hx : V.Knows q x f)
    (t : D → E) {W : View Plane D} (h : V.comap t ≤ W.center) :
    W.Knows q (x ∘ t) f := by
  induction hx with
  | zero => exact .zero
  | of_holds s hx hf => exact .of_holds s (fun _ ha => (hx _ ha).pull_center h) hf
  | weaken_homogeneous _ hg ih => exact ih.weaken_homogeneous hg
  | add _ _ ih ig => exact ih.add ig
  | neg _ ih => exact ih.neg
  | map _ u ih => exact ih.map u
  | bilinear _ _ u hh ih ig => exact ih.bilinear ig u hh
  | sup _ _ ih ig => exact ih.sup ig
lemma recover {ι : Type*} [Fintype ι] {n : ℕ}
    {x : ι → E → ZMod (q ^ n)} {f : ι → Plane → ℝ}
    (hs : V.Knows q (∑ i, x i) g) (hx : ∀ i, V.Knows q (x i) (f i))
    (i : ι)
    (hh : ∀ P, h P ≤ f i P ∨ (h P ≤ g P ∧ ∀ j, j ≠ i → h P ≤ f j P)) :
    V.Knows q (x i) h := by
  classical
  let a P := if h P ≤ f i P then 0 else h P
  have hs' : V.Knows q (∑ i, x i) a := hs.weaken_pos <| by
    intro P
    unfold a
    split_ifs with hP
    · exact le_sup_right
    · exact le_sup_of_le_left ((hh P).resolve_left hP).1
  have hr : V.Knows q (∑ j ∈ Finset.univ.erase i, x j) a := by
    refine sum fun j hj => (hx j).weaken_pos ?_
    intro P
    unfold a
    split_ifs with hP
    · exact le_sup_right
    · exact le_sup_of_le_left (((hh P).resolve_left hP).2 j (Finset.mem_erase.mp hj).1)
  have hi : V.Knows q (x i) a := by
    simpa using hs'.sub hr
  refine ((hx i).sup hi).weaken ?_
  intro P
  change h P ≤ max (f i P) (a P)
  unfold a
  split_ifs with hP
  · exact le_sup_of_le_left hP
  · exact le_sup_right
lemma mono_center {W : View Plane E} (hx : V.Knows q x f) (h : V ≤ W.center) :
    W.Knows q x f :=
  hx.comap_of_le id h
lemma mono {W : View Plane E} (hx : V.Knows q x f) (h : V ≤ W) :
    W.Knows q x f :=
  hx.mono_center (h.trans le_sup_left)
lemma comap (hx : V.Knows q x f) (t : D → E) :
    (V.comap t).Knows q (x ∘ t) f :=
  hx.comap_of_le t le_sup_left
end Knows
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Propagate ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace PeelGeom
variable {p : Params} {C : Type} {u : Plane → ℝ} {inside : C → Set Plane}
  {time : C → ℝ} {ends : Finset C} {h : Plane → ℝ}
  (geo : PeelGeom p u inside time ends h)
  {w : C → Plane → ℝ}
  (wbig : ∀ i P, P ∉ inside i → p.Z * ‖P‖ ≤ w i P)
variable {E : Type} {V : View Plane E} {n : ℕ}
include geo wbig
variable (disj : ∀ i j P, P ∈ inside i → P ∈ inside j → i = j)
include disj in
private theorem component [Fintype C] {y : E → ZMod (p.q ^ n)} {ys : C → E → ZMod (p.q ^ n)}
    (hs : IsSplit (fun i x => V.Knows p.q x (w i)) y ys) (i : C) {f : Plane → ℝ}
    (hy : V.Knows p.q y f) (hf : ∀ P ∈ inside i, h P ≤ f P) :
    V.Knows p.q (ys i) h := by
  rw [← hs.sum_eq] at hy
  apply hy.recover hs.held
  intro P
  by_cases hP : P ∈ inside i
  · exact Or.inr ⟨hf P hP, fun j hj => (geo.wall P).trans
      (wbig j P fun hP' => hj (disj j i P hP' hP))⟩
  · exact Or.inl ((geo.wall P).trans (wbig i P hP))
variable [NeZero p.q]
variable (wpos : ∀ i P, 0 ≤ w i P)
include wpos
private theorem mul_pad {src dst : C} (fast : p.a ≤ time dst - time src)
    {x a : E → ZMod (p.q ^ n)} (hx : V.Knows p.q x (w src)) (ha : V.Knows p.q a u)
    (hrevealed : V.Knows p.q a (fun Q => p.V * Q 0)) :
    V.Knows p.q (a * x) ((inside dst).indicator h) := by
  rw [mul_comm]
  refine hx.mul (ha.sup hrevealed) ?_
  intro P Q
  have haQ : h Q ≤ max (u Q) (p.V * Q 0) := (geo.letter Q).trans (le_max_left _ _)
  by_cases hout : P + Q ∈ inside dst
  · rw [Set.indicator_of_mem hout]
    by_cases hin : P ∈ inside src
    · exact (geo.slow src dst fast P Q hin hout).trans (le_add_of_nonneg_left (wpos src P))
    · exact (geo.add P Q).trans (add_le_add ((geo.wall P).trans (wbig src P hin)) haQ)
  · rw [Set.indicator_of_notMem hout]
    exact add_nonneg (wpos src P) ((geo.nonneg Q).trans haQ)
variable [Fintype C] [DecidableEq C]
    {operand : Letter p.B → E → ZMod (p.q ^ n)}
    (hu : ∀ l, V.Knows p.q (operand l) u)
    (hr : ∀ j, V.Knows p.q (operand (.pad j)) (fun Q => p.V * Q 0))
include disj hu hr
private theorem run_free {x y : C → E → ZMod (p.q ^ n)} {e : Expr C (Letter p.B)}
    (run : Run (fun i x => V.Knows p.q x (w i)) operand e x y)
    (walls : ∀ i, V.Knows p.q (x i) (w i))
    (start : (∀ i, V.Knows p.q (x i) h) ∨
      e.Forces (fun dst src l => l.isPad ∧ p.a ≤ time dst - time src)) :
    ∀ i, V.Knows p.q (y i) h := by
  induction run with
  | diag z keep x =>
    intro i
    rcases start with all | force
    · exact (all i).zsmul _
    · simp only [show z = 0 from force, ite_self, zero_smul]
      exact .zero
  | @block dst src l x ys hs =>
    intro i
    rw [Pi.single_apply]
    split
    · rcases start with all | force
      · have hm : V.Knows p.q (operand l * x src) h :=
          ((hu l).weaken geo.letter).mul (all src) geo.add
        exact component geo wbig disj hs dst hm (fun _ _ => le_rfl)
      · obtain ⟨⟨j, rfl⟩, fast⟩ := force
        exact component geo wbig disj hs dst
          (mul_pad geo wbig wpos fast (walls src) (hu _) (hr j))
          (fun _ hP => by rw [Set.indicator_of_mem hP])
    · exact .zero
  | add _ _ ihf ig =>
    intro i
    exact (ihf walls (start.imp_right And.left) i).add
      (ig walls (start.imp_right And.right) i)
  | mul _ hg ihf ig =>
    apply ihf (hg.held walls (fun _ => .zero)
      (fun _ _ _ => View.Knows.add) (fun _ z _ hx => hx.zsmul z))
    rcases start with all | force
    · exact .inl (ig walls (.inl all))
    · rcases force with hf | hg
      · exact .inr hf
      · exact .inl (ig walls (.inr hg))
theorem peel_trace (horiz : ∀ P : Plane, P 0 ≤ p.Z * ‖P‖)
    {e : Expr C (Letter p.B)} {anchor r : E → ZMod (p.q ^ n)}
    (force : e.Forces (fun dst src l => l.isPad ∧ p.a ≤ time dst - time src))
    (trace : Trace (fun i x => V.Knows p.q x (w i)) operand anchor e ends r) :
    V.Knows p.q r (fun P => max (P 0) 0) := by
  obtain ⟨x, y, init, run, rfl⟩ := trace
  refine .sum fun i hi => ?_
  have confined := run.held init.held (fun _ => .zero)
    (fun _ _ _ => View.Knows.add) (fun _ z _ hx => hx.zsmul z)
  have free := run_free geo wbig disj wpos hu hr run init.held (.inr force) i
  apply (free.sup (confined i)).weaken_pos
  intro P
  refine max_le_max ?_ le_rfl
  by_cases hP : P ∈ inside i
  · exact (geo.read i hi P hP).trans (le_max_left _ _)
  · exact (horiz P).trans ((wbig i P hP).trans (le_max_right _ _))
end PeelGeom
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Profile ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
public structure Profile extends PL where
  homog : toPL.Homog
  nonneg : 0 ≤ toPL
namespace Profile
lemma toPL_injective : Function.Injective toPL := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl
public instance : FunLike Profile Plane ℝ where
  coe f := f.toPL
  coe_injective := DFunLike.coe_injective.comp toPL_injective
variable (f g : Profile) (p : Plane)
lemma ext {f g : Profile} (h : ∀ p, f p = g p) : f = g := DFunLike.ext _ _ h
lemma continuous : Continuous f := f.toPL.continuous
public instance : ContinuousMapClass Profile Plane ℝ where
  map_continuous := continuous
@[simp] lemma toPL_apply : f.toPL p = f p := rfl
lemma apply_nonneg : 0 ≤ f p := f.nonneg p
@[simp]
lemma apply_zero : f 0 = 0 := f.homog.apply_zero
lemma apply_smul {a : ℝ} (ha : 0 ≤ a) (p : Plane) :
    f (a • p) = a * f p := f.homog _ ha _
public instance : Zero Profile where
  zero := ⟨0, PL.homog_zero, le_rfl⟩
@[simp] lemma toPL_zero : (0 : Profile).toPL = 0 := rfl
@[simp] lemma zero_apply : (0 : Profile) p = 0 := rfl
public instance : Max Profile where
  max f g := ⟨f.toPL ⊔ g.toPL, f.homog.sup g.homog, le_sup_of_le_left f.nonneg⟩
public instance : Min Profile where
  min f g := ⟨f.toPL ⊓ g.toPL, f.homog.inf g.homog, le_inf f.nonneg g.nonneg⟩
public instance : LE Profile := ⟨fun f g => ∀ p, f p ≤ g p⟩
public instance : LT Profile := ⟨fun f g => f.toPL < g.toPL⟩
public instance : DistribLattice Profile :=
  Function.Injective.distribLattice toPL toPL_injective
    Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)
lemma le_def {f g : Profile} : f ≤ g ↔ ∀ p, f p ≤ g p := .rfl
lemma zero_le : 0 ≤ f := f.nonneg
public instance : OrderBot Profile where
  bot := 0
  bot_le := zero_le
@[simp] lemma bot_eq_zero : (⊥ : Profile) = 0 := rfl
@[simp] lemma toPL_sup : (f ⊔ g).toPL = f.toPL ⊔ g.toPL := rfl
@[simp] lemma toPL_inf : (f ⊓ g).toPL = f.toPL ⊓ g.toPL := rfl
@[simp] lemma sup_apply : (f ⊔ g) p = max (f p) (g p) := rfl
@[simp] lemma inf_apply : (f ⊓ g) p = min (f p) (g p) := rfl
@[simp]
lemma finset_inf'_apply {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (F : ι → Profile) (p : Plane) :
    (s.inf' hs F) p = s.inf' hs (fun i => F i p) :=
  map_finset_inf' (⟨fun f => f p, fun _ _ => rfl⟩ : InfHom Profile ℝ) hs F
public instance : Add Profile where
  add f g := ⟨f.toPL + g.toPL, f.homog.add g.homog, fun p =>
    add_nonneg (f.apply_nonneg p) (g.apply_nonneg p)⟩
@[simp] lemma toPL_add : (f + g).toPL = f.toPL + g.toPL := rfl
@[simp] lemma add_apply : (f + g) p = f p + g p := rfl
public def scale (a : ℝ) (f : Profile) : Profile :=
  ⟨max a 0 • f.toPL, f.homog.smul _, fun p =>
    mul_nonneg (le_max_right a 0) (f.apply_nonneg p)⟩
lemma toPL_scale (a : ℝ) : (f.scale a).toPL = max a 0 • f.toPL := rfl
lemma scale_apply {a : ℝ} (ha : 0 ≤ a) (p : Plane) :
    f.scale a p = a * f p := by
  change max a 0 * f p = _
  rw [max_eq_left ha]
@[simp] lemma scale_one : f.scale 1 = f := by
  apply Profile.ext; intro _; rw [scale_apply _ zero_le_one, one_mul]
@[simp] lemma scale_zero : f.scale 0 = 0 := by
  apply Profile.ext; intro _; rw [scale_apply _ le_rfl, zero_mul, zero_apply]
end Profile
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Basic ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure Fan (n : ℕ) where
  x : Plane
  y : Plane
  x_ne_zero : x ≠ 0
  diff_ne (r : ℝ) : y - r • x ≠ 0
  cut : Fin (n+1) → ℝ
  mono : Monotone cut
namespace Fan
variable {n : ℕ} (f : Fan n)
public inductive Bin (n : ℕ) where
  | back | low | mid (i : Fin n) | high
  deriving DecidableEq, Inhabited
namespace Bin
public def rank : Bin n → ℕ
  | back => 0
  | low => 1
  | mid i => i.val + 2
  | high => n + 2
lemma rank_lt (i : Bin n) : i.rank < n + 3 := by
  cases i <;> simp [rank]
lemma rank_injective : Function.Injective (Bin.rank (n := n)) := by
  intro i j
  cases i <;> cases j <;> simp [rank] <;> omega
lemma exists_rank (k : ℕ) (hk : k < n + 3) :
    ∃ i : Bin n, i.rank = k := by
  match k with
  | 0 => exact ⟨.back, rfl⟩
  | 1 => exact ⟨.low, rfl⟩
  | k + 2 =>
    by_cases h : k < n
    · exact ⟨.mid ⟨k,h⟩, rfl⟩
    · exact ⟨.high, by rw [rank]; omega⟩
public def equiv : Bin n ≃ Fin (n+3) :=
  Equiv.ofBijective (fun i => ⟨i.rank, i.rank_lt⟩) (by
    constructor
    · intro _ _ e; exact rank_injective (congrArg Fin.val e)
    · rintro ⟨k,hk⟩; obtain ⟨i,rfl⟩ := exists_rank k hk; exact ⟨i,rfl⟩)
public instance : Fintype (Bin n) := Fintype.ofEquiv _ equiv.symm
@[simp]
theorem card : Fintype.card (Bin n) = n+3 := by
  rw [Fintype.card_congr equiv, Fintype.card_fin]
end Bin
public def inside : Bin n → Set Plane
  | .back => {P | ⟪f.x, P⟫ < 0}
  | .low => {P | 0 < ⟪f.x, P⟫ ∧ ⟪f.y, P⟫ < f.cut 0 * ⟪f.x, P⟫}
  | .mid i => {P | 0 < ⟪f.x, P⟫ ∧ f.cut i.castSucc * ⟪f.x, P⟫ < ⟪f.y, P⟫ ∧
                     ⟪f.y, P⟫ < f.cut i.succ * ⟪f.x, P⟫}
  | .high => {P | 0 < ⟪f.x, P⟫ ∧ f.cut (Fin.last _) * ⟪f.x, P⟫ < ⟪f.y, P⟫}
public def cover : Bin n → Set Plane
  | .back => {P | ⟪f.x, P⟫ ≤ 0}
  | .low => {P | 0 ≤ ⟪f.x, P⟫ ∧ ⟪f.y, P⟫ ≤ f.cut 0 * ⟪f.x, P⟫}
  | .mid i => {P | 0 ≤ ⟪f.x, P⟫ ∧ f.cut i.castSucc * ⟪f.x, P⟫ ≤ ⟪f.y, P⟫ ∧
                     ⟪f.y, P⟫ ≤ f.cut i.succ * ⟪f.x, P⟫}
  | .high => {P | 0 ≤ ⟪f.x, P⟫ ∧ f.cut (Fin.last _) * ⟪f.x, P⟫ ≤ ⟪f.y, P⟫}
end Fan
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
variable {n : ℕ} (f : Fan n)
public def normal (j : Fin (n + 1)) : Plane :=
  f.y - f.cut j • f.x
lemma normal_ne_zero (j : Fin (n + 1)) : f.normal j ≠ 0 :=
  f.diff_ne _
public def sides : Bin n → Finset Plane
  | .back => {-f.x}
  | .low => {f.x, -f.normal 0}
  | .mid i => {f.x, f.normal i.castSucc, -f.normal i.succ}
  | .high => {f.x, f.normal (Fin.last _)}
lemma side_ne_zero {i : Bin n} {v : Plane} (hv : v ∈ f.sides i) : v ≠ 0 := by
  intro h
  subst v
  cases i <;> simp [sides, eq_comm (a := (0 : Plane)), f.x_ne_zero, normal_ne_zero] at hv
lemma card_sides (i : Bin n) : (f.sides i).card ≤ 3 := by
  have h (a b : Plane) : ({a, b} : Finset Plane).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  cases i
  · simp [sides]
  · exact (h ..).trans (by decide)
  · exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ (h ..))
  · exact (h ..).trans (by decide)
lemma mem_inside_iff {i : Bin n} {P : Plane} :
    P ∈ f.inside i ↔ ∀ v ∈ f.sides i, 0 < ⟪v, P⟫ := by
  cases i <;>
    simp [inside, sides, normal, inner_sub_left, real_inner_smul_left]
lemma mem_cover_iff {i : Bin n} {P : Plane} :
    P ∈ f.cover i ↔ ∀ v ∈ f.sides i, 0 ≤ ⟪v, P⟫ := by
  cases i <;>
    simp [cover, sides, normal, inner_sub_left, real_inner_smul_left]
lemma inside_subset_cover (i : Bin n) : f.inside i ⊆ f.cover i :=
  fun _ hi => f.mem_cover_iff.mpr fun v hv => (f.mem_inside_iff.mp hi v hv).le
public inductive Search (f : Fan n) : Finset Plane → ℕ → Prop where
  | leaf {path d} (i : Bin n) (h : f.sides i ⊆ path) : Search f path d
  | branch {path d} (v : Plane) (v0 : v ≠ 0)
      (plus : Search f (insert v path) d)
      (minus : Search f (insert (-v) path) d) :
      Search f path (d + 1)
private lemma front_leaf {d a : ℕ} (ha : a ≤ n + 1) (path : Finset Plane)
    (hx : f.x ∈ path)
    (lo : ∀ j : Fin (n + 1), a = j.val + 1 → f.normal j ∈ path)
    (hi : ∀ j : Fin (n + 1), a = j.val → -f.normal j ∈ path) :
    f.Search path d := by
  match a with
  | 0 =>
    apply Search.leaf .low
    simpa [sides, Finset.insert_subset_iff, hx] using hi 0 rfl
  | a + 1 =>
    obtain ha | rfl := lt_or_eq_of_le (Nat.le_of_succ_le_succ ha)
    · let i : Fin n := ⟨a, ha⟩
      apply Search.leaf (.mid i)
      simp [sides, Finset.insert_subset_iff, hx, lo i.castSucc rfl, hi i.succ rfl]
    · apply Search.leaf .high
      simp [sides, Finset.insert_subset_iff, hx, lo (Fin.last _) rfl]
private lemma front_search {d a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (size : b < a + 2 ^ d) (path : Finset Plane) (hx : f.x ∈ path)
    (lo : ∀ j : Fin (n + 1), a = j.val + 1 → f.normal j ∈ path)
    (hi : ∀ j : Fin (n + 1), b = j.val → -f.normal j ∈ path) :
    f.Search path d := by
  induction d generalizing a b path with
  | zero =>
    have e : a = b := by rw [pow_zero] at size; omega
    subst b
    exact f.front_leaf hb path hx lo hi
  | succ d ih =>
    rcases hab.eq_or_lt with rfl | hab
    · exact f.front_leaf hb path hx lo hi
    let j : Fin (n + 1) := ⟨(a + b) / 2, by omega⟩
    rw [pow_succ] at size
    have : j.val = (a + b) / 2 := rfl
    apply Search.branch (f.normal j) (f.normal_ne_zero j)
    · refine ih (a := j.val + 1) (by omega) hb (by omega) _ (Finset.mem_insert_of_mem hx)
        ?_ (fun l h => Finset.mem_insert_of_mem (hi l h))
      intro l hl
      rw [show l = j by omega]
      exact Finset.mem_insert_self ..
    · refine ih (a := a) (b := j.val) (by omega) (by omega) (by omega) _
        (Finset.mem_insert_of_mem hx) (fun l h => Finset.mem_insert_of_mem (lo l h)) ?_
      intro l hl
      rw [show l = j by omega]
      exact Finset.mem_insert_self ..
lemma search (d : ℕ) (hd : n + 2 ≤ 2 ^ d) : f.Search ∅ (d + 1) := by
  apply Search.branch f.x f.x_ne_zero
  · refine f.front_search (Nat.zero_le (n + 1)) le_rfl (by omega) _ (by simp) ?_ ?_ <;>
      intros <;> omega
  · exact .leaf .back (by simp [sides])
lemma covering (P : Plane) : ∃ i, P ∈ f.cover i := by
  suffices ∀ path d, f.Search path d → (∀ v ∈ path, 0 ≤ ⟪v, P⟫) → ∃ i, P ∈ f.cover i by
    exact this _ _ (f.search (n + 2) (Nat.lt_two_pow_self.le)) (by simp)
  intro path d h
  induction h with
  | leaf i hi =>
    exact fun h => ⟨i, f.mem_cover_iff.mpr fun v hv => h v (hi hv)⟩
  | branch v _ _ _ plus minus =>
    intro h
    rcases le_total 0 ⟪v, P⟫ with h' | h'
    · exact plus (by simpa [h'] using h)
    · exact minus (by simpa [h'] using h)
lemma unique {P : Plane} {i j : Bin n} (hi : P ∈ f.inside i) (hj : P ∈ f.cover j) :
    i = j := by
  by_cases bi : i = .back
  · subst i
    have hz : ⟪f.x, P⟫ < 0 := hi
    cases j
    · rfl
    all_goals simp only [cover, Set.mem_ofPred_eq] at hj
    all_goals exact (not_lt_of_ge hj.1 hz).elim
  have hz : 0 < ⟪f.x, P⟫ := by
    cases i
    · exact (bi rfl).elim
    all_goals simp only [inside, Set.mem_ofPred_eq] at hi
    all_goals exact hi.1
  have bj : j ≠ .back := by
    rintro rfl
    exact not_lt_of_ge (show ⟪f.x, P⟫ ≤ 0 from hj) hz
  have m {a b : Fin (n + 1)} (h : a ≤ b) :
      f.cut a * ⟪f.x, P⟫ ≤ f.cut b * ⟪f.x, P⟫ :=
    mul_le_mul_of_nonneg_right (f.mono h) hz.le
  cases i
  · contradiction
  all_goals cases j
  all_goals try exact (bj rfl).elim
  all_goals simp only [inside, cover, Set.mem_ofPred_eq] at hi hj
  · rfl
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2.1)).elim
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2)).elim
  · exact (hi.2.1.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · rename_i i j
    rcases lt_trichotomy i j with h | h | h
    · exact (hi.2.2.not_ge ((m (a := i.succ) (b := j.castSucc) h).trans hj.2.1)).elim
    · rw [h]
    · exact (hi.2.1.not_ge (hj.2.2.trans (m (b := i.castSucc) (a := j.succ) h))).elim
  · exact (hi.2.2.not_ge ((m (Fin.le_last _)).trans hj.2)).elim
  · exact (hi.2.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · exact (hi.2.not_ge (hj.2.2.trans (m (Fin.le_last _)))).elim
  · rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Spectral ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
variable {n : ℕ} (f : Fan n) {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
private lemma decompose_aux {path : Finset Plane} {d : ℕ} (h : f.Search path d)
    (a : Module.End k A)
    (ha : ∀ j x, A.spec j (a x) ⊆ A.spec j x ∩ {P | ∀ v ∈ path, 0 ≤ P.coord v}) :
    ∃ p : Bin n → Module.End k A,
      (∀ x, (∑ i, p i x) = a x) ∧
      ∀ i j x, A.spec j (p i x) ⊆ A.spec j x ∩ {P | ∀ v ∈ f.sides i, 0 ≤ P.coord v} := by
  induction h generalizing a with
  | leaf i hi =>
    refine ⟨fun b => if b = i then a else 0, ?_, ?_⟩
    · intro x
      simp [apply_ite (fun l : Module.End k A => l x)]
    intro b j x
    dsimp only
    split
    next e =>
      subst b
      intro P hp
      exact ⟨(ha j x hp).1, fun v hv => (ha j x hp).2 v (hi hv)⟩
    · simp
  | branch v _ _ _ plus minus =>
    obtain ⟨L, R, hLR, hL, hR⟩ := A.split v 0
    obtain ⟨p, hp, hp'⟩ := minus (L.comp a) (by
      intro j x P hp
      obtain ⟨hp0, hc⟩ := hL j (a x) hp
      refine ⟨(ha j x hp0).1, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with eq | hw
      · rw [eq, Momentum.coord_neg]
        simpa using hc
      · exact (ha j x hp0).2 w hw)
    obtain ⟨q, hq, hq'⟩ := plus (R.comp a) (by
      intro j x P hp
      obtain ⟨hp0, hc⟩ := hR j (a x) hp
      refine ⟨(ha j x hp0).1, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with eq | hw
      · rw [eq]; exact hc
      · exact (ha j x hp0).2 w hw)
    refine ⟨fun i => p i + q i, ?_, ?_⟩
    · intro x
      simpa only [LinearMap.add_apply, Finset.sum_add_distrib, hp, hq,
        LinearMap.comp_apply] using hLR (a x)
    · intro i j x
      exact (A.spec_add j (p i x) (q i x)).trans (Set.union_subset (hp' ..) (hq' ..))
theorem decompose :
    ∃ p : Bin n → Module.End k A,
      (∀ x, (∑ i, p i x) = x) ∧
      ∀ i j x, A.spec j (p i x) ⊆ A.spec j x ∩ {P | ∀ v ∈ f.sides i, 0 ≤ P.coord v} :=
  decompose_aux f A (f.search (n + 2) (Nat.lt_two_pow_self.le)) LinearMap.id (by simp)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.Cover ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace
public def FrobCover (q : ℕ) (f : Plane → ℝ) (v : Plane) (A : ℝ) : Prop :=
  ∀ P, A < ⟪v, P⟫_ℝ →
    ∃ n : ℕ, ⟪v, ((q : ℝ) ^ n)⁻¹ • P⟫_ℝ ≤ f (((q : ℝ) ^ n)⁻¹ • P)
lemma FrobCover.mono {q : ℕ} {f g : Plane → ℝ} {v : Plane} {A : ℝ}
    (h : FrobCover q f v A) (hfg : ∀ P, f P ≤ g P) :
    FrobCover q g v A := by
  intro P hP
  obtain ⟨n, hn⟩ := h P hP
  exact ⟨n, hn.trans (hfg _)⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Data ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
public structure MirrorData (T : ℝ) (K₀ K₁ S : Finset Plane) : Prop where
  one_le : 1 ≤ T
  origin : 0 ∈ K₀
  subset : K₀ ⊆ K₁
  upper : ∀ x ∈ K₀, 0 ≤ x 1
  zero_cone : ∀ P : Plane, 0 < P 0 → P 1 ≤ -P 0 → ∀ x ∈ K₀, ⟪P,x⟫ ≤ 0
  same_support : ∀ P : Plane, 0 < P 0 → -T * P 0 ≤ P 1 → ∀ x ∈ K₁, ∃ y ∈ K₀, ⟪P,x⟫ ≤ ⟪P,y⟫
  shared : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  axis : ∃ a b : ℝ, a ≤ -T ∧ T ≤ b ∧ !₂[a,0] ∈ S ∧ !₂[b,0] ∈ S ∧
    ∀ x ∈ K₀, x 0 ∈ Set.Icc a b
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Batch ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {q : ℕ} {E : Type}
public structure IsProbe (f : PL) : Prop where
  nonneg : ∀ P, 0 ≤ f P
  bounded : ∃ c, ∀ P, f P ≤ c
  vanishes : ∀ᶠ P in 𝓝 0, f P = 0
theorem IsProbe.zero {f : PL} (hf : IsProbe f) : f 0 = 0 :=
  hf.vanishes.self_of_nhds
theorem IsProbe.smul {f : PL} (hf : IsProbe f) {r : ℝ} (hr : 0 ≤ r) : IsProbe (r • f) where
  nonneg P := mul_nonneg hr (hf.nonneg P)
  bounded := hf.bounded.elim fun c hc ↦
    ⟨r * c, fun P ↦ mul_le_mul_of_nonneg_left (hc P) hr⟩
  vanishes := hf.vanishes.mono fun _ h ↦ mul_eq_zero_of_right _ h
public abbrev Batch (q : ℕ) (E : Type) := Set ((E → ZMod q) × PL)
public def singleBand {i : Type} (x : E → i → ZMod q) (f : PL) : Batch q E :=
  Set.range fun a ↦ ((fun e ↦ x e a), f)
theorem singleBand_mem {i : Type} (x : E → i → ZMod q) (f : PL) (a : i) :
    ((fun e ↦ x e a), f) ∈ singleBand x f := Set.mem_range_self a
public structure Good (X : Batch q E) : Prop where
  finite : X.Finite
  probes : ∀ z ∈ X, IsProbe z.2
namespace Good
theorem empty : Good (∅ : Batch q E) :=
  ⟨Set.finite_empty, by simp⟩
theorem insert {X : Batch q E} (hX : Good X) (z : (E → ZMod q) × PL)
    (hz : IsProbe z.2) : Good (insert z X) :=
  ⟨hX.finite.insert z, Set.forall_mem_insert.mpr ⟨hz, hX.probes⟩⟩
theorem union {X Y : Batch q E} (hX : Good X) (hY : Good Y) : Good (X ∪ Y) :=
  ⟨hX.finite.union hY.finite, fun z hz ↦ hz.elim (hX.probes z) (hY.probes z)⟩
theorem subset {X Y : Batch q E} (hX : Good X) (h : Y ⊆ X) : Good Y :=
  ⟨hX.finite.subset h, fun z hz ↦ hX.probes z (h hz)⟩
theorem singleBand {i : Type} [Finite i] (x : E → i → ZMod q)
    {f : PL} (hf : IsProbe f) : Good (singleBand x f) :=
  ⟨Set.finite_range _, by rintro _ ⟨a, rfl⟩; exact hf⟩
end Good
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonTaper ===
section
open Filter MeasureTheory Set OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
noncomputable section
variable {ρ : Plane → ℝ}
private theorem exists_bound
    (hρ : ∀ (a : ℝ), 0 ≤ a → ∀ X, ρ (a • X) = a * ρ X)
    (hc : Continuous ρ) (hp : ∀ X, X ≠ 0 → 0 < ρ X) (v : Plane) :
    ∃ C > 0, ∀ X, ⟪v, X⟫_ℝ ≤ C * ρ X := by
  have h0 : ρ 0 = 0 := by simpa using hρ 0 le_rfl 0
  have hs (X) (hX : X ∈ Metric.sphere 0 1) : 0 < ρ X := by
    apply hp
    rintro rfl
    simp at hX
  obtain ⟨M, hM⟩ := (isCompact_sphere 0 1).bddAbove_image
    (f := fun X => ⟪v, X⟫_ℝ / ρ X)
    ((continuous_const.inner continuous_id).continuousOn.div
      hc.continuousOn (fun X hX => (hs X hX).ne'))
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right ..), fun X => ?_⟩
  by_cases h : X = 0
  · simp [h, h0]
  let a := ‖X‖⁻¹
  have ha : 0 < a := inv_pos_of_pos (norm_pos_iff.mpr h)
  have hX : a • X ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  have H : ⟪v, a • X⟫_ℝ / ρ (a • X) ≤ M := hM ⟨_, hX, rfl⟩
  have h' := (div_le_iff₀ (hs _ hX)).mp (H.trans (le_max_left M 1))
  rw [real_inner_smul_right, hρ a ha.le, mul_left_comm] at h'
  exact le_of_mul_le_mul_left h' ha
private theorem exists_on_shell
    (hρ : ∀ (a : ℝ), 0 ≤ a → ∀ X, ρ (a • X) = a * ρ X)
    {q : ℝ} (hq : 1 < q) (X) (hX : 1 ≤ ρ X) :
    ∃ n : ℕ, ρ ((q ^ n)⁻¹ • X) ∈ Icc 1 q := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hX hq
  have hp := pow_pos (zero_lt_one.trans hq) n
  use n
  rw [hρ _ (inv_nonneg.mpr hp.le)]
  constructor
  · rwa [le_inv_mul_iff₀ hp, mul_one]
  · rw [inv_mul_le_iff₀ hp, ← pow_succ]
    exact hhi.le
variable {M q : ℝ}
private def distShell (q y : ℝ) : ℝ := max 0 (max (1 - y) (y - q))
private theorem distShell_pos {y : ℝ} (hy : y ∉ Icc 1 q) :
    0 < distShell q y := by
  apply lt_max_of_lt_right
  contrapose! hy
  rw [max_le_iff, sub_nonpos, sub_nonpos] at hy
  exact hy
private def tapered (q M : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  max 0 (min (M - (2 * M + n) * distShell q y) (x + 1 / (n + 1)))
private theorem tapered_le (hM : 0 ≤ M) (n : ℕ) (x y : ℝ) :
    tapered q M n x y ≤ M :=
  max_le hM (min_le_of_left_le
    (sub_le_self _ (mul_nonneg (by positivity) (le_max_left ..))))
private theorem tapered_inside (n : ℕ) {x y : ℝ}
    (hy : y ∈ Icc 1 q) (hx : x ≤ M - 1) :
    tapered q M n x y = max 0 (x + 1 / (n + 1)) := by
  have hd : distShell q y = 0 :=
    max_eq_left (max_le (sub_nonpos.mpr hy.1) (sub_nonpos.mpr hy.2))
  rw [tapered, hd, mul_zero, sub_zero, min_eq_right]
  exact (add_le_add hx (div_le_self (by norm_num) (by simp))).trans (sub_add_cancel ..).le
private theorem tapered_small (hM : 0 ≤ M) (n : ℕ) {x y : ℝ} (hy : y ≤ 1 / 2) :
    tapered q M n x y = 0 := by
  apply max_eq_left
  apply min_le_of_left_le
  rw [sub_nonpos]
  calc
    M = 2 * M * (1 / 2) := by ring
    _ ≤ (2 * M + n) * distShell q y := by
      apply mul_le_mul _ _ (by norm_num) (by positivity)
      · simp
      · exact le_max_of_le_right (le_max_of_le_left (by linarith))
private theorem tapered_outside {x y : ℝ} (hy : y ∉ Icc 1 q) :
    ∀ᶠ n : ℕ in atTop, tapered q M n x y = 0 := by
  have ht : Tendsto (fun n : ℕ => 2 * M + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (M / distShell q y))] with n hn
  exact max_eq_left <| min_le_of_left_le <| sub_nonpos.mpr <|
    (div_le_iff₀ (distShell_pos hy)).mp hn
private theorem tendsto_deficit
    (v : Plane) (hρ : Measurable ρ) (hM : 0 ≤ M)
    (hb : ∀ X, ρ X ∈ Icc 1 q → ⟪v, X⟫_ℝ ≤ M - 1)
    {g : Plane → ℝ} (hgn : 0 ≤ g) (hg : Measurable g)
    {μ : Measure Plane} (hμ : μ (ρ ⁻¹' Ioi (1 / 2)) < ⊤)
    (f : ℕ → Plane → ℝ) (hf : ∀ n, Measurable (f n))
    (hf_eq : ∀ n X, f n X = tapered q M n ⟪v, X⟫_ℝ (ρ X)) :
    Tendsto (fun n => ∫ X, max 0 (f n X - g X) ∂μ) atTop
      (𝓝 (∫ X in ρ ⁻¹' Icc 1 q, max 0 (⟪v, X⟫_ℝ - g X) ∂μ)) := by
  rw [← integral_indicator (hρ measurableSet_Icc)]
  apply tendsto_integral_of_dominated_convergence
    ((ρ ⁻¹' Ioi (1 / 2)).indicator fun _ => M)
  · exact fun n => (measurable_const.max ((hf n).sub hg)).aestronglyMeasurable
  · rw [integrable_indicator_iff (hρ measurableSet_Ioi)]
    exact integrableOn_const hμ.ne
  · refine fun n => Eventually.of_forall fun X => ?_
    rw [Real.norm_of_nonneg (le_max_left ..), hf_eq]
    by_cases h : X ∈ ρ ⁻¹' Ioi (1 / 2)
    · rw [indicator_of_mem h]
      exact max_le hM ((sub_le_self _ (hgn X)).trans (tapered_le hM ..))
    · rw [indicator_of_notMem h, tapered_small hM _ (not_lt.mp h)]
      exact max_le le_rfl (sub_le_self 0 (hgn X))
  · refine Eventually.of_forall fun X => ?_
    by_cases h : X ∈ ρ ⁻¹' Icc 1 q
    · rw [indicator_of_mem h]
      have hx : Tendsto (fun n : ℕ => ⟪v, X⟫_ℝ + 1 / (n + 1)) atTop
          (𝓝 ⟪v, X⟫_ℝ) := by
        simpa only [add_zero] using
          tendsto_const_nhds (x := ⟪v, X⟫_ℝ) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
      apply (tendsto_const_nhds.max (hx.sub tendsto_const_nhds)).congr
      intro n
      rw [hf_eq, tapered_inside _ h (hb X h), ← max_sub_sub_right, ← max_assoc,
        max_eq_left (sub_le_self 0 (hgn X))]
    · rw [indicator_of_notMem h]
      exact tendsto_const_nhds.congr' <| by
        filter_upwards [tapered_outside (M := M) (x := ⟪v, X⟫_ℝ) h] with n hn
        rw [hf_eq, hn, max_eq_left (sub_le_self 0 (hgn X))]
end
theorem le_shell_of_le_probe
    {q : ℕ} (hq : (1 : ℝ) < q)
    {ρ : PL} (hρ : ρ.Homog) (hp : ∀ X, X ≠ 0 → 0 < ρ X)
    {μ : Measure Plane} (hμ : ∀ U ∈ 𝓝 (0 : Plane), μ Uᶜ < ⊤)
    (v : Plane)
    {g : Plane → ℝ} (hgn : 0 ≤ g) (hg : Measurable g)
    {s t k : ℝ}
    (H : ∀ (f : PL), 0 ≤ f → (∀ᶠ X in 𝓝 0, f X = 0) → (∃ M, ∀ X, f X ≤ M) →
        ∀ δ > 0, ∀ A > 0, FrobCover q (fun X => f X - δ) v A →
        s ≤ t + k * ∫ X, max 0 (f X - g X) ∂μ) :
    s ≤ t + k * ∫ X in ρ ⁻¹' Icc 1 q, max 0 (⟪v, X⟫_ℝ - g X) ∂μ := by
  obtain ⟨A, hA, hAv⟩ := exists_bound hρ ρ.continuous hp v
  let M : ℝ := A * q + 1
  have hM : 0 ≤ M := by unfold M; positivity
  have hb (X) (hX : ρ X ∈ Icc 1 (q : ℝ)) : ⟪v, X⟫_ℝ ≤ M - 1 := by
    rw [show M - 1 = A * q from add_sub_cancel_right ..]
    exact (hAv X).trans (mul_le_mul_of_nonneg_left hX.2 hA.le)
  let d := 0 ⊔ ((PL.const 1 - ρ) ⊔ (ρ - PL.const q))
  let f (n : ℕ) : PL := 0 ⊔ ((PL.const M - (2 * M + n) • d) ⊓ Pair.pl ⟨v, 1 / (n + 1)⟩)
  have hf (n : ℕ) (X) : f n X = tapered q M n ⟪v, X⟫_ℝ (ρ X) := rfl
  have h0 : ρ 0 = 0 := by simpa using hρ 0 le_rfl 0
  have hsmall : ρ ⁻¹' Iic (1 / 2) ∈ 𝓝 (0 : Plane) :=
    ρ.continuous.continuousAt (Iic_mem_nhds (by rw [h0]; norm_num))
  have hfinite : μ (ρ ⁻¹' Ioi (1 / 2)) < ⊤ := by
    rw [← compl_Iic, preimage_compl]
    exact hμ _ hsmall
  have ht := tendsto_deficit v ρ.continuous.measurable hM hb hgn hg hfinite (fun n => f n)
    (fun n => (f n).continuous.measurable) hf
  refine ge_of_tendsto' ((ht.const_mul k).const_add t) fun n => ?_
  apply H (f n) le_sup_left _ _ (1 / (n + 1)) (by positivity) A hA
  · intro X hX
    have hl : 1 ≤ ρ X := le_of_mul_le_mul_left (by simpa using hX.le.trans (hAv X)) hA
    obtain ⟨i, hi⟩ := exists_on_shell hρ hq X hl
    refine ⟨i, ?_⟩
    rw [le_sub_iff_add_le, hf, tapered_inside _ hi (hb _ hi)]
    exact le_max_right ..
  · filter_upwards [hsmall] with X hX
    rw [hf]
    exact tapered_small hM _ hX
  · exact ⟨M, fun X => (hf n X).le.trans (tapered_le hM ..)⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Depth ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
public structure Depth (q : ℕ) (E : Type) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra (ZMod q) A]
  [nontrivial : Nontrivial A]
  ι : (E → ZMod q) →ₐ[ZMod q] A
  Has : A → (Plane → ℝ) → Prop
  zero (f) : Has 0 f
  bottom (x) : Has x 0
  mono {x f g} : Has x f → (∀ P, g P ≤ f P) → Has x g
  sup {x f g} : Has x f → Has x g → Has x (fun P ↦ max (f P) (g P))
  add {x y f g} : Has x f → Has y g → Has (x + y) (fun P ↦ min (f P) (g P))
  smul {x f} : Has x f → ∀ c : ZMod q, Has (c • x) f
  mul {x y f g h} : Has x f → Has y g →
    (∀ U V, h (U + V) ≤ f U + g V) → Has (x * y) h
  pow {x f} : Has x f → ∀ j : ℕ, Has (x ^ (q ^ j)) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P))
  split {x f} : Has (ι x) f → ∀ g h : PL, (∀ P, min (g P) (h P) ≤ 0) →
    ∃ y, Has y (fun P ↦ f P + g P) ∧ Has (ι x - y) (fun P ↦ f P + h P)
namespace Depth
public noncomputable instance _inst_depth_ring {q : ℕ} {E : Type} (d : Depth q E) : CommRing d.A := d.ring
public noncomputable instance _inst_depth_alg {q : ℕ} {E : Type} (d : Depth q E) : Algebra (ZMod q) d.A := d.algebra
public noncomputable instance _inst_depth_nt {q : ℕ} {E : Type} (d : Depth q E) : Nontrivial d.A := d.nontrivial
variable {q : ℕ} {E : Type} {d : Depth q E}
public instance [Fact q.Prime] : CharP d.A q :=
  charP_of_injective_algebraMap (algebraMap (ZMod q) d.A).injective q
variable {x y : d.A} {f g h : Plane → ℝ}
namespace Has
theorem mono (v : d.Has x f) (h : ∀ P, g P ≤ f P) : d.Has x g := d.mono v h
theorem sup (v : d.Has x f) (w : d.Has x g) : d.Has x (fun P ↦ max (f P) (g P)) := d.sup v w
theorem nonneg (v : d.Has x f) : d.Has x (fun P ↦ max (f P) 0) := v.sup (d.bottom _)
theorem add (v : d.Has x f) (w : d.Has y g) : d.Has (x + y) (fun P ↦ min (f P) (g P)) :=
  d.add v w
theorem add_same (v : d.Has x f) (w : d.Has y f) : d.Has (x + y) f := by
  simpa only [min_self] using v.add w
theorem smul (v : d.Has x f) (c : ZMod q) : d.Has (c • x) f := d.smul v c
theorem neg (v : d.Has x f) : d.Has (-x) f := by simpa using v.smul (-1)
theorem sub (v : d.Has x f) (w : d.Has y g) : d.Has (x - y) (fun P ↦ min (f P) (g P)) := by
  simpa only [sub_eq_add_neg] using v.add w.neg
theorem sub_same (v : d.Has x f) (w : d.Has y f) : d.Has (x - y) f := by
  simpa only [min_self] using v.sub w
theorem mul (v : d.Has x f) (w : d.Has y g)
    (b : ∀ U V, h (U + V) ≤ f U + g V) : d.Has (x * y) h := d.mul v w b
theorem pow (v : d.Has x f) (j : ℕ) :
    d.Has (x ^ (q ^ j)) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P)) := d.pow v j
end Has
theorem sum {i : Type*} {s : Finset i} {x : i → d.A}
    (h : ∀ a ∈ s, d.Has (x a) f) : d.Has (∑ a ∈ s, x a) f :=
  Finset.sum_induction x (d.Has · f) (fun _ _ ↦ Has.add_same) (d.zero f) h
theorem cover_finset {i : Type*} {s : Finset i} {g : i → Plane → ℝ}
    (h : ∀ a ∈ s, d.Has x (g a))
    (hbound : ∀ P, 0 < f P → ∃ a ∈ s, f P ≤ g a P) : d.Has x f := by
  have : Nonempty {v // d.Has x v} := ⟨⟨_, d.bottom x⟩⟩
  have dir : Directed (· ≤ ·) (fun v : {v // d.Has x v} ↦ v.val) :=
    fun v w ↦ ⟨⟨_, v.2.sup w.2⟩, le_sup_left, le_sup_right⟩
  obtain ⟨v, hv⟩ := dir.finite_le (fun a : s ↦ ⟨_, h _ a.2⟩)
  refine v.2.nonneg.mono fun P ↦ ?_
  rcases le_or_gt (f P) 0 with hf | hf
  · exact le_max_of_le_right hf
  · obtain ⟨a, ha, hga⟩ := hbound P hf
    exact le_max_of_le_left (hga.trans (hv ⟨a, ha⟩ P))
end Depth
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Integrable ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
theorem IsProbe.integrable {f : PL} (hf : IsProbe f) : Integrable f radial := by
  obtain ⟨c, hc⟩ := hf.bounded
  refine (integrableOn_iff_integrable_of_support_subset Set.Subset.rfl).mp ?_
  refine .of_bound (radial_lt_top ?_) f.continuous.aestronglyMeasurable c
    (.of_forall fun P ↦ ?_)
  · exact hf.vanishes.mono fun _ h ↦ not_not.mpr h
  · simpa only [Real.norm_of_nonneg (hf.nonneg P)] using hc P
theorem IsProbe.integrable_deficit {f : PL} (hf : IsProbe f) {g : Plane → ℝ}
    (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P) :
    Integrable (fun P ↦ max (f P - g P) 0) radial :=
  hf.integrable.mono_nonneg
    ((f.continuous.measurable.sub hg).max measurable_const).aestronglyMeasurable
    (.of_forall fun _ ↦ le_max_right _ _)
    (.of_forall fun P ↦ max_le (sub_le_self _ (hg0 P)) (hf.nonneg P))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Tariff ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
open scoped RealInnerProductSpace
variable {E : Type}
public structure Tariff (q : ℕ) (T : View Plane E) where
  depth : Batch q E → Depth q E
  request {X : Batch q E} {x} {f : PL} : (x, f) ∈ X → (depth X).Has ((depth X).ι x) f
  holds (X) {V x} : T.center.Holds V x →
    (depth X).Has ((depth X).ι x) (fun P ↦ ⟪V, P⟫)
  persist {X Y x g} (h : X ⊆ Y) :
    (depth X).Has ((depth X).ι x) g → (depth Y).Has ((depth Y).ι x) g
  cost : Batch q E → ℝ
  empty : cost ∅ = 0
  mono {X Y} : Good Y → X ⊆ Y → cost X ≤ cost Y
  inc {X x f} {g : Plane → ℝ} : Good X → IsProbe f →
    Measurable g → (∀ P, 0 ≤ g P) →
    (depth X).Has ((depth X).ι x) g →
    cost (insert (x, f) X) ≤ cost X + ∫ P, max (f P - g P) 0 ∂radial
  convex {X f} (hX : Good X) (hf : IsProbe f) {i : Type} [Finite i] (x : E → i → ZMod q) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ cost (X ∪ singleBand x (t • f)))
namespace Tariff
variable {q : ℕ} {T : View Plane E} (D : Tariff q T)
theorem nonneg {X} (hX : Good X) : 0 ≤ D.cost X :=
  D.empty ▸ D.mono hX (Set.empty_subset X)
theorem inc_band {X f} {g : Plane → ℝ}
    (hX : Good X) (hf : IsProbe f)
    {i : Type} [Finite i] (x : E → i → ZMod q)
    (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ a, (D.depth X).Has ((D.depth X).ι (fun e ↦ x e a)) g) :
    D.cost (X ∪ singleBand x f) ≤
      D.cost X + Nat.card i * ∫ P, max (f P - g P) 0 ∂radial := by
  classical
  cases nonempty_fintype i
  let z : i → (E → ZMod q) × PL := fun a ↦ ((fun e ↦ x e a), f)
  let c := ∫ P, max (f P - g P) 0 ∂radial
  change D.cost (X ∪ Set.range z) ≤ D.cost X + Nat.card i * c
  suffices ∀ s : Finset i,
      D.cost (X ∪ z '' (s : Set i)) ≤ D.cost X + s.card * c by
    simpa [Nat.card_eq_fintype_card] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.union_insert,
      Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    have hgood : Good (X ∪ z '' (s : Set i)) :=
      hX.union ((Good.singleBand x hf).subset (Set.image_subset_range _ _))
    exact (D.inc hgood hf hg hg0 (D.persist Set.subset_union_left (hd a))).trans
      (add_le_add_left ih _)
theorem request_band {X f} {i : Type} (x : E → i → ZMod q)
    (h : singleBand x f ⊆ X) (a : i) :
    (D.depth X).Has ((D.depth X).ι (fun e ↦ x e a)) f :=
  D.request (h (singleBand_mem _ _ _))
end Tariff
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Bins ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
public def slope (P : Plane) : ℝ := P 1 / P 0
namespace Params
variable {q : ℕ} (p : Params q)
private theorem exists_count_fn (q : ℕ) :
    ∃ f : Params q → ℕ, ∀ p : Params q, f p = ⌈2 * p.U / p.wf⌉₊ :=
  ⟨fun p => ⌈2 * p.U / p.wf⌉₊, fun _ => rfl⟩
public def count : ℕ := (exists_count_fn q).choose p
theorem count_eq : p.count = ⌈2 * p.U / p.wf⌉₊ :=
  (exists_count_fn q).choose_spec p
public def mesh : ℝ := 2 * p.U / p.count
public def fan : Fan p.count where
  x := !₂[1, 0]
  y := !₂[0, 1]
  cut i := -p.U + p.mesh * (i : ℝ)
  mono _ _ h := by
    have : 0 ≤ p.mesh := div_nonneg (mul_nonneg (by norm_num) p.U_pos.le) (Nat.cast_nonneg _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) this)
  x_ne_zero := by
    intro h
    simpa using congrArg (fun P : Plane => P 0) h
  diff_ne r := by
    intro h
    simpa using congrArg (fun P : Plane => P 1) h
public def Bin := Fan.Bin p.count
public instance : Inhabited p.Bin := inferInstanceAs (Inhabited (Fan.Bin _))
public instance : Fintype p.Bin := inferInstanceAs (Fintype (Fan.Bin _))
variable {p}
namespace Bin
variable (i : p.Bin)
public def reg : Prop :=
  match i with
  | .mid _ => True
  | _ => False
public def lo : ℝ :=
  match i with
  | .mid j => p.fan.cut j.castSucc
  | _ => 0
public def hi : ℝ :=
  match i with
  | .mid j => p.fan.cut j.succ
  | _ => 0
public def I : Set ℝ := Set.Icc i.lo i.hi
public def sector : Set Plane := p.fan.inside i
public def AcceptX : Prop := i.reg ∧ i.hi ≤ -p.g
public def AcceptY : Prop := i.reg ∧ p.g ≤ i.lo
public def Retain (x y w : p.Bin) (n : ℕ) : Prop :=
  x.AcceptX ∧ y.AcceptY ∧ w.reg ∧
    ∃ a ∈ x.I, ∃ b ∈ y.I, ∃ c ∈ w.I, |(b - c) / (b - a) - 1 / n| ≤ p.chi
end Bin
end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.BinGeometry ===
section
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
variable {q : ℕ} (p : Params q)
theorem count_pos : 0 < p.count := by
  rw [count_eq]
  exact Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) p.U_pos) p.wf_pos)
theorem mesh_pos : 0 < p.mesh :=
  div_pos (mul_pos (by norm_num) p.U_pos) (Nat.cast_pos.mpr p.count_pos)
theorem mesh_le : p.mesh ≤ p.wf := by
  rw [mesh, div_le_iff₀ (Nat.cast_pos.mpr p.count_pos), mul_comm p.wf,
    ← div_le_iff₀ p.wf_pos]
  rw [count_eq]
  exact Nat.le_ceil _
theorem card_bin : Fintype.card p.Bin = p.count + 3 := Fan.Bin.card
theorem card_bin_le : (Fintype.card p.Bin : ℝ) ≤ p.B ^ 381 := by
  rw [p.card_bin, count_eq]
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h1 : (1 : ℝ) ≤ p.B ^ 380 := one_le_pow₀ hB1
  have hx : 2 * p.U / p.wf = 2 * p.B ^ 380 := by
    rw [U, wf, div_inv_eq_mul, mul_assoc, ← pow_add]
  have hceil : (⌈2 * p.U / p.wf⌉₊ : ℝ) ≤ 2 * p.B ^ 380 + 1 := by
    rw [hx]
    exact (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (pow_nonneg p.B_pos.le _))).le
  have hmul : 6 * p.B ^ 380 ≤ p.B ^ 381 := by
    rw [show (381 : ℕ) = 1 + 380 by rfl, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (pow_nonneg p.B_pos.le _)
  push_cast
  linarith
theorem wf_lt_g : p.wf < p.g := by
  rw [wf, g]
  exact (inv_lt_inv₀ (pow_pos p.B_pos _) (pow_pos p.B_pos _)).mpr
    (pow_lt_pow_right₀ (lt_of_lt_of_le (by norm_num) p.B_ge) (by decide))
theorem cut_zero : p.fan.cut 0 = -p.U := by simp [fan]
theorem cut_last : p.fan.cut (Fin.last _) = p.U := by
  change -p.U + p.mesh * (p.count : ℝ) = _
  rw [mesh, div_mul_cancel₀ _ (Nat.cast_pos.mpr p.count_pos).ne']
  ring
variable {p} {P : Plane}
namespace Bin
variable {i : p.Bin}
private theorem reg_iff : i.reg ↔ ∃ j, i = Fan.Bin.mid j := by
  cases i <;> simp [reg]
  exact ⟨_, rfl⟩
theorem reg.length (h : i.reg) : i.hi - i.lo = p.mesh := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp [hi, lo, fan]
  ring
theorem reg.lo_lt_hi (h : i.reg) : i.lo < i.hi :=
  sub_pos.mp <| h.length.symm ▸ p.mesh_pos
theorem reg.neg_U_le_lo (h : i.reg) : -p.U ≤ i.lo := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_zero]
  exact p.fan.mono (Fin.zero_le _)
theorem reg.hi_le_U (h : i.reg) : i.hi ≤ p.U := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_last]
  exact p.fan.mono (Fin.le_last _)
theorem reg.abs_le (h : i.reg) {t : ℝ} (ht : t ∈ i.I) : |t| ≤ p.U :=
  _root_.abs_le.mpr ⟨h.neg_U_le_lo.trans ht.1, ht.2.trans h.hi_le_U⟩
theorem reg.dist_le (h : i.reg) {t u : ℝ} (ht : t ∈ i.I) (hu : u ∈ i.I) :
    |t - u| ≤ p.wf := by
  refine le_trans ?_ p.mesh_le
  rw [← h.length, abs_sub_le_iff]
  exact ⟨sub_le_sub ht.2 hu.1, sub_le_sub hu.2 ht.1⟩
private theorem inner_x : ⟪p.fan.x, P⟫ = P 0 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]
private theorem inner_y : ⟪p.fan.y, P⟫ = P 1 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]
theorem reg.sector_iff (h : i.reg) :
    P ∈ i.sector ↔ 0 < P 0 ∧ slope P ∈ Ioo i.lo i.hi := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y,
    slope, mem_Ioo, lo, hi]
  refine and_congr_right fun h => ?_
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
theorem reg.sector (h : i.reg) (hP : P ∈ i.sector) :
    0 < P 0 ∧ slope P ∈ i.I :=
  (h.sector_iff.mp hP).imp_right fun h => ⟨h.1.le, h.2.le⟩
theorem reg.cover (h : i.reg) (hP : 0 < P 0) (hs : slope P ∈ i.I) :
    P ∈ p.fan.cover i := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [Fan.cover, mem_ofPred_eq, inner_x, inner_y]
  exact ⟨hP.le, (le_div_iff₀ hP).mp hs.1, (div_le_iff₀ hP).mp hs.2⟩
theorem reg_of_mem (h : P ∈ i.sector) (hs : 0 < P 0) (hb : |slope P| ≤ p.U) :
    i.reg := by
  cases i with
  | back =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x] at h
    exact (not_lt_of_ge hs.le h).elim
  | low =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y, cut_zero] at h
    exact (not_lt_of_ge ((le_div_iff₀ hs).mp (abs_le.mp hb).1) h.2).elim
  | mid => trivial
  | high =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y, cut_last] at h
    exact (not_lt_of_ge ((div_le_iff₀ hs).mp (abs_le.mp hb).2) h.2).elim
theorem acceptX (h : i.reg) {t : ℝ} (ht : t ∈ i.I) (ht' : t ≤ -(2 * p.g)) : i.AcceptX := by
  refine ⟨h, ?_⟩
  linarith only [ht.1, ht', h.length, p.mesh_le, p.wf_lt_g]
theorem acceptY (h : i.reg) {t : ℝ} (ht : t ∈ i.I) (ht' : 2 * p.g ≤ t) : i.AcceptY := by
  refine ⟨h, ?_⟩
  linarith only [ht.2, ht', h.length, p.mesh_le, p.wf_lt_g]
end Bin
theorem exists_reg_bin (p : Params q) {t : ℝ} (h : |t| ≤ p.U) :
    ∃ i : p.Bin, i.reg ∧ t ∈ i.I := by
  by_contra! hall
  have step (j : Fin p.count) (hj : p.fan.cut j.castSucc ≤ t) : p.fan.cut j.succ < t :=
    lt_of_not_ge fun h' => hall (.mid j) trivial ⟨hj, h'⟩
  have all (j : Fin (p.count + 1)) : p.fan.cut j ≤ t := by
    induction j using Fin.induction with
    | zero => rw [cut_zero]; exact (abs_le.mp h).1
    | succ i hi => exact (step i hi).le
  let j : Fin p.count := ⟨p.count - 1, Nat.sub_lt p.count_pos (by decide)⟩
  have heq : j.succ = Fin.last _ := Fin.ext (Nat.sub_add_cancel p.count_pos)
  have := step j (all _)
  rw [heq, cut_last] at this
  exact not_lt_of_ge (abs_le.mp h).2 this
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Fraction ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
variable {q : ℕ} {p : Params q} {x y w : p.Bin} {n : ℕ} {a b c : ℝ}
theorem gap (hx : x.AcceptX) (hy : y.AcceptY) (ha : a ∈ x.I) (hb : b ∈ y.I) :
    p.g ≤ b - a := by
  linarith only [ha.2, hx.2, hy.2, hb.1, p.g_pos]
theorem Retain.regX (h : x.Retain y w n) : x.reg := h.1.1
theorem Retain.regY (h : x.Retain y w n) : y.reg := h.2.1.1
theorem Retain.regW (h : x.Retain y w n) : w.reg := h.2.2.1
theorem Retain.stable (h : x.Retain y w n)
    (ha : a ∈ x.I) (hb : b ∈ y.I) (hc : c ∈ w.I) :
    |(b - c) / (b - a) - 1 / n| ≤ 2 * p.chi := by
  obtain ⟨a', ha', b', hb', c', hc', hfrac⟩ := h.2.2.2
  have hab := gap h.1 h.2.1 ha hb
  have hab_pos := lt_of_lt_of_le p.g_pos hab
  let r := (b' - c') / (b' - a')
  change |r - 1 / n| ≤ _ at hfrac
  have hr : |r| ≤ 2 := by
    have hn : |(1 : ℝ) / n| ≤ 1 := by
      rcases n with _ | n
      · simp
      rw [abs_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have := abs_sub_le r (1 / n) 0
    rw [sub_zero, sub_zero] at this
    have hchi : p.chi ≤ 1 := by
      rw [Params.chi]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [p.B_ge]))
    linarith only [this, hfrac, hn, hchi]
  have hr_eq : r * (b' - a') = b' - c' :=
    div_mul_cancel₀ _ (lt_of_lt_of_le p.g_pos (gap h.1 h.2.1 ha' hb')).ne'
  have hm : |(b - c) / (b - a) - r| ≤ p.chi := by
    rw [div_sub' hab_pos.ne',
      show b - c - (b - a) * r = (b - b') - (c - c') - r * ((b - b') - (a - a')) by
        linarith only [hr_eq]]
    rw [abs_div, abs_of_pos hab_pos]
    have hnum : |(b - b') - (c - c') - r * ((b - b') - (a - a'))| ≤
        (p.wf + p.wf) + 2 * (p.wf + p.wf) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (abs_sub _ _).trans (add_le_add (h.regY.dist_le hb hb') (h.regW.dist_le hc hc'))
      rw [abs_mul]
      exact mul_le_mul hr ((abs_sub _ _).trans
        (add_le_add (h.regY.dist_le hb hb') (h.regX.dist_le ha ha')))
        (abs_nonneg _) (by norm_num)
    refine (div_le_div₀ ((abs_nonneg _).trans hnum) hnum p.g_pos hab).trans ?_
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hB : p.B ≠ 0 := p.B_pos.ne'
    have heq : (p.wf + p.wf + 2 * (p.wf + p.wf)) / p.g = 6 * (p.B ^ 50)⁻¹ := by
      rw [Params.wf, Params.g]
      field_simp
      ring
    rw [heq, Params.chi, show (50 : ℕ) = 38 + 12 by rfl, pow_add, mul_inv, ← mul_assoc]
    have h6 : 6 * (p.B ^ 38)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (pow_pos p.B_pos _), one_mul]
      exact (by linarith [p.B_ge] : (6 : ℝ) ≤ p.B).trans (le_self_pow₀ hB1 (by decide))
    simpa using mul_le_mul_of_nonneg_right h6 (inv_nonneg.mpr (pow_nonneg p.B_pos.le 12))
  rw [two_mul]
  exact (abs_sub_le _ r _).trans (add_le_add hm hfrac)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {P X Y : Plane}
private theorem near_sector (hx : x.reg)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4) :
    ∃ a ∈ x.I, |X 1 - a * X 0| ≤ (p.B ^ 300)⁻¹ := by
  rcases hX with h | h
  · obtain ⟨hX, hs⟩ := hx.sector h
    refine ⟨_, hs, ?_⟩
    rw [slope, div_mul_cancel₀ _ hX.ne', sub_self, abs_zero]
    exact inv_nonneg.mpr (pow_nonneg p.B_pos.le _)
  · have hlo : x.lo ∈ x.I := ⟨le_rfl, hx.lo_lt_hi.le⟩
    refine ⟨_, hlo, ?_⟩
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖X 1‖ + ‖x.lo * X 0‖ := norm_sub_le _ _
      _ ≤ ‖X‖ + p.U * ‖X‖ := by
        rw [norm_mul]
        gcongr
        · exact PiLp.norm_apply_le X 1
        · exact p.U_pos.le
        · exact hx.abs_le hlo
        · exact PiLp.norm_apply_le X 0
      _ ≤ _ := by
        have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
        have hU : 1 + p.U ≤ p.B ^ 131 := by
          rw [Params.U, show (131 : ℕ) = 1 + 130 by rfl, pow_add, pow_one]
          have h1 : (1 : ℝ) ≤ p.B ^ 130 := one_le_pow₀ hB1
          have h2 : 2 * p.B ^ 130 ≤ p.B * p.B ^ 130 :=
            mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (pow_nonneg p.B_pos.le _)
          linarith
        have hXle : ‖X‖ ≤ p.B ^ 4 / p.W := (le_div_iff₀' p.W_pos).mpr h
        calc ‖X‖ + p.U * ‖X‖ = (1 + p.U) * ‖X‖ := by ring
          _ ≤ p.B ^ 131 * (p.B ^ 4 / p.W) :=
            mul_le_mul hU hXle (norm_nonneg X) (pow_nonneg p.B_pos.le _)
          _ ≤ (p.B ^ 300)⁻¹ := by
            rw [Params.W, mul_div_assoc', div_le_iff₀ (pow_pos p.B_pos _),
              inv_mul_eq_div, le_div_iff₀ (pow_pos p.B_pos _)]
            calc p.B ^ 131 * p.B ^ 4 * p.B ^ 300 = p.B ^ 435 := by ring
              _ ≤ p.B ^ 5000 := pow_le_pow_right₀ hB1 (by decide)
private theorem Retain.near_horizontal (h : x.Retain y w n)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4)
    (hY : Y ∈ y.sector ∨ p.W * ‖Y‖ ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / n| ≤ (p.B ^ 8)⁻¹ := by
  obtain ⟨a, ha, haX⟩ := near_sector h.regX hX
  obtain ⟨b, hb, hbY⟩ := near_sector h.regY hY
  have hg := gap h.1 h.2.1 ha hb
  have hab := lt_of_lt_of_le p.g_pos hg
  have eqn :
      X 0 - P 0 / n =
      ((b - slope P) / (b - a) - 1 / n) * P 0 +
      ((X 1 - a * X 0) + (Y 1 - b * Y 0)) / (b - a) := by
    rw [sub_mul, one_div_mul_eq_div, div_mul_eq_mul_div, sub_mul,
      slope, div_mul_cancel₀ _ hP.ne', sub_add_eq_add_sub, ← add_div]
    congr 1
    rw [eq_div_iff hab.ne', ← e]
    simp only [PiLp.add_apply]
    ring
  rw [eqn]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_of_pos hab, abs_of_pos hP]
  calc
    _ ≤ (2 * p.chi) * p.B ^ 2 + ((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹) / p.g := by
      exact add_le_add
        (mul_le_mul (h.stable ha hb hs) hB hP.le (mul_nonneg (by norm_num) p.chi_pos.le))
        (div_le_div₀ (by have := p.B_pos; positivity)
          ((abs_add_le _ _).trans (add_le_add haX hbY)) p.g_pos hg)
    _ ≤ _ := by
      have hB : p.B ≠ 0 := p.B_pos.ne'
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      have h1 : 2 * p.chi * p.B ^ 2 = 2 * (p.B ^ 10)⁻¹ := by
        rw [Params.chi]; field_simp
      have h2 : ((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹) / p.g = 2 * (p.B ^ 100)⁻¹ := by
        rw [Params.g]; field_simp; ring
      have h3 : (p.B ^ 100)⁻¹ ≤ (p.B ^ 10)⁻¹ :=
        inv_anti₀ (pow_pos p.B_pos _) (pow_le_pow_right₀ hB1 (by decide))
      have h4 : 4 * (p.B ^ 10)⁻¹ ≤ (p.B ^ 8)⁻¹ := by
        rw [show (10 : ℕ) = 2 + 8 by rfl, pow_add, mul_inv, ← mul_assoc]
        have h42 : 4 * (p.B ^ 2)⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ (pow_pos p.B_pos _), one_mul]
          exact (by linarith [p.B_ge] : (4 : ℝ) ≤ p.B).trans (le_self_pow₀ hB1 (by decide))
        simpa using mul_le_mul_of_nonneg_right h42 (inv_nonneg.mpr (pow_nonneg p.B_pos.le 8))
      linarith
theorem Retain.pin_of_near {d : ℕ} (h : x.Retain y w (d + 1)) (hd : 0 < d)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4)
    (hY : Y ∈ y.sector ∨ p.W * ‖Y‖ ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ ∧
      |Y 0 / d - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ := by
  have hx := h.near_horizontal hX hY e hP hB hs
  refine ⟨hx, ?_⟩
  have hsum : X 0 + Y 0 = P 0 := congrArg (fun Q : Plane => Q 0) e
  have eqn : Y 0 / d - P 0 / (d + 1 : ℕ) = -(X 0 - P 0 / (d + 1 : ℕ)) / d := by
    rw [← hsum]
    push_cast
    field_simp
    ring
  rw [eqn, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (d : ℝ))]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  exact (div_le_self (abs_nonneg _) hd1).trans hx
theorem retain (hx : x.AcceptX) (hy : y.AcceptY) (hw : w.reg)
    (hX : 0 < X 0) (hY : 0 < Y 0) (e : X + Y = P)
    (hX' : slope X ∈ x.I) (hY' : slope Y ∈ y.I) (hs : slope P ∈ w.I)
    (hfrac : |X 0 / P 0 - 1 / n| ≤ p.chi) :
    x.Retain y w n := by
  have hP : 0 < P 0 := e ▸ (show 0 < (X + Y) 0 from add_pos hX hY)
  have hg := lt_of_lt_of_le p.g_pos (gap hx hy hX' hY')
  have efrac : (slope Y - slope P) / (slope Y - slope X) = X 0 / P 0 := by
    rw [div_eq_div_iff hg.ne' hP.ne', ← e]
    simp only [slope, PiLp.add_apply]
    field_simp
    ring
  exact ⟨hx, hy, hw, _, hX', _, hY', _, hs, by rwa [efrac]⟩
theorem exists_retain (hx : x.AcceptX) (hy : y.AcceptY)
    (hX : 0 < X 0) (hY : 0 < Y 0) (e : X + Y = P)
    (hX' : slope X ∈ x.I) (hY' : slope Y ∈ y.I)
    (hfrac : |X 0 / P 0 - 1 / n| ≤ p.chi) :
    ∃ w : p.Bin, x.Retain y w n ∧ slope P ∈ w.I := by
  have hs : |slope P| ≤ p.U := by
    have hx := hx.1.abs_le hX'
    have hy := hy.1.abs_le hY'
    rw [slope, abs_div, abs_of_pos hX, div_le_iff₀ hX] at hx
    rw [slope, abs_div, abs_of_pos hY, div_le_iff₀ hY] at hy
    rw [← e, slope, abs_div, PiLp.add_apply, PiLp.add_apply, abs_of_pos (add_pos hX hY),
      div_le_iff₀ (add_pos hX hY), mul_add]
    exact (abs_add_le _ _).trans (add_le_add hx hy)
  obtain ⟨w, hw, hs⟩ := p.exists_reg_bin hs
  exact ⟨w, retain hx hy hw hX hY e hX' hY' hs hfrac, hs⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Band ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}
namespace Propagate
public structure Window (p : Params q) where
  left : ℝ
  right : ℝ
  left_bound : p.eta ≤ left
  right_bound : right ≤ q
namespace Window
variable {p : Params q}
public def trims (w : Window p) (h : ℕ) : Set ℝ :=
  Set.Icc (w.left + h * (p.B ^ 8)⁻¹) (w.right - h * (p.B ^ 8)⁻¹)
public def band (w : Window p) (i h : ℕ) : Set Plane :=
  {P | P 0 / i ∈ w.trims h}
@[simp] lemma trims_zero (w : Window p) : w.trims 0 = Set.Icc w.left w.right := by
  simp [trims]
variable (w : Window p) {h h' i : ℕ} {P : Plane}
lemma trims_antitone : Antitone w.trims := by
  intro h h' hle
  have ht : (h : ℝ) * (p.B ^ 8)⁻¹ ≤ h' * (p.B ^ 8)⁻¹ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by have := p.B_pos; positivity)
  exact Set.Icc_subset_Icc (add_le_add le_rfl ht) (sub_le_sub le_rfl ht)
lemma band_antitone : Antitone (w.band i) :=
  fun _ _ h _ hP => w.trims_antitone h hP
lemma band_bounds (hP : P ∈ w.band i h) :
    w.left ≤ P 0 / i ∧ P 0 / i ≤ w.right := by
  change P 0 / i ∈ Set.Icc _ _
  rw [← trims_zero]
  exact w.trims_antitone (Nat.zero_le h) hP
lemma div_le (hP : P ∈ w.band i h) : P 0 / i ≤ q :=
  (w.band_bounds hP).2.trans w.right_bound
lemma eta_le (hi : 0 < i) (hP : P ∈ w.band i h) : p.eta ≤ P 0 := by
  have a := w.left_bound.trans (w.band_bounds hP).1
  have b : (1 : ℝ) ≤ i := by exact_mod_cast hi
  exact le_trans (le_mul_of_one_le_right p.eta_pos.le b) ((le_div_iff₀ (by positivity)).mp a)
lemma backstep {s t : ℝ} (ht : t ∈ w.trims (h + 1))
    (hst : |s - t| ≤ (p.B ^ 8)⁻¹) : s ∈ w.trims h := by
  simp only [trims, Set.mem_Icc, Nat.cast_add, Nat.cast_one] at ht ⊢
  obtain ⟨l, u⟩ := abs_le.mp hst
  constructor <;> linarith
lemma step_controller (hi : 0 < i)
    {Px Py : Plane} (hP : Px + Py ∈ w.band i (h + 1))
    (hctrl : p.B ^ 6000 * |Px 0| ≤ p.B ^ 4) :
    Py ∈ w.band i h := by
  refine w.backstep hP ?_
  change |Py 0 / i - (Px 0 + Py 0) / i| ≤ (p.B ^ 8)⁻¹
  rw [← sub_div, show Py 0 - (Px 0 + Py 0) = -Px 0 by ring,
    abs_div, abs_neg, Nat.abs_cast]
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  calc |Px 0| / i ≤ |Px 0| := div_le_self (abs_nonneg _) hi1
    _ ≤ p.B ^ 4 / p.B ^ 6000 := (le_div_iff₀' (pow_pos p.B_pos _)).mpr hctrl
    _ ≤ (p.B ^ 8)⁻¹ := by
      rw [div_le_iff₀ (pow_pos p.B_pos _), inv_mul_eq_div, le_div_iff₀ (pow_pos p.B_pos _)]
      calc p.B ^ 4 * p.B ^ 8 = p.B ^ 12 := by ring
        _ ≤ p.B ^ 6000 := pow_le_pow_right₀ hB1 (by decide)
end Window
end Propagate
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.LowBand ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {q : ℕ}
public def lowWindow (p : Params q) : Window p where
  left := 1 / p.k - (p.B ^ 4)⁻¹
  right := 1 / p.k + (p.B ^ 4)⁻¹
  left_bound := by
    rw [Params.eta]
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hkB : 1 / p.B ≤ 1 / (p.k : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast p.k_pos) p.k_le
    have h42 : (p.B ^ 4)⁻¹ ≤ (p.B ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos p.B_pos _) (pow_le_pow_right₀ hB1 (by decide))
    have h2 : 2 * (p.B ^ 2)⁻¹ ≤ 1 / p.B := by
      rw [one_div, sq, mul_inv, ← mul_assoc]
      have h2B : 2 * p.B⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ p.B_pos, one_mul]
        linarith [p.B_ge]
      simpa using mul_le_mul_of_nonneg_right h2B (inv_nonneg.mpr p.B_pos.le)
    linarith
  right_bound := by
    have hk1 : (1 : ℝ) ≤ p.k := by exact_mod_cast p.k_pos
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast p.q_ge
    have h1 : 1 / (p.k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
    have h2 : (p.B ^ 4)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [p.B_ge]))
    linarith
variable (p : Params q) {f : ℝ}
lemma lowWindow_dest (hf : f ∈ (lowWindow p).trims 0) :
    1 ≤ 10 * p.k * f := by
  rw [Window.trims_zero] at hf
  have hlo : 1 / p.k - (p.B ^ 4)⁻¹ ≤ f := hf.1
  have hkpos : (0 : ℝ) < p.k := by exact_mod_cast p.k_pos
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hmul := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 10 * p.k by positivity)
  have h1 : 10 * (p.k : ℝ) * (1 / p.k - (p.B ^ 4)⁻¹) = 10 - 10 * p.k * (p.B ^ 4)⁻¹ := by
    rw [mul_sub, mul_one_div, mul_div_cancel_right₀ _ hkpos.ne']
  have h2 : 10 * (p.k : ℝ) * (p.B ^ 4)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (pow_pos p.B_pos _), one_mul]
    calc 10 * (p.k : ℝ) ≤ 10 * p.B := by linarith [p.k_le]
      _ ≤ p.B * p.B := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) p.B_pos.le
      _ = p.B ^ 2 := by ring
      _ ≤ p.B ^ 4 := pow_le_pow_right₀ hB1 (by decide)
  linarith
lemma lowWindow_out {h : ℕ} (hh : h ≤ 4 * p.k) :
    1 / (p.k : ℝ) ∈ (lowWindow p).trims h := by
  have ht : h * (p.B ^ 8)⁻¹ ≤ (p.B ^ 4)⁻¹ := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hh' : (h : ℝ) ≤ p.B ^ 4 := calc
      (h : ℝ) ≤ 4 * p.k := by exact_mod_cast hh
      _ ≤ 4 * p.B := by linarith [p.k_le]
      _ ≤ p.B * p.B := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) p.B_pos.le
      _ = p.B ^ 2 := by ring
      _ ≤ p.B ^ 4 := pow_le_pow_right₀ hB1 (by decide)
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, mul_inv, ← mul_assoc]
    have h1 : (h : ℝ) * (p.B ^ 4)⁻¹ ≤ 1 := by
      rwa [mul_inv_le_iff₀ (pow_pos p.B_pos _), one_mul]
    simpa using mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg p.B_pos.le 4))
  simp only [Window.trims, lowWindow, Set.mem_Icc]
  constructor <;> linarith
lemma lowWindow_low {sa : ScaleParams} (s : Scale q sa)
    (hB : (s.m : ℝ) ^ 100 ≤ p.B)
    {l : ℝ} (hl : l ∈ s.core.carrier)
    (hf : f ∈ (lowWindow p).trims 0) :
    l * f * p.k ∈ s.L.carrier := by
  rw [Window.trims_zero] at hf
  have herr : |f - 1 / p.k| ≤ (p.B ^ 4)⁻¹ := by
    obtain ⟨ha, hb⟩ := hf
    simp only [lowWindow] at ha hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply interior_subset
  apply s.regL.buffer l hl
  have e : l * f * p.k - l = l * p.k * (f - 1 / p.k) := by
    have : 0 < (p.k : ℝ) := by exact_mod_cast p.k_pos
    field_simp
  rw [e, abs_mul]
  have hlpos := s.core.pos_of_mem hl
  have hlm : l ≤ s.m :=
    (s.regL.subset (s.regL.core_subset hl)).2.trans (by exact_mod_cast s.b_le_m)
  generalize |f - 1 / p.k| = δ at *
  have hmpos : (0 : ℝ) < s.m := by exact_mod_cast s.m_pos
  have hm1 : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hlB : l ≤ p.B := hlm.trans ((le_self_pow₀ hm1 (by decide)).trans hB)
  have hlk : |l * (p.k : ℝ)| ≤ p.B ^ 2 := by
    rw [abs_of_pos (mul_pos hlpos (by exact_mod_cast p.k_pos)), sq]
    exact mul_le_mul hlB p.k_le (by positivity) p.B_pos.le
  calc |l * (p.k : ℝ)| * δ ≤ |l * (p.k : ℝ)| * (p.B ^ 4)⁻¹ :=
      mul_le_mul_of_nonneg_left herr (abs_nonneg _)
    _ ≤ p.B ^ 2 * (p.B ^ 4)⁻¹ :=
      mul_le_mul_of_nonneg_right hlk (inv_nonneg.mpr (pow_nonneg p.B_pos.le _))
    _ ≤ 1 / p.B := by
      rw [one_div, show (4 : ℕ) = 2 + 2 by rfl, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ p.B_pos.ne'), one_mul]
      exact inv_anti₀ p.B_pos (le_self_pow₀ hB1 (by decide))
    _ ≤ 1 / (s.m : ℝ) ^ 100 := one_div_le_one_div_of_le (pow_pos hmpos 100) hB
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Tagged ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open Filter Set
open OAI.NumberTheory.Transcendence.Tensor
variable {k : Type} [Field k] {m : ℕ}
public def Tagged (A : SpectralAlgebra k m) (i : ℕ) (x : A) (U : Set Plane) : Prop :=
  ∀ P : Momentum, ∀ᶠ p in P.rigid, p ∈ U → A.Pass i x P
public def Tracks (U : Set Plane) (u : Momentum → Prop) : Prop :=
  ∀ P : Momentum, ∀ᶠ p in P.rigid, p ∈ U ↔ u P
variable {A : SpectralAlgebra k m} {i j : ℕ} {x y : A} {U V W : Set Plane} {u v : Momentum → Prop}
lemma Tracks.of_stable (hu : Momentum.Stable u)
    (h : ∀ p, p ∈ U ↔ u (Momentum.of p)) : Tracks U u :=
  fun P => (hu P).mono fun p hp => (h p).trans hp
lemma Tracks.inter (hu : Tracks U u) (hv : Tracks V v) :
    Tracks (U ∩ V) (fun P => u P ∧ v P) :=
  fun P => ((hu P).and (hv P)).mono fun _ hp => and_congr hp.1 hp.2
lemma Tracks.tagged_iff (h : Tracks U u) :
    Tagged A i x U ↔ ∀ P, u P → A.Pass i x P := by
  constructor
  · intro ht P hu
    obtain ⟨_, hp, hp'⟩ := ((h P).and (ht P)).exists
    exact hp' (hp.mpr hu)
  · intro ht P
    exact (h P).mono fun _ hp hmem => ht P (hp.mp hmem)
lemma Tagged.subset (h : Tagged A i x U) (hv : V ⊆ U) :
    Tagged A i x V :=
  fun P => (h P).mono fun _ hp hmem => hp (hv hmem)
lemma Tagged.union (h : Tagged A i x U) (h' : Tagged A i x V) :
    Tagged A i x (U ∪ V) :=
  fun P => ((h P).and (h' P)).mono fun _ hp hmem => Or.elim hmem hp.1 hp.2
lemma Tagged.mul {X Y : Set Plane} {w : Momentum → Prop}
    (hx : Tagged A i x U) (hy : Tagged A j y V)
    (hx' : Tagged A m x Xᶜ) (hy' : Tagged A m y Yᶜ)
    (hw : Tracks W w) (hne : (0 : Plane) ∉ W)
    (hgeom : ∀ p q : Plane, p + q ∈ W → p ∈ X → q ∈ Y → p ∈ U ∧ q ∈ V) :
    Tagged A (i + j) (x * y) W := by
  rw [hw.tagged_iff]
  intro P hp hfail
  obtain ⟨Px, Py, a, b, hadd, ha, hb, _, _, hab⟩ := A.product hfail
  have hwP := (hw P).mono fun _ h => h.mpr hp
  have hn : Px ≠ 0 ∨ Py ≠ 0 := by
    by_contra! h
    rw [h.1, h.2, Momentum.sumsTo_zero_right] at hadd
    rw [hadd, ← Momentum.of_zero, Momentum.rigid_of, eventually_pure] at hwP
    exact hne hwP
  obtain ⟨p, q, ⟨hX, hU⟩, ⟨hY, hV⟩, hW⟩ :=
    hadd.realize ((hx' Px).and (hx Px)) ((hy' Py).and (hy Py)) hwP
  obtain ⟨hp', hq'⟩ := hgeom p q hW
    (of_not_not fun h => hX h (A.spec_subset_last _ ha))
    (of_not_not fun h => hY h (A.spec_subset_last _ hb))
  have hi : i ≤ a := le_of_not_gt fun h => hU hp' (A.spec_mono h ha)
  have hj : j ≤ b := le_of_not_gt fun h => hV hq' (A.spec_mono h hb)
  exact (add_le_add hi hj).not_gt (hab hn)
lemma Window.tracks_band {q : ℕ} {p : Params q} (w : Window p)
    {i : ℕ} (hi : 0 < i) (h : ℕ) :
    Tracks (w.band i h) (fun P => ∃ s : ℝ, P.s = s ∧ s / i ∈ w.trims h) := by
  let L := (w.left + h * (p.B ^ 8)⁻¹) * i
  let R := (w.right - h * (p.B ^ 8)⁻¹) * i
  have hreal (s : ℝ) :
      s / i ∈ w.trims h ↔ ((L : EReal) ≤ s ∧ (s : EReal) ≤ R) := by
    simp only [EReal.coe_le_coe_iff]
    exact and_congr (le_div_iff₀ (by positivity)) (div_le_iff₀ (by positivity))
  intro P
  filter_upwards [Momentum.stableObs_s.ge L P, Momentum.stableObs_s.le R P] with z hl hr
  change ((L : EReal) ≤ (Momentum.of z).s ↔ _) at hl
  change ((Momentum.of z).s ≤ (R : EReal) ↔ _) at hr
  change z 0 / i ∈ w.trims h ↔ _
  rw [hreal, ← Momentum.of_s, hl, hr]
  constructor
  · rintro ⟨hl, hr⟩
    have e : (P.s.toReal : EReal) = P.s :=
      EReal.coe_toReal
        (lt_of_le_of_lt hr (EReal.coe_lt_top _)).ne
        (lt_of_lt_of_le (EReal.bot_lt_coe _) hl).ne'
    exact ⟨_, e.symm, (hreal _).mpr (e.symm ▸ ⟨hl, hr⟩)⟩
  · rintro ⟨s, hs, hb⟩
    rw [hs]
    exact (hreal s).mp hb
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Budget ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
variable {q : ℕ} (p : Params q)
section
lemma kpos : (0 : ℝ) < p.k := Nat.cast_pos.mpr p.k_pos
include p in
lemma qtwo : (2 : ℝ) ≤ q := by exact_mod_cast p.q_ge
include p in
lemma qone : (1 : ℝ) ≤ q := le_trans (by norm_num) (qtwo p)
public def taper (a s : ℝ) : ℝ :=
  max (min (p.psi s) (p.B ^ 4 * min (s - (1 + a)) (q - a - s))) 0
variable {a s : ℝ}
lemma taper_nonneg : 0 ≤ taper p a s := le_max_right _ _
lemma taper_pos (h : 0 < taper p a s) :
    1 + a < s ∧ s < q - a ∧ taper p a s ≤ p.psi s := by
  have ht := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  have hm := pos_of_mul_pos_right (lt_min_iff.mp ht).2 (pow_nonneg p.B_pos.le _)
  exact ⟨sub_pos.mp (lt_min_iff.mp hm).1, sub_pos.mp (lt_min_iff.mp hm).2,
    (max_eq_left ht.le).le.trans (min_le_left _ _)⟩
lemma taper_eq (ha : 0 ≤ a) (hs : 1 + a + p.eta / 4 ≤ s)
    (hs' : s ≤ q - a - p.eta / 4) :
    taper p a s = p.psi s := by
  have heta := p.eta_pos
  have hs₁ : 1 ≤ s := by linarith
  have hs₂ : s ≤ q := by linarith
  have hm : p.psi s ≤ p.B ^ 4 * min (s - (1 + a)) (q - a - s) := by
    calc
      _ ≤ (q : ℝ) := (p.psi_upper (by positivity)).trans hs₂
      _ ≤ p.B ^ 4 * (p.eta / 4) := by
        have hB := p.B_ge
        have hBpos := p.B_pos
        rw [Params.eta, show p.B ^ 4 * ((p.B ^ 2)⁻¹ / 4) = p.B ^ 2 / 4 by field_simp]
        nlinarith [p.q_bound]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_min (by linarith) (by linarith))
        (pow_nonneg p.B_pos.le _)
  rw [taper, min_eq_left hm, max_eq_left (p.psi_nonneg hs₁ hs₂)]
lemma taper_bdd (ha : 0 ≤ a) : taper p a s ≤ q := by
  rcases le_or_gt (taper p a s) 0 with h | h
  · exact h.trans (by positivity)
  obtain ⟨hs₁, hs₂, hle⟩ := taper_pos p h
  exact hle.trans ((p.psi_upper (by linarith)).trans (by linarith))
lemma taper_lipschitz (a : ℝ) :
    LipschitzWith ⟨p.B ^ 4, pow_nonneg p.B_pos.le _⟩ (taper p a) := by
  have left := LipschitzWith.id.sub (.const (1 + a))
  have right := (LipschitzWith.const (q - a)).sub .id
  have edge := (lipschitzWith_smul (p.B ^ 4)).comp (left.min right)
  refine ((p.psi_lipschitz.min edge).max (.const 0)).weaken ?_
  rw [add_zero, zero_add, max_self, mul_one]
  refine max_le (max_le ?_ ?_) bot_le
  · change (1 : ℝ) ≤ p.B ^ 4
    exact one_le_pow₀ (le_trans (by norm_num) p.B_ge)
  · change ‖p.B ^ 4‖ ≤ p.B ^ 4
    rw [Real.norm_of_nonneg (pow_nonneg p.B_pos.le _)]
lemma continuous_taper (a : ℝ) : Continuous (taper p a) :=
  (taper_lipschitz p a).continuous
end
public def seed (P : Plane) := p.c * taper p 0 (P 0)
public def yWall (P : Plane) := max (max (P 0 + P 1) (-p.T * P 0 - P 1)) 0
public def bill (P : Plane) := max (seed p P - yWall p P) 0
public def rho (P : Plane) :=
  max |P 0| (|P 1| / (p.T + 1)) / p.k
public def shell : Set Plane := rho p ⁻¹' Set.Icc 1 q
public def baseline (P : Plane) := p.c * p.k * taper p 0 (P 0 / p.k)
public def reclaim (P : Plane) :=
  max (baseline p P - max (max (P 0 - P 1) (P 1 - p.T * P 0)) 0) 0
public def beta := 1 - 3 * q * p.eta
public def band : Set ℝ := Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta)
public def target : Set Plane := (rho p ⁻¹' band p) ∩ aperture
public def gain : Plane → ℝ :=
  (target p).indicator (fun P => p.c * p.sigma * beta p * P 0)
public def wall (P : Plane) := max (-p.W * P 0) 0
public def depth (P : Plane) := wall p P + reclaim p P + gain p P
public def deficit (P : Plane) := max (P 1 - P 0 - depth p P) 0
public def major (P : Plane) :=
  max (P 1 - P 0 - wall p P)
    (max (2 * p.c * P 0 - max (P 0 - P 1) 0) 0)
private lemma B_ge : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
lemma T_ge : 3 ≤ p.T :=
  (le_trans (by norm_num) p.B_ge).trans (le_self_pow₀ (B_ge p) (by decide))
lemma W_ge : 1 ≤ p.W := one_le_pow₀ (B_ge p)
lemma sigma_le : p.sigma ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (B_ge p))
lemma c_le : p.c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (B_ge p))
lemma beta_nonneg : 0 ≤ beta p := by
  rw [beta, Params.eta, sub_nonneg, ← div_eq_mul_inv, div_le_one (pow_pos p.B_pos _)]
  exact le_trans (by linarith [p.q_bound, qtwo p]) (le_self_pow₀ (B_ge p) (by decide))
lemma beta_le : beta p ≤ 1 :=
  sub_le_self _ (mul_nonneg (by positivity) p.eta_pos.le)
lemma endpoints : 1 + 2 * p.eta ≤ q - 2 * p.eta := by
  have : p.eta ≤ 4⁻¹ := inv_anti₀ (by norm_num)
    (le_trans (le_trans (by norm_num) p.B_ge) (le_self_pow₀ (B_ge p) (by decide)))
  linarith [qtwo p]
variable {P : Plane}
lemma band_subset : band p ⊆ Set.Icc 1 q :=
  Set.Icc_subset_Icc (by linarith [p.eta_pos]) (by linarith [p.eta_pos])
lemma rho_pos (h : P ≠ 0) : 0 < rho p P := by
  suffices 0 < max |P 0| (|P 1| / (p.T + 1)) from div_pos this (kpos p)
  rw [lt_max_iff, abs_pos, div_pos_iff_of_pos_right (by linarith [T_ge p]), abs_pos]
  contrapose! h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2
private lemma rho_eq (hs : 0 ≤ P 0) (hr : 0 ≤ P 1)
    (h : P 1 ≤ P 0 * (p.T + 1)) :
    rho p P = P 0 / p.k := by
  rw [rho, abs_of_nonneg hs, abs_of_nonneg hr,
    max_eq_left ((div_le_iff₀ (by linarith [T_ge p])).mpr h)]
lemma rho_smul (a : ℝ) (ha : 0 ≤ a) (P : Plane) : rho p (a • P) = a * rho p P := by
  simp only [rho, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
    mul_div_assoc, ← mul_max_of_nonneg _ _ ha]
lemma target_band (h : P ∈ target p) : P 0 / p.k ∈ band p := by
  obtain ⟨hs, hr, hle⟩ := h.2
  rw [← rho_eq p hs.le (by linarith) (hle.trans (by
    rw [mul_comm (P 0)]
    exact mul_le_mul_of_nonneg_right (by linarith [T_ge p]) hs.le))]
  exact h.1
lemma gain_nonneg : 0 ≤ gain p P :=
  Set.indicator_nonneg (fun _ h =>
    mul_nonneg (mul_nonneg (mul_nonneg p.c_pos.le p.sigma_pos.le) (beta_nonneg p))
      h.2.1.le) _
lemma wall_nonneg : 0 ≤ wall p P := le_max_right _ _
lemma reclaim_nonneg : 0 ≤ reclaim p P := le_max_right _ _
lemma depth_nonneg (P : Plane) : 0 ≤ depth p P :=
  add_nonneg (add_nonneg (wall_nonneg p) (reclaim_nonneg p)) (gain_nonneg p)
lemma reclaim_le : reclaim p P ≤ baseline p P :=
  max_le (sub_le_self _ (le_max_right _ _))
    (mul_nonneg (mul_nonneg p.c_pos.le (kpos p).le) (taper_nonneg p))
private lemma reclaim_pos (h : 0 < reclaim p P) :
    0 < P 0 ∧ P ∈ shell p ∧ reclaim p P ≤ p.c * P 0 - max (P 0 - P 1) 0 := by
  have ht := pos_of_mul_pos_right (h.trans_le (reclaim_le p))
    (mul_nonneg p.c_pos.le (kpos p).le)
  obtain ⟨hs₁, hs₂, hle⟩ := taper_pos p ht
  rw [add_zero] at hs₁
  rw [sub_zero] at hs₂
  have ht₀ : 0 < P 0 / p.k := by positivity
  have hs := (div_pos_iff_of_pos_right (kpos p)).mp ht₀
  have hbase : baseline p P ≤ p.c * P 0 := by
    rw [baseline, mul_assoc, mul_comm (p.k : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (kpos p)).mp (hle.trans (p.psi_upper ht₀.le))) p.c_pos.le
  have hx := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  refine ⟨hs, ?_, ?_⟩
  · have hb := hbase.trans (mul_le_of_le_one_left hs.le (c_le p))
    obtain ⟨hlo, hhi⟩ := max_lt_iff.mp (max_lt_iff.mp ((sub_pos.mp hx).trans_le hb)).1
    change rho p P ∈ Set.Icc 1 (q : ℝ)
    rw [rho_eq p hs.le (by linarith only [hlo]) (by linarith only [hhi])]
    exact ⟨hs₁.le, hs₂.le⟩
  · rw [reclaim, max_eq_left hx.le]
    exact sub_le_sub hbase (max_le_max (le_max_left _ _) le_rfl)
lemma reclaim_support : Function.support (reclaim p) ⊆ shell p :=
  fun _ h => (reclaim_pos p (lt_of_le_of_ne (reclaim_nonneg p) (Ne.symm h))).2.1
lemma reclaim_zero (hs : P 0 ≤ 0) : reclaim p P = 0 :=
  le_antisymm (le_of_not_gt fun h => (reclaim_pos p h).1.not_ge hs) (reclaim_nonneg p)
lemma reclaim_gain_le : reclaim p P + gain p P ≤ major p P := by
  apply le_max_of_le_right
  by_cases ht : P ∈ target p
  · obtain ⟨hs, hr, -⟩ := ht.2
    have hc := mul_nonneg p.c_pos.le hs.le
    have d : max (P 0 - P 1) 0 = 0 := max_eq_right (by linarith)
    have hgain : gain p P ≤ p.c * P 0 := by
      rw [gain, Set.indicator_of_mem ht, mul_assoc p.c]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.c_pos.le
        ((mul_le_of_le_one_left (beta_nonneg p) (sigma_le p)).trans (beta_le p))) hs.le
    apply le_max_of_le_left
    rcases le_or_gt (reclaim p P) 0 with h | h
    · linarith
    · linarith [(reclaim_pos p h).2.2]
  · rw [gain, Set.indicator_of_notMem ht, add_zero]
    rcases le_or_gt (reclaim p P) 0 with h | h
    · exact le_max_of_le_right h
    obtain ⟨hs, -, hb⟩ := reclaim_pos p h
    apply le_max_of_le_left
    linarith [mul_nonneg p.c_pos.le hs.le]
lemma deficit_le (P : Plane) : deficit p P ≤ major p P - (reclaim p P + gain p P) := by
  refine max_le ?_ (sub_nonneg.mpr (reclaim_gain_le p))
  rw [depth, add_assoc, ← sub_sub]
  exact sub_le_sub (le_max_left _ _) le_rfl
lemma depth_wall (hs : P 0 ≤ 0) : depth p P = wall p P := by
  have ht : P ∉ target p := fun h => h.2.1.not_ge hs
  rw [depth, gain, Set.indicator_of_notMem ht, reclaim_zero p hs, add_zero, add_zero]
private lemma wall_zero (hs : 0 ≤ P 0) : wall p P = 0 :=
  max_eq_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.W_pos.le) hs)
lemma depth_baseline (hs : 0 ≤ P 0) (ht : P ∉ target p) : depth p P ≤ baseline p P := by
  rw [depth, gain, Set.indicator_of_notMem ht, wall_zero p hs, add_zero, zero_add]
  exact reclaim_le p
lemma taper_band (hs : P ∈ target p) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ p.eta) :
    taper p a (P 0 / p.k) = p.psi (P 0 / p.k) := by
  obtain ⟨hs₁, hs₂⟩ := target_band p hs
  exact taper_eq p ha (by linarith) (by linarith)
lemma depth_boosted (ht : P ∈ target p) :
    depth p P ≤ p.c * (1 + p.sigma) * p.k * p.psi (P 0 / p.k) := by
  rw [depth, wall_zero p ht.2.1.le, zero_add]
  calc
    _ ≤ baseline p P + p.c * p.sigma * (p.psi (P 0 / p.k) * p.k) := by
      refine add_le_add (reclaim_le p) ?_
      rw [gain, Set.indicator_of_mem ht, mul_assoc (p.c * _)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.c_pos.le p.sigma_pos.le)
      obtain ⟨hl, hu⟩ := band_subset p (target_band p ht)
      rw [← div_le_iff₀ (kpos p), mul_div_assoc]
      exact p.psi_lower hl hu
    _ = _ := by rw [baseline, taper_band p ht le_rfl p.eta_pos.le]; ring
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Cone ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
public def coneIntegral : ℝ :=
  ∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Sector ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
public structure ClockSector where
  lo : ℝ
  hi : ℝ
  sep : lo < hi
namespace ClockSector
public def interior (I : ClockSector) (P : Plane) : Prop :=
  0 < P 0 ∧ P 1 / P 0 ∈ Set.Ioo I.lo I.hi
public def MBound (I : ClockSector) (M : ℝ) : Prop :=
  -M ≤ I.lo ∧ I.hi ≤ M
end ClockSector
public structure ClockTriple (q M : ℝ) (Ix Iy Iw : ClockSector) : Prop where
  Mx : Ix.MBound M
  My : Iy.MBound M
  Mw : Iw.MBound M
  mg : 1 / M ≤ Iy.lo - Ix.hi
  nx : Ix.hi - Ix.lo ≤ (Iy.lo - Ix.hi) / q^2
  ny : Iy.hi - Iy.lo ≤ (Iy.lo - Ix.hi) / q^2
  fw : ∀ a ∈ Set.Icc Iw.lo Iw.hi,
    (a - Ix.hi) / (Iy.lo - Ix.hi) ∈ Set.Icc (1 - 2 / q) (1 - 1 / (2 * q))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
variable (p : Params)
public def ρ : ℝ := 1 / p.q
public def L : ℝ := 1 - ρ p
public def H : ℝ := 1 + 3 * ρ p
public def δ : ℝ := p.a / 100
lemma rates :
    0 < ρ p ∧ ρ p ≤ 1 / 1000 ∧
      0 < p.a ∧ p.a ≤ ρ p ∧ p.a ≤ p.b ∧
      L p = 1 - ρ p ∧ H p = 1 + 3 * ρ p ∧ δ p = p.a / 100 := by
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
  have hB : 1 ≤ p.B := le_trans (by decide) (p.q_lower.trans p.B_lower)
  have hm : 1 ≤ p.m := le_trans (one_le_pow₀ hB) p.m_lower
  have hk : (1 : ℝ) ≤ p.k := by
    unfold Params.k
    exact_mod_cast (show 1 ≤ 4 * p.m * p.B by nlinarith)
  have hρ : 0 < ρ p ∧ ρ p ≤ 1 / 1000 := by
    unfold ρ
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  refine ⟨hρ.1, hρ.2, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · unfold Params.a; positivity
  · unfold Params.a ρ
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · unfold Params.a Params.b
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
lemma two_k_mul_a : 2 * p.k * p.a = ρ p / 5 := by
  have hq : 0 < (p.q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide) p.q_lower)
  have hB : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
  have hm : 0 < p.m := lt_of_lt_of_le (pow_pos hB _) p.m_lower
  have hk : 0 < (p.k : ℝ) := by unfold Params.k; positivity
  unfold Params.a ρ
  field_simp
  ring
lemma cum_slack {i : ℕ} (hi : i ≤ 2 * p.k) :
    0 ≤ i * δ p ∧ i * δ p ≤ ρ p / 100 := by
  have hi' : (i : ℝ) ≤ 2 * p.k := by exact_mod_cast hi
  unfold δ
  constructor
  · exact mul_nonneg (by positivity) (div_nonneg (by linarith only [rates p]) (by norm_num))
  · have h := mul_le_mul_of_nonneg_right hi' (rates p).2.2.1.le
    rw [two_k_mul_a] at h
    linarith only [h, (rates p).1]
lemma M_large : 1000 ≤ p.M := by
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
  linarith [p.M_lower]
public structure Frame where
  Ix : ClockSector
  Iy : ClockSector
  Iw : ClockSector
  triple : ClockTriple p.q p.M Ix Iy Iw
namespace Frame
variable {p} (c : Frame p)
public def gap : ℝ := c.Iy.lo - c.Ix.hi
lemma gap_pos : 0 < c.gap :=
  (one_div_pos.mpr (by linarith only [M_large p])).trans_le c.triple.mg
public def normal : Plane :=
  c.gap⁻¹ • (EuclideanSpace.single 1 1 - c.Ix.hi • axis)
public def normalLag (t : ℝ) : Plane := axis - t • c.normal
public def ell (P : Plane) : ℝ := ⟪c.normal, P⟫
public def lag (t : ℝ) (P : Plane) : ℝ := P 0 - t * c.ell P
lemma normal_1 : c.normal 1 = c.gap⁻¹ := by
  simp [normal]
lemma normal_ne : c.normal ≠ 0 := by
  intro h
  have he := c.normal_1
  rw [h] at he
  exact (inv_pos.mpr c.gap_pos).ne he
lemma normalLag_ne (t : ℝ) : c.normalLag t ≠ 0 := by
  intro h
  have hf := congrArg (fun P : Plane ↦ P 1) h
  simp [normalLag, c.normal_1, c.gap_pos.ne'] at hf
  subst t
  have hf := congrArg (fun P : Plane ↦ P 0) h
  simp [normalLag] at hf
lemma ell_eq (P : Plane) : c.ell P = (P 1 - c.Ix.hi * P 0) / c.gap := by
  simp [ell, normal, real_inner_smul_left, inner_sub_left,
    EuclideanSpace.inner_single_left]
  ring
lemma lag_inner (t : ℝ) (P : Plane) : ⟪c.normalLag t, P⟫ = c.lag t P := by
  rw [normalLag, inner_sub_left, real_inner_smul_left, axis_inner]
  rfl
lemma ell_add (P Q : Plane) : c.ell (P + Q) = c.ell P + c.ell Q :=
  inner_add_right ..
lemma lag_add (t : ℝ) (P Q : Plane) : c.lag t (P + Q) = c.lag t P + c.lag t Q := by
  simp only [← lag_inner, inner_add_right]
lemma lag_sep (t t' : ℝ) (P : Plane) :
    c.lag t P = c.lag t' P + (t' - t) * c.ell P := by
  unfold lag
  ring
lemma abs_ell_le (P : Plane) : |c.ell P| ≤ p.M ^ 3 * ‖P‖ := by
  have ha : |c.Ix.hi| ≤ p.M :=
    abs_le.mpr ⟨c.triple.Mx.1.trans c.Ix.sep.le, c.triple.Mx.2⟩
  have hg : 1 / p.M ≤ c.gap := c.triple.mg
  have hx (i : Fin 2) : |P i| ≤ ‖P‖ := PiLp.norm_apply_le P i
  have hM : 1000 ≤ p.M := M_large p
  rw [c.ell_eq, abs_div, abs_of_pos c.gap_pos, div_le_iff₀ c.gap_pos]
  calc
    |P 1 - c.Ix.hi * P 0| ≤ |P 1| + |c.Ix.hi| * |P 0| := by
      simpa [abs_mul] using abs_sub (P 1) (c.Ix.hi * P 0)
    _ ≤ ‖P‖ + p.M * ‖P‖ := by gcongr; exact hx 1; exact hx 0
    _ = (1 + p.M) * ‖P‖ := by ring
    _ ≤ p.M ^ 2 * ‖P‖ := by gcongr; nlinarith
    _ = p.M ^ 3 * ‖P‖ * (1 / p.M) := by field_simp
    _ ≤ p.M ^ 3 * ‖P‖ * c.gap := by gcongr
lemma abs_lag_le {t : ℝ} (ht : |t| ≤ 2) (P : Plane) :
    |c.lag t P| ≤ p.M ^ 4 * ‖P‖ := by
  have hx : |P 0| ≤ ‖P‖ := PiLp.norm_apply_le P 0
  have hM : 1000 ≤ p.M := M_large p
  unfold lag
  calc
    |P 0 - t * c.ell P| ≤ |P 0| + |t| * |c.ell P| := by
      simpa [abs_mul] using abs_sub (P 0) (t * c.ell P)
    _ ≤ ‖P‖ + 2 * (p.M ^ 3 * ‖P‖) := by gcongr; exact c.abs_ell_le P
    _ = (1 + 2 * p.M ^ 3) * ‖P‖ := by ring
    _ ≤ p.M ^ 4 * ‖P‖ := by
      gcongr
      have h1 : 1 ≤ p.M ^ 3 := one_le_pow₀ (by linarith)
      have h2 : 3 * p.M ^ 3 ≤ p.M ^ 4 := by
        rw [show p.M ^ 4 = p.M * p.M ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
public def ratio (t : ℝ) : ℝ := (t - c.Ix.hi) / c.gap
lemma strictMono_ratio : StrictMono c.ratio := by
  intro a b hab
  exact (div_lt_div_iff_of_pos_right c.gap_pos).mpr (by linarith)
lemma ell_of_ratio {P : Plane} (h : 0 < P 0) :
    c.ell P = c.ratio (P 1 / P 0) * P 0 := by
  rw [ell_eq, ratio]
  field_simp
lemma ell_bit {P : Plane} (hx : c.Ix.interior P) :
    -(ρ p ^ 2) * P 0 ≤ c.ell P ∧ c.ell P ≤ 0 := by
  rw [c.ell_of_ratio hx.1]
  refine ⟨mul_le_mul_of_nonneg_right ?_ hx.1.le, mul_nonpos_of_nonpos_of_nonneg ?_ hx.1.le⟩
  · apply (le_div_iff₀ c.gap_pos).mpr
    have h : c.Ix.hi - c.Ix.lo ≤ ρ p ^ 2 * c.gap := by
      rw [ρ, div_pow, one_pow, one_div_mul_eq_div]
      exact c.triple.nx
    linarith only [h, hx.2.1]
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.2.2]) c.gap_pos.le
lemma ell_anchor {P : Plane} (hy : c.Iy.interior P) :
    P 0 ≤ c.ell P ∧ c.ell P ≤ (1 + ρ p ^ 2) * P 0 := by
  rw [c.ell_of_ratio hy.1]
  constructor
  · apply le_mul_of_one_le_left hy.1.le
    apply (le_div_iff₀ c.gap_pos).mpr
    rw [gap]
    linarith only [hy.2.1]
  · refine mul_le_mul_of_nonneg_right ((div_le_iff₀ c.gap_pos).mpr ?_) hy.1.le
    have h : c.Iy.hi - c.Iy.lo ≤ ρ p ^ 2 * c.gap := by
      rw [ρ, div_pow, one_pow, one_div_mul_eq_div]
      exact c.triple.ny
    linarith only [h, hy.2.2, show c.gap = c.Iy.lo - c.Ix.hi from rfl]
lemma ratio_output {t : ℝ} (ht : t ∈ Set.Icc c.Iw.lo c.Iw.hi) :
    c.ratio t ∈ Set.Icc (1 - 2 * ρ p) (1 - ρ p / 2) := by
  unfold ρ
  rw [show 2 * (1 / (p.q : ℝ)) = 2 / p.q by ring,
    show 1 / (p.q : ℝ) / 2 = 1 / (2 * p.q) by ring]
  exact c.triple.fw t ht
lemma ell_output {P : Plane} (hw : c.Iw.interior P) :
    (1 - 2 * ρ p) * P 0 ≤ c.ell P := by
  rw [c.ell_of_ratio hw.1]
  exact mul_le_mul_of_nonneg_right (c.ratio_output ⟨hw.2.1.le, hw.2.2.le⟩).1 hw.1.le
public def openTime : ℝ := (c.ratio c.Iw.hi)⁻¹
public def closeTime : ℝ := (c.ratio c.Iw.lo)⁻¹
private lemma ratio_lo : 1 - 2 * ρ p ≤ c.ratio c.Iw.lo :=
  (c.ratio_output ⟨le_rfl, c.Iw.sep.le⟩).1
private lemma ratio_hi : c.ratio c.Iw.hi ≤ 1 - ρ p / 2 :=
  (c.ratio_output ⟨c.Iw.sep.le, le_rfl⟩).2
private lemma pos_lo : 0 < c.ratio c.Iw.lo := by
  linarith only [rates p, c.ratio_lo]
private lemma pos_hi : 0 < c.ratio c.Iw.hi :=
  c.pos_lo.trans (c.strictMono_ratio c.Iw.sep)
lemma output_times :
    1 + ρ p / 2 ≤ c.openTime ∧ c.openTime < c.closeTime ∧
      c.closeTime ≤ 1 + 2.5 * ρ p := by
  rcases rates p with ⟨hr, hr', _⟩
  refine ⟨?_, (inv_lt_inv₀ c.pos_hi c.pos_lo).mpr (c.strictMono_ratio c.Iw.sep), ?_⟩
  · rw [openTime, ← one_div]
    apply (le_div_iff₀ c.pos_hi).mpr
    refine (mul_le_mul_of_nonneg_left c.ratio_hi (by positivity)).trans ?_
    nlinarith
  · rw [closeTime, ← one_div]
    apply (div_le_iff₀ c.pos_lo).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left c.ratio_lo (by positivity))
    nlinarith
lemma interior_output_iff {P : Plane} (h : 0 < P 0) :
    c.Iw.interior P ↔ c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
  rw [openTime, closeTime, inv_mul_lt_iff₀ c.pos_hi, lt_inv_mul_iff₀ c.pos_lo,
    ell_of_ratio _ h, mul_lt_mul_iff_left₀ h, mul_lt_mul_iff_left₀ h,
    c.strictMono_ratio.lt_iff_lt, c.strictMono_ratio.lt_iff_lt]
  exact ((and_iff_right h).trans and_comm)
lemma norm_bit {P : Plane} (hx : c.Ix.interior P) : ‖P‖ ≤ (1 + p.M) * P 0 := by
  have h1 := (lt_div_iff₀ hx.1).mp (c.triple.Mx.1.trans_lt hx.2.1)
  have h2 := (div_lt_iff₀ hx.1).mp (hx.2.2.trans_le c.triple.Mx.2)
  have hp := hx.1
  have hm : 0 ≤ p.M := by linarith only [M_large p]
  apply le_of_sq_le_sq _ (by positivity)
  rw [plane_norm_sq]
  have : P 1 ^ 2 ≤ (p.M * P 0) ^ 2 := sq_le_sq' (by linarith only [h1]) h2.le
  linarith only [this, mul_nonneg hm (sq_nonneg (P 0))]
end Frame
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
variable {p : Params}
public structure Grid (c : Frame p) where
  n : ℕ
  size : (n : ℝ) + 3 ≤ Real.exp ((p.B : ℝ) ^ 4)
  cut : Fin (n + 1) → ℝ
  mono : Monotone cut
  first : cut 0 = L p
  last : cut (Fin.last _) = H p
  small (i : Fin n) : cut i.succ - cut i.castSucc ≤ δ p
  has_openTime : c.openTime ∈ Set.range cut
  has_closeTime : c.closeTime ∈ Set.range cut
private def ramp (x : ℝ) : ℝ := Set.projIcc 0 1 zero_le_one x
private lemma ramp_mono : Monotone ramp := Set.monotone_projIcc zero_le_one
private lemma ramp_bound {x y : ℝ} (h : y ≤ x) :
    ramp x - ramp y ≤ x - y :=
  (le_abs_self _).trans ((Set.abs_projIcc_sub_projIcc zero_le_one).trans_eq
    (abs_of_nonneg (sub_nonneg.mpr h)))
private lemma interpolate {l a b h : ℝ} (hla : l ≤ a) (hab : a ≤ b) (hbh : b ≤ h) :
    ∃ f : ℝ → ℝ, Monotone f ∧ f 0 = l ∧ f 1 = a ∧ f 2 = b ∧ f 3 = h ∧
      ∀ x y : ℝ, x ≤ y → f y - f x ≤ (h - l) * (y - x) := by
  refine ⟨fun x ↦ l + (a - l) * ramp x + (b - a) * ramp (x - 1) + (h - b) * ramp (x - 2),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp
    gcongr <;> apply ramp_mono <;> linarith
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · intro x y hxy
    linarith only [
      mul_le_mul_of_nonneg_left (ramp_bound hxy) (sub_nonneg.mpr hla),
      mul_le_mul_of_nonneg_left (ramp_bound (sub_le_sub_right hxy 1)) (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_left (ramp_bound (sub_le_sub_right hxy 2)) (sub_nonneg.mpr hbh)]
lemma Frame.exists_grid (c : Frame p) : Nonempty (Grid c) := by
  have hL : L p ≤ c.openTime := by linarith only [rates p, c.output_times]
  have hH : c.closeTime ≤ H p := by linarith only [rates p, c.output_times]
  obtain ⟨f, fm, f0, f1, f2, f3, hf⟩ := interpolate hL c.output_times.2.1.le hH
  let N : ℕ := p.m ^ 2
  have hB : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
  have hm : 0 < p.m := lt_of_lt_of_le (pow_pos hB _) p.m_lower
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  refine ⟨⟨3 * N, ?_, fun i ↦ f ((i.val : ℝ) / N), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hB1 : (1000000 : ℝ) ≤ p.B := by exact_mod_cast (p.q_lower.trans p.B_lower)
    have h6 : (6 : ℝ) ≤ Real.exp p.B := by linarith [Real.add_one_le_exp (p.B : ℝ)]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from pow_pos hm 2)
    have hNle : (N : ℝ) ≤ Real.exp (2 * p.B) := by
      calc (N : ℝ) = (p.m : ℝ) ^ 2 := by simp [N]
        _ ≤ Real.exp p.B ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) p.m_upper 2
        _ = Real.exp (2 * p.B) := by rw [← Real.exp_nat_mul]; norm_num
    calc
      ((3 * N : ℕ) : ℝ) + 3 = 3 * (N : ℝ) + 3 := by push_cast; ring
      _ ≤ 6 * (N : ℝ) := by linarith
      _ ≤ Real.exp p.B * Real.exp (2 * p.B) := by gcongr
      _ = Real.exp (3 * p.B) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((p.B : ℝ) ^ 4) := by
        apply Real.exp_le_exp.mpr
        have : (3 : ℝ) ≤ (p.B : ℝ) ^ 3 :=
          (by linarith : (3 : ℝ) ≤ p.B).trans (le_self_pow₀ (by linarith) (by decide))
        calc 3 * (p.B : ℝ) ≤ (p.B : ℝ) ^ 3 * p.B := by gcongr
          _ = (p.B : ℝ) ^ 4 := by ring
  · intro i j hij
    apply fm
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hN.le
  · simpa
  · simpa [hN.ne']
  · intro i
    refine (hf _ _ (by gcongr; exact Nat.le_succ _)).trans ?_
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
      add_div, add_sub_cancel_left]
    have hspan : H p - L p = 4 * ρ p := by rw [H, L]; ring
    rw [hspan]
    have hB1 : (1000000 : ℝ) ≤ p.B := by exact_mod_cast (p.q_lower.trans p.B_lower)
    have hq : (0 : ℝ) < p.q := by exact_mod_cast (lt_of_lt_of_le (by decide) p.q_lower)
    have hmb : 16000 * (p.B : ℝ) ≤ p.m := by
      have hm_lo : (p.B : ℝ) ^ 500 ≤ p.m := by exact_mod_cast p.m_lower
      have hB2 : (p.B : ℝ) ^ 2 ≤ (p.B : ℝ) ^ 500 := pow_le_pow_right₀ (by linarith) (by decide)
      nlinarith
    unfold ρ δ Params.a Params.k
    dsimp [N]
    push_cast
    rw [show 4 * (1 / (p.q : ℝ)) * (1 / (p.m : ℝ) ^ 2) = 4 / ((p.q : ℝ) * (p.m : ℝ) ^ 2) by ring,
      show 1 / (10 * (p.q : ℝ) * (4 * (p.m : ℝ) * (p.B : ℝ))) / 100 =
        1 / (4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : 4 * (4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ)) =
        (p.q : ℝ) * (p.m : ℝ) * (16000 * (p.B : ℝ)) := by ring
    rw [this, one_mul, show (p.q : ℝ) * (p.m : ℝ) ^ 2 = (p.q : ℝ) * (p.m : ℝ) * (p.m : ℝ) by ring]
    gcongr
  · exact ⟨⟨N, by omega⟩, by simpa [hN.ne']⟩
  · exact ⟨⟨2 * N, by omega⟩, by simpa [hN.ne']⟩
namespace Grid
variable {c : Frame p} (g : Grid c)
public def fan : Fan g.n where
  x := c.normal
  y := axis
  x_ne_zero := c.normal_ne
  diff_ne := c.normalLag_ne
  cut := g.cut
  mono := g.mono
public abbrev Bin := Fan.Bin g.n
lemma card_le : (Fintype.card g.Bin : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) := by
  simpa [Bin] using g.size
public def time : g.Bin → ℝ
  | .back | .low => L p
  | .mid i => g.cut i.castSucc
  | .high => H p
lemma time_bounds (i : g.Bin) : L p ≤ g.time i ∧ g.time i ≤ H p := by
  have h : L p ≤ H p := by linarith only [rates p]
  cases i with
  | mid i =>
    rw [← g.first, ← g.last]
    exact ⟨g.mono (Fin.zero_le _), g.mono (Fin.le_last _)⟩
  | _ => simp [time, h]
lemma span (i j : g.Bin) : g.time i - g.time j ≤ 4 / p.q := by
  have h : H p - L p = 4 / p.q := by unfold H L ρ; ring
  exact (sub_le_sub (g.time_bounds i).2 (g.time_bounds j).1).trans_eq h
public def IsEnd : g.Bin → Prop
  | .mid i => c.openTime ≤ g.cut i.castSucc ∧ g.cut i.succ ≤ c.closeTime
  | _ => False
open scoped Classical in
public def ends : Finset g.Bin := Finset.univ.filter g.IsEnd
lemma mem_ends {i : g.Bin} : i ∈ g.ends ↔ g.IsEnd i := by
  simp [ends]
lemma end_time_ge {i : g.Bin} (h : i ∈ g.ends) : 1 + ρ p / 2 ≤ g.time i := by
  replace h := g.mem_ends.mp h
  cases i with
  | mid i => exact c.output_times.1.trans h.1
  | _ => exact h.elim
lemma end_of_cover {i : g.Bin} {P : Plane} (h : P ∈ g.fan.cover i)
    (hw : c.Iw.interior P) : i ∈ g.ends := by
  have he : 0 < c.ell P :=
    (mul_pos (by linarith only [rates p]) hw.1).trans_le (c.ell_output hw)
  obtain ⟨hlo, hhi⟩ := (c.interior_output_iff hw.1).mp hw
  apply g.mem_ends.mpr
  cases i with
  | back => exact (he.not_ge h).elim
  | low =>
    have hs : P 0 ≤ L p * c.ell P := by
      rw [← axis_inner, ← g.first]
      exact h.2
    have hlt := (mul_lt_mul_iff_left₀ he).mp (hlo.trans_le hs)
    exfalso
    linarith only [hlt, c.output_times, rates p]
  | high =>
    have hs : H p * c.ell P ≤ P 0 := by
      rw [← axis_inner, ← g.last]
      exact h.2
    have hlt := (mul_lt_mul_iff_left₀ he).mp (hs.trans_lt hhi)
    exfalso
    linarith only [hlt, c.output_times, rates p]
  | mid i =>
    have hbounds : g.cut i.castSucc * c.ell P ≤ P 0 ∧ P 0 ≤ g.cut i.succ * c.ell P := by
      rw [← axis_inner]
      exact h.2
    constructor
    · have hlt := (mul_lt_mul_iff_left₀ he).mp (hlo.trans_le hbounds.2)
      obtain ⟨j, hj⟩ := g.has_openTime
      rw [← hj] at hlt ⊢
      have := g.mono.reflect_lt hlt
      exact g.mono (Nat.le_of_lt_succ this)
    · have hlt := (mul_lt_mul_iff_left₀ he).mp (hbounds.1.trans_lt hhi)
      obtain ⟨j, hj⟩ := g.has_closeTime
      rw [← hj] at hlt ⊢
      have := g.mono.reflect_lt hlt
      exact g.mono this
lemma end_inside {i : g.Bin} {P : Plane} (hi : i ∈ g.ends)
    (h : P ∈ g.fan.inside i) : c.Iw.interior P := by
  replace hi := g.mem_ends.mp hi
  cases i with
  | mid i =>
    have he : 0 < c.ell P := h.1
    have hb : c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
      rw [← axis_inner]
      exact ⟨(mul_le_mul_of_nonneg_right hi.1 he.le).trans_lt h.2.1,
        h.2.2.trans_le (mul_le_mul_of_nonneg_right hi.2 he.le)⟩
    refine (c.interior_output_iff ?_).mpr hb
    exact (mul_pos (by linarith only [c.output_times, rates p]) he).trans hb.1
  | _ => exact hi.elim
lemma stamp {P : Plane} {i : g.Bin} (he : 0 < c.ell P)
    (h : P ∈ g.fan.cover i) :
    (g.time i = L p ∨ g.time i * c.ell P ≤ P 0) ∧
    (g.time i = H p ∨ P 0 ≤ (g.time i + δ p) * c.ell P) := by
  cases i with
  | back => exact (he.not_ge h).elim
  | low =>
    refine ⟨.inl rfl, .inr ?_⟩
    rw [← axis_inner]
    refine h.2.trans (mul_le_mul_of_nonneg_right ?_ he.le)
    change g.cut 0 ≤ L p + _
    linarith only [g.first, rates p]
  | high =>
    refine ⟨.inr ?_, .inl rfl⟩
    rw [← axis_inner, time, ← g.last]
    exact h.2
  | mid i =>
    rw [← axis_inner]
    refine ⟨.inr h.2.1, .inr (h.2.2.trans (mul_le_mul_of_nonneg_right ?_ he.le))⟩
    change g.cut i.succ ≤ g.cut i.castSucc + _
    linarith only [g.small i]
lemma lag_of_cover {P : Plane} {i : g.Bin} (he : 0 < c.ell P)
    (h : P ∈ g.fan.cover i)
    (hl : L p * c.ell P ≤ P 0) (hh : P 0 ≤ H p * c.ell P) :
    0 ≤ c.lag (g.time i) P ∧ c.lag (g.time i) P ≤ δ p * c.ell P := by
  unfold Frame.lag
  constructor
  · exact sub_nonneg.mpr ((g.stamp he h).1.elim (fun heq ↦ heq.symm ▸ hl) id)
  · rcases (g.stamp he h).2 with heq | hle
    · rw [heq]
      exact (sub_nonpos.mpr hh).trans
        (mul_nonneg (by linarith only [rates p]) he.le)
    · linarith only [hle]
end Grid
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Motion ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
variable {p : Params}
public def L' (p : Params) : ℝ := 1 - ρ p / 2
namespace Frame
variable (c : Frame p)
public def Forward (n : ℕ) (P : Plane) : Prop :=
  -(ρ p / 100) - n * δ p ≤ c.lag (L' p) P
public def Target (n : ℕ) (P : Plane) : Prop :=
  0.8 + n * δ p ≤ c.ell P ∧
  P 0 ≤ 1.2 - n * δ p ∧
  c.lag (H p) P ≤ -(n * δ p)
public def Anchor (P : Plane) : Prop :=
  c.Iy.interior P ∨ p.M ^ 10 * ‖P‖ ≤ 1
public def Letter (P : Plane) : Prop :=
  c.Ix.interior P ∨ p.Z * ‖P‖ ≤ 1
lemma tiny {P : Plane} {ε : ℝ} (h : p.M ^ 4 * ‖P‖ ≤ ε) :
    |P 0| ≤ ε ∧ |c.ell P| ≤ ε ∧ ∀ t : ℝ, |t| ≤ 2 → |c.lag t P| ≤ ε := by
  have hM : 1 ≤ p.M := by linarith only [M_large p]
  refine ⟨le_trans (PiLp.norm_apply_le P 0) (le_trans ?_ h),
    (c.abs_ell_le _).trans (le_trans ?_ h),
    fun t ht ↦ (c.abs_lag_le ht _).trans h⟩
  · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by decide)) (by positivity)
private lemma tiny_anchor {P : Plane} (h : p.M ^ 10 * ‖P‖ ≤ 1) :
    p.M ^ 4 * ‖P‖ ≤ ρ p / 100 := by
  have hM : 1000 ≤ p.M := M_large p
  have hq : (0 : ℝ) < p.q := by exact_mod_cast (lt_of_lt_of_le (by decide) p.q_lower)
  unfold ρ
  rw [div_div, le_div_iff₀ (by positivity)]
  calc
    p.M ^ 4 * ‖P‖ * ((p.q : ℝ) * 100) = (100 * (p.q : ℝ) * p.M ^ 4) * ‖P‖ := by ring
    _ ≤ p.M ^ 10 * ‖P‖ := by
      gcongr
      have h1 : 100 * (p.q : ℝ) ≤ p.M := by linarith [p.M_lower]
      have h2 : p.M ≤ p.M ^ 6 := le_self_pow₀ (by linarith) (by decide)
      calc 100 * (p.q : ℝ) * p.M ^ 4 ≤ p.M ^ 6 * p.M ^ 4 := by gcongr; exact h1.trans h2
        _ = p.M ^ 10 := by ring
    _ ≤ 1 := h
lemma tiny_letter {P : Plane} (h : p.Z * ‖P‖ ≤ 1) :
    p.M ^ 4 * ‖P‖ ≤ δ p := by
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
  have hqB : (p.q : ℝ) ≤ p.B := by exact_mod_cast p.B_lower
  have hBm : (p.B : ℝ) ≤ p.m := by
    exact_mod_cast (le_self_pow₀ (le_trans (by decide) (p.q_lower.trans p.B_lower))
      (by decide : 500 ≠ 0)).trans p.m_lower
  have hM : 1000 ≤ p.M := M_large p
  have hBpos : (0 : ℝ) < p.B := by linarith
  have hmpos : (0 : ℝ) < p.m := by linarith
  unfold δ Params.a Params.k
  push_cast
  rw [show 1 / (10 * (p.q : ℝ) * (4 * (p.m : ℝ) * (p.B : ℝ))) / 100 =
    1 / (4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ)) by ring, le_div_iff₀ (by positivity)]
  calc
    p.M ^ 4 * ‖P‖ * (4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ))
        = (4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ) * p.M ^ 4) * ‖P‖ := by ring
    _ ≤ p.Z * ‖P‖ := by
      gcongr
      unfold Params.Z
      rw [mul_pow]
      have h1 : 4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ) ≤ (p.m : ℝ) ^ 4 := by
        have h4 : (4000 : ℝ) ≤ p.m := by linarith
        have hqm : (p.q : ℝ) ≤ p.m := by linarith
        calc 4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ)
            ≤ (p.m : ℝ) * (p.m : ℝ) * (p.m : ℝ) * (p.m : ℝ) := by gcongr
          _ = (p.m : ℝ) ^ 4 := by ring
      have h2 : (p.m : ℝ) ^ 4 ≤ (p.m : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
      have h3 : p.M ^ 4 ≤ p.M ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
      exact mul_le_mul (h1.trans h2) h3 (pow_nonneg (by linarith) _) (pow_nonneg hmpos.le _)
    _ ≤ 1 := h
lemma anchor_forward {P : Plane} (hy : c.Anchor P) : c.Forward 0 P := by
  have hr := (rates p).1
  have hl : 0 < L' p ∧ L' p ≤ 1 := by
    unfold L'
    constructor <;> linarith only [rates p]
  simp only [Forward, Nat.cast_zero, zero_mul, sub_zero]
  rcases hy with hy | hy
  ·
    have hl' : L' p * (1 + ρ p ^ 2) ≤ 1 := by
      unfold L'
      have := mul_le_mul_of_nonneg_left (rates p).2.1 hr.le
      linarith only [this, pow_nonneg hr.le 3, hr]
    unfold lag
    have := mul_le_mul_of_nonneg_left (c.ell_anchor hy).2 hl.1.le
    linarith only [this, mul_le_mul_of_nonneg_right hl' hy.1.le, hr]
  · exact neg_le_of_abs_le ((c.tiny (tiny_anchor hy)).2.2 _ (by rw [abs_of_pos hl.1]; linarith))
lemma anchor_interior {P : Plane} (hy : c.Anchor P) (ht : c.Target 0 P) :
    c.Iy.interior P := by
  rcases hy with hy | hy
  · exact hy
  · have he := le_of_abs_le (c.tiny (tiny_anchor hy)).2.1
    have hlow : 0.8 ≤ c.ell P := by simpa using ht.1
    linarith only [hlow, he, rates p]
lemma endpoint_target {P : Plane} (hs : P 0 ∈ Set.Icc 0.9 1.1) (hw : c.Iw.interior P) :
    c.Target (2 * p.k) P := by
  have he : 0.85 ≤ c.ell P := by
    apply le_trans _ (c.ell_output hw)
    refine le_trans (b := (0.99 : ℝ) * 0.9) (by norm_num) ?_
    exact mul_le_mul (by linarith only [rates p]) hs.1 (by norm_num) (by linarith only [rates p])
  have herr := (cum_slack p le_rfl).2
  refine ⟨by linarith only [he, herr, rates p], by linarith only [hs.2, herr, rates p], ?_⟩
  have hm := ((c.interior_output_iff hw.1).mp hw).2
  have hgap : ρ p / 2 ≤ H p - c.closeTime := by linarith only [c.output_times, rates p]
  have hr := (rates p).1
  have h := mul_le_mul hgap he (by norm_num) (by linarith only [hgap, hr])
  unfold lag
  linarith only [hm, h, hr, herr]
lemma letter_geometry {Q : Plane} (hq : c.Letter Q) :
    -δ p ≤ Q 0 ∧ c.ell Q ≤ δ p ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 2,
      -δ p ≤ c.lag t Q ∧
      (Q 0 ≤ p.a / 4 → c.lag t Q ≤ p.a / 2) ∧
      (4 * p.b ≤ Q 0 → 4 * p.b ≤ c.lag t Q) := by
  rcases hq with hx | hx
  · have ⟨hlo, hhi⟩ := c.ell_bit hx
    have hd : 0 < δ p := by linarith only [rates p]
    have hs := hx.1
    refine ⟨(neg_nonpos.mpr hd.le).trans hs.le, hhi.trans hd.le, fun t ht ↦ ?_⟩
    have hlow : Q 0 ≤ c.lag t Q := by
      unfold lag
      linarith only [mul_nonpos_of_nonneg_of_nonpos ht.1 hhi]
    refine ⟨(neg_nonpos.mpr hd.le).trans (hs.le.trans hlow), fun h ↦ ?_, fun h ↦ h.trans hlow⟩
    unfold lag
    have h1 : ρ p ^ 2 ≤ 1 / 2 := by nlinarith only [(rates p).1, (rates p).2.1]
    linarith only [hlo, h, mul_le_mul_of_nonneg_right h1 hs.le,
      mul_le_mul_of_nonpos_right ht.2 hhi]
  · obtain ⟨hs, he, ht⟩ := c.tiny (tiny_letter hx)
    refine ⟨neg_le_of_abs_le hs, le_of_abs_le he, fun t ht' ↦ ?_⟩
    specialize ht t (by rw [abs_of_nonneg ht'.1]; exact ht'.2)
    refine ⟨neg_le_of_abs_le ht, fun _ ↦
      (le_of_abs_le ht).trans (by linarith only [rates p]), fun h ↦ ?_⟩
    linarith only [le_of_abs_le hs, h, rates p]
lemma step {P Q : Plane} (hq : c.Letter Q) {n : ℕ} :
    (c.Forward n P → c.Forward (n + 1) (Q + P)) ∧
    (c.Target (n + 1) (Q + P) → c.Target n P) := by
  obtain ⟨hs, he, hlag⟩ := c.letter_geometry hq
  unfold Forward Target
  rw [c.lag_add, c.ell_add, c.lag_add]
  push_cast
  constructor
  · have hl : L' p ∈ Set.Icc (0 : ℝ) 2 := by
      unfold L'; constructor <;> linarith only [rates p]
    intro hf
    linarith only [(hlag _ hl).1, hf]
  · have hh : H p ∈ Set.Icc (0 : ℝ) 2 := by constructor <;> linarith only [rates p]
    rintro ⟨hte, hts, htl⟩
    change Q 0 + P 0 ≤ _ at hts
    exact ⟨by linarith only [he, hte], by linarith only [hs, hts],
      by linarith only [htl, (hlag _ hh).1]⟩
lemma pin {P : Plane} {n : ℕ} (hn : n ≤ 2 * p.k)
    (hf : c.Forward n P) (ht : c.Target n P) :
    (0.8 ≤ c.ell P ∧ c.ell P ≤ 2) ∧
      L p * c.ell P ≤ P 0 ∧ P 0 ≤ H p * c.ell P := by
  obtain ⟨he, hs, hlag⟩ := ht
  have herr := cum_slack p hn
  have he' : 0.8 ≤ c.ell P := by linarith only [he, herr.1]
  have hl : L p * c.ell P ≤ P 0 := by
    have hr := (rates p).1
    unfold L
    unfold Forward lag L' at hf
    linarith only [mul_le_mul_of_nonneg_left he' hr.le, hf, herr.2, hr]
  have he'' : 0.99 * c.ell P ≤ P 0 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [rates p]) (by linarith only [he'])) hl
  unfold lag at hlag
  exact ⟨⟨he', by linarith only [he'', hs, herr.1]⟩, hl, by linarith only [hlag, herr.1]⟩
end Frame
namespace Grid
variable {c : Frame p} (g : Grid c)
lemma anchor_time {P : Plane} {i : g.Bin}
    (hy : c.Anchor P) (ht : c.Target 0 P) (hi : P ∈ g.fan.cover i) :
    g.time i ≤ 1 := by
  obtain ⟨⟨he, -⟩, hl, hh⟩ := c.pin (by omega) (c.anchor_forward hy) ht
  have he' : 0 < c.ell P := by linarith only [he]
  have hlag := (g.lag_of_cover he' hi hl hh).1
  apply (mul_le_mul_iff_left₀ he').mp
  rw [one_mul]
  exact (sub_nonneg.mp hlag).trans (c.ell_anchor (c.anchor_interior hy ht)).1
lemma tracked {P : Plane} {n : ℕ} {i : g.Bin} (hn : n ≤ 2 * p.k)
    (hf : c.Forward n P) (ht : c.Target n P) (hi : P ∈ g.fan.cover i) :
    (0.8 ≤ c.ell P ∧ c.ell P ≤ 2) ∧
    0 ≤ c.lag (g.time i) P ∧ c.lag (g.time i) P ≤ p.a / 10 := by
  obtain ⟨he, hl, hh⟩ := c.pin hn hf ht
  have e := g.lag_of_cover (by linarith only [he.1]) hi hl hh
  refine ⟨he, e.1, e.2.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left he.2 (show 0 ≤ δ p by linarith only [rates p]), rates p]
lemma speed {P Q : Plane} {n : ℕ} {i j : g.Bin} (hn : n < 2 * p.k)
    (hq : c.Letter Q) (hf : c.Forward n P) (ht : c.Target (n + 1) (Q + P))
    (hj : P ∈ g.fan.cover j) (hi : Q + P ∈ g.fan.cover i) :
    (Q 0 ≤ p.a / 4 → g.time i - g.time j < p.a) ∧
    (4 * p.b ≤ Q 0 → p.b ≤ g.time i - g.time j) := by
  have hp := (g.tracked hn.le hf ((c.step hq).2 ht) hj).2
  have hr := g.tracked hn ((c.step hq).1 hf) ht hi
  have htime : g.time j ∈ Set.Icc (0 : ℝ) 2 := by
    constructor <;> linarith only [g.time_bounds j, rates p]
  have hl := ((c.letter_geometry hq).2.2 _ htime).2
  have hid := c.lag_sep (g.time j) (g.time i) (Q + P)
  rw [c.lag_add] at hid
  have he : 0 < c.ell (Q + P) := by linarith only [hr.1.1]
  constructor
  · intro hs
    apply (mul_lt_mul_iff_left₀ he).mp
    have ha := (rates p).2.2.1
    linarith only [hid, hl.1 hs, hp.2, hr.2.1, ha, mul_le_mul_of_nonneg_left hr.1.1 ha.le]
  · intro hs
    apply (mul_le_mul_iff_left₀ he).mp
    have hb : 0 ≤ p.b := by linarith only [rates p]
    linarith only [hid, hl.2 hs, hp.1, hr.2.2, rates p, mul_le_mul_of_nonneg_left hr.1.2 hb]
end Grid
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Peel ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
variable {p : Params} {c : Frame p} (g : Grid c)
lemma Grid.control_fast {src dst : g.Bin} {P Q : Plane}
    (hs : P ∈ g.fan.cover src) (hd : P + Q ∈ g.fan.cover dst)
    (h : p.a ≤ g.time dst - g.time src) (he : 0 < c.ell (P + Q)) :
    p.a / 2 * c.ell (P + Q) ≤ p.M ^ 4 * ‖Q‖ := by
  have ha := (rates p).2.2.1
  by_cases hp : 0 < c.ell P
  · let t := g.time src + δ p
    have hSrc : c.lag t P ≤ 0 :=
      sub_nonpos.mpr ((g.stamp hp hs).2.resolve_left
        (by linarith only [h, ha, g.time_bounds dst]))
    have hDst : 0 ≤ c.lag (g.time dst) (P + Q) :=
      sub_nonneg.mpr ((g.stamp he hd).1.resolve_left
        (by linarith only [h, ha, g.time_bounds src]))
    have ht : |t| ≤ 2 := by
      dsimp [t]
      rw [abs_le]
      constructor <;> linarith only [g.time_bounds src, rates p]
    calc
      _ ≤ (g.time dst - t) * c.ell (P + Q) :=
        mul_le_mul_of_nonneg_right (by dsimp [t]; linarith only [h, rates p]) he.le
      _ ≤ c.lag t (P + Q) := by
        rw [c.lag_sep t (g.time dst)]
        linarith only [hDst]
      _ ≤ c.lag t Q := by rw [c.lag_add]; linarith only [hSrc]
      _ ≤ _ := le_of_abs_le (c.abs_lag_le ht _)
  · calc
      _ ≤ c.ell (P + Q) := mul_le_of_le_one_left he.le (by linarith only [rates p])
      _ ≤ c.ell Q := by rw [c.ell_add]; linarith only [hp]
      _ ≤ p.M ^ 3 * ‖Q‖ := le_of_abs_le (c.abs_ell_le Q)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith only [M_large p]) (by decide)) (norm_nonneg _)
public def Frame.h (c : Frame p) (P : Plane) : ℝ := max (10 * c.ell P) 0
variable {u : Plane → ℝ}
private lemma Frame.h_wall (c : Frame p) (P : Plane) :
    c.h P ≤ p.Z * ‖P‖ := by
  have he := le_of_abs_le (c.abs_ell_le P)
  have hM : 1000 ≤ p.M := M_large p
  have hm : (1000000 : ℝ) ≤ p.m := by
    exact_mod_cast (p.q_lower.trans p.B_lower).trans
      ((le_self_pow₀ (le_trans (by decide) (p.q_lower.trans p.B_lower))
        (by decide : 500 ≠ 0)).trans p.m_lower)
  apply max_le
  · calc
      10 * c.ell P ≤ 10 * (p.M ^ 3 * ‖P‖) := by gcongr
      _ = (10 * p.M ^ 3) * ‖P‖ := by ring
      _ ≤ p.Z * ‖P‖ := by
        gcongr
        unfold Params.Z
        rw [mul_pow]
        have h1 : (10 : ℝ) ≤ (p.m : ℝ) ^ 60 :=
          (by linarith : (10 : ℝ) ≤ p.m).trans (le_self_pow₀ (by linarith) (by decide))
        have h2 : p.M ^ 3 ≤ p.M ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
        exact mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (pow_nonneg (Nat.cast_nonneg _) _)
  · unfold Params.Z; positivity
private lemma Frame.pay (c : Frame p)
    (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P)
    (Q : Plane) :
    (20 / p.a * p.M ^ 4) * ‖Q‖ ≤ max (u Q) (p.V * Q 0) := by
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
  have hqB : (p.q : ℝ) ≤ p.B := by exact_mod_cast p.B_lower
  have hBm : (p.B : ℝ) ≤ p.m := by
    exact_mod_cast (le_self_pow₀ (le_trans (by decide) (p.q_lower.trans p.B_lower))
      (by decide : 500 ≠ 0)).trans p.m_lower
  have hM : 1000 ≤ p.M := M_large p
  have hbase : 20 / p.a ≤ (p.m : ℝ) ^ 4 := by
    unfold Params.a Params.k
    push_cast
    rw [div_div_eq_mul_div, div_one]
    have h800 : (800 : ℝ) ≤ p.m := by linarith
    have hqm : (p.q : ℝ) ≤ p.m := by linarith
    calc 20 * (10 * (p.q : ℝ) * (4 * (p.m : ℝ) * (p.B : ℝ)))
        = 800 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ) := by ring
      _ ≤ (p.m : ℝ) * (p.m : ℝ) * (p.m : ℝ) * (p.m : ℝ) := by gcongr
      _ = (p.m : ℝ) ^ 4 := by ring
  by_cases h : c.Ix.interior Q
  · apply le_max_of_le_right
    calc
      _ ≤ (20 / p.a * p.M ^ 4) * ((1 + p.M) * Q 0) :=
        mul_le_mul_of_nonneg_left (c.norm_bit h)
          (mul_nonneg (div_nonneg (by norm_num) (rates p).2.2.1.le) (by positivity))
      _ = (20 / p.a * (p.M ^ 4 * (1 + p.M))) * Q 0 := by ring
      _ ≤ p.V * Q 0 := by
        have hQ : 0 ≤ Q 0 := h.1.le
        gcongr
        unfold Params.V
        rw [mul_pow]
        have h1 : (p.m : ℝ) ^ 4 ≤ (p.m : ℝ) ^ 40 := pow_le_pow_right₀ (by linarith) (by omega)
        have h2 : p.M ^ 4 * (1 + p.M) ≤ p.M ^ 40 := by
          calc p.M ^ 4 * (1 + p.M) ≤ p.M ^ 4 * p.M ^ 2 := by gcongr; nlinarith
            _ = p.M ^ 6 := by ring
            _ ≤ p.M ^ 40 := pow_le_pow_right₀ (by linarith) (by omega)
        exact mul_le_mul (hbase.trans h1) h2
          (mul_nonneg (pow_nonneg (by linarith) _) (by linarith)) (pow_nonneg (Nat.cast_nonneg _) _)
  · apply le_max_of_le_left
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (wx Q h)
    unfold Params.Z
    rw [mul_pow]
    have h1 : (p.m : ℝ) ^ 4 ≤ (p.m : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : p.M ^ 4 ≤ p.M ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
    exact mul_le_mul (hbase.trans h1) h2
      (pow_nonneg (by linarith) _) (pow_nonneg (Nat.cast_nonneg _) _)
theorem Grid.peel
    (hu : ∀ P, 0 ≤ u P) (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P) :
    PeelGeom p u g.fan.inside g.time g.ends c.h where
  nonneg _ := le_max_right _ _
  add P Q := by
    unfold Frame.h
    rw [c.ell_add, mul_add]
    exact max_le (add_le_add (le_max_left ..) (le_max_left ..))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  wall := c.h_wall
  letter P := by
    by_cases h : c.Ix.interior P
    · exact max_le ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) (c.ell_bit h).2).trans (hu P))
        (hu P)
    · exact (c.h_wall P).trans (wx P h)
  read i hi P hp := by
    have hw := g.end_inside hi hp
    have h := c.ell_output hw
    apply le_max_of_le_left
    linarith only [h, mul_le_mul_of_nonneg_right
      (show 1 / 10 ≤ 1 - 2 * ρ p by linarith only [rates p]) hw.1.le]
  slow src dst fast P Q hs hd := by
    have h0 := le_max_of_le_left (c := p.V * Q 0) (hu Q)
    refine max_le ?_ h0
    by_cases he : 0 < c.ell (P + Q)
    · refine le_trans ?_ (c.pay wx Q)
      rw [mul_assoc, div_mul_eq_mul_div]
      apply (le_div_iff₀ (rates p).2.2.1).mpr
      have cover := g.fan.inside_subset_cover
      linarith only [g.control_fast (cover _ hs) (cover _ hd) fast he]
    · linarith only [he, h0]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Transfer ===
section
section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
variable {p : Params}
namespace Frame
variable (c : Frame p)
private def Testable (P : Momentum) (f : Plane → Prop) : Prop :=
  ∀ᶠ x in P.rigid, f x → ∀ᶠ y in P.rigid, f y
private lemma testable {P : Momentum} {f : Plane → Prop} {r : Prop}
    (h : ∀ᶠ x in P.rigid, f x ↔ r) :
    Testable P f :=
  h.mono fun _ hx hx' ↦ h.mono fun _ hy ↦ hy.mpr (hx.mp hx')
private lemma test_forward (P : Momentum) (n : ℕ) : Testable P (c.Forward n) := by
  unfold Forward
  simp only [← c.lag_inner]
  exact testable (P.eventually_inner_ge_iff ..)
private lemma Testable.and {P : Momentum} {f g : Plane → Prop}
    (hf : Testable P f) (hg : Testable P g) : Testable P (fun x ↦ f x ∧ g x) :=
  (Eventually.and hf hg).mono fun _ h hx ↦ (h.1 hx.1).and (h.2 hx.2)
private lemma test_target (P : Momentum) (n : ℕ) : Testable P (c.Target n) := by
  unfold Target ell
  simp only [← axis_inner, ← c.lag_inner]
  exact (testable (P.eventually_inner_ge_iff ..)).and
    ((testable (P.eventually_inner_le_iff ..)).and (testable (P.eventually_inner_le_iff ..)))
private lemma step_rigid {n : ℕ} {P Q R : Momentum} (h : Q.SumsTo P R)
    (hq : ∀ᶠ y in Q.rigid, c.Letter y) :
    ((∀ᶠ x in P.rigid, c.Forward n x) → ∀ᶠ z in R.rigid, c.Forward (n + 1) z) ∧
    ((∀ᶠ z in R.rigid, c.Target (n + 1) z) → ∀ᶠ x in P.rigid, c.Target n x) := by
  constructor
  · intro hf
    obtain ⟨y, x, hy, hx, hz⟩ := h.realize hq hf (c.test_forward _ (n + 1))
    exact hz ((c.step hy).1 hx)
  · intro ht
    obtain ⟨y, x, hy, hx, hz⟩ := h.realize hq (c.test_target _ n) ht
    exact hx ((c.step hy).2 hz)
end Frame
namespace Grid
variable {c : Frame p} (g : Grid c)
public structure Fits (s : Tag.Scene g.Bin) : Prop where
  time : s.time = g.time
  ends : s.ends = g.ends
  anchor {P} (h : P ∈ s.anchor) : ∀ᶠ x in P.rigid, c.Anchor x
  letter {P} (h : P ∈ s.letter) : ∀ᶠ x in P.rigid, c.Letter x
  cone {i P} (h : P ∈ s.cone i) : ∀ᶠ x in P.rigid, x ∈ g.fan.cover i
  safe {i P} (h : P ∈ s.safe i) : ∀ᶠ x in P.rigid, x ∈ g.fan.inside i ∨ p.Z * ‖x‖ ≤ 1
  endpoint {P} (h : P ∈ s.endpoint) :
    ∀ᶠ x in P.rigid, x 0 ∈ Set.Icc 0.9 1.1 ∧ c.Iw.interior x
  rest {P} (h : P ∈ s.rest) :
    ∀ᶠ x in P.rigid, x 0 ∈ Set.Icc 0.9 1.1 ∧ ¬ c.Iw.interior x
variable {g} {s : Tag.Scene g.Bin}
private lemma endpoint_bin (h : g.Fits s) {P : Momentum} {i : g.Bin}
    (he : P ∈ s.endpoint) (hi : P ∈ s.cone i) : i ∈ g.ends := by
  obtain ⟨x, ⟨-, hx⟩, hx'⟩ := ((h.endpoint he).and (h.cone hi)).exists
  exact g.end_of_cover hx' hx
private lemma slack_mono (p : Params) {n m : ℕ} (h : n ≤ m) : n * δ p ≤ m * δ p :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by linarith only [rates p])
theorem speed_scene (h : g.Fits s) :
    Nonempty (Tag.Speed p s) := by
  exact ⟨{
    forward n := {P | ∀ᶠ x in P.rigid, c.Forward n x}
    target n := {P | ∀ᶠ x in P.rigid, c.Target n x}
    forward_mono := by
      intro n m hnm P hp
      refine Eventually.mono hp fun x hx ↦ ?_
      unfold Frame.Forward at hx ⊢
      linarith only [slack_mono p hnm, hx]
    target_anti := by
      intro n m hnm P hp
      refine Eventually.mono hp fun x hx ↦ ?_
      unfold Frame.Target at hx ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [slack_mono p hnm, hx]
    anchor_forward := fun _ hp ↦ (h.anchor hp).mono fun _ ↦ c.anchor_forward
    endpoint_target := fun _ hp ↦ (h.endpoint hp).mono fun _ hx ↦ c.endpoint_target hx.1 hx.2
    step := fun _ ha hq ↦ c.step_rigid ha (h.letter hq)
    speed := by
      intro n i j P Q R hn ha hq hp hr hj hi
      have hlow := Q.eventually_inner_le_iff (EuclideanSpace.single 0 1) (p.a / 4)
      have hhigh := Q.eventually_inner_ge_iff (EuclideanSpace.single 0 1) (4 * p.b)
      simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
        at hlow hhigh
      obtain ⟨y, x, ⟨hy, hyl, hyh⟩, ⟨hx, hx'⟩, hz, hz'⟩ := ha.realize
        ((h.letter hq).and (hlow.and hhigh))
        (Eventually.and hp (h.cone hj))
        (Eventually.and hr (h.cone hi))
      have hs := g.speed hn hy hx hz hx' hz'
      rw [h.time]
      exact ⟨fun hl ↦ hs.1 (hyl.mpr hl), fun hh ↦ hs.2 (hyh.mpr hh)⟩
    gap := by
      intro i j P R hp ht hr hj hi
      obtain ⟨x, hx, hxt, hx'⟩ := ((h.anchor hp).and (Eventually.and ht (h.cone hj))).exists
      rw [h.time, two_k_mul_a]
      linarith only [(rates p).1, g.anchor_time hx hxt hx', g.end_time_ge (endpoint_bin h hr hi)]
    unique := by
      intro i j P ht hi hj
      obtain ⟨x, hxt, hxi, hxj⟩ := (Eventually.and ht ((h.safe hi).and (h.cone hj))).exists
      rcases hxi with hxi | he
      · exact g.fan.unique hxi hxj
      · have hl : 0.8 ≤ c.ell x := by simpa using hxt.1
        linarith only [rates p, hl, le_of_abs_le (c.tiny (Frame.tiny_letter he)).2.1]
    mem_ends := by rw [h.ends]; exact fun he hi ↦ endpoint_bin h he hi
    not_safe := by
      rw [h.ends]
      intro i P hr hi hp
      obtain ⟨x, ⟨hs, hw⟩, hxi⟩ := ((h.rest hr).and (h.safe hp)).exists
      rcases hxi with hxi | he
      · exact hw (g.end_inside hi hxi)
      · linarith only [rates p, hs.1, le_of_abs_le (c.tiny (Frame.tiny_letter he)).1]
  }⟩
end Grid
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Endpoint ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
public def Momentum.ClockHoriz (P : Momentum) : Prop :=
  ((0.9 : ℝ) : EReal) ≤ P.s ∧ P.s ≤ ((1.1 : ℝ) : EReal)
theorem Momentum.clockHoriz_of {p : Plane} :
    (Momentum.of p).ClockHoriz ↔ 0.9 ≤ p 0 ∧ p 0 ≤ 1.1 := by
  simp [ClockHoriz, s, coord, of, evalMomentum, EuclideanSpace.inner_single_left]
namespace ClockSector
public def core (I : ClockSector) (P : Momentum) : Prop :=
  ((0 : ℝ) : EReal) < P.coord !₂[-I.lo, 1] ∧ P.coord !₂[-I.hi, 1] < ((0 : ℝ) : EReal)
public def Endpoint (I : ClockSector) (P : Momentum) : Prop :=
  P.ClockHoriz ∧ I.core P
theorem core_of {p : Plane} {I : ClockSector} (h : 0 < p 0) :
    I.core (Momentum.of p) ↔ I.interior p := by
  simp only [core, Momentum.coord, Momentum.of, evalMomentum, EReal.coe_lt_coe_iff]
  simp [interior, PiLp.inner_apply, Fin.sum_univ_two, h, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
theorem endpoint_of {p : Plane} {I : ClockSector} :
    I.Endpoint (Momentum.of p) ↔
      (0.9 ≤ p 0 ∧ p 0 ≤ 1.1) ∧ I.interior p := by
  rw [Endpoint, Momentum.clockHoriz_of]
  exact and_congr_right fun h => core_of (lt_of_lt_of_le (by norm_num) h.1)
end ClockSector
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.EndpointStable ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Momentum
theorem Momentum.stable_clockHoriz : Stable ClockHoriz :=
  (stableObs_s.ge _).and (stableObs_s.le _)
theorem ClockSector.stable_core (I : ClockSector) : Stable I.core :=
  ((stableObs_coord _).gt _).and ((stableObs_coord _).lt _)
theorem ClockSector.stable_endpoint (I : ClockSector) : Stable I.Endpoint :=
  stable_clockHoriz.and I.stable_core
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Locate ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)
public def aff (i : ℕ) (P : Plane) : ℝ :=
  l.A * P 0 + i * l.C - p.kappa * (2 * p.T * P 0 + P 1)
public def dev (i : ℕ) (P : Plane) : ℝ := |P 0 / i - l.t0|
public def zone (i : ℕ) : Set Plane :=
  {P | l.dev i P < p.w0 ∧ -(2 * p.T) * P 0 ≤ P 1 ∧ P 1 < p.U * P 0}
public def strip (i : ℕ) : Set Plane :=
  {P | l.dev i P ≤ (p.B ^ 3)⁻¹ / 2}
public def penalty (i : ℕ) (P : Plane) : ℝ :=
  p.B ^ 20 * (l.dev i P - (p.B ^ 3)⁻¹)
theorem aff_add (i j : ℕ) (P Q : Plane) :
    l.aff (i + j) (P + Q) = l.aff i P + l.aff j Q := by
  unfold aff
  push_cast
  simp only [PiLp.add_apply]
  ring
variable {l} {i j : ℕ} {P Q : Plane}
private theorem dev_eq (hi : 1 ≤ i) :
    l.dev i P = |P 0 - i * l.t0| / i := by
  have h : 0 < (i : ℝ) := by positivity
  unfold dev
  rw [← abs_of_pos h, ← abs_div]
  rw [abs_of_pos h, sub_div, mul_div_cancel_left₀ _ h.ne']
theorem add_mem_zone (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hP : P ∈ l.zone i) (hQ : Q ∈ l.zone j) :
    P + Q ∈ l.zone (i + j) := by
  rcases hP with ⟨hP, h₁, h₂⟩
  rcases hQ with ⟨hQ, h₃, h₄⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [dev_eq (by omega), div_lt_iff₀ (by positivity)]
    rw [dev_eq hi, div_lt_iff₀ (by positivity)] at hP
    rw [dev_eq hj, div_lt_iff₀ (by positivity)] at hQ
    rw [PiLp.add_apply, Nat.cast_add, add_mul, add_sub_add_comm, mul_add]
    exact (abs_add_le ..).trans_lt (add_lt_add hP hQ)
  · simp only [PiLp.add_apply]; linarith
  · simp only [PiLp.add_apply]; linarith
private theorem three_w0_le : 3 * p.w0 ≤ (p.B ^ 3)⁻¹ / 2 := by
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  rw [Params.w0, ← div_eq_mul_inv, inv_eq_one_div, div_div,
    div_le_div_iff₀ (pow_pos p.B_pos _) (by positivity), one_mul]
  calc 3 * (p.B ^ 3 * 2) = 6 * p.B ^ 3 := by ring
    _ ≤ p.B ^ 12 * p.B ^ 3 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
    _ = p.B ^ 15 := by rw [← pow_add]
private theorem in_band (h : l.dev i P < 2 * (p.B ^ 3)⁻¹) :
    P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) := by
  have hle : 2 * (p.B ^ 3)⁻¹ ≤ p.eta / 2 := by
    rw [Params.eta, ← div_eq_mul_inv, inv_eq_one_div, div_div,
      div_le_div_iff₀ (pow_pos p.B_pos _) (mul_pos (pow_pos p.B_pos _) two_pos)]
    calc 2 * (p.B ^ 2 * 2) = 4 * p.B ^ 2 := by ring
      _ ≤ p.B * p.B ^ 2 := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (by positivity)
      _ = 1 * p.B ^ 3 := by ring
  have hd : |P 0 / i - l.t0| < p.eta / 2 := h.trans_le hle
  obtain ⟨lo, hi⟩ := abs_lt.mp hd
  exact ⟨by linarith [l.t0_mem.1], by linarith [l.t0_mem.2]⟩
theorem zone_strip : l.zone i ⊆ l.strip i := by
  rintro P ⟨h, -⟩
  exact le_trans h.le (by linarith [three_w0_le (p := p), p.w0_pos])
theorem zone_band (h : P ∈ l.zone i) : P 0 / i ∈ Set.Icc 1 (q : ℝ) := by
  obtain ⟨_, _⟩ := in_band (h.1.trans_le
    (by linarith [three_w0_le (p := p), p.w0_pos, inv_pos.mpr (pow_pos p.B_pos 3)]))
  exact ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩
theorem strip_penalty (h : P ∈ l.strip i) : p.B ^ 4 ≤ -l.penalty i P := by
  unfold penalty
  change l.dev i P ≤ _ at h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h1 : (p.B ^ 3)⁻¹ / 2 ≤ -(l.dev i P - (p.B ^ 3)⁻¹) := by linarith
  have h2 : p.B ^ 20 * (p.B ^ 3)⁻¹ = p.B ^ 17 := by
    rw [show p.B ^ 20 = p.B ^ 17 * p.B ^ 3 by ring,
      mul_inv_cancel_right₀ (pow_ne_zero _ p.B_pos.ne')]
  have h3 : 2 * p.B ^ 4 ≤ p.B ^ 17 := calc
    2 * p.B ^ 4 ≤ p.B ^ 13 * p.B ^ 4 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
    _ = p.B ^ 17 := by rw [← pow_add]
  have h4 : p.B ^ 20 * ((p.B ^ 3)⁻¹ / 2) ≤ p.B ^ 20 * -(l.dev i P - (p.B ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith [show p.B ^ 20 * ((p.B ^ 3)⁻¹ / 2) = p.B ^ 17 / 2 by rw [← mul_div_assoc, h2],
    show -(p.B ^ 20 * (l.dev i P - (p.B ^ 3)⁻¹)) = p.B ^ 20 * -(l.dev i P - (p.B ^ 3)⁻¹) by ring]
theorem hz_one {x : ℝ} (hi : 1 ≤ i) (hx : 1 ≤ x / i) : 1 ≤ x :=
  le_trans (by simpa using (show (1 : ℝ) ≤ i from by exact_mod_cast hi))
    ((le_div_iff₀ (by positivity)).mp hx)
theorem zone_one (hi : 1 ≤ i) (h : P ∈ l.zone i) : 1 ≤ P 0 :=
  hz_one hi (zone_band h).1
theorem slope_decomp (hi : 1 ≤ i) :
    l.aff i P = i * (l.A * (P 0 / i) + l.C) -
      p.kappa * (2 * p.T * P 0 + P 1) := by
  have h : 0 < (i : ℝ) := by positivity
  unfold aff
  field_simp
private theorem aff_support (hi : 1 ≤ i) (hin : P 0 / i ∈ Set.Icc 1 (q : ℝ)) :
    l.aff i P + p.kappa * (2 * p.T * P 0 + P 1) ≤ i * p.psi (P 0 / i) := by
  rw [slope_decomp hi, sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (l.support _ hin) (by positivity)
theorem zone_aff (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) :
    l.aff i P ≤ p.B ^ 2 := by
  have hin := zone_band h
  have htilt : 0 ≤ p.kappa * (2 * p.T * P 0 + P 1) :=
    mul_nonneg p.kappa_pos.le (by linarith [h.2.1])
  apply le_trans ((le_add_of_nonneg_right htilt).trans (aff_support hi hin))
  have hψ : p.psi (P 0 / i) ≤ q := p.psi_cover.1 _ hin
  calc (i : ℝ) * p.psi (P 0 / i)
      ≤ i * q := mul_le_mul_of_nonneg_left hψ (by positivity)
    _ ≤ p.B * p.B :=
      mul_le_mul (le_trans (by exact_mod_cast hik) p.k_le) p.q_le (by positivity) p.B_pos.le
    _ = p.B ^ 2 := by ring
private theorem tilt_horiz : p.kappa * p.T = p.sigma :=
  div_mul_cancel₀ _ p.T_pos.ne'
private theorem aff_global :
    l.aff i P ≤ |P 0| + p.kappa * max 0 (-p.T * P 0 - P 1) := by
  have hs : |l.A - p.sigma| ≤ 1 := by
    have : p.sigma ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [p.B_ge]))
    rw [abs_le]
    exact ⟨by linarith [l.A_mem.1], by linarith [l.A_mem.2, p.sigma_pos]⟩
  calc
    _ = (l.A - p.sigma) * P 0 + i * l.C + p.kappa * (-p.T * P 0 - P 1) := by
      unfold aff
      rw [← tilt_horiz]
      ring
    _ ≤ _ := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left (le_max_right ..) p.kappa_pos.le)
      apply le_trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) l.C_nonpos))
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hs
private theorem penalty_far (hi : 1 ≤ i) (hik : i ≤ p.k)
    (h : 2 * (p.B ^ 3)⁻¹ ≤ l.dev i P) :
    |P 0| + p.zeta ≤ l.penalty i P := by
  have hx : |P 0| ≤ i * (l.dev i P + q) := by
    have ht : |l.t0| ≤ q := by
      rw [abs_of_pos (by linarith [l.t0_mem.1, p.eta_pos])]
      linarith [l.t0_mem.2, p.eta_pos]
    rw [dev_eq hi, mul_add, mul_div_cancel₀ _ (by positivity)]
    have := abs_add_le (P 0 - i * l.t0) (i * l.t0)
    rw [sub_add_cancel, abs_mul, Nat.abs_cast] at this
    exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))
  unfold penalty
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hi_le : (i : ℝ) ≤ p.B := le_trans (by exact_mod_cast hik) p.k_le
  have hdev0 : 0 ≤ l.dev i P := abs_nonneg _
  have hx' : |P 0| ≤ p.B * l.dev i P + p.B ^ 2 := calc
    |P 0| ≤ i * (l.dev i P + q) := hx
    _ = i * l.dev i P + i * q := mul_add _ _ _
    _ ≤ p.B * l.dev i P + p.B * p.B :=
      add_le_add (mul_le_mul_of_nonneg_right hi_le hdev0)
        (mul_le_mul hi_le p.q_le (by positivity) p.B_pos.le)
    _ = p.B * l.dev i P + p.B ^ 2 := by ring
  have hz : p.zeta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
  have h4B : 4 * p.B ≤ p.B ^ 20 := calc
    4 * p.B ≤ p.B ^ 19 * p.B :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) p.B_pos.le
    _ = p.B ^ 20 := by ring
  have hB20 : p.B ^ 20 * (p.B ^ 3)⁻¹ = p.B ^ 17 := by
    rw [show p.B ^ 20 = p.B ^ 17 * p.B ^ 3 by ring,
      mul_inv_cancel_right₀ (pow_ne_zero _ p.B_pos.ne')]
  have hconst : 2 * (p.B ^ 2 + 1) ≤ p.B ^ 17 := by
    have h2le : 2 ≤ p.B ^ 2 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
    have h4 : 4 * p.B ^ 2 ≤ p.B ^ 17 := calc
      4 * p.B ^ 2 ≤ p.B ^ 15 * p.B ^ 2 :=
        mul_le_mul_of_nonneg_right
          (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
      _ = p.B ^ 17 := by rw [← pow_add]
    linarith
  have hd1 : p.B ^ 20 / 2 * (l.dev i P / 2) ≤ p.B ^ 20 / 2 * (l.dev i P - (p.B ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd2 : p.B ^ 20 / 2 * (p.B ^ 3)⁻¹ ≤ p.B ^ 20 / 2 * (l.dev i P - (p.B ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd3 : p.B * l.dev i P ≤ p.B ^ 20 / 2 * (l.dev i P / 2) := by
    have := mul_le_mul_of_nonneg_right h4B hdev0
    linarith
  linarith [show p.B ^ 20 / 2 * (p.B ^ 3)⁻¹ = p.B ^ 17 / 2 by rw [div_mul_eq_mul_div, hB20]]
theorem locate (hi : 1 ≤ i) (hik : i ≤ p.k) {d : ℝ}
    (hwall : p.W * max 0 (-p.T * P 0 - P 1) ≤ d)
    (hband : P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) →
      i * p.psi (P 0 / i) ≤ d)
    (hshallow : d + max 0 (l.penalty i P) < l.aff i P + p.zeta) :
    l.aff i P ≤ d + max 0 (l.penalty i P) ∧ P ∈ l.zone i := by
  have hnear : l.dev i P < 2 * (p.B ^ 3)⁻¹ := by
    by_contra! h
    have hpaid := (penalty_far hi hik h).trans (le_max_right 0 _)
    have hpaid' : p.kappa * max 0 (-p.T * P 0 - P 1) ≤ d := by
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      have hkW : p.kappa ≤ p.W :=
        ((div_le_one p.T_pos).mpr
          ((inv_le_one_of_one_le₀ (one_le_pow₀ hB1)).trans (one_le_pow₀ hB1))).trans
          (one_le_pow₀ hB1)
      exact le_trans (mul_le_mul_of_nonneg_right hkW (le_max_left ..)) hwall
    linarith [aff_global (l := l) (i := i) (P := P)]
  have hs : d < l.aff i P + p.zeta :=
    lt_of_le_of_lt (le_add_of_nonneg_right (le_max_left ..)) hshallow
  have hin := in_band hnear
  specialize hband hin
  have hin' : P 0 / i ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [hin.1, p.eta_pos], by linarith [hin.2, p.eta_pos]⟩
  have hone := hz_one hi hin'.1
  have hlo : -(2 * p.T) * P 0 ≤ P 1 := by
    by_contra! h
    have hwall' : p.T * P 0 ≤ max 0 (-p.T * P 0 - P 1) :=
      le_trans (by linarith) (le_max_right ..)
    refine (not_le_of_gt hs) (le_trans ?_ hwall)
    refine le_trans (add_le_add aff_global le_rfl) ?_
    rw [abs_of_pos (by linarith : 0 < P 0)]
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hM : 0 ≤ max 0 (-p.T * P 0 - P 1) := le_max_left ..
    have hP : P 0 ≤ max 0 (-p.T * P 0 - P 1) :=
      (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hB1)).trans hwall'
    have hz : p.zeta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
    have hk : p.kappa ≤ 1 :=
      (div_le_one p.T_pos).mpr ((inv_le_one_of_one_le₀ (one_le_pow₀ hB1)).trans (one_le_pow₀ hB1))
    have h3W : 3 ≤ p.W := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
    linarith [mul_le_mul_of_nonneg_right hk hM, mul_le_mul_of_nonneg_right h3W hM]
  have htn : 0 ≤ p.kappa * (2 * p.T * P 0 + P 1) :=
    mul_nonneg p.kappa_pos.le (by linarith)
  have htilt := (aff_support (l := l) hi hin').trans hband
  constructor
  · linarith [le_max_left (0 : ℝ) (l.penalty i P)]
  refine ⟨?_, hlo, ?_⟩
  · by_contra! h
    have hgap := l.gap _ hin' h
    have hbad : l.aff i P + p.zeta ≤ i * p.psi (P 0 / i) := by
      have hζ := p.zeta_pos
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      rw [slope_decomp hi]
      linear_combination (i : ℝ) * hgap + p.zeta * hi' + htn
    exact (not_le_of_gt hs) (hbad.trans hband)
  · have hr : P 1 < p.zeta / p.kappa := by
      rw [lt_div_iff₀ p.kappa_pos]
      have : 0 ≤ p.kappa * (2 * p.T * P 0) := by
        have := p.kappa_pos
        have := p.T_pos
        positivity
      linarith
    refine hr.trans_le ?_
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hzk : p.zeta / p.kappa = p.B ^ 125 := by
      rw [Params.zeta, Params.kappa, Params.sigma, Params.T]
      have hB0 : p.B ≠ 0 := p.B_pos.ne'
      field_simp
    rw [hzk]
    exact (pow_le_pow_right₀ hB1 (by decide) : p.B ^ 125 ≤ p.U).trans
      (le_mul_of_one_le_right p.U_pos.le hone)
public def ctrl (p : Params q) (P : Plane) := p.B ^ 6000 * (|P 0| + max (-P 1) 0)
public def ctrlZone (p : Params q) : Set Plane :=
  {P | ctrl p P < p.B ^ 4}
private theorem aff_ctrl :
    l.aff 0 P ≤ 2 * (|P 0| + max (-P 1) 0) := by
  calc
    _ ≤ _ := aff_global
    _ ≤ |P 0| + p.kappa * (p.T * |P 0| + max (-P 1) 0) := by
      apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ p.kappa_pos.le)
      have hT := p.T_pos
      refine max_le (add_nonneg (mul_nonneg hT.le (abs_nonneg _)) (le_max_right ..)) ?_
      rw [neg_mul, ← mul_neg, sub_eq_add_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left (neg_le_abs _) hT.le) (le_max_left ..)
    _ ≤ _ := by
      rw [mul_add, ← mul_assoc, tilt_horiz]
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      have hσ : p.sigma ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
      have hκ : p.kappa ≤ 2 :=
        ((div_le_one p.T_pos).mpr (hσ.trans (one_le_pow₀ hB1))).trans (by norm_num)
      linear_combination |P 0| * hσ + (max (-P 1) 0) * hκ
theorem ctrl_dominates : l.aff 0 P ≤ ctrl p P :=
  le_trans aff_ctrl (mul_le_mul_of_nonneg_right
    (le_trans (by linarith [p.B_ge]) (le_self_pow₀ (by linarith [p.B_ge]) (by decide)))
    (by positivity))
theorem ctrl_dominates' (h : P ∉ ctrlZone p) :
    l.aff 0 P + p.zeta ≤ ctrl p P := by
  apply le_trans (add_le_add aff_ctrl le_rfl)
  have hc : p.B ^ 4 ≤ ctrl p P := le_of_not_gt h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hnn : 0 ≤ |P 0| + max (-P 1) 0 := by positivity
  have h1 : 4 ≤ p.B ^ 6000 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
  have h2 : 2 * (|P 0| + max (-P 1) 0) ≤ ctrl p P / 2 := by
    have := mul_le_mul_of_nonneg_right h1 hnn
    unfold ctrl
    linarith
  have hz : p.zeta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
  have h4 : 2 ≤ p.B ^ 4 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
  linarith
private theorem ctrl_small (h : P ∈ ctrlZone p) : |P 0| ≤ p.w0 := by
  change ctrl p P < _ at h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h1 : p.B ^ 19 * |P 0| ≤ p.B ^ 4 := calc
    p.B ^ 19 * |P 0| ≤ p.B ^ 6000 * |P 0| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by decide)) (abs_nonneg _)
    _ ≤ p.B ^ 6000 * (|P 0| + max (-P 1) 0) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right ..)) (by positivity)
    _ ≤ p.B ^ 4 := h.le
  rw [Params.w0, ← one_div, le_div_iff₀ (pow_pos p.B_pos _)]
  have hmul : |P 0| * p.B ^ 15 * p.B ^ 4 ≤ 1 * p.B ^ 4 := by
    linarith [show p.B ^ 19 * |P 0| = |P 0| * p.B ^ 15 * p.B ^ 4 by ring]
  exact le_of_mul_le_mul_right hmul (pow_pos p.B_pos 4)
private theorem ctrl_aff (h : P ∈ ctrlZone p) : l.aff 0 P ≤ 1 := by
  apply le_trans aff_ctrl
  change ctrl p P < _ at h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h2 : 2 * p.B ^ 4 ≤ p.B ^ 6000 := calc
    2 * p.B ^ 4 ≤ p.B ^ 5996 * p.B ^ 4 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
    _ = p.B ^ 6000 := by rw [← pow_add]
  have hmul : 2 * (|P 0| + max (-P 1) 0) * p.B ^ 4 ≤ 1 * p.B ^ 4 := calc
    2 * (|P 0| + max (-P 1) 0) * p.B ^ 4 = 2 * p.B ^ 4 * (|P 0| + max (-P 1) 0) := by ring
    _ ≤ p.B ^ 6000 * (|P 0| + max (-P 1) 0) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ 1 * p.B ^ 4 := by simpa [ctrl] using h.le
  exact le_of_mul_le_mul_right hmul (pow_pos p.B_pos 4)
public def buffer (l : Tangent p p.psi) (i : ℕ) : Set Plane :=
  {P | l.dev i P ≤ 2 * p.w0 ∧ l.aff i P ≤ 1 + p.B ^ 2}
private theorem dev_shift (hi : 1 ≤ i) :
    |l.dev i (P + Q) - l.dev i Q| ≤ |P 0| := by
  apply (abs_abs_sub_abs_le_abs_sub ..).trans
  rw [sub_sub_sub_cancel_right, PiLp.add_apply, add_div, add_sub_cancel_right, abs_div,
    Nat.abs_cast]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast hi)
theorem ctrl_add_buffer (hi : 1 ≤ i) (hik : i ≤ p.k)
    (hc : P ∈ ctrlZone p) (hQ : Q ∈ l.zone i) : P + Q ∈ l.buffer i := by
  constructor
  · have := (dev_shift (l := l) (Q := Q) hi).trans (ctrl_small hc)
    linarith [hQ.1, (abs_le.mp this).2]
  · have he := aff_add l 0 i P Q
    rw [zero_add] at he
    rw [he]
    exact add_le_add (ctrl_aff hc) (zone_aff hi hik hQ)
private theorem zero_ctrlZone : (0 : Plane) ∈ ctrlZone p := by
  have := p.B_pos
  simp [ctrlZone, ctrl, pow_pos this]
theorem zone_buffer (hi : 1 ≤ i) (hik : i ≤ p.k) : l.zone i ⊆ l.buffer i :=
  fun P h => zero_add P ▸ ctrl_add_buffer hi hik zero_ctrlZone h
theorem buffer_shift (hi : 1 ≤ i) (hc : P ∈ ctrlZone p)
    (h : P + Q ∈ l.buffer i) : Q ∈ l.strip i := by
  have := (dev_shift (l := l) (Q := Q) hi).trans (ctrl_small hc)
  have hQ : l.dev i Q ≤ 3 * p.w0 := by
    linarith [h.1, (abs_le.mp this).1]
  exact hQ.trans three_w0_le
theorem buffer_strip : l.buffer i ⊆ l.strip i :=
  fun _ h => h.1.trans (by linarith [three_w0_le (p := p), p.w0_pos])
theorem buffer_paid (h : P ∈ l.buffer i) : l.aff i P + p.zeta ≤ p.B ^ 4 := by
  refine le_trans (add_le_add h.2 le_rfl) ?_
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hz : p.zeta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
  have h2 : 2 ≤ p.B ^ 2 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
  have h4 : 2 * p.B ^ 2 ≤ p.B ^ 4 := calc
    2 * p.B ^ 2 ≤ p.B ^ 2 * p.B ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = p.B ^ 4 := by ring
  linarith
theorem zone_paid (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) :
    l.aff i P + p.zeta ≤ p.B ^ 4 :=
  buffer_paid (zone_buffer hi hik h)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Grades ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}
public abbrev Vec (D : Depth q E) (n : ℕ) := Fin n → D.A
public def Deep (p : Params q) (x : Vec D n) (f : Plane → ℝ) : Prop :=
  ∀ a, D.Has (x a) (fun P => p.c * f P)
variable {x y z : Vec D n} {f g : Plane → ℝ}
namespace Deep
theorem zero : Deep p (0 : Vec D n) f :=
  fun _ => D.zero _
theorem bot : Deep p x 0 := by
  simpa only [Deep, Pi.zero_apply, mul_zero] using! fun a => D.bottom (x a)
theorem mono (hx : Deep p x f) (h : ∀ P, g P ≤ f P) : Deep p x g :=
  fun a => (hx a).mono fun P => mul_le_mul_of_nonneg_left (h P) p.c_pos.le
theorem sup (hx : Deep p x f) (hx' : Deep p x g) :
    Deep p x (fun P => max (f P) (g P)) :=
  fun a => ((hx a).sup (hx' a)).mono fun _ =>
    (mul_max_of_nonneg _ _ p.c_pos.le).le
theorem neg (hx : Deep p x f) : Deep p (-x) f :=
  fun a => (hx a).neg
theorem add (hx : Deep p x f) (hy : Deep p y f) : Deep p (x + y) f :=
  fun a => (hx a).add_same (hy a)
theorem sub (hx : Deep p x f) (hy : Deep p y f) : Deep p (x - y) f :=
  fun a => (hx a).sub_same (hy a)
theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ i ∈ s, Deep p (x i) f) : Deep p (∑ i ∈ s, x i) f := by
  intro a
  rw [Finset.sum_apply]
  exact Depth.sum fun i hi => h i hi a
theorem conv {e : Plane → ℝ} (hx : Deep p x f) (hy : Deep p y g)
    (h : ∀ P Q, e (P + Q) ≤ f P + g Q) : Deep p (x * y) e := by
  intro a
  refine (hx a).mul (hy a) fun P Q => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h P Q) p.c_pos.le
end Deep
public def cap (p : Params q) (S : Set Plane) : Plane → ℝ :=
  S.indicator fun _ => p.B ^ 4
public abbrev High (p : Params q) (x : Vec D n) (S : Set Plane) : Prop :=
  Deep p x (cap p S)
variable {S T U : Set Plane} {P : Plane}
theorem cap_on (h : P ∈ S) : cap p S P = p.B ^ 4 :=
  Set.indicator_of_mem h _
theorem cap_off (h : P ∉ S) : cap p S P = 0 :=
  Set.indicator_of_notMem h _
theorem cap_nonneg : 0 ≤ cap p S P := by
  by_cases h : P ∈ S
  · rw [cap_on h]; positivity
  · exact (cap_off h).ge
theorem Deep.high (hx : Deep p x f) (h : ∀ P ∈ S, p.B ^ 4 ≤ f P) : High p x S := by
  refine (hx.sup bot).mono fun P => ?_
  by_cases hs : P ∈ S
  · rw [cap_on hs]
    exact le_max_of_le_left (h P hs)
  · rw [cap_off hs]
    exact le_max_right _ _
namespace High
theorem restrict (hx : High p x S) (h : T ⊆ S) : High p x T :=
  hx.high fun _ ht => (cap_on (h ht)).ge
theorem union (hx : High p x S) (hx' : High p x T) : High p x (S ∪ T) :=
  (hx.sup hx').high fun _ h =>
    h.elim (fun hs => le_max_of_le_left (cap_on hs).ge)
      (fun ht => le_max_of_le_right (cap_on ht).ge)
theorem mul (hx : High p x S) (hy : High p y T)
    (h : ∀ P Q, P + Q ∈ U → P ∈ S ∨ Q ∈ T) : High p (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hu : P + Q ∈ U
  · rw [cap_on hu]
    rcases h P Q hu with hs | ht
    · rw [cap_on hs]
      exact le_add_of_nonneg_right cap_nonneg
    · rw [cap_on ht]
      exact le_add_of_nonneg_left cap_nonneg
  · rw [cap_off hu]
    exact add_nonneg cap_nonneg cap_nonneg
end High
open scoped Classical in
public def ask (l : Tangent p p.psi) (i : ℕ) (S : Set Plane) (P : Plane) : ℝ :=
  if P ∈ S then l.aff i P else l.aff i P + p.zeta
public abbrev Tight (l : Tangent p p.psi) (i : ℕ) (x : Vec D n) (S : Set Plane) : Prop :=
  Deep p x (l.ask i S)
variable {i j : ℕ}
theorem ask_on (h : P ∈ S) : l.ask i S P = l.aff i P := if_pos h
theorem ask_off (h : P ∉ S) : l.ask i S P = l.aff i P + p.zeta := if_neg h
theorem aff_le_ask : l.aff i P ≤ l.ask i S P := by
  unfold ask
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right p.zeta_pos.le
theorem ask_le : l.ask i S P ≤ l.aff i P + p.zeta := by
  unfold ask
  split
  · exact le_add_of_nonneg_right p.zeta_pos.le
  · exact le_rfl
namespace Tight
theorem enlarge (hx : l.Tight i x S) (h : S ⊆ T) : l.Tight i x T := by
  refine hx.mono fun P => ?_
  by_cases ht : P ∈ T
  · rw [ask_on ht]
    exact aff_le_ask
  · rw [ask_off (mt (@h P) ht)]
    exact ask_le
theorem univ (hx : l.Tight i x S) : l.Tight i x Set.univ :=
  hx.enlarge (Set.subset_univ _)
theorem inter (hx : l.Tight i x S) (hx' : l.Tight i x T) : l.Tight i x (S ∩ T) := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · apply le_max_of_le_right
    by_cases ht : P ∈ T
    · rw [ask_on (Set.mem_inter hs ht)]
      exact aff_le_ask
    · rw [ask_off ht]
      exact ask_le
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le
theorem add (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x + y) S :=
  Deep.add hx hy
theorem sub (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x - y) S :=
  Deep.sub hx hy
theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ a ∈ s, l.Tight i (x a) S) : l.Tight i (∑ a ∈ s, x a) S :=
  Deep.sum h
theorem mul (hx : l.Tight i x S) (hy : l.Tight j y T)
    (h : ∀ P ∈ S, ∀ Q ∈ T, P + Q ∈ U) : l.Tight (i + j) (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hs : P ∈ S
  · by_cases ht : Q ∈ T
    · rw [ask_on (h _ hs _ ht), aff_add]
      exact add_le_add aff_le_ask aff_le_ask
    · refine ask_le.trans ?_
      rw [ask_off ht, aff_add, add_assoc]
      exact add_le_add aff_le_ask le_rfl
  · refine ask_le.trans ?_
    rw [ask_off hs, aff_add, add_right_comm]
    exact add_le_add le_rfl aff_le_ask
theorem cut (hx : l.Tight i x S) (hx' : High p x T)
    (h : ∀ P ∈ S, P ∉ U → P ∈ T ∧ l.aff i P + p.zeta ≤ p.B ^ 4) :
    l.Tight i x U := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · by_cases hu : P ∈ U
    · rw [ask_on hu]
      exact le_max_of_le_left aff_le_ask
    obtain ⟨ht, hle⟩ := h P hs hu
    rw [cap_on ht]
    exact le_max_of_le_right (ask_le.trans hle)
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le
end Tight
public structure Cong (l : Tangent p p.psi) (i : ℕ) (x y : Vec D n) : Prop where
  grade : l.Tight i x Set.univ
  err : l.Tight i (x - y) ∅
theorem Tight.reflCong (hx : l.Tight i x S) : l.Cong i x x :=
  ⟨hx.univ, by rw [sub_self]; exact Deep.zero⟩
theorem Tight.patch (hx : l.Tight i x S) (hy : l.Tight i y S)
    (h : ∀ P ∈ S, l.aff i P + p.zeta ≤ p.B ^ 4) (hdiff : High p (x - y) S) :
    l.Cong i x y :=
  ⟨hx.univ, (hx.sub hy).cut hdiff fun P hs _ => ⟨hs, h P hs⟩⟩
namespace Cong
theorem tight (h : l.Cong i x y) (hx : l.Tight i x S) : l.Tight i y S := by
  simpa only [sub_sub_cancel] using hx.sub (h.err.enlarge (Set.empty_subset S))
theorem symm (h : l.Cong i x y) : l.Cong i y x :=
  ⟨h.tight h.grade, by simpa only [neg_sub] using h.err.neg⟩
theorem trans (h : l.Cong i x y) (h' : l.Cong i y z) : l.Cong i x z :=
  ⟨h.grade, by simpa only [sub_add_sub_cancel] using h.err.add h'.err⟩
variable {x' y' : Vec D n}
theorem sub (h : l.Cong i x x') (h' : l.Cong i y y') : l.Cong i (x - y) (x' - y') :=
  ⟨h.grade.sub h'.grade, by rw [sub_sub_sub_comm]; exact h.err.sub h'.err⟩
theorem mul (h : l.Cong i x x') (h' : l.Cong j y y') :
    l.Cong (i + j) (x * y) (x' * y') := by
  refine ⟨h.grade.mul h'.grade (by simp), ?_⟩
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact Tight.add (h.err.mul h'.grade (by simp)) (h.symm.grade.mul h'.err (by simp))
theorem sum {ι : Type*} {s : Finset ι} {x y : ι → Vec D n}
    (h : ∀ a ∈ s, l.Cong i (x a) (y a)) :
    l.Cong i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).grade, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Tight.sum fun a ha => (h a ha).err
end Cong
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.PsiPL ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} (p : Params q)
lemma psi_isPL {f : Plane → ℝ} (hf : IsPL f) :
    IsPL (fun P => p.psi (f P)) := by
  obtain ⟨s, hs, a, b, eq⟩ := p.psi_isMax
  let F : PL := ⟨f, hf⟩
  let g := s.sup' hs (fun i => a i • F + PL.const (b i))
  convert g.isPL using 1
  ext
  simp [g, eq, F]
public def psiPL (f : PL) : PL :=
  ⟨fun P => p.psi (f P), p.psi_isPL f.isPL⟩
@[simp] lemma psiPL_apply (f : PL) (P : Plane) :
    p.psiPL f P = p.psi (f P) := rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Split ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}
public def lift (D : Depth q E) : Sig n E (ZMod q) →+* Vec D n :=
  D.ι.toRingHom.compLeft (Fin n)
public structure Ready (p : Params q) (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) : Prop where
  pos : 1 ≤ i
  le : i ≤ p.k
  profile : ∃ f, Deep p (lift D x) f ∧
    (∀ P : Plane, p.W * max 0 (-p.T * P 0 - P 1) ≤ f P) ∧
    ∀ P : Plane, P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) →
      i * p.psi (P 0 / i) ≤ f P
public def off (b : p.Bin) : Set Plane :=
  {P | P ∉ b.sector ∧ p.B ^ 4 ≤ p.W * ‖P‖}
variable (l) {i : ℕ} {x : Sig n E (ZMod q)}
theorem penalty_isPL (i : ℕ) : IsPL (l.penalty i) := by
  have hx : IsPL (fun P => P 0) := by
    convert IsPL.pair ⟨PiLp.single 2 0 1, 0⟩ using 1
    ext
    simp [EuclideanSpace.inner_single_left]
  let t := (i : ℝ)⁻¹ • PL.mk _ hx - PL.const l.t0
  let f := (p.B ^ 20) • ((t ⊔ -t) - PL.const ((p.B ^ 3)⁻¹))
  convert f.isPL using 1
  ext
  simp [f, t, penalty, dev, div_eq_inv_mul, abs_eq_max_neg]
private theorem split {f : Plane → ℝ} (hx : Deep p (lift D x) f) (i : ℕ) :
    ∃ y, Deep p y (fun P => f P + max 0 (l.penalty i P)) ∧
         Deep p (lift D x - y) (fun P => f P + max 0 (-l.penalty i P)) := by
  let g := PL.mk _ (l.penalty_isPL i)
  let L := p.c • (0 ⊔ g)
  let R := p.c • (0 ⊔ -g)
  have h : ∀ P : Plane, min (L P) (R P) ≤ 0 := by
    intro P
    rcases le_total (g P) 0 with h | h
    · exact min_le_of_left_le (by simp [L, h])
    · exact min_le_of_right_le (by simp [R, h])
  choose y hy hy' using fun a => D.split (x := x a) (hx a) L R h
  exact ⟨y, fun a => (hy a).mono fun _ => (mul_add ..).le,
    fun a => (hy' a).mono fun _ => (mul_add ..).le⟩
private theorem combine (p : Params q) (x : Vec D n) :
    ∃ S, High p x S ∧ ∀ b : p.Bin, High p x (off b) → off b ⊆ S := by
  classical
  suffices ∀ s : Finset p.Bin, ∃ S, High p x S ∧ ∀ b ∈ s, High p x (off b) → off b ⊆ S from
    by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Deep.bot.high (by simp), by simp⟩
  | @insert b s _ ih =>
    obtain ⟨S, hS, hb⟩ := ih
    by_cases h : High p x (off b)
    · refine ⟨_, h.union hS, fun b' hb' h' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact Set.subset_union_left
      · exact (hb b' hb' h').trans Set.subset_union_right
    · refine ⟨S, hS, fun b' hb' h' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact (h h').elim
      · exact hb b' hb' h'
private theorem exists_rep (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) :
    ∃ y, Ready p D i x →
      l.Tight i y (l.zone i) ∧
      High p (lift D x - y) (l.strip i) ∧
      ∀ b : p.Bin, High p (lift D x) (off b) → High p y (off b) := by
  by_cases hx : Ready p D i x
  swap
  · exact ⟨0, fun h => (hx h).elim⟩
  obtain ⟨f, hf, hwall, hband⟩ := hx.profile
  obtain ⟨S, hS, hall⟩ := combine p (lift D x)
  obtain ⟨y, hy, hy'⟩ := split l (hf.sup hS) i
  refine ⟨y, fun _ => ⟨hy.mono fun P => ?_, hy'.high fun P hP => ?_, fun b hb => ?_⟩⟩
  · refine le_trans ?_ (add_le_add (le_max_left ..) le_rfl)
    rcases lt_or_ge (f P + max 0 (l.penalty i P)) (l.aff i P + p.zeta) with h | h
    · obtain ⟨ha, hP⟩ := locate hx.pos hx.le (hwall P) (hband P) h
      exact (ask_on hP).le.trans ha
    · exact ask_le.trans h
  · apply (le_max_of_le_right (strip_penalty hP)).trans
    exact le_add_of_nonneg_left (le_max_of_le_right cap_nonneg)
  · exact hy.high fun P hP =>
      (le_max_of_le_right (cap_on (hall b hb hP)).ge).trans
        (le_add_of_nonneg_right (le_max_left ..))
variable (D)
public def rep (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  (exists_rep l D i x).choose
public def rem (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  lift D x - l.rep D i x
variable {D}
namespace Ready
theorem tight (hx : Ready p D i x) : l.Tight i (l.rep D i x) (l.zone i) :=
  ((exists_rep l D i x).choose_spec hx).1
theorem rem_high (hx : Ready p D i x) : High p (l.rem D i x) (l.strip i) :=
  ((exists_rep l D i x).choose_spec hx).2.1
theorem high_off (hx : Ready p D i x) {b : p.Bin} (hoff : High p (lift D x) (off b)) :
    High p (l.rep D i x) (off b) :=
  ((exists_rep l D i x).choose_spec hx).2.2 b hoff
theorem rem_off (hx : Ready p D i x) {b : p.Bin} (hoff : High p (lift D x) (off b)) :
    High p (l.rem D i x) (off b) :=
  hoff.sub (hx.high_off l hoff)
theorem tighten (hx : Ready p D i x) {S : Set Plane}
    (h : High p (lift D x) (l.zone i \ S)) : l.Tight i (l.rep D i x) (l.zone i ∩ S) := by
  have hr := (hx.rem_high l).restrict (show l.zone i \ S ⊆ l.strip i from
    Set.sdiff_subset.trans zone_strip)
  have hs : High p (l.rep D i x) (l.zone i \ S) := by
    simpa only [rem, sub_sub_cancel] using h.sub hr
  exact (hx.tight l).cut hs fun P hP hne =>
    ⟨⟨hP, fun hm => hne ⟨hP, hm⟩⟩, zone_paid hx.pos hx.le hP⟩
end Ready
public structure Models (i : ℕ) (x : Sig n E (ZMod q)) (y : Vec D n) : Prop where
  tight : l.Tight i y (l.zone i)
  high : High p (lift D x - y) (l.zone i)
theorem Ready.models (hx : Ready p D i x) : l.Models i x (l.rep D i x) :=
  ⟨hx.tight l, (hx.rem_high l).restrict zone_strip⟩
variable {l} {y : Vec D n}
theorem Models.sub {x' : Sig n E (ZMod q)} {y' : Vec D n}
    (h : l.Models i x y) (h' : l.Models i x' y') : l.Models i (x - x') (y - y') := by
  refine ⟨h.tight.sub h'.tight, ?_⟩
  rw [map_sub, sub_sub_sub_comm]
  exact h.high.sub h'.high
theorem Models.sum {ι : Type*} {s : Finset ι} {x : ι → Sig n E (ZMod q)}
    {y : ι → Vec D n} (h : ∀ a ∈ s, l.Models i (x a) (y a)) :
    l.Models i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).tight, ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact Deep.sum fun a ha => (h a ha).high
theorem Ready.cong (hx : Ready p D i x) (h : l.Models i x y) :
    l.Cong i (l.rep D i x) y := by
  refine (hx.tight l).patch h.tight (fun _ => zone_paid hx.pos hx.le) ?_
  simpa only [sub_sub_sub_cancel_left] using h.high.sub (hx.models l).high
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Action ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}
public def act (D : Depth q E) (π : E → Equiv.Perm (Fin n)) : Vec D n ≃+* Vec D n :=
  scrambleOver D.ι.toRingHom π
theorem act_inv (D : Depth q E) (π : E → Equiv.Perm (Fin n)) :
    act D π⁻¹ = (act D π).symm := scrambleOver_inv ..
theorem act_lift (π : E → Equiv.Perm (Fin n)) (x : Sig n E (ZMod q)) :
    act D π (lift D x) = lift D (scramble π x) :=
  (map_scramble ..).symm
public def col (D : Depth q E) (π : E → Equiv.Perm (Fin n)) (j : Fin n) : Vec D n :=
  fun a => D.ι (permEntry (ZMod q) π a j)
public def PermWall (p : Params q) (D : Depth q E) (π : E → Equiv.Perm (Fin n)) : Prop :=
  ∀ j, Deep p (col D π j) (ctrl p)
variable {π : E → Equiv.Perm (Fin n)} {i : ℕ} {x y : Vec D n}
namespace PermWall
theorem inv (h : PermWall p D π) : PermWall p D π⁻¹ := by
  intro j a
  unfold col
  rw [permEntry_inv]
  exact h a j
theorem tight (h : PermWall p D π) (j : Fin n) :
    l.Tight 0 (col D π j) (ctrlZone p) := by
  refine (h j).mono fun P => ?_
  by_cases hc : P ∈ ctrlZone p
  · rw [ask_on hc]
    exact ctrl_dominates
  · rw [ask_off hc]
    exact ctrl_dominates' hc
theorem high (h : PermWall p D π) (j : Fin n) : High p (col D π j) (ctrlZone p)ᶜ :=
  (h j).high fun _ hP => le_of_not_gt hP
end PermWall
private theorem act_eq :
    act D π x = ∑ j, col D π j * (fun _ => x j) := by
  funext a
  rw [Finset.sum_apply]
  exact scrambleOver_apply ..
theorem Tight.action {S T : Set Plane} (hx : l.Tight i x S)
    (h : PermWall p D π) (hadd : ∀ P ∈ ctrlZone p, ∀ Q ∈ S, P + Q ∈ T) :
    l.Tight i (act D π x) T := by
  rw [act_eq, ← zero_add i]
  exact Tight.sum fun j _ => (h.tight j).mul (fun _ => hx j) hadd
theorem Cong.action (hxy : l.Cong i x y) (h : PermWall p D π) :
    l.Cong i (act D π x) (act D π y) := by
  refine ⟨hxy.grade.action h (by simp), ?_⟩
  rw [← map_sub]
  exact hxy.err.action h (by simp)
private theorem high_buffer (hi : 1 ≤ i) (hx : High p x (l.strip i))
    (h : PermWall p D π) : High p (act D π x) (l.buffer i) := by
  rw [act_eq]
  refine Deep.sum fun j _ =>
    (h.high j).mul (T := l.strip i) (fun _ => hx j) fun P Q hm => ?_
  by_cases hc : P ∈ ctrlZone p
  · exact Or.inr (buffer_shift hi hc hm)
  · exact Or.inl hc
theorem Ready.action (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (hy : Ready p D i (scramble π x)) (h : PermWall p D π) :
    l.Cong i (l.rep D i (scramble π x)) (act D π (l.rep D i x)) := by
  refine ((hy.tight l).enlarge (zone_buffer hx.pos hx.le)).patch
    ((hx.tight l).action h fun _ hc _ => ctrl_add_buffer hx.pos hx.le hc)
    (fun _ => buffer_paid) ?_
  simpa only [rem, map_sub, act_lift, sub_sub_sub_cancel_left] using
    (high_buffer hx.pos (hx.rem_high l) h).sub ((hy.rem_high l).restrict buffer_strip)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Target ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} (p : Params q)
public def boostRegion : Set Plane :=
  {P | P 0 / p.k ∈ Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta) ∧
       slope P ∈ Set.Icc 1 p.T}
public def boostDep : Plane → ℝ :=
  p.boostRegion.indicator fun P => p.c * (1 + p.sigma) * p.k * p.psi (P 0 / p.k)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Zones ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)
variable {l} {i j : ℕ} {P Q : Plane}
theorem zone_pos (hi : 1 ≤ i) (h : P ∈ l.zone i) : 0 < P 0 :=
  lt_of_lt_of_le zero_lt_one (zone_one hi h)
theorem zone_upper (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) : P 0 ≤ p.B ^ 2 := by
  have := (div_le_iff₀ (by positivity : 0 < (i : ℝ))).mp (zone_band h).2
  exact this.trans <| by
    rw [sq]
    exact mul_le_mul p.q_le (le_trans (by exact_mod_cast hik) p.k_le) (by positivity) p.B_pos.le
theorem zone_slope (hi : 1 ≤ i) (h : P ∈ l.zone i) : |slope P| < p.U := by
  have hp := zone_pos hi h
  rw [abs_lt, slope, lt_div_iff₀ hp, div_lt_iff₀ hp]
  have h2T : 2 * p.T < p.U := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have h2 : (2 : ℝ) < p.B ^ 10 :=
      lt_of_lt_of_le (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
    calc 2 * p.T < p.B ^ 10 * p.B ^ 120 := mul_lt_mul_of_pos_right h2 p.T_pos
      _ = p.U := by rw [Params.U, ← pow_add]
  exact ⟨lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (neg_lt_neg h2T) hp)
    h.2.1, h.2.2⟩
theorem zone_ratio (hi : 1 ≤ i) (hP : P ∈ l.zone i) (hQ : Q ∈ l.zone 1) :
    |Q 0 / P 0 - 1 / i| ≤ p.chi := by
  have hp := zone_pos hi hP
  have hp' := zone_one hi hP
  have ht : |Q 0 - P 0 / i| ≤ 2 * p.w0 := by
    have hq : |Q 0 - l.t0| ≤ p.w0 := by simpa [dev] using hQ.1.le
    have hpp : |l.t0 - P 0 / i| ≤ p.w0 := by rw [abs_sub_comm]; exact hP.1.le
    rw [two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add hq hpp)
  calc
    _ = |(Q 0 - P 0 / i) / P 0| := by congr 1; field_simp
    _ ≤ 2 * p.w0 := by
      rw [abs_div, abs_of_pos hp]
      exact (div_le_self (abs_nonneg _) hp').trans ht
    _ ≤ _ := by
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      rw [Params.w0, Params.chi, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos p.B_pos _) (pow_pos p.B_pos _), one_mul]
      calc 2 * p.B ^ 12 ≤ p.B ^ 3 * p.B ^ 12 :=
          mul_le_mul_of_nonneg_right
            (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
        _ = p.B ^ 15 := by rw [← pow_add]
theorem strip_of_pin (hP : P ∈ l.zone i)
    (h : |Q 0 / j - P 0 / i| ≤ (p.B ^ 8)⁻¹) : Q ∈ l.strip j := by
  apply le_trans (abs_sub_le _ (P 0 / i) _)
  refine le_trans (add_le_add h hP.1.le) ?_
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hw : p.w0 ≤ (p.B ^ 8)⁻¹ :=
    inv_anti₀ (pow_pos p.B_pos _) (pow_le_pow_right₀ hB1 (by decide))
  have h4 : 4 * p.B ^ 3 ≤ p.B ^ 8 := calc
    4 * p.B ^ 3 ≤ p.B ^ 5 * p.B ^ 3 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
    _ = p.B ^ 8 := by rw [← pow_add]
  have h2 : 2 * (p.B ^ 8)⁻¹ ≤ (p.B ^ 3)⁻¹ / 2 := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_div,
      div_le_div_iff₀ (pow_pos p.B_pos _) (by positivity)]
    linarith
  linarith
public def contact (l : Tangent p p.psi) : Set Plane :=
  {P ∈ p.boostRegion | l.A * (P 0 / p.k) + l.C = p.psi (P 0 / p.k)}
theorem cover (p : Params q) :
    ∃ S : Finset (Tangent p p.psi), ∀ P ∈ p.boostRegion, ∃ l ∈ S, P ∈ l.contact := by
  obtain ⟨S, hS⟩ := p.psi_cover.2
  refine ⟨S, fun P hP => ?_⟩
  obtain ⟨l, hl, h⟩ := hS _ hP.1
  exact ⟨l, hl, hP, h⟩
theorem contact_zone : l.contact ⊆ l.zone p.k := by
  rintro P ⟨⟨⟨hl, hu⟩, hs⟩, he⟩
  have hin : P 0 / p.k ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩
  have hp : 0 < P 0 := lt_of_lt_of_le zero_lt_one (hz_one p.k_pos hin.1)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    linarith [l.gap _ hin h, p.zeta_pos]
  · rw [← le_div_iff₀ hp]
    exact le_trans (by linarith [p.T_pos]) hs.1
  · rw [← div_lt_iff₀ hp]
    exact hs.2.trans_lt (pow_lt_pow_right₀ (by linarith [p.B_ge]) (by decide))
theorem contact_strip_unit (h : P ∈ l.contact) : (p.k : ℝ)⁻¹ • P ∈ l.strip 1 := by
  have hs := zone_strip (contact_zone h)
  change |P 0 / p.k - l.t0| ≤ _ at hs
  simpa [strip, dev, div_eq_inv_mul] using hs
public def goal (p : Params q) (P : Plane) : ℝ := (1 + p.sigma) * p.k * p.psi (P 0 / p.k)
theorem goal_bound (h : P ∈ l.contact) : goal p P ≤ l.aff p.k P + p.zeta := by
  rw [slope_decomp p.k_pos, h.2]
  have hZ := contact_zone h
  have hx := zone_upper p.k_pos le_rfl hZ
  have hy : P 1 ≤ p.T * P 0 :=
    (div_le_iff₀ (zone_pos p.k_pos hZ)).mp h.1.2.2
  have hz : p.psi (P 0 / p.k) ≤ q := p.psi_cover.1 _ (zone_band hZ)
  have hsum :
      p.sigma * p.k * p.psi (P 0 / p.k) +
        p.kappa * (2 * p.T * P 0 + P 1) ≤ p.zeta := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have h1 : p.sigma * p.k * p.psi (P 0 / p.k) ≤ p.sigma * p.B ^ 2 := calc
      p.sigma * p.k * p.psi (P 0 / p.k)
          ≤ p.sigma * p.k * q := mul_le_mul_of_nonneg_left hz (mul_nonneg p.sigma_pos.le (Nat.cast_nonneg _))
      _ ≤ p.sigma * p.B * p.B := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul p.k_le p.q_le (by positivity) p.B_pos.le) p.sigma_pos.le
      _ = p.sigma * p.B ^ 2 := by ring
    have h2 : p.kappa * (2 * p.T * P 0 + P 1) ≤ 3 * p.sigma * p.B ^ 2 := calc
      p.kappa * (2 * p.T * P 0 + P 1)
          ≤ p.kappa * (3 * p.T * P 0) :=
            mul_le_mul_of_nonneg_left (by linarith) p.kappa_pos.le
      _ = 3 * p.sigma * P 0 := by rw [Params.kappa]; field_simp [p.T_pos.ne']
      _ ≤ 3 * p.sigma * p.B ^ 2 := mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) p.sigma_pos.le)
    have h4 : 4 * p.sigma * p.B ^ 2 ≤ p.zeta := by
      rw [Params.sigma, Params.zeta, ← div_eq_mul_inv, div_mul_eq_mul_div, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos p.B_pos _) (pow_pos p.B_pos _), one_mul]
      calc 4 * p.B ^ 2 * p.B ^ 40 = 4 * p.B ^ 42 := by ring
        _ ≤ p.B ^ 3 * p.B ^ 42 :=
          mul_le_mul_of_nonneg_right
            (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
        _ = p.B ^ 45 := by ring
    linarith
  unfold goal
  linear_combination hsum
theorem goal_small (h : P ∈ l.contact) : goal p P ≤ p.B ^ 4 :=
  (goal_bound h).trans (zone_paid p.k_pos le_rfl (contact_zone h))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Multiply ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}
public def down (p : Params q) : Set Plane := {P | slope P ≤ -(2 * p.g)}
public def up (p : Params q) : Set Plane := {P | 2 * p.g ≤ slope P}
public def routed (l : Tangent p p.psi) (i : ℕ) (b c : p.Bin) : Set Plane :=
  {P ∈ l.zone (i + 1) | ∃ w, b.Retain c w (i + 1) ∧ slope P ∈ w.I}
open Params (Bin)
variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}
theorem off_zone (hi : 1 ≤ i) (hz : P ∈ l.zone i) (h : P ∉ b.sector) : P ∈ off b := by
  have : 1 ≤ ‖P‖ :=
    (zone_one hi hz).trans ((le_abs_self _).trans (PiLp.norm_apply_le P 0))
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  exact ⟨h, (pow_le_pow_right₀ hB1 (by decide) : p.B ^ 4 ≤ p.W).trans
    (le_mul_of_one_le_right p.W_pos.le this)⟩
theorem Ready.sector (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (ho : High p (lift D x) (off b)) :
    l.Tight i (l.rep D i x) (l.zone i ∩ b.sector) :=
  hx.tighten l (ho.restrict fun _ h => off_zone hx.pos h.1 h.2)
private theorem add_routed (hi : 1 ≤ i)
    (hP : P ∈ (l.zone 1 ∩ b.sector) ∩ down p)
    (hQ : Q ∈ (l.zone i ∩ c.sector) ∩ up p) : P + Q ∈ l.routed i b c := by
  rcases hP with ⟨⟨hzP, hsP⟩, hd⟩
  rcases hQ with ⟨⟨hzQ, hsQ⟩, hu⟩
  have hz : P + Q ∈ l.zone (i + 1) := add_comm 1 i ▸ add_mem_zone le_rfl hi hzP hzQ
  have hp := zone_pos le_rfl hzP
  have hq := zone_pos hi hzQ
  have rb := Bin.reg_of_mem hsP hp (zone_slope le_rfl hzP).le
  have rc := Bin.reg_of_mem hsQ hq (zone_slope hi hzQ).le
  have hb := (rb.sector hsP).2
  have hc := (rc.sector hsQ).2
  exact ⟨hz, Bin.exists_retain (Bin.acceptX rb hb hd) (Bin.acceptY rc hc hu)
    hp hq rfl hb hc (zone_ratio (Nat.succ_pos _) hz hzP)⟩
private theorem sector_routed (h : b.Retain c w (i + 1)) :
    l.zone (i + 1) ∩ w.sector ⊆ l.routed i b c :=
  fun _ hp => ⟨hp.1, w, h, (h.regW.sector hp.2).2⟩
private theorem off_routed (h : ¬b.Retain c w (i + 1)) :
    l.routed i b c ⊆ off w := by
  rintro P ⟨hz, w', h', hs⟩
  have hi := Nat.succ_pos i
  refine off_zone hi hz fun hw => ?_
  have e : w = w' := p.fan.unique hw (h'.regW.cover (zone_pos hi hz) hs)
  exact h (e.symm ▸ h')
private theorem pin (hi : 1 ≤ i) (hik : i + 1 ≤ p.k)
    (h : P + Q ∈ l.routed i b c) (hp : P ∉ off b) (hq : Q ∉ off c) :
    P ∈ l.strip 1 ∧ Q ∈ l.strip i := by
  have near {u : p.Bin} {X : Plane} (hx : X ∉ off u) :
      X ∈ u.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4 :=
    or_iff_not_imp_left.mpr fun hn => le_of_not_ge fun h' => hx ⟨hn, h'⟩
  rcases h with ⟨hz, w, hr, hs⟩
  have hi' := Nat.succ_pos i
  obtain ⟨hP, hQ⟩ := hr.pin_of_near hi (near hp) (near hq) rfl
    (zone_pos hi' hz) (zone_upper hi' hik hz) hs
  exact ⟨strip_of_pin hz (by simpa using hP), strip_of_pin hz hQ⟩
variable {x y : Sig n E (ZMod q)} {z : p.Bin → Sig n E (ZMod q)} {s : Finset p.Bin}
private theorem product_high
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c)) :
    High p (lift D (x * y) - l.rep D 1 x * l.rep D i y) (l.routed i b c) := by
  rw [map_mul, show lift D x * lift D y - l.rep D 1 x * l.rep D i y =
    l.rem D 1 x * lift D y + l.rep D 1 x * l.rem D i y by
      unfold rem; rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  refine Deep.add
    (((hx.rem_off l hb).union (hx.rem_high l)).mul hc fun P Q h => ?_)
    ((hx.high_off l hb).mul ((hy.rem_off l hc).union (hy.rem_high l)) fun P Q h => ?_)
  · by_cases hp : P ∈ off b
    · exact Or.inl (Or.inl hp)
    by_cases hq : Q ∈ off c
    · exact Or.inr hq
    exact Or.inl (Or.inr (pin hy.pos hik h hp hq).1)
  · by_cases hp : P ∈ off b
    · exact Or.inl hp
    by_cases hq : Q ∈ off c
    · exact Or.inr (Or.inl hq)
    exact Or.inr (Or.inr (pin hy.pos hik h hp hq).2)
private theorem sum_high
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) :
    High p (lift D (∑ w, z w) - ∑ w ∈ s, l.rep D (i + 1) (z w)) (l.routed i b c) := by
  classical
  rw [map_sum, ← Finset.sum_sdiff (Finset.subset_univ s), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  exact Deep.add
    (Deep.sum fun w h => (hw w).restrict (off_routed fun hr =>
      (Finset.mem_sdiff.mp h).2 ((hs w).mpr hr)))
    (Deep.sum fun w h => ((hz w h).rem_high l).restrict fun _ hp => zone_strip hp.1)
theorem multiply
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c))
    (hd : l.Tight 1 (l.rep D 1 x) (down p)) (hu : l.Tight i (l.rep D i y) (up p))
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) (he : ∑ w, z w = x * y) :
    l.Cong (i + 1) (∑ w ∈ s, l.rep D (i + 1) (z w)) (l.rep D 1 x * l.rep D i y) := by
  refine Tight.patch (S := l.routed i b c) ?_ ?_
    (fun _ hp => zone_paid (Nat.succ_pos _) hik hp.1) ?_
  · exact Tight.sum fun w h =>
      ((hz w h).sector l (hw w)).enlarge (sector_routed ((hs w).mp h))
  · rw [add_comm i 1]
    exact ((hx.sector l hb).inter hd).mul ((hy.sector l hc).inter hu) fun _ hp _ =>
      add_routed hy.pos hp
  · simpa only [he, sub_sub_sub_cancel_left] using
      (product_high (l := l) hik hx hy hb hc).sub (sum_high hs hz hw)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S S' X Y Z : Type}
theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]
theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]
theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]
theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]
@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]
theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]
theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
namespace Wires
public def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet
theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]
theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)
public def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit
public def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X
public def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty
theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))
public def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2
theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))
theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i
end Wires
variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}
theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩
theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩
theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩
theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)
theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f
theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)
theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z
theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha
theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)
theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩
namespace ShortSupply
theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩
theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩
theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩
theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)
theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
end ShortSupply
theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))
theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp
theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp
theorem Wires.tp (W : Wires S) : TP W.layout (W.tensor ℂ) W.cost := W.supply.tp
theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp
namespace TP
theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl
theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h
theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..
theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp
theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)
theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)
theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])
theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))
theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]
theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]
theorem move [Finite X] [Finite Y] {t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) (s : S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y) := by
  let M := L.prod (Layout.atom s Y)
  have hf : (M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)) := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : M.At s Prod.snd := fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg
end TP
namespace Width
variable {A B : Set S}
theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))
theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X
end Width
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Local ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor
variable {K : Type} [Field K]
public abbrev LocalIndex (K : Type) [Field K] := Option (K →+* ℂ)
public def DyadicBound (a : ℝ) (x : K) : Prop :=
  ∃ (k : ℤ), k ≤ a ∧ ∃ d : ℕ, Odd d ∧ IsIntegral ℤ (x * 2 ^ k * d)
namespace DyadicBound
variable {x y : K} {a b : ℝ}
lemma mono (hx : DyadicBound a x) (h : a ≤ b) : DyadicBound b x := by
  obtain ⟨k, hk, d⟩ := hx
  exact ⟨k, hk.trans h, d⟩
lemma zero : DyadicBound a (0 : K) :=
  ⟨⌊a⌋, Int.floor_le _, 1, odd_one, by simp [isIntegral_zero]⟩
lemma of_int (h : IsIntegral ℤ x) : DyadicBound 0 x :=
  ⟨0, by simp, 1, odd_one, by simpa⟩
lemma neg (hx : DyadicBound a x) : DyadicBound a (-x) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  exact ⟨k, hk, d, hd, by rw [neg_mul, neg_mul]; exact h.neg⟩
variable [CharZero K]
lemma mul (hx : DyadicBound a x) (hy : DyadicBound b y) :
    DyadicBound (a+b) (x*y) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  obtain ⟨l, hl, e, he, h'⟩ := hy
  refine ⟨k+l, by rw [Int.cast_add]; exact add_le_add hk hl, d*e, hd.mul he, ?_⟩
  rw [zpow_add₀ (by norm_num), Nat.cast_mul, mul_mul_mul_comm x y,
    mul_mul_mul_comm (x * _) (y * _)]
  exact h.mul h'
lemma at_floor (hx : DyadicBound a x) :
    ∃ d : ℕ, Odd d ∧ IsIntegral ℤ (x * 2 ^ ⌊a⌋ * d) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  have := Int.le_floor.mpr hk
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊a⌋ = k + n := ⟨(⌊a⌋-k).toNat, by omega⟩
  refine ⟨d, hd, ?_⟩
  rw [hn, zpow_add₀ (by norm_num), zpow_natCast, ← mul_assoc, mul_right_comm]
  exact h.mul ((show IsIntegral ℤ (2:K) by simpa using isIntegral_natCast (B:=K) 2).pow _)
lemma add (hx : DyadicBound a x) (hy : DyadicBound a y) : DyadicBound a (x+y) := by
  obtain ⟨d, hd, h⟩ := hx.at_floor
  obtain ⟨e, he, h'⟩ := hy.at_floor
  refine ⟨⌊a⌋, Int.floor_le _, d*e, hd.mul he, ?_⟩
  rw [add_mul, add_mul, Nat.cast_mul, ← mul_assoc, mul_comm (d:K) e, ← mul_assoc (y * _)]
  exact (h.mul (isIntegral_natCast _)).add (h'.mul (isIntegral_natCast _))
lemma sum {I : Type*} (s : Finset I) (f : I → K) (h : ∀ i ∈ s, DyadicBound a (f i)) :
    DyadicBound a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
lemma int_floor (hx : DyadicBound a x) (hi : IsIntegral ℤ x) :
    IsIntegral ℤ (x * 2 ^ ⌊a⌋) := by
  obtain ⟨d, hd, h⟩ := hx.at_floor
  let n := (-⌊a⌋).toNat
  have co := (Nat.coprime_two_right.mpr hd).pow_right n
  have h' : IsIntegral ℤ (x * 2 ^ ⌊a⌋ * (2:K)^n) := by
    rw [mul_assoc, ← zpow_natCast (2:K) n, ← zpow_add₀ (by norm_num)]
    refine hi.mul ?_
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ⌊a⌋ + n by unfold n; omega)
    rw [hm, zpow_natCast]
    simpa using isIntegral_natCast (B:=K) (2^m)
  have e := Nat.gcd_eq_gcd_ab d (2^n)
  rw [co] at e
  have e' := congrArg (Int.cast : ℤ → K) e
  push_cast at e'
  rw [← mul_one (x * _), e', mul_add, ← mul_assoc, ← mul_assoc (x * _) ((2:K)^n)]
  exact (h.mul (isIntegral_intCast _)).add (h'.mul (isIntegral_intCast _))
end DyadicBound
section
variable [NumberField K]
public def tax (u : LocalIndex K → ℝ) : ℝ :=
  (∑ σ : K →+* ℂ, (u (some σ) + u none)) / (2 * Fintype.card (K →+* ℂ))
theorem tax_const (x : ℝ) : tax (K:=K) (fun _ => x) = x := by
  unfold tax
  rw [div_eq_iff (by positivity)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring
theorem tax_add (u v : LocalIndex K → ℝ) :
    tax (fun t => u t + v t) = tax u + tax v := by
  unfold tax
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem tax_scale (c : ℝ) (u : LocalIndex K → ℝ) :
    tax (fun t => c * u t) = c * tax u := by
  unfold tax
  simp only [← mul_add, ← Finset.mul_sum, mul_div_assoc]
theorem tax_neg_iff (u : LocalIndex K → ℝ) :
    tax u < 0 ↔ ∑ σ, (u (some σ) + u none) < 0 := by
  rw [tax, div_lt_iff₀ (by positivity), zero_mul]
private theorem prod_lb (y : K) (hi : IsIntegral ℤ y) (hy : y ≠ 0) :
    1 ≤ ∏ σ : K →+* ℂ, ‖σ y‖ := by
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ : K →+* ℂ => ‖σ y‖)
      (fun τ => ‖τ y‖) (fun _ => rfl),
    ← norm_prod, ← Algebra.norm_eq_prod_embeddings]
  let z : NumberField.RingOfIntegers K := ⟨y, hi⟩
  rw [show y = z from rfl, ← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr
    (show z ≠ 0 from fun h => hy (congrArg Subtype.val h)))
theorem exit_zero (u : LocalIndex K → ℝ) (x : K) (hi : IsIntegral ℤ x)
    (hu : tax u < 0)
    (ha : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (2:ℝ) ^ (u (some σ)))
    (hd : DyadicBound (u none) x) : x = 0 := by
  by_contra hx
  refine lt_irrefl (1:ℝ) <| lt_of_le_of_lt
    (prod_lb _ (hd.int_floor hi) (mul_ne_zero hx (zpow_ne_zero _ (by norm_num)))) ?_
  have h : (2:ℝ) ^ (∑ σ, (u (some σ) + u none)) < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((tax_neg_iff _).mp hu)
  rw [Real.rpow_sum_of_pos (by norm_num)] at h
  refine lt_of_le_of_lt (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun σ _ => ?_) h
  rw [map_mul, norm_mul, map_zpow₀, map_ofNat, norm_zpow, Complex.norm_ofNat,
    ← Real.rpow_intCast, Real.rpow_add (by norm_num)]
  exact mul_le_mul (ha σ)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _))
    (by positivity) (by positivity)
end
variable {X Y : Type} [Fintype X] [Fintype Y]
theorem two_add (a b : ℝ) : (2:ℝ) ^ (a+b) = 2 ^ a * 2 ^ b := Real.rpow_add (by norm_num) ..
theorem two_mono {a b : ℝ} (h : a ≤ b) : (2:ℝ) ^ a ≤ 2 ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h
public def LocalBound (t : LocalIndex K) (v : X → K) (a : ℝ) : Prop :=
  match t with
  | none => ∀ x, DyadicBound a (v x)
  | some σ => ∑ x, ‖σ (v x)‖ ^ 2 ≤ ((2:ℝ) ^ a) ^ 2
namespace LocalBound
variable {t : LocalIndex K} {σ : K →+* ℂ} {a b : ℝ} {v w : X → K}
theorem zero : LocalBound t (0 : X → K) a := by
  cases t with
  | none => exact fun x => DyadicBound.zero
  | some => simp [LocalBound, sq_nonneg]
theorem neg (h : LocalBound t v a) : LocalBound t (-v) a := by
  cases t with
  | none => exact fun x => (h x).neg
  | some => simpa [LocalBound] using h
theorem mono (h : LocalBound t v a) (e : a ≤ b) : LocalBound t v b := by
  cases t with
  | none => exact fun x => (h x).mono e
  | some =>
    simp only [LocalBound] at h ⊢
    exact h.trans (pow_le_pow_left₀ (by positivity) (two_mono e) _)
theorem comap (h : LocalBound t v a) (e : Y ≃ X) : LocalBound t (v ∘ e) a := by
  cases t with
  | none => exact fun x => h _
  | some =>
    simp only [LocalBound, Function.comp_apply] at h ⊢
    simpa only [← e.sum_comp] using h
theorem entry (h : LocalBound (some σ) v a) (x) :
    ‖σ (v x)‖ ≤ (2:ℝ) ^ a :=
  le_of_sq_le_sq ((Finset.single_le_sum
    (f := fun y => ‖σ (v y)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans h)
    (by positivity)
variable [CharZero K]
theorem prod {u : Y → K} (h : LocalBound t v a) (k : LocalBound t u b) :
    LocalBound t (tmul v u) (a+b) := by
  cases t with
  | none => exact fun _ => (h _).mul (k _)
  | some =>
    simp only [LocalBound] at h k ⊢
    simp_rw [Fintype.sum_prod_type, tmul_apply, map_mul, norm_mul, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [two_add, mul_pow]
    exact mul_le_mul h k (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
theorem add (h : LocalBound t v a) (k : LocalBound t w a) :
    LocalBound t (v+w) (a+1) := by
  cases t with
  | none => exact fun x => ((h x).add (k x)).mono (by linarith)
  | some σ =>
    simp only [LocalBound, Pi.add_apply, map_add] at h k ⊢
    have p (z u : ℂ) : ‖z+u‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖u‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) _).trans
        (by nlinarith only [sq_nonneg (‖z‖ - ‖u‖)])
    refine (Finset.sum_le_sum fun _ _ => p ..).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, two_add, Real.rpow_one]
    linarith only [h, k]
end LocalBound
public def IntegralEntries (v : X → K) := ∀ x, IsIntegral ℤ (v x)
omit [Fintype X] [Fintype Y] in
lemma IntegralEntries.prod {v : X → K} {u : Y → K} (h : IntegralEntries v) (k : IntegralEntries u) :
    IntegralEntries (tmul v u) := fun _ => (h _).mul (k _)
lemma solid_dot {v w : X → K} (h : IntegralEntries v) (k : IntegralEntries w) :
    IsIntegral ℤ (∑ x, v x * w x) :=
  IsIntegral.sum _ (fun x _ => (h x).mul (k x))
open NumberField in
theorem clear [NumberField K] (v : X → K) :
    ∃ z : K, z ≠ 0 ∧ IntegralEntries (z • v) := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (RingOfIntegers K)) v
  refine ⟨algebraMap (RingOfIntegers K) K b.val, ?_, fun x => ?_⟩
  · intro hb
    exact (nonZeroDivisors.ne_zero b.property) (Subtype.ext hb)
  · rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    obtain ⟨y, hy⟩ := h x
    rw [← hy]
    exact y.property
omit [Fintype X] in
theorem IntegralEntries.pow {v : X → K} (h : IntegralEntries v) (n) :
    IntegralEntries (tpow v n) := fun _ => IsIntegral.prod _ (fun _ _ => h _)
theorem IntegralEntries.fits [NumberField K] {v : X → K} (h : IntegralEntries v) :
    ∃ a : ℝ, ∀ t, LocalBound t v a := by
  obtain ⟨c, hc⟩ := (Set.finite_range (fun σ : K →+* ℂ => ∑ x, ‖σ (v x)‖ ^ 2)).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ)<2)
  refine ⟨n, ?_⟩
  rintro (_|σ)
  · exact fun x => (DyadicBound.of_int (h x)).mono (by positivity)
  · simp only [LocalBound, Real.rpow_natCast]
    refine (hc (Set.mem_range_self σ)).trans (hn.le.trans ?_)
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
theorem LocalBound.unit [Unique X] (t : LocalIndex K) : LocalBound t (fun _ : X => 1) 0 := by
  cases t with
  | none => exact fun _ => DyadicBound.of_int isIntegral_one
  | some => simp [LocalBound]
theorem LocalBound.pow [CharZero K] {t : LocalIndex K} {v : X → K} {a}
    (h : LocalBound t v a) (n : ℕ) :
    LocalBound t (tpow v n) (n * a) := by
  induction n with
  | zero =>
    rw [show tpow v 0 = (fun _ => 1) by funext; simp, Nat.cast_zero, zero_mul]
    exact unit t
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm
    have eq : tpow v (n+1) = tmul v (tpow v n) ∘ e := by
      funext x
      exact Fin.prod_univ_succ _
    rw [eq, Nat.cast_succ, add_mul, one_mul, add_comm _ a]
    exact (h.prod ih).comap e
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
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

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Sums ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I : Type} {n : ℕ}
public def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩
theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩
open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h
open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha
variable {S X : Type} [Dist S] {L : Layout S X}
omit [Dist S] in
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha
variable [Finite X] {w p q : ℝ}
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)
theorem TP.sum_sharp [Fintype I] {T : I → X → ℂ} {p : I → ℝ}
    (hw : Width L.supp w) (hw0 : 0 < w)
    (h : ∀ i, TP L (T i) (p i))
    (hq : ∑ i, (2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i, T i x) q := by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)
theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)
theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])
theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)
theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor
variable {S X Y : Type} [Fintype X] [Fintype Y]
public def SignExpansion (L : Layout S X) (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → X → ℂ),
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = 1) ∧
      ∀ j, L.Pure (d j) ∧
        ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2
variable {I : Type} [Fintype I]
omit [Fintype X] in
private theorem tintSign (f : I → X → ℂ) (s : Finset X) :
    ∃ σ : X → ℤ, (∀ x, σ x = 1 ∨ σ x = -1) ∧
      ∑ i, ‖∑ x ∈ s, σ x * f i x‖ ^ 2 ≤ ∑ i, ∑ x ∈ s, ‖f i x‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    let z (i) := ∑ y ∈ s, σ y * f i y
    obtain ⟨e, he, h'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        ∑ i, ‖z i + e * f i x‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 + ∑ i, ‖f i x‖ ^ 2 := by
      by_contra! bad
      have p := bad 1 (Or.inl rfl)
      have m := bad (-1) (Or.inr rfl)
      simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at p m
      have a := Finset.sum_congr (s₁ := Finset.univ) rfl
        (fun i _ => parallelogram_law_with_norm ℂ (z i) (f i x))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at a
      linarith only [p, m, a]
    let τ (y) := if y = x then e else σ y
    refine ⟨τ, fun y => ?_, ?_⟩
    · unfold τ; split
      · exact he
      · exact hσ y
    have t (i) : ∑ y ∈ insert x s, τ y * f i y = z i + e * f i x := by
      rw [Finset.sum_insert hx, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => ?_
        have : y ≠ x := by rintro rfl; exact hx hy
        simp [τ, this]
      · simp [τ]
    simp only [t, Finset.sum_insert hx, Finset.sum_add_distrib]
    rw [add_comm]
    exact h'.trans (add_le_add_left h _)
private theorem tintMask [DecidableEq X] (f : I → X → ℂ)
    (n : ℕ) (s : Finset X) (hs : s.card < 2 ^ n) :
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = if x ∈ s then 1 else 0) ∧
      ∀ j, ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff, Finset.card_eq_zero] at hs
    exact ⟨0, 0, by simp [hs], fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨σ, hσ, h⟩ := tintSign f s
    let d₀ (x) := if x ∈ s then σ x else 0
    obtain ⟨e, t, ht, ht'⟩ : ∃ (e : ℤ) (t : Finset X), t.card < 2 ^ n ∧ ∀ x,
        e * d₀ x + 2 * (if x ∈ t then 1 else 0) = (if x ∈ s then 1 else 0) := by
      rw [pow_succ] at hs
      have a := Finset.card_filter_add_card_filter_not (s := s) (fun x => σ x = 1)
      by_cases b : (s.filter fun x => σ x = 1).card < 2 ^ n
      · refine ⟨-1, _, b, fun x => ?_⟩
        by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
      refine ⟨1, s.filter fun x => ¬ σ x = 1, by omega, fun x => ?_⟩
      by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
    obtain ⟨c, d, hc, hd⟩ := ih t ht
    refine ⟨Fin.cons e (fun j => 2 * c j), Fin.cons d₀ d, fun x => ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum, hc, ht']
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        have a (i) : ∑ x, d₀ x * f i x = ∑ x ∈ s, σ x * f i x := by
          simp [d₀, apply_ite Int.cast, ite_mul]
        simp only [a]
        refine h.trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _
      · simpa only [Fin.cons_succ] using hd j
theorem tint_atom (s : S) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion (Layout.atom s X) n := by
  classical
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := tintMask f n Finset.univ h
  exact ⟨c, d, by simpa using hc, fun j => ⟨(Layout.at_atom s _).pure, hd j⟩⟩
variable {L : Layout S X} {M : Layout S Y}
theorem SignExpansion.prod {a b} (h : SignExpansion L a) (k : SignExpansion M b) :
    SignExpansion (L.prod M) (b * a) := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k (I × X) (fun z y => f z.1 (z.2, y))
  let g (j) (i) (x) := ∑ y, d j y * f i (x, y)
  choose u v hu hv using (fun j => h I (g j))
  let C (p : Fin b × Fin a) := c p.1 * u p.1 p.2
  let D (p : Fin b × Fin a) := tmul (v p.1 p.2) (d p.1)
  let e := finProdFinEquiv (m := b) (n := a)
  refine ⟨(fun j => C (e.symm j)), (fun j => D (e.symm j)), ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have row (m n) : C (m, n) * D (m, n) (x, y) =
        (c m * d m y) * (u m n * v m n x) := by
      unfold C D tmul
      ring
    simp_rw [row, ← Finset.mul_sum, hu, mul_one]
    exact hc y
  · intro j
    dsimp only
    rcases e.symm j with ⟨m, n⟩
    refine ⟨(hv m n).1.tmul (hd m).1, ?_⟩
    have row (i) : ∑ z, D (m, n) z * f i z = ∑ x, v m n x * g m i x := by
      rw [Fintype.sum_prod_type]
      simp [D, g, Int.cast_mul, mul_assoc, Finset.mul_sum]
    simp_rw [row, Fintype.sum_prod_type]
    refine (hv m n).2.trans ?_
    simpa only [Fintype.sum_prod_type] using (hd m).2
theorem SignExpansion.pull {b} (k : SignExpansion M b) (e : X ≃ Y) (he : L.Local M e) :
    SignExpansion L b := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k I (fun i y => f i (e.symm y))
  refine ⟨c, fun j x => d j (e x), fun x => hc _, fun j => ⟨(hd j).1.pull he, ?_⟩⟩
  simpa only [← e.sum_comp, Equiv.symm_apply_apply] using (hd j).2
theorem tint_subsingleton [Subsingleton X] : SignExpansion L 1 := by
  intro I _ f
  refine ⟨fun _ => 1, fun _ _ => 1, by simp, fun j => ⟨L.pure_const _, ?_⟩⟩
  rcases isEmpty_or_nonempty X with _|_
  · simp
  · let : Unique X := {default := Classical.ofNonempty, uniq := fun _ => Subsingleton.elim ..}
    simp
theorem tint_pi {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
    (D : ∀ i, Layout S (A i)) {b} (h : ∀ i, SignExpansion (D i) b) :
    SignExpansion (Layout.pi D) (b ^ Fintype.card I) := by
  generalize hn : Fintype.card I = n
  induction n generalizing I with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [pow_zero]
    exact tint_subsingleton
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have hc : Fintype.card {j // j ≠ i} = n := by
      change Fintype.card {j // ¬ j = i} = n
      rw [Fintype.card_subtype_compl, hn]
      simp
    apply ((h i).prod (ih (fun j : {j // j ≠ i} => D j.val) (fun j => h _) hc)).pull
      (Equiv.piSplitAt i A)
    exact fun _ _ _ e => ⟨e i, fun j => e j.val⟩
theorem tint [Fintype S] [Nonempty X] (L : Layout S X) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion L (n ^ Fintype.card S) := by
  classical
  let (s : S) := Fintype.ofFinite (L.Leg s)
  have h' (s) : Fintype.card (L.Leg s) < 2 ^ n :=
    lt_of_le_of_lt (Fintype.card_le_of_surjective _ (L.coord_surjective s)) h
  exact (tint_pi _ (fun s => tint_atom s n (h' s))).pull L.legEquiv L.local_legEquiv
variable {K : Type} [Field K] [Fintype S]
theorem mask_pow {m : X → K} (hm : L.Pure m) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (n+1) ^ Fintype.card X ∧
    ∃ c : B → K, ∃ mask : B → (Fin n → X) → ℤ,
      (∀ z, tpow m n z = ∑ i, c i * mask i z) ∧
      (∀ i, (L.pow n).Pure (mask i)) ∧
      (∀ i z, mask i z = 0 ∨ mask i z = 1) := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ (by simp)
  let g (z : Fin n → X) (s : S) := ∏ j, f s (z j)
  have hpow (z) : tpow m n z = r ^ n * ∏ s, g z s := by
    rw [tpow_apply]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_comm]
  let B : Type := Set.range g
  let := Fintype.ofFinite B
  let hit (z) : B := ⟨g z, z, rfl⟩
  let mask (i : B) (z) : ℤ := if i = hit z then 1 else 0
  refine ⟨B, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask, fun z => ?_,
    fun i => ?_, by intros; unfold mask; split <;> simp⟩
  · choose p hp using (fun i : B => i.property)
    have inj : Function.Injective (fun i => wordType (p i)) := by
      intro i j e
      obtain ⟨σ, hσ⟩ := perm_of_wordType_eq e
      apply Subtype.ext
      rw [← hp, ← hp]
      funext s
      exact Fintype.prod_equiv σ _ _ fun k => congrArg (f s) (hσ k).symm
    simpa using Fintype.card_le_of_injective _ inj
  · rw [hpow, Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
      intro i _ hi
      simp [mask, hi])]
    simp [mask, hit]
  · let gate (s : S) (z) : ℤ := if i.val s = g z s then 1 else 0
    refine ⟨Finset.univ, 1, gate, ?_, fun z => ?_⟩
    · intro s x y e
      have hxy : g x s = g y s := Finset.prod_congr rfl fun j _ => hf s _ _ (e j)
      simp [gate, hxy]
    · rw [one_mul]
      unfold mask
      split
      · next he => subst i; simp [gate, hit]
      · next hne =>
        have hneq : ¬ ∀ s, i.val s = g z s := fun e => hne (Subtype.ext (funext e))
        obtain ⟨s, hs⟩ := not_forall.mp hneq
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)).symm
private theorem tint_pow [Nonempty X] (L : Layout S X) (n : ℕ) :
    SignExpansion (L.pow n) ((n + 1) ^ (Fintype.card X * Fintype.card S)) := by
  rw [pow_mul]
  apply tint
  rw [Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ 2 ^ (Fintype.card X * n) := by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, add_comm _ 1, add_comm n 1]
      exact_mod_cast one_add_mul_le_pow (a := (n : ℤ)) (by omega) (Fintype.card X)
theorem benign_power [Nonempty X] {m : X × Y → K}
    (hm : (L.prod M).Pure m) (n : ℕ) (f : I → (Fin n → X) → ℂ) :
    ∃ (J : Type) (_ : Fintype J),
      Fintype.card J ≤ (n + 1) ^ (Fintype.card (X × Y) + Fintype.card X * Fintype.card S) ∧
      ∃ (c : J → K) (d : J → (Fin n → X) × (Fin n → Y) → ℤ),
        (∀ x y, ∏ j, m (x j, y j) = ∑ b, c b * d b (x, y)) ∧
        ∀ b, ((L.pow n).prod (M.pow n)).Pure (d b) ∧
          ∑ i, ∑ y, ‖∑ x, f i x * d b (x, y)‖ ^ 2 ≤
            Fintype.card (Fin n → Y) * ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  obtain ⟨B, tB, hB, r, mask, hmask, hpur, hd⟩ := mask_pow hm n
  let g (b : B) (z : I × (Fin n → Y)) (x) :=
    f z.1 x * mask b (fun j => (x j, z.2 j))
  choose c d hc h using (fun b => tint_pow L n _ (g b))
  let J := B × Fin ((n + 1) ^ (Fintype.card X * Fintype.card S))
  let D (a : J) (z : (Fin n → X) × (Fin n → Y)) :=
    d a.1 a.2 z.1 * mask a.1 (fun j => (z.1 j, z.2 j))
  refine ⟨J, inferInstance, ?_, (fun a => r a.1 * c a.1 a.2), D,
    fun x y => ?_, fun a => ⟨?_, ?_⟩⟩
  · simpa [J, pow_add] using Nat.mul_le_mul_right
      ((n+1) ^ (Fintype.card X * Fintype.card S)) hB
  · rw [Fintype.sum_prod_type]
    refine (hmask (fun j => (x j, y j))).trans (Finset.sum_congr rfl fun b _ => ?_)
    have one : (1 : K) = ↑(∑ t, c b t * d b t x) := by rw [hc, Int.cast_one]
    rw [← mul_one (r b), one, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [D, Int.cast_mul, mul_assoc]
  · exact ((h a.1 a.2).1.pull ((L.pow n).local_fst (M.pow n))).mul
      ((hpur a.1).pull (fun s _ _ e j => ⟨e.1 j, e.2 j⟩))
  · have act (i y x) : f i x * D a (x, y) = d a.1 a.2 x * g a.1 (i, y) x := by
      simp only [D, g, Int.cast_mul]; ring
    simp_rw [act]
    have cost := (h a.1 a.2).2
    simp only [Fintype.sum_prod_type] at cost
    refine cost.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun y _ =>
      (show ∑ x, ‖g a.1 (i, y) x‖ ^ 2 ≤ ∑ x, ‖f i x‖ ^ 2 from
        Finset.sum_le_sum fun x _ => ?_)).trans (by simp)
    rcases hd a.1 (fun j => (x j, y j)) with e|e
    · simp [g, e]
    · simp [g, e]
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I K : Type} {n : ℕ}
public def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w
theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)
theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'
section Linear
variable [Field K]
public def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) where
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl
  add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)
theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T
theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]
theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le
open MvPolynomial
theorem IsSymmetric.mem_span_tpow [Finite I] [Infinite K]
    {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    T ∈ Submodule.span K (Set.range fun x => tpow x n) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨f, rfl⟩ := hT.factor
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  let H := I → Fin (n+1)
  let e (h : H) (w) : K := if h = wordType w then 1 else 0
  have formula (g : H → K) :
      φ (g ∘ wordType) = ∑ h, φ (e h) * g h := by
    rw [show g ∘ wordType = ∑ h, g h • e h by ext; simp [e, H], map_sum]
    simp [mul_comm]
  let d (h : H) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => h i
  have inj : Function.Injective d := by
    intro h h' he
    exact _root_.funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have eq : ∑ h, monomial (d h) (φ (e h)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, eval_monomial, map_zero]
    rw [← formula (fun h => (d h).prod (fun i j => x i ^ j))]
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    refine Submodule.subset_span ⟨x, ?_⟩
    funext w
    simp only [tpow_apply, Function.comp_apply]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simpa [d, wordType, Nat.card_eq_fintype_card] using (Fintype.prod_fiberwise' w x).symm
  rw [formula]
  apply Finset.sum_eq_zero
  intro h _
  have hz : φ (e h) = 0 := by
    simpa [MvPolynomial.coeff_sum, coeff_monomial, inj.eq_iff, H] using congrArg (fun p : MvPolynomial I K => p.coeff (d h)) eq
  rw [hz, zero_mul]
end Linear
open Filter
variable [Finite I]
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk
variable {S : Type} [Dist S]
theorem eventually_tp_span {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (L : Layout S X), Width L.supp w →
      ∀ (f : ((Fin n → I) → ℂ) →ₗ[ℂ] (X → ℂ)) (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) → (∀ T ∈ A, TP L (f T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP L (f U) (p + ε*n) := by
  filter_upwards [eventually_compress (I := I) (K := ℂ)
    (show 0 < ε / (w+1) by positivity)] with n hn
  intro X _ L hL f p A hsym hA U hU
  obtain ⟨k, T, c, hk, hT, rfl⟩ := hn A hsym U hU
  rw [map_sum]
  refine ((TP.sum hL fun i => (hA _ (hT i)).smul (c i)).mono ?_).congr ?_
  · gcongr 1
    calc
      w * bits (Fin k) ≤ (w+1) * (ε / (w+1) * n) :=
        mul_le_mul (by linarith) hk (bits_nonneg _) (by linarith)
      _ = ε * n := by field_simp
  · simp
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]
end OAI.NumberTheory.Transcendence.Tensor
end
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

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Mask ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter
open scoped Classical
namespace Cap
lemma tp_zero_sum {X G : Type} [AddCommGroup G] [Fintype G]
    {L : Layout Plane X} {a b c : Plane} {f g h : X → G}
    (ha : L.At a f) (hb : L.At b g) (hc : L.At c h) :
    TP L (fun x => if f x + g x + h x = 0 then 1 else 0) (perim3 a b c * bits G) := by
  let M := Layout.triple a b c G
  have sub : M.supp ⊆ ({a, b, c} : Set Plane) :=
    (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp))
        ((Layout.supp_atom _ _).trans (by simp)))))
  let t (ψ : AddChar G ℂ) (x : G × G × G) := ψ (x.1 + x.2.1 + x.2.2)
  have ht (ψ) : TP M (t ψ) 0 := by
    have h₁ : M.At a (fun x => ψ x.1) := fun _ _ r => congrArg ψ (r.1 rfl)
    have h₂ : M.At b (fun x => ψ x.2.1) := fun _ _ r => congrArg ψ (r.2.1 rfl)
    have h₃ : M.At c (fun x => ψ x.2.2) := fun _ _ r => congrArg ψ (r.2.2 rfl)
    exact (((h₁.pure.mul h₂.pure).mul h₃.pure).congr (fun x => by
      simp only [t, AddChar.map_add_eq_mul])).tp
  have wt := (TP.sum ((Tensor.width_triangle a b c).subset sub) ht).smul (Fintype.card G : ℂ)⁻¹
  rw [zero_add, show bits (AddChar G ℂ) = bits G by rw [bits_eq, bits_eq, AddChar.card_eq]] at wt
  have hl : L.Local M (fun x => (f x, g x, h x)) :=
    ha.local_atom.prod (hb.local_atom.prod hc.local_atom)
  refine (wt.pull hl).congr (fun x => ?_)
  simp [t, AddChar.sum_apply_eq_ite]
public structure Mask (a b c : Plane) (I : Type) (p : ℝ) where
  test : I → I → I → I → I → Prop
  diag (h u v g) : test h u h v g ↔ g = h ∧ u = v
  tp {X : Type} {L : Layout Plane X} {h₁ u h₂ v g : X → I}
      (hh₁ : L.At a h₁) (hu : L.At a u)
      (hh₂ : L.At b h₂) (hv : L.At b v)
      (hg : L.At c g) :
    TP L (fun x => if test (h₁ x) (u x) (h₂ x) (v x) (g x) then 1 else 0) p
namespace Code
public abbrev Vec (k m : ℕ) := Fin k → Fin m
public abbrev Group' (k m : ℕ) :=
  (Fin k → ZMod (4 * m)) × ZMod (k * m ^ 2 + 1)
variable {k m : ℕ}
public def entry (x : Vec k m) (i : Fin k) : ℤ := x i
lemma bounds (x : Vec k m) (i : Fin k) :
    0 ≤ entry x i ∧ entry x i < m := by
  unfold entry
  omega
public def left (h u : Vec k m) : Group' k m :=
  (fun i => ↑(-entry h i - entry u i),
    ↑(∑ i, (-(entry h i) ^ 2 - 2 * entry h i * entry u i) : ℤ))
public def right (h v : Vec k m) : Group' k m :=
  (fun i => ↑(entry v i), ↑(∑ i, 2 * entry h i * entry v i))
public def top (g : Vec k m) : Group' k m :=
  (fun i => ↑(entry g i), ↑(∑ i, (entry g i) ^ 2))
lemma diag (h u v g : Vec k m) :
    left h u + right h v + top g = 0 ↔ g = h ∧ u = v := by
  unfold left right top
  rw [Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_add_distrib]
  constructor
  · rintro ⟨lin, quad⟩
    have e (i) : -entry h i - entry u i + entry v i + entry g i = 0 := by
      apply abs_eq_zero.mp
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) ?_ ((dvd_abs _ _).mpr (lin i))
      have := bounds h i
      have := bounds u i
      have := bounds v i
      have := bounds g i
      rw [abs_lt]
      omega
    have eq (i) : -(entry h i) ^ 2 - 2 * entry h i * entry u i +
        2 * entry h i * entry v i + (entry g i) ^ 2 = (entry g i - entry h i) ^ 2 := by
      linear_combination 2 * entry h i * e i
    simp only [eq] at quad
    have eq0 : ∑ i, (entry g i - entry h i) ^ 2 = 0 := by
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_ quad
      have b (i) : (entry g i - entry h i) ^ 2 ≤ (m:ℤ) ^ 2 := by
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have := bounds g i
        have := bounds h i
        rw [abs_le]
        omega
      refine (Finset.sum_le_sum (fun i _ => b i)).trans_lt ?_
      simp
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at eq0
    constructor <;> intro i
    all_goals
      have hg := eq0 _ (Finset.mem_univ i)
      rw [sq_eq_zero_iff] at hg
      have hl := e i
      unfold entry at hg hl
      omega
  · rintro ⟨h1, h2⟩
    rw [funext h1, funext h2]
    ring_nf
    simp
lemma exists_mask (a b c : Plane) [NeZero m] {I : Type} (e : I ↪ Vec k m)
    {p : ℝ} (hp : perim3 a b c * bits (Group' k m) ≤ p) :
    Nonempty (Mask a b c I p) := by
  refine ⟨{ test := fun h u h' v g => left (e h) (e u) + right (e h') (e v) + top (e g) = 0
            diag := fun h u v g => by simp [diag]
            tp := ?_ }⟩
  intro X L h u h' v g hh hu hh' hv hg
  have hl : L.At a (fun x => left (e (h x)) (e (u x))) :=
    fun x y r => by dsimp; rw [hh x y r, hu x y r]
  have hr : L.At b (fun x => right (e (h' x)) (e (v x))) :=
    fun x y r => by dsimp; rw [hh' x y r, hv x y r]
  exact (tp_zero_sum hl hr (hg.then_apply (fun z => top (e z)))).mono hp
lemma bits_group [NeZero m] : bits (Group' k m) ≤
    Real.logb 2 (4 ^ k * (k + 1 : ℝ)) + ((k:ℝ) + 2) * Real.logb 2 m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hmp : (0:ℝ) < m := by positivity
  rw [bits_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ZMod.card,
    ← show ↑(k + 2 : ℕ) = (k : ℝ) + 2 by simp, ← Real.logb_pow]
  push_cast
  rw [← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  rw [pow_add, mul_pow]
  have h := one_le_pow₀ hm (n := 2)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)) ?_
  exact le_of_eq (by ring)
end Code
theorem eventually_mask (a b c : Plane) (I : Type) [Finite I] [Nonempty I]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Mask a b c (Fin n → I) ((perim3 a b c * bits I + ε) * n)) := by
  let := Fintype.ofFinite I
  let d := Fintype.card I
  have hd : 0 < d := Fintype.card_pos
  let w := perim3 a b c
  have hw : 0 ≤ w := by unfold w perim3; positivity
  have hb := bits_nonneg I
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * w * bits I / ε)
  have hkp : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hk)
  let C := Real.logb 2 (4 ^ k * (k + 1 : ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 * w * (C + (k + 2:ℝ) * bits I)/ε))] with n hn
  let m := d ^ (n / k + 1)
  have : NeZero m := ⟨(pow_pos hd _).ne'⟩
  obtain ⟨e⟩ : Nonempty ((Fin n → I) ↪ Code.Vec k m) := by
    apply Function.Embedding.nonempty_of_card_le
    unfold Code.Vec
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    unfold m
    rw [← pow_mul, add_mul, one_mul]
    exact Nat.pow_le_pow_right hd (Nat.lt_div_mul_add hkp).le
  apply Code.exists_mask a b c e
  refine (mul_le_mul_of_nonneg_left Code.bits_group hw).trans ?_
  have hm : Real.logb 2 m = (↑(n / k : ℕ) + 1) * bits I := by
    unfold m d
    rw [Nat.cast_pow, Real.logb_pow, bits_eq, Nat.cast_add, Nat.cast_one]
  rw [hm]
  change w * (C + _) ≤ (w * bits I + ε) * n
  have hn' : ↑(n / k : ℕ) * (k:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
  linarith only [(div_le_iff₀ he).mp hn,
    mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hk).le (Nat.cast_nonneg (n / k)),
    mul_le_mul_of_nonneg_right hn' he.le,
    mul_le_mul_of_nonneg_right hn' (mul_nonneg hw hb)]
end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.BlockSpec ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
public structure BlockDiscount (W : Wires Plane) (δ : ℝ) (p : ℕ) (η : ℝ) where
  H : Type
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  I : Type
  [finI : Fintype I]
  [nonemptyI : Nonempty I]
  card_le : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H)
  z : I → (H → W.Index) → ℂ
  price : I → ℝ
  tp : ∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)
  expansion : ∀ k : ℕ, ∃ J : Finset (Fin k → I),
    (∀ f ∈ J, ∑ i, price (f i) ≤ (W.cost - δ) * k * Fintype.card H) ∧
    ∀ x : Fin k → H → W.Index, ∃ d : ℤ,
      ‖(∏ i, ∏ h, W.tensor ℂ (x i h)) -
        (∑ f ∈ J, ∏ i, z (f i) (x i)) -
        (2 : ℂ) ^ (p * k * Fintype.card H) * d‖ ≤
      ((2 : ℝ) ^ (p * k * Fintype.card H))⁻¹
public noncomputable instance _inst_910c_finH_1 : {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {δ : ℝ} → {p : ℕ} → {η : ℝ} → (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η) → Fintype.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.finH
public noncomputable instance _inst_910c_nonemptyH_2 : ∀ {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η), Nonempty.{1} self.H := @_root_.OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.nonemptyH
public noncomputable instance _inst_910c_finI_3 : {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {δ : ℝ} → {p : ℕ} → {η : ℝ} → (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η) → Fintype.{0} self.I := @_root_.OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.finI
public noncomputable instance _inst_910c_nonemptyI_4 : ∀ {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η), Nonempty.{1} self.I := @_root_.OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.nonemptyI
public class BlockObstruction : Prop where
  forbid (W : Wires Plane) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ p η, 0 < η → Nonempty (BlockDiscount W δ p η)
end OAI.NumberTheory.Transcendence.Tensor
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Spec ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
public inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w
public class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹
namespace IsTarget
variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
theorem pow (h : IsTarget L Y w) (n : ℕ) :
    IsTarget (L.pow n) (tpow Y n) (w * n) := by
  simpa [mul_comm] using IsTarget.pi fun _ : Fin n => h
theorem finite (h : IsTarget L Y w) : Finite X := by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm
theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)
theorem exists_one (h : IsTarget L Y w) : ∃ x, Y x = 1 := by
  induction h with
  | wire _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a), by simp [Tensor.wire]⟩
  | triple _ _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a, a), by simp [Tensor.triple]⟩
  | prod _ _ iT iU =>
    obtain ⟨x, hx⟩ := iT
    obtain ⟨y, hy⟩ := iU
    exact ⟨(x, y), by simp [hx, hy]⟩
  | pi _ ih =>
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice ih
    exact ⟨x, by simp [hx]⟩
  | reindex _ e _ hU ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨e.symm x, by rw [hU, e.apply_symm_apply, hx]⟩
theorem nonempty (h : IsTarget L Y w) : Nonempty X := by
  obtain ⟨x, _⟩ := h.exists_one
  exact ⟨x⟩
theorem ne_zero (h : IsTarget L Y w) : Y ≠ 0 := by
  rintro rfl
  obtain ⟨_, h⟩ := h.exists_one
  exact zero_ne_one h
end IsTarget
theorem Wires.isTarget (W : Wires Plane) : IsTarget W.layout (W.tensor ℂ) W.cost :=
  .pi fun _ => .wire ..
end OAI.NumberTheory.Transcendence.Tensor
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifierSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
open Classical
variable {X Z : Type}
public def ind (P : Prop) : ℂ := if P then 1 else 0
@[simp] theorem ind_true : ind True = 1 := by simp [ind]
@[simp] theorem ind_false : ind False = 0 := by simp [ind]
theorem ind_of_true {P : Prop} (h : P) : ind P = 1 := by simp [h]
theorem ind_of_false {P : Prop} (h : ¬P) : ind P = 0 := by simp [h]
theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [h]
theorem ind_forall {I : Type} [Fintype I] (P : I → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · rw [ind_of_true h]
    exact (Finset.prod_eq_one fun i _ => ind_of_true (h i)).symm
  · rw [ind_of_false h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_of_false hi)).symm
theorem ind_exists [Fintype X] {P : X → Prop}
    (hu : ∀ x y, P x → P y → x = y) :
    ind (∃ x, P x) = ∑ x, ind (P x) := by
  by_cases h : ∃ x, P x
  · rw [ind_of_true h]
    obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact (ind_of_true hx).symm
    · exact fun y _ hne => ind_of_false fun hy => hne (hu _ _ hy hx)
  · rw [ind_of_false h]
    exact (Finset.sum_eq_zero fun x _ => ind_of_false (not_exists.mp h x)).symm
public def Confusable (P : X → Prop) (x x' : X) : Prop :=
  x = x' ∨ (P x ∧ P x')
public structure IsRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ)
    (ok : X × Z → Prop) : Prop where
  tp : TP (L.prod M) (fun p => ind (ok p)) c
  support (z) : Q z ↔ ∃ x, P x ∧ ok (x, z)
  sep (z) {x x'} : ok (x, z) → ok (x', z) → r x x' → x = x'
public def CanRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ) : Prop :=
  ∃ ok, IsRoute L P r M Q c ok
public structure Amplifier (L : Layout Plane X) (Y : X → ℂ)
    (r : X → X → Prop) (w : ℝ) (W : Wires Plane) (ε : ℝ) (R : ℕ) where
  U : Type
  H : Type
  [finU : Fintype U]
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  card : Fintype.card U = R * Fintype.card H
  place : U → Plane → Plane
  scale : ∀ u x y, dist (place u x) (place u y) = (R : ℝ)⁻¹ * dist x y
  route : CanRoute
    (Layout.pi fun u => L.map (place u))
    (fun x => ∀ u, Y (x u) ≠ 0)
    (fun x y => ∀ u, r (x u) (y u))
    (Layout.pi fun _ : H => W.layout)
    (fun x => ∀ h, W.tensor ℂ (x h) ≠ 0)
    ((W.cost - w + ε) * Fintype.card H)
public noncomputable instance _inst_4ef1_finU_1 : {X : Type} → {L : OAI.NumberTheory.Transcendence.Tensor.Layout OAI.NumberTheory.Transcendence.Tensor.Plane X} → {Y : X → ℂ} → {r : X → X → Prop} → {w : ℝ} → {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {ε : ℝ} → {R : ℕ} → (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier L Y r w W ε R) → Fintype.{0} self.U := @_root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.finU
public noncomputable instance _inst_4ef1_finH_2 : {X : Type} → {L : OAI.NumberTheory.Transcendence.Tensor.Layout OAI.NumberTheory.Transcendence.Tensor.Plane X} → {Y : X → ℂ} → {r : X → X → Prop} → {w : ℝ} → {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {ε : ℝ} → {R : ℕ} → (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier L Y r w W ε R) → Fintype.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.finH
public noncomputable instance _inst_4ef1_nonemptyH_3 : ∀ {X : Type} {L : OAI.NumberTheory.Transcendence.Tensor.Layout OAI.NumberTheory.Transcendence.Tensor.Plane X} {Y : X → ℂ} {r : X → X → Prop} {w : ℝ} {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} {ε : ℝ} {R : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier L Y r w W ε R), Nonempty.{1} self.H := @_root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.nonemptyH
public def Amplifies (L : Layout Plane X) (Y : X → ℂ) (r : X → X → Prop) (w : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ W, ∀ᶠ R in Filter.atTop, Nonempty (Amplifier L Y r w W ε R)
public def HasAmplifiers : Prop :=
  ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}, IsTarget L Y w →
    Amplifies L Y (Confusable fun x => Y x ≠ 0) w
end OAI.NumberTheory.Transcendence.Tensor.Robust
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

namespace OAI.ERH
public def _m9 : Prop := ∀ (S X Y I : Type) [PseudoMetricSpace S] [Finite I] [Finite Y] (f : I → S) (p : ℝ), OAI.NumberTheory.Transcendence.Tensor.TP (OAI.NumberTheory.Transcendence.Tensor.Layout.shared f Y) (OAI.NumberTheory.Transcendence.Tensor.shared I Y ℂ) p → (X ↪ Y) → OAI.NumberTheory.Transcendence.Tensor.TP (OAI.NumberTheory.Transcendence.Tensor.Layout.shared f X) (OAI.NumberTheory.Transcendence.Tensor.shared I X ℂ) p
end OAI.ERH

namespace OMA.R_ERH_extended_riemann_hypothesis_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.ERH._m9
def H2 : Prop := OAI.ERH._m1 → OAI.ERH._m2 → OAI.ERH._m3 → OAI.ERH._m4 → OAI.ERH._m5 → OAI.ERH._m6 → OAI.ERH._m7 → OAI.ERH._m8 → OAI.ERH._m9 → ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 h1

end OMA.R_ERH_extended_riemann_hypothesis_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
