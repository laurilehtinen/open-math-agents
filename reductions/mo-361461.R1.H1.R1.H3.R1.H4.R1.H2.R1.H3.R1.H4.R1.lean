import OMAReductions.R_mo_361461_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (<= 4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.StdEmb ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Cardinal
variable (p : ℕ) [Fact p.Prime]
theorem mk_padic_le_continuum : #(ℚ_[p]) ≤ 𝔠 := by
  let f : ℚ_[p] → ℚ → ℝ := fun x q => dist x q
  have hf : Function.Injective f := by
    intro x y h
    have H : dist x = dist y :=
      (Padic.denseRange_ratCast p).equalizer (by fun_prop) (by fun_prop) h
    exact dist_eq_zero.mp ((congrFun H y).trans (dist_self _))
  apply (mk_le_of_injective hf).trans
  rw [mk_arrow, mk_real, Cardinal.mkRat, lift_id, lift_id, continuum_power_aleph0]
private theorem embed_domain {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (h : #R = 𝔠) : ∃ f : R →+* ℂ, Function.Injective f := by
  let F := FractionRing R
  have hF : #F = 𝔠 := (mk_fractionRing R).trans h
  let L := AlgebraicClosure F
  have hi := (algebraMap F L).injective
  have hL : #L = 𝔠 := by
    apply le_antisymm _ (hF.ge.trans (mk_le_of_injective hi))
    exact (Algebra.IsAlgebraic.cardinalMk_le_max F L).trans
      (max_le hF.le aleph0_le_continuum)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := L) (L := ℂ)
    (aleph0_lt_continuum.trans_eq hL.symm)
    (Cardinal.eq.mp (hL.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp ((algebraMap F L).comp (algebraMap R F)),
    e.injective.comp (hi.comp (IsFractionRing.injective R F))⟩
private theorem exists_emb :
    ∃ σ : ℚ_[p] →+* ℂ,
      ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ,
        Function.Injective f ∧ f.comp MvPolynomial.C = σ := by
  have h : #(MvPolynomial ℂ ℚ_[p]) = 𝔠 := by
    rw [MvPolynomial.cardinalMk_eq_max, mk_complex, sup_eq_right.mpr (mk_padic_le_continuum p),
      sup_eq_left.mpr aleph0_le_continuum]
  obtain ⟨f, hf⟩ := embed_domain h
  exact ⟨_, f, hf, rfl⟩
section
public def stdEmb : ℚ_[p] →+* ℂ := (exists_emb p).choose
theorem exists_injective_mvPolynomial_stdEmb :
    ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ, Function.Injective f ∧ f.comp MvPolynomial.C = stdEmb p :=
  (exists_emb p).choose_spec
public def stdEmbInt : ℤ_[p] →+* ℂ :=
  (stdEmb p).comp (algebraMap _ _)
theorem stdEmbInt_apply (x : ℤ_[p]) : stdEmbInt p x = stdEmb p ↑x := rfl
theorem stdEmbInt_injective : Function.Injective (stdEmbInt p) :=
  (stdEmb p).injective.comp Subtype.val_injective
end
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Holonomy ===
section
section
noncomputable section
open Set Topology Filter
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic
variable {C α : Type*} [TopologicalSpace C] [Plots C] {x y z : C}
public def holonomy (b : Bound) (ω : α → OneForm C) (γ : πpath x y) : Series ℂ α b :=
  .of (fun l => iteratedIntegral γ (l.map ω))
theorem holonomy_apply {b : Bound} (ω : α → OneForm C) (γ : πpath x y) {l : List α}
    (hl : b.Allows l.length) :
    holonomy b ω γ l = iteratedIntegral γ (l.map ω) :=
  Series.of_apply _ hl
@[simp] theorem trunc_holonomy {b c : Bound} (h : b ≤ c) (ω : α → OneForm C)
    (γ : πpath x y) :
    Series.trunc h (holonomy c ω γ) = holonomy b ω γ :=
  Series.trunc_of ..
variable [IsAnalyticCurve C]
private theorem iteratedDeriv_multi (γ : πpath x y)
    (ω : OneForm C) (l : List (List (OneForm C))) :
    HasPathDerivAt
      (fun _ δ => (l.map fun w => iteratedIntegral δ (ω :: w)).sum) γ
      (fun p z => ω.eval p z * (l.map (iteratedIntegral γ)).sum) := by
  induction l with
  | nil => simp; exact .const ..
  | cons w l ih =>
    simpa only [List.map_cons, List.sum_cons, mul_add] using (iteratedIntegral_deriv_cons γ ω w).add ih
theorem iteratedIntegral_shuffle (γ : πpath x y) :
    IsShuffle (iteratedIntegral γ) := by
  refine ⟨iteratedIntegral_nil γ, ?_⟩
  intro u v
  induction u, v using shuffles_induction generalizing y with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v ih₁ ih₂ =>
    rw [shuffleSum_cons_cons]
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, (iteratedIntegral_deriv_cons ..).mul (iteratedIntegral_deriv_cons ..)⟩
    refine ((iteratedDeriv_multi ..).add (iteratedDeriv_multi ..)).congr ?_
    intro p t _ _
    have h₁ := ih₁ γ
    have h₂ := ih₂ γ
    unfold shuffleSum at h₁ h₂
    rw [h₁, h₂]
    ring
theorem holonomy_shuffle (ω : α → OneForm C) (γ : πpath x y) :
    IsShuffle (holonomy .top ω γ) := by
  rw [show ⇑(holonomy .top ω γ) = fun w => iteratedIntegral γ (w.map ω) from
    funext (fun _ => holonomy_apply _ _ trivial)]
  exact (iteratedIntegral_shuffle γ).pull _
@[simp] theorem holonomy_nil (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    holonomy b ω γ [] = 1 := by simp [holonomy_apply]
@[simp] theorem aug_holonomy (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    Series.aug (holonomy b ω γ) = 1 :=
  holonomy_nil ..
@[simp] theorem holonomy_refl (b : Bound) (ω : α → OneForm C) (x : C) :
    holonomy b ω (.refl x) = 1 := by
  apply Series.ext; intro l hl
  rw [holonomy_apply _ _ hl]
  cases l <;> simp
variable {b : Bound} (ω : α → OneForm C)
theorem holonomy_deriv_cons (γ : πpath x y)
    (a : α) (l : List α) (hl : b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => holonomy b ω δ (a :: l)) γ
      (fun p z => (ω a).eval p z * holonomy b ω γ l) := by
  simp_rw [holonomy_apply _ _ hl,
    holonomy_apply _ _ (hl.mono (Nat.le_succ l.length))]
  exact iteratedIntegral_deriv_cons ..
theorem holonomy_mul_deriv_cons (γ : πpath x y) (R : Series ℂ α b)
    (a : α) (l : List α) (hl : b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => (holonomy b ω δ * R) (a :: l)) γ
      (fun p z => (ω a).eval p z * (holonomy b ω γ * R) l) := by
  simp only [Series.mul_apply _ _ hl, Series.mul_apply _ _ (hl.mono (Nat.le_succ l.length)),
    Series.sum_splits_cons, holonomy_nil, one_mul, Finset.mul_sum, ← mul_assoc]
  refine ((HasPathDerivAt.const γ _).add (HasPathDerivAt.sum
    (ω := fun i p z => ((ω a).eval p z * holonomy b ω γ i.1) * R i.2) ?_)).congr ?_
  · intro i hi
    refine (holonomy_deriv_cons ω γ a i.1 ?_).mul_const _
    have := Series.split_lengths hi
    exact hl.mono (by simp only [List.length_cons]; omega)
  · intro _ _ _ _
    rw [zero_add]
theorem holonomy_unique
    (F : PathFn x (Series ℂ α b))
    (hnil : ∀ ⦃y⦄ (γ : πpath x y), F γ [] = F (.refl x) [])
    (h : ∀ ⦃y⦄ (γ : πpath x y) a l, b.Allows (a :: l).length →
      HasPathDerivAt (fun _ δ => F δ (a :: l)) γ (fun p z => (ω a).eval p z * F γ l))
    (γ : πpath x y) :
    F γ = holonomy b ω γ * F (.refl x) := by
  apply Series.ext; intro l hl
  induction l generalizing y with
  | nil => simpa using hnil γ
  | cons a l ih =>
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, h γ a l hl, (holonomy_mul_deriv_cons ω γ _ a l hl).congr
        (fun _ _ _ _ => by rw [ih γ (hl.mono (Nat.le_succ l.length))])⟩
theorem holonomy_trans (b : Bound) (ω : α → OneForm C)
    (γ : πpath x y) (δ : πpath y z) :
    holonomy b ω (γ.trans δ) = holonomy b ω δ * holonomy b ω γ := by
  simpa using holonomy_unique ω (fun _ p => holonomy b ω (γ.trans p))
    (fun _ _ => by simp) (fun _ _ _ _ hl => (holonomy_deriv_cons ω _ _ _ hl).along) δ
theorem holonomy_isUnit (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    IsUnit (holonomy b ω γ) := by
  exact ⟨⟨holonomy b ω γ, holonomy b ω γ.symm, by rw [← holonomy_trans]; simp,
    by rw [← holonomy_trans]; simp⟩, rfl⟩
theorem iteratedIntegral_trans (γ : πpath x y) (δ : πpath y z) (l) :
    iteratedIntegral (γ.trans δ) l =
      ∑ p ∈ Series.splits l, iteratedIntegral δ p.1 * iteratedIntegral γ p.2 := by
  have h := congrArg (fun g : Words ℂ (OneForm C) => g l) (holonomy_trans .top id γ δ)
  simpa [Series.mul_apply, holonomy_apply] using h
theorem holonomy_map {D : Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]
    (b : Bound) (ω : α → OneForm D)
    (γ : πpath x y) (f : C(C, D)) (hf : ∀ x, HolAt f x) :
    holonomy b ω (γ.map f) = holonomy b (fun i => OneForm.pull f hf (ω i)) γ := by
  apply Series.ext; intro _ hl
  rw [holonomy_apply _ _ hl, iteratedIntegral_map _ _ hf,
    List.map_map, holonomy_apply _ _ hl]
  rfl
open OneForm (d mul)
section
variable (f : C → ℂ) (hf : ∀ x, HolAt f x) (τ η : OneForm C)
theorem parts_head (γ : πpath x y) (l) :
    iteratedIntegral γ (d f hf :: η :: l) =
      f y * iteratedIntegral γ (η :: l) - iteratedIntegral γ (mul f hf η :: l) := by
  revert y
  apply PathFn.unique_all
  · simp
  · intro y γ
    refine ⟨_, iteratedIntegral_deriv_cons ..,
      (((pathDeriv_of_hol f hf _).mul (iteratedIntegral_deriv_cons ..)).sub
        (iteratedIntegral_deriv_cons ..)).congr ?_⟩
    intro p t e _
    rw [OneForm.mul_eval, e, mul_assoc]
    ring
theorem parts_tail (γ : πpath x y) (u) :
    iteratedIntegral γ (u ++ [τ, d f hf]) =
      iteratedIntegral γ (u ++ [mul f hf τ]) - f x * iteratedIntegral γ (u ++ [τ]) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((single_deriv ..).sub ((single_deriv ..).const_mul _)).congr ?_⟩
      intro p t e _
      rw [OneForm.mul_eval, e, single_d]
      ring
  | cons a u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub ((iteratedIntegral_deriv_cons ..).const_mul _)).congr ?_⟩
      intro p t _ _
      rw [ih]
      ring
theorem parts_inner (γ : πpath x y) (u l) :
    iteratedIntegral γ (u ++ τ :: d f hf :: η :: l) =
      iteratedIntegral γ (u ++ mul f hf τ :: η :: l) -
        iteratedIntegral γ (u ++ τ :: mul f hf η :: l) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub (iteratedIntegral_deriv_cons ..)).congr ?_⟩
      intro p t e _
      rw [OneForm.mul_eval, e, parts_head]
      ring
  | cons a u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub (iteratedIntegral_deriv_cons ..)).congr ?_⟩
      intro p t _ _
      rw [ih, mul_sub]
end
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic KaehlerDifferential
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  {α : Type*} {ω : α → Ω[A⁄k]}
theorem spanning_diff_induction
    (h : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    {motive : Ω[A⁄k] → Prop} (letter : ∀ a, motive (ω a)) (exactForm : ∀ a, motive (D k A a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (c : k) a, motive a → motive (c • a))
    (η : Ω[A⁄k]) : motive η := by
  have choose (z : HdR k A) : ∃ a, classOf k A a = z ∧ motive a := by
    have hz : z ∈ Submodule.span k (Set.range (fun a => classOf k A (ω a))) := h.symm ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨a, rfl⟩ := e
      exact ⟨ω a, rfl, letter _⟩
    | zero => exact ⟨0, map_zero _, by simpa using exactForm 0⟩
    | add _ _ _ _ i j =>
      obtain ⟨a, rfl, ha⟩ := i; obtain ⟨b, rfl, hb⟩ := j
      exact ⟨_, map_add _ _ _, add _ _ ha hb⟩
    | smul c _ _ i =>
      obtain ⟨a, rfl, ha⟩ := i
      exact ⟨_, map_smul _ _ _, smul _ _ ha⟩
  obtain ⟨a, e, ha⟩ := choose (classOf k A η)
  obtain ⟨b, hb⟩ := (Submodule.Quotient.eq (LinearMap.range (D k A).toLinearMap)).mp e.symm
  change D k A b = η - a at hb
  simpa only [hb, sub_add_cancel] using add _ _ (exactForm b) ha
section
variable {ι : k →+* ℂ} [IsAnalyticCurve (Sol ι A)] {x y : Sol ι A}
public def regularPathFn (x y : Sol ι A) (w : List Ω[A⁄k]) : πpath x y → ℂ :=
  fun γ => iteratedIntegral γ (w.map (oneForm ι))
private theorem shorter_exact
    (M : AddSubgroup (πpath x y → ℂ))
    (hx : ∀ a, ∀ z ∈ M, (x a : ℂ) • z ∈ M)
    (hy : ∀ a, ∀ z ∈ M, (y a : ℂ) • z ∈ M)
    (u v : List Ω[A⁄k])
    (h : ∀ w : List Ω[A⁄k], w.length ≤ u.length + v.length → regularPathFn x y w ∈ M)
    (a : A) :
    regularPathFn x y (u ++ D k A a :: v) ∈ M := by
  rcases u.eq_nil_or_concat with rfl | ⟨u, b, rfl⟩
  · cases v with
    | nil =>
      have := h [] (by simp)
      convert M.sub_mem (hy a _ this) (hx a _ this) using 1
      funext γ
      simp [regularPathFn, oneForm_D, single_d]
    | cons c v =>
      convert M.sub_mem (hy a _ (h (c :: v) (by simp))) (h (a • c :: v) (by simp)) using 1
      funext γ
      simp [regularPathFn, oneForm_D, oneForm_smul, parts_head]
  · cases v with
    | nil =>
      convert M.sub_mem (h (u ++ [a • b]) (by simp)) (hx a _ (h (u ++ [b]) (by simp))) using 1
      funext γ
      simp [List.concat_eq_append, regularPathFn, oneForm_D, oneForm_smul, parts_tail]
    | cons c v =>
      convert M.sub_mem (h (u ++ a • b :: c :: v) (by simp; omega))
        (h (u ++ b :: a • c :: v) (by simp; omega)) using 1
      funext γ
      simp [List.concat_eq_append, regularPathFn, oneForm_D, oneForm_smul, parts_inner]
theorem regularPathFn_mem
    (M : AddSubgroup (πpath x y → ℂ))
    (hx : ∀ a, ∀ z ∈ M, (x a : ℂ) • z ∈ M)
    (hy : ∀ a, ∀ z ∈ M, (y a : ℂ) • z ∈ M)
    (hω : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n : ℕ)
    (h : ∀ w : List α, w.length ≤ n → regularPathFn x y (w.map ω) ∈ M)
    (l : List Ω[A⁄k]) (hl : l.length ≤ n) :
    regularPathFn x y l ∈ M := by
  induction n generalizing l with
  | zero =>
    obtain rfl : l = [] := by simpa using hl
    exact h [] hl
  | succ n ih =>
    suffices hs : ∀ w : List α, w.length + l.length ≤ n+1 →
        regularPathFn x y (w.map ω ++ l) ∈ M from hs [] (by simpa)
    clear hl
    induction l with
    | nil => intro w hw; simpa using h w hw
    | cons η v ihv =>
      intro w hw
      rw [List.length_cons] at hw
      induction η using spanning_diff_induction hω with
      | letter a => simpa using ihv (w ++ [a]) (by simp; omega)
      | exactForm a =>
        refine shorter_exact M hx hy _ _ (fun w' h' => ih
          (fun z hz => h z (Nat.le_succ_of_le hz)) w' ?_) a
        rw [List.length_map] at h'
        omega
      | add a b ha hb =>
        convert M.add_mem ha hb using 1
        funext
        simp [regularPathFn, iteratedIntegral_add]
      | smul c a ha =>
        convert hx (algebraMap k A c) _ ha using 1
        funext
        simp [regularPathFn, iteratedIntegral_smul, map_smulₛₗ]
theorem iteratedIntegral_reduction
    (hx : ∀ a, x a ∈ Set.range ι) (hy : ∀ a, y a ∈ Set.range ι)
    (hω : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n : ℕ) [Fintype (Word α n)]
    (l : List Ω[A⁄k]) (hl : l.length ≤ n) :
    ∃ c : Word α n → k, ∀ γ : πpath x y,
      iteratedIntegral γ (l.map (oneForm ι)) =
        ∑ w, ι (c w) * holonomy (.fin n) (fun a => oneForm ι (ω a)) γ w := by
  let H := holonomy (x := x) (y := y) (.fin n) (fun a => oneForm ι (ω a))
  let := ι.toAlgebra
  let g : (Word α n → k) →ₗ[k] (πpath x y → ℂ) :=
    { toFun := fun c γ => ∑ w, c w • H γ w
      map_add' := fun _ _ => by funext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by funext; simp [Finset.smul_sum, mul_smul] }
  let M := (LinearMap.range g).toAddSubgroup
  have S (c : ℂ) (hc : c ∈ Set.range ι) : ∀ z ∈ M, c • z ∈ M := by
    obtain ⟨c, rfl⟩ := hc
    exact fun z hz => (LinearMap.range g).smul_mem c hz
  have : regularPathFn x y l ∈ M := by
    refine regularPathFn_mem M (fun a => S _ (hx a)) (fun a => S _ (hy a)) hω n ?_ l hl
    intro w hw
    classical
    refine ⟨fun v => if v = ⟨w, hw⟩ then 1 else 0, ?_⟩
    funext
    simp [g, ite_smul, H, holonomy_apply, regularPathFn, Function.comp_def]
  obtain ⟨c, h⟩ := this
  exact ⟨c, fun γ => congrFun h.symm γ⟩
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Comparison ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open KaehlerDifferential Analytic Matrix Module Series
section
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {α : Type*}
public structure IsFormBasis (ω : α → Ω[A⁄k]) : Prop where
  independent : LinearIndependent k (fun i => classOf k A (ω i))
  span : Submodule.span k (Set.range (fun i => classOf k A (ω i))) = ⊤
namespace IsFormBasis
variable {ω : α → Ω[A⁄k]}
public def basis (h : IsFormBasis ω) : Basis α k (HdR k A) :=
  Basis.mk h.independent (ge_of_eq h.span)
@[simp] theorem basis_apply (h : IsFormBasis ω) (i) : h.basis i = classOf k A (ω i) := by
  simp [basis]
theorem of_basis (b : Basis α k (HdR k A)) (h : ∀ i, b i = classOf k A (ω i)) : IsFormBasis ω :=
  ⟨by simpa only [funext h] using b.linearIndependent,
    by simpa only [funext h] using b.span_eq⟩
theorem exists_of_basis (b : Basis α k (HdR k A)) :
    ∃ ω : α → Ω[A⁄k], IsFormBasis ω := by
  choose ω h using fun i => classOf_surjective k A (b i)
  exact ⟨ω, of_basis b (fun i => (h i).symm)⟩
theorem baseChange {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    (h : IsFormBasis ω) (f : A →ₐ[k] B) (hf : IsBaseChange K (HdR.mapTo K f)) :
    IsFormBasis (fun i => omegaMapTo K f (ω i)) :=
  of_basis ((h.basis.baseChange K).map hf.equiv) (by intro; simp; rfl)
theorem tensor (K : Type) [Field K] [Algebra k K] (h : IsFormBasis ω) :
    IsFormBasis (fun i => omegaMapTo K (Algebra.TensorProduct.includeRight : A →ₐ[k] TensorProduct k K A) (ω i)) :=
  h.baseChange _ (HdR.isBaseChange_tensor ..)
theorem pathBasis [Perfect] [FreeCurve] [SmoothCurve k A] (h : IsFormBasis ω)
    (ι : k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    Nonempty (PathBasis (Sol ι A) α) :=
  PathBasis.nonempty_of_basis ι h.basis
end IsFormBasis
namespace PathBasis
theorem pathConnected {C : Type*} [TopologicalSpace C] [Nonempty C] (b : PathBasis C α) :
    PathConnectedSpace C :=
  ⟨inferInstance, b.joined⟩
theorem connectedOfPt {C : Type*} [TopologicalSpace C] (b : PathBasis C α)
    (x : C) : ConnectedSpace C := by
  have : Nonempty C := ⟨x⟩
  have := b.pathConnected
  infer_instance
theorem exists_isFormBasis [Perfect] [SmoothCurve k A] {ι : k →+* ℂ}
    [Finite α] [Nonempty (Sol ι A)] (b : PathBasis (Sol ι A) α) :
    ∃ ω : α → Ω[A⁄k], IsFormBasis ω := by
  have := b.pathConnected
  let c := Free.chooseBasis k (HdR k A)
  obtain ⟨e⟩ := b.indices_equiv c
  exact IsFormBasis.exists_of_basis (c.reindex e.symm)
end PathBasis
end
section
variable {C α β : Type*} [TopologicalSpace C] [Plots C] {x y : C}
public def holonomySeries [IsAnalyticCurve C] (n : ℕ) (ω : α → OneForm C) :
    PathSeries C ℂ α n where
  app := holonomy (.fin n) ω
  aug_app := aug_holonomy _ _
  app_trans := holonomy_trans _ _
@[simp] theorem holonomySeries_app [IsAnalyticCurve C] (n : ℕ) (ω : α → OneForm C)
    (γ : πpath x y) :
    (holonomySeries n ω).app γ = holonomy (.fin n) ω γ := rfl
namespace PathBasis
variable [IsAnalyticCurve C] [Finite β] (b : PathBasis C β) (n : ℕ)
public abbrev comparison (ω : α → OneForm C) (x y : C) :
    TWords ℂ β n →ₗ[ℂ] TWords ℂ α n :=
  b.lift (holonomySeries n ω) x y
variable (ω : α → OneForm C)
@[simp] theorem comparison_betti (γ : πpath x y) :
    b.comparison n ω x y (b.betti ℂ n γ) = holonomy (.fin n) ω γ :=
  b.lift_betti _ _
@[simp] theorem trunc_comparison {m : ℕ} (h : Bound.fin m ≤ .fin n) (x y : C) (v) :
    trunc h (b.comparison n ω x y v) = b.comparison m ω x y (trunc h v) :=
  b.trunc_lift _ _ _ _ _ (fun _ => trunc_holonomy ..) _
end PathBasis
end
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {α β : Type*} {x y : Sol ι A}
public abbrev regularHolonomy (ω : α → Ω[A⁄k]) (b : Bound) (γ : πpath x y) :
    Series ℂ α b :=
  holonomy b (oneForm ι ∘ ω) γ
theorem regularHolonomy_apply {b : Bound} (ω : α → Ω[A⁄k]) (γ : πpath x y)
    {l} (hl : b.Allows l.length) :
    regularHolonomy ω b γ l = regularWord γ (l.map ω) := by
  rw [regularWord, List.map_map, regularHolonomy, holonomy_apply _ _ hl]
theorem regularHolonomy_coeff (ω : α → Ω[A⁄k]) (n : ℕ)
    (γ : πpath x y) (w : Word α n) :
    (regularHolonomy ω (.fin n) γ).coeff w = regularWord γ (w.val.map ω) := by
  rw [Series.coeff_eq, regularHolonomy_apply _ _ w.2]
namespace PathBasis
public def firstPeriod (b : PathBasis (Sol ι A) β) (ω : α → Ω[A⁄k])
    (x : Sol ι A) : Matrix α β ℂ :=
  Matrix.of (fun i j => regularWord (b.gen x j) [ω i])
section
variable (b : PathBasis (Sol ι A) β) [IsAnalyticCurve (Sol ι A)]
theorem firstMatrix_eq (ω : α → Ω[A⁄k]) (n : ℕ) (hn : 1 ≤ n) (x : Sol ι A) :
    b.firstMatrix (holonomySeries n (oneForm ι ∘ ω)) x = b.firstPeriod ω x := by
  ext
  exact regularHolonomy_apply _ _ (l := [_]) hn
theorem firstPeriod_change_point (ω : α → Ω[A⁄k]) (x y : Sol ι A) :
    b.firstPeriod ω x = b.firstPeriod ω y := by
  simp_rw [← firstMatrix_eq _ _ 1 le_rfl]
  exact b.firstMatrix_change_point ..
end
section
variable [SmoothCurve k A] [Perfect] (b : PathBasis (Sol ι A) β) {ω : α → Ω[A⁄k]}
theorem bijective_firstPeriod [Fintype β] [Finite α]
    (h : IsFormBasis ω) (x : Sol ι A) :
    Function.Bijective (b.firstPeriod ω x).mulVec := by
  classical
  let := ι.toAlgebra
  let := Fintype.ofFinite α
  have := b.connectedOfPt x
  obtain ⟨e, he⟩ := Perfect.equiv_exists x
  let a := (h.basis.baseChange ℂ).map (e.trans (b.equivLoopChar x))
  let d := Pi.basisFun ℂ β
  have : b.firstPeriod ω x = (d.toMatrix a)ᵀ := by
    ext i j
    rw [transpose_apply, Basis.toMatrix_apply]
    simp only [d, Pi.basisFun_repr, a, Basis.map_apply, Basis.baseChange_apply,
      IsFormBasis.basis_apply, LinearEquiv.trans_apply, equivLoopChar_apply, he]
    rfl
  rw [this]
  refine Function.bijective_iff_has_inverse.mpr ⟨(a.toMatrix d)ᵀ.mulVec, ?_, ?_⟩ <;>
    intro <;> rw [mulVec_mulVec, ← transpose_mul, Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self,
      transpose_one, one_mulVec]
theorem bijective_comparison [IsAnalyticCurve (Sol ι A)] [Finite β] [Finite α]
    (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) :
    Function.Bijective (b.comparison n (oneForm ι ∘ ω) x y) := by
  let := Fintype.ofFinite β
  refine b.bijective_lift _ _ _ (fun hn => ?_)
  rw [firstMatrix_eq _ _ _ hn]
  exact b.bijective_firstPeriod h x
end
variable [Finite α] [DecidableEq α]
open Classical in
public def compGL (b : PathBasis (Sol ι A) α) (ω : α → Ω[A⁄k]) (n : ℕ)
    (x y : Sol ι A) : GL (Word α n) ℂ :=
  if h : ∃ P : GL (Word α n) ℂ, ∀ γ : πpath x y,
      P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff then
    h.choose
  else 1
theorem compGL_of_spec (b : PathBasis (Sol ι A) α) (ω : α → Ω[A⁄k]) (n : ℕ)
    (x y : Sol ι A) (P : GL (Word α n) ℂ)
    (h : ∀ γ : πpath x y, P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff) :
    b.compGL ω n x y = P := by
  unfold compGL
  split
  next he => exact Units.ext (b.matrix_ext x y (fun γ => (he.choose_spec γ).trans (h γ).symm))
  next he => exact (he ⟨P, h⟩).elim
variable [SmoothCurve k A] [Perfect] (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]}
theorem compGL_val [IsAnalyticCurve (Sol ι A)] (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) :
    (b.compGL ω n x y).val = Series.toMatrix (b.comparison n (oneForm ι ∘ ω) x y) := by
  obtain ⟨P, hP⟩ := (Series.isUnit_toMatrix _).mpr (b.bijective_comparison h n x y)
  rw [b.compGL_of_spec _ _ _ _ P, hP]
  intro γ
  rw [hP, Series.toMatrix_mulVec, comparison_betti]
local instance _mtInst_24 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
variable [CurveTopo]
theorem compGL_betti (h : IsFormBasis ω) (n : ℕ) (γ : πpath x y) :
    (b.compGL ω n x y).val *ᵥ (b.betti ℂ n γ).coeff =
      (regularHolonomy ω (.fin n) γ).coeff := by
  rw [b.compGL_val h, Series.toMatrix_mulVec, comparison_betti]
theorem compGL_transport (b' : PathBasis (Sol ι A) α) (h : IsFormBasis ω)
    (n : ℕ) (a : Sol ι A) (γ : πpath x y) :
    (b'.compGL ω n a y).val * (b.transportGL ℂ n b' a γ).val =
      leftMatrix (regularHolonomy ω (.fin n) γ) * (b.compGL ω n a x).val := by
  rw [b'.compGL_val h, b.compGL_val h]
  exact b.toMatrix_lift_mul_transportGL ..
theorem compGL_triangular (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A)
    (v w : Word α n) (hlt : v.val.length < w.val.length) :
    b.compGL ω n x y v w = 0 := by
  rw [b.compGL_val h]
  exact b.toMatrix_lift_triangular _ _ _ _ _ hlt
theorem compGL_leading (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A)
    (v w : Word α n) (he : v.val.length = w.val.length) :
    b.compGL ω n x y v w = (List.zipWith (b.firstPeriod ω x) v.val w.val).prod := by
  rw [b.compGL_val h, comparison, b.toMatrix_lift_leading _ _ _ _ _ he]
  cases n with
  | zero =>
    have : v.val = [] := by
      have : v.val.length ≤ 0 := v.2
      simpa
    rw [this]
    rfl
  | succ n => rw [firstMatrix_eq _ _ _ (by omega)]
theorem compGL_row_mem (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) (v : Word α n)
    {S : Type*} [SetLike S ℂ] [AddSubgroupClass S ℂ] (M : S) :
    (∀ w, b.compGL ω n x y v w ∈ M) ↔
      ∀ γ : πpath x y, regularWord γ (v.val.map ω) ∈ M := by
  let L : TWords ℂ α n →ₗ[ℤ] ℂ :=
    { toFun := fun f => f v, map_add' := by simp, map_smul' := fun _ _ => Series.smul_apply .. }
  let V : Submodule ℤ ℂ :=
    { carrier := (M : Set ℂ)
      zero_mem' := zero_mem M
      add_mem' := fun h g => add_mem h g
      smul_mem' := fun _ _ h => zsmul_mem h _ }
  rw [b.compGL_val h]
  simp_rw [Series.toMatrix_apply, ← regularHolonomy_apply ω _ v.2, regularHolonomy,
    ← b.comparison_betti]
  let F := L.comp ((b.comparison n (oneForm ι ∘ ω) x y).restrictScalars ℤ)
  simpa only [Submodule.span_le, Set.range_subset_iff] using!
    (iff_of_eq (congrArg (· ≤ V) (b.span_apply x y F).symm))
theorem compGL_period [IteratedComparison] (h : IsFormBasis ω) (n : ℕ)
    (hx : ∀ a, x a ∈ qbar) (hy : ∀ a, y a ∈ qbar) (v w) :
    b.compGL ω n x y v w ∈ periodField :=
  (b.compGL_row_mem h n x y v periodField).mpr
    (fun γ => regularWord.mem_periodField γ _ hx hy) w
end PathBasis
namespace PathBasis
local instance _mtInst_25 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
section
variable [SmoothCurve k A] {B : Type} [CommRing B] [Algebra k B] [SmoothCurve k B]
  [Finite α] [Finite β] [DecidableEq α] [DecidableEq β] [CurveTopo] [Perfect]
  (b : PathBasis (Sol ι A) α) (c : PathBasis (Sol ι B) β)
theorem compGL_push {ω : α → Ω[A⁄k]} {η : β → Ω[B⁄k]}
    (hω : IsFormBasis ω) (hη : IsFormBasis η) (n : ℕ)
    (f : B →ₐ[k] A) (g : C(Sol ι A, Sol ι B)) (hg : ∀ p a, g p a = p (f a))
    (hx : ∀ a, x a ∈ Set.range ι) (hy : ∀ a, y a ∈ Set.range ι) :
    ∃ D : Matrix (Word β n) (Word α n) k,
      D.map ι * (b.compGL ω n x y).val =
        (c.compGL η n (g x) (g y)).val * Series.toMatrix (b.push ℂ n c g x y) := by
  choose D hD using (fun v : Word β n =>
    iteratedIntegral_reduction hx hy hω.span n ((v.val.map η).map (omegaMapTo k f))
      (by simp))
  refine ⟨Matrix.of D, b.matrix_ext x y (fun γ => ?_)⟩
  rw [← mulVec_mulVec, b.compGL_betti hω, ← mulVec_mulVec,
    Series.toMatrix_mulVec, push_betti, c.compGL_betti hη]
  funext v
  rw [regularHolonomy_coeff, regularWord.mapTo _ f g hg, regularWord, hD]
  simp only [mulVec, dotProduct, Series.coeff_eq]
  rfl
end
section
open Path.Homotopic.Quotient
variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  (b : PathBasis D α) (e : C ≃ₜ D)
public def viaHomeo (x y : C) : πpath x y ≃ πpath (e x) (e y) where
  toFun γ := γ.map (e : C(C, D))
  invFun γ := (γ.map (e.symm : C(D, C))).cast (by simp) (by simp)
  left_inv γ := cast_map_map_symm e.symm γ
  right_inv := by
    rintro ⟨γ⟩
    exact congrArg (fun p => Path.Homotopic.Quotient.mk p) (Path.ext <| funext fun t =>
      e.apply_symm_apply (γ t))
public def comapHomeo : PathBasis C α where
  equiv := (viaHomeo e _ _).trans b.equiv
  equiv_trans p q := by
    change b.equiv ((p.trans q).map e) = b.equiv (q.map e) * b.equiv (p.map e)
    simp
variable {x y : C}
theorem comapHomeo_equiv (γ : πpath x y) :
    (b.comapHomeo e).equiv γ = b.equiv (γ.map e) := rfl
theorem map_comapHomeo_gen (x : C) (i) :
    ((b.comapHomeo e).gen x i).map (e : C(C, D)) = b.gen (e x) i := by
  apply b.equiv.injective
  rw [← comapHomeo_equiv, equiv_gen]
  exact (b.equiv_gen _ _).symm
variable (R : Type*) [CommRing R]
theorem comapHomeo_betti (n : ℕ) (γ : πpath x y) :
    (b.comapHomeo e).betti R n γ = b.betti R n (γ.map e) := rfl
theorem comapHomeo_push [Finite α] (n : ℕ) (x y : C) :
    (b.comapHomeo e).push R n b e x y = LinearMap.id :=
  (b.comapHomeo e).betti_ext x y (fun _ => push_betti ..)
end
theorem compGL_comapHomeo
    {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    [SmoothCurve k A] [SmoothCurve K B] {σ : K →+* ℂ}
    [Finite α] [DecidableEq α] [CurveTopo] [Perfect]
    (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]} (h : IsFormBasis ω)
    (f : A →ₐ[k] B) (e : Sol σ B ≃ₜ Sol ι A)
    (he : ∀ p a, e p a = p (f a)) (n : ℕ) (x y : Sol σ B) :
    (b.comapHomeo e).compGL (fun i => omegaMapTo K f (ω i)) n x y =
      b.compGL ω n (e x) (e y) := by
  refine compGL_of_spec _ _ _ _ _ _ (fun γ => ?_)
  refine (b.compGL_betti h n (γ.map e)).trans ?_
  funext v
  rw [regularHolonomy_coeff, regularHolonomy_coeff,
    regularWord.mapTo _ f _ he, List.map_map]
  rfl
end PathBasis
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Matrix.Shift ===
section
section
open Matrix
namespace OAI.NumberTheory.Transcendence
variable {m n l R S : Type*} {d : m → ℤ} {e : n → ℤ} {f : l → ℤ} {a b : ℤ}
variable {M : Matrix m n R} {N : Matrix n l R}
public def ShiftGE [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j < a → M i j = 0
public def ShiftHomog [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j ≠ a → M i j = 0
public def shiftPart [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Matrix m n R :=
  .of fun i j => if d i - e j = a then M i j else 0
theorem ShiftHomog.ge [Zero R] (h : ShiftHomog d e a M) : ShiftGE d e a M :=
  fun _ _ hij => h hij.ne
theorem ShiftGE.down [Zero R] (h : ShiftGE d e a M) (hle : b ≤ a) :
    ShiftGE d e b M := fun _ _ hij => h (hij.trans_le hle)
namespace ShiftGE
protected theorem zero [Zero R] : ShiftGE d e a (0 : Matrix m n R) :=
  fun _ _ _ => rfl
theorem add [AddZeroClass R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M + M') :=
  fun _ _ hij => by rw [Matrix.add_apply, h hij, h' hij, zero_add]
theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]
theorem smul [Zero R] [SMulZeroClass S R]
    (h : ShiftGE d e a M) (s : S) : ShiftGE d e a (s • M) :=
  fun _ _ hij => by rw [Matrix.smul_apply, h hij, smul_zero]
theorem map' [Zero R] [Zero S] (h : ShiftGE d e a M) (g : R → S) (hg : g 0 = 0) :
    ShiftGE d e a (M.map g) :=
  fun _ _ hij => by rw [Matrix.map_apply, h hij, hg]
theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    ShiftGE d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k < a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]
protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f 0 N) :
    ShiftGE d f a (M*N) := add_zero a ▸ h.mul h'
protected theorem zero_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e 0 M) (h' : ShiftGE e f b N) :
    ShiftGE d f b (M*N) := zero_add b ▸ h.mul h'
end ShiftGE
namespace ShiftHomog
protected theorem zero [Zero R] : ShiftHomog d e a (0 : Matrix m n R) :=
  fun _ _ _ => rfl
theorem add [AddZeroClass R] {M' : Matrix m n R}
    (h : ShiftHomog d e a M) (h' : ShiftHomog d e a M') : ShiftHomog d e a (M + M') :=
  fun _ _ hij => by rw [Matrix.add_apply, h hij, h' hij, zero_add]
theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftHomog d e a M) (h' : ShiftHomog d e a M') : ShiftHomog d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]
theorem smul [Zero R] [SMulZeroClass S R]
    (h : ShiftHomog d e a M) (s : S) : ShiftHomog d e a (s • M) :=
  fun _ _ hij => by rw [Matrix.smul_apply, h hij, smul_zero]
theorem map' [Zero R] [Zero S] (h : ShiftHomog d e a M) (g : R → S) (hg : g 0 = 0) :
    ShiftHomog d e a (M.map g) :=
  fun _ _ hij => by rw [Matrix.map_apply, h hij, hg]
theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k ≠ a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]
protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f 0 N) :
    ShiftHomog d f a (M*N) := add_zero a ▸ h.mul h'
protected theorem zero_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e 0 M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f b (M*N) := zero_add b ▸ h.mul h'
end ShiftHomog
theorem shiftPart_apply [Zero R] (i) (j) :
    shiftPart d e a M i j = if d i - e j = a then M i j else 0 := rfl
theorem shiftHomog_shiftPart [Zero R] :
    ShiftHomog d e a (shiftPart d e a M) := by
  intro i j hij
  rw [shiftPart_apply, if_neg hij]
theorem ShiftHomog.part_eq [Zero R] (h : ShiftHomog d e a M) :
    shiftPart d e a M = M := by
  ext i j
  rw [shiftPart_apply]
  split
  · rfl
  · exact (h ‹_›).symm
theorem ShiftGE.of_part_zero [Zero R] (h : ShiftGE d e a M)
    (hz : shiftPart d e a M = 0) : ShiftGE d e (a+1) M := by
  intro i j hij
  rcases (Int.lt_add_one_iff.mp hij).eq_or_lt with eq|lt'
  · simpa only [shiftPart_apply, if_pos eq, Matrix.zero_apply] using congr($hz i j)
  · exact h lt'
theorem ShiftGE.sub_part [AddGroup R] (h : ShiftGE d e a M) :
    ShiftGE d e (a+1) (M - shiftPart d e a M) :=
  (h.sub shiftHomog_shiftPart.ge).of_part_zero <| by
    ext i j
    simp only [shiftPart_apply, Matrix.sub_apply, Matrix.zero_apply]
    split <;> simp
theorem ShiftGE.part_zero [Zero R] (h : ShiftGE d e b M) (hab : a < b) :
    shiftPart d e a M = 0 := by
  ext i j
  rw [shiftPart_apply]
  split
  · exact h (by omega)
  · rfl
theorem ShiftGE.part_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    shiftPart d f (a+b) (M*N) = shiftPart d e a M * shiftPart e f b N := by
  ext i j
  rw [shiftPart_apply]
  split
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [shiftPart_apply, shiftPart_apply]
    rcases lt_trichotomy (d i - e k) a with hlt|heq|hgt
    · rw [if_neg hlt.ne, h hlt, zero_mul, zero_mul]
    · rw [if_pos heq, if_pos (by omega)]
    · rw [if_neg hgt.ne', h' (i := k) (j := j) (by omega), mul_zero, zero_mul]
  · exact ((shiftHomog_shiftPart.mul shiftHomog_shiftPart) ‹_›).symm
protected theorem ShiftHomog.diagonal [DecidableEq m] [Zero R] (d : m → ℤ) (v : m → R) :
    ShiftHomog d d 0 (diagonal v) :=
  fun i j hij => diagonal_apply_ne _ (by rintro rfl; simp at hij)
protected theorem ShiftHomog.one [DecidableEq m] [Zero R] [One R] :
    ShiftHomog d d 0 (1 : Matrix m m R) :=
  ShiftHomog.diagonal _ _
protected theorem ShiftGE.one [DecidableEq m] [Zero R] [One R] :
    ShiftGE d d 0 (1 : Matrix m m R) := ShiftHomog.one.ge
@[simp]
theorem shiftPart_zero_one [DecidableEq m] [Zero R] [One R] :
    shiftPart d d 0 (1 : Matrix m m R) = 1 := ShiftHomog.one.part_eq
section
variable [DecidableEq m] [Fintype m] {A : Matrix m m R}
theorem ShiftGE.pow [Semiring R] (h : ShiftGE d d a A) (k : ℕ) :
    ShiftGE d d (k * a) (A ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact .one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h
theorem ShiftGE.isNilpotent [Semiring R] (h : ShiftGE d d 1 A) :
    IsNilpotent A := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun ij : m × m => d ij.1 - d ij.2)).bddAbove
  refine ⟨b.toNat + 1, ?_⟩
  ext i j
  exact h.pow _ (lt_of_le_of_lt (hb (Set.mem_range_self (i,j))) (by simp))
end
theorem shiftGE_zero_iff [Zero R] (A : Matrix m m R) :
    ShiftGE d d 0 A ↔ A.BlockTriangular (fun i => OrderDual.toDual (d i)) := by
  constructor
  · exact fun h i j hij => h (sub_neg.mpr hij)
  · exact fun h i j hij => h (show d i < d j from sub_neg.mp hij)
protected theorem ShiftGE.inv [DecidableEq m] [Fintype m] [CommRing R] {A : GL m R}
    (h : ShiftGE d d 0 A.val) : ShiftGE d d 0 (A⁻¹).val := by
  let := A.invertible
  rw [Matrix.GeneralLinearGroup.coe_inv, shiftGE_zero_iff]
  exact blockTriangular_inv_of_blockTriangular ((shiftGE_zero_iff _).mp h)
public def gradeUnit [DecidableEq m] [Fintype m] [CommRing R]
    (d : m → ℤ) : Rˣ →* GL m R where
  toFun x :=
    { val := diagonal (fun i => (x ^ d i).val)
      inv := diagonal (fun i => ((x ^ d i)⁻¹).val)
      val_inv := by rw [diagonal_mul_diagonal]; simp
      inv_val := by rw [diagonal_mul_diagonal]; simp }
  map_one' := by
    apply Units.ext
    change diagonal _ = 1
    simp
  map_mul' x y := by
    apply Units.ext
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    simp [mul_zpow]
theorem gradeUnit_val [DecidableEq m] [Fintype m] [CommRing R]
    (x : Rˣ) : (gradeUnit d x).val = diagonal (fun i => (x ^ d i).val) := rfl
public def TriDeg [DecidableEq m] [Field R]
    (d : m → ℤ) (x : R) (A : Matrix m m R) : Prop :=
  ∀ i j, d i ≤ d j → A i j = if i = j then x ^ d i else 0
namespace TriDeg
variable [DecidableEq m] [Field R] {A B : Matrix m m R} {x y : R}
theorem ge (h : TriDeg d x A) : ShiftGE d d 0 A := by
  intro i j hij
  rw [h i j (by omega), if_neg]
  rintro rfl
  omega
theorem part (h : TriDeg d x A) :
    shiftPart d d 0 A = diagonal (fun i => x ^ d i) := by
  ext i j
  rw [shiftPart_apply, diagonal_apply]
  split
  · exact h i j (by omega)
  · rw [if_neg]; rintro rfl; omega
theorem mk (h : ShiftGE d d 0 A)
    (p : shiftPart d d 0 A = diagonal (fun i => x ^ d i)) : TriDeg d x A := by
  intro i j hij
  rcases hij.eq_or_lt with hij|hij
  · simpa only [shiftPart_apply, if_pos (sub_eq_zero.mpr hij), diagonal_apply] using
      congr($p i j)
  · rw [if_neg (ne_of_apply_ne _ hij.ne)]
    exact h (sub_neg.mpr hij)
theorem map [Field S] (h : TriDeg d x A) (σ : R →+* S) :
    TriDeg d (σ x) (A.map σ) := by
  intro i j hij
  rw [Matrix.map_apply, h i j hij, apply_ite σ, map_zero, map_zpow₀]
protected theorem one : TriDeg d 1 (1 : Matrix m m R) :=
  fun i j _ => by simp [Matrix.one_apply]
protected theorem diagonal : TriDeg d x (diagonal (fun i => x ^ d i)) :=
  fun _ _ _ => diagonal_apply ..
theorem sub_one (h : TriDeg d 1 A) : ShiftGE d d 1 (A - 1) := by
  simpa [h.part] using h.ge.sub_part
variable [Fintype m]
theorem grade (x : Rˣ) : TriDeg d x.val (gradeUnit d x).val := by
  rw [gradeUnit_val]
  simp_rw [Units.val_zpow_eq_zpow_val]
  exact .diagonal
theorem part_val {x : Rˣ} (h : TriDeg d x.val A) :
    shiftPart d d 0 A = (gradeUnit d x).val := by
  rw [h.part, gradeUnit_val]
  simp
theorem mul (h : TriDeg d x A) (h' : TriDeg d y B) : TriDeg d (x*y) (A*B) := by
  refine mk (h.ge.mul_zero h'.ge) ?_
  have hp := h.ge.part_mul h'.ge
  rw [add_zero] at hp
  rw [hp, h.part, h'.part, diagonal_mul_diagonal]
  simp [mul_zpow]
theorem isNilpotent_sub_one (h : TriDeg d 1 A) : IsNilpotent (A - 1) :=
  h.sub_one.isNilpotent
theorem isUnit (h : TriDeg d x A) (hx : x ≠ 0) : IsUnit A := by
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A at h
  have hm := (grade u⁻¹).mul h
  rw [Units.inv_mul] at hm
  have hunit := hm.isNilpotent_sub_one.isUnit_one_add
  rw [add_sub_cancel] at hunit
  simpa using (gradeUnit d u⁻¹)⁻¹.isUnit.mul hunit
protected theorem inv {A : GL m R} (h : TriDeg d x A.val) (hx : x ≠ 0) :
    TriDeg d (x⁻¹) (A⁻¹).val := by
  refine mk h.ge.inv ?_
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A.val at h
  have hp := h.ge.part_mul h.ge.inv
  rw [add_zero, Units.mul_inv, shiftPart_zero_one, h.part_val] at hp
  have he := congrArg ((gradeUnit d u)⁻¹.val * ·) hp
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_one, ← map_inv] at he
  rw [← he, gradeUnit_val]
  simp [u]
end TriDeg
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.TatePeriod ===
section
section
noncomputable section
open scoped ComplexConjugate
namespace OAI.NumberTheory.Transcendence
public def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I
@[simp]
lemma tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
public def tatePeriodUnit : ℂˣ := Units.mk0 _ tatePeriod_ne_zero
@[simp]
lemma val_tatePeriodUnit : (tatePeriodUnit : ℂ) = tatePeriod := rfl
@[simp]
lemma conj_tatePeriod : conj tatePeriod = -tatePeriod := by
  simp [tatePeriod, map_ofNat]
@[simp]
lemma exp_tatePeriod : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Defs ===
section
section
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace OAI.NumberTheory.Transcendence.MixedTate
public structure TMatrix (n : Type) [DecidableEq n] [Fintype n] where
  deg : n → ℤ
  P : GL n ℂ
  triangular : TriDeg deg tatePeriod P.val
theorem _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.ext : ∀ {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.MixedTate.TMatrix n}, Eq.{1} x.deg y.deg → Eq.{1} x.P y.P → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.ext_iff : ∀ {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.MixedTate.TMatrix n}, Eq.{1} x y ↔ Eq.{1} x.deg y.deg ∧ Eq.{1} x.P y.P := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1⟩; exact _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.ext _h0 _h1⟩
namespace TMatrix
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
public def ofMatrix (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) : TMatrix n :=
  ⟨d, (h.isUnit tatePeriod_ne_zero).unit, h⟩
@[simp]
lemma ofMatrix_deg (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) :
    (ofMatrix d M h).deg = d := rfl
@[simp]
lemma ofMatrix_val (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) :
    (ofMatrix d M h).P.val = M := rfl
variable (p : TMatrix n)
lemma triangular_inv : TriDeg p.deg (tatePeriod⁻¹) (p.P⁻¹).val :=
  p.triangular.inv tatePeriod_ne_zero
public def unip : Matrix n n ℂ := (gradeUnit p.deg tatePeriodUnit⁻¹).val * p.P.val
lemma triDeg_unip : TriDeg p.deg 1 p.unip := by
  simpa [unip] using (TriDeg.grade tatePeriodUnit⁻¹).mul p.triangular
lemma unip_apply (i j) : p.unip i j = p.P i j / tatePeriod ^ p.deg i := by
  rw [unip, gradeUnit_val, diagonal_mul]
  simp [div_eq_inv_mul]
public def sv : Matrix n n ℂ :=
  p.P.val * (p.P⁻¹).val.map (starRingEnd ℂ) * (gradeUnit p.deg (-1)).val
lemma triDeg_sv : TriDeg p.deg 1 p.sv := by
  simpa [sv] using
    (p.triangular.mul (p.triangular_inv.map (starRingEnd ℂ))).mul (TriDeg.grade (-1))
lemma sv_nilpotent : IsNilpotent (p.sv - 1) :=
  p.triDeg_sv.isNilpotent_sub_one
public def twist (k : ℤ) : TMatrix n :=
  ofMatrix (fun i => p.deg i + k) ((tatePeriod ^ k) • p.P.val) <| by
    intro i j hij
    rw [Matrix.smul_apply, p.triangular i j (by dsimp at hij; omega)]
    split
    · rw [smul_eq_mul, mul_comm, zpow_add₀ tatePeriod_ne_zero]
    · rw [smul_zero]
@[simp]
lemma twist_deg (k : ℤ) (i : n) : (p.twist k).deg i = p.deg i + k := rfl
@[simp]
lemma twist_val (k : ℤ) : (p.twist k).P.val = (tatePeriod ^ k) • p.P.val := rfl
@[simp]
lemma twist_unip (k : ℤ) : (p.twist k).unip = p.unip := by
  ext i j
  rw [unip_apply, unip_apply, twist_val, Matrix.smul_apply, smul_eq_mul, twist_deg,
    add_comm, zpow_add₀ tatePeriod_ne_zero, mul_div_mul_left]
  exact zpow_ne_zero _ tatePeriod_ne_zero
lemma twist_val_inv (k : ℤ) :
    ((p.twist k).P⁻¹).val = (tatePeriod ^ k)⁻¹ • (p.P⁻¹).val := by
  rw [← one_mul ((p.twist k).P⁻¹).val]
  have h : ((tatePeriod ^ k)⁻¹ • (p.P⁻¹).val) * (p.twist k).P.val = 1 := by
    rw [twist_val, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀
      (zpow_ne_zero _ tatePeriod_ne_zero), one_smul, Units.inv_mul]
  rw [← h, mul_assoc, Units.mul_inv, mul_one]
@[simp]
lemma twist_sv (k : ℤ) : (p.twist k).sv = p.sv := by
  have grade : (gradeUnit (p.twist k).deg (-1:ℂˣ)).val =
      ((-1 : ℂ) ^ k) • (gradeUnit p.deg (-1)).val := by
    rw [gradeUnit_val, gradeUnit_val, ← diagonal_smul]
    congr 1
    ext i
    simp [zpow_add₀ (neg_ne_zero.mpr one_ne_zero : (-1:ℂ) ≠ 0), mul_comm]
  rw [sv, sv, twist_val, twist_val_inv, grade,
    Matrix.map_smulₛₗ _ (starRingEnd ℂ) _ (fun _ => map_mul _ _ _),
    map_inv₀, map_zpow₀, conj_tatePeriod,
    mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    smul_smul, ← mul_zpow, neg_one_mul, smul_smul, mul_inv_cancel₀, one_smul]
  exact zpow_ne_zero _ (neg_ne_zero.mpr tatePeriod_ne_zero)
lemma sv_intertwine (q : TMatrix m) (f fB : Matrix m n ℂ)
    (deg : ShiftHomog q.deg p.deg 0 f)
    (period : f * p.P.val = q.P.val * fB)
    (real : f.map (starRingEnd ℂ) = f)
    (realB : fB.map (starRingEnd ℂ) = fB) :
    f * p.sv = q.sv * f := by
  have hi : fB * (p.P⁻¹).val = (q.P⁻¹).val * f := by
    have := congrArg (fun x : Matrix m n ℂ => (q.P⁻¹).val * x * (p.P⁻¹).val) period.symm
    rw [← Matrix.mul_assoc _ _ fB, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
    exact this
  have hi' := congrArg (fun x : Matrix m n ℂ => x.map (starRingEnd ℂ)) hi
  rw [Matrix.map_mul, Matrix.map_mul, real, realB] at hi'
  have hg : f * (gradeUnit p.deg (-1:ℂˣ)).val = ((gradeUnit q.deg (-1:ℂˣ)).val : Matrix m m ℂ) * f := by
    ext i j
    rw [gradeUnit_val, gradeUnit_val, diagonal_mul, mul_diagonal]
    by_cases hij : q.deg i - p.deg j = 0
    · rw [sub_eq_zero.mp hij, mul_comm]
    · rw [deg hij, zero_mul, mul_zero]
  rw [sv, sv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, period, Matrix.mul_assoc _ fB, hi']
  simp_rw [Matrix.mul_assoc]
  rw [hg]
public def step (d : ℕ) (z : ℂ) : TMatrix (Fin 2) :=
  ofMatrix ![(d:ℤ)+1, 0] !![tatePeriod ^ (d+1), z; 0, 1] <| by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_zero,
      cons_val_one] at hij
    · simp [zpow_add₀ tatePeriod_ne_zero, pow_succ]
    · omega
    · rfl
    · simp
lemma step_deg (d : ℕ) (z : ℂ) : (step d z).deg = ![(d:ℤ)+1, 0] := rfl
lemma step_P (d : ℕ) (z : ℂ) :
    (step d z).P.val = !![tatePeriod ^ (d+1), z; 0, 1] := rfl
end TMatrix
end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.PathMatrix ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Set
variable {α : Type} (p : α ↪ ℂ)
public def poleDomain : Set ℂ := (Set.range p)ᶜ
theorem mem_poleDomain (z : ℂ) :
    z ∈ poleDomain p ↔ ∀ a, z ≠ p a := by
  simp [poleDomain, eq_comm]
theorem ne_pole (z : poleDomain p) (a) : (z : ℂ) ≠ p a :=
  (mem_poleDomain ..).mp z.prop a
theorem poleDomain_open [Finite α] : IsOpen (poleDomain p) :=
  (Set.finite_range _).isClosed.isOpen_compl
public instance [Finite α] : IsAnalyticCurve (poleDomain p) :=
  .of_isOpen (poleDomain_open p)
public instance [Finite α] : PathConnectedSpace (poleDomain p) := by
  let S := (Set.finite_range p).toFinset
  have : poleDomain p = U S := by simp [poleDomain, U, S]
  rw [this]
  infer_instance
public def poleForm (a : α) : OneForm (poleDomain p) :=
  OneForm.ofFun (fun z => ((z : ℂ) - p a)⁻¹) Subtype.val
    (fun _ => (regAt_subtype_val.sub regAt_const).inv (sub_ne_zero.mpr (ne_pole _ _ _)))
    (fun _ => regAt_subtype_val)
theorem poleForm_eval (a : α) {f : ℂ → poleDomain p} {z}
    (hf : HolAt f z) :
    (poleForm p a).eval f z =
      deriv (fun t => (f t : ℂ)) z / ((f z : ℂ) - p a) := by
  rw [poleForm, OneForm.ofFun, OneForm.mul_eval, OneForm.d_eval _ _ hf,
    div_eq_inv_mul]
  rfl
public abbrev poleHolonomy {x y : poleDomain p} (b : Bound) (γ : πpath x y) : Series ℂ α b :=
  holonomy b (poleForm p) γ
public def ordinaryRat (x y : poleDomain p) (n : ℕ) : Submodule ℚ (TWords ℂ α n) :=
  Submodule.span ℚ (Set.range (fun γ : πpath x y => poleHolonomy p (.fin n) γ))
theorem poleHolonomy_mem {x y : poleDomain p} (n : ℕ) (γ : πpath x y) :
    poleHolonomy p (.fin n) γ ∈ ordinaryRat p x y n :=
  Submodule.subset_span ⟨γ, rfl⟩
section
open MixedTate Matrix
variable [DecidableEq α] [Finite α] {n : ℕ}
public def wordColumn (P : TMatrix (Word α n)) (j : Word α n) : TWords ℂ α n :=
  ⟨fun w => P.P w j⟩
theorem wordColumn_coeff (P : TMatrix (Word α n)) (j w : Word α n) :
    wordColumn P j w = P.P w j :=
  (Series.coeff_eq _ w).symm
public structure IsWordMatrix (V : Submodule ℚ (TWords ℂ α n)) (P : TMatrix (Word α n)) : Prop where
  deg (w : Word α n) : P.deg w = w.val.length
  span : Submodule.span ℚ (Set.range (wordColumn P)) = V
public abbrev IsPathMatrix (x y : poleDomain p) (n : ℕ) (P : TMatrix (Word α n)) : Prop :=
  IsWordMatrix (ordinaryRat p x y n) P
namespace IsWordMatrix
variable {V : Submodule ℚ (TWords ℂ α n)} {P : TMatrix (Word α n)}
theorem column_mem (h : IsWordMatrix V P) (i) : wordColumn P i ∈ V :=
  h.span ▸ Submodule.subset_span ⟨i, rfl⟩
theorem coeff_sum (P : TMatrix (Word α n)) (c : Word α n → ℚ) :
    (∑ i, c i • wordColumn P i).coeff =
      P.P.val *ᵥ (fun i => (c i : ℂ)) := by
  funext w
  rw [Series.coeff_eq]
  simp only [Series.sum_apply, Series.smul_apply, wordColumn_coeff,
    Matrix.mulVec, dotProduct, Rat.smul_def, mul_comm]
theorem mem_iff (h : IsWordMatrix V P) (v : TWords ℂ α n) :
    v ∈ V ↔ ∃ c : Word α n → ℚ, v.coeff = P.P.val *ᵥ (fun i => (c i : ℂ)) := by
  rw [← h.span, Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  rw [← coeff_sum, Series.coeff_injective.eq_iff, eq_comm]
theorem mem_iff' (h : IsWordMatrix V P) (v : TWords ℂ α n) :
    v ∈ V ↔ ∀ i, ((P.P⁻¹).val *ᵥ v.coeff) i ∈ Set.range (fun c : ℚ => (c : ℂ)) := by
  rw [h.mem_iff]
  constructor
  · rintro ⟨c, e⟩ i
    rw [e, mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact ⟨_, rfl⟩
  · intro h
    choose c hc using h
    refine ⟨c, ?_⟩
    rw [funext hc, mulVec_mulVec, Units.mul_inv, one_mulVec]
end IsWordMatrix
end
end OAI.NumberTheory.Transcendence.Curves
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

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Line ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic KaehlerDifferential Polynomial
variable {α k : Type} [Field k] (p : α ↪ k)
public def poleMap {K : Type} [Field K] (ι : k →+* K) : α ↪ K :=
  p.trans ⟨ι, ι.injective⟩
@[simp] theorem poleMap_apply {K : Type} [Field K] (ι : k →+* K) (i) :
    poleMap p ι i = ι (p i) := rfl
variable [Finite α]
public def poleLine : Line k := .punctured (Set.finite_range p).toFinset
theorem poleLine_eval {M : Type*} [CommRing M] (ι : k →+* M) (z : M) :
    IsUnit ((poleLine p).d.eval₂ ι z) ↔ ∀ i, IsUnit (z - ι (p i)) := by
  simp [poleLine, Line.punctured, eval₂_finsetProd]
public def polePt {M : Type*} [CommRing M] (ι : k →+* M) (z : M)
    (hz : ∀ i, IsUnit (z - ι (p i))) : Sol ι (poleLine p).R :=
  (poleLine p).eval ι z ((poleLine_eval ..).mpr hz)
@[simp] theorem polePt_t {M : Type*} [CommRing M] (ι : k →+* M) (z : M) (hz) :
    polePt p ι z hz (poleLine p).t = z :=
  Line.eval_t ..
theorem isUnit_t_sub {M : Type*} [CommRing M] {ι : k →+* M}
    (x : Sol ι (poleLine p).R) (i : α) : IsUnit (x (poleLine p).t - ι (p i)) :=
  (poleLine_eval ..).mp (Line.eval_isUnit _ x) i
public def poleUnit (i : α) : (poleLine p).Rˣ :=
  (isUnit_t_sub p (ι := algebraMap k (poleLine p).R)
    ⟨RingHom.id _, fun _ => rfl⟩ i).unit
theorem poleUnit_val (i : α) :
    (poleUnit p i : (poleLine p).R) = (poleLine p).t - algebraMap _ _ (p i) := rfl
public def poleDlog (i : α) : Ω[(poleLine p).R⁄k] :=
  (poleUnit p i)⁻¹.val • D k _ (poleLine p).t
theorem poleDlog_eq (i : α) :
    poleDlog p i = ((poleUnit p i)⁻¹).val • D k _ (poleUnit p i).val := by
  simp [poleUnit_val, poleDlog]
variable (ι : k →+* ℂ)
theorem U_poleLine :
    U ((poleLine p).poles ι) = poleDomain (poleMap p ι) := by
  ext
  simp only [U, Set.mem_compl_iff, Finset.mem_coe, Line.mem_poles,
    mem_poleDomain, poleMap_apply]
  simpa only [isUnit_iff_ne_zero, sub_ne_zero] using poleLine_eval p ι _
public def poleEquiv : Sol ι (poleLine p).R ≃ₜ poleDomain (poleMap p ι) where
  toFun x := ⟨x (poleLine p).t, (mem_poleDomain ..).mpr fun i =>
    sub_ne_zero.mp (isUnit_t_sub p x i).ne_zero⟩
  invFun z := polePt p ι z (fun i => (sub_ne_zero.mpr (ne_pole _ z i)).isUnit)
  left_inv _ := Line.sol_ext _ (polePt_t ..)
  right_inv _ := Subtype.ext (polePt_t ..)
  continuous_toFun := (Sol.continuous_apply _).subtype_mk _
  continuous_invFun := by
    have : Topology.IsOpenEmbedding (fun x : Sol ι (poleLine p).R => x (poleLine p).t) :=
      (Sol.polynomialHomeo ι).isOpenEmbedding.comp
        (Sol.isOpenEmbedding_restrict_away _ (poleLine p).d)
    rw [this.isInducing.continuous_iff]
    exact (continuous_subtype_val : Continuous (Subtype.val : poleDomain (poleMap p ι) → ℂ)).congr
      (fun z => (polePt_t p ι z.val _).symm)
theorem poleEquiv_apply (x) :
    (poleEquiv p ι x : ℂ) = x (poleLine p).t := rfl
@[simp] theorem poleEquiv_symm_t (z) :
    (poleEquiv p ι).symm z (poleLine p).t = z :=
  congrArg Subtype.val ((poleEquiv p ι).apply_symm_apply _)
theorem hol_poleEquiv (x) : HolAt (poleEquiv p ι) x :=
  (Sol.regAt_apply _ _).subtype_mk _
theorem pathConnected_poleLine : PathConnectedSpace (Sol ι (poleLine p).R) :=
  (poleEquiv p ι).symm.surjective.pathConnectedSpace (poleEquiv p ι).symm.continuous
variable {ι}
theorem oneForm_poleDlog (i) :
    oneForm ι (poleDlog p i) =
      OneForm.pull _ (hol_poleEquiv p ι) (poleForm (poleMap p ι) i) := by
  apply OneForm.ext; intro f z hf
  have := (hol_poleEquiv p ι _).comp hf
  have hi : f z ((poleUnit p i)⁻¹).val = (f z (poleLine p).t - ι (p i))⁻¹ := by
    rw [← show f z (poleUnit p i).val = f z (poleLine p).t - ι (p i) from by simp [poleUnit_val]]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  rw [OneForm.pull_eval _ _ _ hf, poleForm_eval _ _ this, div_eq_inv_mul, poleDlog,
    oneForm_eval_smul, oneForm_eval_D _ hf, hi]
  rfl
section
variable [CurveTopo]
local instance _mtInst_26 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
theorem poleHolonomy_map {x y : Sol ι (poleLine p).R} (γ : πpath x y) (b : Bound) :
    poleHolonomy (poleMap p ι) b (γ.map (poleEquiv p ι)) =
      regularHolonomy (poleDlog p) b γ := by
  rw [poleHolonomy, holonomy_map _ _ _ _ (hol_poleEquiv p ι)]
  unfold regularHolonomy
  congr 1
  exact funext fun _ => (oneForm_poleDlog p _).symm
theorem ordinaryRat_poleEquiv (x y : Sol ι (poleLine p).R) (n : ℕ) :
    ordinaryRat (poleMap p ι) (poleEquiv p ι x) (poleEquiv p ι y) n =
      Submodule.span ℚ (Set.range (fun γ : πpath x y =>
        regularHolonomy (poleDlog p) (.fin n) γ)) := by
  rw [ordinaryRat, ← (PathBasis.viaHomeo (poleEquiv p ι) x y).surjective.range_comp]
  simp_rw [← poleHolonomy_map]
  rfl
variable [DecidableEq α] [FreeLine] (ι)
theorem poleLine_normal :
    ∃ b : PathBasis (Sol ι (poleLine p).R) α, ∀ x i j,
      b.firstPeriod (poleDlog p) x i j = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := exists_normal_pole_basis (poleMap p ι)
  refine ⟨b.comapHomeo (poleEquiv p ι), fun x i j => ?_⟩
  have := poleHolonomy_map p ((b.comapHomeo (poleEquiv p ι)).gen x j) .top
  rw [b.map_comapHomeo_gen] at this
  rw [← h (poleEquiv p ι x)]
  replace this := congrArg (fun s => s [i]) this.symm
  have t : Bound.top.Allows [i].length := trivial
  rw [regularHolonomy_apply _ _ t, poleHolonomy, holonomy_apply _ _ t] at this
  exact this
omit [DecidableEq α] in
include ι in
theorem poleDlog_basis [Perfect] : IsFormBasis (poleDlog p) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨b, h⟩ := poleLine_normal p ι
  have := pathConnected_poleLine p ι
  obtain ⟨_, hh⟩ := b.exists_isFormBasis
  have := Module.Finite.of_basis hh.basis
  let x : Sol ι (poleLine p).R := Classical.ofNonempty
  have hi : LinearIndependent k (fun i => classOf k _ (poleDlog p i)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf j
    let g := (LoopChar.eval (b.gen x j)).comp (HdR.integral x)
    have hg (i) : g (classOf k _ (poleDlog p i)) = if i = j then tatePeriod else 0 :=
      h x i j
    replace hf := congrArg g hf
    simp only [map_sum, map_smulₛₗ, hg, map_zero, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hf
    exact (map_eq_zero _).mp ((mul_eq_zero.mp hf).resolve_right tatePeriod_ne_zero)
  exact ⟨hi, hi.span_eq_top_of_card_eq_finrank' (by rw [b.finrank_hdR, Nat.card_eq_fintype_card])⟩
end
theorem exists_polePt {z : poleDomain (poleMap p ι)} (hz : (z : ℂ) ∈ Set.range ι) :
    ∃ x : Sol (RingHom.id k) (poleLine p).R, poleEquiv p ι (x.map ι) = z := by
  obtain ⟨a, ha⟩ := hz
  have h (i) : IsUnit (a - p i) := by
    refine (sub_ne_zero.mpr ?_).isUnit
    rintro rfl
    exact ne_pole _ z i ha.symm
  refine ⟨polePt p (RingHom.id k) a h, Subtype.ext ?_⟩
  exact (congrArg ι (polePt_t ..)).trans ha
section
variable {p : α ↪ ℂ} {x y : poleDomain p} [CurveTopo] [IteratedComparison]
theorem ordinaryRat_period (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar)
    {n : ℕ} {v : TWords ℂ α n} (hv : v ∈ ordinaryRat p x y n)
    (w : Word α n) :
    v w ∈ periodField := by
  obtain ⟨p, rfl⟩ : ∃ q : α ↪ qbar, poleMap q (algebraMap qbar ℂ) = p :=
    ⟨⟨fun i => ⟨_, hp i⟩, fun _ _ e => p.injective (congrArg Subtype.val e)⟩, rfl⟩
  obtain ⟨x, rfl⟩ := exists_polePt p (z := x) ⟨⟨_, hx⟩, rfl⟩
  obtain ⟨y, rfl⟩ := exists_polePt p (z := y) ⟨⟨_, hy⟩, rfl⟩
  rw [ordinaryRat_poleEquiv] at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨γ, rfl⟩ := h
    rw [regularHolonomy_apply _ _ w.2]
    exact regularWord.mem_periodField γ _ (fun a => (x a).property) (fun a => (y a).property)
  | zero => simp
  | add _ _ _ _ hv hu => rw [Series.add_apply]; exact periodField.add_mem hv hu
  | smul a _ _ hv =>
    rw [Series.smul_apply, Rat.smul_def]
    exact periodField.mul_mem (by simp) hv
theorem IsPathMatrix.period [DecidableEq α] {n P} (h : IsPathMatrix p x y n P)
    (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar) (i j) :
    P.P i j ∈ periodField := by
  rw [← wordColumn_coeff]
  exact ordinaryRat_period hp hx hy (h.column_mem j) i
theorem poleHolonomy_period (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar)
    (γ : πpath x y) (l) :
    poleHolonomy p .top γ l ∈ periodField := by
  have := ordinaryRat_period hp hx hy (poleHolonomy_mem p l.length γ) ⟨l, le_rfl⟩
  simpa [poleHolonomy, holonomy_apply] using this
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
open Polynomial
variable (k : Type) [Field k]
public def puncture : Unit ↪ k := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩
@[simp] theorem puncture_apply (i) : puncture k i = 0 := rfl
public abbrev line := poleLine (puncture k)
public abbrev R := (line k).R
public abbrev t : R k := (line k).t
@[simp] theorem d_eq : (line k).d = X := by
  have h : (Set.finite_range (puncture k)).toFinset = {0} := by ext; simp [eq_comm]
  simp only [line, poleLine, h, Line.punctured, Finset.prod_singleton, map_zero, sub_zero]
theorem isUnit_t : IsUnit (t k) := by
  have h := (line k).d_unit
  rwa [d_eq] at h
public abbrev ω : KaehlerDifferential k (R k) := poleDlog (puncture k) ()
@[simp] theorem coe_poleUnit (i) : (poleUnit (puncture k) i).val = t k := by
  simp [poleUnit_val]
theorem ω_eq : ω k = (Ring.inverse (t k)) • KaehlerDifferential.D k (R k) (t k) := by
  unfold ω
  rw [poleDlog_eq, ← coe_poleUnit k (), Ring.inverse_unit]
local instance : IsLocalization (Submonoid.powers (X : k[X])) (R k) := by
  rw [← d_eq]
  infer_instance
local instance : IsScalarTower k k[X] (LaurentPolynomial k) :=
  .of_algebraMap_eq fun x => by
    rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
public def laurentEquiv : R k ≃ₐ[k] LaurentPolynomial k :=
  (IsLocalization.algEquiv (Submonoid.powers (X : k[X])) _ _).restrictScalars k
@[simp] theorem laurentEquiv_t : laurentEquiv k (t k) = LaurentPolynomial.T 1 := by
  rw [laurentEquiv, AlgEquiv.restrictScalars_apply, t, Line.t, AlgEquiv.commutes,
    LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
@[simp] theorem laurentEquiv_symm_T :
    (laurentEquiv k).symm (LaurentPolynomial.T 1) = t k :=
  (laurentEquiv k).symm_apply_eq.mpr (laurentEquiv_t k).symm
variable {k}
section
variable {M : Type*} [CommRing M] (ι : k →+* M)
public def pt (z : M) (hz : IsUnit z) : Sol ι (R k) :=
  polePt (puncture k) ι z (by simpa using hz)
@[simp] theorem pt_t (z : M) (hz) : pt ι z hz (t k) = z := polePt_t ..
theorem ext {x y : Sol ι (R k)} (h : x (t k) = y (t k)) : x = y :=
  (line k).sol_ext h
end
@[simp] theorem val_ne_zero {ι : k →+* ℂ} (x : Sol ι (R k)) : x (t k) ≠ 0 :=
  ((isUnit_t k).map x).ne_zero
public def base (k : Type) [Field k] : Sol (RingHom.id k) (R k) :=
  pt (RingHom.id k) 1 isUnit_one
@[simp] theorem base_t : (base k) (t k) = 1 := pt_t ..
variable {ι : k →+* ℂ} {x y : Sol ι (R k)}
open Complex
public def expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) : Path x y where
  toFun s := pt ι (exp (ℓ * (s : ℝ)) * x (t k)) (by simp)
  continuous_toFun := by
    rw [(poleEquiv (puncture k) ι).isInducing.continuous_iff, continuous_induced_rng]
    simp only [Function.comp_def, poleEquiv_apply, pt_t]
    fun_prop
  source' := ext ι (by simp)
  target' := ext ι (by simp [h])
@[simp] theorem expPath_val (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) (s) :
    expPath ℓ h s (t k) = exp (ℓ * (s : ℝ)) * x (t k) :=
  pt_t _ _ (by simp)
theorem single_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    iteratedIntegral ((Path.Homotopic.Quotient.mk (expPath ℓ h)).map (poleEquiv (puncture k) ι))
      [poleForm (poleMap (puncture k) ι) ()] = ℓ := by
  have H := single_pole_log (poleMap (puncture k) ι) ()
    ((expPath ℓ h).map (poleEquiv (puncture k) ι).continuous)
    (fun s => ℓ * (s : ℝ)) (by fun_prop) (by simp [poleEquiv_apply])
  simpa using! H
section
variable [CurveTopo]
local instance _mtInst_23 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
theorem regularWord_ω (γ : πpath x y) :
    regularWord γ [ω k] =
      iteratedIntegral (γ.map (poleEquiv (puncture k) ι))
        [poleForm (poleMap (puncture k) ι) ()] := by
  rw [iteratedIntegral_map _ _ (hol_poleEquiv (puncture k) ι)]
  simp only [regularWord, ω, List.map_cons, List.map_nil, oneForm_poleDlog]
  rfl
theorem regularWord_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    regularWord (.mk (expPath ℓ h)) [ω k] = ℓ := by
  rw [regularWord_ω, single_expPath]
theorem exp_regularWord (γ : πpath x y) :
    exp (regularWord γ [ω k]) = y (t k) / x (t k) := by
  rw [regularWord_ω, exp_single_pole]
  simp [poleEquiv_apply]
end
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Affine.Twist ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Matrix
variable {X Y Z : Type} [HasSigma X] [HasSigma Y] [HasSigma Z]
@[simp] theorem twist_refl_apply (x : X) : twist (.refl _) x = x :=
  twist_refl x
@[simp] theorem twist_symm_twist (σ : GalC) (x : X) :
    twist σ.symm (twist σ x) = x := by
  rw [← twist_trans, RingEquiv.self_trans_symm, twist_refl]
@[simp] theorem twist_twist_symm (σ : GalC) (x : X) :
    twist σ (twist σ.symm x) = x := by
  rw [← twist_trans, RingEquiv.symm_trans_self, twist_refl]
public def twistEquiv (σ : GalC) : X ≃ X where
  toFun := twist σ
  invFun := twist σ.symm
  left_inv := twist_symm_twist _
  right_inv := twist_twist_symm _
@[simp] theorem twistEquiv_apply (σ : GalC) (x : X) :
    twistEquiv σ x = twist σ x := rfl
@[simp] theorem twistEquiv_symm (σ : GalC) :
    (twistEquiv σ : X ≃ X).symm = twistEquiv σ.symm := by ext; rfl
theorem twist_injective (σ : GalC) : Function.Injective (twist σ : X → X) :=
  (twistEquiv σ).injective
@[simp] theorem twist_inj (σ : GalC) {x y : X} : twist σ x = twist σ y ↔ x = y :=
  (twist_injective σ).eq_iff
theorem twist_surjective (σ : GalC) : Function.Surjective (twist σ : X → X) :=
  (twistEquiv σ).surjective
@[simp] theorem twist_complex (σ : GalC) (x : ℂ) : twist σ x = σ x := rfl
@[simp] theorem twist_fst (σ : GalC) (p : X × Y) : (twist σ p).1 = twist σ p.1 := rfl
@[simp] theorem twist_snd (σ : GalC) (p : X × Y) : (twist σ p).2 = twist σ p.2 := rfl
@[simp] theorem twist_prod (σ : GalC) (x : X) (y : Y) :
    twist σ (x, y) = (twist σ x, twist σ y) := rfl
@[simp] theorem twist_pi_apply {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    (σ : GalC) (f : ∀ i, A i) (i : ι) :
    twist σ f i = twist σ (f i) := rfl
@[simp] theorem twist_matrix_apply {m n : Type} (σ : GalC) (x : Matrix m n X)
    (i : m) (j : n) : twist σ x i j = twist σ (x i j) := rfl
@[simp] theorem twist_units_val (σ : GalC) (x : ℂˣ) : (twist σ x : ℂ) = σ x := rfl
@[simp] theorem twist_gl_val {n : Type} [Fintype n] [DecidableEq n] (σ : GalC) (x : GL n ℂ) :
    (twist σ x : Matrix n n ℂ) = twist σ (x : Matrix n n ℂ) := rfl
theorem twist_matrix_eq_map {m n : Type} (σ : GalC) (x : Matrix m n ℂ) :
    twist σ x = x.map σ := rfl
theorem twist_gl_eq_map {n : Type} [Fintype n] [DecidableEq n] (σ : GalC) (x : GL n ℂ) :
    twist σ x = GeneralLinearGroup.map σ.toRingHom x := rfl
public class TwistAdd (X : Type) [HasSigma X] [Add X] : Prop where
  twist_add : ∀ (σ : GalC) (x y : X), twist σ (x + y) = twist σ x + twist σ y
public class TwistMul (X : Type) [HasSigma X] [Mul X] : Prop where
  twist_mul : ∀ (σ : GalC) (x y : X), twist σ (x * y) = twist σ x * twist σ y
export TwistMul (twist_mul)
export TwistAdd (twist_add)
@[simp] theorem twist_mul_simp [Mul X] [TwistMul X] (σ : GalC) (x y : X) :
    twist σ (x * y) = twist σ x * twist σ y := twist_mul σ x y
@[simp] theorem twist_add_simp [Add X] [TwistAdd X] (σ : GalC) (x y : X) :
    twist σ (x + y) = twist σ x + twist σ y := twist_add σ x y
public def twistMulEquiv [Mul X] [TwistMul X] (σ : GalC) : X ≃* X where
  __ := twistEquiv σ
  map_mul' := twist_mul _
public def twistAddEquiv [Add X] [TwistAdd X] (σ : GalC) : X ≃+ X where
  __ := twistEquiv σ
  map_add' := twist_add _
@[simp] theorem twistMulEquiv_apply [Mul X] [TwistMul X]
    (σ : GalC) (x : X) : twistMulEquiv σ x = twist σ x := rfl
@[simp] theorem twistAddEquiv_apply [Add X] [TwistAdd X]
    (σ : GalC) (x : X) : twistAddEquiv σ x = twist σ x := rfl
public def twistRingEquiv [Add X] [Mul X] [TwistAdd X] [TwistMul X] (σ : GalC) :
    X ≃+* X where
  __ := twistMulEquiv σ
  map_add' := twist_add _
@[simp] theorem twistRingEquiv_apply [Add X] [Mul X] [TwistAdd X] [TwistMul X]
    (σ : GalC) (x : X) : twistRingEquiv σ x = twist σ x := rfl
@[simp] theorem twist_one [Monoid X] [TwistMul X] (σ : GalC) :
    twist σ (1 : X) = 1 :=
  map_one (twistMulEquiv σ : X ≃* X)
@[simp] theorem twist_zero [AddMonoid X] [TwistAdd X] (σ : GalC) :
    twist σ (0 : X) = 0 :=
  map_zero (twistAddEquiv σ : X ≃+ X)
@[simp] theorem twist_inv [Group X] [TwistMul X] (σ : GalC) (x : X) :
    twist σ x⁻¹ = (twist σ x)⁻¹ :=
  map_inv (twistMulEquiv σ) x
@[simp] theorem twist_neg [AddGroup X] [TwistAdd X] (σ : GalC) (x : X) :
    twist σ (-x) = -(twist σ x) :=
  map_neg (twistAddEquiv σ) x
@[simp] theorem twist_div [Group X] [TwistMul X] (σ : GalC) (x y : X) :
    twist σ (x / y) = twist σ x / twist σ y :=
  map_div (twistMulEquiv σ) x y
@[simp] theorem twist_sub [AddGroup X] [TwistAdd X] (σ : GalC) (x y : X) :
    twist σ (x - y) = twist σ x - twist σ y :=
  map_sub (twistAddEquiv σ) x y
@[simp] theorem twist_pow [Monoid X] [TwistMul X]
    (σ : GalC) (x : X) (n : ℕ) : twist σ (x ^ n) = twist σ x ^ n :=
  map_pow (twistMulEquiv σ) x n
@[simp] theorem twist_nsmul [AddMonoid X] [TwistAdd X]
    (σ : GalC) (x : X) (n : ℕ) : twist σ (n • x) = n • twist σ x :=
  map_nsmul (twistAddEquiv σ) n x
@[simp] theorem twist_zpow [Group X] [TwistMul X]
    (σ : GalC) (x : X) (n : ℤ) : twist σ (x ^ n) = twist σ x ^ n :=
  map_zpow (twistMulEquiv σ) x n
@[simp] theorem twist_zsmul [AddGroup X] [TwistAdd X]
    (σ : GalC) (x : X) (n : ℤ) : twist σ (n • x) = n • twist σ x :=
  map_zsmul (twistAddEquiv σ) n x
@[simp] theorem twist_finsetProd [CommMonoid X] [TwistMul X] {ι : Type*}
    (σ : GalC) (s : Finset ι) (f : ι → X) :
    twist σ (∏ i ∈ s, f i) = ∏ i ∈ s, twist σ (f i) :=
  map_prod (twistMulEquiv σ) f s
@[simp] theorem twist_finsetSum [AddCommMonoid X] [TwistAdd X] {ι : Type*}
    (σ : GalC) (s : Finset ι) (f : ι → X) :
    twist σ (∑ i ∈ s, f i) = ∑ i ∈ s, twist σ (f i) :=
  map_sum (twistAddEquiv σ) f s
public instance : TwistMul ℂ where
  twist_mul σ := map_mul σ
public instance : TwistAdd ℂ where
  twist_add σ := map_add σ
public instance [Mul X] [Mul Y] [TwistMul X] [TwistMul Y] :
    TwistMul (X × Y) where
  twist_mul σ x y := Prod.ext (twist_mul σ x.1 y.1) (twist_mul σ x.2 y.2)
public instance [Add X] [Add Y] [TwistAdd X] [TwistAdd Y] :
    TwistAdd (X × Y) where
  twist_add σ x y := Prod.ext (twist_add σ x.1 y.1) (twist_add σ x.2 y.2)
public instance {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    [∀ i, Mul (A i)] [∀ i, TwistMul (A i)] : TwistMul (∀ i, A i) where
  twist_mul σ x y := funext fun i => twist_mul σ (x i) (y i)
public instance {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    [∀ i, Add (A i)] [∀ i, TwistAdd (A i)] : TwistAdd (∀ i, A i) where
  twist_add σ x y := funext fun i => twist_add σ (x i) (y i)
public instance : TwistMul ℂˣ where
  twist_mul σ := map_mul (Units.map σ.toRingHom.toMonoidHom)
section Matrices
variable {l m n : Type}
public instance [Add X] [TwistAdd X] : TwistAdd (Matrix m n X) :=
  inferInstanceAs (TwistAdd (m → n → X))
@[simp] theorem twist_matrix_mul [Fintype m] [AddCommMonoid X] [Mul X]
    [TwistAdd X] [TwistMul X] (σ : GalC) (a : Matrix l m X) (b : Matrix m n X) :
    twist σ (a * b) = twist σ a * twist σ b := by
  ext
  simp only [Matrix.mul_apply, twist_matrix_apply, twist_finsetSum, twist_mul]
public instance [Fintype n] [AddCommMonoid X] [Mul X] [TwistAdd X] [TwistMul X] :
    TwistMul (Matrix n n X) where
  twist_mul := twist_matrix_mul
public instance [Fintype n] [DecidableEq n] : TwistMul (GL n ℂ) where
  twist_mul σ := map_mul (GeneralLinearGroup.map σ.toRingHom)
@[simp] theorem twist_matrix_mulVec [Fintype n] [Semiring X] [TwistAdd X] [TwistMul X]
    (σ : GalC) (a : Matrix m n X) (v : n → X) :
    twist σ (a *ᵥ v) = twist σ a *ᵥ twist σ v :=
  funext fun i => (twistRingEquiv σ).toRingHom.map_mulVec a v i
theorem twist_matrix_det [Fintype n] [DecidableEq n] [CommRing X]
    [TwistAdd X] [TwistMul X] (σ : GalC) (a : Matrix n n X) :
    twist σ a.det = (twist σ a).det :=
  (twistRingEquiv σ).toRingHom.map_det a
@[simp] theorem twist_matrix_transpose (σ : GalC) (a : Matrix m n X) :
    twist σ aᵀ = (twist σ a)ᵀ := rfl
@[simp] theorem twist_gl_smul [Fintype n] [DecidableEq n]
    (σ : GalC) (g : GL n ℂ) (v : n → ℂ) :
    twist σ (g • v) = twist σ g • twist σ v :=
  twist_matrix_mulVec σ g.val v
end Matrices
variable {K L : Type} [Field K] [Field L] [Algebra K ℂ] [Algebra L ℂ]
theorem Fixes.refl (K : Type) [Field K] [Algebra K ℂ] :
    Fixes (.refl _) K := fun _ => rfl
theorem Fixes.symm {σ : GalC} (h : Fixes σ K) : Fixes σ.symm K := by
  intro x
  exact σ.injective ((σ.apply_symm_apply _).trans (h x).symm)
theorem Fixes.trans {σ τ : GalC} (h : Fixes σ K) (h' : Fixes τ K) :
    Fixes (σ.trans τ) K := by
  intro x
  rw [RingEquiv.trans_apply, h, h']
theorem Fixes.of_range_subset {σ : GalC} (hσ : Fixes σ L)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    Fixes σ K := by
  intro x
  obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
  rw [← hy]
  exact hσ y
theorem Fixes.of_tower (K : Type) [Field K] [Algebra K ℂ]
    [Algebra K L] [IsScalarTower K L ℂ] {σ : GalC} (h : Fixes σ L) :
    Fixes σ K := by
  intro x
  rw [IsScalarTower.algebraMap_apply K L ℂ]
  exact h _
@[simp] theorem Fixes.rat (σ : GalC) : Fixes σ ℚ := by
  intro x
  rw [eq_ratCast, map_ratCast]
theorem fixes_complex_iff {σ : GalC} : Fixes σ ℂ ↔ σ = .refl _ :=
  ⟨fun h => RingEquiv.ext h, by rintro rfl; exact Fixes.refl _⟩
theorem fixes_algEquiv (e : ℂ ≃ₐ[K] ℂ) : Fixes e.toRingEquiv K := e.commutes
public def Fixes.algEquiv {σ : GalC} (h : Fixes σ K) : ℂ ≃ₐ[K] ℂ where
  __ := σ
  commutes' := h
theorem IsRationalPoint.mono_range {x : X} (hx : IsRationalPoint K x)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    IsRationalPoint L x :=
  fun σ hσ => hx σ (hσ.of_range_subset h)
theorem DefinedOver.mono_range {s : Set X} (hs : DefinedOver K s)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    DefinedOver L s :=
  fun σ hσ => hs σ (hσ.of_range_subset h)
theorem EquivariantOver.mono_range {f : X → Y} (hf : EquivariantOver K f)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    EquivariantOver L f :=
  fun σ hσ => hf σ (hσ.of_range_subset h)
theorem RationalOn.mono_range {s : Set X} {f : s → Y} (hf : RationalOn K f)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    RationalOn L f :=
  fun σ hσ => hf σ (hσ.of_range_subset h)
section
variable (L) [Algebra K L] [IsScalarTower K L ℂ]
theorem IsRationalPoint.mono {x : X} (hx : IsRationalPoint K x) :
    IsRationalPoint L x :=
  fun σ hσ => hx σ (hσ.of_tower K)
theorem DefinedOver.mono {s : Set X} (hs : DefinedOver K s) :
    DefinedOver L s :=
  fun σ hσ => hs σ (hσ.of_tower K)
theorem EquivariantOver.mono {f : X → Y} (hf : EquivariantOver K f) :
    EquivariantOver L f :=
  fun σ hσ => hf σ (hσ.of_tower K)
theorem RationalOn.mono {s : Set X} {f : s → Y} (hf : RationalOn K f) :
    RationalOn L f :=
  fun σ hσ => hf σ (hσ.of_tower K)
end
theorem IsRationalPoint.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {x : X} (hx : IsRationalPoint ℚ x) : IsRationalPoint K x :=
  fun σ _ => hx σ (.rat σ)
theorem DefinedOver.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {s : Set X} (hs : DefinedOver ℚ s) : DefinedOver K s :=
  fun σ _ => hs σ (.rat σ)
theorem EquivariantOver.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {f : X → Y} (hf : EquivariantOver ℚ f) : EquivariantOver K f :=
  fun σ _ => hf σ (.rat σ)
theorem RationalOn.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {s : Set X} {f : s → Y} (hf : RationalOn ℚ f) : RationalOn K f :=
  fun σ _ => hf σ (.rat σ)
@[simp] theorem isRationalPoint_complex (x : X) : IsRationalPoint ℂ x := by
  intro σ h
  rw [fixes_complex_iff.mp h, twist_refl]
@[simp] theorem definedOver_complex (s : Set X) : DefinedOver ℂ s := by
  intro σ h x hx
  rwa [fixes_complex_iff.mp h, twist_refl]
@[simp] theorem equivariantOver_complex (f : X → Y) : EquivariantOver ℂ f := by
  intro σ h x
  rw [fixes_complex_iff.mp h, twist_refl, twist_refl]
@[simp] theorem rationalOn_complex {s : Set X} (f : s → Y) : RationalOn ℂ f := by
  intro σ h
  rw [fixes_complex_iff.mp h]
  intro x hx hx'
  rw [twist_refl]
  exact congrArg f (Subtype.ext (twist_refl _).symm)
@[simp] theorem definedOver_univ : DefinedOver K (univ : Set X) :=
  fun _ _ _ _ => mem_univ _
@[simp] theorem definedOver_empty : DefinedOver K (∅ : Set X) :=
  fun _ _ _ h => h
variable {s t : Set X}
theorem DefinedOver.twist_mem_iff (hs : DefinedOver K s) {σ : GalC} (h : Fixes σ K) {x : X} :
    twist σ x ∈ s ↔ x ∈ s :=
  ⟨fun hx => by simpa using hs σ.symm h.symm hx, fun hx => hs σ h hx⟩
theorem DefinedOver.preimage_twist (hs : DefinedOver K s) {σ : GalC} (h : Fixes σ K) :
    twist σ ⁻¹' s = s :=
  Set.ext fun _ => hs.twist_mem_iff h
theorem DefinedOver.image_twist (hs : DefinedOver K s) {σ : GalC} (h : Fixes σ K) :
    twist σ '' s = s := by
  calc
    _ = twist σ '' (twist σ ⁻¹' s) := by rw [hs.preimage_twist h]
    _ = _ := image_preimage_eq _ (twist_surjective σ)
theorem DefinedOver.compl (hs : DefinedOver K s) : DefinedOver K sᶜ :=
  fun _ h _ hx => mt (hs.twist_mem_iff h).mp hx
theorem DefinedOver.inter (hs : DefinedOver K s) (ht : DefinedOver K t) :
    DefinedOver K (s ∩ t) :=
  fun σ h _ hx => ⟨hs σ h hx.1, ht σ h hx.2⟩
theorem DefinedOver.union (hs : DefinedOver K s) (ht : DefinedOver K t) :
    DefinedOver K (s ∪ t) :=
  fun σ h _ hx => Or.imp (fun h' => hs σ h h') (fun h' => ht σ h h') hx
theorem definedOver_iInter {ι : Sort*} {u : ι → Set X} (hu : ∀ i, DefinedOver K (u i)) :
    DefinedOver K (⋂ i, u i) :=
  fun σ h _ hx => mem_iInter.mpr fun i => hu i σ h (mem_iInter.mp hx i)
theorem definedOver_iUnion {ι : Sort*} {u : ι → Set X} (hu : ∀ i, DefinedOver K (u i)) :
    DefinedOver K (⋃ i, u i) := by
  intro σ h x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, hu i σ h hi⟩
theorem DefinedOver.prod {u : Set Y} (hs : DefinedOver K s) (hu : DefinedOver K u) :
    DefinedOver K (s ×ˢ u) :=
  fun σ h _ hx => ⟨hs σ h hx.1, hu σ h hx.2⟩
theorem DefinedOver.image {f : X → Y} (hs : DefinedOver K s) (hf : EquivariantOver K f) :
    DefinedOver K (f '' s) := by
  intro σ h
  rintro _ ⟨x, hx, rfl⟩
  rw [hf σ h]
  exact ⟨_, hs σ h hx, rfl⟩
theorem DefinedOver.preimage {f : Y → X} (hs : DefinedOver K s) (hf : EquivariantOver K f) :
    DefinedOver K (f ⁻¹' s) := by
  intro σ h y hy
  change f (twist σ y) ∈ s
  rw [← hf σ h]
  exact hs σ h hy
theorem definedOver_singleton_iff {x : X} : DefinedOver K {x} ↔ IsRationalPoint K x := by
  constructor
  · intro h σ hσ
    exact h σ hσ (mem_singleton _)
  · intro h σ hσ
    rintro _ rfl
    exact h σ hσ
theorem DefinedOver.of_isRationalPoint (h : ∀ x ∈ s, IsRationalPoint K x) : DefinedOver K s := by
  intro σ hσ x hx
  rwa [h x hx σ hσ]
theorem DefinedOver.range {f : s → Y} (hs : DefinedOver K s) (hf : RationalOn K f) :
    DefinedOver K (Set.range f) := by
  intro σ h
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  exact ⟨_, (hf σ h x hx (hs σ h hx)).symm⟩
theorem DefinedOver.preimage_on {u : Set Y} {f : s → Y} (hu : DefinedOver K u)
    (hs : DefinedOver K s) (hf : RationalOn K f) :
    DefinedOver K (Subtype.val '' (f ⁻¹' u)) := by
  intro σ h
  rintro _ ⟨⟨x, hx⟩, hx', rfl⟩
  refine ⟨⟨_, hs σ h hx⟩, ?_, rfl⟩
  rw [mem_preimage, ← hf σ h x hx]
  exact hu σ h hx'
theorem IsRationalPoint.map {f : X → Y} {x : X} (hx : IsRationalPoint K x)
    (hf : EquivariantOver K f) : IsRationalPoint K (f x) := by
  intro σ h
  rw [hf σ h, hx σ h]
theorem RationalOn.isRationalPoint {f : s → Y} (hf : RationalOn K f)
    {x : s} (hx : IsRationalPoint K x.val) : IsRationalPoint K (f x) := by
  intro σ h
  have hm : twist σ x.val ∈ s := by rw [hx σ h]; exact x.prop
  exact (hf σ h x.val x.prop hm).trans (congrArg f (Subtype.ext (hx σ h)))
theorem isRationalPoint_algebraMap (x : K) :
    IsRationalPoint K (algebraMap K ℂ x) :=
  fun _ h => h x
@[simp] theorem isRationalPoint_one [Monoid X] [TwistMul X] :
    IsRationalPoint K (1 : X) :=
  fun σ _ => twist_one σ
@[simp] theorem isRationalPoint_zero [AddMonoid X] [TwistAdd X] :
    IsRationalPoint K (0 : X) :=
  fun σ _ => twist_zero σ
theorem IsRationalPoint.mul [Mul X] [TwistMul X]
    {x y : X} (hx : IsRationalPoint K x) (hy : IsRationalPoint K y) :
    IsRationalPoint K (x * y) := by
  intro σ h
  rw [twist_mul, hx σ h, hy σ h]
theorem IsRationalPoint.add [Add X] [TwistAdd X]
    {x y : X} (hx : IsRationalPoint K x) (hy : IsRationalPoint K y) :
    IsRationalPoint K (x + y) := by
  intro σ h
  rw [twist_add, hx σ h, hy σ h]
theorem IsRationalPoint.inv [Group X] [TwistMul X] {x : X}
    (hx : IsRationalPoint K x) : IsRationalPoint K x⁻¹ := by
  intro σ h
  rw [twist_inv, hx σ h]
theorem IsRationalPoint.neg [AddGroup X] [TwistAdd X] {x : X}
    (hx : IsRationalPoint K x) : IsRationalPoint K (-x) := by
  intro σ h
  rw [twist_neg, hx σ h]
theorem isRationalPoint_prod_iff {x : X × Y} :
    IsRationalPoint K x ↔ IsRationalPoint K x.1 ∧ IsRationalPoint K x.2 :=
  ⟨fun h => ⟨fun σ hσ => congrArg Prod.fst (h σ hσ), fun σ hσ => congrArg Prod.snd (h σ hσ)⟩,
    fun h σ hσ => Prod.ext (h.1 σ hσ) (h.2 σ hσ)⟩
theorem isRationalPoint_pi_iff {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)] {x : ∀ i, A i} :
    IsRationalPoint K x ↔ ∀ i, IsRationalPoint K (x i) :=
  ⟨fun h i σ hσ => congrFun (h σ hσ) i,
    fun h σ hσ => funext fun i => h i σ hσ⟩
theorem isRationalPoint_matrix_iff {m n : Type} {a : Matrix m n X} :
    IsRationalPoint K a ↔ ∀ i j, IsRationalPoint K (a i j) :=
  isRationalPoint_pi_iff.trans (forall_congr' fun _ => isRationalPoint_pi_iff)
theorem isRationalPoint_units_iff {x : ℂˣ} :
    IsRationalPoint K x ↔ IsRationalPoint K (x : ℂ) :=
  ⟨fun h σ hσ => congrArg Units.val (h σ hσ),
    fun h σ hσ => Units.ext (h σ hσ)⟩
theorem isRationalPoint_gl_iff {n : Type} [Fintype n] [DecidableEq n] {g : GL n ℂ} :
    IsRationalPoint K g ↔ IsRationalPoint K g.val :=
  ⟨fun h σ hσ => congrArg Units.val (h σ hσ),
    fun h σ hσ => Units.ext (h σ hσ)⟩
theorem equivariantOver_id : EquivariantOver K (id : X → X) :=
  fun _ _ _ => rfl
theorem equivariantOver_const {y : Y} (hy : IsRationalPoint K y) :
    EquivariantOver K (fun _ : X => y) :=
  fun σ h _ => hy σ h
theorem EquivariantOver.comp {f : X → Y} {g : Y → Z}
    (hg : EquivariantOver K g) (hf : EquivariantOver K f) :
    EquivariantOver K (g ∘ f) :=
  fun σ h x => (hg σ h (f x)).trans (congrArg g (hf σ h x))
theorem equivariantOver_prod_iff {f : X → Y × Z} :
    EquivariantOver K f ↔ EquivariantOver K (fun x => (f x).1) ∧
      EquivariantOver K (fun x => (f x).2) :=
  ⟨fun h => ⟨fun σ hσ x => congrArg Prod.fst (h σ hσ x),
    fun σ hσ x => congrArg Prod.snd (h σ hσ x)⟩,
    fun h σ hσ x => Prod.ext (h.1 σ hσ x) (h.2 σ hσ x)⟩
theorem equivariantOver_pi_iff {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    {f : X → (∀ i, A i)} :
    EquivariantOver K f ↔ ∀ i, EquivariantOver K (fun x => f x i) :=
  ⟨fun h i σ hσ x => congrFun (h σ hσ x) i,
    fun h σ hσ x => funext fun i => h i σ hσ x⟩
theorem EquivariantOver.mul [Mul Y] [TwistMul Y]
    {f g : X → Y} (hf : EquivariantOver K f) (hg : EquivariantOver K g) :
    EquivariantOver K (fun x => f x * g x) := by
  intro σ h x
  rw [twist_mul, hf σ h, hg σ h]
theorem EquivariantOver.add [Add Y] [TwistAdd Y]
    {f g : X → Y} (hf : EquivariantOver K f) (hg : EquivariantOver K g) :
    EquivariantOver K (fun x => f x + g x) := by
  intro σ h x
  rw [twist_add, hf σ h, hg σ h]
theorem EquivariantOver.inv [Group Y] [TwistMul Y]
    {f : X → Y} (hf : EquivariantOver K f) :
    EquivariantOver K (fun x => (f x)⁻¹) := by
  intro σ h x
  rw [twist_inv, hf σ h]
theorem EquivariantOver.neg [AddGroup Y] [TwistAdd Y]
    {f : X → Y} (hf : EquivariantOver K f) :
    EquivariantOver K (fun x => -(f x)) := by
  intro σ h x
  rw [twist_neg, hf σ h]
theorem EquivariantOver.restrict {f : X → Y} (hf : EquivariantOver K f) (s : Set X) :
    RationalOn K (s.domRestrict f) :=
  fun σ h x _ _ => hf σ h x
theorem rationalOn_val : RationalOn K (Subtype.val : s → X) :=
  equivariantOver_id.restrict s
theorem rationalOn_const {y : Y} (hy : IsRationalPoint K y) :
    RationalOn K (fun _ : s => y) :=
  (equivariantOver_const hy).restrict s
theorem rationalOn_iff {f : s → Y} :
    RationalOn K f ↔ ∀ σ : GalC, Fixes σ K → ∀ ⦃x x' : s⦄,
      twist σ x.val = x'.val → twist σ (f x) = f x' := by
  constructor
  · intro h σ hσ
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ (e : twist σ x = x')
    subst x'
    exact h σ hσ x hx hx'
  · intro h σ hσ x hx hx'
    exact h σ hσ rfl
theorem RationalOn.twist_eq {f : s → Y} (hf : RationalOn K f)
    {σ : GalC} (hσ : Fixes σ K) {x x' : s} (h : twist σ x.val = x'.val) :
    twist σ (f x) = f x' :=
  rationalOn_iff.mp hf σ hσ h
theorem RationalOn.comp {u : Set Y} {f : s → u} {g : u → Z}
    (hg : RationalOn K g) (hf : RationalOn K (fun x => (f x).val)) :
    RationalOn K (g ∘ f) :=
  rationalOn_iff.mpr fun _ hσ _ _ h => hg.twist_eq hσ (hf.twist_eq hσ h)
theorem RationalOn.subset {f : s → Y} (hf : RationalOn K f) (h : t ⊆ s) :
    RationalOn K (f ∘ Set.inclusion h) :=
  hf.comp rationalOn_val
theorem EquivariantOver.comp_rationalOn {f : s → Y} {g : Y → Z}
    (hg : EquivariantOver K g) (hf : RationalOn K f) :
    RationalOn K (g ∘ f) :=
  rationalOn_iff.mpr fun σ hσ x _ h =>
    (hg σ hσ (f x)).trans (congrArg g (hf.twist_eq hσ h))
theorem rationalOn_prod_iff {f : s → Y × Z} :
    RationalOn K f ↔ RationalOn K (fun x => (f x).1) ∧ RationalOn K (fun x => (f x).2) :=
  ⟨fun h => ⟨fun σ hσ x hx hx' => congrArg Prod.fst (h σ hσ x hx hx'),
    fun σ hσ x hx hx' => congrArg Prod.snd (h σ hσ x hx hx')⟩,
    fun h σ hσ x hx hx' => Prod.ext (h.1 σ hσ x hx hx') (h.2 σ hσ x hx hx')⟩
theorem rationalOn_pi_iff {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    {f : s → (∀ i, A i)} :
    RationalOn K f ↔ ∀ i, RationalOn K (fun x => f x i) :=
  ⟨fun h i σ hσ x hx hx' => congrFun (h σ hσ x hx hx') i,
    fun h σ hσ x hx hx' => funext fun i => h i σ hσ x hx hx'⟩
theorem rationalOn_matrix_iff {m n : Type} {f : s → Matrix m n Y} :
    RationalOn K f ↔ ∀ i j, RationalOn K (fun x => f x i j) :=
  rationalOn_pi_iff.trans (forall_congr' fun _ => rationalOn_pi_iff)
theorem rationalOn_gl_iff {n : Type} [Fintype n] [DecidableEq n] {f : s → GL n ℂ} :
    RationalOn K f ↔ RationalOn K (fun x => (f x).val) :=
  ⟨fun h σ hσ x hx hx' => congrArg Units.val (h σ hσ x hx hx'),
    fun h σ hσ x hx hx' => Units.ext (h σ hσ x hx hx')⟩
theorem RationalOn.mul [Mul Y] [TwistMul Y]
    {f g : s → Y} (hf : RationalOn K f) (hg : RationalOn K g) :
    RationalOn K (fun x => f x * g x) := by
  intro σ h x hx hx'
  rw [twist_mul, hf σ h x hx hx', hg σ h x hx hx']
theorem RationalOn.add [Add Y] [TwistAdd Y]
    {f g : s → Y} (hf : RationalOn K f) (hg : RationalOn K g) :
    RationalOn K (fun x => f x + g x) := by
  intro σ h x hx hx'
  rw [twist_add, hf σ h x hx hx', hg σ h x hx hx']
theorem RationalOn.inv [Group Y] [TwistMul Y]
    {f : s → Y} (hf : RationalOn K f) :
    RationalOn K (fun x => (f x)⁻¹) := by
  intro σ h x hx hx'
  rw [twist_inv, hf σ h x hx hx']
theorem RationalOn.neg [AddGroup Y] [TwistAdd Y]
    {f : s → Y} (hf : RationalOn K f) :
    RationalOn K (fun x => -(f x)) := by
  intro σ h x hx hx'
  rw [twist_neg, hf σ h x hx hx']
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Hodge.OpposedDefs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
public structure IsOpposed (W F G : ℤ → Submodule ℂ V) : Prop where
  monoW : Monotone W
  antiF : Antitone F
  antiG : Antitone G
  botW : ∃ n, W n = ⊥
  topW : ∃ n, W n = ⊤
  botF : ∃ p, F p = ⊥
  topF : ∃ p, F p = ⊤
  botG : ∃ q, G q = ⊥
  topG : ∃ q, G q = ⊤
  disjoint (n p q : ℤ) : p + q = n + 1 →
    (W (n-1) ⊔ (W n ⊓ F p)) ⊓ (W (n-1) ⊔ (W n ⊓ G q)) ≤ W (n-1)
  spanning (n p q : ℤ) : p + q = n + 1 →
    W n ≤ W (n-1) ⊔ (W n ⊓ F p) ⊔ (W n ⊓ G q)
variable (W F G : ℤ → Submodule ℂ V)
public def deligneTail (W G : ℤ → Submodule ℂ V) (n p : ℤ) : Submodule ℂ V :=
  ⨆ j ≤ n, W j ⊓ G (j - p + 1)
public def delignePiece (i : ℤ × ℤ) : Submodule ℂ V :=
  let n := i.1 + i.2
  (W n ⊓ F i.1) ⊓ ((W n ⊓ G i.2) ⊔ deligneTail W G n i.1)
public def deligneColumn (p : ℤ) : Submodule ℂ V :=
  ⨆ q : ℤ, delignePiece W F G (p,q)
lemma delignePiece_le_W (i : ℤ × ℤ) :
    delignePiece W F G i ≤ W (i.1 + i.2) :=
  le_trans inf_le_left inf_le_left
lemma delignePiece_le_F (i : ℤ × ℤ) :
    delignePiece W F G i ≤ F i.1 :=
  le_trans inf_le_left inf_le_right
lemma deligneColumn_le_F (p : ℤ) :
    deligneColumn W F G p ≤ F p :=
  iSup_le fun q => delignePiece_le_F W F G (p,q)
variable {W F G}
lemma IsOpposed.swap (h : IsOpposed W F G) : IsOpposed W G F where
  monoW := h.monoW
  antiF := h.antiG
  antiG := h.antiF
  botW := h.botW
  topW := h.topW
  botF := h.botG
  topF := h.topG
  botG := h.botF
  topG := h.topF
  disjoint n p q hpq := by
    rw [inf_comm]
    exact h.disjoint _ _ _ ((add_comm q p).trans hpq)
  spanning n p q hpq := by
    rw [sup_right_comm]
    exact h.spanning _ _ _ ((add_comm q p).trans hpq)
variable {V' : Type*} [AddCommGroup V'] [Module ℂ V']
variable {W' F' G' : ℤ → Submodule ℂ V'}
variable {σ : ℂ →+* ℂ} [RingHomSurjective σ]
variable (f : V →ₛₗ[σ] V')
lemma map_deligneTail_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hG : ∀ q, (G q).map f ≤ G' q) (n p : ℤ) :
    (deligneTail W G n p).map f ≤ deligneTail W' G' n p := by
  simp only [deligneTail, Submodule.map_iSup]
  exact iSup₂_mono fun _ _ =>
    (Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hG _))
lemma map_delignePiece_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hF : ∀ p, (F p).map f ≤ F' p)
    (hG : ∀ q, (G q).map f ≤ G' q) (i : ℤ × ℤ) :
    (delignePiece W F G i).map f ≤ delignePiece W' F' G' i := by
  simp only [delignePiece]
  refine (Submodule.map_inf_le f).trans (inf_le_inf
    ((Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hF _))) ?_)
  rw [Submodule.map_sup]
  exact sup_le_sup
    ((Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hG _)))
    (map_deligneTail_le f hW hG _ _)
lemma map_deligneColumn_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hF : ∀ p, (F p).map f ≤ F' p)
    (hG : ∀ q, (G q).map f ≤ G' q) (p : ℤ) :
    (deligneColumn W F G p).map f ≤ deligneColumn W' F' G' p := by
  simp only [deligneColumn, Submodule.map_iSup]
  exact iSup_mono fun _ => map_delignePiece_le f hW hF hG _
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Group.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {X : Type} [Group X] [Preaffine X]
public def zSubgroupClosure (s : Set X) : Subgroup X :=
  sInf {G : Subgroup X | s ⊆ G ∧ ZClosed (G : Set X)}
public def zSubgroupClosureOver (K : Type) [Field K] [Algebra K ℂ] [HasSigma X]
    (s : Set X) : Subgroup X :=
  sInf {G : Subgroup X | s ⊆ G ∧ ZClosed (G : Set X) ∧ DefinedOver K (G : Set X)}
public def zIdentityComponent (G : Subgroup X) : Subgroup X :=
  Subgroup.closure (@connectedComponentIn X (zariski X) G 1)
lemma subset_zSubgroupClosure (s : Set X) : s ⊆ zSubgroupClosure s :=
  fun _ hx => Subgroup.mem_sInf.mpr fun _ h => h.1 hx
lemma zSubgroupClosure_minimal {s : Set X} {G : Subgroup X}
    (h : s ⊆ G) (hG : ZClosed (G : Set X)) :
    zSubgroupClosure s ≤ G := by
  apply sInf_le
  exact ⟨h, hG⟩
lemma zClosed_zSubgroupClosure (s : Set X) : ZClosed (zSubgroupClosure s : Set X) := by
  rw [zSubgroupClosure, Subgroup.coe_sInf]
  let := zariski X
  exact isClosed_biInter fun _ h => h.2
lemma zSubgroupClosure_mono {s t : Set X} (h : s ⊆ t) : zSubgroupClosure s ≤ zSubgroupClosure t :=
  zSubgroupClosure_minimal (h.trans (subset_zSubgroupClosure t)) (zClosed_zSubgroupClosure t)
lemma ZClosed.zSubgroupClosure_eq {G : Subgroup X} (h : ZClosed (G : Set X)) :
    zSubgroupClosure (G : Set X) = G :=
  le_antisymm (zSubgroupClosure_minimal (Subset.refl _) h) (subset_zSubgroupClosure _)
section
variable (K : Type) [Field K] [Algebra K ℂ] [HasSigma X]
lemma subset_zSubgroupClosureOver (s : Set X) : s ⊆ zSubgroupClosureOver K s :=
  fun _ hx => Subgroup.mem_sInf.mpr fun _ h => h.1 hx
variable {K} in
lemma zSubgroupClosureOver_minimal {s : Set X} {G : Subgroup X}
    (h : s ⊆ G) (hG : ZClosed (G : Set X)) (hK : DefinedOver K (G : Set X)) :
    zSubgroupClosureOver K s ≤ G := by
  apply sInf_le
  exact ⟨h, hG, hK⟩
lemma zClosed_zSubgroupClosureOver (s : Set X) : ZClosed (zSubgroupClosureOver K s : Set X) := by
  rw [zSubgroupClosureOver, Subgroup.coe_sInf]
  let := zariski X
  exact isClosed_biInter fun _ h => h.2.1
lemma definedOver_zSubgroupClosureOver (s : Set X) :
    DefinedOver K (zSubgroupClosureOver K s : Set X) := by
  intro σ hσ x hx
  exact Subgroup.mem_sInf.mpr fun G h => h.2.2 σ hσ (Subgroup.mem_sInf.mp hx G h)
lemma zSubgroupClosureOver_mono {s t : Set X} (h : s ⊆ t) :
    zSubgroupClosureOver K s ≤ zSubgroupClosureOver K t :=
  zSubgroupClosureOver_minimal (h.trans (subset_zSubgroupClosureOver K t))
    (zClosed_zSubgroupClosureOver K t) (definedOver_zSubgroupClosureOver K t)
variable {K} in
lemma ZClosed.zSubgroupClosureOver_eq {G : Subgroup X} (h : ZClosed (G : Set X))
    (hK : DefinedOver K (G : Set X)) :
    zSubgroupClosureOver K (G : Set X) = G :=
  le_antisymm (zSubgroupClosureOver_minimal (Subset.refl _) h hK) (subset_zSubgroupClosureOver ..)
lemma zSubgroupClosure_le_zSubgroupClosureOver (s : Set X) :
    zSubgroupClosure s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosure_minimal (subset_zSubgroupClosureOver K s) (zClosed_zSubgroupClosureOver K s)
end
lemma zIdentityComponent_le (G : Subgroup X) : zIdentityComponent G ≤ G := by
  let := zariski X
  exact (Subgroup.closure_le G).mpr (connectedComponentIn_subset ..)
lemma zIdentityComponent_mono {G H : Subgroup X} (h : G ≤ H) :
    zIdentityComponent G ≤ zIdentityComponent H := by
  let := zariski X
  exact Subgroup.closure_mono (connectedComponentIn_mono _ h)
lemma ZConnected.subset_zIdentityComponent {s : Set X} (hs : ZConnected s) {G : Subgroup X}
    (h : s ⊆ G) (h1 : 1 ∈ s) : s ⊆ zIdentityComponent G := by
  let := zariski X
  exact (hs.2.subset_connectedComponentIn h1 h).trans Subgroup.subset_closure
lemma ZConnected.le_zIdentityComponent {G H : Subgroup X} (hG : ZConnected (G : Set X))
    (h : G ≤ H) : G ≤ zIdentityComponent H :=
  hG.subset_zIdentityComponent h G.one_mem
lemma ZConnected.zIdentityComponent_eq {G : Subgroup X} (hG : ZConnected (G : Set X)) :
    zIdentityComponent G = G :=
  le_antisymm (zIdentityComponent_le G) (hG.le_zIdentityComponent le_rfl)
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open Function (Injective Surjective)
section
variable {R n : Type*} [CommSemiring R] [Fintype n]
public def MatStable (A : Matrix n n R) (S : Submodule R (n → R)) : Prop :=
  ∀ ⦃v⦄, v ∈ S → A *ᵥ v ∈ S
lemma matStable_iff (A : Matrix n n R) (S : Submodule R (n → R)) :
    MatStable A S ↔ S ∈ Module.End.invtSubmodule A.mulVecLin := Iff.rfl
end
public structure RSys (K : IntermediateField ℚ ℂ) (I : Type*) (n : Type)
    [DecidableEq n] [Fintype n] where
  P : GL n ℂ
  T : I → GL n ℂ
theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.ext.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n}, Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} y) → Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} y) → Eq.{_w0 + 1} x y := by intros; rename_i _x _y _h1 _h2; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.ext_iff.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n}, Eq.{_w0 + 1} x y ↔ Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} y) ∧ Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} y) := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1⟩; exact _root_.OAI.NumberTheory.Transcendence.Groups.RSys.ext _h0 _h1⟩
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m)
public def dR (f : Matrix m n ℂ) : Matrix m n ℂ :=
  Y.P.val * f * (X.P⁻¹).val
public structure IsHom (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint ℚ f
  rat_dR : IsRationalPoint K (X.dR Y f)
  comm (i : I) : f * (X.T i).val = (Y.T i).val * f
public def dRSub (S : Submodule ℂ (n → ℂ)) : Submodule ℂ (n → ℂ) :=
  S.map X.P.val.mulVecLin
public structure IsSub (S : Submodule ℂ (n → ℂ)) : Prop where
  defined : DefinedOver ℚ (SetLike.coe S)
  defined_dR : DefinedOver K (SetLike.coe (X.dRSub S))
  stable (i : I) : MatStable (X.T i).val S
public def Subquotient : Prop :=
  ∃ (u : FI) (Z : RSys K I u) (i : Matrix m u ℂ) (p : Matrix n u ℂ),
    Z.IsHom Y i ∧ Injective i.mulVec ∧ Z.IsHom X p ∧ Surjective p.mulVec
variable (K I n) in
public def trivialSys : RSys K I n where
  P := 1
  T _ := 1
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys_T.{_w0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _w0) (n : Type) [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (x : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys.{_w0} K I n) x) 1 := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys_P.{_w0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _w0) (n : Type) [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n], Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys.{_w0} K I n)) 1 := by intros; rfl
variable (K I) in
public def unit : RSys K I Unit where
  P := 1
  T _ := 1
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.unit_T.{_w0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _w0) (x : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.unit.{_w0} K I) x) 1 := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.unit_P.{_w0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _w0), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.unit.{_w0} K I)) 1 := by intros; rfl
public def sum : RSys K I (n ⊕ m) where
  P := glSum (X.P, Y.P)
  T i := glSum (X.T i, Y.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.sum_T.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I m) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.sum.{_w0} X Y) i) (OAI.NumberTheory.Transcendence.Groups.glSum.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} X i) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} Y i))) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.sum_P.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I m), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.sum.{_w0} X Y)) (OAI.NumberTheory.Transcendence.Groups.glSum.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} X) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} Y))) := by intros; rfl
public def tens : RSys K I (n × m) where
  P := glTens (X.P, Y.P)
  T i := glTens (X.T i, Y.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.tens_P.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I m), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.tens.{_w0} X Y)) (OAI.NumberTheory.Transcendence.Groups.glTens.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} X) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} Y))) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.tens_T.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I m) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.tens.{_w0} X Y) i) (OAI.NumberTheory.Transcendence.Groups.glTens.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} X i) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} Y i))) := by intros; rfl
public def dual : RSys K I n where
  P := glDual X.P
  T i := glDual (X.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.dual_P.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.dual.{_w0} X)) (OAI.NumberTheory.Transcendence.Groups.glDual.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} X)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.dual_T.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.dual.{_w0} X) i) (OAI.NumberTheory.Transcendence.Groups.glDual.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} X i)) := by intros; rfl
public def eval (e : TensorExpr) : RSys K I (e.idx n) where
  P := e.eval X.P
  T i := e.eval (X.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.eval_T.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (e : OAI.NumberTheory.Transcendence.Groups.TensorExpr) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.eval.{_w0} X e) i) ((OAI.NumberTheory.Transcendence.Groups.TensorExpr.eval.{0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} X i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.eval_P.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (e : OAI.NumberTheory.Transcendence.Groups.TensorExpr), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.eval.{_w0} X e)) ((OAI.NumberTheory.Transcendence.Groups.TensorExpr.eval.{0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} X)) := by intros; rfl
lemma eval_x : X.eval .x = X := rfl
lemma eval_one : X.eval .one = unit K I := rfl
lemma eval_plus (e f : TensorExpr) :
    X.eval (e.plus f) = (X.eval e).sum (X.eval f) := rfl
lemma eval_tens (e f : TensorExpr) :
    X.eval (e.tens f) = (X.eval e).tens (X.eval f) := rfl
lemma eval_dual (e : TensorExpr) :
    X.eval e.dual = (X.eval e).dual := rfl
public def GeneratedBy : Prop :=
  ∃ e : TensorExpr, X.Subquotient (Y.eval e)
public def reindex (e : n ≃ m) : RSys K I m where
  P := glReindex e X.P
  T i := glReindex e (X.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.reindex_P.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (e : Equiv.{1, 1} n m), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.reindex.{_w0} X e)) ((OAI.NumberTheory.Transcendence.Groups.glReindex.{0, 0, 0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} X)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.reindex_T.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (e : Equiv.{1, 1} n m) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.reindex.{_w0} X e) i) ((OAI.NumberTheory.Transcendence.Groups.glReindex.{0, 0, 0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} X i)) := by intros; rfl
public def changeFrames (b d : GL n ℂ) : RSys K I n where
  P := d * X.P * b⁻¹
  T i := b * X.T i * b⁻¹
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames_T.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (b d : Matrix.GeneralLinearGroup.{0, 0} n ℂ) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames.{_w0} X b d) i) (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} b (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} X i)) (Inv.inv.{0} b)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames_P.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (b d : Matrix.GeneralLinearGroup.{0, 0} n ℂ), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames.{_w0} X b d)) (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} d (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} X)) (Inv.inv.{0} b)) := by intros; rfl
public def restrict (L : IntermediateField ℚ ℂ) {J : Type*} (r : J → I) : RSys L J n where
  P := X.P
  T j := X.T (r j)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.restrict_T.{_w0,_w1} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (L : IntermediateField.{0, 0} ℚ ℂ) {J : Type _w1} (r : J → I) (j : J), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w1} (OAI.NumberTheory.Transcendence.Groups.RSys.restrict.{_w0, _w1} X L r) j) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} X (r j)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.restrict_P.{_w0,_w1} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (L : IntermediateField.{0, 0} ℚ ℂ) {J : Type _w1} (r : J → I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w1} (OAI.NumberTheory.Transcendence.Groups.RSys.restrict.{_w0, _w1} X L r)) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} X) := by intros; rfl
variable (K I) in
public abbrev Pred :=
  ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a], RSys K I a → Prop
public structure Pred.TensorClosed (p : Pred K I) : Prop where
  unit : p (unit K I)
  sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p A → p B → p (A.sum B)
  tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p A → p B → p (A.tens B)
  dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ : p A → p A.dual
  subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p B → A.Subquotient B → p A
public inductive Pred.Generate (p : Pred K I) : Pred K I where
  | of ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ : p A → p.Generate A
  | unit : p.Generate (unit K I)
  | sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate A → p.Generate B → p.Generate (A.sum B)
  | tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate A → p.Generate B → p.Generate (A.tens B)
  | dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ :
    p.Generate A → p.Generate A.dual
  | subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate B → A.Subquotient B → p.Generate A
namespace Pred
variable {X Y}
lemma tensorClosed_generate (p : Pred K I) : p.Generate.TensorClosed where
  unit := .unit
  sum := .sum
  tens := .tens
  dual := .dual
  subquotient := .subquotient
variable {p q : Pred K I}
lemma le_generate (p : Pred K I) : p ≤ p.Generate :=
  fun _ _ _ _ h => Generate.of h
lemma generate_le (h : p ≤ q) (hq : q.TensorClosed) : p.Generate ≤ q := by
  intro a _ _ X hX
  induction hX with
  | of hX => exact h _ _ _ _ hX
  | unit => exact hq.unit
  | sum _ _ ih jh => exact hq.sum ih jh
  | tens _ _ ih jh => exact hq.tens ih jh
  | dual _ ih => exact hq.dual ih
  | subquotient _ hsub ih => exact hq.subquotient ih hsub
lemma TensorClosed.eval (hp : p.TensorClosed) (hX : p X) (e : TensorExpr) :
    p (X.eval e) := by
  induction e with
  | x => exact hX
  | one => exact hp.unit
  | plus _ _ ih jh => exact hp.sum ih jh
  | tens _ _ ih jh => exact hp.tens ih jh
  | dual _ ih => exact hp.dual ih
lemma TensorClosed.generatedBy (hp : p.TensorClosed) (hY : p Y) (h : X.GeneratedBy Y) :
    p X := by
  obtain ⟨e, he⟩ := h
  exact hp.subquotient (hp.eval hY e) he
end Pred
public def jump (σ : GalC) : GL n ℂ :=
  X.P⁻¹ * twist σ X.P
public abbrev Gen (K : IntermediateField ℚ ℂ) (I : Type*) :=
  I ⊕ {σ : GalC // Fixes σ K}
public def gen : Gen K I → GL n ℂ :=
  Sum.elim X.T (fun σ => X.jump σ.val)
@[simp]
lemma gen_inl (i : I) : X.gen (.inl i) = X.T i := rfl
@[simp]
lemma gen_inr (σ : {σ : GalC // Fixes σ K}) : X.gen (.inr σ) = X.jump σ.val := rfl
public def «group» : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range X.gen)
public def torsor : Set (GL n ℂ) :=
  {q | X.P⁻¹ * q ∈ X.group}
public def Generic : Prop :=
  zClosureOver K {X.P} = X.torsor
lemma gen_mem_group (i : Gen K I) : X.gen i ∈ X.group :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self i)
lemma T_mem_group (i : I) : X.T i ∈ X.group :=
  X.gen_mem_group (.inl i)
lemma jump_mem_group {σ : GalC} (hσ : Fixes σ K) : X.jump σ ∈ X.group :=
  X.gen_mem_group (.inr ⟨σ, hσ⟩)
lemma zClosed_group : ZClosed (SetLike.coe X.group) :=
  zClosed_zSubgroupClosureOver ..
lemma definedOver_group : DefinedOver ℚ (SetLike.coe X.group) :=
  definedOver_zSubgroupClosureOver ℚ _
lemma group_minimal {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (h : ∀ i, X.gen i ∈ G) :
    X.group ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ
lemma group_le {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (hT : ∀ i, X.T i ∈ G) (hj : ∀ σ, Fixes σ K → X.jump σ ∈ G) :
    X.group ≤ G :=
  X.group_minimal hG hQ (Sum.rec hT (fun σ => hj σ.val σ.property))
public def genElt (i : Gen K I) : X.group :=
  ⟨X.gen i, X.gen_mem_group i⟩
@[simp]
lemma genElt_val (i : Gen K I) : (X.genElt i).val = X.gen i := rfl
lemma mem_torsor {q : GL n ℂ} : q ∈ X.torsor ↔ X.P⁻¹ * q ∈ X.group := Iff.rfl
lemma P_mem_torsor : X.P ∈ X.torsor := by
  rw [mem_torsor, inv_mul_cancel]
  exact X.group.one_mem
lemma P_mul_mem_torsor (g : GL n ℂ) : X.P * g ∈ X.torsor ↔ g ∈ X.group := by
  rw [mem_torsor, inv_mul_cancel_left]
lemma torsor_eq_image : X.torsor = (X.P * ·) '' SetLike.coe X.group := by
  ext q
  exact ⟨fun h => ⟨_, (X.mem_torsor.mp h), mul_inv_cancel_left ..⟩, by
    rintro ⟨_, hg, rfl⟩
    exact (X.P_mul_mem_torsor _).mpr hg⟩
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Hodge.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
public abbrev HT := ℂˣ × ℂˣ
public def hodgeChar (i : ℤ × ℤ) : HT →* ℂ where
  toFun t := (t.1 : ℂ) ^ i.1 * (t.2 : ℂ) ^ i.2
  map_one' := by simp
  map_mul' t s := by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_zpow]
    exact mul_mul_mul_comm ..
lemma hodgeChar_apply (i : ℤ × ℤ) (t : HT) :
    hodgeChar i t = (t.1 : ℂ) ^ i.1 * (t.2 : ℂ) ^ i.2 := rfl
lemma hodgeChar_add (i j : ℤ × ℤ) (t : HT) :
    hodgeChar (i + j) t = hodgeChar i t * hodgeChar j t := by
  simp only [hodgeChar_apply, Prod.fst_add, Prod.snd_add, zpow_add₀ (Units.ne_zero _)]
  exact mul_mul_mul_comm ..
section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]
public def conjSub : Submodule ℂ V ≃o Submodule ℂ V :=
  (Submodule.orderIsoMapComap (starLinearEquiv ℂ)).symm
@[simp]
lemma mem_conjSub (S : Submodule ℂ V) (x : V) : x ∈ conjSub S ↔ star x ∈ S := Iff.rfl
@[simp]
lemma conjSub_conjSub (S : Submodule ℂ V) : conjSub (conjSub S) = S := by
  ext
  simp
lemma map_star_eq (S : Submodule ℂ V) :
    S.map (starLinearEquiv ℂ).toLinearMap = conjSub S := by
  change conjSub.symm S = _
  rw [OrderIso.symm_apply_eq, conjSub_conjSub]
end
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
public structure MHS (n : Type) [DecidableEq n] [Fintype n] where
  W : ℤ → Submodule ℂ (n → ℂ)
  F : ℤ → Submodule ℂ (n → ℂ)
  defined_W (w : ℤ) : DefinedOver ℚ (SetLike.coe (W w))
  opposed : IsOpposed W F (fun q => conjSub (F q))
theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.ext : ∀ {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.MHS n}, Eq.{1} x.W y.W → Eq.{1} x.F y.F → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.ext_iff : ∀ {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.MHS n}, Eq.{1} x y ↔ Eq.{1} x.W y.W ∧ Eq.{1} x.F y.F := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1⟩; exact _root_.OAI.NumberTheory.Transcendence.Groups.MHS.ext _h0 _h1⟩
public structure MHS.IsHom (M : MHS n) (N : MHS m) (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint ℚ f
  map_W (w : ℤ) : (M.W w).map f.mulVecLin ≤ N.W w
  map_F (p : ℤ) : (M.F p).map f.mulVecLin ≤ N.F p
public structure MHS.IsSub (M : MHS n) (S : Submodule ℂ (n → ℂ)) : Prop where
  defined : DefinedOver ℚ (SetLike.coe S)
  opposed : IsOpposed (fun w => (M.W w).comap S.subtype)
    (fun p => (M.F p).comap S.subtype) (fun q => (conjSub (M.F q)).comap S.subtype)
public def MHS.IsHodge (M : MHS n) (v : n → ℂ) : Prop :=
  IsRationalPoint ℚ v ∧ v ∈ M.W 0 ∧ v ∈ M.F 0
public def hodgeSpace (T : HT → GL n ℂ) (i : ℤ × ℤ) : Submodule ℂ (n → ℂ) :=
  ⨅ t, Module.End.eigenspace (T t).val.mulVecLin (hodgeChar i t)
lemma mem_hodgeSpace {T : HT → GL n ℂ} {i : ℤ × ℤ} {v : n → ℂ} :
    v ∈ hodgeSpace T i ↔ ∀ t, (T t).val *ᵥ v = hodgeChar i t • v :=
  (Submodule.mem_iInf _).trans (forall_congr' fun _ => Module.End.mem_eigenspace_iff)
public def hodgeAction (W F : ℤ → Submodule ℂ (n → ℂ)) : HT →* GL n ℂ :=
  Classical.epsilon fun T => ∀ i,
    delignePiece W F (fun q => conjSub (F q)) i ≤ hodgeSpace T i
namespace MHS
variable (M : MHS n)
public def piece : ℤ × ℤ → Submodule ℂ (n → ℂ) :=
  delignePiece M.W M.F (fun q => conjSub (M.F q))
public def action : HT →* GL n ℂ := hodgeAction M.W M.F
public def mu : ℂˣ →* GL n ℂ :=
  M.action.comp (MonoidHom.inl _ _)
lemma mu_apply (z : ℂˣ) : M.mu z = M.action (z,1) := rfl
public def mt : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range M.action)
lemma action_mem_mt (t : HT) : M.action t ∈ M.mt :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self t)
lemma zClosed_mt : ZClosed (SetLike.coe M.mt) :=
  zClosed_zSubgroupClosureOver ..
lemma definedOver_mt : DefinedOver ℚ (SetLike.coe M.mt) :=
  definedOver_zSubgroupClosureOver ℚ _
lemma mt_minimal {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G)) (h : ∀ t, M.action t ∈ G) :
    M.mt ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ
public def sys : RSys ⊤ HT n where
  P := 1
  T := M.action
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.sys_P : ∀ {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (M : OAI.NumberTheory.Transcendence.Groups.MHS n), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{0} M.sys) 1 := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.sys_T : ∀ {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (M : OAI.NumberTheory.Transcendence.Groups.MHS n) (a : OAI.NumberTheory.Transcendence.Groups.HT), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{0} M.sys a) (M.action a) := by intros; rfl
end MHS
public abbrev HSys (n : Type) [DecidableEq n] [Fintype n] :=
  RSys qbar HT n
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (h : HT → I)
public structure HasMHS (M : MHS n) : Prop where
  act (t : HT) : X.T (h t) = M.action t
  defined (p : ℤ) : DefinedOver K (SetLike.coe (X.dRSub (M.F p)))
public def IsMHS : Prop := ∃ M, X.HasMHS h M
variable {X h} in
lemma HasMHS.isMHS {M : MHS n} (hM : X.HasMHS h M) : X.IsMHS h := ⟨M, hM⟩
public def hodgePiece : ℤ × ℤ → Submodule ℂ (n → ℂ) :=
  hodgeSpace (fun t => X.T (h t))
public def W (w : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ i : ℤ × ℤ, ⨆ _ : i.1 + i.2 ≤ w, X.hodgePiece h i
public def F (p : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ i : ℤ × ℤ, ⨆ _ : p ≤ i.1, X.hodgePiece h i
public def FdR (p : ℤ) : Submodule ℂ (n → ℂ) :=
  X.dRSub (X.F h p)
public def mt : Subgroup (GL n ℂ) :=
  (X.restrict ⊤ h).group
variable {X h}
lemma mem_hodgePiece {i : ℤ × ℤ} {v : n → ℂ} :
    v ∈ X.hodgePiece h i ↔ ∀ t, (X.T (h t)).val *ᵥ v = hodgeChar i t • v :=
  mem_hodgeSpace
variable (X h)
lemma hodgePiece_le_W (i : ℤ × ℤ) :
    X.hodgePiece h i ≤ X.W h (i.1 + i.2) :=
  le_iSup₂_of_le i le_rfl le_rfl
lemma hodgePiece_le_F (i : ℤ × ℤ) :
    X.hodgePiece h i ≤ X.F h i.1 :=
  le_iSup₂_of_le i le_rfl le_rfl
lemma mono_W : Monotone (X.W h) :=
  fun _ _ hle => iSup₂_le fun i hi => le_iSup₂_of_le i (le_trans hi hle) le_rfl
lemma anti_F : Antitone (X.F h) :=
  fun _ _ hle => iSup₂_le fun i hi => le_iSup₂_of_le i (hle.trans hi) le_rfl
lemma anti_FdR : Antitone (X.FdR h) :=
  fun _ _ hle => Submodule.map_mono (X.anti_F h hle)
lemma T_mem_mt (t : HT) : X.T (h t) ∈ X.mt h :=
  (X.restrict ⊤ h).T_mem_group t
lemma zClosed_mt : ZClosed (SetLike.coe (X.mt h)) :=
  (X.restrict ⊤ h).zClosed_group
lemma definedOver_mt : DefinedOver ℚ (SetLike.coe (X.mt h)) :=
  (X.restrict ⊤ h).definedOver_group
lemma mt_minimal {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G)) (ha : ∀ t, X.T (h t) ∈ G) :
    X.mt h ≤ G := by
  refine (X.restrict ⊤ h).group_le hG hQ ha (fun σ hσ => ?_)
  have : σ = .refl _ := RingEquiv.ext fun z => hσ ⟨z, trivial⟩
  rw [jump, this, twist_refl, inv_mul_cancel]
  exact G.one_mem
lemma mt_le_group : X.mt h ≤ X.group :=
  X.mt_minimal h X.zClosed_group X.definedOver_group (fun _ => X.T_mem_group _)
variable {X h}
lemma HasMHS.mt_eq {M : MHS n} (hM : X.HasMHS h M) :
    X.mt h = M.mt := by
  apply le_antisymm
  · apply X.mt_minimal h M.zClosed_mt M.definedOver_mt
    intro t
    rw [hM.act]
    exact M.action_mem_mt t
  · apply M.mt_minimal (X.zClosed_mt h) (X.definedOver_mt h)
    intro t
    rw [← hM.act]
    exact X.T_mem_mt h t
variable {Y : RSys K I m} {f : Matrix m n ℂ}
lemma IsHom.map_hodgePiece_le (hf : X.IsHom Y f) (h : HT → I) (i : ℤ × ℤ) :
    (X.hodgePiece h i).map f.mulVecLin ≤ Y.hodgePiece h i := by
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  refine mem_hodgePiece.mpr fun t => ?_
  change _ *ᵥ (f *ᵥ v) = _ • (f *ᵥ v)
  rw [mulVec_mulVec, ← hf.comm, ← mulVec_mulVec, mem_hodgePiece.mp hv, mulVec_smul]
lemma IsHom.map_W_le (hf : X.IsHom Y f) (h : HT → I) (w : ℤ) :
    (X.W h w).map f.mulVecLin ≤ Y.W h w := by
  simp only [W, Submodule.map_iSup]
  exact iSup₂_mono fun i _ => hf.map_hodgePiece_le h i
lemma IsHom.map_F_le (hf : X.IsHom Y f) (h : HT → I) (p : ℤ) :
    (X.F h p).map f.mulVecLin ≤ Y.F h p := by
  simp only [F, Submodule.map_iSup]
  exact iSup₂_mono fun i _ => hf.map_hodgePiece_le h i
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
section matrix
variable {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]
public def gl1 : GL Unit R ≃* Rˣ :=
  Units.mapEquiv Matrix.uniqueRingEquiv.toMulEquiv
lemma gl1_val (g : GL Unit R) : (gl1 g).val = g.val () () := rfl
lemma gl1_symm_val (a : Rˣ) : (gl1.symm a).val () () = a.val := rfl
lemma gl1_eq_det (g : GL Unit R) : gl1 g = g.det :=
  Units.ext (Matrix.det_unique g.val).symm
@[simp] lemma gl1_smul (a : Rˣ) (g : GL Unit R) :
    gl1 (a • g) = a * gl1 g := Units.ext rfl
@[simp] lemma gl1_scalar (a : Rˣ) : gl1 (GeneralLinearGroup.scalar Unit a) = a :=
  Units.ext (Matrix.diagonal_apply_eq (fun _ => a.val) ())
lemma gl1_symm_eq_scalar (a : Rˣ) : gl1.symm a = GeneralLinearGroup.scalar Unit a :=
  gl1.injective (by simp)
lemma gl1_smul_eq (g h : GL Unit R) : gl1 g • h = g * h :=
  gl1.injective (by simp)
lemma gl_unit_comm (g h : GL Unit R) : g * h = h * g :=
  gl1.injective (by simp [mul_comm])
lemma gl_smul_val (a : Rˣ) (g : GL n R) : (a • g).val = a.val • g.val := rfl
lemma gl_smul_inv_val (a : Rˣ) (g : GL n R) :
    ((a • g)⁻¹).val = (a⁻¹).val • (g⁻¹).val := rfl
lemma gl_smul_inv (a : Rˣ) (g : GL n R) : (a • g)⁻¹ = a⁻¹ • g⁻¹ := Units.ext rfl
lemma gl_smul_mul (a : Rˣ) (g h : GL n R) : a • g * h = a • (g * h) :=
  Units.ext (smul_mul_assoc a g.val h.val)
lemma gl_mul_smul (a : Rˣ) (g h : GL n R) : g * a • h = a • (g * h) :=
  Units.ext (_root_.mul_smul_comm a g.val h.val)
lemma gl_smul_mul_smul (a : Rˣ) (g : GL n R) (b : Rˣ) (h : GL n R) :
    a • g * b • h = (a * b) • (g * h) := by
  rw [gl_smul_mul, gl_mul_smul, mul_smul]
lemma gl_smul_eq_scalar (a : Rˣ) (g : GL n R) :
    a • g = GeneralLinearGroup.scalar n a * g :=
  Units.ext (Algebra.smul_def a.val g.val)
lemma gl_smul_zpow (a : Rˣ) (g : GL n R) (z : ℤ) :
    (a • g) ^ z = (a ^ z) • (g ^ z) := by
  rw [gl_smul_eq_scalar, gl_smul_eq_scalar, map_zpow,
    Commute.mul_zpow (GeneralLinearGroup.scalar_commute ..)]
lemma gl1_smul_eq_reindex (t : GL Unit R) (g : GL n R) :
    gl1 t • g = glReindex (Equiv.prodPUnit n) (glTens (g, t)) := by
  ext i j
  exact _root_.mul_comm (t.val () ()) (g.val i j)
lemma glDual_unit (g : GL Unit R) : glDual g = g⁻¹ := Units.ext rfl
lemma glDual_smul (a : Rˣ) (g : GL n R) : glDual (a • g) = a⁻¹ • glDual g := Units.ext rfl
variable {m : Type*} [DecidableEq m] [Fintype m]
lemma glSum_smul (a : Rˣ) (g : GL n R) (h : GL m R) :
    glSum (a • g, a • h) = a • glSum (g, h) := by
  rw [Units.ext_iff, glSum_val, gl_smul_val _ (glSum _), glSum_val, fromBlocks_smul,
    smul_zero, smul_zero]
  rfl
lemma glTens_smul_left (a : Rˣ) (g : GL n R) (h : GL m R) :
    glTens (a • g, h) = a • glTens (g, h) :=
  Units.ext (smul_kronecker a g.val h.val)
lemma glTens_smul_right (a : Rˣ) (g : GL n R) (h : GL m R) :
    glTens (g, a • h) = a • glTens (g, h) :=
  Units.ext (kronecker_smul a g.val h.val)
lemma glReindex_smul (e : n ≃ m) (a : Rˣ) (g : GL n R) :
    glReindex e (a • g) = a • glReindex e g := rfl
variable {S : Type*} [CommRing S]
lemma gl1_map (σ : R →+* S) (t : GL Unit R) :
    gl1 (GeneralLinearGroup.map σ t) = Units.map σ.toMonoidHom (gl1 t) := rfl
lemma gl_map_smul (σ : R →+* S) (a : Rˣ) (g : GL n R) :
    GeneralLinearGroup.map σ (a • g) = Units.map σ.toMonoidHom a • GeneralLinearGroup.map σ g := by
  rw [gl_smul_eq_scalar, map_mul, GeneralLinearGroup.map_scalar, ← gl_smul_eq_scalar]
  rfl
end matrix
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m) (t t' : RSys K I Unit)
public def lineTwist : RSys K I n where
  P := gl1 t.P • X.P
  T i := gl1 (t.T i) • X.T i
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist_P.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I Unit), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist.{_w0} X t)) (HSMul.hSMul.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.gl1.{0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} t)) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} X)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist_T.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I n) (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I Unit) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist.{_w0} X t) i) (HSMul.hSMul.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.gl1.{0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} t i)) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} X i)) := by intros; rfl
public def linePow (a : ℤ) : RSys K I Unit where
  P := t.P ^ a
  T i := t.T i ^ a
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_P.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I Unit) (a : ℤ), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.linePow.{_w0} t a)) (HPow.hPow.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_w0} t) a) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_T.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_w0} K I Unit) (a : ℤ) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} (OAI.NumberTheory.Transcendence.Groups.RSys.linePow.{_w0} t a) i) (HPow.hPow.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_w0} t i) a) := by intros; rfl
public def tateTwist (a : ℤ) : RSys K I n := X.lineTwist (t.linePow a)
@[simp] lemma tateTwist_P (a : ℤ) : (X.tateTwist t a).P = (gl1 t.P ^ a) • X.P := by
  rw [tateTwist, lineTwist_P, linePow_P, map_zpow]
@[simp] lemma tateTwist_T (a : ℤ) (i : I) :
    (X.tateTwist t a).T i = (gl1 (t.T i) ^ a) • X.T i := by
  rw [tateTwist, lineTwist_T, linePow_T, map_zpow]
lemma lineTwist_eq_tens :
    X.lineTwist t = (X.tens t).reindex (Equiv.prodPUnit n) :=
  RSys.ext (gl1_smul_eq_reindex ..) (funext fun _ => gl1_smul_eq_reindex ..)
lemma lineTwist_comm : t.lineTwist t' = t'.lineTwist t := by
  simp only [RSys.ext_iff, funext_iff, lineTwist_P, lineTwist_T, gl1_smul_eq, gl_unit_comm,
    implies_true, and_self]
@[simp] lemma lineTwist_unit : X.lineTwist (unit K I) = X := by
  simp [RSys.ext_iff, funext_iff]
@[simp] lemma unit_lineTwist : (unit K I).lineTwist t = t := by
  rw [lineTwist_comm, lineTwist_unit]
lemma lineTwist_assoc :
    (X.lineTwist t).lineTwist t' = X.lineTwist (t.lineTwist t') := by
  simp [RSys.ext_iff, funext_iff, mul_smul]
@[simp] lemma lineTwist_dual_self : t.lineTwist t.dual = unit K I := by
  simp [RSys.ext_iff, funext_iff, gl1_smul_eq, glDual_unit, -map_inv]
@[simp] lemma lineTwist_lineTwist_dual : (X.lineTwist t).lineTwist t.dual = X := by
  rw [lineTwist_assoc, lineTwist_dual_self, lineTwist_unit]
@[simp] lemma linePow_zero : t.linePow 0 = unit K I := by simp [RSys.ext_iff, funext_iff]
@[simp] lemma linePow_one : t.linePow 1 = t := by simp [RSys.ext_iff, funext_iff]
lemma linePow_neg (a : ℤ) : t.linePow (-a) = (t.linePow a).dual := by
  simp [RSys.ext_iff, funext_iff, glDual_unit]
@[simp] lemma linePow_neg_one : t.linePow (-1) = t.dual := by rw [linePow_neg, linePow_one]
lemma linePow_add (a b : ℤ) : t.linePow (a + b) = (t.linePow a).lineTwist (t.linePow b) := by
  rw [lineTwist_comm]
  simp [RSys.ext_iff, funext_iff, _root_.zpow_add, gl1_smul_eq, -map_zpow]
lemma linePow_mul (a b : ℤ) : t.linePow (a * b) = (t.linePow a).linePow b := by
  simp [RSys.ext_iff, funext_iff, _root_.zpow_mul]
lemma tateTwist_add (a b : ℤ) :
    X.tateTwist t (a + b) = (X.tateTwist t a).tateTwist t b := by
  rw [tateTwist, linePow_add, ← lineTwist_assoc, tateTwist, tateTwist]
@[simp] lemma tateTwist_zero : X.tateTwist t 0 = X := by
  rw [tateTwist, linePow_zero, lineTwist_unit]
lemma tateTwist_one : X.tateTwist t 1 = X.lineTwist t := by rw [tateTwist, linePow_one]
@[simp] lemma unit_tateTwist (a : ℤ) : (unit K I).tateTwist t a = t.linePow a :=
  unit_lineTwist ..
lemma tateTwist_dual (a : ℤ) : X.tateTwist t.dual a = X.tateTwist t (-a) := by
  rw [tateTwist, tateTwist, ← linePow_neg_one, ← linePow_mul, neg_one_mul]
@[simp] lemma tateTwist_tateTwist_neg (a : ℤ) :
    (X.tateTwist t a).tateTwist t (-a) = X := by
  rw [← tateTwist_add, add_neg_cancel, tateTwist_zero]
@[simp] lemma tateTwist_neg_tateTwist (a : ℤ) :
    (X.tateTwist t (-a)).tateTwist t a = X := by
  rw [← tateTwist_add, neg_add_cancel, tateTwist_zero]
lemma dual_lineTwist : (X.lineTwist t).dual = X.dual.lineTwist t.dual := by
  simp [RSys.ext_iff, funext_iff, glDual_smul, glDual_unit]
lemma dual_tateTwist (a : ℤ) :
    (X.tateTwist t a).dual = X.dual.tateTwist t (-a) := by
  rw [tateTwist, dual_lineTwist, tateTwist, linePow_neg]
lemma sum_lineTwist : (X.lineTwist t).sum (Y.lineTwist t) = (X.sum Y).lineTwist t :=
  RSys.ext (glSum_smul ..) (funext fun _ => glSum_smul ..)
lemma tens_lineTwist_left : (X.lineTwist t).tens Y = (X.tens Y).lineTwist t :=
  RSys.ext (glTens_smul_left ..) (funext fun _ => glTens_smul_left ..)
lemma tens_lineTwist_right : X.tens (Y.lineTwist t) = (X.tens Y).lineTwist t :=
  RSys.ext (glTens_smul_right ..) (funext fun _ => glTens_smul_right ..)
lemma tens_lineTwist :
    (X.lineTwist t).tens (Y.lineTwist t') = (X.tens Y).lineTwist (t.lineTwist t') := by
  rw [tens_lineTwist_right, tens_lineTwist_left, lineTwist_assoc]
lemma sum_tateTwist (a : ℤ) :
    (X.tateTwist t a).sum (Y.tateTwist t a) = (X.sum Y).tateTwist t a :=
  sum_lineTwist ..
lemma tens_tateTwist_left (a : ℤ) :
    (X.tateTwist t a).tens Y = (X.tens Y).tateTwist t a :=
  tens_lineTwist_left ..
lemma tens_tateTwist_right (a : ℤ) :
    X.tens (Y.tateTwist t a) = (X.tens Y).tateTwist t a :=
  tens_lineTwist_right ..
lemma tens_tateTwist (a b : ℤ) :
    (X.tateTwist t a).tens (Y.tateTwist t b) = (X.tens Y).tateTwist t (a + b) := by
  rw [tens_tateTwist_right, tens_tateTwist_left, tateTwist_add]
@[simp] lemma lineTwist_dR (f : Matrix m n ℂ) :
    (X.lineTwist t).dR (Y.lineTwist t) f = X.dR Y f := by
  rw [dR, dR, lineTwist_P, lineTwist_P, Units.val_smul, gl_smul_inv, Units.val_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul]
@[simp] lemma tateTwist_dR (a : ℤ) (f : Matrix m n ℂ) :
    (X.tateTwist t a).dR (Y.tateTwist t a) f = X.dR Y f :=
  lineTwist_dR ..
section
variable {X Y}
lemma IsHom.lineTwist {f : Matrix m n ℂ} (h : X.IsHom Y f) :
    (X.lineTwist t).IsHom (Y.lineTwist t) f where
  rat := h.rat
  rat_dR := by rw [lineTwist_dR]; exact h.rat_dR
  comm i := by
    rw [lineTwist_T, lineTwist_T, gl_smul_val, gl_smul_val, Matrix.mul_smul, Matrix.smul_mul,
      h.comm]
lemma IsHom.tateTwist {f : Matrix m n ℂ} (h : X.IsHom Y f) (a : ℤ) :
    (X.tateTwist t a).IsHom (Y.tateTwist t a) f :=
  h.lineTwist _
lemma Subquotient.lineTwist (h : X.Subquotient Y) :
    (X.lineTwist t).Subquotient (Y.lineTwist t) := by
  obtain ⟨u, Z, i, p, him, hii, hpm, hps⟩ := h
  exact ⟨u, Z.lineTwist t, i, p, him.lineTwist t, hii, hpm.lineTwist t, hps⟩
lemma Subquotient.tateTwist (h : X.Subquotient Y) (a : ℤ) :
    (X.tateTwist t a).Subquotient (Y.tateTwist t a) :=
  h.lineTwist _
end
lemma lineTwist_isHom (f : Matrix m n ℂ) :
    (X.lineTwist t).IsHom (Y.lineTwist t) f ↔ X.IsHom Y f :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩
lemma tateTwist_isHom (a : ℤ) (f : Matrix m n ℂ) :
    (X.tateTwist t a).IsHom (Y.tateTwist t a) f ↔ X.IsHom Y f :=
  lineTwist_isHom ..
lemma lineTwist_subquotient :
    (X.lineTwist t).Subquotient (Y.lineTwist t) ↔ X.Subquotient Y :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩
lemma tateTwist_subquotient (a : ℤ) :
    (X.tateTwist t a).Subquotient (Y.tateTwist t a) ↔ X.Subquotient Y :=
  lineTwist_subquotient ..
@[simp] lemma lineTwist_dRSub (U : Submodule ℂ (n → ℂ)) :
    (X.lineTwist t).dRSub U = X.dRSub U := by
  rw [dRSub, dRSub, lineTwist_P, gl_smul_val]
  change Submodule.map (Matrix.toLin' _) U = _
  rw [map_smul]
  exact Submodule.map_smul _ _ _ (Units.ne_zero _)
@[simp] lemma tateTwist_dRSub (a : ℤ) (U : Submodule ℂ (n → ℂ)) :
    (X.tateTwist t a).dRSub U = X.dRSub U :=
  lineTwist_dRSub ..
variable {X} in
lemma IsSub.lineTwist {U : Submodule ℂ (n → ℂ)} (h : X.IsSub U) :
    (X.lineTwist t).IsSub U where
  defined := h.defined
  defined_dR := by rw [lineTwist_dRSub]; exact h.defined_dR
  stable i _ hv := by
    rw [lineTwist_T, gl_smul_val, smul_mulVec]
    exact U.smul_mem _ (h.stable i hv)
variable {X} in
lemma IsSub.tateTwist {U : Submodule ℂ (n → ℂ)} (h : X.IsSub U) (a : ℤ) :
    (X.tateTwist t a).IsSub U :=
  h.lineTwist _
lemma lineTwist_isSub (U : Submodule ℂ (n → ℂ)) :
    (X.lineTwist t).IsSub U ↔ X.IsSub U :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩
lemma tateTwist_isSub (a : ℤ) (U : Submodule ℂ (n → ℂ)) :
    (X.tateTwist t a).IsSub U ↔ X.IsSub U :=
  lineTwist_isSub ..
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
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

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Hodge.Tate ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
public def hTate : HSys Unit where
  P := gl1.symm tatePeriodUnit
  T t := gl1.symm (t.1 * t.2)⁻¹
@[simp]
lemma gl1_hTate_P : gl1 hTate.P = tatePeriodUnit := gl1.apply_symm_apply _
lemma hTate_P_apply : hTate.P () () = tatePeriod := rfl
@[simp]
lemma gl1_hTate_T (t : HT) : gl1 (hTate.T t) = (t.1 * t.2)⁻¹ := gl1.apply_symm_apply _
lemma hTate_tateAction : hTate.TateAction id := gl1_hTate_T
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys ===
section
section
noncomputable section
open Matrix
namespace OAI.NumberTheory.Transcendence.MixedTate
open Groups
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
public def TMatrix.toSys (p : TMatrix n) : HSys n where
  P := p.P
  T t := p.P⁻¹ * gradeUnit p.deg ((t.1 * t.2)⁻¹) * p.P
public def kummer (z : ℂ) : HSys (Fin 2) := (TMatrix.step 0 z).toSys
lemma kummer_P (z : ℂ) :
    (kummer z).P.val = !![tatePeriod, z; 0, 1] := by
  change (TMatrix.step _ _).P.val = _
  rw [TMatrix.step_P, zero_add, pow_one]
namespace TMatrix
variable (p : TMatrix n) (q : TMatrix m)
@[simp]
lemma toSys_P : p.toSys.P = p.P := rfl
lemma toSys_T (t : HT) :
    p.toSys.T t = p.P⁻¹ * gradeUnit p.deg ((t.1 * t.2)⁻¹) * p.P := rfl
lemma twist_toSys (k : ℤ) :
    (p.twist k).toSys = p.toSys.tateTwist hTate k := by
  have hp : (p.twist k).P = (tatePeriodUnit ^ k) • p.P := Units.ext (by
    rw [gl_smul_val, twist_val, Units.val_zpow_eq_zpow_val]; rfl)
  have hg (x : ℂˣ) :
      gradeUnit (p.twist k).deg x = (x ^ k) • gradeUnit p.deg x := Units.ext (by
    rw [gradeUnit_val, gl_smul_val, gradeUnit_val, ← diagonal_smul]
    congr 1
    ext i
    simp [zpow_add₀ (Units.ne_zero _), mul_comm])
  apply RSys.ext
  · rw [toSys_P, hp, RSys.tateTwist_P, gl1_hTate_P, toSys_P]
  · ext1 t
    rw [toSys_T, hp, hg, RSys.tateTwist_T, gl1_hTate_T, toSys_T,
      gl_smul_inv, gl_mul_smul, gl_smul_mul, gl_smul_mul,
      smul_inv_smul, gl_mul_smul, gl_smul_mul]
public def tate (k : ℤ) : TMatrix Unit where
  deg _ := k
  P := hTate.P ^ k
  triangular := by
    rintro ⟨⟩ ⟨⟩ _
    rw [if_pos rfl, ← gl1_val, map_zpow, gl1_hTate_P]
    simp
@[simp]
lemma tate_deg (k : ℤ) (i : Unit) : (tate k).deg i = k := rfl
lemma tate_P (k : ℤ) : (tate k).P = hTate.P ^ k := rfl
@[simp]
lemma tate_P_apply (k : ℤ) : (tate k).P () () = tatePeriod ^ k :=
  ((tate k).triangular _ _ le_rfl).trans (if_pos rfl)
lemma tate_toSys (k : ℤ) : (tate k).toSys = hTate.linePow k := by
  refine RSys.ext rfl ?_
  ext1 t
  rw [toSys_T, gl_unit_comm _ (gradeUnit _ _), mul_assoc, inv_mul_cancel, mul_one]
  apply gl1.injective
  rw [RSys.linePow_T, map_zpow, gl1_hTate_T]
  exact Units.ext (by rw [gl1_val, gradeUnit_val, diagonal_apply_eq, tate_deg])
@[simp]
lemma tate_one_toSys : (tate 1).toSys = hTate := by rw [tate_toSys, RSys.linePow_one]
@[simp]
lemma tate_zero_toSys : (tate 0).toSys = RSys.unit qbar HT := by
  rw [tate_toSys, RSys.linePow_zero]
public def sum : TMatrix (n ⊕ m) where
  deg := Sum.elim p.deg q.deg
  P := glSum (p.P, q.P)
  triangular := by
    rintro (i|i) (j|j) hij
    · simpa [glSum_val] using p.triangular i j hij
    · simp [glSum_val]
    · simp [glSum_val]
    · simpa [glSum_val] using q.triangular i j hij
lemma sum_deg : (p.sum q).deg = Sum.elim p.deg q.deg := rfl
lemma sum_P : (p.sum q).P = glSum (p.P, q.P) := rfl
lemma grade_sum (x : ℂˣ) :
    gradeUnit (p.sum q).deg x = glSum (gradeUnit p.deg x, gradeUnit q.deg x) := by
  apply Units.ext
  rw [gradeUnit_val, glSum_val, gradeUnit_val, gradeUnit_val]
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [diagonal_apply, sum_deg]
lemma sum_toSys : (p.sum q).toSys = p.toSys.sum q.toSys := by
  refine RSys.ext rfl ?_
  ext1 t
  rw [toSys_T, sum_P, grade_sum, ← map_inv, ← map_mul, ← map_mul]
  rfl
public abbrev dR (f : Matrix m n ℂ) : Matrix m n ℂ :=
  p.toSys.dR q.toSys f
lemma dR_eq (f : Matrix m n ℂ) :
    p.dR q f = q.P.val * f * (p.P⁻¹).val := rfl
lemma dR_eq_iff (f d : Matrix m n ℂ) :
    p.dR q f = d ↔ q.P.val * f = d * p.P.val := by
  rw [dR_eq]
  constructor
  · rintro rfl
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
lemma of_dR (f : Matrix m n ℂ) :
    (q.P⁻¹).val * p.dR q f * p.P.val = f := by
  rw [Matrix.mul_assoc, ← (p.dR_eq_iff q f _).mp rfl, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]
lemma dR_injective : Function.Injective (p.dR q) := by
  intro f g h
  rw [← of_dR p q f, h, of_dR]
lemma dR_mul_T (f : Matrix m n ℂ) (t : HT) :
    p.dR q (f * (p.toSys.T t).val) = p.dR q f * (gradeUnit p.deg ((t.1 * t.2)⁻¹)).val := by
  rw [toSys_T, dR_eq, dR_eq, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
lemma dR_T_mul (f : Matrix m n ℂ) (t : HT) :
    p.dR q ((q.toSys.T t).val * f) = (gradeUnit q.deg ((t.1 * t.2)⁻¹)).val * p.dR q f := by
  rw [toSys_T, dR_eq, dR_eq, Units.val_mul, Units.val_mul]
  simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
open scoped ComplexOrder in
lemma comm_iff (f : Matrix m n ℂ) :
    (∀ t, f * (p.toSys.T t).val = (q.toSys.T t).val * f) ↔
      ShiftHomog q.deg p.deg 0 (p.dR q f) := by
  have hiff (t : HT) : f * (p.toSys.T t).val = (q.toSys.T t).val * f ↔
      p.dR q f * (gradeUnit p.deg (t.1 * t.2)⁻¹).val =
        (gradeUnit q.deg (t.1 * t.2)⁻¹).val * p.dR q f := by
    rw [← (dR_injective p q).eq_iff, dR_mul_T, dR_T_mul]
  simp_rw [hiff, gradeUnit_val]
  constructor
  · intro h i j hij
    let u : ℂˣ := Units.mk0 2 (by norm_num)
    have e := congr($(h (u⁻¹, 1)) i j)
    simp only [mul_diagonal, diagonal_mul, mul_one, inv_inv, Units.val_zpow_eq_zpow_val] at e
    rw [mul_comm _ (p.dR q f i j)] at e
    by_contra hn
    have hmono := zpow_right_strictMono₀ (show (1 : ℂ) < u from one_lt_two)
    exact hij (sub_eq_zero.mpr (hmono.injective (mul_left_cancel₀ hn e)).symm)
  · intro h t
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : q.deg i - p.deg j = 0
    · rw [sub_eq_zero.mp hij, mul_comm]
    · rw [h hij, zero_mul, mul_zero]
variable {p q} {f : Matrix m n ℂ} {k : ℤ}
lemma dR_shiftGE_iff :
    ShiftGE q.deg p.deg k (p.dR q f) ↔ ShiftGE q.deg p.deg k f := by
  constructor
  · intro h
    rw [← of_dR p q f]
    exact (q.triangular_inv.ge.zero_mul h).mul_zero p.triangular.ge
  · intro h
    exact (q.triangular.ge.zero_mul h).mul_zero p.triangular_inv.ge
lemma dR_part (h : ShiftGE q.deg p.deg k f) :
    shiftPart q.deg p.deg k (p.dR q f) =
      (tatePeriod ^ k) • shiftPart q.deg p.deg k f := by
  have he := (q.triangular.ge.zero_mul h).part_mul p.triangular_inv.ge
  have he' := q.triangular.ge.part_mul h
  rw [zero_add] at he'
  rw [add_zero, he', q.triangular.part, p.triangular_inv.part] at he
  rw [dR_eq, he]
  ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    mul_right_comm, shiftPart_apply]
  split
  · rw [← ‹_ = k›, zpow_sub₀ tatePeriod_ne_zero, _root_.inv_zpow, div_eq_mul_inv]
  · rw [mul_zero, mul_zero]
lemma dR_of_homog (h : ShiftHomog q.deg p.deg 0 (p.dR q f)) :
    p.dR q f = shiftPart q.deg p.deg 0 f := by
  simpa only [h.part_eq, _root_.zpow_zero, one_smul] using dR_part (dR_shiftGE_iff.mp h.ge)
lemma rat_dR_of_homog (hf : IsRationalPoint ℚ f)
    (h : ShiftHomog q.deg p.deg 0 (p.dR q f)) :
    IsRationalPoint ℚ (p.dR q f) := by
  rw [dR_of_homog h, isRationalPoint_matrix_iff]
  intro i j
  rw [shiftPart_apply]
  split
  · exact isRationalPoint_matrix_iff.mp hf i j
  · exact fun σ _ => map_zero σ
lemma isHom_iff :
    p.toSys.IsHom q.toSys f ↔
      IsRationalPoint ℚ f ∧ ShiftHomog q.deg p.deg 0 (p.dR q f) :=
  ⟨fun h => ⟨h.rat, (comm_iff p q f).mp h.comm⟩,
    fun ⟨hf,h⟩ => ⟨hf, (rat_dR_of_homog hf h).of_rat _, (comm_iff p q f).mpr h⟩⟩
lemma isHom_of_period (d : Matrix m n ℂ) (hf : IsRationalPoint ℚ f)
    (hd : ShiftHomog q.deg p.deg 0 d) (hp : q.P.val * f = d * p.P.val) :
    p.toSys.IsHom q.toSys f :=
  isHom_iff.mpr ⟨hf, ((dR_eq_iff ..).mpr hp).symm ▸ hd⟩
lemma shiftGE_of_isHom (h : p.toSys.IsHom q.toSys f) : ShiftGE q.deg p.deg 0 f :=
  dR_shiftGE_iff.mp (isHom_iff.mp h).2.ge
lemma dR_of_isHom (h : p.toSys.IsHom q.toSys f) :
    p.dR q f = shiftPart q.deg p.deg 0 f :=
  dR_of_homog (isHom_iff.mp h).2
lemma rat_dR_of_isHom (h : p.toSys.IsHom q.toSys f) : IsRationalPoint ℚ (p.dR q f) :=
  rat_dR_of_homog h.rat (isHom_iff.mp h).2
lemma dR_sv (h : p.toSys.IsHom q.toSys f) :
    p.dR q f * p.sv = q.sv * p.dR q f :=
  sv_intertwine p q _ f (isHom_iff.mp h).2 ((dR_eq_iff ..).mp rfl).symm
    (rat_dR_of_isHom h Complex.conjAe.toRingEquiv (.rat _))
    (h.rat Complex.conjAe.toRingEquiv (.rat _))
end TMatrix
end OAI.NumberTheory.Transcendence.MixedTate
end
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

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Matrix ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
open Complex Matrix MixedTate
public def letter : Word Unit 1 := ⟨[()], le_rfl⟩
public def empty : Word Unit 1 := ⟨[], Nat.zero_le _⟩
@[simp] theorem val_letter : letter.val = [()] := rfl
@[simp] theorem val_empty : empty.val = [] := rfl
theorem casesWord {motive : Word Unit 1 → Prop}
    (h : motive letter) (g : motive empty) (w : Word Unit 1) : motive w := by
  rcases w with ⟨_ | ⟨⟨⟩, _ | _⟩, hw⟩
  · exact g
  · exact h
  · simp at hw
theorem extSeries {A : Type*} [Zero A] {x y : TWords A Unit 1}
    (h : x letter = y letter) (g : x empty = y empty) : x = y := by
  apply Series.coeff_injective
  funext i
  rw [Series.coeff_eq, Series.coeff_eq]
  cases i using casesWord
  · exact h
  · exact g
public def wordEquiv : Fin 2 ≃ Word Unit 1 where
  toFun := ![letter, empty]
  invFun w := if w = letter then 0 else 1
  left_inv i := by fin_cases i <;> simp [show empty ≠ letter by decide]
  right_inv w := by cases w using casesWord <;> simp [show empty ≠ letter by decide]
@[simp] theorem wordEquiv_zero : wordEquiv 0 = letter := rfl
@[simp] theorem wordEquiv_one : wordEquiv 1 = empty := rfl
@[simp] theorem wordEquiv_symm_letter : wordEquiv.symm letter = 0 := wordEquiv.symm_apply_apply 0
@[simp] theorem wordEquiv_symm_empty : wordEquiv.symm empty = 1 := wordEquiv.symm_apply_apply 1
variable (ℓ : ℂ)
public def matrix : TMatrix (Word Unit 1) :=
  (TMatrix.step 0 ℓ).reindex wordEquiv
theorem matrix_apply (i j) :
    (matrix ℓ).P i j =
      !![tatePeriod, ℓ; 0, 1] (wordEquiv.symm i) (wordEquiv.symm j) := by
  simp [matrix, TMatrix.reindex_apply, TMatrix.step_P]
theorem matrix_toSys : (matrix ℓ).toSys = (kummer ℓ).reindex wordEquiv :=
  TMatrix.reindex_toSys ..
theorem matrix_deg (i) : (matrix ℓ).deg i = (i.val.length : ℤ) := by
  cases i using casesWord <;> simp [matrix, TMatrix.step_deg]
variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}
private theorem hol_eq
    (γ : πpath (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y)) (n : ℤ)
    (hn : iteratedIntegral γ [poleForm (poleMap (puncture k) ι) ()] = ℓ + n * tatePeriod) :
    poleHolonomy (poleMap (puncture k) ι) (.fin 1) γ =
      (n : ℚ) • wordColumn (matrix ℓ) letter + wordColumn (matrix ℓ) empty := by
  apply extSeries <;>
    rw [Series.add_apply, Series.smul_apply, wordColumn_coeff, wordColumn_coeff,
      poleHolonomy, holonomy_apply _ _ (BWord.allows_length _)] <;>
    simp [hn, matrix_apply, add_comm, Rat.smul_def]
theorem isPathMatrix (h : exp ℓ = y (t k) / x (t k)) :
    IsPathMatrix (poleMap (puncture k) ι) (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y) 1 (matrix ℓ) := by
  refine ⟨matrix_deg ℓ, le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
  · let V := ordinaryRat (poleMap (puncture k) ι) (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y) 1
    have hmem (n : ℤ) :
        (n : ℚ) • wordColumn (matrix ℓ) letter + wordColumn (matrix ℓ) empty ∈ V := by
      have hn : exp (ℓ + n * tatePeriod) = y (t k) / x (t k) := by
        rw [← h, exp_add, exp_int_mul, exp_tatePeriod, _root_.one_zpow, mul_one]
      rw [← hol_eq _ _ _ (single_expPath _ hn)]
      exact poleHolonomy_mem _ _ _
    have he : wordColumn (matrix ℓ) empty ∈ V := by simpa using hmem 0
    rintro _ ⟨w,rfl⟩
    cases w using casesWord
    · simpa using V.sub_mem (hmem 1) he
    · exact he
  · rintro _ ⟨γ,rfl⟩
    have he : exp (iteratedIntegral γ [poleForm (poleMap (puncture k) ι) ()]) = exp ℓ := by
      simp [exp_single_pole, h, poleEquiv_apply]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp he
    dsimp only [SetLike.mem_coe]
    rw [hol_eq _ _ _ hn]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))
      (Submodule.subset_span ⟨_,rfl⟩)
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Basis ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace PathBasis
theorem exists_adjusted {C α : Type*} [TopologicalSpace C] (b : PathBasis C α)
    {x y : C} (hne : x ≠ y) (γ : πpath x y) :
    ∃ c : PathBasis C α, (∀ i, c.gen x i = b.gen x i) ∧ c.refPath x y = γ := by
  classical
  let f := Function.update (b.refPath x) y γ
  have h : f x = .refl x := by simp [f, hne]
  refine ⟨.ofFundamentalGroup f (b.loops x), ?_, ?_⟩
  · intro i
    rw [ofFundamentalGroup_gen _ _ h]
    rfl
  · rw [ofFundamentalGroup_refPath, h]
    simp [f]
end PathBasis
namespace GM
open Matrix Complex
theorem sumWord {M : Type*} [AddCommMonoid M] (f : Word Unit 1 → M) :
    ∑ i, f i = f letter + f empty := by
  rw [← wordEquiv.sum_comp, Fin.sum_univ_two, wordEquiv_zero, wordEquiv_one]
variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}
public abbrev forms (k : Type) [Field k] := poleDlog (puncture k)
public def Aligned (b : PathBasis (Sol ι (R k)) Unit) (x y : Sol ι (R k)) (ℓ : ℂ) : Prop :=
  b.compGL (forms k) 1 x y = (matrix ℓ).P
variable [CurveTopo] [Perfect] [FreeLine] {b : PathBasis (Sol ι (R k)) Unit} {ℓ : ℂ}
theorem aligned_of
    (h : regularWord (b.gen x ()) [ω k] = tatePeriod)
    (g : regularWord (b.refPath x y) [ω k] = ℓ) :
    Aligned b x y ℓ := by
  have B := poleDlog_basis (puncture k) ι
  apply Units.ext
  ext i j
  rw [matrix_apply]
  cases i using casesWord <;> cases j using casesWord
  · rw [b.compGL_leading B _ _ _ _ _ rfl, wordEquiv_symm_letter]
    change (b.firstPeriod (poleDlog (puncture k)) x () ()) * 1 = tatePeriod
    rw [mul_one]
    exact h
  · have H := congrFun (b.compGL_betti B _ (b.refPath x y)) letter
    rw [regularHolonomy_coeff, b.betti_refPath, Matrix.mulVec, dotProduct, sumWord] at H
    simp [Series.coeff_eq] at H
    simp
    exact H.trans g
  · rw [b.compGL_triangular B _ _ _ _ _ (by decide)]
    simp
  · rw [b.compGL_leading B _ _ _ _ _ rfl]
    rfl
theorem exists_aligned (h : exp ℓ = y (t k) / x (t k)) (he : x = y → ℓ = 0) :
    ∃ b, Aligned b x y ℓ := by
  obtain ⟨b, hb⟩ := poleLine_normal (puncture k) ι
  have hg : regularWord (b.gen x ()) [ω k] = tatePeriod :=
    (hb x () ()).trans (if_pos rfl)
  by_cases hne : x = y
  · subst y
    have : IsAnalyticCurve (Sol ι (R k)) := analyticCurve
    exact ⟨b, aligned_of hg (by simp [regularWord, he rfl])⟩
  · obtain ⟨c, hc, hr⟩ := b.exists_adjusted hne (.mk (expPath ℓ h))
    exact ⟨c, aligned_of (by rw [hc, hg]) (by rw [hr, regularWord_expPath])⟩
end GM
end OAI.NumberTheory.Transcendence.Curves
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Words ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
variable {α β γ R S : Type*} {b c : Bound}
namespace Series
section Relabel
variable [CommSemiring R] (i : β → α)
private theorem relabel_apply_aux (f : Series R α b) (l : List β) :
    (of (fun w => f (w.map i)) : Series R β b) l = f (l.map i) := by
  by_cases h : b.Allows l.length
  · rw [of_apply _ h]
  · rw [apply_long _ h, apply_long _ (by simpa)]
public def relabel : Series R α b →ₐ[R] Series R β b where
  toFun f := of (fun w => f (w.map i))
  map_one' := by apply Series.ext; intro l h; simp [one_apply, h]
  map_zero' := by apply Series.ext; intro l h; simp [h]
  map_add' := by intros; apply Series.ext; intro l h; simp [h]
  map_mul' f g := by
    refine ext fun l hl => ?_
    rw [of_apply _ hl, mul_apply _ _ hl, mul_apply _ _ (by simpa)]
    simp only [sum_splits, List.length_map, relabel_apply_aux, List.map_take, List.map_drop]
  commutes' := by intro; apply Series.ext; intro l h; simp [h]
@[simp] theorem relabel_apply (f : Series R α b) (l : List β) :
    relabel i f l = f (l.map i) :=
  relabel_apply_aux ..
@[simp] theorem aug_relabel (f : Series R α b) :
    aug (relabel i f) = aug f :=
  relabel_apply _ _ []
@[simp] theorem relabel_id (f : Series R α b) :
    relabel id f = f := ext fun _ _ => by simp
theorem relabel_relabel (j : γ → β) (f : Series R α b) :
    relabel j (relabel i f) = relabel (i ∘ j) f :=
  ext fun _ _ => by simp
@[simp] theorem trunc_relabel (h : c ≤ b) (f : Series R α b) :
    trunc h (relabel i f) = relabel i (trunc h f) :=
  ext fun _ hl => by simp [hl]
@[simp] theorem map_relabel [CommSemiring S] (φ : R →+* S) (f : Series R α b) :
    map φ (relabel i f) = relabel i (map φ f) :=
  ext fun _ _ => by simp
@[simp] theorem relabel_const (r : R) :
    relabel i (const r) = (const r : Series R β b) :=
  ext fun _ _ => by simp [const_apply]
end Relabel
section
variable [CommRing R] (i : β → α) (f : Series R α b)
@[simp] theorem relabel_antipode :
    relabel i (antipode f) = antipode (relabel i f) :=
  ext fun _ _ => by simp
@[simp] theorem relabel_pos :
    relabel i (pos f) = pos (relabel i f) := by simp [pos_eq]
@[simp] theorem relabel_univariate (a : ℕ → R) :
    relabel i (univariate a f) = univariate a (relabel i f) := by
  refine ext fun l hl => ?_
  rw [relabel_apply, univariate_apply, univariate_apply, ← relabel_apply]
  simp
@[simp] theorem relabel_exp [Algebra ℚ R] :
    relabel i (exp f) = exp (relabel i f) :=
  relabel_univariate ..
@[simp] theorem relabel_log [Algebra ℚ R] :
    relabel i (log f) = log (relabel i f) :=
  relabel_univariate ..
end
section
variable [CommSemiring R]
public def letters (a : α → R) : Series R α b :=
  of fun
  | [j] => a j
  | _ => 0
variable (a : α → R)
@[simp] theorem letters_nil :
    (letters a : Series R α b) [] = 0 := by simp [letters]
@[simp] theorem aug_letters :
    aug (letters a : Series R α b) = 0 := letters_nil a
@[simp] theorem letters_singleton (j : α) (h : b.Allows 1) :
    (letters a : Series R α b) [j] = a j :=
  of_apply _ h
theorem letters_eq_zero {l : List α} (hl : l.length ≠ 1) :
    (letters a : Series R α b) l = 0 := by
  by_cases h : b.Allows l.length
  · rw [letters, of_apply _ h]
    split
    · exact (hl rfl).elim
    · rfl
  · exact apply_long _ h
@[simp] theorem letters_cons_cons (i j : α) (l : List α) :
    (letters a : Series R α b) (i :: j :: l) = 0 :=
  letters_eq_zero a (by simp)
@[simp] theorem relabel_letters (i : β → α) :
    relabel i (letters a) = (letters (a ∘ i) : Series R β b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all
@[simp] theorem trunc_letters (h : c ≤ b) :
    trunc h (letters a) = (letters a : Series R α c) := trunc_of ..
@[simp] theorem map_letters [CommSemiring S] (φ : R →+* S) :
    map φ (letters a) = (letters (φ ∘ a) : Series S α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all
theorem letters_mul (f : Series R α b) (j : α) (l : List α)
    (hl : b.Allows (l.length+1)) :
    (letters a * f : Series R α b) (j :: l) = a j * f l := by
  have : b.Allows 1 := hl.mono (by omega)
  rw [mul_apply _ _ hl, sum_splits_cons]
  dsimp
  cases l with
  | nil => simp [this]
  | cons => rw [sum_splits_cons]; simp [this]
theorem mul_letters (f : Series R α b) (l : List α) (j : α)
    (hl : b.Allows (l.length+1)) :
    (f * letters a : Series R α b) (l ++ [j]) = f l * a j := by
  rw [mul_apply _ _ (by simpa)]
  have : b.Allows 1 := hl.mono (by omega)
  rw [Finset.sum_eq_single_of_mem (l, [j]) (by simp)]
  · rw [letters_singleton _ _ this]
  · rintro ⟨m, n⟩ h hne
    dsimp
    rw [letters_eq_zero, mul_zero]
    rintro hn
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp hn
    simp at h
    exact hne (by simp [h])
@[simp] theorem letters_zero :
    letters (fun _ => 0) = (0 : Series R α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all
theorem letters_smul (r : R) :
    letters (fun i => r * a i) = r • (letters a : Series R α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all
@[simp] theorem letters_pi_single [DecidableEq α] (j : α) :
    letters (Pi.single j 1) = (X j : Series R α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all [Pi.single_apply, X_apply, eq_comm]
theorem mul_singleton (f g : Series R α b) (j : α) :
    (f * g) [j] = aug f * g [j] + f [j] * aug g := by
  by_cases h : b.Allows [j].length
  · rw [mul_apply _ _ h, sum_splits_cons]; simp [aug_apply]
  · simp [apply_long _ h]
end
end Series
section
open Series
variable [CommRing R]
private def shuffleAlternating (f : List α → R) (u l : List α) : R :=
  ∑ p ∈ splits l, (-1) ^ p.1.length * shuffleSum f (p.1.reverse ++ u) p.2
private theorem alt_cons (f : List α → R) (u : List α) (b : α) (l : List α) :
    shuffleAlternating f u (b :: l) =
      shuffleSum f u (b :: l) - shuffleAlternating f (b :: u) l := by
  rw [shuffleAlternating, sum_splits_cons, shuffleAlternating]
  simp [pow_succ, sub_eq_add_neg]
private theorem alt_left (f : List α → R) (a : α) (u l : List α) :
    shuffleAlternating f (a :: u) l = shuffleSum (fun v => f (a :: v)) u l := by
  induction l generalizing a u with
  | nil => simp [shuffleAlternating]
  | cons _ _ ih => rw [alt_cons, ih, shuffleSum_cons_cons, add_sub_cancel_right]
private theorem alt_nil (f : List α → R) (a : α) (l : List α) :
    shuffleAlternating f [] (a :: l) = 0 := by
  rw [alt_cons, alt_left]
  simp
namespace IsShuffle
variable {f : Words R α} (h : IsShuffle f)
include h
theorem aug : Series.aug f = 1 := h.nil
theorem isUnit : IsUnit f := Series.isUnit_iff.mpr (by rw [h.aug]; exact isUnit_one)
theorem antipode_mul : antipode f * f = 1 := by
  refine ext fun l hl => ?_
  cases l with
  | nil => simp [h.nil]
  | cons a l =>
    rw [mul_apply _ _ hl]
    simpa [one_apply, shuffleAlternating, h.shuffle, mul_assoc] using alt_nil f a l
theorem inverse_eq_antipode : Ring.inverse f = antipode f :=
  h.isUnit.mul_right_cancel (by rw [h.antipode_mul, Ring.inverse_mul_cancel _ h.isUnit])
theorem mul_antipode : f * antipode f = 1 := by
  rw [← h.inverse_eq_antipode, Ring.mul_inverse_cancel _ h.isUnit]
end IsShuffle
end
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves.Series
variable {α R : Type*} {b : Bound} [CommRing R] [Algebra ℚ R]
public def expPoly (f : Series R α b) : Series (Polynomial R) α b :=
  exp ((Polynomial.X : Polynomial R) • map Polynomial.C f)
omit [Algebra ℚ R] in
theorem eval_map_C (f : Series R α b) (t : R) :
    map (Polynomial.evalRingHom t) (map Polynomial.C f) = f :=
  ext fun _ _ => by simp
@[simp] theorem eval_expPoly (f : Series R α b) (t : R) :
    map (Polynomial.evalRingHom t) (expPoly f) = exp (t • f) := by
  rw [expPoly, map_exp, map_smul_coeff, eval_map_C]
  simp
theorem eval_expPoly_apply (f : Series R α b) (l : List α) (t : R) :
    (expPoly f l).eval t = exp (t • f) l := by
  rw [← eval_expPoly f t, map_apply]
  rfl
end OAI.NumberTheory.Transcendence.Curves.Series
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.WordDeriv ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Series
open Topology Filter
variable {α β : Type*} {b c : Bound}
theorem tendsto_iff {R T : Type*} [Zero R] [TopologicalSpace R]
    {f : T → Series R α b} {g : Series R α b} {p : Filter T} :
    Tendsto f p (𝓝 g) ↔ ∀ l, Tendsto (fun t => f t l) p (𝓝 (g l)) := by
  refine ⟨fun h l => ((continuous_get l).tendsto g).comp h, fun h => ?_⟩
  rw [coeffHomeomorph.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro w
  change Tendsto (fun t => (f t).coeff w) _ (𝓝 (g.coeff w))
  simpa only [coeff_eq] using h (w : List α)
section
variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
public def HasCoeffDerivAt (f : K → Series ℂ α b) (f' : Series ℂ α b) (x : K) : Prop :=
  ∀ l, HasDerivAt (fun t => f t l) (f' l) x
variable {f g : K → Series ℂ α b} {f' g' : Series ℂ α b} {x : K}
namespace HasCoeffDerivAt
protected theorem mk (h : ∀ l : List α, b.Allows l.length →
    HasDerivAt (fun t => f t l) (f' l) x) :
    HasCoeffDerivAt f f' x := by
  intro l
  by_cases hl : b.Allows l.length
  · exact h _ hl
  · simp only [apply_long _ hl]
    exact hasDerivAt_const ..
theorem continuousAt (h : HasCoeffDerivAt f f' x) : ContinuousAt f x :=
  tendsto_iff.mpr (fun l => (h l).continuousAt)
theorem unique (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt f g' x) :
    f' = g' := ext fun l _ => (h l).unique (k l)
theorem congr (h : HasCoeffDerivAt f f' x) (he : g =ᶠ[𝓝 x] f) :
    HasCoeffDerivAt g f' x :=
  fun l => (h l).congr_of_eventuallyEq (he.fun_comp (fun q => q l))
theorem const (q : Series ℂ α b) (x : K) :
    HasCoeffDerivAt (fun _ => q) 0 x :=
  fun _ => by rw [zero_apply]; exact hasDerivAt_const ..
theorem add (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt g g' x) :
    HasCoeffDerivAt (fun t => f t + g t) (f' + g') x := by
  intro l
  simp only [add_apply]
  exact (h l).add (k l)
theorem mul (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt g g' x) :
    HasCoeffDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  refine .mk fun l hl => ?_
  simp only [add_apply, mul_apply _ _ hl, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun p _ => (h p.1).mul (k p.2))
theorem mul_const (h : HasCoeffDerivAt f f' x) (q : Series ℂ α b) :
    HasCoeffDerivAt (fun t => f t * q) (f' * q) x := by
  simpa using h.mul (.const q x)
theorem smul_const {a : K → ℂ} {a' : ℂ} (q : Series ℂ α b)
    (ha : HasDerivAt a a' x) :
    HasCoeffDerivAt (fun t => a t • q) (a' • q) x := by
  intro l
  simp only [smul_apply]
  exact ha.mul_const _
theorem comp {a : K → ℂ} {a' : ℂ} {F : ℂ → Series ℂ α b}
    (h : HasCoeffDerivAt F f' (a x)) (ha : HasDerivAt a a' x) :
    HasCoeffDerivAt (fun t => F (a t)) (a' • f') x := by
  intro l
  rw [smul_apply]
  exact (h l).scomp x ha
theorem relabel (i : β → α) (h : HasCoeffDerivAt f f' x) :
    HasCoeffDerivAt (fun t => Series.relabel i (f t)) (Series.relabel i f') x := by
  intro l
  simp only [relabel_apply]
  exact h _
end HasCoeffDerivAt
end
private theorem exp_deriv_zero {q : Series ℂ α b} (hq : aug q = 0) :
    HasCoeffDerivAt (fun t : ℂ => exp (t • q)) q 0 := by
  intro l
  simp only [exp, univariate_apply, map_smul, pos_of_aug_zero hq, smul_pow,
    sum_apply, smul_apply, smul_eq_mul]
  suffices H : q l = ∑ i ∈ Finset.range (l.length+1),
      algebraMap ℚ ℂ (i.factorial : ℚ)⁻¹ * ((i * (0 : ℂ) ^ (i-1)) * (q ^ i) l) by
    exact H.symm ▸ HasDerivAt.fun_sum
      (fun i _ => ((hasDerivAt_pow i (0 : ℂ)).mul_const _).const_mul _)
  cases l with
  | nil => simp [← aug_apply, hq]
  | cons a l =>
    rw [Finset.sum_eq_single_of_mem 1 (by simp)]
    · simp
    · intro i _ hi
      by_cases h : i = 0
      · simp [h]
      · simp [zero_pow (show i-1 ≠ 0 by omega)]
theorem exp_add_smul (q : Series ℂ α b) (s t : ℂ) :
    exp ((s + t) • q) = exp (s • q) * exp (t • q) := by
  rw [add_smul]
  exact exp_add (((Commute.refl q).smul_left _).smul_right _)
theorem exp_deriv {q : Series ℂ α b} (hq : aug q = 0) (z : ℂ) :
    HasCoeffDerivAt (fun t => exp (t • q)) (q * exp (z • q)) z := by
  have h : HasCoeffDerivAt (fun t => exp (t • q)) q ((fun t => t - z) z) := by
    simpa using exp_deriv_zero hq
  simpa only [one_smul, ← exp_add_smul, sub_add_cancel] using
    (h.comp (a := fun t => t-z) ((hasDerivAt_id' z).sub_const z)).mul_const (exp (z • q))
section
variable {K : Type*} [RCLike K] [NormedAlgebra K ℂ]
  {f g : K → Series ℂ α b} {s : Set K} {x : K}
theorem coeff_unique
    (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s) (he : f x = g x)
    (h : ∀ l : List α, b.Allows l.length →
      (∀ z ∈ s, ∀ w : List α, w.length < l.length → f z w = g z w) →
      ∀ z ∈ s, ∃ d, HasDerivAt (fun t => f t l) d z ∧ HasDerivAt (fun t => g t l) d z) :
    s.EqOn f g := by
  suffices ∀ l : List α, b.Allows l.length → ∀ z ∈ s, f z l = g z l from
    fun _ hz => ext fun _ hl => this _ hl _ hz
  intro l
  induction l using WellFounded.induction (measure (fun l : List α => l.length)).wf with
  | h l ih =>
    intro hl
    specialize h l hl (fun z hz w hw => ih w hw (hl.mono hw.le) z hz)
    choose d hf hg using h
    exact fun _ hz => hs.eqOn_of_deriv_eq hc
      (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hf z hz).deriv.trans (hg z hz).deriv.symm) hx (by rw [he]) hz
end
section
variable {R : Type*} [CommSemiring R] {a u v : Series R α b} {l : List α}
theorem left_mul_congr_short (ha : aug a = 0) (hl : b.Allows l.length)
    (he : ∀ w : List α, w.length < l.length → u w = v w) :
    (a * u) l = (a * v) l := by
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ h
  simp only [mem_splits] at h
  subst l
  cases p with
  | nil => simp [← aug_apply, ha]
  | cons => dsimp; rw [he _ (by simp)]
theorem right_mul_congr_short (ha : aug a = 0) (hl : b.Allows l.length)
    (he : ∀ w : List α, w.length < l.length → u w = v w) :
    (u * a) l = (v * a) l := by
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ h
  simp only [mem_splits] at h
  subst l
  cases q with
  | nil => simp [← aug_apply, ha]
  | cons => dsimp; rw [he _ (by simp)]
end
theorem ode_unique {K : Type*} [RCLike K] [NormedAlgebra K ℂ]
    {f g : K → Series ℂ α b} {s : Set K} {x : K}
    (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s) (he : f x = g x)
    (a : K → Series ℂ α b) (ha : ∀ z ∈ s, aug (a z) = 0)
    (hf : ∀ z ∈ s, HasCoeffDerivAt f (a z * f z) z)
    (hg : ∀ z ∈ s, HasCoeffDerivAt g (a z * g z) z) :
    s.EqOn f g := by
  refine coeff_unique hs hc hx he fun l hl h z hz => ⟨_, hf z hz l, ?_⟩
  rw [left_mul_congr_short (ha z hz) hl (h z hz)]
  exact hg z hz l
end Series
open Series Analytic
section
variable {C α : Type*} [TopologicalSpace C] [Plots C] [IsAnalyticCurve C]
  {b : Bound} {s : Set ℂ}
variable {p : ℂ → C} (hp : ∀ z ∈ s, HolAt p z)
public def plotMap : C(s, C) :=
  ⟨fun z => p z, continuous_iff_continuousAt.mpr fun z =>
    (hp _ z.prop).continuousAt.comp continuous_subtype_val.continuousAt⟩
theorem horizontal_transport (hs : IsOpen s)
    (ω : α → OneForm C) (F : ℂ → Series ℂ α b)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F (letters (fun i => (ω i).eval p z) * F z) z)
    {x y : s} (γ : πpath x y) :
    F y = holonomy b ω (γ.map (plotMap hp)) * F x := by
  have : IsAnalyticCurve s := .of_isOpen hs
  have hplot : ∀ z, HolAt (plotMap hp) z :=
    fun z => (hp _ z.prop).comp regAt_subtype_val
  rw [holonomy_map _ _ _ _ hplot]
  refine holonomy_unique (x := x) _ (fun z _ => F z) ?_ ?_ γ
  · exact fun {z} _ => (he _ z.prop).trans (he _ x.prop).symm
  intro z _ a l hl
  refine ⟨fun w => F w (a::l), ⟨_, Filter.univ_mem, fun _ _ _ => rfl⟩, ?_⟩
  rintro q t rfl hq
  let f (t : ℂ) : ℂ := q t
  have hf : AnalyticAt ℂ f t := (regAt_subtype_val.comp hq).analyticAt
  dsimp only
  rw [OneForm.pull_eval _ _ _ hq]
  change HasDerivAt _ ((ω a).eval (p ∘ f) _ * F (f t) l) _
  have h' := h _ (q t).prop (a::l)
  rw [letters_mul _ _ _ _ hl] at h'
  rw [OneForm.comp _ (hp _ (q t).prop) hf, mul_right_comm]
  exact h'.comp t hf.differentiableAt.hasDerivAt
include hp in
theorem exists_horizontal_transport (hs : IsOpen s) (hc : IsPathConnected s)
    (ω : α → OneForm C) (F : ℂ → Series ℂ α b)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F (letters (fun i => (ω i).eval p z) * F z) z)
    (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s) :
    ∃ γ : πpath (p x) (p y), F y = holonomy b ω γ * F x := by
  have : PathConnectedSpace s := isPathConnected_iff_pathConnectedSpace.mp hc
  exact ⟨_, horizontal_transport hp hs ω F he h
    (.mk (PathConnectedSpace.somePath ⟨x, hx⟩ ⟨y, hy⟩))⟩
end
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
namespace Series
open Analytic Topology Filter Set
private theorem primitive {s : Set ℂ} (hs : IsOpen s) [SimplyConnectedSpace s]
    {x : ℂ} (hx : x ∈ s) (y : ℂ) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g s) :
    ∃ f : ℂ → ℂ, f x = y ∧ ∀ z ∈ s, HasDerivAt f (g z) z := by
  have := IsAnalyticCurve.of_isOpen hs
  have h : ∀ z : s, HolAt (fun w : s => g w) z :=
    fun z => (holAt_iff.mpr (hg z z.prop)).comp regAt_subtype_val
  let ω := OneForm.mul _ h (OneForm.d Subtype.val (fun _ => regAt_subtype_val))
  obtain ⟨f, hf, he⟩ := exists_primitive (⟨x, hx⟩ : s) ω (by
    intro γ; rw [Subsingleton.elim γ (.refl _)]; simp)
  classical
  let p (z : ℂ) : s := if h : z ∈ s then ⟨z, h⟩ else ⟨x, hx⟩
  refine ⟨fun z => f (p z) - f (p x) + y, by simp, fun z hz => ?_⟩
  have pe : Subtype.val ∘ p =ᶠ[𝓝 z] id := (hs.eventually_mem hz).mono (by
    intro t ht; simp [p, ht])
  have hp : HolAt p z := regAt_subtype.mpr (holAt_iff.mpr (analyticAt_id.congr pe.symm))
  have e : deriv (f ∘ p) z = g z := by
    rw [← OneForm.d_eval f hf hp, he]
    unfold ω
    rw [OneForm.mul_eval, OneForm.d_eval _ _ hp, pe.deriv_eq]
    simp [p, hz]
  rw [← e]
  exact ((((hf _).comp hp).analyticAt.differentiableAt.hasDerivAt).sub_const _).add_const _
theorem analytic_ext_except {s : Set ℂ} {x : ℂ} {f g : ℂ → ℂ}
    (hs : IsOpen s) (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s)
    (h : ∀ z ∈ s, z ≠ x → f z = g z) :
    ∀ z ∈ s, f z = g z := by
  intro z hz
  obtain rfl | hx := eq_or_ne z x
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (show f =ᶠ[𝓝[≠] z] g by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hz),
          self_mem_nhdsWithin] with w hw hne using h w hw hne)
  · exact h z hz hx
variable {α : Type*}
theorem solve_triangular {ι : Type*} {r : ι → ι → Prop} (hr : WellFounded r)
    {M : ι → Type*} (init : ∀ i, M i)
    (P : (i : ι) → (∀ j, M j) → M i → Prop)
    (step : ∀ i (f : ∀ j, M j), ∃ y, ∀ g : ∀ j, M j, (∀ j, r j i → g j = f j) → P i g y) :
    ∃ f : ∀ i, M i, ∀ i, P i f (f i) := by
  classical
  choose ψ h using step
  let step' i (F : ∀ j, r j i → M j) := ψ i (fun j => if h : r j i then F j h else init j)
  refine ⟨hr.fix step', fun i => ?_⟩
  rw [hr.fix_eq step' i]
  exact h _ _ _ (fun _ hj => by rw [dif_pos hj])
public structure IsLogGauge (s : Set ℂ) (x : ℂ) (A G : ℂ → Words ℂ α) : Prop where
  analytic (l) : AnalyticOnNhd ℂ (fun z => G z l) s
  center : G x = 1
  eqn (z : ℂ) (hz : z ∈ s) (hne : z ≠ x) :
    HasCoeffDerivAt G ((z-x)⁻¹ • (A z * G z - G z * A x)) z
theorem analytic_mul {s : Set ℂ} {f g : ℂ → Words ℂ α}
    (hf : ∀ l, AnalyticOnNhd ℂ (fun z => f z l) s)
    (hg : ∀ l, AnalyticOnNhd ℂ (fun z => g z l) s)
    (l : List α) : AnalyticOnNhd ℂ (fun z => (f z * g z) l) s := by
  simp_rw [mul_apply _ _ (show Bound.top.Allows l.length by simp)]
  exact Finset.analyticOnNhd_fun_sum _ (fun _ _ => (hf _).mul (hg _))
variable {s : Set ℂ} {x : ℂ} {A G H : ℂ → Words ℂ α}
private theorem rhs_congr {F H A R : Words ℂ α} (ha : aug A = 0) (hr : aug R = 0)
    (d : ℂ) (l : List α) (he : ∀ w : List α, w.length < l.length → F w = H w) :
    (d • (A * F - F * R)) l = (d • (A * H - H * R)) l := by
  simp only [smul_apply, sub_apply]
  rw [left_mul_congr_short ha (by simp) he, right_mul_congr_short hr (by simp) he]
theorem IsLogGauge.unique (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s)
    (ha : ∀ z ∈ s, aug (A z) = 0)
    (hG : IsLogGauge s x A G) (hH : IsLogGauge s x A H) : EqOn G H s := by
  refine coeff_unique hs hc hx (hG.center.trans hH.center.symm) ?_
  intro l _ hh z hz
  refine ⟨_, ((hG.analytic l) z hz).differentiableAt.hasDerivAt, ?_⟩
  have e := analytic_ext_except (x := x) hs (hG.analytic l).deriv (hH.analytic l).deriv
    (fun w hw hn => by
      rw [(hG.eqn w hw hn l).deriv, (hH.eqn w hw hn l).deriv]
      exact rhs_congr (ha w hw) (ha x hx) _ _ (hh w hw)) z hz
  rw [e]
  exact (hH.analytic l z hz).differentiableAt.hasDerivAt
theorem IsLogGauge.aug (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s)
    (ha : ∀ z ∈ s, Series.aug (A z) = 0)
    (hG : IsLogGauge s x A G) (z : ℂ) (hz : z ∈ s) :
    Series.aug (G z) = 1 := by
  have h : ∀ w ∈ s, deriv (fun u => G u []) w = 0 :=
    analytic_ext_except (x := x) hs (hG.analytic []).deriv analyticOnNhd_const
      (fun w hw hn => by rw [(hG.eqn w hw hn []).deriv]; simp [← aug_apply, ha w hw, ha x hx])
  simpa [hG.center, aug_apply] using hs.is_const_of_deriv_eq_zero hc
    (hG.analytic []).differentiableOn (fun _ => h _) hz hx
theorem exists_log_gauge (hs : IsOpen s) [SimplyConnectedSpace s] (hx : x ∈ s)
    (ha : ∀ z ∈ s, aug (A z) = 0)
    (hA : ∀ l, AnalyticOnNhd ℂ (fun z => A z l) s) :
    ∃ G, IsLogGauge s x A G := by
  let c (l : List α) := (1 : Words ℂ α) l
  let M l := { f : ℂ → ℂ // AnalyticOnNhd ℂ f s ∧ f x = c l }
  let G (f : ∀ l, M l) (z) : Words ℂ α := of (fun l => (f l).val z)
  have val f z l : G f z l = (f l).val z := of_apply _ (by simp)
  have center f : G f x = 1 := ext fun _ _ => (val ..).trans (f _).prop.2
  have an f l : AnalyticOnNhd ℂ (fun z => G f z l) s := by
    simp_rw [val]
    exact (f l).prop.1
  let P l (f : ∀ l, M l) (y : M l) : Prop :=
    ∀ z ∈ s, z ≠ x → HasDerivAt y.val
      (((z-x)⁻¹ • (A z * G f z - G f z * A x)) l) z
  suffices ∃ f, ∀ l, P l f (f l) by
    obtain ⟨f, hf⟩ := this
    refine ⟨G f, an f, center f, fun z hz hn l => ?_⟩
    simp_rw [val]
    exact hf l z hz hn
  refine solve_triangular (M := M) (measure List.length).wf
    (fun l => ⟨fun _ => c l, analyticOnNhd_const, rfl⟩) P ?_
  intro l f
  let N z := (A z * G f z - G f z * A x) l
  have anN : AnalyticOnNhd ℂ N s := by
    unfold N
    simp_rw [sub_apply]
    exact (analytic_mul hA (an f) l).sub
      (analytic_mul (an f) (g := fun _ => A x) (fun _ => analyticOnNhd_const) l)
  have N0 : N x = 0 := by simp [N, center]
  have anD : AnalyticOnNhd ℂ (dslope N x) s :=
    ((Complex.differentiableOn_dslope (hs.mem_nhds hx)).mpr anN.differentiableOn).analyticOnNhd hs
  obtain ⟨y, hy, dy⟩ := primitive hs hx (c l) anD
  have any : AnalyticOnNhd ℂ y s :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (dy z hz).differentiableAt.differentiableWithinAt) hs
  refine ⟨⟨y, any, hy⟩, fun g hg z hz hn => ?_⟩
  have he w (hw : w.length < l.length) : G g z w = G f z w := by
    rw [val, val, hg w hw]
  rw [rhs_congr (ha z hz) (ha x hx) _ _ he, smul_apply, smul_eq_mul]
  specialize dy z hz
  rw [dslope_of_ne _ hn, slope_def_field, N0, sub_zero, div_eq_inv_mul] at dy
  exact dy
section
variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ] {b : Bound}
theorem HasCoeffDerivAt.frame {z : K} {G : K → Series ℂ α b} {w : K → ℂ} {d : ℂ}
    {Q R : Series ℂ α b} (hR : aug R = 0)
    (hw : HasDerivAt w d z)
    (h : HasCoeffDerivAt G (Q * G z - d • (G z * R)) z) :
    HasCoeffDerivAt (fun t => G t * exp (w t • R))
      (Q * (G z * exp (w z • R))) z := by
  simpa only [sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, sub_add_cancel]
    using h.mul ((exp_deriv hR (w z)).comp (a := w) hw)
end
end Series
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.PoleGauge ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Tangent
open Set Series Topology Filter
variable {α : Type} (p : α ↪ ℂ)
public def slit (x : ℂ) : Set ℂ :=
  {z | ∀ i, x ≠ p i → (z-p i) / (x-p i) ∈ Complex.slitPlane}
variable (x : ℂ)
theorem mem_slit : x ∈ slit p x := by
  intro i hi
  simp [sub_ne_zero.mpr hi]
theorem isOpen_slit [Finite α] : IsOpen (slit p x) := by
  apply isOpen_iff_forall_mem_open.mpr
  let U (i : {i | x ≠ p i}) :=
    (fun z => (z - p i) / (x - p i)) ⁻¹' Complex.slitPlane
  intro z hz
  exact ⟨⋂ i, U i, fun w hw i hi => mem_iInter.mp hw ⟨i, hi⟩,
    isOpen_iInter_of_finite (fun i => Complex.isOpen_slitPlane.preimage (by fun_prop)),
    mem_iInter.mpr (fun i => hz i i.prop)⟩
theorem starConvex_slit : StarConvex ℝ x (slit p x) := by
  intro z hz a b ha hb he i hi
  have := Complex.starConvex_one_slitPlane (hz i hi) ha hb he
  rw [show a • x + b • z - p i = a • (x - p i) + b • (z - p i) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, he, one_smul],
    add_div, smul_div_assoc, smul_div_assoc, div_self (sub_ne_zero.mpr hi)]
  exact this
theorem connected_slit : IsPathConnected (slit p x) :=
  (starConvex_slit p x).isPathConnected (mem_slit p x)
theorem sub_ne_zero_of_slit {z} (hz : z ∈ slit p x) (i : α) (hi : x ≠ p i) :
    z - p i ≠ 0 :=
  fun h => Complex.slitPlane_ne_zero (hz i hi) (by rw [h, zero_div])
theorem ordinary_of_slit {z} (hz : z ∈ slit p x) (hne : z ≠ x) :
    z ∈ poleDomain p := by
  rintro ⟨i, rfl⟩
  exact sub_ne_zero_of_slit p x hz i hne.symm (by simp)
theorem slit_subset (hx : x ∈ poleDomain p) : slit p x ⊆ poleDomain p := by
  intro z hz
  obtain rfl | he := eq_or_ne z x
  · exact hx
  · exact ordinary_of_slit p x hz he
theorem slit_of_segment {z}
    (h : ∀ i, x ≠ p i → p i ∉ segment ℝ x z) : z ∈ slit p x := by
  intro i hi
  let r := (z - p i) / (x - p i)
  by_contra hn
  have h0 : r.re ≤ 0 := le_of_not_gt (fun hr => hn (.inl hr))
  have hr : (r.re : ℂ) = r :=
    Complex.ext (by simp) (by
      simp only [Complex.ofReal_im]
      exact (not_not.mp (fun h => hn (.inr h))).symm)
  have he : (r.re : ℂ) * (x - p i) = z - p i := by
    rw [hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hi)]
  have hd : 0 < 1-r.re := by linarith
  apply h i hi
  refine ⟨-r.re / (1-r.re), 1/(1-r.re), div_nonneg (neg_nonneg.mpr h0) hd.le, by positivity, ?_, ?_⟩
  · field_simp; ring
  · simp only [Complex.real_smul]
    push_cast
    have hn : 1 - (r.re : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    linear_combination -he
public def coeff (z : ℂ) : Words ℂ α :=
  letters (fun i => (z - p i)⁻¹)
@[simp] theorem aug_coeff (z) : aug (coeff p z) = 0 := by simp [coeff]
theorem analytic_coeff {z} (hz : z ∈ poleDomain p) (l) :
    AnalyticAt ℂ (fun t => coeff p t l) z := by
  rcases l with _|⟨i, _|_⟩ <;> simp [coeff]
  · exact analyticAt_const
  · exact (analyticAt_id.sub analyticAt_const).inv
      (sub_ne_zero.mpr (fun h => hz ⟨i, h.symm⟩))
  · exact analyticAt_const
public def scaled (z : ℂ) : Words ℂ α :=
  letters (fun i => if x = p i then 1 else (z-x)/(z-p i))
public abbrev residue : Words ℂ α := scaled p x x
@[simp] theorem aug_scaled (z) : aug (scaled p x z) = 0 := by simp [scaled]
@[simp] theorem aug_residue : aug (residue p x) = 0 := aug_scaled ..
theorem residue_singleton (i) :
    residue p x [i] = if x = p i then 1 else 0 := by simp [residue, scaled]
theorem residue_eq_zero (hx : x ∈ poleDomain p) : residue p x = 0 := by
  have h (i) : x ≠ p i := fun e => hx ⟨i, e.symm⟩
  simp [residue, scaled, h]
theorem residue_eq_X (i : α) (hx : x = p i) : residue p x = X i := by
  classical
  subst x
  rw [residue, scaled, ← letters_pi_single]
  congr 1
  funext j
  simp [Pi.single_apply, eq_comm]
theorem scaled_eq_smul {z : ℂ} (hne : z ≠ x) :
    scaled p x z = (z - x) • coeff p z := by
  rw [scaled, coeff, ← letters_smul]
  congr 1
  funext i
  split
  · next hi => rw [← hi, mul_inv_cancel₀ (sub_ne_zero.mpr hne)]
  · rw [div_eq_mul_inv]
theorem analytic_scaled (l) :
    AnalyticOnNhd ℂ (fun z => scaled p x z l) (slit p x) := by
  intro z hz
  rcases l with _|⟨i, _|_⟩ <;> simp [scaled]
  · exact analyticAt_const
  · by_cases hi : x = p i
    · simp_rw [if_pos hi]; exact analyticAt_const
    · simp_rw [if_neg hi]
      exact (analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.sub analyticAt_const) (sub_ne_zero_of_slit p x hz i hi)
  · exact analyticAt_const
variable [Finite α]
theorem exists_gauge :
    ∃ G, IsLogGauge (slit p x) x (scaled p x) G := by
  have : ContractibleSpace (slit p x) :=
    (starConvex_slit p x).contractibleSpace ⟨_, mem_slit p x⟩
  exact exists_log_gauge (isOpen_slit p x) (mem_slit p x)
    (fun _ _ => aug_scaled ..) (analytic_scaled p x)
public def gauge : ℂ → Words ℂ α := (exists_gauge p x).choose
theorem gauge_spec : IsLogGauge (slit p x) x (scaled p x) (gauge p x) :=
  (exists_gauge p x).choose_spec
theorem analytic_gauge (l) : AnalyticOnNhd ℂ (fun z => gauge p x z l) (slit p x) :=
  (gauge_spec p x).analytic l
@[simp] theorem gauge_center : gauge p x x = 1 := (gauge_spec p x).center
theorem aug_gauge {z} (hz : z ∈ slit p x) : aug (gauge p x z) = 1 :=
  (gauge_spec p x).aug (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => aug_scaled ..) z hz
theorem gauge_unique {H} (h : IsLogGauge (slit p x) x (scaled p x) H) :
    EqOn (gauge p x) H (slit p x) :=
  (gauge_spec p x).unique (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => aug_scaled ..) h
theorem deriv_gauge_ne {z} (hz : z ∈ slit p x) (hne : z ≠ x) :
    HasCoeffDerivAt (gauge p x) (coeff p z * gauge p x z -
      (z-x)⁻¹ • (gauge p x z * residue p x)) z := by
  have h := (gauge_spec p x).eqn z hz hne
  rw [scaled_eq_smul p x hne, smul_sub, smul_mul_assoc,
    inv_smul_smul₀ (sub_ne_zero.mpr hne)] at h
  exact h
theorem deriv_gauge (hx : x ∈ poleDomain p) {z} (hz : z ∈ slit p x) :
    HasCoeffDerivAt (gauge p x) (coeff p z * gauge p x z) z := by
  intro l
  have hc : ∀ m, AnalyticOnNhd ℂ (fun z => coeff p z m) (slit p x) :=
    fun _ _ hw => analytic_coeff p (slit_subset p x hx hw) _
  have h := analytic_ext_except (x := x) (isOpen_slit p x)
    ((analytic_gauge p x l).deriv)
    (analytic_mul hc (analytic_gauge p x) l)
    (fun _ hw hn => by simpa [residue_eq_zero p x hx] using (deriv_gauge_ne p x hw hn l).deriv)
    z hz
  rw [← h]
  exact (analytic_gauge p x l z hz).differentiableAt.hasDerivAt
public def frame (z w : ℂ) : Words ℂ α :=
  gauge p x z * exp (w • residue p x)
theorem aug_frame {z} (hz : z ∈ slit p x) (w) : aug (frame p x z w) = 1 := by
  simp [frame, aug_gauge p x hz]
theorem frame_eq_gauge (hx : x ∈ poleDomain p) (z w) :
    frame p x z w = gauge p x z := by simp [frame, residue_eq_zero p x hx]
theorem frame_add (z w u) :
    frame p x z (w+u) = frame p x z w * exp (u • residue p x) := by
  simp [frame, exp_add_smul, mul_assoc]
theorem deriv_frame {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
    {z w : K → ℂ} {t : K} (hz : z t ∈ slit p x) (hne : z t ≠ x) {d : ℂ}
    (hd : HasDerivAt z d t) (hw : HasDerivAt w (d / (z t-x)) t) :
    HasCoeffDerivAt (fun u => frame p x (z u) (w u))
      ((d • coeff p (z t)) * frame p x (z t) (w t)) t := by
  apply HasCoeffDerivAt.frame (aug_residue p x) hw
  simpa only [smul_sub, smul_mul_assoc, smul_smul, div_eq_mul_inv] using
    (deriv_gauge_ne p x hz hne).comp hd
private theorem gauge_letter_deriv {z} (hz : z ∈ slit p x) (hne : z ≠ x) (i) :
    HasDerivAt (fun t => gauge p x t [i])
      (if x = p i then 0 else (z - p i)⁻¹) z := by
  have d := deriv_gauge_ne p x hz hne [i]
  rw [Series.sub_apply, Series.smul_apply, Series.mul_singleton, Series.mul_singleton,
    aug_gauge p x hz, residue_singleton] at d
  split
  · next hi => simpa [coeff, hi] using d
  · next hi => simpa [coeff, hi] using d
theorem gauge_letter {z} (hz : z ∈ slit p x) (i) :
    gauge p x z [i] = Complex.log ((z - p i)/(x - p i)) := by
  let f t := Complex.log ((t - p i)/(x - p i))
  have d (t) (ht : t ∈ slit p x) :
      HasDerivAt f (if x = p i then 0 else (t - p i)⁻¹) t := by
    unfold f
    split
    · next he => simp [he]; exact hasDerivAt_const ..
    · next he =>
        convert (((hasDerivAt_id' t).sub_const (p i)).div_const (x - p i)).clog (ht i he) using 1
        have := sub_ne_zero.mpr he
        field_simp
  have df : DifferentiableOn ℂ f (slit p x) :=
    fun t ht => (d t ht).differentiableAt.differentiableWithinAt
  have h := analytic_gauge p x [i]
  refine (isOpen_slit p x).eqOn_of_deriv_eq
    (connected_slit p x).isConnected.isPreconnected h.differentiableOn df
    (fun _ hw => analytic_ext_except (x := x) (isOpen_slit p x) h.deriv
      (df.analyticOnNhd (isOpen_slit p x)).deriv
      (fun t ht hn => (gauge_letter_deriv p x ht hn i).deriv.trans (d t ht).deriv.symm) _ hw)
    (mem_slit p x) ?_ hz
  simp [f]
theorem frame_letter {z} (hz : z ∈ slit p x) (w) (i) :
    frame p x z w [i] =
      if x = p i then w else Complex.log ((z - p i)/(x - p i)) := by
  rw [frame, Series.mul_singleton, aug_gauge p x hz, gauge_letter p x hz, aug_exp,
    exp_apply_singleton, Series.smul_apply, residue_singleton]
  by_cases h : x = p i <;> simp [h]
section
open Analytic
theorem pole_transport {s : Set ℂ} (hs : IsOpen s) (f d : ℂ → ℂ)
    (hf : ∀ z ∈ s, HasDerivAt f (d z) z)
    (F : ℂ → Words ℂ α)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F ((d z • coeff p (f z)) * F z) z)
    (φ : C(s, poleDomain p)) (hφ : ∀ z, (φ z : ℂ) = f z)
    {a b : s} (γ : πpath a b) :
    F b = poleHolonomy p .top (γ.map φ) * F a := by
  classical
  let ψ (z : ℂ) := if hz : z ∈ s then φ ⟨z, hz⟩ else φ a
  let g z := (ψ z : ℂ)
  have hg z (hz : z ∈ s) : g z = f z := by simp [g, ψ, hz, hφ]
  have dg z (hz : z ∈ s) : HasDerivAt g (d z) z :=
    (hf z hz).congr_of_eventuallyEq ((hs.eventually_mem hz).mono hg)
  have an : AnalyticOnNhd ℂ g s := DifferentiableOn.analyticOnNhd
    (fun z hz => (dg z hz).differentiableAt.differentiableWithinAt) hs
  have hp z (hz : z ∈ s) : HolAt ψ z :=
    regAt_subtype.mpr (holAt_iff.mpr (an z hz))
  have hplot : plotMap hp = φ := by
    apply ContinuousMap.ext
    rintro ⟨z, hz⟩
    exact dif_pos hz
  rw [← hplot]
  refine horizontal_transport hp hs (poleForm p) F he ?_ γ
  intro z hz
  convert h z hz using 1
  rw [coeff, ← letters_smul]
  congr 2
  funext i
  rw [poleForm_eval p i (hp z hz)]
  change deriv g z / (g z - p i) = _
  rw [(dg z hz).deriv, hg _ hz, div_eq_mul_inv]
theorem gauge_transport (hx : x ∈ poleDomain p)
    {a b : slit p x} (γ : πpath a b) :
    gauge p x b = poleHolonomy p .top (γ.map (.inclusion (slit_subset p x hx))) * gauge p x a :=
  pole_transport p (isOpen_slit p x) id (fun _ => 1)
    (fun z _ => hasDerivAt_id z)
    (gauge p x) (fun _ hz => aug_gauge p x hz)
    (fun _ hz => by rw [one_smul]; exact deriv_gauge p x hx hz)
    _ (fun _ => rfl) γ
end
end OAI.NumberTheory.Transcendence.Curves.Tangent
namespace OAI.NumberTheory.Transcendence.Curves
public abbrev Endpoint (k : Type*) [Field k] := k × kˣ
namespace Endpoint
variable {k k' : Type*} [Field k] [Field k']
open Classical in
public def gap (x : Endpoint k) (a : k) : k :=
  if x.1 = a then x.2 else x.1 - a
theorem gap_eq (x : Endpoint k) : gap x x.1 = x.2 := by simp [gap]
theorem gap_ne (x : Endpoint k) {a : k} (h : x.1 ≠ a) :
    gap x a = x.1 - a := if_neg h
theorem gap_nonzero (x : Endpoint k) (a : k) : gap x a ≠ 0 := by
  unfold gap
  split
  · exact x.2.ne_zero
  · exact sub_ne_zero.mpr ‹_›
public def map (σ : k →+* k') (x : Endpoint k) : Endpoint k' :=
  (σ x.1, Units.map σ.toMonoidHom x.2)
@[simp] theorem fst_map (σ : k →+* k') (x : Endpoint k) :
    (map σ x).1 = σ x.1 := rfl
@[simp] theorem snd_map (σ : k →+* k') (x : Endpoint k) :
    ((map σ x).2 : k') = σ x.2 := rfl
theorem gap_map (σ : k →+* k') (x : Endpoint k) (a : k) :
    gap (map σ x) (σ a) = σ (gap x a) := by
  by_cases h : x.1 = a
  · subst a; rw [gap_eq x]; simpa using gap_eq (map σ x)
  · rw [gap_ne _ (by exact σ.injective.ne h), gap_ne _ h]; simp
end Endpoint
namespace Tangent
open Set Series
variable {α : Type} (p : α ↪ ℂ) (x : Endpoint ℂ)
public structure Anchor where
  z : poleDomain p
  w : ℂ
  slit_mem : (z : ℂ) ∈ slit p x.1
  log_eq : x.1 ∈ poleDomain p ∨ (z : ℂ) - x.1 = Complex.exp w * x.2
public def Anchor.ordinary (hx : x.1 ∈ poleDomain p) : Anchor p x :=
  ⟨⟨_, hx⟩, 0, mem_slit p x.1, .inl hx⟩
public def Anchor.ofLog (z w : ℂ)
    (hz : z ∈ slit p x.1) (he : z - x.1 = Complex.exp w * x.2) :
    Anchor p x :=
  ⟨⟨z, ordinary_of_slit p x.1 hz (sub_ne_zero.mp (by rw [he]; simp))⟩, w, hz, .inr he⟩
public def ray (w : ℂ) := x.1 + Complex.exp w * x.2
theorem ray_sub (w : ℂ) : ray x w - x.1 = Complex.exp w * x.2 := by simp [ray]
theorem ray_ne (w : ℂ) : ray x w ≠ x.1 :=
  sub_ne_zero.mp (by rw [ray_sub]; simp)
theorem continuous_ray : Continuous (ray x) := by unfold ray; fun_prop
theorem deriv_ray (w) : HasDerivAt (ray x) (Complex.exp w * x.2) w :=
  ((Complex.hasDerivAt_exp w).mul_const _).const_add _
public def logDomain : Set ℂ := ray x ⁻¹' slit p x.1
public def rayMap : C(logDomain p x, poleDomain p) where
  toFun w := ⟨ray x w, ordinary_of_slit p x.1 w.prop (ray_ne x w)⟩
  continuous_toFun := Continuous.subtype_mk ((continuous_ray x).comp continuous_subtype_val) _
theorem mem_logDomain_shift {w : ℂ} (hw : w ∈ logDomain p x)
    {r : ℝ} (hr : r ≤ 0) :
    w + r ∈ logDomain p x := by
  have h1 : Real.exp r ≤ 1 := Real.exp_le_one_iff.mpr hr
  have h := starConvex_slit p x.1 (show ray x w ∈ slit p x.1 from hw)
    (sub_nonneg.mpr h1) (Real.exp_pos r).le (sub_add_cancel _ _)
  have he : (1 - Real.exp r) • x.1 + Real.exp r • ray x w = ray x (w + r) := by
    simp [ray, Complex.real_smul, Complex.exp_add]
    ring
  rwa [he] at h
variable [Finite α]
theorem isOpen_logDomain : IsOpen (logDomain p x) :=
  (isOpen_slit p x.1).preimage (continuous_ray x)
theorem connected_logDomain : IsPathConnected (logDomain p x) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_slit p x.1) _ (mem_slit p x.1)
  have hp : 0 < ‖(x.2 : ℂ)‖ := norm_pos_iff.mpr x.2.ne_zero
  let R := Real.log (ε/‖(x.2 : ℂ)‖)
  let s := {w : ℂ | w.re < R}
  have hs : s ⊆ logDomain p x := by
    intro w hw
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, ray_sub, norm_mul, Complex.norm_exp, ← lt_div_iff₀ hp]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mp hw
  have hc : Convex ℝ s := convex_halfSpace_lt Complex.reCLM.isLinear R
  have h0 : ((R : ℂ)-1) ∈ s := by simp [s]
  refine ⟨_, hs h0, fun w hw => ?_⟩
  let a := min (R-w.re-1) 0
  have ha : w+a ∈ s := by
    change (w + (a : ℂ)).re < R
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [show a ≤ R-w.re-1 from min_le_left _ _]
  refine (((hc.isPathConnected ⟨_, h0⟩).joinedIn _ h0 _ ha).mono hs).trans ?_
  have hj : JoinedIn (Iic (0 : ℝ)) a 0 :=
    ((convex_Iic 0).isPathConnected ⟨_, le_refl _⟩).joinedIn _ (min_le_right _ _) _ (le_refl (0:ℝ))
  have h := hj.map (f := fun t => w + t) (by fun_prop)
  rw [Complex.ofReal_zero, add_zero] at h
  exact h.mono (image_subset_iff.mpr (fun _ ht => mem_logDomain_shift p x hw ht))
theorem ray_transport {a b : logDomain p x} (γ : πpath a b) :
    frame p x.1 (ray x b) b =
      poleHolonomy p .top (γ.map (rayMap p x)) * frame p x.1 (ray x a) a :=
  pole_transport p (isOpen_logDomain p x) (ray x) (fun z => Complex.exp z * x.2)
    (fun z _ => deriv_ray x z) (fun w => frame p x.1 (ray x w) w)
    (fun z hz => aug_frame p x.1 hz z)
    (fun z hz => deriv_frame p x.1 (z := ray x) (t := z) (w := id)
      hz (ray_ne x z) (deriv_ray x z) (by
      rw [ray_sub, div_self (by simp)]
      exact hasDerivAt_id z))
    (rayMap p x) (fun _ => rfl) γ
public instance : Nonempty (Anchor p x) := by
  obtain ⟨w, hw⟩ := (connected_logDomain p x).nonempty
  exact ⟨Anchor.ofLog p x _ _ hw (ray_sub x w)⟩
namespace Anchor
variable {p x}
public def hol (a : Anchor p x) : Words ℂ α := frame p x.1 a.z a.w
@[simp] theorem aug_hol (a : Anchor p x) : aug a.hol = 1 :=
  aug_frame p x.1 a.slit_mem _
theorem unit (a : Anchor p x) : IsUnit a.hol :=
  Series.isUnit_iff.mpr (by simp)
@[simp] theorem hol_ordinary (hx : x.1 ∈ poleDomain p) :
    (ordinary p x hx).hol = 1 := by
  simp [hol, frame_eq_gauge p x.1 hx, ordinary]
theorem exp_single (a : Anchor p x) (i) :
    Complex.exp (a.hol [i]) = ((a.z : ℂ) - p i) / Endpoint.gap x (p i) := by
  rw [hol, frame_letter p x.1 a.slit_mem]
  split
  · next hi =>
      have he := a.log_eq.resolve_left (fun h => h ⟨i, hi.symm⟩)
      rw [← hi, Endpoint.gap_eq, he, mul_div_cancel_right₀ _ x.2.ne_zero]
  · next hi =>
      rw [Endpoint.gap_ne x hi, Complex.exp_log (Complex.slitPlane_ne_zero (a.slit_mem i hi))]
theorem transport (a b : Anchor p x) :
    ∃ γ : πpath a.z b.z, b.hol = poleHolonomy p .top γ * a.hol := by
  by_cases hx : x.1 ∈ poleDomain p
  · have := isPathConnected_iff_pathConnectedSpace.mp (connected_slit p x.1)
    let t (a : Anchor p x) : slit p x.1 := ⟨a.z, a.slit_mem⟩
    let γ : πpath (t a) (t b) := .mk (PathConnectedSpace.somePath _ _)
    refine ⟨γ.map (.inclusion (slit_subset p x.1 hx)), ?_⟩
    simp only [hol, frame_eq_gauge p x.1 hx]
    exact gauge_transport p x.1 hx γ
  · have := isPathConnected_iff_pathConnectedSpace.mp (connected_logDomain p x)
    have he (a : Anchor p x) : (a.z : ℂ) = ray x a.w :=
      by rw [ray, ← a.log_eq.resolve_left hx, add_sub_cancel]
    let t (a : Anchor p x) : logDomain p x :=
      ⟨a.w, show ray x a.w ∈ slit p x.1 by rw [← he]; exact a.slit_mem⟩
    let γ : πpath (t a) (t b) := .mk (PathConnectedSpace.somePath _ _)
    simp only [hol]
    rw [he, he]
    have he' (a : Anchor p x) : a.z = rayMap p x (t a) := Subtype.ext (he a)
    rw [he', he']
    exact ⟨_, ray_transport p x γ⟩
end Anchor
end Tangent
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Traverse ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Set Series Topology Filter Tangent
variable {α : Type} [Finite α]
public def IsTraverse (p : α ↪ ℂ) (x y : Endpoint ℂ) (V : Words ℂ α) : Prop :=
  ∃ (a : Anchor p x) (b : Anchor p y) (γ : πpath a.z b.z),
    b.hol * V = poleHolonomy p .top γ * a.hol
namespace IsTraverse
variable {p : α ↪ ℂ} {x y z : Endpoint ℂ} {V W : Words ℂ α}
theorem at_anchors (h : IsTraverse p x y V) (a : Anchor p x) (b : Anchor p y) :
    ∃ γ : πpath a.z b.z, b.hol * V = poleHolonomy p .top γ * a.hol := by
  obtain ⟨a', b', γ, e⟩ := h
  obtain ⟨α, hα⟩ := a.transport a'
  obtain ⟨β, hβ⟩ := b'.transport b
  refine ⟨(α.trans γ).trans β, ?_⟩
  rw [hβ, mul_assoc, e, hα]
  simp [poleHolonomy, holonomy_trans, mul_assoc]
theorem aug (h : IsTraverse p x y V) : Series.aug V = 1 := by
  obtain ⟨a, b, γ, e⟩ := h
  simpa [poleHolonomy] using congrArg Series.aug e
theorem unit (h : IsTraverse p x y V) : IsUnit V :=
  Series.isUnit_iff.mpr (by simp [h.aug])
theorem mul (h : IsTraverse p y z W) (k : IsTraverse p x y V) :
    IsTraverse p x z (W * V) := by
  obtain ⟨b, c, β, e⟩ := h
  inhabit Anchor p x
  obtain ⟨α, g⟩ := k.at_anchors default b
  refine ⟨_, c, α.trans β, ?_⟩
  rw [← mul_assoc, e, mul_assoc, g]
  rw [poleHolonomy, poleHolonomy, poleHolonomy, holonomy_trans, mul_assoc]
theorem refl (p : α ↪ ℂ) (x : Endpoint ℂ) : IsTraverse p x x 1 := by
  inhabit Anchor p x
  exact ⟨default, default, .refl _, by simp [poleHolonomy]⟩
theorem inverse (h : IsTraverse p x y V) : IsTraverse p y x (Ring.inverse V) := by
  have hu := h.unit
  obtain ⟨a, b, γ, e⟩ := h
  refine ⟨b, a, γ.symm, hu.mul_right_cancel ?_⟩
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one, mul_assoc, e, ← mul_assoc]
  simp [poleHolonomy, ← holonomy_trans]
theorem anchors_iff (a : Anchor p x) (b : Anchor p y) :
    IsTraverse p x y V ↔
      ∃ γ : πpath a.z b.z, V = Ring.inverse b.hol * poleHolonomy p .top γ * a.hol := by
  constructor
  · intro h
    obtain ⟨γ, e⟩ := h.at_anchors a b
    exact ⟨γ, by rw [mul_assoc, ← e, ← mul_assoc, Ring.inverse_mul_cancel _ b.unit, one_mul]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨a, b, γ, by rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ b.unit, one_mul]⟩
theorem ordinary_iff (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p) :
    IsTraverse p x y V ↔
      ∃ γ : πpath (⟨x.1, hx⟩ : poleDomain p) ⟨y.1, hy⟩, poleHolonomy p .top γ = V := by
  rw [anchors_iff (.ordinary p x hx) (.ordinary p y hy)]
  simp only [Anchor.hol_ordinary, Ring.inverse_one, one_mul, mul_one]
  exact exists_congr (fun _ => eq_comm)
theorem exists_traverse (p : α ↪ ℂ) (x y : Endpoint ℂ) :
    ∃ V, IsTraverse p x y V := by
  inhabit Anchor p x
  inhabit Anchor p y
  exact ⟨_, (anchors_iff default default).mpr ⟨.mk (PathConnectedSpace.somePath _ _), rfl⟩⟩
theorem of_anchors (a : Anchor p x) (b : Anchor p y) (he : a.z = b.z)
    (h : b.hol * V = a.hol) : IsTraverse p x y V := by
  refine ⟨a, b, (.refl b.z : πpath b.z b.z).cast he rfl, ?_⟩
  have h1 {u v : poleDomain p} (e : u = v) :
      poleHolonomy p .top ((.refl v : πpath v v).cast e rfl) = 1 := by
    subst v; simp [poleHolonomy]
  rw [h1, one_mul, h]
theorem anchor (a : Anchor p x) (he : (a.z : ℂ) = y.1) : IsTraverse p x y a.hol :=
  of_anchors a (.ordinary p y (he ▸ a.z.property)) (Subtype.ext he) (by simp)
theorem change_direction (p : α ↪ ℂ) (x y : Endpoint ℂ) (h : x.1 = y.1)
    (d : ℂ) (he : (y.2 : ℂ) = Complex.exp d * x.2) :
    IsTraverse p x y (exp (d • residue p x.1)) := by
  inhabit Anchor p y
  let b : Anchor p y := default
  let a : Anchor p x := ⟨b.z, b.w+d, by rw [h]; exact b.slit_mem, by
    rw [h, Complex.exp_add, mul_assoc, ← he]
    exact b.log_eq⟩
  exact of_anchors a b rfl (by simp [Anchor.hol, a, h, frame_add])
theorem inertia (p : α ↪ ℂ) (x : Endpoint ℂ) (i : α) (hx : x.1 = p i) :
    IsTraverse p x x (exp (tatePeriod • X i)) := by
  rw [← residue_eq_X p x.1 i hx]
  exact change_direction _ _ _ rfl _ (by rw [tatePeriod, Complex.exp_two_pi_mul_I, one_mul])
theorem exp_single (h : IsTraverse p x y V) (i) :
    Complex.exp (V [i]) = Endpoint.gap y (p i) / Endpoint.gap x (p i) := by
  have hv := h.aug
  obtain ⟨a, b, γ, e⟩ := h
  have ee := congrArg (fun f : Words ℂ α => f [i]) e
  simp only [Series.mul_singleton, a.aug_hol, b.aug_hol, hv, poleHolonomy,
    aug_holonomy, mul_one, one_mul] at ee
  rw [holonomy_apply _ _ (by simp)] at ee
  simp only [List.map_cons, List.map_nil] at ee
  rw [eq_sub_of_add_eq ee, Complex.exp_sub, Complex.exp_add,
    exp_single_pole, a.exp_single, b.exp_single]
  have ha := sub_ne_zero.mpr (ne_pole p a.z i)
  have hb := sub_ne_zero.mpr (ne_pole p b.z i)
  have hx := Endpoint.gap_nonzero x (p i)
  have hy := Endpoint.gap_nonzero y (p i)
  field_simp
end IsTraverse
namespace IsShuffle
section
variable {β : Type*}
theorem of_poly {P : Words (Polynomial ℂ) β}
    (h : {z | IsShuffle (Series.map (Polynomial.evalRingHom z) P)}.Infinite)
    (z : ℂ) :
    IsShuffle (Series.map (Polynomial.evalRingHom z) P) := by
  have hP : IsShuffle P := by
    constructor
    · refine Polynomial.eq_of_infinite_eval_eq _ _ (h.mono ?_)
      intro t ht
      change IsShuffle _ at ht
      simpa using ht.nil
    · intro u v
      refine Polynomial.eq_of_infinite_eval_eq _ _ (h.mono ?_)
      intro t ht
      change IsShuffle _ at ht
      let φ := Polynomial.evalRingHom t
      change φ _ = φ _
      rw [map_shuffleSum, map_mul]
      simp_rw [← map_apply]
      exact ht.shuffle u v
  have e : (Series.map (Polynomial.evalRingHom z) P).get =
      fun l => (Polynomial.evalRingHom z) (P l) :=
    funext (map_apply _ P)
  rw [e]
  exact hP.map _
theorem of_tendsto {T : Type*} {p : Filter T} [p.NeBot] {f : T → Words ℂ β} {g}
    (hf : Tendsto f p (𝓝 g)) (h : ∀ᶠ t in p, IsShuffle (f t)) :
    IsShuffle g := by
  have he := Series.tendsto_iff.mp hf
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (he []) tendsto_const_nhds
    (h.mono (fun _ ht => ht.nil)), fun u v => ?_⟩
  have hs : Tendsto (fun t => shuffleSum (f t) u v) p (𝓝 (shuffleSum g u v)) := by
    unfold shuffleSum
    induction shuffles u v with
    | nil => exact tendsto_const_nhds
    | cons a _ ih =>
      simpa only [List.map_cons, List.sum_cons] using (he a).add ih
  exact tendsto_nhds_unique_of_eventuallyEq hs ((he u).mul (he v))
    (h.mono (fun _ ht => ht.shuffle u v))
end
end IsShuffle
namespace Series
theorem tendsto_inverse_of_aug_one {β R T : Type*} {b : Bound}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {p : Filter T} {f : T → Series R β b} {g}
    (hf : Tendsto f p (𝓝 g)) (ha : ∀ᶠ t in p, aug (f t) = 1) (hg : aug g = 1) :
    Tendsto (fun t => Ring.inverse (f t)) p (𝓝 (Ring.inverse g)) := by
  have hc : ContinuousOn (Ring.inverse : Series R β b → _) {v | aug v = 1} :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_inverse_of_aug_one continuous_subtype_val (fun v => v.prop))
  exact (hc g hg).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hf, ha⟩)
end Series
namespace IsTraverse
variable {p : α ↪ ℂ} {x y : Endpoint ℂ} {V : Words ℂ α}
private theorem trim_shuffle (h : IsTraverse p x y V) (z v : ℂ)
    (hz : z ∈ slit p x.1) (hv : v ∈ slit p y.1)
    (hi : {w | z-x.1 = Complex.exp w * x.2 ∧ v-y.1 = Complex.exp w * y.2}.Infinite) :
    IsShuffle (gauge p y.1 v * V * Ring.inverse (gauge p x.1 z) : Words ℂ α) := by
  let P : Words (Polynomial ℂ) α :=
    Series.map Polynomial.C (gauge p y.1 v) * expPoly (residue p y.1) *
      Series.map Polynomial.C V * expPoly (-residue p x.1) *
      Series.map Polynomial.C (Ring.inverse (gauge p x.1 z))
  have hi' : {w | IsShuffle (Series.map (Polynomial.evalRingHom w) P)}.Infinite := by
    apply hi.mono
    rintro w ⟨hx, hy⟩
    obtain ⟨γ, e⟩ := h.at_anchors (.ofLog p x z w hz hx) (.ofLog p y v w hv hy)
    change frame p y.1 v w * V = _ * frame p x.1 z w at e
    have he : Series.map (Polynomial.evalRingHom w) P = poleHolonomy p .top γ := by
      simp only [P, map_mul, eval_map_C, eval_expPoly, smul_neg]
      unfold frame at e
      rw [e]
      have hu : IsUnit (Tangent.gauge p x.1 z) :=
        Series.isUnit_iff.mpr (by rw [aug_gauge p x.1 hz]; exact isUnit_one)
      rw [← mul_assoc _ _ (exp _), mul_assoc _ (exp _) (exp _),
        ← exp_add (Commute.refl (w • residue p x.1)).neg_right, add_neg_cancel, exp_zero, mul_one,
        mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    rw [mem_ofPred, he]
    exact holonomy_shuffle ..
  simpa [P, eval_map_C] using IsShuffle.of_poly hi' 0
theorem shuffle (h : IsTraverse p x y V) : IsShuffle V := by
  let L := 𝓝[≠] (0 : ℂ)
  let z (x : Endpoint ℂ) (t : ℂ) := x.1 + t * x.2
  let g (x : Endpoint ℂ) (t : ℂ) := Tangent.gauge p x.1 (z x t)
  have hz (x) : Tendsto (z x) L (𝓝 x.1) := by
    have hc : Continuous (z x) := by unfold z; fun_prop
    simpa [z] using (hc.tendsto 0).mono_left (show L ≤ _ from nhdsWithin_le_nhds)
  have hs (x) : ∀ᶠ t in L, z x t ∈ slit p x.1 :=
    (hz x).eventually ((isOpen_slit p _).eventually_mem (mem_slit p _))
  have hg (x) : Tendsto (g x) L (𝓝 1) := by
    rw [← gauge_center p x.1]
    exact Series.tendsto_iff.mpr fun l =>
      (analytic_gauge p _ l _ (mem_slit p _)).continuousAt.tendsto.comp (hz x)
  have hf : Tendsto (fun t => g y t * V * Ring.inverse (g x t)) L (𝓝 V) := by
    simpa using ((hg y).mul_const V).mul (tendsto_inverse_of_aug_one (hg x)
      ((hs x).mono fun _ => aug_gauge p x.1) (by simp))
  apply IsShuffle.of_tendsto hf
  have ht : ∀ᶠ t in L, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hs x, hs y, ht] with t hx hy h0
  apply trim_shuffle h (z x t) (z y t) hx hy
  let d (n : ℕ) := Complex.log t + n * tatePeriod
  have hd : Function.Injective d := fun _ _ he =>
    Nat.cast_injective (mul_right_cancel₀ tatePeriod_ne_zero (add_left_cancel he))
  apply (Set.infinite_range_of_injective hd).mono
  rintro _ ⟨n, rfl⟩
  have he : Complex.exp (d n) = t := by
    unfold d
    rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_nat_mul,
      tatePeriod, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  simp [z, he]
theorem antipode (h : IsTraverse p x y V) : IsTraverse p y x (Series.antipode V) :=
  h.shuffle.inverse_eq_antipode ▸ h.inverse
end IsTraverse
public def PathRat (p : α ↪ ℂ) (x y : Endpoint ℂ) (n : ℕ) :
    Submodule ℚ (TWords ℂ α n) :=
  Submodule.span ℚ (trunc (Bound.le_top _) '' {V | IsTraverse p x y V})
theorem IsTraverse.mem {p : α ↪ ℂ} {x y : Endpoint ℂ} {V}
    (h : IsTraverse p x y V) (n : ℕ) :
    trunc (Bound.le_top _) V ∈ PathRat p x y n :=
  Submodule.subset_span ⟨V, h, rfl⟩
namespace PathRat
variable {p : α ↪ ℂ} {x y z : Endpoint ℂ} {n : ℕ} {v : TWords ℂ α n}
theorem le_iff {W : Submodule ℚ (TWords ℂ α n)} :
    PathRat p x y n ≤ W ↔
      ∀ V, IsTraverse p x y V → trunc (Bound.le_top _) V ∈ W := by
  rw [PathRat, Submodule.span_le]
  exact Set.image_subset_iff
theorem induction {P : TWords ℂ α n → Prop}
    (traverse : ∀ V, IsTraverse p x y V → P (trunc (Bound.le_top _) V))
    (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : ℚ) a, P a → P (r • a))
    (hv : v ∈ PathRat p x y n) : P v := by
  let W : Submodule ℚ (TWords ℂ α n) :=
    { carrier := {a | P a}, zero_mem' := zero,
      add_mem' := add _ _, smul_mem' := fun _ _ h => smul _ _ h }
  exact (le_iff (W := W)).mpr traverse hv
theorem mul_mem {w : TWords ℂ α n}
    (hw : w ∈ PathRat p y z n) (hv : v ∈ PathRat p x y n) :
    w * v ∈ PathRat p x z n := by
  refine PathRat.induction (P := fun w => w * v ∈ PathRat p x z n) ?_ ?_ ?_ ?_ hw
  · intro W hW
    refine PathRat.induction (P := fun v => trunc (Bound.le_top _) W * v ∈ PathRat p x z n) ?_ ?_ ?_ ?_ hv
    · intro V hV
      rw [← map_mul]
      exact (hW.mul hV).mem n
    · simp
    · intro _ _ ha hb; rw [mul_add]; exact add_mem ha hb
    · intro r _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  · simp
  · intro _ _ ha hb; rw [add_mul]; exact add_mem ha hb
  · intro r _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
theorem one_mem (p : α ↪ ℂ) (x : Endpoint ℂ) (n) :
    (1 : TWords ℂ α n) ∈ PathRat p x x n := by
  simpa using (IsTraverse.refl p x).mem n
theorem antipode_mem (h : v ∈ PathRat p x y n) :
    antipode v ∈ PathRat p y x n := by
  refine PathRat.induction (P := fun v => antipode v ∈ PathRat p y x n) ?_ ?_ ?_ ?_ h
  · intro V hV
    rw [← trunc_antipode]
    exact hV.antipode.mem n
  · simp
  · intro _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro r _ ha; rw [map_rat_smul]; exact Submodule.smul_mem _ _ ha
theorem trunc_eq {m : ℕ} (h : Bound.fin n ≤ .fin m) :
    (PathRat p x y m).map ((trunc h).toLinearMap.restrictScalars ℚ) = PathRat p x y n := by
  rw [PathRat, Submodule.map_span, Set.image_image, PathRat]
  congr 2
  exact funext fun _ => trunc_trunc h (Bound.le_top _) _
theorem trunc_mem {m : ℕ} (h : Bound.fin m ≤ .fin n)
    (hv : v ∈ PathRat p x y n) :
    trunc h v ∈ PathRat p x y m := by
  rw [← trunc_eq h]
  exact ⟨v, hv, rfl⟩
public def loops (p : α ↪ ℂ) (x : Endpoint ℂ) (n : ℕ) : Subalgebra ℚ (TWords ℂ α n) :=
  Submodule.toSubalgebra (PathRat p x x n) (one_mem p x n) (fun _ _ => mul_mem)
@[simp] theorem mem_loops : v ∈ loops p x n ↔ v ∈ PathRat p x x n := Iff.rfl
theorem log_mem (h : v ∈ PathRat p x x n) (hv : aug v = 1) :
    log v ∈ PathRat p x x n := by
  rw [Series.log, univariate_fin, pos_of_aug_one hv]
  apply Submodule.sum_mem
  intro i _
  change (algebraMap ℚ ℂ _ • _) ∈ _
  rw [algebraMap_smul]
  exact (loops p x n).toSubmodule.smul_mem _ (pow_mem (sub_mem (mem_loops.mpr h) (loops p x n).one_mem) _)
theorem exp_mem (h : v ∈ PathRat p x x n) (hv : aug v = 0) :
    exp v ∈ PathRat p x x n := by
  rw [Series.exp, univariate_fin, pos_of_aug_zero hv]
  apply Submodule.sum_mem
  intro i _
  change (algebraMap ℚ ℂ _ • _) ∈ _
  rw [algebraMap_smul]
  exact (loops p x n).toSubmodule.smul_mem _ (pow_mem (mem_loops.mpr h) _)
theorem inertia_mem (p : α ↪ ℂ) (x : Endpoint ℂ) (n : ℕ) (i) (hx : x.1 = p i) :
    (tatePeriod • X i : TWords ℂ α n) ∈ PathRat p x x n := by
  have h := (IsTraverse.inertia p x i hx).mem n
  rw [trunc_exp, map_smul, trunc_X] at h
  simpa using log_mem h (by simp)
theorem inverse_mem (h : v ∈ PathRat p x y n) (hv : aug v = 1) :
    Ring.inverse v ∈ PathRat p y x n := by
  obtain ⟨W, hW⟩ := IsTraverse.exists_traverse p y x
  let w : TWords ℂ α n := trunc (Bound.le_top _) W
  have hw : w ∈ PathRat p y x n := hW.mem n
  have e : aug (w * v) = 1 := by simp [w, hv, hW.aug]
  have hu := log_mem (mul_mem hw h) e
  have hm := mul_mem (exp_mem (neg_mem hu) (by simp)) hw
  have he : exp (-log (w * v)) * w = Ring.inverse v := by
    have h1 : IsUnit v := Series.isUnit_iff.mpr (by simp [hv])
    have h2 : IsUnit (w * v) := Series.isUnit_iff.mpr (by simp [e])
    apply h1.mul_right_cancel
    rw [mul_assoc, ← inverse_exp, exp_log e, Ring.inverse_mul_cancel _ h1,
      Ring.inverse_mul_cancel _ h2]
  rwa [he] at hm
theorem ordinary (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p) (n) :
    PathRat p x y n = ordinaryRat p ⟨x.1, hx⟩ ⟨y.1, hy⟩ n := by
  unfold PathRat ordinaryRat
  congr 1
  ext
  simp [IsTraverse.ordinary_iff hx hy, poleHolonomy]
theorem at_anchors (a : Anchor p x) (b : Anchor p y) (n) :
    PathRat p x y n = Submodule.span ℚ (range (fun γ : πpath a.z b.z =>
      trunc (Bound.le_top _) (Ring.inverse b.hol) * poleHolonomy p (.fin n) γ *
        trunc (Bound.le_top _) a.hol)) := by
  unfold PathRat
  congr 1
  ext
  simp [IsTraverse.anchors_iff a b, poleHolonomy]
end PathRat
open MixedTate
variable [DecidableEq α]
theorem exists_pathMatrix [FreeLine] (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) :
    ∃ P, IsWordMatrix (PathRat p x y n) P := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Anchor p x))
  obtain ⟨b⟩ := (inferInstance : Nonempty (Anchor p y))
  rw [PathRat.at_anchors a b n]
  exact exists_adjusted_matrix p _ _ _ _ (by simp) (by simp)
open Classical in
public def pathMatrix (p : α ↪ ℂ) (x y : Endpoint ℂ) (n : ℕ) : TMatrix (Word α n) where
  deg w := w.val.length
  P := if h : ∃ P, IsWordMatrix (PathRat p x y n) P then h.choose.P
    else gradeUnit (fun w => w.val.length) tatePeriodUnit
  triangular := by
    split
    · next h =>
        rw [← funext h.choose_spec.deg]
        exact h.choose.triangular
    · exact TriDeg.grade tatePeriodUnit
@[simp] theorem pathMatrix_deg (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) (w) :
    (pathMatrix p x y n).deg w = w.val.length := rfl
theorem pathMatrix_spec [FreeLine] (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) :
    IsWordMatrix (PathRat p x y n) (pathMatrix p x y n) := by
  have h := exists_pathMatrix p x y n
  have he : pathMatrix p x y n = h.choose := by
    exact TMatrix.ext (funext h.choose_spec.deg).symm (dif_pos h)
  rw [he]
  exact h.choose_spec
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Affine ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Tangent Analytic Series
public def poleAffine {k : Type*} [Field k] (c : kˣ) (d : k) (x : Endpoint k) : Endpoint k :=
  (c * x.1 + d, c * x.2)
namespace Tangent
variable {α β : Type} {p : α ↪ ℂ} {q : β ↪ ℂ} {j : β → α} {c : ℂˣ} {d : ℂ}
  (h : ∀ i, q i = c * p (j i) + d)
include h
theorem affine_mem {z} (hz : z ∈ poleDomain p) :
    (c : ℂ) * z + d ∈ poleDomain q := by
  rw [mem_poleDomain] at hz ⊢
  intro i
  rw [h]
  exact fun he => hz _ (mul_left_cancel₀ c.ne_zero (add_right_cancel he))
public def affineMap (h : ∀ i, q i = c * p (j i) + d) :
    C(poleDomain p, poleDomain q) where
  toFun z := ⟨c * (z:ℂ) + d, affine_mem h z.prop⟩
  continuous_toFun := by fun_prop
theorem hol_affineMap (z) : HolAt (affineMap h) z :=
  regAt_subtype.mpr ((regAt_const.mul regAt_subtype_val).add regAt_const)
theorem poleForm_affine (i) :
    OneForm.pull _ (hol_affineMap h) (poleForm q i) = poleForm p (j i) := by
  apply OneForm.ext; intro f z hf
  rw [OneForm.pull_eval _ _ _ hf, poleForm_eval _ _ hf,
    poleForm_eval _ _ ((hol_affineMap h _).comp hf)]
  let g (z) := (f z : ℂ)
  change deriv (fun z => c * g z + d) z / (c * g z + d - q i) = _
  have dg : DifferentiableAt ℂ g z :=
    (regAt_subtype_val.comp hf).analyticAt.differentiableAt
  rw [h, add_sub_add_right_eq_sub, ← mul_sub, deriv_add_const, deriv_const_mul _ dg,
    mul_div_mul_left _ _ c.ne_zero]
theorem affine_slit {x z} (hz : z ∈ slit p x) :
    (c : ℂ) * z + d ∈ slit q (c * x + d) := by
  intro i hi
  have hi' : x ≠ p (j i) := fun he => hi (by rw [he, h])
  rw [h, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub,
    mul_div_mul_left _ _ c.ne_zero]
  exact hz _ hi'
theorem affine_scaled (x z) :
    scaled q (c * x + d) (c * z + d) = relabel j (scaled p x z) := by
  rw [scaled, scaled, relabel_letters]
  congr 1
  funext i
  simp [h, c.ne_zero, ← mul_sub, mul_div_mul_left _ _ c.ne_zero]
theorem affine_residue (x) :
    residue q (c * x + d) = relabel j (residue p x) := affine_scaled h x x
variable [Finite α] [Finite β]
theorem affine_poleHolonomy {x y : poleDomain p} (γ : πpath x y) (b : Bound) :
    poleHolonomy q b (γ.map (affineMap h)) = relabel j (poleHolonomy p b γ) := by
  unfold poleHolonomy
  rw [holonomy_map _ _ _ _ (hol_affineMap h)]
  simp_rw [poleForm_affine h]
  refine Series.ext fun l hl => ?_
  rw [holonomy_apply _ _ hl, relabel_apply, holonomy_apply _ _ (by simpa),
    List.map_map]
  rfl
theorem affine_gauge {x z} (hz : z ∈ slit p x) :
    gauge q (c * x + d) (c * z + d) = relabel j (gauge p x z) := by
  let A z := relabel j (scaled p x z)
  have h₁ : IsLogGauge (slit p x) x A (fun z => relabel j (gauge p x z)) :=
    { analytic l := by simp_rw [relabel_apply]; exact analytic_gauge p x _
      center := by simp
      eqn z hz hn := by
        simpa [A] using ((gauge_spec p x).eqn z hz hn).relabel j }
  have h₂ : IsLogGauge (slit p x) x A
      (fun z => gauge q (c * x + d) (c * z + d)) := by
    constructor
    · exact fun l z hz =>
        (analytic_gauge q _ l _ (affine_slit h hz)).comp
          (f := fun z => c * z + d)
          ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
    · simp
    · intro z hz hn
      have he : (c : ℂ) * z + d ≠ c * x + d := by simp [c.ne_zero, hn]
      have ds : HasDerivAt (fun z => c * z + d) (c : ℂ) z := by
        simpa using ((hasDerivAt_id' z).const_mul (c:ℂ)).add_const d
      have g := ((gauge_spec q _).eqn _ (affine_slit h hz) he).comp
        (a := fun z => c * z + d) ds
      rw [add_sub_add_right_eq_sub, ← mul_sub, mul_inv, smul_smul, mul_inv_cancel_left₀ c.ne_zero,
        affine_scaled h, affine_scaled h] at g
      exact g
  exact h₂.unique (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => by simp [A]) h₁ hz
theorem affine_frame {x z} (hz : z ∈ slit p x) (w) :
    frame q (c * x + d) (c * z + d) w = relabel j (frame p x z w) := by
  simp [frame, affine_gauge h hz, affine_residue h]
end Tangent
section
variable {α β : Type} [Finite α] [Finite β] {p : α ↪ ℂ} {q : β ↪ ℂ}
  {x y : Endpoint ℂ}
theorem IsTraverse.affine {V} (hv : IsTraverse p x y V)
    (j : β → α) (c : ℂˣ) (d : ℂ) (h : ∀ i, q i = c * p (j i) + d) :
    IsTraverse q (poleAffine c d x) (poleAffine c d y) (relabel j V) := by
  let f {x} (a : Anchor p x) : Anchor q (poleAffine c d x) :=
    ⟨affineMap h a.z, a.w, affine_slit h a.slit_mem, by
      rcases a.log_eq with hx|he
      · left; exact affine_mem h hx
      · right
        change c * (a.z:ℂ) + d - (c * x.1 + d) = Complex.exp a.w * ((c:ℂ) * x.2)
        rw [add_sub_add_right_eq_sub, ← mul_sub, he]
        ring⟩
  have hf {x} (a : Anchor p x) : (f a).hol = relabel j a.hol :=
    affine_frame h a.slit_mem _
  obtain ⟨a, b, γ, e⟩ := hv
  refine ⟨f a, f b, γ.map (affineMap h), ?_⟩
  rw [hf, hf, affine_poleHolonomy, ← map_mul, ← map_mul, e]
theorem PathRat.affine_mem {n v} (hv : v ∈ PathRat p x y n)
    (j : β → α) (c : ℂˣ) (d : ℂ) (h : ∀ i, q i = c * p (j i) + d) :
    relabel j v ∈ PathRat q (poleAffine c d x) (poleAffine c d y) n := by
  refine PathRat.induction (P := fun v => relabel j v ∈ PathRat q (poleAffine c d x) (poleAffine c d y) n) ?_ ?_ ?_ ?_ hv
  · intro V hV
    rw [← trunc_relabel]
    exact (hV.affine j c d h).mem _
  · simp
  · intro _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro r _ ha; rw [map_rat_smul]; exact Submodule.smul_mem _ _ ha
theorem PathRat.relabel_mem {n v} (hv : v ∈ PathRat p x y n)
    (j : β → α) (h : ∀ i, q i = p (j i)) :
    relabel j v ∈ PathRat q x y n := by
  simpa [poleAffine] using PathRat.affine_mem (q := q) hv j 1 0 (by simp [h])
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.RSys ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Vertex
open Groups Matrix Arith.Local
variable {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable (V : Vertex K ι)
public def galC (p : Nat.Primes) : GK K →* GL ι ℂ :=
  (GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p))).comp V.gal
lemma galC_apply (p : Nat.Primes) (σ : GK K) :
    V.galC p σ =
      GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p)) (V.gal σ) := rfl
public def sys (S : Set Nat.Primes) : RSys qbar (↥S × ↥(GK K)) ι where
  P := V.P
  T i := V.galC i.1 i.2
@[simp]
lemma sys_P (S : Set Nat.Primes) :
    (V.sys S).P = V.P := rfl
@[simp]
lemma sys_T (S : Set Nat.Primes) (i : ↥S × ↥(GK K)) :
    (V.sys S).T i = V.galC i.1 i.2 := rfl
lemma baseChange_sys {S T : Set Nat.Primes} (h : K ≤ L) (hS : T ⊆ S) :
    (V.baseChange h).sys T =
      (V.sys S).restrict qbar
        (Prod.map (Set.inclusion hS) (Subgroup.inclusion (GK_antitone h))) := rfl
@[simp]
lemma baseChange_galC (h : K ≤ L) (p : Nat.Primes) (σ : GK L) :
    (V.baseChange h).galC p σ = V.galC p (Subgroup.inclusion (GK_antitone h) σ) :=
  rfl
@[simp]
lemma unit_galC (p : Nat.Primes) (σ : GK K) : (unit K ι).galC p σ = 1 :=
  by rw [galC_apply, unit_gal, map_one]
lemma unit_sys (S : Set Nat.Primes) :
    (unit K ι).sys S = RSys.trivialSys qbar (↥S × ↥(GK K)) ι :=
  RSys.ext rfl (funext fun _ => unit_galC _ _)
@[simp]
lemma reindex_galC (e : ι ≃ J) (p : Nat.Primes) (σ : GK K) :
    (V.reindex e).galC p σ = glReindex e (V.galC p σ) := rfl
lemma reindex_sys (e : ι ≃ J) (S : Set Nat.Primes) :
    (V.reindex e).sys S = (V.sys S).reindex e := rfl
@[simp]
lemma sum_galC (W : Vertex K J) (p : Nat.Primes) (σ : GK K) :
    (V.sum W).galC p σ = glSum (V.galC p σ, W.galC p σ) :=
  map_glSum _ _ _
lemma sum_sys (W : Vertex K J) (S : Set Nat.Primes) :
    (V.sum W).sys S = (V.sys S).sum (W.sys S) :=
  RSys.ext rfl (funext fun _ => sum_galC _ _ _ _)
@[simp]
lemma copies_galC (p : Nat.Primes) (σ : GK K) :
    (V.copies J).galC p σ = glCopies J (V.galC p σ) :=
  map_glCopies _ _ _
@[simp]
lemma sigma_galC {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]
    (W : ∀ i, Vertex K (δ i)) (p : Nat.Primes) (σ : GK K) :
    (sigma W).galC p σ = glBlock (fun i => (W i).galC p σ) :=
  map_glBlock _ _
end OAI.NumberTheory.Transcendence.Drive.Vertex
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Frame ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open KaehlerDifferential Groups Matrix Drive
public structure PathFrame (K : IntermediateField ℚ ℂ) (A : Type)
    [CommRing A] [Algebra K A] (α : Type) where
  x : Sol (RingHom.id K) A
  y : Sol (RingHom.id K) A
  b : PathBasis (Sol (algebraMap K ℂ) A) α
  ω : α → Ω[A⁄K]
  basis : IsFormBasis ω
variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {A : Type} [CommRing A] [Algebra K A] {α : Type}
namespace PathFrame
variable (F : PathFrame K A α)
public abbrev xc : Sol (algebraMap K ℂ) A := F.x.extend (algebraMap K ℂ)
public abbrev yc : Sol (algebraMap K ℂ) A := F.y.extend (algebraMap K ℂ)
variable [Finite α] [DecidableEq α]
public def vertex (j : ℕ) : Vertex K (Word α j) where
  P := F.b.compGL F.ω j F.xc F.yc
  gal := F.b.gal j F.x F.y
public abbrev sys (j : ℕ) (S : Set Nat.Primes) : RSys qbar (↥S × ↥(GK K)) (Word α j) :=
  (F.vertex j).sys S
theorem vertex_P (j : ℕ) :
    (F.vertex j).P = F.b.compGL F.ω j F.xc F.yc := rfl
theorem vertex_gal (j : ℕ) :
    (F.vertex j).gal = F.b.gal j F.x F.y := rfl
end PathFrame
public inductive PathLetter (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) :
    RSys.Pred qbar (↥S × ↥(GK K)) where
  | sys {A : Type} [CommRing A] [Algebra K A] [SmoothCurve K A] {α : Type}
      [Finite α] [DecidableEq α] (F : PathFrame K A α) (j : ℕ) :
      PathLetter K S (F.sys j S)
public abbrev PathGenerated : RSys.Pred qbar (↥S × ↥(GK K)) :=
  RSys.Pred.Generate (PathLetter K S)
theorem PathFrame.pathGenerated [SmoothCurve K A] [Finite α] [DecidableEq α]
    (F : PathFrame K A α) (j : ℕ) (S : Set Nat.Primes) :
    PathGenerated (F.sys j S) :=
  .of (.sys F j)
theorem tensorClosed_pathGenerated (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) :
    RSys.Pred.TensorClosed (PathGenerated (K := K) (S := S)) :=
  RSys.Pred.tensorClosed_generate _
variable {ι : Type} [DecidableEq ι] [Fintype ι]
public abbrev sysRestrict (h : K ≤ L) (t : T ⊆ S)
    (X : RSys qbar (↥S × ↥(GK K)) ι) : RSys qbar (↥T × ↥(GK L)) ι :=
  X.restrict qbar (Prod.map (Set.inclusion t) (Subgroup.inclusion (GK_antitone h)))
public abbrev sysBase (h : K ≤ L)
    (X : RSys qbar (↥S × ↥(GK K)) ι) : RSys qbar (↥S × ↥(GK L)) ι :=
  sysRestrict h (Set.Subset.refl _) X
public def PotentialPathGenerated : RSys.Pred qbar (↥S × ↥(GK K)) :=
  fun _ _ _ X => ∃ (L : IntermediateField ℚ ℂ), NumberField L ∧
    ∃ h : K ≤ L, PathGenerated (sysBase h X)
theorem PathGenerated.potential [NumberField K]
    {X : RSys qbar (↥S × ↥(GK K)) ι} (h : PathGenerated X) : PotentialPathGenerated X :=
  ⟨K, inferInstance, le_rfl, h⟩
public class CoverReady (Q : Prop) : Prop where
  ready {K : IntermediateField ℚ ℂ} [NumberField K] (hK : Dense (K : Set ℂ))
    {L : Line K} (A : Cover L) {α : Type} [Finite α] [DecidableEq α]
    (F : PathFrame K A α) (j : ℕ) : (F.vertex j).Ready Q
public abbrev CoverReadyQual := CoverReady False
public abbrev CoverReadyQuant := CoverReady True
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Straight ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Tangent
open Set Series Topology Filter
variable {α : Type} (p : α ↪ ℂ)
public def Clear : Prop := ∀ t : ℝ, t ∈ Ioo 0 1 → (t : ℂ) ∈ poleDomain p
section
variable {p} (hp : Clear p) {t : ℝ} (ht : t ∈ Ioo 0 1)
include hp ht
theorem Clear.slit (x : ℝ) (hx : x ∈ Icc 0 1) :
    (t : ℂ) ∈ Tangent.slit p x := by
  apply slit_of_segment
  intro i hi
  rw [segment_eq_image]
  rintro ⟨u, hu, e⟩
  have hu' : 0 < u := hu.1.lt_of_ne (by rintro rfl; exact hi (by simpa using e))
  have hs : (1-u)*x+u*t ∈ Ioo 0 1 :=
    ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) hx.1) (mul_pos hu' ht.1), by
      nlinarith [hx.2, hu.2, mul_pos hu' (sub_pos.mpr ht.2)]⟩
  exact hp _ hs ⟨i, by simpa [Complex.real_smul] using e.symm⟩
theorem Clear.slit_zero : (t : ℂ) ∈ Tangent.slit p 0 := by
  simpa using hp.slit ht 0 (by simp)
theorem Clear.slit_one : (t : ℂ) ∈ Tangent.slit p 1 := by
  simpa using hp.slit ht 1 (by simp)
end
variable [Finite α]
public def forward (t : ℝ) : Words ℂ α :=
  frame p 0 t (Real.log t)
public def backward (t : ℝ) : Words ℂ α :=
  frame p 1 t (Real.log (1-t))
public def straight : Words ℂ α :=
  Ring.inverse (backward p (1/2)) * forward p (1/2)
variable {p} (hp : Clear p)
section
variable {t : ℝ} (ht : t ∈ Ioo 0 1)
include hp ht
theorem traverse_forward :
    IsTraverse p (0, 1) (t, 1) (forward p t) :=
  IsTraverse.anchor (.ofLog p (0, 1) _ (Real.log t) (hp.slit_zero ht) (by
    simp [← Complex.ofReal_exp, Real.exp_log ht.1])) rfl
theorem traverse_backward :
    IsTraverse p (1, -1) (t, 1) (backward p t) :=
  IsTraverse.anchor (.ofLog p (1, -1) _ (Real.log (1-t)) (hp.slit_one ht) (by
    simp [← Complex.ofReal_exp, Real.exp_log (sub_pos.mpr ht.2)])) rfl
theorem forward_deriv :
    HasCoeffDerivAt (forward p) (Tangent.coeff p t * forward p t) t := by
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  unfold forward
  simpa using deriv_frame p 0 (z := Complex.ofReal) (w := fun t => Real.log t)
    (hp.slit_zero ht) h0 ((hasDerivAt_id' t).ofReal_comp)
    (by simpa using (Real.hasDerivAt_log ht.1.ne').ofReal_comp)
theorem backward_deriv :
    HasCoeffDerivAt (backward p) (Tangent.coeff p t * backward p t) t := by
  have h1 : (t : ℂ) ≠ 1 := by exact_mod_cast ht.2.ne
  have hl := ((hasDerivAt_id' t).const_sub 1).log (sub_ne_zero.mpr ht.2.ne')
  unfold backward
  simpa using deriv_frame p 1 (z := Complex.ofReal) (w := fun t => Real.log (1-t))
    (hp.slit_one ht) h1 ((hasDerivAt_id' t).ofReal_comp)
    (by convert hl.ofReal_comp using 1; push_cast; rw [neg_div, ← div_neg, neg_sub])
theorem forward_deriv_cons (i l) :
    HasDerivAt (fun t => forward p t (i::l)) (forward p t l / (t - p i : ℂ)) t := by
  have h := forward_deriv hp ht (i::l)
  rw [Tangent.coeff, letters_mul _ _ _ _ (by simp)] at h
  simpa [div_eq_inv_mul] using h
theorem forward_letter (i) (h : p i = 0) :
    forward p t [i] = Real.log t := by
  rw [forward, frame_letter p 0 (hp.slit_zero ht), if_pos h.symm]
end
private theorem half_mem : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
include hp
theorem traverse_straight :
    IsTraverse p (0, 1) (1, -1) (straight p) :=
  (traverse_backward hp half_mem).inverse.mul (traverse_forward hp half_mem)
theorem shuffle_straight : IsShuffle (straight p) :=
  (traverse_straight hp).shuffle
theorem connection {t : ℝ} (ht : t ∈ Ioo 0 1) :
    forward p t = backward p t * straight p := by
  refine ode_unique (g := fun t => backward p t * straight p)
    isOpen_Ioo isPreconnected_Ioo half_mem ?_ (fun t => Tangent.coeff p t)
    (fun _ _ => by simp) (fun t ht => forward_deriv hp ht) ?_ ht
  · rw [straight, ← mul_assoc, Ring.mul_inverse_cancel _ (traverse_backward hp half_mem).unit, one_mul]
  · intro t ht
    rw [← mul_assoc]
    exact (backward_deriv hp ht).mul_const _
theorem straight_letter (i) (hi : p i = 0 ∨ p i = 1) :
    straight p [i] = 0 := by
  have eq := congrArg (fun v : Words ℂ α => v [i]) (connection hp half_mem)
  simp only [Series.mul_singleton, (traverse_straight hp).aug,
    (traverse_backward hp half_mem).aug, mul_one, one_mul] at eq
  have he : forward p (1/2) [i] = backward p (1/2) [i] := by
    rw [forward, backward, frame_letter p 0 (hp.slit_zero half_mem),
      frame_letter p 1 (hp.slit_one half_mem)]
    rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num,
      Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 1/2)]
    rcases hi with h|h <;> rw [h] <;> norm_num
  rw [he] at eq
  exact (add_eq_right.mp eq.symm)
theorem half_symm (j : α → α) (h : ∀ i, p i = 1 - p (j i)) :
    relabel j (forward p (1/2)) = backward p (1/2) ∧
    relabel j (backward p (1/2)) = forward p (1/2) := by
  have ha : ∀ i, p i = ((-1 : ℂˣ) : ℂ) * p (j i) + 1 := by
    intro i; rw [h i]; simp [sub_eq_add_neg, add_comm]
  constructor
  · rw [forward, backward, ← affine_frame ha (hp.slit_zero half_mem)]
    norm_num
  · rw [forward, backward, ← affine_frame ha (hp.slit_one half_mem)]
    norm_num
theorem straight_dual (j : α → α) (h : ∀ i, p i = 1 - p (j i)) :
    straight p = antipode (relabel j (straight p)) := by
  obtain ⟨e, f⟩ := half_symm hp j h
  rw [straight, (traverse_backward hp half_mem).shuffle.inverse_eq_antipode,
    map_mul, relabel_antipode, e, f, antipode_mul, antipode_antipode]
omit hp
theorem tendsto_poly_log (P : Polynomial ℂ) :
    Tendsto (fun t : ℝ => P.eval (Real.log t : ℂ) * t) (𝓝[>] 0) (𝓝 0) := by
  have hn (n : ℕ) : Tendsto (fun t : ℝ => (Real.log t : ℂ)^n * t) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have h' := (Complex.continuous_ofReal.tendsto _).comp (h.const_mul ((-1)^n))
    rw [mul_zero, Complex.ofReal_zero] at h'
    apply h'.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Real.exp_log (show 0 < t from ht), ← mul_assoc, ← mul_pow]
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  simpa using tendsto_finsetSum (Finset.range (P.natDegree+1))
    (fun n _ => (hn n).const_mul (P.coeff n))
theorem frame_asymptotic (p : α ↪ ℂ) {x : ℂ} {r : ℝ → ℂ}
    (hr : r 0 = x) (hd : DifferentiableAt ℝ r 0) :
    Tendsto (fun t => frame p x (r t) (Real.log t) -
      exp ((Real.log t : ℂ) • residue p x)) (𝓝[>] 0) (𝓝 0) := by
  let g t := gauge p x (r t)
  let e t := exp ((Real.log t : ℂ) • residue p x)
  let d : Words ℂ α := of (fun l => deriv (fun t => g t l) 0)
  have g0 : g 0 = 1 := by simp [g, hr]
  have hg : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (g t - 1)) (𝓝[>] 0) (𝓝 d) := by
    rw [← g0]
    refine Series.tendsto_iff.mpr ?_
    intro l
    have df : DifferentiableAt ℝ (fun t => g t l) 0 :=
      (((analytic_gauge p x l) _ (show r 0 ∈ slit p x by
          rw [hr]; exact mem_slit p x)).differentiableAt.restrictScalars ℝ).comp _ hd
    simpa [Complex.real_smul, d] using df.hasDerivAt.tendsto_slope_zero_right
  have he : Tendsto (fun t : ℝ => (t : ℂ) • e t) (𝓝[>] 0) (𝓝 0) := by
    refine Series.tendsto_iff.mpr (fun l => ?_)
    simpa [e, eval_expPoly_apply, mul_comm] using tendsto_poly_log (expPoly (residue p x) l)
  have hm := hg.mul he
  rw [mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : (t : ℂ) ≠ 0 := by exact_mod_cast (show 0 < t from ht).ne'
  rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ h, sub_mul, one_mul]
  rfl
theorem forward_asymptotic_zero (p : α ↪ ℂ) :
    Tendsto (fun t => forward p t - exp ((Real.log t : ℂ) • residue p 0))
      (𝓝[>] 0) (𝓝 0) :=
  frame_asymptotic p Complex.ofReal_zero (by fun_prop)
include hp
theorem forward_asymptotic_one :
    Tendsto (fun t => forward p t -
      exp ((Real.log (1-t) : ℂ) • residue p 1) * straight p)
      (𝓝[<] 1) (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((show Continuous (fun t : ℝ => 1-t) by fun_prop).tendsto 1
        |>.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show t < 1 from ht)
  have h := ((frame_asymptotic (x := 1) (r := fun t => ((1-t:ℝ) : ℂ))
    p (by simp) (by fun_prop)).comp h₁).mul_const (straight p)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [Function.comp_apply, sub_sub_cancel, sub_mul, connection hp ht]
  rfl
theorem forward_reg (l) :
    ∃ P : Polynomial ℂ, P.eval 0 = straight p l ∧
      Tendsto (fun t => forward p t l - P.eval (Real.log (1-t) : ℂ))
        (𝓝[<] 1) (𝓝 0) := by
  let Q := expPoly (residue p 1) * Series.map Polynomial.C (straight p)
  have he (w : ℂ) : (Q l).eval w = (exp (w • residue p 1) * straight p) l := by
    change (Polynomial.evalRingHom w) (Q l) = _
    unfold Q
    rw [← map_apply, map_mul, eval_expPoly, eval_map_C]
  refine ⟨Q l, by simp [he], ?_⟩
  simpa [he] using Series.tendsto_iff.mp (forward_asymptotic_one hp) l
omit hp
omit [Finite α] in
theorem exp_residue_vanish (p : α ↪ ℂ) (x w : ℂ) (l) (i) (hi : i ∈ l) (hne : p i ≠ x) :
    exp (w • residue p x) l = 0 := by
  classical
  by_cases h : x ∈ poleDomain p
  · rw [residue_eq_zero p x h, smul_zero, exp_zero, one_apply, if_neg]
    rintro rfl
    simp at hi
  · obtain ⟨j, hj⟩ := (not_not.mp h : x ∈ Set.range p)
    rw [residue_eq_X p x j hj.symm, exp, univariate_smul_X_apply, if_neg]
    rintro ⟨he, _⟩
    rw [← he] at hi
    exact hne ((List.mem_replicate.mp hi).2 ▸ hj)
theorem forward_tendsto_zero (p : α ↪ ℂ) (l) (i) (hi : i ∈ l) (hne : p i ≠ 0) :
    Tendsto (fun t => forward p t l) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Series.sub_apply, Series.zero_apply, sub_zero, fun w => exp_residue_vanish p _ w l i hi hne] using
    Series.tendsto_iff.mp (forward_asymptotic_zero p) l
include hp
theorem forward_tendsto_one (i l) (hne : p i ≠ 1) :
    Tendsto (fun t => forward p t (i::l)) (𝓝[<] 1) (𝓝 (straight p (i::l))) := by
  have he (w : ℂ) : (exp (w • residue p 1) * straight p) (i::l) = straight p (i::l) := by
    rw [mul_apply _ _ (by simp), sum_splits_cons]
    rw [Finset.sum_eq_zero (fun _ _ => ?_)]
    · simp [← aug_apply]
    · rw [exp_residue_vanish _ _ _ _ i (by simp) hne, zero_mul]
  have h := Series.tendsto_iff.mp (forward_asymptotic_one hp) (i::l)
  simp only [Series.sub_apply, Series.zero_apply, he] at h
  simpa using h.add_const (straight p (i::l))
end OAI.NumberTheory.Transcendence.Curves.Tangent
namespace OAI.NumberTheory.Transcendence.Curves
variable {k : Type} [Field k]
public def liPole (ξ : kˣ) : Bool ↪ k where
  toFun b := if b then (ξ : k)⁻¹ else 0
  inj' := by
    intro a b
    cases a <;> cases b <;> simp
    exact ξ.ne_zero.symm
@[simp] theorem liPole_false (ξ : kˣ) : liPole ξ false = 0 := rfl
@[simp] theorem liPole_true (ξ : kˣ) : liPole ξ true = (ξ : k)⁻¹ := rfl
namespace Tangent
theorem liPole_clear (ξ : ℂˣ) (h : ‖(ξ : ℂ)‖ ≤ 1) : Clear (liPole ξ) := by
  intro t ht
  rw [mem_poleDomain]
  intro b
  cases b
  · rw [liPole_false]
    exact_mod_cast ht.1.ne'
  · rw [liPole_true]
    intro he
    have ht' : ‖(t : ℂ)‖ < 1 := by simpa [abs_of_pos ht.1] using ht.2
    rw [he, norm_inv] at ht'
    have := one_le_inv₀ (norm_pos_iff.mpr ξ.ne_zero)
    exact ht'.not_ge (this.mpr h)
end Tangent
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
public def Admissible (s : List ℕ) : Prop :=
  (∀ k ∈ s, 0 < k) ∧ ∀ k, s.getLast? = some k → 2 ≤ k
public def mzvTerm (s : List ℕ) (m : {m : Fin s.length → ℕ // StrictMono m}) : ℝ :=
  ∏ i : Fin s.length, 1 / ((m.val i : ℝ) + 1) ^ (s.get i)
public def mzv (s : List ℕ) : ℝ := ∑' m, mzvTerm s m
public def digit (b : Bool) : ℕ := if b then 2 else 3
public def digits (w : List Bool) : List ℕ := w.map digit
public def weight (w : List Bool) : ℕ := (digits w).sum
public def hoffman (w : List Bool) : ℂ := mzv (digits w)
public def Lyndon (w : List Bool) : Prop :=
  w ≠ [] ∧ ∀ v, v ≠ [] → v ≠ w → v <:+ w → w < v
public abbrev Multi := {w : List Bool // Lyndon w ∧ 2 ≤ w.count false}
public def genS : ℕ ⊕ Multi → ℂ
  | .inl n => riemannZeta (2 * n + 3)
  | .inr w => hoffman w.1
public def generators : Option (ℕ ⊕ Multi) → ℂ
  | none => (Real.pi : ℂ) ^ 2
  | some j => genS j
public def generatorsWeight : Option (ℕ ⊕ Multi) → ℕ
  | none => 2
  | some (.inl n) => 2 * n + 3
  | some (.inr w) => weight w.1
variable (E : Type*) [Field E] [Algebra E ℂ]
public def mzvSpace (n : ℕ) : Submodule E ℂ :=
  Submodule.span E {z | ∃ s, Admissible s ∧ s.sum = n ∧ (mzv s : ℂ) = z}
public def mzvAlgebra : Subalgebra E ℂ :=
  Algebra.adjoin E {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z}
public def HoffmanBasisOver : Prop :=
  LinearIndependent E hoffman ∧
  (mzvAlgebra E).toSubmodule = Submodule.span E (Set.range hoffman) ∧
  ∀ n,
    mzvSpace E n = Submodule.span E (hoffman '' {w | weight w = n}) ∧
    (Module.finrank E (mzvSpace E n) : ℚ) =
      PowerSeries.coeff n
        ((1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : PowerSeries ℚ)⁻¹)
public def FreeGeneratorsOver : Prop :=
  AlgebraicIndependent E generators ∧
  mzvAlgebra E = Algebra.adjoin E (Set.range generators) ∧
  ∀ n, mzvSpace E n =
    Submodule.span E
      ((fun d : Option (ℕ ⊕ Multi) →₀ ℕ => d.prod (fun i k => generators i ^ k)) ''
        {d | d.sum (fun i k => generatorsWeight i * k) = n})
public def PiOddIndependent : Prop :=
  AlgebraicIndependent qbar
    (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3))
public def HoffmanBasis : Prop :=
  HoffmanBasisOver ℚ ∧ HoffmanBasisOver qbar
public def FreeGenerators : Prop :=
  FreeGeneratorsOver ℚ ∧ FreeGeneratorsOver qbar
public def MZVTranscendence : Prop :=
  ∀ s, Admissible s → s ≠ [] → Transcendental qbar (mzv s : ℂ)
public def MZVSeries : Prop :=
  (∀ s, Admissible s → Summable (mzvTerm s)) ∧
  mzv [] = 1 ∧
  ∀ n : ℕ, 2 ≤ n → (mzv [n] : ℂ) = riemannZeta n
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZ ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.Curves Filter Topology
public def RegAt (f : ℝ → ℂ) (z : ℂ) : Prop :=
  ∃ p : Polynomial ℂ, p.eval 0 = z ∧
    Tendsto (fun t => f t - p.eval (Real.log (1 - t) : ℂ)) (𝓝[<] 1) (𝓝 0)
public structure IsKZPath (A : Words ℂ Bool) (F : List Bool → ℝ → ℂ) : Prop where
  nil {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : F [] t = 1
  deriv (b : Bool) (w : List Bool) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (F (b :: w)) (F w t / (t - (if b then 1 else 0 : ℂ))) t
  at_zero (w : List Bool) (hw : w.getLast? = some true) :
    Tendsto (F w) (𝓝[>] 0) (𝓝 0)
  regularize (w : List Bool) : RegAt (F w) (A w)
public def dual (w : List Bool) : List Bool := w.reverse.map Bool.not
public structure IsKZ (A : Words ℂ Bool) : Prop extends IsShuffle A where
  letter (b : Bool) : A [b] = 0
  duality (w : List Bool) : A w = (-1) ^ w.length * A (dual w)
  path : ∃ F, IsKZPath A F
public def code (s : List ℕ) : List Bool :=
  s.reverse.flatMap (fun k => List.replicate (k - 1) false ++ [true])
public def Realization : Prop :=
  ∀ A, IsKZ A → ∀ s, Admissible s →
    A (code s) = (-1) ^ s.length * (mzv s : ℂ)
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer
variable (F L : Type*) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
theorem pow_factorial_fixed [CharZero L] (σ : Gal(L/ℚ)) (x : F) :
    (σ ^ (Module.finrank ℚ F).factorial) (algebraMap F L x) = algebraMap F L x := by
  classical
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let ρ : Gal(L/ℚ) →* Equiv.Perm (F →ₐ[ℚ] L) :=
    { toFun := AlgEquiv.arrowCongr 1
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
  have h : ρ (σ ^ (Module.finrank ℚ F).factorial) = 1 := by
    rw [map_pow, ← AlgHom.card ℚ F L, ← Fintype.card_perm]
    apply pow_card_eq_one
  exact congrArg (fun f => f (IsScalarTower.toAlgHom ℚ F L) x) h
theorem cyclotomic {n c : ℕ} (hn : 0 < n) (hc : c.Coprime n) :
    ∃ σ : Gal(L/F), ∀ z : L, z ^ n = 1 → σ z = z ^ (c ^ (Module.finrank ℚ F).factorial) := by
  have : CharZero L := Algebra.charZero_of_charZero F L
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : IsAlgClosure ℚ L := IsAlgClosure.ofAlgebraic ℚ F L
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  have h : IsConjRoot ℚ (ζ ^ c) ζ := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hζ hn,
      Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime c hc) hn]
  obtain ⟨σ, hσ⟩ := h.exists_algEquiv
  refine ⟨{ (σ ^ (Module.finrank ℚ F).factorial).toRingEquiv with
    commutes' := pow_factorial_fixed F L σ }, fun z hz => ?_⟩
  change (σ ^ (Module.finrank ℚ F).factorial) z = _
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  suffices ∀ d : ℕ, (σ ^ d) ζ = ζ ^ (c ^ d) from by
    rw [map_pow, this, pow_right_comm]
  intro d
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, AlgEquiv.mul_apply, hσ, map_pow, ih, ← pow_mul, pow_succ]
private lemma central_factor (d : ℕ) (hd : 0 < d) :
    ∃ B > 0, ∀ n : ℕ, 0 < n → ∃ c r : ℕ, c.Coprime n ∧ c ^ d * r ≡ r + B [MOD n] := by
  obtain ⟨A, hA⟩ := Nat.exists_eq_add_of_le (show 2 ≤ 2 ^ d from
    Nat.le_self_pow hd.ne' _)
  obtain ⟨C, hC⟩ := Nat.exists_eq_add_of_le (show 3 ≤ 3 ^ d from
    Nat.le_self_pow hd.ne' _)
  refine ⟨(1+A)*(2+C), by positivity, fun n hn => ?_⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have co := hm.coprime_two_left.pow_left k
  obtain ⟨c, hc, hc'⟩ := Nat.chineseRemainder co 3 2
  obtain ⟨r, hr, hr'⟩ := Nat.chineseRemainder co (1+A) (2+C)
  refine ⟨c, r, ?_, (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨?_, ?_⟩⟩
  · apply Nat.Coprime.mul_right
    · rw [Nat.Coprime, hc.gcd_eq]
      exact Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2)
    · rw [Nat.Coprime, hc'.gcd_eq]
      exact hm.coprime_two_left
  · apply ((hc.pow d).mul hr).trans
    convert hr.symm.add_right ((1+A)*(2+C)) using 1
    rw [hC]; ring
  · apply ((hc'.pow d).mul hr').trans
    convert hr'.symm.add_right ((1+A)*(2+C)) using 1
    rw [hA]; ring
private lemma descend_power :
    ∃ B > 0, ∀ (n : ℕ), 0 < n → ∀ (y : L) (a : F), y ≠ 0 → y ^ n = algebraMap F L a →
      (∀ σ τ : Gal(L/F), τ (σ y) = σ (τ y)) → ∃ x : F, x ^ n = a ^ B := by
  let d := (Module.finrank ℚ F).factorial
  obtain ⟨B, hB, h⟩ := central_factor d (Nat.factorial_pos _)
  refine ⟨B, hB, fun n hn y a hy ya hcomm => ?_⟩
  obtain ⟨c, r, hc, hcr⟩ := h n hn
  obtain ⟨σ, hσ⟩ := cyclotomic F L hn hc
  have hy' : ∀ τ : Gal(L/F), (τ y) ^ n = y ^ n := fun τ => by
    rw [← map_pow, ya, τ.commutes]
  have fixed : y ^ (r+B) / (σ y) ^ r ∈ Set.range (algebraMap F L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    have hz : (τ y / y) ^ n = 1 := by
      rw [div_pow, hy', div_self (pow_ne_zero _ hy)]
    have ratio : (τ y / y) ^ (r+B) = (σ (τ y) / σ y) ^ r := by
      rw [← map_div₀, hσ _ hz, ← pow_mul, pow_eq_pow_mod _ hz,
        pow_eq_pow_mod (_ * r) hz, show c ^ d * r % n = (r+B) % n from hcr]
    rw [map_div₀, map_pow, map_pow, hcomm]
    rw [div_pow, div_pow] at ratio
    rw [div_eq_div_iff (by simp [hy]) (by simp [hy])] at ratio ⊢
    exact ratio.trans (mul_comm _ _)
  obtain ⟨x, hx⟩ := fixed
  refine ⟨x, (algebraMap F L).injective ?_⟩
  rw [map_pow, hx, div_pow, map_pow, ← ya, pow_right_comm y, pow_right_comm (σ y), hy',
    pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ hy))]
open Height
variable {F} {ι : Type*} [Fintype ι]
private lemma denominator (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) (B : ℕ) (hB : 0 < B) :
    ∃ D > 0, ∀ (x : F) (n : ℕ), 0 < n → ∀ e : ι → ℕ, (∀ i, e i < n) →
      x ^ n = (∏ i, a i ^ e i) ^ B → ∀ i, n ∣ e i * D := by
  have one_x (x : F) : ∃ d > 0, ∀ n : ℕ, 0 < n → ∀ e : ι → ℕ,
      x ^ n = (∏ i, a i ^ e i) ^ B → ∀ i, n ∣ e i * d := by
    by_cases h : ∃ d > 0, ∃ e : ι → ℕ, x ^ d = (∏ i, a i ^ e i) ^ B
    · obtain ⟨d, hd, f, hf⟩ := h
      refine ⟨d, hd, fun n _ e he i => ⟨f i, ?_⟩⟩
      have hz : (fun j => (↑(e j * B * d) : ℤ) - ↑(f j * B * n)) = 0 := by
        apply hi
        simp only [zpow_sub₀ (ha _), zpow_natCast, pow_mul, Finset.prod_div_distrib,
          Finset.prod_pow]
        have hne : (∏ j, a j ^ f j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j)
        rw [← he, pow_right_comm x, hf, div_self (pow_ne_zero _ (pow_ne_zero _ hne))]
      have hz' := Int.ofNat_inj.mp (sub_eq_zero.mp (congrFun hz i))
      rw [mul_right_comm (e i), mul_right_comm (f i)] at hz'
      rw [mul_right_cancel₀ hB.ne' hz', mul_comm]
    · exact ⟨1, Nat.zero_lt_one, fun n hn e he => (h ⟨n, hn, e, he⟩).elim⟩
  choose d hd hd' using one_x
  let C : ℝ := B * ∑ i, logHeight₁ (a i)
  have fin := NumberField.finite_setOfPred_logHeight₁_le F C
  refine ⟨∏ x ∈ fin.toFinset, d x, Finset.prod_pos fun x _ => hd x,
    fun x n hn e he eq i => ?_⟩
  refine (hd' x n hn e eq i).trans
    (mul_dvd_mul_left _ (Finset.dvd_prod_of_mem d (a := x) ?_))
  rw [fin.mem_toFinset]
  change logHeight₁ x ≤ B * ∑ i, logHeight₁ (a i)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [← logHeight₁_pow, eq, logHeight₁_pow, mul_left_comm (n:ℝ), Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (logHeight₁_prod_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [logHeight₁_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (he j).le) (zero_le_logHeight₁ _)
private lemma root_character [CharZero L] [IsAlgClosed L] {n : ℕ} [NeZero n]
    (φ : (ι → rootsOfUnity n L) →* L) :
    ∃ e : ι → ℕ, (∀ i, e i < n) ∧ ∀ y, φ y = ∏ i, ((y i).val : L) ^ e i := by
  classical
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  let z := rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one
  have zn : z ^ n = 1 :=
    rootsOfUnity.coe_injective ((rootsOfUnity.coe_pow z n).trans hζ.pow_eq_one)
  have hn (i : ι) : φ (Pi.mulSingle i z) ^ n = 1 := by
    rw [← map_pow, ← Pi.mulSingle_pow, zn, Pi.mulSingle_one, map_one]
  choose e he he' using fun i => hζ.eq_pow_of_pow_eq_one (hn i)
  refine ⟨e, he, fun y => ?_⟩
  calc
    _ = φ (∏ i : ι, Pi.mulSingle i (y i)) := by
      congr 1
      funext i
      rw [Finset.prod_apply, Finset.prod_pi_mulSingle, if_pos (Finset.mem_univ _)]
    _ = _ := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp (y i).2)
      have h : z ^ k = y i :=
        rootsOfUnity.coe_injective ((rootsOfUnity.coe_pow z k).trans hk)
      rw [← h, Pi.mulSingle_pow, map_pow, ← he', rootsOfUnity.coe_pow, pow_right_comm]
      rfl
private def rootFix (F L : Type*) [Field F] [Field L] [Algebra F L] : Subgroup Gal(L/F) where
  carrier := {σ | ∀ n : ℕ, 0 < n → ∀ z : L, z ^ n = 1 → σ z = z}
  one_mem' := fun _ _ _ _ => rfl
  mul_mem' {σ τ} h k n hn z hz := by rw [AlgEquiv.mul_apply, k n hn z hz, h n hn z hz]
  inv_mem' {σ} h n hn z hz := σ.symm_apply_eq.mpr (h n hn z hz).symm
omit [NumberField F] [IsAlgClosure F L] in
private lemma rootFix_commute (y : L) (h : ∀ σ : rootFix F L, σ.val y = y)
    (σ τ : Gal(L/F)) : τ (σ y) = σ (τ y) := by
  have hm : (σ * τ).symm * (τ * σ) ∈ rootFix F L := by
    intro n hn z hz
    rw [AlgEquiv.mul_apply, AlgEquiv.symm_apply_eq, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, σ z = z ^ a :=
      map_rootsOfUnity_eq_pow_self σ (rootsOfUnity.mkOfPowEq z hz)
    obtain ⟨b, hb⟩ : ∃ b : ℕ, τ z = z ^ b :=
      map_rootsOfUnity_eq_pow_self τ (rootsOfUnity.mkOfPowEq z hz)
    rw [ha, hb, map_pow, map_pow, ha, hb, pow_right_comm]
  exact (σ * τ).symm_apply_eq.mp (h ⟨_, hm⟩)
omit [NumberField F] [IsAlgClosure F L] [Fintype ι] in
private lemma kummer_hom (a : ι → F) (b : ι → L) {n : ℕ} [NeZero n] (hb : ∀ i, b i ≠ 0)
    (hb' : ∀ i, b i ^ n = algebraMap F L (a i)) :
    ∃ κ : rootFix F L →* (ι → rootsOfUnity n L),
      ∀ σ i, ((κ σ i).val : L) = σ.val (b i) / b i := by
  have h (σ : rootFix F L) (i : ι) : (σ.val (b i) / b i) ^ n = 1 := by
    have hfix : (σ.val (b i)) ^ n = b i ^ n := by rw [← map_pow, hb', σ.val.commutes]
    rw [div_pow, hfix, div_self (pow_ne_zero _ (hb _))]
  refine ⟨{ toFun := fun σ i => rootsOfUnity.mkOfPowEq _ (h σ i)
            map_one' := ?_
            map_mul' := ?_ }, fun _ _ => rfl⟩
  · exact funext fun i => rootsOfUnity.coe_injective (div_self (hb i))
  · intro σ τ
    funext i
    apply rootsOfUnity.coe_injective
    change σ.val (τ.val (b i)) / b i = (σ.val (b i) / b i) * (τ.val (b i) / b i)
    rw [mul_comm, ← σ.property n (NeZero.pos n) _ (h τ i), map_div₀,
      div_mul_div_cancel₀ (by simp [hb])]
theorem kummer (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) :
    ∃ D > 0, ∀ n : ℕ, 0 < n → ∀ b : ι → L, (∀ i, b i ^ n = algebraMap F L (a i)) →
      ∀ y : ι → L, (∀ i, y i ^ n = 1) →
        ∃ σ : Gal(L/F), (∀ i, σ (b i) = b i * y i ^ D) ∧
          (∀ m : ℕ, 0 < m → ∀ z : L, z ^ m = 1 → σ z = z) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := Algebra.charZero_of_charZero F L
  obtain ⟨B, hB, hdesc⟩ := descend_power F L
  obtain ⟨D, hD, hden⟩ := denominator a ha hi B hB
  refine ⟨D, hD, fun n hn b hb y hy => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hb0 (i : ι) : b i ≠ 0 := by
    intro h
    simpa [h, zero_pow hn.ne', ha] using (hb i).symm
  obtain ⟨κ, hκ⟩ := kummer_hom L a b hb0 hb
  let v : ι → rootsOfUnity n L := fun i => rootsOfUnity.mkOfPowEq _ (hy i)
  suffices v ^ D ∈ κ.range by
    obtain ⟨σ, hσ⟩ := this
    refine ⟨σ.val, fun i => ?_, σ.property⟩
    rw [mul_comm, ← div_eq_iff (hb0 i), ← hκ, hσ, Pi.pow_apply, rootsOfUnity.coe_pow]
    rfl
  apply (CommGroup.forall_monoidHom_apply_eq_one_iff L _ _).mp
  intro φ hφ
  obtain ⟨e, he, he'⟩ := root_character L ((Units.coeHom L).comp φ)
  change ∀ z, (φ z : L) = ∏ i, ((z i).val : L) ^ e i at he'
  let u := ∏ i, b i ^ e i
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb0 i)
  have hun : u ^ n = algebraMap F L (∏ i, a i ^ e i) := by
    rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_right_comm, hb, map_pow]
  have fixed (σ : rootFix F L) : σ.val u = u := by
    have h := (he' (κ σ)).symm
    simp only [hκ, div_pow, ← map_pow, Finset.prod_div_distrib, ← map_prod] at h
    rw [hφ (κ σ) ⟨_, rfl⟩] at h
    exact (div_eq_one_iff_eq hu).mp h
  obtain ⟨x, hx⟩ := hdesc n hn u _ hu hun (rootFix_commute L u fixed)
  apply Units.ext
  rw [he', Units.val_one]
  apply Finset.prod_eq_one
  intro i _
  obtain ⟨k, hk⟩ := hden x n hn e he hx i
  rw [Pi.pow_apply, rootsOfUnity.coe_pow, ← pow_mul, mul_comm, hk, pow_mul]
  change ((y i) ^ n) ^ k = 1
  rw [hy, one_pow]
omit [NumberField F] [IsAlgClosure F L] in
private lemma pow_fix_roots (a : ι → F) {d : ℕ} (hd : 0 < d) :
    ∃ m > 0, ∀ (σ : Gal(L/F)) (i : ι) (x : L),
      x ^ d = algebraMap F L (a i) → (σ ^ m) x = x := by
  classical
  let s : Set L := {x | ∃ i, x ^ d = algebraMap F L (a i)}
  have fs : s.Finite := by
    simp only [s, Set.ofPred_exists]
    refine Set.finite_iUnion fun i => ?_
    apply (Polynomial.nthRoots d (algebraMap F L (a i))).toFinset.finite_toSet.subset
    intro x hx
    simpa [Polynomial.mem_nthRoots hd] using hx
  have : Finite s := fs
  have inv (σ : Gal(L/F)) (x : L) : x ∈ s ↔ σ.toEquiv x ∈ s := by
    refine exists_congr fun i => ?_
    change _ ↔ σ x ^ d = _
    rw [← map_pow]
    exact σ.injective.eq_iff.symm.trans (by rw [σ.commutes])
  let ρ : Gal(L/F) →* Equiv.Perm s :=
    { toFun := fun σ => σ.toEquiv.subtypeEquiv (inv σ)
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
  let m := Nat.card (Equiv.Perm s)
  refine ⟨m, Nat.card_pos, fun σ i x h => ?_⟩
  have e : ρ (σ ^ m) = 1 := (map_pow _ _ _).trans pow_card_eq_one'
  exact congrArg (fun p : Equiv.Perm s => (p ⟨x, i, h⟩).val) e
theorem joint (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) :
    ∃ D > 0, ∃ E > 0, ∀ n : ℕ, 0 < n → ∀ b : ι → L, (∀ i, b i ^ n = algebraMap F L (a i)) →
      ∀ y : ι → L, (∀ i, y i ^ n = 1) → ∀ c : ℕ, c.Coprime n →
        ∃ σ : Gal(L/F), (∀ i, σ (b i) = b i * y i ^ D) ∧
          (∀ z : L, z ^ n = 1 → σ z = z ^ (c ^ E)) := by
  obtain ⟨D, hD, h⟩ := kummer L a ha hi
  obtain ⟨m, hm, hm'⟩ := pow_fix_roots L a hD
  let d := (Module.finrank ℚ F).factorial
  refine ⟨D, hD, d*m, Nat.mul_pos (Nat.factorial_pos _) hm,
    fun n hn b hb y hy c hc => ?_⟩
  obtain ⟨σ, hσ⟩ := cyclotomic F L hn hc
  let τ := σ ^ m
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  choose x hx using fun i => IsAlgClosed.exists_pow_nat_eq (b i) hD
  have bx (i : ι) : b i ≠ 0 := by
    intro he
    simpa [he, zero_pow hn.ne', ha] using (hb i).symm
  have hy' (i : ι) : (x i / τ (x i) * y i) ^ n = 1 := by
    have hxn : (x i ^ n) ^ D = algebraMap F L (a i) := by rw [pow_right_comm, hx, hb]
    have h0 : x i ^ n ≠ 0 := by
      intro he
      simpa [he, zero_pow hD.ne', ha] using hxn.symm
    rw [mul_pow, hy, mul_one, div_pow, ← map_pow, show τ (x i ^ n) = _ from hm' σ i _ hxn,
      div_self h0]
  obtain ⟨ρ, hρ, hρ'⟩ := h n hn (fun i => τ (b i))
    (fun i => by rw [← map_pow, hb, τ.commutes]) _ hy'
  refine ⟨ρ * τ, fun i => ?_, fun z hz => ?_⟩
  · rw [AlgEquiv.mul_apply, hρ, mul_pow, div_pow, ← map_pow, hx, ← mul_assoc,
      mul_div_cancel₀ _ (by simp [bx])]
  · rw [AlgEquiv.mul_apply, hρ' n hn _ (by rw [← map_pow, hz, map_one]), pow_mul]
    suffices ∀ t : ℕ, (σ ^ t) z = z ^ ((c ^ d) ^ t) from this _
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hσ z hz, map_pow, ih, ← pow_mul, pow_succ]
end OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Logs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Complex
public def logSpace : Submodule ℚ ℂ where
  carrier := {z | exp z ∈ qbar}
  zero_mem' := show exp 0 ∈ qbar by rw [exp_zero]; exact qbar.one_mem
  add_mem' {x y} hx hy :=
    show exp (x + y) ∈ qbar by rw [exp_add]; exact qbar.mul_mem hx hy
  smul_mem' r z hz := by
    change IsIntegral ℚ (exp (r • z))
    apply IsIntegral.of_pow r.den_pos
    rw [← exp_nat_mul, Rat.smul_def, ← mul_assoc,
      show (r.den : ℂ) * r = (r.num : ℂ) by exact_mod_cast r.den_mul_eq_num]
    rw [exp_int_mul]
    exact zpow_mem (show exp z ∈ qbar from hz) _
@[simp] theorem mem_logSpace (z : ℂ) : z ∈ logSpace ↔ exp z ∈ qbar := Iff.rfl
theorem two_pi_I_mem_logSpace : (2 * Real.pi * I : ℂ) ∈ logSpace := by simp
public def logField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | exp z ∈ qbar}
theorem mem_logField {z : ℂ} (h : exp z ∈ qbar) : z ∈ logField :=
  IntermediateField.subset_adjoin qbar _ h
theorem logField_le {F : IntermediateField qbar ℂ} :
    logField ≤ F ↔ ∀ ⦃z : ℂ⦄, exp z ∈ qbar → z ∈ F :=
  IntermediateField.adjoin_le_iff
end OAI.NumberTheory.Transcendence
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

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.LogData ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
public structure LogData (K : IntermediateField ℚ ℂ) (I : Type*) where
  alpha : I → qbar
  mem (i : I) : (alpha i : ℂ) ∈ K
  ell : I → ℂ
  exp_ell (i : I) : Complex.exp (ell i) = alpha i
namespace LogData
@[simp] theorem _mtSimp_127.{_w0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _w0} (self : OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.{_w0} K I) (i : I), Eq.{1} (Complex.exp (OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.ell.{_w0} self i)) ↑(OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha.{_w0} self i) := @_root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.exp_ell.{_w0}
variable {K : IntermediateField ℚ ℂ} {I : Type*} (L : LogData K I)
theorem ell_mem_logSpace (i : I) : L.ell i ∈ logSpace := by
  rw [mem_logSpace, exp_ell]
  exact (L.alpha i).property
@[simp] theorem alpha_ne_zero (i : I) : L.alpha i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [L.exp_ell i, h]; rfl)
@[simp] theorem gal_alpha (σ : GK K) (i : I) : (σ : GQ) (L.alpha i) = L.alpha i :=
  (mem_GK K).mp σ.property _ (L.mem i)
public def root (n : ℕ) (i : I) : qbar :=
  ⟨Complex.exp (L.ell i / n), by
    rw [← mem_logSpace, div_eq_inv_mul]
    simpa [Rat.smul_def] using logSpace.smul_mem (n : ℚ)⁻¹ (L.ell_mem_logSpace i)⟩
theorem coe_root (n : ℕ) (i : I) :
    (L.root n i : ℂ) = Complex.exp (L.ell i / n) := rfl
@[simp] theorem root_ne_zero (n : ℕ) (i : I) : L.root n i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [← L.coe_root n i, h]; rfl)
@[simp] theorem root_pow (n : ℕ) [NeZero n] (i : I) :
    L.root n i ^ n = L.alpha i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ n = _
  rw [coe_root, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n), exp_ell]
theorem root_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (i : I) :
    L.root n i ^ (n / m) = L.root m i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ (n / m) = _
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero (NeZero.ne n) h
  rw [coe_root, coe_root, ← Complex.exp_nat_mul, Nat.cast_div h hm]
  congr 1
  field_simp
theorem exists_kum (n : ℕ) [NeZero n] (σ : GK K) (i : I) :
    ∃ a, (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  have h : ((σ : GQ) (L.root n i) / L.root n i) ^ n = 1 := by
    rw [div_pow, ← map_pow, root_pow, gal_alpha, div_self (L.alpha_ne_zero i)]
  obtain ⟨a, ha⟩ := exists_tateChar h
  exact ⟨a, by rw [ha, mul_div_cancel₀ _ (L.root_ne_zero n i)]⟩
public def kum (n : ℕ) (σ : GK K) (i : I) : ZMod n :=
  if h : n = 0 then 0 else
    have : NeZero n := ⟨h⟩
    (L.exists_kum n σ i).choose
@[simp] theorem kum_level_zero (σ : GK K) : L.kum 0 σ = 0 :=
  funext fun _ => dif_pos rfl
theorem gal_root (n : ℕ) (σ : GK K) (i : I) :
    (σ : GQ) (L.root n i) = L.root n i * tateChar n (L.kum n σ i) := by
  by_cases h : n = 0
  · subst n
    have h : L.root 0 i = 1 := Subtype.ext (by simp [coe_root])
    simp [h]
  have : NeZero n := ⟨h⟩
  rw [kum, dif_neg h]
  exact (L.exists_kum n σ i).choose_spec
theorem kum_eq_iff {n : ℕ} [NeZero n] (σ : GK K) (i : I) (a : ZMod n) :
    L.kum n σ i = a ↔ (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  rw [gal_root, mul_right_inj' (L.root_ne_zero n i), (injective_tateChar n).eq_iff]
@[simp] theorem kum_one (n : ℕ) : L.kum n 1 = 0 := by
  by_cases h : n = 0
  · subst n
    simp
  have : NeZero n := ⟨h⟩
  exact funext fun i => (L.kum_eq_iff 1 i _).mpr (by simp)
theorem kum_mul (n : ℕ) (σ τ : GK K) :
    L.kum n (σ * τ) = L.kum n σ + (modCyc n σ).val • L.kum n τ := by
  by_cases h : n = 0
  · subst n
    simp
  have : NeZero n := ⟨h⟩
  funext i
  rw [kum_eq_iff, Subgroup.coe_mul, AlgEquiv.mul_apply, gal_root, map_mul, gal_root,
      gal_tateChar, mul_assoc, Pi.add_apply, AddChar.map_add_eq_mul]
  rfl
theorem cast_kum {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GK K) (i : I) :
    (L.kum n σ i).cast = L.kum m σ i := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  symm
  rw [kum_eq_iff, ← tateChar_pow_div h, ← L.root_pow_div h i,
      map_pow, gal_root, mul_pow]
theorem isLocallyConstant_kum [Finite I] (n : ℕ) : IsLocallyConstant (L.kum n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  simp only [funext_iff, Filter.eventually_all]
  intro i
  filter_upwards [(continuous_subtype_val.tendsto σ).eventually (eventually_krull_apply_eq
      (Algebra.IsAlgebraic.isAlgebraic (L.root n i)) (σ : GQ))] with τ hτ
  exact (L.kum_eq_iff τ i _).mpr (hτ.trans (L.gal_root _ σ i))
public def zero (K : IntermediateField ℚ ℂ) (I : Type*) : LogData K I where
  alpha := 1
  mem _ := K.one_mem
  ell := 0
  exp_ell := by simp
variable (K I) in
@[simp] theorem zero_alpha : (zero K I).alpha = 1 := rfl
variable (K I) in
@[simp] theorem zero_ell : (zero K I).ell = 0 := rfl
variable (K I) in
@[simp] theorem zero_root (n : ℕ) : (zero K I).root n = 1 := by
  funext i
  exact Subtype.ext (by simp [coe_root])
variable (I) in
@[simp] theorem zero_kum (n : ℕ) (σ : GK K) : (zero K I).kum n σ = 0 := by
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  funext i
  rw [kum_eq_iff]
  simp
theorem exists_gal [NumberField K] [Fintype I]
    (hi : ∀ e : I → ℤ, ∏ i, L.alpha i ^ e i = 1 → e = 0) :
    ∃ D > (0 : ℕ), ∃ E > (0 : ℕ),
      ∀ (n : ℕ), 0 < n → ∀ (b : I → ZMod n) (c : (ZMod n)ˣ),
        ∃ σ : GK K, L.kum n σ = D • b ∧ modCyc n σ = c ^ E := by
  have : IsAlgClosure (qPart K) qbar := ⟨inferInstance, inferInstance⟩
  let a : I → qPart K := fun i => ⟨_, L.mem i⟩
  have ha (i : I) : a i ≠ 0 := fun h => L.alpha_ne_zero i (congrArg Subtype.val h)
  have hi' : ∀ e : I → ℤ, ∏ i, a i ^ e i = 1 → e = 0 := by
    intro e he
    apply hi
    simpa only [map_prod, map_zpow₀, map_one] using! congrArg (qPart K).val he
  obtain ⟨D, hD, E, hE, h⟩ := Kummer.joint qbar a ha hi'
  refine ⟨D, hD, E, hE, fun n hn b c => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨σ, hσ, hσ'⟩ := h n hn (L.root n) (fun i => L.root_pow n i)
    (fun i => tateChar n (b i)) (fun i => tateChar_pow _) _ (ZMod.val_coe_unit_coprime c)
  have hs : σ.restrictScalars ℚ ∈ GK K := (mem_GK K).mpr fun x hx => σ.commutes ⟨x, hx⟩
  refine ⟨⟨_, hs⟩, funext fun i => ?_, ?_⟩
  · rw [kum_eq_iff, Pi.smul_apply, AddChar.map_nsmul_eq_pow]
    exact hσ i
  · apply Units.ext
    apply injective_tateChar
    rw [← gal_tateRoot]
    refine (hσ' _ (tateRoot_pow n)).trans ?_
    rw [← tateChar_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
    rfl
end LogData
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

namespace OMA.R_mo_361461_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1

def H1 : Prop :=
  OAI.NumberTheory.Transcendence.Curves.CurveTopo →
  OAI.NumberTheory.Transcendence.Curves.ProGalois →
  OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets
def H2 : Prop :=
  OAI.NumberTheory.Transcendence.Curves.ProGalois →
  OAI.NumberTheory.Transcendence.Curves.Perfect →
  OAI.NumberTheory.Transcendence.Curves.CurveTopo →
  OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets →
  OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit →
  OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual →
  OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim →
  OAI.NumberTheory.Transcendence.Curves.CoverReadyQual
def H3 : Prop :=
  (OAI.NumberTheory.Transcendence.Curves.CurveTopo ∧
  OAI.NumberTheory.Transcendence.Curves.FreeLine ∧
  OAI.NumberTheory.Transcendence.Curves.Perfect) →
  OAI.NumberTheory.Transcendence.Curves.CoverReadyQual →
  OAI.NumberTheory.Transcendence.Curves.ProGalois →
  OAI.NumberTheory.Transcendence.Drive.Closure →
  OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar →
  OAI.NumberTheory.Transcendence.Exponential.Probe.Supply →
  OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift →
  OAI.NumberTheory.Transcendence.Exponential.LogAI.{0}

theorem main : H1 → H2 → H3 → OMA.R_mo_361461_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 ⟨hCT, hFL, hPf⟩ hWK hTr hCn hPG hClos hCC hSup hNL
  have hFS := h1 hCT hPG
  have hCR := h2 hPG hPf hCT hFS hWK hTr hCn
  exact h3 ⟨hCT, hFL, hPf⟩ hCR hPG hClos hCC hSup hNL

end OMA.R_mo_361461_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
