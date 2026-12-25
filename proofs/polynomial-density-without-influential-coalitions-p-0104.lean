import Mathlib
import OMAStatements.S_polynomial_density_without_influential_coalitions_p_0104

/-
Disproof of polynomial-density-without-influential-coalitions-p-0104 (Bourgain-Kahn-Kalai, arXiv:1409.3033, after Question 2.1).

ATTRIBUTION & LICENSE.
Adapted under Apache License 2.0 from artnoage/p358-small-coalitions
(PalomarArchive/artnoage--p358-small-coalitions--1b2b5850a85d, commit d4ba11bead22557dd29a795e41398e4410b3b2cd,
PALOMAR-2026-12-23-000099, Vaios Laschos, "Small coalitions and projections of subsets of the Boolean cube").
Merged the 47 transitive modules of P358Proof.RateSparseConclusion into a single file, stripped comments
and unreachable theorems, and bridged ¬ OMA.S_bourgain_p358.OptimalDensityPolynomialPossibility to
¬ (type_of% @OMA.S_polynomial_density_without_influential_coalitions_p_0104.main).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/

-- P358Proof.Statements
section
namespace OMA.S_bourgain_p358
noncomputable def cubeProb {n : ℕ} (P : (Fin n → Bool) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n
noncomputable def expectation {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  cubeProb (fun x ↦ f x = true)
noncomputable def Iplus {n : ℕ} (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) : ℝ :=
  cubeProb (fun x : Fin n → Bool ↦
    ∃ y : Fin n → Bool, f y = true ∧ ∀ i : Fin n, i ∉ S → x i = y i) -
    expectation f
def NoInfluentialCoalition {n : ℕ} (f : (Fin n → Bool) → Bool)
    (α δ : ℝ) : Prop :=
  ∀ S : Finset (Fin n), (S.card : ℝ) ≤ (1 / 2 - δ) * (n : ℝ) →
    Iplus f S < α
def LowDensityNoInfluentialCoalition : Prop :=
  ∃ β : ℝ, 0 < β ∧
    ∃ f : ∀ n : ℕ, (Fin n → Bool) → Bool, ∃ N₀ : ℕ,
      (∀ n : ℕ, N₀ ≤ n → (n : ℝ) ^ (-β) < expectation (f n) ∧ expectation (f n) ≤ 1 / 2) ∧
      ∀ c : ℝ, 0 < c → ∃ Nc : ℕ, ∀ n : ℕ, Nc ≤ n →
        ∀ S : Finset (Fin n), S.card = n / 10 → Iplus (f n) S < c
def OptimalDensityPolynomialPossibility : Prop :=
  ∀ α δ : ℝ, 0 < α → 0 < δ → δ < 1 / 2 →
    ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ f : (Fin n → Bool) → Bool,
        (n : ℝ) ^ (-β) < expectation f ∧ expectation f < 1 / 2 ∧
          NoInfluentialCoalition f α δ
end OMA.S_bourgain_p358
namespace P358
open OMA.S_bourgain_p358
noncomputable def force {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℝ :=
  cubeProb (fun x : Fin n → Bool ↦
    ∃ y : Fin n → Bool, f y = true ∧ ∀ i : Fin n, i ∉ S → x i = y i)
end P358
end

-- P358Proof.Influence
section
open Finset
noncomputable section
namespace P358
abbrev V (n : ℕ) := Fin n → Bool
abbrev Bias (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def flat (n : ℕ) (b : ℝ) : Bias n := fun _ ↦ b
def Valid (p : Bias n) : Prop := ∀ i, p i ∈ Set.Icc (0 : ℝ) 1
lemma valid_flat {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) : Valid (flat n b) := fun _ ↦ hb
lemma half (n : ℕ) : Valid (flat n (1 / 2)) := valid_flat (by constructor <;> norm_num)
def weight (p : Bias n) (x : V n) : ℝ :=
  ∏ i, if x i then p i else 1 - p i
def av (p : Bias n) (f : V n → ℝ) : ℝ :=
  ∑ x, weight p x * f x
def fair {n : ℕ} (f : V n → ℝ) := av (flat n (1 / 2)) f
def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0
@[simp] lemma yes {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
@[simp] lemma no {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind, h]
lemma ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
lemma wt_nn {p : Bias n} (hp : Valid p) (x : V n) : 0 ≤ weight p x := by
  apply prod_nonneg
  intro i _
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2
lemma av_mono' {p : Bias n} (hp : Valid p) {f g : V n → ℝ}
    (h : ∀ x, weight p x ≠ 0 → f x ≤ g x) : av p f ≤ av p g := by
  apply sum_le_sum
  intro x _
  by_cases hx : weight p x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (h x hx) (wt_nn hp x)
lemma av_mono {p : Bias n} (hp : Valid p) {f g : V n → ℝ} (h : ∀ x, f x ≤ g x) :
    av p f ≤ av p g := av_mono' hp fun x _ ↦ h x
lemma av_nn {p : Bias n} (hp : Valid p) {f : V n → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ av p f := sum_nonneg fun x _ ↦ mul_nonneg (wt_nn hp x) (h x)
lemma av_add (p : Bias n) (f g : V n → ℝ) :
    av p (fun x ↦ f x + g x) = av p f + av p g := by simp [av, mul_add, sum_add_distrib]
lemma av_mul (p : Bias n) (r : ℝ) (f : V n → ℝ) :
    av p (fun x ↦ r * f x) = r * av p f := by
  simp only [av, mul_sum]
  exact sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
lemma av_sum {ι : Type} (p : Bias n) (s : Finset ι) (f : ι → V n → ℝ) :
    av p (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, av p (f i) := by
  simp only [av, mul_sum]
  rw [sum_comm]
lemma av_zero (p : Bias 0) (f : V 0 → ℝ) : av p f = f Fin.elim0 := by
  simp [av, weight]
  exact congrArg f (Subsingleton.elim _ _)
lemma av_succ (p : Bias (n + 1)) (f : V (n + 1) → ℝ) :
    av p f = (1 - p 0) * av (p ∘ Fin.succ) (fun x ↦ f (Fin.cons false x)) +
      p 0 * av (p ∘ Fin.succ) (fun x ↦ f (Fin.cons true x)) := by
  unfold av
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) ↦ Bool), Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  simp [Fin.consEquiv, weight, Fin.prod_univ_succ, mul_sum, mul_assoc]
@[simp] lemma av_const (p : Bias n) (r : ℝ) : av p (fun _ ↦ r) = r := by
  induction n with
  | zero => exact av_zero _ _
  | succ n ih => rw [av_succ, ih]; ring
lemma fair_ind (f : V n → Prop) :
    fair (fun x ↦ ind (f x)) = OMA.S_bourgain_p358.cubeProb f := by
  classical
  have hw (x : V n) : weight (flat n (1/2)) x = (1 / 2 : ℝ)^n := by
    have e (i : Fin n) : (if x i then flat n (1 / 2) i else 1 - flat n (1 / 2) i)
        = 1/2 := by unfold flat; split <;> norm_num
    simp only [weight, e, prod_const, card_univ, Fintype.card_fin]
  simp only [fair, av, hw, ← mul_sum, OMA.S_bourgain_p358.cubeProb, ind]
  rw [← sum_filter]
  simp [div_eq_mul_inv, mul_comm]
end P358
end
noncomputable section
namespace P358
open Finset
variable {n : ℕ} {b : ℝ}
def pair (b : ℝ) (f : V n → V n → ℝ) : ℝ :=
  av (flat n b) fun u ↦ fair (f u)
lemma pair_mono (hb : b ∈ Set.Icc (0 : ℝ) 1) {f g : V n → V n → ℝ}
    (h : ∀ u x, f u x ≤ g u x) : pair b f ≤ pair b g :=
  av_mono (valid_flat hb) fun u ↦ av_mono (half n) (h u)
lemma pair_add (f g : V n → V n → ℝ) :
    pair b (fun u x ↦ f u x + g u x) = pair b f + pair b g := by
  simp only [pair, fair, av_add]
lemma pair_mul (c : ℝ) (f : V n → V n → ℝ) :
    pair b (fun u x ↦ c * f u x) = c * pair b f := by
  simp only [pair, fair, av_mul]
lemma fair_succ (f : V (n+1) → ℝ) :
    fair f = (fair (fun x ↦ f (Fin.cons false x)) + fair (fun x ↦ f (Fin.cons true x)))/2 := by
  unfold fair
  rw [av_succ]
  unfold flat
  simp only [Function.comp_def]
  ring
def step (b : ℝ) (g : Bool → Bool → ℝ) :=
  (1-b) * ((g false false + g false true)/2) + b * ((g true false + g true true)/2)
lemma pair_succ (f : V (n+1) → V (n+1) → ℝ) :
    pair b f = step b (fun i j ↦ pair b (fun u x ↦ f (Fin.cons i u) (Fin.cons j x))) := by
  unfold pair step
  rw [av_succ]
  simp only [fair_succ, div_eq_inv_mul, av_mul, av_add, flat, Function.comp_def]
  rfl
end P358
end
noncomputable section
namespace P358
open Real Set
private lemma rising {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt f d t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f 0 ≤ f t := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf ?_ ?_ (left_mem_Icc.mpr zero_le_one) ht ht.1
  · rw [interior_Icc]
    intro x hx
    obtain ⟨_, _, h⟩ := hd x hx
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    obtain ⟨_, h, hd'⟩ := hd x hx
    rwa [hd'.deriv]
private lemma powers {t r : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hr : r ≤ 0) :
    2 ≤ (1+t)^r + (1-t)^r := by
  have hp : 0 < 1+t := by linarith [ht.1]
  have hm : 0 < 1-t := by linarith [ht.2]
  have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos hp hm)
    (show (1+t)*(1-t) ≤ 1 by nlinarith [sq_nonneg t]) hr
  rw [Real.mul_rpow hp.le hm.le] at h
  have ha := Real.rpow_nonneg hp.le r
  have hb := Real.rpow_nonneg hm.le r
  nlinarith [sq_nonneg ((1+t)^r - (1-t)^r)]
private lemma slope {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hr' : r ≤ 1) :
    2*r*t ≤ (1+t)^r - (1-t)^r := by
  let f (z : ℝ) := (1+z)^r - (1-z)^r - 2*r*z
  have hc : ContinuousOn f (Icc 0 1) := by
    unfold f
    exact (((continuous_const.add continuous_id').rpow_const (fun _ ↦ Or.inr hr.le)).sub
      ((continuous_const.sub continuous_id').rpow_const (fun _ ↦ Or.inr hr.le)) |>.sub
      (continuous_const.mul continuous_id')).continuousOn
  have h : f 0 ≤ f t := by
    apply rising hc _ ht
    intro x hx
    have d₁ := ((hasDerivAt_id' x).const_add 1).rpow_const (p := r)
      (Or.inl (by dsimp; linarith [hx.1]))
    have d₂ := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := r)
      (Or.inl (by dsimp; linarith [hx.2]))
    refine ⟨_, ?_, (d₁.sub d₂).sub ((hasDerivAt_id' x).const_mul (2*r))⟩
    nlinarith [mul_le_mul_of_nonneg_left (powers hx (sub_nonpos.mpr hr')) hr.le]
  simp [f] at h
  linarith
end P358
end
noncomputable section
namespace P358
open Real Set
variable {n : ℕ} {b : ℝ}
def bit (up : Bool) (b : ℝ) (u x : Bool) : ℝ :=
  if up then (if u || x then 1/(1+b) else 0)
  else if u then 1/2 else if x then 1 else 0
def post (up : Bool) (b : ℝ) (u x : V n) : Bias n := fun i ↦ bit up b (u i) (x i)
def expo (up : Bool) (b : ℝ) : ℝ := if up then 2/(1+b) else 2-b
def gain (up : Bool) (b : ℝ) : ℝ := if up then b else b/(2-b)
def prob (P : V n → Prop) : ℝ := fair fun x ↦ ind (P x)
lemma prob_nn (P : V n → Prop) : 0 ≤ prob P := av_nn (half n) fun _ ↦ ind_nn _
def score (up : Bool) (b : ℝ) (P : V n → Prop) (u x : V n) : ℝ :=
  av (post up b u x) fun y ↦ ind (P y)
def sectionAt (P : V (n+1) → Prop) (j : Bool) (x : V n) := P (Fin.cons j x)
end P358
end
noncomputable section
namespace P358
open Real Set Finset
variable {n : ℕ} {s : ℝ}
def support (u : V n) : Finset (Fin n) := univ.filter fun i ↦ u i = true
@[simp] lemma mem_support (u : V n) (i : Fin n) : i ∈ support u ↔ u i = true := by
  simp [support]
def edits (u x z : V n) : Finset (Fin n) :=
  univ.filter fun i ↦ u i = false ∧ x i ≠ z i
lemma contains {P : V n → Prop} (hp : 0 < prob P) : ∃ z, P z := by
  by_contra! h
  simp [prob, fair, no (h _)] at hp
lemma minimum {P : V n → Prop} (hp : 0 < prob P) (u x : V n) :
    ∃ z, P z ∧ ∀ y, P y → (edits u x z).card ≤ (edits u x y).card := by
  classical
  obtain ⟨z, hz⟩ := contains hp
  obtain ⟨m, hm, he⟩ := exists_min_image (univ.filter P) (fun y ↦ (edits u x y).card)
    ⟨z, by simp [hz]⟩
  exact ⟨m, (mem_filter.mp hm).2, fun y hy ↦ he y (by simp [hy])⟩
def best (P : V n → Prop) (u x : V n) : V n := by
  classical
  exact if h : 0 < prob P then (minimum h u x).choose else x
lemma best_spec {P : V n → Prop} (hp : 0 < prob P) (u x : V n) :
    P (best P u x) ∧ ∀ y, P y → (edits u x (best P u x)).card ≤ (edits u x y).card := by
  rw [best, dif_pos hp]
  exact (minimum hp u x).choose_spec
def repair (P : V n → Prop) (u x : V n) := edits u x (best P u x)
lemma edits_cons (i j k : Bool) (u x z : V n) :
    (edits (Fin.cons i u) (Fin.cons j x) (Fin.cons k z)).card =
    (if i = false ∧ j ≠ k then 1 else 0) + (edits u x z).card := by
  simp only [edits, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
def energy (P : V n → Prop) (s : ℝ) (u x : V n) :=
  ((1+s)/(1-s)) ^ (repair P u x).card
lemma child {P : V (n+1) → Prop} (hp : 0 < prob P) (hs : s ∈ Ioo (0 : ℝ) 1)
    (k : Bool) (hk : 0 < prob (sectionAt P k))
    (ih : prob (sectionAt P k) * pair s (energy (sectionAt P k) s) ≤ 1) (i j : Bool) :
    pair s (fun u x ↦ energy P s (Fin.cons i u) (Fin.cons j x)) ≤
      (if i = false ∧ j ≠ k then (1+s)/(1-s) else 1) / prob (sectionAt P k) := by
  let t := (1+s)/(1-s)
  have ht : 1 ≤ t := (one_le_div (by linarith [hs.2])).mpr (by linarith [hs.1])
  let a := if i = false ∧ j ≠ k then t else 1
  have ha : 0 ≤ a := by unfold a; split <;> linarith
  refine le_trans (b := pair s (n := n) (fun u x ↦ a * energy (sectionAt P k) s u x)) ?_ ?_
  · apply pair_mono (Ioo_subset_Icc_self hs)
    intro u x
    let z := best (sectionAt P k) u x
    have hz : P (Fin.cons k z) := (best_spec hk u x).1
    have he := (best_spec hp (Fin.cons i u) (Fin.cons j x)).2 _ hz
    rw [edits_cons] at he
    unfold energy repair
    refine le_trans (pow_le_pow_right₀ ht he) ?_
    rw [pow_add]
    change t ^ (if i = false ∧ j ≠ k then (1 : ℕ) else 0) * t ^ (edits u x z).card ≤
      a * t ^ (edits u x z).card
    unfold a
    split <;> simp
  · rw [pair_mul]
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀' hk).mpr ih) ha
    rwa [mul_one_div] at h
private lemma combine {a c x y z w : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a)
    (hc : 0 < c) (hac : a ≤ c) (hx : 0 < a → x ≤ 1/a)
    (hx' : x ≤ ((1+s)/(1-s))/c) (hy : y ≤ 1/c) (hz : z ≤ 1/c) (hw : w ≤ 1/c) :
    (a+c)/2*((1-s)*((x+y)/2)+s*((z+w)/2)) ≤ 1 := by
  have hp := hs.1
  have hm := sub_pos.mpr hs.2
  have h : (a+c)/2*((1-s)*((x+y)/2)+s*((z+w)/2)) ≤
      (a+c)/4*((1-s)*x+(1+s)/c) := by
    have h1 := mul_le_mul_of_nonneg_left hy hm.le
    have h2 := mul_le_mul_of_nonneg_left hz hp.le
    have h3 := mul_le_mul_of_nonneg_left hw hp.le
    rw [show (a+c)/4*((1-s)*x+(1+s)/c) =
      (a+c)/2*((1-s)*((x+1/c)/2)+s*((1/c+1/c)/2)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  apply h.trans
  by_cases h0 : c*(1-s) ≤ a*(1+s)
  · have hp' : 0 < a := pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hc hm) h0) (by linarith)
    apply le_trans (b := (a+c)/4*((1-s)*(1/a)+(1+s)/c))
    · gcongr; exact hx hp'
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr h0)]
  · push Not at h0
    have h1 := mul_le_mul_of_nonneg_left hx' hm.le
    rw [show (1-s)*((1+s)/(1-s)/c) = (1+s)/c by field_simp] at h1
    apply le_trans (b := (a+c)/4*((1+s)/c+(1+s)/c))
    · gcongr
    field_simp
    linarith
lemma moment (P : V n → Prop) (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 0 < prob P) :
    prob P * pair s (energy P s) ≤ 1 := by
  induction n with
  | zero =>
    have hp0 : P Fin.elim0 := by
      obtain ⟨z, hz⟩ := contains hp
      rwa [Subsingleton.elim z Fin.elim0] at hz
    simp [pair, prob, fair, av_zero, energy, repair, edits, yes hp0]
  | succ n ih =>
    have e : prob P = (prob (sectionAt P false) + prob (sectionAt P true))/2 :=
      fair_succ _
    have c := child hp hs
    rw [e] at hp ⊢
    rw [pair_succ]
    unfold step
    rcases le_total (prob (sectionAt P false)) (prob (sectionAt P true)) with h|h
    · have hp' : 0 < prob (sectionAt P true) := by linarith
      have h' := c true hp' (ih _ hp')
      apply combine hs (prob_nn _) hp' h
      · intro hh
        simpa only [ne_eq, not_true_eq_false, and_false, if_false] using
          c false hh (ih _ hh) false false
      · simpa only [Bool.false_eq_true, ne_eq, not_false_eq_true, and_self, if_true] using
          h' false false
      · simpa using h' false true
      · simpa using h' true false
      · simpa using h' true true
    · have hp' : 0 < prob (sectionAt P false) := by linarith
      have h' := c false hp' (ih _ hp')
      rw [add_comm (prob _), add_comm (pair _ _)]
      apply combine hs (prob_nn _) hp' h
      · intro hh
        simpa using c true hh (ih _ hh) false true
      · simpa using h' false true
      · simpa using h' false false
      · simpa using h' true false
      · simpa using h' true true
end P358
end
noncomputable section
namespace P358
open Real Set Finset
variable {n : ℕ} {s : ℝ}
def cost (P : V n → Prop) (u x : V n) : ℝ := (repair P u x).card
end P358
end
noncomputable section
namespace P358
open Real Set Finset
variable {n : ℕ} {s b : ℝ}
def mass (n : ℕ) (b r : ℝ) := av (flat n b) fun u ↦ ind ((support u).card ≤ r)
def budget (P : V n → Prop) (s : ℝ) := -log (prob P) / (2*s)
def freq (P : V n → Prop) (u : V n) (i : Fin n) :=
  prob fun x ↦ i ∈ repair P u x
end P358
end
noncomputable section
namespace P358
open Real Set Finset
variable {n : ℕ} {b : ℝ} {up : Bool}
def Allowed (up : Bool) (P : V n → Prop) : Prop :=
  up = true → ∀ x y, x ≤ y → P x → P y
def Agrees (T : Finset (Fin n)) (x y : V n) : Prop := ∀ i ∈ T, x i = y i
def Blocks (P : V n → Prop) (T : Finset (Fin n)) (x : V n) : Prop :=
  ∀ y, Agrees T x y → ¬P y
def Survives (P : V n → Prop) (S : Finset (Fin n)) (x : V n) (T : Finset (Fin n)) :=
  Disjoint T S ∧ Blocks P T x
def Winner (P : V n → Prop) (S : Finset (Fin n)) (x : V n) :=
  ∃ y, P y ∧ ∀ i, i ∉ S → x i = y i
def risk (P : V n → Prop) (S : Finset (Fin n)) (x : V n) : ℝ := by
  classical
  exact ((univ : Finset (Finset (Fin n))).image fun T ↦
    if Survives P S x T then (T.card : ℝ)⁻¹ else 0).max' (univ_nonempty.image _)
lemma posterior_match {u x y : V n} (hw : weight (post up b u x) y ≠ 0)
    {i : Fin n} (hu : i ∉ support u) (hx : up = true → x i = false) : y i = x i := by
  by_contra hn
  have h0 : u i = false := by simpa using hu
  apply hw
  apply prod_eq_zero (mem_univ i)
  cases up <;> cases he : x i <;> cases hy : y i <;>
    simp_all [post, bit]
lemma meets {P : V n → Prop} (hm : Allowed up P) (hp : 0 < prob P)
    {u d x y : V n} {H T : Finset (Fin n)}
    (hw : weight (post up b d x) y ≠ 0)
    (ht : Survives P (support u ∪ H ∪ support d) x T) :
    ∃ i ∈ T, i ∈ repair P u y := by
  by_contra! h
  have eq (i : Fin n) (hi : i ∈ T) (hx : up = true → x i = false) :
      best P u y i = x i := by
    have hu := Finset.disjoint_left.mp ht.1 hi
    simp only [Finset.mem_union, not_or] at hu
    have he := posterior_match hw hu.2 hx
    have hu0 : u i = false := by simpa using hu.1.1
    have hr := h i hi
    simp [repair, edits, hu0] at hr
    exact hr.symm.trans he
  have he := (best_spec hp u y).1
  cases up
  · exact ht.2 _ (fun i hi ↦ (eq i hi (by simp)).symm) he
  · apply ht.2 (best P u y ⊔ x) _ (hm rfl _ _ le_sup_left he)
    intro i hi
    change x i = (best P u y i ⊔ x i)
    cases hx : x i with
    | false => rw [eq i hi (fun _ ↦ hx), hx]; rfl
    | true => cases best P u y i <;> rfl
end P358
end
noncomputable section
namespace P358
open Real Set Finset
variable {n : ℕ} {b : ℝ} {up : Bool}
lemma prob_le (P : V n → Prop) : prob P ≤ 1 := by
  rw [← av_const (flat n (1/2)) 1]
  apply av_mono (half n)
  intro x
  unfold ind
  split <;> norm_num
end P358
end
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ}
abbrev Pattern (n : ℕ) := Finset (Fin n) × V n
def canon (T : Finset (Fin n)) (x : V n) : V n :=
  fun i ↦ if i ∈ T then x i else false
def certs (P : V n → Prop) : Finset (Pattern n) := by
  classical
  exact univ.filter fun p ↦ canon p.1 p.2 = p.2 ∧ Blocks P p.1 p.2 ∧
    ∀ U, U ⊂ p.1 → ¬ Blocks P U p.2
def longMatch (w : ℕ) (p : Pattern n) (x : V n) := w < p.1.card ∧ Agrees p.1 x p.2
lemma prob_not (P : V n → Prop) : prob (fun x ↦ ¬ P x) = 1 - prob P := by
  have h (x) : ind (¬ P x) + ind (P x) = 1 := by
    by_cases hx : P x <;> simp [hx]
  apply eq_sub_iff_add_eq.mpr
  unfold prob fair
  rw [← av_add]
  simp only [h, av_const]
end P358
end
noncomputable section
namespace P358
open Real Finset
def cutoff (n m : ℕ) : ℕ := ⌈(log (m+1) + log n) / log 2⌉₊
end P358
end
noncomputable section
namespace P358
open Real Set
variable {n : ℕ} {a b t β : ℝ} {up : Bool}
lemma gap (m : Bool) (ha : a ∈ Ioo (0:ℝ) 1) (_hb : b ∈ Ioo (0:ℝ) 1) (hle : b ≤ a) :
    0 ≤ gain m a - gain m b ∧ gain m a - gain m b ≤ 2*(a-b) := by
  cases m
  · have h1 : 1 < 2-a := by linarith [ha.2]
    have h2 : 1 < 2-b := by linarith
    have h3 : 1 ≤ (2-a)*(2-b) := one_le_mul_of_one_le_of_one_le h1.le h2.le
    have e : gain false a - gain false b = 2*(a-b)/((2-a)*(2-b)) := by
      have ha' : 0 < 2-a := by linarith
      have hb' : 0 < 2-b := by linarith
      simp only [gain, Bool.false_eq_true, if_false]
      field_simp
      ring
    rw [e]
    have he := sub_nonneg.mpr hle
    exact ⟨div_nonneg (by positivity) (by linarith), div_le_self (by positivity) h3⟩
  · simp only [gain, if_true]
    constructor <;> linarith
def rate (g : ℝ) (n : ℕ) := (log n)^(2+3*g) / (n:ℝ)^g
def factor (β g : ℝ) := 2*(β+1)*((β+1)^g)*exp 10
end P358
end
noncomputable section
namespace P358
open Real Set
variable {n : ℕ} {a β : ℝ} {up : Bool}
def err (β g : ℝ) (n m : ℕ) :=
  (cutoff n m : ℝ) * (factor β g * rate g n) + (n:ℝ)⁻¹
end P358
end
noncomputable section
namespace P358
open Real Filter
open scoped Topology Asymptotics
def Few (g : ℝ) (m : ℕ → ℕ) :=
  Tendsto (fun n ↦ log ((m n:ℝ)+1) * rate g n) atTop (𝓝 0)
lemma log_power_small (r : ℝ) {g : ℝ} (hg : 0 < g) :
    Tendsto (fun n : ℕ ↦ log n ^ r / (n:ℝ)^g) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop r hg).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
lemma eventually_log : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
end P358
end
noncomputable section
namespace P358
open Real Filter Finset OMA.S_bourgain_p358
open scoped Topology
abbrev Rule (n : ℕ) := V n → Bool
def accepts {n : ℕ} (f : Rule n) (x : V n) : Prop := f x = true
def count {n : ℕ} (f : Rule n) := (certs (accepts f)).card
lemma prob_accepts {n : ℕ} (f : Rule n) : prob (accepts f) = expectation f := fair_ind _
lemma winner_iff {n : ℕ} (f : Rule n) (S : Finset (Fin n)) :
    prob (Winner (accepts f) S) = expectation f + Iplus f S := by
  rw [prob, fair_ind, Iplus]
  unfold Winner accepts
  ring
lemma pad {n : ℕ} {S T : Finset (Fin n)} (h : S ⊆ T) (P : V n → Prop) :
    prob (Winner P S) ≤ prob (Winner P T) := by
  apply av_mono (half n)
  intro x
  by_cases hw : Winner P S x
  · have ht : Winner P T x := by
      obtain ⟨y,hy,he⟩ := hw
      exact ⟨y,hy, fun i hi ↦ he i (fun hi' ↦ hi (h hi'))⟩
    rw [yes hw, yes ht]
  · rw [no hw]
    exact ind_nn _
end P358
end
noncomputable section
namespace P358
open Real Filter Finset OMA.S_bourgain_p358
variable {n : ℕ}
def PositiveCNF (f : Rule n) (C : Finset (Finset (Fin n))) : Prop :=
  ∀ x, f x = true ↔ ∀ E ∈ C, ∃ i ∈ E, x i = true
lemma PositiveCNF.mono {f : Rule n} {C} (h : PositiveCNF f C) : Monotone f := by
  intro x y he
  cases hx : f x with
  | false => cases f y <;> decide
  | true =>
    have hy : f y = true := by
      apply (h y).mpr
      intro E hE
      obtain ⟨i,hi,hx'⟩ := (h x).mp hx E hE
      exact ⟨i,hi,Bool.eq_true_of_true_le (hx' ▸ he i)⟩
    rw [hy]
lemma PositiveCNF.card {f : Rule n} {C} (h : PositiveCNF f C) : count f ≤ C.card := by
  classical
  let code : Finset (Fin n) → Pattern n := fun E ↦ (E,fun _ ↦ false)
  suffices hh : certs (accepts f) ⊆ C.image code from
    (Finset.card_le_card hh).trans (Finset.card_image_le)
  rintro ⟨T,x⟩ hp
  unfold certs at hp
  obtain ⟨_,hc,hb,hm⟩ := mem_filter.mp hp
  let y (i : Fin n) := if i ∈ T then x i else true
  have he : ¬ f y = true := hb y (by intro i hi; simp [y,hi])
  rw [h] at he
  push Not at he
  obtain ⟨E,hE,h0⟩ := he
  have ht : E ⊆ T := by
    intro i hi
    by_contra hn
    have := h0 i hi
    simp [y,hn] at this
  have hx (i) (hi : i ∈ E) : x i = false := by
    simpa [y, ht hi] using h0 i hi
  have hblock : Blocks (accepts f) E x := by
    intro z hz h'
    obtain ⟨i,hi,hi'⟩ := (h z).mp h' E hE
    have eq := hz i hi
    simp [hi',hx i hi] at eq
  have het : E = T := by
    by_contra hn
    exact hm E (Finset.ssubset_iff_subset_ne.mpr ⟨ht,hn⟩) hblock
  subst E
  refine mem_image.mpr ⟨T,hE,?_⟩
  have hh : x = fun _ ↦ false := by
    funext i
    by_cases hi : i ∈ T
    · exact hx _ hi
    · have heq : canon T x i = x i := congrFun hc i
      simpa [canon,hi] using heq.symm
  rw [hh]
end P358
end
end

-- P358Proof.RateSparseDyadic
section
noncomputable section
namespace P358.SparseDyadic
open Finset
variable {ι : Type*} [DecidableEq ι] {D : Finset ι → ℝ}
def Diminishing (D : Finset ι → ℝ) : Prop :=
  ∀ s t : Finset ι, s ⊆ t → ∀ i : ι, D (insert i t) - D t ≤ D (insert i s) - D s
def gap (D : Finset ι → ℝ) (s : Finset ι) : ℝ :=
  D s - ∑ i ∈ s, (D s - D (s.erase i))
def level (D : Finset ι → ℝ) : ℕ → Finset ι → ℝ
  | 0, s => D s
  | j + 1, s => (∑ t ∈ s.powerset, level D j t) / (s.powerset.card : ℝ)
omit [DecidableEq ι] in
private lemma card_pos_real (s : Finset ι) : (0 : ℝ) < s.powerset.card := by
  exact_mod_cast card_pos.mpr (powerset_nonempty s)
private lemma add_many (hd : Diminishing D) (s t : Finset ι) :
    D (s ∪ t) - D t ≤ ∑ i ∈ s, (D (insert i t) - D t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [insert_union, sum_insert hi]
    linarith only [ih, hd t (s ∪ t) subset_union_right i]
private lemma pair_masks (D : Finset ι → ℝ) (s : Finset ι) {i : ι} (hi : i ∈ s) :
    ∑ t ∈ s.powerset, (D (insert i t) - D t) =
      ∑ t ∈ s.powerset, (D t - D (t.erase i)) := by
  let flip (t : Finset ι) := if i ∈ t then t.erase i else insert i t
  have maps (t : Finset ι) (ht : t ∈ s.powerset) : flip t ∈ s.powerset := by
    rw [mem_powerset] at ht ⊢
    dsimp [flip]
    split
    · exact (erase_subset i t).trans ht
    · exact insert_subset hi ht
  have inv (t : Finset ι) : flip (flip t) = t := by
    by_cases h : i ∈ t
    · simp [flip, h, insert_erase h]
    · simp [flip, h, erase_insert h]
  refine sum_bij' (fun t _ ↦ flip t) (fun t _ ↦ flip t) maps maps
    (fun t _ ↦ inv t) (fun t _ ↦ inv t) ?_
  intro t _
  by_cases h : i ∈ t
  · simp [flip, h, insert_eq_of_mem h]
  · simp [flip, h, erase_insert h]
private lemma first_step (hd : Diminishing D) (s : Finset ι) :
    D s + level (gap D) 1 s ≤ 2 * level D 1 s := by
  have hsum : ∑ t ∈ s.powerset, (D s - D t) ≤
      ∑ t ∈ s.powerset, ∑ i ∈ t, (D t - D (t.erase i)) := by
    calc
      _ ≤ ∑ t ∈ s.powerset, ∑ i ∈ s, (D (insert i t) - D t) := by
        refine sum_le_sum fun t ht ↦ ?_
        simpa only [union_eq_left.mpr (mem_powerset.mp ht)] using add_many hd s t
      _ = ∑ t ∈ s.powerset, ∑ i ∈ s, (D t - D (t.erase i)) := by
        rw [sum_comm, sum_comm (s := s.powerset)]
        exact sum_congr rfl fun _ hi ↦ pair_masks D s hi
      _ = _ := by
        refine sum_congr rfl fun t ht ↦ (sum_subset (mem_powerset.mp ht) ?_).symm
        intro i _ hi
        rw [erase_eq_of_notMem hi, sub_self]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  simp only [level, gap]
  rw [sum_sub_distrib]
  have hpos := card_pos_real s
  field_simp
  linarith only [hsum]
theorem step (hd : Diminishing D) (j : ℕ) (s : Finset ι) :
    level D j s + level (gap D) (j+1) s ≤ 2 * level D (j+1) s := by
  induction j generalizing s with
  | zero => exact first_step hd s
  | succ j ih =>
    have h := sum_le_sum (s := s.powerset) fun t _ ↦ ih t
    rw [sum_add_distrib, ← mul_sum] at h
    change (∑ t ∈ s.powerset, level D j t) / (s.powerset.card : ℝ) +
      (∑ t ∈ s.powerset, level (gap D) (j+1) t) / (s.powerset.card : ℝ) ≤
      2 * ((∑ t ∈ s.powerset, level D (j+1) t) / (s.powerset.card : ℝ))
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (card_pos_real s).le
private lemma pair_complements (w : ι → ℝ) (s : Finset ι) :
    2 * ∑ t ∈ s.powerset, ∑ i ∈ t, w i = (s.powerset.card : ℝ) * ∑ i ∈ s, w i := by
  have maps (t : Finset ι) (_ : t ∈ s.powerset) : s \ t ∈ s.powerset :=
    mem_powerset.mpr sdiff_subset
  have inv (t : Finset ι) (ht : t ∈ s.powerset) : s \ (s \ t) = t :=
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
  have eq : ∑ t ∈ s.powerset, ∑ i ∈ t, w i =
      ∑ t ∈ s.powerset, ∑ i ∈ s \ t, w i := by
    refine sum_bij' (fun t _ ↦ s \ t) (fun t _ ↦ s \ t) maps maps inv inv ?_
    intro t ht
    rw [inv t ht]
  rw [two_mul]
  conv_lhs => lhs; rw [eq]
  rw [← sum_add_distrib]
  have h : ∀ t ∈ s.powerset, (∑ i ∈ s \ t, w i) + ∑ i ∈ t, w i = ∑ i ∈ s, w i :=
    fun _ ht ↦ sum_sdiff (mem_powerset.mp ht)
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
theorem terminal (hd : Diminishing D) (h0 : D ∅ = 0) (j : ℕ) (s : Finset ι) :
    2 ^ j * level D j s ≤ ∑ i ∈ s, D {i} := by
  induction j generalizing s with
  | zero => simpa [level, h0] using add_many hd s ∅
  | succ j ih =>
    have h := sum_le_sum (s := s.powerset) fun t _ ↦ ih t
    rw [← mul_sum] at h
    rw [level, pow_succ', ← mul_div_assoc, div_le_iff₀ (card_pos_real s)]
    linarith only [h, pair_complements (fun i ↦ D {i}) s]
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseHidden
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {ι : Type*} {w : Finset (ι → Bool)} {s t : Finset ι}
variable {x y : ι → Bool}
def cell (w : Finset (ι → Bool)) (s : Finset ι) (x : ι → Bool) : Finset (ι → Bool) :=
  w.filter fun z ↦ ∀ j ∉ s, z j = x j
def count (w : Finset (ι → Bool)) (s : Finset ι) (x : ι → Bool) : ℝ :=
  (cell w s x).card
def residual (w : Finset (ι → Bool)) (s : Finset ι) : ℝ :=
  s.card * log 2 - (∑ x ∈ w, log (count w s x)) / w.card
lemma mem_cell : x ∈ cell w s y ↔ x ∈ w ∧ ∀ j ∉ s, x j = y j := by
  exact mem_filter
private lemma self_mem (s : Finset ι) (hx : x ∈ w) : x ∈ cell w s x :=
  mem_cell.mpr ⟨hx, fun _ _ ↦ rfl⟩
lemma count_pos (s : Finset ι) (hx : x ∈ w) : 0 < count w s x := by
  unfold count
  exact_mod_cast card_pos.mpr ⟨x, self_mem s hx⟩
private lemma cell_eq (hst : s ⊆ t) (hx : x ∈ cell w s y) :
    cell w t x = cell w t y := by
  ext z
  rw [mem_cell, mem_cell]
  have hxy := (mem_cell.mp hx).2
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun hj ↦
    by rw [hxy j (fun h ↦ hj (hst h))]
private lemma swap_cells (w : Finset (ι → Bool)) (s : Finset ι)
    (f : (ι → Bool) → (ι → Bool) → ℝ) :
    ∑ x ∈ w, ∑ y ∈ cell w s x, f x y = ∑ y ∈ w, ∑ x ∈ cell w s y, f x y := by
  simp only [cell, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  exact if_congr (forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm) rfl rfl
theorem residual_empty (w : Finset (ι → Bool)) : residual w ∅ = 0 := by
  have h (x : ι → Bool) (hx : x ∈ w) : cell w ∅ x = {x} := by
    ext z
    rw [mem_cell, mem_singleton]
    exact ⟨fun hz ↦ funext fun j ↦ hz.2 j (notMem_empty _),
      fun hz ↦ hz.symm ▸ ⟨hx, fun _ _ ↦ rfl⟩⟩
  have hz : ∑ x ∈ w, log (count w ∅ x) = 0 := by
    exact sum_eq_zero fun x hx ↦ by simp [count, h x hx]
  simp [residual, hz]
variable [DecidableEq ι] {i : ι}
private lemma child (hi : i ∉ s) (hx : x ∈ cell w (insert i s) y) :
    (cell w (insert i s) y).filter (fun z ↦ z i = x i) = cell w s x := by
  have hxy := (mem_cell.mp hx).2
  ext z
  rw [mem_filter, mem_cell, mem_cell]
  constructor
  · rintro ⟨⟨hz, hzy⟩, hzi⟩
    refine ⟨hz, fun j hj ↦ ?_⟩
    by_cases h : j = i
    · exact h ▸ hzi
    · have h' : j ∉ insert i s := by simp [h, hj]
      exact (hzy j h').trans (hxy j h').symm
  · rintro ⟨hz, hzx⟩
    exact ⟨⟨hz, fun j hj ↦ (hzx j (fun h ↦ hj (mem_insert_of_mem h))).trans (hxy j hj)⟩,
      hzx i hi⟩
private lemma sign_bound (hi : i ∉ s) (y : ι → Bool) (b : Bool)
    (V : Bool → ℝ) (hv : 0 ≤ V b) :
    ∑ x ∈ (cell w (insert i s) y).filter (fun z ↦ z i = b), V (x i) / count w s x ≤
      V b := by
  let E := (cell w (insert i s) y).filter (fun z ↦ z i = b)
  have hc : ∀ x ∈ E, V (x i) / count w s x = V b / E.card := by
    intro x hx
    obtain ⟨hxy, hxb⟩ := mem_filter.mp hx
    have hcell := child hi hxy
    rw [hxb] at hcell
    rw [hxb, count, ← hcell]
  rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
  by_cases h : E.card = 0
  · simpa [h] using hv
  · exact le_of_eq (mul_div_cancel₀ _ (by exact_mod_cast h))
private lemma forecast_sum (hi : i ∉ s) (V : (ι → Bool) → Bool → ℝ)
    (hprob : ∀ y ∈ w, V y true + V y false = 1)
    (hn : ∀ y ∈ w, ∀ b, 0 ≤ V y b)
    (hfixed : ∀ y ∈ w, ∀ x ∈ cell w (insert i s) y, V x = V y) :
    ∑ x ∈ w, V x (x i) / (count w s x / count w (insert i s) x) ≤ (w.card : ℝ) := by
  calc
    _ = ∑ x ∈ w, ∑ y ∈ cell w (insert i s) x, V y (x i) / count w s x := by
      refine sum_congr rfl fun x hx ↦ ?_
      have h : ∀ y ∈ cell w (insert i s) x,
          V y (x i) / count w s x = V x (x i) / count w s x :=
        fun y hy ↦ by rw [hfixed x hx y hy]
      rw [sum_congr rfl h, sum_const, nsmul_eq_mul, div_div_eq_mul_div]
      unfold count
      ring
    _ = ∑ y ∈ w, ∑ x ∈ cell w (insert i s) y, V y (x i) / count w s x :=
      swap_cells w (insert i s) _
    _ ≤ ∑ _y ∈ w, (1 : ℝ) := by
      refine sum_le_sum fun y hy ↦ ?_
      rw [← sum_filter_add_sum_filter_not _ (fun x : ι → Bool ↦ x i = true), ← hprob y hy]
      simpa using add_le_add (sign_bound (w := w) hi y true (V y) (hn y hy true))
        (sign_bound (w := w) hi y false (V y) (hn y hy false))
    _ = _ := by simp
private lemma log_forecast (hi : i ∉ s) (V : (ι → Bool) → Bool → ℝ)
    (hprob : ∀ y ∈ w, V y true + V y false = 1)
    (hn : ∀ y ∈ w, ∀ b, 0 ≤ V y b)
    (hfixed : ∀ y ∈ w, ∀ x ∈ cell w (insert i s) y, V x = V y)
    (hp : ∀ x ∈ w, 0 < V x (x i)) :
    ∑ x ∈ w, log (V x (x i)) ≤
      ∑ x ∈ w, log (count w s x / count w (insert i s) x) := by
  have h := forecast_sum hi V hprob hn hfixed
  have point (x) (hx : x ∈ w) :
      log (V x (x i)) - log (count w s x / count w (insert i s) x) ≤
      V x (x i) / (count w s x / count w (insert i s) x) - 1 := by
    have hpos := div_pos (count_pos s hx) (count_pos (insert i s) hx)
    rw [← log_div (hp x hx).ne' hpos.ne']
    exact log_le_sub_one_of_pos (div_pos (hp x hx) hpos)
  have hsum := sum_le_sum point
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum
  linarith only [hsum, h]
private lemma increment (w : Finset (ι → Bool)) (hi : i ∉ s) :
    residual w (insert i s) - residual w s =
      log 2 + (∑ x ∈ w, log (count w s x / count w (insert i s) x)) / w.card := by
  have he (x) (hx : x ∈ w) :
      log (count w s x / count w (insert i s) x) =
        log (count w s x) - log (count w (insert i s) x) :=
    log_div (count_pos s hx).ne' (count_pos _ hx).ne'
  rw [sum_congr rfl he, sum_sub_distrib, residual, residual, card_insert_of_notMem hi]
  push_cast
  ring
private lemma increment_nonneg (hw : w.Nonempty) (hi : i ∉ s) :
    0 ≤ residual w (insert i s) - residual w s := by
  have h := log_forecast (w := w) hi (fun _ _ ↦ 1/2)
    (by intros; norm_num) (by intros; norm_num) (by intros; rfl) (by intros; norm_num)
  have hc : (0 : ℝ) < w.card := by exact_mod_cast card_pos.mpr hw
  rw [sum_const, nsmul_eq_mul, one_div, log_inv] at h
  rw [increment w hi, add_comm, ← neg_le_iff_add_nonneg, le_div_iff₀ hc]
  linarith only [h]
theorem residual_diminishing (hw : w.Nonempty) : Diminishing (residual w) := by
  intro s t hst i
  by_cases his : i ∈ s
  · rw [insert_eq_of_mem his, insert_eq_of_mem (hst his), sub_self, sub_self]
  by_cases hit : i ∈ t
  · rw [insert_eq_of_mem hit, sub_self]
    exact increment_nonneg hw his
  let V (y : ι → Bool) (b : Bool) : ℝ :=
    ((cell w (insert i t) y).filter (fun z ↦ z i = b)).card / count w (insert i t) y
  have hprob (y) (hy : y ∈ w) : V y true + V y false = 1 := by
    have h := card_filter_add_card_filter_not (s := cell w (insert i t) y)
      (fun z ↦ z i = true)
    have hc := count_pos (insert i t) hy
    simp only [Bool.not_eq_true] at h
    unfold V
    rw [← add_div, ← Nat.cast_add, h]
    exact div_self hc.ne'
  have hn (y) (_ : y ∈ w) (b) : 0 ≤ V y b := by unfold V count; positivity
  have hfixed (y) (_ : y ∈ w) (x) (hx : x ∈ cell w (insert i s) y) : V x = V y := by
    funext b
    unfold V count
    rw [cell_eq (insert_subset_insert i hst) hx]
  have he (x) (hx : x ∈ w) : V x (x i) = count w t x / count w (insert i t) x := by
    unfold V
    rw [child hit (self_mem (insert i t) hx)]
    rfl
  have hp (x) (hx : x ∈ w) : 0 < V x (x i) := by
    rw [he x hx]
    exact div_pos (count_pos _ hx) (count_pos _ hx)
  have h := log_forecast his V hprob hn hfixed hp
  rw [sum_congr rfl (fun x hx ↦ congrArg log (he x hx))] at h
  rw [increment w his, increment w hit]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity))
def uniqueRate (w : Finset (ι → Bool)) (i : ι) : ℝ :=
  ((w.filter fun x ↦ (cell w {i} x).card = 1).card : ℝ) / w.card
omit [DecidableEq ι] in
private lemma singleton_bound (w : Finset (ι → Bool)) (x : ι → Bool) (i : ι) :
    (cell w {i} x).card ≤ 2 := by
  calc
    _ ≤ (univ : Finset Bool).card := by
      refine card_le_card_of_injOn (fun z : ι → Bool ↦ z i) (fun _ _ ↦ mem_univ _) ?_
      intro a ha b hb hab
      funext j
      by_cases h : j = i
      · subst j
        exact hab
      · have hn : j ∉ ({i} : Finset ι) := by simp [h]
        exact ((mem_cell.mp ha).2 j hn).trans ((mem_cell.mp hb).2 j hn).symm
    _ = 2 := by simp
omit [DecidableEq ι] in
theorem residual_singleton (hw : w.Nonempty) (i : ι) :
    residual w {i} = log 2 * uniqueRate w i := by
  have hs : (∑ x ∈ w, (log 2 - log (count w {i} x))) =
      ((w.filter fun x ↦ (cell w {i} x).card = 1).card : ℝ) * log 2 := by
    calc
      _ = ∑ x ∈ w, if (cell w {i} x).card = 1 then log 2 else 0 := by
        refine sum_congr rfl fun x hx ↦ ?_
        have hl := card_pos.mpr ⟨x, self_mem {i} hx⟩
        have hu := singleton_bound w x i
        by_cases h : (cell w {i} x).card = 1
        · simp [count, h]
        · have ht : (cell w {i} x).card = 2 := by omega
          simp [count, ht]
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
  have hc : (0 : ℝ) < w.card := by exact_mod_cast card_pos.mpr hw
  unfold residual uniqueRate
  rw [card_singleton]
  push_cast
  field_simp
  linarith only [hs]
variable [Fintype ι]
omit [DecidableEq ι] in
theorem residual_univ (hw : w.Nonempty) :
    residual w univ = log ((2 : ℝ) ^ Fintype.card ι / w.card) := by
  have hc : (0 : ℝ) < w.card := by exact_mod_cast card_pos.mpr hw
  have he (x : ι → Bool) : cell w univ x = w := by ext; simp [mem_cell]
  simp only [residual, count, he, card_univ, sum_const, nsmul_eq_mul]
  rw [log_div (by positivity) hc.ne', log_pow, mul_div_cancel_left₀ _ hc.ne']
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseMasks
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {ι : Type*} [DecidableEq ι] {w : Finset (ι → Bool)}
def maskWeight (h : ℝ) (s t : Finset ι) : ℝ :=
  ∏ i ∈ s, if i ∈ t then h else 1 - h
private lemma level_insert (D : Finset ι → ℝ) (j : ℕ) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    level D j (insert i s) = (1 - (1/2 : ℝ)^j) * level D j s +
      (1/2 : ℝ)^j * level (fun t ↦ D (insert i t)) j s := by
  induction j generalizing s with
  | zero => simp [level]
  | succ j ih =>
    have h : ∀ t ∈ s.powerset, level D j (insert i t) =
        (1 - (1/2 : ℝ)^j) * level D j t +
        (1/2 : ℝ)^j * level (fun u ↦ D (insert i u)) j t :=
      fun _ ht ↦ ih (fun hx ↦ hi (mem_powerset.mp ht hx))
    rw [level, sum_powerset_insert hi, sum_congr rfl h, sum_add_distrib, ← mul_sum,
      ← mul_sum, level, level, card_powerset, card_powerset, card_insert_of_notMem hi,
      pow_succ, pow_succ]
    push_cast
    ring
omit [DecidableEq ι] in
private lemma level_empty (D : Finset ι → ℝ) (j : ℕ) : level D j ∅ = D ∅ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [level]; simp [ih]
theorem level_eq_masks (D : Finset ι → ℝ) (j : ℕ) (s : Finset ι) :
    level D j s = ∑ t ∈ s.powerset, maskWeight ((1/2)^j) s t * D t := by
  induction s using Finset.induction_on generalizing D with
  | empty => simp [level_empty, maskWeight]
  | @insert i s hi ih =>
    rw [level_insert _ _ hi, ih, ih, sum_powerset_insert hi, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun t ht ↦ ?_
      have hit : i ∉ t := fun h ↦ hi (mem_powerset.mp ht h)
      rw [maskWeight, maskWeight, prod_insert hi, if_neg hit, mul_assoc]
    · refine sum_congr rfl fun t _ ↦ ?_
      rw [maskWeight, maskWeight, prod_insert hi, if_pos (mem_insert_self _ _), mul_assoc]
      have h : ∀ k ∈ s, k ∈ insert i t ↔ k ∈ t := fun k hk ↦ by
        have hki : k ≠ i := fun e ↦ hi (e ▸ hk)
        simp [hki]
      exact congrArg (fun z ↦ (1/2 : ℝ)^j * (z * D (insert i t)))
        (prod_congr rfl fun k hk ↦ if_congr (h k hk).symm rfl rfl)
def totalCorrelation (w : Finset (ι → Bool)) (s : Finset ι) : ℝ :=
  (∑ x ∈ w, log ((1 / count w s x) /
    ∏ i ∈ s, count w (s.erase i) x / count w s x)) / w.card
omit [DecidableEq ι] in
private def loss (w : Finset (ι → Bool)) (x : ι → Bool) (s : Finset ι) : ℝ :=
  s.card * log 2 - log (count w s x)
omit [DecidableEq ι] in
private lemma residual_eq_mean (hw : w.Nonempty) (s : Finset ι) :
    residual w s = (∑ x ∈ w, loss w x s) / w.card := by
  have hc : (0 : ℝ) < w.card := by exact_mod_cast card_pos.mpr hw
  simp only [loss, residual, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [sub_div, mul_div_cancel_left₀ _ hc.ne']
private lemma gap_loss {x : ι → Bool} (hx : x ∈ w) (s : Finset ι) :
    gap (loss w x) s = log ((1 / count w s x) /
      ∏ i ∈ s, count w (s.erase i) x / count w s x) := by
  have hc (t : Finset ι) : 0 < count w t x := count_pos t hx
  have hp (i : ι) (_ : i ∈ s) : count w (s.erase i) x / count w s x ≠ 0 :=
    (div_pos (hc _) (hc _)).ne'
  have he (i : ι) (hi : i ∈ s) :
      loss w x s - loss w x (s.erase i) =
        log 2 + log (count w (s.erase i) x / count w s x) := by
    have he' : ((s.erase i).card : ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hi
    rw [loss, loss, log_div (hc _).ne' (hc _).ne', ← he']
    ring
  rw [gap, sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul,
    log_div (one_div_pos.mpr (hc _)).ne' (prod_ne_zero_iff.mpr hp), log_prod hp,
    one_div, log_inv, loss]
  ring
theorem gap_eq_totalCorrelation (hw : w.Nonempty) :
    gap (residual w) = totalCorrelation w := by
  funext s
  rw [gap, totalCorrelation, ← sum_congr rfl (fun x hx ↦ gap_loss hx s)]
  simp_rw [residual_eq_mean hw, gap]
  conv_rhs => rw [sum_sub_distrib, sum_comm (s := w), sub_div]
  congr 1
  conv_rhs => rw [sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_sub_distrib, sub_div]
variable [Fintype ι]
def delta (w : Finset (ι → Bool)) (h : ℝ) : ℝ :=
  ∑ t ∈ (univ : Finset ι).powerset, maskWeight h univ t * totalCorrelation w t
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseGain
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ} {P : V n → Prop} {x y : V n}
def wins (P : V n → Prop) : Finset (V n) := univ.filter P
private lemma mem_wins : x ∈ wins P ↔ P x := by simp [wins]
lemma prob_wins (P : V n → Prop) : prob P = (wins P).card / (2 : ℝ)^n :=
  fair_ind P
lemma wins_nonempty (hp : 0 < prob P) : (wins P).Nonempty := by
  rw [prob_wins] at hp
  have hc := (div_pos_iff_of_pos_right (show (0 : ℝ) < 2^n by positivity)).mp hp
  exact card_pos.mp (by exact_mod_cast hc)
private def neighbor (i : Fin n) (x : V n) : V n :=
  fun j ↦ if j = i then !(x i) else x j
private lemma neighbor_twice (i : Fin n) (x : V n) : neighbor i (neighbor i x) = x := by
  funext j
  by_cases h : j = i <;> simp [neighbor, h]
private lemma neighbor_ne (i : Fin n) (x : V n) : neighbor i x ≠ x := by
  intro h
  have e := congrFun h i
  simp [neighbor] at e
private lemma either_end {i : Fin n} (h : ∀ j ∉ ({i} : Finset (Fin n)), y j = x j) :
    y = x ∨ y = neighbor i x := by
  by_cases he : y i = x i
  · left
    funext j
    by_cases hj : j = i
    · exact hj ▸ he
    · exact h j (by simp [hj])
  · right
    funext j
    by_cases hj : j = i
    · subst j
      simp only [neighbor, if_true]
      cases ha : y i <;> cases hb : x i <;> simp_all
    · simpa [neighbor, hj] using h j (by simp [hj])
private lemma reaches (P : V n → Prop) (i : Fin n) (x : V n) :
    Winner P {i} x ↔ P x ∨ P (neighbor i x) := by
  constructor
  · rintro ⟨y, hy, h⟩
    rcases either_end (fun j hj ↦ (h j hj).symm) with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr hy
  · rintro (hx | hx)
    · exact ⟨x, hx, fun _ _ ↦ rfl⟩
    · refine ⟨neighbor i x, hx, fun j hj ↦ ?_⟩
      simp only [mem_singleton] at hj
      simp [neighbor, hj]
private lemma unique_iff (hx : P x) (i : Fin n) :
    (cell (wins P) {i} x).card = 1 ↔ ¬ P (neighbor i x) := by
  have hm : x ∈ cell (wins P) {i} x := mem_cell.mpr ⟨mem_wins.mpr hx, fun _ _ ↦ rfl⟩
  rw [card_eq_one]
  constructor
  · rintro ⟨z, hz⟩ hn
    have hu : neighbor i x ∈ cell (wins P) {i} x := by
      refine mem_cell.mpr ⟨mem_wins.mpr hn, fun j hj ↦ ?_⟩
      simp only [mem_singleton] at hj
      simp [neighbor, hj]
    rw [hz, mem_singleton] at hm hu
    exact neighbor_ne i x (hu.trans hm.symm)
  · intro hn
    refine ⟨x, ?_⟩
    ext y
    rw [mem_singleton]
    refine ⟨fun hy ↦ ?_, fun he ↦ he.symm ▸ hm⟩
    obtain ⟨hyw, h⟩ := mem_cell.mp hy
    exact (either_end h).resolve_right (fun he ↦ hn (he ▸ mem_wins.mp hyw))
theorem uniqueRate_eq_gain (hp : 0 < prob P) (i : Fin n) :
    uniqueRate (wins P) i = (prob (Winner P {i}) - prob P) / prob P := by
  let A := (wins P).filter fun x ↦ (cell (wins P) {i} x).card = 1
  let B := wins (Winner P {i}) \ wins P
  have ha (x : V n) : x ∈ A ↔ P x ∧ ¬ P (neighbor i x) := by
    simp only [A, mem_filter, mem_wins]
    exact and_congr_right fun hx ↦ unique_iff hx i
  have hb (x : V n) : x ∈ B ↔ P (neighbor i x) ∧ ¬ P x := by
    simp only [B, mem_sdiff, mem_wins, reaches]
    tauto
  have hcard : A.card = B.card := by
    refine card_bij' (fun x _ ↦ neighbor i x) (fun x _ ↦ neighbor i x) ?_ ?_
      (fun x _ ↦ neighbor_twice i x) (fun x _ ↦ neighbor_twice i x)
    · intro x hx
      rwa [hb, neighbor_twice, ← ha]
    · intro x hx
      rwa [ha, neighbor_twice, ← hb]
  have hsub : wins P ⊆ wins (Winner P {i}) := by
    intro x hx
    exact mem_wins.mpr ((reaches P i x).mpr (Or.inl (mem_wins.mp hx)))
  have he : (B.card : ℝ) + (wins P).card = (wins (Winner P {i})).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  change (A.card : ℝ) / (wins P).card = _
  rw [hcard, prob_wins, prob_wins, ← he]
  have hc : (0 : ℝ) < (wins P).card := by exact_mod_cast card_pos.mpr (wins_nonempty hp)
  field_simp
  ring
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseEntropy
section
noncomputable section
namespace P358.SparseEntropy
open Real Finset
variable {X R : Type*} [Fintype X] [Fintype R]
def kl (P Q : X → ℝ) : ℝ := ∑ x, P x * log (P x / Q x)
theorem entropy_test {P Q W : X → ℝ} {M : ℝ}
    (hp : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (hq : ∀ x, 0 ≤ Q x) (hw : ∀ x, 0 ≤ W x)
    (hs : ∀ x, 0 < P x → 0 < Q x ∧ 0 < W x)
    (hm : 0 < M) (hb : ∑ x, Q x * W x ≤ M) :
    ∑ x, P x * log (W x) ≤ kl P Q + log M := by
  have point (x : X) :
      P x * log (W x) ≤ P x * log (P x / Q x) + P x * log M +
        (Q x * W x / M - P x) := by
    rcases (hp x).eq_or_lt with hx | hx
    · simp only [← hx, zero_mul, sub_zero, zero_add]
      exact div_nonneg (mul_nonneg (hq x) (hw x)) hm.le
    obtain ⟨hq0,hw0⟩ := hs x hx
    have hh := log_le_sub_one_of_pos
      (show 0 < W x / (P x / Q x) / M by positivity)
    rw [log_div (by positivity) hm.ne',log_div hw0.ne' (by positivity)] at hh
    have he : P x * (W x / (P x / Q x) / M) = Q x * W x / M := by
      field_simp
    linarith only [mul_le_mul_of_nonneg_left hh hx.le, he]
  have hsum := sum_le_sum (s := univ) (fun x _ ↦ point x)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, h1, one_mul, sum_sub_distrib,
    ← sum_div, h1] at hsum
  unfold kl
  linarith only [hsum, (div_le_one hm).mpr hb]
theorem adaptive_label {P Q G cost : X → ℝ} {M a : ℝ} (test : R → X → ℝ)
    (label : X → R) (hp : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (hq : ∀ x, 0 ≤ Q x) (hs : ∀ x, 0 < P x → 0 < Q x ∧ 0 < G x)
    (hg : ∀ x, 0 ≤ G x) (ht : ∀ r x, 0 ≤ test r x)
    (he : ∀ x, 0 < P x → test (label x) x = exp ((-log (G x) - cost x) / 2))
    (hm : 0 < M) (htot : ∑ r, ∑ x, Q x * test r x ≤ M)
    (hmean : ∑ x, P x * G x ≤ M * exp (-a)) :
    a ≤ 3 * log M + 2 * kl P Q + ∑ x, P x * cost x := by
  let W (x : X) := test (label x) x
  have hw (x : X) : 0 ≤ W x := ht _ _
  have hs' (x : X) (hx : 0 < P x) : 0 < Q x ∧ 0 < W x := by
    refine ⟨(hs x hx).1, ?_⟩
    rw [show W x = _ from he x hx]
    exact exp_pos _
  have hb : ∑ x, Q x * W x ≤ M := by
    rw [sum_comm] at htot
    refine le_trans (sum_le_sum (fun x _ ↦ ?_)) htot
    exact single_le_sum (f := fun r ↦ Q x * test r x)
      (fun r _ ↦ mul_nonneg (hq x) (ht r x)) (mem_univ (label x))
  have hu := entropy_test hp h1 hq hw hs' hm hb
  have hlo := entropy_test hp h1 hp hg (fun x hx ↦ ⟨hx, (hs x hx).2⟩)
    (mul_pos hm (exp_pos _)) hmean
  have hk : kl P P = 0 := by
    unfold kl
    refine sum_eq_zero fun x _ ↦ ?_
    by_cases hz : P x = 0
    · simp [hz]
    simp [hz]
  rw [hk, log_mul hm.ne' (exp_pos _).ne', log_exp] at hlo
  have hid : 2 * ∑ x, P x * log (W x) =
      -(∑ x, P x * log (G x)) - ∑ x, P x * cost x := by
    rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rcases (hp x).eq_or_lt with hx | hx
    · simp [← hx]
    rw [show W x = _ from he x hx, log_exp]
    ring
  linarith only [hu, hlo, hid]
theorem slice_test {Q U : X → ℝ} {c : ℝ} (E : Finset X)
    (hu : ∀ x, 0 < U x) (hz : 0 < ∑ x ∈ E, U x)
    (hb : ∑ x, Q x ^ 2 / U x ≤ exp c) :
    ∑ x ∈ E, Q x * exp ((-log (∑ z ∈ E, U z) - c) / 2) ≤ 1 := by
  let z := ∑ x ∈ E, U x
  have hcs : (∑ x ∈ E, Q x) ^ 2 ≤ z * ∑ x ∈ E, Q x ^ 2 / U x := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul E (fun x _ ↦ (hu x).le)
      (fun x _ ↦ div_nonneg (sq_nonneg _) (hu x).le) ?_
    intro x _
    rw [mul_div_cancel₀ _ (hu x).ne']
  have hc : (∑ x ∈ E, Q x) ^ 2 ≤ z * exp c := by
    apply hcs.trans
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ E)
      (fun x _ _ ↦ div_nonneg (sq_nonneg _) (hu x).le)).trans hb) hz.le
  have hpow : exp ((log z + c) / 2) ^ 2 = z * exp c := by
    rw [sq, ← exp_add, add_halves, exp_add, exp_log hz]
  rw [← sum_mul]
  have hlt : ∑ x ∈ E, Q x ≤ exp ((log z + c) / 2) :=
    le_of_sq_le_sq (hc.trans_eq hpow.symm) (exp_pos _).le
  change (∑ x ∈ E, Q x) * exp ((-log z - c) / 2) ≤ 1
  apply (mul_le_mul_of_nonneg_right hlt (exp_pos _).le).trans
  rw [← exp_add, show (log z + c) / 2 + (-log z - c) / 2 = 0 by ring, exp_zero]
end P358.SparseEntropy
end
end

-- P358Proof.RateSparseScales
section
noncomputable section
namespace P358.SparseScales
open Finset Real P358.SparseEntropy
def Step (D Q₀ Q F₀ F err : ℝ) : Prop :=
  ∃ h H₀ H deriv Δ Fsq logM cost loss : ℝ,
    0 < h ∧ D - H₀ = 2 * h * Q₀ ∧ D - H = h * Q ∧
    H - H₀ ≤ h * deriv ∧ Δ = D - H - h * deriv ∧
    F₀ ≤ Fsq ∧ h * ((D - 1) / 2) ≤ 3 * logM + 2 * Δ + cost ∧
    cost ≤ h * (8 * (F - Fsq)) + loss ∧ 3 * logM + loss ≤ h * err
theorem of_label {X R : Type*} [Fintype X] [Fintype R]
    {P U G cost : X → ℝ} {M a : ℝ} (test : R → X → ℝ) (label : X → R)
    {D h H₀ H deriv Q₀ Q F₀ F Fsq err loss : ℝ}
    (hp : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (hu : ∀ x, 0 ≤ U x) (hs : ∀ x, 0 < P x → 0 < U x ∧ 0 < G x)
    (hg : ∀ x, 0 ≤ G x) (ht : ∀ r x, 0 ≤ test r x)
    (he : ∀ x, 0 < P x → test (label x) x = exp ((-log (G x) - cost x) / 2))
    (hm : 0 < M) (htot : ∑ r, ∑ x, U x * test r x ≤ M)
    (hmean : ∑ x, P x * G x ≤ M * exp (-a))
    (hh : 0 < h) (hprev : D - H₀ = 2 * h * Q₀) (hcur : D - H = h * Q)
    (hconv : H - H₀ ≤ h * deriv) (hΔ : kl P U = D - H - h * deriv)
    (hF : F₀ ≤ Fsq) (ha : h * ((D - 1) / 2) ≤ a)
    (hcost : ∑ x, P x * cost x ≤ h * (8 * (F - Fsq)) + loss)
    (herr : 3 * log M + loss ≤ h * err) :
    Step D Q₀ Q F₀ F err :=
  ⟨h, H₀, H, deriv, kl P U, Fsq, log M, ∑ x, P x * cost x, loss,
    hh, hprev, hcur, hconv, hΔ, hF,
    ha.trans (adaptive_label test label hp h1 hu hs hg ht he hm htot hmean), hcost, herr⟩
theorem secant {D h H₀ H deriv Δ Q₀ Q : ℝ} (hh : 0 < h)
    (h₀ : D - H₀ = 2 * h * Q₀) (h₁ : D - H = h * Q)
    (hconv : H - H₀ ≤ h * deriv) (hΔ : Δ = D - H - h * deriv) :
    Δ / h ≤ 2 * (Q - Q₀) := by
  apply (div_le_iff₀ hh).mpr
  linarith only [h₀, h₁, hconv, hΔ]
theorem Step.gain {D Q₀ Q F₀ F err : ℝ} (s : Step D Q₀ Q F₀ F err) :
    (D - 1) / 2 ≤ err + ((4 * Q + 8 * F) - (4 * Q₀ + 8 * F₀)) := by
  obtain ⟨h, H₀, H, deriv, Δ, Fsq, logM, cost, loss,
    hh, h₀, h₁, hc, hΔ, hF, hl, hu, he⟩ := s
  have hd := (div_le_iff₀ hh).mp (secant hh h₀ h₁ hc hΔ)
  apply (mul_le_mul_iff_right₀ hh).mp
  linarith only [hd, mul_le_mul_of_nonneg_left hF hh.le, hl, hu, he]
theorem add_scales {D B L : ℝ} {J : ℕ} {Q F err : ℕ → ℝ}
    (h₀ : 0 ≤ Q 0) (hf₀ : 0 ≤ F 0) (hQ : Q J ≤ L * B) (hF : F J ≤ B)
    (hsteps : ∀ j ∈ range J, Step D (Q j) (Q (j+1)) (F j) (F (j+1)) (err j)) :
    J * (D - 1) / 2 ≤ (4 * L + 8) * B + ∑ j ∈ range J, err j := by
  let V (j : ℕ) := 4 * Q j + 8 * F j
  have ht : ∑ j ∈ range J, (D - 1) / 2 ≤
      ∑ j ∈ range J, (err j + (V (j+1) - V j)) :=
    sum_le_sum fun j hj ↦ (hsteps j hj).gain
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_range_sub V] at ht
  dsimp only [V] at ht
  linarith only [ht, h₀, hf₀, hQ, hF]
end P358.SparseScales
end
end

-- P358Proof.RateSparseJoint
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real P358.SparseEntropy
open scoped Classical
variable {n : ℕ} {P : V n → Prop} {w : Finset (V n)}
abbrev Atom (n : ℕ) := Finset (Fin n) × V n
def joint (w : Finset (V n)) (j : ℕ) (z : Atom n) : ℝ :=
  if z.2 ∈ w then maskWeight ((1/2)^j) univ z.1 / w.card else 0
def reference (w : Finset (V n)) (j : ℕ) (z : Atom n) : ℝ :=
  maskWeight ((1/2)^j) univ z.1 / w.card * count w z.1 z.2 *
    ∏ i ∈ z.1, count w (z.1.erase i) z.2 / count w z.1 z.2
private lemma all_masks : (univ : Finset (Fin n)).powerset = univ := by
  ext s
  simp
private lemma mass_nonneg (w : Finset (V n)) (j : ℕ) (s : Finset (Fin n)) :
    0 ≤ maskWeight ((1/2)^j) univ s / w.card := by
  refine div_nonneg (prod_nonneg fun i _ ↦ ?_) (by positivity)
  split
  · positivity
  · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
lemma joint_nonneg (w : Finset (V n)) (j : ℕ) (z : Atom n) : 0 ≤ joint w j z := by
  unfold joint
  split
  · exact mass_nonneg w j z.1
  · exact le_rfl
lemma reference_nonneg (w : Finset (V n)) (j : ℕ) (z : Atom n) : 0 ≤ reference w j z := by
  unfold reference
  refine mul_nonneg (mul_nonneg (mass_nonneg w j z.1) ?_) (prod_nonneg fun _ _ ↦ ?_)
  all_goals unfold count; positivity
lemma reference_pos {j : ℕ} {z : Atom n} (hz : 0 < joint w j z) : 0 < reference w j z := by
  unfold joint at hz
  split at hz
  · rename_i hx
    exact mul_pos (mul_pos hz (count_pos _ hx))
      (prod_pos fun _ _ ↦ div_pos (count_pos _ hx) (count_pos _ hx))
  · exact (lt_irrefl _ hz).elim
private lemma level_one (j : ℕ) (s : Finset (Fin n)) : level (fun _ ↦ 1) j s = 1 := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    have h : (0 : ℝ) < s.powerset.card := by
      exact_mod_cast card_pos.mpr (powerset_nonempty s)
    rw [level]
    simp only [ih, sum_const, nsmul_eq_mul, mul_one, div_self h.ne']
theorem joint_sum (hw : w.Nonempty) (j : ℕ) : ∑ z, joint w j z = 1 := by
  have hc : (0 : ℝ) < w.card := by exact_mod_cast card_pos.mpr hw
  have h := level_one j (univ : Finset (Fin n))
  rw [level_eq_masks, all_masks] at h
  simp only [mul_one] at h
  rw [Fintype.sum_prod_type, ← h]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [joint, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hc.ne'
theorem joint_kl (w : Finset (V n)) (j : ℕ) :
    kl (joint w j) (reference w j) = delta w ((1/2)^j) := by
  rw [kl, Fintype.sum_prod_type, delta, all_masks]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [totalCorrelation, ← mul_div_assoc, mul_div_right_comm, mul_sum]
  have hs : ∑ x, joint w j (s,x) * log (joint w j (s,x) / reference w j (s,x)) =
      ∑ x ∈ w, joint w j (s,x) * log (joint w j (s,x) / reference w j (s,x)) := by
    refine (sum_subset (subset_univ w) ?_).symm
    intro x _ hx
    simp [joint, hx]
  rw [hs]
  refine sum_congr rfl fun x hx ↦ ?_
  simp only [joint, if_pos hx, reference]
  by_cases h : maskWeight ((1/2)^j) univ s / w.card = 0
  · simp only [h, zero_mul]
  congr 2
  rw [mul_assoc, div_mul_eq_div_div, div_self h, div_mul_eq_div_div]
def slope (P : V n → Prop) (j : ℕ) : ℝ :=
  2 ^ j * level (residual (wins P)) j univ
theorem slope_zero (hp : 0 < prob P) : slope P 0 = log (1 / prob P) := by
  rw [slope, level, pow_zero, one_mul, residual_univ (wins_nonempty hp),
    Fintype.card_fin, prob_wins, one_div, inv_div]
theorem slope_bound (hp : 0 < prob P) (j : ℕ) :
    slope P j ≤ log 2 * ∑ i, (prob (Winner P {i}) - prob P) / prob P := by
  have hw := wins_nonempty hp
  have h := terminal (residual_diminishing hw) (residual_empty _) j univ
  simp_rw [residual_singleton hw, uniqueRate_eq_gain hp] at h
  rw [← mul_sum] at h
  exact h
private lemma slope_mul (P : V n → Prop) (j : ℕ) :
    (1/2 : ℝ)^j * slope P j = level (residual (wins P)) j univ := by
  rw [slope, ← mul_assoc, ← mul_pow]
  norm_num
theorem of_ballot_label {R : Type*} [Fintype R] (hp : 0 < prob P) (j : ℕ)
    {G cost : Atom n → ℝ} {M a : ℝ} (test : R → Atom n → ℝ) (label : Atom n → R)
    {F₀ F Fsq err loss : ℝ}
    (hs : ∀ z, 0 < joint (wins P) (j+1) z → 0 < G z)
    (hg : ∀ z, 0 ≤ G z) (ht : ∀ r z, 0 ≤ test r z)
    (he : ∀ z, 0 < joint (wins P) (j+1) z →
      test (label z) z = exp ((-log (G z) - cost z) / 2))
    (hm : 0 < M) (htot : ∑ r, ∑ z, reference (wins P) (j+1) z * test r z ≤ M)
    (hmean : ∑ z, joint (wins P) (j+1) z * G z ≤ M * exp (-a))
    (hF : F₀ ≤ Fsq) (ha : (1/2)^(j+1) * ((log (1 / prob P) - 1) / 2) ≤ a)
    (hcost : ∑ z, joint (wins P) (j+1) z * cost z ≤ (1/2)^(j+1) * (8 * (F - Fsq)) + loss)
    (herr : 3 * log M + loss ≤ (1/2)^(j+1) * err) :
    SparseScales.Step (log (1 / prob P)) (slope P j) (slope P (j+1)) F₀ F err := by
  let D := log (1 / prob P)
  let h := (1/2 : ℝ)^(j+1)
  let A (k : ℕ) := level (residual (wins P)) k univ
  let Δ := kl (joint (wins P) (j+1)) (reference (wins P) (j+1))
  have hw := wins_nonempty hp
  have hh : 0 < h := by unfold h; positivity
  have hstep : A j + Δ ≤ 2 * A (j+1) := by
    have h' := step (residual_diminishing hw) j univ
    rw [gap_eq_totalCorrelation hw, level_eq_masks (totalCorrelation (wins P))] at h'
    unfold Δ
    rw [joint_kl]
    exact h'
  refine SparseScales.of_label test label (joint_nonneg _ _) (joint_sum hw _)
    (reference_nonneg _ _) (fun z hz ↦ ⟨reference_pos hz, hs z hz⟩) hg ht he hm htot hmean
    (H₀ := D - A j) (H := D - A (j+1)) (deriv := (A (j+1) - Δ) / h)
    hh ?_ ?_ ?_ ?_ hF ha hcost herr
  · have hhalf : 2 * h = (1/2 : ℝ)^j := by unfold h; rw [pow_succ]; ring
    rw [hhalf, slope_mul, sub_sub_cancel]
  · unfold h
    rw [slope_mul, sub_sub_cancel]
  · rw [mul_div_cancel₀ _ hh.ne']
    linarith only [hstep]
  · rw [mul_div_cancel₀ _ hh.ne', sub_sub_cancel, sub_sub_cancel]
end P358.SparseDyadic
end
end

-- P358Proof.RatePacking
section
namespace P358
noncomputable section
open scoped Classical
open Finset
def cubeDensity {n : ℕ} (P : (Fin n → Bool) → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n
def coalitionProb {n : ℕ} (P : (Fin n → Bool) → Prop) (T : Finset (Fin n)) : ℝ :=
  cubeDensity (fun x : Fin n → Bool ↦ ∃ y : Fin n → Bool, P y ∧ ∀ i : Fin n, i ∉ T → x i = y i)
def ForcesWin {n : ℕ} (P : (Fin n → Bool) → Prop) (W : Finset (Fin n)) : Prop :=
  ∀ x : Fin n → Bool, (∀ i ∈ W, x i = true) → P x
def Rejects {n : ℕ} (P : (Fin n → Bool) → Prop) (B : Finset (Fin n)) : Prop :=
  ∀ x : Fin n → Bool, (∀ i ∈ B, x i = false) → ¬P x
lemma cubeDensity_mono {n : ℕ} {P Q : (Fin n → Bool) → Prop} (h : ∀ x, P x → Q x) :
    cubeDensity P ≤ cubeDensity Q := by
  unfold cubeDensity
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, h x (Finset.mem_filter.mp hx).2⟩)
lemma cubeDensity_and_exists_true {n : ℕ} (A : Finset (Fin n))
    (Q : (Fin n → Bool) → Prop)
    (hQ : ∀ x y : Fin n → Bool, (∀ k, k ∉ A → x k = y k) → (Q x ↔ Q y)) :
    cubeDensity (fun x ↦ Q x ∧ ∃ k ∈ A, x k = true) =
      (1 - (2 : ℝ) ^ (-(A.card : ℝ))) * cubeDensity Q := by
  let e : (Fin n → Bool) ≃ ({k : Fin n // k ∈ A} → Bool) × ({k : Fin n // k ∉ A} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun k : Fin n ↦ k ∈ A) (fun _ ↦ Bool)
  let z0 : {k : Fin n // k ∈ A} → Bool := fun _ ↦ false
  let S₁ : Finset ({k : Fin n // k ∈ A} → Bool) := Finset.univ.erase z0
  let S₂ : Finset ({k : Fin n // k ∉ A} → Bool) :=
    Finset.univ.filter fun y ↦ Q (e.symm (z0, y))
  have hQ_pair : ∀ (z : {k : Fin n // k ∈ A} → Bool) (y : {k : Fin n // k ∉ A} → Bool),
      Q (e.symm (z, y)) ↔ Q (e.symm (z0, y)) := by
    intro z y
    apply hQ
    intro k hk
    simp [e, Equiv.piEquivPiSubtypeProd, hk]
  have hex_iff : ∀ (z : {k : Fin n // k ∈ A} → Bool) (y : {k : Fin n // k ∉ A} → Bool),
      (∃ k ∈ A, e.symm (z, y) k = true) ↔ z ≠ z0 := by
    intro z y
    constructor
    · rintro ⟨k, hk, htrue⟩ hz
      have hval : e.symm (z, y) k = z ⟨k, hk⟩ := by
        simp [e, Equiv.piEquivPiSubtypeProd, hk]
      rw [hval, hz] at htrue
      simp [z0] at htrue
    · intro hne
      have hex : ∃ k : {k : Fin n // k ∈ A}, z k ≠ z0 k := by
        by_contra h
        push Not at h
        exact hne (funext h)
      obtain ⟨⟨k, hk⟩, hzk⟩ := hex
      refine ⟨k, hk, ?_⟩
      have hval : e.symm (z, y) k = z ⟨k, hk⟩ := by
        simp [e, Equiv.piEquivPiSubtypeProd, hk]
      rw [hval]
      cases hz : z ⟨k, hk⟩ with
      | false =>
        exfalso
        exact hzk (by simp [z0, hz])
      | true => rfl
  have hcardQ :
      (Finset.univ.filter Q).card = 2 ^ A.card * S₂.card := by
    have hbij :
        (Finset.univ.filter Q).card =
          ((Finset.univ : Finset ({k : Fin n // k ∈ A} → Bool)) ×ˢ S₂).card := by
      refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
      · intro x hx
        have hQx : Q x := (Finset.mem_filter.mp hx).2
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have h1 : Q (e.symm (e x)) := by simpa using hQx
        exact (hQ_pair (e x).1 (e x).2).mp h1
      · intro x₁ _ x₂ _ hEq
        exact e.injective hEq
      · intro p hp
        rcases p with ⟨z, y⟩
        have hy : Q (e.symm (z0, y)) := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        refine ⟨e.symm (z, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ_pair z y).mpr hy⟩, ?_⟩
        simp
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
  have hcardBoth :
      (Finset.univ.filter fun x ↦ Q x ∧ ∃ k ∈ A, x k = true).card =
        (2 ^ A.card - 1) * S₂.card := by
    have hbij :
        (Finset.univ.filter fun x ↦ Q x ∧ ∃ k ∈ A, x k = true).card = (S₁ ×ˢ S₂).card := by
      refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨hQx, hex⟩
        have h1 : Q (e.symm (e x)) := by simpa using hQx
        have h2 : ∃ k ∈ A, e.symm (e x) k = true := by simpa using hex
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ_pair (e x).1 (e x).2).mp h1⟩⟩
        exact Finset.mem_erase.mpr ⟨(hex_iff (e x).1 (e x).2).mp h2, Finset.mem_univ _⟩
      · intro x₁ _ x₂ _ hEq
        exact e.injective hEq
      · intro p hp
        rcases p with ⟨z, y⟩
        have hz : z ≠ z0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
        have hy : Q (e.symm (z0, y)) := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        refine ⟨e.symm (z, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨(hQ_pair z y).mpr hy, (hex_iff z y).mpr hz⟩⟩, ?_⟩
        simp
    rw [hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ z0),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hnat :
      2 ^ A.card * (Finset.univ.filter fun x ↦ Q x ∧ ∃ k ∈ A, x k = true).card =
        (2 ^ A.card - 1) * (Finset.univ.filter Q).card := by
    rw [hcardBoth, hcardQ]
    ring
  have hcast :
      (2 : ℝ) ^ A.card * ((Finset.univ.filter fun x ↦ Q x ∧ ∃ k ∈ A, x k = true).card : ℝ) =
        ((2 : ℝ) ^ A.card - 1) * ((Finset.univ.filter Q).card : ℝ) := by
    have h1le : 1 ≤ 2 ^ A.card := Nat.one_le_pow _ _ (by norm_num)
    have h := congrArg (fun t : ℕ ↦ (t : ℝ)) hnat
    push_cast [Nat.cast_sub h1le] at h
    exact h
  unfold cubeDensity
  have h2A : (2 : ℝ) ^ A.card ≠ 0 := by positivity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hrpow : (2 : ℝ) ^ (-(A.card : ℝ)) = ((2 : ℝ) ^ A.card)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hrpow]
  field_simp [h2A, h2n]
  rw [mul_comm]
  convert hcast using 2
  congr 2
  ext x
  simp
inductive ReadOnce {n : ℕ} : Finset (Fin n) → ((Fin n → Bool) → Prop) → Prop
  | leaf (i : Fin n) : ReadOnce {i} (fun x ↦ x i = true)
  | and {S₁ S₂ : Finset (Fin n)} {P₁ P₂ : (Fin n → Bool) → Prop}
      (hdisj : Disjoint S₁ S₂) (t₁ : ReadOnce S₁ P₁) (t₂ : ReadOnce S₂ P₂) :
      ReadOnce (S₁ ∪ S₂) (fun x ↦ P₁ x ∧ P₂ x)
  | or {S₁ S₂ : Finset (Fin n)} {P₁ P₂ : (Fin n → Bool) → Prop}
      (hdisj : Disjoint S₁ S₂) (t₁ : ReadOnce S₁ P₁) (t₂ : ReadOnce S₂ P₂) :
      ReadOnce (S₁ ∪ S₂) (fun x ↦ P₁ x ∨ P₂ x)
lemma ReadOnce.all_true {n : ℕ} {S : Finset (Fin n)} {P : (Fin n → Bool) → Prop}
    (t : ReadOnce S P) : P (fun _ ↦ true) := by
  induction t with
  | leaf _ => rfl
  | and _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ _ ih₁ _ => exact Or.inl ih₁
lemma ReadOnce.density_pos {n : ℕ} {S : Finset (Fin n)} {P : (Fin n → Bool) → Prop}
    (t : ReadOnce S P) : 0 < cubeDensity P := by
  unfold cubeDensity
  apply div_pos _ (by positivity)
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨fun _ ↦ true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.all_true⟩⟩)
end
end P358
end

-- P358Proof.RateSingleton
section
namespace P358
noncomputable section
open scoped Classical
open Finset
def forceNo {n : ℕ} (B : Finset (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun k ↦ if k ∈ B then false else x k
def slice {n : ℕ} (P : (Fin n → Bool) → Prop) (a : Fin n) (t : Bool) :
    (Fin n → Bool) → Prop :=
  fun x ↦ P (Function.update x a t)
private lemma forceNo_le {n : ℕ} (B : Finset (Fin n)) (x : Fin n → Bool) :
    forceNo B x ≤ x := by
  intro k
  dsimp only [forceNo]
  split_ifs
  · exact Bool.false_le _
  · exact le_rfl
private lemma update_mono {n : ℕ} {x y : Fin n → Bool} (hxy : x ≤ y) (a : Fin n) (t : Bool) :
    Function.update x a t ≤ Function.update y a t := by
  intro k
  by_cases hk : k = a
  · subst hk
    simp
  · simp [Function.update, hk]
    exact hxy k
private lemma slice_mono {n : ℕ} {P : (Fin n → Bool) → Prop} (hmono : Monotone P)
    (a : Fin n) (t : Bool) : Monotone (slice P a t) :=
  fun _ _ hxy hx ↦ hmono (update_mono hxy a t) hx
private lemma slice_false_imp_true {n : ℕ} {P : (Fin n → Bool) → Prop} (hmono : Monotone P)
    (a : Fin n) (x : Fin n → Bool) (hx : slice P a false x) : slice P a true x := by
  apply hmono _ hx
  intro k
  by_cases hk : k = a
  · subst hk
    simp
  · simp [Function.update, hk]
private lemma coalitionProb_singleton {n : ℕ} {P : (Fin n → Bool) → Prop} (hmono : Monotone P)
    (i : Fin n) : coalitionProb P {i} = cubeDensity (slice P i true) := by
  unfold coalitionProb
  congr 1
  funext x
  apply propext
  constructor
  · rintro ⟨y, hPy, hxy⟩
    apply hmono _ hPy
    intro k
    by_cases hk : k = i
    · subst hk
      simp
    · have hk' : k ∉ ({i} : Finset (Fin n)) := by simp [hk]
      simp [Function.update, hk, hxy k hk']
  · intro hx
    refine ⟨Function.update x i true, hx, fun k hk ↦ ?_⟩
    have hne : k ≠ i := by simpa using hk
    simp [Function.update, hne]
private lemma cubeDensity_split_bit {n : ℕ} (P : (Fin n → Bool) → Prop) (a : Fin n) :
    cubeDensity P = (cubeDensity (slice P a false) + cubeDensity (slice P a true)) / 2 := by
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Function.update x a (!x a)
  have hflip_inv : ∀ x, flip (flip x) = x := by
    intro x
    funext k
    by_cases hk : k = a
    · subst hk
      simp [flip]
    · simp [flip, Function.update, hk]
  have hslice_card : ∀ t : Bool,
      (Finset.univ.filter (slice P a t)).card =
        2 * (Finset.univ.filter fun x : Fin n → Bool ↦ P x ∧ x a = t).card := by
    intro t
    have hpart :
        (Finset.univ.filter (slice P a t)).card =
          (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = t).card +
            (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = !t).card := by
      have hdisj : Disjoint
          (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = t)
          (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = !t) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        have h1 : x a = t := (Finset.mem_filter.mp hx₁).2.2
        have h2 : x a = !t := (Finset.mem_filter.mp hx₂).2.2
        rw [h1] at h2
        cases t <;> simp at h2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        cases hxa : x a <;> cases t <;> simp [hx]
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hsame :
        (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = t) =
          Finset.univ.filter fun x : Fin n → Bool ↦ P x ∧ x a = t := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨h1, h2⟩
      · dsimp only [slice] at h1
        rw [← h2, Function.update_eq_self] at h1
        exact ⟨h1, h2⟩
      · refine ⟨?_, h2⟩
        dsimp only [slice]
        rwa [← h2, Function.update_eq_self]
    have hbij :
        (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = !t).card =
          (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = t).card := by
      refine Finset.card_bij (fun x _ ↦ flip x) ?_ ?_ ?_
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨hs, hxa⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only [slice, flip] at hs ⊢
          rwa [Function.update_idem]
        · simp [flip, hxa]
      · intro x₁ _ x₂ _ hEq
        have := congrArg flip hEq
        rwa [hflip_inv, hflip_inv] at this
      · intro y hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨hs, hya⟩
        refine ⟨flip y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hflip_inv y⟩
        · dsimp only [slice, flip] at hs ⊢
          rwa [Function.update_idem]
        · simp [flip, hya]
    rw [hpart, hbij, hsame]
    omega
  have hsum_P :
      (Finset.univ.filter P).card =
        (Finset.univ.filter fun x : Fin n → Bool ↦ P x ∧ x a = false).card +
          (Finset.univ.filter fun x : Fin n → Bool ↦ P x ∧ x a = true).card := by
    have hdisj : Disjoint
        (Finset.univ.filter fun x : Fin n → Bool ↦ P x ∧ x a = false)
        (Finset.univ.filter fun x : Fin n → Bool ↦ P x ∧ x a = true) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 : x a = false := (Finset.mem_filter.mp hx₁).2.2
      have h2 : x a = true := (Finset.mem_filter.mp hx₂).2.2
      rw [h1] at h2
      exact Bool.false_ne_true h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      cases hxa : x a <;> simp [hx]
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hnat :
      2 * (Finset.univ.filter P).card =
        (Finset.univ.filter (slice P a false)).card +
          (Finset.univ.filter (slice P a true)).card := by
    rw [hslice_card false, hslice_card true, hsum_P]
    ring
  have hcast :
      (2 : ℝ) * ((Finset.univ.filter P).card : ℝ) =
        ((Finset.univ.filter (slice P a false)).card : ℝ) +
          ((Finset.univ.filter (slice P a true)).card : ℝ) := by
    exact_mod_cast hnat
  unfold cubeDensity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]
  linarith
private lemma coalitionProb_singleton_split {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) {a i : Fin n} (hne : i ≠ a) :
    coalitionProb P {i} =
      (coalitionProb (slice P a false) {i} + coalitionProb (slice P a true) {i}) / 2 := by
  rw [coalitionProb_singleton hmono i,
      coalitionProb_singleton (slice_mono hmono a false) i,
      coalitionProb_singleton (slice_mono hmono a true) i,
      cubeDensity_split_bit (slice P i true) a]
  have hcomm : ∀ t : Bool, slice (slice P i true) a t = slice (slice P a t) i true := by
    intro t
    funext x
    simp only [slice]
    rw [Function.update_comm (Ne.symm hne)]
  rw [hcomm false, hcomm true]
private lemma cubeDensity_sub {n : ℕ} {P Q : (Fin n → Bool) → Prop} (hPQ : ∀ x, P x → Q x) :
    cubeDensity Q - cubeDensity P = cubeDensity (fun x ↦ Q x ∧ ¬P x) := by
  have hdisj : Disjoint
      (Finset.univ.filter P)
      (Finset.univ.filter fun x ↦ Q x ∧ ¬P x) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact (Finset.mem_filter.mp hx₂).2.2 (Finset.mem_filter.mp hx₁).2
  have hunion :
      (Finset.univ.filter P) ∪ (Finset.univ.filter fun x ↦ Q x ∧ ¬P x) =
        Finset.univ.filter Q := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hPx | ⟨hQx, _⟩)
      · exact hPQ x hPx
      · exact hQx
    · intro hQx
      by_cases hPx : P x
      · exact Or.inl hPx
      · exact Or.inr ⟨hQx, hPx⟩
  have hnat :
      (Finset.univ.filter P).card + (Finset.univ.filter fun x ↦ Q x ∧ ¬P x).card =
        (Finset.univ.filter Q).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcast :
      ((Finset.univ.filter P).card : ℝ) +
          ((Finset.univ.filter fun x ↦ Q x ∧ ¬P x).card : ℝ) =
        ((Finset.univ.filter Q).card : ℝ) := by
    exact_mod_cast hnat
  unfold cubeDensity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]
  have hsub : ((Finset.univ.filter Q).card : ℝ) - ((Finset.univ.filter P).card : ℝ) =
      ((Finset.univ.filter fun x ↦ Q x ∧ ¬P x).card : ℝ) := by
    linarith
  rw [hsub]
  congr 2
  ext x
  simp
private lemma cubeDensity_and_forall_false {n : ℕ} (B : Finset (Fin n))
    (Q : (Fin n → Bool) → Prop)
    (hQ : ∀ x y : Fin n → Bool, (∀ k, k ∉ B → x k = y k) → (Q x ↔ Q y)) :
    cubeDensity (fun x ↦ Q x ∧ ∀ k ∈ B, x k = false) =
      (2 : ℝ) ^ (-(B.card : ℝ)) * cubeDensity Q := by
  have himp : ∀ x : Fin n → Bool, (Q x ∧ ∃ k ∈ B, x k = true) → Q x := fun _ h ↦ h.1
  have hsub := cubeDensity_sub himp
  have hEq :
      (fun x : Fin n → Bool ↦ Q x ∧ ¬(Q x ∧ ∃ k ∈ B, x k = true)) =
        fun x : Fin n → Bool ↦ Q x ∧ ∀ k ∈ B, x k = false := by
    funext x
    apply propext
    constructor
    · rintro ⟨hQx, hnot⟩
      refine ⟨hQx, fun k hk ↦ ?_⟩
      cases hxk : x k
      · rfl
      · exact False.elim (hnot ⟨hQx, k, hk, hxk⟩)
    · rintro ⟨hQx, hall⟩
      refine ⟨hQx, fun ⟨_, k, hk, htrue⟩ ↦ ?_⟩
      rw [hall k hk] at htrue
      exact Bool.false_ne_true htrue
  rw [hEq, cubeDensity_and_exists_true B Q hQ] at hsub
  linarith
private lemma slice_diff_ge_forceNo_diff {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (a : Fin n) (B : Finset (Fin n)) :
    cubeDensity (fun x ↦ slice P a true (forceNo B x)) -
        cubeDensity (fun x ↦ slice P a false (forceNo B x)) ≤
      (2 : ℝ) ^ B.card * (cubeDensity (slice P a true) - cubeDensity (slice P a false)) := by
  rw [cubeDensity_sub (fun x hx ↦ slice_false_imp_true hmono a (forceNo B x) hx),
      cubeDensity_sub (fun x hx ↦ slice_false_imp_true hmono a x hx)]
  let Q : (Fin n → Bool) → Prop :=
    fun x ↦ slice P a true (forceNo B x) ∧ ¬slice P a false (forceNo B x)
  have hQ_dep : ∀ x y : Fin n → Bool, (∀ k, k ∉ B → x k = y k) → (Q x ↔ Q y) := by
    intro x y hxy
    have hf : forceNo B x = forceNo B y := by
      funext k
      dsimp only [forceNo]
      split_ifs with hk
      · rfl
      · exact hxy k hk
    simp [Q, hf]
  have hmono_ev :
      cubeDensity (fun x ↦ Q x ∧ ∀ k ∈ B, x k = false) ≤
        cubeDensity (fun x ↦ slice P a true x ∧ ¬slice P a false x) := by
    apply cubeDensity_mono
    intro x ⟨hQx, hfalse⟩
    have hf : forceNo B x = x := by
      funext k
      dsimp only [forceNo]
      split_ifs with hk
      · exact (hfalse k hk).symm
      · rfl
    simpa [Q, hf] using hQx
  rw [cubeDensity_and_forall_false B Q hQ_dep] at hmono_ev
  have hrpow : (2 : ℝ) ^ (-(B.card : ℝ)) = ((2 : ℝ) ^ B.card)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hrpow] at hmono_ev
  have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B.card := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmono_ev h2B_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ h2B_pos.ne', one_mul] at hmul
private lemma nat_add_two_le_two_pow_succ (k : ℕ) : k + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega
theorem singleton_gain_sum_bound {n : ℕ} {P : (Fin n → Bool) → Prop} (hmono : Monotone P)
    (B : Finset (Fin n)) :
    (B.card : ℝ) * (cubeDensity P - cubeDensity (fun x ↦ P (forceNo B x))) ≤
      ((2 : ℝ) ^ B.card - 1) * ∑ i ∈ B, (coalitionProb P {i} - cubeDensity P) := by
  induction B using Finset.induction_on generalizing P with
  | empty =>
    simp
  | @insert a B' ha ih =>
    let P₀ : (Fin n → Bool) → Prop := slice P a false
    let P₁ : (Fin n → Bool) → Prop := slice P a true
    have hmono₀ : Monotone P₀ := slice_mono hmono a false
    have hmono₁ : Monotone P₁ := slice_mono hmono a true
    have hμ : cubeDensity P = (cubeDensity P₀ + cubeDensity P₁) / 2 :=
      cubeDensity_split_bit P a
    have hforce_insert :
        (fun x : Fin n → Bool ↦ P (forceNo (insert a B') x)) =
          fun x : Fin n → Bool ↦ P₀ (forceNo B' x) := by
      funext x
      dsimp only [P₀, slice]
      congr 1
      funext k
      by_cases hka : k = a
      · subst hka
        simp [forceNo]
      · simp [forceNo, Function.update, hka]
    have hgain_a :
        coalitionProb P {a} - cubeDensity P = (cubeDensity P₁ - cubeDensity P₀) / 2 := by
      rw [coalitionProb_singleton hmono a, hμ]
      ring
    have hgain_sum :
        ∑ i ∈ insert a B', (coalitionProb P {i} - cubeDensity P) =
          (cubeDensity P₁ - cubeDensity P₀) / 2 +
            ((∑ i ∈ B', (coalitionProb P₀ {i} - cubeDensity P₀)) +
              (∑ i ∈ B', (coalitionProb P₁ {i} - cubeDensity P₁))) / 2 := by
      rw [Finset.sum_insert ha, hgain_a]
      congr 1
      have hterm : ∀ i ∈ B',
          coalitionProb P {i} - cubeDensity P =
            ((coalitionProb P₀ {i} - cubeDensity P₀) +
              (coalitionProb P₁ {i} - cubeDensity P₁)) / 2 := by
        intro i hi
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        rw [coalitionProb_singleton_split hmono hne, hμ]
        ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
    rw [Finset.card_insert_of_notMem ha, hforce_insert, hgain_sum]
    rcases B'.eq_empty_or_nonempty with rfl | hB'ne
    · have hforce_empty : (fun x : Fin n → Bool ↦ P₀ (forceNo ∅ x)) = P₀ := by
        funext x
        have : forceNo (∅ : Finset (Fin n)) x = x := by
          funext k
          simp [forceNo]
        rw [this]
      rw [hforce_empty]
      simp only [Finset.card_empty, zero_add, pow_one, Finset.sum_empty, add_zero, zero_div]
      rw [hμ]
      linarith
    · set b' : ℕ := B'.card
      have hb'_pos : 1 ≤ b' := hB'ne.card_pos
      set p : ℝ := (2 : ℝ) ^ b'
      have hp_gt1 : 1 < p := by
        have h2le : 2 ≤ 2 ^ b' := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ b' := Nat.pow_le_pow_right (by norm_num) hb'_pos
        have h2le' : (2 : ℝ) ≤ (2 : ℝ) ^ b' := by exact_mod_cast h2le
        dsimp only [p]
        linarith
      have hih₀ := ih hmono₀
      have hih₁ := ih hmono₁
      set μ₀ : ℝ := cubeDensity P₀
      set μ₁ : ℝ := cubeDensity P₁
      set z₀ : ℝ := cubeDensity (fun x ↦ P₀ (forceNo B' x))
      set z₁ : ℝ := cubeDensity (fun x ↦ P₁ (forceNo B' x))
      set S₀ : ℝ := ∑ i ∈ B', (coalitionProb P₀ {i} - cubeDensity P₀)
      set S₁ : ℝ := ∑ i ∈ B', (coalitionProb P₁ {i} - cubeDensity P₁)
      have hS_bound :
          (b' : ℝ) * ((μ₀ - z₀) + (μ₁ - z₁)) ≤ (p - 1) * (S₀ + S₁) := by
        have h0 : (b' : ℝ) * (μ₀ - z₀) ≤ (p - 1) * S₀ := hih₀
        have h1 : (b' : ℝ) * (μ₁ - z₁) ≤ (p - 1) * S₁ := hih₁
        linarith
      have hdiff : z₁ - z₀ ≤ p * (μ₁ - μ₀) := slice_diff_ge_forceNo_diff hmono a B'
      have hB1_nn : 0 ≤ μ₁ - z₁ := by
        have hle : z₁ ≤ μ₁ := cubeDensity_mono fun x hx ↦ hmono₁ (forceNo_le B' x) hx
        linarith
      have hcoef1_nn : 0 ≤ 2 * p - (b' : ℝ) - 2 := by
        have hnat : b' + 2 ≤ 2 ^ (b' + 1) := nat_add_two_le_two_pow_succ b'
        have hreal : (b' : ℝ) + 2 ≤ 2 * p := by
          have : ((b' + 2 : ℕ) : ℝ) ≤ ((2 ^ (b' + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
          simpa [p, pow_succ, mul_comm] using this
        linarith
      have hcoef2_nn : 0 ≤ 2 * (((b' : ℝ) - 1) * p + 1) := by
        have hb'1 : (1 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'_pos
        have hp_nn : 0 ≤ p := by positivity
        nlinarith
      have hcomb_nn :
          0 ≤ (2 * p - (b' : ℝ) - 2) * (p * (μ₁ - μ₀) - (z₁ - z₀)) +
                2 * (((b' : ℝ) - 1) * p + 1) * (μ₁ - z₁) :=
        add_nonneg (mul_nonneg hcoef1_nn (by linarith)) (mul_nonneg hcoef2_nn hB1_nn)
      have hpoly :
          (2 * p - 1) * (p - 1) * (μ₁ - μ₀) + (2 * p - 1) * (b' : ℝ) * ((μ₀ - z₀) + (μ₁ - z₁)) -
              ((b' : ℝ) + 1) * (p - 1) * (μ₀ + μ₁ - 2 * z₀) =
            (2 * p - (b' : ℝ) - 2) * (p * (μ₁ - μ₀) - (z₁ - z₀)) +
              2 * (((b' : ℝ) - 1) * p + 1) * (μ₁ - z₁) := by
        ring
      have h2p_pos : 0 < 2 * p - 1 := by linarith
      have hS_scaled := mul_le_mul_of_nonneg_left hS_bound h2p_pos.le
      have hgoal_scaled :
          2 * (p - 1) * (((b' : ℝ) + 1) * ((μ₀ + μ₁) / 2 - z₀)) ≤
            2 * (p - 1) * ((2 * p - 1) * ((μ₁ - μ₀) / 2 + (S₀ + S₁) / 2)) := by
        have hleft_eq :
            2 * (p - 1) * (((b' : ℝ) + 1) * ((μ₀ + μ₁) / 2 - z₀)) =
              ((b' : ℝ) + 1) * (p - 1) * (μ₀ + μ₁ - 2 * z₀) := by ring
        have hright_eq :
            2 * (p - 1) * ((2 * p - 1) * ((μ₁ - μ₀) / 2 + (S₀ + S₁) / 2)) =
              (2 * p - 1) * (p - 1) * (μ₁ - μ₀) + (2 * p - 1) * ((p - 1) * (S₀ + S₁)) := by ring
        rw [hleft_eq, hright_eq]
        linarith
      have h2pm1_pos : 0 < 2 * (p - 1) := by linarith
      have hfinal := le_of_mul_le_mul_left hgoal_scaled h2pm1_pos
      have hpow_succ : (2 : ℝ) ^ (b' + 1) = 2 * p := by
        dsimp only [p]
        rw [pow_succ, mul_comm]
      rw [Nat.cast_add, Nat.cast_one, hpow_succ, hμ]
      exact hfinal
end
end P358
end

-- P358Proof.Disjoint
section
noncomputable section
namespace P358
open Finset
end P358
end
noncomputable section
namespace P358
open Finset
variable {n : ℕ}
def Pack (P : V n → Prop) (S : Finset (Fin n)) (x : V n)
    (F : Finset (Finset (Fin n))) : Prop :=
  (∀ R ∈ F, R.Nonempty ∧ Disjoint R S ∧ Winner P (S ∪ R) x) ∧
  ∀ R ∈ F, ∀ T ∈ F, R ≠ T → Disjoint R T
def packingNumber (P : V n → Prop) (S : Finset (Fin n)) (x : V n) : ℕ := by
  classical
  exact (univ.filter (Pack P S x)).sup Finset.card
def blockRisk (P : V n → Prop) (S : Finset (Fin n)) (x : V n) : ℝ := by
  classical
  exact if Winner P S x then 0 else (packingNumber P S x : ℝ)⁻¹
lemma compatible {up : Bool} {b : ℝ} {P : V n → Prop} (hm : Allowed up P) (hp : 0 < prob P)
    {u d x y : V n} {H S : Finset (Fin n)} (hs : S = support u ∪ H ∪ support d)
    (hw : weight (post up b d x) y ≠ 0) :
    Winner P (S ∪ (repair P u y \ S)) x := by
  by_contra hn
  let T := (S ∪ (repair P u y \ S))ᶜ
  have he : Survives P (support u ∪ H ∪ support d) x T := by
    rw [← hs]
    refine ⟨disjoint_left.mpr ?_, fun z hz h ↦ hn ⟨z,h,fun i hi ↦ hz i (mem_compl.mpr hi)⟩⟩
    exact fun i hi hu ↦ mem_compl.mp hi (mem_union_left _ hu)
  obtain ⟨i,hi,hr⟩ := meets hm hp hw he
  have h := mem_compl.mp hi
  simp [hr] at h
end P358
end
noncomputable section
namespace P358
open Real Set Finset
variable {n : ℕ} {b : ℝ} {up : Bool}
end P358
end
noncomputable section
namespace P358
open Real Filter Finset
open scoped Topology
variable {n : ℕ} {a β γ : ℝ} {up : Bool}
def Many (P : V n → Prop) (S : Finset (Fin n)) (x : V n) (r : ℝ) :=
  Winner P S x ∨ ∃ F, Pack P S x F ∧ r ≤ F.card
end P358
end
end

-- P358Proof.Quotas
section
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ}
def exchange (T : Finset (Fin n)) (x y : V n) : V n := fun i ↦ if i ∈ T then y i else x i
def swapOn (T : Finset (Fin n)) : (V n × V n) ≃ (V n × V n) :=
  let z := fun w : V n × V n ↦ (exchange T w.1 w.2, exchange T w.2 w.1)
  have he : Function.Involutive z := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ T <;> simp [z,exchange,hi]
  ⟨z,z,he,he⟩
lemma swap_weight (p : Bias n) (T : Finset (Fin n)) (x y : V n) :
    weight p (exchange T x y) * weight p (exchange T y x) = weight p x * weight p y := by
  unfold weight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ T <;> simp [exchange,hi,mul_comm]
lemma indep_pair (p : Bias n) (T : Finset (Fin n)) (f g : V n → ℝ)
    (hf : ∀ x y, Agrees T x y → f x = f y)
    (hg : ∀ x y, Agrees Tᶜ x y → g x = g y) :
    av p (fun x ↦ f x * g x) = av p f * av p g := by
  let F (z : V n × V n) := (weight p z.1 * weight p z.2) * (f z.1 * g z.1)
  have h := Equiv.sum_comp (swapOn T) F
  have he (x y : V n) : F (swapOn T (x,y)) = weight p x * g x * (weight p y * f y) := by
    have e₁ : f (exchange T x y) = f y := hf _ _ (by intro i hi; simp [exchange,hi])
    have e₂ : g (exchange T x y) = g x :=
      hg _ _ (by intro i hi; simp [exchange,mem_compl.mp hi])
    change weight p (exchange T x y) * weight p (exchange T y x) * _ = _
    rw [swap_weight]
    change _ * (f (exchange T x y) * g (exchange T x y)) = _
    rw [e₁,e₂]
    ring
  have h1 : ∑ y, weight p y = 1 := by simpa [av] using av_const p 1
  have he' (x y : V n) : F (x,y) = weight p x * (f x * g x) * weight p y := by
    unfold F
    dsimp
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [he, he', ← mul_sum, ← sum_mul, h1, mul_one] at h
  rw [mul_comm (av p f)]
  exact h.symm
lemma indep_prod (p : Bias n) (F : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → V n → ℝ)
    (hpair : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint i j)
    (hf : ∀ i ∈ F, ∀ x y, Agrees i x y → f i x = f i y) :
    av p (fun x ↦ ∏ i ∈ F, f i x) = ∏ i ∈ F, av p (f i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    have hsub : F ⊆ insert a F := subset_insert _ _
    simp only [prod_insert ha]
    rw [indep_pair p a (f a) (fun x ↦ ∏ i ∈ F, f i x) (hf a (mem_insert_self _ _))]
    · rw [ih (fun i hi j hj ↦ hpair i (hsub hi) j (hsub hj)) (fun i hi ↦ hf i (hsub hi))]
    · intro x y he
      apply prod_congr rfl
      intro i hi
      apply hf i (hsub hi)
      have hd := hpair i (hsub hi) a (mem_insert_self _ _) (by rintro rfl; contradiction)
      exact fun j hj ↦ he j (mem_compl.mpr (disjoint_left.mp hd hj))
lemma mask_contains (p : ℝ) (T : Finset (Fin n)) :
    av (flat n p) (fun x ↦ ind (T ⊆ support x)) = p^T.card := by
  let g (i : Fin n) (y : Bool) :=
    (if y then p else 1-p) * (if i ∈ T then ind (y = true) else 1)
  have e (x : V n) : weight (flat n p) x * ind (T ⊆ support x) = ∏ i, g i (x i) := by
    unfold g
    rw [prod_mul_distrib]
    apply congrArg ((weight (flat n p) x) * ·)
    by_cases h : T ⊆ support x
    · rw [yes h]
      symm
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ T
      · simp [hi, mem_support _ _ |>.mp (h hi)]
      · simp [hi]
    · rw [no h]
      obtain ⟨i,hi,he⟩ := Finset.not_subset.mp h
      rw [mem_support] at he
      exact (prod_eq_zero (mem_univ i) (by simp [hi,he])).symm
  have eg (i : Fin n) : (∑ y : Bool, g i y) = if i ∈ T then p else 1 := by
    by_cases hi : i ∈ T <;> simp [g, hi, ind]
  unfold av
  simp only [e]
  rw [← Fintype.prod_sum g]
  simp only [eg, Fintype.prod_ite_mem, prod_const]
end P358
end
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ}
lemma chord {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) : exp (-z) ≤ 1 + (-1/2)*z := by
  have hp := hz.1
  have h := Real.add_one_le_exp z
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+(-1/2)*z by linarith [hz.2])
  linarith [mul_nonneg hp (sub_nonneg.mpr hz.2)]
lemma deviation {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {r : ℝ}
    (F : Finset (Finset (Fin n))) (hpair : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint i j)
    (g : Finset (Fin n) → V n → ℝ)
    (hg : ∀ i ∈ F, ∀ x y, Agrees i x y → g i x = g i y)
    (hb : ∀ i ∈ F, ∀ x, g i x ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ i ∈ F, r ≤ av (flat n p) (g i))
    (bad : V n → Prop) (hbad : ∀ x, bad x → ∑ i ∈ F, g i x < 1) :
    av (flat n p) (fun x ↦ ind (bad x)) ≤ exp (1 - (F.card:ℝ)*r/2) := by
  let f (i) (x) := exp (-g i x)
  let q := flat n p
  have hv : Valid q := valid_flat hp
  have hrow (i) (hi : i ∈ F) : av q (f i) ≤ exp (-r/2) := by
    refine le_trans (av_mono hv (f := f i) fun x ↦ chord (hb i hi x)) ?_
    rw [av_add, av_const, av_mul]
    apply le_trans _ (Real.add_one_le_exp _)
    have h : r ≤ av q (g i) := hm i hi
    linarith
  have he : av q (fun x ↦ ∏ i ∈ F, f i x) ≤ exp (-(F.card:ℝ)*r/2) := by
    rw [indep_prod q F f hpair (by intro i hi x y h; unfold f; rw [hg i hi x y h])]
    apply le_trans (b := ∏ _i ∈ F, exp (-r/2))
    · exact Finset.prod_le_prod (fun i _ ↦ av_nn hv fun _ ↦ (exp_pos _).le) hrow
    · rw [prod_const, ← exp_nat_mul]
      exact le_of_eq (by congr 1; ring)
  have he' (x) : ind (bad x) ≤ exp 1 * ∏ i ∈ F, f i x := by
    unfold f
    rw [← exp_sum, ← exp_add,sum_neg_distrib]
    by_cases h : bad x
    · rw [yes h]
      exact Real.one_le_exp (by linarith [hbad x h])
    · rw [no h]
      exact (exp_pos _).le
  apply (av_mono hv he').trans
  rw [av_mul, show 1 - (F.card:ℝ)*r/2 = 1 + (-(F.card:ℝ)*r/2) by ring, exp_add]
  exact mul_le_mul_of_nonneg_left he (exp_pos _).le
end P358
end
noncomputable section
namespace P358
open Real Finset
variable {n D : ℕ}
structure Quota (n D : ℕ) where
  w : Finset (Fin n) → ℝ
  nn : ∀ T, 0 ≤ w T
  deg : ∀ T, w T ≠ 0 → T.card ≤ D
  target : ℝ
namespace Quota
variable (q : Quota n D) (Y R : Finset (Fin n))
def value : ℝ := ∑ T ∈ Y.powerset, q.w T
def fresh := (Y ∪ R).powerset \ Y.powerset
def bonus : ℝ := ∑ T ∈ fresh Y R, q.w T
def part (u : V n) : ℝ :=
  ∑ T ∈ fresh Y R, q.w T * ind (T \ Y ⊆ support u)
def share (u : V n) : ℝ := q.part Y R u / q.bonus Y R
lemma value_mono {Y R : Finset (Fin n)} (h : Y ⊆ R) : q.value Y ≤ q.value R :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h) fun _ _ _ ↦ q.nn _
lemma bonus_eq : q.bonus Y R + q.value Y = q.value (Y ∪ R) := by
  exact sum_sdiff (powerset_mono.mpr (subset_union_left (s₂ := R) (s₁ := Y)))
lemma local_share (x y : V n) (he : Agrees R x y) : q.share Y R x = q.share Y R y := by
  unfold share part
  congr 1
  apply sum_congr rfl
  intro T hT
  have ht := mem_powerset.mp (mem_sdiff.mp hT).1
  have hr (i) (hi : i ∈ T \ Y) : i ∈ R :=
    (mem_union.mp (ht (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have e : T \ Y ⊆ support x ↔ T \ Y ⊆ support y := by
    constructor
    · intro hsub i hi
      rw [mem_support, ← he i (hr i hi)]
      exact mem_support _ _ |>.mp (hsub hi)
    · intro hsub i hi
      rw [mem_support, he i (hr i hi)]
      exact mem_support _ _ |>.mp (hsub hi)
  rw [e]
lemma part_nn (u : V n) : 0 ≤ q.part Y R u :=
  sum_nonneg fun T _ ↦ mul_nonneg (q.nn T) (ind_nn _)
lemma share_unit (hb : 0 < q.bonus Y R) (u : V n) : q.share Y R u ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (q.part_nn _ _ _) hb.le, (div_le_one hb).mpr ?_⟩
  apply sum_le_sum
  intro T _
  exact mul_le_of_le_one_right (q.nn T) (by unfold ind; split <;> norm_num)
lemma average_share {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 0 < q.bonus Y R) :
    p^D ≤ av (flat n p) (q.share Y R) := by
  have h (u) : q.share Y R u = (q.bonus Y R)⁻¹ * q.part Y R u := by
    rw [share, div_eq_inv_mul]
  rw [show q.share Y R = _ from funext h, av_mul]
  rw [← div_eq_inv_mul, le_div_iff₀ hb]
  unfold part bonus
  rw [av_sum,mul_sum]
  apply sum_le_sum
  intro T _
  rw [av_mul,mask_contains,mul_comm (p^D)]
  by_cases hn : q.w T = 0
  · simp [hn]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.1 hp.2
    (le_trans (card_le_card sdiff_subset) (q.deg T hn))) (q.nn T)
lemma disjoint_fresh {A B : Finset (Fin n)} (h : Disjoint A B) :
    Disjoint (fresh Y A) (fresh Y B) := by
  apply disjoint_left.mpr
  intro T ha hb
  have hA := mem_powerset.mp (mem_sdiff.mp ha).1
  have hB := mem_powerset.mp (mem_sdiff.mp hb).1
  apply (mem_sdiff.mp ha).2
  apply mem_powerset.mpr
  intro i hi
  by_contra hn
  exact disjoint_left.mp h ((mem_union.mp (hA hi)).resolve_left hn)
    ((mem_union.mp (hB hi)).resolve_left hn)
lemma earned (u : V n) (F : Finset (Finset (Fin n)))
    (hf : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint i j) :
    ∑ A ∈ F, q.part Y A u ≤ q.bonus Y (support u) := by
  have hd : Set.PairwiseDisjoint (↑F) (fresh Y) :=
    fun i hi j hj he ↦ disjoint_fresh Y (hf i hi j hj he)
  unfold part
  rw [← sum_biUnion hd]
  let L := (F.biUnion (fresh Y)).filter fun T ↦ T \ Y ⊆ support u
  have hL : L ⊆ fresh Y (support u) := by
    intro T ht
    obtain ⟨ht,hh⟩ := mem_filter.mp ht
    obtain ⟨_,_,h⟩ := mem_biUnion.mp ht
    refine mem_sdiff.mpr ⟨mem_powerset.mpr ?_, (mem_sdiff.mp h).2⟩
    intro i hi
    by_cases he : i ∈ Y
    · exact mem_union_left _ he
    · exact mem_union_right _ (hh (mem_sdiff.mpr ⟨hi,he⟩))
  apply le_trans (b := ∑ T ∈ L, q.w T) _ (sum_le_sum_of_subset_of_nonneg hL fun _ _ _ ↦ q.nn _)
  unfold L
  rw [sum_filter]
  apply sum_le_sum
  intro T _
  by_cases ht : T \ Y ⊆ support u <;> simp [ht]
end Quota
end P358
end
noncomputable section
namespace P358
open Real Finset
variable {n D : ℕ} {p : ℝ}
lemma Quota.round (q : Quota n D) (Y : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (hf : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint i j)
    (hpass : ∀ R ∈ F, q.target ≤ q.value (Y ∪ R)) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    av (flat n p) (fun u ↦ ind (q.value (Y ∪ support u) < q.target)) ≤
      exp (1 - (F.card:ℝ)*p^D/2) := by
  by_cases h : q.target ≤ q.value Y
  · have hh (u : V n) : ¬q.value (Y ∪ support u) < q.target :=
      not_lt.mpr (h.trans (q.value_mono subset_union_left))
    simp only [no (hh _),av_const]
    exact (exp_pos _).le
  let d := q.target - q.value Y
  have hd : 0 < d := sub_pos.mpr (lt_of_not_ge h)
  have he (R) (hr : R ∈ F) : d ≤ q.bonus Y R := by
    unfold d
    linarith only [q.bonus_eq Y R,hpass R hr]
  have hb (R) (hr : R ∈ F) := hd.trans_le (he R hr)
  refine deviation hp F hf (q.share Y) (fun R _ ↦ q.local_share Y R)
    (fun R hr ↦ q.share_unit Y R (hb R hr)) (fun R hr ↦ q.average_share Y R hp (hb R hr)) _ ?_
  intro u hu
  have hh : ∑ R ∈ F, q.share Y R u ≤ (∑ R ∈ F, q.part Y R u)/d := by
    rw [Finset.sum_div]
    exact sum_le_sum fun R hr ↦ div_le_div_of_nonneg_left (q.part_nn _ _ _) hd (he R hr)
  apply hh.trans_lt
  rw [div_lt_one hd]
  unfold d
  linarith only [hu,q.earned Y u F hf,q.bonus_eq Y (support u)]
def byQuotas (Q : Finset (Quota n D)) (x : V n) : Prop :=
  ∀ q ∈ Q, q.target ≤ q.value (support x)
end P358
end
noncomputable section
namespace P358
open Real Finset
variable {n D : ℕ} {p : ℝ}
def loss (Q : Finset (Quota n D)) (S : Finset (Fin n)) (x u : V n) :=
  ind (¬ Winner (byQuotas Q) (S ∪ support u) x)
end P358
end
noncomputable section
namespace P358
open Real Filter
open scoped Topology
variable {a a₀ γ β p : ℝ}
end P358
end
end

-- P358Proof.Separation
section
noncomputable section
namespace P358
open Real Finset
variable {n D : ℕ} {P Q : V n → Prop} {S : Finset (Fin n)} {p : ℝ}
def Covers (P Q : V n → Prop) (S : Finset (Fin n)) :=
  ∀ x, Winner P S x → Winner Q S x
lemma Covers.extend (h : Covers P Q S) (B : Finset (Fin n)) : Covers P Q (S ∪ B) := by
  rintro x ⟨y,hy,he⟩
  obtain ⟨z,hz,hzy⟩ := h y ⟨y,hy, fun _ _ ↦ rfl⟩
  exact ⟨z,hz,fun i hi ↦ (he i hi).trans (hzy i (fun hh ↦ hi (mem_union_left _ hh)))⟩
lemma Covers.many (h : Covers P Q S) (x : V n) (r : ℝ)
    (hx : Many P S x r) : Many Q S x r := by
  rcases hx with h'|⟨F,hF,hc⟩
  · exact Or.inl (h x h')
  · refine Or.inr ⟨F,⟨?_,hF.2⟩,hc⟩
    intro R hr
    obtain ⟨hn,hd,hw⟩ := hF.1 R hr
    exact ⟨hn,hd,h.extend R x hw⟩
def falsePositive (P Q : V n → Prop) (S : Finset (Fin n)) (p : ℝ) :=
  pair p (fun u x ↦ ind (Winner Q (S ∪ support u) x ∧ ¬Winner P (S ∪ support u) x))
end P358
end
noncomputable section
namespace P358
open Real Filter Finset
open scoped Topology
variable {a a₀ γ β p c θ ε : ℝ} {up : Bool}
end P358
end
noncomputable section
namespace P358
open Real Filter Finset OMA.S_bourgain_p358
open scoped Topology
variable {n : ℕ}
lemma exchange_fair (T : Finset (Fin n)) (g : V n → ℝ) :
    pair (1/2) (fun x y ↦ g (exchange T x y)) = fair g := by
  let p := flat n (1/2)
  let F (z : V n × V n) := (weight p z.1 * weight p z.2) * g z.1
  have h := Equiv.sum_comp (swapOn T) F
  have hs (x y : V n) : F (swapOn T (x,y)) =
      weight p x * (weight p y * g (exchange T x y)) := by
    change weight p (exchange T x y) * weight p (exchange T y x) * g (exchange T x y) = _
    rw [swap_weight, mul_assoc]
  have h₁ : ∑ y, weight p y = 1 := by simpa [av] using av_const p 1
  have hf (x y : V n) : F (x,y) = weight p x * g x * weight p y := by
    unfold F
    dsimp
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [hs,hf,← mul_sum,h₁,mul_one] at h
  exact h
def segment (n k : ℕ) : Finset (Fin n) := univ.filter (fun i ↦ i.val < k)
lemma slice_card (n k d : ℕ) :
    (segment n (k+d) \ segment n k).card ≤ d := by
  rw [← card_range d]
  apply card_le_card_of_injOn (fun i : Fin n ↦ i.val-k)
  · intro i hi
    simp [segment] at hi
    simp only [mem_coe,mem_range]
    omega
  · intro i hi j hj he
    simp [segment] at hi hj
    apply Fin.ext
    dsimp at he
    omega
def crossing (P : V n → Prop) (T : Finset (Fin n)) : ℝ :=
  pair (1/2) (fun x y ↦ ind (¬P x) * ind (P (exchange T x y)))
lemma crossing_step (P : V n → Prop) (S T : Finset (Fin n)) (hst : S ⊆ T) :
    crossing P T + prob P ≤ crossing P S + prob (Winner P (T \ S)) := by
  have h (x y : V n) :
      ind (¬P x) * ind (P (exchange T x y)) + ind (P (exchange S x y)) ≤
      ind (¬P x) * ind (P (exchange S x y)) +
        ind (Winner P (T \ S) (exchange S x y)) := by
    have h₁ : P (exchange S x y) → Winner P (T \ S) (exchange S x y) :=
      fun hh ↦ ⟨_,hh,fun _ _ ↦ rfl⟩
    have h₂ : P (exchange T x y) → Winner P (T \ S) (exchange S x y) := by
      intro hh
      refine ⟨_,hh,?_⟩
      intro i hi
      by_cases hs : i ∈ S
      · simp [exchange,hs,hst hs]
      · have ht : i ∉ T := fun ht ↦ hi (mem_sdiff.mpr ⟨ht,hs⟩)
        simp [exchange,hs,ht]
    by_cases hw : Winner P (T \ S) (exchange S x y)
    · rw [yes hw]
      unfold ind
      split_ifs <;> norm_num
    · rw [no hw,no (mt h₁ hw),no (mt h₂ hw)]
  have he := pair_mono (show (1:ℝ)/2 ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num) h
  rw [pair_add,pair_add,exchange_fair S (fun z ↦ ind (P z)),
     exchange_fair S (fun z ↦ ind (Winner P (T \ S) z))] at he
  exact he
lemma crossing_all (P : V n → Prop) (k : ℕ) (hk : n ≤ k) :
    crossing P (segment n k) = (1-prob P)*prob P := by
  have he (x y : V n) : exchange (segment n k) x y = y := by
    funext i
    have hi : i ∈ segment n k := mem_filter.mpr ⟨mem_univ _,i.isLt.trans_le hk⟩
    simp [exchange,hi]
  unfold crossing pair fair
  simp only [he,av_mul]
  change av (flat n (1/2)) (fun x ↦ ind (¬P x) * prob P) = _
  simp_rw [mul_comm _ (prob P)]
  rw [av_mul,← prob_not]
  rfl
lemma crossing_zero (P : V n → Prop) : crossing P (segment n 0) = 0 := by
  have he (x y : V n) : exchange (segment n 0) x y = x := by
    funext i
    simp [exchange,segment]
  have h (x : V n) : ind (¬P x)*ind (P x) = 0 := by
    by_cases h : P x <;> simp [h]
  simp [crossing, pair, fair, he, h]
lemma small_projection {c : ℝ} (f : Rule n)
    (hi : ∀ S : Finset (Fin n), S.card = n/10 → Iplus f S < c)
    (T : Finset (Fin n)) (ht : T.card ≤ n/10) :
    prob (Winner (accepts f) T) ≤ expectation f + c := by
  obtain ⟨S,hsub,_,hs⟩ := exists_subsuperset_card_eq (subset_univ T) ht
    (by simpa using Nat.div_le_self n 10)
  apply (pad hsub _).trans
  rw [winner_iff]
  exact add_le_add_right (hi S hs).le _
theorem hybrid_bound {c : ℝ} (hn : 90 ≤ n) (f : Rule n)
    (hi : ∀ S : Finset (Fin n), S.card = n/10 → Iplus f S < c) :
    (1-expectation f)*expectation f ≤ 11*c := by
  let d := n/10
  have h (j : ℕ) : crossing (accepts f) (segment n (j*d)) ≤ j*c := by
    induction j with
    | zero => simp [crossing_zero]
    | succ j ih =>
      rw [Nat.succ_mul, Nat.cast_succ]
      have hsub : segment n (j*d) ⊆ segment n (j*d+d) := by
        intro i hi'
        simp [segment] at hi' ⊢
        omega
      have hh := crossing_step (accepts f) _ _ hsub
      rw [prob_accepts] at hh
      linarith only [ih,hh, small_projection f hi _ (slice_card n (j*d) d)]
  have he := h 11
  rw [crossing_all _ _ (by unfold d; omega),prob_accepts] at he
  norm_num at he
  exact he
theorem vanishing_projection (f : ∀ n, Rule n)
    (hu : ∀ᶠ n in atTop, expectation (f n) ≤ 1/2)
    (hi : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∀ S : Finset (Fin n),
      S.card = n/10 → Iplus (f n) S < c)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n in atTop, ∀ T : Finset (Fin n), (T.card:ℝ) ≤ (1/10:ℝ)*n →
      prob (Winner (accepts (f n)) T) ≤ θ := by
  filter_upwards [eventually_ge_atTop 90,hu,hi (θ/23) (by positivity)] with n hn hm hh
  intro T ht
  have hc : T.card ≤ n / 10 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mpr
    exact_mod_cast (show (T.card:ℝ)*10 ≤ n by linarith)
  have he := prob_nn (accepts (f n))
  rw [prob_accepts] at he
  linarith only [small_projection (f n) hh _ hc,hybrid_bound hn (f n) hh,
    mul_nonneg (sub_nonneg.mpr hm) he]
end P358
end
noncomputable section
namespace P358
open Real Filter Finset OMA.S_bourgain_p358
open scoped Topology
end P358
end
end

-- P358Proof.Prediction
section
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ}
lemma cons_order {a b : Bool} (h : a ≤ b) {x y : V n} (he : x ≤ y) :
    (Fin.cons a x : V (n+1)) ≤ Fin.cons b y := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using h
  | succ i => simpa using he i
theorem harris {f g : V n → ℝ} (hf : Monotone f) (hg : Antitone g) :
    fair (fun x ↦ f x * g x) ≤ fair f * fair g := by
  induction n with
  | zero => simp [fair,av_zero]
  | succ n ih =>
    let F (i : Bool) (x : V n) := f (Fin.cons i x)
    let G (i : Bool) (x : V n) := g (Fin.cons i x)
    have h (i : Bool) : fair (fun x ↦ F i x * G i x) ≤ fair (F i) * fair (G i) :=
      ih (fun _ _ h ↦ hf (cons_order le_rfl h)) (fun _ _ h ↦ hg (cons_order le_rfl h))
    have ha : fair (F false) ≤ fair (F true) :=
      av_mono (half n) fun _ ↦ hf (cons_order (by decide) le_rfl)
    have hb : fair (G true) ≤ fair (G false) :=
      av_mono (half n) fun _ ↦ hg (cons_order (by decide) le_rfl)
    rw [fair_succ,fair_succ f,fair_succ g]
    change (fair (fun x ↦ F false x * G false x) + fair (fun x ↦ F true x * G true x))/2 ≤
      ((fair (F false) + fair (F true))/2) * ((fair (G false) + fair (G true))/2)
    linarith only [h false,h true,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
def forceOn (T : Finset (Fin n)) (x : V n) : V n :=
  fun i ↦ if i ∈ T then true else x i
lemma force_mono (T : Finset (Fin n)) : Monotone (forceOn T) := by
  intro x y he i
  by_cases hi : i ∈ T
  · simp [forceOn,hi]
  · simpa [forceOn,hi] using he i
lemma on_term (T : Finset (Fin n)) (P : V n → Prop) :
    prob (fun x ↦ T ⊆ support x ∧ P x) =
    (1/2:ℝ)^T.card * prob (fun x ↦ P (forceOn T x)) := by
  let f (x : V n) := ind (T ⊆ support x)
  let g (x : V n) := ind (P (forceOn T x))
  have he (x : V n) : ind (T ⊆ support x ∧ P x) = f x * g x := by
    by_cases h : T ⊆ support x
    · have h' : forceOn T x = x := by
        funext i
        by_cases hi : i ∈ T
        · simp [forceOn,hi,(mem_support _ _).mp (h hi)]
        · simp [forceOn,hi]
      simp [f,g,h,h']
    · simp [h,f]
  have hf (x y : V n) (h : Agrees T x y) : f x = f y := by
    have hh : T ⊆ support x ↔ T ⊆ support y := by
      constructor
      · intro hx i hi
        rw [mem_support, ← h i hi]
        exact (mem_support _ _).mp (hx hi)
      · intro hy i hi
        rw [mem_support,h i hi]
        exact (mem_support _ _).mp (hy hi)
    simp [f,hh]
  have hg (x y : V n) (h : Agrees Tᶜ x y) : g x = g y := by
    have hh : forceOn T x = forceOn T y := by
      funext i
      by_cases hi : i ∈ T
      · simp [forceOn,hi]
      · simp [forceOn,hi,h i (mem_compl.mpr hi)]
    simp [g,hh]
  unfold prob fair
  simp only [he]
  rw [indep_pair _ T f g hf hg,show av (flat n (1/2)) f = _ from mask_contains (1/2) T]
end P358
end
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ} {P Q : V n → Prop} {θ : ℝ}
lemma ind_le {a b : Prop} (h : a → b) : ind a ≤ ind b := by
  by_cases ha : a
  · rw [yes ha,yes (h ha)]
  · rw [no ha]
    exact ind_nn _
lemma term_precision (T : Finset (Fin n)) (hp : Monotone P) (hq : Monotone Q) :
    prob (fun x ↦ T ⊆ support x ∧ P x ∧ ¬Q x) ≤
      prob (Winner P T) * prob (fun x ↦ T ⊆ support x ∧ ¬Q x) := by
  let f (x : V n) := ind (P (forceOn T x))
  let g (x : V n) := ind (¬Q (forceOn T x))
  have hf : Monotone f := fun _ _ h ↦ ind_le (hp (force_mono T h))
  have hg : Antitone g := fun _ _ h ↦ ind_le (mt (hq (force_mono T h)))
  have he (x : V n) : ind (P (forceOn T x) ∧ ¬Q (forceOn T x)) = f x * g x := by
    by_cases h : P (forceOn T x) <;> simp [h,f,g]
  have hw : fair f ≤ prob (Winner P T) := by
    apply av_mono (half n)
    exact fun x ↦ ind_le fun hh ↦ ⟨forceOn T x,hh,fun i hi ↦ by simp [forceOn,hi]⟩
  rw [on_term T (fun x ↦ P x ∧ ¬ Q x), on_term T (fun x ↦ ¬ Q x),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold prob
  simp only [he]
  exact (harris hf hg).trans (mul_le_mul_of_nonneg_right hw (prob_nn _))
def terms (C : Finset (Finset (Fin n))) (x : V n) : Prop := ∃ T ∈ C, T ⊆ support x
lemma terms_mono (C : Finset (Finset (Fin n))) : Monotone (terms C) := by
  intro x y he
  rintro ⟨T,ht,h⟩
  refine ⟨T,ht,fun i hi ↦ ?_⟩
  rw [mem_support]
  have h' := he i
  rw [(mem_support _ _).mp (h hi)] at h'
  exact Bool.eq_true_of_true_le h'
def hit (P Q : V n → Prop) := prob fun x ↦ P x ∧ Q x
lemma hit_insert (P : V n → Prop) (T : Finset (Fin n)) (C : Finset (Finset (Fin n))) :
    hit P (terms (insert T C)) =
    hit P (terms C) + prob (fun x ↦ T ⊆ support x ∧ P x ∧ ¬terms C x) := by
  have he (x : V n) : terms (insert T C) x ↔ T ⊆ support x ∨ terms C x := by
    simp [terms]
  unfold hit prob fair
  rw [← av_add]
  congr 1
  funext x
  dsimp only
  rw [he]
  by_cases h : terms C x <;> by_cases hp : P x <;> simp [h,hp]
lemma terms_insert (T : Finset (Fin n)) (C : Finset (Finset (Fin n))) :
    prob (terms (insert T C)) =
    prob (terms C) + prob (fun x ↦ T ⊆ support x ∧ ¬terms C x) := by
  simpa [hit] using hit_insert (fun _ ↦ True) T C
theorem dnf_precision (C : Finset (Finset (Fin n))) (hp : Monotone P)
    (h : ∀ T ∈ C, prob (Winner P T) ≤ θ) :
    hit P (terms C) ≤ θ * prob (terms C) := by
  induction C using Finset.induction_on with
  | empty => simp [hit,terms,prob,fair,ind]
  | @insert T C _ ih =>
    rw [hit_insert,terms_insert,mul_add]
    refine add_le_add (ih (fun t ht ↦ h t (mem_insert_of_mem ht))) ?_
    exact (term_precision T hp (terms_mono C)).trans
      (mul_le_mul_of_nonneg_right (h T (mem_insert_self _ _)) (prob_nn _))
end P358
end
noncomputable section
namespace P358
open Real Finset Filter OMA.S_bourgain_p358
variable {n d : ℕ} {P Q : V n → Prop}
def mistakes (P Q : V n → Prop) := prob fun x ↦ (P x ∧ ¬Q x) ∨ (Q x ∧ ¬P x)
lemma mistakes_eq (P Q : V n → Prop) :
    mistakes P Q + 2 * hit P Q = prob P + prob Q := by
  unfold mistakes hit prob fair
  rw [← av_mul,← av_add,← av_add]
  congr 1
  funext x
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq,ind]
  norm_num
lemma long_term (T : Finset (Fin n)) (Q : V n → Prop) (h : d < T.card) :
    prob (fun x ↦ T ⊆ support x ∧ Q x) ≤ (1/2:ℝ)^(d+1) := by
  rw [on_term]
  exact (mul_le_of_le_one_right (by positivity) (prob_le _)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
lemma term_gain (T : Finset (Fin n)) (hp : Monotone P) (hq : Monotone Q)
    (hs : T.card ≤ d → prob (Winner P T) ≤ 1/2) :
    2 * prob (fun x ↦ T ⊆ support x ∧ P x ∧ ¬Q x) ≤
      prob (fun x ↦ T ⊆ support x ∧ ¬Q x) + (1/2:ℝ)^(d+1) := by
  by_cases ht : T.card ≤ d
  · have hh := (term_precision T hp hq).trans
      (mul_le_mul_of_nonneg_right (hs ht) (prob_nn _))
    linarith only [hh,show (0:ℝ) ≤ (1/2:ℝ)^(d+1) by positivity]
  · have hh : prob (fun x ↦ T ⊆ support x ∧ P x ∧ ¬ Q x) ≤
        prob (fun x ↦ T ⊆ support x ∧ ¬ Q x) :=
      av_mono (half n) fun _ ↦ ind_le fun h ↦ ⟨h.1,h.2.2⟩
    linarith only [hh,long_term T (fun x ↦ ¬ Q x) (lt_of_not_ge ht)]
theorem dnf_error (C : Finset (Finset (Fin n))) (hp : Monotone P)
    (hs : ∀ T : Finset (Fin n), T.card ≤ d → prob (Winner P T) ≤ 1/2) :
    prob P ≤ mistakes P (terms C) + (C.card:ℝ)*(1/2:ℝ)^(d+1) := by
  have he : 2 * hit P (terms C) ≤ prob (terms C) + (C.card:ℝ)*(1/2:ℝ)^(d+1) := by
    induction C using Finset.induction_on with
    | empty => simp [hit,terms,prob,fair,ind]
    | @insert T C hT ih =>
      rw [hit_insert,terms_insert,card_insert_of_notMem hT,Nat.cast_add,Nat.cast_one]
      linarith only [ih,term_gain T hp (terms_mono C) (hs T)]
  linarith only [he,mistakes_eq P (terms C)]
end P358
end
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ}
def writeBit (i : Fin n) (b : Bool) (x : V n) : V n := fun j ↦ if j = i then b else x j
def flipAt (i : Fin n) (x : V n) : V n := writeBit i (!(x i)) x
lemma flip_twice (i : Fin n) : Function.Involutive (flipAt i) := by
  intro x
  funext j
  by_cases hj : j = i <;> simp [flipAt,writeBit,hj]
lemma flip_fair (i : Fin n) (f : V n → ℝ) :
    fair (fun x ↦ f (flipAt i x)) = fair f := by
  have hw (x : V n) : weight (flat n (1/2)) x = (1/2:ℝ)^n := by
    have e (i : Fin n) : (if x i then flat n (1/2) i else 1 - flat n (1/2) i)
        = 1/2 := by unfold flat; split <;> norm_num
    simp only [weight,e,prod_const,card_univ,Fintype.card_fin]
  simp only [fair,av,hw,← mul_sum]
  exact congrArg ((1/2:ℝ)^n * ·) (Equiv.sum_comp (flip_twice i).toPerm f)
def liftBit (i : Fin n) (P : V n → Prop) (x : V n) :=
  if x i then ∃ b, P (writeBit i b x) else ∀ b, P (writeBit i b x)
lemma lift_pair (i : Fin n) (P : V n → Prop) (x : V n) :
    ind (liftBit i P x) + ind (liftBit i P (flipAt i x)) =
    ind (P x) + ind (P (flipAt i x)) := by
  have he (b) : writeBit i b (flipAt i x) = writeBit i b x := by
    funext j
    by_cases hj : j = i <;> simp [writeBit,flipAt,hj]
  have hw : writeBit i (x i) x = x := by
    funext j
    by_cases hj : j = i <;> simp [writeBit,hj]
  have hf : flipAt i x i = !(x i) := by simp [flipAt,writeBit]
  unfold liftBit
  simp only [he,hf,Bool.exists_bool,Bool.forall_bool]
  have hh : writeBit i (!(x i)) x = flipAt i x := rfl
  cases hx : x i <;> rw [hx] at hw hh <;> simp only [Bool.not_true,Bool.not_false] at hh <;>
    by_cases h₀ : P x <;> by_cases h₁ : P (flipAt i x) <;> simp [hw,hh,h₀,h₁,ind]
lemma lift_prob (i : Fin n) (P : V n → Prop) : prob (liftBit i P) = prob P := by
  have he := congrArg (fair (n := n)) (funext (lift_pair i P))
  unfold fair at he
  rw [av_add,av_add] at he
  have hh (Q : V n → Prop) :
      av (flat n (1/2)) (fun x ↦ ind (Q (flipAt i x))) = prob Q :=
    flip_fair i (fun x ↦ ind (Q x))
  rw [hh,hh] at he
  change prob (liftBit i P) + prob (liftBit i P) = prob P + prob P at he
  linarith
end P358
end
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ}
lemma lift_projection (i : Fin n) (P : V n → Prop) (T : Finset (Fin n)) :
    prob (Winner (liftBit i P) T) ≤ prob (Winner P T) := by
  rw [← lift_prob i (Winner P T)]
  apply av_mono (half n)
  intro x
  apply ind_le
  rintro ⟨y,hy,he⟩
  have hw (b : Bool) (hb : P (writeBit i b y)) (c : Bool) (hc : i ∈ T ∨ c = b) :
      Winner P T (writeBit i c x) := by
    refine ⟨_,hb,?_⟩
    intro j hj
    by_cases h : j = i
    · subst j
      simp [writeBit,hc.resolve_left hj]
    · simp [writeBit,h,he j hj]
  unfold liftBit at *
  by_cases hi : i ∈ T
  · have hb : ∃ b, P (writeBit i b y) := by
      split at hy
      · exact hy
      · exact ⟨true,hy true⟩
    obtain ⟨b,hb⟩ := hb
    split
    · exact ⟨true,hw b hb true (Or.inl hi)⟩
    · exact fun c ↦ hw b hb c (Or.inl hi)
  · rw [he i hi]
    by_cases hj : y i = true
    · rw [if_pos hj] at hy ⊢
      obtain ⟨b,hb⟩ := hy
      exact ⟨b,hw b hb b (Or.inr rfl)⟩
    · rw [if_neg hj] at hy ⊢
      exact fun b ↦ hw b (hy b) b (Or.inr rfl)
def OrderedOn (C : Finset (Fin n)) (P : V n → Prop) :=
  ∀ x y, x ≤ y → (∀ j, j ∉ C → x j = y j) → P x → P y
lemma lift_ordered (i : Fin n) {C : Finset (Fin n)} {P : V n → Prop}
    (h : OrderedOn C P) : OrderedOn (insert i C) (liftBit i P) := by
  intro x y he hh hx
  have step (b : Bool) : P (writeBit i b x) → P (writeBit i b y) := by
    apply h
    · intro j
      by_cases hj : j = i
      · simp [writeBit,hj]
      · simpa [writeBit,hj] using he j
    · intro j hj
      by_cases hi : j = i
      · simp [writeBit,hi]
      · simp [writeBit,hi,hh j (by simp [hi,hj])]
  unfold liftBit at *
  by_cases hi : x i = true
  · have hy : y i = true := Bool.eq_true_of_true_le (hi ▸ he i)
    rw [if_pos hi] at hx
    rw [if_pos hy]
    exact hx.imp step
  · rw [if_neg hi] at hx
    split
    · exact ⟨true,step true (hx true)⟩
    · exact fun b ↦ step b (hx b)
theorem compression (P : V n → Prop) :
    ∃ Q : V n → Prop, Monotone Q ∧ prob Q = prob P ∧
      ∀ T, prob (Winner Q T) ≤ prob (Winner P T) := by
  have h (C : Finset (Fin n)) : ∃ Q : V n → Prop, OrderedOn C Q ∧ prob Q = prob P ∧
      ∀ T, prob (Winner Q T) ≤ prob (Winner P T) := by
    induction C using Finset.induction_on with
    | empty =>
      refine ⟨P,?_,rfl,fun _ ↦ le_rfl⟩
      intro x y _ hh
      rw [show x = y from funext fun j ↦ hh j (notMem_empty _)]
      exact id
    | @insert i C _ ih =>
      obtain ⟨Q,hq,he,ht⟩ := ih
      exact ⟨liftBit i Q,lift_ordered i hq,(lift_prob i Q).trans he,
        fun T ↦ (lift_projection i Q T).trans (ht T)⟩
  obtain ⟨Q,hq,he,ht⟩ := h univ
  exact ⟨Q,fun x y hxy ↦ hq x y hxy (by simp),he,ht⟩
end P358
end
noncomputable section
namespace P358
open Real Filter Finset OMA.S_bourgain_p358
variable {n : ℕ} {P : V n → Prop}
lemma force_wins (hp : Monotone P) (T : Finset (Fin n)) (x : V n) :
    P (forceOn T x) ↔ Winner P T x := by
  constructor
  · intro h
    exact ⟨_,h,fun i hi ↦ by simp [forceOn,hi]⟩
  · rintro ⟨y,hy,he⟩
    refine hp ?_ hy
    intro i
    by_cases hi : i ∈ T
    · simp [forceOn,hi]
    · simp [forceOn,hi,he i hi]
theorem precision_iff (hp : Monotone P) (d : ℕ) (θ : ℝ) :
    (∀ T : Finset (Fin n), T.card ≤ d → prob (Winner P T) ≤ θ) ↔
      ∀ C : Finset (Finset (Fin n)), (∀ T ∈ C, T.card ≤ d) →
         hit P (terms C) ≤ θ * prob (terms C) := by
  refine ⟨fun h C hc ↦ dnf_precision C hp (fun T ht ↦ h T (hc T ht)),?_⟩
  intro h T ht
  have hh := h {T} (by simpa)
  have he : hit P (terms {T}) = (1/2:ℝ)^T.card * prob (Winner P T) := by
    simpa [hit,terms,and_comm,force_wins hp] using on_term T P
  have hm : prob (terms {T}) = (1/2:ℝ)^T.card := by
    simpa [prob,terms,fair] using mask_contains (1/2) T
  rw [he,hm,mul_comm θ] at hh
  exact le_of_mul_le_mul_left hh (by positivity)
theorem p358_dnf (h : LowDensityNoInfluentialCoalition) :
    ∃ β : ℝ, 0 < β ∧ ∃ P : ∀ n : ℕ, V n → Prop, (∀ n, Monotone (P n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) < prob (P n) ∧ prob (P n) ≤ 1/2) ∧
      (∀ θ : ℝ, 0 < θ → ∀ᶠ n : ℕ in atTop, ∀ C : Finset (Finset (Fin n)),
        (∀ T ∈ C, T.card ≤ n/10) → hit (P n) (terms C) ≤ θ * prob (terms C)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ C : Finset (Finset (Fin n)),
        prob (P n) ≤ mistakes (P n) (terms C) + (C.card:ℝ)*(1/2:ℝ)^(n/10+1)) := by
  obtain ⟨β,hβ,f,N,hf,hi⟩ := h
  choose P hP he hw using fun n ↦ compression (accepts (f n))
  have hd := eventually_atTop.2 ⟨N,hf⟩
  have hmax (θ : ℝ) (hθ : 0 < θ) :
      ∀ᶠ n in atTop, ∀ T : Finset (Fin n), T.card ≤ n/10 → prob (Winner (P n) T) ≤ θ := by
    have hh := vanishing_projection f (hd.mono fun _ h ↦ h.2)
      (fun c hc ↦ eventually_atTop.2 (hi c hc)) hθ
    filter_upwards [hh] with n hn
    intro T ht
    apply (hw n T).trans
    apply hn T
    have hc := (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mp ht
    have hr : (T.card:ℝ)*10 ≤ n := by exact_mod_cast hc
    linarith
  refine ⟨β,hβ,P,hP,?_,?_,?_⟩
  · filter_upwards [hd] with n hn
    rw [he,prob_accepts]
    exact hn
  · intro θ hθ
    filter_upwards [hmax θ hθ] with n hn
    exact (precision_iff (hP n) (n/10) θ).mp hn
  · filter_upwards [hmax (1/2) (by norm_num)] with n hn
    exact fun C ↦ dnf_error C (hP n) hn
end P358
end
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ} {P : V n → Prop} {r k : ℝ}
lemma winner_empty (P : V n → Prop) : Winner P ∅ = P := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    rwa [show x = y from funext (fun i ↦ he i (notMem_empty _))]
  · exact fun h ↦ ⟨x,h,fun _ _ ↦ rfl⟩
lemma winner_join (P : V n → Prop) (S T : Finset (Fin n)) :
    Winner (Winner P S) T = Winner P (S ∪ T) := by
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,hzy⟩,hxy⟩
    refine ⟨z,hz,fun i hi ↦ ?_⟩
    simp only [mem_union,not_or] at hi
    exact (hxy _ hi.2).trans (hzy _ hi.1)
  · rintro ⟨y,hy,he⟩
    refine ⟨exchange T x y,⟨y,hy,?_⟩,fun i hi ↦ by simp [exchange,hi]⟩
    intro i hi
    by_cases ht : i ∈ T
    · simp [exchange,ht]
    · simpa [exchange,ht] using he i (by simp [hi,ht])
lemma winner_mono (hp : Monotone P) (S : Finset (Fin n)) :
    Monotone (Winner P S) := by
  intro x y he
  rw [← force_wins hp,← force_wins hp]
  exact hp (force_mono S he)
theorem regular_projection (P : V n → Prop) (hr : 0 < r)
    (hk : exp (-(r*k)) ≤ prob P) :
    ∃ S : Finset (Fin n), (S.card:ℝ) ≤ k ∧ prob P ≤ prob (Winner P S) ∧
      ∀ T : Finset (Fin n), prob (Winner (Winner P S) T) ≤
        prob (Winner P S) * exp (r*T.card) := by
  let v (S : Finset (Fin n)) := prob (Winner P S) * exp (-(r*S.card))
  obtain ⟨S,_,hs⟩ := exists_max_image univ v univ_nonempty
  have he : prob P ≤ v S := by simpa [v,winner_empty] using hs ∅ (mem_univ _)
  have hc : (S.card:ℝ) ≤ k := by
    have hh := (hk.trans he).trans (mul_le_of_le_one_left
      (exp_pos (-(r*S.card))).le (prob_le (Winner P S)))
    exact le_of_mul_le_mul_left (neg_le_neg_iff.mp (exp_le_exp.mp hh)) hr
  refine ⟨S,hc,?_,?_⟩
  · simpa [winner_empty] using pad (empty_subset S) P
  intro T
  rw [winner_join]
  have h := hs (S ∪ T) (mem_univ _)
  unfold v at h
  have hu := (Nat.cast_le (α := ℝ)).mpr (card_union_le S T)
  rw [Nat.cast_add] at hu
  have hh : exp (-(r*S.card)-r*T.card) ≤ exp (-(r*(S ∪ T).card)) := by
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hu hr.le]
  have he' := (mul_le_mul_of_nonneg_left hh (prob_nn (Winner P (S ∪ T)))).trans h
  apply le_of_mul_le_mul_right _ (exp_pos (-(r*S.card)-r*T.card))
  refine he'.trans_eq ?_
  rw [mul_assoc,←exp_add,show r*T.card + (-(r*S.card)-r*T.card) = -(r*S.card) by ring]
end P358
end
noncomputable section
namespace P358
open Real Finset Filter OMA.S_bourgain_p358
variable {n : ℕ} {P : V n → Prop} {r k : ℝ}
theorem p358_iff_precision :
    LowDensityNoInfluentialCoalition ↔
      ∃ β : ℝ, 0 < β ∧ ∃ P : ∀ n : ℕ, V n → Prop, (∀ n, Monotone (P n)) ∧
        (∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) < prob (P n) ∧ prob (P n) ≤ 1/2) ∧
        ∀ θ : ℝ, 0 < θ → ∀ᶠ n : ℕ in atTop, ∀ C : Finset (Finset (Fin n)),
          (∀ T ∈ C, T.card ≤ n/10) → hit (P n) (terms C) ≤ θ * prob (terms C) := by
  classical
  constructor
  · intro h
    obtain ⟨β,hβ,P,hp,hd,hh,_⟩ := p358_dnf h
    exact ⟨β,hβ,P,hp,hd,hh⟩
  · rintro ⟨β,hβ,P,hp,hd,hh⟩
    let f (n : ℕ) (x : V n) : Bool := decide (P n x)
    have he (n : ℕ) : accepts (f n) = P n := by
      ext x
      simp [accepts,f]
    have hm (n : ℕ) : expectation (f n) = prob (P n) := by rw [← prob_accepts,he]
    obtain ⟨N,hN⟩ := eventually_atTop.1 hd
    refine ⟨β,hβ,f,N,?_,?_⟩
    · intro n hn
      rw [hm]
      exact hN n hn
    · intro c hc
      obtain ⟨M,hM⟩ := eventually_atTop.1 (hh (c/2) (by positivity))
      refine ⟨M,?_⟩
      intro n hn T ht
      have hw := (precision_iff (hp n) (n/10) (c/2)).mpr (hM n hn) T ht.le
      rw [← he n,winner_iff,hm] at hw
      linarith only [hc,hw,prob_nn (P n)]
end P358
end
end

-- P358Proof.RateReduction
section
noncomputable section
namespace P358.Reduction
open Real Filter Finset OMA.S_bourgain_p358
open scoped Topology
variable {n : ℕ} {β C : ℝ}
def slope (β : ℝ) (n : ℕ) := 10*β*log n / (n:ℝ)
def Controlled (P : V n → Prop) (s : ℝ) :=
  ∀ T : Finset (Fin n), prob (Winner P T) ≤ prob P * exp (s*T.card)
def RateBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (P : V n → Prop), Monotone P → 0 < prob P → prob P < 1 →
    ∀ s : ℝ, 0 < s → Controlled P s →
      log (1/prob P) * (-log (1-exp (-s))) ≤ C * n * s * log 2
lemma slope_budget (hn : 0 < n) :
    exp (-(slope β n * ((n:ℝ)/10))) = (n:ℝ)^(-β) := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [Real.rpow_def_of_pos hn']
  unfold slope
  congr 1
  field_simp
end P358.Reduction
end
end

-- P358Proof.RateGap
section
noncomputable section
namespace P358.Reduction
open Real Filter Finset OMA.S_bourgain_p358
variable {n : ℕ} {P : V n → Prop} {β s g : ℝ}
lemma density_agrees (P : V n → Prop) : cubeDensity P = prob P := by
  rw [prob, fair_ind]
  rfl
lemma coalition_agrees (P : V n → Prop) (T : Finset (Fin n)) :
    coalitionProb P T = prob (Winner P T) := density_agrees _
def HasPacking (P : V n → Prop) (g : ℝ) :=
  ∃ m : ℕ, 0 < m ∧ ∃ W : Finset (Fin n), (W.card:ℝ) ≤ g*m ∧ ForcesWin P W ∧
    ∃ B : Fin m → Finset (Fin n), (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
      ∀ i, Rejects P (B i)
end P358.Reduction
end
end

-- P358Proof.RateStability
section
noncomputable section
namespace P358.Reduction
open Real Filter Finset OMA.S_bourgain_p358
variable {n : ℕ} {P : V n → Prop} {β s t ε : ℝ}
theorem assignment_lower (hmono : Monotone P) (hc : Controlled P s)
    (B : Finset (Fin n)) (y : V n) :
    prob P * (1 - ((2:ℝ)^B.card - 1) * (exp s - 1)) ≤ prob (fun x ↦ P (exchange B x y)) := by
  have hb : 0 ≤ (2:ℝ)^B.card - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have ht : prob (fun x ↦ P (forceNo B x)) ≤ prob (fun x ↦ P (exchange B x y)) := by
    rw [← density_agrees,← density_agrees]
    apply cubeDensity_mono
    intro x h
    apply hmono _ h
    intro i
    by_cases hi : i ∈ B <;> simp [forceNo,exchange,hi]
  apply le_trans _ ht
  by_cases h : B = ∅
  · subst B
    have hz : forceNo (∅ : Finset (Fin n)) = id := by funext x i; simp [forceNo]
    simp [hz]
  have hpos : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
  have hu : ∑ i ∈ B, (coalitionProb P {i} - cubeDensity P) ≤
      (B.card:ℝ) * (prob P * exp s - prob P) := by
    calc
      _ ≤ ∑ _i ∈ B, (prob P * exp s - prob P) := by
        apply sum_le_sum
        intro i _
        rw [coalition_agrees,density_agrees]
        exact sub_le_sub (by simpa using hc {i}) le_rfl
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hh := (singleton_gain_sum_bound hmono B).trans (mul_le_mul_of_nonneg_left hu hb)
  rw [density_agrees,density_agrees] at hh
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hh]
lemma exp_linear {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) : exp x - 1 ≤ 2*x := by
  have h : (1-x) * exp x ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hh
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < 1-x by linarith)
  nlinarith only [h,hx,hu,mul_le_mul_of_nonneg_left hu hx]
theorem assignment_stable (hmono : Monotone P) (hc : Controlled P s) (hs : 0 ≤ s)
    (B : Finset (Fin n)) (y : V n) (hsize : (2:ℝ)^B.card * s ≤ 1/2) :
    |prob (fun x ↦ P (exchange B x y)) - prob P| ≤ prob P * (2 * ((2:ℝ)^B.card * s)) := by
  have ha : 1 ≤ (2:ℝ)^B.card := one_le_pow₀ (by norm_num)
  have hb : (B.card:ℝ) ≤ (2:ℝ)^B.card := by
    exact_mod_cast (Nat.lt_two_pow_self (n := B.card)).le
  have hs' : s ≤ 1/2 := (le_mul_of_one_le_left hs ha).trans hsize
  have hu : prob (fun x ↦ P (exchange B x y)) ≤ prob P * exp (s * B.card) := by
    apply le_trans _ (hc B)
    rw [← density_agrees,← density_agrees]
    exact cubeDensity_mono fun x hx ↦ ⟨exchange B x y,hx,fun i hi ↦ by simp [exchange,hi]⟩
  have hx : s * B.card ≤ (2:ℝ)^B.card * s := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hb hs
  have hlo := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_linear hs hs') (sub_nonneg.mpr ha)) (prob_nn P)
  have hhi := mul_le_mul_of_nonneg_left
    ((exp_linear (by positivity) (hx.trans hsize)).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2))) (prob_nn P)
  exact abs_le.mpr ⟨by linarith only [hlo,assignment_lower hmono hc B y,mul_nonneg (prob_nn P) hs],
    by linarith only [hhi,hu]⟩
theorem short_assignments (hβ : 0 < β) (ht : t < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, Monotone P → Controlled P (slope β n) →
      ∀ B : Finset (Fin n), (B.card:ℝ) * log 2 ≤ t * log n → ∀ y : V n,
      |prob (fun x ↦ P (exchange B x y)) - prob P| ≤ prob P * ε := by
  have he : 0 < min 1 ε / (20*β) := by positivity
  filter_upwards [eventually_gt_atTop 0, eventually_log.eventually (eventually_gt_atTop 0),
    (log_power_small 1 (sub_pos.mpr ht)).eventually (gt_mem_nhds he)] with n hn hl hu
  intro P hm hc B hB y
  have hn' : 0 < (n:ℝ) := by positivity
  have hs : 0 ≤ slope β n := by unfold slope; positivity
  have hb : (2:ℝ)^B.card ≤ (n:ℝ)^t := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rwa [log_pow,log_rpow hn']
  rw [Real.rpow_one] at hu
  have hh : 2 * ((2:ℝ)^B.card * slope β n) ≤ min 1 ε := by
    calc
      _ ≤ 2 * ((n:ℝ)^t * slope β n) := by gcongr
      _ = log (n:ℝ) / (n:ℝ)^(1-t) * (20 * β) := by
        unfold slope
        rw [Real.rpow_sub hn',Real.rpow_one]
        field_simp
        ring
      _ ≤ _ := ((lt_div_iff₀ (by positivity)).mp hu).le
  have he' := hh.trans (min_le_left _ _)
  exact (assignment_stable hm hc hs B y (by linarith)).trans
    (mul_le_mul_of_nonneg_left (hh.trans (min_le_right _ _)) (prob_nn P))
theorem stable_family (h : LowDensityNoInfluentialCoalition) :
    ∃ β : ℝ, 0 < β ∧ ∃ Q : ∀ n : ℕ, V n → Prop,
      (∀ n, Monotone (Q n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) < prob (Q n) ∧ Controlled (Q n) (slope (2*β) n)) ∧
      (∀ θ : ℝ, 0 < θ → ∀ᶠ n : ℕ in atTop, ∀ T : Finset (Fin n),
        T.card ≤ n / 20 → prob (Winner (Q n) T) ≤ θ) ∧
      ∀ t : ℝ, t < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ B : Finset (Fin n), (B.card:ℝ) * log 2 ≤ t * log n → ∀ y : V n,
          |prob (fun x ↦ Q n (exchange B x y)) - prob (Q n)| ≤ prob (Q n) * ε := by
  classical
  obtain ⟨β,hβ,P,hp,hd,hh⟩ := p358_iff_precision.mp h
  let Good (n : ℕ) (S : Finset (Fin n)) := S.card ≤ n/20 ∧
    (n:ℝ)^(-β) < prob (Winner (P n) S) ∧ Controlled (Winner (P n) S) (slope (2*β) n)
  have he : ∀ᶠ n : ℕ in atTop, ∃ S, Good n S := by
    filter_upwards [hd,eventually_gt_atTop 0,
      eventually_log.eventually (eventually_gt_atTop 0)] with n hden hn hl
    have hs : 0 < slope (2*β) n := by unfold slope; positivity
    have hb : exp (-(slope (2*β) n * ((n:ℝ)/20))) ≤ prob (P n) := by
      rw [show slope (2*β) n * ((n:ℝ)/20) = slope β n * ((n:ℝ)/10) by unfold slope; ring,
        slope_budget hn]
      exact hden.1.le
    obtain ⟨S,hS,hp',hc⟩ := regular_projection (P n) hs hb
    refine ⟨S,?_,hden.1.trans_le hp',hc⟩
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 20)).mpr
    exact_mod_cast (show (S.card:ℝ)*20 ≤ n by linarith)
  have sel : ∀ n, ∃ S, (∃ T, Good n T) → Good n S := by
    intro n
    by_cases hn : ∃ T, Good n T
    · exact ⟨hn.choose,fun _ ↦ hn.choose_spec⟩
    · exact ⟨∅,fun h' ↦ (hn h').elim⟩
  choose S hs using sel
  let Q := fun n ↦ Winner (P n) (S n)
  have hq : ∀ n, Monotone (Q n) := fun n ↦ winner_mono (hp n) (S n)
  refine ⟨β,hβ,Q,hq,?_,?_,?_⟩
  · filter_upwards [he] with n hn
    exact (hs n hn).2
  · intro θ hθ
    filter_upwards [he,hh θ hθ] with n hn hmax
    intro T ht
    unfold Q
    rw [winner_join]
    apply (precision_iff (hp n) (n/10) θ).mpr hmax
    have hcard := (hs n hn).1
    have hsum := card_union_le (S n) T
    omega
  · intro t ht ε hε
    filter_upwards [he,short_assignments (mul_pos (by norm_num : (0:ℝ)<2) hβ) ht hε]
      with n hn hshort
    exact hshort (Q n) (hq n) (hs n hn).2.2
end P358.Reduction
end
end

-- P358Proof.RateHarper
section
namespace P358
noncomputable section
open scoped Classical
open Finset
private lemma neg_mul_log_tangent {x x₀ : ℝ} (hx : 0 ≤ x) (hx₀ : 0 < x₀) :
    -(x * Real.log x) ≤ -(x₀ * Real.log x₀) - (1 + Real.log x₀) * (x - x₀) := by
  by_cases h0 : x = 0
  · subst h0
    simp
    linarith
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    have h := Real.log_le_sub_one_of_pos (div_pos hx₀ hx_pos)
    rw [Real.log_div hx₀.ne' hx_pos.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h hx_pos.le
    have hdiv : x * (x₀ / x - 1) = x₀ - x := by
      field_simp [hx_pos.ne']
    rw [hdiv] at hmul
    linarith
private lemma neg_mul_log_concave_comb {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (-(a * Real.log a)) + t * (-(b * Real.log b)) ≤
      -(((1 - t) * a + t * b) * Real.log ((1 - t) * a + t * b)) := by
  set x₀ : ℝ := (1 - t) * a + t * b
  by_cases hx₀ : x₀ = 0
  · have ha1 : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht1) ha
    have hb1 : 0 ≤ t * b := mul_nonneg ht0 hb
    have h1 : (1 - t) * a = 0 := by dsimp only [x₀] at hx₀; linarith
    have h2 : t * b = 0 := by dsimp only [x₀] at hx₀; linarith
    have hta : (1 - t) * (-(a * Real.log a)) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h <;> simp [h]
    have htb : t * (-(b * Real.log b)) = 0 := by
      rcases mul_eq_zero.mp h2 with h | h <;> simp [h]
    rw [hx₀, hta, htb]
    simp
  · have hx₀_pos : 0 < x₀ := by
      have hnn : 0 ≤ x₀ := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ha) (mul_nonneg ht0 hb)
      exact lt_of_le_of_ne hnn (Ne.symm hx₀)
    have h1 := neg_mul_log_tangent ha hx₀_pos
    have h2 := neg_mul_log_tangent hb hx₀_pos
    have hcomb :=
      add_le_add
        (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left h2 ht0)
    have hsimp :
        (1 - t) * (-(x₀ * Real.log x₀) - (1 + Real.log x₀) * (a - x₀)) +
          t * (-(x₀ * Real.log x₀) - (1 + Real.log x₀) * (b - x₀)) =
          -(x₀ * Real.log x₀) := by
      dsimp only [x₀]
      ring
    linarith
theorem harper_one_step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    -(((a + b) / 2) * Real.log ((a + b) / 2)) ≤
      (-(a * Real.log a) + -(b * Real.log b)) / 2 + Real.log 2 * (b - a) / 2 := by
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hb_pos : 0 < b := lt_of_le_of_ne (by linarith) (Ne.symm hb0)
      rw [zero_add, Real.log_div hb_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      simp only [zero_mul, neg_zero, zero_add, sub_zero]
      linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hsum_pos : 0 < a + b := by linarith
    set p : ℝ := b / (a + b)
    set q : ℝ := a / (a + b)
    have hpq : p + q = 1 := by
      dsimp only [p, q]
      field_simp [hsum_pos.ne']
      ring
    have hq_pos : 0 < q := div_pos ha_pos hsum_pos
    have hq_le : q ≤ 1 / 2 := by
      dsimp only [q]
      rw [div_le_div_iff₀ hsum_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hq_term : q * Real.log 2 ≤ -(q * Real.log q) := by
      have hlog : Real.log q ≤ Real.log (1 / 2) := Real.log_le_log hq_pos hq_le
      rw [Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub] at hlog
      nlinarith
    have hp_term : q * Real.log 2 ≤ -(p * Real.log p) := by
      set t : ℝ := 2 * q
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht1 : t ≤ 1 := by dsimp only [t]; linarith
      have hp_eq : (1 - t) * 1 + t * (1 / 2 : ℝ) = p := by
        dsimp only [t]; linarith
      have hc := neg_mul_log_concave_comb (a := (1 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) ht0 ht1
      rw [hp_eq, Real.log_one, mul_zero, neg_zero, mul_zero, zero_add,
        Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub] at hc
      dsimp only [t] at hc
      linarith
    have hbin : 2 * q * Real.log 2 ≤ -(q * Real.log q) + -(p * Real.log p) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hbin (by linarith : 0 ≤ (a + b) / 2)
    have hlog_q : Real.log q = Real.log a - Real.log (a + b) :=
      Real.log_div ha_pos.ne' hsum_pos.ne'
    have hlog_p : Real.log p = Real.log b - Real.log (a + b) :=
      Real.log_div hb_pos.ne' hsum_pos.ne'
    have hlog_half : Real.log ((a + b) / 2) = Real.log (a + b) - Real.log 2 :=
      Real.log_div hsum_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)
    rw [hlog_q, hlog_p] at hmul
    rw [hlog_half]
    have h1 : (a + b) / 2 * (2 * q * Real.log 2) = a * Real.log 2 := by
      dsimp only [q]; field_simp [hsum_pos.ne']
    have h2 :
        (a + b) / 2 * (-(q * (Real.log a - Real.log (a + b))) +
          -(p * (Real.log b - Real.log (a + b)))) =
        (-(a * Real.log a) + -(b * Real.log b)) / 2 + (a + b) / 2 * Real.log (a + b) := by
      dsimp only [p, q]; field_simp [hsum_pos.ne']; ring
    rw [h1, h2] at hmul
    linarith
private lemma cubeDensity_nonneg' {n : ℕ} (P : (Fin n → Bool) → Prop) : 0 ≤ cubeDensity P := by
  unfold cubeDensity
  positivity
private def consBool {n : ℕ} (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons (α := fun _ ↦ Bool) b y
@[simp]
private lemma consBool_zero {n : ℕ} (b : Bool) (y : Fin n → Bool) :
    consBool b y 0 = b := rfl
@[simp]
private lemma consBool_succ {n : ℕ} (b : Bool) (y : Fin n → Bool) (j : Fin n) :
    consBool b y j.succ = y j := rfl
@[simp]
private def headTailEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := consBool p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by
    rcases p with ⟨b, y⟩
    ext
    · rfl
    · simp [Fin.tail, consBool]
  right_inv x := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      simp [Fin.tail, consBool]
private lemma card_filter_headTail {n : ℕ} (P : (Fin (n + 1) → Bool) → Prop) :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun y : Fin n → Bool ↦ P (consBool false y))).card +
        (Finset.univ.filter (fun y : Fin n → Bool ↦ P (consBool true y))).card := by
  have hbi :
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦ P (consBool p.1 p.2))).card := by
    refine Finset.card_bij (fun x _ ↦ (headTailEquiv n).symm x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      have h := (headTailEquiv n).apply_symm_apply x
      simpa [headTailEquiv] using h.symm ▸ hx
    · intro x₁ _ x₂ _ h
      exact (headTailEquiv n).symm.injective h
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨headTailEquiv n p, ?_, (headTailEquiv n).symm_apply_apply p⟩
      simp [headTailEquiv, hp]
  rw [hbi]
  have hpart :
      (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦ P (consBool p.1 p.2))).card =
        (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦
          P (consBool p.1 p.2) ∧ p.1 = false)).card +
        (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦
          P (consBool p.1 p.2) ∧ p.1 = true)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨b, y⟩
      cases b <;> simp
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_filter] at hp1 hp2
      rw [hp1.2.2] at hp2
      exact Bool.false_ne_true hp2.2.2
  rw [hpart]
  congr 1
  · refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hP, hb⟩
      simpa [hb] using hP
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      exact ⟨(false, y), by simp [hy], rfl⟩
  · refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hP, hb⟩
      simpa [hb] using hP
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      exact ⟨(true, y), by simp [hy], rfl⟩
private lemma cubeDensity_headTail {n : ℕ} (P : (Fin (n + 1) → Bool) → Prop) :
    cubeDensity P =
      (cubeDensity (fun y : Fin n → Bool ↦ P (consBool false y)) +
        cubeDensity (fun y : Fin n → Bool ↦ P (consBool true y))) / 2 := by
  unfold cubeDensity
  rw [card_filter_headTail]
  push_cast
  rw [pow_succ]
  ring
private lemma consBool_mono_tail {n : ℕ} (b : Bool) {y₁ y₂ : Fin n → Bool} (h : y₁ ≤ y₂) :
    consBool b y₁ ≤ consBool b y₂ := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simpa using h j
private lemma consBool_false_le_true {n : ℕ} (y : Fin n → Bool) :
    consBool false y ≤ consBool true y := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp
private lemma coalitionProb_zero_eq_head_true {n : ℕ} {P : (Fin (n + 1) → Bool) → Prop}
    (hmono : Monotone P) :
    coalitionProb P {0} = cubeDensity (fun y : Fin n → Bool ↦ P (consBool true y)) := by
  unfold coalitionProb
  rw [cubeDensity_headTail]
  have hslice : ∀ b : Bool,
      (fun y : Fin n → Bool ↦
        ∃ z, P z ∧ ∀ k ∉ ({0} : Finset (Fin (n + 1))), consBool b y k = z k) =
      (fun y : Fin n → Bool ↦ P (consBool true y)) := by
    intro b
    funext y
    apply propext
    constructor
    · rintro ⟨z, hPz, hzy⟩
      apply hmono _ hPz
      intro i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        have hj : j.succ ∉ ({0} : Finset (Fin (n + 1))) := by simp
        simp [(hzy j.succ hj).symm]
    · intro hP
      refine ⟨consBool true y, hP, fun k ↦ ?_⟩
      refine Fin.cases ?_ ?_ k
      · intro hk; exfalso; exact hk (by simp)
      · intro j _; simp
  rw [hslice false, hslice true]
  ring
private lemma coalitionProb_succ_eq_avg {n : ℕ} (P : (Fin (n + 1) → Bool) → Prop) (j : Fin n) :
    coalitionProb P {j.succ} =
      (coalitionProb (fun y : Fin n → Bool ↦ P (consBool false y)) {j} +
        coalitionProb (fun y : Fin n → Bool ↦ P (consBool true y)) {j}) / 2 := by
  unfold coalitionProb
  rw [cubeDensity_headTail]
  have hslice : ∀ b : Bool,
      (fun y : Fin n → Bool ↦
        ∃ z, P z ∧ ∀ k ∉ ({j.succ} : Finset (Fin (n + 1))), consBool b y k = z k) =
      (fun y : Fin n → Bool ↦
        ∃ w, P (consBool b w) ∧ ∀ k ∉ ({j} : Finset (Fin n)), y k = w k) := by
    intro b
    funext y
    apply propext
    constructor
    · rintro ⟨z, hPz, hzy⟩
      have hz0 : z 0 = b := by
        have h0 : (0 : Fin (n + 1)) ∉ ({j.succ} : Finset (Fin (n + 1))) := by
          simp [(Fin.succ_ne_zero j).symm]
        simpa using (hzy 0 h0).symm
      refine ⟨Fin.tail z, ?_, ?_⟩
      · have heq : consBool b (Fin.tail z) = z := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [hz0]
          · intro k; simp [Fin.tail]
        simpa [heq] using hPz
      · intro k hk
        have hk' : k.succ ∉ ({j.succ} : Finset (Fin (n + 1))) := by
          simpa using hk
        simpa [Fin.tail] using hzy k.succ hk'
    · rintro ⟨w, hPw, hwy⟩
      refine ⟨consBool b w, hPw, fun k ↦ ?_⟩
      refine Fin.cases ?_ ?_ k
      · intro _; simp
      · intro i hi
        have hi' : i ∉ ({j} : Finset (Fin n)) := by
          simpa using hi
        simpa using hwy i hi'
  rw [hslice false, hslice true]
theorem harper_singleton_gain_sum : ∀ {n : ℕ} {P : (Fin n → Bool) → Prop},
    Monotone P →
      -(cubeDensity P * Real.log (cubeDensity P)) ≤
        Real.log 2 * ∑ i : Fin n, (coalitionProb P {i} - cubeDensity P)
  | 0, P, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      have hcard : (Finset.univ.filter P).card = 0 ∨ (Finset.univ.filter P).card = 1 := by
        have hle : (Finset.univ.filter P).card ≤ 1 := by
          have := Finset.card_filter_le (Finset.univ : Finset (Fin 0 → Bool)) P
          simpa using this
        omega
      rcases hcard with hc | hc
      · rw [cubeDensity, hc]; simp
      · rw [cubeDensity, hc]; simp
  | n + 1, P, hmono => by
      let P0 : (Fin n → Bool) → Prop := fun y ↦ P (consBool false y)
      let P1 : (Fin n → Bool) → Prop := fun y ↦ P (consBool true y)
      have hmono0 : Monotone P0 := fun _ _ hxy hP ↦ hmono (consBool_mono_tail false hxy) hP
      have hmono1 : Monotone P1 := fun _ _ hxy hP ↦ hmono (consBool_mono_tail true hxy) hP
      have ha_nn : 0 ≤ cubeDensity P0 := cubeDensity_nonneg' P0
      have hab : cubeDensity P0 ≤ cubeDensity P1 :=
        cubeDensity_mono (fun y hy ↦ hmono (consBool_false_le_true y) hy)
      have hdens : cubeDensity P = (cubeDensity P0 + cubeDensity P1) / 2 :=
        cubeDensity_headTail P
      have hsum_split :
          ∑ i : Fin (n + 1), (coalitionProb P {i} - cubeDensity P) =
            (cubeDensity P1 - cubeDensity P0) / 2 +
              (∑ j : Fin n, (coalitionProb P0 {j} - cubeDensity P0)) / 2 +
              (∑ j : Fin n, (coalitionProb P1 {j} - cubeDensity P1)) / 2 := by
        rw [Fin.sum_univ_succ, coalitionProb_zero_eq_head_true hmono]
        have htail :
            ∑ j : Fin n, (coalitionProb P {j.succ} - cubeDensity P) =
              (∑ j : Fin n, (coalitionProb P0 {j} - cubeDensity P0)) / 2 +
                (∑ j : Fin n, (coalitionProb P1 {j} - cubeDensity P1)) / 2 := by
          rw [← add_div, ← Finset.sum_add_distrib]
          simp_rw [div_eq_mul_inv]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [coalitionProb_succ_eq_avg P j, hdens]
          ring
        rw [htail, hdens]
        ring
      have ih0 := harper_singleton_gain_sum hmono0
      have ih1 := harper_singleton_gain_sum hmono1
      have h1d := harper_one_step ha_nn hab
      rw [hsum_split, hdens]
      linarith
private lemma coalitionProb_singleton_eq {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (i : Fin n) :
    coalitionProb P {i} = cubeDensity (fun x ↦ P (Function.update x i true)) := by
  unfold coalitionProb
  congr 1
  funext x
  apply propext
  constructor
  · rintro ⟨y, hPy, hxy⟩
    apply hmono _ hPy
    intro k
    by_cases hk : k = i
    · subst hk; simp
    · have hk' : k ∉ ({i} : Finset (Fin n)) := by simp [hk]
      simp [Function.update, hk, hxy k hk']
  · intro hx
    refine ⟨Function.update x i true, hx, fun k hk ↦ ?_⟩
    have hk' : k ≠ i := by simpa using hk
    simp [Function.update, hk']
private lemma card_slice_double {n : ℕ} (P : (Fin n → Bool) → Prop) (i : Fin n) (t : Bool) :
    (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t))).card =
      2 * (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t) ∧ x i = t)).card := by
  have hpart :
      (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t))).card =
        (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t) ∧ x i = t)).card +
        (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t) ∧ x i = !t)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, mem_union]
      cases t <;> cases hxi : x i <;> simp
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_filter] at hx1 hx2
      rw [hx1.2.2] at hx2
      cases t <;> simp at hx2
  have hflip :
      (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t) ∧ x i = !t)).card =
        (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i t) ∧ x i = t)).card := by
    refine Finset.card_bij (fun x _ ↦ Function.update x i (!x i)) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      have hupd : Function.update (Function.update x i (!x i)) i t = Function.update x i t := by
        funext k; by_cases hk : k = i <;> simp [Function.update, hk]
      rw [hupd, Function.update_self, hx.2, Bool.not_not]
      exact ⟨hx.1, rfl⟩
    · intro x₁ _ x₂ _ h
      funext k
      by_cases hk : k = i
      · subst hk; have hi := congr_fun h k; simp at hi; exact hi
      · have hk' := congr_fun h k; simpa [Function.update, hk] using hk'
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨Function.update y i (!y i), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        have hupd : Function.update (Function.update y i (!y i)) i t = Function.update y i t := by
          funext k; by_cases hk : k = i <;> simp [Function.update, hk]
        rw [hupd, Function.update_self, hy.2]
        exact ⟨hy.1, rfl⟩
      · funext k; by_cases hk : k = i <;> simp [Function.update, hk]
  omega
private lemma card_split_coord {n : ℕ} (P : (Fin n → Bool) → Prop) (i : Fin n) :
    2 * (Finset.univ.filter P).card =
      (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i false))).card +
      (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i true))).card := by
  have hpartP :
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i false) ∧ x i = false)).card +
        (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i true) ∧ x i = true)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, mem_union]
      cases hxi : x i
      · have heq : Function.update x i false = x := by
          funext k; by_cases hk : k = i <;> simp [Function.update, hk, hxi]
        simp [heq]
      · have heq : Function.update x i true = x := by
          funext k; by_cases hk : k = i <;> simp [Function.update, hk, hxi]
        simp [heq]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_filter] at hx1 hx2
      rw [hx1.2.2] at hx2
      exact Bool.false_ne_true hx2.2.2
  have hd0 := card_slice_double P i false
  have hd1 := card_slice_double P i true
  omega
def dualPred {n : ℕ} (P : (Fin n → Bool) → Prop) : (Fin n → Bool) → Prop :=
  fun x ↦ ¬ P (fun k ↦ !x k)
private lemma dualPred_mono {n : ℕ} {P : (Fin n → Bool) → Prop} (hmono : Monotone P) :
    Monotone (dualPred P) := by
  intro x y hxy hx hPy
  apply hx
  apply hmono _ hPy
  intro k
  have hk := hxy k
  cases hx' : x k <;> cases hy' : y k <;> simp_all
private lemma not_vec_invol {n : ℕ} (x : Fin n → Bool) :
    (fun k ↦ !(fun j ↦ !x j) k) = x := by
  funext k; simp
private lemma cubeDensity_dualPred {n : ℕ} (P : (Fin n → Bool) → Prop) :
    cubeDensity (dualPred P) = 1 - cubeDensity P := by
  unfold cubeDensity
  have hcard :
      (Finset.univ.filter (dualPred P)).card + (Finset.univ.filter P).card = 2 ^ n := by
    have hbij :
        (Finset.univ.filter (dualPred P)).card =
          (Finset.univ.filter (fun x : Fin n → Bool ↦ ¬ P x)).card := by
      refine Finset.card_bij (fun x _ ↦ (fun k ↦ !x k)) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and, dualPred] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h
        funext k
        have hk := congr_fun h k
        cases h1 : x₁ k <;> cases h2 : x₂ k <;> simp_all
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        refine ⟨fun k ↦ !y k, ?_, not_vec_invol y⟩
        simp only [mem_filter, mem_univ, true_and, dualPred, not_vec_invol]
        exact hy
    rw [hbij]
    have hpart :
        (Finset.univ.filter (fun x : Fin n → Bool ↦ ¬ P x)).card + (Finset.univ.filter P).card =
          (Finset.univ : Finset (Fin n → Bool)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp [em']
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_filter] at hx1 hx2
        exact hx1.2 hx2.2
    have huniv : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
      simp [Fintype.card_pi]
    omega
  have hcast : ((Finset.univ.filter (dualPred P)).card : ℝ) +
      ((Finset.univ.filter P).card : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast hcard
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [hpow]
  linarith
private lemma singleton_gain_eq_half_pivotal {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (i : Fin n) :
    coalitionProb P {i} - cubeDensity P =
      cubeDensity (fun x ↦ P (Function.update x i true) ∧ ¬ P (Function.update x i false)) / 2 := by
  rw [coalitionProb_singleton_eq hmono i]
  unfold cubeDensity
  let Qpiv : (Fin n → Bool) → Prop :=
    fun x ↦ P (Function.update x i true) ∧ ¬ P (Function.update x i false)
  have hdiff :
      (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i true))).card =
        (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i false))).card +
        (Finset.univ.filter Qpiv).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, mem_union, Qpiv]
      constructor
      · intro ht
        by_cases hf : P (Function.update x i false)
        · exact Or.inl hf
        · exact Or.inr ⟨ht, hf⟩
      · rintro (hf | ⟨ht, _⟩)
        · apply hmono _ hf
          intro k; by_cases hk : k = i <;> simp [Function.update, hk]
        · exact ht
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_filter, Qpiv] at hx1 hx2
      exact hx2.2.2 hx1.2
  have hsplit := card_split_coord P i
  have hnat :
      2 * (Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i true))).card =
        2 * (Finset.univ.filter P).card + (Finset.univ.filter Qpiv).card := by
    omega
  have hcast :
      (2 : ℝ) * ((Finset.univ.filter (fun x : Fin n → Bool ↦ P (Function.update x i true))).card : ℝ) =
        (2 : ℝ) * ((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter Qpiv).card : ℝ) := by
    exact_mod_cast hnat
  have hQpiv :
      (@Finset.filter (Fin n → Bool)
        (fun x ↦ P (Function.update x i true) ∧ ¬ P (Function.update x i false))
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card =
      (Finset.univ.filter Qpiv).card := by
    congr 1; ext x; simp [Qpiv]
  rw [hQpiv]
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [hpow]
  linarith
private lemma singleton_gain_dualPred {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (i : Fin n) :
    coalitionProb (dualPred P) {i} - cubeDensity (dualPred P) =
      coalitionProb P {i} - cubeDensity P := by
  rw [singleton_gain_eq_half_pivotal (dualPred_mono hmono) i, singleton_gain_eq_half_pivotal hmono i]
  congr 1
  unfold cubeDensity
  congr 1
  norm_cast
  refine Finset.card_bij (fun x _ ↦ (fun k ↦ !x k)) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with ⟨ht, hf⟩
    dsimp only [dualPred] at ht hf
    have h1 : (fun k ↦ !(Function.update x i true) k) = Function.update (fun k ↦ !x k) i false := by
      funext k; by_cases hk : k = i <;> simp [Function.update, hk]
    have h2 : (fun k ↦ !(Function.update x i false) k) = Function.update (fun k ↦ !x k) i true := by
      funext k; by_cases hk : k = i <;> simp [Function.update, hk]
    rw [h1] at ht
    rw [h2] at hf
    exact ⟨not_not.mp hf, ht⟩
  · intro x₁ _ x₂ _ h
    funext k
    have hk := congr_fun h k
    cases h1 : x₁ k <;> cases h2 : x₂ k <;> simp_all
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    refine ⟨fun k ↦ !y k, ?_, not_vec_invol y⟩
    simp only [mem_filter, mem_univ, true_and]
    dsimp only [dualPred]
    have h1 : (fun k ↦ !(Function.update (fun j ↦ !y j) i true) k) = Function.update y i false := by
      funext k; by_cases hk : k = i <;> simp [Function.update, hk]
    have h2 : (fun k ↦ !(Function.update (fun j ↦ !y j) i false) k) = Function.update y i true := by
      funext k; by_cases hk : k = i <;> simp [Function.update, hk]
    rw [h1, h2]
    exact ⟨hy.2, not_not.mpr hy.1⟩
theorem harper_complement_singleton_gain_sum {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) :
    -((1 - cubeDensity P) * Real.log (1 - cubeDensity P)) ≤
      Real.log 2 * ∑ i : Fin n, (coalitionProb P {i} - cubeDensity P) := by
  have h := harper_singleton_gain_sum (dualPred_mono hmono)
  have hsum :
      ∑ i : Fin n, (coalitionProb (dualPred P) {i} - cubeDensity (dualPred P)) =
        ∑ i : Fin n, (coalitionProb P {i} - cubeDensity P) :=
    Finset.sum_congr rfl fun i _ ↦ singleton_gain_dualPred hmono i
  rw [hsum, cubeDensity_dualPred] at h
  exact h
end
end P358
end

-- P358Proof.RateCurve
section
noncomputable section
namespace P358.Rate
open Real Set Finset
end P358.Rate
end
end

-- P358Proof.RateRusso
section
noncomputable section
namespace P358.Rate
open Real Set Finset
open P358.Reduction
variable {n : ℕ} {P : V n → Prop} {s : ℝ}
def massAt (P : V n → Prop) (p : ℝ) : ℝ := av (flat n (1-p)) (fun x ↦ ind (P x))
def forced (P : V n → Prop) (i : Fin n) : V n → Prop := fun x ↦ P (forceOn {i} x)
def width (s : ℝ) := -log (1 - exp (-s)) / log 2
def Mixture (P : V n → Prop) : Prop :=
  ∀ i : Fin n,
    (∀ p ∈ Ioo (0:ℝ) 1, massAt (forced P i) p = massAt P p) ∨
    ∃ (S : Finset ℕ) (c b : ℕ → ℝ), (∀ j ∈ S, 0 ≤ c j) ∧ (∑ j ∈ S, c j = 1) ∧
      ∀ p ∈ Ioo (0:ℝ) 1, 0 < massAt (forced P i) p - massAt P p ∧
        massAt (forced P i) p / (massAt (forced P i) p - massAt P p) =
          ∑ j ∈ S, c j * (1/p)^(b j)
end P358.Rate
end
end

-- P358Proof.RateSharp
section
noncomputable section
namespace P358.Rate
open Real Set Finset
def discount (s : ℝ) : ℝ := s / (exp s - 1)
open P358.Reduction
variable {n : ℕ} {P : V n → Prop} {s : ℝ}
def gainSum (P : V n → Prop) : ℝ :=
  ∑ i, (prob (Winner P {i}) - prob P) / prob P
lemma harper_pair (hm : Monotone P) (hp : 0 < prob P) :
    log (1/prob P) ≤ log 2 * gainSum P ∧
    (exp (log (1/prob P)) - 1) * -log (1 - exp (-log (1/prob P))) ≤ log 2 * gainSum P := by
  have ha := harper_singleton_gain_sum hm
  have hb := harper_complement_singleton_gain_sum hm
  simp_rw [density_agrees,coalition_agrees] at ha hb
  have he : exp (-log (1/prob P)) = prob P := by rw [one_div,log_inv,neg_neg,exp_log hp]
  rw [he,exp_log (one_div_pos.mpr hp),one_div,log_inv,gainSum,← Finset.sum_div,← mul_div_assoc]
  constructor
  · rw [le_div_iff₀ hp]
    linarith only [ha]
  · rw [le_div_iff₀ hp]
    have hu := inv_mul_cancel₀ hp.ne'
    linarith only [hb,congrArg (fun x ↦ x * log (1 - prob P)) hu]
end P358.Rate
end

-- P358Proof.RateReserve
section
noncomputable section
namespace P358.Rate
open Real Finset Filter
open P358.Reduction
variable {n : ℕ} {P : V n → Prop} {A s b : ℝ} {S : Finset (Fin n)}
lemma exp_slope (s : ℝ) : exp s - 1 ≤ s * exp s := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-s)) (exp_pos s).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  linarith
lemma remaining_gains (hp : 0 < prob (Winner P S))
    (hc : Controlled (Winner P S) s) :
    gainSum (Winner P S) ≤ (s * ((n:ℝ) - S.card)) * exp s := by
  let R := Winner P S
  let f (i : Fin n) := (prob (Winner R {i}) - prob R) / prob R
  have hz (i : Fin n) (hi : i ∈ S) : f i = 0 := by
    simp [f,R,winner_join,insert_eq_of_mem hi]
  have he : (∑ i, f i) = ∑ i ∈ Sᶜ, f i := by
    have hh := sum_add_sum_compl S f
    rw [sum_eq_zero hz,zero_add] at hh
    exact hh.symm
  have hf (i : Fin n) : f i ≤ s*exp s := by
    refine le_trans ?_ (exp_slope s)
    unfold f R
    rw [div_le_iff₀ hp]
    have hi := hc {i}
    rw [card_singleton,Nat.cast_one,mul_one] at hi
    linarith only [hi]
  change ∑ i, f i ≤ _
  rw [he]
  refine (sum_le_sum (fun i _ ↦ hf i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub (card_le_univ S |>.trans
    (le_of_eq (Fintype.card_fin n)))]
  exact le_of_eq (by ring)
def SingletonLower : Prop :=
  ∀ {n : ℕ} {P : V n → Prop} {s : ℝ},
    Monotone P → 0 < prob P → prob P < 1 → 0 < s →
    (∀ i, prob (Winner P {i}) ≤ prob P * exp s) →
    (1 - prob P) *
      (2 + log (1 / prob P) + log ((1 - prob P) / ((exp s - 1) * gainSum P))) ≤
      gainSum P
variable {a β u ε : ℝ}
open OMA.S_bourgain_p358
end P358.Rate
end

-- P358Proof.RateAnalyticLogSobolev
section
noncomputable section
namespace P358.Rate
open Real Finset
open P358.Reduction
def xlogx (t : ℝ) : ℝ := t * log t
@[simp] lemma xlogx_zero : xlogx 0 = 0 := by simp [xlogx]
lemma xlogx_mul {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    xlogx (c * u) = c * xlogx u + c * u * log c := by
  rcases hu.eq_or_lt with rfl | hu'
  · simp [xlogx]
  · unfold xlogx
    rw [log_mul hc.ne' hu'.ne']
    ring
def ent {n : ℕ} (f : V n → ℝ) : ℝ :=
  fair (fun x ↦ xlogx (f x)) - xlogx (fair f)
def variance {n : ℕ} (f : V n → ℝ) : ℝ :=
  fair (fun x ↦ f x ^ 2) - fair f ^ 2
def derivAt {n : ℕ} (i : Fin n) (f : V n → ℝ) (x : V n) : ℝ :=
  f (writeBit i true x) - f (writeBit i false x)
def dirichlet {n : ℕ} (f : V n → ℝ) : ℝ :=
  ∑ i : Fin n, fair (fun x ↦ derivAt i f x ^ 2)
def absDerivMean {n : ℕ} (i : Fin n) (f : V n → ℝ) : ℝ :=
  fair (fun x ↦ |derivAt i f x|)
lemma fair_nn {n : ℕ} {f : V n → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ fair f :=
  av_nn (half n) h
lemma fair_mono {n : ℕ} {f g : V n → ℝ} (h : ∀ x, f x ≤ g x) : fair f ≤ fair g :=
  av_mono (half n) h
lemma fair_add {n : ℕ} (f g : V n → ℝ) :
    fair (fun x ↦ f x + g x) = fair f + fair g :=
  av_add _ f g
lemma fair_mul {n : ℕ} (c : ℝ) (f : V n → ℝ) :
    fair (fun x ↦ c * f x) = c * fair f :=
  av_mul _ c f
lemma fair_sub {n : ℕ} (f g : V n → ℝ) :
    fair (fun x ↦ f x - g x) = fair f - fair g := by
  have he : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℝ) * g x := by
    funext x; ring
  rw [he, fair_add, fair_mul]
  ring
@[simp] lemma fair_const {n : ℕ} (c : ℝ) : fair (fun _ : V n ↦ c) = c :=
  av_const _ c
lemma fair_zero_dim (f : V 0 → ℝ) : fair f = f Fin.elim0 :=
  av_zero _ f
lemma fair_weight_pos {n : ℕ} (x : V n) : 0 < weight (flat n (1 / 2)) x := by
  apply prod_pos
  intro i _
  unfold flat
  split <;> norm_num
lemma fair_pos_of_nonneg_exists {n : ℕ} {f : V n → ℝ} (hnn : ∀ x, 0 ≤ f x)
    {x₀ : V n} (hx₀ : 0 < f x₀) : 0 < fair f := by
  unfold fair av
  refine sum_pos' (fun x _ ↦ mul_nonneg (wt_nn (half n) x) (hnn x)) ?_
  exact ⟨x₀, mem_univ x₀, mul_pos (fair_weight_pos x₀) hx₀⟩
lemma fair_eq_zero_iff_nonneg {n : ℕ} {f : V n → ℝ} (hnn : ∀ x, 0 ≤ f x) :
    fair f = 0 ↔ ∀ x, f x = 0 := by
  constructor
  · intro h0 x
    by_contra hne
    have hpos : 0 < f x := lt_of_le_of_ne (hnn x) (Ne.symm hne)
    exact (fair_pos_of_nonneg_exists hnn hpos).ne' h0
  · intro h
    simp [fair, av, h]
lemma abs_fair_le {n : ℕ} (f : V n → ℝ) :
    |fair f| ≤ fair (fun x ↦ |f x|) := by
  rw [abs_le]
  constructor
  · have h : fair (fun x ↦ -|f x|) ≤ fair f :=
      fair_mono fun x ↦ neg_abs_le (f x)
    have hneg : fair (fun x ↦ -|f x|) = -fair (fun x ↦ |f x|) := by
      simpa using fair_mul (-1) (fun x ↦ |f x|)
    linarith
  · exact fair_mono fun x ↦ le_abs_self (f x)
lemma fair_cauchy_schwarz {n : ℕ} (f g : V n → ℝ) :
    fair (fun x ↦ f x * g x) ^ 2 ≤
      fair (fun x ↦ f x ^ 2) * fair (fun x ↦ g x ^ 2) := by
  let a := fair (fun x ↦ f x ^ 2)
  let c := fair (fun x ↦ g x ^ 2)
  let d := fair (fun x ↦ f x * g x)
  have hq (t : ℝ) : 0 ≤ a * (t * t) + 2 * d * t + c := by
    have h := fair_nn (n := n) (f := fun x ↦
        (t * t) * f x ^ 2 + (2 * t) * (f x * g x) + g x ^ 2) fun x ↦ by
      nlinarith only [sq_nonneg (t * f x + g x)]
    rw [fair_add, fair_add, fair_mul, fair_mul] at h
    dsimp only [a, c, d]
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  change d ^ 2 ≤ a * c
  linarith
lemma sqrt_fair_sq_sub_le {n : ℕ} (f g : V n → ℝ) :
    (√(fair (fun x ↦ f x ^ 2)) - √(fair (fun x ↦ g x ^ 2))) ^ 2 ≤
      fair (fun x ↦ (g x - f x) ^ 2) := by
  have hf : 0 ≤ fair (fun x ↦ f x ^ 2) := fair_nn fun _ ↦ sq_nonneg _
  have hg : 0 ≤ fair (fun x ↦ g x ^ 2) := fair_nn fun _ ↦ sq_nonneg _
  have hcs : fair (fun x ↦ f x * g x) ≤
      √(fair (fun x ↦ f x ^ 2)) * √(fair (fun x ↦ g x ^ 2)) := by
    rw [← sqrt_mul hf]
    exact le_sqrt_of_sq_le (fair_cauchy_schwarz f g)
  have hexp : fair (fun x ↦ (g x - f x) ^ 2) =
      fair (fun x ↦ g x ^ 2) - 2 * fair (fun x ↦ f x * g x) +
        fair (fun x ↦ f x ^ 2) := by
    have he : (fun x ↦ (g x - f x) ^ 2) =
        fun x ↦ (g x ^ 2 + (-2) * (f x * g x)) + f x ^ 2 := by
      funext x; ring
    rw [he, fair_add, fair_add, fair_mul]
    ring
  rw [hexp, sub_sq, sq_sqrt hf, sq_sqrt hg]
  linarith
lemma variance_succ {n : ℕ} (f : V (n + 1) → ℝ) :
    variance f =
      (fair (fun x ↦ f (Fin.cons true x)) - fair (fun x ↦ f (Fin.cons false x))) ^ 2 / 4 +
      (variance (fun x ↦ f (Fin.cons false x)) +
        variance (fun x ↦ f (Fin.cons true x))) / 2 := by
  unfold variance
  rw [fair_succ (fun x ↦ f x ^ 2), fair_succ f]
  ring
private lemma two_point_log_sobolev_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ 2 * log (1 + t) + (1 - t) ^ 2 * log (1 - t) -
      (1 + t ^ 2) * log (1 + t ^ 2) ≤ 2 * t ^ 2 := by
  rcases ht1.eq_or_lt with rfl | htlt
  · have hlog2 : log 2 ≤ 1 := by
      have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    norm_num
    linarith
  · let g : ℝ → ℝ := fun x ↦
      2 * x ^ 2 - (1 + x) ^ 2 * log (1 + x) - (1 - x) ^ 2 * log (1 - x) +
        (1 + x ^ 2) * log (1 + x ^ 2)
    let g' : ℝ → ℝ := fun x ↦
      4 * x - 2 * (1 + x) * log (1 + x) + 2 * (1 - x) * log (1 - x) +
        2 * x * log (1 + x ^ 2)
    let g'' : ℝ → ℝ := fun x ↦
      2 * log ((1 + x ^ 2) / (1 - x ^ 2)) + 4 * x ^ 2 / (1 + x ^ 2)
    have hdg (x : ℝ) (hx : x ∈ Set.Icc 0 t) : HasDerivAt g (g' x) x := by
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x < 1 := hx.2.trans_lt htlt
      have hp : 0 < 1 + x := by linarith
      have hm : 0 < 1 - x := by linarith
      have hq : 0 < 1 + x ^ 2 := by positivity
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * x) x := by
        have h := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
        simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h
        rw [show (4 : ℝ) * x = 2 * (2 * x) by ring]
        exact h
      have h2a : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ 2) (2 * (1 + x)) x := by
        have h := ((hasDerivAt_id' x).const_add 1).pow 2
        change HasDerivAt (fun y : ℝ ↦ (1 + y) ^ 2) _ x at h
        convert h using 1
        ring
      have h2b : HasDerivAt (fun y : ℝ ↦ log (1 + y)) (1 / (1 + x)) x := by
        simpa using ((hasDerivAt_id' x).const_add 1).log hp.ne'
      have h2 := h2a.mul h2b
      have h3a : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (-2 * (1 - x)) x := by
        have h := ((hasDerivAt_id' x).const_sub 1).pow 2
        change HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) _ x at h
        convert h using 1
        ring
      have h3b : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1 / (1 - x)) x := by
        simpa using ((hasDerivAt_id' x).const_sub 1).log hm.ne'
      have h3 := h3a.mul h3b
      have h4a : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add 1
      have h4b : HasDerivAt (fun y : ℝ ↦ log (1 + y ^ 2)) (2 * x / (1 + x ^ 2)) x :=
        h4a.log hq.ne'
      have h4 := h4a.mul h4b
      have hcomb : HasDerivAt g _ x := ((h1.sub h2).sub h3).add h4
      convert hcomb using 1
      dsimp only [g']
      field_simp [hp.ne', hm.ne', hq.ne']
      ring
    have hdg' (x : ℝ) (hx : x ∈ Set.Icc 0 t) : HasDerivAt g' (g'' x) x := by
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x < 1 := hx.2.trans_lt htlt
      have hp : 0 < 1 + x := by linarith
      have hm : 0 < 1 - x := by linarith
      have hq : 0 < 1 + x ^ 2 := by positivity
      have h1 : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 x := by
        simpa using (hasDerivAt_id' x).const_mul (4 : ℝ)
      have h2a : HasDerivAt (fun y : ℝ ↦ 2 * (1 + y)) 2 x := by
        simpa using ((hasDerivAt_id' x).const_add 1).const_mul (2 : ℝ)
      have h2b : HasDerivAt (fun y : ℝ ↦ log (1 + y)) (1 / (1 + x)) x := by
        simpa using ((hasDerivAt_id' x).const_add 1).log hp.ne'
      have h2 := h2a.mul h2b
      have h3a : HasDerivAt (fun y : ℝ ↦ 2 * (1 - y)) (-2) x := by
        have h := ((hasDerivAt_id' x).const_sub 1).const_mul (2 : ℝ)
        simpa using h
      have h3b : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1 / (1 - x)) x := by
        simpa using ((hasDerivAt_id' x).const_sub 1).log hm.ne'
      have h3 := h3a.mul h3b
      have h4a : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
      have h4b : HasDerivAt (fun y : ℝ ↦ log (1 + y ^ 2)) (2 * x / (1 + x ^ 2)) x := by
        have h := (hasDerivAt_pow 2 x).const_add 1
        simpa using h.log hq.ne'
      have h4 := h4a.mul h4b
      have hcomb : HasDerivAt g' _ x := ((h1.sub h2).add h3).add h4
      convert hcomb using 1
      dsimp only [g'']
      have h1mx2 : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
      have h1mx2_pos : 0 < 1 - x ^ 2 := by rw [h1mx2]; positivity
      rw [log_div hq.ne' h1mx2_pos.ne', h1mx2, log_mul hp.ne' hm.ne']
      field_simp [hp.ne', hm.ne', hq.ne']
      ring
    have hg'_mono : MonotoneOn g' (Set.Icc 0 t) := by
      have hi := interior_subset (s := Set.Icc (0 : ℝ) t)
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx ↦ (hdg' x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hdg' x (hi hx)).differentiableAt.differentiableWithinAt)
      intro x hx
      rw [(hdg' x (hi hx)).deriv]
      dsimp only [g'']
      have hx1 : x < 1 := (hi hx).2.trans_lt htlt
      have hx0 : 0 ≤ x := (hi hx).1
      have hden : 0 < 1 - x ^ 2 := by nlinarith
      have hge1 : 1 ≤ (1 + x ^ 2) / (1 - x ^ 2) := by
        rw [one_le_div hden]
        nlinarith
      have hlog : 0 ≤ log ((1 + x ^ 2) / (1 - x ^ 2)) := log_nonneg hge1
      have hfrac : 0 ≤ 4 * x ^ 2 / (1 + x ^ 2) := by positivity
      linarith
    have hg'_nn : ∀ x ∈ Set.Icc 0 t, 0 ≤ g' x := by
      intro x hx
      have h0 : g' 0 = 0 := by simp [g']
      rw [← h0]
      exact hg'_mono (Set.left_mem_Icc.mpr ht0) hx hx.1
    have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
      have hi := interior_subset (s := Set.Icc (0 : ℝ) t)
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx ↦ (hdg x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hdg x (hi hx)).differentiableAt.differentiableWithinAt)
      intro x hx
      rw [(hdg x (hi hx)).deriv]
      exact hg'_nn x (hi hx)
    have hgt : 0 ≤ g t := by
      have h0 : g 0 = 0 := by simp [g]
      rw [← h0]
      exact hg_mono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    dsimp only [g] at hgt
    linarith
theorem two_point_log_sobolev {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (xlogx (a ^ 2) + xlogx (b ^ 2)) / 2 - xlogx ((a ^ 2 + b ^ 2) / 2) ≤
      (a - b) ^ 2 / 2 := by
  suffices hmain : ∀ {u v : ℝ}, 0 ≤ v → v ≤ u →
      (xlogx (u ^ 2) + xlogx (v ^ 2)) / 2 - xlogx ((u ^ 2 + v ^ 2) / 2) ≤
        (u - v) ^ 2 / 2 by
    rcases le_total b a with hba | hab
    · exact hmain hb hba
    · have h := hmain ha hab
      have heq1 : (xlogx (a ^ 2) + xlogx (b ^ 2)) / 2 - xlogx ((a ^ 2 + b ^ 2) / 2) =
          (xlogx (b ^ 2) + xlogx (a ^ 2)) / 2 - xlogx ((b ^ 2 + a ^ 2) / 2) := by
        rw [add_comm (xlogx (a ^ 2)), add_comm (a ^ 2)]
      have heq2 : (a - b) ^ 2 / 2 = (b - a) ^ 2 / 2 := by ring
      linarith
  intro u v hv hvu
  have hu : 0 ≤ u := hv.trans hvu
  rcases (add_nonneg hu hv).eq_or_lt with hzero | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, xlogx]
  · let s := (u + v) / 2
    let t := (u - v) / (u + v)
    have hs : 0 < s := by dsimp only [s]; linarith
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hvu) hpos.le
    have ht1 : t ≤ 1 := by
      rw [div_le_one hpos]
      linarith
    have hu_eq : u = s * (1 + t) := by
      dsimp only [s, t]; field_simp [hpos.ne']; ring
    have hv_eq : v = s * (1 - t) := by
      dsimp only [s, t]; field_simp [hpos.ne']; ring
    have hdiff : u - v = 2 * s * t := by
      rw [hu_eq, hv_eq]; ring
    have h1 : u ^ 2 = s ^ 2 * (1 + t) ^ 2 := by rw [hu_eq]; ring
    have h2 : v ^ 2 = s ^ 2 * (1 - t) ^ 2 := by rw [hv_eq]; ring
    have h3 : (u ^ 2 + v ^ 2) / 2 = s ^ 2 * (1 + t ^ 2) := by
      rw [h1, h2]; ring
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    have hx1 : xlogx ((1 + t) ^ 2) = 2 * ((1 + t) ^ 2 * log (1 + t)) := by
      unfold xlogx; rw [log_pow]; ring
    have hx2 : xlogx ((1 - t) ^ 2) = 2 * ((1 - t) ^ 2 * log (1 - t)) := by
      unfold xlogx; rw [log_pow]; ring
    rw [h3, h1, h2, xlogx_mul hs2 (sq_nonneg _), xlogx_mul hs2 (sq_nonneg _),
      xlogx_mul hs2 (by positivity : 0 ≤ 1 + t ^ 2), hx1, hx2, hdiff]
    have hunit := two_point_log_sobolev_unit ht0 ht1
    have hmul := mul_le_mul_of_nonneg_left hunit hs2.le
    unfold xlogx at *
    linarith
lemma writeBit_zero_cons {n : ℕ} (b c : Bool) (x : V n) :
    writeBit 0 c (Fin.cons b x : V (n + 1)) = Fin.cons c x := by
  funext j
  cases j using Fin.cases <;> simp [writeBit]
lemma writeBit_succ_cons {n : ℕ} (i : Fin n) (b c : Bool) (x : V n) :
    writeBit i.succ c (Fin.cons b x : V (n + 1)) = Fin.cons b (writeBit i c x) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [writeBit, (Fin.succ_ne_zero i).symm]
  | succ k => simp [writeBit]
lemma derivAt_zero_cons {n : ℕ} (f : V (n + 1) → ℝ) (b : Bool) (x : V n) :
    derivAt 0 f (Fin.cons b x : V (n + 1)) =
      f (Fin.cons true x) - f (Fin.cons false x) := by
  simp [derivAt, writeBit_zero_cons]
lemma derivAt_succ_cons {n : ℕ} (i : Fin n) (f : V (n + 1) → ℝ) (b : Bool) (x : V n) :
    derivAt i.succ f (Fin.cons b x : V (n + 1)) =
      derivAt i (fun y ↦ f (Fin.cons b y)) x := by
  simp [derivAt, writeBit_succ_cons]
lemma dirichlet_succ {n : ℕ} (f : V (n + 1) → ℝ) :
    dirichlet f =
      fair (fun x ↦ (f (Fin.cons true x) - f (Fin.cons false x)) ^ 2) +
      (dirichlet (fun x ↦ f (Fin.cons false x)) +
        dirichlet (fun x ↦ f (Fin.cons true x))) / 2 := by
  unfold dirichlet
  rw [Fin.sum_univ_succ]
  have h0 : fair (fun x : V (n + 1) ↦ derivAt 0 f x ^ 2) =
      fair (fun x : V n ↦ (f (Fin.cons true x) - f (Fin.cons false x)) ^ 2) := by
    rw [fair_succ]
    simp only [derivAt_zero_cons]
    ring
  have hrest : ∑ i : Fin n, fair (fun x : V (n + 1) ↦ derivAt i.succ f x ^ 2) =
      (∑ i : Fin n, fair (fun x : V n ↦ derivAt i (fun y ↦ f (Fin.cons false y)) x ^ 2) +
       ∑ i : Fin n, fair (fun x : V n ↦ derivAt i (fun y ↦ f (Fin.cons true y)) x ^ 2)) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [fair_succ]
    simp only [derivAt_succ_cons]
  rw [h0, hrest]
lemma ent_sq_succ {n : ℕ} (f : V (n + 1) → ℝ) :
    let f0 : V n → ℝ := fun x ↦ f (Fin.cons false x)
    let f1 : V n → ℝ := fun x ↦ f (Fin.cons true x)
    let a := √(fair (fun x ↦ f0 x ^ 2))
    let b := √(fair (fun x ↦ f1 x ^ 2))
    ent (fun x ↦ f x ^ 2) =
      (ent (fun x ↦ f0 x ^ 2) + ent (fun x ↦ f1 x ^ 2)) / 2 +
      ((xlogx (a ^ 2) + xlogx (b ^ 2)) / 2 - xlogx ((a ^ 2 + b ^ 2) / 2)) := by
  intro f0 f1 a b
  have ha2 : a ^ 2 = fair (fun x ↦ f0 x ^ 2) := sq_sqrt (fair_nn fun _ ↦ sq_nonneg _)
  have hb2 : b ^ 2 = fair (fun x ↦ f1 x ^ 2) := sq_sqrt (fair_nn fun _ ↦ sq_nonneg _)
  unfold ent
  rw [fair_succ (fun x ↦ xlogx (f x ^ 2)), fair_succ (fun x ↦ f x ^ 2), ha2, hb2]
  dsimp only [f0, f1]
  ring
theorem cube_log_sobolev : ∀ {n : ℕ} (f : V n → ℝ),
    ent (fun x ↦ f x ^ 2) ≤ dirichlet f / 2
  | 0, f => by
    simp [ent, dirichlet, fair_zero_dim]
  | n + 1, f => by
    let f0 : V n → ℝ := fun x ↦ f (Fin.cons false x)
    let f1 : V n → ℝ := fun x ↦ f (Fin.cons true x)
    let a := √(fair (fun x ↦ f0 x ^ 2))
    let b := √(fair (fun x ↦ f1 x ^ 2))
    have ih0 := cube_log_sobolev f0
    have ih1 := cube_log_sobolev f1
    have h2pt := two_point_log_sobolev (sqrt_nonneg _) (sqrt_nonneg _) (a := a) (b := b)
    have hcs : (a - b) ^ 2 ≤ fair (fun x ↦ (f1 x - f0 x) ^ 2) :=
      sqrt_fair_sq_sub_le f0 f1
    have hent := ent_sq_succ f
    have hdir := dirichlet_succ f
    dsimp only [f0, f1, a, b] at hent hcs h2pt ih0 ih1 hdir ⊢
    linarith
def martDiff : ∀ {n : ℕ}, (V n → ℝ) → Fin n → V n → ℝ
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, f, i, x =>
    let f0 : V _ → ℝ := fun y ↦ f (Fin.cons false y)
    let f1 : V _ → ℝ := fun y ↦ f (Fin.cons true y)
    Fin.cases
      (if x 0 then (fair f1 - fair f0) / 2 else (fair f0 - fair f1) / 2)
      (fun j ↦ if x 0 then martDiff f1 j (fun k ↦ x k.succ)
               else martDiff f0 j (fun k ↦ x k.succ))
      i
lemma martDiff_zero_cons {n : ℕ} (f : V (n + 1) → ℝ) (b : Bool) (x : V n) :
    martDiff f 0 (Fin.cons b x : V (n + 1)) =
      if b then (fair (fun y ↦ f (Fin.cons true y)) - fair (fun y ↦ f (Fin.cons false y))) / 2
      else (fair (fun y ↦ f (Fin.cons false y)) - fair (fun y ↦ f (Fin.cons true y))) / 2 := by
  simp [martDiff]
lemma martDiff_succ_cons {n : ℕ} (f : V (n + 1) → ℝ) (j : Fin n) (b : Bool) (x : V n) :
    martDiff f j.succ (Fin.cons b x : V (n + 1)) =
      martDiff (fun y ↦ f (Fin.cons b y)) j x := by
  cases b <;> simp [martDiff]
lemma martDiff_sub : ∀ {n : ℕ} (f g : V n → ℝ) (i : Fin n) (x : V n),
    martDiff (fun y ↦ f y - g y) i x = martDiff f i x - martDiff g i x
  | 0, _, _, i, _ => Fin.elim0 i
  | _ + 1, f, g, i, x => by
    have hx : x = Fin.cons (x 0) (fun k ↦ x k.succ) := by
      funext j; cases j using Fin.cases <;> rfl
    rw [hx]
    cases i using Fin.cases with
    | zero =>
      cases x 0 <;> simp [martDiff_zero_cons, fair_sub] <;> ring
    | succ j =>
      simp only [martDiff_succ_cons]
      exact martDiff_sub (fun y ↦ f (Fin.cons (x 0) y)) (fun y ↦ g (Fin.cons (x 0) y)) j _
lemma sum_martDiff_sq : ∀ {n : ℕ} (f : V n → ℝ),
    ∑ i : Fin n, fair (fun x ↦ martDiff f i x ^ 2) = variance f
  | 0, f => by
    simp [variance, fair_zero_dim]
  | n + 1, f => by
    let f0 : V n → ℝ := fun x ↦ f (Fin.cons false x)
    let f1 : V n → ℝ := fun x ↦ f (Fin.cons true x)
    rw [Fin.sum_univ_succ]
    have h0 : fair (fun x : V (n + 1) ↦ martDiff f 0 x ^ 2) =
        (fair f1 - fair f0) ^ 2 / 4 := by
      rw [fair_succ]
      simp only [martDiff_zero_cons, Bool.false_eq_true, ↓reduceIte, fair_const]
      dsimp only [f0, f1]
      ring
    have hrest : ∑ j : Fin n, fair (fun x : V (n + 1) ↦ martDiff f j.succ x ^ 2) =
        (variance f0 + variance f1) / 2 := by
      rw [← sum_martDiff_sq f0, ← sum_martDiff_sq f1, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [fair_succ]
      simp only [martDiff_succ_cons]
      rfl
    rw [h0, hrest, variance_succ]
lemma fair_abs_martDiff_le : ∀ {n : ℕ} (f : V n → ℝ) (i : Fin n),
    fair (fun x ↦ |martDiff f i x|) ≤ absDerivMean i f / 2
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    cases i using Fin.cases with
    | zero =>
      let f0 : V n → ℝ := fun x ↦ f (Fin.cons false x)
      let f1 : V n → ℝ := fun x ↦ f (Fin.cons true x)
      have hlhs : fair (fun x : V (n + 1) ↦ |martDiff f 0 x|) =
          |fair f1 - fair f0| / 2 := by
        rw [fair_succ]
        simp only [martDiff_zero_cons, Bool.false_eq_true, ↓reduceIte, fair_const]
        have hneg : |(fair f0 - fair f1) / 2| = |(fair f1 - fair f0) / 2| := by
          rw [show (fair f0 - fair f1) / 2 = -((fair f1 - fair f0) / 2) by ring, abs_neg]
        rw [hneg, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        dsimp only [f0, f1]
        ring
      have hrhs : absDerivMean 0 f = fair (fun x : V n ↦ |f1 x - f0 x|) := by
        unfold absDerivMean
        rw [fair_succ]
        simp only [derivAt_zero_cons]
        dsimp only [f0, f1]
        ring
      rw [hlhs, hrhs]
      have hsub : fair f1 - fair f0 = fair (fun x ↦ f1 x - f0 x) := (fair_sub f1 f0).symm
      rw [hsub]
      linarith only [abs_fair_le (fun x ↦ f1 x - f0 x)]
    | succ j =>
      let f0 : V n → ℝ := fun x ↦ f (Fin.cons false x)
      let f1 : V n → ℝ := fun x ↦ f (Fin.cons true x)
      have ih0 := fair_abs_martDiff_le f0 j
      have ih1 := fair_abs_martDiff_le f1 j
      have hlhs : fair (fun x : V (n + 1) ↦ |martDiff f j.succ x|) =
          (fair (fun x ↦ |martDiff f0 j x|) + fair (fun x ↦ |martDiff f1 j x|)) / 2 := by
        rw [fair_succ]
        simp only [martDiff_succ_cons]
        rfl
      have hrhs : absDerivMean j.succ f = (absDerivMean j f0 + absDerivMean j f1) / 2 := by
        unfold absDerivMean
        rw [fair_succ]
        simp only [derivAt_succ_cons]
        rfl
      rw [hlhs, hrhs]
      linarith
lemma sum_dirichlet_abs_martDiff_le : ∀ {n : ℕ} (f : V n → ℝ),
    ∑ i : Fin n, dirichlet (fun x ↦ |martDiff f i x|) ≤ dirichlet f - 4 * variance f
  | 0, f => by
    simp [dirichlet, variance, fair_zero_dim]
  | n + 1, f => by
    let f0 : V n → ℝ := fun x ↦ f (Fin.cons false x)
    let f1 : V n → ℝ := fun x ↦ f (Fin.cons true x)
    rw [Fin.sum_univ_succ]
    have hconst0 : dirichlet (fun x : V (n + 1) ↦ |martDiff f 0 x|) = 0 := by
      unfold dirichlet
      refine sum_eq_zero fun k _ ↦ ?_
      have hder0 : ∀ x : V (n + 1), derivAt k (fun y ↦ |martDiff f 0 y|) x = 0 := by
        intro x
        have hconst : ∀ y : V (n + 1), |martDiff f 0 y| = |fair f1 - fair f0| / 2 := by
          intro y
          have hy : y = Fin.cons (y 0) (fun r ↦ y r.succ) := by
            funext r; cases r using Fin.cases <;> rfl
          rw [hy, martDiff_zero_cons]
          cases y 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (fair f0 - fair f1) / 2 = -((fair f1 - fair f0) / 2) by ring, abs_neg,
              abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
          · simp only [↓reduceIte, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
            rfl
        simp [derivAt, hconst]
      simp [hder0]
    have hsplit : ∑ j : Fin n, dirichlet (fun x : V (n + 1) ↦ |martDiff f j.succ x|) =
        (∑ j : Fin n, fair (fun x : V n ↦ (|martDiff f1 j x| - |martDiff f0 j x|) ^ 2)) +
        ((∑ j : Fin n, dirichlet (fun x ↦ |martDiff f0 j x|)) +
         (∑ j : Fin n, dirichlet (fun x ↦ |martDiff f1 j x|))) / 2 := by
      rw [← sum_add_distrib, sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [dirichlet_succ]
      simp only [martDiff_succ_cons]
      ring
    have hhead : ∑ j : Fin n,
        fair (fun x : V n ↦ (|martDiff f1 j x| - |martDiff f0 j x|) ^ 2) ≤
        fair (fun x : V n ↦ (f1 x - f0 x) ^ 2) - (fair f1 - fair f0) ^ 2 := by
      have hstep : ∑ j : Fin n,
          fair (fun x : V n ↦ (|martDiff f1 j x| - |martDiff f0 j x|) ^ 2) ≤
          ∑ j : Fin n, fair (fun x : V n ↦ martDiff (fun y ↦ f1 y - f0 y) j x ^ 2) := by
        refine sum_le_sum fun j _ ↦ fair_mono fun x ↦ ?_
        rw [martDiff_sub f1 f0 j x]
        have htri := abs_sub_abs_le_abs_sub (martDiff f1 j x) (martDiff f0 j x)
        have hsq : |(|martDiff f1 j x| - |martDiff f0 j x|)| ≤
            |martDiff f1 j x - martDiff f0 j x| := by
          rw [abs_le]
          constructor
          · have h2 := abs_sub_abs_le_abs_sub (martDiff f0 j x) (martDiff f1 j x)
            rw [abs_sub_comm] at h2
            linarith
          · exact htri
        exact sq_le_sq.mpr hsq
      rw [sum_martDiff_sq (fun y ↦ f1 y - f0 y)] at hstep
      unfold variance at hstep
      rw [fair_sub f1 f0] at hstep
      exact hstep
    have ih0 := sum_dirichlet_abs_martDiff_le f0
    have ih1 := sum_dirichlet_abs_martDiff_le f1
    rw [hconst0, zero_add, hsplit, dirichlet_succ f, variance_succ f]
    dsimp only [f0, f1] at ih0 ih1 hhead ⊢
    linarith
lemma sum_ent_martDiff_sq_le {n : ℕ} (f : V n → ℝ) :
    ∑ i : Fin n, ent (fun x ↦ martDiff f i x ^ 2) ≤
      dirichlet f / 2 - 2 * variance f := by
  calc ∑ i : Fin n, ent (fun x ↦ martDiff f i x ^ 2)
      = ∑ i : Fin n, ent (fun x ↦ |martDiff f i x| ^ 2) := by
          refine sum_congr rfl fun i _ ↦ ?_
          simp only [sq_abs]
    _ ≤ ∑ i : Fin n, dirichlet (fun x ↦ |martDiff f i x|) / 2 :=
          sum_le_sum fun i _ ↦ cube_log_sobolev (fun x ↦ |martDiff f i x|)
    _ = (∑ i : Fin n, dirichlet (fun x ↦ |martDiff f i x|)) / 2 := by
          rw [sum_div]
    _ ≤ (dirichlet f - 4 * variance f) / 2 := by
          linarith only [sum_dirichlet_abs_martDiff_le f]
    _ = dirichlet f / 2 - 2 * variance f := by ring
private lemma xlog_div_ge {t m : ℝ} (ht : 0 ≤ t) (hm : 0 < m) :
    t - m ≤ t * log (t / m) := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp; linarith
  · have h := log_le_sub_one_of_pos (div_pos hm ht')
    have hmul := mul_le_mul_of_nonneg_left h ht'.le
    have hlog : log (m / t) = -log (t / m) := by
      rw [log_div hm.ne' ht'.ne', log_div ht'.ne' hm.ne']
      ring
    rw [hlog, mul_sub, mul_div_cancel₀ _ ht'.ne', mul_one] at hmul
    linarith
theorem ent_sq_ge {n : ℕ} {g : V n → ℝ} (hnn : ∀ x, 0 ≤ g x) (hg : 0 < fair g) :
    fair (fun x ↦ g x ^ 2) * log (fair (fun x ↦ g x ^ 2) / fair g ^ 2) ≤
      ent (fun x ↦ g x ^ 2) := by
  have hg2_pos : 0 < fair (fun x ↦ g x ^ 2) := by
    have hcs := fair_cauchy_schwarz g (fun _ ↦ 1)
    simp only [mul_one, one_pow, fair_const] at hcs
    have hsq : 0 < fair g ^ 2 := sq_pos_of_pos hg
    linarith
  let m := fair (fun x ↦ g x ^ 2) / fair g
  have hm : 0 < m := div_pos hg2_pos hg
  have hpoint : ∀ x : V n,
      g x ^ 2 - m * g x ≤ g x ^ 2 * log (g x / m) := by
    intro x
    have h := mul_le_mul_of_nonneg_left (xlog_div_ge (hnn x) hm) (hnn x)
    linarith [h]
  have hfair := fair_mono hpoint
  have hlhs : fair (fun x ↦ g x ^ 2 - m * g x) = 0 := by
    rw [fair_sub, fair_mul]
    dsimp only [m]
    field_simp [hg.ne']
    ring
  have hrhs : fair (fun x ↦ g x ^ 2 * log (g x / m)) =
      fair (fun x ↦ xlogx (g x ^ 2)) / 2 - fair (fun x ↦ g x ^ 2) * log m := by
    have hpoint_eq : (fun x : V n ↦ g x ^ 2 * log (g x / m)) =
        fun x : V n ↦ (1 / 2 : ℝ) * xlogx (g x ^ 2) - log m * g x ^ 2 := by
      funext x
      rcases (hnn x).eq_or_lt with hx0 | hxpos
      · simp [← hx0, xlogx]
      · unfold xlogx
        rw [log_div hxpos.ne' hm.ne', log_pow]
        ring
    rw [hpoint_eq, fair_sub, fair_mul, fair_mul]
    ring
  rw [hlhs, hrhs] at hfair
  have hlogm : 2 * log m - log (fair (fun x ↦ g x ^ 2)) =
      log (fair (fun x ↦ g x ^ 2) / fair g ^ 2) := by
    dsimp only [m]
    rw [log_div hg2_pos.ne' hg.ne', log_div hg2_pos.ne' (sq_pos_of_pos hg).ne', log_pow]
    ring
  unfold ent xlogx
  have h1 : 2 * (fair (fun x ↦ g x ^ 2) * log m) ≤
      fair (fun x ↦ g x ^ 2 * log (g x ^ 2)) := by
    unfold xlogx at hfair
    linarith
  have h2 : fair (fun x ↦ g x ^ 2) * (2 * log m - log (fair (fun x ↦ g x ^ 2))) ≤
      fair (fun x ↦ g x ^ 2 * log (g x ^ 2)) -
        fair (fun x ↦ g x ^ 2) * log (fair (fun x ↦ g x ^ 2)) := by
    linarith
  rwa [hlogm] at h2
theorem log_sum_ineq {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, 0 < a i → 0 < b i)
    (hA : 0 < ∑ i ∈ s, a i) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, a i) * log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * log (a i / b i) := by
  let A := ∑ i ∈ s, a i
  let B := ∑ i ∈ s, b i
  have hterm : ∀ i ∈ s, a i * log (A / B) - a i * log (a i / b i) ≤ (A / B) * b i - a i := by
    intro i hi
    rcases (ha i hi).eq_or_lt with hai0 | haipos
    · rw [← hai0]
      simp only [zero_mul, sub_self, sub_zero]
      exact mul_nonneg (div_pos hA hB).le (hb i hi)
    · have hbipos := hab i hi haipos
      have hlog := log_le_sub_one_of_pos (div_pos (mul_pos hbipos hA) (mul_pos haipos hB))
      have hmul := mul_le_mul_of_nonneg_left hlog haipos.le
      have hlogeq : log ((b i * A) / (a i * B)) = log (A / B) - log (a i / b i) := by
        rw [log_div (mul_pos hbipos hA).ne' (mul_pos haipos hB).ne',
          log_mul hbipos.ne' hA.ne', log_mul haipos.ne' hB.ne',
          log_div hA.ne' hB.ne', log_div haipos.ne' hbipos.ne']
        ring
      have hrhs : a i * ((b i * A) / (a i * B) - 1) = (A / B) * b i - a i := by
        field_simp [haipos.ne', hB.ne']
      rw [hlogeq, hrhs] at hmul
      linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum] at hsum
  have hcancel : (A / B) * B - A = 0 := by
    rw [div_mul_cancel₀ _ hB.ne', sub_self]
  change A * log (A / B) - ∑ i ∈ s, a i * log (a i / b i) ≤ (A / B) * B - A at hsum
  linarith
theorem falik_samorodnitsky {n : ℕ} (f : V n → ℝ) (hv : 0 < variance f) :
    2 * variance f * (2 + log (4 * variance f / ∑ i : Fin n, absDerivMean i f ^ 2)) ≤
      dirichlet f := by
  let a : Fin n → ℝ := fun i ↦ fair (fun x ↦ martDiff f i x ^ 2)
  let b : Fin n → ℝ := fun i ↦ (absDerivMean i f / 2) ^ 2
  have ha_nn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ a i := fun _ _ ↦ fair_nn fun _ ↦ sq_nonneg _
  have hb_nn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ b i := fun _ _ ↦ sq_nonneg _
  have hab : ∀ i ∈ (univ : Finset (Fin n)), 0 < a i → 0 < b i := by
    intro i _ hai
    have hmean_pos : 0 < fair (fun x ↦ |martDiff f i x|) := by
      by_contra hle
      have h0 : fair (fun x ↦ |martDiff f i x|) = 0 :=
        le_antisymm (not_lt.mp hle) (fair_nn fun _ ↦ abs_nonneg _)
      have hall := (fair_eq_zero_iff_nonneg (fun _ ↦ abs_nonneg _)).mp h0
      have ha0 : a i = 0 := by
        refine (fair_eq_zero_iff_nonneg (fun _ ↦ sq_nonneg _)).mpr fun x ↦ ?_
        have hx : martDiff f i x = 0 := abs_eq_zero.mp (hall x)
        simp [hx]
      linarith
    have hbound : fair (fun x ↦ |martDiff f i x|) ≤ absDerivMean i f / 2 :=
      fair_abs_martDiff_le f i
    exact sq_pos_of_pos (lt_of_lt_of_le hmean_pos hbound)
  have hA_eq : ∑ i : Fin n, a i = variance f := sum_martDiff_sq f
  have hA_pos : 0 < ∑ i : Fin n, a i := by rwa [hA_eq]
  have hB_pos : 0 < ∑ i : Fin n, b i := by
    obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ (univ : Finset (Fin n)), 0 < a i := by
      by_contra hall
      push Not at hall
      have hle : ∑ i : Fin n, a i ≤ 0 := sum_nonpos hall
      linarith
    exact sum_pos' hb_nn ⟨i₀, mem_univ i₀, hab i₀ (mem_univ i₀) hi₀⟩
  have hterm : ∀ i ∈ (univ : Finset (Fin n)),
      a i * log (a i / b i) ≤ ent (fun x ↦ martDiff f i x ^ 2) := by
    intro i hi
    rcases (ha_nn i hi).eq_or_lt with hai0 | haipos
    · have hzero : ∀ x : V n, martDiff f i x ^ 2 = 0 :=
        (fair_eq_zero_iff_nonneg (fun _ ↦ sq_nonneg _)).mp hai0.symm
      simp only [← hai0, zero_mul, ent, hzero, xlogx_zero, fair_const, sub_self, le_refl]
    · have hmean_pos : 0 < fair (fun x ↦ |martDiff f i x|) := by
        by_contra hle
        have h0 : fair (fun x ↦ |martDiff f i x|) = 0 :=
          le_antisymm (not_lt.mp hle) (fair_nn fun _ ↦ abs_nonneg _)
        have hall := (fair_eq_zero_iff_nonneg (fun _ ↦ abs_nonneg _)).mp h0
        have ha0 : a i = 0 :=
          (fair_eq_zero_iff_nonneg (fun _ ↦ sq_nonneg _)).mpr fun x ↦ by
            simp [abs_eq_zero.mp (hall x)]
        linarith
      have hbi_pos : 0 < b i := hab i hi haipos
      have hbi_ge : fair (fun x ↦ |martDiff f i x|) ^ 2 ≤ b i :=
        pow_le_pow_left₀ hmean_pos.le (fair_abs_martDiff_le f i) 2
      have hdiv : a i / b i ≤ a i / fair (fun x ↦ |martDiff f i x|) ^ 2 :=
        div_le_div_of_nonneg_left haipos.le (sq_pos_of_pos hmean_pos) hbi_ge
      have hlog : log (a i / b i) ≤ log (a i / fair (fun x ↦ |martDiff f i x|) ^ 2) :=
        log_le_log (div_pos haipos hbi_pos) hdiv
      have hj := ent_sq_ge (g := fun x ↦ |martDiff f i x|) (fun _ ↦ abs_nonneg _) hmean_pos
      simp only [sq_abs] at hj
      exact (mul_le_mul_of_nonneg_left hlog haipos.le).trans hj
  have hlogsum := log_sum_ineq univ ha_nn hb_nn hab hA_pos hB_pos
  have hent_le := sum_ent_martDiff_sq_le f
  have hchain : variance f * log (variance f / ∑ i : Fin n, b i) ≤
      dirichlet f / 2 - 2 * variance f := by
    calc variance f * log (variance f / ∑ i : Fin n, b i)
        = (∑ i : Fin n, a i) * log ((∑ i : Fin n, a i) / ∑ i : Fin n, b i) := by rw [hA_eq]
      _ ≤ ∑ i : Fin n, a i * log (a i / b i) := hlogsum
      _ ≤ ∑ i : Fin n, ent (fun x ↦ martDiff f i x ^ 2) := sum_le_sum hterm
      _ ≤ dirichlet f / 2 - 2 * variance f := hent_le
  have hB_eq : ∑ i : Fin n, b i = (∑ i : Fin n, absDerivMean i f ^ 2) / 4 := by
    rw [sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [b]
    ring
  have hdiv_eq : variance f / ∑ i : Fin n, b i =
      4 * variance f / ∑ i : Fin n, absDerivMean i f ^ 2 := by
    rw [hB_eq]
    ring
  rw [hdiv_eq] at hchain
  linarith
lemma fair_ind_eq_prob {n : ℕ} (P : V n → Prop) :
    fair (fun x ↦ ind (P x)) = prob P := rfl
lemma variance_ind_pred {n : ℕ} (P : V n → Prop) :
    variance (fun x ↦ ind (P x)) = prob P * (1 - prob P) := by
  have hsq : (fun x : V n ↦ ind (P x) ^ 2) = fun x : V n ↦ ind (P x) := by
    funext x
    unfold ind
    split <;> norm_num
  unfold variance
  rw [hsq, fair_ind_eq_prob]
  ring
lemma writeBit_false_le_true {n : ℕ} (i : Fin n) (x : V n) :
    writeBit i false x ≤ writeBit i true x := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [writeBit]
  · simp [writeBit, hj]
lemma derivAt_ind_mono_zero_or_one {n : ℕ} {P : V n → Prop} (hm : Monotone P)
    (i : Fin n) (x : V n) :
    derivAt i (fun y ↦ ind (P y)) x = 0 ∨ derivAt i (fun y ↦ ind (P y)) x = 1 := by
  unfold derivAt
  by_cases h0 : P (writeBit i false x)
  · have h1 : P (writeBit i true x) := hm (writeBit_false_le_true i x) h0
    simp [yes h0, yes h1]
  · by_cases h1 : P (writeBit i true x)
    · simp [no h0, yes h1]
    · simp [no h0, no h1]
lemma derivAt_ind_mono_nonneg {n : ℕ} {P : V n → Prop} (hm : Monotone P)
    (i : Fin n) (x : V n) :
    0 ≤ derivAt i (fun y ↦ ind (P y)) x := by
  rcases derivAt_ind_mono_zero_or_one hm i x with h | h <;> linarith
lemma derivAt_ind_mono_sq {n : ℕ} {P : V n → Prop} (hm : Monotone P)
    (i : Fin n) (x : V n) :
    derivAt i (fun y ↦ ind (P y)) x ^ 2 = derivAt i (fun y ↦ ind (P y)) x := by
  rcases derivAt_ind_mono_zero_or_one hm i x with h | h <;> simp [h]
lemma fair_writeBit_true_eq_winner {n : ℕ} {P : V n → Prop} (hm : Monotone P) (i : Fin n) :
    fair (fun x ↦ ind (P (writeBit i true x))) = prob (Winner P {i}) := by
  have he : ∀ x : V n, writeBit i true x = forceOn {i} x := by
    intro x; funext j; by_cases hj : j = i <;> simp [writeBit, forceOn, hj]
  have hp : (fun x : V n ↦ ind (P (writeBit i true x))) = fun x ↦ ind (Winner P {i} x) := by
    funext x
    rw [he x]
    exact congrArg ind (propext (force_wins hm {i} x))
  rw [hp]
  rfl
lemma fair_writeBit_sum {n : ℕ} (f : V n → ℝ) (i : Fin n) :
    fair (fun x ↦ f (writeBit i true x)) + fair (fun x ↦ f (writeBit i false x)) =
      2 * fair f := by
  have hflip : fair (fun x ↦ f (flipAt i x)) = fair f := by
    have h := flip_fair i (fun x ↦ f x)
    exact h
  have hpoint : ∀ x : V n,
      f (writeBit i true x) + f (writeBit i false x) = f x + f (flipAt i x) := by
    intro x
    cases hxi : x i
    · have h0 : writeBit i false x = x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [writeBit, hxi]
        · simp [writeBit, hj]
      have h1 : writeBit i true x = flipAt i x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [writeBit, flipAt, hxi]
        · simp [writeBit, flipAt, hj]
      rw [h0, h1, add_comm]
    · have h1 : writeBit i true x = x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [writeBit, hxi]
        · simp [writeBit, hj]
      have h0 : writeBit i false x = flipAt i x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [writeBit, flipAt, hxi]
        · simp [writeBit, flipAt, hj]
      rw [h0, h1]
  have hsum : fair (fun x ↦ f (writeBit i true x) + f (writeBit i false x)) =
      fair (fun x ↦ f x + f (flipAt i x)) :=
    congrArg fair (funext hpoint)
  rw [fair_add, fair_add, hflip] at hsum
  linarith
lemma absDerivMean_ind_mono {n : ℕ} {P : V n → Prop} (hm : Monotone P) (i : Fin n) :
    absDerivMean i (fun x ↦ ind (P x)) = 2 * (prob (Winner P {i}) - prob P) := by
  unfold absDerivMean
  have habs : (fun x : V n ↦ |derivAt i (fun y ↦ ind (P y)) x|) =
      fun x : V n ↦ derivAt i (fun y ↦ ind (P y)) x := by
    funext x
    exact abs_of_nonneg (derivAt_ind_mono_nonneg hm i x)
  rw [habs]
  unfold derivAt
  rw [fair_sub]
  have hsum := fair_writeBit_sum (fun x ↦ ind (P x)) i
  rw [fair_writeBit_true_eq_winner hm i] at hsum ⊢
  change prob (Winner P {i}) + fair (fun x ↦ ind (P (writeBit i false x))) = 2 * prob P at hsum
  linarith
lemma dirichlet_ind_mono {n : ℕ} {P : V n → Prop} (hm : Monotone P) (hp : 0 < prob P) :
    dirichlet (fun x ↦ ind (P x)) = 2 * prob P * gainSum P := by
  unfold dirichlet gainSum
  have hterm : ∀ i : Fin n,
      fair (fun x ↦ derivAt i (fun y ↦ ind (P y)) x ^ 2) =
        2 * (prob (Winner P {i}) - prob P) := by
    intro i
    have hsq : (fun x : V n ↦ derivAt i (fun y ↦ ind (P y)) x ^ 2) =
        fun x : V n ↦ |derivAt i (fun y ↦ ind (P y)) x| := by
      funext x
      rw [derivAt_ind_mono_sq hm i x, abs_of_nonneg (derivAt_ind_mono_nonneg hm i x)]
    rw [hsq]
    exact absDerivMean_ind_mono hm i
  simp_rw [hterm]
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  field_simp [hp.ne']
theorem falik_samorodnitsky_gainSum {n : ℕ} {P : V n → Prop}
    (hm : Monotone P) (hp0 : 0 < prob P) (hp1 : prob P < 1) :
    (1 - prob P) *
      (2 + log (prob P * (1 - prob P) /
        ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2)) ≤ gainSum P := by
  have hv : 0 < variance (fun x ↦ ind (P x)) := by
    rw [variance_ind_pred]
    exact mul_pos hp0 (sub_pos.mpr hp1)
  have hfs := falik_samorodnitsky (fun x ↦ ind (P x)) hv
  rw [variance_ind_pred, dirichlet_ind_mono hm hp0] at hfs
  have hsum : ∑ i : Fin n, absDerivMean i (fun x ↦ ind (P x)) ^ 2 =
      4 * ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [absDerivMean_ind_mono hm i]
    ring
  rw [hsum] at hfs
  have hratio : 4 * (prob P * (1 - prob P)) /
      (4 * ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2) =
      prob P * (1 - prob P) / ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 := by
    ring
  rw [hratio] at hfs
  have hmul : 2 * prob P * ((1 - prob P) *
      (2 + log (prob P * (1 - prob P) /
        ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2))) ≤
      2 * prob P * gainSum P := by
    linarith
  exact le_of_mul_le_mul_left hmul (by positivity)
end P358.Rate
end
end

-- P358Proof.RateBoost
section
noncomputable section
namespace P358.Rate
open Real Set Finset Filter
open P358.Reduction OMA.S_bourgain_p358
variable {n : ℕ} {P : V n → Prop} {s θ C : ℝ}
def randomGain (P : V n → Prop) (u : V n) :=
  prob (fun x ↦ P (forceOn (support u) x))
def OneBias (C : ℝ) : Prop :=
  ∀ (n : ℕ) (P : V n → Prop), Monotone P → 0 < prob P → prob P < 1 →
    ∀ s : ℝ, 0 < s → Controlled P s →
      ∃ θ ∈ Icc (0:ℝ) 1, θ * width s ≤ C ∧
        Real.sqrt (prob P) ≤ massAt P ((1-θ)/2)
end P358.Rate
end
end

-- P358Proof.RateAnalyticBounds
section
noncomputable section
namespace P358.Rate
open Real Finset Filter
open P358.Reduction OMA.S_bourgain_p358
lemma singleton_prob_ge {n : ℕ} (P : V n → Prop) (i : Fin n) :
    prob P ≤ prob (Winner P {i}) := by
  simpa [winner_empty] using pad (empty_subset ({i} : Finset (Fin n))) P
lemma gainSum_pos {n : ℕ} {P : V n → Prop}
    (hm : Monotone P) (hp0 : 0 < prob P) (hp1 : prob P < 1) :
    0 < gainSum P := by
  have hD : 0 < log (1 / prob P) := log_pos ((one_lt_div hp0).mpr hp1)
  have hh := (harper_pair hm hp0).1
  have hL : 0 < log 2 := log_pos (by norm_num)
  nlinarith
lemma sum_sq_singleton_gain_pos {n : ℕ} {P : V n → Prop}
    (hm : Monotone P) (hp0 : 0 < prob P) (hp1 : prob P < 1) :
    0 < ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 := by
  have hB := gainSum_pos hm hp0 hp1
  obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ (univ : Finset (Fin n)),
      0 < (prob (Winner P {i}) - prob P) / prob P := by
    by_contra hall
    push Not at hall
    have hle : gainSum P ≤ 0 := sum_nonpos hall
    linarith
  have hd : 0 < prob (Winner P {i₀}) - prob P := by
    have h := mul_pos hi₀ hp0
    rwa [div_mul_cancel₀ _ hp0.ne'] at h
  exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, mem_univ i₀, sq_pos_of_pos hd⟩
theorem falik_samorodnitsky_active {n : ℕ} {P : V n → Prop} (hm : Monotone P)
    (hp0 : 0 < prob P) (hp1 : prob P < 1) (S : Finset (Fin n))
    (hdummy : ∀ i ∈ S, prob (Winner P {i}) = prob P)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hcap : ∀ i ∉ S, prob (Winner P {i}) - prob P ≤ prob P * Δ) :
    let m : ℝ := (n - S.card : ℕ)
    0 < m ∧
    (1 - prob P) * (2 + log (1 / prob P) + log ((1 - prob P) / (m * Δ ^ 2))) ≤ m * Δ := by
  intro m
  have hcard : (univ \ S).card = n - S.card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  have hm_eq : m = ((univ \ S).card : ℝ) := by dsimp only [m]; rw [hcard]
  have hgain_split : gainSum P = ∑ i ∈ univ \ S, (prob (Winner P {i}) - prob P) / prob P := by
    unfold gainSum
    symm
    refine sum_subset (sdiff_subset) fun i _ hi ↦ ?_
    have hiS : i ∈ S := by
      by_contra hnot
      exact hi (mem_sdiff.mpr ⟨mem_univ i, hnot⟩)
    simp [hdummy i hiS]
  have hB_pos : 0 < gainSum P := gainSum_pos hm hp0 hp1
  have hnonempty : (univ \ S).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hgain_split, hempty, sum_empty] at hB_pos
    linarith
  have hm_pos : 0 < m := by
    rw [hm_eq]
    exact Nat.cast_pos.mpr hnonempty.card_pos
  have hB_le : gainSum P ≤ m * Δ := by
    rw [hgain_split, hm_eq]
    calc ∑ i ∈ univ \ S, (prob (Winner P {i}) - prob P) / prob P
        ≤ ∑ _i ∈ univ \ S, Δ := by
          refine sum_le_sum fun i hi ↦ ?_
          rw [div_le_iff₀ hp0]
          have hiS : i ∉ S := (mem_sdiff.mp hi).2
          linarith [hcap i hiS]
      _ = ((univ \ S).card : ℝ) * Δ := by simp
  have hsq_split : ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 =
      ∑ i ∈ univ \ S, (prob (Winner P {i}) - prob P) ^ 2 := by
    symm
    refine sum_subset sdiff_subset fun i _ hi ↦ ?_
    have hiS : i ∈ S := by
      by_contra hnot
      exact hi (mem_sdiff.mpr ⟨mem_univ i, hnot⟩)
    simp [hdummy i hiS]
  have hsq_le : ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 ≤
      m * (prob P * Δ) ^ 2 := by
    rw [hsq_split, hm_eq]
    calc ∑ i ∈ univ \ S, (prob (Winner P {i}) - prob P) ^ 2
        ≤ ∑ _i ∈ univ \ S, (prob P * Δ) ^ 2 := by
          refine sum_le_sum fun i hi ↦ ?_
          have hiS : i ∉ S := (mem_sdiff.mp hi).2
          exact pow_le_pow_left₀ (sub_nonneg.mpr (singleton_prob_ge P i)) (hcap i hiS) 2
      _ = ((univ \ S).card : ℝ) * (prob P * Δ) ^ 2 := by simp
  have hsq_pos := sum_sq_singleton_gain_pos hm hp0 hp1
  have h1mp : 0 < 1 - prob P := sub_pos.mpr hp1
  have hden_pos : 0 < m * (prob P * Δ) ^ 2 := by positivity
  have hdiv : prob P * (1 - prob P) / (m * (prob P * Δ) ^ 2) ≤
      prob P * (1 - prob P) / ∑ i : Fin n, (prob (Winner P {i}) - prob P) ^ 2 :=
    div_le_div_of_nonneg_left (mul_pos hp0 h1mp).le hsq_pos hsq_le
  have hlog := log_le_log (div_pos (mul_pos hp0 h1mp) hden_pos) hdiv
  have hsplit_eq : prob P * (1 - prob P) / (m * (prob P * Δ) ^ 2) =
      (1 / prob P) * ((1 - prob P) / (m * Δ ^ 2)) := by
    field_simp [hp0.ne', hm_pos.ne', hΔ.ne']
  rw [hsplit_eq, log_mul (one_div_pos.mpr hp0).ne' (div_pos h1mp (by positivity)).ne'] at hlog
  have hfs := falik_samorodnitsky_gainSum hm hp0 hp1
  have hmul := mul_le_mul_of_nonneg_left hlog h1mp.le
  exact ⟨hm_pos, by linarith⟩
def greedyFrom {n : ℕ} (P : V n → Prop) (S₀ : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => S₀
  | t + 1 =>
    let S := greedyFrom P S₀ t
    if h : (univ \ S).Nonempty then
      insert (Classical.choose (exists_max_image (univ \ S)
        (fun j ↦ prob (Winner P (insert j S))) h)) S
    else S
lemma greedyFrom_card {n : ℕ} (P : V n → Prop) (S₀ : Finset (Fin n)) :
    ∀ t : ℕ, S₀.card + t ≤ n → (greedyFrom P S₀ t).card = S₀.card + t
  | 0, _ => by simp [greedyFrom]
  | t + 1, htn => by
    have ih := greedyFrom_card P S₀ t (by omega)
    have hcard_sdiff : (univ \ greedyFrom P S₀ t).card = n - (S₀.card + t) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ih]
    have hne : (univ \ greedyFrom P S₀ t).Nonempty := by
      rw [← card_pos, hcard_sdiff]
      omega
    have hspec := Classical.choose_spec (exists_max_image (univ \ greedyFrom P S₀ t)
      (fun j ↦ prob (Winner P (insert j (greedyFrom P S₀ t)))) hne)
    have hnotmem : Classical.choose (exists_max_image (univ \ greedyFrom P S₀ t)
        (fun j ↦ prob (Winner P (insert j (greedyFrom P S₀ t)))) hne) ∉ greedyFrom P S₀ t :=
      (mem_sdiff.mp hspec.1).2
    simp only [greedyFrom, hne, ↓reduceDIte, card_insert_of_notMem hnotmem, ih]
    omega
lemma greedyFrom_subset_succ {n : ℕ} (P : V n → Prop) (S₀ : Finset (Fin n)) (t : ℕ) :
    greedyFrom P S₀ t ⊆ greedyFrom P S₀ (t + 1) := by
  simp only [greedyFrom]
  split_ifs
  · exact subset_insert _ _
  · exact subset_rfl
lemma greedyFrom_mono_set {n : ℕ} (P : V n → Prop) (S₀ : Finset (Fin n)) {s t : ℕ} (h : s ≤ t) :
    greedyFrom P S₀ s ⊆ greedyFrom P S₀ t := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (greedyFrom_subset_succ P S₀ _)
lemma greedyFrom_prob_mono {n : ℕ} (P : V n → Prop) (S₀ : Finset (Fin n)) {s t : ℕ} (h : s ≤ t) :
    prob (Winner P (greedyFrom P S₀ s)) ≤ prob (Winner P (greedyFrom P S₀ t)) :=
  pad (greedyFrom_mono_set P S₀ h) P
lemma greedyFrom_step_max {n : ℕ} (P : V n → Prop) (S₀ : Finset (Fin n)) {t : ℕ}
    (ht : S₀.card + t < n) {j : Fin n} (hj : j ∉ greedyFrom P S₀ t) :
    prob (Winner (Winner P (greedyFrom P S₀ t)) {j}) ≤
      prob (Winner P (greedyFrom P S₀ (t + 1))) := by
  have ih := greedyFrom_card P S₀ t ht.le
  have hne : (univ \ greedyFrom P S₀ t).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ih]
    omega
  have hspec := Classical.choose_spec (exists_max_image (univ \ greedyFrom P S₀ t)
    (fun r ↦ prob (Winner P (insert r (greedyFrom P S₀ t)))) hne)
  have hjoin : Winner (Winner P (greedyFrom P S₀ t)) {j} =
      Winner P (insert j (greedyFrom P S₀ t)) := by
    rw [winner_join]
    congr 1
    ext x; simp
  rw [hjoin]
  simpa only [greedyFrom, hne, ↓reduceDIte] using hspec.2 j (mem_sdiff.mpr ⟨mem_univ j, hj⟩)
def greedySet {n : ℕ} (P : V n → Prop) (t : ℕ) : Finset (Fin n) :=
  greedyFrom P ∅ t
lemma greedySet_card {n : ℕ} (P : V n → Prop) (t : ℕ) (htn : t ≤ n) :
    (greedySet P t).card = t := by
  simpa [greedySet] using greedyFrom_card P ∅ t (by simpa using htn)
lemma greedySet_prob_mono {n : ℕ} (P : V n → Prop) {s t : ℕ} (h : s ≤ t) :
    prob (Winner P (greedySet P s)) ≤ prob (Winner P (greedySet P t)) :=
  greedyFrom_prob_mono P ∅ h
lemma greedySet_step_max {n : ℕ} (P : V n → Prop) {t : ℕ} (ht : t < n)
    {j : Fin n} (hj : j ∉ greedySet P t) :
    prob (Winner (Winner P (greedySet P t)) {j}) ≤
      prob (Winner P (greedySet P (t + 1))) :=
  greedyFrom_step_max P ∅ (by simpa using ht) hj
private lemma log_one_add_ge_div {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr h1x)
  rw [log_inv] at h
  have hr : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp [h1x.ne']; ring
  linarith
private lemma harmonic_tail_ge_log {n k : ℕ} (hk : k ≤ n) :
    log (((n : ℝ) + 1) / ((n - k : ℕ) + 1 : ℝ)) ≤
      ∑ t ∈ range k, (1 / ((n - t : ℕ) : ℝ)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    have ih' := ih hkn
    rw [sum_range_succ]
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - k by omega)
    have hcast : ((n - k : ℕ) : ℝ) = ((n - (k + 1) : ℕ) : ℝ) + 1 := by
      have : n - k = n - (k + 1) + 1 := by omega
      exact_mod_cast this
    have hstep : log ((((n - k : ℕ) : ℝ) + 1) / ((n - k : ℕ) : ℝ)) ≤
        1 / ((n - k : ℕ) : ℝ) := by
      have h := log_le_sub_one_of_pos (div_pos (by linarith : 0 < ((n - k : ℕ) : ℝ) + 1) hnk_pos)
      have he : (((n - k : ℕ) : ℝ) + 1) / ((n - k : ℕ) : ℝ) - 1 = 1 / ((n - k : ℕ) : ℝ) := by
        field_simp [hnk_pos.ne']
        ring
      linarith
    have htel : log (((n : ℝ) + 1) / ((n - (k + 1) : ℕ) + 1 : ℝ)) =
        log (((n : ℝ) + 1) / ((n - k : ℕ) + 1 : ℝ)) +
        log ((((n - k : ℕ) : ℝ) + 1) / ((n - k : ℕ) : ℝ)) := by
      rw [← hcast]
      have h1 : 0 < (n : ℝ) + 1 := by positivity
      have h2 : 0 < ((n - k : ℕ) : ℝ) + 1 := by positivity
      rw [log_div h1.ne' hnk_pos.ne', log_div h1.ne' h2.ne', log_div h2.ne' hnk_pos.ne']
      ring
    linarith
theorem greedy_step_recurrence {n k t : ℕ} {P : V n → Prop} {δ ε₀ : ℝ}
    (hm : Monotone P) (hp0 : 0 < prob P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε₀)
    (htk : t < k) (hkn : k < n)
    (hsmall : 2 * (log (1 / prob P) + log (n : ℝ)) ≤ ε₀ * ((n - k : ℕ) : ℝ))
    (hD_ge : 1 ≤ log (1 / prob P) + log (n : ℝ))
    (hμ_le : prob (Winner P (greedySet P t)) ≤ δ) :
    let c := (1 - δ) / (1 + ε₀)
    let R := 2 * log (log (1 / prob P) + log (n : ℝ)) + log (4 / (1 - δ))
    let m : ℝ := (n - t : ℕ)
    log (1 / prob (Winner P (greedySet P (t + 1)))) + log ((n - (t + 1) : ℕ) : ℝ) - R ≤
      (1 - c / m) * (log (1 / prob (Winner P (greedySet P t))) + log m - R) := by
  intro c R m
  let S := greedySet P t
  let Q := Winner P S
  let μ := prob Q
  let μ' := prob (Winner P (greedySet P (t + 1)))
  have hQmono : Monotone Q := winner_mono hm S
  have hμ_ge : prob P ≤ μ := by
    simpa [Q, S, μ, greedySet, greedyFrom, winner_empty] using greedySet_prob_mono P (Nat.zero_le t)
  have hμ0 : 0 < μ := hp0.trans_le hμ_ge
  have hμ1 : μ < 1 := hμ_le.trans_lt hδ1
  have hS_card : S.card = t := greedySet_card P t (htk.trans hkn).le
  have hm_ge : ((n - k : ℕ) : ℝ) ≤ m := by
    dsimp only [m]; exact_mod_cast (show n - k ≤ n - t by omega)
  have hm_pos : 0 < m := by
    dsimp only [m]; exact_mod_cast (show 0 < n - t by omega)
  have hm_le_n : m ≤ (n : ℝ) := by
    dsimp only [m]; exact_mod_cast (show n - t ≤ n by omega)
  have hD_le : log (1 / μ) ≤ log (1 / prob P) :=
    log_le_log (one_div_pos.mpr hμ0) (one_div_le_one_div_of_le hp0 hμ_ge)
  have hD_pos : 0 < log (1 / μ) := log_pos ((one_lt_div hμ0).mpr hμ1)
  have hlogm_nn : 0 ≤ log m := log_nonneg (by dsimp only [m]; exact_mod_cast (show 1 ≤ n - t by omega))
  have hlogm_le : log m ≤ log (n : ℝ) := log_le_log hm_pos hm_le_n
  have hdummy : ∀ i ∈ S, prob (Winner Q {i}) = μ := by
    intro i hi
    have hjoin : Winner Q {i} = Q := by
      dsimp only [Q]
      rw [winner_join]
      congr 1
      ext x; simp [hi]
    rw [hjoin]
  let Δ := (μ' - μ) / μ
  have hμ'_gt : μ < μ' := by
    have hB := gainSum_pos hQmono hμ0 hμ1
    obtain ⟨j, _, hj_pos⟩ : ∃ i ∈ (univ : Finset (Fin n)),
        0 < (prob (Winner Q {i}) - μ) / μ := by
      by_contra hall
      push Not at hall
      have hle : gainSum Q ≤ 0 := sum_nonpos hall
      linarith only [hB, hle]
    have hj_notS : j ∉ S := by
      intro hjS
      rw [hdummy j hjS, sub_self, zero_div] at hj_pos
      linarith only [hj_pos]
    have hj_gt : μ < prob (Winner Q {j}) := by
      have h := mul_pos hj_pos hμ0
      rw [div_mul_cancel₀ _ hμ0.ne'] at h
      linarith only [h]
    exact hj_gt.trans_le (greedySet_step_max P (htk.trans hkn) hj_notS)
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hμ'_gt) hμ0
  have hμ'_pos : 0 < μ' := hμ0.trans hμ'_gt
  have h1_add_Δ : 1 + Δ = μ' / μ := by
    dsimp only [Δ]; field_simp [hμ0.ne']; ring
  have hdrop : log (1 / μ) - log (1 / μ') = log (1 + Δ) := by
    rw [h1_add_Δ, one_div, one_div, log_inv, log_inv, log_div hμ'_pos.ne' hμ0.ne']
    ring
  have hcap : ∀ i ∉ S, prob (Winner Q {i}) - μ ≤ μ * Δ := by
    intro i hi
    have hmax := greedySet_step_max P (htk.trans hkn) hi
    have heq : μ * Δ = μ' - μ := by dsimp only [Δ]; field_simp [hμ0.ne']
    linarith only [hmax, heq]
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hR_nn : 0 ≤ R := by
    have h1 : 0 ≤ log (log (1 / prob P) + log (n : ℝ)) := log_nonneg hD_ge
    have h2 : 0 ≤ log (4 / (1 - δ)) := log_nonneg (by
      rw [one_le_div h1mδ]; linarith only [hδ0, hδ1])
    dsimp only [R]; linarith only [h1, h2]
  have hc_pos : 0 < c := div_pos h1mδ (by linarith only [hε0])
  have hstep_drop : (c / m) * (log (1 / μ) + log m - R) ≤ log (1 + Δ) := by
    let u := 2 * (log (1 / μ) + log m) / m
    have hu_le : u ≤ ε₀ := by
      dsimp only [u]
      rw [div_le_iff₀ hm_pos]
      have h1 : 2 * (log (1 / μ) + log m) ≤ 2 * (log (1 / prob P) + log (n : ℝ)) := by
        linarith only [hD_le, hlogm_le]
      have h2 : ε₀ * ((n - k : ℕ) : ℝ) ≤ ε₀ * m := mul_le_mul_of_nonneg_left hm_ge hε0.le
      linarith only [h1, hsmall, h2]
    have hu_nn : 0 ≤ u := div_nonneg (by linarith only [hD_pos, hlogm_nn]) hm_pos.le
    by_cases hcase : u ≤ Δ
    · have hlog1 : log (1 + u) ≤ log (1 + Δ) :=
        log_le_log (by linarith only [hu_nn]) (by linarith only [hcase])
      have hlog2 := log_one_add_ge_div hu_nn
      have hdiv : u / (1 + ε₀) ≤ u / (1 + u) :=
        div_le_div_of_nonneg_left hu_nn (by linarith only [hu_nn]) (by linarith only [hu_le])
      have hbig : (c / m) * (log (1 / μ) + log m - R) ≤ u / (1 + ε₀) := by
        have hrew : u / (1 + ε₀) = ((2 / (1 + ε₀)) / m) * (log (1 / μ) + log m) := by
          dsimp only [u]; ring
        rw [hrew]
        have hc2 : c / m ≤ (2 / (1 + ε₀)) / m := by
          apply div_le_div_of_nonneg_right _ hm_pos.le
          apply div_le_div_of_nonneg_right _ (by linarith only [hε0])
          linarith only [hδ0]
        have h1 : (c / m) * (log (1 / μ) + log m - R) ≤ (c / m) * (log (1 / μ) + log m) :=
          mul_le_mul_of_nonneg_left (by linarith only [hR_nn]) (div_nonneg hc_pos.le hm_pos.le)
        have h2 : (c / m) * (log (1 / μ) + log m) ≤
            ((2 / (1 + ε₀)) / m) * (log (1 / μ) + log m) :=
          mul_le_mul_of_nonneg_right hc2 (by linarith only [hD_pos, hlogm_nn])
        exact h1.trans h2
      linarith only [hlog1, hlog2, hdiv, hbig]
    · push Not at hcase
      by_cases hsign : log (1 / μ) + log m - R ≤ 0
      · have hlhs_np : (c / m) * (log (1 / μ) + log m - R) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc_pos.le hm_pos.le) hsign
        have hrhs_nn : 0 ≤ log (1 + Δ) := log_nonneg (by linarith only [hΔ_pos])
        linarith only [hlhs_np, hrhs_nn]
      · push Not at hsign
        have hfs := (falik_samorodnitsky_active hQmono hμ0 hμ1 S hdummy hΔ_pos hcap).2
        rw [hS_card] at hfs
        have hΔ_le_u : Δ ≤ u := hcase.le
        have hD_pos' : 0 < log (1 / prob P) + log (n : ℝ) := by linarith only [hD_ge]
        have hsq_le : m * Δ ^ 2 ≤ 4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m := by
          have h1 : Δ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hΔ_pos.le hΔ_le_u 2
          have h2 : m * u ^ 2 = 4 * (log (1 / μ) + log m) ^ 2 / m := by
            dsimp only [u]; field_simp [hm_pos.ne']; ring
          have h3 : (log (1 / μ) + log m) ^ 2 ≤ (log (1 / prob P) + log (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hD_pos, hlogm_nn])
              (by linarith only [hD_le, hlogm_le]) 2
          calc m * Δ ^ 2 ≤ m * u ^ 2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
            _ = 4 * (log (1 / μ) + log m) ^ 2 / m := h2
            _ ≤ 4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m := by
                apply div_le_div_of_nonneg_right _ hm_pos.le
                linarith only [h3]
        have h1mμ : 1 - δ ≤ 1 - μ := by linarith only [hμ_le]
        have hden_big_pos : 0 < 4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m :=
          div_pos (mul_pos (by norm_num) (sq_pos_of_pos hD_pos')) hm_pos
        have hnum_pos : 0 < (1 - δ) / (4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m) :=
          div_pos h1mδ hden_big_pos
        have hmΔ2_pos : 0 < m * Δ ^ 2 := mul_pos hm_pos (sq_pos_of_pos hΔ_pos)
        have hratio_le : (1 - δ) / (4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m) ≤
            (1 - μ) / (m * Δ ^ 2) := by
          calc (1 - δ) / (4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m)
              ≤ (1 - μ) / (4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m) :=
                div_le_div_of_nonneg_right h1mμ hden_big_pos.le
            _ ≤ (1 - μ) / (m * Δ ^ 2) :=
                div_le_div_of_nonneg_left (sub_pos.mpr hμ1).le hmΔ2_pos hsq_le
        have hlog_ge := log_le_log hnum_pos hratio_le
        have hlog_simp : log ((1 - δ) / (4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m)) =
            log m - R := by
          dsimp only [R]
          have h4δ_pos : 0 < 4 / (1 - δ) := div_pos (by norm_num) h1mδ
          have hrew : (1 - δ) / (4 * (log (1 / prob P) + log (n : ℝ)) ^ 2 / m) =
              m / ((log (1 / prob P) + log (n : ℝ)) ^ 2 * (4 / (1 - δ))) := by
            field_simp [h1mδ.ne', hD_pos'.ne', hm_pos.ne']
          rw [hrew, log_div hm_pos.ne' (mul_pos (sq_pos_of_pos hD_pos') h4δ_pos).ne',
            log_mul (sq_pos_of_pos hD_pos').ne' h4δ_pos.ne', log_pow]
          ring
        rw [hlog_simp] at hlog_ge
        have hmΔ_ge : (1 - δ) * (log (1 / μ) + log m - R) ≤ m * Δ := by
          have h1 : (1 - δ) * (log (1 / μ) + log m - R) ≤
              (1 - μ) * (log (1 / μ) + log m - R) :=
            mul_le_mul_of_nonneg_right h1mμ hsign.le
          have h2 : (1 - μ) * (log (1 / μ) + log m - R) ≤
              (1 - μ) * (2 + log (1 / μ) + log ((1 - μ) / (m * Δ ^ 2))) := by
            apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr hμ1).le
            linarith only [hlog_ge]
          exact (h1.trans h2).trans hfs
        have hlogΔ : Δ / (1 + ε₀) ≤ log (1 + Δ) := by
          have h1 := log_one_add_ge_div hΔ_pos.le
          have h2 : Δ / (1 + ε₀) ≤ Δ / (1 + Δ) :=
            div_le_div_of_nonneg_left hΔ_pos.le (by linarith only [hΔ_pos])
              (by linarith only [hΔ_le_u, hu_le])
          exact h2.trans h1
        have hfinal : (c / m) * (log (1 / μ) + log m - R) ≤ Δ / (1 + ε₀) := by
          have hdiv := div_le_div_of_nonneg_right hmΔ_ge
            (mul_pos (by linarith only [hε0] : 0 < 1 + ε₀) hm_pos).le
          have hl : (1 - δ) * (log (1 / μ) + log m - R) / ((1 + ε₀) * m) =
              (c / m) * (log (1 / μ) + log m - R) := by
            dsimp only [c]; field_simp [hm_pos.ne']
          have hr : m * Δ / ((1 + ε₀) * m) = Δ / (1 + ε₀) := by
            field_simp [hm_pos.ne']
          linarith only [hdiv, hl, hr]
        exact hfinal.trans hlogΔ
  have hlogm_dec : log ((n - (t + 1) : ℕ) : ℝ) ≤ log m := by
    apply log_le_log
    · exact_mod_cast (show 0 < n - (t + 1) by omega)
    · dsimp only [m]; exact_mod_cast (show n - (t + 1) ≤ n - t by omega)
  have hfinal_eq : log (1 / μ') ≤ log (1 / μ) - (c / m) * (log (1 / μ) + log m - R) := by
    linarith only [hdrop, hstep_drop]
  linarith only [hfinal_eq, hlogm_dec]
theorem greedy_coalition_boost {n k : ℕ} {P : V n → Prop} {δ ε₀ : ℝ}
    (hm : Monotone P) (hp0 : 0 < prob P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε₀) (hkn : k < n)
    (hsmall : 2 * (log (1 / prob P) + log (n : ℝ)) ≤ ε₀ * ((n - k : ℕ) : ℝ))
    (hD_ge : 1 ≤ log (1 / prob P) + log (n : ℝ))
    (hA0_nn : 0 ≤ log (1 / prob P) + log (n : ℝ) -
      (2 * log (log (1 / prob P) + log (n : ℝ)) + log (4 / (1 - δ)))) :
    let c := (1 - δ) / (1 + ε₀)
    let R := 2 * log (log (1 / prob P) + log (n : ℝ)) + log (4 / (1 - δ))
    δ < prob (Winner P (greedySet P k)) ∨
    log (1 / prob (Winner P (greedySet P k))) + log ((n - k : ℕ) : ℝ) - R ≤
      (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c *
        (log (1 / prob P) + log (n : ℝ) - R) := by
  intro c R
  by_cases hwin : δ < prob (Winner P (greedySet P k))
  · exact Or.inl hwin
  · right
    push Not at hwin
    let A : ℕ → ℝ := fun t ↦
      log (1 / prob (Winner P (greedySet P t))) + log ((n - t : ℕ) : ℝ) - R
    have hc_pos : 0 < c := div_pos (sub_pos.mpr hδ1) (by linarith)
    have hc_lt1 : c < 1 := by
      dsimp only [c]; rw [div_lt_one (by linarith)]; linarith
    have hprod_bound : ∀ t : ℕ, t ≤ k →
        A t ≤ A 0 * ∏ j ∈ range t, (1 - c / ((n - j : ℕ) : ℝ)) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht1
        have htk : t < k := ht1
        have hμ_le : prob (Winner P (greedySet P t)) ≤ δ :=
          (greedySet_prob_mono P htk.le).trans hwin
        have hstep := greedy_step_recurrence hm hp0 hδ0 hδ1 hε0 htk hkn hsmall hD_ge hμ_le
        have hm_ge1 : (1 : ℝ) ≤ ((n - t : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n - t by omega)
        have hfac_nn : 0 ≤ 1 - c / ((n - t : ℕ) : ℝ) := by
          have hcm : c / ((n - t : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          linarith
        rw [prod_range_succ]
        have hih := mul_le_mul_of_nonneg_left (ih htk.le) hfac_nn
        have hstep' : A (t + 1) ≤ (1 - c / ((n - t : ℕ) : ℝ)) * A t := hstep
        linarith [hstep'.trans hih]
    have hAk := hprod_bound k le_rfl
    have hA0_eq : A 0 = log (1 / prob P) + log (n : ℝ) - R := by
      simp [A, greedySet, greedyFrom, winner_empty]
    have hprod_le_exp : ∏ j ∈ range k, (1 - c / ((n - j : ℕ) : ℝ)) ≤
        exp (-c * ∑ j ∈ range k, (1 / ((n - j : ℕ) : ℝ))) := by
      rw [mul_sum, exp_sum]
      refine Finset.prod_le_prod ?_ ?_
      · intro j hj
        have hjk : j < k := mem_range.mp hj
        have hm_ge1 : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n - j by omega)
        have hcm : c / ((n - j : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith
      · intro j _
        have he := add_one_le_exp (-(c / ((n - j : ℕ) : ℝ)))
        have hrew : -c * (1 / ((n - j : ℕ) : ℝ)) = -(c / ((n - j : ℕ) : ℝ)) := by ring
        rw [hrew]
        linarith
    have hharm := harmonic_tail_ge_log hkn.le
    have hexp_le : exp (-c * ∑ j ∈ range k, (1 / ((n - j : ℕ) : ℝ))) ≤
        (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c := by
      have hpos1 : 0 < ((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1) := by positivity
      rw [rpow_def_of_pos hpos1]
      apply exp_le_exp.mpr
      have hinv : log (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) =
          -log (((n : ℝ) + 1) / ((n - k : ℕ) + 1 : ℝ)) := by
        rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity)]
        ring
      rw [hinv]
      have hmul := mul_le_mul_of_nonneg_left hharm hc_pos.le
      linarith
    have hprod_final := hprod_le_exp.trans hexp_le
    rw [hA0_eq] at hAk
    have hmul := mul_le_mul_of_nonneg_left hprod_final hA0_nn
    linarith only [hAk, hmul]
private lemma eventually_log_le_linear {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, log (n : ℝ) ≤ C * (n : ℝ) := by
  have hh := (log_power_small 1 (show (0 : ℝ) < 1 by norm_num)).eventually (gt_mem_nhds hC)
  filter_upwards [hh, eventually_gt_atTop 0] with n hn hnpos
  rw [rpow_one, rpow_one] at hn
  have hnpos' : (0 : ℝ) < n := by positivity
  exact (div_lt_iff₀ hnpos').mp hn |>.le
theorem greedy_reaches_delta {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ0 : 0 < β) (hβ : β < a / (1 - a)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, Monotone P → (n : ℝ) ^ (-β) < prob P →
        ∃ S : Finset (Fin n), S.card ≤ ⌊a * (n : ℝ)⌋₊ ∧ δ < prob (Winner P S) := by
  have h1ma : 0 < 1 - a := sub_pos.mpr ha1
  have hprod_lt1 : (1 - a) * (β + 1) < 1 := by
    have h := (lt_div_iff₀ h1ma).mp hβ
    linarith
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 - a) ^ t * (β + 1)) 1 :=
    (continuousAt_const_rpow h1ma.ne').mul continuousAt_const
  have hval1 : (1 - a) ^ (1 : ℝ) * (β + 1) < 1 := by simpa using hprod_lt1
  have hnhds := (hcont.eventually (gt_mem_nhds hval1))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr, hball⟩ := hnhds
  let η : ℝ := min (r / 2) (1 / 4)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let c : ℝ := 1 - η
  have hc_dist : dist c 1 < r := by
    rw [Real.dist_eq, show c - 1 = -η by dsimp only [c]; ring, abs_neg, abs_of_pos hη0]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hc_lt1 : (1 - a) ^ c * (β + 1) < 1 := hball hc_dist
  let δ : ℝ := η / (2 - η)
  have hδ0 : 0 < δ := div_pos hη0 (by linarith)
  have hδ1 : δ < 1 := by dsimp only [δ]; rw [div_lt_one (by linarith)]; linarith
  have hc_eq : (1 - δ) / (1 + δ) = c := by
    dsimp only [δ, c]
    field_simp [show (2 : ℝ) - η ≠ 0 by linarith]
    ring
  refine ⟨δ, hδ0, hδ1, ?_⟩
  let gap : ℝ := (1 - (1 - a) ^ c * (β + 1)) / 2
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  have hcont_base : ContinuousAt (fun x : ℝ ↦ x ^ c * (β + 1)) (1 - a) :=
    (continuousAt_rpow_const _ _ (Or.inl h1ma.ne')).mul continuousAt_const
  have hbase_nhds := hcont_base.eventually (gt_mem_nhds (show (1 - a) ^ c * (β + 1) < 1 - gap by
    dsimp only [gap]; linarith))
  rw [Metric.eventually_nhds_iff] at hbase_nhds
  obtain ⟨r₂, hr₂, hball₂⟩ := hbase_nhds
  have hlin := eventually_log_le_linear
    (show 0 < δ * (1 - a) / (4 * (β + 1)) by positivity)
  have hlog_big : ∀ᶠ n : ℕ in atTop,
      max (1 : ℝ) (4 * (log (4 / (1 - δ)) + log (2 / (1 - a)) + 1) / gap) ≤ log (n : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hll : ∀ᶠ n : ℕ in atTop,
      2 * log ((β + 1) * log (n : ℝ)) ≤ (gap / 4) * log (n : ℝ) := by
    have h1 : Tendsto (fun n : ℕ ↦ (β + 1) * log (n : ℝ)) atTop atTop :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    have h2 : ∀ᶠ x : ℝ in atTop, 2 * log x ≤ (gap / (4 * (β + 1))) * x := by
      let γ := gap / (4 * (β + 1))
      have hγ : 0 < γ := by positivity
      filter_upwards [eventually_gt_atTop ((4 / γ) ^ 2)] with x hx
      have hxpos : 0 < x := lt_trans (by positivity) hx
      have hsqrt : log x ≤ 2 * √x := by
        have h := log_le_sub_one_of_pos (sqrt_pos.mpr hxpos)
        rw [log_sqrt hxpos.le] at h
        linarith
      have hroot : 4 / γ < √x := by
        rw [lt_sqrt (by positivity)]
        exact hx
      have hmul : 4 * √x ≤ γ * x := by
        have h1' : 4 ≤ γ * √x := by
          have := (div_lt_iff₀ hγ).mp hroot
          linarith
        nlinarith [sq_sqrt hxpos.le, sqrt_nonneg x]
      linarith
    filter_upwards [h1.eventually h2] with n hn
    have he : gap / (4 * (β + 1)) * ((β + 1) * log (n : ℝ)) = (gap / 4) * log (n : ℝ) := by
      field_simp [show (β + 1) ≠ 0 by linarith]
    linarith
  have hbase_ev : ∀ᶠ n : ℕ in atTop,
      (((n - ⌊a * (n : ℝ)⌋₊ : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c * (β + 1) < 1 - gap := by
    filter_upwards [eventually_gt_atTop (⌈4 / r₂⌉₊ + ⌈2 / (1 - a)⌉₊ + 2)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hk_le : (⌊a * (n : ℝ)⌋₊ : ℝ) ≤ a * (n : ℝ) := Nat.floor_le (by positivity)
    have hk_gt : a * (n : ℝ) - 1 < (⌊a * (n : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor (a * (n : ℝ))
    have hk_lt_n : ⌊a * (n : ℝ)⌋₊ < n := by
      have : (⌊a * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) := hk_le.trans_lt (by nlinarith)
      exact_mod_cast this
    have hnk_cast : ((n - ⌊a * (n : ℝ)⌋₊ : ℕ) : ℝ) = (n : ℝ) - (⌊a * (n : ℝ)⌋₊ : ℝ) :=
      Nat.cast_sub hk_lt_n.le
    have hdiff : |(((n - ⌊a * (n : ℝ)⌋₊ : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) - (1 - a)| < r₂ := by
      rw [hnk_cast, abs_lt]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hrn : 4 / r₂ < (n : ℝ) := by
        have h1 : (⌈4 / r₂⌉₊ : ℝ) < (n : ℝ) := by exact_mod_cast (show ⌈4 / r₂⌉₊ < n by omega)
        exact (Nat.le_ceil _).trans_lt h1
      have h4 : 4 < r₂ * (n : ℝ) := by linarith only [(div_lt_iff₀ hr₂).mp hrn]
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn1]
        nlinarith only [hk_le, hk_gt, h4, ha0, ha1, hn_pos]
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn1]
        nlinarith only [hk_le, hk_gt, h4, ha0, ha1, hn_pos]
    exact hball₂ (by rwa [Real.dist_eq])
  filter_upwards [hlin, hlog_big, hll, hbase_ev,
    eventually_gt_atTop (⌈4 / (1 - a)⌉₊ + 2)] with n hlin_n hlog_n hll_n hbase_n hn_big
  intro P hm hprob
  let k := ⌊a * (n : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn_ge1 : 1 ≤ log (n : ℝ) := (le_max_left _ _).trans hlog_n
  have hlogn_pos : 0 < log (n : ℝ) := by linarith only [hlogn_ge1]
  have hk_le_real : (k : ℝ) ≤ a * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_lt_n : k < n := by
    have : (k : ℝ) < (n : ℝ) := hk_le_real.trans_lt (by nlinarith only [ha1, hn_pos])
    exact_mod_cast this
  have hnk_ge : ((1 - a) / 2) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk_lt_n.le]
    nlinarith only [hk_le_real, h1ma, hn_pos]
  have hp0 : 0 < prob P := lt_trans (rpow_pos_of_pos hn_pos _) hprob
  have hD0_lt : log (1 / prob P) < β * log (n : ℝ) := by
    have h := log_lt_log (rpow_pos_of_pos hn_pos _) hprob
    rw [log_rpow hn_pos] at h
    rw [one_div, log_inv]
    linarith only [h]
  have hD0_nn : 0 ≤ log (1 / prob P) := by
    rw [one_div, log_inv]
    have hle1 : prob P ≤ 1 := prob_le P
    have := log_nonpos hp0.le hle1
    linarith only [this]
  have hsmall : 2 * (log (1 / prob P) + log (n : ℝ)) ≤ δ * ((n - k : ℕ) : ℝ) := by
    have h1 : 2 * (log (1 / prob P) + log (n : ℝ)) ≤ 2 * ((β + 1) * log (n : ℝ)) := by
      linarith only [hD0_lt]
    have h2 : 2 * ((β + 1) * log (n : ℝ)) ≤ (δ * (1 - a) / 2) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlin_n (show 0 ≤ 2 * (β + 1) by linarith only [hβ0])
      have he : 2 * (β + 1) * (δ * (1 - a) / (4 * (β + 1)) * (n : ℝ)) =
          (δ * (1 - a) / 2) * (n : ℝ) := by
        field_simp [show (β + 1) ≠ 0 by linarith only [hβ0]]
        ring
      linarith only [hmul, he]
    have h3 : (δ * (1 - a) / 2) * (n : ℝ) ≤ δ * ((n - k : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hnk_ge hδ0.le
      linarith only [this]
    linarith only [h1, h2, h3]
  have hD_ge : 1 ≤ log (1 / prob P) + log (n : ℝ) := by linarith only [hD0_nn, hlogn_ge1]
  let R := 2 * log (log (1 / prob P) + log (n : ℝ)) + log (4 / (1 - δ))
  have hR_le : R ≤ (gap / 2) * log (n : ℝ) := by
    have h1 : log (log (1 / prob P) + log (n : ℝ)) ≤ log ((β + 1) * log (n : ℝ)) :=
      log_le_log (by linarith only [hD_ge]) (by linarith only [hD0_lt])
    have h2 : log (4 / (1 - δ)) ≤ (gap / 4) * log (n : ℝ) := by
      have hmax := (le_max_right _ _).trans hlog_n
      have hmul := (div_le_iff₀ hgap).mp hmax
      have hpos2 : 0 ≤ log (2 / (1 - a)) := log_nonneg (by rw [one_le_div h1ma]; linarith only [ha0, ha1])
      linarith only [hmul, hpos2]
    dsimp only [R]
    linarith only [h1, hll_n, h2]
  have hA0_nn : 0 ≤ log (1 / prob P) + log (n : ℝ) - R := by
    have hgap_le : gap ≤ 1 / 2 := by
      dsimp only [gap]
      have hpos' : 0 ≤ (1 - a) ^ c * (β + 1) :=
        mul_nonneg (rpow_nonneg h1ma.le c) (by linarith only [hβ0])
      linarith only [hpos']
    nlinarith only [hD0_nn, hR_le, hgap_le, hlogn_pos]
  have hboost := greedy_coalition_boost (k := k) hm hp0 hδ0 hδ1 hδ0 hk_lt_n hsmall hD_ge hA0_nn
  rw [hc_eq] at hboost
  refine ⟨greedySet P k, by rw [greedySet_card P k hk_lt_n.le], ?_⟩
  rcases hboost with hwin | hcontr
  · exact hwin
  · exfalso
    have hμk_le : prob (Winner P (greedySet P k)) ≤ 1 := prob_le _
    have hμk_pos : 0 < prob (Winner P (greedySet P k)) :=
      hp0.trans_le (by simpa [greedySet, greedyFrom, winner_empty] using greedySet_prob_mono P (Nat.zero_le k))
    have hDk_nn : 0 ≤ log (1 / prob (Winner P (greedySet P k))) := by
      rw [one_div, log_inv]
      linarith only [log_nonpos hμk_pos.le hμk_le]
    have hlog_nk : log (n : ℝ) - log (2 / (1 - a)) ≤ log ((n - k : ℕ) : ℝ) := by
      have hpos_left : 0 < ((1 - a) / 2) * (n : ℝ) := mul_pos (by linarith only [h1ma]) hn_pos
      have hle := log_le_log hpos_left hnk_ge
      rw [log_mul (by linarith only [h1ma]) hn_pos.ne',
        show (1 - a) / 2 = (2 / (1 - a))⁻¹ by field_simp [h1ma.ne'], log_inv] at hle
      linarith only [hle]
    have hrhs_le : (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c *
        (log (1 / prob P) + log (n : ℝ) - R) ≤ (1 - gap) * log (n : ℝ) := by
      have hR_nn : 0 ≤ R := by
        have h1 : 0 ≤ log (log (1 / prob P) + log (n : ℝ)) := log_nonneg hD_ge
        have h2 : 0 ≤ log (4 / (1 - δ)) := log_nonneg (by
          rw [one_le_div (sub_pos.mpr hδ1)]; linarith only [hδ0, hδ1])
        dsimp only [R]; linarith only [h1, h2]
      have hbase_nn : 0 ≤ (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c :=
        rpow_nonneg (div_nonneg (by positivity) (by positivity)) c
      have hA0_le : log (1 / prob P) + log (n : ℝ) - R ≤ (β + 1) * log (n : ℝ) := by
        linarith only [hD0_lt, hR_nn]
      calc (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c * (log (1 / prob P) + log (n : ℝ) - R)
          ≤ (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c * ((β + 1) * log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hA0_le hbase_nn
        _ = ((((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c * (β + 1)) * log (n : ℝ) := by ring
        _ ≤ (1 - gap) * log (n : ℝ) := mul_le_mul_of_nonneg_right hbase_n.le hlogn_pos.le
    have hlog2a : log (2 / (1 - a)) < (gap / 4) * log (n : ℝ) := by
      have hmax := (le_max_right _ _).trans hlog_n
      have hmul := (div_le_iff₀ hgap).mp hmax
      have hpos4 : 0 ≤ log (4 / (1 - δ)) := log_nonneg (by
        rw [one_le_div (sub_pos.mpr hδ1)]; linarith only [hδ0, hδ1])
      linarith only [hmul, hpos4]
    have hgl : 0 < gap * log (n : ℝ) := mul_pos hgap hlogn_pos
    change log (1 / prob (Winner P (greedySet P k))) + log ((n - k : ℕ) : ℝ) - R ≤
      (((n - k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ c * (log (1 / prob P) + log (n : ℝ) - R) at hcontr
    linarith only [hcontr, hDk_nn, hlog_nk, hR_le, hrhs_le, hlog2a, hgl]
theorem greedy_reaches_one_minus_eps {a β ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ0 : 0 < β) (hβ : β < a / (1 - a)) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, Monotone P → (n : ℝ) ^ (-β) < prob P →
      ∃ S : Finset (Fin n), S.card ≤ ⌊a * (n : ℝ)⌋₊ ∧ 1 - ε < prob (Winner P S) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ x / (1 - x)) a :=
    continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr ha1.ne')
  have hnhds := hcont.eventually (lt_mem_nhds hβ)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr, hball⟩ := hnhds
  let a₁ : ℝ := a - min (a / 2) (r / 2)
  have ha₁_lt_a : a₁ < a := by
    dsimp only [a₁]; linarith [lt_min (show 0 < a / 2 by positivity) (show 0 < r / 2 by positivity)]
  have ha₁_pos : 0 < a₁ := by
    dsimp only [a₁]; linarith [min_le_left (a / 2) (r / 2)]
  have ha₁_lt1 : a₁ < 1 := ha₁_lt_a.trans ha1
  have hβ₁ : β < a₁ / (1 - a₁) := by
    apply hball
    rw [Real.dist_eq, show a₁ - a = -min (a / 2) (r / 2) by dsimp only [a₁]; ring,
      abs_neg, abs_of_pos (lt_min (by positivity) (by positivity))]
    exact (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨δ, hδ0, hδ1, hphase1⟩ := greedy_reaches_delta ha₁_pos ha₁_lt1 hβ0 hβ₁
  let margin : ℝ := a - a₁
  have hmargin : 0 < margin := sub_pos.mpr ha₁_lt_a
  have h1ma : 0 < 1 - a := sub_pos.mpr ha1
  have hlog_big : ∀ᶠ n : ℕ in atTop,
      max (4 * log (4 / (ε * (1 - a)))) (8 / (δ * ε * margin)) ≤ log (n : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hll : ∀ᶠ n : ℕ in atTop,
      2 * log (2 * log (n : ℝ)) ≤ (1 / 4) * log (n : ℝ) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * log (n : ℝ)) atTop atTop :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    have h2 : ∀ᶠ x : ℝ in atTop, 2 * log x ≤ (1 / 8) * x := by
      filter_upwards [eventually_gt_atTop ((32 : ℝ) ^ 2)] with x hx
      have hxpos : 0 < x := lt_trans (by positivity) hx
      have hsqrt : log x ≤ 2 * √x := by
        have h := log_le_sub_one_of_pos (sqrt_pos.mpr hxpos)
        rw [log_sqrt hxpos.le] at h
        linarith
      have hroot : (32 : ℝ) < √x := by rw [lt_sqrt (by norm_num)]; exact hx
      nlinarith [sq_sqrt hxpos.le, sqrt_nonneg x]
    filter_upwards [h1.eventually h2] with n hn
    linarith
  filter_upwards [hphase1, hlog_big, hll,
    eventually_gt_atTop (⌈4 / margin⌉₊ + ⌈4 / (1 - a)⌉₊ + 4)] with n hp1 hlogn hlln hnbig
  intro P hm hprob
  obtain ⟨S₀, hS₀_card, hS₀_prob⟩ := hp1 P hm hprob
  let k_tot := ⌊a * (n : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk_le_real : (k_tot : ℝ) ≤ a * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_gt : a * (n : ℝ) - 1 < (k_tot : ℝ) := Nat.sub_one_lt_floor (a * (n : ℝ))
  have hS₀_le_real : (S₀.card : ℝ) ≤ a₁ * (n : ℝ) :=
    (Nat.cast_le.mpr hS₀_card).trans (Nat.floor_le (by positivity))
  have h4_margin : 4 < margin * (n : ℝ) := by
    have hmn : 4 / margin < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (show ⌈4 / margin⌉₊ < n by omega))
    linarith only [(div_lt_iff₀ hmargin).mp hmn]
  have hS₀_le_ktot : S₀.card ≤ k_tot := by
    have : (S₀.card : ℝ) < (k_tot : ℝ) := by
      dsimp only [margin] at h4_margin
      linarith only [hS₀_le_real, hk_gt, h4_margin]
    exact_mod_cast this.le
  have hsteps_ge : (margin / 2) * (n : ℝ) ≤ ((k_tot - S₀.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub hS₀_le_ktot]
    dsimp only [margin] at h4_margin ⊢
    linarith only [hS₀_le_real, hk_gt, h4_margin]
  have hktot_lt_n : k_tot < n := by
    have : (k_tot : ℝ) < (n : ℝ) := hk_le_real.trans_lt (by nlinarith only [ha1, hn_pos])
    exact_mod_cast this
  let r_steps := k_tot - S₀.card
  refine ⟨greedyFrom P S₀ r_steps, ?_, ?_⟩
  · rw [greedyFrom_card P S₀ r_steps (by omega)]
    omega
  · by_contra hle
    push Not at hle
    have hlogn_pos : 0 < log (n : ℝ) := by
      have h8 := (le_max_right _ _).trans hlogn
      have : (0 : ℝ) < 8 / (δ * ε * margin) := by positivity
      linarith only [h8, this]
    have hstep_inc : ∀ t : ℕ, t < r_steps →
        prob (Winner P (greedyFrom P S₀ t)) + (δ * ε / 2) * (log (n : ℝ) / (n : ℝ)) ≤
          prob (Winner P (greedyFrom P S₀ (t + 1))) := by
      intro t ht
      let S := greedyFrom P S₀ t
      let Q := Winner P S
      let μ := prob Q
      let μ' := prob (Winner P (greedyFrom P S₀ (t + 1)))
      have hS_card : S.card = S₀.card + t := greedyFrom_card P S₀ t (by omega)
      have hQmono : Monotone Q := winner_mono hm S
      have hμ_gt_δ : δ < μ := hS₀_prob.trans_le (greedyFrom_prob_mono P S₀ (Nat.zero_le t))
      have hμ_pos : 0 < μ := hδ0.trans hμ_gt_δ
      have hμ_le : μ ≤ 1 - ε := (greedyFrom_prob_mono P S₀ ht.le).trans hle
      have hμ_lt1 : μ < 1 := by linarith only [hμ_le, hε0]
      have hdummy : ∀ i ∈ S, prob (Winner Q {i}) = μ := by
        intro i hi
        have hjoin : Winner Q {i} = Q := by
          dsimp only [Q]; rw [winner_join]; congr 1; ext x; simp [hi]
        rw [hjoin]
      have hmax : ∀ j ∉ S, prob (Winner Q {j}) ≤ μ' := fun j hj ↦
        greedyFrom_step_max P S₀ (by omega) hj
      have hμ'_gt : μ < μ' := by
        have hB := gainSum_pos hQmono hμ_pos hμ_lt1
        obtain ⟨j, _, hj_pos⟩ : ∃ i ∈ (univ : Finset (Fin n)),
            0 < (prob (Winner Q {i}) - μ) / μ := by
          by_contra hall
          push Not at hall
          have hle' : gainSum Q ≤ 0 := sum_nonpos hall
          linarith only [hB, hle']
        have hj_notS : j ∉ S := by
          intro hjS; rw [hdummy j hjS, sub_self, zero_div] at hj_pos; linarith only [hj_pos]
        have hj_gt : μ < prob (Winner Q {j}) := by
          have h := mul_pos hj_pos hμ_pos
          rw [div_mul_cancel₀ _ hμ_pos.ne'] at h; linarith only [h]
        exact hj_gt.trans_le (hmax j hj_notS)
      let Δ := (μ' - μ) / μ
      have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hμ'_gt) hμ_pos
      have hcap : ∀ i ∉ S, prob (Winner Q {i}) - μ ≤ μ * Δ := by
        intro i hi
        have heq : μ * Δ = μ' - μ := by dsimp only [Δ]; field_simp [hμ_pos.ne']
        linarith only [hmax i hi, heq]
      let m : ℝ := (n - S.card : ℕ)
      have hm_ge : (1 - a) * (n : ℝ) ≤ m := by
        dsimp only [m]
        rw [hS_card, Nat.cast_sub (by omega)]
        have : ((S₀.card + t : ℕ) : ℝ) ≤ (k_tot : ℝ) := by
          exact_mod_cast (show S₀.card + t ≤ k_tot by omega)
        linarith only [this, hk_le_real]
      have hm_le_n : m ≤ (n : ℝ) := by
        dsimp only [m]; exact_mod_cast (show n - S.card ≤ n by omega)
      have hm_pos : 0 < m := lt_of_lt_of_le (mul_pos h1ma hn_pos) hm_ge
      have hΔ_ge : (ε / 2) * (log (n : ℝ) / m) ≤ Δ := by
        let u := 2 * log (n : ℝ) / m
        by_cases hcase : u ≤ Δ
        · have h1 : (ε / 2) * (log (n : ℝ) / m) ≤ u := by
            have hu_eq : u = 2 * (log (n : ℝ) / m) := by dsimp only [u]; ring
            rw [hu_eq]
            exact mul_le_mul_of_nonneg_right (by linarith only [hε1])
              (div_nonneg hlogn_pos.le hm_pos.le)
          exact h1.trans hcase
        · push Not at hcase
          have hfs := (falik_samorodnitsky_active hQmono hμ_pos hμ_lt1 S hdummy hΔ_pos hcap).2
          have hsq : m * Δ ^ 2 ≤ 4 * log (n : ℝ) ^ 2 / m := by
            have h1 : Δ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hΔ_pos.le hcase.le 2
            have h2 : m * u ^ 2 = 4 * log (n : ℝ) ^ 2 / m := by
              dsimp only [u]; field_simp [hm_pos.ne']; ring
            exact (mul_le_mul_of_nonneg_left h1 hm_pos.le).trans_eq h2
          have hD_nn : 0 ≤ log (1 / μ) := (log_pos ((one_lt_div hμ_pos).mpr hμ_lt1)).le
          have h4log2_pos : 0 < 4 * log (n : ℝ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hlogn_pos)
          have h4log2m_pos : 0 < 4 * log (n : ℝ) ^ 2 / m := div_pos h4log2_pos hm_pos
          have hmΔ2_pos : 0 < m * Δ ^ 2 := mul_pos hm_pos (sq_pos_of_pos hΔ_pos)
          have hratio : ε * (1 - a) * (n : ℝ) / (4 * log (n : ℝ) ^ 2) ≤
              (1 - μ) / (m * Δ ^ 2) := by
            calc ε * (1 - a) * (n : ℝ) / (4 * log (n : ℝ) ^ 2)
                ≤ ε * m / (4 * log (n : ℝ) ^ 2) := by
                  apply div_le_div_of_nonneg_right _ h4log2_pos.le
                  have := mul_le_mul_of_nonneg_left hm_ge hε0.le
                  linarith only [this]
              _ = ε / (4 * log (n : ℝ) ^ 2 / m) := by field_simp [hm_pos.ne', hlogn_pos.ne']
              _ ≤ (1 - μ) / (4 * log (n : ℝ) ^ 2 / m) :=
                  div_le_div_of_nonneg_right (by linarith only [hμ_le]) h4log2m_pos.le
              _ ≤ (1 - μ) / (m * Δ ^ 2) :=
                  div_le_div_of_nonneg_left (sub_pos.mpr hμ_lt1).le hmΔ2_pos hsq
          have hlog_ge := log_le_log (div_pos (mul_pos (mul_pos hε0 h1ma) hn_pos) h4log2_pos) hratio
          have hlog_rew : log (ε * (1 - a) * (n : ℝ) / (4 * log (n : ℝ) ^ 2)) =
              log (n : ℝ) - 2 * log (2 * log (n : ℝ)) - log (4 / (ε * (1 - a))) + 2 * log 2 := by
            have h2log_pos : 0 < 2 * log (n : ℝ) := mul_pos (by norm_num) hlogn_pos
            have h4ε_pos : 0 < 4 / (ε * (1 - a)) := div_pos (by norm_num) (mul_pos hε0 h1ma)
            have he : ε * (1 - a) * (n : ℝ) / (4 * log (n : ℝ) ^ 2) =
                ((n : ℝ) * 4) / ((2 * log (n : ℝ)) ^ 2 * (4 / (ε * (1 - a)))) := by
              field_simp [hε0.ne', h1ma.ne', hlogn_pos.ne']
              ring
            rw [he, log_div (mul_pos hn_pos (by norm_num)).ne'
                (mul_pos (sq_pos_of_pos h2log_pos) h4ε_pos).ne',
              log_mul hn_pos.ne' (by norm_num),
              log_mul (sq_pos_of_pos h2log_pos).ne' h4ε_pos.ne', log_pow,
              show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
            ring
          rw [hlog_rew] at hlog_ge
          have hlog4_le : log (4 / (ε * (1 - a))) ≤ (1 / 4) * log (n : ℝ) := by
            have := (le_max_left _ _).trans hlogn
            linarith only [this]
          have hlog2_nn : 0 ≤ log 2 := (log_pos (by norm_num)).le
          have hinner : (1 / 2) * log (n : ℝ) ≤
              2 + log (1 / μ) + log ((1 - μ) / (m * Δ ^ 2)) := by
            linarith only [hlog_ge, hlln, hlog4_le, hlog2_nn, hD_nn]
          have hmΔ : ε * ((1 / 2) * log (n : ℝ)) ≤ m * Δ := by
            have h1 : ε * ((1 / 2) * log (n : ℝ)) ≤ (1 - μ) * ((1 / 2) * log (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith only [hμ_le]) (by linarith only [hlogn_pos])
            have h2 : (1 - μ) * ((1 / 2) * log (n : ℝ)) ≤
                (1 - μ) * (2 + log (1 / μ) + log ((1 - μ) / (m * Δ ^ 2))) :=
              mul_le_mul_of_nonneg_left hinner (sub_pos.mpr hμ_lt1).le
            exact (h1.trans h2).trans hfs
          rw [mul_div_assoc', div_le_iff₀ hm_pos]
          linarith only [hmΔ]
      have hinc1 : (δ * ε / 2) * (log (n : ℝ) / (n : ℝ)) ≤ μ * Δ := by
        have h1 : log (n : ℝ) / (n : ℝ) ≤ log (n : ℝ) / m :=
          div_le_div_of_nonneg_left hlogn_pos.le hm_pos hm_le_n
        have h2 : (ε / 2) * (log (n : ℝ) / (n : ℝ)) ≤ Δ :=
          (mul_le_mul_of_nonneg_left h1 (by linarith only [hε0])).trans hΔ_ge
        have h3 := mul_le_mul_of_nonneg_right hμ_gt_δ.le
          (mul_nonneg (by linarith only [hε0]) (div_nonneg hlogn_pos.le hn_pos.le))
        have h4 := mul_le_mul_of_nonneg_left h2 hμ_pos.le
        linarith only [h3, h4]
      have heq : μ' = μ + μ * Δ := by dsimp only [Δ]; field_simp [hμ_pos.ne']; ring
      linarith only [hinc1, heq]
    have hlinear : ∀ t : ℕ, t ≤ r_steps →
        prob (Winner P (greedyFrom P S₀ 0)) + (t : ℝ) * ((δ * ε / 2) * (log (n : ℝ) / (n : ℝ))) ≤
          prob (Winner P (greedyFrom P S₀ t)) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have h1 := ih (Nat.le_of_succ_le ht)
        have h2 := hstep_inc t ht
        push_cast
        linarith only [h1, h2]
    have hfinal := hlinear r_steps le_rfl
    have hG0_nn : 0 ≤ prob (Winner P (greedyFrom P S₀ 0)) := prob_nn _
    have hGr_le1 : prob (Winner P (greedyFrom P S₀ r_steps)) ≤ 1 := prob_le _
    have h8 := (le_max_right _ _).trans hlogn
    have hprod_big : 2 ≤ (r_steps : ℝ) * ((δ * ε / 2) * (log (n : ℝ) / (n : ℝ))) := by
      have h1 : (margin / 2) * (n : ℝ) * ((δ * ε / 2) * (log (n : ℝ) / (n : ℝ))) ≤
          (r_steps : ℝ) * ((δ * ε / 2) * (log (n : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hsteps_ge
          (mul_nonneg (by positivity) (div_nonneg hlogn_pos.le hn_pos.le))
      have h2 : (margin / 2) * (n : ℝ) * ((δ * ε / 2) * (log (n : ℝ) / (n : ℝ))) =
          (δ * ε * margin / 4) * log (n : ℝ) := by
        field_simp [hn_pos.ne']
        ring
      have h3 : 2 ≤ (δ * ε * margin / 4) * log (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ δ * ε * margin / 4)
        have he : (δ * ε * margin / 4) * (8 / (δ * ε * margin)) = 2 := by
          field_simp [hδ0.ne', hε0.ne', hmargin.ne']
          ring
        linarith only [hmul, he]
      linarith only [h1, h2, h3]
    linarith only [hfinal, hG0_nn, hGr_le1, hprod_big]
end P358.Rate
end
end

-- P358Proof.RateSparseLimit
section
noncomputable section
namespace P358.SparseLimit
open Real Filter Finset P358.Reduction P358.Rate OMA.S_bourgain_p358
def FixedStep (F : ∀ {n : ℕ}, (V n → Prop) → ℕ → ℝ) : Prop :=
  ∀ c β b : ℝ, 0 < c → 0 < β → 0 < b → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop,
    Monotone P → 0 < prob P →
    c * log n ≤ log (1 / prob P) → log (1 / prob P) ≤ β * log n →
    gainSum P ≤ b * log n →
    (∀ T : Finset (Fin n), (T.card : ℝ) ≤ √(n : ℝ) →
      prob (Winner P T) / prob P ≤ exp 1) →
    0 ≤ F P 0 ∧ F P j ≤ gainSum P ∧
      SparseScales.Step (log (1 / prob P)) (SparseDyadic.slope P j)
        (SparseDyadic.slope P (j+1)) (F P j) (F P (j+1)) (log (1 / prob P) / 8)
theorem too_many_steps {n J : ℕ} {P : V n → Prop} {c b : ℝ} {F : ℕ → ℝ}
    (hc : 0 < c) (hb : 0 < b) (hJ : 100 * b / c < J) (hn : 0 < log n)
    (hp : 0 < prob P) (hD : 4 ≤ log (1 / prob P)) (hlo : c * log n ≤ log (1 / prob P))
    (hB : gainSum P ≤ b * log n)
    (hsteps : ∀ j ∈ range (J+1), 0 ≤ F 0 ∧ F j ≤ gainSum P ∧
      SparseScales.Step (log (1 / prob P)) (SparseDyadic.slope P j)
        (SparseDyadic.slope P (j+1)) (F j) (F (j+1)) (log (1 / prob P) / 8)) : False := by
  have hend := hsteps J (mem_range.mpr (Nat.lt_succ_self J))
  have h₀ : 0 ≤ SparseDyadic.slope P 0 := by
    rw [SparseDyadic.slope_zero hp]
    exact le_trans (by norm_num) hD
  have hQ : SparseDyadic.slope P J ≤ log 2 * gainSum P := SparseDyadic.slope_bound hp J
  have hsum := SparseScales.add_scales (err := fun _ ↦ log (1 / prob P) / 8)
    h₀ hend.1 hQ hend.2.1
    (fun j hj ↦ (hsteps j (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)))).2.2)
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have hL : 0 < log 2 := log_pos (by norm_num)
  have hL' : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcost : (4 * log 2 + 8) * gainSum P ≤ 12 * (b * log n) :=
    (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 4 * log 2 + 8)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hL']) (by positivity))
  have hscale := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hJ) hn
  have hJ' : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
  linarith only [hsum, hcost, hscale, mul_le_mul_of_nonneg_right hlo hJ',
    mul_le_mul_of_nonneg_right hD hJ', mul_pos hb hn]
private lemma sparse_scale {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, Reduction.slope b n * √(n : ℝ) ≤ 1 := by
  have ht := (log_power_small 1 (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (10 * b) by positivity))
  filter_upwards [ht, eventually_gt_atTop 0] with n h hn
  have hn' : 0 < (n : ℝ) := by positivity
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at h
  have hh := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h
  unfold Reduction.slope
  rw [div_mul_eq_mul_div, div_le_iff₀ hn', one_mul]
  calc
    _ ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hh])
      (sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hn'.le
private lemma sparse_gain_cap {n : ℕ} {P : V n → Prop} {b : ℝ} (hn : 0 < n)
    (hp : 0 < prob P) (hc : Controlled P (Reduction.slope b n))
    (hs : 0 ≤ Reduction.slope b n) (hu : Reduction.slope b n * √(n : ℝ) ≤ 1) :
    gainSum P ≤ 10 * b * log n * exp 1 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hroot : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hle : Reduction.slope b n ≤ 1 := (le_mul_of_one_le_right hs hroot).trans hu
  have hp' : 0 < prob (Winner P ∅) := by rwa [winner_empty]
  have hc' : Controlled (Winner P ∅) (Reduction.slope b n) := by rwa [winner_empty]
  calc
    gainSum P ≤ Reduction.slope b n * n * exp (Reduction.slope b n) := by
      simpa only [winner_empty, card_empty, Nat.cast_zero, sub_zero] using remaining_gains hp' hc'
    _ ≤ Reduction.slope b n * n * exp 1 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hle)
      (mul_nonneg hs hn'.le)
    _ = _ := by rw [Reduction.slope, div_mul_cancel₀ _ hn'.ne']
private lemma sparse_rarity :
    ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, Monotone P → 0 < prob P →
      (∀ T : Finset (Fin n), T.card ≤ n / 20 → prob (Winner P T) ≤ 1 / 2) →
      (1 / 20 : ℝ) * log n ≤ log (1 / prob P) := by
  have hboost := greedy_reaches_one_minus_eps (a := 1 / 20) (β := 1 / 20) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hboost, eventually_gt_atTop 0] with n h hn P hm hp hsmall
  have hn' : 0 < (n : ℝ) := by positivity
  have hu : prob P ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    by_contra! hlt
    obtain ⟨T, hT, hw⟩ := h P hm hlt
    have hfloor : ⌊(1 / 20 : ℝ) * (n : ℝ)⌋₊ = n / 20 := by
      rw [one_div, inv_mul_eq_div]
      exact Nat.floor_div_eq_div (K := ℝ) n 20
    rw [hfloor] at hT
    linarith only [hw, hsmall T hT]
  have hh := log_le_log hp hu
  rw [Real.log_rpow hn'] at hh
  rw [one_div (prob P), log_inv]
  linarith only [hh]
theorem no_p358 (F : ∀ {n : ℕ}, (V n → Prop) → ℕ → ℝ) (h : FixedStep @F) :
    ¬ LowDensityNoInfluentialCoalition := by
  intro hex
  obtain ⟨β, hβ, Q, hm, hd, hsmall, _⟩ := stable_family hex
  let b := 10 * (2 * β) * exp 1
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (100 * b / (1 / 20))
  have hsteps := (eventually_all_finset (range (J+1))).mpr
    (fun j _ ↦ h (1 / 20) β b (by norm_num) hβ hb j)
  have hfalse : ∀ᶠ _n : ℕ in atTop, False := by
    filter_upwards [hd, hsmall (1 / 2) (by norm_num), sparse_rarity, hsteps,
      sparse_scale (show 0 < 2 * β by positivity), eventually_gt_atTop 0,
      eventually_log.eventually (eventually_ge_atTop 80)]
      with n hden hres hr hall hu hn hlog
    have hn' : 0 < (n : ℝ) := by positivity
    have hp := (Real.rpow_pos_of_pos hn' (-β)).trans hden.1
    have hlo := hr (Q n) (hm n) hp hres
    have hhi : log (1 / prob (Q n)) ≤ β * log n := by
      have hh := log_le_log (Real.rpow_pos_of_pos hn' (-β)) hden.1.le
      rw [Real.log_rpow hn'] at hh
      rw [one_div, log_inv]
      linarith only [hh]
    have hlog' : 0 < log n := by linarith only [hlog]
    have hs : 0 ≤ Reduction.slope (2 * β) n := by unfold Reduction.slope; positivity
    have hcap : gainSum (Q n) ≤ b * log n := by
      unfold b
      exact (sparse_gain_cap hn hp hden.2 hs hu).trans_eq (by ring)
    refine too_many_steps (F := F (Q n)) (by norm_num) hb hJ hlog' hp
      (by linarith only [hlog, hlo]) hlo hcap ?_
    intro j hj
    refine hall j hj (Q n) (hm n) hp hlo hhi hcap ?_
    intro T hT
    rw [div_le_iff₀ hp, mul_comm (exp 1)]
    exact (hden.2 T).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hT hs).trans hu)) hp.le)
  exact hfalse.exists.choose_spec
end P358.SparseLimit
end
end

-- P358Proof.RateSparseLimitParams
section
noncomputable section
namespace P358.SparseLimit
open Real Filter
private lemma linear_exp {A ρ N : ℝ} (hρ : 0 < ρ) (hN : 1 ≤ N)
    (h : 2 * (A + 2) / ρ ^ 2 ≤ N) : A * N + 2 ≤ exp (ρ * N) := by
  have hn : 0 ≤ N := by linarith only [hN]
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp h) hn
  have hx := mul_nonneg hρ.le hn
  linarith only [hm, hN, hx, quadratic_le_exp_of_nonneg hx]
private lemma list_bounds {ρ N c D h : ℝ} {K k : ℕ}
    (hρ : 0 < ρ) (hN : 0 ≤ N) (hh : 0 < h) (hlo : c * N ≤ D)
    (hr : ((k : ℝ) + 1) * ρ ≤ min (1 / 4) (h * c / 1000))
    (hK : (K : ℝ) + 1 ≤ exp (ρ * N)) :
    (K : ℝ) ≤ exp (N / 4) ∧ ((K : ℝ) + 1)^k ≤ exp (N / 4) ∧
      log (((K : ℝ) + 1)^k + 1) ≤ 1 + h * D / 1000 := by
  have hr₁ := mul_le_mul_of_nonneg_right (hr.trans (min_le_left _ _)) hN
  have hr₂ := mul_le_mul_of_nonneg_right (hr.trans (min_le_right _ _)) hN
  have hρN := mul_nonneg hρ.le hN
  have hkρN := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hρN
  have hm : ((K : ℝ) + 1)^k ≤ exp (k * (ρ * N)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hK k
  refine ⟨le_trans (le_trans (le_add_of_nonneg_right zero_le_one) hK)
    (exp_le_exp.mpr (by linarith only [hr₁, hkρN])),
    hm.trans (exp_le_exp.mpr (by linarith only [hr₁, hρN])), ?_⟩
  have hm₁ : 1 ≤ ((K : ℝ) + 1)^k := one_le_pow₀ (by simp)
  have ht : log (((K : ℝ) + 1)^k + 1) ≤ log (2 * exp (k * (ρ * N))) :=
    log_le_log (by positivity) (by linarith only [hm, hm₁])
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at ht
  linarith only [ht, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), hr₂, hρN,
    mul_le_mul_of_nonneg_left hlo hh.le]
private lemma small_tail {N D r β m : ℝ} {k : ℕ}
    (hN : 200 ≤ N) (hD : D ≤ β * N) (hk : 4 * (β + 2) ≤ k * r)
    (hm : m ≤ exp (N / 4)) :
    m * √((exp (-N / 4) ^ k) ^ r * exp D) ≤ 1 / 100 := by
  have hn : 0 ≤ N := by linarith only [hN]
  have hs : √((exp (-N / 4) ^ k) ^ r * exp D) ≤ exp (-N) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(exp_pos _).le, ?_⟩
    rw [← exp_nat_mul, ← exp_mul, ← exp_add, sq, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hk hn, hD]
  refine (mul_le_mul hm hs (sqrt_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, show N / 4 + -N = -(3 * N / 4) by ring, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hN, add_one_le_exp (3 * N / 4)])
private lemma combine {h η D B x y m : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hD : 1 ≤ D)
    (hlarge : 1000 ≤ h * D) (hm : log (m + 1) ≤ 1 + h * D / 1000)
    (hη : η * B ≤ D / 100) (hx : x ≤ 1 / 100) (hy : y ≤ 1 / 100) :
    3 * log (m + 1) + h * η * B + h / (2 - h) * (D - 1) * (x + y) ≤ h * (D / 8) := by
  have hr : h / (2 - h) ≤ h := div_le_self hh.le (by linarith only [hh'])
  have ha : 0 ≤ h / (2 - h) * (D - 1) :=
    mul_nonneg (div_nonneg hh.le (by linarith only [hh'])) (sub_nonneg.mpr hD)
  have hb : h / (2 - h) * (D - 1) ≤ h * D :=
    mul_le_mul hr (by linarith) (sub_nonneg.mpr hD) hh.le
  linarith only [hlarge, hm, mul_le_mul_of_nonneg_left hη hh.le,
    mul_le_mul_of_nonneg_left (add_le_add hx hy) ha, hb]
theorem params (c β b h : ℝ) (hc : 0 < c) (hβ : 0 < β) (hb : 0 < b)
    (hh : 0 < h) (hh' : h ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ D B : ℝ,
      c * log n ≤ D → D ≤ β * log n → 0 ≤ B → B ≤ b * log n →
      ∃ (η τ : ℝ) (K k : ℕ),
        0 < η ∧ 0 < τ ∧ τ < 1 ∧ 0 < K ∧ (K : ℝ) ≤ τ * √(n : ℝ) ∧ 1 ≤ D ∧
        (let m := ((K : ℝ) + 1)^k
         let a := h / (2 - h) * (D - 1)
         3 * log (m + 1) + h * η * B +
           a * (3 * B / (η * K) + m * √((τ^k)^(h / (2 - h) : ℝ) * exp D)) ≤
           h * (D / 8)) := by
  let η := c / (100 * b)
  have heta : 0 < η := by unfold η; positivity
  let A := 300 * b / η
  have hA : 0 < A := by unfold A; positivity
  have hr : 0 < h / (2 - h) := div_pos hh (by linarith only [hh'])
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * (β + 1) / (h / (2 - h)))
  have hk' : 4 * (β + 2) ≤ k * (h / (2 - h)) := by
    linarith only [hβ, (div_lt_iff₀ hr).mp hk]
  let ρ := min (1 / 4) (h * c / 1000) / ((k : ℝ) + 1)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hrho : ((k : ℝ) + 1) * ρ ≤ min (1 / 4) (h * c / 1000) := by
    exact le_of_eq (by unfold ρ; field_simp)
  filter_upwards [eventually_gt_atTop 0, eventually_log.eventually (eventually_ge_atTop 200),
    eventually_log.eventually (eventually_ge_atTop (1000 / (h * c))),
    eventually_log.eventually (eventually_ge_atTop (2 * (A + 2) / ρ ^ 2))]
    with n hn hN hin hlim D B hlo hhi _hB hB
  have hn' : 0 < (n : ℝ) := by positivity
  have hlog : 0 < log n := by linarith only [hN]
  have hbig := (div_le_iff₀ (mul_pos hh hc)).mp hin
  have hlarge : 1000 ≤ h * D := by
    linarith only [hbig, mul_le_mul_of_nonneg_left hlo hh.le]
  have hD : 1 ≤ D := by
    linarith only [hlarge, mul_le_of_le_one_left ((mul_pos hc hlog).le.trans hlo) hh']
  let K := ⌈A * log n⌉₊
  have hK : 0 < K := Nat.ceil_pos.mpr (mul_pos hA hlog)
  have hKu : (K : ℝ) + 1 ≤ exp (ρ * log n) := by
    refine le_trans ?_ (linear_exp hρ (by linarith only [hN]) hlim)
    unfold K
    linarith only [Nat.ceil_lt_add_one (mul_pos hA hlog).le]
  obtain ⟨hsize, hm, hcost⟩ := list_bounds hρ hlog.le hh hlo hrho hKu
  refine ⟨η, exp (-log n / 4), K, k, heta, exp_pos _, exp_lt_one_iff.mpr
    (by linarith only [hlog]), hK, ?_, hD, ?_⟩
  · rw [sqrt_eq_rpow, rpow_def_of_pos hn', ← exp_add]
    exact hsize.trans_eq (by congr 1; ring)
  · apply combine hh hh' hD hlarge hcost
    · have he : η * b = c / 100 := by unfold η; field_simp
      have he' := mul_le_mul_of_nonneg_left hB heta.le
      rw [← mul_assoc, he] at he'
      linarith only [he', hlo]
    · have hl : 300 * b / η * log n ≤ (K : ℝ) := Nat.le_ceil _
      rw [div_mul_eq_mul_div, div_le_iff₀ heta] at hl
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hB, hl]
    · exact small_tail hN hhi hk' hm
end P358.SparseLimit
end
end

-- P358Proof.RateSparseSign
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ}
def bias (w : Finset (V n)) (s : Finset (Fin n)) (x : V n) (i : Fin n) : ℝ :=
  (∑ y ∈ cell w (insert i s) x, if y i then (1:ℝ) else -1) / count w (insert i s) x
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseBiasCore
section
noncomputable section
namespace P358.SparseDyadic
open Finset
open scoped Classical
variable {n : ℕ}
def bar (w : Finset (V n)) (j : ℕ) (x : V n) (i : Fin n) : ℝ :=
  ∑ s : Finset (Fin n), maskWeight ((1/2)^j) univ s * bias w s x i
def energy (w : Finset (V n)) (j : ℕ) : ℝ :=
  ∑ z, joint w j z * ∑ i, (bias w z.1 z.2 i)^2
theorem energy_nonneg (w : Finset (V n)) (j : ℕ) : 0 ≤ energy w j :=
  sum_nonneg fun z _ ↦ mul_nonneg (joint_nonneg _ _ z)
    (sum_nonneg fun _ _ ↦ sq_nonneg _)
namespace Bias
def avg (h : ℝ) (s : Finset (Fin n)) (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, maskWeight h s t * f t
lemma univ_avg (h : ℝ) (f : Finset (Fin n) → ℝ) :
    avg h univ f = ∑ t, maskWeight h univ t * f t := by
  have he : (univ : Finset (Fin n)).powerset = univ := by ext; simp
  rw [avg, he]
lemma bar_eq (w : Finset (V n)) (j : ℕ) (x : V n) (i : Fin n) :
    bar w j x i = avg ((1/2)^j) univ (fun s ↦ bias w s x i) :=
  (univ_avg _ _).symm
lemma joint_eq (w : Finset (V n)) (j : ℕ) (f : Atom n → ℝ) :
    ∑ z, joint w j z * f z =
      avg ((1/2)^j) univ (fun s ↦ ∑ x ∈ w, f (s,x)) / w.card := by
  rw [Fintype.sum_prod_type, univ_avg, sum_div]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [joint, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
    ← sum_div, ← mul_sum, div_mul_eq_mul_div]
lemma avg_sum {α : Type*} (h : ℝ) (s : Finset (Fin n)) (u : Finset α)
    (f : Finset (Fin n) → α → ℝ) :
    avg h s (fun t ↦ ∑ x ∈ u, f t x) = ∑ x ∈ u, avg h s (fun t ↦ f t x) := by
  simp only [avg, mul_sum]
  exact sum_comm
lemma avg_sub (h : ℝ) (s : Finset (Fin n)) (f g : Finset (Fin n) → ℝ) :
    avg h s (fun t ↦ f t - g t) = avg h s f - avg h s g := by
  simp only [avg, mul_sub, sum_sub_distrib]
lemma avg_mul (h : ℝ) (s : Finset (Fin n)) (r : ℝ) (f : Finset (Fin n) → ℝ) :
    avg h s (fun t ↦ r * f t) = r * avg h s f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
lemma avg_empty (h : ℝ) (f : Finset (Fin n) → ℝ) : avg h ∅ f = f ∅ := by
  simp [avg, maskWeight]
lemma avg_insert (h : ℝ) {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s)
    (f : Finset (Fin n) → ℝ) :
    avg h (insert i s) f =
      (1-h) * avg h s f + h * avg h s (fun t ↦ f (insert i t)) := by
  rw [avg, avg, avg, sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht ↦ ?_
    have hit : i ∉ t := fun h ↦ hi (mem_powerset.mp ht h)
    rw [maskWeight, maskWeight, prod_insert hi, if_neg hit, mul_assoc]
  · refine sum_congr rfl fun t _ ↦ ?_
    rw [maskWeight, maskWeight, prod_insert hi, if_pos (mem_insert_self _ _), mul_assoc]
    have he (k : Fin n) (hk : k ∈ s) : k ∈ insert i t ↔ k ∈ t := by
      have hki : k ≠ i := fun e ↦ hi (e ▸ hk)
      simp [hki]
    congr 2
    exact prod_congr rfl fun k hk ↦ if_congr (he k hk) rfl rfl
lemma avg_const (h : ℝ) (s : Finset (Fin n)) (c : ℝ) : avg h s (fun _ ↦ c) = c := by
  induction s using Finset.induction_on with
  | empty => exact avg_empty _ _
  | @insert i s hi ih => rw [avg_insert h hi, ih]; ring
lemma weight_nonneg {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (s t : Finset (Fin n)) :
    0 ≤ maskWeight h s t := by
  refine prod_nonneg fun i _ ↦ ?_
  split
  · exact h₀
  · exact sub_nonneg.mpr h₁
lemma avg_mono {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (s : Finset (Fin n))
    {f g : Finset (Fin n) → ℝ} (hf : ∀ t, f t ≤ g t) : avg h s f ≤ avg h s g :=
  sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hf t) (weight_nonneg h₀ h₁ _ _)
lemma half_le (j : ℕ) : (1/2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
end Bias
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseBiasMask
section
noncomputable section
namespace P358.SparseDyadic.Bias
open Finset
open scoped Classical
variable {n : ℕ}
lemma avg_add (h : ℝ) (s : Finset (Fin n)) (f g : Finset (Fin n) → ℝ) :
    avg h s (fun t ↦ f t + g t) = avg h s f + avg h s g := by
  simp only [avg, mul_add, sum_add_distrib]
lemma avg_hiding (h : ℝ) (i : Fin n) (f : Finset (Fin n) → ℝ)
    (hf : ∀ t, f (insert i t) = f t) :
    avg h univ (fun t ↦ if i ∈ t then f t else 0) = h * avg h univ f := by
  let s := (univ : Finset (Fin n)).erase i
  have hi : i ∉ s := notMem_erase i _
  have hz : avg h s (fun t ↦ if i ∈ t then f t else 0) = 0 := by
    refine sum_eq_zero fun t ht ↦ ?_
    have hit : i ∉ t := fun ht' ↦ hi (mem_powerset.mp ht ht')
    simp [hit]
  have hs : insert i s = univ := insert_erase (mem_univ i)
  rw [← hs, avg_insert h hi, avg_insert h hi, hz]
  simp only [mem_insert_self, if_true, hf]
  ring
lemma hidden_joint (w : Finset (V n)) (j : ℕ)
    (f : Finset (Fin n) → V n → Fin n → ℝ)
    (hf : ∀ s x i, f (insert i s) x i = f s x i) :
    ∑ z, joint w j z * ∑ i ∈ z.1, f z.1 z.2 i =
      (1/2)^j * ∑ z, joint w j z * ∑ i, f z.1 z.2 i := by
  rw [joint_eq, joint_eq, ← mul_div_assoc]
  congr 1
  rw [avg_sum, avg_sum, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  have he (s : Finset (Fin n)) :
      ∑ i ∈ s, f s x i = ∑ i, if i ∈ s then f s x i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [he]
  rw [avg_sum, avg_sum, mul_sum]
  exact sum_congr rfl fun i _ ↦ avg_hiding _ i _ (fun t ↦ hf t x i)
lemma avg_comm (h : ℝ) (s : Finset (Fin n)) (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    avg h s (fun u ↦ avg h s (fun v ↦ f u v)) =
      avg h s (fun v ↦ avg h s (fun u ↦ f u v)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
lemma avg_union (h : ℝ) (s : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    avg h s (fun u ↦ avg h s (fun v ↦ f (u ∪ v))) =
      avg (2*h-h^2) s f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp only [avg_empty, union_empty]
  | @insert i s hi ih =>
    simp_rw [avg_insert _ hi, insert_union, union_insert, insert_idem,
      avg_add, avg_mul, ih, ih (fun u ↦ f (insert i u))]
    ring
lemma avg_antitone {h k : ℝ} (h₀ : 0 ≤ h) (hk : h ≤ k) (k₁ : k ≤ 1)
    (s : Finset (Fin n)) {f : Finset (Fin n) → ℝ} (hf : Antitone f) :
    avg k s f ≤ avg h s f := by
  induction s using Finset.induction_on generalizing f with
  | empty => rw [avg_empty, avg_empty]
  | @insert i s hi ih =>
    rw [avg_insert k hi, avg_insert h hi]
    let g (t : Finset (Fin n)) := f (insert i t)
    have hg : Antitone g := fun _ _ hst ↦ hf (insert_subset_insert i hst)
    have hgf : avg h s g ≤ avg h s f :=
      avg_mono h₀ (hk.trans k₁) s fun t ↦ hf (subset_insert i t)
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr k₁))
        (mul_le_mul_of_nonneg_left (ih hg) (h₀.trans hk))).trans ?_
    change (1-k) * avg h s f + k * avg h s g ≤ (1-h) * avg h s f + h * avg h s g
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hgf)]
lemma union_step (j : ℕ) {f : Finset (Fin n) → ℝ} (hf : Antitone f) :
    avg ((1/2)^j) univ f ≤
      avg ((1/2)^(j+1)) univ (fun s ↦ avg ((1/2)^(j+1)) univ (fun t ↦ f (s ∪ t))) := by
  let h := (1/2 : ℝ)^(j+1)
  have he : 2*h = (1/2 : ℝ)^j := by unfold h; rw [pow_succ]; ring
  rw [avg_union]
  refine avg_antitone ?_ ?_ (half_le j) _ hf
  · linarith only [sq_nonneg h, mul_nonneg (show 0 ≤ h by unfold h; positivity)
      (sub_nonneg.mpr (half_le (j+1)))]
  · linarith only [he, sq_nonneg h]
private lemma shift_sq (h : ℝ) (s : Finset (Fin n)) (f : Finset (Fin n) → ℝ) (c : ℝ) :
    avg h s (fun t ↦ (f t - c)^2) =
      avg h s (fun t ↦ (f t)^2) - 2*c * avg h s f + c^2 := by
  have he (t) : (f t - c)^2 = (f t)^2 - 2*c * f t + c^2 := by ring
  simp_rw [he, avg_add, avg_sub, avg_mul, avg_const]
private lemma variance_twice (h : ℝ) (s : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    avg h s (fun u ↦ avg h s (fun v ↦ (f u - f v)^2)) =
      2 * avg h s (fun u ↦ (f u - avg h s f)^2) := by
  have he (u) : 2*f u * avg h s f = 2*avg h s f * f u := by ring
  conv_lhs =>
    enter [3, u, 3, v]
    rw [sub_sq_comm]
  simp_rw [shift_sq, he, avg_add, avg_sub, avg_const, avg_mul]
  ring
lemma variance_union {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (s : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) :
    avg h s (fun u ↦ (f u - avg h s f)^2) ≤
      2 * avg h s (fun u ↦ avg h s (fun v ↦ (f u - f (u ∪ v))^2)) := by
  let g (u v : Finset (Fin n)) := (f u - f (u ∪ v))^2
  have bound (u v) : (f u - f v)^2 ≤ 2 * (g u v + g v u) := by
    unfold g
    rw [union_comm v u]
    linarith only [sq_nonneg (f u + f v - 2*f (u ∪ v))]
  have hh := avg_mono h₀ h₁ s fun u ↦ avg_mono h₀ h₁ s (bound u)
  have hswap := avg_comm h s g
  simp_rw [variance_twice, avg_mul, avg_add] at hh
  change _ ≤ 2 * avg h s (fun u ↦ avg h s (fun v ↦ g u v))
  linarith only [hh, hswap]
end P358.SparseDyadic.Bias
end
end

-- P358Proof.RateSparseBiasProjection
section
noncomputable section
namespace P358.SparseDyadic.Bias
open Finset
open scoped Classical
variable {n : ℕ} {w : Finset (V n)} {s t : Finset (Fin n)} {x y : V n}
private lemma cell_agree (hst : s ⊆ t) (hx : x ∈ cell w s y) :
    cell w t x = cell w t y := by
  ext z
  rw [mem_cell, mem_cell]
  have hxy := (mem_cell.mp hx).2
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun hj ↦
    by rw [hxy j (fun h ↦ hj (hst h))]
lemma bias_agree (i : Fin n) (hst : s ⊆ t) (hx : x ∈ cell w (insert i s) y) :
    bias w t x i = bias w t y i := by
  rw [bias, bias, count, count, cell_agree (insert_subset_insert i hst) hx]
private lemma swap {ι : Type*} (w : Finset (ι → Bool)) (s : Finset ι)
    (f : (ι → Bool) → (ι → Bool) → ℝ) :
    ∑ x ∈ w, ∑ y ∈ cell w s x, f x y = ∑ y ∈ w, ∑ x ∈ cell w s y, f x y := by
  simp only [cell, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  exact if_congr (forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm) rfl rfl
private lemma projection (i : Fin n) (f : V n → ℝ)
    (hf : ∀ x y, x ∈ cell w (insert i s) y → f x = f y) :
    ∑ x ∈ w, bias w s x i * f x =
      ∑ x ∈ w, (if x i then (1:ℝ) else -1) * f x := by
  let t := insert i s
  let sign (x : V n) := if x i then (1:ℝ) else -1
  calc
    _ = ∑ x ∈ w, ∑ y ∈ cell w t x, sign y / count w t x * f x := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_mul, ← sum_div]
      rfl
    _ = ∑ y ∈ w, ∑ x ∈ cell w t y, sign y / count w t x * f x := swap w t _
    _ = _ := by
      refine sum_congr rfl fun y hy ↦ ?_
      have he (x) (hx : x ∈ cell w t y) :
          sign y / count w t x * f x = sign y / count w t y * f y := by
        rw [hf x y hx, count, count, cell_agree (Subset.rfl) hx]
      rw [sum_congr rfl he, sum_const, nsmul_eq_mul, ← mul_assoc]
      have h := mul_div_cancel₀ (sign y) (count_pos t hy).ne'
      exact congrArg (fun z ↦ z * f y) h
lemma nested_projection (w : Finset (V n)) (i : Fin n) (hst : s ⊆ t) :
    ∑ x ∈ w, bias w s x i * bias w t x i = ∑ x ∈ w, (bias w t x i)^2 := by
  simp only [sq]
  exact (projection (w := w) (s := s) i (fun x ↦ bias w t x i)
    (fun _ _ hx ↦ bias_agree i hst hx)).trans
    (projection (w := w) (s := t) i (fun x ↦ bias w t x i)
      (fun _ _ hx ↦ bias_agree i Subset.rfl hx)).symm
lemma nested_difference (w : Finset (V n)) (i : Fin n) (hst : s ⊆ t) :
    ∑ x ∈ w, (bias w s x i - bias w t x i)^2 =
      (∑ x ∈ w, (bias w s x i)^2) - ∑ x ∈ w, (bias w t x i)^2 := by
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, nested_projection w i hst]
  ring
lemma abs_bound (s : Finset (Fin n)) (hx : x ∈ w) (i : Fin n) :
    |bias w s x i| ≤ 1 := by
  rw [bias, abs_div, abs_of_pos (count_pos _ hx), div_le_iff₀ (count_pos _ hx), one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (y : V n) : |if y i then (1:ℝ) else -1| = 1 := by split <;> norm_num
  simp only [h, sum_const, nsmul_eq_mul, mul_one, count, le_refl]
private lemma same_end {i : Fin n} {a b : V n} (ha : a ∈ cell w {i} x)
    (hb : b ∈ cell w {i} x) (h : a i = b i) : a = b := by
  funext j
  by_cases hj : j = i
  · exact hj ▸ h
  · have hn : j ∉ ({i} : Finset (Fin n)) := by simp [hj]
    exact ((mem_cell.mp ha).2 j hn).trans ((mem_cell.mp hb).2 j hn).symm
private lemma initial (hx : x ∈ w) (i : Fin n) :
    |bias w ∅ x i| = if (cell w {i} x).card = 1 then 1 else 0 := by
  by_cases hu : (cell w {i} x).card = 1
  · obtain ⟨y, hy⟩ := card_eq_one.mp hu
    cases h : y i <;> simp [bias, count, hy, h]
  · have hl := card_pos.mpr (show (cell w {i} x).Nonempty from
      ⟨x, mem_cell.mpr ⟨hx, fun _ _ ↦ rfl⟩⟩)
    have ht : (cell w {i} x).card ≤ 2 := by
      have hh := card_le_card_of_injOn (s := cell w {i} x) (t := (univ : Finset Bool))
        (fun z ↦ z i) (fun _ _ ↦ mem_univ _) (fun _ ha _ hb hab ↦ same_end ha hb hab)
      simpa using hh
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (show (cell w {i} x).card = 2 by omega)
    have hne : a i ≠ b i := fun h ↦ hab (same_end (by rw [he]; simp) (by rw [he]; simp) h)
    rw [if_neg hu]
    cases ha : a i <;> cases hb : b i <;> simp [bias, he, hab, ha, hb] at hne ⊢
lemma abs_sum_le_unique (w : Finset (V n)) (s : Finset (Fin n)) (i : Fin n) :
    (∑ x ∈ w, |bias w s x i|) / w.card ≤ uniqueRate w i := by
  let f (x : V n) : ℝ := if bias w s x i < 0 then -1 else 1
  have hf {u : Finset (Fin n)} (hu : u ⊆ s) (x y) (hx : x ∈ cell w (insert i u) y) :
      f x = f y := by unfold f; rw [bias_agree i hu hx]
  have he (x : V n) : |bias w s x i| = bias w s x i * f x := by
    unfold f
    split
    · rename_i h; rw [abs_of_neg h]; ring
    · rename_i h; rw [abs_of_nonneg (le_of_not_gt h)]; ring
  have h := (projection i f (hf Subset.rfl)).trans
    (projection i f (hf (empty_subset _))).symm
  have hl (x : V n) (_ : x ∈ w) : bias w ∅ x i * f x ≤ |bias w ∅ x i| := by
    unfold f
    split
    · simpa only [mul_neg, mul_one] using neg_le_abs (bias w ∅ x i)
    · simpa only [mul_one] using le_abs_self (bias w ∅ x i)
  have hc := sum_le_sum hl
  rw [sum_congr rfl (fun x hx ↦ initial hx i), ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hc
  simp_rw [he]
  rw [h]
  exact div_le_div_of_nonneg_right hc (by positivity)
end P358.SparseDyadic.Bias
end
end

-- P358Proof.RateSparseBias
section
noncomputable section
namespace P358.SparseDyadic
open Finset Bias
open scoped Classical
variable {n : ℕ} {P : V n → Prop}
private lemma joint_swap (w : Finset (V n)) (j : ℕ) (f : Atom n → ℝ) :
    ∑ z, joint w j z * f z =
      avg ((1/2)^j) univ (fun s ↦ (∑ x ∈ w, f (s,x)) / w.card) := by
  rw [joint_eq, avg, avg, sum_div]
  exact sum_congr rfl fun _ _ ↦ mul_div_assoc _ _ _
theorem mean_abs_bias_le (hp : 0 < prob P) (j : ℕ) :
    ∑ z, joint (wins P) j z * ∑ i, |bias (wins P) z.1 z.2 i| ≤
      ∑ i, (prob (Winner P {i}) - prob P) / prob P := by
  rw [joint_swap, ← avg_const ((1/2)^j) (univ : Finset (Fin n))
    (∑ i, (prob (Winner P {i}) - prob P) / prob P)]
  refine avg_mono (by positivity) (half_le j) _ fun s ↦ ?_
  rw [sum_comm, sum_div]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← uniqueRate_eq_gain hp]
  exact abs_sum_le_unique (wins P) s i
theorem mean_abs_bar_le (hp : 0 < prob P) (j : ℕ) :
    ∑ z, joint (wins P) j z * ∑ i, |bar (wins P) j z.2 i| ≤
      ∑ i, (prob (Winner P {i}) - prob P) / prob P := by
  refine le_trans ?_ (mean_abs_bias_le hp j)
  rw [joint_eq, joint_eq]
  simp only [avg_const]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp_rw [avg_sum]
  refine sum_le_sum fun x _ ↦ sum_le_sum fun i _ ↦ ?_
  rw [bar_eq, avg, avg]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (weight_nonneg (by positivity) (half_le j) _ _)]
theorem energy_le (hp : 0 < prob P) (j : ℕ) :
    energy (wins P) j ≤ ∑ i, (prob (Winner P {i}) - prob P) / prob P := by
  refine le_trans ?_ (mean_abs_bias_le hp j)
  rw [energy, joint_eq, joint_eq]
  refine div_le_div_of_nonneg_right (avg_mono (by positivity) (half_le j) _ fun s ↦ ?_)
    (by positivity)
  refine sum_le_sum fun x hx ↦ sum_le_sum fun i _ ↦ ?_
  change (bias (wins P) s x i)^2 ≤ |bias (wins P) s x i|
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_bound s hx i)
theorem hidden_abs_bias_le (hp : 0 < prob P) (j : ℕ) :
    ∑ z, joint (wins P) j z * ∑ i ∈ z.1, |bias (wins P) z.1 z.2 i| ≤
      (1/2)^j * ∑ i, (prob (Winner P {i}) - prob P) / prob P := by
  rw [hidden_joint _ _ (fun s x i ↦ |bias (wins P) s x i|) (by
    intro s x i
    simp only [bias, insert_idem])]
  exact mul_le_mul_of_nonneg_left (mean_abs_bias_le hp j) (by positivity)
private def total (w : Finset (V n)) (s : Finset (Fin n)) : ℝ :=
  ∑ x ∈ w, ∑ i, (bias w s x i)^2
private lemma total_diff (w : Finset (V n)) {s t : Finset (Fin n)} (hst : s ⊆ t) :
    (∑ x ∈ w, ∑ i, (bias w s x i - bias w t x i)^2) = total w s - total w t := by
  unfold total
  simp_rw [sum_comm (s := w) (t := univ), nested_difference w _ hst, sum_sub_distrib]
private lemma total_antitone (w : Finset (V n)) : Antitone (total w) := by
  intro s t hst
  rw [← sub_nonneg, ← total_diff w hst]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
private lemma raw_variance (w : Finset (V n)) (j : ℕ) :
    avg ((1/2)^(j+1)) univ
        (fun s ↦ ∑ x ∈ w, ∑ i, (bias w s x i - bar w (j+1) x i)^2) ≤
      2 * (avg ((1/2)^(j+1)) univ (total w) - avg ((1/2)^j) univ (total w)) := by
  let h := (1/2 : ℝ)^(j+1)
  calc
    _ ≤ 2 * avg h univ (fun s ↦ avg h univ (fun t ↦
          ∑ x ∈ w, ∑ i, (bias w s x i - bias w (s ∪ t) x i)^2)) := by
      simp_rw [avg_sum, mul_sum, bar_eq]
      refine sum_le_sum fun x _ ↦ sum_le_sum fun i _ ↦ ?_
      exact variance_union (by positivity) (half_le (j+1)) univ (fun s ↦ bias w s x i)
    _ = 2 * (avg h univ (total w) -
        avg h univ (fun s ↦ avg h univ (fun t ↦ total w (s ∪ t)))) := by
      have he (s t : Finset (Fin n)) := total_diff w (show s ⊆ s ∪ t from subset_union_left)
      simp_rw [he, avg_sub, avg_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (union_step j (total_antitone w)) _) (by norm_num)
theorem sq_bias_le (w : Finset (V n)) (j : ℕ) :
    ∑ z, joint w (j+1) z * ∑ i, (bias w z.1 z.2 i - bar w (j+1) z.2 i)^2 ≤
      2 * (energy w (j+1) - energy w j) := by
  rw [joint_eq, energy, energy, joint_eq, joint_eq, ← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (raw_variance w j) (by positivity)
theorem hidden_sq_bias_le (w : Finset (V n)) (j : ℕ) :
    ∑ z, joint w (j+1) z * ∑ i ∈ z.1, (bias w z.1 z.2 i - bar w (j+1) z.2 i)^2 ≤
      2 * (1/2)^(j+1) * (energy w (j+1) - energy w j) := by
  rw [hidden_joint _ _ (fun s x i ↦ (bias w s x i - bar w (j+1) x i)^2) (by
    intro s x i
    simp only [bias, insert_idem]), mul_comm (2:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (sq_bias_le w j) (by positivity)
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseTestDefs
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ} {R : Type*}
def sliceG (g : Finset (V n)) (T : Finset (Fin n)) (z : Atom n) : ℝ :=
  count g (z.1 \ T) z.2 / 2 ^ (z.1 \ T).card
def biasCost (w : Finset (V n)) (T : Finset (Fin n)) (z : Atom n) : ℝ :=
  ∑ i ∈ z.1 \ T, (bias w z.1 z.2 i) ^ 2
def labelTest (w : Finset (V n)) (g : R → Finset (V n)) (T : R → Finset (Fin n))
    (available : R → Atom n → Prop) (r : R) (z : Atom n) : ℝ :=
  if available r z ∧ z.2 ∈ g r then
    exp ((-log (sliceG (g r) (T r) z) - biasCost w (T r) z) / 2)
  else 0
lemma sliceG_nonneg (g : Finset (V n)) (T : Finset (Fin n)) (z : Atom n) :
    0 ≤ sliceG g T z := by
  unfold sliceG count
  positivity
lemma sliceG_pos {g : Finset (V n)} (T : Finset (Fin n)) {z : Atom n} (hz : z.2 ∈ g) :
    0 < sliceG g T z :=
  div_pos (count_pos _ hz) (by positivity)
lemma labelTest_nonneg (w : Finset (V n)) (g : R → Finset (V n)) (T : R → Finset (Fin n))
    (available : R → Atom n → Prop) (r : R) (z : Atom n) :
    0 ≤ labelTest w g T available r z := by
  unfold labelTest
  split
  · exact (exp_pos _).le
  · exact le_rfl
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseTruncDefs
section
noncomputable section
namespace P358.SparseDyadic
open Finset
open scoped Classical
variable {n : ℕ}
def rawA (w : Finset (V n)) (j : ℕ) (η : ℝ) (x : V n) : Finset (Fin n) :=
  univ.filter fun i ↦ η / 2 ≤ |bar w j x i|
def rawC (w : Finset (V n)) (η : ℝ) (z : Atom n) : Finset (Fin n) :=
  z.1.filter fun i ↦ η ≤ |bias w z.1 z.2 i|
def listA (w : Finset (V n)) (j : ℕ) (η : ℝ) (K : ℕ) (x : V n) : Finset (Fin n) :=
  if K < (rawA w j η x).card then ∅ else rawA w j η x
def listC (w : Finset (V n)) (η : ℝ) (K : ℕ) (z : Atom n) : Finset (Fin n) :=
  if K < (rawC w η z).card then ∅ else rawC w η z
def trunc (w : Finset (V n)) (j : ℕ) (η : ℝ) (K : ℕ) (z : Atom n) : Prop :=
  K < (rawA w j η z.2).card ∨ K < (rawC w η z).card
lemma listA_card (w : Finset (V n)) (j : ℕ) (η : ℝ) (K : ℕ) (x : V n) :
    (listA w j η K x).card ≤ K := by
  unfold listA
  split
  · simp
  · exact le_of_not_gt ‹_›
lemma listC_card (w : Finset (V n)) (η : ℝ) (K : ℕ) (z : Atom n) :
    (listC w η K z).card ≤ K := by
  unfold listC
  split
  · simp
  · exact le_of_not_gt ‹_›
lemma listC_visible (w : Finset (V n)) (η : ℝ) (K : ℕ) (s : Finset (Fin n)) (x y : V n)
    (hxy : ∀ i ∉ s, x i = y i) : listC w η K (s,x) = listC w η K (s,y) := by
  have he : rawC w η (s,x) = rawC w η (s,y) := by
    refine filter_congr fun i hi ↦ ?_
    have hc : cell w s x = cell w s y := by
      ext z
      rw [mem_cell, mem_cell]
      exact and_congr_right fun _ ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦ by
        rw [hxy k hk]
    change η ≤ |bias w s x i| ↔ η ≤ |bias w s y i|
    unfold bias count
    rw [insert_eq_of_mem hi, hc]
  unfold listC
  rw [he]
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseTrunc
section
noncomputable section
namespace P358.SparseDyadic
open Finset
open scoped Classical
variable {n : ℕ} {η a B E F₀ F : ℝ} {K : ℕ}
private lemma threshold_card (s : Finset (Fin n)) (f : Fin n → ℝ) (u : ℝ) :
    ((s.filter fun i ↦ u ≤ |f i|).card : ℝ) * u ≤ ∑ i, |f i| := by
  let L := s.filter fun i ↦ u ≤ |f i|
  calc
    _ = ∑ _i ∈ L, u := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ L, |f i| := sum_le_sum fun _ hi ↦ (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _
private lemma trunc_point (w : Finset (V n)) (j : ℕ) (hη : 0 < η) (K : ℕ) (z : Atom n) :
    (if trunc w j η K z then (1 : ℝ) else 0) * (η * K) ≤
      2 * (∑ i, |bar w j z.2 i|) + ∑ i, |bias w z.1 z.2 i| := by
  split
  · rename_i h
    rw [one_mul]
    rcases h with ha | hc
    · have h₁ : (K : ℝ) ≤ (rawA w j η z.2).card := by exact_mod_cast ha.le
      have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ η / 2 by positivity)
      have h₃ := h₂.trans (threshold_card univ (bar w j z.2) (η / 2))
      apply le_add_of_le_of_nonneg _ (by positivity)
      linarith only [h₃]
    · have h₁ : (K : ℝ) ≤ (rawC w η z).card := by exact_mod_cast hc.le
      have h₂ := mul_le_mul_of_nonneg_right h₁ hη.le
      rw [mul_comm η]
      exact le_add_of_nonneg_of_le (by positivity)
        (h₂.trans (threshold_card z.1 (bias w z.1 z.2) η))
  · rw [zero_mul]
    positivity
theorem trunc_prob_le (w : Finset (V n)) (j : ℕ) (hη : 0 < η) (hK : 0 < K)
    (hbias : ∑ z, joint w j z * ∑ i, |bias w z.1 z.2 i| ≤ B)
    (hbar : ∑ z, joint w j z * ∑ i, |bar w j z.2 i| ≤ B) :
    (∑ z, joint w j z * (if trunc w j η K z then 1 else 0)) ≤ 3 * B / (η * K) := by
  rw [le_div_iff₀ (by positivity), sum_mul]
  calc
    _ ≤ 2 * (∑ z, joint w j z * ∑ i, |bar w j z.2 i|) +
        ∑ z, joint w j z * ∑ i, |bias w z.1 z.2 i| := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun z _ ↦ ?_
      rw [mul_assoc, mul_left_comm (2 : ℝ), ← mul_add]
      exact mul_le_mul_of_nonneg_left (trunc_point w j hη K z) (joint_nonneg _ _ _)
    _ ≤ _ := by linarith only [hbias, hbar]
private lemma missed_bit {u v : ℝ} (hη : 0 < η) (h : η ≤ |u| → |v| < η / 2) :
    u ^ 2 ≤ η * |u| + 4 * (u - v) ^ 2 := by
  by_cases hu : η ≤ |u|
  · have hle : |u| ≤ 2 * |u - v| := by
      linarith only [hu, h hu, abs_sub_abs_le_abs_sub u v]
    have hh := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs, mul_pow, sq_abs] at hh
    linarith only [hh, mul_nonneg hη.le (abs_nonneg u)]
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hu) (abs_nonneg _)
private lemma covered_cost (w : Finset (V n)) (j : ℕ) (hη : 0 < η)
    (z : Atom n) (ht : ¬trunc w j η K z) (T : Finset (Fin n))
    (hT : listA w j η K z.2 ∩ listC w η K z ⊆ T) :
    biasCost w T z ≤ η * (∑ i ∈ z.1, |bias w z.1 z.2 i|) +
      4 * ∑ i ∈ z.1, (bias w z.1 z.2 i - bar w j z.2 i) ^ 2 := by
  rw [listA, listC, if_neg (not_or.mp ht).1, if_neg (not_or.mp ht).2] at hT
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show z.1 \ T ⊆ z.1 from sdiff_subset)
    (fun _ _ _ ↦ by positivity))
  refine sum_le_sum fun i hi ↦ missed_bit hη fun hu ↦ ?_
  by_contra! h
  obtain ⟨his, hin⟩ := mem_sdiff.mp hi
  exact hin (hT (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, mem_filter.mpr ⟨his, hu⟩⟩))
private lemma weighted_add (p f g : Atom n → ℝ) :
    ∑ z, p z * (f z + g z) = (∑ z, p z * f z) + ∑ z, p z * g z := by
  simp only [mul_add, sum_add_distrib]
private lemma weighted_mul (p : Atom n → ℝ) (c : ℝ) (f : Atom n → ℝ) :
    ∑ z, p z * (c * f z) = c * ∑ z, p z * f z := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
theorem trunc_cost_le (w : Finset (V n)) (j : ℕ) (hη : 0 < η) (hK : 0 < K) (ha : 0 ≤ a)
    (bad : Atom n → Prop) (cost : Atom n → ℝ)
    (hbias : ∑ z, joint w (j+1) z * ∑ i, |bias w z.1 z.2 i| ≤ B)
    (hbar : ∑ z, joint w (j+1) z * ∑ i, |bar w (j+1) z.2 i| ≤ B)
    (hhidden : ∑ z, joint w (j+1) z * ∑ i ∈ z.1, |bias w z.1 z.2 i| ≤ (1/2)^(j+1) * B)
    (hsq : ∑ z, joint w (j+1) z * ∑ i ∈ z.1,
        (bias w z.1 z.2 i - bar w (j+1) z.2 i)^2 ≤ 2 * (1/2)^(j+1) * (F - F₀))
    (hbad : (∑ z, joint w (j+1) z * (if bad z then 1 else 0)) ≤ E)
    (hcost : ∀ z, z.2 ∈ w →
      (cost z = a ∧ (trunc w (j+1) η K z ∨ bad z)) ∨
      (¬trunc w (j+1) η K z ∧ ∃ T : Finset (Fin n),
        listA w (j+1) η K z.2 ∩ listC w η K z ⊆ T ∧ cost z = biasCost w T z)) :
    ∑ z, joint w (j+1) z * cost z ≤ (1/2)^(j+1) * (8 * (F - F₀)) +
      ((1/2)^(j+1) * η * B + a * (3 * B / (η * K) + E)) := by
  have ht := trunc_prob_le w (j+1) hη hK hbias hbar
  calc
    _ ≤ ∑ z, joint w (j+1) z * ((η * (∑ i ∈ z.1, |bias w z.1 z.2 i|) +
          4 * ∑ i ∈ z.1, (bias w z.1 z.2 i - bar w (j+1) z.2 i)^2) +
          a * ((if trunc w (j+1) η K z then 1 else 0) + (if bad z then 1 else 0))) := by
      refine sum_le_sum fun z _ ↦ ?_
      by_cases hw : z.2 ∈ w
      · apply mul_le_mul_of_nonneg_left _ (joint_nonneg _ _ _)
        rcases hcost z hw with ⟨he,hex⟩ | ⟨hnt,T,hT,he⟩
        · rw [he]
          apply le_add_of_nonneg_of_le (by positivity)
          apply le_mul_of_one_le_right ha
          rcases hex with ht' | hb'
          · rw [if_pos ht']
            exact le_add_of_nonneg_right (by split <;> norm_num)
          · rw [if_pos hb']
            exact le_add_of_nonneg_left (by split <;> norm_num)
        · rw [he]
          apply le_add_of_le_of_nonneg (covered_cost w (j+1) hη z hnt T hT)
          exact mul_nonneg ha (add_nonneg (by split <;> norm_num) (by split <;> norm_num))
      · simp [joint, hw]
    _ ≤ η * ((1/2)^(j+1) * B) + 4 * (2 * (1/2)^(j+1) * (F - F₀)) +
        a * (3 * B / (η * K) + E) := by
      rw [weighted_add, weighted_add, weighted_mul, weighted_mul, weighted_mul, weighted_add]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hhidden hη.le)
        (mul_le_mul_of_nonneg_left hsq (by norm_num)))
        (mul_le_mul_of_nonneg_left (add_le_add ht hbad) ha)
    _ = _ := by ring
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseCore
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ}
def labels (a : Finset (Fin n)) (k : ℕ) :=
  a.powerset.filter fun r ↦ r.card ≤ k
@[simp] lemma mem_labels {a r : Finset (Fin n)} {k : ℕ} :
    r ∈ labels a k ↔ r ⊆ a ∧ r.card ≤ k := by simp [labels]
lemma labels_size (a : Finset (Fin n)) (k : ℕ) :
    (labels a k).card ≤ (a.card + 1)^k := by
  induction k with
  | zero =>
    have : labels a 0 = {∅} := by ext; simp; rintro rfl; exact empty_subset _
    simp [this]
  | succ k ih =>
    let L := labels a k
    let T := fun i : Fin n ↦ L.image (insert i)
    have h : labels a (k+1) ⊆ L ∪ a.biUnion T := by
      intro r hr
      obtain ⟨hr, hk⟩ := mem_labels.mp hr
      rcases r.eq_empty_or_nonempty with h | ⟨i,hi⟩
      · subst r
        exact mem_union_left _ (mem_labels.mpr ⟨empty_subset _, Nat.zero_le _⟩)
      refine mem_union_right _ (mem_biUnion.mpr ⟨i, hr hi, ?_⟩)
      refine mem_image.mpr ⟨r.erase i, mem_labels.mpr ⟨(erase_subset _ _).trans hr, ?_⟩,
        insert_erase hi⟩
      rw [card_erase_of_mem hi]
      omega
    calc
      _ ≤ _ := card_le_card h
      _ ≤ L.card + (a.biUnion T).card := card_union_le _ _
      _ ≤ L.card + ∑ i ∈ a, (T i).card := Nat.add_le_add_left card_biUnion_le _
      _ ≤ L.card + ∑ _i ∈ a, L.card := Nat.add_le_add_left
        (sum_le_sum fun _ _ ↦ card_image_le) _
      _ = (a.card + 1) * L.card := by simp; ring
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih
lemma labels_mass {K : ℕ} {a : Finset (Fin n)} (ha : a.card ≤ K) (k : ℕ) :
    (∑ r : Finset (Fin n), if r ∈ labels a k then (1:ℝ) else 0) ≤ ((K:ℝ)+1)^k := by
  rw [sum_boole]
  have ht : univ.filter (fun r ↦ r ∈ labels a k) = labels a k := by ext; simp
  rw [ht]
  exact_mod_cast (labels_size a k).trans (Nat.pow_le_pow_left (Nat.add_le_add_right ha 1) k)
def carriers (w : Finset (V n)) (A : V n → Finset (Fin n)) (r : Finset (Fin n)) :=
  w.filter fun x ↦ r ⊆ A x
def coreGroup (w : Finset (V n)) (A : V n → Finset (Fin n)) (τ : ℝ)
    (r : Finset (Fin n)) :=
  univ.filter fun i : Fin n ↦ τ * (carriers w A r).card < (carriers w A (insert i r)).card
variable {w : Finset (V n)} {A : V n → Finset (Fin n)} {K : ℕ} {τ : ℝ}
lemma coreGroup_small (hA : ∀ x, (A x).card ≤ K) (hτ : 0 < τ)
    (hK : (K:ℝ) ≤ τ * √(n:ℝ)) (r : Finset (Fin n)) :
    ((coreGroup w A τ r).card:ℝ) ≤ √(n:ℝ) := by
  let G := coreGroup w A τ r
  let W := carriers w A r
  have he (i : Fin n) : carriers w A (insert i r) = W.filter fun x ↦ i ∈ A x := by
    ext x
    simp [W, carriers, insert_subset_iff, and_left_comm, and_assoc, and_comm]
  have hu : ∑ i ∈ G, ((carriers w A (insert i r)).card : ℝ) ≤ W.card * (K:ℝ) := by
    simp_rw [he, ← sum_boole]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ W, (K:ℝ) := by
        apply sum_le_sum
        intro x _
        rw [sum_boole]
        exact_mod_cast (card_le_card (show G.filter (fun i ↦ i ∈ A x) ⊆ A x from
          fun i hi ↦ (mem_filter.mp hi).2)).trans (hA x)
      _ = _ := by simp
  by_contra! h
  have hg : G.Nonempty := card_pos.mp (by exact_mod_cast lt_of_le_of_lt (sqrt_nonneg _) h)
  have hlo : ∑ _i ∈ G, τ * (W.card:ℝ) < ∑ i ∈ G, ((carriers w A (insert i r)).card:ℝ) :=
    sum_lt_sum_of_nonempty hg fun _ hi ↦ (mem_filter.mp hi).2
  rw [sum_const, nsmul_eq_mul] at hlo
  apply (hlo.trans_le hu).not_ge
  have hl := hK.trans (mul_le_mul_of_nonneg_left h.le hτ.le)
  change _ ≤ (G.card:ℝ) * _
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) W.card)
    _ = _ := by change (W.card:ℝ) * (τ * G.card) = _; ring
theorem cover_or_rare (hτ : 0 < τ) (h1 : τ < 1) (k : ℕ)
    {x : V n} (hx : x ∈ w) (C : Finset (Fin n)) :
    ∃ r ∈ labels C k, x ∈ carriers w A r ∧
      (A x ∩ C ⊆ coreGroup w A τ r ∨
       ((carriers w A r).card:ℝ) ≤ τ^k * w.card) := by
  let S := (labels (A x ∩ C) k).filter fun r ↦
    ((carriers w A r).card:ℝ) ≤ τ^r.card * w.card
  have hS : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_labels.mpr ⟨empty_subset _, Nat.zero_le _⟩,?_⟩⟩
    simp [carriers]
  obtain ⟨r, hr, hmax⟩ := exists_max_image S Finset.card hS
  obtain ⟨hrr,hrare⟩ := mem_filter.mp hr
  obtain ⟨hsub,hk⟩ := mem_labels.mp hrr
  have hA := hsub.trans (inter_subset_left)
  have hc : x ∈ carriers w A r := mem_filter.mpr ⟨hx,hA⟩
  refine ⟨r, mem_labels.mpr ⟨hsub.trans inter_subset_right,hk⟩,hc,?_⟩
  rcases hk.eq_or_lt with he|hl
  · right; rwa [← he]
  left
  intro i hi
  by_contra hn
  have hni : ¬ τ * (carriers w A r).card < (carriers w A (insert i r)).card :=
    fun ht ↦ hn (mem_filter.mpr ⟨mem_univ i,ht⟩)
  have hi' : i ∉ r := by
    intro hi'
    rw [insert_eq_of_mem hi'] at hni
    exact hni (mul_lt_of_lt_one_left (by exact_mod_cast card_pos.mpr (show (carriers w A r).Nonempty from ⟨x,hc⟩)) h1)
  have hiS : insert i r ∈ S := by
    refine mem_filter.mpr ⟨mem_labels.mpr ⟨insert_subset hi hsub, ?_⟩,?_⟩
    · rw [card_insert_of_notMem hi']; exact hl
    rw [card_insert_of_notMem hi',pow_succ', mul_assoc]
    exact (le_of_not_gt hni).trans (mul_le_mul_of_nonneg_left hrare hτ.le)
  exact (not_lt.mpr (hmax _ hiS)) (by rw [card_insert_of_notMem hi'];omega)
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseCells
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ}
def coinWeight {n : ℕ} (j : ℕ) (z : Atom n) : ℝ :=
  maskWeight ((1/2)^j) univ z.1 / (2:ℝ)^n
lemma coin_nonneg (j : ℕ) (z : Atom n) : 0 ≤ coinWeight j z := by
  refine div_nonneg (prod_nonneg fun i _ ↦ ?_) (by positivity)
  split
  · positivity
  · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
lemma coin_sum (j : ℕ) : ∑ z : Atom n, coinWeight j z = 1 := by
  have hw : (univ : Finset (V n)).Nonempty := univ_nonempty
  have hc : (univ : Finset (V n)).card = 2^n := by simp [V]
  simpa only [joint, mem_univ, if_true, hc, Nat.cast_pow, Nat.cast_ofNat, coinWeight] using
    (joint_sum hw j)
lemma all_cells_size (s : Finset (Fin n)) (x : V n) :
    (cell univ s x).card = 2 ^ s.card := by
  let L : Fin n → Finset Bool := fun i ↦ if i ∈ s then univ else {x i}
  have he : cell univ s x = Fintype.piFinset L := by
    ext y
    rw [mem_cell, Fintype.mem_piFinset, and_iff_right (mem_univ _)]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ s <;> simp [L,hi]
  rw [he,Fintype.card_piFinset]
  have hc (i : Fin n) : (L i).card = if i ∈ s then 2 else 1 := by
    by_cases hi : i ∈ s <;> simp [L,hi]
  simp_rw [hc]
  rw [← prod_filter]
  simp
lemma count_eq_visible {s : Finset (Fin n)} {x y : V n} (g : Finset (V n))
    (h : ∀ i ∉ s, x i = y i) : count g s x = count g s y := by
  have he : cell g s x = cell g s y := by
    ext a
    rw [mem_cell, mem_cell]
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [h i hi]
  rw [count,count,he]
private theorem mean_over_cells (s : Finset (Fin n)) (g : Finset (V n))
    (d : V n → ℝ) (hd : ∀ x y, (∀ i ∉ s, x i = y i) → d x = d y) :
    ∑ x, count g s x / (2:ℝ)^s.card * d x = ∑ x ∈ g, d x := by
  calc
    _ = ∑ x, ∑ _y ∈ cell g s x, d x / (2:ℝ)^s.card := by
      simp only [sum_const, nsmul_eq_mul, count]
      apply sum_congr rfl
      intro i _
      ring
    _ = ∑ y ∈ g, ∑ x ∈ cell univ s y, d x / (2:ℝ)^s.card := by
      simp only [cell,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
      split <;> split
      · rfl
      · next h h' => exact (h' fun i hi ↦ (h i hi).symm).elim
      · next h h' => exact (h fun i hi ↦ (h' i hi).symm).elim
      · rfl
    _ = _ := by
      apply sum_congr rfl
      intro y _
      calc
        _ = ∑ _x ∈ cell univ s y, d y / (2:ℝ)^s.card := by
          exact sum_congr rfl fun x hx ↦ by rw [hd x y (mem_cell.mp hx).2]
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, all_cells_size, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
theorem slice_mass {g w : Finset (V n)} (hw : w.Nonempty) (hg : g ⊆ w)
    (j : ℕ) (T : Finset (Fin n)) (d : Atom n → ℝ)
    (hd : ∀ s x y, (∀ i ∉ s \ T, x i = y i) → d (s,x) = d (s,y)) :
    ((w.card:ℝ) / 2^n) * (∑ z, joint w j z * (if z.2 ∈ g then d z else 0)) =
    ∑ z, coinWeight j z * sliceG g T z * d z := by
  have hw' : 0 < (w.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  let c := maskWeight ((1/2)^j) univ s / (2:ℝ)^n
  calc
    _ = c * ∑ x ∈ g, d (s,x) := by
      have he : (∑ x, joint w j (s,x) * (if x ∈ g then d (s,x) else 0)) =
          ∑ x ∈ g, joint w j (s,x) * (if x ∈ g then d (s,x) else 0) := by
        exact (sum_subset (subset_univ g) fun x _ hx ↦ by simp [hx]).symm
      rw [he, mul_sum, mul_sum]
      apply sum_congr rfl
      intro x hx
      simp only [joint, if_pos hx, if_pos (hg hx)]
      unfold c
      field_simp
    _ = _ := by
      rw [← mean_over_cells (s \ T) g (fun x ↦ d (s,x)) (hd s), mul_sum]
      exact sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
end P358.SparseDyadic
end
end

-- P358Proof.RateErasureBit
section
noncomputable section
namespace P358.Erasure
open Real Finset
def moment (r x : ℝ) : ℝ :=
  ((1 + x) ^ r + (1 - x) ^ r) / 2
private def normMom (r x : ℝ) : ℝ :=
  (moment r x - 1) / (r * (r - 1))
private def normMomDeriv (r x : ℝ) : ℝ :=
  ((1 + x) ^ (r - 1) - (1 - x) ^ (r - 1)) / (2 * (r - 1))
private def normMomDeriv2 (r x : ℝ) : ℝ :=
  ((1 + x) ^ (r - 2) + (1 - x) ^ (r - 2)) / 2
lemma moment_ge_one {r x : ℝ} (hr : 1 ≤ r) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 ≤ moment r x := by
  have hconv := convexOn_rpow hr
  have h1 : (1 + x : ℝ) ∈ Set.Ici (0 : ℝ) := by simp; linarith
  have h2 : (1 - x : ℝ) ∈ Set.Ici (0 : ℝ) := by simp; linarith
  have h := hconv.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (1 + x) + (1 / 2 : ℝ) • (1 - x) = 1 := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at h
  dsimp only at h
  rw [Real.one_rpow] at h
  calc (1 : ℝ) ≤ (1 / 2 : ℝ) • (1 + x) ^ r + (1 / 2 : ℝ) • (1 - x) ^ r := h
    _ = moment r x := by simp only [moment, smul_eq_mul]; ring
lemma bernoulli_rpow {r y : ℝ} (hr : 1 ≤ r) (hy : 1 ≤ y) :
    1 + r * (y - 1) ≤ y ^ r := by
  let g : ℝ → ℝ := fun z => z ^ r - 1 - r * (z - 1)
  have hderiv : ∀ z ∈ Set.Ici (1 : ℝ), HasDerivAt g (r * (z ^ (r - 1) - 1)) z := by
    intro z hz
    have hzpos : (0 : ℝ) < z := lt_of_lt_of_le zero_lt_one hz
    have h1 : HasDerivAt (fun w : ℝ => w ^ r) (r * z ^ (r - 1)) z := by
      simpa using (hasDerivAt_id' z).rpow_const (p := r) (Or.inl (ne_of_gt hzpos))
    have h2 : HasDerivAt (fun w : ℝ => r * (w - 1)) (r * 1) z :=
      ((hasDerivAt_id' z).sub_const (1 : ℝ)).const_mul r
    have h3 : HasDerivAt g (r * z ^ (r - 1) - r * 1) z := (h1.sub_const (1 : ℝ)).sub h2
    have h4 : r * z ^ (r - 1) - r * 1 = r * (z ^ (r - 1) - 1) := by ring
    rwa [h4] at h3
  have hcont : ContinuousOn g (Set.Ici (1 : ℝ)) := fun z hz =>
    (hderiv z hz).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici (1 : ℝ))) := fun z hz =>
    (hderiv z (interior_subset hz)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ z ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ deriv g z := by
    intro z hz
    have hz1 : (1 : ℝ) ≤ z := interior_subset hz
    rw [(hderiv z hz1).deriv]
    have hpow : (1 : ℝ) ≤ z ^ (r - 1) := Real.one_le_rpow hz1 (by linarith)
    nlinarith
  have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont hdiff hnonneg
  have h0 : g 1 ≤ g y := hmono (Set.mem_Ici.2 (le_refl 1)) hy hy
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at h0
  dsimp only [g] at h0
  linarith
lemma second_deriv_antitone {p q x : ℝ}
    (hpq : p ≤ q) (hq : q ≤ 2) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 + x) ^ (q - 2) + (1 - x) ^ (q - 2) ≤ (1 + x) ^ (p - 2) + (1 - x) ^ (p - 2) := by
  set a : ℝ := 2 - q
  set b : ℝ := 2 - p
  set d : ℝ := q - p
  set u : ℝ := 1 - x
  set v : ℝ := 1 + x
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hd : 0 ≤ d := by linarith
  have hu_pos : 0 < u := by linarith
  have hu_le : u ≤ 1 := by linarith
  have hv_ge : 1 ≤ v := by linarith
  have hv_pos : 0 < v := by linarith
  have huv : v ≤ u⁻¹ := by
    rw [← one_div, le_div_iff₀ hu_pos]
    have hsq : 0 ≤ x * x := mul_self_nonneg x
    have hmul : v * u = 1 - x * x := by dsimp [u, v]; ring
    linarith
  have hvd_ge : 1 ≤ v ^ d := Real.one_le_rpow hv_ge hd
  have hvd_le : v ^ d ≤ u ^ (-d) := by
    calc v ^ d ≤ (u⁻¹) ^ d := Real.rpow_le_rpow (le_of_lt hv_pos) huv hd
      _ = (u ^ d)⁻¹ := Real.inv_rpow (le_of_lt hu_pos) d
      _ = u ^ (-d) := (Real.rpow_neg (le_of_lt hu_pos) d).symm
  have hvb_le : v ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv_ge (by linarith)
  have hua_ge : 1 ≤ u ^ (-a) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu_pos hu_le (by linarith)
  have hprod : v ^ (-b) * (v ^ d - 1) ≤ u ^ (-a) * (u ^ (-d) - 1) := by
    have h1 : v ^ (-b) * (v ^ d - 1) ≤ 1 * (v ^ d - 1) :=
      mul_le_mul_of_nonneg_right hvb_le (by linarith)
    have h2 : 1 * (v ^ d - 1) ≤ u ^ (-a) * (u ^ (-d) - 1) :=
      mul_le_mul hua_ge (by linarith) (by linarith) (by linarith)
    exact le_trans h1 h2
  have hv_id : v ^ (-b) * (v ^ d - 1) = v ^ (q - 2) - v ^ (p - 2) := by
    have hmul : v ^ (-b) * v ^ d = v ^ (q - 2) := by
      rw [← Real.rpow_add hv_pos]
      congr 1; dsimp [b, d]; ring
    have hpb : -b = p - 2 := by dsimp [b]; ring
    rw [mul_sub, mul_one, hmul, hpb]
  have hu_id : u ^ (-a) * (u ^ (-d) - 1) = u ^ (p - 2) - u ^ (q - 2) := by
    have hmul : u ^ (-a) * u ^ (-d) = u ^ (p - 2) := by
      rw [← Real.rpow_add hu_pos]
      congr 1; dsimp [a, d]; ring
    have hqa : -a = q - 2 := by dsimp [a]; ring
    rw [mul_sub, mul_one, hmul, hqa]
  rw [hv_id, hu_id] at hprod
  linarith
private lemma hasDerivAt_normMom {r x : ℝ} (hr : 1 < r) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (normMom r) (normMomDeriv r x) x := by
  have h1pos : (0 : ℝ) < 1 + x := by linarith
  have h2pos : (0 : ℝ) < 1 - x := by linarith
  have h1 : HasDerivAt (fun w : ℝ => (1 + w) ^ r) (1 * r * (1 + x) ^ (r - 1)) x :=
    ((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const (p := r) (Or.inl (ne_of_gt h1pos))
  have h2 : HasDerivAt (fun w : ℝ => (1 - w) ^ r) (-1 * r * (1 - x) ^ (r - 1)) x :=
    ((hasDerivAt_id' x).const_sub (1 : ℝ)).rpow_const (p := r) (Or.inl (ne_of_gt h2pos))
  have h3 : HasDerivAt (normMom r)
      (((1 * r * (1 + x) ^ (r - 1) + -1 * r * (1 - x) ^ (r - 1)) / 2) / (r * (r - 1))) x :=
    (((h1.add h2).div_const (2 : ℝ)).sub_const (1 : ℝ)).div_const (r * (r - 1))
  have heq :
      (((1 * r * (1 + x) ^ (r - 1) + -1 * r * (1 - x) ^ (r - 1)) / 2) / (r * (r - 1))) =
        normMomDeriv r x := by
    have hr0 : r ≠ 0 := by linarith
    have hr1 : r - 1 ≠ 0 := by linarith
    unfold normMomDeriv
    field_simp [hr0, hr1]
    ring
  rwa [heq] at h3
private lemma hasDerivAt_normMomDeriv {r x : ℝ} (hr : 1 < r) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (normMomDeriv r) (normMomDeriv2 r x) x := by
  have h1pos : (0 : ℝ) < 1 + x := by linarith
  have h2pos : (0 : ℝ) < 1 - x := by linarith
  have h1 : HasDerivAt (fun w : ℝ => (1 + w) ^ (r - 1))
      (1 * (r - 1) * (1 + x) ^ (r - 1 - 1)) x :=
    ((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const (p := r - 1) (Or.inl (ne_of_gt h1pos))
  have h2 : HasDerivAt (fun w : ℝ => (1 - w) ^ (r - 1))
      (-1 * (r - 1) * (1 - x) ^ (r - 1 - 1)) x :=
    ((hasDerivAt_id' x).const_sub (1 : ℝ)).rpow_const (p := r - 1) (Or.inl (ne_of_gt h2pos))
  have h3 : HasDerivAt (normMomDeriv r)
      (((1 * (r - 1) * (1 + x) ^ (r - 1 - 1) - -1 * (r - 1) * (1 - x) ^ (r - 1 - 1)) /
        (2 * (r - 1)))) x :=
    (h1.sub h2).div_const (2 * (r - 1))
  have heq :
      (((1 * (r - 1) * (1 + x) ^ (r - 1 - 1) - -1 * (r - 1) * (1 - x) ^ (r - 1 - 1)) /
        (2 * (r - 1)))) = normMomDeriv2 r x := by
    have hr1 : r - 1 ≠ 0 := by linarith
    have hsub2 : r - 1 - 1 = r - 2 := by ring
    unfold normMomDeriv2
    rw [hsub2]
    field_simp [hr1]
    ring
  rwa [heq] at h3
theorem normalized_moment_antitone {p q x : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq : q ≤ 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (moment q x - 1) / (q * (q - 1)) ≤ (moment p x - 1) / (p * (p - 1)) := by
  have hq1 : 1 < q := lt_of_lt_of_le hp hpq
  let D : ℝ → ℝ := fun z => normMom p z - normMom q z
  let D' : ℝ → ℝ := fun z => normMomDeriv p z - normMomDeriv q z
  have hD_deriv : ∀ z ∈ Set.Ico (0 : ℝ) 1, HasDerivAt D (D' z) z := fun z hz =>
    (hasDerivAt_normMom hp hz.1 hz.2).sub (hasDerivAt_normMom hq1 hz.1 hz.2)
  have hD'_deriv : ∀ z ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt D' (normMomDeriv2 p z - normMomDeriv2 q z) z := fun z hz =>
    (hasDerivAt_normMomDeriv hp hz.1 hz.2).sub (hasDerivAt_normMomDeriv hq1 hz.1 hz.2)
  have hD'_mono : MonotoneOn D' (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun z hz => (hD'_deriv z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hD'_deriv z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z ∈ Set.Ico (0 : ℝ) 1 := interior_subset hz
      rw [(hD'_deriv z hz').deriv]
      dsimp only [normMomDeriv2]
      have hsec := second_deriv_antitone hpq hq hz'.1 hz'.2
      linarith
  have hD'_nonneg : ∀ z ∈ Set.Ico (0 : ℝ) 1, 0 ≤ D' z := by
    intro z hz
    have h0 : D' 0 ≤ D' z := hD'_mono ⟨le_refl 0, zero_lt_one⟩ hz hz.1
    have hD'0 : D' 0 = 0 := by simp [D', normMomDeriv]
    linarith
  have hD_cont : ContinuousOn D (Set.Icc (0 : ℝ) 1) := by
    have hcont_norm : ∀ {r : ℝ}, 1 < r → Continuous (normMom r) := by
      intro r hr
      unfold normMom moment
      have h1 : Continuous (fun z : ℝ => (1 + z) ^ r) :=
        (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by linarith))
      have h2 : Continuous (fun z : ℝ => (1 - z) ^ r) :=
        (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by linarith))
      exact (((h1.add h2).div_const 2).sub continuous_const).div_const _
    exact ((hcont_norm hp).sub (hcont_norm hq1)).continuousOn
  have hD_mono : MonotoneOn D (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hD_cont ?_ ?_
    · intro z hz
      rw [interior_Icc] at hz
      exact (hD_deriv z ⟨le_of_lt hz.1, hz.2⟩).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have hz' : z ∈ Set.Ico (0 : ℝ) 1 := ⟨le_of_lt hz.1, hz.2⟩
      rw [(hD_deriv z hz').deriv]
      exact hD'_nonneg z hz'
  have h0 : D 0 ≤ D x := hD_mono ⟨le_refl 0, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  have hD0 : D 0 = 0 := by simp [D, normMom, moment]
  rw [hD0] at h0
  dsimp only [D, normMom] at h0
  linarith
theorem one_bit_normalized {p q t x : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq : q ≤ 2) (ht : p = 1 + t * (q - 1))
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + t * (moment q x - 1) ≤ (moment p x) ^ (q / p) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hanti := normalized_moment_antitone hp hpq hq hx0 hx1
  have hmul : q * (p - 1) * ((moment q x - 1) / (q * (q - 1))) ≤
      q * (p - 1) * ((moment p x - 1) / (p * (p - 1))) :=
    mul_le_mul_of_nonneg_left hanti (by positivity)
  have ht_eq : t = (p - 1) / (q - 1) := by
    have hq1_ne : q - 1 ≠ 0 := ne_of_gt hq1_pos
    field_simp [hq1_ne]
    linarith
  have hlhs : q * (p - 1) * ((moment q x - 1) / (q * (q - 1))) = t * (moment q x - 1) := by
    rw [ht_eq]
    field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos]
  have hrhs : q * (p - 1) * ((moment p x - 1) / (p * (p - 1))) = (q / p) * (moment p x - 1) := by
    field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos]
  rw [hlhs, hrhs] at hmul
  have hbern : 1 + (q / p) * (moment p x - 1) ≤ (moment p x) ^ (q / p) :=
    bernoulli_rpow ((one_le_div hp_pos).2 hpq) (moment_ge_one (le_of_lt hp) hx0 hx1)
  linarith
theorem one_bit_erasure_pow {p q t a b : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq : q ≤ 2) (ht : p = 1 + t * (q - 1))
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - t) * ((a + b) / 2) ^ q + t * ((a ^ q + b ^ q) / 2) ≤
      ((a ^ p + b ^ p) / 2) ^ (q / p) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hqp_pos : 0 < q / p := div_pos hq_pos hp_pos
  suffices hsym : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ u →
      (1 - t) * ((u + v) / 2) ^ q + t * ((u ^ q + v ^ q) / 2) ≤
        ((u ^ p + v ^ p) / 2) ^ (q / p) by
    rcases le_total b a with hba | hab
    · exact hsym a b ha hb hba
    · simpa [add_comm] using hsym b a hb ha hab
  intro u v hu hv hvu
  by_cases huv : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, Real.zero_rpow (ne_of_gt hq_pos), Real.zero_rpow (ne_of_gt hp_pos),
      Real.zero_rpow (ne_of_gt hqp_pos)]
  · have huv_pos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv)
    set m : ℝ := (u + v) / 2
    set x : ℝ := (u - v) / (u + v)
    have hm_pos : 0 < m := by dsimp [m]; linarith
    have hm_nonneg : 0 ≤ m := le_of_lt hm_pos
    have hx0 : 0 ≤ x := div_nonneg (by linarith) (le_of_lt huv_pos)
    have hx1 : x ≤ 1 := (div_le_one huv_pos).2 (by linarith)
    have hu_eq : u = m * (1 + x) := by
      dsimp [m, x]; field_simp [ne_of_gt huv_pos]; ring
    have hv_eq : v = m * (1 - x) := by
      dsimp [m, x]; field_simp [ne_of_gt huv_pos]; ring
    have h1x : 0 ≤ 1 + x := by linarith
    have h2x : 0 ≤ 1 - x := by linarith
    have hlhs : (1 - t) * m ^ q + t * ((u ^ q + v ^ q) / 2) =
        m ^ q * (1 + t * (moment q x - 1)) := by
      rw [hu_eq, hv_eq, Real.mul_rpow hm_nonneg h1x, Real.mul_rpow hm_nonneg h2x]
      dsimp only [moment]; ring
    have hrhs : ((u ^ p + v ^ p) / 2) ^ (q / p) = m ^ q * (moment p x) ^ (q / p) := by
      rw [hu_eq, hv_eq, Real.mul_rpow hm_nonneg h1x, Real.mul_rpow hm_nonneg h2x]
      have hfac : (m ^ p * (1 + x) ^ p + m ^ p * (1 - x) ^ p) / 2 = m ^ p * moment p x := by
        dsimp only [moment]; ring
      have hmp_nonneg : 0 ≤ m ^ p := Real.rpow_nonneg hm_nonneg p
      have hmom_nonneg : 0 ≤ moment p x := le_trans zero_le_one (moment_ge_one (le_of_lt hp) hx0 hx1)
      rw [hfac, Real.mul_rpow hmp_nonneg hmom_nonneg, ← Real.rpow_mul hm_nonneg,
        mul_div_cancel₀ q (ne_of_gt hp_pos)]
    change (1 - t) * m ^ q + t * ((u ^ q + v ^ q) / 2) ≤ ((u ^ p + v ^ p) / 2) ^ (q / p)
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left (one_bit_normalized hp hpq hq ht hx0 hx1)
      (Real.rpow_nonneg hm_nonneg q)
theorem one_bit_erasure_pow_of_t {q t a b : ℝ}
    (hq1 : 1 < q) (hq2 : q ≤ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - t) * ((a + b) / 2) ^ q + t * ((a ^ q + b ^ q) / 2) ≤
      ((a ^ (1 + t * (q - 1)) + b ^ (1 + t * (q - 1))) / 2) ^ (q / (1 + t * (q - 1))) := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp [Real.rpow_one]
  · have hp : 1 < 1 + t * (q - 1) := by nlinarith
    have hpq : 1 + t * (q - 1) ≤ q := by nlinarith
    exact one_bit_erasure_pow hp hpq hq2 rfl ha hb
theorem two_term_minkowski_rpow {ι : Type*} (s : Finset ι) (w u v : ι → ℝ) {r : ℝ}
    (hr : 1 ≤ r) (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, w i * (u i + v i) ^ r) ^ (1 / r) ≤
      (∑ i ∈ s, w i * u i ^ r) ^ (1 / r) + (∑ i ∈ s, w i * v i ^ r) ^ (1 / r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hSU_nonneg : 0 ≤ ∑ i ∈ s, w i * u i ^ r :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hu i hi) r)
  have hSV_nonneg : 0 ≤ ∑ i ∈ s, w i * v i ^ r :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hv i hi) r)
  set U : ℝ := (∑ i ∈ s, w i * u i ^ r) ^ (1 / r)
  set V : ℝ := (∑ i ∈ s, w i * v i ^ r) ^ (1 / r)
  have hU_nonneg : 0 ≤ U := Real.rpow_nonneg hSU_nonneg (1 / r)
  have hV_nonneg : 0 ≤ V := Real.rpow_nonneg hSV_nonneg (1 / r)
  by_cases hU0 : U = 0
  · have hSU0 : ∑ i ∈ s, w i * u i ^ r = 0 := by
      have hpow : U ^ r = ∑ i ∈ s, w i * u i ^ r := by
        dsimp [U]; rw [← Real.rpow_mul hSU_nonneg, one_div_mul_cancel hr_ne, Real.rpow_one]
      rw [← hpow, hU0, Real.zero_rpow hr_ne]
    have hterm : ∀ i ∈ s, w i * (u i + v i) ^ r = w i * v i ^ r := by
      intro i hi
      have hwu : w i * u i ^ r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
          mul_nonneg (hw j hj) (Real.rpow_nonneg (hu j hj) r)).1 hSU0 i hi
      rcases mul_eq_zero.1 hwu with hwi | hui
      · simp [hwi]
      · have hui0 : u i = 0 := by
          by_contra hne
          have hpos : 0 < u i := lt_of_le_of_ne (hu i hi) (Ne.symm hne)
          exact ne_of_gt (Real.rpow_pos_of_pos hpos r) hui
        simp [hui0]
    rw [Finset.sum_congr rfl hterm, hU0, zero_add]
  · by_cases hV0 : V = 0
    · have hSV0 : ∑ i ∈ s, w i * v i ^ r = 0 := by
        have hpow : V ^ r = ∑ i ∈ s, w i * v i ^ r := by
          dsimp [V]; rw [← Real.rpow_mul hSV_nonneg, one_div_mul_cancel hr_ne, Real.rpow_one]
        rw [← hpow, hV0, Real.zero_rpow hr_ne]
      have hterm : ∀ i ∈ s, w i * (u i + v i) ^ r = w i * u i ^ r := by
        intro i hi
        have hwv : w i * v i ^ r = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
            mul_nonneg (hw j hj) (Real.rpow_nonneg (hv j hj) r)).1 hSV0 i hi
        rcases mul_eq_zero.1 hwv with hwi | hvi
        · simp [hwi]
        · have hvi0 : v i = 0 := by
            by_contra hne
            have hpos : 0 < v i := lt_of_le_of_ne (hv i hi) (Ne.symm hne)
            exact ne_of_gt (Real.rpow_pos_of_pos hpos r) hvi
          simp [hvi0]
      rw [Finset.sum_congr rfl hterm, hV0, add_zero]
    · have hU_pos : 0 < U := lt_of_le_of_ne hU_nonneg (Ne.symm hU0)
      have hV_pos : 0 < V := lt_of_le_of_ne hV_nonneg (Ne.symm hV0)
      have hUV_pos : 0 < U + V := by linarith
      set α : ℝ := U / (U + V)
      set β : ℝ := V / (U + V)
      have hα_nonneg : 0 ≤ α := div_nonneg (le_of_lt hU_pos) (le_of_lt hUV_pos)
      have hβ_nonneg : 0 ≤ β := div_nonneg (le_of_lt hV_pos) (le_of_lt hUV_pos)
      have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [ne_of_gt hUV_pos]
      have hUr : U ^ r = ∑ i ∈ s, w i * u i ^ r := by
        dsimp [U]; rw [← Real.rpow_mul hSU_nonneg, one_div_mul_cancel hr_ne, Real.rpow_one]
      have hVr : V ^ r = ∑ i ∈ s, w i * v i ^ r := by
        dsimp [V]; rw [← Real.rpow_mul hSV_nonneg, one_div_mul_cancel hr_ne, Real.rpow_one]
      have hpt : ∀ i ∈ s,
          w i * ((u i + v i) / (U + V)) ^ r ≤
            α * (w i * (u i / U) ^ r) + β * (w i * (v i / V) ^ r) := by
        intro i hi
        have hconv := (convexOn_rpow hr).2
          (show u i / U ∈ Set.Ici (0 : ℝ) from div_nonneg (hu i hi) (le_of_lt hU_pos))
          (show v i / V ∈ Set.Ici (0 : ℝ) from div_nonneg (hv i hi) (le_of_lt hV_pos))
          hα_nonneg hβ_nonneg hαβ
        have hcomb : α • (u i / U) + β • (v i / V) = (u i + v i) / (U + V) := by
          simp only [smul_eq_mul, α, β]
          field_simp [ne_of_gt hU_pos, ne_of_gt hV_pos, ne_of_gt hUV_pos]
        rw [hcomb] at hconv
        simp only [smul_eq_mul] at hconv
        have hmul := mul_le_mul_of_nonneg_left hconv (hw i hi)
        linarith
      have hsum : ∑ i ∈ s, w i * ((u i + v i) / (U + V)) ^ r ≤ 1 := by
        calc ∑ i ∈ s, w i * ((u i + v i) / (U + V)) ^ r
            ≤ ∑ i ∈ s, (α * (w i * (u i / U) ^ r) + β * (w i * (v i / V) ^ r)) :=
              Finset.sum_le_sum hpt
          _ = α * (∑ i ∈ s, w i * (u i / U) ^ r) + β * (∑ i ∈ s, w i * (v i / V) ^ r) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = α * ((∑ i ∈ s, w i * u i ^ r) / U ^ r) +
              β * ((∑ i ∈ s, w i * v i ^ r) / V ^ r) := by
              congr 2
              · rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [Real.div_rpow (hu i hi) (le_of_lt hU_pos), mul_div_assoc]
              · rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [Real.div_rpow (hv i hi) (le_of_lt hV_pos), mul_div_assoc]
          _ = 1 := by
              rw [← hUr, ← hVr, div_self (ne_of_gt (Real.rpow_pos_of_pos hU_pos r)),
                div_self (ne_of_gt (Real.rpow_pos_of_pos hV_pos r)), mul_one, mul_one, hαβ]
      have hsum_eq : (∑ i ∈ s, w i * (u i + v i) ^ r) / (U + V) ^ r =
          ∑ i ∈ s, w i * ((u i + v i) / (U + V)) ^ r := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Real.div_rpow (by linarith [hu i hi, hv i hi]) (le_of_lt hUV_pos), mul_div_assoc]
      rw [← hsum_eq] at hsum
      have hUVr_pos : 0 < (U + V) ^ r := Real.rpow_pos_of_pos hUV_pos r
      have hbound : ∑ i ∈ s, w i * (u i + v i) ^ r ≤ (U + V) ^ r := (div_le_one hUVr_pos).1 hsum
      have hlhs_nonneg : 0 ≤ ∑ i ∈ s, w i * (u i + v i) ^ r :=
        Finset.sum_nonneg fun i hi =>
          mul_nonneg (hw i hi) (Real.rpow_nonneg (by linarith [hu i hi, hv i hi]) r)
      calc (∑ i ∈ s, w i * (u i + v i) ^ r) ^ (1 / r)
          ≤ ((U + V) ^ r) ^ (1 / r) :=
            Real.rpow_le_rpow hlhs_nonneg hbound (by positivity)
        _ = U + V := by
            rw [← Real.rpow_mul (le_of_lt hUV_pos), mul_one_div_cancel hr_ne, Real.rpow_one]
private def finConsEquiv (α : Type*) (n : ℕ) : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv := fun ⟨a, g⟩ => by
    ext
    · simp
    · simp [Fin.tail]
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]
def erasureWeight {n : ℕ} (t : ℝ) (y : Fin n → Option Bool) : ℝ :=
  ∏ i : Fin n, match y i with
    | none => 1 - t
    | some _ => t / 2
def erasureCond : ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → (Fin n → Option Bool) → ℝ
  | 0, h, _ => h Fin.elim0
  | _ + 1, h, y =>
      match y 0 with
      | none =>
          (erasureCond (fun x' => h (Fin.cons false x')) (Fin.tail y) +
            erasureCond (fun x' => h (Fin.cons true x')) (Fin.tail y)) / 2
      | some b =>
          erasureCond (fun x' => h (Fin.cons b x')) (Fin.tail y)
def compatible {n : ℕ} (y : Fin n → Option Bool) (x : Fin n → Bool) : Prop :=
  ∀ (i : Fin n) (b : Bool), y i = some b → x i = b
instance {n : ℕ} (y : Fin n → Option Bool) (x : Fin n → Bool) : Decidable (compatible y x) := by
  unfold compatible
  infer_instance
def erasedCount {n : ℕ} (y : Fin n → Option Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => y i = none).card
end P358.Erasure
end
end

-- P358Proof.RateSparseErasure
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ}
def projMean (w : Finset (V n)) (T : Finset (Fin n)) (z : Atom n) : ℝ :=
  count w (z.1 \ T) z.2 / (2 : ℝ) ^ (z.1 \ T).card
private def flipBit (i : Fin n) (x : V n) : V n :=
  fun j => if j = i then !(x i) else x j
private lemma flipBit_involutive (i : Fin n) (x : V n) : flipBit i (flipBit i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flipBit, h]
private def fiber (s : Finset (Fin n)) (x : V n) : Finset (V n) :=
  univ.filter fun y => ∀ j ∉ s, y j = x j
private lemma mem_fiber {s : Finset (Fin n)} {x y : V n} :
    y ∈ fiber s x ↔ ∀ j ∉ s, y j = x j := by
  simp [fiber]
private lemma fiber_symm {s : Finset (Fin n)} {x y : V n} :
    y ∈ fiber s x ↔ x ∈ fiber s y := by
  simp only [mem_fiber]
  exact forall_congr' fun _ => forall_congr' fun _ => eq_comm
private lemma fiber_empty (x : V n) : fiber ∅ x = {x} := by
  ext y
  rw [mem_fiber, mem_singleton]
  exact ⟨fun h => funext fun j => h j (notMem_empty j), fun h => h ▸ fun _ _ => rfl⟩
private lemma fiber_univ (x : V n) : fiber (univ : Finset (Fin n)) x = univ := by
  ext y
  simp [mem_fiber]
private lemma flipBit_mem_fiber_iff {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x y : V n) :
    flipBit i y ∈ fiber s (flipBit i x) ↔ y ∈ fiber s x := by
  simp only [mem_fiber, flipBit]
  constructor
  · intro h j hj
    by_cases hji : j = i
    · subst hji
      have := h j hj
      simp only [↓reduceIte] at this
      simpa using congrArg (!·) this
    · simpa [hji] using h j hj
  · intro h j hj
    by_cases hji : j = i
    · subst hji
      simp [h j hj]
    · simpa [hji] using h j hj
private lemma fiber_insert_disjoint {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x : V n) :
    Disjoint (fiber s x) (fiber s (flipBit i x)) := by
  rw [disjoint_left]
  intro y hy1 hy2
  have h1 : y i = x i := (mem_fiber.mp hy1) i hi
  have h2 : y i = !(x i) := by simpa [flipBit] using (mem_fiber.mp hy2) i hi
  have h3 : x i = !(x i) := h1.symm.trans h2
  cases hb : x i <;> simp [hb] at h3
private lemma fiber_insert {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x : V n) :
    fiber (insert i s) x = fiber s x ∪ fiber s (flipBit i x) := by
  ext y
  rw [mem_union, mem_fiber, mem_fiber, mem_fiber]
  constructor
  · intro hy
    by_cases hxi : y i = x i
    · left
      intro j hj
      by_cases hji : j = i
      · exact hji ▸ hxi
      · exact hy j (by simp [hji, hj])
    · right
      intro j hj
      by_cases hji : j = i
      · subst hji
        simp only [flipBit, ↓reduceIte]
        cases ha : y j <;> cases hb : x j <;> simp_all
      · simpa [flipBit, hji] using hy j (by simp [hji, hj])
  · rintro (hy | hy) j hj
    · exact hy j fun h => hj (mem_insert_of_mem h)
    · have hji : j ≠ i := fun h => hj (h ▸ mem_insert_self i s)
      simpa [flipBit, hji] using hy j fun h => hj (mem_insert_of_mem h)
private lemma sum_fiber_flip {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x : V n)
    (f : V n → ℝ) :
    ∑ y ∈ fiber s (flipBit i x), f y = ∑ y ∈ fiber s x, f (flipBit i y) := by
  refine (sum_bij (fun y _ => flipBit i y) ?_ ?_ ?_ ?_).symm
  · intro y hy; exact (flipBit_mem_fiber_iff hi x y).mpr hy
  · intro y₁ _ y₂ _ he
    have := congrArg (flipBit i) he
    simpa [flipBit_involutive] using this
  · intro y hy
    refine ⟨flipBit i y, ?_, flipBit_involutive i y⟩
    have := (flipBit_mem_fiber_iff hi x (flipBit i y)).mp
    rw [flipBit_involutive] at this
    exact this hy
  · intro y _; rfl
private lemma sum_fiber_insert {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x : V n)
    (f : V n → ℝ) :
    ∑ y ∈ fiber (insert i s) x, f y =
      (∑ y ∈ fiber s x, f y) + ∑ y ∈ fiber s x, f (flipBit i y) := by
  rw [fiber_insert hi, sum_union (fiber_insert_disjoint hi x), sum_fiber_flip hi]
private lemma fiber_card (s : Finset (Fin n)) (x : V n) : (fiber s x).card = 2 ^ s.card := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [fiber_empty]
  | @insert i s hi ih =>
    rw [fiber_insert hi, card_union_of_disjoint (fiber_insert_disjoint hi x),
      ih x, ih (flipBit i x), card_insert_of_notMem hi, pow_succ]
    ring
private def condAvg (f : V n → ℝ) (s : Finset (Fin n)) (x : V n) : ℝ :=
  (∑ y ∈ fiber s x, f y) / (2 : ℝ) ^ s.card
private lemma condAvg_nonneg {f : V n → ℝ} (hf : ∀ y, 0 ≤ f y) (s : Finset (Fin n)) (x : V n) :
    0 ≤ condAvg f s x :=
  div_nonneg (sum_nonneg fun y _ => hf y) (by positivity)
private lemma condAvg_empty (f : V n → ℝ) (x : V n) : condAvg f ∅ x = f x := by
  simp [condAvg, fiber_empty]
private lemma condAvg_univ (f : V n → ℝ) (x : V n) :
    condAvg f (univ : Finset (Fin n)) x = (∑ y : V n, f y) / (2 : ℝ) ^ n := by
  simp [condAvg, fiber_univ]
private lemma condAvg_insert {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (f : V n → ℝ) (x : V n) :
    condAvg f (insert i s) x = (condAvg f s x + condAvg f s (flipBit i x)) / 2 := by
  unfold condAvg
  rw [sum_fiber_insert hi, ← sum_fiber_flip hi, card_insert_of_notMem hi, pow_succ]
  ring
private lemma condAvg_insert_flip {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (f : V n → ℝ)
    (x : V n) :
    condAvg f (insert i s) (flipBit i x) = condAvg f (insert i s) x := by
  rw [condAvg_insert hi, condAvg_insert hi, flipBit_involutive, add_comm]
private lemma sum_univ_condAvg (f : V n → ℝ) (s : Finset (Fin n)) :
    ∑ x : V n, condAvg f s x = ∑ x : V n, f x := by
  unfold condAvg
  rw [← sum_div]
  have hswap : ∑ x : V n, ∑ y ∈ fiber s x, f y = (2 : ℝ) ^ s.card * ∑ y : V n, f y := by
    calc ∑ x : V n, ∑ y ∈ fiber s x, f y
        = ∑ x : V n, ∑ y : V n, if y ∈ fiber s x then f y else 0 := by
          refine sum_congr rfl fun x _ => ?_
          simp only [sum_ite_mem, univ_inter]
      _ = ∑ y : V n, ∑ x : V n, if x ∈ fiber s y then f y else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
          simp only [fiber_symm]
      _ = ∑ y : V n, ((fiber s y).card : ℝ) * f y := by
          refine sum_congr rfl fun y _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ s.card * ∑ y : V n, f y := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [fiber_card]
          push_cast
          rfl
  rw [hswap, mul_div_cancel_left₀ _ (by positivity)]
private def ind (w : Finset (V n)) (x : V n) : ℝ :=
  if x ∈ w then 1 else 0
private lemma ind_nonneg (w : Finset (V n)) (x : V n) : 0 ≤ ind w x := by
  unfold ind; split <;> norm_num
private lemma ind_rpow (w : Finset (V n)) {p : ℝ} (hp : 0 < p) (x : V n) :
    (ind w x) ^ p = ind w x := by
  unfold ind
  split
  · exact Real.one_rpow p
  · exact Real.zero_rpow (ne_of_gt hp)
private lemma condAvg_ind (w : Finset (V n)) (s : Finset (Fin n)) (x : V n) :
    condAvg (ind w) s x = count w s x / (2 : ℝ) ^ s.card := by
  unfold condAvg count
  congr 1
  have hfilt : (fiber s x).filter (fun y => y ∈ w) = cell w s x := by
    ext y
    simp [mem_filter, mem_fiber, mem_cell, and_comm]
  rw [← hfilt, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  unfold ind
  split <;> simp
private lemma sum_univ_ind (w : Finset (V n)) : ∑ x : V n, ind w x = (w.card : ℝ) := by
  unfold ind
  rw [← sum_filter]
  simp
private lemma maskWeight_nonneg {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (U s : Finset (Fin n)) : 0 ≤ maskWeight h U s := by
  unfold maskWeight
  refine prod_nonneg fun i _ => ?_
  split <;> linarith
private lemma maskWeight_insert_notMem {h : ℝ} {U s : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ U) (hs : s ⊆ U) :
    maskWeight h (insert i U) s = (1 - h) * maskWeight h U s := by
  have his : i ∉ s := fun h' => hi (hs h')
  unfold maskWeight
  rw [prod_insert hi, if_neg his]
private lemma maskWeight_insert_mem {h : ℝ} {U s : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ U) :
    maskWeight h (insert i U) (insert i s) = h * maskWeight h U s := by
  unfold maskWeight
  rw [prod_insert hi, if_pos (mem_insert_self i s)]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  have hki : k ≠ i := fun e => hi (e ▸ hk)
  simp [hki]
private lemma sum_maskWeight (h : ℝ) (U : Finset (Fin n)) :
    ∑ s ∈ U.powerset, maskWeight h U s = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [maskWeight]
  | @insert i U hi ih =>
    rw [sum_powerset_insert hi]
    have h1 : ∑ s ∈ U.powerset, maskWeight h (insert i U) s = (1 - h) * ∑ s ∈ U.powerset, maskWeight h U s := by
      rw [mul_sum]
      exact sum_congr rfl fun s hs => maskWeight_insert_notMem hi (mem_powerset.mp hs)
    have h2 : ∑ s ∈ U.powerset, maskWeight h (insert i U) (insert i s) =
        h * ∑ s ∈ U.powerset, maskWeight h U s := by
      rw [mul_sum]
      exact sum_congr rfl fun s _ => maskWeight_insert_mem hi
    rw [h1, h2, ih]
    ring
private lemma sum_maskWeight_sdiff (h : ℝ) (T : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ s : Finset (Fin n), maskWeight h univ s * F (s \ T) =
      ∑ u ∈ (univ \ T).powerset, maskWeight h (univ \ T) u * F u := by
  have huniv : (univ : Finset (Fin n)) = (univ \ T) ∪ T := by
    ext i; by_cases hi : i ∈ T <;> simp [hi]
  have hdisj : Disjoint (univ \ T) T := sdiff_disjoint
  have hbij :
      ∑ s : Finset (Fin n), maskWeight h univ s * F (s \ T) =
        ∑ p ∈ (univ \ T).powerset ×ˢ T.powerset,
          maskWeight h univ (p.1 ∪ p.2) * F ((p.1 ∪ p.2) \ T) := by
    refine (sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_).symm
    · intro p _; exact mem_univ _
    · intro p₁ hp₁ p₂ hp₂ he
      have hu₁ : p₁.1 ⊆ univ \ T := mem_powerset.mp (mem_product.mp hp₁).1
      have hv₁ : p₁.2 ⊆ T := mem_powerset.mp (mem_product.mp hp₁).2
      have hu₂ : p₂.1 ⊆ univ \ T := mem_powerset.mp (mem_product.mp hp₂).1
      have hv₂ : p₂.2 ⊆ T := mem_powerset.mp (mem_product.mp hp₂).2
      have h1 : p₁.1 = p₂.1 := by
        ext i
        have hi := Finset.ext_iff.mp he i
        by_cases hT : i ∈ T
        · have h1' : i ∉ p₁.1 := fun h => (mem_sdiff.mp (hu₁ h)).2 hT
          have h2' : i ∉ p₂.1 := fun h => (mem_sdiff.mp (hu₂ h)).2 hT
          simp [h1', h2']
        · have h1' : i ∉ p₁.2 := fun h => hT (hv₁ h)
          have h2' : i ∉ p₂.2 := fun h => hT (hv₂ h)
          simpa [h1', h2'] using hi
      have h2 : p₁.2 = p₂.2 := by
        ext i
        have hi := Finset.ext_iff.mp he i
        by_cases hT : i ∈ T
        · have h1' : i ∉ p₁.1 := fun h => (mem_sdiff.mp (hu₁ h)).2 hT
          have h2' : i ∉ p₂.1 := fun h => (mem_sdiff.mp (hu₂ h)).2 hT
          simpa [h1', h2'] using hi
        · have h1' : i ∉ p₁.2 := fun h => hT (hv₁ h)
          have h2' : i ∉ p₂.2 := fun h => hT (hv₂ h)
          simp [h1', h2']
      exact Prod.ext h1 h2
    · intro s _
      refine ⟨(s \ T, s ∩ T), mem_product.mpr ⟨mem_powerset.mpr ?_, mem_powerset.mpr inter_subset_right⟩, ?_⟩
      · intro i hi; exact mem_sdiff.mpr ⟨mem_univ i, (mem_sdiff.mp hi).2⟩
      · exact sdiff_union_inter s T
    · intro p _; rfl
  rw [hbij, sum_product]
  refine sum_congr rfl fun u hu => ?_
  have hu_sub : u ⊆ univ \ T := mem_powerset.mp hu
  have hsum_v :
      ∑ v ∈ T.powerset, maskWeight h univ (u ∪ v) * F ((u ∪ v) \ T) =
        (∑ v ∈ T.powerset, maskWeight h T v) * (maskWeight h (univ \ T) u * F u) := by
    rw [sum_mul]
    refine sum_congr rfl fun v hv => ?_
    have hv_sub : v ⊆ T := mem_powerset.mp hv
    have hsdiff : (u ∪ v) \ T = u := by
      ext i
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hiu | hiv, hT⟩
        · exact hiu
        · exact (hT (hv_sub hiv)).elim
      · intro hiu
        exact ⟨Or.inl hiu, (mem_sdiff.mp (hu_sub hiu)).2⟩
    have hmw : maskWeight h univ (u ∪ v) = maskWeight h (univ \ T) u * maskWeight h T v := by
      unfold maskWeight
      conv_lhs => rw [huniv, prod_union hdisj]
      congr 1
      · refine prod_congr rfl fun i hi => ?_
        have hnv : i ∉ v := fun hv' => (mem_sdiff.mp hi).2 (hv_sub hv')
        simp [hnv]
      · refine prod_congr rfl fun i hi => ?_
        have hnu : i ∉ u := fun hu' => (mem_sdiff.mp (hu_sub hu')).2 hi
        simp [hnu]
    rw [hsdiff, hmw]
    ring
  rw [hsum_v, sum_maskWeight, one_mul]
private theorem erasure_fiber_sq {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    {f : V n → ℝ} (hf : ∀ x, 0 ≤ f x) (U : Finset (Fin n)) (x : V n) :
    ∑ s ∈ U.powerset, maskWeight h U s * condAvg (fun y => (condAvg f s y) ^ 2) U x ≤
      (condAvg (fun y => f y ^ (2 - h)) U x) ^ ((2 : ℝ) / (2 - h)) := by
  set p : ℝ := 2 - h
  have hp_ge : 1 ≤ p := by dsimp [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hr : 1 ≤ (2 : ℝ) / p := (one_le_div hp_pos).2 (by dsimp [p]; linarith)
  have hr_pos : 0 < (2 : ℝ) / p := div_pos two_pos hp_pos
  have ht0 : 0 ≤ 1 - h := by linarith
  have ht1 : 1 - h ≤ 1 := by linarith
  induction U using Finset.induction_on generalizing x with
  | empty =>
    simp only [powerset_empty, sum_singleton, maskWeight, prod_empty, one_mul, condAvg_empty]
    rw [← Real.rpow_mul (hf x), mul_div_cancel₀ (2 : ℝ) (ne_of_gt hp_pos), Real.rpow_two]
  | @insert i U hi ih =>
    let A : Finset (Fin n) → V n → ℝ := fun s y => condAvg f s y
    let B : Finset (Fin n) → V n → ℝ := fun s y => condAvg f s (flipBit i y)
    have hA_nonneg : ∀ s y, 0 ≤ A s y := fun s y => condAvg_nonneg hf s y
    have hB_nonneg : ∀ s y, 0 ≤ B s y := fun s y => condAvg_nonneg hf s (flipBit i y)
    have hsplit :
        ∑ s ∈ (insert i U).powerset,
            maskWeight h (insert i U) s * condAvg (fun y => (condAvg f s y) ^ 2) (insert i U) x =
          ∑ q ∈ U.powerset ×ˢ fiber U x,
            (maskWeight h U q.1 / (2 : ℝ) ^ U.card) *
              (h * ((A q.1 q.2 + B q.1 q.2) / 2) ^ 2 +
                (1 - h) * (((A q.1 q.2) ^ 2 + (B q.1 q.2) ^ 2) / 2)) := by
      rw [sum_powerset_insert hi, sum_product]
      have havg : ∀ g : V n → ℝ,
          condAvg g (insert i U) x =
            (∑ y ∈ fiber U x, (g y + g (flipBit i y))) / ((2 : ℝ) ^ U.card * 2) := by
        intro g
        unfold condAvg
        rw [sum_fiber_insert hi, card_insert_of_notMem hi, pow_succ, ← sum_add_distrib]
      have hnot :
          ∑ s ∈ U.powerset,
              maskWeight h (insert i U) s *
                condAvg (fun y => (condAvg f s y) ^ 2) (insert i U) x =
            ∑ s ∈ U.powerset, ∑ y ∈ fiber U x,
              (maskWeight h U s / (2 : ℝ) ^ U.card) *
                ((1 - h) * (((A s y) ^ 2 + (B s y) ^ 2) / 2)) := by
        refine sum_congr rfl fun s hs => ?_
        rw [maskWeight_insert_notMem hi (mem_powerset.mp hs), havg, ← mul_div_assoc, mul_sum, sum_div]
        refine sum_congr rfl fun y _ => ?_
        dsimp only [A, B]
        ring
      have hmem :
          ∑ s ∈ U.powerset,
              maskWeight h (insert i U) (insert i s) *
                condAvg (fun y => (condAvg f (insert i s) y) ^ 2) (insert i U) x =
            ∑ s ∈ U.powerset, ∑ y ∈ fiber U x,
              (maskWeight h U s / (2 : ℝ) ^ U.card) *
                (h * ((A s y + B s y) / 2) ^ 2) := by
        refine sum_congr rfl fun s hs => ?_
        have his : i ∉ s := fun h' => hi (mem_powerset.mp hs h')
        rw [maskWeight_insert_mem hi, havg, ← mul_div_assoc, mul_sum, sum_div]
        refine sum_congr rfl fun y _ => ?_
        rw [condAvg_insert_flip his, condAvg_insert his]
        dsimp only [A, B]
        ring
      rw [hnot, hmem, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      ring
    have hstep1 :
        ∑ q ∈ U.powerset ×ˢ fiber U x,
            (maskWeight h U q.1 / (2 : ℝ) ^ U.card) *
              (h * ((A q.1 q.2 + B q.1 q.2) / 2) ^ 2 +
                (1 - h) * (((A q.1 q.2) ^ 2 + (B q.1 q.2) ^ 2) / 2)) ≤
          ∑ q ∈ U.powerset ×ˢ fiber U x,
            (maskWeight h U q.1 / (2 : ℝ) ^ U.card) *
              (((A q.1 q.2) ^ p + (B q.1 q.2) ^ p) / 2) ^ ((2 : ℝ) / p) := by
      refine sum_le_sum fun q _ => ?_
      have hw_nonneg : 0 ≤ maskWeight h U q.1 / (2 : ℝ) ^ U.card :=
        div_nonneg (maskWeight_nonneg hh0 hh1 U q.1) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ hw_nonneg
      have h1bit := P358.Erasure.one_bit_erasure_pow_of_t
        (q := 2) (t := 1 - h) (by norm_num) le_rfl ht0 ht1 (hA_nonneg q.1 q.2) (hB_nonneg q.1 q.2)
      have h1h : (1 : ℝ) - (1 - h) = h := by ring
      have hp_eq : (1 : ℝ) + (1 - h) * (2 - 1) = p := by dsimp [p]; ring
      rw [h1h, hp_eq, Real.rpow_two, Real.rpow_two, Real.rpow_two] at h1bit
      exact h1bit
    let W : Finset (Fin n) × V n → ℝ := fun q => maskWeight h U q.1 / (2 : ℝ) ^ U.card
    let u : Finset (Fin n) × V n → ℝ := fun q => (A q.1 q.2) ^ p / 2
    let v : Finset (Fin n) × V n → ℝ := fun q => (B q.1 q.2) ^ p / 2
    let idx := U.powerset ×ˢ fiber U x
    have hW_nonneg : ∀ q ∈ idx, 0 ≤ W q := fun q _ =>
      div_nonneg (maskWeight_nonneg hh0 hh1 U q.1) (by positivity)
    have hu_nonneg : ∀ q ∈ idx, 0 ≤ u q := fun q _ =>
      div_nonneg (Real.rpow_nonneg (hA_nonneg q.1 q.2) p) (by norm_num)
    have hv_nonneg : ∀ q ∈ idx, 0 ≤ v q := fun q _ =>
      div_nonneg (Real.rpow_nonneg (hB_nonneg q.1 q.2) p) (by norm_num)
    have hmink := P358.Erasure.two_term_minkowski_rpow idx W u v hr hW_nonneg hu_nonneg hv_nonneg
    have hrew_uv : ∀ q, u q + v q = ((A q.1 q.2) ^ p + (B q.1 q.2) ^ p) / 2 := fun q => by
      dsimp [u, v]; ring
    have hrew_u : ∀ q, (u q) ^ ((2 : ℝ) / p) = (A q.1 q.2) ^ 2 / (2 : ℝ) ^ ((2 : ℝ) / p) := fun q => by
      dsimp [u]
      rw [Real.div_rpow (Real.rpow_nonneg (hA_nonneg q.1 q.2) p) (by norm_num),
        ← Real.rpow_mul (hA_nonneg q.1 q.2), mul_div_cancel₀ (2 : ℝ) (ne_of_gt hp_pos), Real.rpow_two]
    have hrew_v : ∀ q, (v q) ^ ((2 : ℝ) / p) = (B q.1 q.2) ^ 2 / (2 : ℝ) ^ ((2 : ℝ) / p) := fun q => by
      dsimp [v]
      rw [Real.div_rpow (Real.rpow_nonneg (hB_nonneg q.1 q.2) p) (by norm_num),
        ← Real.rpow_mul (hB_nonneg q.1 q.2), mul_div_cancel₀ (2 : ℝ) (ne_of_gt hp_pos), Real.rpow_two]
    let LHS_x : ℝ := ∑ s ∈ U.powerset, maskWeight h U s * condAvg (fun y => (condAvg f s y) ^ 2) U x
    let LHS_fx : ℝ := ∑ s ∈ U.powerset,
      maskWeight h U s * condAvg (fun y => (condAvg f s y) ^ 2) U (flipBit i x)
    have hLHS_x_nonneg : 0 ≤ LHS_x :=
      sum_nonneg fun s _ =>
        mul_nonneg (maskWeight_nonneg hh0 hh1 U s)
          (condAvg_nonneg (fun y => sq_nonneg _) U x)
    have hLHS_fx_nonneg : 0 ≤ LHS_fx :=
      sum_nonneg fun s _ =>
        mul_nonneg (maskWeight_nonneg hh0 hh1 U s)
          (condAvg_nonneg (fun y => sq_nonneg _) U (flipBit i x))
    have hSumA : ∑ q ∈ idx, W q * (A q.1 q.2) ^ 2 = LHS_x := by
      dsimp only [idx, W, A, LHS_x]
      rw [sum_product]
      refine sum_congr rfl fun s _ => ?_
      dsimp only
      rw [← mul_sum]
      change maskWeight h U s / (2 : ℝ) ^ U.card * ∑ y ∈ fiber U x, (condAvg f s y) ^ 2 =
        maskWeight h U s * ((∑ y ∈ fiber U x, (condAvg f s y) ^ 2) / (2 : ℝ) ^ U.card)
      ring
    have hSumB : ∑ q ∈ idx, W q * (B q.1 q.2) ^ 2 = LHS_fx := by
      dsimp only [idx, W, B, LHS_fx]
      rw [sum_product]
      refine sum_congr rfl fun s _ => ?_
      dsimp only
      rw [← mul_sum, ← sum_fiber_flip hi x (fun y => (condAvg f s y) ^ 2)]
      change maskWeight h U s / (2 : ℝ) ^ U.card * ∑ y ∈ fiber U (flipBit i x), (condAvg f s y) ^ 2 =
        maskWeight h U s * ((∑ y ∈ fiber U (flipBit i x), (condAvg f s y) ^ 2) / (2 : ℝ) ^ U.card)
      ring
    have hS_u : (∑ q ∈ idx, W q * (u q) ^ ((2 : ℝ) / p)) ^ (1 / ((2 : ℝ) / p)) =
        LHS_x ^ (p / 2) / 2 := by
      have h1 : ∑ q ∈ idx, W q * (u q) ^ ((2 : ℝ) / p) = LHS_x / (2 : ℝ) ^ ((2 : ℝ) / p) := by
        rw [← hSumA, sum_div]
        exact sum_congr rfl fun q _ => by rw [hrew_u, mul_div_assoc]
      rw [h1, Real.div_rpow hLHS_x_nonneg (Real.rpow_nonneg (by norm_num) ((2 : ℝ) / p)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one, one_div_div]
    have hS_v : (∑ q ∈ idx, W q * (v q) ^ ((2 : ℝ) / p)) ^ (1 / ((2 : ℝ) / p)) =
        LHS_fx ^ (p / 2) / 2 := by
      have h1 : ∑ q ∈ idx, W q * (v q) ^ ((2 : ℝ) / p) = LHS_fx / (2 : ℝ) ^ ((2 : ℝ) / p) := by
        rw [← hSumB, sum_div]
        exact sum_congr rfl fun q _ => by rw [hrew_v, mul_div_assoc]
      rw [h1, Real.div_rpow hLHS_fx_nonneg (Real.rpow_nonneg (by norm_num) ((2 : ℝ) / p)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one, one_div_div]
    have hih_x : LHS_x ^ (p / 2) ≤ condAvg (fun y => f y ^ p) U x := by
      have h := Real.rpow_le_rpow hLHS_x_nonneg (ih x) (by positivity : (0 : ℝ) ≤ p / 2)
      have havg_nn : 0 ≤ condAvg (fun y => f y ^ p) U x :=
        condAvg_nonneg (fun y => Real.rpow_nonneg (hf y) p) U x
      rw [← Real.rpow_mul havg_nn] at h
      have hexp : (2 : ℝ) / p * (p / 2) = 1 := by field_simp [ne_of_gt hp_pos]
      rw [hexp, Real.rpow_one] at h
      exact h
    have hih_fx : LHS_fx ^ (p / 2) ≤ condAvg (fun y => f y ^ p) U (flipBit i x) := by
      have h := Real.rpow_le_rpow hLHS_fx_nonneg (ih (flipBit i x))
        (by positivity : (0 : ℝ) ≤ p / 2)
      have havg_nn : 0 ≤ condAvg (fun y => f y ^ p) U (flipBit i x) :=
        condAvg_nonneg (fun y => Real.rpow_nonneg (hf y) p) U (flipBit i x)
      rw [← Real.rpow_mul havg_nn] at h
      have hexp : (2 : ℝ) / p * (p / 2) = 1 := by field_simp [ne_of_gt hp_pos]
      rw [hexp, Real.rpow_one] at h
      exact h
    have hmid_nn : 0 ≤ ∑ q ∈ idx, W q * (u q + v q) ^ ((2 : ℝ) / p) :=
      sum_nonneg fun q hq =>
        mul_nonneg (hW_nonneg q hq)
          (Real.rpow_nonneg (add_nonneg (hu_nonneg q hq) (hv_nonneg q hq)) ((2 : ℝ) / p))
    have hchain :
        (∑ q ∈ idx, W q * (u q + v q) ^ ((2 : ℝ) / p)) ^ (1 / ((2 : ℝ) / p)) ≤
          condAvg (fun y => f y ^ p) (insert i U) x := by
      calc (∑ q ∈ idx, W q * (u q + v q) ^ ((2 : ℝ) / p)) ^ (1 / ((2 : ℝ) / p))
          ≤ (∑ q ∈ idx, W q * (u q) ^ ((2 : ℝ) / p)) ^ (1 / ((2 : ℝ) / p)) +
            (∑ q ∈ idx, W q * (v q) ^ ((2 : ℝ) / p)) ^ (1 / ((2 : ℝ) / p)) := hmink
        _ = LHS_x ^ (p / 2) / 2 + LHS_fx ^ (p / 2) / 2 := by rw [hS_u, hS_v]
        _ ≤ condAvg (fun y => f y ^ p) U x / 2 +
            condAvg (fun y => f y ^ p) U (flipBit i x) / 2 := by linarith
        _ = condAvg (fun y => f y ^ p) (insert i U) x := by
            rw [condAvg_insert hi]; ring
    have hback := Real.rpow_le_rpow
      (Real.rpow_nonneg hmid_nn (1 / ((2 : ℝ) / p))) hchain (le_of_lt hr_pos)
    rw [← Real.rpow_mul hmid_nn, one_div_mul_cancel (ne_of_gt hr_pos), Real.rpow_one] at hback
    have hrew_sum :
        ∑ q ∈ idx, W q * (((A q.1 q.2) ^ p + (B q.1 q.2) ^ p) / 2) ^ ((2 : ℝ) / p) =
          ∑ q ∈ idx, W q * (u q + v q) ^ ((2 : ℝ) / p) :=
      sum_congr rfl fun q _ => by rw [hrew_uv]
    rw [hsplit]
    exact le_trans hstep1 (hrew_sum ▸ hback)
private lemma erasure_subset_avg_sq {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (w : Finset (V n)) (U : Finset (Fin n)) :
    ∑ s ∈ U.powerset, maskWeight h U s *
        ((∑ x : V n, (condAvg (ind w) s x) ^ 2) / (2 : ℝ) ^ n) ≤
      (∑ x : V n, (condAvg (ind w) U x) ^ ((2 : ℝ) / (2 - h))) / (2 : ℝ) ^ n := by
  have hp_pos : 0 < 2 - h := by linarith
  have havg_lhs :
      ∑ s ∈ U.powerset, maskWeight h U s *
          ((∑ x : V n, (condAvg (ind w) s x) ^ 2) / (2 : ℝ) ^ n) =
        (∑ x : V n, ∑ s ∈ U.powerset,
          maskWeight h U s * condAvg (fun y => (condAvg (ind w) s y) ^ 2) U x) / (2 : ℝ) ^ n := by
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum, mul_div_assoc, sum_univ_condAvg]
  rw [havg_lhs]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine sum_le_sum fun x _ => ?_
  have hfib := erasure_fiber_sq hh0 hh1 (ind_nonneg w) U x
  have hind : (fun y => (ind w y) ^ (2 - h)) = ind w := funext fun y => ind_rpow w hp_pos y
  rw [hind] at hfib
  exact hfib
lemma condAvg_le_prob_winner {P : V n → Prop} {w : Finset (V n)} (hw : w ⊆ wins P)
    (T : Finset (Fin n)) (x : V n) :
    count w (univ \ T) x / (2 : ℝ) ^ (univ \ T).card ≤ prob (Winner P T) := by
  let combine : V n × V n → V n := fun p j => if j ∈ T then p.2 j else p.1 j
  have hcard_le : (cell w (univ \ T) x ×ˢ fiber T x).card ≤ (wins (Winner P T)).card := by
    refine card_le_card_of_injOn combine ?_ ?_
    · intro p hp
      have hy : p.1 ∈ cell w (univ \ T) x := (mem_product.mp hp).1
      have hyp : P p.1 := by
        have hyw : p.1 ∈ wins P := hw (mem_cell.mp hy).1
        simpa [wins] using hyw
      have hwin : Winner P T (combine p) := by
        refine ⟨p.1, hyp, fun j hj => ?_⟩
        simp [combine, hj]
      simpa [wins] using hwin
    · intro p₁ hp₁ p₂ hp₂ he
      have hy₁ := mem_cell.mp (mem_product.mp hp₁).1
      have hz₁ := mem_fiber.mp (mem_product.mp hp₁).2
      have hy₂ := mem_cell.mp (mem_product.mp hp₂).1
      have hz₂ := mem_fiber.mp (mem_product.mp hp₂).2
      have h1 : p₁.1 = p₂.1 := by
        funext j
        by_cases hj : j ∈ T
        · have hj' : j ∉ (univ \ T : Finset (Fin n)) := by simp [hj]
          exact (hy₁.2 j hj').trans (hy₂.2 j hj').symm
        · have := congrFun he j
          simpa [combine, hj] using this
      have h2 : p₁.2 = p₂.2 := by
        funext j
        by_cases hj : j ∈ T
        · have := congrFun he j
          simpa [combine, hj] using this
        · exact (hz₁ j hj).trans (hz₂ j hj).symm
      exact Prod.ext h1 h2
  rw [card_product, fiber_card] at hcard_le
  have hcard_real : count w (univ \ T) x * (2 : ℝ) ^ T.card ≤ ((wins (Winner P T)).card : ℝ) := by
    unfold count
    exact_mod_cast hcard_le
  have hsum_card : (univ \ T).card + T.card = n := by
    have h := card_sdiff_add_card_eq_card (subset_univ T)
    simpa [card_fin] using h
  have hpow : (2 : ℝ) ^ (univ \ T).card * (2 : ℝ) ^ T.card = (2 : ℝ) ^ n := by
    rw [← pow_add, hsum_card]
  rw [prob_wins, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← hpow]
  have hmul := mul_le_mul_of_nonneg_right hcard_real (show (0 : ℝ) ≤ (2 : ℝ) ^ (univ \ T).card by positivity)
  linarith
theorem fixed_group_erasure_sq_of_h
    (P : V n → Prop) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    {w : Finset (V n)} (hw : w ⊆ wins P) (T : Finset (Fin n)) :
    ∑ z : Atom n, (maskWeight h univ z.1 / (2 : ℝ) ^ n) * (projMean w T z) ^ 2 ≤
      (prob (Winner P T)) ^ (h / (2 - h)) * ((w.card : ℝ) / (2 : ℝ) ^ n) := by
  have hp_pos : 0 < 2 - h := by linarith
  have hexp : (2 : ℝ) / (2 - h) = h / (2 - h) + 1 := by
    field_simp [ne_of_gt hp_pos]; ring
  have hlhs_eq :
      ∑ z : Atom n, (maskWeight h univ z.1 / (2 : ℝ) ^ n) * (projMean w T z) ^ 2 =
        ∑ u ∈ (univ \ T).powerset, maskWeight h (univ \ T) u *
          ((∑ x : V n, (condAvg (ind w) u x) ^ 2) / (2 : ℝ) ^ n) := by
    rw [Fintype.sum_prod_type]
    have hrew :
        ∑ s : Finset (Fin n), ∑ x : V n,
            (maskWeight h univ s / (2 : ℝ) ^ n) * (projMean w T (s, x)) ^ 2 =
          ∑ s : Finset (Fin n), maskWeight h univ s *
            ((∑ x : V n, (condAvg (ind w) (s \ T) x) ^ 2) / (2 : ℝ) ^ n) := by
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc]
      congr 2
      refine sum_congr rfl fun x _ => ?_
      rw [projMean, condAvg_ind]
    rw [hrew]
    exact sum_maskWeight_sdiff h T fun u => (∑ x : V n, (condAvg (ind w) u x) ^ 2) / (2 : ℝ) ^ n
  rw [hlhs_eq]
  calc ∑ u ∈ (univ \ T).powerset, maskWeight h (univ \ T) u *
          ((∑ x : V n, (condAvg (ind w) u x) ^ 2) / (2 : ℝ) ^ n)
      ≤ (∑ x : V n, (condAvg (ind w) (univ \ T) x) ^ ((2 : ℝ) / (2 - h))) / (2 : ℝ) ^ n :=
        erasure_subset_avg_sq hh0 hh1 w (univ \ T)
    _ ≤ (∑ x : V n, (prob (Winner P T)) ^ (h / (2 - h)) * condAvg (ind w) (univ \ T) x) /
          (2 : ℝ) ^ n := by
        refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
        have hA_nn : 0 ≤ condAvg (ind w) (univ \ T) x := condAvg_nonneg (ind_nonneg w) _ x
        have hAB : condAvg (ind w) (univ \ T) x ≤ prob (Winner P T) := by
          rw [condAvg_ind]
          exact condAvg_le_prob_winner hw T x
        by_cases hA0 : condAvg (ind w) (univ \ T) x = 0
        · rw [hA0, Real.zero_rpow (ne_of_gt (div_pos two_pos hp_pos)), mul_zero]
        · have hA_pos : 0 < condAvg (ind w) (univ \ T) x := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          rw [hexp, Real.rpow_add hA_pos, Real.rpow_one]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hA_nn hAB (div_nonneg hh0 (le_of_lt hp_pos))) hA_nn
    _ = (prob (Winner P T)) ^ (h / (2 - h)) * ((w.card : ℝ) / (2 : ℝ) ^ n) := by
        rw [← mul_sum, sum_univ_condAvg, sum_univ_ind, mul_div_assoc]
theorem fixed_group_erasure_sq
    (P : V n → Prop) (j : ℕ) {w : Finset (V n)} (hw : w ⊆ wins P) (T : Finset (Fin n)) :
    ∑ z : Atom n, (maskWeight ((1 / 2 : ℝ) ^ (j + 1)) univ z.1 / (2 : ℝ) ^ n) *
        (projMean w T z) ^ 2 ≤
      (prob (Winner P T)) ^ (((1 / 2 : ℝ) ^ (j + 1)) / (2 - (1 / 2 : ℝ) ^ (j + 1))) *
        ((w.card : ℝ) / (2 : ℝ) ^ n) :=
  fixed_group_erasure_sq_of_h P
    (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
    hw T
theorem empty_group_erasure_sq_of_h
    {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (w : Finset (V n)) :
    ∑ z : Atom n, (maskWeight h univ z.1 / (2 : ℝ) ^ n) *
        (count w z.1 z.2 / (2 : ℝ) ^ z.1.card) ^ 2 ≤
      ((w.card : ℝ) / (2 : ℝ) ^ n) ^ ((2 : ℝ) / (2 - h)) := by
  have hlhs_eq :
      ∑ z : Atom n, (maskWeight h univ z.1 / (2 : ℝ) ^ n) *
          (count w z.1 z.2 / (2 : ℝ) ^ z.1.card) ^ 2 =
        ∑ s ∈ (univ : Finset (Fin n)).powerset, maskWeight h univ s *
          ((∑ x : V n, (condAvg (ind w) s x) ^ 2) / (2 : ℝ) ^ n) := by
    rw [Fintype.sum_prod_type]
    have hall : (univ : Finset (Fin n)).powerset = univ := by ext s; simp
    rw [hall]
    refine sum_congr rfl fun s _ => ?_
    dsimp only
    rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc]
    congr 2
    refine sum_congr rfl fun x _ => ?_
    rw [condAvg_ind]
  rw [hlhs_eq]
  have hsub := erasure_subset_avg_sq hh0 hh1 w (univ : Finset (Fin n))
  have hrhs_eq :
      (∑ x : V n, (condAvg (ind w) (univ : Finset (Fin n)) x) ^ ((2 : ℝ) / (2 - h))) / (2 : ℝ) ^ n =
        ((w.card : ℝ) / (2 : ℝ) ^ n) ^ ((2 : ℝ) / (2 - h)) := by
    have hconst : ∀ x : V n, condAvg (ind w) (univ : Finset (Fin n)) x = (w.card : ℝ) / (2 : ℝ) ^ n := by
      intro x
      rw [condAvg_univ, sum_univ_ind]
    simp_rw [hconst]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
  rw [← hrhs_eq]
  exact hsub
theorem empty_group_erasure_sq (j : ℕ) (w : Finset (V n)) :
    ∑ z : Atom n, (maskWeight ((1 / 2 : ℝ) ^ (j + 1)) univ z.1 / (2 : ℝ) ^ n) *
        (count w z.1 z.2 / (2 : ℝ) ^ z.1.card) ^ 2 ≤
      ((w.card : ℝ) / (2 : ℝ) ^ n) ^ ((2 : ℝ) / (2 - (1 / 2 : ℝ) ^ (j + 1))) :=
  empty_group_erasure_sq_of_h (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) w
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseMean
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ} {P : V n → Prop}
private lemma small_group_power {S : Finset (Fin n)} {r : ℝ} (hp : 0 < prob P)
    (hs : prob (Winner P S) / prob P ≤ exp 1) (hr : 0 ≤ r) :
    prob (Winner P S) ^ r ≤ exp (-(r * (log (1 / prob P) - 1))) := by
  calc
    _ ≤ (exp 1 * prob P) ^ r :=
      rpow_le_rpow (prob_nn _) ((div_le_iff₀ hp).mp hs) hr
    _ = _ := by
      rw [rpow_def_of_pos (mul_pos (exp_pos _) hp), log_mul (exp_pos _).ne' hp.ne',
        log_exp, one_div, log_inv]
      congr 1
      ring
theorem slice_mean_bound (j : ℕ) {g : Finset (V n)} {T : Finset (Fin n)}
    (hp : 0 < prob P) (hg : g ⊆ wins P) (hs : prob (Winner P T) / prob P ≤ exp 1) :
    let h := (1 / 2 : ℝ)^(j+1)
    let a := h / (2 - h) * (log (1 / prob P) - 1)
    (∑ z, joint (wins P) (j+1) z * (if z.2 ∈ g then sliceG g T z else 0)) ≤
      exp (-a) * ((g.card : ℝ) / (wins P).card) := by
  intro h a
  have hw := wins_nonempty hp
  have hw' : 0 < ((wins P).card : ℝ) := by exact_mod_cast card_pos.mpr hw
  have hh : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr : 0 ≤ h / (2 - h) :=
    div_nonneg (by unfold h; positivity) (by linarith only [hh])
  have hd := slice_mass hw hg (j+1) T (sliceG g T) (by
    intro s x y hxy
    exact congrArg (fun u ↦ u / (2 : ℝ) ^ (s \ T).card) (count_eq_visible g hxy))
  rw [← prob_wins P] at hd
  apply le_of_mul_le_mul_left _ hp
  refine hd.trans_le ?_
  calc
    _ = ∑ z : Atom n, coinWeight (j+1) z * (projMean g T z)^2 := by
      refine sum_congr rfl fun z _ ↦ ?_
      rw [sq, ← mul_assoc]
      rfl
    _ ≤ prob (Winner P T) ^ (h / (2 - h)) * ((g.card : ℝ) / (2 : ℝ)^n) :=
      fixed_group_erasure_sq P j hg T
    _ ≤ exp (-a) * ((g.card : ℝ) / (2 : ℝ)^n) :=
      mul_le_mul_of_nonneg_right (small_group_power hp hs hr) (by positivity)
    _ = _ := by
      rw [prob_wins]
      field_simp
theorem mean_bound {R : Type*} [Fintype R] (j : ℕ)
    {g : R → Finset (V n)} {T : R → Finset (Fin n)}
    {G : Atom n → ℝ} {M : ℝ}
    (hp : 0 < prob P)
    (hb : ∀ S : Finset (Fin n), (S.card : ℝ) ≤ √(n : ℝ) →
      prob (Winner P S) / prob P ≤ exp 1)
    (hg : ∀ r, g r ⊆ wins P) (hT : ∀ r, ((T r).card : ℝ) ≤ √(n : ℝ))
    (_hM : 0 < M) (hm : (∑ r, ((g r).card : ℝ)) ≤ M * (wins P).card) :
    let h := (1 / 2 : ℝ)^(j+1)
    let a := h / (2 - h) * (log (1 / prob P) - 1)
    (∀ z, z.2 ∈ wins P → (G z = exp (-a) ∨ ∃ r, z.2 ∈ g r ∧ G z = sliceG (g r) (T r) z)) →
    ∑ z, joint (wins P) (j+1) z * G z ≤ (M + 1) * exp (-a) := by
  intro h a hG
  let w := wins P
  let J := joint w (j+1)
  let d (r : R) (z : Atom n) := if z.2 ∈ g r then sliceG (g r) (T r) z else 0
  have hw : w.Nonempty := wins_nonempty hp
  have hcard : 0 < (w.card : ℝ) := by exact_mod_cast card_pos.mpr hw
  have hsum : ∑ z, J z = 1 := joint_sum hw (j+1)
  have hmass : ∑ r, ((g r).card : ℝ) / w.card ≤ M := by
    rw [← sum_div]
    exact (div_le_iff₀ hcard).mpr hm
  have hd (z : Atom n) (r : R) : 0 ≤ d r z := by
    unfold d
    split
    · exact sliceG_nonneg _ _ _
    · exact le_rfl
  calc
    _ ≤ ∑ z, J z * (exp (-a) + ∑ r, d r z) := by
      refine sum_le_sum fun z _ ↦ ?_
      by_cases hz : z.2 ∈ wins P
      · apply mul_le_mul_of_nonneg_left _ (joint_nonneg _ _ _)
        rcases hG z hz with he | ⟨r, hr, he⟩
        · exact he.trans_le (le_add_of_nonneg_right (sum_nonneg fun r _ ↦ hd z r))
        · have hs : d r z ≤ ∑ i, d i z :=
            single_le_sum (fun i _ ↦ hd z i) (mem_univ r)
          rw [show d r z = sliceG (g r) (T r) z by simp [d, hr]] at hs
          exact (he.trans_le hs).trans (le_add_of_nonneg_left (exp_pos _).le)
      · simp only [J, w, joint, if_neg hz, zero_mul, le_refl]
    _ = exp (-a) + ∑ r, ∑ z, J z * d r z := by
      simp only [mul_add, mul_sum, sum_add_distrib, ← sum_mul, hsum, one_mul]
      rw [sum_comm]
    _ ≤ exp (-a) + ∑ r, exp (-a) * (((g r).card : ℝ) / w.card) := by
      exact add_le_add_right (sum_le_sum fun r _ ↦
        slice_mean_bound j hp (hg r) (hb _ (hT r))) _
    _ ≤ exp (-a) + exp (-a) * M := by
      rw [← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hmass (exp_pos _).le) _
    _ = _ := by ring
end P358.SparseDyadic
end
end

-- P358Proof.RateSparsePool
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ}
def pool (w : Finset (V n)) (A : V n → Finset (Fin n)) (k : ℕ) (r : Finset (Fin n)) :=
  if r.card ≤ k then carriers w A r else ∅
lemma mem_pool {w : Finset (V n)} {A : V n → Finset (Fin n)} {k : ℕ}
    {r : Finset (Fin n)} {x : V n} :
    x ∈ pool w A k r ↔ x ∈ w ∧ r ∈ labels (A x) k := by
  by_cases h : r.card ≤ k <;> simp [pool, h, carriers]
lemma pool_mass (w : Finset (V n)) {A : V n → Finset (Fin n)} {K : ℕ}
    (hA : ∀ x, (A x).card ≤ K) (k : ℕ) :
    (∑ r, ((pool w A k r).card:ℝ)) ≤ ((K:ℝ)+1)^k * w.card := by
  have he (r : Finset (Fin n)) : pool w A k r = w.filter fun x ↦ r ∈ labels (A x) k := by
    ext x; rw [mem_pool, mem_filter]
  simp_rw [he, ← sum_boole]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ w, ((K:ℝ)+1)^k := sum_le_sum fun x _ ↦ labels_mass (hA x) k
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseTest
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real P358.SparseEntropy
open scoped Classical
variable {n : ℕ} {R : Type*} {w : Finset (V n)} {s d : Finset (Fin n)} {x y : V n}
private lemma cell_prod_sum (s : Finset (Fin n)) (x : V n) (p : Fin n → Bool → ℝ) :
    ∑ y ∈ cell univ s x, ∏ i ∈ s, p i (y i) = ∏ i ∈ s, (p i true + p i false) := by
  let q (i : Fin n) (b : Bool) := if i ∈ s then p i b else if b = x i then 1 else 0
  calc
    _ = ∑ y : V n, ∏ i, q i (y i) := by
      rw [cell, sum_filter]
      refine sum_congr rfl fun y _ ↦ ?_
      split
      · rename_i h
        exact prod_subset_one_on_sdiff (subset_univ s)
          (fun i hi ↦ by
            have hi' := (mem_sdiff.mp hi).2
            simp [q, hi', h i hi'])
          (fun i hi ↦ by simp [q, hi])
      · rename_i h
        push Not at h
        obtain ⟨i, hi, hne⟩ := h
        exact (prod_eq_zero (mem_univ i) (by simp [q, hi, hne])).symm
    _ = ∏ i, ∑ b, q i b := (Fintype.prod_sum q).symm
    _ = _ := by
      symm
      refine prod_subset_one_on_sdiff (subset_univ s) ?_ ?_
      · intro i hi
        have hi' := (mem_sdiff.mp hi).2
        simp [q, hi']
      · intro i hi
        simp [q, hi]
private lemma cover_sum (s : Finset (Fin n)) (f : V n → ℝ) :
    ∑ x, ∑ y ∈ cell univ s x, f y = 2 ^ s.card * ∑ y, f y := by
  have hc (y : V n) : ((cell univ s y).card : ℝ) = 2 ^ s.card := by
    simpa [one_add_one_eq_two] using cell_prod_sum s y (fun _ _ ↦ 1)
  simp only [cell, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  have h (x : V n) : (∀ i ∉ s, y i = x i) ↔ ∀ i ∉ s, x i = y i :=
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm
  simp_rw [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← hc y]
  congr 3
  ext x
  simp [mem_cell]
private lemma cell_congr_at (w : Finset (V n)) (h : ∀ i ∉ s, y i = x i) :
    cell w s y = cell w s x := by
  ext u
  rw [mem_cell, mem_cell]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [h i hi]
private def probBit (w : Finset (V n)) (s : Finset (Fin n)) (x : V n)
    (i : Fin n) (b : Bool) : ℝ :=
  ((cell w s x).filter (fun u ↦ u i = b)).card / count w s x
private lemma probBit_sum (hc : count w s x ≠ 0) (i : Fin n) :
    probBit w s x i true + probBit w s x i false = 1 := by
  have h := card_filter_add_card_filter_not (s := cell w s x) (fun u ↦ u i = true)
  simp only [Bool.not_eq_true] at h
  rw [probBit, probBit, ← add_div, ← Nat.cast_add, h]
  exact div_self hc
private lemma probBit_sub (w : Finset (V n)) {i : Fin n} (hi : i ∈ s) (x : V n) :
    probBit w s x i true - probBit w s x i false = bias w s x i := by
  rw [bias, insert_eq_of_mem hi, probBit, probBit, ← sub_div]
  congr 1
  rw [← sum_filter_add_sum_filter_not _ (fun u : V n ↦ u i = true)]
  have hp (u) (hu : u ∈ (cell w s x).filter (fun u ↦ u i = true)) :
      (if u i then (1 : ℝ) else -1) = 1 := if_pos (mem_filter.mp hu).2
  have hn (u) (hu : u ∈ (cell w s x).filter (fun u ↦ ¬ u i = true)) :
      (if u i then (1 : ℝ) else -1) = -1 := if_neg (mem_filter.mp hu).2
  rw [sum_congr rfl hp, sum_congr rfl hn, sum_const, sum_const]
  simp [sub_eq_add_neg]
private lemma probBit_eq (w : Finset (V n)) (h : ∀ i ∉ s, y i = x i) (i : Fin n) :
    count w (s.erase i) y / count w s y = probBit w s x i (y i) := by
  have hf : cell w (s.erase i) y = (cell w s x).filter (fun u ↦ u i = y i) := by
    rw [← cell_congr_at w h]
    ext u
    rw [mem_filter, mem_cell, mem_cell]
    constructor
    · rintro ⟨hu, he⟩
      exact ⟨⟨hu, fun j hj ↦ he j (fun h' ↦ hj (mem_of_mem_erase h'))⟩,
        he i (notMem_erase i s)⟩
    · rintro ⟨⟨hu, he⟩, hui⟩
      refine ⟨hu, fun j hj ↦ ?_⟩
      by_cases hji : j = i
      · exact hji ▸ hui
      · exact he j (fun hj' ↦ hj (mem_erase.mpr ⟨hji, hj'⟩))
  unfold probBit count
  rw [hf, cell_congr_at w h]
private lemma probBit_norm (hc : count w s x ≠ 0) (d : Finset (Fin n)) :
    ∑ y ∈ cell univ d x, ∏ i ∈ d, probBit w s x i (y i) = 1 := by
  rw [cell_prod_sum d x (probBit w s x)]
  exact prod_eq_one (fun i _ ↦ probBit_sum hc i)
private lemma probBit_collision (hc : count w s x ≠ 0) (hd : d ⊆ s) :
    ∑ y ∈ cell univ d x, (∏ i ∈ d, probBit w s x i (y i)) ^ 2 / (1 / 2 ^ d.card) ≤
      exp (∑ i ∈ d, (bias w s x i) ^ 2) := by
  have he (i : Fin n) (hi : i ∈ d) :
      (probBit w s x i true ^ 2 + probBit w s x i false ^ 2) * 2 ≤
        exp ((bias w s x i) ^ 2) := by
    have hu := probBit_sum hc i
    have hv := probBit_sub w (hd hi) x
    apply le_trans _ (add_one_le_exp _)
    rw [← hv]
    nlinarith only [congrArg (fun z : ℝ ↦ z ^ 2) hu]
  rw [← sum_div, one_div, div_inv_eq_mul, exp_sum]
  simp_rw [← prod_pow]
  rw [cell_prod_sum d x (fun i b ↦ probBit w s x i b ^ 2), ← prod_const, ← prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ ↦ by positivity) he
private def outerMass (w : Finset (V n)) (j : ℕ) (s d : Finset (Fin n)) (x : V n) : ℝ :=
  maskWeight ((1/2)^j) univ s / w.card * count w s x *
    ∏ i ∈ s \ d, probBit w s x i (x i)
private lemma outerMass_nonneg (w : Finset (V n)) (j : ℕ) (s d : Finset (Fin n)) (x : V n) :
    0 ≤ outerMass w j s d x := by
  refine mul_nonneg (mul_nonneg (div_nonneg ?_ (by positivity)) ?_) (prod_nonneg ?_)
  · refine prod_nonneg fun i _ ↦ ?_
    split
    · positivity
    · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  · unfold count
    positivity
  · intro i _
    unfold probBit count
    positivity
private lemma reference_split (w : Finset (V n)) (j : ℕ) (hd : d ⊆ s)
    (hy : y ∈ cell univ d x) :
    reference w j (s,y) = outerMass w j s d x * ∏ i ∈ d, probBit w s x i (y i) := by
  have he := (mem_cell.mp hy).2
  have hv : ∀ i ∉ s, y i = x i := fun i hi ↦ he i (fun hi' ↦ hi (hd hi'))
  have hc : count w s y = count w s x := congrArg (fun c ↦ (c.card : ℝ)) (cell_congr_at w hv)
  have interim : (∏ i ∈ s, count w (s.erase i) y / count w s y) =
      (∏ i ∈ s \ d, probBit w s x i (x i)) * ∏ i ∈ d, probBit w s x i (y i) := by
    simp_rw [probBit_eq w hv]
    rw [← prod_sdiff hd]
    congr 1
    exact prod_congr rfl fun i hi ↦ congrArg _ (he i (mem_sdiff.mp hi).2)
  unfold reference outerMass
  rw [interim, hc, ← mul_assoc]
private lemma reference_cell (w : Finset (V n)) (j : ℕ) (hd : d ⊆ s) (x : V n) :
    ∑ y ∈ cell univ d x, reference w j (s,y) = outerMass w j s d x := by
  rw [sum_congr rfl (fun _ hy ↦ reference_split w j hd hy), ← mul_sum]
  by_cases hc : count w s x = 0
  · simp [outerMass, hc]
  · rw [probBit_norm hc d, mul_one]
private lemma filter_cell (g : Finset (V n)) (s : Finset (Fin n)) (x : V n) :
    (cell univ s x).filter (fun y ↦ y ∈ g) = cell g s x := by
  ext y
  simp [mem_cell, and_comm]
theorem reference_sum (hw : w.Nonempty) (j : ℕ) : ∑ z, reference w j z = 1 := by
  rw [← joint_sum hw j, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ ↦ ?_
  apply mul_left_cancel₀ (show (2 : ℝ) ^ s.card ≠ 0 by positivity)
  rw [← cover_sum s, ← cover_sum s]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [reference_cell w j (Subset.refl s) x]
  simp only [joint, ← sum_filter, filter_cell, sum_const, nsmul_eq_mul, outerMass,
    Finset.sdiff_self, prod_empty, mul_one, count]
  exact mul_comm _ _
private lemma probBit_slice (hc : count w s x ≠ 0) (hd : d ⊆ s) (g : Finset (V n)) :
    ∑ y ∈ cell g d x, (∏ i ∈ d, probBit w s x i (y i)) *
      exp ((-log (count g d x / 2 ^ d.card) - ∑ i ∈ d, (bias w s x i) ^ 2) / 2) ≤ 1 := by
  by_cases hg : (cell g d x).Nonempty
  · have hg' : 0 < count g d x := by
      unfold count
      exact_mod_cast card_pos.mpr hg
    let U (_ : V n) : ℝ := 1 / 2 ^ d.card
    let Q (y : V n) : ℝ :=
      if y ∈ cell univ d x then ∏ i ∈ d, probBit w s x i (y i) else 0
    have hu (y : V n) : 0 < U y := by unfold U; positivity
    have hz : ∑ y ∈ cell g d x, U y = count g d x / 2 ^ d.card := by
      simp [U, count, div_eq_mul_inv]
    have hpos : 0 < ∑ y ∈ cell g d x, U y := by rw [hz]; positivity
    have hb : ∑ y, Q y ^ 2 / U y ≤ exp (∑ i ∈ d, (bias w s x i) ^ 2) := by
      have hh : ∑ y, Q y ^ 2 / U y = ∑ y ∈ cell univ d x, Q y ^ 2 / U y := by
        symm
        exact sum_subset (subset_univ _) fun y _ hy ↦ by simp [Q, hy]
      rw [hh]
      refine le_trans (le_of_eq ?_) (probBit_collision hc hd)
      exact sum_congr rfl fun y hy ↦ by simp [Q, hy, U]
    have ht := slice_test (cell g d x) hu hpos hb
    rw [hz] at ht
    refine le_trans (le_of_eq ?_) ht
    refine sum_congr rfl fun y hy ↦ ?_
    have hy' : y ∈ cell univ d x := mem_cell.mpr ⟨mem_univ _, (mem_cell.mp hy).2⟩
    rw [show Q y = _ from if_pos hy']
  · simp [not_nonempty_iff_eq_empty.mp hg]
private lemma labelTest_cell (w : Finset (V n)) (j : ℕ) (g : R → Finset (V n))
    (T : R → Finset (Fin n)) (available : R → Atom n → Prop)
    (hvis : ∀ r (s : Finset (Fin n)) (x y : V n), (∀ i ∉ s, x i = y i) →
      (available r (s,x) ↔ available r (s,y))) (r : R) (s : Finset (Fin n)) (x : V n) :
    ∑ y ∈ cell univ (s \ T r) x, reference w j (s,y) * labelTest w g T available r (s,y) ≤
      ∑ y ∈ cell univ (s \ T r) x, reference w j (s,y) *
        (if available r (s,y) then 1 else 0) := by
  let d := s \ T r
  have hd : d ⊆ s := sdiff_subset
  have hv (y : V n) (hy : y ∈ cell univ d x) : available r (s,y) ↔ available r (s,x) :=
    hvis r s y x fun i hi ↦ (mem_cell.mp hy).2 i (fun hi' ↦ hi (hd hi'))
  by_cases ha : available r (s,x)
  · let c := exp ((-log (sliceG (g r) (T r) (s,x)) - biasCost w (T r) (s,x)) / 2)
    have hl : ∑ y ∈ cell univ d x, reference w j (s,y) * labelTest w g T available r (s,y) =
        outerMass w j s d x * ∑ y ∈ cell (g r) d x, (∏ i ∈ d, probBit w s x i (y i)) * c := by
      rw [← filter_cell (g r), mul_sum, sum_filter]
      refine sum_congr rfl fun y hy ↦ ?_
      have hs := (mem_cell.mp hy).2
      have hg : sliceG (g r) (T r) (s,y) = sliceG (g r) (T r) (s,x) := by
        unfold sliceG count
        rw [cell_congr_at (g r) hs]
      have hb : biasCost w (T r) (s,y) = biasCost w (T r) (s,x) := by
        refine sum_congr rfl fun i hi ↦ ?_
        have he : ∀ k ∉ s, y k = x k := fun k hk ↦ hs k (fun h ↦ hk (hd h))
        change bias w s y i ^ 2 = bias w s x i ^ 2
        unfold bias count
        rw [insert_eq_of_mem (hd hi), cell_congr_at w he]
      rw [reference_split w j hd hy, labelTest, hg, hb]
      by_cases hy' : y ∈ g r
      · rw [if_pos ⟨(hv y hy).mpr ha, hy'⟩, if_pos hy', mul_assoc]
      · simp [hy']
    have hr : ∑ y ∈ cell univ d x, reference w j (s,y) *
        (if available r (s,y) then 1 else 0) = outerMass w j s d x := by
      rw [← reference_cell w j hd x]
      exact sum_congr rfl fun y hy ↦ by rw [if_pos ((hv y hy).mpr ha), mul_one]
    rw [hl, hr]
    by_cases hc : count w s x = 0
    · simp [outerMass, hc]
    · exact mul_le_of_le_one_right (outerMass_nonneg w j s d x) (probBit_slice hc hd (g r))
  · refine sum_le_sum fun y hy ↦ ?_
    have ha' := mt (hv y hy).mp ha
    simp [labelTest, ha']
theorem reference_labelTest [Fintype R] (hw : w.Nonempty) (j : ℕ) (g : R → Finset (V n))
    (T : R → Finset (Fin n)) (available : R → Atom n → Prop) {M : ℝ}
    (hvis : ∀ r (s : Finset (Fin n)) (x y : V n), (∀ i ∉ s, x i = y i) →
      (available r (s,x) ↔ available r (s,y)))
    (hm : ∀ z, (∑ r, if available r z then (1 : ℝ) else 0) ≤ M) :
    ∑ r, ∑ z, reference w j z * labelTest w g T available r z ≤ M := by
  calc
    _ ≤ ∑ r, ∑ z, reference w j z * (if available r z then 1 else 0) := by
      refine sum_le_sum fun r _ ↦ ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_le_sum fun s _ ↦ ?_
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 ^ (s \ T r).card by positivity)
      rw [← cover_sum (s \ T r), ← cover_sum (s \ T r)]
      exact sum_le_sum fun x _ ↦ labelTest_cell w j g T available hvis r s x
    _ ≤ ∑ z, reference w j z * M := by
      rw [sum_comm]
      refine sum_le_sum fun z _ ↦ ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hm z) (reference_nonneg w j z)
    _ = M := by rw [← sum_mul, reference_sum hw, one_mul]
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseOffer
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ}
def offerTest (w : Finset (V n)) (A : V n → Finset (Fin n))
    (C : Atom n → Finset (Fin n)) (τ : ℝ) (k : ℕ) :
    Option (Finset (Fin n)) → Atom n → ℝ
  | none => fun _ ↦ 1
  | some r => labelTest w (pool w A k) (coreGroup w A τ) (fun u z ↦ u ∈ labels (C z) k) r
variable {w : Finset (V n)} {A : V n → Finset (Fin n)}
    {C : Atom n → Finset (Fin n)} {τ : ℝ} {K : ℕ}
lemma offerTest_nonneg (w : Finset (V n)) (A : V n → Finset (Fin n))
    (C : Atom n → Finset (Fin n)) (τ : ℝ) (k : ℕ)
    (r : Option (Finset (Fin n))) (z : Atom n) : 0 ≤ offerTest w A C τ k r z := by
  cases r
  · exact zero_le_one
  · rw [offerTest]; exact labelTest_nonneg _ _ _ _ _ _
lemma offerTest_total (hw : w.Nonempty) (A : V n → Finset (Fin n))
    (hC : ∀ z, (C z).card ≤ K)
    (hvis : ∀ s x y, (∀ i ∉ s, x i = y i) → C (s,x) = C (s,y))
    (τ : ℝ) (k j : ℕ) :
    ∑ r, ∑ z, reference w j z * offerTest w A C τ k r z ≤ ((K:ℝ)+1)^k + 1 := by
  have ht := reference_labelTest (M := ((K:ℝ)+1)^k) hw j (pool w A k) (coreGroup w A τ)
    (fun u z ↦ u ∈ labels (C z) k)
    (fun r s x y h ↦ by rw [hvis s x y h]) (by
      intro z
      refine le_trans (le_of_eq ?_) (labels_mass (hC z) k)
      refine sum_congr rfl fun r _ ↦ ?_
      congr 1)
  rw [Fintype.sum_option]
  simp only [offerTest, mul_one, reference_sum hw j]
  linarith only [ht]
theorem select_offer (A : V n → Finset (Fin n)) (C : Atom n → Finset (Fin n))
    (w : Finset (V n)) (hτ : 0 < τ) (h1 : τ < 1) (k : ℕ) (a : ℝ)
    (cut bad : Atom n → Prop)
    (hbad : ∀ z, (∃ r ∈ labels (C z) k, z.2 ∈ carriers w A r ∧
        ((carriers w A r).card:ℝ) ≤ τ^k * w.card) → bad z) :
    ∃ (label : Atom n → Option (Finset (Fin n))) (G cost : Atom n → ℝ),
      (∀ z, 0 < G z) ∧
      (∀ z, offerTest w A C τ k (label z) z = exp ((-log (G z) - cost z) / 2)) ∧
      (∀ z, z.2 ∈ w → G z = exp (-a) ∨ ∃ r, z.2 ∈ pool w A k r ∧
        G z = sliceG (pool w A k r) (coreGroup w A τ r) z) ∧
      (∀ z, z.2 ∈ w → (cost z = a ∧ (cut z ∨ bad z)) ∨
        (¬cut z ∧ ∃ T, A z.2 ∩ C z ⊆ T ∧ cost z = biasCost w T z)) := by
  have point (z : Atom n) : ∃ (l : Option (Finset (Fin n))) (G cost : ℝ),
      0 < G ∧ offerTest w A C τ k l z = exp ((-log G - cost) / 2) ∧
      (z.2 ∈ w → G = exp (-a) ∨ ∃ r, z.2 ∈ pool w A k r ∧
        G = sliceG (pool w A k r) (coreGroup w A τ r) z) ∧
      (z.2 ∈ w → (cost = a ∧ (cut z ∨ bad z)) ∨
        (¬cut z ∧ ∃ T, A z.2 ∩ C z ⊆ T ∧ cost = biasCost w T z)) := by
    by_cases hz : z.2 ∈ w ∧ ¬(cut z ∨ bad z)
    · obtain ⟨r,hr,hx,hr'⟩ := cover_or_rare (A := A) hτ h1 k hz.1 (C z)
      have hcov := hr'.resolve_right fun h ↦ hz.2 (Or.inr (hbad z ⟨r,hr,hx,h⟩))
      have hx' : z.2 ∈ pool w A k r := by
        rwa [pool, if_pos (mem_labels.mp hr).2]
      refine ⟨some r, sliceG (pool w A k r) (coreGroup w A τ r) z,
        biasCost w (coreGroup w A τ r) z, sliceG_pos _ hx', ?_,
        fun _ ↦ Or.inr ⟨r,hx',rfl⟩, fun _ ↦ Or.inr ⟨fun h ↦ hz.2 (.inl h),
          coreGroup w A τ r, hcov, rfl⟩⟩
      simp only [offerTest, labelTest, if_pos (And.intro hr hx')]
    · refine ⟨none, exp (-a), a, exp_pos _, ?_, fun _ ↦ Or.inl rfl,
        fun hw ↦ Or.inl ⟨rfl, Classical.byContradiction fun he ↦ hz ⟨hw,he⟩⟩⟩
      simp [offerTest]
  choose l u c hl using point
  exact ⟨l,u,c, fun z ↦ (hl z).1, fun z ↦ (hl z).2.1, fun z ↦ (hl z).2.2.1,
    fun z ↦ (hl z).2.2.2⟩
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseRareCore
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ}
def rareCommon (w : Finset (V n)) (A : V n → Finset (Fin n)) (C : Atom n → Finset (Fin n))
    (τ : ℝ) (k : ℕ) (z : Atom n) : Prop :=
  ∃ r ∈ labels (C z) k, z.2 ∈ carriers w A r ∧
    ((carriers w A r).card : ℝ) ≤ τ^k * w.card
namespace Rare
def source (w : Finset (V n)) (A : V n → Finset (Fin n)) (τ : ℝ) (k : ℕ)
    (r : Finset (Fin n)) : Finset (V n) :=
  if ((carriers w A r).card : ℝ) ≤ τ^k * w.card then pool w A k r else ∅
def seen (C : Atom n → Finset (Fin n)) (k : ℕ) (r : Finset (Fin n)) (z : Atom n) : ℝ :=
  if r ∈ labels (C z) k then 1 else 0
variable {w : Finset (V n)} {A : V n → Finset (Fin n)} {C : Atom n → Finset (Fin n)}
variable {τ : ℝ} {K : ℕ}
lemma source_small (w : Finset (V n)) (A : V n → Finset (Fin n)) (hτ : 0 < τ)
    (k : ℕ) (r : Finset (Fin n)) :
    ((source w A τ k r).card : ℝ) ≤ τ^k * w.card := by
  unfold source pool
  split
  · rename_i h
    split
    · exact h
    · rw [card_empty, Nat.cast_zero]; positivity
  · rw [card_empty, Nat.cast_zero]; positivity
private lemma source_sub (w : Finset (V n)) (A : V n → Finset (Fin n)) (τ : ℝ)
    (k : ℕ) (r : Finset (Fin n)) : source w A τ k r ⊆ pool w A k r := by
  unfold source
  split
  · exact Subset.rfl
  · exact empty_subset _
lemma source_mass (w : Finset (V n)) (hA : ∀ x, (A x).card ≤ K) (τ : ℝ) (k : ℕ) :
    ∑ r, ((source w A τ k r).card : ℝ) ≤ ((K:ℝ)+1)^k * w.card := by
  refine le_trans (sum_le_sum fun r _ ↦ ?_) (pool_mass w hA k)
  exact_mod_cast card_le_card (source_sub w A τ k r)
lemma seen_sq (hC : ∀ z, (C z).card ≤ K) (j k : ℕ) :
    ∑ r, ∑ z, coinWeight j z * (seen C k r z)^2 ≤ ((K:ℝ)+1)^k := by
  rw [sum_comm]
  calc
    _ ≤ ∑ z : Atom n, coinWeight j z * ((K:ℝ)+1)^k := by
      refine sum_le_sum fun z _ ↦ ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (coin_nonneg _ _)
      simpa only [seen, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)] using labels_mass (hC z) k
    _ = _ := by rw [← sum_mul, coin_sum, one_mul]
private lemma union_bound (w : Finset (V n)) (A : V n → Finset (Fin n))
    (C : Atom n → Finset (Fin n)) (τ : ℝ) (k : ℕ) (z : Atom n) :
    (if rareCommon w A C τ k z then (1:ℝ) else 0) ≤
      ∑ r, if z.2 ∈ source w A τ k r then seen C k r z else 0 := by
  let d (r : Finset (Fin n)) := if z.2 ∈ source w A τ k r then seen C k r z else 0
  have hn (r) (_ : r ∈ univ) : 0 ≤ d r := by unfold d seen; split_ifs <;> norm_num
  split
  · next h =>
      obtain ⟨r, hr, hx, hsmall⟩ := h
      have hd : d r = 1 := by
        simp only [d, source, if_pos hsmall, pool, if_pos (mem_labels.mp hr).2, if_pos hx,
          seen, if_pos hr]
      exact hd.ge.trans (single_le_sum hn (mem_univ r))
  · exact sum_nonneg hn
lemma mixed (hw : w.Nonempty) (A : V n → Finset (Fin n))
    (hvis : ∀ s x y, (∀ i ∉ s, x i = y i) → C (s,x) = C (s,y)) (τ : ℝ) (j k : ℕ) :
    ((w.card:ℝ) / 2^n) *
        (∑ z, joint w j z * (if rareCommon w A C τ k z then (1:ℝ) else 0)) ≤
      ∑ r, ∑ z, coinWeight j z * sliceG (source w A τ k r) ∅ z * seen C k r z := by
  calc
    _ ≤ ((w.card:ℝ) / 2^n) * (∑ z, joint w j z *
        ∑ r, if z.2 ∈ source w A τ k r then seen C k r z else 0) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (union_bound w A C τ k z) (joint_nonneg _ _ _)) (by positivity)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [← mul_sum]
      refine slice_mass hw (fun x hx ↦ (mem_pool.mp (source_sub w A τ k r hx)).1)
        j ∅ (seen C k r) ?_
      intro s x y hxy
      rw [sdiff_empty] at hxy
      rw [seen, seen, hvis s x y hxy]
lemma cauchy {R : Type*} [Fintype R] (j : ℕ) (g d : R → Atom n → ℝ) :
    (∑ r, ∑ z, coinWeight j z * g r z * d r z)^2 ≤
      (∑ r, ∑ z, coinWeight j z * (g r z)^2) * ∑ r, ∑ z, coinWeight j z * (d r z)^2 := by
  have hn (f : R → Atom n → ℝ) (r : R) (_ : r ∈ univ) :
      0 ≤ ∑ z, coinWeight j z * (f r z)^2 :=
    sum_nonneg fun z _ ↦ mul_nonneg (coin_nonneg _ _) (sq_nonneg _)
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (hn g) (hn d) fun r _ ↦ ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun z _ ↦ mul_nonneg (coin_nonneg _ _) (sq_nonneg _))
    (fun z _ ↦ mul_nonneg (coin_nonneg _ _) (sq_nonneg _)) fun z _ ↦ ?_
  exact le_of_eq (by ring)
end Rare
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseRare
section
noncomputable section
namespace P358.SparseDyadic
open Finset Real Rare
open scoped Classical
variable {n : ℕ} {P : V n → Prop} {A : V n → Finset (Fin n)}
variable {C : Atom n → Finset (Fin n)} {τ : ℝ} {K : ℕ}
private lemma rare_power {h v u : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (hv : 0 ≤ v) (hu : v ≤ u) :
    v ^ ((2:ℝ)/(2-h)) ≤ u ^ (h/(2-h)) * v := by
  have hd : 0 < 2-h := by linarith
  have he : (2:ℝ)/(2-h) = h/(2-h) + 1 := by field_simp; ring
  have ha := div_nonneg hh hd.le
  rw [he, Real.rpow_add_of_nonneg hv ha zero_le_one, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hv hu ha) hv
private lemma rare_erase (P : V n → Prop) (hA : ∀ x, (A x).card ≤ K)
    (hτ : 0 < τ) (j k : ℕ) :
    ∑ r, ∑ z, coinWeight (j+1) z * (sliceG (source (wins P) A τ k r) ∅ z)^2 ≤
      (τ^k)^(((1/2:ℝ)^(j+1))/(2-(1/2:ℝ)^(j+1))) * (((K:ℝ)+1)^k * prob P) := by
  let h := (1/2:ℝ)^(j+1)
  let a := h/(2-h)
  let g := source (wins P) A τ k
  have hm (r) : (g r).card / (2:ℝ)^n ≤ τ^k := by
    calc
      _ ≤ τ^k * ((wins P).card:ℝ) / 2^n :=
        div_le_div_of_nonneg_right (source_small (wins P) A hτ k r) (by positivity)
      _ ≤ τ^k := by
        rw [mul_div_assoc, ← prob_wins]
        exact mul_le_of_le_one_right (by positivity) (prob_le _)
  have he (r) : ∑ z, coinWeight (j+1) z * (sliceG (g r) ∅ z)^2 ≤
      (τ^k)^a * ((g r).card / (2:ℝ)^n) := by
    have hh : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine le_trans ?_ (rare_power (by unfold h; positivity) hh (by positivity) (hm r))
    simpa only [coinWeight, sliceG, sdiff_empty] using empty_group_erasure_sq j (g r)
  refine (sum_le_sum fun r _ ↦ he r).trans ?_
  rw [← mul_sum, ← sum_div, prob_wins, ← mul_div_assoc (((K:ℝ)+1)^k)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_right (source_mass (wins P) hA τ k) (by positivity)
private lemma rare_sqrt {μ m u x : ℝ} (hμ : 0 < μ) (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hx : (μ * x)^2 ≤ u * (m * μ) * m) :
    x ≤ m * √(u * exp (log (1/μ))) := by
  apply (mul_le_mul_iff_right₀ hμ).mp
  apply le_of_sq_le_sq _ (by positivity)
  refine hx.trans_eq ?_
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), exp_log (by positivity)]
  field_simp
theorem rareCommon_le (hp : 0 < prob P) (hA : ∀ x, (A x).card ≤ K)
    (hC : ∀ z, (C z).card ≤ K)
    (hvis : ∀ s x y, (∀ i ∉ s, x i = y i) → C (s,x) = C (s,y))
    (hτ : 0 < τ) (j k : ℕ) :
    ∑ z, joint (wins P) (j+1) z * (if rareCommon (wins P) A C τ k z then (1:ℝ) else 0) ≤
      ((K:ℝ)+1)^k * √((τ^k)^(((1/2:ℝ)^(j+1))/(2-(1/2:ℝ)^(j+1))) *
        exp (log (1 / prob P))) := by
  have hm := mixed (wins_nonempty hp) A hvis τ (j+1) k
  rw [← prob_wins] at hm
  let g (r : Finset (Fin n)) := sliceG (source (wins P) A τ k r) ∅
  have hc := cauchy (j+1) g (seen C k)
  apply rare_sqrt hp (by positivity) (by positivity)
  refine (pow_le_pow_left₀ (mul_nonneg hp.le ?_) hm 2).trans (hc.trans ?_)
  · refine sum_nonneg fun z _ ↦ mul_nonneg (joint_nonneg _ _ z) ?_
    split <;> norm_num
  · exact mul_le_mul (rare_erase P hA hτ j k) (seen_sq hC (j+1) k)
      (sum_nonneg fun _ _ ↦ sum_nonneg fun z _ ↦ mul_nonneg (coin_nonneg _ z) (sq_nonneg _))
      (by positivity)
end P358.SparseDyadic
end
end

-- P358Proof.RateSparseConclusion
section
noncomputable section
namespace P358.SparseLimit
open Filter Finset Real P358.SparseDyadic OMA.S_bourgain_p358
open scoped Classical
def potential {n : ℕ} (P : V n → Prop) (j : ℕ) : ℝ := SparseDyadic.energy (wins P) j
theorem ballot_at {n : ℕ} {P : V n → Prop} (hp : 0 < prob P)
    (hgroup : ∀ T : Finset (Fin n), (T.card : ℝ) ≤ √(n:ℝ) →
      prob (Winner P T) / prob P ≤ exp 1) (j : ℕ)
    (hpar : let D := log (1 / prob P)
            let B := Rate.gainSum P
            let h := (1/2:ℝ)^(j+1)
            ∃ (η τ : ℝ) (K k : ℕ), 0 < η ∧ 0 < τ ∧ τ < 1 ∧ 0 < K ∧
              (K : ℝ) ≤ τ * √(n:ℝ) ∧ 1 ≤ D ∧
              (let m := ((K:ℝ)+1)^k
               let a := h/(2-h)*(D-1)
               3 * log (m + 1) + h * η * B +
                 a * (3 * B / (η * K) + m * √((τ^k)^(h/(2-h):ℝ) * exp D)) ≤
                 h * (D/8))) :
    SparseScales.Step (log (1 / prob P)) (SparseDyadic.slope P j) (SparseDyadic.slope P (j+1))
      (potential P j) (potential P (j+1)) (log (1 / prob P) / 8) := by
  let h := (1/2:ℝ)^(j+1)
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let w := wins P
  let D := log (1 / prob P)
  have hw : w.Nonempty := wins_nonempty hp
  obtain ⟨η,τ,K,k,hη,hτ,hτ',hK,hsize,hD,herr⟩ := hpar
  let a := h/(2-h)*(D-1)
  let m := ((K:ℝ)+1)^k
  have hm : 0 < m := by unfold m; positivity
  have ha : 0 ≤ a := mul_nonneg (div_nonneg hh.le (by linarith only [hh'])) (sub_nonneg.mpr hD)
  have ha' : h * ((D-1)/2) ≤ a := by
    have hr : h/2 ≤ h/(2-h) :=
      div_le_div_of_nonneg_left hh.le (by linarith only [hh']) (by linarith only [hh])
    rw [show h * ((D-1)/2) = h/2 * (D-1) by ring]
    exact mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hD)
  let A := listA w (j+1) η K
  let C := listC w η K
  let bad := rareCommon w A C τ k
  have hA := listA_card w (j+1) η K
  have hC := listC_card w η K
  have hvis := listC_visible w η K
  have hbad := rareCommon_le hp hA hC hvis hτ j k
  obtain ⟨label,G,cost,hG,htest,hgood,hcost⟩ := select_offer A C w hτ hτ' k a
    (trunc w (j+1) η K) bad (fun _ hz ↦ hz)
  have hg (r : Finset (Fin n)) : pool w A k r ⊆ wins P :=
    fun _ hx ↦ (mem_pool.mp hx).1
  have hT (r : Finset (Fin n)) : ((coreGroup w A τ r).card:ℝ) ≤ √(n:ℝ) :=
    coreGroup_small hA hτ hsize r
  have hmean := mean_bound (G := G) j hp hgroup hg hT hm (pool_mass w hA k) hgood
  have htotal := offerTest_total hw A hC hvis τ k (j+1)
  have hcst := trunc_cost_le w j hη hK ha bad cost
    (mean_abs_bias_le hp (j+1)) (mean_abs_bar_le hp (j+1)) (hidden_abs_bias_le hp (j+1))
    (hidden_sq_bias_le w j) hbad hcost
  refine of_ballot_label (G := G) (cost := cost) (M := m+1) (a := a)
    hp j (offerTest w A C τ k) label (fun z _ ↦ hG z) (fun z ↦ (hG z).le)
    (offerTest_nonneg w A C τ k) (fun z _ ↦ htest z) (by positivity)
    htotal hmean (le_refl _) ha' hcst ?_
  rw [← add_assoc]
  exact herr
theorem ballot_step : FixedStep @potential := by
  intro c β b hc hβ hb j
  let h := (1/2:ℝ)^(j+1)
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  filter_upwards [params c β b h hc hβ hb hh hh'] with n hpar P _ hp hlo hhi hcap hgroup
  let w := wins P
  let D := log (1 / prob P)
  let B := Rate.gainSum P
  have hB : 0 ≤ B := (energy_nonneg w j).trans (energy_le hp j)
  refine ⟨energy_nonneg w 0, energy_le hp j, ?_⟩
  exact ballot_at hp hgroup j (hpar D B hlo hhi hB hcap)
theorem no_low_density_family : ¬ LowDensityNoInfluentialCoalition :=
  no_p358 (@potential) ballot_step
end P358.SparseLimit
end
end


-- P358Proof.RateSparseGeneral
section
noncomputable section
namespace P358.SparseGeneral
open Real Filter Finset P358.Reduction P358.Rate OMA.S_bourgain_p358
private def genSlope (a : ℝ) (n : ℕ) : ℝ :=
  a * log (n : ℝ) / (n : ℝ)
private lemma genSlope_scale {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, genSlope a n * √(n : ℝ) ≤ 1 := by
  have ht := (log_power_small 1 (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / a by positivity))
  filter_upwards [ht, eventually_gt_atTop 0] with n h hn
  have hn' : 0 < (n : ℝ) := by positivity
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at h
  have hh := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h
  unfold genSlope
  rw [div_mul_eq_mul_div, div_le_iff₀ hn', one_mul]
  calc
    a * log (n : ℝ) * √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hh]) (sqrt_nonneg _)
    _ = (n : ℝ) := Real.mul_self_sqrt hn'.le
private lemma genSlope_gain_cap {n : ℕ} {P : V n → Prop} {a : ℝ} (hn : 0 < n)
    (hp : 0 < prob P) (hc : Controlled P (genSlope a n))
    (hs : 0 ≤ genSlope a n) (hu : genSlope a n * √(n : ℝ) ≤ 1) :
    gainSum P ≤ (a * exp 1) * log (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hroot : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hle : genSlope a n ≤ 1 := (le_mul_of_one_le_right hs hroot).trans hu
  have hp' : 0 < prob (Winner P ∅) := by rwa [winner_empty]
  have hc' : Controlled (Winner P ∅) (genSlope a n) := by rwa [winner_empty]
  calc
    gainSum P ≤ genSlope a n * (n : ℝ) * exp (genSlope a n) := by
      simpa only [winner_empty, card_empty, Nat.cast_zero, sub_zero] using
        remaining_gains hp' hc'
    _ ≤ genSlope a n * (n : ℝ) * exp 1 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hle)
      (mul_nonneg hs hn'.le)
    _ = (a * exp 1) * log (n : ℝ) := by
      rw [genSlope, div_mul_cancel₀ _ hn'.ne']
      ring
private lemma genSlope_budget {α β : ℝ} {n : ℕ} (hα : 0 < α) (hn : 0 < n) :
    exp (-(genSlope (2 * β / α) n * ((α / 2) * (n : ℝ)))) = (n : ℝ) ^ (-β) := by
  have hn' : 0 < (n : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hn']
  unfold genSlope
  congr 1
  field_simp [hα.ne', hn'.ne']
theorem monotone_arbitrary_fraction
    (F : ∀ {n : ℕ}, (V n → Prop) → ℕ → ℝ) (h : P358.SparseLimit.FixedStep @F)
    {α β ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, Monotone P → (n : ℝ) ^ (-β) ≤ prob P →
      ∃ S : Finset (Fin n), S.card ≤ ⌊α * (n : ℝ)⌋₊ ∧ 1 - ε < prob (Winner P S) := by
  let a₂ : ℝ := α / 3
  have ha₂0 : 0 < a₂ := by dsimp only [a₂]; positivity
  have ha₂1 : a₂ < 1 := by dsimp only [a₂]; linarith
  let c : ℝ := α / 6
  have hc0 : 0 < c := by dsimp only [c]; positivity
  have hc_lt : c < a₂ / (1 - a₂) := by
    rw [lt_div_iff₀ (sub_pos.mpr ha₂1)]
    dsimp only [a₂, c]
    nlinarith only [hα0, hα1]
  let a : ℝ := 2 * β / α
  have ha0 : 0 < a := by dsimp only [a]; positivity
  let b : ℝ := a * exp 1
  have hb0 : 0 < b := by dsimp only [b]; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (100 * b / c)
  have hsteps := (eventually_all_finset (range (J + 1))).mpr
    (fun j _ ↦ h c β b hc0 hβ0 hb0 j)
  have hboost := greedy_reaches_one_minus_eps ha₂0 ha₂1 hc0 hc_lt hε0 hε1
  filter_upwards [hboost, hsteps, genSlope_scale ha0, eventually_gt_atTop 0,
    eventually_log.eventually (eventually_ge_atTop (4 / c)),
    eventually_gt_atTop ⌈6 / α⌉₊] with n hgreedy hall hu hn hlog hnbig
  intro P hm hp
  have hn' : 0 < (n : ℝ) := by positivity
  have hlog' : 0 < log (n : ℝ) := lt_of_lt_of_le (by positivity) hlog
  have h4c : 4 ≤ c * log (n : ℝ) := by
    have := (div_le_iff₀ hc0).mp hlog
    linarith only [this]
  have hr : 0 < genSlope a n := by unfold genSlope; positivity
  have hbud : exp (-(genSlope a n * ((α / 2) * (n : ℝ)))) ≤ prob P := by
    dsimp only [a]
    rw [genSlope_budget hα0 hn]
    exact hp
  obtain ⟨S₁, hS₁_card, hS₁_prob, hS₁_ctrl⟩ := regular_projection P hr hbud
  let Q : V n → Prop := Winner P S₁
  have hQ_mono : Monotone Q := winner_mono hm S₁
  have hQ_ge : (n : ℝ) ^ (-β) ≤ prob Q := hp.trans hS₁_prob
  have hpQ : 0 < prob Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hn' (-β)) hQ_ge
  have hQ_gt : (n : ℝ) ^ (-c) < prob Q := by
    by_contra! hle
    have hlo : c * log (n : ℝ) ≤ log (1 / prob Q) := by
      have hh := log_le_log hpQ hle
      rw [Real.log_rpow hn'] at hh
      rw [one_div, log_inv]
      linarith only [hh]
    have hhi : log (1 / prob Q) ≤ β * log (n : ℝ) := by
      have hh := log_le_log (Real.rpow_pos_of_pos hn' (-β)) hQ_ge
      rw [Real.log_rpow hn'] at hh
      rw [one_div, log_inv]
      linarith only [hh]
    have hs : 0 ≤ genSlope a n := hr.le
    have hcap : gainSum Q ≤ b * log (n : ℝ) :=
      genSlope_gain_cap hn hpQ hS₁_ctrl hs hu
    refine P358.SparseLimit.too_many_steps (F := F Q) hc0 hb0 hJ hlog' hpQ
      (h4c.trans hlo) hlo hcap ?_
    intro j hj
    refine hall j hj Q hQ_mono hpQ hlo hhi hcap ?_
    intro T hT
    rw [div_le_iff₀ hpQ, mul_comm (exp 1)]
    exact (hS₁_ctrl T).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hT hs).trans hu)) hpQ.le)
  obtain ⟨S₂, hS₂_card, hS₂_win⟩ := hgreedy Q hQ_mono hQ_gt
  refine ⟨S₁ ∪ S₂, ?_, ?_⟩
  · have hS₂_real : (S₂.card : ℝ) ≤ (α / 3) * (n : ℝ) :=
      (Nat.cast_le.mpr hS₂_card).trans (Nat.floor_le (by positivity))
    have h6 : 6 < α * (n : ℝ) := by
      have hceil : 6 / α < (n : ℝ) :=
        (Nat.le_ceil (6 / α)).trans_lt (by exact_mod_cast hnbig)
      linarith only [(div_lt_iff₀ hα0).mp hceil]
    have hunion_real : ((S₁ ∪ S₂).card : ℝ) ≤ (⌊α * (n : ℝ)⌋₊ : ℝ) := by
      have hcard : ((S₁ ∪ S₂).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
        exact_mod_cast card_union_le S₁ S₂
      have hfl : α * (n : ℝ) - 1 < (⌊α * (n : ℝ)⌋₊ : ℝ) :=
        Nat.sub_one_lt_floor (α * (n : ℝ))
      linarith only [hcard, hS₁_card, hS₂_real, h6, hfl]
    exact_mod_cast hunion_real
  · rwa [← winner_join]
theorem arbitrary_fraction
    (F : ∀ {n : ℕ}, (V n → Prop) → ℕ → ℝ) (h : P358.SparseLimit.FixedStep @F)
    {α β ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      (n : ℝ) ^ (-β) ≤ expectation f →
      ∃ S : Finset (Fin n), S.card = ⌊α * (n : ℝ)⌋₊ ∧
        1 - ε < Iplus f S + expectation f := by
  filter_upwards [monotone_arbitrary_fraction F h hα0 hα1 hβ0 hε0 hε1] with n hn f hf
  obtain ⟨P, hPmono, hPprob, hPwin⟩ := compression (accepts f)
  have hPden : (n : ℝ) ^ (-β) ≤ prob P := by
    rw [hPprob, prob_accepts]
    exact hf
  obtain ⟨S₀, hS₀_card, hS₀_win⟩ := hn P hPmono hPden
  have hfloor_le : ⌊α * (n : ℝ)⌋₊ ≤ n := by
    have h1 : (⌊α * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_left (Nat.cast_nonneg n) hα1.le)
    exact_mod_cast h1
  obtain ⟨S, hS₀S, _, hScard⟩ :=
    exists_subsuperset_card_eq (subset_univ S₀) hS₀_card (by simpa using hfloor_le)
  refine ⟨S, hScard, ?_⟩
  have hwin : 1 - ε < prob (Winner (accepts f) S) :=
    hS₀_win.trans_le ((pad hS₀S P).trans (hPwin S))
  rw [winner_iff] at hwin
  linarith only [hwin]
theorem no_small_coalition_of_poly_density
    (F : ∀ {n : ℕ}, (V n → Prop) → ℕ → ℝ) (h : P358.SparseLimit.FixedStep @F)
    {α δ β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      (n : ℝ) ^ (-β) ≤ expectation f →
      expectation f ≤ 1 / 2 →
      ¬ NoInfluentialCoalition f α δ := by
  have ha0 : 0 < 1 / 2 - δ := by linarith
  have ha1 : 1 / 2 - δ < 1 := by linarith
  have hε0 : 0 < 1 / 2 - α := by linarith
  have hε1 : 1 / 2 - α < 1 := by linarith
  filter_upwards [arbitrary_fraction F h ha0 ha1 hβ0 hε0 hε1] with n hn f hden hhalf hno
  obtain ⟨S, hScard, hwin⟩ := hn f hden
  have hSle : (S.card : ℝ) ≤ (1 / 2 - δ) * (n : ℝ) := by
    rw [hScard]
    exact Nat.floor_le (by positivity)
  have hI : Iplus f S < α := hno S hSle
  linarith only [hwin, hI, hhalf]
theorem no_optimal_density_polynomial_possibility
    (F : ∀ {n : ℕ}, (V n → Prop) → ℕ → ℝ) (h : P358.SparseLimit.FixedStep @F) :
    ¬ OptimalDensityPolynomialPossibility := by
  intro hopt
  obtain ⟨β, hβ, N₀, hN₀⟩ := hopt (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hno := no_small_coalition_of_poly_density F h
    (α := 1 / 4) (δ := 1 / 4) (β := β)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ
  obtain ⟨n, h1, h2⟩ := (hno.and (eventually_ge_atTop N₀)).exists
  obtain ⟨f, hden, hhalf, hcoal⟩ := hN₀ n h2
  exact h1 f hden.le hhalf.le hcoal
end P358.SparseGeneral
end
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_polynomial_density_without_influential_coalitions_p_0104.main) := by
  intro h
  apply P358.SparseGeneral.no_optimal_density_polynomial_possibility (@P358.SparseLimit.potential) P358.SparseLimit.ballot_step
  have hE : ∀ {n : ℕ} (g : (Fin n → Bool) → Bool),
      OMA.S_bourgain_p358.expectation g =
      OMA.S_polynomial_density_without_influential_coalitions_p_0104.E g := by
    intro n g
    unfold OMA.S_bourgain_p358.expectation OMA.S_bourgain_p358.cubeProb
      OMA.S_polynomial_density_without_influential_coalitions_p_0104.E
    congr 1
    exact_mod_cast (by
      refine Finset.card_nbij id ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro _ _ _ _ he; exact he
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x, by simp [hx], rfl⟩)
  intro α δ hα hδ hδ'
  obtain ⟨β, hβ, N₀, hN₀⟩ := h α δ hα hδ hδ'
  refine ⟨β, hβ, N₀, fun n hn => ?_⟩
  obtain ⟨f, hlo, hhi, hcoal⟩ := hN₀ n hn
  refine ⟨f, by rwa [hE f], by rwa [hE f], fun S hS => ?_⟩
  have hI : OMA.S_bourgain_p358.Iplus f S =
      OMA.S_polynomial_density_without_influential_coalitions_p_0104.Iplus S f := by
    unfold OMA.S_bourgain_p358.Iplus OMA.S_bourgain_p358.cubeProb
      OMA.S_polynomial_density_without_influential_coalitions_p_0104.Iplus
    rw [hE f]
    congr 2
    exact_mod_cast (by
      refine Finset.card_nbij id ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨y, hfy, hy⟩ := hx
        exact ⟨y, fun i hi => (hy i hi).symm, hfy⟩
      · intro _ _ _ _ he; exact he
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨y, hy, hfy⟩ := hx
        exact ⟨x, by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨y, hfy, fun i hi => (hy i hi).symm⟩, rfl⟩)
  rw [hI]
  exact hcoal S hS
