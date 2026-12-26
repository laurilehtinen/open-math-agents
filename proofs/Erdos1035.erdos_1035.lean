import FormalConjectures.ErdosProblems.«1035»

-- Problem: Erdős Problem 1035
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1035.lean (declaration Erdos1035.erdos_1035)
-- Credit: @laurilehtinen

/-
Attribution & License Notice.
The spanning-hypercube formalization below (namespaces `Erdos1035Spanning` and `SpanningCube`)
is ported from `1337isnot1337/solved-conjectures`
  https://github.com/1337isnot1337/solved-conjectures (commit 22e8e8ad5f4983c021c93b12064fa26b7173b377),
licensed under the MIT License (Copyright (c) 2026 Repository contributors), specifically the 16 files:
  lean/Conjectures/Erdos1035Spanning.lean
  lean/Conjectures/SpanningCube{Law,Hall,Bridge,Clocks,Design,Columns,Heights,Placement,Scores,Select,Levels,Lists,Match,Large,Main}.lean
The mathematical proof follows Howe, Huffman, Kohlmeyer, and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026).

Modifications for Lean 4.33.1 / Left to Solve single-file verification:
- Merged the 16 modules in topological order under one `noncomputable section` with each module's
  `open` directives isolated in its own `section Mod_... ... end Mod_...` block.
- Replaced Lean 4.35 `ite_eq_left`/`ite_eq_right` with `if_pos`/`if_neg` and Mathlib 4.35
  `prod_le_prod` (1-arg Nat form) with `Finset.prod_le_prod'` at two lines in `SpanningCubeClocks`.
- Added explicit type annotation `(0 : ℝ) < 4` and `set_option maxHeartbeats 800000 in` on `exists_big` in `SpanningCubeLarge`, plus final bridge `OMA.solution`.

MIT License:
Copyright (c) 2026 Repository contributors
Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction,
including without limitation the rights to use, copy, modify, merge, publish, distribute,
sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:
The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.
THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT
NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

noncomputable section

-- === Erdos1035Spanning.lean ===
section Mod_Erdos1035Spanning

/-! # Spanning hypercubes from the lists of even vertices

In the formulation of Erdős 1035, a cube edge changes exactly one bit.
We prove an exact Hall criterion on the unused vertices, given a placement
of the odd vertices. We also show that a uniform positive missing-density
bound for all sufficiently large dimensions suffices, even for arbitrary
finite vertex types. The construction of such placements is a separate input.
-/

open scoped Classical
open Finset

namespace Erdos1035Spanning

abbrev Word (d : ℕ) := Fin d → Bool

variable {d : ℕ} {V : Type*}

def Edge (x y : Word d) : Prop := ∃! i, x i ≠ y i

def odd (x : Word d) : Prop := Odd (univ.filter fun i => x i).card

def Spans (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ e : Word d ≃ V, ∀ x y, Edge x y → G.Adj (e x) (e y)

private lemma edge_symm {x y : Word d} (h : Edge x y) : Edge y x := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, Ne.symm hi, fun j hj => h j (Ne.symm hj)⟩

private lemma different_parity {x y : Word d} (h : Edge x y) : odd x ↔ ¬ odd y := by
  obtain ⟨i, hi, h⟩ := h
  let X (z : Word d) := univ.filter fun j => z j
  have rest : (X x).erase i = (X y).erase i := by
    ext j
    by_cases e : j = i
    · subst j; simp
    have : x j = y j := Classical.byContradiction fun hj => e (h j hj)
    simp [X, this]
  have size (z : Word d) : (X z).card = ((X z).erase i).card + (z i).toNat := by
    cases e : z i
    · have out : i ∉ X z := by simp [X, e]
      rw [erase_eq_of_notMem out]; rfl
    · exact (card_erase_add_one (show i ∈ X z by simp [X, e])).symm
  change Odd (X x).card ↔ ¬ Odd (X y).card
  rw [size x, size y, rest, Nat.odd_iff, Nat.odd_iff]
  cases hx : x i <;> cases hy : y i <;> simp_all only [Bool.toNat_true,
    Bool.toNat_false, ne_eq, not_true_eq_false] <;> omega

abbrev OddWord (d : ℕ) := {x : Word d // odd x}
abbrev EvenWord (d : ℕ) := {x : Word d // ¬ odd x}

variable [Fintype V]

def choices (G : SimpleGraph V) (f : OddWord d ↪ V) (y : EvenWord d) : Finset V :=
  univ.filter fun v => v ∉ Set.range f ∧ ∀ x : OddWord d, Edge x.val y.val → G.Adj (f x) v

def Feasible (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ f : OddWord d ↪ V, ∀ S : Finset (EvenWord d), S.card ≤ (S.biUnion (choices G f)).card

/-- Common-neighbor lists can be matched exactly when the cube spans. -/
theorem hall_iff (G : SimpleGraph V) (hv : Fintype.card V = 2 ^ d) :
    Feasible d G ↔ Spans d G := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' (choices G f)).mp hf
    have disj (x : OddWord d) (y : EvenWord d) : f x ≠ g y := by
      exact fun he => (mem_filter.mp (h y)).2.1 ⟨x, he⟩
    let a := fun x : Word d => if t : odd x then f ⟨x, t⟩ else g ⟨x, t⟩
    have inj : Function.Injective a := by
      intro x y he
      dsimp [a] at he
      split_ifs at he
      · exact congrArg Subtype.val (f.injective he)
      · exact (disj _ _ he).elim
      · exact (disj _ _ he.symm).elim
      · exact congrArg Subtype.val (hg he)
    have bij := (Fintype.bijective_iff_injective_and_card a).mpr
      ⟨inj, by simp [Word, hv]⟩
    refine ⟨Equiv.ofBijective a bij, ?_⟩
    intro x y e
    change G.Adj (a x) (a y)
    by_cases hx : odd x
    · have hy := (different_parity e).mp hx
      simp only [a, hx, hy, ↓reduceDIte]
      exact (mem_filter.mp (h ⟨y, hy⟩)).2.2 ⟨x, hx⟩ e
    · have hy := (different_parity (edge_symm e)).mpr hx
      simp only [a, hx, hy, ↓reduceDIte]
      exact ((mem_filter.mp (h ⟨x, hx⟩)).2.2 ⟨y, hy⟩ (edge_symm e)).symm
  · rintro ⟨e, h⟩
    let f : OddWord d ↪ V := ⟨fun x => e x, e.injective.comp Subtype.val_injective⟩
    refine ⟨f, (all_card_le_biUnion_card_iff_existsInjective' (choices G f)).mpr
      ⟨fun y => e y, e.injective.comp Subtype.val_injective, ?_⟩⟩
    intro y
    refine mem_filter.mpr ⟨mem_univ _, ?_, fun x => h _ _⟩
    rintro ⟨x, he⟩
    exact y.property ((e.injective (show e x.val = e y.val from he)) ▸ x.property)

def Dense (d : ℕ) (c : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ v, (1 - c) * 2 ^ d < ((univ.filter fun w => G.Adj v w).card : ℝ)

/-- Uniformity on a tail suffices. Below the threshold the smaller chosen
constant forces degree strictly larger than the order minus one. -/
theorem all_dimensions (K : ℕ) (c : ℝ) (hc : 0 < c)
    (large : ∀ d ≥ K, ∀ (G : SimpleGraph (Fin (2 ^ d))), Dense d c G → Feasible d G) :
    ∃ b : ℝ, 0 < b ∧ ∀ d : ℕ, ∀ (U : Type*) [Fintype U], Fintype.card U = 2 ^ d →
      ∀ G : SimpleGraph U, Dense d b G → Spans d G := by
  let b := min c ((2 : ℝ) ^ K)⁻¹
  refine ⟨b, lt_min hc (by positivity), ?_⟩
  intro n U _ hU G hd
  let e : Fin (2 ^ n) ≃ U := Fintype.equivOfCardEq (by simp [hU])
  have deg (v : U) : (1 - b) * 2 ^ n < (G.degree v : ℝ) := by
    have eq : (univ.filter fun w => G.Adj v w) = G.neighborFinset v := by ext; simp
    have h := hd v
    rw [eq, G.card_neighborFinset_eq_degree] at h
    exact h
  by_cases hn : K ≤ n
  · have hi : Dense n c (G.comap e) := by
      intro v
      have eq : (univ.filter fun w => (G.comap e).Adj v w) =
          (G.comap e).neighborFinset v := by ext; simp
      erw [eq, SimpleGraph.card_neighborFinset_eq_degree, ((SimpleGraph.Iso.comap e G).degree_eq v).symm]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) (by
        positivity)) (deg (e v))
    obtain ⟨p, hp⟩ := (hall_iff _ (Fintype.card_fin _)).mp (large n hn _ hi)
    exact ⟨p.trans e, hp⟩
  · let v := e ⟨0, by positivity⟩
    have hdeg := G.degree_lt_card_verts v
    rw [hU] at hdeg
    have le : (G.degree v : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hdeg
    have bound : b * 2 ^ n ≤ 1 := by
      calc
        _ ≤ ((2 : ℝ) ^ K)⁻¹ * 2 ^ K := mul_le_mul (min_le_right _ _)
          (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hn)) (by positivity) (by positivity)
        _ = _ := inv_mul_cancel₀ (by positivity)
    have := deg v
    exfalso
    linarith

end Erdos1035Spanning
end Mod_Erdos1035Spanning

-- === SpanningCubeLaw.lean ===
section Mod_SpanningCubeLaw

/-! # Finite product laws

Expectations here are finite weighted sums. The two main facts are the product
rule for functions of disjoint coordinates and a tail bound that uses joint
moments on separated sets of indices only.

The tail bound is Lemma 4 of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), a case of the
scattered moments lemma in OpenAI's hypercube Ramsey paper.
-/

open scoped Classical
open Finset

namespace SpanningCube

variable {Ω Y ι κ α : Type*}

def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_pos {p : Prop} (h : p) : ind p = 1 := if_pos h
lemma ind_neg {p : Prop} (h : ¬p) : ind p = 0 := if_neg h
lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_mono {p r : Prop} (h : p → r) : ind p ≤ ind r := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg r
lemma ind_and (p r : Prop) : ind (p ∧ r) = ind p * ind r := by
  unfold ind; split_ifs <;> simp_all
lemma ind_forall (J : Finset Y) (p : Y → Prop) : ind (∀ y ∈ J, p y) = ∏ y ∈ J, ind (p y) := by
  by_cases h : ∀ y ∈ J, p y
  · rw [ind_pos h, prod_congr rfl fun y hy => ind_pos (h y hy), prod_const_one]
  · rw [ind_neg h]
    push Not at h
    obtain ⟨y, hy, hn⟩ := h
    exact (prod_eq_zero hy (ind_neg hn)).symm
lemma sum_ind (s : Finset Y) (p : Y → Prop) [DecidablePred p] :
    ∑ y ∈ s, ind (p y) = #{y ∈ s | p y} := by
  rw [card_filter]
  push_cast
  exact sum_congr rfl fun y _ => by by_cases h : p y <;> simp [ind, h]

/-- Monotonicity of finite products of nonnegative numbers. -/
lemma prod_mono {s : Finset Y} {f g : Y → ℝ} (h0 : ∀ y ∈ s, 0 ≤ f y) (h : ∀ y ∈ s, f y ≤ g y) :
    ∏ y ∈ s, f y ≤ ∏ y ∈ s, g y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (h a (mem_insert_self _ _))
      (ih (fun y hy => h0 y (mem_insert_of_mem hy)) fun y hy => h y (mem_insert_of_mem hy))
      (prod_nonneg fun y hy => h0 y (mem_insert_of_mem hy))
      ((h0 a (mem_insert_self _ _)).trans (h a (mem_insert_self _ _)))

structure Weight [Fintype Ω] (w : Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

def E [Fintype Ω] (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x
def Pr [Fintype Ω] (w : Ω → ℝ) (A : Ω → Prop) : ℝ := E w fun x => ind (A x)

section basic
variable [Fintype Ω] {w f g : Ω → ℝ}

lemma E_mono (hw : Weight w) (h : ∀ x, f x ≤ g x) : E w f ≤ E w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw.nonneg x)

/-- It is enough to compare on the support. -/
lemma E_mono_supp (hw : Weight w) (h : ∀ x, 0 < w x → f x ≤ g x) : E w f ≤ E w g := by
  refine sum_le_sum fun x _ => ?_
  rcases (hw.nonneg x).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (h x h0) h0.le

lemma E_nonneg (hw : Weight w) (h : ∀ x, 0 ≤ f x) : 0 ≤ E w f :=
  sum_nonneg fun x _ => mul_nonneg (hw.nonneg x) (h x)

lemma E_const (hw : Weight w) (c : ℝ) : E w (fun _ => c) = c := by
  rw [E, ← sum_mul, hw.total, one_mul]

lemma E_mul (c : ℝ) : E w (fun x => c * f x) = c * E w f := by
  simp only [E, mul_sum]; exact sum_congr rfl fun x _ => by ring

lemma E_add : E w (fun x => f x + g x) = E w f + E w g := by
  simp only [E, mul_add, sum_add_distrib]

lemma E_sum (s : Finset Y) (f : Y → Ω → ℝ) :
    E w (fun x => ∑ y ∈ s, f y x) = ∑ y ∈ s, E w (f y) := by
  simp only [E, mul_sum]; exact sum_comm

lemma E_comm [Fintype Y] (u : Y → ℝ) (f : Ω → Y → ℝ) :
    E w (fun x => E u (f x)) = E u (fun y => E w fun x => f x y) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

lemma Pr_nonneg (hw : Weight w) (A : Ω → Prop) : 0 ≤ Pr w A :=
  E_nonneg hw fun _ => ind_nonneg _

lemma Pr_mono (hw : Weight w) {A B : Ω → Prop} (h : ∀ x, 0 < w x → A x → B x) :
    Pr w A ≤ Pr w B := E_mono_supp hw fun x hx => ind_mono (h x hx)

lemma Pr_le_one (hw : Weight w) (A : Ω → Prop) : Pr w A ≤ 1 :=
  (E_mono hw fun _ => ind_le_one _).trans (E_const hw 1).le

lemma markov (hw : Weight w) (hf : ∀ x, 0 ≤ f x) (c : ℝ) :
    c * Pr w (fun x => c ≤ f x) ≤ E w f := by
  rw [Pr, ← E_mul]
  refine E_mono hw fun x => ?_
  by_cases h : c ≤ f x
  · rw [ind_pos h, mul_one]; exact h
  · rw [ind_neg h, mul_zero]; exact hf x

lemma markov' (hw : Weight w) (hf : ∀ x, 0 ≤ f x) {c b : ℝ} (hc : 0 < c)
    (h : E w f ≤ c * b) : Pr w (fun x => c ≤ f x) ≤ b :=
  le_of_mul_le_mul_left ((markov hw hf c).trans h) hc

lemma Pr_or (hw : Weight w) (A B : Ω → Prop) : Pr w (fun x => A x ∨ B x) ≤ Pr w A + Pr w B := by
  rw [Pr, Pr, Pr, ← E_add]
  refine E_mono hw fun x => ?_
  by_cases ha : A x
  · rw [ind_pos ha, ind_pos (Or.inl ha)]; linarith [ind_nonneg (B x)]
  · rw [ind_neg ha, zero_add]; exact ind_mono fun h => h.resolve_left ha

lemma Pr_exists (hw : Weight w) (s : Finset Y) (A : Y → Ω → Prop) :
    Pr w (fun x => ∃ y ∈ s, A y x) ≤ ∑ y ∈ s, Pr w (A y) := by
  simp only [Pr]
  rw [← E_sum]
  refine E_mono hw fun x => ?_
  by_cases h : ∃ y ∈ s, A y x
  · obtain ⟨y, hy, ha⟩ := h
    rw [ind_pos ⟨y, hy, ha⟩, ← ind_pos ha]
    exact single_le_sum (f := fun y => ind (A y x)) (fun _ _ => ind_nonneg _) hy
  · rw [ind_neg h]; exact sum_nonneg fun _ _ => ind_nonneg _

lemma Pr_exists_le [Fintype Y] (hw : Weight w) (A : Y → Ω → Prop) {c : ℝ}
    (h : ∀ y, Pr w (A y) ≤ c) : Pr w (fun x => ∃ y, A y x) ≤ Fintype.card Y * c := by
  have := Pr_exists hw univ A
  simp only [mem_univ, true_and] at this
  refine this.trans ((sum_le_sum fun y _ => h y).trans_eq ?_)
  simp

lemma exists_good (hw : Weight w) {A : Ω → Prop} (h : Pr w A < 1) : ∃ x, 0 < w x ∧ ¬A x := by
  by_contra hn
  push Not at hn
  have : (1 : ℝ) ≤ Pr w A := by
    rw [← E_const hw 1]
    exact E_mono_supp hw fun x hx => (ind_pos (hn x hx)).ge
  linarith

/-- A second draw whose law depends on the first. -/
lemma Weight.bind [Fintype Y] {k : Ω → Y → ℝ} (hw : Weight w) (hk : ∀ x, Weight (k x)) :
    Weight fun p : Ω × Y => w p.1 * k p.1 p.2 := by
  refine ⟨fun p => mul_nonneg (hw.nonneg _) ((hk _).nonneg _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, (hk _).total, mul_one, hw.total]

lemma E_bind [Fintype Y] (k : Ω → Y → ℝ) (f : Ω × Y → ℝ) :
    E (fun p : Ω × Y => w p.1 * k p.1 p.2) f = E w fun x => E (k x) fun y => f (x, y) := by
  simp only [E, Fintype.sum_prod_type, mul_sum, mul_assoc]

end basic

section uniform
variable [Fintype α]

def unif (S : Finset α) (a : α) : ℝ := if a ∈ S then (#S : ℝ)⁻¹ else 0

lemma unif_weight {S : Finset α} (h : S.Nonempty) : Weight (unif S) := by
  constructor
  · intro a; unfold unif; split_ifs <;> positivity
  · have : (#S : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    simp only [unif, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ this

lemma E_unif (S : Finset α) (f : α → ℝ) : E (unif S) f = (∑ a ∈ S, f a) / #S := by
  simp only [E, unif, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  rw [← mul_sum, div_eq_inv_mul]

lemma Pr_unif (S : Finset α) (A : α → Prop) [DecidablePred A] :
    Pr (unif S) A = #{a ∈ S | A a} / (#S : ℝ) := by
  rw [Pr, E_unif, sum_ind]

omit [Fintype α] in
lemma unif_pos {S : Finset α} {a : α} (h : 0 < unif S a) : a ∈ S := by
  by_contra hn; simp [unif, hn] at h

end uniform

section product
variable [Fintype ι] [DecidableEq ι] [Fintype α] {q : ι → α → ℝ}

def law (q : ι → α → ℝ) (x : ι → α) : ℝ := ∏ i, q i (x i)

lemma law_weight (hq : ∀ i, Weight (q i)) : Weight (law q) := by
  refine ⟨fun x => prod_nonneg fun i _ => (hq i).nonneg _, ?_⟩
  have := prod_univ_sum (fun _ : ι => (univ : Finset α)) q
  simp only [Fintype.piFinset_univ] at this
  unfold law
  rw [← this]
  exact prod_eq_one fun i _ => (hq i).total

omit [DecidableEq ι] in
lemma law_pos (hq : ∀ i, Weight (q i)) {x : ι → α} (h : 0 < law q x) (i : ι) : 0 < q i (x i) :=
  ((hq i).nonneg _).lt_of_ne' fun h0 => h.ne' (prod_eq_zero (mem_univ i) h0)

lemma E_mul_of_disjoint {A : Set ι} (hq : ∀ i, Weight (q i)) {f g : (ι → α) → ℝ}
    (hf : DependsOn f A) (hg : DependsOn g Aᶜ) :
    E (law q) (fun x => f x * g x) = E (law q) f * E (law q) g := by
  let mix (x y : ι → α) : ι → α := fun i => if i ∈ A then x i else y i
  have mm (x y) : mix (mix x y) (mix y x) = x := by
    funext i; by_cases hi : i ∈ A <;> simp [mix, hi]
  let σ : ((ι → α) × (ι → α)) ≃ ((ι → α) × (ι → α)) :=
    { toFun := fun p => (mix p.1 p.2, mix p.2 p.1)
      invFun := fun p => (mix p.1 p.2, mix p.2 p.1)
      left_inv := fun p => by simp [mm]
      right_inv := fun p => by simp [mm] }
  have lm (x y) : law q (mix x y) * law q (mix y x) = law q x * law q y := by
    simp only [law, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [mix, hi, mul_comm]
  have fm (x y) : f (mix x y) = f x := hf fun i hi => by simp [mix, hi]
  have gm (x y) : g (mix x y) = g y := hg fun i hi => by
    have hi : i ∉ A := hi
    simp [mix, hi]
  have one := (law_weight hq).total
  calc
    _ = (∑ x, law q x * (f x * g x)) * ∑ y, law q y := by rw [one, mul_one]; rfl
    _ = ∑ p : (ι → α) × (ι → α), law q p.1 * (f p.1 * g p.1) * law q p.2 := by
      rw [sum_mul_sum, ← sum_product']; rfl
    _ = ∑ p : (ι → α) × (ι → α), law q p.1 * f p.1 * (law q p.2 * g p.2) := by
      rw [← σ.sum_comp]
      refine sum_congr rfl fun p _ => ?_
      change law q (mix p.1 p.2) * (f (mix p.1 p.2) * g (mix p.1 p.2)) * law q (mix p.2 p.1) = _
      rw [fm, gm]
      linear_combination (f p.1 * g p.2) * lm p.1 p.2
    _ = _ := by rw [E, E, sum_mul_sum, ← sum_product']; rfl

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
lemma dependsOn_prod (J : Finset Y) (f : Y → (ι → α) → ℝ) (A : Y → Set ι) (B : Set ι)
    (hf : ∀ y ∈ J, DependsOn (f y) (A y)) (h : ∀ y ∈ J, A y ⊆ B) :
    DependsOn (fun x => ∏ y ∈ J, f y x) B :=
  fun _ _ hx => prod_congr rfl fun y hy => hf y hy fun i hi => hx i (h y hy hi)

lemma E_prod (hq : ∀ i, Weight (q i)) (J : Finset Y) (f : Y → (ι → α) → ℝ) (A : Y → Set ι)
    (hf : ∀ y ∈ J, DependsOn (f y) (A y))
    (hd : ∀ y ∈ J, ∀ z ∈ J, y ≠ z → Disjoint (A y) (A z)) :
    E (law q) (fun x => ∏ y ∈ J, f y x) = ∏ y ∈ J, E (law q) (f y) := by
  induction J using Finset.induction_on with
  | empty => simpa using E_const (law_weight hq) 1
  | insert a J ha ih =>
    simp only [prod_insert ha]
    rw [E_mul_of_disjoint (A := A a) hq (hf a (mem_insert_self _ _))
      (dependsOn_prod J f A _ (fun y hy => hf y (mem_insert_of_mem hy)) fun y hy =>
        (hd y (mem_insert_of_mem hy) a (mem_insert_self _ _)
          (fun e => ha (e ▸ hy))).subset_compl_right),
      ih (fun y hy => hf y (mem_insert_of_mem hy)) fun y hy z hz =>
        hd y (mem_insert_of_mem hy) z (mem_insert_of_mem hz)]

lemma E_coord (hq : ∀ i, Weight (q i)) (i : ι) (g : α → ℝ) :
    E (law q) (fun x => g (x i)) = E (q i) g := by
  have h := prod_univ_sum (fun _ : ι => (univ : Finset α))
    (fun j a => if j = i then q j a * g a else q j a)
  simp only [Fintype.piFinset_univ] at h
  have l : ∏ j, ∑ a, (if j = i then q j a * g a else q j a) = E (q i) g := by
    rw [prod_eq_single i]
    · simp [E]
    · intro j _ hj; simp [hj, (hq j).total]
    · simp
  rw [← l, h]
  refine sum_congr rfl fun x _ => ?_
  rw [law, ← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ (fun j => if j = i then _ else _) (mem_univ i)]
  simp only [ite_true]
  rw [prod_congr rfl fun j hj => if_neg (ne_of_mem_erase hj)]
  ring

lemma E_coords (hq : ∀ i, Weight (q i)) (J : Finset ι) (g : ι → α → ℝ) :
    E (law q) (fun x => ∏ i ∈ J, g i (x i)) = ∏ i ∈ J, E (q i) (g i) := by
  rw [E_prod hq J (fun i x => g i (x i)) (fun i => {i})
    (fun i _ x y h => congrArg (g i) (h i rfl)) (fun i _ j _ h => by simpa using h)]
  exact prod_congr rfl fun i _ => E_coord hq i (g i)

/-- Marginals of a product law. -/
lemma E_emb [Fintype κ] [DecidableEq κ] (hq : ∀ i, Weight (q i)) (e : κ → ι) (he : Function.Injective e)
    (f : (κ → α) → ℝ) :
    E (law q) (fun x => f fun k => x (e k)) = E (law fun k => q (e k)) f := by
  have h (x : ι → α) : f (fun k => x (e k)) =
      ∑ z : κ → α, f z * ∏ k, ind (x (e k) = z k) := by
    rw [sum_eq_single fun k => x (e k)]
    · simp [ind]
    · intro z _ hz
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
      rw [prod_eq_zero (mem_univ k) (ind_neg fun e => hk e.symm), mul_zero]
    · simp
  simp only [h]
  rw [E_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [E_mul, mul_comm, law]
  congr 1
  rw [E_prod hq univ (fun k x => ind (x (e k) = z k)) (fun k => {e k})
    (fun k _ x y h => congrArg (fun a => ind (a = z k)) (h (e k) rfl)) (fun j _ k _ h => by simpa using he.ne h)]
  refine prod_congr rfl fun k _ => ?_
  rw [E_coord hq (e k) fun a => ind (a = z k)]
  simp [E, ind]

/-- Only the laws of the coordinates that are read matter. -/
lemma E_congr_law {r : ι → α → ℝ} (hq : ∀ i, Weight (q i)) (hr : ∀ i, Weight (r i))
    (J : Finset ι) (h : ∀ i ∈ J, q i = r i) {f : (ι → α) → ℝ} (hf : DependsOn f (J : Set ι)) :
    E (law q) f = E (law r) f := by
  by_cases ne : Nonempty (ι → α)
  · obtain ⟨x₀⟩ := ne
    let g : ({i // i ∈ J} → α) → ℝ := fun z => f fun i => if hi : i ∈ J then z ⟨i, hi⟩ else x₀ i
    have hg (x : ι → α) : f x = g fun k => x k.val := hf fun i hi => by
      have hi : i ∈ J := hi
      simp [hi]
    have a := E_emb hq (fun k : {i // i ∈ J} => k.val) Subtype.val_injective g
    have b := E_emb hr (fun k : {i // i ∈ J} => k.val) Subtype.val_injective g
    simp only [← hg] at a b
    rw [a, b]
    congr 2
    funext k
    exact h k.val k.property
  · rw [not_nonempty_iff] at ne
    simp [E]

/-- Comparison of two product laws with bounded densities. -/
lemma E_law_le {r g : ι → α → ℝ} {c : ι → ℝ} (hq : ∀ i, Weight (q i))
    (h : ∀ i a, q i a ≤ c i * (r i a * g i a)) {f : (ι → α) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    E (law q) f ≤ (∏ i, c i) * E (law r) fun x => f x * ∏ i, g i (x i) := by
  rw [E, E, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have : law q x ≤ (∏ i, c i) * (law r x * ∏ i, g i (x i)) := by
    rw [law, law, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_mono (fun i _ => (hq i).nonneg _) fun i _ => h i _
  calc
    _ ≤ (∏ i, c i) * (law r x * ∏ i, g i (x i)) * f x := mul_le_mul_of_nonneg_right this (hf x)
    _ = _ := by ring

end product

section tail
variable [Fintype Ω] [Fintype Y] {w : Ω → ℝ} (X : Y → Ω → ℝ) (conf : Y → Y → Prop)

private def free (J : Finset Y) : Finset Y := univ.filter fun y => ∀ z ∈ J, ¬conf z y

private def tuples : ℕ → Finset Y → Ω → ℝ
  | 0, _, _ => 1
  | k + 1, J, x => ∑ y ∈ free conf J, X y x * tuples k (insert y J) x

private def Apart (J : Finset Y) : Prop := ∀ y ∈ J, ∀ z ∈ J, y ≠ z → ¬conf y z

/-- Joint moments on separated sets of at most `K` indices control the upper
tail of the sum. -/
theorem separated_tail [Nonempty Y] (hw : Weight w) (p : Y → ℝ) (K : ℕ) (Δ : ℝ)
    (hX : ∀ y x, 0 ≤ X y x) (hX' : ∀ y x, X y x ≤ 1) (hp : ∀ y, 0 ≤ p y)
    (hr : ∀ y, conf y y) (hs : ∀ y z, conf y z → conf z y) (hΔ : 0 < Δ)
    (hd : ∀ y, (#{z | conf y z} : ℝ) * K ≤ Δ * (Fintype.card Y : ℝ))
    (joint : ∀ J : Finset Y, #J ≤ K → (∀ y ∈ J, ∀ z ∈ J, y ≠ z → ¬conf y z) →
      E w (fun x => ∏ y ∈ J, X y x) ≤ ∏ y ∈ J, p y) :
    Pr w (fun x => ∑ y, p y + 2 * Δ * (Fintype.card Y : ℝ) ≤ ∑ y, X y x) ≤ Real.exp (-(Δ * K)) := by
  set m : ℝ := (Fintype.card Y : ℝ) with hm
  have m1 : 0 < m := Nat.cast_pos.mpr (Fintype.card_pos (α := Y))
  set S := ∑ y, p y
  have S0 : 0 ≤ S := sum_nonneg fun y _ => hp y
  set L := S + Δ * m
  have tn (k : ℕ) (J : Finset Y) (x) : 0 ≤ tuples X conf k J x := by
    induction k generalizing J with
    | zero => exact zero_le_one
    | succ k ih => exact sum_nonneg fun y _ => mul_nonneg (hX y x) (ih _)
  have notmem {J : Finset Y} {y} (h : y ∈ free conf J) : y ∉ J := fun hy =>
    (mem_filter.mp h).2 y hy (hr y)
  have low (k : ℕ) (J : Finset Y) (x) (hx : S + 2 * Δ * m ≤ ∑ y, X y x) (hk : #J + k ≤ K) :
      L ^ k ≤ tuples X conf k J x := by
    induction k generalizing J with
    | zero => exact le_rfl
    | succ k ih =>
      have mass : L ≤ ∑ y ∈ free conf J, X y x := by
        have cover : ∑ y ∈ (free conf J)ᶜ, X y x ≤ Δ * m := by
          have sub : (free conf J)ᶜ ⊆ J.biUnion fun z => {y | conf z y} := by
            intro y hy
            simp only [free, compl_filter, mem_filter, mem_univ, true_and] at hy
            push Not at hy
            simpa using hy
          have c1 : ∑ y ∈ (free conf J)ᶜ, X y x ≤ #((free conf J)ᶜ) := by
            simpa using sum_le_sum (s := (free conf J)ᶜ) fun y _ => hX' y x
          have c2 : (#((free conf J)ᶜ) : ℝ) ≤ ∑ z ∈ J, (#{y | conf z y} : ℝ) := by
            exact_mod_cast (card_le_card sub).trans card_biUnion_le
          have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
          have c3 : ∑ z ∈ J, (#{y | conf z y} : ℝ) ≤ #J * (Δ * m / K) := by
            rw [← nsmul_eq_mul]
            exact sum_le_card_nsmul _ _ _ fun z _ => (le_div_iff₀ K0).mpr (hd z)
          have c4 : (#J : ℝ) * (Δ * m / K) ≤ Δ * m := by
            have : (#J : ℝ) ≤ K := by exact_mod_cast (by omega : #J ≤ K)
            calc _ ≤ (K : ℝ) * (Δ * m / K) := by gcongr
              _ = _ := by field_simp
          linarith
        have := sum_add_sum_compl (free conf J) fun y => X y x
        linarith
      calc
        L ^ (k + 1) = L * L ^ k := by ring
        _ ≤ (∑ y ∈ free conf J, X y x) * L ^ k := by gcongr
        _ ≤ _ := by
          rw [sum_mul]
          refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (ih _ ?_) (hX y x)
          rw [card_insert_of_notMem (notmem hy)]; omega
  have up (k : ℕ) (J : Finset Y) (hJ : Apart conf J) (hk : #J + k ≤ K) :
      E w (fun x => (∏ y ∈ J, X y x) * tuples X conf k J x) ≤ (∏ y ∈ J, p y) * S ^ k := by
    induction k generalizing J with
    | zero => simpa [tuples] using joint J (by omega) hJ
    | succ k ih =>
      calc
        _ = ∑ y ∈ free conf J, E w (fun x =>
            (∏ z ∈ insert y J, X z x) * tuples X conf k (insert y J) x) := by
          rw [← E_sum]
          congr 1; funext x
          rw [tuples, mul_sum]
          refine sum_congr rfl fun y hy => ?_
          rw [prod_insert (notmem hy)]; ring
        _ ≤ ∑ y ∈ free conf J, (∏ z ∈ insert y J, p z) * S ^ k := by
          refine sum_le_sum fun y hy => ih _ ?_ ?_
          · have hy' := (mem_filter.mp hy).2
            intro a ha b hb hab
            rw [mem_insert] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · exact (hab rfl).elim
            · exact fun h => hy' b hb (hs _ _ h)
            · exact hy' a ha
            · exact hJ a ha b hb hab
          · rw [card_insert_of_notMem (notmem hy)]; omega
        _ = (∏ z ∈ J, p z) * S ^ k * ∑ y ∈ free conf J, p y := by
          rw [mul_sum]
          refine sum_congr rfl fun y hy => ?_
          rw [prod_insert (notmem hy)]; ring
        _ ≤ (∏ z ∈ J, p z) * S ^ k * S := by
          refine mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hp y)
            (mul_nonneg (prod_nonneg fun z _ => hp z) (pow_nonneg S0 k))
        _ = _ := by ring
  by_cases big : m < L
  · have : Pr w (fun x => S + 2 * Δ * m ≤ ∑ y, X y x) ≤ 0 := by
      rw [← E_const hw 0]
      refine E_mono hw fun x => (ind_neg ?_).le
      intro hx
      have : ∑ y, X y x ≤ m := by simpa [hm] using sum_le_sum (s := univ) fun y _ => hX' y x
      have : 0 < Δ * m := by positivity
      linarith
    exact this.trans (Real.exp_pos _).le
  · push Not at big
    have L0 : 0 < L := by positivity
    have main : L ^ K * Pr w (fun x => S + 2 * Δ * m ≤ ∑ y, X y x) ≤ S ^ K := by
      calc
        _ ≤ E w (fun x => tuples X conf K ∅ x) := by
          rw [Pr, ← E_mul]
          refine E_mono hw fun x => ?_
          by_cases hx : S + 2 * Δ * m ≤ ∑ y, X y x
          · rw [ind_pos hx, mul_one]; exact low K ∅ x hx (by simp)
          · rw [ind_neg hx, mul_zero]; exact tn _ _ _
        _ ≤ _ := by
          have := up K ∅ (by intro y hy; simp at hy) (by simp)
          simpa using this
    have ratio : S / L ≤ Real.exp (-Δ) := by
      have : S / L ≤ 1 - Δ := by
        rw [div_le_iff₀ L0]
        have : Δ * L ≤ Δ * m := by gcongr
        change S ≤ (1 - Δ) * L
        have e : L = S + Δ * m := rfl
        linarith
      linarith [Real.add_one_le_exp (-Δ)]
    calc
      _ ≤ S ^ K / L ^ K := by rw [le_div_iff₀ (by positivity)]; linarith
      _ = (S / L) ^ K := (div_pow _ _ _).symm
      _ ≤ Real.exp (-Δ) ^ K := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end tail

end SpanningCube
end Mod_SpanningCubeLaw

-- === SpanningCubeHall.lean ===
section Mod_SpanningCubeHall

/-! # Hall tests for the second placement

The Hall tests are Lemma 3 of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026).
-/

open scoped Classical
open Finset

namespace SpanningCube

abbrev W (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-- The closed ball of radius one, listed without repetition. -/
def ngb (y : W n) : Option (Fin n) → W n
  | none => y
  | some i => Function.update y i (!y i)

lemma ngb_ngb (y : W n) (o : Option (Fin n)) : ngb (ngb y o) o = y := by
  cases o with
  | none => rfl
  | some i => simp [ngb]

lemma ngb_injective (y : W n) : Function.Injective (ngb y) := by
  have h (i : Fin n) : Function.update y i (!y i) ≠ y := fun e => by
    have := congrFun e i
    simp at this
  rintro (_ | i) (_ | j) e
  · rfl
  · exact (h j e.symm).elim
  · exact (h i e).elim
  · by_contra hn
    have ne : i ≠ j := fun e => hn (by rw [e])
    have := congrFun e i
    simp [ngb, Function.update_of_ne ne] at this

lemma dist_ngb (y : W n) (o : Option (Fin n)) : hammingDist y (ngb y o) ≤ 1 := by
  cases o with
  | none => simp [ngb]
  | some i =>
    refine (card_le_card (t := {i}) fun j hj => ?_).trans (card_singleton i).le
    by_contra hn
    simp only [mem_singleton] at hn
    exact (mem_filter.mp hj).2 (by simp [ngb, Function.update_of_ne hn])

/-- The common neighborhood of a tuple of first-side labels. -/
def supp (R : W n → W n → Prop) (g : Option (Fin n) → W n) : Finset (W n) :=
  {v | ∀ o, R (g o) v}

def row (R : W n → W n → Prop) (f : W n → W n) (y : W n) : Finset (W n) :=
  supp R fun o => f (ngb y o)

def cover (R : W n → W n → Prop) {Q : ℕ} (T : Fin Q → Option (Fin n) → W n) : Finset (W n) :=
  univ.biUnion fun j => supp R (T j)

/-- Hall's condition only has to be tested against unions of few lists. -/
theorem representatives {Y V : Type*} [Fintype Y] [Fintype V]
    (hc : Fintype.card Y = Fintype.card V) (H : Y → Finset V) {d q : ℝ} (Q : ℕ) (hq : 0 < q)
    (hqd : q ≤ d) (hQ : (Fintype.card V : ℝ) ≤ Q * q) (h1 : ∀ y, d ≤ #(H y))
    (h2 : ∀ v, d ≤ #{y | v ∈ H y})
    (h3 : ∀ S : Finset Y, S.Nonempty → #S ≤ Q → d ≤ #(S.biUnion H) →
      (#(S.biUnion H) : ℝ) ≤ Fintype.card V - d →
      #{y | (#(H y \ S.biUnion H) : ℝ) < q} ≤ #(S.biUnion H)) :
    ∃ g : Y → V, Function.Injective g ∧ ∀ y, g y ∈ H y := by
  refine (all_card_le_biUnion_card_iff_exists_injective H).mp fun S => ?_
  by_contra bad
  push Not at bad
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨C, hC, hmax⟩ := exists_max_image
    (S.powerset.filter fun C => (#C : ℝ) * q ≤ #(C.biUnion H)) card
    ⟨∅, by simp⟩
  rw [mem_filter, mem_powerset] at hC
  have cap : (#(C.biUnion H) : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  have full (y : Y) (hy : y ∈ S) : (#(H y \ C.biUnion H) : ℝ) < q := by
    by_contra hn
    push Not at hn
    have hyC : y ∉ C := fun h => by
      rw [sdiff_eq_empty_iff_subset.mpr (subset_biUnion_of_mem H h)] at hn
      simp at hn; linarith
    have := hmax (insert y C) (by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset hy hC.1, ?_⟩
      have e : #((insert y C).biUnion H) = #(H y \ C.biUnion H) + #(C.biUnion H) := by
        rw [biUnion_insert, ← sdiff_union_self_eq_union, card_union_of_disjoint sdiff_disjoint]
      rw [e, card_insert_of_notMem hyC]
      push_cast
      linarith [hC.2])
    rw [card_insert_of_notMem hyC] at this
    omega
  have Cne : C.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    obtain ⟨y, hy⟩ := ne
    have := full y hy
    simp only [biUnion_empty, sdiff_empty] at this
    linarith [h1 y]
  have Cq : #C ≤ Q := by
    have : (#C : ℝ) ≤ Q := le_of_mul_le_mul_right (hC.2.trans (cap.trans hQ)) hq
    exact_mod_cast this
  have big : d ≤ #(C.biUnion H) := by
    obtain ⟨y, hy⟩ := Cne
    exact (h1 y).trans (by exact_mod_cast card_le_card (subset_biUnion_of_mem H hy))
  have CS : #(C.biUnion H) ≤ #(S.biUnion H) := card_le_card (biUnion_subset_biUnion_of_subset_left H hC.1)
  have small : (#S : ℝ) ≤ Fintype.card V - d := by
    obtain ⟨v, hv⟩ : ∃ v, v ∉ S.biUnion H := by
      by_contra hn
      push Not at hn
      have : S.biUnion H = univ := eq_univ_of_forall hn
      rw [this, card_univ, ← hc] at bad
      exact absurd (card_le_univ S) (by omega)
    have dis : Disjoint S ({y | v ∈ H y} : Finset Y) := by
      rw [disjoint_left]
      intro y hy hv'
      exact hv (mem_biUnion.mpr ⟨y, hy, (mem_filter.mp hv').2⟩)
    have : #S + #({y | v ∈ H y} : Finset Y) ≤ Fintype.card V := by
      rw [← card_union_of_disjoint dis, ← hc]; exact card_le_univ _
    have : (#S : ℝ) + #({y | v ∈ H y} : Finset Y) ≤ Fintype.card V := by exact_mod_cast this
    linarith [h2 v]
  have test := h3 C Cne Cq big (by
    have : (#(C.biUnion H) : ℝ) ≤ #S := by exact_mod_cast (CS.trans bad.le)
    linarith)
  have : #S ≤ #({y | (#(H y \ C.biUnion H) : ℝ) < q} : Finset Y) :=
    card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _, full y hy⟩
  omega

/-- The same tests, with the unions indexed by tuples that do not mention `f`. -/
theorem second_placement (R : W n → W n → Prop) (f : W n → W n) {d q : ℝ} (Q : ℕ) (hq : 0 < q)
    (hqd : q ≤ d) (hQ : (2 : ℝ) ^ n ≤ Q * q) (h1 : ∀ y, d ≤ #(row R f y))
    (h2 : ∀ v, d ≤ #{y | v ∈ row R f y})
    (h3 : ∀ T : Fin Q → Option (Fin n) → W n, d ≤ #(cover R T) →
      (#(cover R T) : ℝ) ≤ 2 ^ n - d →
      #{y | (#(row R f y \ cover R T) : ℝ) < q} ≤ #(cover R T)) :
    ∃ g : Equiv.Perm (W n), ∀ y o, R (f (ngb y o)) (g y) := by
  have cW : (Fintype.card (W n) : ℝ) = 2 ^ n := by simp
  have tests : ∀ S : Finset (W n), S.Nonempty → #S ≤ Q → d ≤ #(S.biUnion (row R f)) →
      (#(S.biUnion (row R f)) : ℝ) ≤ Fintype.card (W n) - d →
      #{y | (#(row R f y \ S.biUnion (row R f)) : ℝ) < q} ≤ #(S.biUnion (row R f)) := by
    intro S hS hSQ a b
    rw [cW] at b
    have : Nonempty S := hS.to_subtype
    obtain ⟨e⟩ : Nonempty (S ↪ Fin Q) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hSQ)
    have hs := Function.invFun_surjective e.injective
    have eq : S.biUnion (row R f) =
        cover R fun j => fun o => f (ngb (Function.invFun e j).val o) := by
      ext v
      simp only [cover, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, hv⟩
        obtain ⟨j, hj⟩ := hs ⟨y, hy⟩
        exact ⟨j, by rw [hj]; exact hv⟩
      · rintro ⟨j, hv⟩
        exact ⟨_, (Function.invFun e j).property, hv⟩
    rw [eq] at a b ⊢
    exact h3 _ a b
  rw [← cW] at hQ
  obtain ⟨g, hg, h⟩ := representatives (Y := W n) (V := W n) rfl (row R f) Q hq hqd hQ h1
    (fun v => by convert h2 v) fun S a b c e => by
      convert tests S a b (by convert c) (by convert e)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg),
    fun y o => (mem_filter.mp (h y)).2 o⟩

/-- Every row and column misses at most a fraction `η`. -/
def DenseRel (η : ℝ) (R : W n → W n → Prop) : Prop :=
  (∀ a, (#{b | ¬R a b} : ℝ) ≤ η * 2 ^ n) ∧ ∀ b, (#{a | ¬R a b} : ℝ) ≤ η * 2 ^ n

end SpanningCube
end Mod_SpanningCubeHall

-- === SpanningCubeBridge.lean ===
section Mod_SpanningCubeBridge

/-! # The bipartite form of the spanning cube problem

Deleting the first bit identifies either parity class of the cube with all
shorter words. Two words of opposite parity are adjacent exactly when the
shorter words are equal or differ in one bit.
-/

open scoped Classical
open Finset

namespace SpanningCube

variable {n : ℕ}

section parity
open Erdos1035Spanning

private def par (x : Word n) : ZMod 2 := ∑ i, if x i then 1 else 0

private lemma odd_iff (x : Word n) : odd x ↔ par x = 1 := by
  rw [odd, ← ZMod.natCast_eq_one_iff_odd, par, sum_boole]

private lemma par_edge {x y : Word n} (h : Edge x y) : par x = par y + 1 := by
  obtain ⟨i, hi, h⟩ := h
  have : par x - par y = 1 := by
    rw [par, par, ← sum_sub_distrib, sum_eq_single i]
    · revert hi
      cases x i <;> cases y i <;> decide
    · intro j _ hj
      have : x j = y j := by by_contra hn; exact hj (h j hn)
      rw [this, sub_self]
    · simp
  rw [← this]; ring

private lemma two (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

/-- A pair of permutations in the bipartite form gives a spanning cube. -/
theorem spans_of_placements {η : ℝ}
    (h : ∀ R : W n → W n → Prop, DenseRel η R →
      ∃ f g : Equiv.Perm (W n), ∀ y o, R (f (ngb y o)) (g y))
    {V : Type*} [Fintype V] (hV : Fintype.card V = 2 ^ (n + 1)) (G : SimpleGraph V)
    (hG : Dense (n + 1) (η / 2) G) : Spans (n + 1) G := by
  let e : Bool × W n ≃ V := Fintype.equivOfCardEq (by simp [hV, pow_succ, mul_comm])
  let R (a b : W n) : Prop := G.Adj (e (false, a)) (e (true, b))
  have miss (v : V) (s : Bool) : (#{b : W n | ¬G.Adj v (e (s, b))} : ℝ) ≤ η * 2 ^ n := by
    have c : #{b : W n | ¬G.Adj v (e (s, b))} ≤ #{w | ¬G.Adj v w} := by
      refine card_le_card_of_injOn (fun b => e (s, b)) (fun b hb => ?_) fun a _ b _ hab => ?_
      · simpa using hb
      · simpa using hab
    have t : #{w | G.Adj v w} + #{w | ¬G.Adj v w} = 2 ^ (n + 1) := by
      rw [card_filter_add_card_filter_not, card_univ, hV]
    have c' : (#{b : W n | ¬G.Adj v (e (s, b))} : ℝ) ≤ #{w | ¬G.Adj v w} := by exact_mod_cast c
    have t' : (#{w | G.Adj v w} : ℝ) + #{w | ¬G.Adj v w} = 2 ^ (n + 1) := by exact_mod_cast t
    have := hG v
    have p : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [p] at t' this
    linarith
  obtain ⟨f, g, hfg⟩ := h R ⟨fun a => miss _ true, fun b => by
    have := miss (e (true, b)) false
    simpa only [R, G.adj_comm (e (true, b))] using this⟩
  let tl (x : Word (n + 1)) : W n := fun i => x i.succ
  let a (x : Word (n + 1)) : V := if odd x then e (false, f (tl x)) else e (true, g (tl x))
  have key {x y : Word (n + 1)} (t : tl x = tl y) (p : odd x ↔ odd y) : x = y := by
    by_cases h0 : x 0 = y 0
    · funext i
      refine Fin.cases h0 (fun j => congrFun t j) i
    · have ed : Edge x y := ⟨0, h0, fun j hj => by
        by_contra hn
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hn
        exact hj (congrFun t k)⟩
      have := par_edge ed
      rw [odd_iff, odd_iff] at p
      rcases two (par y) with hy | hy <;> rw [hy] at this p <;> simp [this] at p
  have inj : Function.Injective a := by
    intro x y hxy
    by_cases hx : odd x <;> by_cases hy : odd y <;> simp only [a, hx, hy, ite_true, ite_false,
      e.injective.eq_iff, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at hxy
    · exact key (f.injective hxy) (by simp [hx, hy])
    · exact key (g.injective hxy) (by simp [hx, hy])
  have bij := (Fintype.bijective_iff_injective_and_card a).mpr ⟨inj, by simp [Word, hV]⟩
  have one {x y : Word (n + 1)} (hx : odd x) (hy : ¬odd y) (ed : Edge x y) : G.Adj (a x) (a y) := by
    simp only [a, hx, hy, ite_true, ite_false]
    obtain ⟨i, hi, hu⟩ := ed
    obtain ⟨o, ho⟩ : ∃ o, tl x = ngb (tl y) o := by
      refine Fin.cases (fun hi hu => ⟨none, ?_⟩) (fun j hi hu => ⟨some j, ?_⟩) i hi hu
      · funext k
        by_contra hn
        exact absurd (hu k.succ hn) (Fin.succ_ne_zero k)
      · funext k
        by_cases hk : k = j
        · subst hk
          simp only [ngb, Function.update_self, tl]
          revert hi
          cases x k.succ <;> cases y k.succ <;> decide
        · rw [ngb, Function.update_of_ne hk]
          by_contra hn
          exact hk (Fin.succ_injective _ (hu k.succ hn))
    rw [ho]
    exact hfg _ o
  refine ⟨Equiv.ofBijective a bij, fun x y ed => ?_⟩
  change G.Adj (a x) (a y)
  have p := par_edge ed
  by_cases hx : odd x <;> by_cases hy : odd y
  · rw [odd_iff] at hx hy; rw [hx, hy] at p; exact absurd p (by decide)
  · exact one hx hy ed
  · obtain ⟨i, hi, hu⟩ := ed
    exact (one hy hx ⟨i, hi.symm, fun j hj => hu j (Ne.symm hj)⟩).symm
  · rw [odd_iff] at hx hy
    rw [(two _).resolve_right hx, (two _).resolve_right hy] at p
    exact absurd p (by decide)

end parity

end SpanningCube
end Mod_SpanningCubeBridge

-- === SpanningCubeClocks.lean ===
section Mod_SpanningCubeClocks

/-! # Random clocks on the cube

Every word receives an independent uniform clock. A word is scored at a center
by the square of its weight divided by the clock, where the weight is a power
of the number of equal coordinates. We show that some choice of clocks makes
all but an exponentially small fraction of the words have a bounded number of
effective centers, on every scale.

This is the clock construction of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 5.
-/

open scoped Classical
open Finset Real

namespace SpanningCube

variable {n : ℕ}

/-- The power of `k` with the number of equal coordinates as exponent. -/
def agree (k : ℕ) (x y : W n) : ℕ := ∏ i, if x i = y i then k else 1

lemma agree_sum (k : ℕ) (x : W n) : ∑ y, agree k x y = (k + 1) ^ n := by
  have h := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    fun i b => if x i = b then k else 1
  simp only [Fintype.piFinset_univ] at h
  unfold agree
  rw [← h]
  rw [prod_congr rfl fun i _ => show ∑ b : Bool, (if x i = b then k else 1) = k + 1 by
    cases x i <;> simp [add_comm]]
  simp

lemma agree_comm (k : ℕ) (x y : W n) : agree k x y = agree k y x :=
  prod_congr rfl fun i _ => by simp only [eq_comm]

lemma agree_sq (k : ℕ) (x y : W n) : agree (k ^ 2) x y = agree k x y ^ 2 := by
  rw [agree, agree, ← prod_pow]
  exact prod_congr rfl fun i _ => by split_ifs <;> simp

lemma agree_pos {k : ℕ} (hk : 0 < k) (x y : W n) : 0 < agree k x y :=
  prod_pos fun i _ => by split_ifs <;> omega

lemma agree_le {k : ℕ} (hk : 0 < k) (x y : W n) : agree k x y ≤ k ^ n := by
  refine (Finset.prod_le_prod' (g := fun _ => k) fun i _ => ?_).trans_eq (by simp)
  split_ifs <;> omega

lemma agree_ratio {k : ℕ} (hk : 0 < k) (x y c : W n) :
    agree k x c ≤ k ^ hammingDist x y * agree k y c := by
  have e : k ^ hammingDist x y = ∏ i, if x i ≠ y i then k else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]; rfl
  rw [e, agree, agree, ← prod_mul_distrib]
  refine Finset.prod_le_prod' fun i _ => ?_
  by_cases h : x i = y i
  · simp [h]
  · have : 1 ≤ if y i = c i then k else 1 := by split_ifs <;> omega
    simp only [ne_eq, h, not_false_eq_true, ite_true]
    split_ifs <;> nlinarith

section chernoff

/-- One clock with range `N` at a center of weight `A`. -/
private def val (A : ℕ) {N : ℕ} (u : Fin N) : ℝ := ((A : ℝ) / ((u : ℕ) + 1)) ^ 2

private lemma val_nonneg (A : ℕ) {N : ℕ} (u : Fin N) : 0 ≤ val A u := sq_nonneg _

private lemma E_fin {N : ℕ} (g : ℕ → ℝ) :
    E (unif (univ : Finset (Fin N))) (fun u => g u) = (∑ u ∈ range N, g u) / N := by
  rw [E_unif, card_univ, Fintype.card_fin, Fin.sum_univ_eq_sum_range]

private lemma mean_count {A N : ℕ} (hA : A ≤ N) :
    (A : ℝ) / N ≤ E (unif (univ : Finset (Fin N))) fun u => ind (1 ≤ val A u) := by
  refine le_of_le_of_eq ?_ (E_fin fun u => ind (1 ≤ ((A : ℝ) / (u + 1)) ^ 2)).symm
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    (A : ℝ) = ∑ u ∈ range A, (1 : ℝ) := by simp
    _ ≤ ∑ u ∈ range A, ind (1 ≤ ((A : ℝ) / (u + 1)) ^ 2) := by
      refine sum_le_sum fun u hu => (ind_pos ?_).ge
      have : (u : ℝ) + 1 ≤ A := by exact_mod_cast mem_range.mp hu
      exact one_le_pow₀ ((one_le_div (by positivity)).mpr this)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hA) fun _ _ _ => ind_nonneg _

private lemma clip_sum {A : ℕ} (hA : 0 < A) {N : ℕ} (hN : A ≤ N) :
    ∑ u ∈ range N, min 1 (((A : ℝ) / (u + 1)) ^ 2) ≤ 2 * A - (A : ℝ) ^ 2 / N := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  induction N, hN using Nat.le_induction with
  | base =>
    calc _ ≤ ∑ u ∈ range A, (1 : ℝ) := sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by simp; field_simp; ring
  | succ N hN ih =>
    have hN' : (0 : ℝ) < N := hA'.trans_le (by exact_mod_cast hN)
    rw [sum_range_succ]
    have : min 1 (((A : ℝ) / (N + 1)) ^ 2) ≤ (A : ℝ) ^ 2 / N - (A : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ) := by
      refine (min_le_right _ _).trans ?_
      push_cast
      rw [div_pow, div_sub_div _ _ hN'.ne' (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [sq_nonneg (A : ℝ), mul_pos hN' hN', mul_pos (pow_pos hA' 2) (by positivity : (0 : ℝ) < N + 1)]
    linarith

private lemma mean_clip {A N : ℕ} (hA : 0 < A) (hN : A ≤ N) :
    E (unif (univ : Finset (Fin N))) (fun u => min 1 (val A u)) ≤ 2 * ((A : ℝ) / N) := by
  refine (E_fin fun u => min 1 (((A : ℝ) / (u + 1)) ^ 2)).trans_le ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((clip_sum hA hN).trans (sub_le_self _ (by positivity)))
    (Nat.cast_nonneg _)

variable {C : Type*} [Fintype C] [DecidableEq C] {N : ℕ}

private lemma N_weight (hN : 0 < N) : Weight (unif (univ : Finset (Fin N))) :=
  unif_weight ⟨⟨0, hN⟩, mem_univ _⟩

private lemma low_count (hN : 0 < N) (A : C → ℕ) (hA : ∀ c, A c ≤ N) {t : ℝ}
    (ht : ∑ c, (A c : ℝ) / N = t) :
    Pr (law fun _ : C => unif (univ : Finset (Fin N)))
      (fun U => ∑ c, ind (1 ≤ val (A c) (U c)) ≤ t / 2) ≤ exp (-(t / 12)) := by
  have hw := fun _ : C => N_weight hN
  have pt (p : Prop) : exp (-(ind p / 2)) ≤ 1 - ind p / 3 := by
    have a := add_one_le_exp (1 / 2 : ℝ)
    by_cases hp : p
    · rw [ind_pos hp, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      norm_num at a ⊢; linarith
    · rw [ind_neg hp]; simp
  have mgf : E (law fun _ : C => unif (univ : Finset (Fin N)))
      (fun U => ∏ c, exp (-(ind (1 ≤ val (A c) (U c)) / 2))) ≤ exp (-(t / 3)) := by
    rw [E_coords hw univ fun c u => exp (-(ind (1 ≤ val (A c) u) / 2))]
    have e : exp (-(t / 3)) = ∏ c, exp (-((A c : ℝ) / N / 3)) := by
      rw [← exp_sum, sum_neg_distrib, ← sum_div, ht]
    rw [e]
    refine prod_mono (fun c _ => E_nonneg (hw c) fun _ => (exp_pos _).le) fun c _ => ?_
    calc
      _ ≤ E (unif (univ : Finset (Fin N))) (fun u => 1 + -(1 / 3) * ind (1 ≤ val (A c) u)) :=
        E_mono (hw c) fun u => (pt _).trans_eq (by ring)
      _ = 1 + -(1 / 3) * E (unif univ) (fun u : Fin N => ind (1 ≤ val (A c) u)) := by
        rw [E_add, E_mul, E_const (hw c)]
      _ ≤ 1 + -(1 / 3) * ((A c : ℝ) / N) := by linarith [mean_count (hA c)]
      _ ≤ _ := by linarith [add_one_le_exp (-((A c : ℝ) / N / 3))]
  have sub : Pr (law fun _ : C => unif (univ : Finset (Fin N)))
      (fun U => ∑ c, ind (1 ≤ val (A c) (U c)) ≤ t / 2) ≤
      Pr (law fun _ : C => unif (univ : Finset (Fin N)))
        (fun U => exp (-(t / 4)) ≤ ∏ c, exp (-(ind (1 ≤ val (A c) (U c)) / 2))) := by
    refine Pr_mono (law_weight hw) fun U _ hU => ?_
    rw [← exp_sum, sum_neg_distrib, ← sum_div]
    exact exp_le_exp.mpr (by linarith)
  refine sub.trans (markov' (law_weight hw) (fun U => prod_nonneg fun c _ => (exp_pos _).le)
    (exp_pos _) (mgf.trans_eq ?_))
  rw [← exp_add]; congr 1; ring

private lemma high_clip (hN : 0 < N) (A : C → ℕ) (hA0 : ∀ c, 0 < A c) (hA : ∀ c, A c ≤ N) {t : ℝ}
    (ht : ∑ c, (A c : ℝ) / N = t) :
    Pr (law fun _ : C => unif (univ : Finset (Fin N)))
      (fun U => 16 * t ≤ ∑ c, min 1 (val (A c) (U c))) ≤ exp (-(6 * t)) := by
  have hw := fun _ : C => N_weight hN
  have pt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp (x / 2) ≤ 1 + x := by
    have a := one_sub_le_exp_neg (x / 2)
    rw [exp_neg] at a
    have b : 0 < 1 - x / 2 := by linarith
    calc _ ≤ (1 - x / 2)⁻¹ := (le_inv_comm₀ b (exp_pos _)).mp a
      _ ≤ _ := by rw [inv_le_iff_one_le_mul₀ b]; nlinarith
  have mgf : E (law fun _ : C => unif (univ : Finset (Fin N)))
      (fun U => ∏ c, exp (min 1 (val (A c) (U c)) / 2)) ≤ exp (2 * t) := by
    rw [E_coords hw univ fun c u => exp (min 1 (val (A c) u) / 2)]
    have e : exp (2 * t) = ∏ c, exp (2 * ((A c : ℝ) / N)) := by
      rw [← exp_sum, ← mul_sum, ht]
    rw [e]
    refine prod_mono (fun c _ => E_nonneg (hw c) fun _ => (exp_pos _).le) fun c _ => ?_
    calc
      _ ≤ E (unif (univ : Finset (Fin N))) (fun u => 1 + min 1 (val (A c) u)) :=
        E_mono (hw c) fun u => pt (le_min zero_le_one (val_nonneg _ _)) (min_le_left _ _)
      _ = 1 + E (unif univ) (fun u : Fin N => min 1 (val (A c) u)) := by
        rw [E_add, E_const (hw c)]
      _ ≤ 1 + 2 * ((A c : ℝ) / N) := by linarith [mean_clip (hA0 c) (hA c)]
      _ ≤ _ := by linarith [add_one_le_exp (2 * ((A c : ℝ) / N))]
  have sub : Pr (law fun _ : C => unif (univ : Finset (Fin N)))
      (fun U => 16 * t ≤ ∑ c, min 1 (val (A c) (U c))) ≤
      Pr (law fun _ : C => unif (univ : Finset (Fin N)))
        (fun U => exp (8 * t) ≤ ∏ c, exp (min 1 (val (A c) (U c)) / 2)) := by
    refine Pr_mono (law_weight hw) fun U _ hU => ?_
    rw [← exp_sum, ← sum_div]
    exact exp_le_exp.mpr (by linarith)
  refine sub.trans (markov' (law_weight hw) (fun U => prod_nonneg fun c _ => (exp_pos _).le)
    (exp_pos _) (mgf.trans_eq ?_))
  rw [← exp_add]; congr 1; ring

omit [DecidableEq C] in
/-- Few clipped terms and many large ones force the second moment. -/
private lemma effective {X : C → ℝ} (hX : ∀ c, 0 ≤ X c) {t : ℝ} (ht : 0 ≤ t)
    (h1 : t / 2 ≤ ∑ c, ind (1 ≤ X c)) (h2 : ∑ c, min 1 (X c) ≤ 16 * t) :
    t / 2 ≤ ∑ c, X c ^ 2 ∧ (∑ c, X c) ^ 2 ≤ 1056 * t * ∑ c, X c ^ 2 := by
  have low : t / 2 ≤ ∑ c, X c ^ 2 := by
    refine h1.trans (sum_le_sum fun c _ => ?_)
    by_cases h : 1 ≤ X c
    · rw [ind_pos h]; exact one_le_pow₀ h
    · rw [ind_neg h]; exact sq_nonneg _
  refine ⟨low, ?_⟩
  have split : ∑ c, X c ≤ ∑ c, ind (1 ≤ X c) * X c + ∑ c, min 1 (X c) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    by_cases h : 1 ≤ X c
    · rw [ind_pos h, one_mul]; linarith [le_min zero_le_one (hX c)]
    · rw [ind_neg h, min_eq_right (by linarith)]; linarith
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun c => ind (1 ≤ X c)) X
  have cnt : ∑ c, ind (1 ≤ X c) ^ 2 ≤ 16 * t := by
    refine (sum_le_sum fun c _ => ?_).trans h2
    by_cases h : 1 ≤ X c
    · rw [ind_pos h, min_eq_left h]; norm_num
    · rw [ind_neg h]; simpa using hX c
  set a := ∑ c, ind (1 ≤ X c) * X c
  set b := ∑ c, min 1 (X c)
  set Z := ∑ c, X c ^ 2
  have Z0 : 0 ≤ Z := by positivity
  have a0 : 0 ≤ a := sum_nonneg fun c _ => mul_nonneg (ind_nonneg _) (hX c)
  have b0 : 0 ≤ b := sum_nonneg fun c _ => le_min zero_le_one (hX c)
  have a2 : a ^ 2 ≤ 16 * t * Z := cs.trans (mul_le_mul_of_nonneg_right cnt Z0)
  have b2 : b ^ 2 ≤ 512 * t * Z := by nlinarith
  calc
    _ ≤ (a + b) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun c _ => hX c) split 2
    _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    _ ≤ _ := by nlinarith

end chernoff

/-- The squared score of a center. -/
def score (U : W n → ℕ) (y c : W n) : ℝ := ((agree 16 y c : ℝ) / U c) ^ 2

def Settled (U : W n → ℕ) (t : ℝ) (y : W n) : Prop :=
  1 ≤ 2 * t ^ 3 * ∑ c, score U y c ^ 2 ∧
    (∑ c, score U y c) ^ 2 ≤ 1056 * t * ∑ c, score U y c ^ 2

private lemma unsettled_prob {t : ℕ} (ht : 0 < t) (h : t * 16 ^ n ≤ 17 ^ n) (y : W n) :
    Pr (law fun _ : W n => unif (univ : Finset (Fin (17 ^ n))))
      (fun U => ¬Settled (fun c => (U c : ℕ) + 1) t y) ≤ 2 * exp (-((t : ℝ) / 12)) := by
  have hN : 0 < 17 ^ n := by positivity
  have hw := fun _ : W n => N_weight hN
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hA (c : W n) : t * agree 16 y c ≤ 17 ^ n :=
    (Nat.mul_le_mul_left t (agree_le (by norm_num) y c)).trans h
  have total : ∑ c, ((t * agree 16 y c : ℕ) : ℝ) / (17 ^ n : ℕ) = t := by
    have := agree_sum 16 y
    have : ∑ c, (agree 16 y c : ℝ) = 17 ^ n := by exact_mod_cast this
    rw [← sum_div]
    push_cast
    rw [← mul_sum, this]
    field_simp
  have key (U : W n → Fin (17 ^ n)) (hU : ¬Settled (fun c => (U c : ℕ) + 1) t y) :
      ∑ c, ind (1 ≤ val (t * agree 16 y c) (U c)) ≤ (t : ℝ) / 2 ∨
        16 * (t : ℝ) ≤ ∑ c, min 1 (val (t * agree 16 y c) (U c)) := by
    by_contra hn
    push Not at hn
    refine hU ?_
    have e (c : W n) : val (t * agree 16 y c) (U c) =
        (t : ℝ) ^ 2 * score (fun c => (U c : ℕ) + 1) y c := by
      simp only [val, score]; push_cast; ring
    obtain ⟨a, b⟩ := effective (fun c => val_nonneg (t * agree 16 y c) (U c)) ht'.le
      hn.1.le hn.2.le
    simp only [e, mul_pow, ← mul_sum] at a b
    refine ⟨?_, ?_⟩
    · have : (t : ℝ) * 1 ≤ t * (2 * t ^ 3 * ∑ c, score (fun c => (U c : ℕ) + 1) y c ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left this ht'
    · refine le_of_mul_le_mul_left (a := ((t : ℝ) ^ 2) ^ 2) ?_ (by positivity)
      linarith
  refine (Pr_mono (law_weight hw) fun U _ => key U).trans ((Pr_or (law_weight hw) _ _).trans ?_)
  have a := low_count hN (fun c => t * agree 16 y c) hA total
  have b := high_clip hN (fun c => t * agree 16 y c)
    (fun c => Nat.mul_pos ht (agree_pos (by norm_num) _ _)) hA total
  have : exp (-(6 * (t : ℝ))) ≤ exp (-((t : ℝ) / 12)) := exp_le_exp.mpr (by linarith)
  linarith

/-- The quickly decreasing scale used for all union bounds over levels. -/
def tau (D i : ℕ) : ℝ := exp (-(100 * (D : ℝ) ^ i))

lemma succ_le_pow {D : ℕ} (hD : 2 ≤ D) (i : ℕ) : (i : ℝ) + 1 ≤ (D : ℝ) ^ i := by
  exact_mod_cast (Nat.lt_two_pow_self (n := i)).trans_le (Nat.pow_le_pow_left hD i)

lemma tau_sum {D : ℕ} (hD : 2 ≤ D) (k : ℕ) : ∑ i ∈ range k, tau D i ≤ 1 / 100 := by
  have r0 := exp_pos (-100 : ℝ)
  have r1 : exp (-100 : ℝ) ≤ 1 / 101 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (100 : ℝ)])
  have h (i : ℕ) : tau D i ≤ exp (-100) * exp (-100) ^ i := by
    rw [tau, ← exp_nat_mul, ← exp_add]
    exact exp_le_exp.mpr (by linarith [succ_le_pow hD i])
  calc
    _ ≤ ∑ i ∈ range k, exp (-100) * exp (-100) ^ i := sum_le_sum fun i _ => h i
    _ = exp (-100) * ∑ i ∈ range k, exp (-100 : ℝ) ^ i := (mul_sum _ _ _).symm
    _ ≤ exp (-100) * (101 / 100) := by
      refine mul_le_mul_of_nonneg_left ?_ r0.le
      have a := geom_sum_mul_neg (exp (-100 : ℝ)) k
      have b := pow_nonneg r0.le k
      have c : 0 ≤ ∑ i ∈ range k, exp (-100 : ℝ) ^ i := sum_nonneg fun i _ => pow_nonneg r0.le i
      nlinarith
    _ ≤ _ := by linarith

/-- The fraction of words left above level `i`. -/
def xi (D i : ℕ) : ℝ := exp (-((D : ℝ) ^ 2 * (D : ℝ) ^ i))

/-- One choice of clocks works at every scale, and no clock is short. -/
theorem exists_clocks {D L : ℕ} (hD : 10 ^ 24 ≤ D) (hL : D ^ L ≤ n)
    (h17 : D ^ 3 * n * 16 ^ n ≤ 17 ^ n) (h16 : 10 * 16 ^ n < 17 ^ n) :
    ∃ U : W n → ℕ, (∀ c, 8 ^ n < U c) ∧
      ∀ i ≤ L, (#{y | ¬Settled U ((D : ℝ) ^ 3 * D ^ i) y} : ℝ) ≤ xi D i * 2 ^ n := by
  have hD' : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have hN : 0 < 17 ^ n := by positivity
  have hw := fun _ : W n => N_weight hN
  set w := law fun _ : W n => unif (univ : Finset (Fin (17 ^ n)))
  have wW : Weight w := law_weight hw
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  let bad (i : ℕ) (U : W n → Fin (17 ^ n)) : Prop :=
    xi D i * 2 ^ n ≤ ∑ y, ind (¬Settled (fun c => (U c : ℕ) + 1) ((D : ℝ) ^ 3 * D ^ i) y)
  let short (c : W n) (U : W n → Fin (17 ^ n)) : Prop := (U c : ℕ) < 8 ^ n
  have b1 (i : ℕ) (hi : i ∈ range (L + 1)) : Pr w (bad i) ≤ tau D i := by
    have hi : i ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hi)
    refine markov' wW (fun U => sum_nonneg fun y _ => ind_nonneg _)
      (mul_pos (exp_pos _) m0) ?_
    rw [E_sum]
    have one (y : W n) : E w (fun U => ind (¬Settled (fun c => (U c : ℕ) + 1)
        ((D : ℝ) ^ 3 * D ^ i) y)) ≤ xi D i * tau D i := by
      have := unsettled_prob (n := n) (t := D ^ 3 * D ^ i) (by positivity) (by
        refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)) h17
        exact (Nat.pow_le_pow_right (by omega) hi).trans hL) y
      push_cast at this
      refine this.trans ?_
      have two : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      calc
        _ ≤ exp 1 * exp (-((D : ℝ) ^ 3 * D ^ i / 12)) := by gcongr
        _ ≤ _ := by
          rw [xi, tau, ← exp_add, ← exp_add]
          refine exp_le_exp.mpr ?_
          have T1 : (1 : ℝ) ≤ (D : ℝ) ^ i := one_le_pow₀ (by linarith)
          have : (12 : ℝ) * D ^ 2 + 1212 ≤ D ^ 3 := by nlinarith [sq_nonneg (D : ℝ)]
          nlinarith
    calc
      _ ≤ ∑ _y : W n, xi D i * tau D i := sum_le_sum fun y _ => one y
      _ = _ := by simp; ring
  have b2 (c : W n) : Pr w (short c) ≤ 8 ^ n / 17 ^ n := by
    rw [Pr, E_coord hw c fun u => ind ((u : ℕ) < 8 ^ n)]
    change Pr (unif univ) (fun u : Fin (17 ^ n) => (u : ℕ) < 8 ^ n) ≤ _
    rw [Pr_unif, Fin.card_filter_val_lt, card_univ, Fintype.card_fin]
    push_cast
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  obtain ⟨U, _, hU⟩ := exists_good wW
    (A := fun U => (∃ i ∈ range (L + 1), bad i U) ∨ ∃ c, short c U) (by
      refine (Pr_or wW _ _).trans_lt ?_
      have h1 := (Pr_exists wW _ bad).trans ((sum_le_sum b1).trans (tau_sum (by omega) _))
      have h2 := Pr_exists_le wW short b2
      have h3 : (Fintype.card (W n) : ℝ) * (8 ^ n / 17 ^ n) < 1 / 10 := by
        rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : (10 : ℝ) * 16 ^ n < 17 ^ n := by exact_mod_cast h16
        have e : (16 : ℝ) ^ n = 2 ^ n * 8 ^ n := by rw [← mul_pow]; norm_num
        simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin,
          Nat.cast_pow, Nat.cast_ofNat]
        linarith
      linarith)
  push Not at hU
  refine ⟨fun c => (U c : ℕ) + 1, fun c => Nat.lt_succ_of_le (not_lt.mp (hU.2 c)), fun i hi => ?_⟩
  have := hU.1 i (mem_range.mpr (by omega))
  rw [← sum_ind]
  exact (not_le.mp this).le

end SpanningCube
end Mod_SpanningCubeClocks

-- === SpanningCubeDesign.lean ===
section Mod_SpanningCubeDesign

/-! # Shared sample indices

The scores of the centers are rounded to initial intervals of indices. Nearby
words then share most of their indices, a word on a settled scale has enough
of them, and each index is used by an exponentially small fraction of words.

This follows Section 5 of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026).
-/

open scoped Classical
open Finset Real

namespace SpanningCube

variable {n : ℕ}

/-- Indices used near a word at the given or an adjacent level. -/
def win {I : Type*} [Fintype I] (F : ℕ → W n → Finset I) (i : ℕ) (y : W n) : Finset I :=
  {a | ∃ j x, hammingDist y x ≤ 2 ∧ j ≤ i + 1 ∧ i ≤ j + 1 ∧ a ∈ F j x}

section count
variable {κ : ℕ}

private lemma cnt_eq {x : ℝ} (hx : x ≤ κ) :
    #{k : Fin κ | ((k : ℕ) : ℝ) + 1 ≤ x} = ⌊x⌋₊ := by
  have e : ({k : Fin κ | ((k : ℕ) : ℝ) + 1 ≤ x} : Finset (Fin κ)) =
      ({k : Fin κ | (k : ℕ) < ⌊x⌋₊} : Finset (Fin κ)) := by
    ext k
    simp only [mem_filter, mem_univ, true_and]
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff' (Nat.succ_ne_zero _)]
    push_cast; rfl
  rw [e, Fin.card_filter_val_lt]
  exact min_eq_right (Nat.floor_le_of_le hx)

private lemma cnt_le {x : ℝ} (hx : 0 ≤ x) : (#{k : Fin κ | ((k : ℕ) : ℝ) + 1 ≤ x} : ℝ) ≤ x := by
  have e : ({k : Fin κ | ((k : ℕ) : ℝ) + 1 ≤ x} : Finset (Fin κ)) ⊆
      ({k : Fin κ | (k : ℕ) < ⌊x⌋₊} : Finset (Fin κ)) := by
    intro k
    simp only [mem_filter, mem_univ, true_and]
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff' (Nat.succ_ne_zero _)]
    push_cast; exact id
  have := card_le_card e
  rw [Fin.card_filter_val_lt] at this
  exact (by exact_mod_cast this.trans (min_le_right _ _) : _ ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)

private lemma cnt_ge {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ κ) :
    x - √x ≤ #{k : Fin κ | ((k : ℕ) : ℝ) + 1 ≤ x} := by
  rw [cnt_eq hx]
  have f := (Nat.lt_floor_add_one x).le
  rcases le_total 1 x with h | h
  · have := one_le_sqrt.mpr h
    linarith
  · have : x ≤ √x := le_sqrt_of_sq_le (by nlinarith)
    have : (0 : ℝ) ≤ ⌊x⌋₊ := Nat.cast_nonneg _
    linarith

private lemma cnt_prod {C : Type*} [Fintype C] (x : C → ℝ) :
    (#{a : C × Fin κ | ((a.2 : ℕ) : ℝ) + 1 ≤ x a.1} : ℝ) =
      ∑ c, (#{k : Fin κ | ((k : ℕ) : ℝ) + 1 ≤ x c} : ℝ) := by
  rw [← sum_ind, Fintype.sum_prod_type]
  exact sum_congr rfl fun c _ => sum_ind _ _

end count

section scores
variable (U : W n → ℕ)

private def mass (y : W n) : ℝ := ∑ c, score U y c ^ 2
private def share (y c : W n) : ℝ := score U y c ^ 2 / mass U y
private def spread (y : W n) : ℝ := (∑ c, score U y c) ^ 2 / mass U y

variable {U} (hU : ∀ c, 0 < U c)
include hU

private lemma score_pos (y c : W n) : 0 < score U y c := by
  have a : (0 : ℝ) < agree 16 y c := by exact_mod_cast agree_pos (by norm_num) y c
  have b : (0 : ℝ) < U c := by exact_mod_cast hU c
  unfold score; positivity

private lemma mass_pos (y : W n) : 0 < mass U y :=
  sum_pos (fun c _ => pow_pos (score_pos hU y c) 2) univ_nonempty

private lemma share_nonneg (y c : W n) : 0 ≤ share U y c :=
  div_nonneg (sq_nonneg _) (mass_pos hU y).le

private lemma share_sum (y : W n) : ∑ c, share U y c = 1 := by
  simp only [share]
  rw [← sum_div]; exact div_self (mass_pos hU y).ne'

private lemma share_le (y c : W n) : share U y c ≤ 1 := by
  rw [← share_sum hU y]
  exact single_le_sum (fun c _ => share_nonneg hU y c) (mem_univ c)

private lemma score_ratio (x y c : W n) :
    score U x c ≤ (256 : ℝ) ^ hammingDist x y * score U y c := by
  have a : (agree 16 x c : ℝ) ≤ (16 : ℝ) ^ hammingDist x y * agree 16 y c := by
    exact_mod_cast agree_ratio (by norm_num) x y c
  have b : (0 : ℝ) < U c := by exact_mod_cast hU c
  have e : (256 : ℝ) ^ hammingDist x y = ((16 : ℝ) ^ hammingDist x y) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [score, score, e, ← mul_pow, ← mul_div_assoc]
  gcongr

private lemma mass_ratio (x y : W n) :
    mass U x ≤ ((256 : ℝ) ^ hammingDist x y) ^ 2 * mass U y := by
  rw [mass, mass, mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (score_pos hU x c).le (score_ratio hU x y c) 2

private lemma share_ratio (x y c : W n) :
    share U x c ≤ ((256 : ℝ) ^ hammingDist x y) ^ 4 * share U y c := by
  have a := pow_le_pow_left₀ (score_pos hU x c).le (score_ratio hU x y c) 2
  have b := mass_ratio hU y x
  rw [hammingDist_comm y x] at b
  have mx := mass_pos hU x
  have my := mass_pos hU y
  set r := (256 : ℝ) ^ hammingDist x y
  have r0 : 0 < r := by positivity
  rw [share, share, ← mul_div_assoc, div_le_div_iff₀ mx my]
  calc
    _ ≤ (r * score U y c) ^ 2 * (r ^ 2 * mass U x) := by gcongr
    _ = _ := by ring

private lemma spread_ratio (x y : W n) :
    spread U x ≤ ((256 : ℝ) ^ hammingDist x y) ^ 4 * spread U y := by
  have a : ∑ c, score U x c ≤ (256 : ℝ) ^ hammingDist x y * ∑ c, score U y c := by
    rw [mul_sum]; exact sum_le_sum fun c _ => score_ratio hU x y c
  have a := pow_le_pow_left₀ (sum_nonneg fun c _ => (score_pos hU x c).le) a 2
  have b := mass_ratio hU y x
  rw [hammingDist_comm y x] at b
  have mx := mass_pos hU x
  have my := mass_pos hU y
  set r := (256 : ℝ) ^ hammingDist x y
  have r0 : 0 < r := by positivity
  rw [spread, spread, ← mul_div_assoc, div_le_div_iff₀ mx my]
  calc
    _ ≤ (r * ∑ c, score U y c) ^ 2 * (r ^ 2 * mass U x) := by gcongr
    _ = _ := by ring

private lemma sqrt_sum (y : W n) {a : ℝ} (ha : 0 ≤ a) :
    ∑ c, √(a * share U y c) = √(a * spread U y) := by
  have h (c : W n) : √(a * share U y c) = √(a / mass U y) * score U y c := by
    rw [share, ← mul_div_assoc, mul_div_right_comm,
      sqrt_mul (div_nonneg ha (mass_pos hU y).le), sqrt_sq (score_pos hU y c).le]
  simp only [h]
  rw [← mul_sum, spread, ← mul_div_assoc, mul_div_right_comm,
    sqrt_mul (div_nonneg ha (mass_pos hU y).le),
    sqrt_sq (sum_nonneg fun c _ => (score_pos hU y c).le)]

end scores

private lemma small_ball (c : W n) :
    (#{y : W n | (7 : ℝ) ^ n ≤ agree 16 y c} : ℝ) ≤ (25 / 26) ^ n * 2 ^ n := by
  have total : ∑ y : W n, (agree 4 y c : ℝ) = 5 ^ n := by
    have := agree_sum 4 c
    simp only [agree_comm 4 c] at this
    exact_mod_cast this
  have each : ∀ y ∈ ({y : W n | (7 : ℝ) ^ n ≤ agree 16 y c} : Finset (W n)),
      ((13 / 5 : ℝ)) ^ n ≤ agree 4 y c := by
    intro y hy
    have hy := (mem_filter.mp hy).2
    have e : (agree 16 y c : ℝ) = (agree 4 y c : ℝ) ^ 2 := by exact_mod_cast agree_sq 4 y c
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    rw [← e, ← pow_mul, mul_comm, pow_mul]
    refine le_trans ?_ hy
    gcongr
    norm_num
  have := card_nsmul_le_sum _ _ _ each
  rw [nsmul_eq_mul] at this
  have := this.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun y _ _ => Nat.cast_nonneg _).trans_eq total)
  have p : (0 : ℝ) < (13 / 5) ^ n := by positivity
  rw [← mul_pow]
  refine le_of_mul_le_mul_right (this.trans_eq ?_) p
  rw [← mul_pow]; norm_num

/-- The exceptional fraction at the top level is less than one word. -/
lemma xi_top {D L : ℕ} (hD : 10 ^ 24 ≤ D) (hL' : n < D ^ (L + 1)) (n0 : 0 < n) :
    xi D L * 2 ^ n < 1 := by
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have c : xi D L ≤ exp (-(n : ℝ)) := by
    refine exp_le_exp.mpr (neg_le_neg ?_)
    have : (n : ℝ) ≤ D * D ^ L := by
      have : (n : ℝ) < D ^ (L + 1) := by exact_mod_cast hL'
      rw [pow_succ] at this; linarith
    have : (D : ℝ) * D ^ L ≤ D ^ 2 * D ^ L := by gcongr; nlinarith
    linarith
  have e : (2 : ℝ) ^ n < exp n := by
    have : exp (n : ℝ) = exp 1 ^ n := by rw [← exp_nat_mul, mul_one]
    rw [this]
    exact pow_lt_pow_left₀ (by linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
      (by norm_num) n0.ne'
  have : xi D L * 2 ^ n < exp (-(n : ℝ)) * exp n :=
    mul_lt_mul' c e (by positivity) (exp_pos _)
  rw [← exp_add] at this
  simpa using this

/-- The index sets used for all levels. `le n` starts a word at a settled level. -/
theorem exists_design {D L : ℕ} (hD : 10 ^ 24 ≤ D) (hL : D ^ L ≤ n) (hL' : n < D ^ (L + 1))
    (h17 : D ^ 3 * n * 16 ^ n ≤ 17 ^ n) (h16 : 10 * 16 ^ n < 17 ^ n)
    (h78 : 32 * D ^ 13 * n ^ 4 * 256 ^ 4 * (7 ^ n) ^ 4 < (8 ^ n) ^ 4) :
    ∃ (κ : ℕ) (F : ℕ → W n → Finset (Fin (L + 1) × W n × Fin κ)) (l : W n → ℕ),
      (∀ y, l y ≤ L) ∧
      (∀ y z, hammingDist y z ≤ 2 → l y ≤ l z + 1) ∧
      (∀ i, (#{y | i < l y} : ℝ) ≤ xi D i * 2 ^ n) ∧
      (∀ i y, ∀ a ∈ F i y, (a.1 : ℕ) = i) ∧
      (∀ i ≤ L, ∀ y, l y ≤ i → 4 * (D : ℝ) ^ 4 * D ^ i ≤ #(F i y)) ∧
      (∀ i s y, (#{a | ∃ z, hammingDist y z ≤ 2 * s ∧ a ∈ win F i z} : ℝ) ≤
        (D : ℝ) ^ 7 * D ^ i * D ^ s) ∧
      ∀ i a, (#{y | a ∈ win F i y} : ℝ) ≤ (25 / 26) ^ n * 2 ^ n := by
  obtain ⟨U, hU8, hset⟩ := exists_clocks hD hL h17 h16
  have hU (c) : 0 < U c := (Nat.zero_le _).trans_lt (hU8 c)
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have D0 : (0 : ℝ) < D := by linarith
  have n0 : 0 < n := (Nat.pow_pos (by omega)).trans_le hL
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have tn {i : ℕ} (hi : i ≤ L) : (D : ℝ) ^ i ≤ n := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega) hi).trans hL
  have settled_spread {i : ℕ} {y : W n} (h : Settled U ((D : ℝ) ^ 3 * D ^ i) y) :
      spread U y ≤ (D : ℝ) ^ 4 * D ^ i := by
    rw [spread, div_le_iff₀ (mass_pos hU y)]
    refine h.2.trans (mul_le_mul_of_nonneg_right ?_ (mass_pos hU y).le)
    have : (0 : ℝ) < D ^ 3 * D ^ i := by positivity
    nlinarith
  have top (y : W n) : Settled U ((D : ℝ) ^ 3 * D ^ L) y := by
    by_contra hn
    have a := hset L le_rfl
    have b : 1 ≤ #{y | ¬Settled U ((D : ℝ) ^ 3 * D ^ L) y} :=
      card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    have b : (1 : ℝ) ≤ #{y | ¬Settled U ((D : ℝ) ^ 3 * D ^ L) y} := by exact_mod_cast b
    linarith [xi_top hD hL' n0]
  have ex (y : W n) : ∃ i, spread U y ≤ (D : ℝ) ^ 4 * D ^ i := ⟨L, settled_spread (top y)⟩
  let l (y : W n) : ℕ := Nat.find (ex y)
  let x (i : ℕ) (y c : W n) : ℝ := 16 * (D : ℝ) ^ 4 * D ^ i * share U y c
  have x0 (i y c) : 0 ≤ x i y c := mul_nonneg (by positivity) (share_nonneg hU y c)
  let κ := 16 * D ^ 4 * n
  let F (i : ℕ) (y : W n) : Finset (Fin (L + 1) × W n × Fin κ) :=
    {a | (a.1 : ℕ) = i ∧ ((a.2.2 : ℕ) : ℝ) + 1 ≤ x i y a.2.1}
  have r256 {s : ℕ} {a b : W n} (h : hammingDist a b ≤ 2 * s) :
      ((256 : ℝ) ^ hammingDist a b) ^ 4 ≤ (D : ℝ) ^ s := by
    calc
      _ ≤ ((256 : ℝ) ^ (2 * s)) ^ 4 := by gcongr; norm_num
      _ = ((256 : ℝ) ^ 8) ^ s := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ _ := by gcongr; norm_num at D1 ⊢; linarith
  refine ⟨κ, F, l, fun y => Nat.find_min' (ex _) (settled_spread (top y)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y z h
    refine Nat.find_min' (ex y) ?_
    have a := spread_ratio hU y z
    have b := r256 (s := 1) (by omega : hammingDist y z ≤ 2 * 1)
    have c := Nat.find_spec (ex z)
    have d : 0 ≤ spread U z := div_nonneg (sq_nonneg _) (mass_pos hU z).le
    calc
      _ ≤ _ := a
      _ ≤ (D : ℝ) ^ 1 * ((D : ℝ) ^ 4 * D ^ l z) := by gcongr
      _ = _ := by ring
  · intro i
    by_cases hi : i ≤ L
    · refine le_trans ?_ (hset i hi)
      refine Nat.cast_le.mpr (card_le_card fun y hy => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hy ⊢
        intro h
        exact absurd (Nat.find_min' (ex y) (settled_spread h)) (not_le.mpr hy)
    · have : ({y | i < l y} : Finset (W n)) = ∅ := by
        ext y
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have : l y ≤ L := Nat.find_min' (ex _) (settled_spread (top y))
        omega
      rw [this]; simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (exp_pos _).le (by positivity)
  · exact fun i y a ha => (mem_filter.mp ha).2.1
  · intro i hi y hy
    have sp : spread U y ≤ (D : ℝ) ^ 4 * D ^ i :=
      (Nat.find_spec (ex y)).trans (by gcongr; linarith)
    have e : #{a : W n × Fin κ | ((a.2 : ℕ) : ℝ) + 1 ≤ x i y a.1} ≤ #(F i y) := by
      refine card_le_card_of_injOn (fun a => (⟨i, by omega⟩, a)) (fun a ha => ?_) ?_
      · simpa [F] using ha
      · intro a _ b _ h; simpa using h
    refine le_trans ?_ (Nat.cast_le.mpr e : ((_ : ℕ) : ℝ) ≤ (#(F i y) : ℝ))
    rw [cnt_prod]
    have xk (c : W n) : x i y c ≤ κ := by
      have a := share_le hU y c
      have b := tn hi
      have s0 := share_nonneg hU y c
      calc x i y c ≤ 16 * (D : ℝ) ^ 4 * n * 1 := by simp only [x]; gcongr
        _ = _ := by simp [κ]
    calc
      _ ≤ 16 * (D : ℝ) ^ 4 * D ^ i - 4 * ((D : ℝ) ^ 4 * D ^ i) := by
        have : (0 : ℝ) < D ^ 4 * D ^ i := by positivity
        linarith
      _ ≤ 16 * (D : ℝ) ^ 4 * D ^ i - √(16 * (D : ℝ) ^ 4 * D ^ i * spread U y) := by
        gcongr
        refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        calc _ ≤ 16 * (D : ℝ) ^ 4 * D ^ i * ((D : ℝ) ^ 4 * D ^ i) := by gcongr
          _ = _ := by ring
      _ = ∑ c, (x i y c - √(x i y c)) := by
        rw [sum_sub_distrib, sqrt_sum hU y (by positivity)]
        congr 1
        simp only [x]
        rw [← mul_sum, share_sum hU, mul_one]
      _ ≤ _ := sum_le_sum fun c _ => cnt_ge (x0 i y c) (xk c)
  · intro i s y
    let X (c : W n) : ℝ := 16 * (D : ℝ) ^ 4 * D ^ (i + 1) * (D ^ (s + 1) * share U y c)
    let J : Finset (Fin (L + 1)) := {j | (j : ℕ) ≤ i + 1 ∧ i ≤ j + 1}
    have sub : ({a | ∃ z, hammingDist y z ≤ 2 * s ∧ a ∈ win F i z} :
        Finset (Fin (L + 1) × W n × Fin κ)) ⊆
        J ×ˢ ({a : W n × Fin κ | ((a.2 : ℕ) : ℝ) + 1 ≤ X a.1} : Finset _) := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and, win] at ha
      obtain ⟨z, hz, j, u, hu, h1, h2, haF⟩ := ha
      obtain ⟨rfl, h3⟩ := (mem_filter.mp haF).2
      rw [mem_product]
      refine ⟨mem_filter.mpr ⟨mem_univ _, h1, h2⟩, mem_filter.mpr ⟨mem_univ _, h3.trans ?_⟩⟩
      have dis : hammingDist u y ≤ 2 * (s + 1) := by
        have := hammingDist_triangle u z y
        rw [hammingDist_comm u z, hammingDist_comm z y] at this
        omega
      have r := (share_ratio hU u y a.2.1).trans
        (mul_le_mul_of_nonneg_right (r256 dis) (share_nonneg hU y _))
      simp only [x, X]
      have : (1 : ℝ) ≤ D := by linarith
      have := share_nonneg hU u a.2.1
      gcongr
    have hJ : #J ≤ 3 := by
      have : #J ≤ #(Icc (i - 1) (i + 1)) := card_le_card_of_injOn (fun j => (j : ℕ))
        (fun j hj => by
          have := (mem_filter.mp hj).2
          simp only [coe_Icc, Set.mem_Icc]; omega) fun a _ b _ h => Fin.ext h
      refine this.trans ?_
      rw [Nat.card_Icc]; omega
    have hc := card_le_card sub
    rw [card_product] at hc
    have X0 (c) : 0 ≤ X c := by
      have := share_nonneg hU y c
      simp only [X]; positivity
    calc
      _ ≤ (#J : ℝ) * #{a : W n × Fin κ | ((a.2 : ℕ) : ℝ) + 1 ≤ X a.1} := by exact_mod_cast hc
      _ ≤ 3 * ∑ c, X c := by
        rw [cnt_prod]
        refine mul_le_mul (by exact_mod_cast hJ) (sum_le_sum fun c _ => cnt_le (X0 c))
          (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num)
      _ = 48 * ((D : ℝ) ^ 6 * D ^ i * D ^ s) := by
        simp only [X]
        rw [← mul_sum, ← mul_sum, share_sum hU]; ring
      _ ≤ D * ((D : ℝ) ^ 6 * D ^ i * D ^ s) := by gcongr; linarith
      _ = _ := by ring
  · intro i a
    refine le_trans ?_ (small_ball a.2.1)
    exact_mod_cast card_le_card fun y hy => by
      simp only [mem_filter, mem_univ, true_and, win] at hy ⊢
      obtain ⟨j, u, hu, _, _, haF⟩ := hy
      obtain ⟨hj, h3⟩ := (mem_filter.mp haF).2
      have hjL : j ≤ L := by have := a.1.isLt; omega
      by_contra hn
      push Not at hn
      have m0 := mass_pos hU u
      have big : 1 ≤ 2 * ((D : ℝ) ^ 3 * n) ^ 3 * mass U u := by
        refine (top u).1.trans ?_
        have := tn (le_refl L)
        change 2 * ((D : ℝ) ^ 3 * D ^ L) ^ 3 * mass U u ≤ _
        gcongr
      have one : 1 ≤ 16 * (D : ℝ) ^ 4 * n * share U u a.2.1 := by
        refine le_trans ?_ (h3.trans ?_)
        · linarith [(Nat.cast_nonneg (a.2.2 : ℕ) : (0 : ℝ) ≤ _)]
        · have := share_nonneg hU u a.2.1
          have := tn hjL
          simp only [x]; gcongr
      have U8 : (8 : ℝ) ^ n < U a.2.1 := by exact_mod_cast hU8 a.2.1
      have ag : (agree 16 u a.2.1 : ℝ) ≤ 256 * 7 ^ n := by
        have h1 : (agree 16 u a.2.1 : ℝ) ≤ 16 ^ hammingDist u y * agree 16 y a.2.1 := by
          exact_mod_cast agree_ratio (by norm_num) u y a.2.1
        rw [hammingDist_comm] at h1
        have h3 : (agree 16 y a.2.1 : ℝ) ≤ 7 ^ n := by exact_mod_cast hn.le
        have h2 : (16 : ℝ) ^ hammingDist y u ≤ 16 ^ 2 := by gcongr; norm_num
        calc _ ≤ _ := h1
          _ ≤ (16 : ℝ) ^ 2 * 7 ^ n := by gcongr
          _ = _ := by norm_num
      have sc : score U u a.2.1 ^ 2 ≤ (256 * 7 ^ n) ^ 4 / (8 ^ n) ^ 4 := by
        rw [score, ← pow_mul, div_pow]
        gcongr
      have sh : share U u a.2.1 ≤ score U u a.2.1 ^ 2 * (2 * ((D : ℝ) ^ 3 * n) ^ 3) := by
        rw [share, div_le_iff₀ m0]
        have := sq_nonneg (score U u a.2.1)
        nlinarith
      have h78' : 32 * (D : ℝ) ^ 13 * n ^ 4 * 256 ^ 4 * (7 ^ n) ^ 4 < (8 ^ n) ^ 4 := by
        exact_mod_cast h78
      have fin : 16 * (D : ℝ) ^ 4 * n * share U u a.2.1 < 1 := by
        calc
          _ ≤ 16 * (D : ℝ) ^ 4 * n * ((256 * 7 ^ n) ^ 4 / (8 ^ n) ^ 4 *
              (2 * ((D : ℝ) ^ 3 * n) ^ 3)) := by
            gcongr
            exact sh.trans (by gcongr)
          _ = (32 * (D : ℝ) ^ 13 * n ^ 4 * 256 ^ 4 * (7 ^ n) ^ 4) / (8 ^ n) ^ 4 := by
            field_simp; ring
          _ < 1 := by rwa [div_lt_one (by positivity)]
      linarith

end SpanningCube
end Mod_SpanningCubeDesign

-- === SpanningCubeColumns.lean ===
section Mod_SpanningCubeColumns

/-! # Distributions on the second side

A hidden column and a sequence of labels adjacent to it give decreasing sets
of columns. Their sizes are controlled, and a bounded number of independent
columns from neighboring levels have many common neighbors, except with a very
small probability.

This is the hidden sequence argument of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 6.
-/

open scoped Classical
open Finset Real

namespace SpanningCube

variable {n : ℕ} (R : W n → W n → Prop)

/-- Few labels see all the given columns. -/
def Thin (R : W n → W n → Prop) (t : ℝ) {K : Type*} (J : Set K) (v : K → W n) : Prop :=
  (#{a : W n | ∀ k ∈ J, R a (v k)} : ℝ) < exp (-t) * 2 ^ n

private def nbs (v : W n) : Finset (W n) := {a | R a v}

/-- Columns that see the labels with small index. -/
private def nest {N : ℕ} (P i : ℕ) (x : Fin N → W n) : Finset (W n) :=
  {v | ∀ j ∈ ({j : Fin N | (j : ℕ) < P * i} : Finset (Fin N)), R (x j) v}

private lemma card_W : (#(univ : Finset (W n)) : ℝ) = 2 ^ n := by simp

private lemma hidden_le {N : ℕ} {κ : ℝ} (hN : ∀ v, (2 : ℝ) ^ n ≤ κ * #(nbs R v))
    (v : W n) (J : Finset (Fin N)) {f : (Fin N → W n) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hd : DependsOn f (J : Set (Fin N))) :
    E (law fun _ => unif (nbs R v)) f ≤
      κ ^ #J * E (law fun _ => unif univ) fun x => f x * ind (∀ j ∈ J, R (x j) v) := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have c0 : (0 : ℝ) < #(nbs R v) := by
    by_contra hn
    have : (#(nbs R v) : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg _)
    have := hN v
    rw [‹(#(nbs R v) : ℝ) = 0›, mul_zero] at this
    linarith
  have w1 : Weight (unif (nbs R v)) := unif_weight (card_pos.mp (by exact_mod_cast c0))
  have w2 : Weight (unif (univ : Finset (W n))) := unif_weight univ_nonempty
  let q (j : Fin N) := if j ∈ J then unif (nbs R v) else unif univ
  have hq (j) : Weight (q j) := by simp only [q]; split_ifs; exacts [w1, w2]
  rw [E_congr_law (r := q) (fun _ => w1) hq J (fun j hj => by simp [q, hj]) hd]
  refine (E_law_le (r := fun _ => unif univ) (c := fun j => if j ∈ J then κ else 1)
    (g := fun j a => if j ∈ J then ind (R a v) else 1) hq (fun j a => ?_) hf).trans_eq ?_
  · by_cases hj : j ∈ J
    · simp only [q, hj, ite_true]
      by_cases ha : R a v
      · rw [ind_pos ha, unif, unif, if_pos (by simpa [nbs] using ha), if_pos (mem_univ _),
          card_W, mul_one, inv_le_iff_one_le_mul₀ c0, mul_assoc, inv_mul_eq_div, ← mul_div_assoc,
          one_le_div m0]
        exact hN v
      · rw [ind_neg ha, unif, if_neg (by simpa [nbs] using ha)]; simp
    · simp [q, hj]
  · congr 1
    · rw [prod_ite_mem, univ_inter, prod_const]
    · congr 1; funext x
      rw [prod_ite_mem, univ_inter, ind_forall]

private lemma hidden_avg {N : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hN : ∀ v, (2 : ℝ) ^ n ≤ κ * #(nbs R v)) (P i : ℕ) {b : ℝ}
    {f : (Fin N → W n) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hd : DependsOn f (({j : Fin N | (j : ℕ) < P * i} : Finset (Fin N)) : Set (Fin N)))
    (h1 : 1 ≤ κ) (hb : E (law fun _ : Fin N => unif univ)
      (fun x => f x * (#(nest R P i x) / 2 ^ n)) ≤ b) :
    E (unif univ) (fun v => E (law fun _ => unif (nbs R v)) f) ≤ κ ^ (P * i) * b := by
  have w2 : Weight (unif (univ : Finset (W n))) := unif_weight univ_nonempty
  set J : Finset (Fin N) := {j | (j : ℕ) < P * i}
  have hJ : #J ≤ P * i := by
    simp only [J]; rw [Fin.card_filter_val_lt]; exact min_le_right _ _
  have b0 : 0 ≤ b := (E_nonneg (law_weight fun _ => w2) fun x =>
    mul_nonneg (hf x) (by positivity)).trans hb
  calc
    _ ≤ E (unif univ) (fun v => κ ^ #J * E (law fun _ => unif univ)
        fun x => f x * ind (∀ j ∈ J, R (x j) v)) := E_mono w2 fun v => hidden_le R hN v J hf hd
    _ = κ ^ #J * E (law fun _ : Fin N => unif univ)
        (fun x => f x * (#(nest R P i x) / 2 ^ n)) := by
      rw [E_mul, E_comm]
      congr 2; funext x
      rw [E_mul]
      congr 1
      change Pr (unif univ) (fun v => ∀ j ∈ J, R (x j) v) = _
      rw [Pr_unif, card_W]; rfl
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ h1 hJ) hb (E_nonneg (law_weight fun _ => w2) fun x =>
        mul_nonneg (hf x) (by positivity)) (by positivity)

private lemma nest_depends {N : ℕ} (P i : ℕ) :
    DependsOn (nest R (N := N) P i)
      (({j : Fin N | (j : ℕ) < P * i} : Finset (Fin N)) : Set (Fin N)) := by
  intro x y h
  ext v
  simp only [nest, mem_filter, mem_univ, true_and]
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [h j (by simpa using hj)]

/-- Nested column sets with the two properties used for sampling. -/
theorem exists_columns {D L : ℕ} (hD : 10 ^ 24 ≤ D) {κ : ℝ} (h1 : 1 ≤ κ)
    (hN : ∀ v, (2 : ℝ) ^ n ≤ κ * #({a | R a v} : Finset (W n))) (hκ : κ ^ D ^ 12 ≤ exp 1) :
    ∃ S : ℕ → Finset (W n), S 0 = univ ∧ (∀ i j, i ≤ j → S j ⊆ S i) ∧
      (∀ i ≤ L, exp (-(10 * i)) * 2 ^ n ≤ #(S i)) ∧
      ∀ i, 2 ≤ i → i ≤ L → ∀ s : ℕ, s ≤ D ^ (7 + i) →
        E (law fun _ : Fin s => unif univ)
          (fun v => ind (∀ k, v k ∈ S (i - 1)) * ind (Thin R (D ^ i) Set.univ v)) ≤
          exp (-((D : ℝ) ^ 10 * i * D ^ i)) := by
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have κ0 : 0 < κ := by linarith
  have hN' : ∀ v, (2 : ℝ) ^ n ≤ κ * #(nbs R v) := hN
  set P := D ^ 12
  have κP (i : ℕ) : κ ^ (P * i) ≤ exp i := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (by positivity) hκ i).trans_eq ?_
    rw [← exp_nat_mul, mul_one]
  have w2 : Weight (unif (univ : Finset (W n))) := unif_weight univ_nonempty
  have w1 (v : W n) : Weight (unif (nbs R v)) := unif_weight (by
    rw [nonempty_iff_ne_empty]
    intro h
    have := hN' v
    rw [h] at this; simp at this; linarith)
  let N := P * L
  let ρ (i s : ℕ) (x : Fin N → W n) : ℝ := E (law fun _ : Fin s => unif univ)
    fun v => ind (∀ k, v k ∈ nest R P (i - 1) x) * ind (Thin R (D ^ i) Set.univ v)
  have ρ0 (i s x) : 0 ≤ ρ i s x := E_nonneg (law_weight fun _ => w2) fun v =>
    mul_nonneg (ind_nonneg _) (ind_nonneg _)
  let r (i : ℕ) : ℝ := exp (-((D : ℝ) ^ 10 * i * D ^ i))
  let ww : W n × (Fin N → W n) → ℝ :=
    fun p => unif univ p.1 * law (fun _ => unif (nbs R p.1)) p.2
  have wW : Weight ww := w2.bind fun v => law_weight fun _ => w1 v
  have small (i : ℕ) : Pr ww (fun p => (#(nest R P i p.2) : ℝ) < exp (-(10 * i)) * 2 ^ n) ≤
      exp (-(9 * i)) := by
    rw [Pr, E_bind (w := unif univ) (fun v => law fun _ => unif (nbs R v))]
    refine (hidden_avg R κ0 hN' P i (b := exp (-(10 * i)))
      (f := fun x => ind ((#(nest R P i x) : ℝ) < exp (-(10 * i)) * 2 ^ n))
      (fun _ => ind_nonneg _) (fun x y h => by simp only [nest_depends R P i h]) h1 ?_).trans ?_
    · refine (E_mono (law_weight fun _ => w2) fun x => ?_).trans_eq
        (E_const (law_weight fun _ => w2) _)
      by_cases h : (#(nest R P i x) : ℝ) < exp (-(10 * i)) * 2 ^ n
      · rw [ind_pos h, one_mul, div_le_iff₀ m0]; exact h.le
      · rw [ind_neg h, zero_mul]; exact (exp_pos _).le
    · calc
        _ ≤ exp i * exp (-(10 * i)) := mul_le_mul_of_nonneg_right (κP i) (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; ring
  have dense (i s : ℕ) (h2 : 2 ≤ i) (hi : i ≤ L) :
      Pr ww (fun p => r i ≤ ρ i s p.2) ≤ exp (-((D : ℝ) ^ 11 * D ^ i)) := by
    refine markov' wW (fun p => ρ0 i s p.2) (exp_pos _) ?_
    rw [E_bind (w := unif univ) (fun v => law fun _ => unif (nbs R v))]
    have i1 : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub (by omega)]; simp
    refine (hidden_avg R κ0 hN' P (i - 1) (b := exp (-(D : ℝ) ^ i) ^ (P * (i - 1)))
      (f := ρ i s) (ρ0 i s) (fun x y h => by simp only [ρ, nest_depends R P (i - 1) h]) h1 ?_).trans ?_
    · set J : Finset (Fin N) := {j | (j : ℕ) < P * (i - 1)} with hJd
      have hJ : #J = P * (i - 1) := by
        simp only [J]; rw [Fin.card_filter_val_lt]
        exact min_eq_right (Nat.mul_le_mul_left _ (by omega))
      calc
        _ ≤ E (law fun _ : Fin N => unif univ) (ρ i s) := by
          refine E_mono (law_weight fun _ => w2) fun x => mul_le_of_le_one_right (ρ0 i s x) ?_
          rw [div_le_one m0, ← card_W]
          exact_mod_cast card_le_univ _
        _ = E (law fun _ : Fin s => unif univ) (fun v => ind (Thin R (D ^ i) Set.univ v) *
            E (law fun _ : Fin N => unif univ) fun x => ind (∀ k, v k ∈ nest R P (i - 1) x)) := by
          simp only [ρ]
          rw [E_comm]
          congr 1; funext v
          rw [← E_mul]; congr 1; funext x; ring
        _ ≤ E (law fun _ : Fin s => unif univ) (fun _ => exp (-(D : ℝ) ^ i) ^ (P * (i - 1))) := by
          refine E_mono (law_weight fun _ => w2) fun v => ?_
          by_cases h : Thin R (D ^ i) Set.univ v
          swap
          · rw [ind_neg h, zero_mul]; positivity
          rw [ind_pos h, one_mul, ← hJ, ← prod_const]
          have e (x : Fin N → W n) : ind (∀ k, v k ∈ nest R P (i - 1) x) =
              ∏ j ∈ J, ind (∀ k, R (x j) (v k)) := by
            rw [← ind_forall]
            congr 1
            simp only [nest, mem_filter, mem_univ, true_and, J, eq_iff_iff]
            exact ⟨fun h j hj k => h k j hj, fun h k j hj => h j hj k⟩
          simp only [e]
          rw [E_coords (fun _ => w2) J fun _ a => ind (∀ k, R a (v k))]
          refine prod_mono (fun j _ => E_nonneg w2 fun _ => ind_nonneg _) fun j _ => ?_
          change Pr (unif univ) (fun a => ∀ k, R a (v k)) ≤ _
          rw [Pr_unif, card_W, div_le_iff₀ m0]
          simpa [Thin] using h.le
        _ = _ := E_const (law_weight fun _ => w2) _
    · calc
        _ ≤ exp ((i - 1 : ℕ) : ℝ) * exp (-(D : ℝ) ^ i) ^ (P * (i - 1)) :=
          mul_le_mul_of_nonneg_right (κP _) (by positivity)
        _ ≤ _ := by
          rw [← exp_nat_mul, ← exp_add, ← exp_add]
          refine exp_le_exp.mpr ?_
          push_cast
          rw [i1]
          simp only [P]; push_cast
          have i2 : (2 : ℝ) ≤ i := by exact_mod_cast h2
          have T := succ_le_pow (D := D) (by omega) i
          set t := (D : ℝ) ^ i
          have a1 : (D : ℝ) ^ 12 * (i - 1) * t ≥ D ^ 12 * (i / 2) * t := by gcongr; linarith
          have a2 : (D : ℝ) ^ 12 * (i / 2) * t ≥ 4 * (D ^ 11 * i * t) := by
            have : 0 ≤ (D : ℝ) ^ 11 * i * t := by positivity
            nlinarith
          have a3 : (D : ℝ) ^ 11 * i * t ≥ D ^ 10 * i * t := by
            have : 0 ≤ (D : ℝ) ^ 10 * i * t := by positivity
            nlinarith
          have a4 : (D : ℝ) ^ 11 * i * t ≥ D ^ 11 * t := by
            have : 0 ≤ (D : ℝ) ^ 11 * t := by positivity
            nlinarith
          have a5 : (D : ℝ) ^ 11 * t ≥ t := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
          linarith
  let bad1 (i : ℕ) (p : W n × (Fin N → W n)) : Prop :=
    (#(nest R P (i + 1) p.2) : ℝ) < exp (-(10 * (i + 1 : ℕ))) * 2 ^ n
  let bad2 (i : ℕ) (p : W n × (Fin N → W n)) : Prop :=
    2 ≤ i ∧ ∃ s ∈ range (D ^ (7 + i) + 1), r i ≤ ρ i s p.2
  have b2 (i : ℕ) (hi : i ∈ range (L + 1)) : Pr ww (bad2 i) ≤ tau D i := by
    by_cases h2 : 2 ≤ i
    swap
    · refine (Pr_mono wW (B := fun _ => False) fun p _ h => h2 h.1).trans ?_
      rw [Pr]; simp only [ind_neg not_false]
      rw [E_const wW]; exact (exp_pos _).le
    refine (Pr_mono wW fun p _ h => h.2).trans ((Pr_exists wW _ _).trans ?_)
    have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
    refine (sum_le_sum fun s _ => dense i s h2 hi).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have c : ((D ^ (7 + i) + 1 : ℕ) : ℝ) ≤ exp ((D : ℝ) ^ 7 * D ^ i) := by
      push_cast; rw [pow_add]; exact add_one_le_exp _
    calc
      _ ≤ exp ((D : ℝ) ^ 7 * D ^ i) * exp (-((D : ℝ) ^ 11 * D ^ i)) := by gcongr
      _ ≤ _ := by
        rw [← exp_add, tau]
        refine exp_le_exp.mpr ?_
        have : (0 : ℝ) < D ^ i := by positivity
        have h7 : (D : ℝ) ^ 7 + 100 ≤ D ^ 11 := by
          have h7 : (1 : ℝ) ≤ D ^ 7 := one_le_pow₀ (by linarith)
          have h4 : (101 : ℝ) ≤ D ^ 4 := by
            calc (101 : ℝ) ≤ D := by linarith
              _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
          have : (D : ℝ) ^ 7 * 101 ≤ D ^ 7 * D ^ 4 := by gcongr
          rw [← pow_add] at this
          norm_num at this
          linarith
        nlinarith
  have b1 (i : ℕ) : Pr ww (bad1 i) ≤ 1 / 10 * (1 / 10) ^ i := by
    refine (small (i + 1)).trans ?_
    have e9 : exp (-9 : ℝ) ≤ 1 / 10 := by
      rw [exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (9 : ℝ)])
    calc
      _ = exp (-9) ^ (i + 1) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ (1 / 10) ^ (i + 1) := by gcongr
      _ = _ := by ring
  obtain ⟨p, _, hp⟩ := exists_good wW
    (A := fun p => (∃ i ∈ range L, bad1 i p) ∨ ∃ i ∈ range (L + 1), bad2 i p) (by
      refine (Pr_or wW _ _).trans_lt ?_
      have h1 := (Pr_exists wW (range L) bad1).trans (sum_le_sum fun i _ => b1 i)
      have h2 := (Pr_exists wW _ bad2).trans ((sum_le_sum b2).trans (tau_sum (by omega) _))
      have h3 : ∑ i ∈ range L, (1 / 10 : ℝ) * (1 / 10) ^ i ≤ 1 / 9 := by
        rw [← mul_sum]
        have a := geom_sum_mul_neg (1 / 10 : ℝ) L
        have b : (0 : ℝ) ≤ (1 / 10) ^ L := by positivity
        linarith
      linarith)
  push Not at hp
  refine ⟨fun i => nest R P i p.2, ?_, ?_, ?_, ?_⟩
  · ext v; simp [nest]
  · intro i j hij v hv
    simp only [nest, mem_filter, mem_univ, true_and] at hv ⊢
    exact fun k hk => hv k (hk.trans_le (Nat.mul_le_mul_left _ hij))
  · intro i hi
    rcases i with _ | i
    · simp [nest]
    · exact not_lt.mp (hp.1 i (mem_range.mpr hi))
  · intro i h2 hi s hs
    have := hp.2 i (mem_range.mpr (by omega))
    simp only [bad2, not_and, not_exists, not_le] at this
    exact (this h2 s (mem_range.mpr (by omega))).le

/-- The same bound for the sampled columns with indices in a given window. -/
theorem window_thin {D L : ℕ} {S : ℕ → Finset (W n)} (hS : ∀ i j, i ≤ j → S j ⊆ S i)
    (hc : ∀ i ≤ L, exp (-(10 * i)) * 2 ^ n ≤ #(S i))
    (ht : ∀ i, 2 ≤ i → i ≤ L → ∀ s : ℕ, s ≤ D ^ (7 + i) →
        E (law fun _ : Fin s => unif univ)
          (fun v => ind (∀ k, v k ∈ S (i - 1)) * ind (Thin R (D ^ i) Set.univ v)) ≤
          exp (-((D : ℝ) ^ 10 * i * D ^ i)))
    {I : Type*} [Fintype I] [DecidableEq I] (lev : I → ℕ) (hl : ∀ a, lev a ≤ L) (J : Finset I)
    {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ L) (hJ : #J ≤ D ^ (7 + i))
    (hJl : ∀ a ∈ J, lev a ≤ i + 1 ∧ i ≤ lev a + 1) :
    Pr (law fun a => unif (S (lev a))) (fun V => Thin R (D ^ i) (J : Set I) V) ≤
      exp (10 * (i + 1) * ((D : ℝ) ^ 7 * D ^ i)) * exp (-((D : ℝ) ^ 10 * i * D ^ i)) := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have ne (i) (hi : i ≤ L) : (S i).Nonempty := card_pos.mp (by
    have : (0 : ℝ) < #(S i) := (mul_pos (exp_pos _) m0).trans_le (hc i hi)
    exact_mod_cast this)
  have hw (a : I) : Weight (unif (S (lev a))) := unif_weight (ne _ (hl a))
  let e := J.equivFin
  let g : Fin #J → I := fun k => (e.symm k).val
  have gi : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  have gJ (k) : g k ∈ J := (e.symm k).property
  have gs (a) (ha : a ∈ J) : ∃ k, g k = a := ⟨e ⟨a, ha⟩, by simp [g]⟩
  have th (V : I → W n) : Thin R (D ^ i) (J : Set I) V ↔
      Thin R (D ^ i) Set.univ fun k => V (g k) := by
    unfold Thin
    refine iff_of_eq (congrArg (fun s : ℕ => (s : ℝ) < exp (-(D : ℝ) ^ i) * 2 ^ n)
      (le_antisymm (card_le_card fun a ha => ?_) (card_le_card fun a ha => ?_))) <;>
      simp only [mem_filter, mem_univ, true_and, Set.mem_univ, forall_true_left, mem_coe] at ha ⊢
    · exact fun k => ha _ (gJ k)
    · intro b hb
      obtain ⟨k, rfl⟩ := gs b hb
      exact ha k
  rw [Pr]
  simp only [th]
  rw [E_emb hw g gi fun v => ind (Thin R (D ^ i) Set.univ v)]
  refine (E_law_le (r := fun _ => unif univ) (c := fun _ => exp (10 * (i + 1)))
    (g := fun _ a => ind (a ∈ S (i - 1))) (fun k => hw (g k)) (fun k a => ?_)
    fun _ => ind_nonneg _).trans ?_
  · obtain ⟨h3, h4⟩ := hJl _ (gJ k)
    by_cases ha : a ∈ S (lev (g k))
    · rw [unif, unif, if_pos ha, if_pos (mem_univ _),
        ind_pos (hS _ _ (by omega) ha), card_W, mul_one, ← div_eq_mul_inv]
      have c := hc _ (hl (g k))
      have c' : exp (-(10 * ((i : ℝ) + 1))) * 2 ^ n ≤ #(S (lev (g k))) := by
        refine le_trans ?_ c
        have : (lev (g k) : ℝ) ≤ i + 1 := by exact_mod_cast h3
        gcongr
      rw [inv_le_comm₀ ((mul_pos (exp_pos _) m0).trans_le c) (by positivity), inv_div,
        div_eq_mul_inv, ← exp_neg, mul_comm]
      exact c'
    · rw [unif, if_neg ha]
      have := ind_nonneg (a ∈ S (i - 1))
      have := w2 (n := n)
      exact mul_nonneg (exp_pos _).le (mul_nonneg (this.nonneg a) (ind_nonneg _))
  · rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul]
    have a := ht i h2 hi _ hJ
    have b : exp ((#J : ℕ) * (10 * ((i : ℝ) + 1))) ≤ exp (10 * (i + 1) * ((D : ℝ) ^ 7 * D ^ i)) := by
      refine exp_le_exp.mpr ?_
      have : (#J : ℝ) ≤ D ^ 7 * D ^ i := by rw [← pow_add]; exact_mod_cast hJ
      calc _ ≤ ((D : ℝ) ^ 7 * D ^ i) * (10 * ((i : ℝ) + 1)) := by gcongr
        _ = _ := by ring
    refine mul_le_mul b (le_of_eq_of_le ?_ a) (E_nonneg (law_weight fun _ => w2) fun v =>
      mul_nonneg (ind_nonneg _) (prod_nonneg fun _ _ => ind_nonneg _)) (exp_pos _).le
    congr 1; funext v
    have := ind_forall univ fun k => v k ∈ S (i - 1)
    simp only [mem_univ, forall_true_left] at this
    rw [mul_comm, this]
where
  w2 {n : ℕ} : Weight (unif (univ : Finset (W n))) := unif_weight univ_nonempty

end SpanningCube
end Mod_SpanningCubeColumns

-- === SpanningCubeHeights.lean ===
section Mod_SpanningCubeHeights

/-! # Choosing a level for every word

Independent columns are attached to the sample indices. A window fails when
its columns have too few common neighbors. Failures are rare enough to raise
the level of nearby words past them, and the resulting level is still zero for
almost all words. It does not depend on the columns of level zero.

This follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 6.
-/

open scoped Classical
open Finset Real

namespace SpanningCube

variable {n D L : ℕ}

/-- The index sets from `exists_design`. -/
structure Design (n D L : ℕ) (I : Type) [Fintype I] where
  lev : I → ℕ
  F : ℕ → W n → Finset I
  l : W n → ℕ
  lev_le : ∀ a, lev a ≤ L
  l_le : ∀ y, l y ≤ L
  l_lip : ∀ y z, hammingDist y z ≤ 2 → l y ≤ l z + 1
  l_count : ∀ i, (#{y | i < l y} : ℝ) ≤ xi D i * 2 ^ n
  lev_F : ∀ i y, ∀ a ∈ F i y, lev a = i
  F_card : ∀ i ≤ L, ∀ y, l y ≤ i → 4 * (D : ℝ) ^ 4 * D ^ i ≤ #(F i y)
  ball_card : ∀ i s y, (#{a | ∃ z, hammingDist y z ≤ 2 * s ∧ a ∈ win F i z} : ℝ) ≤
    (D : ℝ) ^ 7 * D ^ i * D ^ s
  use_card : ∀ i a, (#{y | a ∈ win F i y} : ℝ) ≤ (25 / 26) ^ n * 2 ^ n

/-- The column sets from `exists_columns`. -/
structure Columns (R : W n → W n → Prop) (D L : ℕ) where
  S : ℕ → Finset (W n)
  zero : S 0 = univ
  mono : ∀ i j, i ≤ j → S j ⊆ S i
  card : ∀ i ≤ L, exp (-(10 * i)) * 2 ^ n ≤ #(S i)
  thin : ∀ i, 2 ≤ i → i ≤ L → ∀ s : ℕ, s ≤ D ^ (7 + i) →
    E (law fun _ : Fin s => unif univ)
      (fun v => ind (∀ k, v k ∈ S (i - 1)) * ind (Thin R (D ^ i) Set.univ v)) ≤
      exp (-((D : ℝ) ^ 10 * i * D ^ i))

lemma thin_congr {R : W n → W n → Prop} {t : ℝ} {K K' : Type*} {J : Set K} {J' : Set K'}
    {v : K → W n} {v' : K' → W n} (h : ∀ a, (∀ k ∈ J, R a (v k)) ↔ ∀ k ∈ J', R a (v' k)) :
    Thin R t J v ↔ Thin R t J' v' := by
  refine iff_of_eq (congrArg (fun s : ℕ => (s : ℝ) < exp (-t) * 2 ^ n) (le_antisymm
    (card_le_card fun a ha => ?_) (card_le_card fun a ha => ?_)))
  · exact mem_filter.mpr ⟨mem_univ _, (h a).mp (mem_filter.mp ha).2⟩
  · exact mem_filter.mpr ⟨mem_univ _, (h a).mpr (mem_filter.mp ha).2⟩

namespace Design
variable {I : Type} [Fintype I] (X : Design n D L I)

/-- The window of a word at a level. -/
def J (i : ℕ) (y : W n) : Finset I := win X.F i y

lemma mem_J {i j : ℕ} {y z : W n} (h : hammingDist y z ≤ 2) (h1 : j ≤ i + 1) (h2 : i ≤ j + 1)
    {a : I} (ha : a ∈ X.F j z) : a ∈ X.J i y :=
  mem_filter.mpr ⟨mem_univ _, j, z, h, h1, h2, ha⟩

lemma F_sub (i : ℕ) (y : W n) : X.F i y ⊆ X.J i y :=
  fun _ ha => X.mem_J (by simp) (by omega) (by omega) ha

lemma J_lev {i : ℕ} {y : W n} {a : I} (ha : a ∈ X.J i y) : X.lev a ≤ i + 1 ∧ i ≤ X.lev a + 1 := by
  obtain ⟨j, z, _, h1, h2, h3⟩ := (mem_filter.mp ha).2
  rw [X.lev_F j z a h3]; exact ⟨h1, h2⟩

lemma J_card (i : ℕ) (y : W n) : #(X.J i y) ≤ D ^ (7 + i) := by
  have a := X.ball_card i 0 y
  have b : X.J i y ⊆ ({a | ∃ z, hammingDist y z ≤ 2 * 0 ∧ a ∈ win X.F i z} : Finset I) :=
    fun a ha => mem_filter.mpr ⟨mem_univ _, y, by simp, ha⟩
  have := (Nat.cast_le (α := ℝ).mpr (card_le_card b)).trans a
  rw [pow_zero, mul_one, ← pow_add] at this
  exact_mod_cast this

/-- A window whose columns have too few common neighbors. -/
def Fails (R : W n → W n → Prop) (V : I → W n) (i : ℕ) (z : W n) : Prop :=
  2 ≤ i ∧ Thin R (D ^ i) (X.J i z : Set I) V

/-- The level assigned to a word. -/
def height (R : W n → W n → Prop) (V : I → W n) (y : W n) : ℕ :=
  max (X.l y) ((range (L + 1)).sup fun i => univ.sup fun z =>
    if X.Fails R V i z then i + 1 - (hammingDist y z + 1) / 2 else 0)

variable (R : W n → W n → Prop) (V : I → W n)

lemma le_height {j : ℕ} (hj : 1 ≤ j) (y : W n) : j ≤ X.height R V y ↔
    j ≤ X.l y ∨ ∃ i z, i ≤ L ∧ X.Fails R V i z ∧ j + (hammingDist y z + 1) / 2 ≤ i + 1 := by
  have hj' : ⊥ < j := hj
  rw [height, le_max_iff, Finset.le_sup_iff hj']
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hi, h⟩
    obtain ⟨z, _, h⟩ := (Finset.le_sup_iff hj').mp h
    split_ifs at h with hf
    · exact ⟨i, z, by simpa [Nat.lt_succ_iff] using hi, hf, by omega⟩
    · omega
  · rintro ⟨i, z, hi, hf, h⟩
    refine ⟨i, mem_range.mpr (by omega), (Finset.le_sup_iff hj').mpr ⟨z, mem_univ _, ?_⟩⟩
    rw [if_pos hf]; omega

lemma l_le_height (y : W n) : X.l y ≤ X.height R V y := le_max_left _ _

lemma height_lip {y z : W n} (h : hammingDist y z ≤ 2) :
    X.height R V y ≤ X.height R V z + 1 := by
  by_contra hn
  have h1 : 1 ≤ X.height R V z + 1 := by omega
  have := (X.le_height R V (j := X.height R V z + 2) (by omega) y).mp (by omega)
  have : X.height R V z + 1 ≤ X.height R V z := by
    refine (X.le_height R V h1 z).mpr (this.imp (fun a => ?_) ?_)
    · have := X.l_lip y z h; omega
    · rintro ⟨i, w, hi, hf, a⟩
      refine ⟨i, w, hi, hf, ?_⟩
      have := hammingDist_triangle z y w
      rw [hammingDist_comm z y] at this
      omega
  omega

lemma fails_congr {V' : I → W n} (h : ∀ a, 1 ≤ X.lev a → V a = V' a) (i : ℕ) (z : W n) :
    X.Fails R V i z ↔ X.Fails R V' i z := by
  refine and_congr_right fun hi => thin_congr fun a => forall₂_congr fun k hk => ?_
  rw [h k (by have := X.J_lev (mem_coe.mp hk); omega)]

/-- The level is unchanged when the columns of level zero are replaced. -/
lemma height_congr {V' : I → W n} (h : ∀ a, 1 ≤ X.lev a → V a = V' a) :
    X.height R V = X.height R V' := by
  funext y
  simp only [height, X.fails_congr R V h]

/-- All levels are rarely affected by failures. -/
def Calm : Prop := ∀ i, 2 ≤ i → i ≤ L →
  (#{y | ∃ z, hammingDist y z ≤ 2 * i ∧ X.Fails R V i z} : ℝ) ≤ xi D i * 2 ^ n

lemma calm_congr {V' : I → W n} (h : ∀ a, 1 ≤ X.lev a → V a = V' a) (hC : X.Calm R V) :
    X.Calm R V' := by
  intro i h2 hi
  simpa only [X.fails_congr R V h] using hC i h2 hi

variable {R V}

lemma not_fails_top (hC : X.Calm R V) (top : xi D L * 2 ^ n < 1) (z : W n) :
    ¬X.Fails R V L z := by
  intro hf
  have a := hC L hf.1 le_rfl
  have : 0 < #{y | ∃ z, hammingDist y z ≤ 2 * L ∧ X.Fails R V L z} :=
    card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, z, by simp, hf⟩⟩
  have : (1 : ℝ) ≤ #{y | ∃ z, hammingDist y z ≤ 2 * L ∧ X.Fails R V L z} := by exact_mod_cast this
  linarith

lemma height_le (hC : X.Calm R V) (top : xi D L * 2 ^ n < 1) (y : W n) :
    X.height R V y ≤ L := by
  by_contra hn
  rcases (X.le_height R V (j := L + 1) (by omega) y).mp (by omega) with h | ⟨i, z, hi, hf, h⟩
  · have := X.l_le y; omega
  · obtain rfl : i = L := by omega
    exact X.not_fails_top hC top z hf

lemma height_not_fails (hC : X.Calm R V) (top : xi D L * 2 ^ n < 1) (y : W n) :
    ¬X.Fails R V (X.height R V y) y := by
  intro hf
  have := (X.le_height R V (j := X.height R V y + 1) (by omega) y).mpr
    (Or.inr ⟨_, y, X.height_le hC top y, hf, by simp⟩)
  omega

lemma height_count (hD : 10 ^ 24 ≤ D) (hC : X.Calm R V) {j : ℕ} (hj : 1 ≤ j) :
    (#{y | j ≤ X.height R V y} : ℝ) ≤ tau D j * 2 ^ n := by
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  let B (i : ℕ) : Finset (W n) := {y | ∃ z, hammingDist y z ≤ 2 * i ∧ X.Fails R V i z}
  let T : Finset ℕ := {i ∈ range (L + 1) | j ≤ i + 1}
  have hB (i) (hi : i ∈ T) : (#(B i) : ℝ) ≤ xi D i * 2 ^ n := by
    have hi := mem_range.mp (mem_filter.mp hi).1
    by_cases h2 : 2 ≤ i
    · exact hC i h2 (by omega)
    · have : B i = ∅ := by
        ext y; simp only [B, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨z, _, h, _⟩; exact h2 h
      rw [this]; simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (exp_pos _).le m0.le
  have two (i) (hi : j ≤ i + 1) : 2 * xi D i ≤ tau D j * tau D i := by
    have e2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    refine (mul_le_mul_of_nonneg_right e2 (exp_pos _).le).trans ?_
    simp only [tau]
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have a : (D : ℝ) ^ j ≤ D * D ^ i := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) hi
    have b : (1 : ℝ) ≤ D ^ i := one_le_pow₀ (by linarith)
    have c : 300 * (D : ℝ) * D ^ i ≤ D ^ 2 * D ^ i := by gcongr; nlinarith
    have d : (1 : ℝ) * D ^ i ≤ D * D ^ i := by gcongr; linarith
    nlinarith
  by_cases hjL : j - 1 ≤ L
  swap
  · have : ({y | j ≤ X.height R V y} : Finset (W n)) = ∅ := by
      ext y
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, X.le_height R V hj]
      rintro (h | ⟨i, z, hi, _, h⟩)
      · have := X.l_le y; omega
      · omega
    rw [this]; simp only [card_empty, Nat.cast_zero]
    exact mul_nonneg (exp_pos _).le m0.le
  have sub : ({y | j ≤ X.height R V y} : Finset (W n)) ⊆
      ({y | j - 1 < X.l y} : Finset (W n)) ∪ T.biUnion B := by
    intro y hy
    rcases (X.le_height R V hj y).mp (mem_filter.mp hy).2 with h | ⟨i, z, hi, hf, h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega),
        by omega⟩, mem_filter.mpr ⟨mem_univ _, z, by omega, hf⟩⟩)
  have hjT : j - 1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  have c1 : (#{y | j ≤ X.height R V y} : ℝ) ≤ #{y | j - 1 < X.l y} + ∑ i ∈ T, (#(B i) : ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (add_le_add_right card_biUnion_le _))
  have pos (i) : 0 ≤ xi D i * (2 : ℝ) ^ n := mul_nonneg (exp_pos _).le m0.le
  calc
    _ ≤ xi D (j - 1) * 2 ^ n + ∑ i ∈ T, xi D i * 2 ^ n :=
      c1.trans (add_le_add (X.l_count _) (sum_le_sum hB))
    _ ≤ ∑ i ∈ T, xi D i * 2 ^ n + ∑ i ∈ T, xi D i * 2 ^ n := by
      gcongr
      exact single_le_sum (f := fun i => xi D i * (2 : ℝ) ^ n) (fun i _ => pos i) hjT
    _ = (∑ i ∈ T, 2 * xi D i) * 2 ^ n := by rw [← mul_sum, ← sum_mul]; ring
    _ ≤ (∑ i ∈ T, tau D j * tau D i) * 2 ^ n := by
      refine mul_le_mul_of_nonneg_right (sum_le_sum fun i hi => ?_) m0.le
      exact two i (mem_filter.mp hi).2
    _ ≤ tau D j * 2 ^ n := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (exp_pos _).le ?_) m0.le
      have a : ∑ i ∈ T, tau D i ≤ ∑ i ∈ range (L + 1), tau D i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (exp_pos _).le
      linarith [tau_sum (D := D) (by omega) (L + 1)]

lemma zero_count (hD : 10 ^ 24 ≤ D) (hC : X.Calm R V) :
    99 / 100 * 2 ^ n ≤ (#{y | X.height R V y = 0} : ℝ) := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have a : (#{y | 1 ≤ X.height R V y} : ℝ) ≤ tau D 1 * 2 ^ n := X.height_count hD hC le_rfl
  have b : tau D 1 ≤ 1 / 100 := (single_le_sum (f := tau D) (fun i _ => (exp_pos _).le)
    (mem_range.mpr (by norm_num : 1 < 2))).trans (tau_sum (by omega) 2)
  have cu : ((#(univ : Finset (W n)) : ℕ) : ℝ) = 2 ^ n := by simp
  have c : (2 : ℝ) ^ n ≤ #{y | X.height R V y = 0} + #{y | 1 ≤ X.height R V y} := by
    rw [← cu]
    refine le_trans (Nat.cast_le.mpr (card_le_card (t := ({y | X.height R V y = 0} : Finset (W n)) ∪
      ({y | 1 ≤ X.height R V y} : Finset (W n))) fun y _ => ?_)) (by exact_mod_cast card_union_le _ _)
    simp only [mem_union, mem_filter, mem_univ, true_and]; omega
  have := mul_le_mul_of_nonneg_right b m0.le
  linarith

omit [Fintype I] in
private lemma small_subsets (U : Finset I) (M : ℕ) :
    #{A ∈ U.powerset | #A ≤ M} ≤ (#U + 1) ^ M := by
  have sub : {A ∈ U.powerset | #A ≤ M} ⊆ (range (M + 1)).biUnion fun k => powersetCard k U := by
    intro A hA
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    exact mem_biUnion.mpr ⟨#A, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨mem_powerset.mp h1, rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [add_pow]
  refine sum_le_sum fun k hk => ?_
  rw [card_powersetCard, one_pow, mul_one]
  exact (Nat.choose_le_pow _ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hk)))

private lemma count_bound (hD : 10 ^ 24 ≤ D) {i : ℕ} (h2 : 2 ≤ i) :
    ((D : ℝ) ^ (7 + 2 * i) + 1) ^ D ^ (7 + i) *
      (exp (10 * (i + 1) * ((D : ℝ) ^ 7 * D ^ i)) * exp (-((D : ℝ) ^ 10 * i * D ^ i))) ≤
      xi D i * tau D i := by
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have i2 : (2 : ℝ) ≤ i := by exact_mod_cast h2
  have a : (D : ℝ) ^ (7 + 2 * i) + 1 ≤ exp (D * (8 + 2 * i)) := by
    calc
      _ ≤ (D : ℝ) ^ (7 + 2 * i) + (D : ℝ) ^ (7 + 2 * i) := by
        gcongr; exact one_le_pow₀ (by linarith)
      _ = 2 * (D : ℝ) ^ (7 + 2 * i) := by ring
      _ ≤ D * (D : ℝ) ^ (7 + 2 * i) := by gcongr; linarith
      _ = (D : ℝ) ^ (8 + 2 * i) := by rw [← pow_succ']; congr 1; ring
      _ ≤ exp D ^ (8 + 2 * i) := by gcongr; linarith [add_one_le_exp (D : ℝ)]
      _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have b := pow_le_pow_left₀ (by positivity) a (D ^ (7 + i))
  rw [← exp_nat_mul] at b
  refine (mul_le_mul_of_nonneg_right b (by positivity)).trans ?_
  rw [xi, tau, ← exp_add, ← exp_add, ← exp_add]
  refine exp_le_exp.mpr ?_
  push_cast
  rw [pow_add]
  have t0 : (0 : ℝ) < D ^ i := by positivity
  set t := (D : ℝ) ^ i
  have p1 : (1 : ℝ) ≤ D ^ 6 := one_le_pow₀ (by linarith)
  have p2 : (D : ℝ) ^ 2 ≤ D ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p3 : (D : ℝ) ^ 7 ≤ D ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p4 : (100 : ℝ) ≤ D ^ 8 := by
    calc (100 : ℝ) ≤ D := by linarith
      _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
  have p5 : 100 * (D : ℝ) ^ 8 ≤ D ^ 10 := by
    have : (100 : ℝ) ≤ D ^ 2 := by nlinarith
    calc 100 * (D : ℝ) ^ 8 ≤ D ^ 2 * D ^ 8 := by gcongr
      _ = _ := by ring
  have key : (D : ℝ) ^ 8 * (8 + 2 * i) + 10 * (i + 1) * D ^ 7 + D ^ 2 + 100 ≤ D ^ 10 * i := by
    have q1 : (D : ℝ) ^ 8 * (8 + 2 * i) ≤ D ^ 8 * (6 * i) := by gcongr; linarith
    have q2 : 10 * ((i : ℝ) + 1) * D ^ 7 ≤ 10 * (i + i) * D ^ 8 := by gcongr; linarith
    have q3 : (D : ℝ) ^ 8 * 1 ≤ D ^ 8 * i := by gcongr; linarith
    have q4 : 100 * (D : ℝ) ^ 8 * i ≤ D ^ 10 * i := by gcongr
    have q5 : 0 ≤ (D : ℝ) ^ 8 * i := by positivity
    linarith
  have := mul_le_mul_of_nonneg_right key t0.le
  nlinarith

/-- Failures are rare for the sampled columns. -/
theorem calm_prob (hD : 10 ^ 24 ≤ D) (c : Columns R D L) :
    Pr (law fun a => unif (c.S (X.lev a))) (fun V => ¬X.Calm R V) ≤ 1 / 100 := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have hw : Weight (law fun a => unif (c.S (X.lev a))) := law_weight fun a => unif_weight (by
    have : (0 : ℝ) < #(c.S (X.lev a)) :=
      (mul_pos (exp_pos _) m0).trans_le (c.card _ (X.lev_le a))
    exact card_pos.mp (by exact_mod_cast this))
  let B (i : ℕ) (V : I → W n) : Finset (W n) :=
    {y | ∃ z, hammingDist y z ≤ 2 * i ∧ X.Fails R V i z}
  have each (i : ℕ) (h2 : 2 ≤ i) (hi : i ≤ L) (y : W n) :
      Pr (law fun a => unif (c.S (X.lev a))) (fun V => y ∈ B i V) ≤ xi D i * tau D i := by
    let U : Finset I := {a | ∃ z, hammingDist y z ≤ 2 * i ∧ a ∈ win X.F i z}
    let 𝒥 : Finset (Finset I) := {A ∈ U.powerset | #A ≤ D ^ (7 + i) ∧ ∃ z, A = X.J i z}
    have c1 : (#𝒥 : ℝ) ≤ ((D : ℝ) ^ (7 + 2 * i) + 1) ^ D ^ (7 + i) := by
      have h1 : #𝒥 ≤ (#U + 1) ^ D ^ (7 + i) := (card_le_card fun A hA => by
        have := mem_filter.mp hA
        exact mem_filter.mpr ⟨this.1, this.2.1⟩).trans (small_subsets U _)
      have h2 : (#U : ℝ) ≤ (D : ℝ) ^ (7 + 2 * i) := (X.ball_card i i y).trans_eq (by
        rw [← pow_add, ← pow_add]; congr 1; ring)
      calc (#𝒥 : ℝ) ≤ ((#U : ℝ) + 1) ^ D ^ (7 + i) := by exact_mod_cast h1
        _ ≤ _ := by gcongr
    refine le_trans (Pr_mono hw (B := fun V => ∃ A ∈ 𝒥, Thin R (D ^ i) (A : Set I) V)
      fun V _ hV => ?_) ((Pr_exists hw _ _).trans ?_)
    · obtain ⟨z, hz, _, ht⟩ := (mem_filter.mp hV).2
      refine ⟨X.J i z, mem_filter.mpr ⟨mem_powerset.mpr fun a ha =>
        mem_filter.mpr ⟨mem_univ _, z, hz, ha⟩, X.J_card i z, z, rfl⟩, ht⟩
    · refine (sum_le_card_nsmul _ _ (exp (10 * (i + 1) * ((D : ℝ) ^ 7 * D ^ i)) *
        exp (-((D : ℝ) ^ 10 * i * D ^ i))) fun A hA => ?_).trans ?_
      · obtain ⟨_, hc, z, rfl⟩ := mem_filter.mp hA
        exact window_thin R c.mono c.card c.thin X.lev X.lev_le _ h2 hi hc fun a ha => X.J_lev ha
      · rw [nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right c1 (by positivity)).trans (count_bound hD h2)
  have lvl (i : ℕ) (_ : i ∈ range (L + 1)) : Pr (law fun a => unif (c.S (X.lev a)))
      (fun V => 2 ≤ i ∧ i ≤ L ∧ xi D i * 2 ^ n < #(B i V)) ≤ tau D i := by
    by_cases h : 2 ≤ i ∧ i ≤ L
    swap
    · refine (Pr_mono hw (B := fun _ => False) fun V _ hV => h ⟨hV.1, hV.2.1⟩).trans ?_
      rw [Pr]; simp only [ind_neg not_false]
      rw [E_const hw]; exact (exp_pos _).le
    refine (Pr_mono hw (B := fun V => xi D i * 2 ^ n ≤ (#(B i V) : ℝ)) fun V _ hV =>
      hV.2.2.le).trans (markov' hw (fun _ => Nat.cast_nonneg _) (mul_pos (exp_pos _) m0) ?_)
    have e (V : I → W n) : (#(B i V) : ℝ) = ∑ y, ind (y ∈ B i V) := by
      rw [sum_ind]; simp
    simp only [e]
    rw [E_sum]
    refine (sum_le_card_nsmul _ _ _ fun y _ => each i h.1 h.2 y).trans_eq ?_
    rw [nsmul_eq_mul]; simp; ring
  refine (Pr_mono hw (B := fun V => ∃ i ∈ range (L + 1), 2 ≤ i ∧ i ≤ L ∧
    xi D i * 2 ^ n < #(B i V)) fun V _ hV => ?_).trans ((Pr_exists hw _ _).trans
      ((sum_le_sum lvl).trans (tau_sum (by omega) _)))
  simp only [Calm, not_forall, not_le] at hV
  obtain ⟨i, h2, hi, h⟩ := hV
  exact ⟨i, mem_range.mpr (by omega), h2, hi, h⟩

end Design
end SpanningCube
end Mod_SpanningCubeHeights

-- === SpanningCubePlacement.lean ===
section Mod_SpanningCubePlacement

/-! # A random permutation with prescribed lists

A few exceptional positions are filled greedily, shortest list first. The
other positions get a uniformly random allowed completion. Exchanging two
values bounds the chance of any prescribed values.

This follows Section 7 of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026).
-/

open scoped Classical
open Finset

namespace SpanningCube

variable {n : ℕ} {A : W n → Finset (W n)} {S : Finset (W n)}

private lemma greedy (hS : ∀ x ∈ S, 2 * #{z ∈ S | #(A z) ≤ #(A x)} ≤ #(A x)) (P : Finset (W n)) :
    P ⊆ S → ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (f : Ω → W n → W n), Weight w ∧
      (∀ o, 0 < w o → Set.InjOn (f o) P ∧ ∀ x ∈ P, f o x ∈ A x) ∧
      ∀ T ⊆ P, ∀ φ : W n → W n,
        Pr w (fun o => ∀ x ∈ T, f o x = φ x) ≤ ∏ x ∈ T, 2 / (#(A x) : ℝ) := by
  induction P using Finset.induction_on_max_value (fun x => #(A x)) with
  | empty =>
    intro _
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => id, ⟨by simp, by simp⟩, by simp, ?_⟩
    intro T hT φ
    obtain rfl := subset_empty.mp hT
    simp [Pr, E, ind]
  | insert x P hx hmax ih =>
    intro hPS
    obtain ⟨Ω, _, w, f, hw, hf, hj⟩ := ih ((subset_insert _ _).trans hPS)
    have cP : 2 * (#P + 1) ≤ #(A x) := by
      rw [← card_insert_of_notMem hx]
      refine (Nat.mul_le_mul_left 2 (card_le_card fun z hz => ?_)).trans
        (hS x (hPS (mem_insert_self x P)))
      refine mem_filter.mpr ⟨hPS hz, ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      exacts [le_rfl, hmax z hz]
    let B (o : Ω) : Finset (W n) := A x \ P.image (f o)
    have cB (o) : #(A x) ≤ 2 * #(B o) := by
      have a := le_card_sdiff (P.image (f o)) (A x)
      have b := card_image_le (s := P) (f := f o)
      simp only [B]; omega
    have B0 (o) : 0 < #(B o) := by have := cB o; omega
    refine ⟨Ω × W n, inferInstance, fun p => w p.1 * unif (B p.1) p.2,
      fun p => Function.update (f p.1) x p.2, hw.bind fun o => unif_weight (card_pos.mp (B0 o)),
      ?_, ?_⟩
    · rintro ⟨o, a⟩ h
      have h1 : 0 < w o := (hw.nonneg o).lt_of_ne fun e => by simp [← e] at h
      have h2 : 0 < unif (B o) a := pos_of_mul_pos_right h h1.le
      have h2 := mem_sdiff.mp (unif_pos h2)
      obtain ⟨i1, i2⟩ := hf o h1
      have eq : Set.EqOn (f o) (Function.update (f o) x a) P := fun z hz => by
        rw [Function.update_of_ne]; rintro rfl; exact hx hz
      refine ⟨?_, fun z hz => ?_⟩
      · rw [coe_insert, Set.injOn_insert (by simpa using hx)]
        refine ⟨i1.congr eq, ?_⟩
        change Function.update (f o) x a x ∉ Function.update (f o) x a '' P
        rw [← eq.image_eq, Function.update_self]
        simpa using h2.2
      · rcases mem_insert.mp hz with rfl | hz
        · simpa using h2.1
        · change Function.update (f o) x a z ∈ _
          rw [← eq hz]; exact i2 z hz
    · intro T hT φ
      have hT' : T.erase x ⊆ P := fun z hz =>
        (mem_insert.mp (hT (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
      have base := hj _ hT' φ
      rw [Pr, E_bind (w := w) (fun o => unif (B o))]
      by_cases hxT : x ∈ T
      swap
      · rw [erase_eq_of_notMem hxT] at base
        refine le_trans (E_mono hw fun o => ?_) base
        refine (E_mono (unif_weight (card_pos.mp (B0 o))) fun a => ind_mono fun h z hz => ?_).trans_eq
          (E_const (unif_weight (card_pos.mp (B0 o))) _)
        have := h z hz
        change Function.update (f o) x a z = φ z at this
        rwa [Function.update_of_ne (by rintro rfl; exact hxT hz)] at this
      · rw [← mul_prod_erase T _ hxT]
        have c0 : (0 : ℝ) < #(A x) := by exact_mod_cast (by omega : 0 < #(A x))
        refine le_trans (E_mono (g := fun o => 2 / (#(A x) : ℝ) *
          ind (∀ z ∈ T.erase x, f o z = φ z)) hw fun o => ?_) ?_
        · have wB := unif_weight (card_pos.mp (B0 o))
          have cb : (0 : ℝ) < #(B o) := by exact_mod_cast B0 o
          calc
            _ ≤ E (unif (B o)) (fun a => ind (∀ z ∈ T.erase x, f o z = φ z) * ind (a = φ x)) := by
              refine E_mono wB fun a => ?_
              rw [← ind_and]
              refine ind_mono fun h => ⟨fun z hz => ?_, by simpa using h x hxT⟩
              have := h z (mem_of_mem_erase hz)
              change Function.update (f o) x a z = φ z at this
              rwa [Function.update_of_ne (ne_of_mem_erase hz)] at this
            _ = ind (∀ z ∈ T.erase x, f o z = φ z) * Pr (unif (B o)) (fun a => a = φ x) := E_mul _
            _ ≤ ind (∀ z ∈ T.erase x, f o z = φ z) * (2 / #(A x)) := by
              refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
              rw [Pr_unif, div_le_div_iff₀ cb c0]
              have a : (#{a ∈ B o | a = φ x} : ℝ) ≤ 1 := by
                refine Nat.cast_le_one.mpr (card_le_one.mpr fun a ha b hb => ?_)
                exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
              have b : (#(A x) : ℝ) ≤ 2 * #(B o) := by exact_mod_cast cB o
              nlinarith
            _ = _ := mul_comm _ _
        · rw [E_mul]
          exact mul_le_mul_of_nonneg_left base (by positivity)

/-- A permutation that extends the values `g` on `S` and respects the lists elsewhere. -/
private def Extends (A : W n → Finset (W n)) (S : Finset (W n)) (g : W n → W n)
    (σ : Equiv.Perm (W n)) : Prop :=
  (∀ x ∈ S, σ x = g x) ∧ ∀ x ∉ S, σ x ∈ A x

/-- An event that depends only on the values at the positions in `T`. -/
def Reads (T : Finset (W n)) (B : Equiv.Perm (W n) → Prop) : Prop :=
  ∀ σ τ, (∀ x ∈ T, σ x = τ x) → B σ → B τ

section
variable {e : ℝ} (h1 : ∀ x ∉ S, (1 - e) * 2 ^ n ≤ #(A x))
  (h2 : ∀ a, (#{x | x ∉ S ∧ a ∉ A x} : ℝ) ≤ e * 2 ^ n) (h3 : (#S : ℝ) ≤ e * 2 ^ n)
include h1 h2 h3

private lemma completion (he : 4 * e < 1) {g : W n → W n} (hg : Set.InjOn g S) :
    ∃ σ, Extends A S g σ := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  let t (x : W n) : Finset (W n) := if x ∈ S then {g x} else A x \ S.image g
  have ht {x} (hx : x ∉ S) : t x = A x \ S.image g := if_neg hx
  have key (Z : Finset (W n)) (hZ : ∀ x ∈ Z, x ∉ S) : #Z ≤ #(Z.biUnion t) := by
    rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have a : (1 - 2 * e) * 2 ^ n ≤ #(Z.biUnion t) := by
      have a1 := card_le_card (subset_biUnion_of_mem t hx)
      rw [ht (hZ x hx)] at a1
      have a2 := le_card_sdiff (S.image g) (A x)
      have a3 := card_image_le (s := S) (f := g)
      have a4 := h1 x (hZ x hx)
      have a5 : (#(A x) : ℝ) ≤ #(Z.biUnion t) + #S := by exact_mod_cast (by omega)
      linarith
    by_cases hc : (#Z : ℝ) ≤ (1 - 2 * e) * 2 ^ n
    · exact_mod_cast hc.trans a
    have sub : (S.image g)ᶜ ⊆ Z.biUnion t := by
      intro v hv
      by_contra hn
      have : Z ⊆ ({x | x ∉ S ∧ v ∉ A x} : Finset (W n)) := fun z hz => mem_filter.mpr ⟨mem_univ _, hZ z hz,
        fun h => hn (mem_biUnion.mpr ⟨z, hz, by
          rw [ht (hZ z hz)]; exact mem_sdiff.mpr ⟨h, mem_compl.mp hv⟩⟩)⟩
      have : (#Z : ℝ) ≤ #{x | x ∉ S ∧ v ∉ A x} := by exact_mod_cast card_le_card this
      have := h2 v
      nlinarith
    calc
      #Z ≤ #Sᶜ := card_le_card fun x hx => mem_compl.mpr (hZ x hx)
      _ = #(S.image g)ᶜ := by rw [card_compl, card_compl, card_image_of_injOn hg]
      _ ≤ _ := card_le_card sub
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp fun Z => by
    have d : Disjoint ((Z.filter (· ∈ S)).image g) ((Z.filter (· ∉ S)).biUnion t) := by
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨z, hz, hv'⟩ := mem_biUnion.mp hv'
      rw [ht (mem_filter.mp hz).2] at hv'
      exact (mem_sdiff.mp hv').2 (image_subset_image (fun x hx => (mem_filter.mp hx).2) hv)
    calc
      #Z = #(Z.filter (· ∈ S)) + #(Z.filter (· ∉ S)) :=
        (card_filter_add_card_filter_not (s := Z) (· ∈ S)).symm
      _ ≤ #((Z.filter (· ∈ S)).image g) + #((Z.filter (· ∉ S)).biUnion t) := by
        refine add_le_add (card_image_of_injOn (hg.mono fun x hx => ?_)).ge
          (key _ fun x hx => (mem_filter.mp hx).2)
        exact (mem_filter.mp (mem_coe.mp hx)).2
      _ = _ := (card_union_of_disjoint d).symm
      _ ≤ _ := card_le_card (union_subset (fun v hv => by
          obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
          have := mem_filter.mp hz
          exact mem_biUnion.mpr ⟨z, this.1, by simp [t, this.2]⟩)
        (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _)))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun x hx => ?_, fun x hx => ?_⟩
  · have := hft x
    simpa [t, hx] using this
  · have := hft x
    rw [ht hx] at this
    exact (mem_sdiff.mp this).1

private lemma switching (g : W n → W n) {T : Finset (W n)} (hT : (#T : ℝ) ≤ e * 2 ^ n)
    {B : Equiv.Perm (W n) → Prop} (hB : Reads T B) {x : W n} (hS : x ∉ S) (hx : x ∉ T) (a : W n) :
    (1 - 4 * e) * 2 ^ n * #{σ | Extends A S g σ ∧ B σ ∧ σ x = a} ≤
      #{σ | Extends A S g σ ∧ B σ} := by
  let M : Finset (Equiv.Perm (W n)) := {σ | Extends A S g σ ∧ B σ ∧ σ x = a}
  let G (σ : Equiv.Perm (W n)) : Finset (W n) := {z | z ∉ S ∧ z ∉ T ∧ σ z ∈ A x ∧ a ∈ A z}
  have big (σ : Equiv.Perm (W n)) : (1 - 4 * e) * 2 ^ n ≤ #(G σ) := by
    have c1 : #(univ : Finset (W n)) ≤ #(G σ) + #S + #T + #(A x)ᶜ + #{z | z ∉ S ∧ a ∉ A z} := by
      have c2 : #{z | σ z ∉ A x} ≤ #(A x)ᶜ :=
        card_le_card_of_injOn σ (fun z hz => by simpa using hz) σ.injective.injOn
      refine le_trans (card_le_card (t := G σ ∪ S ∪ T ∪ ({z | σ z ∉ A x} : Finset (W n)) ∪
        ({z | z ∉ S ∧ a ∉ A z} : Finset (W n))) fun z _ => ?_) ?_
      · simp only [G, mem_union, mem_filter, mem_univ, true_and]; tauto
      · refine (card_union_le _ _).trans (add_le_add_left ?_ _)
        refine (card_union_le _ _).trans (add_le_add ?_ c2)
        exact (card_union_le _ _).trans (add_le_add_left (card_union_le _ _) _)
    have c3 : #(A x)ᶜ + #(A x) = #(univ : Finset (W n)) := by
      rw [add_comm, card_add_card_compl, card_univ]
    have c4 : (#(univ : Finset (W n)) : ℝ) = 2 ^ n := by simp
    have c1 : (#(univ : Finset (W n)) : ℝ) ≤
      #(G σ) + #S + #T + #(A x)ᶜ + #{z | z ∉ S ∧ a ∉ A z} := by exact_mod_cast c1
    have c3 : (#(A x)ᶜ : ℝ) + #(A x) = #(univ : Finset (W n)) := by exact_mod_cast c3
    have := h1 x hS
    have := h2 a
    linarith
  have inj : #(M.sigma G) ≤ #{σ | Extends A S g σ ∧ B σ} := by
    refine card_le_card_of_injOn (fun p => p.1 * Equiv.swap x p.2) ?_ ?_
    · rintro ⟨σ, z⟩ hp
      obtain ⟨hσ, hz⟩ := mem_sigma.mp (mem_coe.mp hp)
      obtain ⟨⟨hσ1, hσ2⟩, hσB, hσx⟩ := (mem_filter.mp hσ).2
      obtain ⟨zS, zT, zx, za⟩ := (mem_filter.mp hz).2
      have same {w} (h1 : w ≠ x) (h2 : w ≠ z) : (σ * Equiv.swap x z) w = σ w := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ⟨fun w hw => ?_, fun w hw => ?_⟩, ?_⟩)
      · rw [same (by rintro rfl; exact hS hw) (by rintro rfl; exact zS hw), hσ1 w hw]
      · by_cases hwz : w = z
        · subst hwz; simpa [hσx] using za
        by_cases hwx : w = x
        · subst hwx; simpa using zx
        rw [same hwx hwz]; exact hσ2 w hw
      · refine hB σ _ (fun w hw => (same ?_ ?_).symm) hσB <;> rintro rfl <;> contradiction
    · rintro ⟨σ, z⟩ hp ⟨τ, w⟩ hq h
      have hp := (mem_filter.mp (mem_sigma.mp (mem_coe.mp hp)).1).2.2.2
      have hq := (mem_filter.mp (mem_sigma.mp (mem_coe.mp hq)).1).2.2.2
      simp only at h hp hq
      have e1 : (σ * Equiv.swap x z) z = a := by simp [hp]
      have e2 : (σ * Equiv.swap x z) w = a := by rw [h]; simp [hq]
      obtain rfl := (σ * Equiv.swap x z).injective (e1.trans e2.symm)
      rw [mul_right_cancel h]
  rw [card_sigma] at inj
  calc
    _ = ∑ σ ∈ M, (1 - 4 * e) * 2 ^ n := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ σ ∈ M, (#(G σ) : ℝ) := sum_le_sum fun σ _ => big σ
    _ ≤ _ := by exact_mod_cast inj

/-- A random permutation with prescribed lists and nearly independent values. -/
theorem exists_placement (he : 4 * e < 1)
    (hS : ∀ x ∈ S, 2 * #{z ∈ S | #(A z) ≤ #(A x)} ≤ #(A x)) :
    ∃ w : Equiv.Perm (W n) → ℝ, Weight w ∧ (∀ σ, 0 < w σ → ∀ x, σ x ∈ A x) ∧
      (∀ (T : Finset (W n)) (B : Equiv.Perm (W n) → Prop) (x a : W n), (#T : ℝ) ≤ e * 2 ^ n →
        Reads T B → x ∉ S → x ∉ T →
        (1 - 4 * e) * 2 ^ n * Pr w (fun σ => B σ ∧ σ x = a) ≤ Pr w B) ∧
      ∀ (T : Finset (W n)) (φ : W n → W n), (#T : ℝ) ≤ e * 2 ^ n →
        Pr w (fun σ => ∀ x ∈ T, σ x = φ x) ≤
          ∏ x ∈ T, if x ∈ S then 2 / (#(A x) : ℝ) else ((1 - 4 * e) * 2 ^ n)⁻¹ := by
  have m0 : (0 : ℝ) < (1 - 4 * e) * 2 ^ n := mul_pos (by linarith) (by positivity)
  obtain ⟨Ω, _, w, f, hw, hf, hj⟩ := greedy hS S subset_rfl
  let C (o : Ω) : Finset (Equiv.Perm (W n)) := {σ | Extends A S (f o) σ}
  let k (o : Ω) : Equiv.Perm (W n) → ℝ := if (C o).Nonempty then unif (C o) else unif univ
  have hk (o) : Weight (k o) := by
    simp only [k]; split_ifs with h
    exacts [unif_weight h, unif_weight univ_nonempty]
  have hC {o} (ho : 0 < w o) : k o = unif (C o) := by
    obtain ⟨σ, hσ⟩ := completion h1 h2 h3 he (hf o ho).1
    exact if_pos ⟨σ, mem_filter.mpr ⟨mem_univ _, hσ⟩⟩
  let u (σ : Equiv.Perm (W n)) : ℝ := ∑ o, w o * k o σ
  have mix (g : Equiv.Perm (W n) → ℝ) : E u g = E w fun o => E (k o) g := by
    simp only [E, u, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hu : Weight u := by
    refine ⟨fun σ => sum_nonneg fun o _ => mul_nonneg (hw.nonneg _) ((hk o).nonneg _), ?_⟩
    have := mix fun _ => 1
    simp only [E_const (hk _), E_const hw] at this
    simpa [E] using this
  have sw (T : Finset (W n)) (B : Equiv.Perm (W n) → Prop) (x a : W n) (hT : (#T : ℝ) ≤ e * 2 ^ n)
      (hB : Reads T B) (hxS : x ∉ S) (hxT : x ∉ T) :
      (1 - 4 * e) * 2 ^ n * Pr u (fun σ => B σ ∧ σ x = a) ≤ Pr u B := by
    rw [Pr, Pr, mix, mix, ← E_mul]
    refine E_mono_supp hw fun o ho => ?_
    change _ * Pr (k o) (fun σ => B σ ∧ σ x = a) ≤ Pr (k o) B
    rw [hC ho, Pr_unif, Pr_unif, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simp only [C, filter_filter]
    exact switching h1 h2 h3 (f o) hT hB hxS hxT a
  refine ⟨u, hu, fun σ hσ x => ?_, sw, ?_⟩
  · obtain ⟨o, _, ho⟩ := exists_ne_zero_of_sum_ne_zero hσ.ne'
    have h1 : 0 < w o := (hw.nonneg o).lt_of_ne' (left_ne_zero_of_mul ho)
    have h2 : 0 < k o σ := ((hk o).nonneg σ).lt_of_ne' (right_ne_zero_of_mul ho)
    rw [hC h1] at h2
    have h2 := (mem_filter.mp (unif_pos h2)).2
    by_cases hx : x ∈ S
    · rw [h2.1 x hx]; exact (hf o h1).2 x hx
    · exact h2.2 x hx
  · have base (T : Finset (W n)) (hT : T ⊆ S) (φ : W n → W n) :
        Pr u (fun σ => ∀ x ∈ T, σ x = φ x) ≤ ∏ x ∈ T, 2 / (#(A x) : ℝ) := by
      refine le_trans ?_ (hj T hT φ)
      rw [Pr, mix]
      refine E_mono_supp hw fun o ho => ?_
      refine (E_mono_supp (hk o) (g := fun _ => ind (∀ x ∈ T, f o x = φ x)) fun σ hσ =>
        ind_mono fun h x hx => ?_).trans_eq (E_const (hk o) _)
      rw [hC ho] at hσ
      rw [← h x hx, (mem_filter.mp (unif_pos hσ)).2.1 x (hT hx)]
    intro T φ
    have step (U : Finset (W n)) : (∀ x ∈ U, x ∉ S) → ∀ P ⊆ S, (#(U ∪ P) : ℝ) ≤ e * 2 ^ n →
        Pr u (fun σ => ∀ x ∈ U ∪ P, σ x = φ x) ≤
          (∏ _x ∈ U, ((1 - 4 * e) * 2 ^ n)⁻¹) * ∏ x ∈ P, 2 / (#(A x) : ℝ) := by
      induction U using Finset.induction_on with
      | empty => intro _ P hP _; simpa using base P hP φ
      | insert x U hx ih =>
        intro hU P hP hc
        have xS := hU x (mem_insert_self _ _)
        have xT : x ∉ U ∪ P := by
          rw [mem_union, not_or]; exact ⟨hx, fun h => xS (hP h)⟩
        have hc' : (#(U ∪ P) : ℝ) ≤ e * 2 ^ n := le_trans (by
          exact_mod_cast card_le_card (union_subset_union_left (subset_insert _ _))) hc
        have a := ih (fun z hz => hU z (mem_insert_of_mem hz)) P hP hc'
        have b := sw (U ∪ P) (fun σ => ∀ x ∈ U ∪ P, σ x = φ x) x (φ x) hc'
          (fun σ τ h hσ z hz => (h z hz).symm.trans (hσ z hz)) xS xT
        rw [prod_insert hx, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ m0, mul_comm]
        refine le_trans (mul_le_mul_of_nonneg_left (Pr_mono hu fun σ _ h => ?_) m0.le) (b.trans a)
        exact ⟨fun z hz => h z (union_subset_union_left (subset_insert _ _) hz),
          h x (mem_union_left _ (mem_insert_self _ _))⟩
    intro hT
    have eq : T.filter (· ∉ S) ∪ T.filter (· ∈ S) = T := by
      ext z; simp only [mem_union, mem_filter]; tauto
    have := step (T.filter (· ∉ S)) (fun x hx => (mem_filter.mp hx).2) (T.filter (· ∈ S))
      (fun x hx => (mem_filter.mp hx).2) (by rw [eq]; exact hT)
    rw [eq] at this
    refine this.trans_eq ?_
    rw [prod_ite, mul_comm]

end

end SpanningCube
end Mod_SpanningCubePlacement

-- === SpanningCubeScores.lean ===
section Mod_SpanningCubeScores

/-! # Comparison with independent labels

The labels around well separated words are compared with independent uniform
labels. The resulting bounds are averaged over the sampled columns and are
concentrated.

This follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 8.
-/

open scoped Classical
open Finset Real

namespace SpanningCube

variable {n : ℕ} {I : Type} [Fintype I] (R : W n → W n → Prop)

/-- Independent uniform labels around one word. -/
def star (n : ℕ) : (Option (Fin n) → W n) → ℝ := law fun _ => unif univ

lemma star_weight : Weight (star n) := law_weight fun _ => unif_weight univ_nonempty

/-- An upper bound for the chance of an event around one word. -/
def rate (G : ℝ) (A : (Option (Fin n) → W n) → Prop) (J : Finset I) (V : I → W n) : ℝ :=
  min 1 (G * Pr (star n) fun g => A g ∧ ∀ u ∈ J, V u ∈ supp R g)

variable {R}

omit [Fintype I] in
lemma rate_nonneg {G : ℝ} (hG : 0 ≤ G) (A : (Option (Fin n) → W n) → Prop) (J : Finset I)
    (V : I → W n) : 0 ≤ rate R G A J V :=
  le_min zero_le_one (mul_nonneg hG (Pr_nonneg star_weight _))

omit [Fintype I] in
lemma rate_depends (G : ℝ) (A : (Option (Fin n) → W n) → Prop) (J : Finset I) :
    DependsOn (rate R G A J) (J : Set I) := by
  intro V V' h
  have (g : Option (Fin n) → W n) : (∀ u ∈ J, V u ∈ supp R g) ↔ ∀ u ∈ J, V' u ∈ supp R g :=
    forall₂_congr fun u hu => by rw [h u (mem_coe.mpr hu)]
  simp only [rate, this]

section samples
variable {q : I → W n → ℝ} (hq : ∀ a, Weight (q a)) {c : ℝ} {J : Finset I}
  (hc : ∀ a ∈ J, ∀ v, q a v ≤ c / 2 ^ n)
include hq hc

omit hq [Fintype I] in
private lemma hit_one {a : I} (ha : a ∈ J) (T : Finset (W n)) :
    Pr (q a) (fun v => v ∈ T) ≤ c * (#T / 2 ^ n) := by
  calc
    _ ≤ ∑ v, c / 2 ^ n * ind (v ∈ T) := sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (hc a ha v) (ind_nonneg _)
    _ = _ := by rw [← mul_sum, sum_ind]; simp; ring

private lemma hit_mean {A : (Option (Fin n) → W n) → Prop} {T : Finset (W n)} {δ : ℝ}
    (hc0 : 0 ≤ c) (hδ : 0 ≤ δ) (hA : ∀ g, A g → (#(supp R g \ T) : ℝ) ≤ δ * 2 ^ n) {J' : Finset I}
    (hJ : J' ⊆ J) :
    E (law q) (fun V => Pr (star n) fun g => A g ∧ ∀ u ∈ J', V u ∈ supp R g \ T) ≤
      (c * δ) ^ #J' := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  simp only [Pr]
  rw [E_comm]
  refine (E_mono star_weight fun g => ?_).trans_eq (E_const star_weight _)
  by_cases h : A g
  swap
  · simp only [h, false_and, ind_neg not_false]
    rw [E_const (law_weight hq)]; positivity
  simp only [h, true_and, ind_forall]
  rw [E_coords hq J' fun _ v => ind (v ∈ supp R g \ T), ← prod_const]
  refine prod_mono (fun u _ => E_nonneg (hq u) fun _ => ind_nonneg _) fun u hu => ?_
  refine (hit_one hc (hJ hu) _).trans (mul_le_mul_of_nonneg_left ?_ hc0)
  rw [div_le_iff₀ m0]; exact hA g h

/-- Few common columns are unlikely to contain all samples. -/
lemma rate_small {G δ : ℝ} (hG : 0 ≤ G) (hc0 : 0 ≤ c) (hδ : 0 ≤ δ) :
    E (law q) (rate R G (fun g => (#(supp R g) : ℝ) < δ * 2 ^ n) J) ≤ G * (c * δ) ^ #J := by
  have := hit_mean (R := R) hq hc (A := fun g => (#(supp R g) : ℝ) < δ * 2 ^ n) (T := ∅) hc0 hδ
    (fun g h => by rw [sdiff_empty]; exact h.le) subset_rfl
  simp only [sdiff_empty] at this
  refine (E_mono (law_weight hq) fun V => min_le_right _ _).trans ?_
  rw [E_mul]
  exact mul_le_mul_of_nonneg_left this hG

/-- The mean bound for one covering test, from disjoint blocks of samples. -/
lemma rate_test {G δ α : ℝ} (hG : 0 ≤ G) (hc0 : 0 ≤ c) (hδ : 0 ≤ δ) {T : Finset (W n)}
    (hα : (#T : ℝ) ≤ α * 2 ^ n) {k s : ℕ} (B : Fin k → Finset I) (hB : ∀ j, B j ⊆ J ∧ #(B j) = s)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    E (law q) (rate R G (fun g => (#(supp R g \ T) : ℝ) < δ * 2 ^ n) J) ≤
      (s * (c * α)) ^ k + G * (k * (c * δ) ^ s) := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have hw := law_weight hq
  let A (g : Option (Fin n) → W n) : Prop := (#(supp R g \ T) : ℝ) < δ * 2 ^ n
  let h (j : Fin k) (V : I → W n) : ℝ := Pr (star n) fun g => A g ∧ ∀ u ∈ B j, V u ∈ supp R g \ T
  have h0 (j V) : 0 ≤ h j V := Pr_nonneg star_weight _
  have split (V : I → W n) : rate R G A J V ≤
      ∏ j, ind (∃ u ∈ B j, V u ∈ T) + G * ∑ j, h j V := by
    by_cases hh : ∀ j, ∃ u ∈ B j, V u ∈ T
    · have : ∏ j, ind (∃ u ∈ B j, V u ∈ T) = 1 := prod_eq_one fun j _ => ind_pos (hh j)
      rw [this]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right
        (mul_nonneg hG (sum_nonneg fun j _ => h0 j V)))
    · push Not at hh
      obtain ⟨j, hj⟩ := hh
      refine (min_le_right _ _).trans (le_trans ?_ (le_add_of_nonneg_left
        (prod_nonneg fun j _ => ind_nonneg _)))
      refine mul_le_mul_of_nonneg_left (le_trans (Pr_mono star_weight fun g _ hg =>
        ⟨hg.1, fun u hu => mem_sdiff.mpr ⟨hg.2 u ((hB j).1 hu), hj u hu⟩⟩)
        (single_le_sum (f := fun j => h j V) (fun j _ => h0 j V) (mem_univ j))) hG
  refine (E_mono hw split).trans ?_
  rw [E_add, E_mul, E_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hG)
  · rw [E_prod hq univ (fun j V => ind (∃ u ∈ B j, V u ∈ T)) (fun j => (B j : Set I))]
    · refine (prod_mono (fun j _ => E_nonneg hw fun _ => ind_nonneg _) fun j _ => ?_).trans_eq
        (by rw [prod_const, card_univ, Fintype.card_fin])
      refine (Pr_exists hw (B j) fun u V => V u ∈ T).trans ?_
      refine (sum_le_card_nsmul _ _ (c * α) fun u hu => ?_).trans_eq (by rw [(hB j).2, nsmul_eq_mul])
      rw [Pr, E_coord hq u fun v => ind (v ∈ T)]
      refine (hit_one hc ((hB j).1 hu) T).trans (mul_le_mul_of_nonneg_left ?_ hc0)
      rwa [div_le_iff₀ m0]
    · intro j _ V V' hV
      have : (∃ u ∈ B j, V u ∈ T) ↔ ∃ u ∈ B j, V' u ∈ T :=
        exists_congr fun u => and_congr_right fun hu => by rw [hV u (mem_coe.mpr hu)]
      simp only [this]
    · exact fun i _ j _ hij => disjoint_coe.mpr (hd i j hij)
  · refine (sum_le_card_nsmul _ _ ((c * δ) ^ s) fun j _ => ?_).trans_eq (by simp)
    rw [← (hB j).2]
    exact hit_mean hq hc hc0 hδ (fun g hg => le_of_lt hg) (hB j).1

end samples

omit [Fintype I] in
/-- Disjoint blocks of equal size. -/
lemma exists_blocks (k s : ℕ) : ∀ J : Finset I, k * s ≤ #J →
    ∃ B : Fin k → Finset I, (∀ j, B j ⊆ J ∧ #(B j) = s) ∧ ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  induction k with
  | zero => exact fun J _ => ⟨fun _ => ∅, fun j => j.elim0, fun j => j.elim0⟩
  | succ k ih =>
    intro J hJ
    rw [Nat.succ_mul] at hJ
    obtain ⟨B0, h0, c0⟩ := exists_subset_card_eq (by omega : s ≤ #J)
    obtain ⟨B, hB, hd⟩ := ih (J \ B0) (by rw [card_sdiff_of_subset h0]; omega)
    have hdis (j) : Disjoint B0 (B j) := (disjoint_sdiff.mono_right (hB j).1)
    refine ⟨Fin.cons B0 B, fun j => ?_, fun i j => ?_⟩
    · refine Fin.cases ⟨h0, c0⟩ (fun j => ?_) j
      exact ⟨(hB j).1.trans sdiff_subset, (hB j).2⟩
    · refine Fin.cases (Fin.cases (fun h => absurd rfl h) (fun j _ => hdis j) j) (fun i => ?_) i
      refine Fin.cases (fun _ => (hdis i).symm) (fun j h => hd i j fun e => h (by rw [e])) j

/-- Averages of functions of the windows are concentrated. -/
theorem Design.tail {D L : ℕ} (X : Design n D L I) {q : I → W n → ℝ} (hq : ∀ a, Weight (q a))
    (i K : ℕ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hd : (1 + (D : ℝ) ^ (7 + i) * ((25 / 26) ^ n * 2 ^ n)) * K ≤ Δ * 2 ^ n)
    (f : W n → (I → W n) → ℝ) (p : W n → ℝ) (h0 : ∀ y V, 0 ≤ f y V) (h1 : ∀ y V, f y V ≤ 1)
    (hf : ∀ y, DependsOn (f y) (X.J i y : Set I)) (hp : ∀ y, E (law q) (f y) ≤ p y) :
    Pr (law q) (fun V => ∑ y, p y + 2 * Δ * 2 ^ n ≤ ∑ y, f y V) ≤ exp (-(Δ * K)) := by
  have cW : (Fintype.card (W n) : ℝ) = 2 ^ n := by simp
  have hw := law_weight hq
  have := separated_tail (conf := fun y z => y = z ∨ ¬Disjoint (X.J i y) (X.J i z)) (X := f) hw p K Δ
    h0 h1 (fun y => (E_nonneg hw (h0 y)).trans (hp y)) (fun y => Or.inl rfl)
    (fun y z h => h.imp Eq.symm fun h h' => h h'.symm) hΔ (fun y => ?_) fun Y _ hY => ?_
  · simpa only [cW] using this
  · rw [cW]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg K)) hd
    have sub : ({z | y = z ∨ ¬Disjoint (X.J i y) (X.J i z)} : Finset (W n)) ⊆
        {y} ∪ (X.J i y).biUnion fun a => {z | a ∈ X.J i z} := by
      intro z hz
      rcases (mem_filter.mp hz).2 with rfl | h
      · exact mem_union_left _ (mem_singleton_self _)
      · obtain ⟨a, h1, h2⟩ := not_disjoint_iff.mp h
        exact mem_union_right _ (mem_biUnion.mpr ⟨a, h1, mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
    have c1 : (#{z | y = z ∨ ¬Disjoint (X.J i y) (X.J i z)} : ℝ) ≤
        1 + ∑ a ∈ X.J i y, (#{z | a ∈ X.J i z} : ℝ) := by
      exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
        (add_le_add (card_singleton y).le card_biUnion_le))
    refine le_trans (Nat.cast_le.mpr (card_le_card fun z hz => by
      simpa only [mem_filter, mem_univ, true_and] using hz)) (c1.trans ?_)
    refine add_le_add le_rfl ((sum_le_card_nsmul _ _ _ fun a _ => X.use_card i a).trans ?_)
    rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast X.J_card i y
  · rw [E_prod hq Y f (fun y => (X.J i y : Set I)) (fun y _ => hf y) fun y hy z hz hyz => ?_]
    · exact prod_mono (fun y _ => E_nonneg hw (h0 y)) fun y _ => hp y
    · have := hY y hy z hz hyz
      push Not at this
      exact disjoint_coe.mpr this.2

section compare
variable {w : Equiv.Perm (W n) → ℝ} (hw : Weight w) {r : W n → ℝ} {e : ℝ} (hr : ∀ x, 0 ≤ r x)
  (hj : ∀ (T : Finset (W n)) (φ : W n → W n), (#T : ℝ) ≤ e * 2 ^ n →
    Pr w (fun σ => ∀ x ∈ T, σ x = φ x) ≤ ∏ x ∈ T, r x)
  {G : W n → ℝ} (hG : ∀ y, ∏ o, (2 ^ n * r (ngb y o)) ≤ G y)
include hw hr hj hG

private lemma compare (Y : Finset (W n)) (hY : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → 2 < hammingDist y z)
    (hc : (#Y : ℝ) * (n + 1) ≤ e * 2 ^ n) (B : W n → (Option (Fin n) → W n) → Prop) :
    Pr w (fun σ => ∀ y ∈ Y, B y fun o => σ (ngb y o)) ≤ ∏ y ∈ Y, G y * Pr (star n) (B y) := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  let ε (k : Y × Option (Fin n)) : W n := ngb k.1 k.2
  have hε : Function.Injective ε := by
    rintro ⟨y, o⟩ ⟨z, o'⟩ h
    simp only [ε] at h
    have : y = z := by
      by_contra hn
      have a := hY y y.2 z z.2 fun h => hn (Subtype.ext h)
      have b := hammingDist_triangle (y : W n) (ngb y o) z
      have c := dist_ngb (y : W n) o
      have d := dist_ngb (z : W n) o'
      rw [← h, hammingDist_comm] at d
      omega
    subst this
    rw [ngb_injective _ h]
  have hu : Weight (law fun _ : Y × Option (Fin n) => unif (univ : Finset (W n))) :=
    law_weight fun _ => unif_weight univ_nonempty
  let P (φ : Y × Option (Fin n) → W n) : Prop := ∀ y : Y, B y fun o => φ (y, o)
  have one (φ : Y × Option (Fin n) → W n) :
      Pr w (fun σ => ∀ k, σ (ε k) = φ k) ≤ ∏ k, r (ε k) := by
    have c : (#(univ.image ε) : ℝ) ≤ e * 2 ^ n := by
      rw [card_image_of_injective _ hε, card_univ, Fintype.card_prod, Fintype.card_coe]
      simpa using hc
    have := hj (univ.image ε) (Function.extend ε φ id) c
    rw [prod_image fun a _ b _ h => hε h] at this
    refine le_trans (Pr_mono hw fun σ _ h x hx => ?_) this
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    rw [hε.extend_apply]; exact h k
  have expand (σ : Equiv.Perm (W n)) : ind (∀ y ∈ Y, B y fun o => σ (ngb y o)) =
      ∑ φ : Y × Option (Fin n) → W n, ind (∀ k, σ (ε k) = φ k) * ind (P φ) := by
    rw [sum_eq_single (fun k => σ (ε k))]
    · rw [ind_pos (fun _ => rfl), one_mul]
      exact congrArg ind (propext ⟨fun h y => h y y.2, fun h y hy => h ⟨y, hy⟩⟩)
    · intro φ _ hφ
      rw [ind_neg fun h => hφ (funext fun k => (h k).symm), zero_mul]
    · exact fun h => absurd (mem_univ _) h
  have law_eq (φ : Y × Option (Fin n) → W n) :
      ∏ k, r (ε k) = (∏ k, 2 ^ n * r (ε k)) * law (fun _ => unif univ) φ := by
    rw [law, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    simp only [unif, mem_univ, ite_true]
    simp; field_simp
  calc
    _ = ∑ φ : Y × Option (Fin n) → W n, Pr w (fun σ => ∀ k, σ (ε k) = φ k) * ind (P φ) := by
      rw [Pr]; simp only [expand]
      rw [E_sum]
      refine sum_congr rfl fun φ _ => ?_
      rw [Pr, mul_comm, ← E_mul]; simp only [mul_comm]
    _ ≤ ∑ φ : Y × Option (Fin n) → W n, (∏ k, r (ε k)) * ind (P φ) :=
      sum_le_sum fun φ _ => mul_le_mul_of_nonneg_right (one φ) (ind_nonneg _)
    _ = (∏ k, 2 ^ n * r (ε k)) * Pr (law fun _ => unif univ) P := by
      rw [Pr, E, mul_sum]
      exact sum_congr rfl fun φ _ => by rw [law_eq φ]; ring
    _ ≤ (∏ y : Y, G y) * ∏ y : Y, Pr (star n) (B y) := by
      refine mul_le_mul ?_ (le_of_eq ?_) (Pr_nonneg hu _)
        (prod_nonneg fun y _ => le_trans (prod_nonneg fun o _ => mul_nonneg m0.le (hr _)) (hG y))
      · rw [Fintype.prod_prod_type]
        exact prod_mono (fun y _ => prod_nonneg fun o _ => mul_nonneg m0.le (hr _)) fun y _ => hG y
      · have e1 (φ : Y × Option (Fin n) → W n) :
            ind (P φ) = ∏ y : Y, ind (B y fun o => φ (y, o)) := by
          rw [← ind_forall]; simp [P]
        rw [Pr]; simp only [e1]
        rw [E_prod (fun _ => unif_weight univ_nonempty) univ
          (fun (y : Y) (φ : Y × Option (Fin n) → W n) => ind (B y fun o => φ (y, o)))
          (fun y => {k | k.1 = y})]
        · refine prod_congr rfl fun y _ => ?_
          exact E_emb (fun _ => unif_weight univ_nonempty) (fun o => (y, o))
            (fun a b h => (Prod.mk.inj h).2) fun g => ind (B y g)
        · intro y _ φ φ' h
          have : (fun o => φ (y, o)) = fun o => φ' (y, o) := funext fun o => h (y, o) rfl
          simp only [this]
        · intro y _ z _ hyz
          rw [Set.disjoint_left]
          rintro k (rfl : k.1 = y) (h : k.1 = z)
          exact hyz h
    _ = _ := by
      rw [← prod_mul_distrib]
      exact prod_coe_sort Y fun y => G y * Pr (star n) (B y)

omit [Fintype I] in
/-- Events around well separated words are no more likely than independent rates. -/
theorem compare_rate (Y : Finset (W n)) (hY : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → 2 < hammingDist y z)
    (hc : (#Y : ℝ) * (n + 1) ≤ e * 2 ^ n) (A : W n → (Option (Fin n) → W n) → Prop)
    (J : W n → Finset I) (V : I → W n) (hV : ∀ σ, 0 < w σ → ∀ y, ∀ u ∈ J y, V u ∈ row R σ y) :
    Pr w (fun σ => ∀ y ∈ Y, A y fun o => σ (ngb y o)) ≤
      ∏ y ∈ Y, rate R (G y) (A y) (J y) V := by
  let B (y : W n) (g : Option (Fin n) → W n) : Prop := A y g ∧ ∀ u ∈ J y, V u ∈ supp R g
  let Y' := {y ∈ Y | G y * Pr (star n) (B y) < 1}
  have hs : Y' ⊆ Y := filter_subset _ _
  have a := compare hw hr hj hG Y' (fun y hy z hz => hY y (hs hy) z (hs hz))
    (le_trans (by gcongr) hc) B
  refine (Pr_mono hw fun σ hσ h y hy => ⟨h y (hs hy), hV σ hσ y⟩).trans (a.trans_eq ?_)
  rw [prod_filter]
  refine prod_congr rfl fun y _ => ?_
  split_ifs with h
  · exact (min_eq_right h.le).symm
  · exact (min_eq_left (not_lt.mp h)).symm

end compare
end SpanningCube
end Mod_SpanningCubeScores

-- === SpanningCubeSelect.lean ===
section Mod_SpanningCubeSelect

/-! # Selecting the sampled columns

One choice of columns satisfies all tests at every level. The columns of
level zero are drawn again after the heights of the words are fixed.

This follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 8.
-/

open scoped Classical
open Finset Real

namespace SpanningCube

variable {n D L K Q : ℕ} {η : ℝ} {I : Type} [Fintype I]

def dd (n D : ℕ) : ℝ := exp (-((n : ℝ) / D))
def qq (n D : ℕ) : ℝ := exp (-(10 * ((n : ℝ) / D)))
def del (n D : ℕ) : ℝ := exp (-(3 * ((n : ℝ) / D)))
def gam (n D i : ℕ) : ℝ := if i = 0 then exp ((n : ℝ) / D) else exp (4 * n * (D : ℝ) ^ i)

/-- The bound for the mean of one test at a level. -/
def lim (D i : ℕ) (α : ℝ) : ℝ := if i = 0 then α ^ 2 else ((D : ℝ) ^ 4 * D ^ (2 * i) * α) ^ 4

/-- The numerical conditions on the dimension. -/
structure Big (n D L K Q : ℕ) (η : ℝ) : Prop where
  hD : 10 ^ 24 ≤ D
  hL : D ^ L ≤ n
  hL' : n < D ^ (L + 1)
  hn : D ^ 2 ≤ n
  nd : (n : ℝ) ≤ exp ((n : ℝ) / D / 2)
  deg : (1 + (D : ℝ) ^ 7 * n * ((25 / 26) ^ n * 2 ^ n)) * K ≤ del n D * 2 ^ n
  tests : (2 : ℝ) ^ (n * ((n + 1) * Q)) * (n + 1) * exp (-(del n D * K)) ≤ 1 / 1000
  rows : ((n : ℝ) + 1) * 2 ^ n * exp (-(3 * n)) ≤ 1 / 1000
  ball : (K : ℝ) * (n + 1) ^ 2 ≤ del n D * 2 ^ n
  hQ : 1 ≤ Q * qq n D
  η0 : 0 ≤ η
  hη : (D : ℝ) ^ 8 * η ≤ 1 / (8 * D ^ 2)

def Small (R : W n → W n → Prop) (D : ℕ) (g : Option (Fin n) → W n) : Prop :=
  (#(supp R g) : ℝ) < dd n D * 2 ^ n

def Meets (R : W n → W n → Prop) (D : ℕ) (T : Finset (W n)) (g : Option (Fin n) → W n) : Prop :=
  (#(supp R g \ T) : ℝ) < qq n D * 2 ^ n

lemma gam_pos (n D i : ℕ) : 0 < gam n D i := by unfold gam; split_ifs <;> exact exp_pos _

namespace Big
variable (B : Big n D L K Q η)
include B

lemma D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast B.hD

lemma ratio : (D : ℝ) ≤ (n : ℝ) / D := by
  have := B.D1
  rw [le_div_iff₀ (by linarith), ← sq]; exact_mod_cast B.hn

lemma pow_le {i : ℕ} (hi : i ≤ L) : (D : ℝ) ^ i ≤ n := by
  exact_mod_cast (Nat.pow_le_pow_right (by have := B.hD; omega) hi).trans B.hL

lemma n_eq : (n : ℝ) = D * ((n : ℝ) / D) := by
  have := B.D1
  field_simp

lemma n_big : (10 : ℝ) ^ 24 ≤ n := by
  have := B.D1; have := B.ratio; have e := B.n_eq
  rw [e]; nlinarith

lemma Qpos : 1 ≤ Q := by
  rcases Nat.eq_zero_or_pos Q with h | h
  · have := B.hQ; rw [h] at this; norm_num at this
  · exact h

lemma del_small : del n D ≤ 1 / (16 * (D : ℝ) ^ 2) := by
  have := B.D1
  rw [del, exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have a : (D : ℝ) ≤ exp ((n : ℝ) / D) := by linarith [B.ratio, add_one_le_exp ((n : ℝ) / D)]
  calc
    16 * (D : ℝ) ^ 2 ≤ D * D ^ 2 := by gcongr; linarith
    _ = (D : ℝ) ^ 3 := by ring
    _ ≤ exp ((n : ℝ) / D) ^ 3 := by gcongr
    _ = _ := by rw [← exp_nat_mul]; norm_num

lemma gam_le (i : ℕ) : gam n D i ≤ exp (4 * n * (D : ℝ) ^ i) := by
  unfold gam; split_ifs with h
  · subst h
    refine exp_le_exp.mpr ?_
    have := B.D1; have := B.n_big
    rw [pow_zero, mul_one]
    exact (div_le_self (by linarith) (by linarith)).trans (by linarith)
  · exact le_rfl

section means
variable (X : Design n D L I) {R : W n → W n → Prop} {q : I → W n → ℝ} (hq : ∀ a, Weight (q a))
  {i : ℕ} (hi : i ≤ L) (hc : ∀ a, X.lev a = i → ∀ v, q a v ≤ (D : ℝ) ^ i / 2 ^ n)
include hq hi hc

lemma mean_small {y : W n} (hy : X.l y ≤ i) :
    E (law q) (rate R (gam n D i) (Small R D) (X.F i y)) ≤ exp (-(6 * n)) := by
  have D1 := B.D1; have n1 := B.n_big
  have t1 : (1 : ℝ) ≤ (D : ℝ) ^ i := one_le_pow₀ (by linarith)
  have d0 : 0 ≤ dd n D := (exp_pos _).le
  refine (rate_small hq (fun a ha v => hc a (X.lev_F i y a ha) v) (gam_pos _ _ _).le (by positivity)
    d0).trans ?_
  have a : (D : ℝ) ^ i * dd n D ≤ exp (-((n : ℝ) / D / 2)) := by
    calc
      _ ≤ exp ((n : ℝ) / D / 2) * exp (-((n : ℝ) / D)) :=
        mul_le_mul_of_nonneg_right ((B.pow_le hi).trans B.nd) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  calc
    _ ≤ exp (4 * n * (D : ℝ) ^ i) * exp (-((n : ℝ) / D / 2)) ^ #(X.F i y) := by
      gcongr; exact B.gam_le i
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add]
      refine exp_le_exp.mpr ?_
      have c := X.F_card i hi y hy
      have e := B.n_eq; have b := B.ratio
      set β := (n : ℝ) / D
      have b0 : 0 < β := by linarith
      have h : 4 * (D : ℝ) ^ 4 * D ^ i * (β / 2) ≤ #(X.F i y) * (β / 2) := by gcongr
      have h2 : 4 * (D : ℝ) ^ 4 * D ^ i * (β / 2) = 2 * D ^ 3 * (n * D ^ i) := by rw [e]; ring
      have h3 : (n : ℝ) ≤ n * D ^ i := le_mul_of_one_le_right (by linarith) t1
      have h4 : (5 : ℝ) ≤ D ^ 3 :=
        le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ D) (by norm_num))
      have h5 : 5 * (n * (D : ℝ) ^ i) ≤ D ^ 3 * (n * D ^ i) := by gcongr
      nlinarith

lemma mean_test (T : Finset (W n)) {y : W n} (hy : X.l y ≤ i) :
    E (law q) (rate R (gam n D i) (Meets R D T) (X.F i y)) ≤
      lim D i (#T / 2 ^ n) + del n D := by
  have D1 := B.D1; have n1 := B.n_big; have b := B.ratio
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have t1 : (1 : ℝ) ≤ (D : ℝ) ^ i := one_le_pow₀ (by linarith)
  have q0 : 0 ≤ qq n D := (exp_pos _).le
  have e2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hα : (#T : ℝ) ≤ #T / 2 ^ n * 2 ^ n := (div_mul_cancel₀ _ m0.ne').ge
  have c := X.F_card i hi y hy
  have hc' : ∀ a ∈ X.F i y, ∀ v, q a v ≤ (D : ℝ) ^ i / 2 ^ n :=
    fun a ha v => hc a (X.lev_F i y a ha) v
  have D4 : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ (by linarith)
  by_cases h0 : i = 0
  · subst h0
    have c2 : 2 * 1 ≤ #(X.F 0 y) := by
      have : (2 : ℝ) ≤ #(X.F 0 y) := by rw [pow_zero, mul_one] at c; linarith
      exact_mod_cast this
    obtain ⟨F, hF, hd⟩ := exists_blocks 2 1 _ c2
    refine (rate_test hq hc' (gam_pos _ _ _).le (by positivity) q0 hα F hF hd).trans ?_
    simp only [lim, gam, ite_true, pow_zero, Nat.cast_one, one_mul, pow_one, Nat.cast_ofNat]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ exp ((n : ℝ) / D) * (exp 1 * qq n D) := by gcongr
      _ ≤ _ := by
        rw [qq, del, ← exp_add, ← exp_add]
        exact exp_le_exp.mpr (by linarith)
  · have c4 : 4 * (D ^ 4 * D ^ i) ≤ #(X.F i y) := by
      rw [← mul_assoc]; exact_mod_cast c
    obtain ⟨F, hF, hd⟩ := exists_blocks 4 _ _ c4
    refine (rate_test hq hc' (gam_pos _ _ _).le (by positivity) q0 hα F hF hd).trans ?_
    refine add_le_add (le_of_eq ?_) ?_
    · rw [lim, if_neg h0]; push_cast; ring
    have a : (D : ℝ) ^ i * qq n D ≤ exp (-(9 * ((n : ℝ) / D))) := by
      calc
        _ ≤ exp ((n : ℝ) / D / 2) * exp (-(10 * ((n : ℝ) / D))) :=
          mul_le_mul_of_nonneg_right ((B.pow_le hi).trans B.nd) (exp_pos _).le
        _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have e4 : ((4 : ℕ) : ℝ) ≤ exp 2 := by
      have : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      rw [this]; push_cast; nlinarith
    calc
      _ ≤ exp (4 * n * (D : ℝ) ^ i) *
          (exp 2 * exp (-(9 * ((n : ℝ) / D))) ^ (D ^ 4 * D ^ i)) := by
        gcongr; exact B.gam_le i
      _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_add, ← exp_add, del]
        refine exp_le_exp.mpr ?_
        have e := B.n_eq
        push_cast
        have h1 : (D : ℝ) ^ 4 * D ^ i * -(9 * ((n : ℝ) / D)) = -(9 * D ^ 3 * (n * D ^ i)) := by
          field_simp
        rw [h1]
        have h2 : (n : ℝ) ≤ n * D ^ i := le_mul_of_one_le_right (by linarith) t1
        have h3 : (n : ℝ) / D ≤ n := div_le_self (by linarith) (by linarith)
        have h4 : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ (by linarith)
        have h5 : 1 * (n * (D : ℝ) ^ i) ≤ D ^ 3 * (n * D ^ i) := by gcongr
        nlinarith

end means

lemma level_deg {i : ℕ} (hi : i ≤ L) :
    (1 + (D : ℝ) ^ (7 + i) * ((25 / 26) ^ n * 2 ^ n)) * K ≤ del n D * 2 ^ n := by
  refine le_trans ?_ B.deg
  have := B.pow_le hi
  rw [pow_add]
  gcongr

end Big

/-- The requirements on the samples at one level. -/
def Fine (X : Design n D L I) (R : W n → W n → Prop) (Q i : ℕ) (Y : Finset (W n))
    (V : I → W n) : Prop :=
  (∀ y, X.l y ≤ i → rate R (gam n D i) (Small R D) (X.F i y) V ≤ exp (-(3 * n))) ∧
  (∀ T : Fin Q → Option (Fin n) → W n,
    ∑ y ∈ Y, rate R (gam n D i) (Meets R D (cover R T)) (X.F i y) V ≤
      #Y * lim D i (#(cover R T) / 2 ^ n) + 3 * del n D * 2 ^ n) ∧
  (i ≤ 1 → ∀ a, (#{x | ∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V u)} : ℝ) ≤
    1 / (2 * (D : ℝ) ^ 2) * 2 ^ n)

lemma fine_congr {X : Design n D L I} {R : W n → W n → Prop} {i : ℕ} {Y : Finset (W n)}
    {V V' : I → W n} (h : ∀ a, X.lev a = i → V a = V' a) (hF : Fine X R Q i Y V) :
    Fine X R Q i Y V' := by
  have r (A : (Option (Fin n) → W n) → Prop) (y : W n) :
      rate R (gam n D i) A (X.F i y) V = rate R (gam n D i) A (X.F i y) V' :=
    rate_depends _ _ _ fun a ha => h a (X.lev_F i y a (mem_coe.mp ha))
  have s (a x : W n) : (∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V u)) ↔
      ∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V' u) :=
    exists_congr fun u => and_congr_right fun _ => and_congr_right fun hu => by rw [h u hu]
  simpa only [Fine, r, s] using hF

/-- Samples satisfy the requirements at one level with high probability. -/
theorem fine_prob (B : Big n D L K Q η) (X : Design n D L I) {R : W n → W n → Prop}
    (hR : ∀ a, (#{v | ¬R a v} : ℝ) ≤ η * 2 ^ n) {q : I → W n → ℝ} (hq : ∀ a, Weight (q a))
    {i : ℕ} (hi : i ≤ L) (hc : ∀ a, X.lev a = i → ∀ v, q a v ≤ (D : ℝ) ^ i / 2 ^ n)
    {Y : Finset (W n)} (hY : ∀ y ∈ Y, X.l y ≤ i) :
    (n + 1) * Pr (law q) (fun V => ¬Fine X R Q i Y V) ≤ 3 / 1000 := by
  have D1 := B.D1
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have hw := law_weight hq
  have G0 := (gam_pos n D i).le
  have Δ0 : 0 < del n D := exp_pos _
  let e := exp (-(del n D * K))
  have e0 : 0 < e := exp_pos _
  have p1 : Pr (law q) (fun V => ∃ y, X.l y ≤ i ∧
      exp (-(3 * n)) ≤ rate R (gam n D i) (Small R D) (X.F i y) V) ≤ 2 ^ n * exp (-(3 * n)) := by
    have := Pr_exists_le hw (fun y V => X.l y ≤ i ∧
      exp (-(3 * n)) ≤ rate R (gam n D i) (Small R D) (X.F i y) V) (c := exp (-(3 * n)))
      fun y => ?_
    · simpa using this
    · by_cases hy : X.l y ≤ i
      swap
      · refine (Pr_mono hw (B := fun _ => False) fun V _ hV => hy hV.1).trans ?_
        rw [Pr]; simp only [ind_neg not_false]
        rw [E_const hw]; exact (exp_pos _).le
      refine (Pr_mono hw fun V _ hV => hV.2).trans
        (markov' hw (fun V => rate_nonneg G0 _ _ V) (exp_pos _) ?_)
      refine (B.mean_small X hq hi hc hy).trans_eq ?_
      rw [← exp_add]; congr 1; ring
  have p2 : Pr (law q) (fun V => ∃ T : Fin Q → Option (Fin n) → W n,
      #Y * lim D i (#(cover R T) / 2 ^ n) + 3 * del n D * 2 ^ n ≤
        ∑ y ∈ Y, rate R (gam n D i) (Meets R D (cover R T)) (X.F i y) V) ≤
      2 ^ (n * ((n + 1) * Q)) * e := by
    have := Pr_exists_le hw (fun (T : Fin Q → Option (Fin n) → W n) V =>
      #Y * lim D i (#(cover R T) / 2 ^ n) + 3 * del n D * 2 ^ n ≤
        ∑ y ∈ Y, rate R (gam n D i) (Meets R D (cover R T)) (X.F i y) V) (c := e) fun T => ?_
    · refine this.trans_eq ?_
      congr 1
      simp [← pow_mul, mul_assoc]
    · set α := (#(cover R T) : ℝ) / 2 ^ n
      have := X.tail hq i K Δ0 (B.level_deg hi)
        (fun y V => if y ∈ Y then rate R (gam n D i) (Meets R D (cover R T)) (X.F i y) V else 0)
        (fun y => if y ∈ Y then lim D i α + del n D else 0)
        (fun y V => by split_ifs; exacts [rate_nonneg G0 _ _ V, le_rfl])
        (fun y V => by split_ifs; exacts [min_le_left _ _, zero_le_one])
        (fun y V V' h => by
          split_ifs
          · exact rate_depends _ _ _ fun a ha => h a (X.F_sub i y ha)
          · rfl)
        (fun y => by
          by_cases hy : y ∈ Y
          · simp only [hy, ite_true]; exact B.mean_test X hq hi hc _ (hY y hy)
          · simp only [hy, ite_false]; exact (E_const hw 0).le)
      refine (Pr_mono hw fun V _ hV => ?_).trans this
      simp only [sum_ite_mem, univ_inter]
      refine le_trans ?_ hV
      rw [sum_const, nsmul_eq_mul]
      have : (#Y : ℝ) ≤ 2 ^ n := by
        have := card_le_univ Y
        have := (Nat.cast_le (α := ℝ)).mpr this
        simpa using this
      have : (#Y : ℝ) * del n D ≤ 2 ^ n * del n D := by gcongr
      linarith
  have p3 : Pr (law q) (fun V => i ≤ 1 ∧ ∃ a, 1 / (2 * (D : ℝ) ^ 2) * 2 ^ n ≤
      (#{x | ∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V u)} : ℝ)) ≤ 2 ^ (n * ((n + 1) * Q)) * e := by
    by_cases h1 : i ≤ 1
    swap
    · refine (Pr_mono hw (B := fun _ => False) fun V _ hV => h1 hV.1).trans ?_
      rw [Pr]; simp only [ind_neg not_false]
      rw [E_const hw]; positivity
    refine (Pr_mono hw fun V _ hV => hV.2).trans ?_
    have := Pr_exists_le hw (fun a V => 1 / (2 * (D : ℝ) ^ 2) * 2 ^ n ≤
      (#{x | ∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V u)} : ℝ)) (c := e) fun a => ?_
    · refine this.trans ?_
      have : (Fintype.card (W n) : ℝ) = 2 ^ n := by simp
      rw [this]
      gcongr
      · norm_num
      · have := B.Qpos
        nlinarith [Nat.zero_le n, Nat.mul_le_mul (Nat.le_add_left 1 n) this]
    · have := X.tail hq 0 K Δ0 (B.level_deg (Nat.zero_le L))
        (fun x V => ind (∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V u))) (fun _ => (D : ℝ) ^ 8 * η)
        (fun x V => ind_nonneg _) (fun x V => ind_le_one _)
        (fun x V V' h => by
          have : (∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V u)) ↔
              ∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V' u) :=
            exists_congr fun u => and_congr_right fun hu => by rw [h u (mem_coe.mpr hu)]
          simp only [this])
        (fun x => by
          refine (Pr_exists hw (X.J 0 x) fun u V => X.lev u = i ∧ ¬R a (V u)).trans ?_
          refine (sum_le_card_nsmul _ _ (D * η) fun u _ => ?_).trans ?_
          · by_cases hu : X.lev u = i
            swap
            · refine (Pr_mono hw (B := fun _ => False) fun V _ hV => hu hV.1).trans ?_
              rw [Pr]; simp only [ind_neg not_false]
              rw [E_const hw]; exact mul_nonneg (Nat.cast_nonneg _) B.η0
            simp only [hu, true_and]
            rw [Pr, E_coord hq u fun v => ind (¬R a v)]
            calc
              _ ≤ ∑ v, (D : ℝ) ^ i / 2 ^ n * ind (¬R a v) := sum_le_sum fun v _ =>
                mul_le_mul_of_nonneg_right (hc u hu v) (ind_nonneg _)
              _ = (D : ℝ) ^ i * (#{v | ¬R a v} / 2 ^ n) := by
                rw [← mul_sum, sum_ind]; ring
              _ ≤ D * η := by
                have a1 : (D : ℝ) ^ i ≤ D := (pow_le_pow_right₀ (by linarith) h1).trans_eq (pow_one _)
                have a2 : (#{v | ¬R a v} : ℝ) / 2 ^ n ≤ η := (div_le_iff₀ m0).mpr (hR a)
                gcongr
          · have a1 : (#(X.J 0 x) : ℝ) ≤ D ^ 7 := by exact_mod_cast X.J_card 0 x
            rw [nsmul_eq_mul]
            have := mul_nonneg (by linarith : (0 : ℝ) ≤ D) B.η0
            calc _ ≤ (D : ℝ) ^ 7 * (D * η) := by gcongr
              _ = _ := by ring)
      refine (Pr_mono hw fun V _ hV => ?_).trans this
      rw [sum_ind, sum_const, nsmul_eq_mul]
      refine le_trans ?_ hV
      have a1 := B.hη
      have a2 := B.del_small
      have a3 : ((#(univ : Finset (W n)) : ℕ) : ℝ) = 2 ^ n := by simp
      rw [a3]
      have a4 : (D : ℝ) ^ 8 * η + 2 * del n D ≤ 1 / (2 * D ^ 2) := by
        have : 1 / (8 * (D : ℝ) ^ 2) + 2 * (1 / (16 * D ^ 2)) ≤ 1 / (2 * D ^ 2) := by
          have : (0 : ℝ) < D ^ 2 := by positivity
          field_simp; norm_num
        linarith
      calc _ = ((D : ℝ) ^ 8 * η + 2 * del n D) * 2 ^ n := by ring
        _ ≤ _ := by gcongr
  have tot : Pr (law q) (fun V => ¬Fine X R Q i Y V) ≤
      2 ^ n * exp (-(3 * n)) + (2 ^ (n * ((n + 1) * Q)) * e + 2 ^ (n * ((n + 1) * Q)) * e) := by
    refine le_trans (Pr_mono hw fun V _ hV => ?_) ((Pr_or hw _ _).trans (add_le_add p1
      ((Pr_or hw _ _).trans (add_le_add p2 p3))))
    by_contra hn
    push Not at hn
    exact hV ⟨fun y hy => (hn.1 y hy).le, fun T => (hn.2.1 T).le, fun h a => (hn.2.2 h a).le⟩
  have r1 := B.rows
  have r2 := B.tests
  calc
    _ ≤ (n + 1) * (2 ^ n * exp (-(3 * n)) +
        (2 ^ (n * ((n + 1) * Q)) * e + 2 ^ (n * ((n + 1) * Q)) * e)) := by gcongr
    _ = (n + 1) * 2 ^ n * exp (-(3 * n)) + 2 * (2 ^ (n * ((n + 1) * Q)) * (n + 1) * e) := by ring
    _ ≤ _ := by simp only [e]; linarith

/-- One choice of samples satisfies every requirement. -/
theorem exists_samples (B : Big n D L K Q η) (X : Design n D L I) {R : W n → W n → Prop}
    (hR : ∀ a, (#{v | ¬R a v} : ℝ) ≤ η * 2 ^ n) (c : Columns R D L) :
    ∃ V : I → W n, X.Calm R V ∧ (∀ i, 1 ≤ i → i ≤ L → Fine X R Q i {y | X.l y ≤ i} V) ∧
      Fine X R Q 0 {y | X.height R V y = 0} V := by
  have D1 := B.D1
  have n1 := B.n_big
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  let q (a : I) : W n → ℝ := unif (c.S (X.lev a))
  have cp (a) : (0 : ℝ) < #(c.S (X.lev a)) :=
    (mul_pos (exp_pos _) m0).trans_le (c.card _ (X.lev_le a))
  have hq (a) : Weight (q a) := unif_weight (card_pos.mp (by exact_mod_cast cp a))
  have hw := law_weight hq
  have dens (i : ℕ) (a : I) (ha : X.lev a = i) (v : W n) : q a v ≤ (D : ℝ) ^ i / 2 ^ n := by
    simp only [q, unif]
    split_ifs
    swap
    · positivity
    have c1 := c.card _ (X.lev_le a)
    rw [ha] at c1 ⊢
    have e1 : exp (10 * i) ≤ (D : ℝ) ^ i := by
      have : exp (10 * (i : ℝ)) = exp 10 ^ i := by rw [← exp_nat_mul]; congr 1; ring
      rw [this]
      gcongr
      have : exp (10 : ℝ) = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      calc exp 1 ^ 10 ≤ (3 : ℝ) ^ 10 := by
            gcongr; exact exp_one_lt_three.le
        _ ≤ _ := by norm_num at D1 ⊢; linarith
    rw [inv_le_comm₀ (by have := cp a; rwa [ha] at this) (by positivity), inv_div]
    refine le_trans ?_ c1
    rw [exp_neg, div_eq_inv_mul]
    gcongr
  have stage1 : Pr (law q) (fun V => ¬X.Calm R V ∨
      ∃ i ∈ range (L + 1), ¬Fine X R Q i {y | X.l y ≤ i} V) < 1 := by
    refine (Pr_or hw _ _).trans_lt ?_
    have a := X.calm_prob B.hD c
    have b : Pr (law q) (fun V => ∃ i ∈ range (L + 1), ¬Fine X R Q i {y | X.l y ≤ i} V) ≤
        3 / 1000 := by
      refine (Pr_exists hw _ _).trans ?_
      have each (i) (hi : i ∈ range (L + 1)) :
          Pr (law q) (fun V => ¬Fine X R Q i {y | X.l y ≤ i} V) ≤ 3 / 1000 / (n + 1) := by
        rw [le_div_iff₀' (by positivity)]
        exact fine_prob B X hR hq (Nat.lt_succ_iff.mp (mem_range.mp hi)) (dens i)
          fun y hy => (mem_filter.mp hy).2
      refine (sum_le_card_nsmul _ _ _ each).trans ?_
      rw [card_range, nsmul_eq_mul]
      have hLn : L ≤ n := (Nat.lt_pow_self (by have := B.hD; omega)).le.trans B.hL
      have : ((L + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hLn
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨V, _, hV⟩ := exists_good hw stage1
  push Not at hV
  obtain ⟨hC, hF⟩ := hV
  let q' (a : I) : W n → ℝ := if X.lev a = 0 then unif univ else unif {V a}
  have hq' (a) : Weight (q' a) := by
    simp only [q']; split_ifs
    exacts [unif_weight univ_nonempty, unif_weight (singleton_nonempty _)]
  have stage2 := fine_prob (Q := Q) B X hR hq' (Nat.zero_le L) (fun a ha v => by
    simp [q', ha, unif]) (Y := {y | X.height R V y = 0}) fun y hy =>
      (X.l_le_height R V y).trans (mem_filter.mp hy).2.le
  obtain ⟨V', hV', hF0⟩ := exists_good (law_weight hq') (A := fun V' =>
    ¬Fine X R Q 0 {y | X.height R V y = 0} V') (by
      have := Pr_nonneg (law_weight hq') fun V' => ¬Fine X R Q 0 {y | X.height R V y = 0} V'
      nlinarith)
  have same (a : I) (ha : 1 ≤ X.lev a) : V a = V' a := by
    have := law_pos hq' hV' a
    simp only [q', show X.lev a ≠ 0 by omega, ite_false] at this
    exact (mem_singleton.mp (unif_pos this)).symm
  refine ⟨V', X.calm_congr R V same hC, fun i h1 hi => ?_, ?_⟩
  · exact fine_congr (fun a ha => same a (by omega)) (hF i (mem_range.mpr (by omega)))
  · rw [← X.height_congr R V same]; exact not_not.mp hF0

end SpanningCube
end Mod_SpanningCubeSelect

-- === SpanningCubeLevels.lean ===
section Mod_SpanningCubeLevels

/-! # Summing the test bounds over the levels

This follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 8.
-/

open scoped Classical
open Finset Real

namespace SpanningCube

variable {n D L K Q : ℕ} {η : ℝ} {I : Type} [Fintype I]

lemma lim_nonneg (D i : ℕ) (α : ℝ) : 0 ≤ lim D i α := by
  unfold lim; split_ifs <;> positivity

private lemma lim_min (hD : 10 ^ 24 ≤ D) (j : ℕ) (α : ℝ) :
    min (tau D (j + 1)) (lim D (j + 1) α) ≤ tau D j * α ^ 2 := by
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have key : tau D (j + 1) * ((D : ℝ) ^ 4 * D ^ (2 * (j + 1))) ^ 4 ≤ tau D j ^ 2 := by
    have a : ((D : ℝ) ^ 4 * D ^ (2 * (j + 1))) ^ 4 ≤ exp ((24 + 8 * j) * D) := by
      calc
        _ = (D : ℝ) ^ (24 + 8 * j) := by rw [← pow_add, ← pow_mul]; congr 1; ring
        _ ≤ exp D ^ (24 + 8 * j) := by gcongr; linarith [add_one_le_exp (D : ℝ)]
        _ = _ := by rw [← exp_nat_mul]; push_cast; rfl
    refine (mul_le_mul_of_nonneg_left a (exp_pos _).le).trans ?_
    simp only [tau]
    rw [← exp_nat_mul, ← exp_add]
    refine exp_le_exp.mpr ?_
    have b := succ_le_pow (D := D) (by omega) j
    have t1 : (1 : ℝ) ≤ D ^ j := one_le_pow₀ (by linarith)
    rw [pow_succ]; push_cast
    have c : (24 + 8 * (j : ℝ)) * D ≤ 24 * D ^ j * D := by gcongr; linarith
    have d : 4 * (D : ℝ) ^ j ≤ D ^ j * D := by nlinarith
    linarith
  by_contra hn
  obtain ⟨h1, h2⟩ := lt_min_iff.mp (not_le.mp hn)
  have z : 0 ≤ tau D j * α ^ 2 := mul_nonneg (exp_pos _).le (sq_nonneg _)
  have := mul_lt_mul'' h1 h2 z z
  rw [lim, if_neg (Nat.succ_ne_zero j), mul_pow _ α] at this
  have k := mul_le_mul_of_nonneg_right key (by positivity : 0 ≤ α ^ 4)
  nlinarith

/-- The selected bounds of one test add up to less than its covered fraction. -/
theorem sum_levels (B : Big n D L K Q η) (X : Design n D L I) {R : W n → W n → Prop} {V : I → W n}
    (hC : X.Calm R V) (hF : ∀ i, 1 ≤ i → i ≤ L → Fine X R Q i {y | X.l y ≤ i} V)
    (hF0 : Fine X R Q 0 {y | X.height R V y = 0} V) (T : Fin Q → Option (Fin n) → W n)
    (h1 : dd n D * 2 ^ n ≤ #(cover R T)) (h2 : (#(cover R T) : ℝ) ≤ 2 ^ n - dd n D * 2 ^ n) :
    ∑ y, rate R (gam n D (X.height R V y)) (Meets R D (cover R T)) (X.F (X.height R V y) y) V +
      2 * del n D * 2 ^ n ≤ #(cover R T) := by
  have D1 := B.D1
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have n1 := B.n_big
  have top := xi_top (n := n) B.hD B.hL' (by have := B.hn; have := B.hD; nlinarith)
  let h := X.height R V
  let r (y : W n) : ℝ := rate R (gam n D (h y)) (Meets R D (cover R T)) (X.F (h y) y) V
  have r1 (y) : r y ≤ 1 := min_le_left _ _
  have rl (i : ℕ) (y : W n) : 0 ≤ rate R (gam n D i) (Meets R D (cover R T)) (X.F i y) V :=
    rate_nonneg (gam_pos _ _ _).le _ _ _
  set α : ℝ := #(cover R T) / 2 ^ n
  have hα : (#(cover R T) : ℝ) = α * 2 ^ n := (div_mul_cancel₀ _ m0.ne').symm
  rw [hα] at h1 h2 ⊢
  have h1 : dd n D ≤ α := le_of_mul_le_mul_right h1 m0
  have h2 : α ≤ 1 - dd n D := le_of_mul_le_mul_right (by linarith) m0
  have d0 : 0 < dd n D := exp_pos _
  have dD : dd n D * D ≤ 1 := by
    have : (D : ℝ) ≤ exp ((n : ℝ) / D) := by linarith [B.ratio, add_one_le_exp ((n : ℝ) / D)]
    calc _ ≤ dd n D * exp ((n : ℝ) / D) := by gcongr
      _ = 1 := by rw [dd, ← exp_add]; simp
  have ds : dd n D ≤ 1 / 1000 := by
    have : dd n D * 1000 ≤ dd n D * D := by gcongr; linarith
    linarith
  have d3 : del n D = dd n D ^ 3 := by rw [del, dd, ← exp_nat_mul]; congr 1; push_cast; ring
  have dn : n * dd n D ≤ 1 := by
    have a : (n : ℝ) ≤ exp ((n : ℝ) / D) := B.nd.trans (exp_le_exp.mpr (by linarith [B.ratio]))
    calc _ ≤ exp ((n : ℝ) / D) * dd n D := by gcongr
      _ = 1 := by rw [dd, ← exp_add]; simp
  have α0 : 0 ≤ α := d0.le.trans h1
  let w : ℝ := #{y | h y = 0} / 2 ^ n
  have hw : (#{y | h y = 0} : ℝ) = w * 2 ^ n := (div_mul_cancel₀ _ m0.ne').symm
  have cW : ((#(univ : Finset (W n)) : ℕ) : ℝ) = 2 ^ n := by simp
  have split0 : (#{y | h y = 0} : ℝ) + #{y | ¬h y = 0} = 2 ^ n := by
    rw [← cW]; exact_mod_cast card_filter_add_card_filter_not (s := univ) fun y => h y = 0
  have w1 : 99 / 100 ≤ w := (le_div_iff₀ m0).mpr (X.zero_count B.hD hC)
  have g0 : ∑ y with h y = 0, r y ≤ (w * α ^ 2 + 3 * del n D) * 2 ^ n := by
    have a := hF0.2.1 T
    have e : ∑ y with h y = 0, r y = ∑ y with h y = 0,
        rate R (gam n D 0) (Meets R D (cover R T)) (X.F 0 y) V :=
      sum_congr rfl fun y hy => by simp only [r, (mem_filter.mp hy).2]
    rw [e]
    refine a.trans_eq ?_
    change (#{y | h y = 0} : ℝ) * _ + _ = _
    rw [hw, lim, if_pos rfl]; ring
  change ∑ y, r y + _ ≤ _
  by_cases hc : 1 / 4 ≤ α
  · rw [← sum_filter_add_sum_filter_not univ fun y => h y = 0]
    have a : ∑ y with ¬h y = 0, r y ≤ (1 - w) * 2 ^ n := by
      refine (sum_le_card_nsmul _ _ 1 fun y _ => r1 y).trans ?_
      rw [nsmul_eq_mul, mul_one]; linarith
    have b : w * α ^ 2 + 5 * del n D + (1 - w) ≤ α := by
      rw [d3]
      have c1 : 19 / 80 ≤ w * (1 + α) - 1 := by
        have : (99 / 100 : ℝ) * (5 / 4) ≤ w * (1 + α) :=
          mul_le_mul w1 (by linarith) (by norm_num) (by linarith)
        linarith
      have c2 : dd n D * (19 / 80) ≤ (1 - α) * (w * (1 + α) - 1) := by
        refine mul_le_mul (by linarith) c1 (by norm_num) (by linarith)
      have c3 : dd n D ^ 3 ≤ dd n D * (1 / 1000) := by
        rw [pow_succ']
        refine mul_le_mul_of_nonneg_left ?_ d0.le
        calc dd n D ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ d0.le ds 2
          _ ≤ _ := by norm_num
      have c4 : α - (w * α ^ 2 + (1 - w)) = (1 - α) * (w * (1 + α) - 1) := by ring
      linarith
    calc
      _ ≤ (w * α ^ 2 + 3 * del n D) * 2 ^ n + (1 - w) * 2 ^ n + 2 * del n D * 2 ^ n := by gcongr
      _ = (w * α ^ 2 + 5 * del n D + (1 - w)) * 2 ^ n := by ring
      _ ≤ _ := by gcongr
  · have hc := (not_le.mp hc).le
    have fib : ∑ y, r y = ∑ i ∈ range L, ∑ y with h y = i + 1, r y + ∑ y with h y = 0, r y := by
      rw [← sum_range_succ' (fun i => ∑ y with h y = i, r y)]
      exact (sum_fiberwise_of_maps_to (fun y _ =>
        mem_range.mpr (Nat.lt_succ_of_le (X.height_le hC top y))) r).symm
    have each (i) (hi : i ∈ range L) : ∑ y with h y = i + 1, r y ≤
        (tau D i * α ^ 2 + 3 * del n D) * 2 ^ n := by
      have a1 : ∑ y with h y = i + 1, r y ≤ tau D (i + 1) * 2 ^ n := by
        refine (sum_le_card_nsmul _ _ 1 fun y _ => r1 y).trans ?_
        rw [nsmul_eq_mul, mul_one]
        refine le_trans ?_ (X.height_count B.hD hC (Nat.succ_pos i))
        exact Nat.cast_le.mpr (card_le_card fun y hy =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.ge⟩)
      have a2 : ∑ y with h y = i + 1, r y ≤ (lim D (i + 1) α + 3 * del n D) * 2 ^ n := by
        have a := (hF (i + 1) (Nat.succ_pos i) (mem_range.mp hi)).2.1 T
        calc
          _ = ∑ y with h y = i + 1, rate R (gam n D (i + 1)) (Meets R D (cover R T))
              (X.F (i + 1) y) V := sum_congr rfl fun y hy => by simp only [r, (mem_filter.mp hy).2]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun y hy => mem_filter.mpr ⟨mem_univ _,
              (X.l_le_height R V y).trans (mem_filter.mp hy).2.le⟩) fun y _ _ => rl _ y
          _ ≤ _ := a
          _ ≤ 2 ^ n * lim D (i + 1) α + 3 * del n D * 2 ^ n := by
            have := lim_nonneg D (i + 1) α
            gcongr
            rw [← cW]; exact_mod_cast card_le_univ _
          _ = _ := by ring
      have a3 : 0 ≤ 3 * del n D := mul_nonneg (by norm_num) (exp_pos _).le
      calc
        _ ≤ (min (tau D (i + 1)) (lim D (i + 1) α) + 3 * del n D) * 2 ^ n := by
          rcases min_choice (tau D (i + 1)) (lim D (i + 1) α) with e | e <;> rw [e]
          · exact a1.trans (by gcongr; linarith)
          · exact a2
        _ ≤ _ := by gcongr; exact lim_min B.hD i α
    have tot : ∑ i ∈ range L, ∑ y with h y = i + 1, r y ≤
        (1 / 100 * α ^ 2 + 3 * L * del n D) * 2 ^ n := by
      refine (sum_le_sum each).trans ?_
      rw [← sum_mul, sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
      have := tau_sum (D := D) (by have := B.hD; omega) L
      gcongr ?_ * _
      have := mul_le_mul_of_nonneg_right this (sq_nonneg α)
      linarith
    have w2 : w * 2 ^ n ≤ 1 * 2 ^ n := by
      have : (0 : ℝ) ≤ #{y | ¬h y = 0} := Nat.cast_nonneg _
      linarith
    have w2 : w ≤ 1 := le_of_mul_le_mul_right w2 m0
    have hLn : L ≤ n := (Nat.lt_pow_self (by have := B.hD; omega)).le.trans B.hL
    have hLn : (L : ℝ) ≤ n := Nat.cast_le.mpr hLn
    have fin : (1 / 100 * α ^ 2 + 3 * L * del n D) + (w * α ^ 2 + 3 * del n D) + 2 * del n D ≤ α := by
      rw [d3]
      have c1 : (3 * (L : ℝ) + 5) * dd n D ≤ 4 := by
        have : (L : ℝ) * dd n D ≤ n * dd n D := mul_le_mul_of_nonneg_right hLn d0.le
        calc _ = 3 * ((L : ℝ) * dd n D) + 5 * dd n D := by ring
          _ ≤ _ := by linarith
      have c2 : (3 * (L : ℝ) + 5) * dd n D ^ 3 ≤ 4 / 1000 * dd n D := by
        calc _ = (3 * (L : ℝ) + 5) * dd n D * (dd n D * dd n D) := by ring
          _ ≤ 4 * (1 / 1000 * dd n D) := mul_le_mul c1 (mul_le_mul_of_nonneg_right ds d0.le)
            (mul_nonneg d0.le d0.le) (by norm_num)
          _ = _ := by ring
      have c3 : w * α ^ 2 ≤ 1 * α ^ 2 := mul_le_mul_of_nonneg_right w2 (sq_nonneg α)
      have c4 : α ^ 2 ≤ 1 / 4 * α := by rw [sq]; exact mul_le_mul_of_nonneg_right hc α0
      have c5 : (1 / 100 * α ^ 2 + 3 * L * dd n D ^ 3) + (w * α ^ 2 + 3 * dd n D ^ 3) +
          2 * dd n D ^ 3 = 1 / 100 * α ^ 2 + w * α ^ 2 + (3 * (L : ℝ) + 5) * dd n D ^ 3 := by ring
      rw [c5]
      linarith
    rw [fib]
    calc
      _ ≤ (1 / 100 * α ^ 2 + 3 * L * del n D) * 2 ^ n + (w * α ^ 2 + 3 * del n D) * 2 ^ n +
          2 * del n D * 2 ^ n := by gcongr
      _ = ((1 / 100 * α ^ 2 + 3 * L * del n D) + (w * α ^ 2 + 3 * del n D) + 2 * del n D) * 2 ^ n := by
        ring
      _ ≤ _ := by gcongr

end SpanningCube
end Mod_SpanningCubeLevels

-- === SpanningCubeLists.lean ===
section Mod_SpanningCubeLists

/-! # The random first permutation

The samples chosen for the words around a position restrict its labels. The
resulting lists satisfy the conditions for a random placement, whose values
are nearly independent in the sense needed for the comparison.

This follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 7.
-/

open scoped Classical
open Finset Real

namespace SpanningCube

variable {n D L K Q : ℕ} {η : ℝ} {I : Type} [Fintype I]

/-- Labels that see every sample chosen around a position. -/
def lists (X : Design n D L I) (R : W n → W n → Prop) (V : I → W n) (x : W n) : Finset (W n) :=
  {a | ∀ o, ∀ u ∈ X.F (X.height R V (ngb x o)) (ngb x o), R a (V u)}

lemma dist_two (y : W n) (o o' : Option (Fin n)) : hammingDist y (ngb (ngb y o) o') ≤ 2 := by
  have a := hammingDist_triangle y (ngb y o) (ngb (ngb y o) o')
  have b := dist_ngb y o
  have c := dist_ngb (ngb y o) o'
  omega

private def common (X : Design n D L I) (R : W n → W n → Prop) (V : I → W n) (y : W n) :
    Finset (W n) := {a | ∀ u ∈ X.J (X.height R V y) y, R a (V u)}

variable {X : Design n D L I} {R : W n → W n → Prop} {V : I → W n}

private lemma common_sub (y : W n) (o : Option (Fin n)) :
    common X R V y ⊆ lists X R V (ngb y o) := by
  intro a ha
  refine mem_filter.mpr ⟨mem_univ _, fun o' u hu => (mem_filter.mp ha).2 u ?_⟩
  have h := dist_two y o o'
  exact X.mem_J h (X.height_lip R V (by rwa [hammingDist_comm])) (X.height_lip R V h) hu

section
variable (B : Big n D L K Q η) (hR : ∀ b, (#{a | ¬R a b} : ℝ) ≤ η * 2 ^ n)
include B

private lemma eps : 1 / (D : ℝ) ^ 2 ≤ 1 / 1000 := by
  have D1 := B.D1
  refine one_div_le_one_div_of_le (by norm_num) ?_
  nlinarith

include hR

private lemma common_low {y : W n} (hy : X.height R V y ≤ 1) :
    (1 - 1 / (D : ℝ) ^ 2) * 2 ^ n ≤ #(common X R V y) := by
  have D1 := B.D1
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have sub : (univ : Finset (W n)) ⊆ common X R V y ∪
      (X.J (X.height R V y) y).biUnion fun u => {a | ¬R a (V u)} := by
    intro a _
    by_cases ha : ∀ u ∈ X.J (X.height R V y) y, R a (V u)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ha⟩)
    · push Not at ha
      obtain ⟨u, hu, h⟩ := ha
      exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  have c1 : ((#(univ : Finset (W n)) : ℕ) : ℝ) ≤ #(common X R V y) +
      ∑ u ∈ X.J (X.height R V y) y, (#{a | ¬R a (V u)} : ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (add_le_add le_rfl card_biUnion_le))
  have c2 : ∑ u ∈ X.J (X.height R V y) y, (#{a | ¬R a (V u)} : ℝ) ≤ (D : ℝ) ^ 8 * (η * 2 ^ n) := by
    refine (sum_le_card_nsmul _ _ _ fun u _ => hR (V u)).trans ?_
    rw [nsmul_eq_mul]
    have := B.η0
    gcongr
    exact_mod_cast (X.J_card _ y).trans (Nat.pow_le_pow_right (by have := B.hD; omega) (by omega))
  have c3 : ((#(univ : Finset (W n)) : ℕ) : ℝ) = 2 ^ n := by simp
  have c4 := B.hη
  have c5 : 1 / (8 * (D : ℝ) ^ 2) ≤ 1 / D ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (D : ℝ)])
  rw [c3] at c1
  have c6 : (D : ℝ) ^ 8 * η * 2 ^ n ≤ 1 / D ^ 2 * 2 ^ n := by gcongr; linarith
  linarith

private lemma common_card (hC : X.Calm R V) (y : W n) :
    exp (-(D : ℝ) ^ X.height R V y) * 2 ^ n ≤ #(common X R V y) := by
  have D1 := B.D1
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  by_cases hy : X.height R V y ≤ 1
  · refine le_trans ?_ (common_low B hR hy)
    gcongr
    have a : (1 : ℝ) ≤ D ^ X.height R V y := one_le_pow₀ (by linarith)
    have b : exp (-(D : ℝ) ^ X.height R V y) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
    have c : exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])
    linarith [eps B]
  · have top := xi_top (n := n) B.hD B.hL' (by have := B.hn; have := B.hD; nlinarith)
    have := X.height_not_fails hC top y
    simp only [Design.Fails, not_and, Thin, not_lt] at this
    refine (this (by omega)).trans ?_
    exact_mod_cast card_le_card fun a ha => by
      simpa only [common, mem_filter, mem_univ, true_and, mem_coe] using ha

/-- The random first permutation and its bounds. -/
theorem exists_first (hC : X.Calm R V)
    (hex : ∀ j ≤ 1, ∀ a, (#{x | ∃ u ∈ X.J 0 x, X.lev u = j ∧ ¬R a (V u)} : ℝ) ≤
      1 / (2 * (D : ℝ) ^ 2) * 2 ^ n) :
    ∃ (w : Equiv.Perm (W n) → ℝ) (r : W n → ℝ) (S : Finset (W n)), Weight w ∧ (∀ x, 0 ≤ r x) ∧
      (∀ σ, 0 < w σ → ∀ y, ∀ u ∈ X.F (X.height R V y) y, V u ∈ row R σ y) ∧
      (∀ (T : Finset (W n)) (A : Equiv.Perm (W n) → Prop) (x a : W n),
        (#T : ℝ) ≤ 1 / (D : ℝ) ^ 2 * 2 ^ n → Reads T A → x ∉ S → x ∉ T →
        (1 - 4 * (1 / (D : ℝ) ^ 2)) * 2 ^ n * Pr w (fun σ => A σ ∧ σ x = a) ≤ Pr w A) ∧
      (∀ (T : Finset (W n)) (φ : W n → W n), (#T : ℝ) ≤ 1 / (D : ℝ) ^ 2 * 2 ^ n →
        Pr w (fun σ => ∀ x ∈ T, σ x = φ x) ≤ ∏ x ∈ T, r x) ∧
      (∀ y, ∏ o, (2 ^ n * r (ngb y o)) ≤ gam n D (X.height R V y)) ∧
      ∀ y, X.height R V y = 0 → ∀ o, ngb y o ∉ S := by
  have D1 := B.D1
  have n1 := B.n_big
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have he := eps B
  set e : ℝ := 1 / (D : ℝ) ^ 2 with hed
  have e0 : 0 < e := by positivity
  let h := X.height R V
  let A := lists X R V
  let S : Finset (W n) := {x | ∀ o, 1 ≤ h (ngb x o)}
  have hS0 (y : W n) (hy : h y = 0) (o : Option (Fin n)) : ngb y o ∉ S := fun hx => by
    have := (mem_filter.mp hx).2 o
    rw [ngb_ngb] at this; omega
  have out {x : W n} (hx : x ∉ S) : ∃ o, h (ngb x o) = 0 := by
    by_contra hn
    push Not at hn
    exact hx (mem_filter.mpr ⟨mem_univ _, fun o => Nat.one_le_iff_ne_zero.mpr (hn o)⟩)
  have cA (y : W n) (o) : (#(common X R V y) : ℝ) ≤ #(A (ngb y o)) := by
    exact_mod_cast card_le_card (common_sub y o)
  have h1 : ∀ x ∉ S, (1 - e) * 2 ^ n ≤ #(A x) := by
    intro x hx
    obtain ⟨o, ho⟩ := out hx
    have := (common_low B hR (show X.height R V (ngb x o) ≤ 1 by
      change h _ ≤ 1; omega)).trans (cA _ o)
    rwa [ngb_ngb] at this
  have h2 : ∀ a, (#{x | x ∉ S ∧ a ∉ A x} : ℝ) ≤ e * 2 ^ n := by
    intro a
    have sub : ({x | x ∉ S ∧ a ∉ A x} : Finset (W n)) ⊆
        ({x | ∃ u ∈ X.J 0 x, X.lev u = 0 ∧ ¬R a (V u)} : Finset (W n)) ∪
        ({x | ∃ u ∈ X.J 0 x, X.lev u = 1 ∧ ¬R a (V u)} : Finset (W n)) := by
      intro x hx
      obtain ⟨hx, ha⟩ := (mem_filter.mp hx).2
      obtain ⟨o, ho⟩ := out hx
      simp only [A, lists, mem_filter, mem_univ, true_and, not_forall] at ha
      obtain ⟨o', u, hu, hRu⟩ := ha
      have d : hammingDist (ngb x o') (ngb x o) ≤ 2 := by
        have a := hammingDist_triangle (ngb x o') x (ngb x o)
        rw [hammingDist_comm (ngb x o') x] at a
        have := dist_ngb x o; have := dist_ngb x o'; omega
      have hh : h (ngb x o') ≤ 1 := by
        have := X.height_lip R V d
        change h _ ≤ h _ + 1 at this; omega
      have mem : u ∈ X.J 0 x := X.mem_J ((dist_ngb x o').trans (by norm_num)) hh (Nat.zero_le _) hu
      have lev := X.lev_F _ _ u hu
      change X.lev u = h _ at lev
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hh with e | e
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, u, mem, lev.trans e, hRu⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, u, mem, lev.trans e, hRu⟩)
    have c : (#{x | x ∉ S ∧ a ∉ A x} : ℝ) ≤ #{x | ∃ u ∈ X.J 0 x, X.lev u = 0 ∧ ¬R a (V u)} +
        #{x | ∃ u ∈ X.J 0 x, X.lev u = 1 ∧ ¬R a (V u)} := by
      exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
    refine c.trans ((add_le_add (hex 0 (by norm_num) a) (hex 1 le_rfl a)).trans_eq ?_)
    rw [hed]; field_simp; norm_num
  have h3 : (#S : ℝ) ≤ e * 2 ^ n := by
    have a : (#S : ℝ) ≤ #{y | 1 ≤ h y} := by
      exact Nat.cast_le.mpr (card_le_card fun x hx =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2 none⟩)
    refine a.trans ((X.height_count B.hD hC le_rfl).trans ?_)
    gcongr
    rw [tau, exp_neg, ← one_div, hed, pow_one]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have b : (D : ℝ) ≤ exp D := by linarith [add_one_le_exp (D : ℝ)]
    calc (D : ℝ) ^ 2 ≤ exp D ^ 2 := by gcongr
      _ = exp (2 * D) := by rw [← exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hS : ∀ x ∈ S, 2 * #{z ∈ S | #(A z) ≤ #(A x)} ≤ #(A x) := by
    intro x hx
    obtain ⟨z, hz, hmin⟩ := exists_min_image {z ∈ S | #(A z) ≤ #(A x)} h
      ⟨x, mem_filter.mpr ⟨hx, le_rfl⟩⟩
    obtain ⟨hzS, hzx⟩ := mem_filter.mp hz
    have i1 : 1 ≤ h z := (mem_filter.mp hzS).2 none
    have a : (#{z ∈ S | #(A z) ≤ #(A x)} : ℝ) ≤ tau D (h z) * 2 ^ n := by
      refine le_trans ?_ (X.height_count B.hD hC i1)
      exact_mod_cast card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _, hmin y hy⟩
    have b : exp (-(D : ℝ) ^ h z) * 2 ^ n ≤ #(A z) := (common_card B hR hC z).trans (cA z none)
    have t1 : (1 : ℝ) ≤ D ^ h z := one_le_pow₀ (by linarith)
    have c : 2 * tau D (h z) ≤ exp (-(D : ℝ) ^ h z) := by
      have e2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      refine (mul_le_mul_of_nonneg_right e2 (exp_pos _).le).trans ?_
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have d : (2 * #{z ∈ S | #(A z) ≤ #(A x)} : ℝ) ≤ #(A z) := by
      calc _ ≤ 2 * (tau D (h z) * 2 ^ n) := by gcongr
        _ = 2 * tau D (h z) * 2 ^ n := by ring
        _ ≤ exp (-(D : ℝ) ^ h z) * 2 ^ n := by gcongr
        _ ≤ _ := b
    exact (by exact_mod_cast d : 2 * #{z ∈ S | #(A z) ≤ #(A x)} ≤ #(A z)).trans hzx
  obtain ⟨w, hw, hl, hsw, hj⟩ := exists_placement h1 h2 h3 (by linarith) hS
  let r (x : W n) : ℝ := if x ∈ S then 2 / (#(A x) : ℝ) else ((1 - 4 * e) * 2 ^ n)⁻¹
  have p4 : 0 < 1 - 4 * e := by linarith
  have r0 (x) : 0 ≤ r x := by simp only [r]; split_ifs <;> positivity
  have rout {x} (hx : x ∉ S) : 2 ^ n * r x ≤ exp (8 * e) := by
    simp only [r, hx, ite_false]
    rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ m0.ne', mul_one,
      inv_le_iff_one_le_mul₀ p4]
    have := add_one_le_exp (8 * e)
    nlinarith
  refine ⟨w, r, S, hw, r0, fun σ hσ y u hu => mem_filter.mpr ⟨mem_univ _, fun o => ?_⟩, hsw, hj,
    fun y => ?_, hS0⟩
  · have := (mem_filter.mp (hl σ hσ (ngb y o))).2 o
    rw [ngb_ngb] at this
    exact this u hu
  · have cn : (#(univ : Finset (Option (Fin n))) : ℕ) = n + 1 := by simp
    by_cases hy : h y = 0
    · change _ ≤ gam n D (h y)
      rw [hy, gam, if_pos rfl]
      calc
        _ ≤ ∏ _o : Option (Fin n), exp (8 * e) :=
          prod_mono (fun o _ => mul_nonneg m0.le (r0 _)) fun o _ => rout (hS0 y hy o)
        _ = exp ((n + 1) * (8 * e)) := by
          rw [prod_const, cn, ← exp_nat_mul]; push_cast; rfl
        _ ≤ _ := by
          refine exp_le_exp.mpr ?_
          rw [hed, ← mul_div_assoc, mul_one, ← mul_div_assoc, div_le_div_iff₀ (by positivity)
            (by linarith)]
          calc ((n : ℝ) + 1) * 8 * D ≤ 2 * n * 8 * D := by gcongr; linarith
            _ = n * (16 * D) := by ring
            _ ≤ n * (D * D) := by gcongr; linarith
            _ = _ := by ring
    · change _ ≤ gam n D (h y)
      rw [gam, if_neg hy]
      set t := (D : ℝ) ^ h y
      have t1 : (1 : ℝ) ≤ t := one_le_pow₀ (by linarith)
      calc
        _ ≤ ∏ _o : Option (Fin n), exp (2 * t) := by
          refine prod_mono (fun o _ => mul_nonneg m0.le (r0 _)) fun o _ => ?_
          by_cases hx : ngb y o ∈ S
          · have b : exp (-t) * 2 ^ n ≤ #(A (ngb y o)) := (common_card B hR hC y).trans (cA y o)
            have b0 : (0 : ℝ) < #(A (ngb y o)) := (mul_pos (exp_pos _) m0).trans_le b
            simp only [r, hx, ite_true]
            rw [← mul_div_assoc, div_le_iff₀ b0]
            have e2 : (2 : ℝ) ≤ exp t := by linarith [add_one_le_exp t]
            calc
              _ ≤ exp t * 2 ^ n := by rw [mul_comm]; gcongr
              _ = exp (2 * t) * (exp (-t) * 2 ^ n) := by
                rw [← mul_assoc, ← exp_add]; congr 2; ring
              _ ≤ _ := by gcongr
          · exact (rout hx).trans (exp_le_exp.mpr (by linarith))
        _ = exp ((n + 1) * (2 * t)) := by
          rw [prod_const, cn, ← exp_nat_mul]; push_cast; rfl
        _ ≤ _ := exp_le_exp.mpr (by nlinarith)

end
end SpanningCube
end Mod_SpanningCubeLists

-- === SpanningCubeMatch.lean ===
section Mod_SpanningCubeMatch

/-! # The two permutations

The random first permutation leaves large lists, few words that miss a test,
and enough lists through every column, each with probability close to one.
Hall's theorem then gives the second permutation.

This follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 9.
-/

open scoped Classical
open Finset Real

namespace SpanningCube

variable {n D L K Q : ℕ} {η : ℝ} {I : Type} [Fintype I]

private lemma closer {y z : W n} (h : y ≠ z) :
    ∃ o, hammingDist (ngb y o) z + 1 ≤ hammingDist y z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine ⟨some i, card_lt_card ⟨fun j hj => ?_, fun hs => ?_⟩⟩
  · have hj := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases hij : j = i
    · subst hij; exact hi
    · simpa [ngb, Function.update_of_ne hij] using hj
  · have := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i, hi⟩))).2
    refine this ?_
    simp only [ngb, Function.update_self]
    revert hi; cases y i <;> cases z i <;> simp

private lemma ball_two (y : W n) : #{z | hammingDist y z ≤ 2} ≤ (n + 1) ^ 2 := by
  have sub : ({z | hammingDist y z ≤ 2} : Finset (W n)) ⊆
      univ.image fun o : Option (Fin n) × Option (Fin n) => ngb (ngb y o.1) o.2 := by
    intro z hz
    have hz := (mem_filter.mp hz).2
    refine mem_image.mpr ?_
    by_cases h0 : y = z
    · exact ⟨(none, none), mem_univ _, h0⟩
    obtain ⟨o, ho⟩ := closer h0
    by_cases h1 : ngb y o = z
    · exact ⟨(o, none), mem_univ _, h1⟩
    obtain ⟨o', ho'⟩ := closer h1
    have : hammingDist (ngb (ngb y o) o') z = 0 := by omega
    exact ⟨(o, o'), mem_univ _, eq_of_hammingDist_eq_zero this⟩
  refine (card_le_card sub).trans (card_image_le.trans_eq ?_)
  simp [sq]

namespace Big
variable (B : Big n D L K Q η)
include B

private lemma miss : η * D ≤ 1 / 1000 ∧ η ≤ 1 / 1000 := by
  have D1 := B.D1
  have a := B.hη
  have η0 := B.η0
  have b : D * η ≤ (D : ℝ) ^ 8 * η :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by norm_num)) η0
  have c : 1 / (8 * (D : ℝ) ^ 2) ≤ 1 / 1000 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have d : 1 * η ≤ D * η := mul_le_mul_of_nonneg_right (by linarith) η0
  constructor <;> linarith

private lemma root_le : exp (-((n : ℝ) / D / 2)) ≤ (1 - 2 * η) ^ (n + 1) := by
  have η0 := B.η0
  have b := B.miss.1
  have a : exp (-(4 * η)) ≤ 1 - 2 * η := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have := add_one_le_exp (4 * η)
    have := B.miss.2
    nlinarith
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le a _)
  rw [← exp_nat_mul]
  refine exp_le_exp.mpr ?_
  have b0 : 0 ≤ (n : ℝ) / D := by positivity
  have n1 := B.n_big
  push_cast
  have c1 : ((n : ℝ) + 1) * (4 * η) ≤ 2 * n * (4 * η) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have c2 : 2 * (n : ℝ) * (4 * η) = 8 * (η * D) * ((n : ℝ) / D) := by
    conv_lhs => rw [B.n_eq]
    ring
  have c3 : 8 * (η * D) * ((n : ℝ) / D) ≤ 8 * (1 / 1000) * ((n : ℝ) / D) :=
    mul_le_mul_of_nonneg_right (by linarith) b0
  linarith

private lemma root_gap :
    dd n D + 2 * del n D ≤ 99 / 100 * exp (-((n : ℝ) / D / 2)) := by
  have D1 := B.D1
  have r := B.ratio
  set s := exp (-((n : ℝ) / D / 2)) with hs
  have s0 : 0 < s := exp_pos _
  have a : (D : ℝ) ≤ 2 * exp ((n : ℝ) / D / 2) := by linarith [add_one_le_exp ((n : ℝ) / D / 2)]
  have b : s * D ≤ 2 := by
    calc _ ≤ s * (2 * exp ((n : ℝ) / D / 2)) := mul_le_mul_of_nonneg_left a s0.le
      _ = 2 * (s * exp ((n : ℝ) / D / 2)) := by ring
      _ = 2 := by rw [hs, ← exp_add]; simp
  have c : s * 1000 ≤ s * D := mul_le_mul_of_nonneg_left (by linarith) s0.le
  have ds : dd n D = s * s := by rw [hs, dd, ← exp_add]; congr 1; ring
  have Δs : del n D ≤ s * s := by rw [← ds]; exact exp_le_exp.mpr (by linarith)
  have e : s * s ≤ 1 / 100 * s := mul_le_mul_of_nonneg_right (by linarith) s0.le
  linarith

end Big

section columns
variable {w : Equiv.Perm (W n) → ℝ} (hw : Weight w) {S : Finset (W n)} {e : ℝ}
  (he : e ≤ 1 / 1000) (hη' : η ≤ 1 / 1000)
  {R : W n → W n → Prop} {v : W n} (hR : (#{a | ¬R a v} : ℝ) ≤ η * 2 ^ n)
  (hsw : ∀ (T : Finset (W n)) (A : Equiv.Perm (W n) → Prop) (x a : W n), (#T : ℝ) ≤ e * 2 ^ n →
    Reads T A → x ∉ S → x ∉ T → (1 - 4 * e) * 2 ^ n * Pr w (fun σ => A σ ∧ σ x = a) ≤ Pr w A)
include hw he hη' hR hsw

private lemma hit_ball {T : Finset (W n)} {A : Equiv.Perm (W n) → Prop} (hA : Reads T A)
    (P : Finset (W n)) : (∀ x ∈ P, x ∉ S ∧ x ∉ T) → (#(P ∪ T) : ℝ) ≤ e * 2 ^ n →
    (1 - 2 * η) ^ #P * Pr w A ≤ Pr w fun σ => A σ ∧ ∀ x ∈ P, R (σ x) v := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  induction P using Finset.induction_on with
  | empty => intro _ _; simp
  | insert x P hx ih =>
    intro hP hc
    have hc' : (#(P ∪ T) : ℝ) ≤ e * 2 ^ n := le_trans (by
      exact_mod_cast card_le_card (union_subset_union_left (subset_insert _ _))) hc
    have a := ih (fun z hz => hP z (mem_insert_of_mem hz)) hc'
    let A' (σ : Equiv.Perm (W n)) : Prop := A σ ∧ ∀ x ∈ P, R (σ x) v
    have hA' : Reads (P ∪ T) A' := fun σ τ h hσ =>
      ⟨hA σ τ (fun z hz => h z (mem_union_right _ hz)) hσ.1, fun z hz => by
        rw [← h z (mem_union_left _ hz)]; exact hσ.2 z hz⟩
    have xT : x ∉ P ∪ T := by
      rw [mem_union, not_or]; exact ⟨hx, (hP x (mem_insert_self _ _)).2⟩
    have miss : Pr w (fun σ => A' σ ∧ ¬R (σ x) v) ≤ 2 * η * Pr w A' := by
      have b : Pr w (fun σ => A' σ ∧ ¬R (σ x) v) ≤
          ∑ a with ¬R a v, Pr w (fun σ => A' σ ∧ σ x = a) := by
        refine (Pr_mono hw fun σ _ h => ?_).trans
          (Pr_exists hw {a | ¬R a v} fun a σ => A' σ ∧ σ x = a)
        exact ⟨σ x, mem_filter.mpr ⟨mem_univ _, h.2⟩, h.1, rfl⟩
      have p0 := Pr_nonneg hw A'
      have c : ∀ a ∈ ({a | ¬R a v} : Finset (W n)),
          Pr w (fun σ => A' σ ∧ σ x = a) ≤ 2 * Pr w A' / 2 ^ n := by
        intro a _
        have := hsw (P ∪ T) A' x a hc' hA' (hP x (mem_insert_self _ _)).1 xT
        have q0 := Pr_nonneg hw fun σ => A' σ ∧ σ x = a
        rw [le_div_iff₀ m0]
        have : 1 / 2 * (2 ^ n * Pr w fun σ => A' σ ∧ σ x = a) ≤ Pr w A' := by
          refine le_trans ?_ this
          rw [mul_assoc]
          gcongr
          linarith
        linarith
      refine b.trans ((sum_le_card_nsmul _ _ _ c).trans ?_)
      rw [nsmul_eq_mul]
      calc
        _ ≤ η * 2 ^ n * (2 * Pr w A' / 2 ^ n) := by gcongr
        _ = _ := by field_simp
    have total : Pr w A' ≤ Pr w (fun σ => A' σ ∧ ¬R (σ x) v) +
        Pr w fun σ => A σ ∧ ∀ z ∈ insert x P, R (σ z) v := by
      refine (Pr_mono hw fun σ _ h => ?_).trans (Pr_or hw _ _)
      by_cases hx : R (σ x) v
      · refine Or.inr ⟨h.1, fun z hz => ?_⟩
        rcases mem_insert.mp hz with rfl | hz
        exacts [hx, h.2 z hz]
      · exact Or.inl ⟨h, hx⟩
    rw [card_insert_of_notMem hx, pow_succ']
    have p : 0 ≤ 1 - 2 * η := by linarith
    calc
      _ = (1 - 2 * η) * ((1 - 2 * η) ^ #P * Pr w A) := by ring
      _ ≤ (1 - 2 * η) * Pr w A' := by gcongr
      _ ≤ _ := by linarith

private lemma miss_joint {H : W n → Prop} (hH : ∀ y, H y → ∀ o, ngb y o ∉ S) {s : ℝ} (hs : s ≤ 1)
    (hs' : s ≤ (1 - 2 * η) ^ (n + 1)) (Y : Finset (W n)) :
    (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → 2 < hammingDist y z) → (#Y : ℝ) * (n + 1) ≤ e * 2 ^ n →
    Pr w (fun σ => ∀ y ∈ Y, v ∉ row R σ y) ≤ ∏ y ∈ Y, if H y then 1 - s else 1 := by
  induction Y using Finset.induction_on with
  | empty => intro _ _; simpa using Pr_le_one hw _
  | insert y Y hy ih =>
    intro hY hc
    have cY : ((#(insert y Y) : ℕ) : ℝ) = #Y + 1 := by rw [card_insert_of_notMem hy]; push_cast; rfl
    rw [cY] at hc
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have a := ih (fun u hu z hz => hY u (mem_insert_of_mem hu) z (mem_insert_of_mem hz))
      (le_trans (by gcongr; linarith) hc)
    let T : Finset (W n) := Y.biUnion fun z => univ.image (ngb z)
    let P : Finset (W n) := univ.image (ngb y)
    let A (σ : Equiv.Perm (W n)) : Prop := ∀ z ∈ Y, v ∉ row R σ z
    have cb (z : W n) : #(univ.image (ngb z)) = n + 1 := by
      rw [card_image_of_injective _ (ngb_injective z)]; simp
    have hA : Reads T A := by
      intro σ τ h hσ z hz hv
      refine hσ z hz (mem_filter.mpr ⟨mem_univ _, fun o => ?_⟩)
      change R (σ (ngb z o)) v
      rw [h _ (mem_biUnion.mpr ⟨z, hz, mem_image_of_mem _ (mem_univ o)⟩)]
      exact (mem_filter.mp hv).2 o
    have drop : Pr w (fun σ => ∀ z ∈ insert y Y, v ∉ row R σ z) ≤ Pr w A :=
      Pr_mono hw fun σ _ h z hz => h z (mem_insert_of_mem hz)
    rw [prod_insert hy]
    have pr0 : 0 ≤ Pr w A := Pr_nonneg hw _
    split_ifs with hHy
    swap
    · rw [one_mul]; exact drop.trans a
    have ball := hit_ball hw he hη' hR hsw hA P (fun x hx => by
      obtain ⟨o, _, rfl⟩ := mem_image.mp hx
      refine ⟨hH y hHy o, fun hT => ?_⟩
      obtain ⟨z, hz, hT⟩ := mem_biUnion.mp hT
      obtain ⟨o', _, ho'⟩ := mem_image.mp hT
      have h1 := hY y (mem_insert_self _ _) z (mem_insert_of_mem hz) (by rintro rfl; exact hy hz)
      have h2 := hammingDist_triangle y (ngb y o) z
      have h3 := dist_ngb y o
      have h4 := dist_ngb z o'
      rw [ho', hammingDist_comm] at h4
      omega) (by
      refine le_trans ?_ hc
      have c1 : #(P ∪ T) ≤ (n + 1) + #Y * (n + 1) := by
        refine (card_union_le _ _).trans (add_le_add (cb y).le (card_biUnion_le.trans ?_))
        exact (sum_le_card_nsmul _ _ (n + 1) fun z _ => (cb z).le).trans_eq (by simp)
      calc (#(P ∪ T) : ℝ) ≤ ((n : ℝ) + 1) + #Y * (n + 1) := by exact_mod_cast c1
        _ = _ := by ring)
    rw [cb y] at ball
    have total : Pr w A ≥ Pr w (fun σ => ∀ z ∈ insert y Y, v ∉ row R σ z) +
        Pr w fun σ => A σ ∧ ∀ x ∈ P, R (σ x) v := by
      rw [Pr, Pr, Pr, ← E_add]
      refine E_mono hw fun σ => ?_
      by_cases h : ∀ x ∈ P, R (σ x) v
      · have : ¬∀ z ∈ insert y Y, v ∉ row R σ z := fun hn => hn y (mem_insert_self _ _)
          (mem_filter.mpr ⟨mem_univ _, fun o => h _ (mem_image_of_mem _ (mem_univ o))⟩)
        rw [ind_neg this, zero_add]
        exact ind_mono fun h => h.1
      · have : ¬(A σ ∧ ∀ x ∈ P, R (σ x) v) := fun hn => h hn.2
        rw [ind_neg this, add_zero]
        exact ind_mono fun h z hz => h z (mem_insert_of_mem hz)
    calc
      _ ≤ Pr w A - s * Pr w A := by
        have := mul_le_mul_of_nonneg_right hs' pr0
        linarith
      _ = (1 - s) * Pr w A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a (by linarith)

end columns

/-- Two permutations placing the cube in a dense relation. -/
theorem exists_pair (B : Big n D L K Q η) (X : Design n D L I) {R : W n → W n → Prop}
    (hR : DenseRel η R) (c : Columns R D L) :
    ∃ f g : Equiv.Perm (W n), ∀ y o, R (f (ngb y o)) (g y) := by
  have D1 := B.D1
  have n1 := B.n_big
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have Δ0 : 0 < del n D := exp_pos _
  have cW : ((Fintype.card (W n) : ℕ) : ℝ) = 2 ^ n := by simp
  have L1 : 1 ≤ L := by
    by_contra h
    have := B.hL'; have := B.hn
    have h : L = 0 := by omega
    subst h
    have : D ^ 1 ≤ D ^ 2 := Nat.pow_le_pow_right (by have := B.hD; omega) (by norm_num)
    simp only [zero_add] at *; omega
  obtain ⟨V, hC, hF, hF0⟩ := exists_samples (Q := Q) B X hR.1 c
  obtain ⟨w, r, S, hw, r0, hl, hsw, hj, hG, hS⟩ := exists_first B hR.2 hC (fun j hj => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact hF0.2.2 (by norm_num)
    · exact (hF 1 le_rfl L1).2.2 le_rfl)
  set h := X.height R V with hh
  have e1 : 1 / (D : ℝ) ^ 2 ≤ 1 / 1000 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have Ke : (K : ℝ) * (n + 1) ≤ 1 / (D : ℝ) ^ 2 * 2 ^ n := by
    have a : (K : ℝ) * (n + 1) ≤ K * (n + 1) ^ 2 := by
      gcongr; nlinarith
    have b : del n D ≤ 1 / (D : ℝ) ^ 2 := B.del_small.trans
      (one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (D : ℝ)]))
    exact a.trans (B.ball.trans (by gcongr))
  have tests := B.tests
  have K1 : (1 : ℝ) ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exfalso
      rw [h] at tests
      have : (1 : ℝ) ≤ 2 ^ (n * ((n + 1) * Q)) := one_le_pow₀ (by norm_num)
      simp only [Nat.cast_zero, mul_zero, neg_zero, exp_zero, mul_one] at tests
      nlinarith
    · exact_mod_cast h
  let E1 := exp (-(del n D * K))
  have E0 : 0 < E1 := exp_pos _
  have tE : (2 : ℝ) ^ (n * ((n + 1) * Q)) * E1 ≤ 1 / 1000 := by
    refine le_trans ?_ tests
    rw [mul_right_comm]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have mE : (2 : ℝ) ^ n * E1 ≤ 1 / 1000 := by
    refine le_trans ?_ tE
    gcongr
    · norm_num
    · have := B.Qpos
      nlinarith [Nat.zero_le n, Nat.mul_le_mul (Nat.le_add_left 1 n) this]
  have comp (A : W n → (Option (Fin n) → W n) → Prop) (Y : Finset (W n)) (hc : #Y ≤ K)
      (hY : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → 2 < hammingDist y z) :
      Pr w (fun σ => ∀ y ∈ Y, A y fun o => σ (ngb y o)) ≤
        ∏ y ∈ Y, rate R (gam n D (h y)) (A y) (X.F (h y) y) V :=
    compare_rate hw r0 hj hG Y hY (le_trans (by gcongr) Ke) A (fun y => X.F (h y) y) V hl
  have deg (y : W n) : (#{z | hammingDist y z ≤ 2} : ℝ) * K ≤ del n D * (Fintype.card (W n) : ℝ) := by
    rw [cW, mul_comm]
    refine le_trans ?_ B.ball
    gcongr
    exact_mod_cast ball_two y
  -- the rows
  have p1 : Pr w (fun σ => ∃ y, Small R D fun o => σ (ngb y o)) ≤ 1 / 1000 := by
    have := Pr_exists_le hw (fun y σ => Small R D fun o => σ (ngb y o)) (c := exp (-(3 * n)))
      fun y => ?_
    · rw [cW] at this
      refine this.trans (le_trans ?_ B.rows)
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    · have a := comp (fun _ => Small R D) {y} (by rw [card_singleton]; exact_mod_cast K1) (by simp)
      simp only [mem_singleton, forall_eq, prod_singleton] at a
      refine a.trans ?_
      rcases Nat.eq_zero_or_pos (h y) with h0 | h0
      · rw [h0]; exact hF0.1 y ((X.l_le_height R V y).trans h0.le)
      · exact (hF (h y) h0 (X.height_le hC (xi_top B.hD B.hL' (by
          have := B.hn; have := B.hD; nlinarith)) y)).1 y (X.l_le_height R V y)
  -- the tests
  let bad (T : Fin Q → Option (Fin n) → W n) (σ : Equiv.Perm (W n)) : Prop :=
    dd n D * 2 ^ n ≤ #(cover R T) ∧ (#(cover R T) : ℝ) ≤ 2 ^ n - dd n D * 2 ^ n ∧
      #(cover R T) < #{y | Meets R D (cover R T) fun o => σ (ngb y o)}
  have p2 : Pr w (fun σ => ∃ T, bad T σ) ≤ 1 / 1000 := by
    have := Pr_exists_le hw (fun T σ => bad T σ) (c := E1) fun T => ?_
    · refine this.trans (le_trans (le_of_eq ?_) tE)
      congr 1
      simp [← pow_mul, mul_assoc]
    · by_cases hT : dd n D * 2 ^ n ≤ #(cover R T) ∧ (#(cover R T) : ℝ) ≤ 2 ^ n - dd n D * 2 ^ n
      swap
      · refine (Pr_mono hw (B := fun _ => False) fun σ _ hσ => hT ⟨hσ.1, hσ.2.1⟩).trans ?_
        rw [Pr]; simp only [ind_neg not_false]
        rw [E_const hw]; exact E0.le
      have a := separated_tail (conf := fun y z : W n => hammingDist y z ≤ 2)
        (X := fun y σ => ind (Meets R D (cover R T) fun o => σ (ngb y o))) hw
        (fun y => rate R (gam n D (h y)) (Meets R D (cover R T)) (X.F (h y) y) V) K (del n D)
        (fun _ _ => ind_nonneg _) (fun _ _ => ind_le_one _)
        (fun y => rate_nonneg (gam_pos _ _ _).le _ _ _) (fun y => by simp)
        (fun y z h => by rwa [hammingDist_comm]) Δ0 (fun y => by convert deg y) fun Y hc hY => by
          have := comp (fun _ => Meets R D (cover R T)) Y hc fun y hy z hz hyz =>
            not_le.mp (hY y hy z hz hyz)
          simpa only [Pr, ind_forall] using this
      refine (Pr_mono hw fun σ _ hσ => ?_).trans a
      rw [cW, sum_ind]
      refine (sum_levels B X hC hF hF0 T hT.1 hT.2).trans ?_
      exact_mod_cast hσ.2.2.le
  -- the columns
  let s := exp (-((n : ℝ) / D / 2))
  have s1 : s ≤ 1 := exp_le_one_iff.mpr (by have := B.ratio; linarith)
  have p3 : Pr w (fun σ => ∃ v, (#{y | v ∈ row R σ y} : ℝ) < dd n D * 2 ^ n) ≤ 1 / 1000 := by
    have := Pr_exists_le hw (fun v σ => (#{y | v ∈ row R σ y} : ℝ) < dd n D * 2 ^ n) (c := E1)
      fun v => ?_
    · rw [cW] at this; exact this.trans mE
    · have a := separated_tail (conf := fun y z : W n => hammingDist y z ≤ 2)
        (X := fun y (σ : Equiv.Perm (W n)) => ind (v ∉ row R σ y)) hw
        (fun y => if h y = 0 then 1 - s else 1) K (del n D)
        (fun _ _ => ind_nonneg _) (fun _ _ => ind_le_one _)
        (fun y => by split_ifs <;> linarith) (fun y => by simp)
        (fun y z h => by rwa [hammingDist_comm]) Δ0 (fun y => by convert deg y) fun Y hc hY => by
          have := miss_joint hw e1 B.miss.2 (hR.2 v) hsw (H := fun y => h y = 0) hS s1 B.root_le Y
            (fun y hy z hz hyz => not_le.mp (hY y hy z hz hyz)) (le_trans (by gcongr) Ke)
          simp only [Pr, ind_forall] at this
          convert this
      refine (Pr_mono hw fun σ _ hσ => ?_).trans a
      rw [cW, sum_ind]
      have cu : ((#(univ : Finset (W n)) : ℕ) : ℝ) = 2 ^ n := by simp
      have t1 : (#{y | v ∈ row R σ y} : ℝ) + #{y | v ∉ row R σ y} = 2 ^ n := by
        rw [← cu]
        exact_mod_cast card_filter_add_card_filter_not (s := univ) fun y => v ∈ row R σ y
      have t2 : ∑ y, (if h y = 0 then 1 - s else 1) = 2 ^ n - #{y | h y = 0} * s := by
        have (y : W n) : (if h y = 0 then 1 - s else 1) = 1 - s * ind (h y = 0) := by
          unfold ind; split_ifs <;> ring
        simp only [this]
        rw [sum_sub_distrib, ← mul_sum, sum_ind, sum_const, nsmul_eq_mul, cu]; ring
      have k1 := mul_le_mul_of_nonneg_right B.root_gap m0.le
      have k2 := mul_le_mul_of_nonneg_right (X.zero_count B.hD hC) (exp_pos (-((n : ℝ) / D / 2))).le
      rw [t2]
      linarith
  obtain ⟨σ, _, hσ⟩ := exists_good hw (A := fun σ => (∃ y, Small R D fun o => σ (ngb y o)) ∨
      (∃ T, bad T σ) ∨ ∃ v, (#{y | v ∈ row R σ y} : ℝ) < dd n D * 2 ^ n) (by
    refine (Pr_or hw _ _).trans_lt ?_
    have := Pr_or hw (fun σ => ∃ T, bad T σ)
      fun σ => ∃ v, (#{y | v ∈ row R σ y} : ℝ) < dd n D * 2 ^ n
    linarith)
  simp only [not_or, not_exists] at hσ
  obtain ⟨q1, q2, q3⟩ := hσ
  obtain ⟨g, hg⟩ := second_placement R σ (d := dd n D * 2 ^ n) (q := qq n D * 2 ^ n) Q
    (mul_pos (exp_pos _) m0)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [B.ratio])) m0.le)
    (by rw [← mul_assoc]; exact le_mul_of_one_le_left m0.le B.hQ)
    (fun y => not_lt.mp (q1 y)) (fun v => not_lt.mp (q3 v)) fun T h1 h2 => by
      by_contra hn
      exact q2 T ⟨h1, h2, not_le.mp hn⟩
  exact ⟨σ, g, hg⟩

end SpanningCube
end Mod_SpanningCubeMatch

-- === SpanningCubeLarge.lean ===
section Mod_SpanningCubeLarge

/-! # Large dimensions meet the numerical conditions -/

open Finset Real Filter

namespace SpanningCube

private lemma small (k : ℕ) {c r b : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, c * ((n : ℝ) ^ k * r ^ n) < b := by
  have a := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rwa [abs_of_nonneg h0])).const_mul c
  rw [mul_zero] at a
  exact a.eventually (gt_mem_nhds hb)

private lemma exp_pow (a : ℝ) (n : ℕ) {D : ℕ} : exp (a / D) ^ n = exp (a * ((n : ℝ) / D)) := by
  rw [← exp_nat_mul]; congr 1; ring

set_option maxHeartbeats 800000 in
/-- For large dimensions all parameters can be chosen. -/
theorem exists_big {D : ℕ} (hD : 10 ^ 24 ≤ D) {η : ℝ} (η0 : 0 ≤ η)
    (hη : (D : ℝ) ^ 8 * η ≤ 1 / (8 * D ^ 2)) :
    ∀ᶠ n : ℕ in atTop, (∃ L K Q, Big n D L K Q η) ∧ D ^ 3 * n * 16 ^ n ≤ 17 ^ n ∧
      10 * 16 ^ n < 17 ^ n ∧ 32 * D ^ 13 * n ^ 4 * 256 ^ 4 * (7 ^ n) ^ 4 < (8 ^ n) ^ 4 := by
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have D0 : (0 : ℝ) < D := by linarith
  have x1 : 33 / (D : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ D0 (by norm_num)]; linarith
  have ex : exp (33 / (D : ℝ)) ≤ 100 / 99 := by
    have a := one_sub_le_exp_neg (33 / (D : ℝ))
    rw [exp_neg] at a
    have b : (99 / 100 : ℝ) ≤ (exp (33 / (D : ℝ)))⁻¹ := by linarith
    have := inv_anti₀ (by norm_num) b
    rw [inv_inv] at this
    exact this.trans (by norm_num)
  have e2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have r1 : exp (-1 / 2 / (D : ℝ)) < 1 := by
    rw [exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) D0
  filter_upwards [eventually_ge_atTop (D ^ 2),
    small 1 (c := 1) (exp_pos _).le r1 one_pos,
    small 1 (c := (D : ℝ) ^ 3) (r := 16 / 17) (by norm_num) (by norm_num) one_pos,
    small 0 (c := 10) (r := 16 / 17) (by norm_num) (by norm_num) one_pos,
    small 4 (c := 32 * (D : ℝ) ^ 13 * 256 ^ 4) (r := (7 / 8) ^ 4) (by norm_num) (by norm_num) one_pos,
    small 0 (c := 2) (r := 50 / 99) (by norm_num) (by norm_num) (b := 1 / 2) (by norm_num),
    small 1 (c := 2 * (D : ℝ) ^ 7) (r := 25 / 26 * (100 / 99)) (by norm_num) (by norm_num)
      (b := 1 / 2) (by norm_num),
    small 1 (c := 2) (r := 1 / 2) (by norm_num) (by norm_num) (b := 1 / 1000) (by norm_num),
    small 2 (c := 8) (r := 50 / 99) (by norm_num) (by norm_num) one_pos]
    with n h0 h1 h2 h3 h4 h5 h6 h7 h8
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have n0 : 0 < n := lt_of_lt_of_le (by positivity) h0
  have n0' : n ≠ 0 := n0.ne'
  have nD : (D : ℝ) ^ 2 ≤ n := by exact_mod_cast h0
  have n1 : (1000 : ℝ) ≤ n := by nlinarith
  have βD : (D : ℝ) ≤ (n : ℝ) / D := by rw [le_div_iff₀ D0, ← sq]; exact nD
  have nd : (n : ℝ) ≤ exp ((n : ℝ) / D / 2) := by
    rw [exp_pow, one_mul, pow_one] at h1
    have : (n : ℝ) * exp (-1 / 2 * ((n : ℝ) / D)) * exp ((n : ℝ) / D / 2) ≤
        1 * exp ((n : ℝ) / D / 2) := by gcongr
    rwa [mul_assoc, ← exp_add, one_mul, show -1 / 2 * ((n : ℝ) / D) + (n : ℝ) / D / 2 = 0 by ring,
      exp_zero, mul_one] at this
  set β := (n : ℝ) / D with hβ
  have e33 : exp (33 * β) ≤ (100 / 99) ^ n := by
    rw [hβ, ← exp_pow]; gcongr
  let K := ⌈exp (30 * β)⌉₊
  let Q := ⌈exp (10 * β)⌉₊
  have up {x : ℝ} (hx : 0 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ 2 * exp x := by
    have := (Nat.ceil_lt_add_one (exp_pos x).le).le
    have := one_le_exp hx
    linarith
  have K2 : (K : ℝ) ≤ 2 * exp (30 * β) := up (by positivity)
  have K1 : exp (30 * β) ≤ K := Nat.le_ceil _
  have Q2 : (Q : ℝ) ≤ 2 * exp (10 * β) := up (by positivity)
  have Q1 : exp (10 * β) ≤ Q := Nat.le_ceil _
  have Kdel : (K : ℝ) ≤ 2 * (100 / 99) ^ n * del n D := by
    refine K2.trans ?_
    have : exp (30 * β) = exp (33 * β) * del n D := by rw [del, ← exp_add]; congr 1; ring
    rw [this, ← mul_assoc]
    have : 0 ≤ del n D := (exp_pos _).le
    gcongr
  have d0 : 0 < del n D := exp_pos _
  refine ⟨⟨Nat.log D n, K, Q, hD, Nat.pow_log_le_self D n0', Nat.lt_pow_succ_log_self (by omega) n,
    h0, nd, ?_, ?_, ?_, ?_, ?_, η0, hη⟩, ?_, ?_, ?_⟩
  · calc
      _ ≤ (1 + (D : ℝ) ^ 7 * n * ((25 / 26) ^ n * 2 ^ n)) * (2 * (100 / 99) ^ n * del n D) := by
        gcongr
      _ = (2 * ((n : ℝ) ^ 0 * (50 / 99) ^ n) +
          2 * (D : ℝ) ^ 7 * ((n : ℝ) ^ 1 * (25 / 26 * (100 / 99)) ^ n)) * (del n D * 2 ^ n) := by
        have : (100 / 99 : ℝ) ^ n = (50 / 99) ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
        rw [mul_pow, pow_zero, pow_one, one_mul]
        have a : (1 + (D : ℝ) ^ 7 * n * ((25 / 26) ^ n * 2 ^ n)) * (2 * (100 / 99) ^ n * del n D) =
          2 * (100 / 99) ^ n * del n D + 2 * (D : ℝ) ^ 7 * (n * ((25 / 26) ^ n * (100 / 99) ^ n)) *
            (del n D * 2 ^ n) := by ring
        rw [a]
        nth_rewrite 1 [this]
        ring
      _ ≤ 1 * (del n D * 2 ^ n) := by gcongr; linarith
      _ = _ := one_mul _
  · have a : exp (27 * β) ≤ del n D * K := by
      calc _ = del n D * exp (30 * β) := by rw [del, ← exp_add]; congr 1; ring
        _ ≤ _ := by gcongr
    have b : (2 : ℝ) ^ (n * ((n + 1) * Q)) ≤ exp (n * ((n + 1) * (2 * exp (10 * β)))) := by
      calc
        _ ≤ exp 1 ^ (n * ((n + 1) * Q)) := by gcongr
        _ = exp (n * ((n + 1) * (Q : ℝ))) := by rw [← exp_nat_mul]; push_cast; rw [mul_one]
        _ ≤ _ := by gcongr
    have c : 1000 * ((n : ℝ) + 1) ≤ exp (1000 * (n + 1)) := by
      linarith [add_one_le_exp (1000 * ((n : ℝ) + 1))]
    have n2 : (n : ℝ) ^ 2 ≤ exp β := by
      calc (n : ℝ) ^ 2 ≤ exp (β / 2) ^ 2 := by gcongr
        _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    have key : n * ((n + 1) * (2 * exp (10 * β))) + 1000 * ((n : ℝ) + 1) ≤ exp (27 * β) := by
      have e10 : 1 ≤ exp (10 * β) := one_le_exp (by positivity)
      have s1 : 1000 * ((n : ℝ) + 1) ≤ 2 * n ^ 2 * exp (10 * β) := by
        have : 1000 * ((n : ℝ) + 1) ≤ 2 * n ^ 2 := by nlinarith
        nlinarith [sq_nonneg (n : ℝ)]
      have s2 : n * (((n : ℝ) + 1) * (2 * exp (10 * β))) ≤ 4 * n ^ 2 * exp (10 * β) := by
        have : (n : ℝ) + 1 ≤ 2 * n := by linarith
        calc _ ≤ (n : ℝ) * (2 * n * (2 * exp (10 * β))) := by gcongr
          _ = _ := by ring
      calc
        _ ≤ 6 * n ^ 2 * exp (10 * β) := by linarith
        _ ≤ exp β * exp β * exp (10 * β) := by
          have : 6 ≤ exp β := by linarith [add_one_le_exp β]
          gcongr
        _ ≤ _ := by
          rw [← exp_add, ← exp_add]; exact exp_le_exp.mpr (by linarith)
    rw [le_div_iff₀ (by norm_num)]
    calc
      _ = 2 ^ (n * ((n + 1) * Q)) * (1000 * ((n : ℝ) + 1)) * exp (-(del n D * K)) := by ring
      _ ≤ exp (n * ((n + 1) * (2 * exp (10 * β)))) * exp (1000 * (n + 1)) * exp (-exp (27 * β)) := by
        gcongr
      _ ≤ 1 := by
        rw [← exp_add, ← exp_add, exp_le_one_iff]; linarith
  · have a : exp (-(3 * (n : ℝ))) ≤ (1 / 4) ^ n := by
      have : exp (-(3 * (n : ℝ))) = exp (-3) ^ n := by rw [← exp_nat_mul]; congr 1; ring
      rw [this]
      gcongr
      rw [exp_neg, one_div]
      exact inv_anti₀ (by norm_num : (0 : ℝ) < 4) (by linarith [add_one_le_exp (3 : ℝ)])
    calc
      _ ≤ (2 * (n : ℝ)) * 2 ^ n * (1 / 4) ^ n := by gcongr; linarith
      _ = 2 * ((n : ℝ) ^ 1 * (1 / 2) ^ n) := by
        rw [mul_assoc, ← mul_pow, pow_one]; norm_num; ring
      _ ≤ _ := h7.le
  · calc
      _ ≤ 2 * (100 / 99) ^ n * del n D * (2 * n) ^ 2 := by gcongr; linarith
      _ = 8 * ((n : ℝ) ^ 2 * (50 / 99) ^ n) * (del n D * 2 ^ n) := by
        have : (100 / 99 : ℝ) ^ n = (50 / 99) ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
        rw [this]; ring
      _ ≤ 1 * (del n D * 2 ^ n) := by gcongr
      _ = _ := one_mul _
  · calc (1 : ℝ) = exp (10 * β) * qq n D := by rw [qq, ← exp_add]; simp [hβ]
      _ ≤ _ := by
        have : 0 ≤ qq n D := (exp_pos _).le
        gcongr
  · have : (D : ℝ) ^ 3 * n * 16 ^ n ≤ 17 ^ n := by
      rw [div_pow, pow_one] at h2
      have p : (0 : ℝ) < 17 ^ n := by positivity
      have h2 := h2.le
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_one p] at h2
      linarith
    exact_mod_cast this
  · have : (10 : ℝ) * 16 ^ n < 17 ^ n := by
      rw [div_pow, pow_zero, one_mul] at h3
      have p : (0 : ℝ) < 17 ^ n := by positivity
      rwa [← mul_div_assoc, div_lt_one p] at h3
    exact_mod_cast this
  · have : 32 * (D : ℝ) ^ 13 * n ^ 4 * 256 ^ 4 * (7 ^ n) ^ 4 < (8 ^ n) ^ 4 := by
      have p : (0 : ℝ) < (8 ^ n) ^ 4 := by positivity
      have e : ((7 / 8 : ℝ) ^ 4) ^ n = (7 ^ n) ^ 4 / (8 ^ n) ^ 4 := by
        rw [← pow_mul, mul_comm 4 n, pow_mul, div_pow, div_pow]
      rw [e, ← mul_div_assoc, ← mul_div_assoc, div_lt_one p] at h4
      calc _ = 32 * (D : ℝ) ^ 13 * 256 ^ 4 * (n ^ 4 * (7 ^ n) ^ 4) := by ring
        _ < _ := h4
    exact_mod_cast this

end SpanningCube
end Mod_SpanningCubeLarge

-- === SpanningCubeMain.lean ===
section Mod_SpanningCubeMain

/-! # Spanning hypercubes in dense graphs (Erdős Problem 1035)

There is a constant `c > 0` such that every graph on `2 ^ d` vertices with
minimum degree above `(1 - c) * 2 ^ d` contains the `d`-dimensional hypercube
as a spanning subgraph, for every `d`.

The proof follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026).
-/

open scoped Classical
open Finset Real Filter Erdos1035Spanning

namespace SpanningCube

/-- Two permutations exist for every dense relation in large dimension. -/
theorem large_placements : ∃ (N : ℕ) (η : ℝ), 0 < η ∧ ∀ n ≥ N, ∀ R : W n → W n → Prop,
    DenseRel η R → ∃ f g : Equiv.Perm (W n), ∀ y o, R (f (ngb y o)) (g y) := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, 10 ^ 24 ≤ D := ⟨_, le_rfl⟩
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have D0 : (0 : ℝ) < D := by linarith
  let η : ℝ := 1 / (8 * (D : ℝ) ^ 12)
  have η0 : 0 < η := by positivity
  have hη : (D : ℝ) ^ 8 * η ≤ 1 / (8 * D ^ 2) := by
    have : (D : ℝ) ^ 8 * η = 1 / (8 * D ^ 2) * (1 / D ^ 2) := by simp only [η]; field_simp
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
  have η12 : η * D ^ 12 = 1 / 8 := by simp only [η]; field_simp
  have η8 : η ≤ 1 / 8 := by
    rw [← η12]; exact le_mul_of_one_le_right η0.le (one_le_pow₀ (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (exists_big hD η0.le hη)
  refine ⟨N, η, η0, fun n hn R hR => ?_⟩
  obtain ⟨⟨L, K, Q, B⟩, h17, h16, h78⟩ := hN n hn
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨κ, F, l, a1, a2, a3, a4, a5, a6, a7⟩ := exists_design hD B.hL B.hL' h17 h16 h78
  let X : Design n D L (Fin (L + 1) × W n × Fin κ) :=
    ⟨fun a => a.1, F, l, fun a => Nat.lt_succ_iff.mp a.1.isLt, a1, a2, a3, a4, a5,
      fun i s y => by convert a6 i s y, fun i a => by convert a7 i a⟩
  have p : 0 < 1 - η := by linarith
  obtain ⟨S, b1, b2, b3, b4⟩ := exists_columns (L := L) R hD (κ := (1 - η)⁻¹)
    ((one_le_inv₀ p).mpr (by linarith)) (fun v => by
      rw [inv_mul_eq_div, le_div_iff₀ p]
      have a : (#{a | R a v} : ℝ) + #{a | ¬R a v} = 2 ^ n := by
        have : ((#(univ : Finset (W n)) : ℕ) : ℝ) = 2 ^ n := by simp
        rw [← this]
        exact_mod_cast card_filter_add_card_filter_not (s := univ) fun a => R a v
      have := hR.2 v
      linarith) (by
      have a : (1 - η)⁻¹ ≤ exp (2 * η) := by
        rw [inv_le_iff_one_le_mul₀ p]
        have := add_one_le_exp (2 * η)
        nlinarith
      calc
        _ ≤ exp (2 * η) ^ D ^ 12 := by gcongr
        _ = exp (2 * (η * D ^ 12)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := exp_le_exp.mpr (by rw [η12]; norm_num))
  exact exists_pair B X hR ⟨S, b1, b2, b3, b4⟩

/-- The graph of the `d`-dimensional hypercube. -/
def cube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- **Erdős Problem 1035.** A minimum degree close to the order of the graph
forces a spanning hypercube, with one constant for all dimensions. -/
theorem spanning_hypercube : ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (V : Type*) [Fintype V],
    Fintype.card V = 2 ^ d → ∀ G : SimpleGraph V, (1 - c) * 2 ^ d < (G.minDegree : ℝ) →
      (cube d).IsContained G := by
  obtain ⟨N, η, η0, h⟩ := large_placements
  obtain ⟨c, c0, hc⟩ := all_dimensions (N + 1) (η / 2) (by positivity) fun d hd G hG => by
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    exact (hall_iff G (by simp)).mpr
      (spans_of_placements (h n (by omega)) (by simp) G hG)
  refine ⟨c, c0, fun d V _ hV G hG => ?_⟩
  obtain ⟨e, he⟩ := hc d V hV G fun v => by
    refine hG.trans_le ?_
    have : (univ.filter fun w => G.Adj v w) = G.neighborFinset v := by ext; simp
    rw [this, G.card_neighborFinset_eq_degree]
    exact_mod_cast G.minDegree_le_degree v
  refine ⟨⟨⟨e, fun {x y} hxy => he x y ?_⟩, e.injective⟩⟩
  obtain ⟨i, hi⟩ := card_eq_one.mp (show #{i | x i ≠ y i} = 1 from hxy)
  refine ⟨i, ?_, fun j hj => ?_⟩
  · have : i ∈ ({i | x i ≠ y i} : Finset (Fin d)) := by rw [hi]; exact mem_singleton_self i
    exact (mem_filter.mp this).2
  · have : j ∈ ({i | x i ≠ y i} : Finset (Fin d)) := mem_filter.mpr ⟨mem_univ _, hj⟩
    rw [hi] at this; exact mem_singleton.mp this

end SpanningCube

end Mod_SpanningCubeMain


end

theorem OMA.solution : type_of% @Erdos1035.erdos_1035 := by
  classical
  obtain ⟨N, η, η0, h⟩ := SpanningCube.large_placements
  obtain ⟨c, c0, hc⟩ := Erdos1035Spanning.all_dimensions (N + 1) (η / 2) (by positivity)
    fun d hd G hG => by
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
      exact (Erdos1035Spanning.hall_iff G (by simp)).mpr
        (SpanningCube.spans_of_placements (h n (by omega)) (by simp) G hG)
  refine ⟨c, c0, fun n G inst hdeg => ?_⟩
  obtain ⟨e, he⟩ := hc n (Fin (2 ^ n)) (Fintype.card_fin _) G fun v => by
    have hcard : ((@Finset.filter _ (fun w => G.Adj v w) (Classical.decPred _) Finset.univ).card : ℝ) = (G.degree v : ℝ) := by
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      apply congrArg Finset.card
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    simpa [hcard] using hdeg v
  refine ⟨⟨⟨e, fun {x y} hxy => he x y ?_⟩, e.injective⟩⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hxy
  refine ⟨i, ?_, fun j hj => ?_⟩
  · have : i ∈ ({i | x i ≠ y i} : Finset (Fin n)) := by rw [hi]; exact Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp this).2
  · have : j ∈ ({i | x i ≠ y i} : Finset (Fin n)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hi] at this
    exact Finset.mem_singleton.mp this
