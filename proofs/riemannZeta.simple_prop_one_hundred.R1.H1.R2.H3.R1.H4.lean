import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H1_R2_H3_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis leaf proof (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Interpolate ===
section
open Finset Polynomial
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
theorem exists_decoder {F I A D : Type*} [Field F] [Finite I] [Finite A]
    [Fintype D] [DecidableEq (I → A)] {f : A → F} (hf : Function.Injective f)
    {s : D → F} (hs : Function.Injective s) (hs0 : ∀ d, s d ≠ 0)
    (hcard : Nat.card I * Nat.card A < Fintype.card D) :
    ∃ K : D → (I → F) → (I → A) → F, ∀ (a : I → A) (z : I → F) (b : I → A),
      (∑ d, K d (fun i => z i + s d * f (a i)) b) = if a = b then 1 else 0 := by
  classical
  cases nonempty_fintype I
  cases nonempty_fintype A
  let L := Lagrange.basis univ f
  let t (d : D) := (s d)⁻¹
  let weight (d : D) := (Lagrange.basis univ t d).eval 0
  refine ⟨fun d y b => (∏ i, (L (b i)).eval (t d * y i)) * weight d, ?_⟩
  intro a z b
  let p := ∏ i, (L (b i)).comp (X * C (z i) + C (f (a i)))
  have hp : p.natDegree ≤ Fintype.card I * Fintype.card A := by
    dsimp [p]
    refine (natDegree_prod_le _ _).trans ?_
    convert Finset.sum_le_sum (g := fun _ => Fintype.card A) ?_ using 1
    · simp
    intro i _
    refine natDegree_comp_le.trans ?_
    conv_rhs => rw [← mul_one (Fintype.card A)]
    apply Nat.mul_le_mul
    · unfold L
      rw [Lagrange.natDegree_basis hf.injOn (mem_univ _)]
      exact Nat.sub_le _ _
    · compute_degree!
  have hd : p.degree < (#(univ : Finset D) : WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    exact_mod_cast hp.trans_lt (by simpa [Nat.card_eq_fintype_card] using hcard)
  calc
    _ = ∑ d, p.eval (t d) * weight d := by
      simp only [p, eval_prod, eval_comp, eval_add, eval_mul, eval_X, eval_C, mul_add, t,
        inv_mul_cancel_left₀ (hs0 _)]
    _ = p.eval 0 := by
      have ht : Function.Injective t := inv_injective.comp hs
      conv_rhs => rw [Lagrange.eq_interpolate ht.injOn hd]
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      simp [weight]
    _ = _ := by
      have h (x y : A) : (L y).eval (f x) = if x = y then 1 else 0 := by
        split_ifs with h
        · subst y
          exact Lagrange.eval_basis_self hf.injOn (mem_univ _)
        · exact Lagrange.eval_basis_of_ne (Ne.symm h) (mem_univ _)
      simp [p, eval_prod, eval_comp, h, prod_ite_zero, ← funext_iff]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LogInterval ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Real
variable {s t r z : ℝ}
lemma mem_log_Icc :
    s ∈ Set.Icc (exp (z - r)) (exp (z + r)) ↔ 0 < s ∧ |log s - z| ≤ r := by
  constructor
  · rintro ⟨hs₁, hs₂⟩
    have hs := (exp_pos _).trans_le hs₁
    rw [← le_log_iff_exp_le hs] at hs₁
    rw [← log_le_iff_le_exp hs] at hs₂
    exact ⟨hs, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [abs_le]
    rintro ⟨hs, hs₁, hs₂⟩
    exact ⟨(le_log_iff_exp_le hs).mp (by linarith),
      (log_le_iff_le_exp hs).mp (by linarith)⟩
lemma abs_sub_le_of_log_close
    (hs : 0 < s) (ht : 0 < t) (hr : r ≤ 1) (h : |log s - log t| ≤ r) :
    |s - t| ≤ 2 * r * s := by
  rw [abs_sub_comm] at h ⊢
  rw [← div_le_iff₀ hs]
  convert (abs_exp_sub_one_le (h.trans hr)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num)) using 1
  rw [exp_sub, exp_log ht, exp_log hs, div_sub_one hs.ne']
  rw [abs_div, abs_of_pos hs]
lemma le_abs_sub_of_log_far
    (hs : 0 < s) (ht : 0 < t) (hr : r ≤ 1) (h : r ≤ |log s - log t|) :
    r * s ≤ 2 * |s - t| := by
  rcases le_total r 0 with hr' | hr'
  · exact (mul_nonpos_of_nonpos_of_nonneg hr' hs.le).trans (by positivity)
  have hexp := add_one_le_exp r
  rcases le_abs.mp h with h | h
  · have h' := hexp.trans (exp_le_exp.mpr h)
    rw [exp_sub, exp_log hs, exp_log ht, le_div_iff₀ ht] at h'
    calc
      _ = r * (s - t) + r * t := by ring
      _ ≤ |s - t| + |s - t| := by
        refine add_le_add ?_ (le_trans ?_ (le_abs_self _))
        · exact (mul_le_mul_of_nonneg_left (le_abs_self _) hr').trans
            (mul_le_of_le_one_left (abs_nonneg _) hr)
        · linarith
      _ = _ := by ring
  · rw [neg_sub] at h
    have h' := hexp.trans (exp_le_exp.mpr h)
    rw [exp_sub, exp_log ht, exp_log hs, le_div_iff₀ hs] at h'
    linarith [neg_le_abs (s - t), abs_nonneg (s - t)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Batch ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real
structure Radius where
  outer : ℝ
  outer_pos : 0 < outer
  outer_small : outer ≤ 1 / 4
namespace Radius
variable (r : Radius)
def inner : ℝ := r.outer / 1000
lemma inner_pos : 0 < r.inner := div_pos r.outer_pos (by norm_num)
lemma inner_small : r.inner ≤ 1 / 4 := by unfold inner; linarith [r.outer_small]
end Radius
inductive Stage
| first
| second
| third
namespace Stage
def depth : Stage → ℝ
| first => 1 / 2
| second => 1 / 5
| third => 1 / 16
lemma depth_bounds (i : Stage) : 1 / 16 ≤ i.depth ∧ i.depth ≤ 1 / 2 := by
  cases i <;> norm_num [depth]
def CanBack (source target : Stage) : Prop := target.depth ≤ source.depth / 2
lemma first_canBack : first.CanBack second := by norm_num [CanBack, depth]
lemma second_canBack : second.CanBack third := by norm_num [CanBack, depth]
end Stage
structure Batch where
  stage : Stage
  center : ℝ
namespace Batch
variable (b : Batch) (r : Radius)
def scale : ℝ := exp b.center
lemma scale_pos : 0 < b.scale := exp_pos _
lemma log_scale : log b.scale = b.center := log_exp _
def left : ℝ := exp (b.center - r.outer)
def right : ℝ := exp (b.center + r.outer)
def window : Set ℝ := Set.Icc (b.left r) (b.right r)
def core : Set ℝ := Set.Icc (exp (b.center - r.inner)) (exp (b.center + r.inner))
def halfCore : Set ℝ :=
  Set.Icc (exp (b.center - r.inner / 2)) (exp (b.center + r.inner / 2))
lemma left_pos : 0 < b.left r := exp_pos _
lemma left_lt_scale : b.left r < b.scale := exp_lt_exp.mpr (by linarith [r.outer_pos])
lemma scale_lt_right : b.scale < b.right r := exp_lt_exp.mpr (by linarith [r.outer_pos])
private lemma exp_outer_le : exp r.outer ≤ 2 := by
  have hro : |r.outer| ≤ 1 := by rw [abs_of_pos r.outer_pos]; linarith [r.outer_small]
  have h := (abs_le.mp (abs_exp_sub_one_le hro)).2
  rw [abs_of_pos r.outer_pos] at h
  linarith [r.outer_small]
lemma half_scale_le_left : b.scale / 2 ≤ b.left r := by
  rw [left, exp_sub]
  exact div_le_div_of_nonneg_left b.scale_pos.le (exp_pos _) (exp_outer_le r)
lemma right_le : b.right r ≤ b.scale * 2 := by
  rw [right, exp_add]
  exact mul_le_mul_of_nonneg_left (exp_outer_le r) b.scale_pos.le
variable {b r} {s : ℝ}
lemma mem_window : s ∈ b.window r ↔ 0 < s ∧ |log s - b.center| ≤ r.outer :=
  mem_log_Icc
lemma mem_core : s ∈ b.core r ↔ 0 < s ∧ |log s - b.center| ≤ r.inner :=
  mem_log_Icc
lemma mem_halfCore : s ∈ b.halfCore r ↔ 0 < s ∧ |log s - b.center| ≤ r.inner / 2 :=
  mem_log_Icc
lemma halfCore_subset_window : b.halfCore r ⊆ b.window r := by
  intro s hs
  rw [mem_halfCore] at hs
  exact mem_window.mpr ⟨hs.1, hs.2.trans (by unfold Radius.inner; linarith [r.outer_pos])⟩
lemma core_of_near_halfCore {t : ℝ} (hs : s ∈ b.halfCore r) (ht : 0 < t)
    (hnear : |log t - log s| ≤ r.inner / 2) : t ∈ b.core r := by
  rw [mem_halfCore] at hs
  exact mem_core.mpr ⟨ht, (abs_sub_le _ (log s) _).trans (by linarith [hs.2])⟩
end Batch
abbrev Block := List Batch
abbrev Hist := List Block
def backed (r : Radius) (hist : Hist) (target : Stage) (s : ℝ) : Prop :=
  ∃ b ∈ hist.flatten, b.stage.CanBack target ∧ s ∈ b.halfCore r
def Covers (r : Radius) (hist : Hist) (ell : ℝ) : Prop :=
  ∀ᶠ s in Filter.atTop, ∃ n : ℕ, ∃ b ∈ hist.flatten, s / ell ^ n ∈ b.core r
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Repeat ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real Filter
variable {r : Radius}
structure Pool (r : Radius) (cap : ℝ) (stage : Stage) (hist : Hist) (centers : Finset ℝ) :
    Prop where
  apart : (centers : Set ℝ).Pairwise (fun z y => 2 * r.inner ≤ |z - y|)
  bound : ∀ z ∈ centers, z + r.inner ≤ cap
  used : ∀ z ∈ centers, Batch.mk stage z ∈ hist.flatten
variable {cap : ℝ} {stage : Stage} {hist : Hist} {centers : Finset ℝ}
private lemma Pool.enlarge (hp : Pool r cap stage hist centers) :
    ∀ᶠ z : ℝ in atBot, z ∉ centers ∧
      Pool r cap stage ([⟨stage, z⟩] :: hist) (insert z centers) := by
  have ev : ∀ᶠ z : ℝ in atBot, ∀ y ∈ centers, z ≤ y - 2 * r.inner :=
    (eventually_all_finset centers).mpr fun _ _ => eventually_le_atBot _
  filter_upwards [eventually_le_atBot (cap - r.inner), ev] with z hzcap hz
  constructor
  · intro h
    linarith [hz z h, r.inner_pos]
  constructor
  · rw [Finset.coe_insert]
    intro x hx y hy hne
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · contradiction
      · exact le_abs.mpr (Or.inr (by linarith [hz y hy]))
    · rcases hy with rfl | hy
      · exact le_abs.mpr (Or.inl (by linarith [hz x hx]))
      · exact hp.apart hx hy hne
  · simpa only [Finset.forall_mem_insert] using And.intro (show z + r.inner ≤ cap by linarith)
      hp.bound
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · simp only [List.flatten_cons, List.mem_append]
      exact Or.inr (hp.used x hx)
private lemma hit (target : ℝ) {period : ℝ} (hperiod : 0 < period)
    {P : ℝ → Prop} (hp : ∀ᶠ z in atBot, P z) : ∃ a : ℕ, P (target - a * period) := by
  obtain ⟨B, hB⟩ := eventually_atBot.1 hp
  obtain ⟨a, ha⟩ := exists_nat_gt ((target - B) / period)
  exact ⟨a, hB _ (by linarith [(div_lt_iff₀ hperiod).mp ha])⟩
def Grow (cost : Hist → ℝ) (base : Hist) (stage : Stage) (step : ℝ) : Prop :=
  ∀ hist : Hist, base.flatten ⊆ hist.flatten →
    ∀ᶠ z : ℝ in atBot, cost ([⟨stage, z⟩] :: hist) ≤ cost hist + step
variable {cost : Hist → ℝ} {base : Hist} {step : ℝ}
private lemma assemble (grow : Grow cost base stage step) (r : Radius) (cap : ℝ)
    {period : ℝ} (hperiod : 0 < period) (target : ℕ → ℝ) (n : ℕ) :
    ∃ (hist : Hist) (centers : Finset ℝ), Pool r cap stage hist centers ∧
      centers.card = n ∧
      cost hist ≤ cost base + n * step ∧
      base.flatten ⊆ hist.flatten ∧
      ∀ i < n, ∃ a : ℕ, target i - a * period ∈ centers := by
  induction n with
  | zero =>
    refine ⟨base, ∅, ⟨?_, ?_, ?_⟩, ?_, ?_, List.Subset.refl _, ?_⟩ <;> simp
  | succ n ih =>
    obtain ⟨hist, centers, hp, hn, hc, hbase, ht⟩ := ih
    obtain ⟨a, hcost, hnew, hp'⟩ := hit (target n) hperiod
      ((grow hist hbase).and hp.enlarge)
    refine ⟨_, _, hp', by rw [Finset.card_insert_of_notMem hnew, hn], hcost.trans ?_, ?_, ?_⟩
    · rw [Nat.cast_succ]
      linarith
    · rw [List.flatten_cons]
      exact fun _ h => List.mem_append_right _ (hbase h)
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h
      · exact ⟨a, Finset.mem_insert_self ..⟩
      · obtain ⟨j, hj⟩ := ht i h
        exact ⟨j, Finset.mem_insert_of_mem hj⟩
lemma Grow.pool (grow : Grow cost base stage step) (r : Radius) (cap : ℝ) (n : ℕ) :
    ∃ (hist : Hist) (centers : Finset ℝ), Pool r cap stage hist centers ∧
      centers.card = n ∧ cost hist ≤ cost base + n * step := by
  obtain ⟨_, _, hp, hn, hc, _⟩ := assemble grow r cap one_pos (fun _ => 0) n
  exact ⟨_, _, hp, hn, hc⟩
lemma Grow.covers (grow : Grow cost base stage step) (r : Radius)
    {ell : ℝ} (hell : 1 < ell) {n : ℕ} (hn : 0 < n) (hmesh : log ell / n ≤ r.inner) :
    ∃ hist, Covers r hist ell ∧ cost hist ≤ cost base + n * step := by
  let mesh := log ell / n
  have hell' : 0 < log ell := log_pos hell
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < mesh := div_pos hell' hn'
  obtain ⟨hist, _, hp, _, hc, _, ht⟩ :=
    assemble grow r 0 hell' (fun i => i * mesh) n
  refine ⟨hist, ?_, hc⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs' : 0 < s := one_pos.trans_le hs
  let k : ℕ := ⌊log s / mesh⌋₊
  have hk₁ : (k : ℝ) * mesh ≤ log s :=
    (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg (log_nonneg hs) hm.le))
  have hk₂ : log s < (k + 1 : ℝ) * mesh :=
    (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)
  let i := k % n
  let j := k / n
  have hdiv : (i : ℝ) + n * (j : ℝ) = k := by exact_mod_cast Nat.mod_add_div k n
  obtain ⟨a, ha⟩ := ht i (Nat.mod_lt k hn)
  have hpow : 0 < ell ^ (j + a) := pow_pos (one_pos.trans hell) _
  refine ⟨j + a, _, hp.used _ ha, Batch.mem_core.mpr ⟨div_pos hs' hpow, ?_⟩⟩
  simp only [log_div hs'.ne' hpow.ne', log_pow, Nat.cast_add]
  have hsub :
      log s - (j + a : ℝ) * log ell - (i * mesh - a * log ell) = log s - k * mesh := by
    rw [← hdiv, show log ell = mesh * n from (div_mul_cancel₀ _ hn'.ne').symm]
    ring
  rw [hsub, abs_of_nonneg (sub_nonneg.mpr hk₁)]
  exact le_trans (by linarith : log s - k * mesh ≤ mesh) hmesh
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Tune ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
open Filter Real
open scoped Topology
structure Resolution where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1 / 16
structure Resolution.Tuned (r : Resolution) (L B b : ℝ) : Prop where
  large : 2 ≤ b
  bound_pos : 0 < B
  cost_error : (L + B * (8 * r.η)) * (4 * r.η * B) + (B * (8 * r.η)) * B ≤ 1 / B
  entropy : 4 * (L / r.η ^ 2 + B) * (exp (-(3 * b)) * (2 * B)) ≤ 1 / B
  length : (L + B * (8 * r.η)) * 12 ≤ b
lemma Resolution.eventually_tuned (L : ℝ) (d : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∃ r : Resolution, r.Tuned L (b ^ d) b := by
  have base (k : ℕ) : Tendsto (fun b => exp (-b) * (b ^ d) ^ k) atTop (𝓝 0) := by
    simpa only [pow_mul, mul_comm] using tendsto_pow_mul_exp_neg_atTop_nhds_zero (d * k)
  have lengths : Tendsto (fun b => L + 8 * (exp (-b) * (b ^ d) ^ 1)) atTop (𝓝 L) := by
    simpa only [mul_zero, add_zero] using ((base 1).const_mul 8).const_add L
  have cost := (lengths.mul ((base 2).const_mul 4)).add ((base 3).const_mul 8)
  have fee := ((base 2).const_mul (8 * L)).add
    (((tendsto_exp_neg_atTop_nhds_zero.pow 2).mul (base 3)).const_mul 8)
  simp only [mul_zero, add_zero] at cost fee
  filter_upwards [eventually_ge_atTop 2, tendsto_exp_neg_atTop_nhds_zero.eventually_le_const
    (show (0 : ℝ) < 1 / 16 by norm_num), cost.eventually_le_const zero_lt_one,
    fee.eventually_le_const zero_lt_one, (lengths.mul_const 12).eventually_le_const
      (lt_add_one (L * 12)), eventually_ge_atTop (L * 12 + 1)]
    with b hb hsmall hcost hfee hlen hb'
  have hB : 0 < b ^ d := pow_pos (by linarith only [hb]) _
  refine ⟨⟨exp (-b), exp_pos _, hsmall⟩, hb, hB, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hB).mpr
    refine le_of_eq_of_le ?_ hcost
    dsimp
    ring
  · apply (le_div_iff₀ hB).mpr
    refine le_of_eq_of_le ?_ hfee
    dsimp
    rw [show -(3 * b) = ((3 : ℕ) : ℝ) * (-b) by norm_num, exp_nat_mul]
    field_simp
    ring
  · refine le_of_eq_of_le ?_ (hlen.trans hb')
    dsimp; ring
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Install ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real
variable {n : ℕ} {R L : Type}
variable (shape : Batch → Tent) (z : Fin n → L → R)
def fresh (block : Block) : Sensors R L where
  I := Fin block.length × Fin n
  tent i := shape (block.get i.1)
  z i := z i.2
def install (S : Sensors R L) : Hist → Sensors R L
  | [] => S
  | block :: hist => install S hist ++ fresh shape z block
variable {S : Sensors R L}
lemma install_has_old (hist : Hist) {w : L → R} {t : Tent} (h : S.Has w t) :
    (install shape z S hist).Has w t := by
  induction hist with
  | nil => exact h
  | cons _ _ ih => exact ih.inl _
lemma install_has (S : Sensors R L) (j : Fin n) {b : Batch} {hist : Hist}
    (hb : b ∈ hist.flatten) :
    (install shape z S hist).Has (z j) (shape b) := by
  induction hist with
  | nil => simp at hb
  | cons block hist ih =>
    rw [install]
    rw [List.flatten_cons, List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
      exact Sensors.Has.inr _ ⟨(i, j), rfl, rfl⟩
    · exact (ih hb).inl _
variable {r : Radius} {hist : Hist}
lemma Covers.install_covers {ell : ℕ} {v D : ℝ} (hc : Covers r hist ell)
    (hsmall : ∀ b, (shape b).Small D)
    (hcore : ∀ b, ∀ x ∈ b.core r, v * x ≤ (shape b).W x)
    (S : Sensors R L) (j : Fin n) :
    (install shape z S hist).CoversSmall (z j) ell v D := by
  filter_upwards [hc] with x hx
  obtain ⟨k, b, hb, hx⟩ := hx
  exact ⟨k, shape b, install_has shape z S j hb, hsmall b, hcore b _ hx⟩
variable {block : Block} {lo hi : ℝ}
private lemma sum_inv_left (r : Radius) (hlo : 0 < lo)
    (hb : ∀ b ∈ block, lo ≤ b.scale) :
    ∑ i : (fresh shape z block).I, 1 / (block.get i.1).left r ≤
      n * (block.length * (2 / lo)) := by
  have card : Fintype.card (fresh shape z block).I = block.length * n := by
    change Fintype.card (Fin block.length × Fin n) = _
    simp
  calc
    _ ≤ ∑ _i : (fresh shape z block).I, 2 / lo := by
      refine Finset.sum_le_sum fun i _ => (div_le_div_iff₀ (Batch.left_pos ..) hlo).mpr ?_
      have mem : block.get i.1 ∈ block := List.mem_iff_get.mpr ⟨_, rfl⟩
      linarith [(block.get i.1).half_scale_le_left r, hb _ mem]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, Nat.cast_mul]
      ring
lemma normalize_bound (r : Radius) {before after U gain : ℝ} (hU : 0 ≤ U)
    (hg : 2 ≤ gain) (hn : 0 < n) (hlo : 0 < lo) (hhi : 0 < hi)
    (hb : ∀ b ∈ block, lo ≤ b.scale)
    (h : gain / 2 * (after - before) ≤ hi * (U + 4 * exp (-gain / 2) *
      ∑ i : (fresh shape z block).I, 1 / (block.get i.1).left r)) :
    after / n ≤ before / n + hi * (U / n) +
      8 * exp (-gain / 2) * block.length * (hi / lo) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rcases le_total after before with hab | hba
  · exact (div_le_div_of_nonneg_right hab hn'.le).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  rw [add_assoc, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hn']
  refine (le_mul_of_one_le_left (sub_nonneg.mpr hba)
    (show 1 ≤ gain / 2 by linarith)).trans (h.trans ?_)
  calc
    _ ≤ hi * (U + 4 * exp (-gain / 2) * (n * (block.length * (2 / lo)))) := by
      gcongr
      exact sum_inv_left shape z r hlo hb
    _ = _ := by field_simp; ring
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Near ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent
open Real
variable {a C S : ℝ}
def near (ha : 0 < a) (hC : a < C) (hS : 0 < S) : Tent :=
  have hC' := ha.trans hC
  have hp := mul_pos hC' hS
  .straight ⟨a + C, -(C * S)⟩ ⟨a - C, C * S⟩ (add_pos ha hC') (sub_neg.mpr hC)
    (neg_neg_of_pos hp) ((neg_neg_of_pos hp).trans hp)
variable (ha : 0 < a) (hC : a < C) (hS : 0 < S) {s r : ℝ}
lemma f_near (s : ℝ) : (near ha hC hS).f s = a * s + C * (s - S) := by
  simp only [near, f_straight, Line.mk_apply]
  ring
lemma g_near (s : ℝ) : (near ha hC hS).g s = a * s - C * (s - S) := by
  simp only [near, g_straight, Line.mk_apply]
  ring
lemma W_near (s : ℝ) : (near ha hC hS).W s = a * s - C * |s - S| := by
  rw [W, f_near, g_near, sub_eq_add_neg (a * s), min_add_add_left]
  have hm (x : ℝ) : min x (-x) = -|x| := by
    change min x (-x) = -max x (-x)
    simpa only [min_comm, neg_neg] using min_neg_neg x (-x)
  rw [hm, abs_mul, abs_of_pos (ha.trans hC)]
  rfl
lemma near_left (hs : s < S) : (near ha hC hS).f s < (near ha hC hS).g s := by
  rw [f_near, g_near]
  linarith only [mul_neg_of_pos_of_neg (ha.trans hC) (sub_neg.mpr hs)]
lemma near_right (hs : S < s) : (near ha hC hS).g s < (near ha hC hS).f s := by
  rw [f_near, g_near]
  linarith only [mul_pos (ha.trans hC) (sub_pos.mpr hs)]
lemma near_peak (s : ℝ) : (near ha hC hS).W s ≤ a * S := by
  rw [W_near]
  have : a * (s - S) ≤ C * |s - S| := calc
    _ ≤ a * |s - S| := mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hC.le (abs_nonneg _)
  linarith only [this]
lemma near_validCut (hs : 0 < s) (hs' : s ≤ S / 2) : (near ha hC hS).ValidCut s := by
  refine ⟨hs, ?_, (near_left _ _ _ (hs'.trans_lt (half_lt_self hS))).le⟩
  rw [f_near]
  have hn : s - S ≤ -s := by linarith
  linarith only [mul_le_mul_of_nonneg_left hn (ha.trans hC).le,
    mul_le_mul_of_nonneg_right hC.le hs.le]
lemma near_reach (hs : 0 < s) (hr : r ≤ 1) (h : |log s - log S| ≤ r) :
    (a - C * (2 * r)) * s ≤ (near ha hC hS).W s := by
  rw [W_near, sub_mul, mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (abs_sub_le_of_log_close hs hS hr h) (ha.trans hC).le) _
lemma near_support (hr : r ≤ 1) (hsteep : 2 * a < C * r)
    (h : 0 ≤ (near ha hC hS).W s) : 0 < s ∧ |log s - log S| < r := by
  let t := near ha hC hS
  have hs : 0 < s :=
    lt_of_not_ge fun hn => (not_lt_of_ge (h.trans (min_le_left _ _)))
      ((t.f_mono hn).trans_lt t.f_neg)
  refine ⟨hs, lt_of_not_ge fun hfar => ?_⟩
  rw [W_near, sub_nonneg] at h
  have hd := le_abs_sub_of_log_far hs hS hr hfar
  linarith only [h, mul_le_mul_of_nonneg_left hd (ha.trans hC).le,
    mul_lt_mul_of_pos_right hsteep hs]
lemma near_small :
    let t := near ha hC hS
    |t.row.a| ≤ 2 * C ∧ (∀ i, |(t.head i).a| ≤ 2 * C) ∧ ∀ j, |(t.side j).a| ≤ 2 * C := by
  refine ⟨?_, fun _ => ?_, fun j => Empty.elim j⟩
  · change |a - C| ≤ 2 * C
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change |a + C| ≤ 2 * C
    exact abs_le.mpr ⟨by linarith, by linarith⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Tents ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real
variable (r : Radius) (b : Batch)
private def steep (r : Radius) : ℝ := 4 / r.outer
private lemma steep_pos : 0 < steep r := div_pos (by norm_num) r.outer_pos
private lemma depth_lt : b.stage.depth < steep r :=
  lt_of_le_of_lt b.stage.depth_bounds.2
    ((lt_div_iff₀ r.outer_pos).mpr (by linarith [r.outer_small]))
def shape : Tent :=
  Tent.near (lt_of_lt_of_le (by norm_num) b.stage.depth_bounds.1)
    (depth_lt r b) b.scale_pos
def bound : ℝ := 2 * steep r
lemma bound_pos : 0 < bound r := mul_pos (by norm_num) (steep_pos r)
lemma shape_small : (shape r b).Small (bound r) := Tent.near_small ..
variable {r b} {x : ℝ}
private lemma shape_neg (h : r.outer ≤ |log x - b.center|) :
    (shape r b).W x < 0 := by
  by_contra! hn
  have steep' : 2 * b.stage.depth < steep r * r.outer := by
    rw [steep, div_mul_cancel₀ _ r.outer_pos.ne']
    linarith [b.stage.depth_bounds.2]
  rw [← b.log_scale] at h
  exact h.not_gt (Tent.near_support _ _ _ (by linarith [r.outer_small]) steep' hn).2
lemma shape_window (r : Radius) {hi : ℝ} (hhi : b.scale ≤ hi) :
    (shape r b).Window (b.left r) (b.right r) hi := by
  have hl : (shape r b).f (b.left r) < (shape r b).g (b.left r) :=
    Tent.near_left _ _ _ (b.left_lt_scale r)
  have hr : (shape r b).g (b.right r) < (shape r b).f (b.right r) :=
    Tent.near_right _ _ _ (b.scale_lt_right r)
  refine ⟨b.left_pos r, (b.left_lt_scale r).trans (b.scale_lt_right r), ?_, hl, ?_, ?_⟩
  · rw [← min_eq_left hl.le]
    apply shape_neg
    rw [Batch.left, log_exp]
    exact le_abs.mpr (Or.inr (by linarith))
  · rw [← min_eq_right hr.le]
    apply shape_neg
    rw [Batch.right, log_exp]
    exact le_abs.mpr (Or.inl (by linarith))
  · intro s
    refine (Tent.near_peak _ _ _ s).trans_lt (lt_of_lt_of_le ?_ hhi)
    exact mul_lt_of_lt_one_left b.scale_pos (by linarith [b.stage.depth_bounds.2])
private lemma shape_high (hx : x ∈ b.core r) :
    (3 / 4 * b.stage.depth) * x ≤ (shape r b).W x := by
  obtain ⟨hx₀, hx⟩ := Batch.mem_core.mp hx
  rw [← b.log_scale] at hx
  refine le_trans ?_ (Tent.near_reach _ _ _ hx₀ (by linarith [r.inner_small]) hx)
  refine mul_le_mul_of_nonneg_right ?_ hx₀.le
  rw [show steep r * (2 * r.inner) = 8 / 1000 by
    unfold steep Radius.inner
    have := r.outer_pos
    field_simp
    ring]
  linarith [b.stage.depth_bounds.1]
lemma shape_high_core (hx : x ∈ b.core r) :
    1 / 100 * x ≤ (shape r b).W x :=
  le_trans (mul_le_mul_of_nonneg_right (by linarith [b.stage.depth_bounds.1])
    (Batch.mem_core.mp hx).1.le) (shape_high hx)
private lemma shape_low (hx : x ∈ b.window r) :
    (shape r b).W x + b.left r / 100 ≤ (b.stage.depth + 1 / 100) * x := by
  rw [shape, Tent.W_near]
  linarith [hx.1, mul_nonneg (steep_pos r).le (abs_nonneg (x - b.scale))]
lemma shape_low_core (hx : x ∈ b.window r) :
    (shape r b).W x + b.left r / 100 ≤ 3 / 4 * x :=
  (shape_low hx).trans (mul_le_mul_of_nonneg_right (by linarith [b.stage.depth_bounds.2])
    (Batch.mem_window.mp hx).1.le)
lemma shape_low_boost {b₀ : Batch} (hback : b₀.stage.CanBack b.stage)
    (hx : 0 < x) {p : ℝ} (hp : 0 < p) (hxp : x * p ∈ b₀.halfCore r)
    {y : ℝ} (hy : y ∈ b.window r) (hnear : |log y - log x| ≤ r.inner / 2) :
    (shape r b).W y + b.left r / 100 ≤ (shape r b₀).W (p * y) / p := by
  have hy₀ := (Batch.mem_window.mp hy).1
  have hcore : p * y ∈ b₀.core r := by
    refine Batch.core_of_near_halfCore hxp (mul_pos hp hy₀) ?_
    rwa [mul_comm p y, log_mul hy₀.ne' hp.ne', log_mul hx.ne' hp.ne',
      add_sub_add_right_eq_sub]
  refine (shape_low hy).trans ((le_div_iff₀ hp).mpr (le_trans ?_ (shape_high hcore)))
  rw [mul_assoc, mul_comm y p]
  refine mul_le_mul_of_nonneg_right ?_ (mul_pos hp hy₀).le
  unfold Stage.CanBack at hback
  linarith [b₀.stage.depth_bounds.1]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Net ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
open Primes Real Set
variable (r : Resolution)
private lemma mesh_pos : 0 < r.η ^ 2 := pow_pos r.pos _
private lemma grid {a b x d : ℝ} (hd : 0 < d) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ i : Fin (⌊(b - a) / d⌋₊ + 1), |x - (a + i.val * d)| ≤ d := by
  have hb' := Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub_right hb a) hd.le)
  refine ⟨⟨_, Nat.lt_succ_of_le hb'⟩, ?_⟩
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hd.le))
  have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((x - a) / d))
  dsimp
  exact abs_le.mpr ⟨by linarith, by linarith⟩
def Index (B : Band) : Type :=
  Σ I : B.intervals, Fin (⌊(log I.val.2 - log I.val.1) / r.η ^ 2⌋₊ + 1)
instance (B : Band) : Fintype (r.Index B) := by unfold Index; infer_instance
private lemma ratio_nonneg {B : Band} (I : ℝ × ℝ) (hI : I ∈ B.intervals) :
    0 ≤ (log I.2 - log I.1) / r.η ^ 2 :=
  div_nonneg (sub_nonneg.mpr (log_le_log (B.pos I hI) (B.lt I hI).le)) r.mesh_pos.le
lemma index_card_le (B : Band) :
    Fintype.card (r.Index B) ≤ B.logLength / r.η ^ 2 + B.card := by
  have hcard : Fintype.card (r.Index B) = ∑ I : B.intervals,
      Fintype.card (Fin (⌊(log I.val.2 - log I.val.1) / r.η ^ 2⌋₊ + 1)) :=
    Fintype.card_sigma
  simp only [hcard, Fintype.card_fin, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∑ I : B.intervals, ((log I.val.2 - log I.val.1) / r.η ^ 2 + 1) :=
      Finset.sum_le_sum fun I _ => add_le_add_left (Nat.floor_le (r.ratio_nonneg _ I.property)) _
    _ = _ := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_coe_sort B.intervals (fun I => log I.2 - log I.1)]
      simp [Band.logLength, Band.card]
variable {B : Band} {x : ℝ}
private def center (j : r.Index B) : ℝ := exp (log j.1.val.1 + j.2.val * r.η ^ 2)
private lemma center_pos (j : r.Index B) : 0 < r.center j := exp_pos _
private lemma center_mem (j : r.Index B) : r.center j ∈ B.carrier := by
  obtain ⟨⟨I, hI⟩, ⟨n, hn⟩⟩ := j
  apply B.interval_subset hI
  have hp := B.pos I hI
  change exp (log I.1 + n * r.η ^ 2) ∈ Icc I.1 I.2
  constructor
  · rw [← log_le_iff_le_exp hp]
    exact le_add_of_nonneg_right (by positivity)
  · rw [← le_log_iff_exp_le (hp.trans (B.lt I hI))]
    exact add_le_of_le_sub_left ((le_div_iff₀ r.mesh_pos).mp
      ((Nat.le_floor_iff (r.ratio_nonneg I hI)).mp (Nat.le_of_lt_succ hn)))
private lemma net (hx : x ∈ B.carrier) :
    ∃ j : r.Index B, |log x - log (r.center j)| ≤ r.η ^ 2 := by
  obtain ⟨I, hI, hlo, hhi⟩ := B.mem_carrier.mp hx
  obtain ⟨i, hi⟩ := grid r.mesh_pos (log_le_log (B.pos I hI) hlo)
    (log_le_log (B.pos_of_mem hx) hhi)
  exact ⟨⟨⟨I, hI⟩, i⟩, by simpa only [center, log_exp] using hi⟩
variable {v s : ℝ}
lemma factor_le : 1 + 4 * r.η ≤ 3 / 2 := by linarith [r.small]
private lemma slope_lt (hv : 0 < v) : (1 + 4 * r.η) * v < v / r.η := by
  rw [lt_div_iff₀ r.pos, mul_right_comm]
  apply mul_lt_of_lt_one_left hv
  nlinarith [r.pos, r.small]
def tent (hv : 0 < v) (j : r.Index B) : Tent :=
  Tent.near (mul_pos (by have := r.pos; positivity) hv) (r.slope_lt hv) (r.center_pos j)
variable (hv : 0 < v)
lemma validCut {f : ℝ} (hf : 0 < f) (hf' : ∀ y ∈ B.carrier, f ≤ y) (j : r.Index B) :
    (r.tent hv j).ValidCut (f / 2) :=
  Tent.near_validCut _ _ _ (half_pos hf) (by gcongr; exact hf' _ (r.center_mem j))
lemma ceiling (j : r.Index B) (s : ℝ) :
    (r.tent hv j).W s ≤ (1 + 4 * r.η) * v * s := by
  rw [tent, Tent.W_near]
  exact sub_le_self _ (mul_nonneg (div_pos hv r.pos).le (abs_nonneg _))
lemma reach (hx : x ∈ B.carrier) (hs : 0 < s) (h : |log s - log x| ≤ r.η ^ 2) :
    ∃ j : r.Index B, v * s ≤ (r.tent hv j).W s := by
  obtain ⟨j, hj⟩ := r.net hx
  have he : (1 + 4 * r.η) * v - v / r.η * (2 * (r.η ^ 2 + r.η ^ 2)) = v := by
    field_simp [r.pos.ne']
    ring
  exact ⟨j, le_trans (le_of_eq (congrArg (· * s) he.symm)) (Tent.near_reach _ _ _ hs
    (by nlinarith [r.pos, r.small]) ((abs_sub_le _ _ _).trans (add_le_add h hj)))⟩
lemma support (j : r.Index B) (h : 0 ≤ (r.tent hv j).W s) :
    0 < s ∧ ∃ x ∈ B.carrier, |log s - log x| ≤ 4 * r.η := by
  rw [tent] at h
  have hsteep : 2 * ((1 + 4 * r.η) * v) < v / r.η * (4 * r.η) := by
    rw [show v / r.η * (4 * r.η) = 4 * v by field_simp [r.pos.ne'], ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith [r.small]) hv
  obtain ⟨hs, hd⟩ := Tent.near_support _ _ _ (by linarith [r.small]) hsteep h
  exact ⟨hs, _, r.center_mem j, hd.le⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Box ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Module
variable {K : Type*} [Field K] [NumberField K] {x y : 𝓞 K} {h : ℝ}
lemma absNorm_span_eq_prod (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) =
      ∏ v : InfinitePlace K, v x ^ v.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Ideal.absNorm_span_singleton,
    Nat.cast_natAbs]
  norm_cast
lemma WidthLE.absNorm_span_le (hx : WidthLE x h) :
    Ideal.absNorm (Ideal.span {x}) ≤ Real.exp (finrank ℚ K * h) := by
  rw [absNorm_span_eq_prod, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun v _ => pow_nonneg (apply_nonneg v _) _)
    (fun v _ => pow_le_pow_left₀ (apply_nonneg v _) (hx.place v) _)
lemma WidthLE.eq_of_sub_mem (hx : WidthLE x h) (hy : WidthLE y h) {I : Ideal (𝓞 K)}
    (hi : Real.exp (finrank ℚ K * (h + Real.log 2)) < Ideal.absNorm I) (he : x - y ∈ I) :
    x = y := by
  by_contra hne
  have hp : 0 < Ideal.absNorm (Ideal.span {x - y}) := by
    rwa [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff,
      Ideal.span_singleton_eq_bot, sub_eq_zero]
  have hle := Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem I).mpr he))
  exact not_le_of_gt hi ((Nat.cast_le.mpr hle).trans (hx.sub_same hy).absNorm_span_le)
lemma WidthLE.eq_of_map_eq (hx : WidthLE x h) (hy : WidthLE y h)
    {m : ℕ} (hm : 0 < m) (hl : finrank ℚ K * (h + Real.log 2) < Real.log m)
    (f : 𝓞 K →+* ZMod m) (he : f x = f y) : x = y := by
  apply hx.eq_of_sub_mem hy (I := RingHom.ker f) _ (by rw [RingHom.mem_ker, map_sub, he, sub_self])
  have e : Ideal.absNorm (RingHom.ker f) = m :=
    (Nat.card_congr
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)).toEquiv).trans
      (Nat.card_zmod _)
  rw [e]
  exact (Real.lt_log_iff_exp_lt (by positivity)).mp hl
abbrev WidthBox (K : Type*) [Field K] [NumberField K] (h : ℝ) :=
  {x : 𝓞 K // WidthLE x h}
private lemma box_bound (K : Type*) [Field K] [NumberField K] (h : ℝ) :
    Finite (WidthBox K h) ∧
    Nat.card (WidthBox K h) ≤ (2 * Real.exp h + 1) ^ finrank ℚ K := by
  let m := ⌊2 * Real.exp h⌋₊ + 1
  have hm : 2 * Real.exp h < m := by
    simpa [m] using Nat.lt_floor_add_one (2 * Real.exp h)
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have e : Ideal.absNorm I = m ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hi : Real.exp (finrank ℚ K * (h + Real.log 2)) < Ideal.absNorm I := by
    rw [e, Nat.cast_pow, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num), mul_comm]
    exact pow_lt_pow_left₀ hm (by positivity) Module.finrank_pos.ne'
  have : Finite (𝓞 K ⧸ I) := Nat.card_pos_iff.mp (show 0 < Ideal.absNorm I from
    Nat.cast_pos.mp ((Real.exp_pos _).trans hi)) |>.2
  let f : WidthBox K h → 𝓞 K ⧸ I := fun x => Ideal.Quotient.mk I x.val
  have hinj : Function.Injective f := fun x y he =>
    Subtype.ext (x.prop.eq_of_sub_mem y.prop hi (Ideal.Quotient.eq.mp he))
  refine ⟨Finite.of_injective f hinj, ?_⟩
  have hc : Nat.card (WidthBox K h) ≤ Ideal.absNorm I :=
    show _ ≤ Nat.card (𝓞 K ⧸ I) from Nat.card_le_card_of_injective f hinj
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [e, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by simpa [m] using Nat.floor_le (by positivity : 0 ≤ 2 * Real.exp h)) _
instance : Finite (WidthBox K h) := (box_bound K h).1
instance : Nonempty (WidthBox K h) := ⟨0, WidthLE.zero⟩
lemma log_card_widthBox_le (K : Type*) [Field K] [NumberField K] {h : ℝ} (hh : 0 ≤ h) :
    Real.log (Nat.card (WidthBox K h)) ≤ finrank ℚ K * (h + Real.log 3) := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos), Real.exp_nat_mul, Real.exp_add,
    Real.exp_log (by norm_num)]
  exact (box_bound K h).2.trans
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp h]) _)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box ===
section
open Filter Real
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
structure Box (R : Type*) [CommRing R] where
  B : ℕ
  W : Finset R
  C : Finset R
  Z : Finset R
  Z' : Finset R
  pos : 0 < B
  nonempty_W : W.Nonempty
  nonempty_Z : Z.Nonempty
  zero_notMem_C : 0 ∉ C
  card : B * W.card < C.card
  affine (z : Z) (c : C) (w : W) : (z : R) + (c : R) * (w : R) ∈ Z'
section
namespace Box
variable {R : Type*} [CommRing R] (b : Box R)
theorem nonempty_C : b.C.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) b.card)
instance : Nonempty b.C := b.nonempty_C.to_subtype
instance : Nonempty b.W := b.nonempty_W.to_subtype
instance : Nonempty b.Z := b.nonempty_Z.to_subtype
def line (z : b.Z) (c : b.C) (w : b.W) : b.Z' := ⟨_, b.affine z c w⟩
instance : Nonempty b.Z' := by
  obtain ⟨z⟩ := (inferInstance : Nonempty b.Z)
  obtain ⟨c⟩ := (inferInstance : Nonempty b.C)
  obtain ⟨w⟩ := (inferInstance : Nonempty b.W)
  exact ⟨b.line z c w⟩
end Box
end
private lemma small_growth {n : ℕ} (f : ℕ → ℝ) (hn : 0 < n)
    {ε : ℝ} (h : f n ≤ f 0 + n * ε) : ∃ i < n, f (i + 1) ≤ f i + ε := by
  by_contra! h'
  have ht : ∑ _i ∈ Finset.range n, ε < ∑ i ∈ Finset.range n, (f (i + 1) - f i) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
      (by intro i hi; specialize h' i (Finset.mem_range.mp hi); linarith)
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  linarith
variable {R : Type*} [CommRing R] [CharZero R]
private theorem exists_box_aux
    (hgrowth : ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, 0 ≤ h → ∃ S : Finset R,
      (∀ x, x ∈ S ↔ WidthLE x h) ∧ log S.card ≤ D * (h + 2))
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∃ b : Box R,
      (∀ x : R, WidthLE x (H * m) → x ∈ b.W) ∧ (∀ z ∈ b.Z, WidthLE z (K * m)) ∧
      log b.C.card ≤ b.B * ε ∧ log b.Z'.card ≤ log b.Z.card + ε := by
  classical
  obtain ⟨D, hD, hD'⟩ := hgrowth
  let A := D * (H + 2) + 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := H + A + 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have big (x : ℝ) : ∀ᶠ m : ℕ in atTop, x ≤ m * ε := by
    filter_upwards
      [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (x / ε))]
      with m hm using (div_le_iff₀ hε).mp hm
  filter_upwards [eventually_ge_atTop 1, big A, big (D * (K + 2))] with m hm ha hk
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let B := m ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have small (x : ℝ) (hx : x ≤ m * ε) : x * m ≤ B * ε := by
    dsimp [B]
    push_cast
    nlinarith
  have grows_small : log (B + 1) ≤ 2 * m := by
    rw [log_le_iff_le_exp (by positivity), two_mul, exp_add]
    dsimp [B]
    push_cast
    nlinarith [add_one_le_exp (m : ℝ)]
  obtain ⟨W, hW, hg⟩ := hD' (H * m) (by positivity)
  have hn : W.Nonempty := ⟨0, (hW 0).mpr WidthLE.zero⟩
  let C : Finset R := (Finset.Ioc 0 ((B + 1) * W.card)).image Nat.cast
  have hC : C.card = (B + 1) * W.card := by
    simp [C, Finset.card_image_of_injective _ Nat.cast_injective]
  have hC0 : 0 ∉ C := by simp [C]
  have hCpos : 0 < (C.card : ℝ) := by have := hn.card_pos; rw [hC]; positivity
  have hCwidth : log C.card ≤ A * m := by
    have := hn.card_pos
    rw [hC, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
    refine (add_le_add grows_small hg).trans ?_
    dsimp [A]
    nlinarith
  let s (i : ℕ) := H * m + A * m + log (i + 1)
  choose Z hZ hgZ using fun i => hD' (s i) (by
    dsimp [s]
    exact add_nonneg (by positivity) (log_nonneg (by simp)))
  have hnZ (i : ℕ) : (Z i).Nonempty := ⟨0, (hZ _ 0).mpr WidthLE.zero⟩
  have swidth (i : ℕ) (hi : i ≤ B) : s i ≤ K * m := by
    have := log_le_log (x := i + 1) (y := B + 1) (by positivity) (by gcongr)
    dsimp [s, K]
    linarith
  obtain ⟨i, hi, hz⟩ := small_growth (fun i => log (Z i).card) hB (ε := ε) (by
    have : 0 ≤ log (Z 0).card := log_nonneg (by exact_mod_cast (hnZ 0).card_pos)
    refine le_add_of_nonneg_of_le this ((hgZ B).trans (le_trans ?_ (small _ hk)))
    rw [mul_assoc]
    gcongr
    linarith [swidth B le_rfl])
  refine ⟨⟨B, W, C, Z i, Z (i + 1), hB, hn, hnZ i, hC0, ?_, ?_⟩, (fun x => (hW x).mpr),
    ?_, hCwidth.trans (small _ ha), hz⟩
  · rw [hC, add_mul]
    simpa using hn.card_pos
  · intro z c w
    apply (hZ _ _).mpr
    have hc : WidthLE (c : R) (A * m) := by
      obtain ⟨n, hn', hn⟩ := Finset.mem_image.mp c.2
      rw [← hn]
      apply WidthLE.natCast
      refine le_trans ?_ ((log_le_iff_le_exp hCpos).mp hCwidth)
      rw [hC]
      exact_mod_cast (Finset.mem_Ioc.mp hn').2
    apply ((hZ i z).mp z.2).add_of_le (hc.mul ((hW w).mp w.2))
    simp only [s, exp_add]
    rw [exp_log (by positivity), exp_log (by positivity)]
    push_cast
    exact le_of_eq (by ring)
  · intro z hz
    exact ((hZ i z).mp hz).mono (swidth i hi.le)
open NumberField
theorem exists_box (K : Type*) [Field K] [NumberField K]
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ b : Box (𝓞 K),
      (∀ x : 𝓞 K, WidthLE x (H * m) → x ∈ b.W) ∧
      (∀ (p : ℕ), 0 < p → (m : ℝ) ^ 2 ≤ log p →
        ∀ φ : 𝓞 K →+* ZMod p, Function.Injective (fun z : b.Z => φ z)) ∧
      log b.C.card ≤ b.B * ε ∧ log b.Z'.card ≤ log b.Z.card + ε := by
  obtain ⟨C, _, hC⟩ := exists_box_aux (R := 𝓞 K) (by
    refine ⟨Module.finrank ℚ K, by positivity, ?_⟩
    intro h hh
    have hf : Set.Finite {x : 𝓞 K | WidthLE x h} := by
      exact Set.finite_coe_iff.mp (inferInstanceAs (Finite (WidthBox K h)))
    refine ⟨hf.toFinset, by simp, ?_⟩
    let := hf.fintype
    rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
    refine (log_card_widthBox_le K hh).trans ?_
    gcongr
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]) H hH ε hε
  filter_upwards [hC, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (Module.finrank ℚ K * (C + 1))), eventually_ge_atTop 1]
    with m hb hm h1
  obtain ⟨b, hW, hZ, h⟩ := hb
  refine ⟨b, hW, ?_, h⟩
  intro p hp hpm φ x y hxy
  refine Subtype.ext ((hZ x x.2).eq_of_map_eq (hZ y y.2) hp (lt_of_lt_of_le ?_ hpm) φ hxy)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast h1
  have hlog : log 2 ≤ (m : ℝ) := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  nlinarith
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Schedule ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {q : ℕ} {P : ScaleParams}
def radius (P : ScaleParams) : Radius where
  outer := min (1 / 4) (P.c / 4)
  outer_pos := lt_min (by norm_num) (by have := P.c_pos; positivity)
  outer_small := min_le_left ..
def Density (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ (B : Band) (c : ℝ), c < B.logLength / d →
    ∀ᶠ x in 𝓝[>] (0 : ℝ), c ≤ B.weight x w
structure Surplus (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ)
    (hist : Hist) (block : Block) (boost : Band) (gain lo hi : ℝ) : Prop where
  gain_ge : 2 ≤ gain
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  bounds : ∀ b ∈ block, b.scale ∈ Set.Icc lo hi
  disjoint : Disjoint s.core.carrier boost.carrier
  backing : ∀ b ∈ block, ∀ t ∈ boost.carrier, backed (radius P) hist b.stage t
  cutoff : ∀ b ∈ block, ∀ x ∈ b.window (radius P), ∀ p,
    p ∈ s.core.primes x ∨ p ∈ boost.primes x → s.m < p.val
  enough : ∀ b ∈ block, ∀ x ∈ b.window (radius P),
    h + gain ≤ s.m * s.core.weight x wa + boost.weight x wb
def Step (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ) (cost : Hist → ℝ) : Prop :=
  ∀ hist, ∃ U : ℝ, (hist = [] → U ≤ budget s) ∧
    ∀ {block boost gain lo hi}, Surplus s wa wb h hist block boost gain lo hi →
      cost (block :: hist) ≤ cost hist + hi * U +
        8 * exp (-gain / 2) * block.length * (hi / lo)
def Schedules (s : Scale q P) (d : ℕ) (C : ℝ) : Prop :=
  ∀ {wa wb : Nat.Primes → ℝ}, Density d wa → Density d wb →
    BandExcess s.b s.m q s.H s.core d wa →
    ∀ {cost : Hist → ℝ}, Step s wa wb (height s d C) cost →
      ∀ {ell : ℝ}, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
        ∃ hist, Covers (radius P) hist ell ∧ cost hist ≤ cost [] + 3
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {r : Radius} {cap : ℝ} {stage stage' : Stage} {hist : Hist} {centers : Finset ℝ}
variable {q : ℕ} {P : ScaleParams}
private def halfPair (r : Radius) (z : ℝ) : ℝ × ℝ :=
  (exp (z - r.inner / 2), exp (z + r.inner / 2))
private lemma halfPair_injective (r : Radius) : Function.Injective (halfPair r) := by
  intro x y he
  exact sub_left_inj.mp (exp_injective (congrArg Prod.fst he))
private def boostBand (hp : Pool r cap stage hist centers) : Band where
  intervals := centers.image (halfPair r)
  pos i hi := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact exp_pos _
  lt i hi := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact exp_lt_exp.mpr (by linarith [r.inner_pos])
  separated i hi j hj hne := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    have hap := hp.apart hz hy (fun e => hne (congrArg _ e))
    rcases le_abs.mp hap with h | h
    · exact Or.inr (exp_le_exp.mpr (by linarith [r.inner_pos]))
    · exact Or.inl (exp_le_exp.mpr (by linarith [r.inner_pos]))
private lemma Pool.boost (hp : Pool r cap stage hist centers) (hnext : stage.CanBack stage') :
    ∃ B : Band, B.logLength = r.inner * centers.card ∧
      ∀ t ∈ B.carrier, t ≤ exp cap ∧ backed r hist stage' t := by
  refine ⟨boostBand hp, ?_, ?_⟩
  · simp only [Band.logLength, boostBand, Finset.sum_image (halfPair_injective r).injOn]
    simp only [halfPair, log_exp, show ∀ z : ℝ, z + r.inner / 2 - (z - r.inner / 2) = r.inner
      by intros; ring]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro t ht
    obtain ⟨i, hi, ht⟩ := (boostBand hp).mem_carrier.mp ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨ht.2.trans ?_, _, hp.used z hz, hnext, ht⟩
    exact exp_le_exp.mpr (by linarith [hp.bound z hz, r.inner_pos])
private lemma cutoff_small (B : Band) (m : ℕ) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ p ∈ B.primes x, m < p.val := by
  rcases Set.eq_empty_or_nonempty B.carrier with he | hne
  · simp [Band.mem_primes, he]
  obtain ⟨a, ha, hmin⟩ := B.isCompact.exists_isLeast hne
  have ev : ∀ᶠ x : ℝ in 𝓝 0, x * m < a :=
    (continuous_id'.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using B.pos_of_mem ha))
  filter_upwards [self_mem_nhdsWithin, ev.filter_mono nhdsWithin_le_nhds] with x hx hx' p hp
  exact_mod_cast (mul_lt_mul_iff_right₀ (show 0 < x from hx)).mp
    (hx'.trans_le (hmin (B.mem_primes.mp hp)))
private lemma eventually_window {M : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, M x)
    (r : Radius) (stage : Stage) :
    ∀ᶠ z in atBot, ∀ x ∈ (Batch.mk stage z).window r, M x := by
  obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [eventually_lt_atBot (log a - r.outer)] with z hz x hx
  refine hsub ⟨(Batch.mem_window.mp hx).1, hx.2.trans_lt ?_⟩
  exact (lt_log_iff_exp_lt ha).mp (lt_sub_iff_add_lt.mp hz)
variable {d : ℕ} {C gain : ℝ} {wa wb : Nat.Primes → ℝ}
private lemma enough_small (s : Scale q P) (B : Band)
    (hd : 0 < d) (ha : Density d wa) (hb : Density d wb)
    (hh : C * √(log s.m) + gain + 2 ≤ B.logLength / d) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), height s d C + gain ≤
      s.m * s.core.weight x wa + B.weight x wb := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (by exact_mod_cast s.m_ge)
  have hd0 := one_pos.trans_le hd'
  have hm0 := one_pos.trans hm
  have hcore : log q / d - 1 / s.m < s.core.logLength / d := calc
    _ < (log q - 1 / (s.m : ℝ) ^ 3) / d := by
      rw [sub_div, sub_lt_sub_iff_left, div_div]
      exact one_div_lt_one_div_of_lt hm0 ((lt_self_pow₀ hm (by decide)).trans_le
        (le_mul_of_one_le_right (by positivity) hd'))
    _ ≤ _ := div_le_div_of_nonneg_right s.regL.core_length hd0.le
  filter_upwards [ha _ _ hcore, hb B (B.logLength / d - 1) (by linarith)] with x hxa hxb
  have hxa' := mul_le_mul_of_nonneg_left hxa hm0.le
  rw [mul_sub, mul_one_div_cancel hm0.ne'] at hxa'
  unfold height
  linarith
lemma Pool.propagate (s : Scale q P)
    (hp : Pool (radius P) cap stage hist centers) (hcap : exp cap < 1 / s.b)
    (hd : 0 < d) (ha : Density d wa) (hb : Density d wb)
    {cost : Hist → ℝ} (hstep : Step s wa wb (height s d C) cost)
    (hnext : stage.CanBack stage') (hg : 2 ≤ gain)
    (hh : C * √(log s.m) + gain + 2 ≤ (radius P).inner * centers.card / d) :
    Grow cost hist stage' (9 * exp (-gain / 2)) := by
  intro hist' hsub
  obtain ⟨U, _, hcost⟩ := hstep hist'
  have hp' : Pool (radius P) cap stage hist' centers :=
    ⟨hp.apart, hp.bound, fun z hz => hsub (hp.used z hz)⟩
  obtain ⟨B, hlen, hB⟩ := hp'.boost hnext
  have dis : Disjoint s.core.carrier B.carrier :=
    Set.disjoint_left.mpr fun t ht ht' =>
      ((hB t ht').1.trans_lt hcap).not_ge (s.regL.subset (s.regL.core_subset ht)).1
  have good := (enough_small s B hd ha hb (by rw [hlen]; exact hh)).and
    ((cutoff_small s.core s.m).and (cutoff_small B s.m))
  have cheap : ∀ᶠ z in atBot, exp z * U ≤ exp (-gain / 2) :=
    (tendsto_exp_atBot.mul_const U).eventually
      (ge_mem_nhds (by rw [zero_mul]; exact exp_pos _))
  filter_upwards [eventually_window good (radius P) stage', cheap] with z hz hcheap
  have hsur : Surplus s wa wb (height s d C) hist' [⟨stage', z⟩] B gain (exp z) (exp z) := by
    refine ⟨hg, exp_pos _, exp_pos _, ?_, dis, ?_, ?_, ?_⟩ <;>
      simp only [List.mem_singleton, forall_eq]
    · exact ⟨le_rfl, le_rfl⟩
    · exact fun t ht => (hB t ht).2
    · intro x hx p hp
      exact hp.elim ((hz x hx).2.1 p) ((hz x hx).2.2 p)
    · exact fun x hx => (hz x hx).1
  refine (hcost hsur).trans ?_
  rw [List.length_singleton, Nat.cast_one, div_self (exp_pos _).ne', mul_one, mul_one]
  linarith only [hcheap]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)
private def hi : ℝ := s.b / s.X
private def lo : ℝ := (1 / s.b) / s.X
private lemma b_pos : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
private lemma m_ge : 2 ≤ (s.m : ℝ) := by exact_mod_cast s.m_ge
private lemma m_pos : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
private lemma b_ge : 2 ≤ (s.b : ℝ) := by exact_mod_cast s.b_ge
private lemma hi_pos : 0 < hi s := div_pos (b_pos s) s.X_pos
private lemma lo_pos : 0 < lo s := div_pos (one_div_pos.mpr (b_pos s)) s.X_pos
private lemma ratio : hi s / lo s = (s.b : ℝ) ^ 2 := by
  rw [hi, lo, div_div_div_cancel_right₀ s.X_pos.ne']
  field_simp
private lemma small : hi s * s.m < 1 / s.b := by
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (m_ge s)
  have hb : 1 ≤ (s.b : ℝ) := one_le_two.trans (b_ge s)
  rw [hi, div_mul_eq_mul_div, div_lt_div_iff₀ s.X_pos (b_pos s), one_mul]
  calc
    _ = (s.m : ℝ) * (s.b : ℝ) ^ 2 := by ring
    _ < (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 100 :=
      mul_lt_mul_of_pos_of_nonneg' (lt_self_pow₀ hm (by decide))
        (pow_le_pow_right₀ hb (by decide)) (pow_pos (b_pos s) _) (sq_nonneg _)
    _ = _ := s.X_eq.symm
private lemma old_cost : hi s * budget s ≤ 1 / 2 := by
  have hb : 1 ≤ (s.b : ℝ) := one_le_two.trans (b_ge s)
  rw [hi, div_mul_eq_mul_div, div_le_div_iff₀ s.X_pos (by norm_num), one_mul, s.X_eq, budget]
  calc
    _ ≤ (s.b : ℝ) * ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60) * s.b :=
      mul_le_mul_of_nonneg_left (b_ge s) (by positivity)
    _ = (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 62 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide)) (sq_nonneg _)
private lemma radius_gap : (radius P).outer ≤ P.c / 4 := min_le_right ..
private lemma core_gap : (radius P).inner ≤ (radius P).outer := by
  unfold Radius.inner
  linarith [(radius P).outer_pos]
private def mid (i : ℝ × ℝ) :=
  (log i.1 + log i.2) / 2 - log s.X
private lemma mid_apart {i j : ℝ × ℝ} (hi : i ∈ s.H.intervals) (hj : j ∈ s.H.intervals)
    (hne : i ≠ j) : 2 * (radius P).inner ≤ |mid s i - mid s j| := by
  have h : (radius P).inner ≤ P.c / 4 := core_gap.trans radius_gap
  have h₁ := s.regH.length i hi
  have h₂ := s.regH.length j hj
  unfold mid
  rcases s.H.separated i hi j hj hne with hij | hji
  · exact le_abs.mpr (Or.inr (by
      linarith [P.c_pos, log_le_log ((s.H.pos i hi).trans (s.H.lt i hi)) hij]))
  · exact le_abs.mpr (Or.inl (by
      linarith [P.c_pos, log_le_log ((s.H.pos j hj).trans (s.H.lt j hj)) hji]))
private def centers := s.H.intervals.image (mid s)
private lemma count : (centers s).card = s.H.card := by
  refine Finset.card_image_iff.mpr ?_
  intro i hi j hj he
  by_contra hne
  have h := mid_apart s hi hj hne
  rw [he, sub_self, abs_zero] at h
  linarith [(radius P).inner_pos]
private lemma covered {z x : ℝ} (hz : z ∈ centers s)
    (hx : 0 < x) (h : |log x - z| ≤ (radius P).outer) :
    x * s.X ∈ s.H.carrier := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  have hmid := abs_le.mp (h.trans radius_gap)
  unfold mid at hmid
  apply s.H.interval_subset hi
  have hlen := s.regH.length i hi
  have hi₁ := s.H.pos i hi
  have hi₂ := hi₁.trans (s.H.lt i hi)
  have hx' := mul_pos hx s.X_pos
  rw [Set.mem_Icc, ← log_le_log_iff hi₁ hx', ← log_le_log_iff hx' hi₂, log_mul hx.ne' s.X_pos.ne']
  constructor <;> linarith [P.c_pos]
private lemma bounds {x : ℝ} (h : x * s.X ∈ s.H.carrier) :
    x ∈ Set.Icc (lo s) (hi s) :=
  ⟨(div_le_iff₀ s.X_pos).mpr (s.regH.subset h).1,
    (le_div_iff₀ s.X_pos).mpr (s.regH.subset h).2⟩
private def seedBlock : Block :=
  (centers s).toList.map (Batch.mk .first)
private lemma mem_centers {b : Batch} (hb : b ∈ seedBlock s) : b.center ∈ centers s := by
  obtain ⟨_, hz, rfl⟩ := List.mem_map.mp hb
  exact Finset.mem_toList.mp hz
private lemma window_covered {b : Batch} (hb : b ∈ seedBlock s)
    {x : ℝ} (hx : x ∈ b.window (radius P)) : x * s.X ∈ s.H.carrier :=
  covered s (mem_centers s hb) (Batch.mem_window.mp hx).1 (Batch.mem_window.mp hx).2
private lemma seed_pool :
    Pool (radius P) (log (hi s)) .first [seedBlock s] (centers s) where
  apart := by
    intro z hz y hy hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact mid_apart s hi hj (fun h => hne (congrArg _ h))
  bound z hz := by
    rw [le_log_iff_exp_le (hi_pos s)]
    refine (bounds s (covered s hz (exp_pos _) ?_)).2
    rw [log_exp, add_sub_cancel_left, abs_of_pos (radius P).inner_pos]
    exact core_gap
  used z hz := by
    rw [List.flatten_singleton]
    exact List.mem_map_of_mem (Finset.mem_toList.mpr hz)
private def empty : Band := ⟨∅, by simp, by simp, by simp⟩
private lemma carrier_empty : empty.carrier = ∅ := by simp [Band.carrier, empty]
private lemma primes_empty (x : ℝ) : empty.primes x = ∅ := by
  ext
  simp [Band.mem_primes, carrier_empty]
variable {wa wb : Nat.Primes → ℝ} {d : ℕ} {C gain : ℝ}
private lemma seed_surplus (hex : BandExcess s.b s.m q s.H s.core d wa)
    (hg : 2 ≤ gain) (hh : C * √(log s.m) + gain ≤ s.b) :
    Surplus s wa wb (height s d C) [] (seedBlock s) empty gain (lo s) (hi s) where
  gain_ge := hg
  lo_pos := lo_pos s
  hi_pos := hi_pos s
  bounds b hb :=
    bounds s (window_covered s hb ⟨(b.left_lt_scale _).le, (b.scale_lt_right _).le⟩)
  disjoint := by simp [carrier_empty]
  backing := by simp [carrier_empty]
  cutoff b hb x hx p hp := by
    simp only [primes_empty, Finset.notMem_empty, or_false, Band.mem_primes] at hp
    have hxpos := (Batch.mem_window.mp hx).1
    have hxhi := (bounds s (window_covered s hb hx)).2
    have : x * s.m < x * p.val :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxhi (m_pos s).le)
        ((small s).trans_le (s.regL.subset (s.regL.core_subset hp)).1)
    exact_mod_cast (mul_lt_mul_iff_right₀ hxpos).mp this
  enough b hb x hx := by
    have he : log q / d + (s.b : ℝ) / s.m ≤ s.core.weight (x * s.X / s.X) wa :=
      hex _ (window_covered s hb hx)
    rw [mul_div_cancel_right₀ _ s.X_pos.ne'] at he
    rw [height, add_assoc, show empty.weight x wb = 0 by simp [Band.weight, primes_empty], add_zero]
    calc
      _ ≤ (s.m : ℝ) * (log q / d) + s.b := add_le_add_right hh _
      _ = s.m * (log q / d + (s.b : ℝ) / s.m) := by rw [mul_add, mul_div_cancel₀ _ (m_pos s).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left he (m_pos s).le
lemma seed {cost : Hist → ℝ} (hstep : Step s wa wb (height s d C) cost)
    (hex : BandExcess s.b s.m q s.H s.core d wa)
    (hg : 2 ≤ gain) (hh : C * √(log s.m) + gain ≤ s.b)
    (hnew : 8 * exp (-gain / 2) * s.H.card * (s.b : ℝ) ^ 2 ≤ 1 / 2) :
    ∃ cap hist centers, exp cap < 1 / s.b ∧
      Pool (radius P) cap .first hist centers ∧
      P.c * log s.m ≤ centers.card ∧ cost hist ≤ cost [] + 1 := by
  refine ⟨_, _, _, ?_, seed_pool s, by rw [count]; exact s.regH.le_card, ?_⟩
  · rw [exp_log (hi_pos s)]
    exact lt_of_le_of_lt
      (le_mul_of_one_le_right (hi_pos s).le (one_le_two.trans (m_ge s))) (small s)
  obtain ⟨U, hU, hcost⟩ := hstep []
  refine (hcost (seed_surplus s hex hg hh)).trans ?_
  have hold :=
    (mul_le_mul_of_nonneg_left (hU rfl) (hi_pos s).le).trans (old_cost s)
  rw [ratio, show (seedBlock s).length = s.H.card by simp [seedBlock, count], add_assoc]
  exact add_le_add_right ((add_le_add hold hnew).trans (by norm_num)) _
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.ScheduleProof ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {q : ℕ} {P : ScaleParams}
private lemma eventually_log (D : ℝ) :
    ∀ᶠ s in Scale.large q P, D * log s.m ≤ s.b := by
  have ev := (isLittleO_log_id_atTop.const_mul_left (D * P.J)).bound one_pos
  filter_upwards [Scale.tendsto_b_real.eventually ev] with s hs
  rw [s.m_eq, Nat.cast_pow, log_pow, ← mul_assoc]
  simpa [Real.norm_eq_abs] using (le_abs_self _).trans hs
private lemma eventually_height_error (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, C * √z + 2 ≤ ε * z := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_sqrt_atTop.const_mul_atTop hε).eventually
    (eventually_ge_atTop (C + 2))] with z hz he
  calc
    _ ≤ (C + 2) * √z := by linarith [one_le_sqrt.mpr hz]
    _ ≤ ε * √z * √z := mul_le_mul_of_nonneg_right he (sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, mul_self_sqrt (zero_le_one.trans hz)]
private lemma decay {m : ℝ} (hm : 16 ≤ m) :
    m ^ 3 * exp (-(8 * log m) / 2) ≤ 1 / 16 := by
  have hp : 0 < m := by linarith
  rw [show -(8 * log m) / 2 = -(↑(4 : ℕ) * log m) by push_cast; ring]
  rw [exp_neg, exp_nat_mul, exp_log hp]
  field_simp
  exact hm
private lemma eventually_middle_cost {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, (⌈A * z⌉₊ : ℝ) * (9 * exp (-(ε * z) / 2)) ≤ 1 := by
  have ev : Tendsto (fun x => 18 * (A + 1) / ε * (x * exp (-x))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (18 * (A + 1) / ε)
  have tg : Tendsto (fun z => ε * z / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop hε).atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop 1, (ev.comp tg).eventually (ge_mem_nhds one_pos)] with z hz h
  have hzpos := one_pos.trans_le hz
  calc
    _ ≤ ((A + 1) * z) * (9 * exp (-(ε * z) / 2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Nat.ceil_lt_add_one (mul_pos hA hzpos).le]
    _ = 18 * (A + 1) / ε * ((ε * z / 2) * exp (-(ε * z / 2))) := by rw [neg_div]; field_simp; ring
    _ ≤ _ := h
private lemma tendsto_log : Tendsto (fun s => log s.m) (Scale.large q P) atTop :=
  tendsto_log_atTop.comp Scale.tendsto_m_real
private lemma eventually_first (C : ℝ) :
    ∀ᶠ s in Scale.large q P,
      2 ≤ 8 * log s.m ∧
      C * √(log s.m) + 8 * log s.m ≤ s.b ∧
      8 * exp (-(8 * log s.m) / 2) * s.H.card * (s.b : ℝ) ^ 2 ≤ 1 / 2 := by
  filter_upwards [tendsto_log.eventually (eventually_ge_atTop 1),
    tendsto_log.eventually (eventually_height_error C one_pos), eventually_log 9,
    eventually_log (P.c⁻¹), Scale.tendsto_m_real.eventually (eventually_ge_atTop 16)]
    with s hl he h9 hc hm
  refine ⟨by linarith, by linarith, ?_⟩
  have hb : (s.b : ℝ) ≤ s.m := by exact_mod_cast s.b_le_m
  have hcard := s.regH.card_le.trans (hc.trans hb)
  calc
    _ ≤ 8 * exp (-(8 * log s.m) / 2) * s.m * (s.m : ℝ) ^ 2 := by gcongr
    _ ≤ _ := by linarith only [decay hm]
private lemma eventually_middle (C : ℝ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ s in Scale.large q P, ∃ (gain : ℝ) (n : ℕ),
      2 ≤ gain ∧
      C * √(log s.m) + gain + 2 ≤ (radius P).inner * (P.c * log s.m) / d ∧
      (n : ℝ) * (9 * exp (-gain / 2)) ≤ 1 ∧
      C * √(log s.m) + 8 * log s.m + 2 ≤ (radius P).inner * n / d := by
  let ε := (radius P).inner * P.c / d / 2
  let A := 9 * d / (radius P).inner
  have hr := (radius P).inner_pos
  have hc := P.c_pos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hε : 0 < ε := by unfold ε; positivity
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [tendsto_log.eventually (eventually_height_error C hε),
    tendsto_log.eventually (eventually_height_error C one_pos),
    (tendsto_log.const_mul_atTop hε).eventually (eventually_ge_atTop 2),
    tendsto_log.eventually (eventually_middle_cost hA hε)] with s he he' hg hm
  refine ⟨_, _, hg, ?_, hm, ?_⟩
  · calc
      _ ≤ 2 * (ε * log s.m) := by linarith only [he]
      _ = _ := by unfold ε; ring
  · calc
      _ ≤ 9 * log s.m := by linarith only [he']
      _ = (radius P).inner * (A * log s.m) / d := by unfold A; field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
private lemma eventually_last :
    ∀ᶠ s in Scale.large q P,
      (s.m : ℝ) ^ 3 * (9 * exp (-(8 * log s.m) / 2)) ≤ 1 ∧
      2 * (s.m : ℝ) ^ 2 / (s.m : ℝ) ^ 3 ≤ (radius P).inner := by
  filter_upwards [Scale.tendsto_m_real.eventually (eventually_ge_atTop 16),
    (Scale.tendsto_m_real.const_mul_atTop (radius P).inner_pos).eventually
      (eventually_ge_atTop 2)] with s hm hr
  constructor
  · linarith only [decay hm]
  · have hm' : 0 < (s.m : ℝ) := by linarith
    field_simp
    linarith only [hr]
theorem eventually_schedules (C : ℝ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ s in Scale.large q P, Schedules s d C := by
  filter_upwards [eventually_first C, eventually_middle C hd, eventually_last]
    with s h1 h2 h3
  intro wa wb ha hb hex cost hstep ell hell hlog
  obtain ⟨cap, hist1, pool1, hcap, hp1, hn1, hc1⟩ :=
    seed s hstep hex h1.1 h1.2.1 h1.2.2
  obtain ⟨gain, n, hg, he1, cheap, he2⟩ := h2
  have hr := (radius P).inner_pos
  have expand2 := hp1.propagate s hcap hd ha hb hstep Stage.first_canBack hg
    (he1.trans (by gcongr))
  obtain ⟨hist2, pool2, hp2, hn2, hc2⟩ := expand2.pool (radius P) cap n
  have hc2' := hc2.trans (add_le_add hc1 cheap)
  have expand3 := hp2.propagate s hcap hd ha hb hstep Stage.second_canBack h1.1
    (by rwa [hn2])
  have mesh : log ell / ↑(s.m ^ 3) ≤ (radius P).inner := by
    rw [Nat.cast_pow]
    exact le_trans (by gcongr) h3.2
  obtain ⟨hist3, cov, hc3⟩ :=
    expand3.covers (radius P) hell (pow_pos s.m_pos 3) mesh
  rw [Nat.cast_pow] at hc3
  refine ⟨hist3, cov, hc3.trans ?_⟩
  exact (add_le_add hc2' h3.1).trans (by linarith only)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Join ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
theorem price_join_le_add {S X : Type} {I R : Type*} [Fintype I]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    (f : View S X → R) (V : View S X) (u : I → View S X) (cost : I → R)
    (h : ∀ W ≥ V, ∀ i, f (W ⊔ u i) ≤ f W + cost i) :
    f (V ⊔ join u) ≤ f V + ∑ i, cost i := by
  classical
  rw [join_eq_sup]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, sup_comm (u i), ← sup_assoc, Finset.sum_insert hi,
      add_comm (cost i), ← add_assoc]
    exact (h _ le_sup_left i).trans (add_le_add_left ih _)
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' X Y K : Type} {V : View S X} {W : View S Y}
theorem Has.exists_extend {A : Type*} [Nonempty A] {s : S}
    {f : X → Y} {g : X → A} (h : (W.comap f).Has s g) :
    ∃ g' : Y → A, W.Has s g' ∧ ∀ x, g' (f x) = g x := by
  classical
  let e (y : Y) : Quotient (W.setoid s) := W.encode y s
  have he (y z : Y) : e y = e z ↔ W.rel s y z := W.rel_layout_encode ..
  let k (q : Quotient (W.setoid s)) : A :=
    if hq : ∃ x, e (f x) = q then g hq.choose else Classical.ofNonempty
  refine ⟨fun y => k (e y), fun _ _ h => congrArg k ((he ..).mpr h), ?_⟩
  intro x
  have hx : ∃ x', e (f x') = e (f x) := ⟨x, rfl⟩
  exact (dif_pos hx : k (e (f x)) = g hx.choose).trans (h ((he ..).mp hx.choose_spec))
section Monoid
variable [CommMonoid K] {T U : X → K}
theorem Pure.congr (h : V.Pure T) (e : ∀ x, T x = U x) : V.Pure U :=
  funext e ▸ h
theorem pure_const (V : View S X) (c : K) : V.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ => has_const .., by simp⟩
theorem Has.pure {s : S} (h : V.Has s T) : V.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h e
  · rfl
theorem Pure.mul (h : V.Pure T) (k : V.Pure U) :
    V.Pure (fun x => T x * U x) := by
  classical
  obtain ⟨s, c, f, hf, he⟩ := h
  obtain ⟨t, d, g, hg, he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i e, hg i e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp
theorem pure_prod {I : Type*} {s : Finset I} {T : I → X → K}
    (h : ∀ i ∈ s, V.Pure (T i)) : V.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using V.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Pure.pow (h : V.Pure T) (n : ℕ) : V.Pure (fun x => T x ^ n) := by
  induction n with
  | zero => simpa using V.pure_const (1 : K)
  | succ n ih => simpa only [pow_succ] using ih.mul h
theorem Pure.mono (h : V.Pure T) {V' : View S X} (he : V ≤ V') : V'.Pure T := by
  obtain ⟨s, c, f, hf, e⟩ := h
  exact ⟨s, c, f, fun i => (hf i).mono he, e⟩
theorem Pure.comap (h : V.Pure T) (f : Y → X) :
    (V.comap f).Pure (fun y => T (f y)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, c, fun i y => g i (f y), fun i => (hg i).comap f, fun y => e (f y)⟩
theorem Pure.pull (h : V.Pure T) {f : Y → X} (hf : V.comap f ≤ W) :
    W.Pure (fun y => T (f y)) :=
  (h.comap f).mono hf
theorem Pure.exists_extend {f : X → Y} (h : (W.comap f).Pure T) :
    ∃ T', W.Pure T' ∧ ∀ x, T' (f x) = T x := by
  obtain ⟨s, c, g, hg, e⟩ := h
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice fun i => (hg i).exists_extend
  refine ⟨fun y => c * ∏ i ∈ s, g' i y, ⟨s, c, g', fun i => (hg' i).1, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [e, fun i => (hg' i).2 x]
theorem Pure.map (h : V.Pure T) (p : S → S') : (V.map p).Pure T := by
  obtain ⟨s, c, g, hg, e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map p).pure)
theorem Pure.tmul (h : V.Pure T) {U : Y → K} (k : W.Pure U) :
    (V.prod W).Pure (tmul T U) :=
  ((h.comap Prod.fst).mono le_sup_left).mul ((k.comap Prod.snd).mono le_sup_right)
theorem pure_tpi {I : Type} [Fintype I] {A : I → Type} {V : ∀ i, View S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (V i).Pure (T i)) : (pi V).Pure (tpi T) :=
  pure_prod (fun i _ => ((h i).comap (fun x : ∀ i, A i => x i)).mono (le_join _ i))
theorem Pure.hom {K' : Type} [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : V.Pure T) (f : F) : V.Pure (fun x => f (T x)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).comp f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩
end Monoid
theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g : X → Y} (hf : W.comap f ≤ V) (hg : W.comap g ≤ V) :
    V.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := W.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if W.rel i (f x) (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    have he : W.rel i (f x) (g x) ↔ W.rel i (f y) (g y) :=
      ⟨fun h => W.trans (W.symm (hf e)) (W.trans h (hg e)),
       fun h => W.trans (hf e) (W.trans h (W.symm (hg e)))⟩
    simp only [he]
  · intro x
    have he : (∀ i ∈ s, W.rel i (f x) (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply hs
        intro i
        by_cases hi : i ∈ W.supp
        · exact h i (by simpa [s])
        · exact W.rel_of_notMem hi _ _
      · intro h
        simp [h]
    simp only [one_mul, Finset.prod_boole, he]
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
theorem pure_view_iff {S X K : Type} [CommMonoid K] [Finite X] (L : Layout S X) (T : X → K) :
    L.view.Pure T ↔ L.Pure T := Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.IResAPI ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S X Y Z K : Type} [CommRing K] {R : Subring K}
  {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {T : X → K} {U : Y → K} {V : Z → K}
theorem ires_iff [Fintype X] :
    L.IRes R T M U ↔ ∃ f : X × Y → R,
      (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x, y) := by
  simp only [IRes, finsum_eq_sum_of_fintype]
theorem IRes.trans [Finite X] [Finite Y]
    (h : L.IRes R T M U) (k : M.IRes R U N V) : L.IRes R T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [ires_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem IRes.res (h : L.IRes R T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h
  exact ⟨_, hf.hom R.subtype, e⟩
theorem ires_top : L.IRes ⊤ T M U ↔ L.Res T M U := by
  refine ⟨IRes.res, ?_⟩
  rintro ⟨_, hf, e⟩
  let i : K →+* (⊤ : Subring K) := (RingHom.id K).codRestrict ⊤ (by simp)
  exact ⟨_, hf.hom i, e⟩
theorem IRes.map {S' : Type} (h : L.IRes R T M U) (p : S → S') :
    (L.map p).IRes R T (M.map p) U := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, by rw [← map_prod]; exact hf.map p, e⟩
theorem IRes.pull [Finite X] (R : Subring K) (T : X → K)
    {f : Y → X} (hf : M.Local L f) : L.IRes R T M (fun y => T (f y)) := by
  classical
  let := Fintype.ofFinite X
  refine ires_iff.mpr ⟨_, pure_eq (L.local_fst M) (hf.comp (L.local_snd M)), fun y => ?_⟩
  simp [apply_ite (fun x : R => (x : K))]
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Restrictions ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis View
variable {S X Y Z K : Type} [CommRing K]
theorem ires_push_kernel [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} {L : Layout S Y} {M : Layout S Z} {f : X → Y}
    {T : X → K} {U : Z → K} {k : X × Z → R}
    (hk : ((L.view.comap f).prod M.view).Pure k)
    (h : ∀ z, U z = ∑ x, T x * k (x, z)) :
    L.IRes R (push f T) M U := by
  let := Fintype.ofFinite Y
  change ((L.prod M).view.comap (Prod.map f id)).Pure k at hk
  obtain ⟨k', hk', h'⟩ := hk.exists_extend
  refine ires_iff.mpr ⟨k', hk', fun z => ?_⟩
  rw [sum_push_mul, h]
  exact Finset.sum_congr rfl fun x _ => congrArg (fun c : R => T x * (c : K)) (h' (x, z)).symm
theorem ires_push_push [Finite X] [Finite Y] [Finite Z]
    (R : Subring K) {L : Layout S Y} {M : Layout S Z} {f : X → Y} {g : X → Z}
    (T : X → K) (h : M.view.comap g ≤ L.view.comap f) :
    L.IRes R (push f T) M (push g T) := by
  classical
  let := Fintype.ofFinite X
  apply ires_push_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq M.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro z
    rw [push_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = z <;> simp [hx]
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor
variable {S X Y Z K : Type} [CommRing K]
section
variable [Finite X] [Finite Y] {R : Subring K} {V : View S X} {W : View S Y}
theorem ires_to_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : V ≤ L.view.comap f) :
    L.IRes R (push f T) V.layout (V.expand T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])
theorem ires_of_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : L.view.comap f ≤ V) :
    V.layout.IRes R (V.expand T) L (push f T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])
theorem IRes.trans {T : X → K} {U : Y → K} {P : View S Z} {u : Z → K}
    (h : V.IRes R T W U) (k : W.IRes R U P u) : V.IRes R T P u :=
  Layout.IRes.trans h k
theorem ires_mono (R : Subring K) (T : X → K) {V' : View S X} (h : V' ≤ V) :
    V.IRes R T V' T :=
  ires_of_expand R T V'.layout V'.encode (by rwa [comap_encode])
theorem ires_refl (R : Subring K) (V : View S X) (T : X → K) : V.IRes R T V T :=
  ires_mono R T le_rfl
theorem ires_push (R : Subring K) (T : X → K) (f : X → Y) (h : W.comap f ≤ V) :
    V.IRes R T W (push f T) := by
  unfold IRes expand
  rw [push_push]
  exact ires_of_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)
theorem ires_of_push (R : Subring K) (T : X → K) (f : X → Y) (h : V ≤ W.comap f) :
    W.IRes R (push f T) V T := by
  unfold IRes expand
  rw [push_push]
  exact ires_to_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)
theorem ires_equiv (R : Subring K) {T : X → K} {U : Y → K}
    (e : X ≃ Y) (h : W.comap e ≤ V) (hT : ∀ x, U (e x) = T x) :
    V.IRes R T W U := by
  have hU : U = push e T := by simp [← funext hT, push_equiv, Function.comp_def]
  rw [hU]
  exact ires_push R T e h
theorem ires_mul (T : X → K) {m : X → R} (hm : V.Pure m) :
    V.IRes R T V (fun x => T x * m x) := by
  classical
  let := Fintype.ofFinite X
  apply Layout.ires_push_kernel
    (k := fun p => m p.1 * if V.encode p.1 = p.2 then 1 else 0)
  · rw [comap_encode]
    exact (hm.pull le_sup_left).mul (pure_eq V.layout.separates_view
      (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1) le_sup_right)
  · intro z
    rw [expand, push_apply]
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : V.encode x = z <;> simp [hx]
theorem IRes.map {T : X → K} {U : Y → K} {S' : Type}
    (h : V.IRes R T W U) (p : S → S') :
    (V.map p).IRes R T (W.map p) U :=
  Layout.IRes.trans
    (ires_of_expand R T (V.layout.map p) V.encode
      (by rw [Layout.view_map, comap_map, comap_encode]))
    ((Layout.IRes.map h p).trans
      (ires_to_expand R U (W.layout.map p) W.encode
        (by rw [Layout.view_map, comap_map, comap_encode])))
end
theorem ires_append [Finite X] [Finite Y] {R : Subring K} {V : View S X}
    (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    V.IRes R T (V.prod L.view) (fun p => T p.1 * k p) := by
  classical
  let := Fintype.ofFinite X
  let M := V.layout.prod L
  let g := Prod.map V.encode (id : Y → Y)
  have hg : M.view.comap g = V.prod L.view := by
    apply View.ext; intro _ _ _
    simp [M, g]
  refine Layout.IRes.trans ?_ (ires_to_expand R _ M g hg.ge)
  apply Layout.ires_push_kernel
    (k := fun p => k (p.1, p.2.2) * if V.encode p.1 = p.2.1 then 1 else 0)
  · rw [comap_encode]
    apply Pure.mul
    · exact hk.pull (fun _ _ _ h => ⟨h.1, h.2.2⟩)
    · exact pure_eq V.layout.separates_view
        (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1)
        (fun _ _ _ h => h.2.1)
  · rintro ⟨x, y⟩
    rw [push_prod_left, push_apply]
    exact Finset.sum_congr rfl fun a _ => by by_cases ha : V.encode a = x <;> simp [ha]
theorem ires_kernel_image [Fintype X] [Finite Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : W.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    V.IRes R T (W.prod L.view) U := by
  have e : U = push (Prod.map f id) (fun p => T p.1 * k p) := by
    funext ⟨y, z⟩
    rw [push_prod_left, push_apply_filter]
    exact h y z
  rw [e]
  exact (ires_append T hk).trans (ires_push R _ _ (prod_mono hf le_rfl))
theorem ires_kernel [Finite X] [Fintype Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (W.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    (V.prod W).IRes R T (V.prod L.view) U := by
  classical
  let := Fintype.ofFinite X
  apply ires_kernel_image (f := Prod.fst) (k := fun p => k (p.1.1, p.1.2, p.2))
    le_sup_left (hk.pull (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩))
  intro x z
  rw [← push_apply_filter Prod.fst _ x, push_fst]
  exact h x z
theorem ires_center_comap [Zero S] [Finite X] [Finite Y] (R : Subring K)
    (V : View S X) (f : Y → X) (T : X → K) :
    V.center.IRes R T (V.comap f).center (T ∘ f) := by
  classical
  let := Fintype.ofFinite Y
  let k (p : X × Y) : R := if f p.2 = p.1 then 1 else 0
  have hk : (V.center.prod (Layout.atom 0 Y).view).Pure k := by
    apply Has.pure (s := 0)
    intro p q h
    exact congrArg k (Prod.ext (h.1.2 rfl) (h.2 rfl))
  apply (ires_append T hk).trans
  have e : (fun p => T p.1 * k p) = push (fun y => (f y, y)) (T ∘ f) := by
    funext ⟨x, y⟩
    rw [push_apply, Finset.sum_eq_single y]
    · by_cases h : f y = x <;> simp [k, h]
    · intro b _ hb; simp [hb]
    · simp
  rw [e]
  exact ires_of_push R _ _ fun _ _ _ h => ⟨h.1.1, h.2⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis View
variable {S X Y K : Type} [CommRing K] [Finite X] [Finite Y] {R : Subring K}
theorem ires_expand (R : Subring K) (L : Layout S X) (T : X → K) :
    L.IRes R T L.view.layout (L.view.expand T) := by
  simpa only [push_id] using ires_to_expand R T L id (V := L.view) le_rfl
theorem ires_of_expansion (R : Subring K) (L : Layout S X) (T : X → K) :
    L.view.layout.IRes R (L.view.expand T) L T := by
  simpa only [push_id] using ires_of_expand R T L id (V := L.view) le_rfl
theorem ires_view_iff {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} :
    L.view.IRes R T M.view U ↔ L.IRes R T M U := by
  unfold View.IRes
  exact ⟨fun h => (ires_expand ..).trans (h.trans (ires_of_expansion ..)),
         fun h => (ires_of_expansion ..).trans (h.trans (ires_expand ..))⟩
theorem res_view_iff {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} :
    L.view.Res T M.view U ↔ L.Res T M U :=
  ires_view_iff.trans ires_top
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Dilation ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace Momentum
variable {c : ℝ}
private lemma scale_closure {X Y : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace Y]
    (hc : 0 < c) (f : X → Y) (e : Y ≃ₜ Y) (h : ∀ x, e (f x) = f (c • x)) :
    e ⁻¹' closure (range f) = closure (range f) := by
  have hs : Function.Surjective (fun x : X => c • x) :=
    fun x => ⟨_, smul_inv_smul₀ hc.ne' x⟩
  have hi : e '' closure (range f) = closure (range f) := by
    rw [e.image_closure, ← range_comp,
      show e ∘ f = f ∘ (c • ·) from funext h, hs.range_comp]
  simpa only [hi] using preimage_image_eq (closure (range f)) e.injective
def scaleE (hc : 0 < c) : EReal ≃o EReal :=
  (OrderIso.mulLeft₀ _ hc).withTopCongr.withBotCongr
lemma scaleE_coe (hc : 0 < c) (x : ℝ) : scaleE hc x = ↑(c * x) := by rfl
private def ambient (hc : 0 < c) : (Plane → EReal) ≃ₜ (Plane → EReal) :=
  .piCongrRight fun _ => (scaleE hc).toHomeomorph
private lemma ambient_eval (hc : 0 < c) (x : Plane) :
    ambient hc (evalMomentum x) = evalMomentum (c • x) := by
  funext u
  change scaleE hc (evalMomentum x u) = _
  simp only [evalMomentum, inner_smul_right, scaleE_coe]
def dilation (hc : 0 < c) : Momentum ≃ₜ Momentum :=
  (ambient hc).sets (scale_closure hc _ _ (ambient_eval hc)).symm
lemma coord_dilation (hc : 0 < c) (P : Momentum) (u : Plane) :
    (dilation hc P).coord u = scaleE hc (P.coord u) := by rfl
lemma dilation_of (hc : 0 < c) (x : Plane) : dilation hc (of x) = of (c • x) :=
  Subtype.ext (ambient_eval hc x)
lemma dilation_zero (hc : 0 < c) : dilation hc 0 = 0 := by
  change dilation hc (of 0) = of 0
  simpa only [smul_zero] using dilation_of hc 0
lemma dilation_sumsTo (hc : 0 < c) (X Y Z : Momentum) :
    SumsTo (dilation hc X) (dilation hc Y) (dilation hc Z) ↔ SumsTo X Y Z := by
  let f (xy : Plane × Plane) := (of xy.1, of xy.2, of (xy.1 + xy.2))
  let e := (dilation hc).prodCongr ((dilation hc).prodCongr (dilation hc))
  change (X, Y, Z) ∈ e ⁻¹' closure (range f) ↔ (X, Y, Z) ∈ closure (range f)
  rw [scale_closure hc]
  intro xy
  simp [e, f, dilation_of, smul_add]
end Momentum
namespace SpectralAlgebra
open Momentum
variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) {c : ℝ}
def normalize (hc : 0 < c) : SpectralAlgebra k m where
  carrier := A
  spec i x := dilation hc ⁻¹' A.spec i x
  isClosed_spec i x := (A.isClosed_spec i x).preimage (dilation hc).continuous
  spec_bot x := by rw [A.spec_bot, preimage_empty]
  spec_mono {_ _} h {_} := preimage_mono (A.spec_mono h)
  spec_subset_last i {_} := preimage_mono (A.spec_subset_last i)
  spec_last_eq_empty := by
    simp [preimage_eq_empty_iff, (dilation hc).surjective.range_eq, A.spec_last_eq_empty]
  spec_one_subset P h := by
    apply (dilation hc).injective
    rw [dilation_zero]
    exact A.spec_one_subset h
  spec_add i x y := preimage_mono (A.spec_add i x y)
  spec_smul_subset i a x := preimage_mono (A.spec_smul_subset i a x)
  product {i x y P} h := by
    obtain ⟨X', Y', a, b, hsum, hx, hy, ha, hb, hab⟩ := A.product h
    obtain ⟨X, rfl⟩ := (dilation hc).surjective X'
    obtain ⟨Y, rfl⟩ := (dilation hc).surjective Y'
    rw [dilation_sumsTo] at hsum
    rw [← dilation_zero hc, (dilation hc).injective.ne_iff, (dilation hc).injective.ne_iff]
      at hab
    exact ⟨X, Y, a, b, hsum, hx, hy, ha, hb, hab⟩
  split u b := by
    obtain ⟨L, R, hadd, hL, hR⟩ := A.split u (c * b)
    refine ⟨L, R, hadd, ?_, ?_⟩
    · intro i x P h
      obtain ⟨hs, he⟩ := hL i x h
      rw [mem_ofPred, coord_dilation, ← scaleE_coe hc, OrderIso.le_iff_le] at he
      exact ⟨hs, he⟩
    · intro i x P h
      obtain ⟨hs, he⟩ := hR i x h
      rw [mem_ofPred, coord_dilation, ← scaleE_coe hc, OrderIso.le_iff_le] at he
      exact ⟨hs, he⟩
lemma normalize_pass (hc : 0 < c) (i : ℕ) (x : A) (P : Momentum) :
    (A.normalize hc).Pass i x P ↔ A.Pass i x (dilation hc P) := Iff.rfl
end SpectralAlgebra
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Basic ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma ae_norm_angular : ∀ᵐ x ∂angular, ‖x‖ = 1 := by
  rw [angular_def]
  apply Measure.ae_smul_measure
  rw [ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact .of_forall fun x => mem_sphere_zero_iff_norm.mp x.property
lemma _root_.Continuous.integrable_angular {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} (hf : Continuous f) : Integrable f angular := by
  have h : ∀ᵐ x ∂angular, x ∈ Metric.sphere (0 : Plane) 1 :=
    ae_norm_angular.mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact hf.continuousOn.integrableOn_compact (isCompact_sphere _ _)
lemma angular_univ : angular Set.univ = ENNReal.ofReal Real.pi := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe .univ,
    Set.preimage_univ, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_two]
  simp [Plane, smul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
lemma angular_real_univ : angular.real Set.univ = Real.pi := by
  rw [Measure.real, angular_univ, ENNReal.toReal_ofReal Real.pi_pos.le]
lemma angular_pos {s : Set Plane} (hs : IsOpen s) {x : Plane} (hx : x ∈ s)
    (hx' : ‖x‖ = 1) : 0 < angular s := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hs.measurableSet,
    smul_eq_mul]
  exact ENNReal.mul_pos (by simp) ((hs.preimage continuous_subtype_val).measure_pos _
    ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx'⟩, hx⟩).ne'
lemma angular_apply {s : Set Plane} (hs : MeasurableSet s) :
    angular s = volume (Set.Ioo (0 : ℝ) 1 • (s ∩ Metric.sphere 0 1)) := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' volume (measurable_subtype_coe hs), smul_eq_mul,
    Set.image_preimage_eq_inter_range, Subtype.range_val, ← mul_assoc]
  simp [Plane]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
lemma measurePreserving_angular (g : Plane ≃ₗᵢ[ℝ] Plane) : MeasurePreserving g angular angular := by
  have hg := g.measurePreserving.measurable
  refine ⟨hg, ?_⟩
  ext s hs
  rw [Measure.map_apply hg hs, angular_apply (hg hs), angular_apply hs,
    ← g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding
      (Set.Ioo (0 : ℝ) 1 • (s ∩ _))]
  congr 1
  ext x
  rw [Set.mem_smul, Set.mem_preimage, Set.mem_smul]
  constructor
  · rintro ⟨r, hr, y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨r, hr, g y, ⟨hy, by simpa using hy'⟩, (map_smul _ _ _).symm⟩
  · rintro ⟨r, hr, y, h, e⟩
    obtain ⟨y, rfl⟩ := g.surjective y
    exact ⟨_, hr, _, by simpa using h, g.injective (by rwa [map_smul])⟩
private lemma angular_real_strip_fst {a : ℝ} (ha : 0 ≤ a) :
    angular.real {x | |x 0| ≤ a} ≤ 4 * a := by
  rw [Measure.real, angular_apply (measurableSet_le (by fun_prop) measurable_const)]
  let b : Fin 2 → ℝ := ![a, 1]
  have mbox : MeasurableSet (Set.univ.pi fun i => Set.Icc (-b i) (b i)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [show 4 * a = (a - -a) * (1 - -1) by ring]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith) (by norm_num)) ?_
  rw [ENNReal.ofReal_mul (by linarith)]
  calc
    _ ≤ volume (WithLp.ofLp ⁻¹' Set.univ.pi fun i => Set.Icc (-b i) (b i) : Set Plane) := by
      apply measure_mono
      intro x hx
      obtain ⟨r, ⟨hr, hr'⟩, y, ⟨hy, hy'⟩, rfl⟩ := Set.mem_smul.mp hx
      intro i _
      change -(b i) ≤ (r • y) i ∧ _
      rw [← abs_le, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
      refine (mul_le_of_le_one_left (abs_nonneg _) hr'.le).trans ?_
      fin_cases i
      · exact hy
      · exact (y.norm_apply_le _).trans_eq (mem_sphere_zero_iff_norm.mp hy')
    _ = _ := by
      rw [(PiLp.volume_preserving_ofLp _).measure_preimage mbox.nullMeasurableSet, volume_pi_pi,
        Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc]
      rfl
lemma angular_real_strip_le {v : Plane} (hv : 1 ≤ ‖v‖) {a : ℝ} (ha : 0 ≤ a) :
    angular.real {x | |⟪v, x⟫| ≤ a} ≤ 4 * a := by
  let w : Plane := EuclideanSpace.single 0 ‖v‖
  let g := (ℝ ∙ (w - v))ᗮ.reflection
  have hg : g w = v := Submodule.reflection_sub (by simp [w])
  rw [← (measurePreserving_angular g).measureReal_preimage
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet]
  refine le_trans (measureReal_mono ?_) (angular_real_strip_fst ha)
  intro x hx
  change |⟪v, g x⟫| ≤ a at hx
  refine (le_mul_of_one_le_left (abs_nonneg _) hv).trans ?_
  rw [← hg, LinearIsometryEquiv.inner_map_map] at hx
  simpa [w, EuclideanSpace.inner_single_left, abs_mul] using hx
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Polar ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma lintegral_polar {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ θ, ∫⁻ r in Set.Ioi (0 : ℝ),
      2 * ENNReal.ofReal r * f (r • θ) ∂volume ∂angular := by
  let e := homeomorphUnitSphereProd Plane
  let F := fun z => f (e.symm z).val
  have he := (volume : Measure Plane).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Plane - 1 = 1 by simp [Plane]] at he
  have hF : Measurable F := by unfold F; fun_prop
  have H := he.lintegral_comp hF
  simp only [F, e, Homeomorph.symm_apply_apply] at H
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    at H
  rw [H, lintegral_prod _ hF.aemeasurable, angular_def, lintegral_smul_measure,
    lintegral_map (by fun_prop) measurable_subtype_coe, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun θ => ?_
  change ∫⁻ r : Set.Ioi (0 : ℝ), f (r.val • θ.val) ∂Measure.volumeIoiPow 1 = _
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply, pow_one]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal r * f (r • θ.val)),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
lemma polar_density {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hrel : ∀ r : ℝ, 0 < r → 2 * r * g r = h r) :
    (volume : Measure Plane).withDensity (fun x => ENNReal.ofReal (g ‖x‖)) =
      (angular.prod ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (h r)))).map (fun x => x.2 • x.1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_polar (by fun_prop), lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_norm_angular] with θ hθ
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
  rw [← hrel _ hr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat, ← mul_assoc]
lemma radial_eq_density :
    radial = volume.withDensity (fun x => ENNReal.ofReal (2 * ‖x‖ ^ 3)⁻¹) := by
  rw [radial_def]
  refine (polar_density (g := fun r => (2 * r ^ 3)⁻¹) (by fun_prop) (by fun_prop) ?_).symm
  intro r hr
  field_simp
instance : SigmaFinite radial := by
  rw [radial_eq_density]
  infer_instance
lemma radial_ac : radial ≪ volume := by
  rw [radial_eq_density]
  exact withDensity_absolutelyContinuous _ _
open scoped RealInnerProductSpace in
lemma ae_inner_ne_radial (v : Plane) {b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ x ∂radial, ⟪v, x⟫ ≠ b := by
  rw [ae_iff]
  simp only [not_not, ne_eq]
  apply radial_ac
  let s : AffineSubspace ℝ Plane := ⟨{x | ⟪v, x⟫ = b}, by
    intro c x y z hx hy hz
    rw [Set.mem_ofPred] at hx hy hz ⊢
    rw [vsub_eq_sub, vadd_eq_add, inner_add_right, real_inner_smul_right, inner_sub_right,
      hx, hy, hz, sub_self, mul_zero, zero_add]⟩
  refine Measure.addHaar_affineSubspace _ s fun h => ?_
  have : (0 : Plane) ∈ s := by simp [h]
  exact hb ((show ⟪v, (0 : Plane)⟫ = b from this).symm.trans (inner_zero_right _))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Gaussian ===
section
section
open MeasureTheory ProbabilityTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
open Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
private lemma gaussian_density :
    stdGaussian Plane =
      volume.withDensity (fun x => ENNReal.ofReal (exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * π))) := by
  let ν : Measure Plane :=
    volume.withDensity (fun x => ENNReal.ofReal (exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * π)))
  have key (t : Plane) : charFun ν t = Complex.exp (- (‖t‖ : ℂ) ^ 2 / 2) := by
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall (fun x => ENNReal.ofReal_lt_top))]
    calc
      _ = ∫ x : Plane, Complex.exp (-(1 / 2) * (‖x‖ : ℂ) ^ 2 + Complex.I * ⟪t, x⟫) / (2 * π) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, real_inner_comm t,
          Complex.exp_add, mul_comm Complex.I]
        push_cast
        ring
      _ = _ := by
        rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num)]
        norm_num [Plane]
        field_simp
  have : IsFiniteMeasure ν := by
    constructor
    by_contra! h
    have : ν Set.univ = ⊤ := top_unique h
    simpa [charFun_apply, Measure.real, this] using key 0
  exact Measure.ext_of_charFun (ν := ν) (funext fun t => by rw [key, charFun_stdGaussian])
private lemma gamma_integral :
    (∫ x : ℝ in Set.Ioi 0, x ^ 2 * exp (-(1 / 2) * x ^ 2)) = √(2 * π) / 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [neg_div, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    rpow_neg (by norm_num), rpow_add (by norm_num), rpow_one,
    ← sqrt_eq_rpow, sqrt_div (by norm_num), sqrt_one, Gamma_add_one (by norm_num),
    Gamma_one_half_eq] at h
  norm_num only [rpow_ofNat] at h
  rw [h, sqrt_mul (by norm_num)]
  field_simp
lemma gaussian_mul_integral_eq_angular {f : Plane → ℝ} (hf : Measurable f)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t * f x) :
    √(2 * π) * ∫ x, f x ∂stdGaussian Plane = ∫ x, f x ∂angular := by
  let h (r : ℝ) := r * exp (-(1 / 2) * r ^ 2) / π
  let ν := (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal (h r))
  have hν : ∀ᵐ r ∂ν, 0 < r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [gaussian_density, polar_density (g := fun r => exp (-(1 / 2) * r ^ 2) / (2 * π))
    (h := h) (by fun_prop) (by unfold h; fun_prop)
    (by intro r _; unfold h; ring),
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  have aep : ∀ᵐ x ∂angular.prod ν, f (x.2 • x.1) = f x.1 * x.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hν).mono fun x hx => (hom _ hx _).trans (mul_comm ..)
  have hrad : ∫ r, r ∂ν = √(2 * π) / 2 / π := by
    rw [integral_withDensity_eq_integral_toReal_smul (by unfold h; fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← gamma_integral, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    dsimp [h]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [integral_congr_ae aep, integral_prod_mul f (fun x => x), hrad]
  field_simp
  rw [sq_sqrt (by positivity)]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Radial ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
instance : SigmaFinite rayMeasure := by unfold rayMeasure; infer_instance
lemma ae_pos_ray : ∀ᵐ r ∂rayMeasure, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
lemma setIntegral_ray {s : Set ℝ} (hs : MeasurableSet s) (hpos : s ⊆ Set.Ioi 0)
    (f : ℝ → ℝ) :
    ∫ r in s, f r ∂rayMeasure = ∫ r in s, (r ^ 2)⁻¹ * f r := by
  rw [rayMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs, Measure.restrict_restrict hs,
    Set.inter_eq_self_of_subset_left hpos]
  simp [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))]
lemma rayMeasure_Ioi {a : ℝ} (ha : 0 < a) :
    rayMeasure (Set.Ioi a) = ENNReal.ofReal a⁻¹ := by
  have h : rayMeasure.real (Set.Ioi a) = a⁻¹ := by
    have key := setIntegral_ray measurableSet_Ioi (Set.Ioi_subset_Ioi ha.le) (fun _ => 1)
    simp only [mul_one, setIntegral_const, smul_eq_mul] at key
    rw [key]
    convert! integral_Ioi_rpow_of_lt (a := -2) (by norm_num) ha using 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [Real.rpow_neg (ha.trans hx).le, Real.rpow_ofNat]
    · norm_num
      rw [Real.rpow_neg ha.le, Real.rpow_one]
  have fin : rayMeasure (Set.Ioi a) ≠ ∞ := by
    intro he
    rw [Measure.real, he, ENNReal.toReal_top] at h
    exact (inv_pos.mpr ha).ne h
  rw [← h, Measure.real, ENNReal.ofReal_toReal fin]
lemma radial_tail {ρ : Plane → ℝ} (hc : Continuous ρ)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x) {a : ℝ} (ha : 0 < a) :
    radial {x | a < ρ x} = ENNReal.ofReal ((∫ x, max (ρ x) 0 ∂angular) / a) := by
  have ms := measurableSet_lt (measurable_const (a := a)) hc.measurable
  rw [radial_def, Measure.map_apply (by fun_prop) ms, Measure.prod_apply (ms.preimage (by fun_prop)),
    ← integral_div,
    ofReal_integral_eq_lintegral_ofReal (Continuous.integrable_angular (by fun_prop))
      (.of_forall fun _ => div_nonneg (le_max_right _ _) ha.le)]
  refine lintegral_congr fun x => ?_
  change rayMeasure {r | a < ρ (r • x)} = ENNReal.ofReal (max (ρ x) 0 / a)
  rcases le_or_gt (ρ x) 0 with h | h
  · rw [max_eq_right h, zero_div, ENNReal.ofReal_zero, ← measure_empty (μ := rayMeasure)]
    refine measure_congr ?_
    filter_upwards [ae_pos_ray] with r hr
    have : ¬ a < ρ (r • x) := by
      rw [hom r hr]
      exact not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hr.le h).trans ha.le)
    exact eq_false this
  · rw [max_eq_left h.le, ← inv_div, ← rayMeasure_Ioi (div_pos ha h)]
    refine measure_congr ?_
    filter_upwards [ae_pos_ray] with r hr
    change (a < ρ (r • x)) = (a / ρ x < r)
    rw [hom r hr, div_lt_iff₀ h]
open scoped Topology in
lemma radial_lt_top {s : Set Plane} (hs : sᶜ ∈ 𝓝 (0 : Plane)) : radial s < ∞ := by
  obtain ⟨a, ha, h⟩ := Metric.mem_nhds_iff.mp hs
  have sub : s ⊆ {x | a / 2 < ‖x‖} := by
    intro x hx
    by_contra! hn
    have : ‖x‖ < a := (le_of_not_gt hn).trans_lt (half_lt_self ha)
    exact h (Metric.mem_ball.mpr (by rwa [dist_zero_right])) hx
  refine (measure_mono sub).trans_lt ?_
  rw [radial_tail continuous_norm (by
    intro r hr x; rw [norm_smul, Real.norm_of_nonneg hr.le]) (half_pos ha)]
  exact ENNReal.ofReal_lt_top
lemma integrable_radial_iff {f : Plane → ℝ} (hf : Measurable f) :
    Integrable f radial ↔
      (∀ᵐ θ ∂angular, Integrable (fun r => f (r • θ)) rayMeasure) ∧
      Integrable (fun θ => ∫ r, ‖f (r • θ)‖ ∂rayMeasure) angular := by
  rw [radial_def, integrable_map_measure hf.aestronglyMeasurable (by fun_prop),
    integrable_prod_iff (by exact (hf.comp (by fun_prop)).aestronglyMeasurable)]
  rfl
lemma integral_radial_aux {f : Plane → ℝ} (hf : Integrable f radial) :
    Integrable (fun θ => ∫ r, f (r • θ) ∂rayMeasure) angular ∧
      (∫ x, f x ∂radial) = ∫ θ, ∫ r, f (r • θ) ∂rayMeasure ∂angular := by
  rw [radial_def] at hf ⊢
  have h := (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mp hf
  exact ⟨h.integral_prod_left,
    (integral_map (by fun_prop) hf.aestronglyMeasurable).trans (integral_prod _ h)⟩
lemma integral_radial {f : Plane → ℝ} (hf : Integrable f radial) :
    (∫ x, f x ∂radial) = ∫ θ, ∫ r, f (r • θ) ∂rayMeasure ∂angular :=
  (integral_radial_aux hf).2
lemma setIntegral_Icc_ray {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Set.Icc a b, r ∂rayMeasure = Real.log b - Real.log a := by
  rw [setIntegral_ray measurableSet_Icc (fun r hr => ha.trans_le hr.1)]
  simp_rw [show ∀ r : ℝ, (r ^ 2)⁻¹ * r = r⁻¹ from fun r => by
    by_cases h : r = 0
    · simp [h]
    · field_simp]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab), Real.log_div (ha.trans_le hab).ne' ha.ne']
lemma integrableOn_Icc_ray {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r => r) (Set.Icc a b) rayMeasure := by
  refine IntegrableOn.of_bound ?_ (by fun_prop) b ?_
  · have : Set.Icc a b ⊆ Set.Ioi (a / 2) := fun _ h => (half_lt_self ha).trans_le h.1
    refine (measure_mono this).trans_lt ?_
    rw [rayMeasure_Ioi (half_pos ha)]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa [Real.norm_of_nonneg (ha.le.trans hr.1)] using hr.2
private lemma shell_ray {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ f : Plane → ℝ}
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0)
    (x : Plane) :
    let g := (ρ ⁻¹' Set.Icc a b).indicator f
    Integrable (fun r => g (r • x)) rayMeasure ∧
      (∫ r, g (r • x) ∂rayMeasure) = (Real.log b - Real.log a) * f x := by
  classical
  intro g
  obtain h | h := le_or_gt (ρ x) 0
  · have he : (fun r => g (r • x)) =ᵐ[rayMeasure] 0 := by
      filter_upwards [ae_pos_ray] with r hr
      simp [g, Set.indicator_apply, hf r hr, hf0 x h]
    refine ⟨(integrable_zero _ _ _).congr he.symm, ?_⟩
    rw [integral_congr_ae he, hf0 x h]
    simp
  · have he : (fun r => g (r • x)) =ᵐ[rayMeasure]
        (Set.Icc (a / ρ x) (b / ρ x)).indicator (fun r => r * f x) := by
      filter_upwards [ae_pos_ray] with r hr
      simp [g, Set.indicator_apply, hρ r hr, hf r hr, div_le_iff₀ h, le_div_iff₀ h]
    constructor
    · refine Integrable.congr ((integrable_indicator_iff measurableSet_Icc).mpr ?_) he.symm
      exact (integrableOn_Icc_ray (div_pos ha h)).mul_const _
    · rw [integral_congr_ae he, integral_indicator measurableSet_Icc,
        integral_mul_const, setIntegral_Icc_ray (div_pos ha h)
          (div_le_div_of_nonneg_right hab h.le),
        Real.log_div (ha.trans_le hab).ne' h.ne', Real.log_div ha.ne' h.ne',
        sub_sub_sub_cancel_right]
lemma shell_integral_of_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ f : Plane → ℝ} (mρ : Measurable ρ) (mf : Measurable f) (if' : Integrable f angular)
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0) :
    IntegrableOn f (ρ ⁻¹' Set.Icc a b) radial ∧
      (∫ x in ρ ⁻¹' Set.Icc a b, f x ∂radial) =
        (Real.log b - Real.log a) * ∫ x, f x ∂angular := by
  let h := shell_ray ha hab hρ hf hf0
  have ms := mρ (measurableSet_Icc (a := a) (b := b))
  have hi : Integrable ((ρ ⁻¹' Set.Icc a b).indicator f) radial := by
    rw [integrable_radial_iff (mf.indicator ms)]
    refine ⟨.of_forall fun x => (h x).1, ?_⟩
    refine (if'.norm.const_mul (Real.log b - Real.log a)).congr (.of_forall fun x => ?_)
    simpa only [norm_indicator_eq_indicator_norm] using (shell_ray ha hab (f := fun x => ‖f x‖) hρ
      (fun r hr x => by rw [hf r hr, norm_mul, Real.norm_of_nonneg hr.le])
      (fun x hx => by rw [hf0 x hx, norm_zero]) x).2.symm
  refine ⟨(integrable_indicator_iff ms).mp hi, ?_⟩
  rw [← integral_indicator ms, integral_radial hi, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => (h x).2)
lemma shell_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ f : Plane → ℝ}
    (cρ : Continuous ρ) (cf : Continuous f)
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0) :
    IntegrableOn f (ρ ⁻¹' Set.Icc a b) radial ∧
      (∫ x in ρ ⁻¹' Set.Icc a b, f x ∂radial) =
        (Real.log b - Real.log a) * ∫ x, f x ∂angular :=
  shell_integral_of_integrable ha hab cρ.measurable cf.measurable cf.integrable_angular hρ hf hf0
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Allowance ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
open MeasureTheory Real Set Primes
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable (r : Resolution)
lemma widen (B : Band) {v : ℝ} (hv : 0 < v) {f : Plane → ℝ} (cf : Continuous f)
    (hf : ∀ s : ℝ, 0 < s → ∀ x, f (s • x) = s * f x)
    (hn : ∀ x, 0 ≤ f x)
    (hz : ∀ x : Plane, x 0 ≤ 0 → f x = 0) :
    ∃ g : Plane → ℝ, (∀ x, 0 ≤ g x) ∧ Integrable g radial ∧
      (∫ x, g x ∂radial) = (B.logLength + B.card * (8 * r.η)) * (∫ x, f x ∂angular) ∧
      (∀ (j : r.Index B) (x : Plane), 0 ≤ (r.tent hv j).W (x 0) → f x ≤ g x) := by
  let horiz (x : Plane) := x 0
  let strip (I : ℝ × ℝ) :=
    horiz ⁻¹' Icc (exp (log I.1 - 4 * r.η)) (exp (log I.2 + 4 * r.η))
  let term I := (strip I).indicator f
  have ch : Continuous horiz := by unfold horiz; fun_prop
  have key (I) (hI : I ∈ B.intervals) :
      Integrable (term I) radial ∧
      (∫ x, term I x ∂radial) =
        (log I.2 - log I.1 + 8 * r.η) * (∫ x, f x ∂angular) := by
    have hms : MeasurableSet (strip I) := ch.measurable measurableSet_Icc
    unfold term strip
    rw [integrable_indicator_iff hms, integral_indicator hms]
    have hle : exp (log I.1 - 4 * r.η) ≤ exp (log I.2 + 4 * r.η) :=
      exp_le_exp.mpr (by linarith [log_le_log (B.pos I hI) (B.lt I hI).le, r.pos])
    obtain ⟨hi, he⟩ := shell_integral (exp_pos _) hle ch cf (fun _ _ _ => rfl) hf hz
    refine ⟨hi, he.trans ?_⟩
    rw [log_exp, log_exp]
    ring
  have hnn (x : Plane) (I) (_ : I ∈ B.intervals) : 0 ≤ term I x :=
    indicator_nonneg (fun x _ => hn x) _
  have hi := fun I hi => (key I hi).1
  refine ⟨fun x => ∑ I ∈ B.intervals, term I x, fun x => Finset.sum_nonneg (hnn x),
    integrable_finsetSum _ hi, ?_, ?_⟩
  · rw [integral_finsetSum _ hi, Finset.sum_congr rfl (fun I hi => (key I hi).2),
      ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  · intro j x hx
    obtain ⟨hs, y, hy, hd⟩ := r.support hv j hx
    obtain ⟨I, hI, hlo, hhi⟩ := B.mem_carrier.mp hy
    have hm : x ∈ strip I := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp hd
      constructor
      · exact (le_log_iff_exp_le hs).mp (by linarith [log_le_log (B.pos I hI) hlo])
      · exact (log_le_iff_le_exp hs).mp (by linarith [log_le_log (B.pos_of_mem hy) hhi])
    calc
      _ = term I x := (indicator_of_mem hm f).symm
      _ ≤ _ := Finset.single_le_sum (hnn x) hI
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hyperbolic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real Filter Set
open scoped Topology
def axis (t x : ℝ) : ℝ := 1 / (4 * t ^ 2 * sinh (x / (2 * t)) ^ 2)
def tail (t x : ℝ) : ℝ := (1 / (exp (x / t) - 1)) / t
def potential (t x : ℝ) : ℝ := -log (1 - exp (-(x / t)))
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
def hinges (s : List Pair) : PL := (s.map fun p => p.pl⁺).sum
@[simp] theorem hinges_nil : hinges [] = 0 := by simp [hinges]
@[simp] theorem hinges_cons (p : Pair) (s : List Pair) :
    hinges (p :: s) = p.pl⁺ + hinges s := by simp [hinges]
@[simp] theorem hinges_append (s t : List Pair) :
    hinges (s ++ t) = hinges s + hinges t := by simp [hinges]
namespace BoseMeasure
inductive IsSum : PL → Prop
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
def buffer (a : ℝ) : PL := ∑ i, ((Pair.mk ((EuclideanSpace.basisFun (Fin 2) ℝ) i) (-a)).pl⁺ + (Pair.mk (-(EuclideanSpace.basisFun (Fin 2) ℝ) i) (-a)).pl⁺)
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
def IsRec (f g : PL) : Prop :=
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
def recession (f : PL) : PL := f.exists_isRec.choose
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
def recessionLat : LatticeHom PL PL where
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cap ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
variable (M : Mask) (a : Pair) (ha : M.profile 0 < a.b)
def cap (ha : M.profile 0 < a.b) : Mask where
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
def IsConv (f g h : PL) : Prop :=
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.Cover ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace
def FrobCover (q : ℕ) (f : Plane → ℝ) (v : Plane) (A : ℝ) : Prop :=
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Holds ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Function
variable {R L X : Type} [CommRing R] [Finite L] {T : Bose R L X} {s : Plane}
theorem Taps.holds {z : L → R} (h : T.label.center.Holds s z) :
    T.Taps (Signal.C z) ⟨s, 0⟩ := by
  suffices ∀ {u : Plane} {A : Type} {x : L → A}, T.label.center.Holds u x →
      ∀ f : A → R, T.Taps (Signal.C (f ∘ x)) ⟨u, 0⟩ from this h id
  intro u A x hx
  induction hx with
  | actual h =>
      intro f
      exact .has (fun _ _ e => congrArg f (h e))
  | @segment u v _ _ _ _ a b ha hb hab ih₁ ih₂ =>
      intro f
      have : a • (⟨u, 0⟩ : Pair) + b • (⟨v, 0⟩ : Pair) = ⟨a • u + b • v, 0⟩ :=
        Pair.ext rfl (by simp)
      rw [← this]
      exact .convex (ih₁ f) (ih₂ f) ha hb hab
  | @combine _ A B _ x y z' _ _ h ihx ihy =>
      intro f
      classical
      have hfac : FactorsThrough (f ∘ z') (fun l => (x l, y l)) :=
        fun _ _ e => congrArg f (h _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2)
      obtain ⟨g, eq⟩ := (factorsThrough_iff _).mp hfac
      let δ (a b : A) : R := if a = b then 1 else 0
      let I := (Set.finite_range x).toFinset
      have : f ∘ z' = ∑ a ∈ I, (δ a ∘ x) * ((g ∘ Prod.mk a) ∘ y) := by
        rw [eq]
        funext l
        have : x l ∈ I := by simp [I]
        simp [Finset.sum_apply, δ, this]
      rw [this, map_sum]
      apply Taps.sum
      intro a _
      rw [map_mul]
      simpa only [zero_add] using (ihx (δ a)).mul (ihy (g ∘ Prod.mk a))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
variable {R L X : Type} [CommRing R] {T : Bose R L X}
  {x y : Signal R L X} {f g : PL} {ι : Type*}
lemma Read.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Read x (f i)) : T.Read x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h
lemma Read.zero (f : PL) : T.Read 0 f := by
  induction f using PL.induction with
  | pair a => exact .tap (.zero a)
  | sup _ _ h h' => exact h.sup h'
  | inf _ _ h _ => exact h.mono inf_le_left
lemma Read.add_same (hx : T.Read x f) (hy : T.Read y f) :
    T.Read (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)
lemma Read.sum {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Read (z i) f) : T.Read (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Read x f) (fun _ _ => Read.add_same) (.zero f) h
namespace Tapped
lemma zero (hf : f.Cvx) : T.Tapped 0 f :=
  ⟨hf, fun _ _ => .zero _⟩
lemma add (hx : T.Tapped x f) (hy : T.Tapped y f) :
    T.Tapped (x + y) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).add (hy.2 _ h)⟩
lemma smul (hx : T.Tapped x f) (r : R) : T.Tapped (r • x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).smul r⟩
lemma neg (hx : T.Tapped x f) : T.Tapped (-x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).neg⟩
lemma sum {s : Finset ι} {z : ι → Signal R L X} (hf : f.Cvx)
    (h : ∀ i ∈ s, T.Tapped (z i) f) : T.Tapped (∑ i ∈ s, z i) f :=
  ⟨hf, fun _ ha => .sum fun _ hi => (h _ hi).2 _ ha⟩
lemma mono (hx : T.Tapped x f) (hg : g.Cvx) (h : g ≤ f) : T.Tapped x g :=
  ⟨hg, fun _ ha => hx.2 _ (ha.trans h)⟩
lemma read (hx : T.Tapped x f) : T.Read x f := by
  obtain ⟨⟨s, hs, rfl⟩, h⟩ := hx
  exact .sup' hs fun _ ha => .tap (h _ (Finset.le_sup' _ ha))
end Tapped
lemma Taps.one (s : Plane) : T.Taps 1 ⟨s, 0⟩ := by
  rw [← map_one (Signal.C (R := R) (L := L) (X := X))]
  exact .has fun _ _ _ => rfl
lemma Taps.pow {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) ⟨a.site, n * a.b⟩ := by
  induction n with
  | zero => simpa using Taps.one (T := T) a.site
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx
lemma Taps.pow_rescale {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) (a.rescale (n : ℝ)⁻¹) := by
  simpa only [Pair.rescale, div_inv_eq_mul, mul_comm] using hx.pow n
lemma Tapped.pow (hx : T.Tapped x f) {n : ℕ} (hn : 0 < n) :
    T.Tapped (x ^ n) (f.rescale (n : ℝ)⁻¹) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hx.1.rescale (by positivity), fun a ha => ?_⟩
  have ha' := PL.rescale_mono _ h.le ha
  simp only [← Pair.pl_rescale _ h.ne', PL.rescale_rescale, inv_mul_cancel₀ h.ne',
    PL.rescale_one] at ha'
  simpa only [Pair.rescale_rescale, mul_inv_cancel₀ h.ne', Pair.rescale_one] using
    (hx.2 _ ha').pow_rescale n
lemma Read.frob (hx : T.Read x f) (p j : ℕ) [Fact p.Prime] [CharP R p] :
    T.Read (x ^ p ^ j) (f.rescale ((p : ℝ) ^ j)⁻¹) := by
  have hp := (Fact.out : p.Prime).pos
  rw [← Nat.cast_pow]
  have hn : 0 < ((p ^ j : ℕ) : ℝ)⁻¹ := by positivity
  induction hx with
  | tap h =>
    rw [← Pair.pl_rescale _ hn.ne']
    exact .tap (h.pow_rescale _)
  | @add x y f g _ _ hx hy =>
    have hadd : (x + y) ^ p ^ j = x ^ p ^ j + y ^ p ^ j :=
      funext fun l => add_pow_char_pow (x l) (y l) p j
    rw [hadd]
    refine (hx.add hy).mono ?_
    intro P
    simp only [PL.inf_apply, PL.rescale_apply, min_div_div_right hn.le, le_refl]
  | sup _ _ hx hy =>
    refine (hx.sup hy).mono ?_
    intro P
    simp only [PL.sup_apply, PL.rescale_apply, max_div_div_right hn.le, le_refl]
  | mono _ h hx => exact hx.mono (PL.rescale_mono _ hn.le h)
lemma Taps.tapped {a : Pair} (hx : T.Taps x a) : T.Tapped x a.pl := by
  refine ⟨a.cvx, fun b hb => ?_⟩
  obtain ⟨e, h⟩ := (b.pl_le_iff a).mp hb
  change T.Taps x ⟨b.site, b.b⟩
  rw [e]
  exact hx.lower h
lemma tapped_sup'_pl {s : Finset Pair} (hs : s.Nonempty) (h : ∀ a ∈ s, T.Taps x a) :
    T.Tapped x (s.sup' hs Pair.pl) :=
  ⟨PL.cvx_sup'_pl hs, fun _ ha =>
    Pair.mem_of_le (A := {a | T.Taps x a})
      (fun _ ha _ hb _ _ => Taps.convex ha hb)
      (fun _ _ _ hab ha => Taps.lower ha hab) hs (fun {_} => h _) ha⟩
lemma Tapped.sup (hf : T.Tapped x f) (hg : T.Tapped x g) :
    T.Tapped x (f ⊔ g) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf.1
  obtain ⟨u, hu, rfl⟩ := hg.1
  rw [← Finset.sup'_union hs hu]
  refine tapped_sup'_pl _ fun a ha => ?_
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hf.2 a (Finset.le_sup' _ ha)
  · exact hg.2 a (Finset.le_sup' _ ha)
lemma Tapped.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Tapped x (f i)) : T.Tapped x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h
lemma Tapped.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Tapped x (f i)) : T.Tapped x (finSup f) :=
  finSup_induction (fun _ _ => Tapped.sup) h
lemma Read.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Read x (f i)) : T.Read x (finSup f) :=
  finSup_induction (fun _ _ => Read.sup) h
lemma Tapped.mul (hx : T.Tapped x f) (hy : T.Tapped y g)
    (hc : f.FiniteConv g) : T.Tapped (x * y) (f.conv g) := by
  refine ⟨hx.1.conv hy.1 hc, fun a ha => ?_⟩
  obtain ⟨b, c, e, hb, hc⟩ := hc.split ha
  simpa only [e] using (hx.2 _ hb).mul (hy.2 _ hc)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Universal ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X Y Z J : Type} [CommRing R] [Finite J]
  {T : Bose R L X} {U : Bose R L Y}
lemma addRows_embeds_iff {r : Z → Pair} {e : X ⊕ Z → Y} (he : Function.Injective e) :
    (T.addRows r).Embeds U e ↔
      T.Embeds U (e ∘ Sum.inl) ∧ ∀ z, U.row (e (.inr z)) = r z :=
  ⟨fun h => ⟨(T.embeds_addRows r).trans h, fun z => h.row (.inr z)⟩,
    fun h => h.1.addRows he h.2⟩
lemma addTaps_embeds_iff {b : J → Pair} {z : J → Signal R L X} {e : X → Y} :
    (T.addTaps b z).Embeds U e ↔
      T.Embeds U e ∧ ∀ j, U.Taps (Signal.rename e (z j)) (b j) :=
  ⟨fun h => ⟨(T.embeds_addTaps b z).trans h, fun j => h.tap (.inr j)⟩,
    fun h => h.1.addTaps h.2⟩
lemma addTap_embeds_iff {b : Pair} {z : Signal R L X} {e : X → Y} :
    (T.addTap b z).Embeds U e ↔
      T.Embeds U e ∧ U.Taps (Signal.rename e z) b := by
  simp [addTap, addTaps_embeds_iff]
theorem prod_embeds_iff {L' : Type} {U : Bose R L' Y} {V : Bose R (L × L') Z}
    {e : X ⊕ Y → Z} (he : Function.Injective e) :
    (T.prod U).Embeds V e ↔
      (T.comap Prod.fst).Embeds V (e ∘ Sum.inl) ∧
      (U.comap Prod.snd).Embeds V (e ∘ Sum.inr) := by
  constructor
  · intro h
    refine ⟨⟨he.comp Sum.inl_injective,
        fun _ _ _ k => ⟨(h.label k).1.1, (h.label k).2⟩,
        fun x => h.row (.inl x), ?_⟩,
      ⟨he.comp Sum.inr_injective,
        fun _ _ _ k => ⟨(h.label k).1.2, (h.label k).2⟩,
        fun y => h.row (.inr y), ?_⟩⟩
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inl i)
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inr i)
  · rintro ⟨h, g⟩
    refine ⟨he, fun _ _ _ k => ⟨⟨(h.label k).1, (g.label k).1⟩, (h.label k).2⟩,
      Sum.rec h.row g.row, ?_⟩
    rintro (i | j) <;> simp only [prod, Sum.elim_inl, Sum.elim_inr,
      Signal.comap_rename, Signal.rename_rename]
    · exact h.tap i
    · exact g.tap j
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Embedding ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X Z α : Type} [CommRing R] [Finite α]
namespace Mask
variable (M : Mask)
lemma rename_share (f : X → Z) (j : M.Y → X) (z : Signal R L X) (c : Option M.Y) :
    Signal.rename f (M.share j z c) = M.share (f ∘ j) (Signal.rename f z) c := by
  cases c <;> simp
lemma rename_tapSig (f : X → Z) (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    Signal.rename f (M.tapSig j z i) = M.tapSig (f ∘ j) (Signal.rename f z) i := by
  cases i
  · exact M.rename_share f j z none
  · exact Signal.rename_var f _
structure Applied (T : Bose R L X) (j : M.Y → X) (z : Signal R L X) : Prop where
  row (y : M.Y) : T.row (j y) = M.row y
  tap (i : M.Tap) : T.Taps (M.tapSig j z i) (M.tapLoc i)
namespace Applied
variable {M} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X} (h : M.Applied T j z)
include h
lemma head (i : M.I) : T.Taps (M.share j z none) (M.head i) :=
  h.tap (.inl i)
lemma side (y : M.Y) (i : M.J y) : T.Taps (Signal.var (j y)) (M.side y i) :=
  h.tap (.inr ⟨y, i⟩)
lemma sideFacet (y : M.Y) (i : Option (M.J y)) :
    T.Taps (Signal.var (j y)) (M.sideFacet y i) := by
  cases i with
  | none => rw [sideFacet_none, ← h.row]; exact .row _
  | some i => exact h.side y i
lemma rename {U : Bose R L Z} {f : X → Z} (hf : T.Embeds U f) :
    M.Applied U (f ∘ j) (Signal.rename f z) where
  row y := (hf.row _).trans (h.row y)
  tap i := by rw [← rename_tapSig]; exact hf.taps (h.tap i)
end Applied
end Mask
namespace Bose
lemma mask_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : Mask} {z : Signal R L X} {f : X ⊕ M.Y → Z}
    (hf : Function.Injective f) :
    (T.mask M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      M.Applied U (f ∘ Sum.inr) (Signal.rename (f ∘ Sum.inl) z) := by
  simp only [mask, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc]
  exact and_congr_right' ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩
lemma masks_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : α → Mask} {z : α → Signal R L X}
    {f : X ⊕ (Σ i, (M i).Y) → Z} (hf : Function.Injective f) :
    (T.masks M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      ∀ i, (M i).Applied U (fun y => f (.inr ⟨i, y⟩)) (Signal.rename (f ∘ Sum.inl) (z i)) := by
  simp only [masks, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc, Sigma.forall, ← forall_and]
  exact and_congr_right' (forall_congr' fun i => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩)
variable (T : Bose R L X)
lemma embeds_mask (M : Mask) (z : Signal R L X) :
    T.Embeds (T.mask M z) Sum.inl :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).1
lemma applied_mask (M : Mask) (z : Signal R L X) :
    M.Applied (T.mask M z) Sum.inr (Signal.rename Sum.inl z) :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).2
lemma embeds_masks (M : α → Mask) (z : α → Signal R L X) :
    T.Embeds (T.masks M z) Sum.inl :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).1
lemma applied_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (M i).Applied (T.masks M z) (fun y => Sum.inr ⟨i, y⟩) (Signal.rename Sum.inl (z i)) :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).2 i
variable {T} {U : Bose R L Z} {f : X → Z}
lemma Embeds.mask (h : T.Embeds U f) (M : Mask) (z : Signal R L X) :
    (T.mask M z).Embeds (U.mask M (Signal.rename f z)) (Sum.map f id) := by
  rw [mask_embeds_iff (h.inj.sumMap Function.injective_id)]
  refine ⟨h.trans (U.embeds_mask _ _), ?_⟩
  change M.Applied _ _ (Signal.rename (Sum.inl ∘ f) z)
  rw [← Signal.rename_rename]
  exact U.applied_mask _ _
lemma Embeds.masks (h : T.Embeds U f) (M : α → Mask) (z : α → Signal R L X) :
    (T.masks M z).Embeds (U.masks M (fun i => Signal.rename f (z i))) (Sum.map f id) := by
  rw [masks_embeds_iff (h.inj.sumMap Function.injective_id)]
  refine ⟨h.trans (U.embeds_masks _ _), fun i => ?_⟩
  change (M i).Applied _ _ (Signal.rename (Sum.inl ∘ f) (z i))
  rw [← Signal.rename_rename]
  exact U.applied_masks _ _ _
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X : Type} [CommRing R]
namespace Mask.Applied
variable {M : Mask} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X}
  (h : M.Applied T j z)
include h
lemma tappedShare (c : Option M.Y) :
    T.Tapped (M.share j z c) (M.clause c) := by
  cases c with
  | none => exact Bose.Tapped.finSup fun i => (h.head i).tapped
  | some y => exact Bose.Tapped.finSup fun i => (h.sideFacet y i).tapped
lemma read : T.Read z M.profile := by
  rw [← M.sum_share j z]
  exact .sum fun c _ => (h.tappedShare c).read.mono (finInf_le M.clause c)
end Mask.Applied
namespace Bose
variable {α : Type} [Finite α] (T : Bose R L X)
lemma read_mask (M : Mask) (z : Signal R L X) :
    (T.mask M z).Read (Signal.rename Sum.inl z) M.profile :=
  (T.applied_mask M z).read
lemma read_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (T.masks M z).Read (Signal.rename Sum.inl (z i)) (M i).profile :=
  (T.applied_masks M z i).read
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Tent ===
section
open OAI.NumberTheory.Transcendence.Tensor
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X : Type} [CommRing R] {T : Bose R L X}
private lemma axis_taps {w : Signal R L X} {C a : ℝ}
    (hn : T.Taps w ⟨-C • axis, 0⟩) (hp : T.Taps w ⟨C • axis, 0⟩)
    (ha : |a| ≤ C) : T.Taps w ⟨a • axis, 0⟩ := by
  have : Convex ℝ {x : ℝ | T.Taps w ⟨x • axis, 0⟩} := by
    intro x hx y hy u v hu hv h
    change T.Taps w _
    convert Bose.Taps.convex hx hy hu hv h using 1
    apply Pair.ext <;> simp [add_smul, mul_smul]
  exact this.ordConnected.out hn hp (abs_le.mp ha)
private lemma mask_mul {M : Mask} {j : M.Y → X} {w c : Signal R L X}
    (h : M.Applied T j w)
    (hhead : ∀ i, T.Taps c ⟨(M.head i).site, 0⟩)
    (hside : ∀ y i, T.Taps c ⟨(M.sideFacet y i).site, 0⟩) :
    T.Read (c * w) M.profile := by
  have aux {x : Signal R L X} {a : Pair}
      (hx : T.Taps x a) (hc : T.Taps c ⟨a.site, 0⟩) :
      T.Read (c * x) a.pl := by
    exact .tap (by simpa using hc.mul (b := a.b) hx)
  have mul_share (k : Option M.Y) : T.Read (c * M.share j w k) (M.clause k) := by
    cases k with
    | none => exact .finSup fun i => aux (h.head i) (hhead i)
    | some y => exact .finSup fun i => aux (h.sideFacet y i) (hside y i)
  rw [← M.sum_share j w, Finset.mul_sum]
  exact .sum fun k _ => (mul_share k).mono (finInf_le M.clause k)
namespace Activation.Tent
def catalyst (u : Tent) (s : Plane) : Mask :=
  u.mask.cap ⟨s, 0⟩ u.mask_neg
lemma catalyst_neg (u : Tent) (s : Plane) :
    (u.catalyst s).profile 0 < 0 := by
  rw [catalyst, Mask.profile_cap]
  exact lt_of_le_of_lt (inf_le_left (α := ℝ)) u.mask_neg
lemma Small.read_catalyst {u : Tent} {C : ℝ} (hu : u.Small C)
    {s : Plane} {j : u.mask.Y → X} {w : L → R}
    (h : u.mask.Applied T j (Signal.C w))
    (c : L → R) {z : L → R}
    (hn : T.label.Has (-C • axis) c)
    (hp : T.label.Has (C • axis) c)
    (hs : T.label.Has s (z + c * w)) :
    T.Read (Signal.C z) (u.catalyst s).profile := by
  have tap {a : ℝ} (ha : |a| ≤ C) : T.Taps (Signal.C c) ⟨a • axis, 0⟩ :=
    axis_taps (.has hn.center) (.has hp.center) ha
  have hm : T.Read (Signal.C (c * w)) u.mask.profile := by
    rw [map_mul]
    refine mask_mul h (fun i => tap (hu.2.1 i)) ?_
    rintro y (_ | i)
    · exact tap hu.1
    · exact tap (hu.2.2 i)
  have hh := (Bose.Read.tap (.has hs.center)).sub hm
  rw [← map_sub, add_sub_cancel_right] at hh
  rwa [catalyst, Mask.profile_cap, inf_comm]
end Activation.Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Basic ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R S L L' X Y : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y} {V : Bose S L' Y}
  {x y : Signal R L X} {p n : ℕ} {f g : PL}
lemma Tag.lower (hx : T.Tag p n x f) {m : ℕ} (h : m ≤ n) : T.Tag p m x f := by
  induction hx generalizing m with
  | bottom => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h; exact .bottom
  | read hx => exact .read hx
  | dvd hx => exact .dvd hx
  | frob hz he hfg =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact .bottom
    · obtain rfl : m = 1 := le_antisymm h hm
      exact .frob hz he hfg
  | add _ _ ix iy => exact .add (ix h) (iy h)
  | sup _ _ ix iy => exact .sup (ix h) (iy h)
  | mono _ he ix => exact .mono (ix h) he
  | smul _ _ ix => exact .smul (ix h) _
  | mul _ hy ix => exact .mul (ix h) hy
  | @mul_add a b _ _ _ _ _ _ xt yt hc hx0 hu huc ix iy =>
    rw [← Nat.add_sub_of_le (min_le_left m a)]
    exact .mul_add (ix (min_le_right _ _)) (iy (by omega)) xt yt hc hx0 hu huc
lemma Tag.transport (hx : T.Tag p n x f) (F : Signal R L X →+* Signal S L' Y) (φ : R → S)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a)
    (hs : ∀ r x, F (r • x) = φ r • F x)
    (hc : ∀ {x}, (∀ l, MvPolynomial.constantCoeff (x l) = 0) →
      ∀ l, MvPolynomial.constantCoeff (F x l) = 0) :
    V.Tag p n (F x) f := by
  induction hx with
  | bottom => exact .bottom
  | read hx => exact .read (hx.transport F.toAddMonoidHom ht)
  | dvd hx => exact .dvd (by simpa using map_dvd F hx)
  | frob hz he hfg =>
    exact .frob (hz.transport F.toAddMonoidHom ht) (by simpa using map_dvd F he) hfg
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ he ix => exact .mono ix he
  | smul _ _ ix => rw [hs]; exact .smul ix _
  | mul _ hy ix => rw [map_mul]; exact .mul ix (ht hy)
  | mul_add _ _ xt yt hpos hx0 hu huc ix iy =>
    rw [map_mul]
    exact .mul_add ix iy (ht xt) (ht yt) hpos (hc hx0) (ht hu) huc
lemma Embeds.tag {e : X → Y} (h : T.Embeds U e) (hx : T.Tag p n x f) :
    U.Tag p n (Signal.rename e x) f := by
  refine hx.transport (Signal.rename e).toRingHom id h.taps (map_smul (Signal.rename e)) ?_
  intro x h l
  simp [Signal.rename_apply, h]
lemma Tag.map (hx : T.Tag p n x f) (φ : R →+* S) :
    (T.map φ).Tag p n (Signal.map φ x) f := by
  refine hx.transport (Signal.map φ) φ (fun h => h.map φ) (fun r x => ?_) (fun h l => ?_)
  · funext l
    simp [Signal.map_apply, Algebra.smul_def]
  · simp [Signal.map_apply, h]
lemma Tag.comap (hx : T.Tag p n x f) (c : L' → L) :
    (T.comap c).Tag p n (Signal.comap c x) f :=
  hx.transport (Signal.comap c).toRingHom id (fun h => h.comap c)
    (fun _ _ => rfl) (fun h l => h (c l))
lemma Tag.zero : T.Tag p n 0 f := .dvd (dvd_zero _)
lemma Tag.add_same (hx : T.Tag p n x f) (hy : T.Tag p n y f) : T.Tag p n (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)
lemma Tag.neg (hx : T.Tag p n x f) : T.Tag p n (-x) f := by
  simpa using hx.smul (-1 : R)
lemma Tag.sub (hx : T.Tag p n x f) (hy : T.Tag p n y g) : T.Tag p n (x - y) (f ⊓ g) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma Tag.sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Tag p n (z i) f) :
    T.Tag p n (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Tag p n x f) (fun _ _ => Tag.add_same) .zero h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.VTagLift ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X : Type} [CommRing R]
variable {T : Bose R L X} {p : ℕ}
lemma VTag.of_tag {n : ℕ} {z : L → R} {req : PL → Prop} {g : PL}
    (ht : T.Tag p n (Signal.C z) g) (hr : req g) :
    T.VTag p n z req := by
  intro Y _ U e he _ hε
  exact ⟨Y, U, id, .refl U hε.le, g, by simpa using he.tag ht, hr⟩
lemma VTag.realize [Finite X] {ι : Type} [Finite ι]
    {n : ι → ℕ} {z : ι → L → R} {req : ι → PL → Prop}
    (hv : ∀ i, T.VTag p (n i) (z i) (req i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y),
      T.Path U e ε ∧ ∀ i, ∃ g, U.Tag p (n i) (Signal.C (z i)) g ∧ req i g := by
  classical
  suffices ∀ s : Finset ι, ∃ (Y : Type) (U : Bose R L Y) (e : X → Y),
      T.Path U e ε ∧ ∀ i ∈ s, ∃ g, U.Tag p (n i) (Signal.C (z i)) g ∧ req i g by
    let fin := Fintype.ofFinite ι
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨X, T, id, .refl T hε.le, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨Y, U, e, hpath, htags⟩ := ih (half_pos hε)
    have := hpath.finite
    obtain ⟨Z, V, d, hpath', htag⟩ := hv i hpath.embeds (half_pos hε)
    refine ⟨Z, V, d ∘ e, (hpath.trans hpath').mono (add_halves ε).le, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact htag
    · obtain ⟨g, ht, hr⟩ := htags j hj
      exact ⟨g, by simpa using hpath'.embeds.tag ht, hr⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Reach ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Real NumberField
lemma Primes.Band.Covers.eventually {B : Primes.Band} {q : ℝ} (h : B.Covers q) (hq : 1 ≤ q) :
    ∀ᶠ x in atTop, ∃ n : ℕ, x / q ^ n ∈ B.carrier := by
  obtain ⟨c, hc⟩ := B.isCompact.bddAbove
  filter_upwards [eventually_gt_atTop c, eventually_gt_atTop 0] with x hx hx'
  obtain ⟨n, hn⟩ := h x hx'
  cases n with
  | ofNat n =>
    have hm : x ≤ x * q ^ n := le_mul_of_one_le_right hx'.le (one_le_pow₀ hq)
    exact False.elim (hx.not_ge (hm.trans (hc hn)))
  | negSucc n =>
    exact ⟨n + 1, by rw [div_eq_mul_inv]; exact hn⟩
namespace Activation.LowSensors
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E ι : Type}
def Reaches (S : Sensors (𝓞 K) E) (a : Low Q E) (ρ : ℝ) : Prop :=
  ∀ x ∈ a.S.carrier, ∀ y : ℝ, 0 < y → |log y - log x| ≤ ρ →
    ∃ t, S.Has a.x t ∧ a.v * y ≤ t.W y
variable {S T : Sensors (𝓞 K) E} {a : Low Q E} {ρ : ℝ}
lemma Reaches.mono (h : Reaches S a ρ)
    (hST : ∀ ⦃z t⦄, S.Has z t → T.Has z t) : Reaches T a ρ := by
  intro x hx y hy hd
  obtain ⟨t, ht, hw⟩ := h x hx y hy hd
  exact ⟨t, hST ht, hw⟩
lemma Reaches.covers (h : Reaches S a ρ) (hρ : 0 ≤ ρ) : S.Covers a.x Q.q a.v := by
  have hq : (1 : ℝ) ≤ Q.q := by exact_mod_cast Q.prime_q.one_lt.le
  filter_upwards [a.fundamental.covers.eventually hq] with x hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, h _ hn _ (a.S.pos_of_mem hn) (by simpa using hρ)⟩
namespace Resolution
variable (r : Resolution) [Fintype ι] (lows : ι → Low Q E)
def sensors : Sensors (𝓞 K) E where
  I := Σ i, r.Index (lows i).S
  tent ij := r.tent (lows ij.1).v_pos ij.2
  z ij := (lows ij.1).x
lemma reaches (i : ι) : Reaches (r.sensors lows) (lows i) (r.η ^ 2) := by
  intro x hx y hy hd
  obtain ⟨j, hj⟩ := r.reach (lows i).v_pos hx hy hd
  exact ⟨_, ⟨⟨i, j⟩, rfl, rfl⟩, hj⟩
end Resolution
end Activation.LowSensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Coeff ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
theorem coe_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    ↑(MvPolynomial.map φ p) = MvPowerSeries.map φ (p : MvPowerSeries σ R) := by
  ext
  simp [MvPolynomial.coeff_map]
open Graded
variable {R S S' K L X : Type} [CommRing R] [CommRing S] [CommRing S'] [Field K]
  (T : Bose R L X)
theorem ext {T U : Bose R L X} (label : T.label = U.label) (row : T.row = U.row)
    (I : T.I = U.I) (loc : T.loc ≍ U.loc) (tap : T.tap ≍ U.tap) : T = U := by
  cases T; cases U; dsimp at *
  cases I
  cases loc; cases tap
  subst_vars
  rfl
lemma map_map (φ : R →+* S) (ψ : S →+* S') :
    (T.map φ).map ψ = T.map (ψ.comp φ) :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_map ..)
lemma map_id : T.map (RingHom.id R) = T :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_id ..)
@[simp] lemma powers_zero : T.powers 0 = 1 := by simp [powers]
lemma powers_single (i : T.I) (n : ℕ) :
    T.powers (Finsupp.single i n) = T.tap i ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma powers_add (d e : T.I →₀ ℕ) : T.powers (d + e) = T.powers d * T.powers e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)
lemma powers_map (φ : R →+* S) (d : T.I →₀ ℕ) :
    (T.map φ).powers d = Signal.map φ (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
lemma powers_comap {L' : Type} (f : L' → L) (d : T.I →₀ ℕ) :
    (T.comap f).powers d = Signal.comap f (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
lemma powers_addRows {Y : Type} (r : Y → Pair) (d : T.I →₀ ℕ) :
    (T.addRows r).powers d = Signal.rename Sum.inl (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
lemma map_addRows {Y : Type} (r : Y → Pair) (φ : R →+* S) :
    (T.addRows r).map φ = (T.map φ).addRows r :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <| funext fun _ => Signal.map_rename ..)
variable (t : ℝ)
lemma graded_coeff (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    (T.graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * (T.powers d.2 l : MvPowerSeries X R)) := rfl
lemma graded_map_coeff (φ : R →+* S) (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    ((T.map φ).graded t (BoseWeight.map φ w)).coeff l d = φ ((T.graded t w).coeff l d) := by
  erw [graded_coeff, BoseWeight.map_apply, powers_map, Signal.map_apply, coe_map,
    ← map_mul, MvPowerSeries.coeff_map]
variable [Finite L] [Finite X]
lemma press_map (T : Bose R L X) (φ : R →+* S) (P : Pricing S K) (t : ℝ)
    (w : BoseWeight K L X) :
    (T.map φ).press P t w = T.press (P.comp φ) t w :=
  congrArg (fun U : Bose K L X => (U.graded t w).pressure P.price) (T.map_map φ P.map)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Split ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Graded
variable {X I J : Type}
def splitTaps : Deg X (I ⊕ J) ≃+ Deg X I × (J →₀ ℕ) :=
  (AddEquiv.prodCongr (.refl _) Finsupp.sumFinsuppAddEquivProdFinsupp).trans
    AddEquiv.prodAssoc.symm
@[simp] lemma splitTaps_row (d : Deg X (I ⊕ J)) : (splitTaps d).1.1 = d.1 := rfl
@[simp] lemma splitTaps_tap (d : Deg X (I ⊕ J)) (i : I) :
    (splitTaps d).1.2 i = d.2 (.inl i) := rfl
@[simp] lemma splitTaps_new (d : Deg X (I ⊕ J)) (j : J) :
    (splitTaps d).2 j = d.2 (.inr j) := rfl
lemma splitTaps_symm (d : Deg X I × (J →₀ ℕ)) :
    splitTaps.symm d = (d.1.1, d.1.2.sumElim d.2) := rfl
def splitTap : Deg X (I ⊕ Unit) ≃+ Deg X I × ℕ :=
  splitTaps.trans (AddEquiv.prodCongr (.refl _) (Finsupp.uniqueAddEquiv ()))
@[simp] lemma splitTap_row (d : Deg X (I ⊕ Unit)) : (splitTap d).1.1 = d.1 := rfl
@[simp] lemma splitTap_tap (d : Deg X (I ⊕ Unit)) (i : I) :
    (splitTap d).1.2 i = d.2 (.inl i) := rfl
@[simp] lemma splitTap_new (d : Deg X (I ⊕ Unit)) :
    (splitTap d).2 = d.2 (.inr ()) := rfl
lemma splitTap_symm (d : Deg X I × ℕ) :
    splitTap.symm d = (d.1.1, d.1.2.sumElim (Finsupp.single () d.2)) := rfl
variable {Y : Type}
def splitRows : Deg (X ⊕ Y) I ≃+ Deg X I × (Y →₀ ℕ) :=
  (AddEquiv.prodComm.trans splitTaps).trans (.prodCongr .prodComm (.refl _))
@[simp] lemma splitRows_row (d : Deg (X ⊕ Y) I) (x : X) :
    (splitRows d).1.1 x = d.1 (.inl x) := rfl
@[simp] lemma splitRows_tap (d : Deg (X ⊕ Y) I) : (splitRows d).1.2 = d.2 := rfl
@[simp] lemma splitRows_new (d : Deg (X ⊕ Y) I) (y : Y) :
    (splitRows d).2 y = d.1 (.inr y) := rfl
lemma splitRows_symm (d : Deg X I × (Y →₀ ℕ)) :
    splitRows.symm d = (d.1.1.sumElim d.2, d.1.2) := rfl
end Graded
namespace Bose
open Graded
variable {R S L X : Type} [CommRing R] [CommRing S] (T : Bose R L X)
section
variable {J : Type} [Finite J] (a : J → Pair) (z : J → Signal R L X)
lemma map_addTaps (φ : R →+* S) :
    (T.addTaps a z).map φ = (T.map φ).addTaps a (fun j => Signal.map φ (z j)) := by
  simp only [map, addTaps]
  congr 1
  funext i
  cases i <;> rfl
lemma powers_addTaps (e : T.I →₀ ℕ) (n : J →₀ ℕ) :
    (T.addTaps a z).powers (e.sumElim n) =
      T.powers e * n.prod (fun j k => z j ^ k) :=
  Finsupp.prod_sumElim ..
lemma score_addTaps (t : ℝ) (d : Deg X T.I) (n : J →₀ ℕ) :
    (T.addTaps a z).score t (splitTaps.symm (d, n)) =
      T.score t d + n.sum (fun j k => k * (a j).b) / t := by
  change
    ((d.2.sumElim n).sum (fun i k => (k : ℝ) * (Sum.elim T.loc a i).b) -
      d.1.sum (fun x k => (k : ℝ) * (T.row x).b)) / t = _
  rw [Finsupp.sum_sumElim, add_sub_right_comm, add_div]
  rfl
end
section
variable (a : Pair) (z : Signal R L X)
lemma map_addTap (φ : R →+* S) :
    (T.addTap a z).map φ = (T.map φ).addTap a (Signal.map φ z) :=
  T.map_addTaps _ _ φ
lemma powers_addTap (e : T.I →₀ ℕ) (n : ℕ) :
    (T.addTap a z).powers (e.sumElim (Finsupp.single () n)) =
      T.powers e * z ^ n := by
  unfold addTap
  rw [powers_addTaps, Finsupp.prod_single_index (by simp)]
lemma score_addTap (t : ℝ) (d : Deg X T.I) (n : ℕ) :
    (T.addTap a z).score t (splitTap.symm (d, n)) =
      T.score t d + n * a.b / t := by
  refine (T.score_addTaps (fun _ => a) (fun _ => z) t d (Finsupp.single () n)).trans ?_
  rw [Finsupp.sum_single_index (by simp)]
end
lemma score_addRows {Y : Type} (r : Y → Pair) (t : ℝ) (d : Deg X T.I) (n : Y →₀ ℕ) :
    (T.addRows r).score t (splitRows.symm (d, n)) =
      T.score t d - n.sum (fun y k => k * (r y).b) / t := by
  change
    (d.2.sum (fun i k => (k : ℝ) * (T.loc i).b) -
      (d.1.sumElim n).sum (fun x k => (k : ℝ) * (Sum.elim T.row r x).b)) / t = _
  rw [Finsupp.sum_sumElim, sub_add_eq_sub_sub, sub_div]
  rfl
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Read ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {R L α : Type} [CommRing R] [Finite α]
variable (V : View Plane L) (M : α → Mask) (x : α → L → R)
lemma applied_maskBose (i : α) :
    (M i).Applied (V.maskBose M x) (fun y => Sum.inr ⟨i, y⟩) (Signal.C (x i)) := by
  simpa only [Signal.rename_C] using
    (Bose.empty R V).applied_masks M (fun j => Signal.C (x j)) i
lemma read_maskBose (i : α) :
    (V.maskBose M x).Read (Signal.C (x i)) (M i).profile :=
  (V.applied_maskBose M x i).read
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Read ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open OAI.NumberTheory.Transcendence.Tensor (Plane)
lemma Has.read {R L : Type} [CommRing R]
    {S : Sensors R L} {z : L → R} {t : Tent}
    (V : View Plane L) (h : S.Has z t) :
    (S.bose V).Read (Signal.C z) t.mask.profile := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact V.read_maskBose S.masks S.z i
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Frob ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Primes
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
variable {K : Type} [Field K] [NumberField K]
variable {L X : Type} {v : FinPlace K} {g : Gal(K/ℚ)}
private lemma frobTag_aux {T : Bose v.whole L X} {x : L → 𝓞 K} {f : PL}
    (hf : IsFrob v g) (hr : T.Read (Signal.C (v.toWhole ∘ (g • x))) f) :
    T.Tag v.resPrime.val 1 (Signal.C (v.toWhole ∘ x)) (f.rescale v.resPrime.val) := by
  apply Bose.Tag.frob hr
  · have h : (v.resPrime.val : L → v.whole) ∣
        (v.toWhole ∘ x) ^ v.resPrime.val - v.toWhole ∘ (g • x) := by
      have each (l : L) : (v.resPrime.val : v.whole) ∣
          v.toWhole (x l) ^ v.resPrime.val - v.toWhole (g • x l) := by
        rw [← map_pow, ← map_sub]
        apply v.resPrime_dvd_whole hf.1
        rw [v.residue_toWhole_eq_zero]
        simpa using neg_mem (hf.2 (x l))
      choose y hy using each
      exact ⟨y, funext hy⟩
    simpa only [map_natCast, map_sub, map_pow] using map_dvd (Signal.C (X := X)) h
  · intro P
    have hp : (v.resPrime.val : ℝ) ≠ 0 := by exact_mod_cast v.resPrime.property.ne_zero
    rw [PL.rescale_apply, mul_div_cancel₀ _ hp, Nat.cast_smul_eq_nsmul]
namespace Activation.Sensors
open OAI.NumberTheory.Transcendence.Tensor (Plane)
lemma Has.frobTag {S : Sensors (𝓞 K) L} {z : L → 𝓞 K} {t : Tent}
    (V : View Plane L) (hf : IsFrob v g) (h : S.Has (g • z) t) :
    ((S.map v.toWhole).bose V).Tag v.resPrime.val 1 (Signal.C (v.toWhole ∘ z))
      (t.mask.profile.rescale v.resPrime.val) :=
  frobTag_aux hf ((h.map _).read V)
end Activation.Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
  {s : Scale q P} {g : Gal(K/ℚ)}
  {V : View Plane L} {n : ℕ} {S : Sensors (𝓞 K) L} {z : Fin n → L → 𝓞 K}
private lemma gains {h : ℝ} {hist : Hist} {block : Block}
    {boost : Band} {gain lo hi : ℝ}
    (sur : Surplus s (primeWeight g) (primeWeight (1 : Gal(K/ℚ))) h hist block boost gain lo hi)
    {j : Fin n} (he : Eligible s g V S (z j)) {b : Batch} (hb : b ∈ block) :
    Gain.Gains (install (shape (radius P)) z S hist) V (z j) (shape (radius P) b)
      (b.left (radius P)) (b.right (radius P)) (h + gain) := by
  let r := radius P
  let T := install (shape r) z S hist
  obtain ⟨ρ, hρ, cert⟩ := he T (fun _ _ => install_has_old _ _ _)
  refine ⟨min ρ (r.inner / 2), lt_min hρ (half_pos r.inner_pos),
    b.left r / 100, div_pos (b.left_pos r) (by norm_num), ?_⟩
  intro x hx
  have hx₀ := (b.left_pos r).trans_le hx.1
  obtain ⟨D, tag, weight, places⟩ := select_places s.core boost sur.disjoint g s.m x
  refine ⟨D, tag, (sur.enough b hb x hx).trans_eq weight.symm, ?_⟩
  intro v hv
  rcases places v hv with ⟨htag, hp, hf⟩ | ⟨htag, hp, hf⟩
  ·
    have cut := sur.cutoff b hb x hx v.resPrime (.inl hp)
    rw [htag]
    refine ⟨cut.le, ?_⟩
    apply Bose.VTag.mono (@cert v hf cut x hx₀ (s.core.mem_primes.mp hp))
    intro f hcert y hy hnear
    exact (shape_low_core hy).trans
      (hcert y ((b.left_pos r).trans_le hy.1) (le_min_iff.mp hnear).1)
  ·
    rw [htag]
    refine ⟨v.resPrime.property.one_lt.le, ?_⟩
    obtain ⟨b₀, hb₀, hstage, hxp⟩ := sur.backing b hb _ (boost.mem_primes.mp hp)
    have told : T.Has ((1 : Gal(K/ℚ)) • z j) (shape r b₀) := by
      rw [one_smul]
      exact install_has _ z S j hb₀
    apply Bose.VTag.of_tag (told.frobTag V hf)
    intro y hy hnear
    rw [PL.rescale_apply, Tent.mask_profile]
    have hp₀ : 0 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.pos
    exact shape_low_boost hstage hx₀ hp₀ hxp hy (le_min_iff.mp hnear).2
private lemma step [Sensors.Law] [Gain.Law] [Finite L] [Nonempty L] [NeZero n]
    {A : Type} [Field A] [IsAlgClosed A]
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
    {h : ℝ} (hh : 0 ≤ h) (hz : ∀ j l, WidthLE (z j l) h)
    (ch : S.Charged V (H.global i) (n * budget s))
    (he : ∀ j, Eligible s g V S (z j)) :
    Step s (primeWeight g) (primeWeight (1 : Gal(K/ℚ))) h
      (fun hist => (install (shape (radius P)) z S hist).bar V (H.global i) / n) := by
  intro hist
  obtain ⟨U, hU, charged, init⟩ : ∃ U, 0 ≤ U ∧
      (install (shape (radius P)) z S hist).Charged V (H.global i) U ∧
      (hist = [] → U / n ≤ budget s) := by
    by_cases e : hist = []
    · subst hist
      refine ⟨n * budget s, by unfold budget; positivity, ch, fun _ => ?_⟩
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]
    · obtain ⟨U, hU, charged⟩ := Sensors.Law.exists_charged
        (install (shape (radius P)) z S hist) V (H.global i)
      exact ⟨U, hU, charged, fun he => (e he).elim⟩
  refine ⟨U / n, init, ?_⟩
  intro block boost gain lo hi sur
  let r := radius P
  let T := fresh (shape r) z block
  beta_reduce
  rw [install]
  apply normalize_bound (shape r) z r hU sur.gain_ge (NeZero.pos n) sur.lo_pos sur.hi_pos
    (fun b hb => (sur.bounds b hb).1)
  have mem (k : T.I) : block.get k.1 ∈ block := List.mem_iff_get.mpr ⟨_, rfl⟩
  rw [neg_div]
  exact Gain.Law.activation (T := T) (d := fun k => (block.get k.1).left r)
    (u := fun k => (block.get k.1).right r)
    hPF charged hU hh (by linarith [sur.gain_ge]) sur.hi_pos
    (fun k => hz k.2)
    (fun k => shape_window r (sur.bounds _ (mem k)).2)
    (fun k => gains sur (he k.2) (mem k))
theorem law [Sensors.Law] [Gain.Law] : Law := by
  intro K _ _ cheb q P C
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  refine ⟨bound (radius P), bound_pos _, ?_⟩
  filter_upwards [eventually_schedules C hd] with s hs
  intro h exc ell hell hlog A _ _ H i hPF L _ _ n _ V z S hh hz ch he
  have dens (g : Gal(K/ℚ)) : Density (Module.finrank ℚ K) (primeWeight g) :=
    fun B _ => cheb.band g B
  obtain ⟨hist, covers, cost⟩ := hs (dens h⁻¹) (dens 1) exc (step hPF hh hz ch he)
    (by exact_mod_cast hell) hlog
  refine ⟨install (shape (radius P)) z S hist, fun _ _ => install_has_old _ _ _, ?_, ?_⟩
  · exact covers.install_covers _ _ (shape_small _) (fun _ _ => shape_high_core) _
  · have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
    rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne'] at cost
    exact cost
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Test ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Momentum Filter Topology in
lemma PL.eval_horizontal (f : PL) {g : ℝ → ℝ} (cg : Continuous g)
    (h : ∀ x, f x = g (x 0)) {P : Momentum} {s : ℝ} (hs : P.s = s) :
    f.eval P = g s := by
  have ht : Tendsto (fun Q : Momentum => Q.s.toReal) (𝓝 P) (𝓝 s) := by
    simpa [Function.comp_def, hs] using
      (EReal.tendsto_toReal (a := P.s) (by simp [hs]) (by simp [hs])).comp
        (continuous_s.tendsto P)
  refine tendsto_nhds_unique_of_frequently_eq (f.continuous_eval.tendsto P)
    (((continuous_coe_real_ereal.comp cg).tendsto s).comp ht)
    ((mem_closure_iff_frequently.mp (denseRange_of P)).mono ?_)
  rintro _ ⟨x, rfl⟩
  simp [h, EuclideanSpace.inner_single_left]
namespace Activation.LowSensors
open Momentum Primes Real NumberField IsLocalRing
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
variable {E : Type} {S : Sensors (𝓞 K) E} {v : FinPlace K} {h : Gal(K/ℚ)}
variable {μ ℓ ρ : ℝ}
private lemma dilate_gap (hμ : 0 < μ) {u : Plane} {P : Momentum}
    (hp : ((3 / 4 : ℝ) : EReal) < P.coord u) :
    (↑(μ * (3 / 4)) : EReal) < (dilation hμ P).coord u := by
  rw [coord_dilation, ← scaleE_coe hμ, OrderIso.lt_iff_lt]
  exact hp
private lemma coord_dest {P : Momentum} {t : ℝ} (hs : P.s = t) (a : Low Q E) :
    P.coord a.dest = ↑(a.v * t) := by
  have haxis : axis = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp
  rw [Low.dest, coord_smul, haxis, ← Momentum.s, hs, EReal.coe_mul]
private lemma q_ne (hv : s.m < v.resPrime.val) :
    (Q.q : ResidueField v.whole) ≠ 0 := by
  rw [← map_natCast (residue v.whole), ← map_natCast v.toWhole]
  rw [Ne, v.residue_toWhole_eq_zero, v.natCast_mem]
  have hq : Q.q ≤ s.m := by
    rw [s.m_pow]
    simpa using Nat.pow_le_pow_right Q.prime_q.pos (show 1 ≤ s.u from s.u_pos)
  exact Nat.not_dvd_of_pos_of_lt Q.prime_q.pos (hq.trans_lt hv)
private lemma first (hf : IsFrob v h⁻¹) (V : View Plane E)
    {a : Low Q E} (hr : Reaches S a ρ)
    (hμ : 0 < μ) (hℓ : 0 < ℓ)
    (hd : |log (v.resPrime.val * μ) - log ℓ| ≤ ρ)
    {P : Momentum} {x : ℝ} (hs : P.s = x) (hx : ℓ * x ∈ a.S.carrier) :
    ∃ f, ((S.map v.toWhole).bose V).Tag v.resPrime.val 1
        (Signal.C (v.toWhole ∘ (h • a.x))) f ∧
      (dilation hμ P).coord a.dest ≤ f.eval (dilation hμ P) := by
  let p : ℝ := v.resPrime.val
  have hp : 0 < p := Nat.cast_pos.mpr v.resPrime.property.pos
  have hx' := pos_of_mul_pos_right (a.S.pos_of_mem hx) hℓ.le
  have hd' : |log (p * (μ * x)) - log (ℓ * x)| ≤ ρ := by
    rw [← mul_assoc, log_mul (mul_pos hp hμ).ne' hx'.ne',
      log_mul hℓ.ne' hx'.ne', add_sub_add_right_eq_sub]
    exact hd
  obtain ⟨t, ht, hw⟩ := hr _ hx _ (mul_pos hp (mul_pos hμ hx')) hd'
  refine ⟨_, Sensors.Has.frobTag (t := t) V hf (by simpa using ht), ?_⟩
  have hs' : (dilation hμ P).s = ↑(μ * x) := by
    rw [Momentum.s, coord_dilation, ← Momentum.s, hs, scaleE_coe]
  rw [coord_dest hs' a, PL.eval_horizontal _ (g := fun s => t.W (p * s) / p)
    ((t.continuous_W.comp (continuous_const.mul continuous_id)).div_const p) (by simp [p]) hs', EReal.coe_le_coe_iff, le_div_iff₀' hp, mul_left_comm]
  exact hw
lemma pass [Finite E] {ι : Type} [Fintype ι] {n C : ℕ}
    {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    (ha : Admissible Q s C V lows y) (hr : ∀ i, Reaches S (lows i) ρ)
    (j : Fin n) (hf : IsFrob v h⁻¹) (hv : s.m < v.resPrime.val)
    {P : Momentum} (hs : P.s = μ) (hμ : 0 < μ)
    (hℓ : ℓ ∈ s.core.carrier) (hd : |log (v.resPrime.val * μ) - log ℓ| ≤ ρ)
    (A : SpectralAlgebra (ResidueField v.whole) s.m)
    (φ : (E → ResidueField v.whole) →ₐ[ResidueField v.whole] A)
    (hφ : ∀ (z : E → v.whole) (i : ℕ) (f : PL),
      ((S.map v.toWhole).bose V).Tag v.resPrime.val i (Signal.C z) f →
      ∀ P', ↑(μ * (3 / 4)) < f.eval P' → A.Pass i (φ (residue _ ∘ z)) P') :
    A.Pass s.m (φ (residue _ ∘ v.toWhole ∘ (h • y j))) P := by
  let red := residue v.whole
  let test : TagTest Q s (A.normalize hμ) E :=
    { red := red.comp (v.toWhole.comp (MulSemiringAction.toRingHom _ _ h))
      φ := φ
      q_ne := q_ne hv
      l := ℓ
      mem := hℓ }
  suffices test.Good V lows by
    obtain ⟨P₀, rfl⟩ := (dilation hμ).surjective P
    have h₀ : P₀.s = 1 := by
      apply (scaleE hμ).injective
      rw [Momentum.s, ← coord_dilation, ← Momentum.s, hs, ← EReal.coe_one,
        scaleE_coe, mul_one]
    exact ha.tag test this j P₀ h₀
  constructor
  ·
    intro u x hx P' hgap
    obtain ⟨r, hr'⟩ := (show Function.Surjective red from residue_surjective).hasRightInverse
    rw [show x = red ∘ (r ∘ x) from funext fun e => (hr' _).symm]
    apply hφ (r ∘ x) _ (Pair.pl ⟨u, 0⟩)
    · exact .read (.tap (.holds (hx.map r)))
    · simpa using dilate_gap hμ hgap
  · intro i P' x hs' hx hgap
    obtain ⟨f, ht, hw⟩ := first hf V (hr i) hμ (s.core.pos_of_mem hℓ) hd hs' hx
    exact hφ _ _ f ht _ ((dilate_gap hμ hgap).trans_le hw)
end Activation.LowSensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Decode ===
section
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K L C X I J : Type} [Field K] [Finite L] [Fintype C] [Finite X] [Finite I]
theorem pressure_decode [Law]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v) (hp : ∀ x, v x ≤ 1)
    (a : Graded K (L × C) X I) (b : Graded K L X I)
    (hrow : a.row = b.row) (htap : a.tap = b.tap) (hscore : a.score = b.score)
    (hcoeff : ∀ l c, a.coeff (l, c) = b.coeff l)
    (V : View Plane L) (s : Plane) (g : L → J)
    (ha : V.comap Prod.fst ≤ a.label)
    (hb : b.label ≤ V ⊔ View.copy s g)
    (A : L × C → K) (D : L × C → J → K)
    (hD : a.label.Has s D)
    (hdecode : ∀ l j, ∑ c, A (l, c) * D (l, c) j = if g l = j then 1 else 0) :
    b.pressure p ≤ a.pressure p := by
  let U (x : L × C) (d e : Deg X I) (j : J) :=
    (if d = e then (1 : K) else 0) * (A x * D x j)
  refine le_trans ((Law.press p).kernel_copy a b (RingHom.id K) hp Prod.fst V.center
    ((V.comap_center_le _).trans (View.center_mono ha)) s g ?_ U ?_ ?_ ?_ (η := 0) ?_) (by simp)
  · rw [← View.center_sup_left]
    exact View.center_mono hb
  · have hdeg : a.degreeView = b.degreeView := by simp [degreeView, hrow, htap]
    rw [hdeg]
    dsimp only [U]
    apply View.Pure.mul
    · exact View.pure_eq b.degreeView_separates (fun _ _ _ h => h.2.1) (fun _ _ _ h => h.2.2.1)
    · apply View.Pure.mul
      · exact View.Has.pure (s := 0) (fun _ _ h => congrArg A (h.1.2 rfl))
      · exact View.Has.pure (s := s) (fun _ _ h => congr (hD h.1.1) (h.2.2.2 rfl))
  · intro x e j
    refine (Set.finite_singleton e).subset ?_
    intro d hd
    by_contra! h
    exact hd (by simp [U, Set.mem_singleton_iff.not.mp h])
  · intro l e j
    let F : C ≃ {x : L × C // x.1 = l} :=
      { toFun := fun c => ⟨(l, c), rfl⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext (Prod.ext x.2.symm rfl) }
    rw [← finsum_comp_equiv F, finsum_eq_sum_of_fintype]
    calc
      _ = b.coeff l e * ∑ c, A (l, c) * D (l, c) j := by rw [hdecode]; split <;> simp
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [finsum_eq_single _ e (by intro d hd; simp [U, hd])]
        simp [F, U, hcoeff]
  · intro x d e j h
    have : d = e := by_contra fun hd => h (by simp [U, hd])
    simp [this, hscore]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Change ===
section
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R S L L' X α : Type} [CommRing R] [CommRing S]
namespace Mask
variable (M : Mask) (j : M.Y → X) (z : Signal R L X)
lemma map_tapSig (φ : R →+* S) (i : M.Tap) :
    Signal.map φ (M.tapSig j z i) = M.tapSig j (Signal.map φ z) i := by
  cases i <;> simp [tapSig]
lemma comap_tapSig (f : L' → L) (i : M.Tap) :
    Signal.comap f (M.tapSig j z i) = M.tapSig j (Signal.comap f z) i := by
  cases i <;> simp [tapSig]
end Mask
variable [Finite α]
namespace Bose
variable (T : Bose R L X) (M : α → Mask) (z : α → Signal R L X)
lemma map_masks (φ : R →+* S) :
    (T.masks M z).map φ = (T.map φ).masks M (fun i => Signal.map φ (z i)) := by
  dsimp [map, masks, addTaps, addRows]
  congr 1
  funext i
  cases i <;> simp [Mask.map_tapSig, Signal.map_rename]
lemma comap_masks (f : L' → L) :
    (T.masks M z).comap f = (T.comap f).masks M (fun i => Signal.comap f (z i)) := by
  dsimp [comap, masks, addTaps, addRows]
  congr 1
  funext i
  cases i <;> simp [Mask.comap_tapSig, Signal.comap_rename]
end Bose
namespace View
variable (V : View Plane L) (M : α → Mask) (x : α → L → R)
lemma map_maskBose (φ : R →+* S) :
    (V.maskBose M x).map φ = V.maskBose M (fun i => φ ∘ x i) := by
  have : (Bose.empty R V).map φ = Bose.empty S V := by
    dsimp [Bose.empty, Bose.map]
    congr 1
    exact Subsingleton.elim _ _
  simp [maskBose, Bose.map_masks, this]
lemma comap_maskBose (f : L' → L) :
    (V.maskBose M x).comap f = (V.comap f).maskBose M (fun i => x i ∘ f) := by
  have : (Bose.empty R V).comap f = Bose.empty R (V.comap f) := by
    dsimp [Bose.empty, Bose.comap]
    congr 1
    exact Subsingleton.elim _ _
  simp [maskBose, Bose.comap_masks, this]
end View
namespace Pricing
variable {K : Type} [Field K] [Finite L]
lemma maskPrice_eq (P : Pricing R K) (t : ℝ)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) :
    P.maskPrice t V M x =
      ((V.maskBose M x).press P t - (∑ᶠ i, (M i).dummy t : ℝ)).toReal := by
  simp [maskPrice, Bose.normPress, View.maskBose]
lemma maskPrice_comap [Bose.Law] [Finite L']
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) (e : L' ≃ L) :
    P.maskPrice t (V.comap e) M (fun i => x i ∘ e) = P.maskPrice t V M x := by
  have h := (Bose.Law.at_scale P ht).press_comap (V.maskBose M x) e 1
  rw [map_one] at h
  rw [maskPrice_eq, maskPrice_eq, ← View.comap_maskBose, h]
lemma maskPrice_map (P : Pricing S K) (t : ℝ)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) (φ : R →+* S) :
    P.maskPrice t V M (fun i => φ ∘ x i) = (P.comp φ).maskPrice t V M x := by
  rw [maskPrice_eq, maskPrice_eq, ← View.map_maskBose, Bose.press_map]
end Pricing
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Yoneda ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt
variable {R K L X Y : Type} [CommRing R] [Field K] [Finite L] [Finite X] [Finite Y]
  {P : Pricing R K} {t : ℝ} (law : LawAt P t)
  {T : Bose R L X} {U : Bose R L Y}
include law
lemma press_yoneda {w : BoseWeight K L X} {v : BoseWeight K L Y}
    (e : X ≃ Y) (hw : BoseWeight.rename e w = v)
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : Y → Z), Function.Injective f →
      (T.Embeds V (f ∘ e) ↔ U.Embeds V f)) :
    T.press P t w = U.press P t v := by
  subst v
  apply le_antisymm
  · exact law.press_mono ((h U id Function.injective_id).mpr (.refl _)) w
  · have ht : U.Embeds T e.symm := (h T e.symm e.symm.injective).mp (by
      simpa using Embeds.refl T)
    simpa [BoseWeight.rename_rename] using law.press_mono ht (BoseWeight.rename e w)
lemma press_yoneda_id {w : BoseWeight K L X} {T' : Bose R L X}
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : X → Z), Function.Injective f →
      (T.Embeds V f ↔ T'.Embeds V f)) :
    T.press P t w = T'.press P t w :=
  law.press_yoneda (.refl X) (BoseWeight.rename_id w) h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Reindex ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
private def sigmaOption {α : Type} (γ : Option α → Type) :
    (Σ i, γ i) ≃ γ none ⊕ (Σ i, γ (some i)) where
  toFun
    | ⟨none, x⟩ => Sum.inl x
    | ⟨some i, x⟩ => Sum.inr ⟨i, x⟩
  invFun := Sum.elim (Sigma.mk none) (fun p => ⟨some p.1, p.2⟩)
  left_inv := by rintro ⟨(_|_), _⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl
def swapRight (X Y Z : Type) : (X ⊕ Y) ⊕ Z ≃ (X ⊕ Z) ⊕ Y :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (.refl X) (.sumComm Y Z)).trans
    (.symm (.sumAssoc _ _ _)))
private lemma sub_sum (a : EReal) (b c : ℝ) : a - (↑(b + c) : EReal) = a - c - b := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, neg_add_rev, EReal.coe_add, ← add_assoc]
  rfl
section
variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
include ht
lemma press_masks_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) = T.press P t w := by
  let e := Equiv.sumEmpty X (Σ i, (M i).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename]
    exact BoseWeight.rename_id w
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective)]
    exact ⟨And.left, fun h => ⟨h, isEmptyElim⟩⟩
lemma normPress_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    T.normPress P t M x w = T.press P t w := by
  rw [normPress, finsum_of_isEmpty, EReal.coe_zero, sub_zero, press_masks_empty _ _ ht]
lemma normPress_equiv (e : α ≃ β)
    {M : α → Mask} {x : α → Signal R L X} {N : β → Mask} {y : β → Signal R L X}
    (hM : ∀ i, M i = N (e i)) (hx : ∀ i, x i = y (e i)) :
    T.normPress P t M x w = T.normPress P t N y w := by
  obtain rfl : M = (fun i => N (e i)) := funext hM
  obtain rfl : x = y ∘ e := funext hx
  unfold normPress
  congr 1
  · let d := Equiv.sumCongr (.refl X) (Equiv.sigmaCongrLeft (β := fun i => (N i).Y) e)
    apply (Law.at_scale P ht).press_yoneda d
    · rw [BoseWeight.rename_rename]; rfl
    · intro Z _ V f hf
      rw [masks_embeds_iff (hf.comp d.injective), masks_embeds_iff hf]
      rw [e.surjective.forall]
      rfl
  · exact congrArg _ (finsum_comp_equiv e (f := fun i => (N i).dummy t))
lemma normPress_option (M : Option α → Mask) (x : Option α → Signal R L X) :
    T.normPress P t M x w =
      (T.mask (M none) (x none)).normPress P t
        (fun i => M (some i)) (fun i => Signal.rename Sum.inl (x (some i)))
        (BoseWeight.rename Sum.inl w) -
      (↑((M none).dummy t) : EReal) := by
  let := Fintype.ofFinite α
  rw [normPress_eq, Fintype.sum_option, sub_sum, normPress_eq]
  congr 2
  let e := (Equiv.sumCongr (.refl X) (sigmaOption (fun i => (M i).Y))).trans
    (.symm (.sumAssoc _ _ _))
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename, BoseWeight.rename_rename]; rfl
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective), masks_embeds_iff hf,
      mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Option.forall, Signal.rename_rename, and_assoc]
    rfl
lemma normPress_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    T.normPress P t M x w =
      (T.mask (M i) (x i)).normPress P t
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (BoseWeight.rename Sum.inl w) -
      (↑((M i).dummy t) : EReal) := by
  classical
  let e := Equiv.optionSubtypeNe i
  rw [← T.normPress_equiv P ht w e (M := M ∘ e) (x := x ∘ e) (fun _ => rfl) (fun _ => rfl)]
  exact T.normPress_option P ht w (M ∘ e) (x ∘ e)
lemma press_masks_masks_comm
    (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X) :
    ((T.masks M x).masks N (fun j => Signal.rename Sum.inl (y j))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.masks N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) (Σ j, (N j).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [masks_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, masks_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm
lemma press_masks_mask_comm
    (M : α → Mask) (x : α → Signal R L X) (N : Mask) (y : Signal R L X) :
    ((T.masks M x).mask N (Signal.rename Sum.inl y)).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.mask N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) N.Y
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [mask_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm
lemma press_masks_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) =
      ((T.masks (fun j : {j // j ≠ i} => M j) (fun j => x j)).mask (M i)
        (Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  classical
  let := Fintype.ofFinite α
  rw [press_masks_mask_comm _ _ ht]
  have h := T.normPress_split P ht w M x i
  rw [normPress_eq, normPress_eq, ← sub_sum,
    ← Fintype.sum_eq_add_sum_subtype_ne (fun j => (M j).dummy t) i] at h
  simpa only [EReal.sub_add_cancel] using
    congrArg (· + (↑(∑ j, (M j).dummy t) : EReal)) h
lemma normPress_sum
    (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X) :
    T.normPress P t (Sum.elim M N) (Sum.elim x y) w =
      (T.masks M x).normPress P t N (fun j => Signal.rename Sum.inl (y j))
        (BoseWeight.rename Sum.inl w) -
      (↑(∑ᶠ i, (M i).dummy t) : EReal) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [normPress_eq, Fintype.sum_sum_type, sub_sum, normPress_eq, finsum_eq_sum_of_fintype]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 2
  let e : X ⊕ (Σ k, (Sum.elim M N k).Y) ≃ (X ⊕ (Σ i, (M i).Y)) ⊕ (Σ j, (N j).Y) :=
    (Equiv.sumCongr (.refl X) (Equiv.sumSigmaDistrib (fun k => (Sum.elim M N k).Y))).trans
      (.symm (.sumAssoc _ _ _))
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename, BoseWeight.rename_rename]; rfl
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective), masks_embeds_iff hf,
      masks_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Sum.forall, Signal.rename_rename, and_assoc]
    rfl
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Compare ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Mask.Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)
include ht
lemma press_le_normPress : T.press P t w ≤ T.normPress P t M x w := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ => exact le_of_eq (T.normPress_empty P ht w M x).symm
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [T.normPress_split P ht w M x i, EReal.le_sub_iff_add_le (by simp) (by simp)]
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact (Mask.Law.lower T P ht w _ _).trans (ih _ hlt _ _ _ _ rfl)
lemma normPress_add_le :
    T.normPress P t M x w + (↑(∑ᶠ j, (N j).dummy t) : EReal) ≤
      (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) := by
  rw [normPress, normPress, ← press_masks_masks_comm _ _ ht,
    sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
  refine EReal.sub_le_sub ?_ le_rfl
  exact EReal.add_le_of_le_sub ((T.masks M x).press_le_normPress P ht _ N _)
lemma normPress_compare {C : EReal}
    (h : (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) ≤
      (T.masks N y).press P t (BoseWeight.rename Sum.inl w) + C) :
    T.normPress P t M x w ≤ T.normPress P t N y w + C := by
  conv_rhs => lhs; rw [normPress]
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
    EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact (T.normPress_add_le P ht w M x N y).trans h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Basic ===
section
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
variable {R K L α : Type} [CommRing R] [Field K] [Finite L] [Nonempty L]
lemma maskPrice_empty [Bose.Law] [Finite α] [IsEmpty α]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) :
    P.maskPrice t V M x = P.price.center V := by
  rw [maskPrice, Bose.normPress_empty _ _ ht, (Bose.Law.at_scale P ht).press_empty,
    EReal.toReal_coe]
variable [Mask.Law] (P : Pricing R K) {t : ℝ} (ht : 0 < t)
  (V : View Plane L) {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)
include ht
private lemma lower [Finite α] (M : α → Mask) (x : α → L → R) :
    ↑(P.price.center V) ≤ (Bose.empty R V).normPress P t M (fun i => Signal.C (x i)) := by
  rw [← (Bose.Law.at_scale P ht).press_empty]
  exact Bose.press_le_normPress _ _ ht _ _ _
include hM
private lemma finite_aux [Finite α] :
    ((Bose.empty R V).masks M (fun i => Signal.C (x i))).press P t
      (BoseWeight.rename Sum.inl 1) ≠ ⊤ := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [Bose.press_masks_empty _ _ ht, (Bose.Law.at_scale P ht).press_empty]
      simp
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [Bose.press_masks_split _ _ ht _ _ _ i, Signal.rename_C]
      apply ne_top_of_le_ne_top _ (Mask.Law.upper _ P ht _ _ (.tap (Bose.Taps.center _))
        (by simpa using hM i))
      refine EReal.add_ne_top (EReal.add_ne_top ?_ (by simp)) (by simp)
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact ih _ hlt (M := fun j : {j // j ≠ i} => M j) (fun j => hM j) (fun j => x j) rfl
lemma coe_maskPrice [Finite α] :
    (↑(P.maskPrice t V M x) : EReal) =
      (Bose.empty R V).normPress P t M (fun i => Signal.C (x i)) := by
  refine EReal.coe_toReal ?_ ((EReal.bot_lt_coe _).trans_le (lower P ht V M x)).ne'
  rw [Bose.normPress, sub_eq_add_neg]
  exact EReal.add_ne_top (finite_aux P ht V hM x) (by simp)
lemma center_le_maskPrice [Finite α] :
    P.price.center V ≤ P.maskPrice t V M x := by
  rw [← EReal.coe_le_coe_iff, coe_maskPrice P ht V hM]
  exact lower P ht V M x
lemma press_maskBose [Fintype α] :
    (V.maskBose M x).press P t = (↑(P.maskPrice t V M x + ∑ i, (M i).dummy t) : EReal) := by
  rw [EReal.coe_add, coe_maskPrice P ht V hM, Bose.normPress_eq, EReal.sub_add_cancel, map_one]
variable {V}
lemma maskPrice_mono [Finite α] {W : View Plane L} (h : V.center ≤ W.center) :
    P.maskPrice t V M x ≤ P.maskPrice t W M x := by
  let := Fintype.ofFinite α
  have he : (V.maskBose M x).Embeds (W.maskBose M x) id :=
    Bose.embeds_setLabel (T := V.maskBose M x) (V := W) h
  have hh := (Bose.Law.at_scale P ht).press_mono he 1
  rwa [map_one, press_maskBose P ht V hM, press_maskBose P ht W hM,
    EReal.coe_le_coe_iff, add_le_add_iff_right] at hh
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Envelope ===
section
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R K L X α β γ : Type} [CommRing R] [Field K] [Fintype γ]
private lemma charge {μ : Measure Plane} {b : γ → Plane → ℝ} {d : Plane → ℝ}
    (can : γ → Prop) (hb : ∀ j, Integrable (b j) μ) (hpos : ∀ j p, 0 ≤ b j p)
    (hd : Integrable d μ) (h : d = 0 ∨ ∃ j, can j ∧ d ≤ b j) :
    ∃ b' : γ → Plane → ℝ, (∀ j, Integrable (b' j) μ) ∧ (∀ j p, 0 ≤ b' j p) ∧
      (∀ j, b' j = b j ∨ can j ∧ b' j = b j - d) ∧
      (∫ p, d p ∂μ) + ∑ j, ∫ p, b' j p ∂μ = ∑ j, ∫ p, b j p ∂μ := by
  classical
  rcases h with rfl | ⟨j, hj, hj'⟩
  · exact ⟨b, hb, hpos, fun _ => .inl rfl, by simp⟩
  refine ⟨fun k => if k = j then b k - d else b k, ?_, ?_, ?_, ?_⟩ <;> beta_reduce
  · intro k
    split
    · exact (hb k).sub hd
    · exact hb k
  · intro k
    split
    · subst k
      exact fun p => sub_nonneg.mpr (hj' p)
    · exact hpos k
  · intro k
    split
    · subst k
      exact .inr ⟨hj, rfl⟩
    · exact .inl rfl
  · conv_lhs => rhs; rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    rw [if_pos rfl, integral_sub' (hb j) hd, ← add_assoc, add_sub_cancel]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [if_neg k.prop])
private def Covered (T : Bose R L X) (M : Mask) (x : Signal R L X)
    (b : γ → Plane → ℝ) (z : γ → Signal R L X) : Prop :=
  ∃ g, T.Read x g ∧ M.profile 0 < g 0 ∧
    (M.profile ≤ g ∨ ∃ j, x = z j ∧ ∀ p, M.profile p ≤ g p + b j p)
private lemma peel [Finite α] {t : ℝ} {b : γ → Plane → ℝ} {z : γ → Signal R L X}
    {T : Bose R L X} {M : α → Mask} {x : α → Signal R L X}
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ k, T.Covered (M k) (x k) b z) (i : α) :
    ∃ (G : PL) (b' : γ → Plane → ℝ), T.Read (x i) G ∧ (M i).profile 0 < G 0 ∧
      ((∫ p, ((M i).profile p - G p)⁺ ∂bose t) + ∑ j, ∫ p, b' j p ∂bose t =
        ∑ j, ∫ p, b j p ∂bose t) ∧
      (∀ j, Integrable (b' j) (bose t)) ∧ (∀ j p, 0 ≤ b' j p) ∧
      ∀ k, (T.mask (M i) (x i)).Covered (M k) (Signal.rename Sum.inl (x k)) b'
        (fun j => Signal.rename Sum.inl (z j)) := by
  unfold Covered at *
  choose g hg hlt hcover using hr
  have : Nonempty {k // x k = x i} := ⟨⟨i, rfl⟩⟩
  let G := finSup (fun k : {k // x k = x i} => g k)
  have hG : T.Read (x i) G := .finSup fun k => by
    have hh := hg k
    rw [k.prop] at hh
    exact hh
  have hle (k) (hk : x k = x i) : g k ≤ G :=
    le_finSup (fun k : {k // x k = x i} => g k) ⟨k, hk⟩
  have hzero := (hlt i).trans_le (hle i rfl 0)
  let d := fun p => ((M i).profile p - G p)⁺
  have hc : d = 0 ∨ ∃ j, x i = z j ∧ d ≤ b j := by
    rcases hcover i with h | ⟨j, hx, h⟩
    · left
      exact funext fun p => posPart_eq_zero.mpr (sub_nonpos.mpr ((h p).trans (hle i rfl p)))
    · right
      refine ⟨j, hx, fun p => max_le (sub_le_iff_le_add'.mpr ?_) (hpos j p)⟩
      exact (h p).trans (add_le_add_left (hle i rfl p) _)
  obtain ⟨b', hb', hpos', hupd, hsum⟩ := charge (fun j => x i = z j) hb hpos
    (PL.integrable_excess hzero t) hc
  refine ⟨G, b', hG, hzero, hsum, hb', hpos', fun k => ?_⟩
  have e := T.embeds_mask (M i) (x i)
  rcases hcover k with h | ⟨j, hx, h⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inl h⟩
  rcases hupd j with hb | ⟨hj, hb⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inr ⟨j, congrArg _ hx, hb.symm ▸ h⟩⟩
  have hk : x k = x i := hx.trans hj.symm
  refine ⟨G ⊔ (M i).profile, ?_, ?_, .inr ⟨j, congrArg _ hx, ?_⟩⟩
  · rw [hk]
    exact .sup (e.read hG) (T.read_mask _ _)
  · exact (hlt k).trans_le ((hle k hk 0).trans (le_max_left _ _))
  · intro p
    have hd : G p + d p = max (G p) ((M i).profile p) := by
      change _ + max _ 0 = _
      rw [add_max, add_zero, add_sub_cancel, max_comm]
    rw [PL.sup_apply, hb, Pi.sub_apply, ← hd, add_assoc, add_sub_cancel]
    exact (h p).trans (add_le_add_left (hle k hk p) _)
section
variable [Finite L] [Finite X] [Finite β] [Mask.Law]
  (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)
include ht
lemma normPress_le_base_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤ T.press P t w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α b with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [normPress_empty _ _ ht]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (Finset.sum_nonneg
        fun j _ => integral_nonneg (hpos j)))
    | inr hα =>
      obtain ⟨i⟩ := hα
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      obtain ⟨G, b', hG, hzero, hsum, hb', hpos', hcov⟩ :=
        peel (T := T) (M := M) (x := x) (z := z) hb hpos hr i
      rw [T.normPress_split P ht w M x i]
      apply EReal.sub_le_of_le_add
      refine (ih _ hlt (T.mask (M i) (x i)) (BoseWeight.rename Sum.inl w)
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (fun j => Signal.rename Sum.inl (z j)) hb' hpos' (fun j => hcov j) rfl).trans ?_
      rw [← hsum, EReal.coe_add, add_right_comm _ (_ + _), ← add_assoc]
      exact add_le_add_left (Mask.Law.upper T P ht w _ hG hzero) _
lemma normPress_le_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, (T.masks N y).Read (Signal.rename Sum.inl (x i)) g ∧
      (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤
      T.normPress P t N y w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  apply T.normPress_compare P ht
  apply normPress_le_base_budget _ _ ht _ _ _ (fun j => Signal.rename Sum.inl (z j)) hb hpos
  intro i
  obtain ⟨g, hg, h0, h⟩ := hr i
  refine ⟨g, hg, h0, h.imp_right ?_⟩
  rintro ⟨j, hj, hj'⟩
  exact ⟨j, congrArg _ hj, hj'⟩
lemma normPress_le_base_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, T.Read (x i) (g i)) (hg : ∀ i, (M i).profile 0 < g i 0) :
    T.normPress P t M x w ≤ T.press P t w +
      (↑(∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t) : EReal) := by
  refine T.normPress_le_base_budget P ht w M x x (fun i => PL.integrable_excess (hg i) t)
    (fun _ _ => posPart_nonneg _) ?_
  exact fun i => ⟨g i, hr i, hg i, .inr ⟨i, rfl, fun _ => sub_le_iff_le_add'.mp (le_max_left ..)⟩⟩
lemma normPress_le_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, (T.masks N y).Read (Signal.rename Sum.inl (x i)) (g i))
    (hg : ∀ i, (M i).profile 0 < g i 0) :
    T.normPress P t M x w ≤ T.normPress P t N y w +
      (↑(∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t) : EReal) :=
  T.normPress_compare P ht w M x N y (normPress_le_base_sum _ _ ht _ _ _ hr hg)
lemma normPress_le_base_of_read [Finite α]
    (hr : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧ (M i).profile ≤ g) :
    T.normPress P t M x w ≤ T.press P t w := by
  have h := T.normPress_le_base_budget P ht w M x (b := Empty.elim)
    Empty.elim isEmptyElim isEmptyElim
  rw [Fintype.sum_empty, EReal.coe_zero, add_zero] at h
  apply h
  intro i
  obtain ⟨g, hg, h0, hi⟩ := hr i
  exact ⟨g, hg, h0, .inl hi⟩
lemma normPress_le_of_read [Finite α]
    (hr : ∀ i, ∃ g, (T.masks N y).Read (Signal.rename Sum.inl (x i)) g ∧
      (M i).profile 0 < g 0 ∧ (M i).profile ≤ g) :
    T.normPress P t M x w ≤ T.normPress P t N y w := by
  rw [← add_zero (T.normPress P t N y w)]
  apply T.normPress_compare P ht
  rw [add_zero]
  exact normPress_le_base_of_read _ _ ht _ _ _ hr
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.API ===
section
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
variable [Mask.Law] {R K L α β : Type} [CommRing R] [Field K]
  [Finite L] [Nonempty L] [Finite β]
  (P : Pricing R K) {t : ℝ} (ht : 0 < t)
  (V : View Plane L) {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)
  {N : β → Mask} (hN : ∀ i, (N i).profile 0 < 0) (y : β → L → R)
include ht hM
lemma maskPrice_le_center_add [Fintype α] :
    P.maskPrice t V M x ≤
      P.price.center V + ∑ i, ∫ p, ((M i).profile p)⁺ ∂bose t := by
  rw [← EReal.coe_le_coe_iff, P.coe_maskPrice ht V hM, EReal.coe_add,
    ← (Bose.Law.at_scale P ht).press_empty]
  simpa using (Bose.empty R V).normPress_le_base_sum P ht 1 M (fun i => Signal.C (x i))
    (fun _ => Bose.Read.tap (Bose.Taps.center _)) (by simpa using hM)
include hN
lemma maskPrice_le_of_read [Finite α]
    (hr : ∀ i, (V.maskBose N y).Read (Signal.C (x i)) (M i).profile) :
    P.maskPrice t V M x ≤ P.maskPrice t V N y := by
  rw [← EReal.coe_le_coe_iff, P.coe_maskPrice ht V hM, P.coe_maskPrice ht V hN]
  apply Bose.normPress_le_of_read _ _ ht
  intro i
  rw [Signal.rename_C]
  refine ⟨_, (hr i).sup (Bose.Read.tap (Bose.Taps.center _)), ?_, le_sup_left⟩
  simpa using hM i
lemma maskPrice_le_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, (V.maskBose N y).Read (Signal.C (x i)) (g i))
    (hg : ∀ i, (M i).profile 0 < g i 0) :
    P.maskPrice t V M x ≤ P.maskPrice t V N y +
      ∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, P.coe_maskPrice ht V hM,
    P.coe_maskPrice ht V hN]
  exact Bose.normPress_le_sum _ _ ht _ _ _ _ _
    (fun i => by rw [Signal.rename_C]; exact hr i) hg
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S X Y Z K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
namespace FlexPrice
theorem val_le_of_ires (p : FlexPrice S v) [Finite X] [Finite Y]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    (h : L.IRes R T M U) :
    p.val M U ≤ p.val L T := by
  let := Fintype.ofFinite X
  obtain ⟨k, hk, he⟩ := Layout.ires_iff.mp h
  exact p.mono_kernel (hk.hom R.subtype) (fun i => hR _ (k i).property) he
theorem integral_bot (p : FlexPrice S v) : ∀ a ∈ (⊥ : Subring K), v a ≤ 1 := by
  intro a ha
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp ha
  exact p.ultra.apply_intCast_le_one
end FlexPrice
namespace Price
open View
variable (p : Price W v)
section
variable [Finite X] [Finite Y] {V : View S X} {V' : View S Y}
theorem cost_le_of_ires {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {T : X → K} {U : Y → K} (h : V.IRes R T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.val_le_of_ires hR h
theorem cost_le_of_res (p : Price W (trivAV K)) {T : X → K} {U : Y → K}
    (h : V.Res T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires (fun _ _ => trivAV_le_one _) h
theorem cost_mono {V' : View S X} (h : V ≤ V') (T : X → K) :
    p.cost V T ≤ p.cost V' T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_mono _ T h)
theorem cost_push (T : X → K) (f : X → Y) (h : V'.comap f ≤ V) :
    p.cost V' (push f T) ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_push _ T f h)
theorem cost_comap (V : View S Y) (f : X → Y) (T : X → K) :
    p.cost (V.comap f) T = p.cost V (push f T) :=
  le_antisymm
    (p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_of_push _ T f le_rfl))
    (p.cost_push T f le_rfl)
theorem cost_le_equiv (e : X ≃ Y) (h : V'.comap e ≤ V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_equiv _ e h hT)
theorem cost_equiv (e : X ≃ Y) (h : V'.comap e = V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V T = p.cost V' U := by
  rw [← h, cost_comap, push_equiv]
  exact congrArg (p.cost V') (by simp [← funext hT, Function.comp_def])
theorem cost_comap_equiv (V : View S Y) (e : X ≃ Y) (T : Y → K) :
    p.cost (V.comap e) (T ∘ e) = p.cost V T :=
  p.cost_equiv e rfl (fun _ => rfl)
theorem cost_center_comap [Zero S] (V : View S X) (f : Y → X) (T : X → K) :
    p.cost (V.comap f).center (T ∘ f) ≤ p.cost V.center T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_center_comap _ V f T)
end
section
variable [Finite X] [Finite Y]
theorem cost_view (L : Layout S X) (T : X → K) :
    p.cost L.view T = p.val L T :=
  le_antisymm
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_expand _ L T))
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_of_expansion _ L T))
theorem cost_realize (L : Layout S Y) (f : X → Y) {V : View S X}
    (h : L.view.comap f = V) (T : X → K) :
    p.cost V T = p.val L (push f T) := by
  rw [← h, cost_comap, cost_view]
theorem cost_map {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = p.val (V.layout.map q) (V.expand T) :=
  p.cost_realize _ V.encode (by rw [Layout.view_map, comap_map, comap_encode]) T
theorem cost_map_eq_bot {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = ⊥ ↔ V.expand T = 0 := by
  rw [cost_map, p.val_eq_bot]
end
theorem cost_mul [Finite X] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {m : X → R} (hm : V.Pure m) :
    p.cost V (fun x => T x * m x) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_mul T hm)
theorem cost_append [Finite X] [Finite Y] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    p.cost (V.prod L.view) (fun a => T a.1 * k a) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_append T hk)
theorem cost_kernel_image [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : V'.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    p.cost (V'.prod L.view) U ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_kernel_image hf hk h)
theorem cost_kernel [Finite X] [Fintype Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (V'.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    p.cost (V.prod L.view) U ≤ p.cost (V.prod V') T :=
  p.cost_le_of_ires hR (ires_kernel hk h)
section
variable [Finite X] {V : View S X}
theorem cost_eq_bot {T : X → K} : p.cost V T = ⊥ ↔ V.expand T = 0 :=
  p.val_eq_bot
theorem cost_eq_bot_of_separates (h : V.Separates) {T : X → K} :
    p.cost V T = ⊥ ↔ T = 0 :=
  p.cost_eq_bot.trans (h.expand_eq_zero T)
@[simp]
theorem cost_zero (V : View S X) : p.cost V 0 = ⊥ :=
  p.cost_eq_bot.mpr V.expand_zero
theorem cost_smul (V : View S X) (c : K) (T : X → K) :
    p.cost V (c • T) = logBot (v c) + p.cost V T := by
  rw [cost, expand_smul, p.val_smul]
  rfl
theorem entry_le_cost (h : V.Separates) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ p.cost V T := by
  rw [← h.expand_encode T x]
  exact p.entry_le_val ..
theorem cost_atom (s : S) (T : X → K) (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    p.cost (atom s X) T = logBot (v (T x)) := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_atom s T x hx
theorem cost_atom_one (s : S) (X : Type) [Finite X] [Nonempty X] :
    p.cost (atom s X) 1 = 0 := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_one _
theorem cost_nonneg (p : Price W (trivAV K)) (V : View S X) {T : X → K}
    (h : V.expand T ≠ 0) :
    0 ≤ p.cost V T :=
  p.val_nonneg V.layout h
end
theorem cost_tmul [Finite X] [Finite Y] (V : View S X) (V' : View S Y)
    (T : X → K) (U : Y → K) :
    p.cost (V.prod V') (tmul T U) = p.cost V T + p.cost V' U := by
  have h : (V.layout.prod V'.layout).view.comap (Prod.map V.encode V'.encode) =
      V.prod V' := by apply View.ext; intro _ _ _; simp
  rw [cost_realize _ _ _ h, push_tmul, p.val_tmul]
  rfl
theorem cost_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) (T : ∀ i, A i → K) :
    p.cost (View.pi V) (tpi T) = ∑ i, p.cost (V i) (T i) := by
  have h : (Layout.pi fun i => (V i).layout).view.comap
      (fun x i => (V i).encode (x i)) = View.pi V := by apply View.ext; intro _ _ _; simp
  rw [cost_realize _ _ _ h, push_tpi, p.val_tpi]
  rfl
theorem cost_tpow [Finite X] (V : View S X) (T : X → K) (n : ℕ) :
    p.cost (V.pow n) (tpow T n) = n • p.cost V T := by
  simp [View.pow, tpow, cost_tpi]
theorem cost_prod_one [Finite X] [Finite Y] (V : View S X) (V' : View S Y) :
    p.cost (V.prod V') 1 = p.cost V 1 + p.cost V' 1 := by
  simpa only [show tmul (1 : X → K) (1 : Y → K) = 1 from
    funext fun _ => one_mul _] using p.cost_tmul V V' 1 1
theorem cost_pi_one {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) :
    p.cost (View.pi V) 1 = ∑ i, p.cost (V i) 1 := by
  rw [← p.cost_tpi]
  congr
  ext; simp
end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Rate ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]
    {v : AbsoluteValue K ℝ} {n : ℕ} {d : Deg X I}
section
variable (a : Graded K L X I) (p : PlanePrice v)
theorem cost_eq_bot :
    a.cost p n d = ⊥ ↔ a.sector n d = 0 :=
  p.cost_eq_bot_of_separates (a.sectorView_separates ..)
theorem cost_eq (hn : 0 < n) (h : a.sector n d ≠ 0) :
    a.cost p n d = ↑(n * a.rate p n d - a.score d) := by
  unfold rate
  rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel_right]
  cases hc : a.cost p n d with
  | bot => exact (h ((a.cost_eq_bot p).mp hc)).elim
  | coe => rfl
theorem cost_lower_iff (hn : 0 < n) (x : ℝ) :
    ↑(n * x - a.score d) ≤ a.cost p n d ↔ a.sector n d ≠ 0 ∧ x ≤ a.rate p n d := by
  by_cases h : a.sector n d = 0
  · simp [(a.cost_eq_bot p).mpr h, h]
  · rw [a.cost_eq p hn h, WithBot.coe_le_coe, sub_le_sub_iff_right,
      mul_le_mul_iff_right₀ (by positivity), and_iff_right h]
theorem le_pressure (hn : 0 < n) {x : ℝ}
    (h : ↑(n * x - a.score d) ≤ a.cost p n d) : (x : EReal) ≤ a.pressure p := by
  obtain ⟨hs, hr⟩ := (a.cost_lower_iff p hn x).mp h
  exact (EReal.coe_le_coe hr).trans (a.rate_le_pressure p hn hs)
end
variable {K' L' : Type} [Field K'] [Finite L']
    {a : Graded K L X I} {b : Graded K' L' X I}
    {p : PlanePrice v} {v' : AbsoluteValue K' ℝ} {q : PlanePrice v'} {β : ℝ}
theorem pressure_add_le (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d + ↑(n * β) ≤ b.cost q n d) :
    a.pressure p + β ≤ b.pressure q := by
  apply EReal.add_le_of_forall_lt
  intro x hx y hy
  obtain ⟨n, hn, d, hne, hr⟩ := (a.lt_pressure_iff).mp hx
  refine (add_le_add hr.le hy.le).trans ?_
  rw [← EReal.coe_add]
  apply b.le_pressure q hn (d := d)
  refine le_trans ?_ (h n hn d)
  rw [a.cost_eq p hn hne, hs, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_of_eq (by ring)
theorem pressure_le_add (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d ≤ b.cost q n d + ↑(n * β)) :
    a.pressure p ≤ b.pressure q + β := by
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), sub_eq_add_neg, ← EReal.coe_neg]
  refine pressure_add_le hs fun n hn d => le_trans (add_le_add_left (h n hn d) _) ?_
  rw [add_assoc, ← WithBot.coe_add, ← mul_add, add_neg_cancel, mul_zero,
    WithBot.coe_zero, add_zero]
theorem pressure_le_of_cost_le (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d ≤ b.cost q n d) :
    a.pressure p ≤ b.pressure q := by
  rw [← add_zero (a.pressure p), ← EReal.coe_zero]
  exact pressure_add_le hs (by simpa using h)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Dominance ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Graded
variable {R K K' L X : Type} [CommRing R] [Field K] [Field K'] [Finite L] [Finite X]
  (T : Bose R L X)
lemma sector_cost (P : Pricing R K) (t : ℝ) (w : BoseWeight R L X)
    (n : ℕ) (d : Deg X T.I) :
    let a := T.graded t w
    let b := (T.map P.map).graded t (BoseWeight.map P.map w)
    b.cost P.price n d =
      P.price.val (a.sectorView n d).layout (P.map ∘ (a.sectorView n d).expand (a.sector n d)) := by
  intro a b
  have h : b.sector n d = P.map ∘ a.sector n d :=
    funext (sector_map a b P.map (graded_map_coeff T t P.map w))
  rw [cost, h, Price.cost, View.expand_hom]
  rfl
variable (P : Pricing R K) (Q : Pricing R K') (t : ℝ)
  (h : ∀ {Y : Type} [Finite Y] (A : Layout Plane Y) (x : Y → R),
    P.price.val A (P.map ∘ x) ≤ Q.price.val A (Q.map ∘ x))
include h
lemma press_le_withWeight (w : BoseWeight R L X) :
    T.press P t (BoseWeight.map P.map w) ≤ T.press Q t (BoseWeight.map Q.map w) := by
  unfold press
  refine pressure_le_of_cost_le rfl fun n _ d => ?_
  exact (sector_cost T P t w n d).trans_le ((h _ _).trans_eq (sector_cost T Q t w n d).symm)
lemma press_le : T.press P t ≤ T.press Q t := by
  simpa only [map_one] using press_le_withWeight T P Q t h 1
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open View
variable {S K X I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Fintype I] (p : Price W v) {V : View S X} {s : Finset S}
theorem cost_sum_le_soft (hs : s.Nonempty) (hV : V.supp ⊆ s) (T : I → X → K) :
    p.cost V (∑ i, T i) ≤ soft (W s) (fun i => p.cost V (T i)) := by
  rw [cost, expand_sum]
  exact p.val_sum_le_soft hs (by rwa [supp_layout]) _
theorem cost_sum_le (hs : s.Nonempty) (hV : V.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, p.cost V (T i) ≤ b) :
    p.cost V (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) := by
  rw [cost, expand_sum]
  exact p.val_sum_le hs (by rwa [supp_layout]) h
theorem cost_exists_term [Nonempty I] (hs : s.Nonempty) (hV : V.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, p.cost V (∑ j, T j) ≤ p.cost V (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  simp only [cost, expand_sum]
  exact p.exists_term hs (by rwa [supp_layout]) _
theorem cost_copies (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    p.cost (copies s (id : X → X)) 1 = ↑(W s * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  let V := copies s (id : X → X)
  have e : V.expand 1 = ∑ x, fun y => if y = V.encode x then 1 else (0 : K) := by
    funext y
    simp [expand, push_apply, eq_comm]
  change p.cost V 1 = _
  rw [cost, e, p.val_label_soft hs, soft_const, zero_add, Nat.card_eq_fintype_card]
  · rw [supp_layout]
    exact supp_copies ..
  · intro a ha i j h
    exact (V.rel_layout_encode a i j).mp h ha
theorem cost_delta [DecidableEq X] (V : View S X) (x : X) :
    p.cost V (fun y => if y = x then 1 else 0) = 0 := by
  classical
  let := Fintype.ofFinite X
  have e : V.expand (fun y => if y = x then 1 else 0) =
      fun z => if z = V.encode x then 1 else (0 : K) := by
    funext z
    simp [expand, push_apply_filter, eq_comm]
  rw [cost, e, p.val_delta]
theorem cost_le_of_entry_le (hs : s.Nonempty) (hV : V.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    p.cost V T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  have e : T = ∑ x, T x • fun y => if y = x then (1 : K) else 0 := by
    funext; simp
  rw [e, Nat.card_eq_fintype_card]
  refine p.cost_sum_le hs hV (fun x => ?_)
  rw [p.cost_smul, p.cost_delta, add_zero]
  exact h x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
lemma lift_unbotD {x : WithBot ℝ} (hx : x ≠ ⊥) : (↑(x.unbotD 0) : WithBot ℝ) = x := by
  lift x to ℝ using hx; rfl
namespace View
variable {S E : Type} [Zero S]
lemma rel_center_zero (V : View S E) (a b : E) :
    V.center.rel 0 a b ↔ a = b :=
  ⟨fun h => h.2 rfl, fun e => e ▸ V.center.refl ..⟩
lemma center_ext {V W : View S E}
    (h : ∀ s, s ≠ 0 → ∀ a b, V.rel s a b ↔ W.rel s a b) :
    V.center = W.center := by
  apply ext; intro s _ _
  by_cases hs : s = 0
  · rw [hs, rel_center_zero, rel_center_zero]
  rw [rel_center, rel_center, h _ hs]
end View
namespace Price
variable {S E F K : Type} [Zero S] [Field K] {w : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price w v) [Finite E] [Finite F]
lemma cost_center_ne_bot [Nonempty E] (V : View S E) : p.cost V.center 1 ≠ ⊥ :=
  (p.cost_eq_bot_of_separates V.separates_center).not.mpr one_ne_zero
lemma coe_center [Nonempty E] (V : View S E) :
    (↑(p.center V) : WithBot ℝ) = p.cost V.center 1 :=
  lift_unbotD (p.cost_center_ne_bot V)
@[simp]
lemma center_center (V : View S E) : p.center V.center = p.center V := by
  simp [center]
lemma center_isEmpty [IsEmpty E] (V : View S E) : p.center V = 0 := by
  rw [center, show (1 : E → K) = 0 from Subsingleton.elim .., cost_zero, WithBot.unbotD_bot]
@[simp]
lemma center_bot : p.center (⊥ : View S E) = 0 := by
  cases isEmpty_or_nonempty E
  · exact p.center_isEmpty ⊥
  · simp [center, cost_atom_one]
lemma center_mono {V W : View S E} (h : V ≤ W) :
    p.center V ≤ p.center W := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  exact WithBot.unbotD_mono (p.cost_center_ne_bot V) (p.cost_mono (View.center_mono h) 1)
lemma center_nonneg (V : View S E) : 0 ≤ p.center V :=
  p.center_bot.symm.trans_le (p.center_mono bot_le)
lemma center_comap_le (V : View S E) (f : F → E) :
    p.center (V.comap f) ≤ p.center V := by
  cases isEmpty_or_nonempty F
  · rw [center_isEmpty]; exact p.center_nonneg V
  exact WithBot.unbotD_mono (p.cost_center_ne_bot _) (p.cost_center_comap V f 1)
lemma center_comap (V : View S E) (f : F → E) (hf : Function.Surjective f) :
    p.center (V.comap f) = p.center V := by
  refine le_antisymm (p.center_comap_le ..) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  simpa only [View.comap_comap, show f ∘ g = id from funext hg, View.comap_id]
    using p.center_comap_le (V.comap f) g
lemma center_comap_equiv (V : View S E) (f : F ≃ E) :
    p.center (V.comap f) = p.center V :=
  p.center_comap V f f.surjective
lemma center_congr {V : View S E} {W : View S F}
    (f : E → F) (hf : Function.Surjective f)
    (h : (W.comap f).center = V.center) : p.center V = p.center W := by
  rw [← center_center, ← h, center_center, center_comap _ _ _ hf]
lemma center_prod [Nonempty E] [Nonempty F] (V : View S E) (W : View S F) :
    p.center (V.prod W) = p.center V + p.center W := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_add,
    coe_center, coe_center, coe_center, View.center_prod, cost_prod_one]
lemma center_pi {ι : Type} [Fintype ι] {A : ι → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] (V : ∀ i, View S (A i)) :
    p.center (View.pi V) = ∑ i, p.center (V i) := by
  rw [← WithBot.coe_eq_coe]
  simp only [WithBot.coe_sum, coe_center, View.center_pi, cost_pi_one]
lemma center_pow [Nonempty E] (V : View S E) (n : ℕ) :
    p.center (V.pow n) = n * p.center V := by
  simp [View.pow, center_pi]
lemma center_sup_le (V W : View S E) :
    p.center (V ⊔ W) ≤ p.center V + p.center W := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  rw [← center_prod]
  exact p.center_comap_le (V.prod W) (fun e => (e, e))
lemma center_finset_sup_le {ι : Type*} (t : Finset ι) (V : ι → View S E) :
    p.center (t.sup V) ≤ ∑ i ∈ t, p.center (V i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (p.center_sup_le ..).trans (by gcongr)
lemma center_join_le {ι : Type*} [Fintype ι] (V : ι → View S E) :
    p.center (View.join V) ≤ ∑ i, p.center (V i) := by
  rw [View.join_eq_sup]
  exact p.center_finset_sup_le _ _
variable [DecidableEq S]
lemma center_copies (E : Type) [Finite E] (s : Finset S) :
    p.center (View.copies s (id : E → E)) = w (insert 0 s) * Real.log (Nat.card E) := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  have e : (View.copies s (id : E → E)).center = View.copies (insert 0 s) id := by
    apply View.ext; intro _ _ _; simp only [View.rel_center, View.rel_copies, id_eq,
      Finset.mem_insert, or_imp]; exact and_comm
  rw [← WithBot.coe_eq_coe, coe_center, e, cost_copies p (Finset.insert_nonempty ..)]
lemma center_copies_le (s : Finset S) (x : E → F) :
    p.center (View.copies s x) ≤ w (insert 0 s) * Real.log (Nat.card F) := by
  rw [← p.center_copies]
  exact p.center_comap_le (View.copies s id) x
lemma center_copy_le (s : S) (x : E → F) :
    p.center (View.copy s x) ≤ w {0, s} * Real.log (Nat.card F) := by
  simpa only [View.copies_singleton] using p.center_copies_le {s} x
lemma center_copies_range (s : Finset S) {A : Type} (x : E → A) :
    p.center (View.copies s x) =
      w (insert 0 s) * Real.log (Nat.card (Set.range x)) := by
  rw [← p.center_copies,
    ← p.center_comap _ (Set.rangeFactorization x) Set.rangeFactorization_surjective]
  congr 1
  apply View.ext; intro _ _ _
  simp
end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Product ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R K L L' α β : Type} [CommRing R] [Field K] [Finite α] [Finite β]
private lemma embeds {X : Type} {V : View Plane L} {M : α → Mask} {x : α → L → R}
    {T : Bose R L X} {f : Empty ⊕ (Σ i, (M i).Y) → X} (hf : Function.Injective f) :
    (V.maskBose M x).Embeds T f ↔
      V ≤ T.label.center ∧
      ∀ i, (M i).Applied T (fun y => f (.inr ⟨i, y⟩)) (Signal.C (x i)) := by
  rw [View.maskBose, Bose.masks_embeds_iff hf]
  simp only [Signal.rename_C]
  refine and_congr_left' ⟨fun h => V.le_center.trans h.label, ?_⟩
  intro h
  exact ⟨hf.comp Sum.inl_injective, sup_le h T.label.atom_le_center,
    fun i => Empty.elim i, fun i => Empty.elim i⟩
namespace Pricing
variable [Finite L] [Finite L'] (P : Pricing R K) {t : ℝ} (ht : 0 < t)
  (V : View Plane L) (W : View Plane L')
include ht
private lemma press_prod [Bose.Law]
    (M : α → Mask) (x : α → L → R) (N : β → Mask) (y : β → L' → R) :
    ((V.prod W).maskBose (Sum.elim M N)
      (Sum.elim (fun i => x i ∘ Prod.fst) (fun j => y j ∘ Prod.snd))).press P t =
      (V.maskBose M x).press P t + (W.maskBose N y).press P t := by
  have l := Bose.Law.at_scale P ht
  rw [← l.press_prod, BoseWeight.prod_one_one]
  let e : Empty ⊕ (Σ i, (Sum.elim M N i).Y) ≃
      (Empty ⊕ (Σ i, (M i).Y)) ⊕ (Empty ⊕ (Σ j, (N j).Y)) :=
    (Equiv.emptySum _ _).trans ((Equiv.sumSigmaDistrib _).trans
      (Equiv.sumCongr (Equiv.emptySum _ _).symm (Equiv.emptySum _ _).symm))
  apply l.press_yoneda e (map_one _)
  intro Z _ T f hf
  rw [embeds (hf.comp e.injective), Bose.prod_embeds_iff hf,
    View.comap_maskBose, View.comap_maskBose,
    embeds (hf.comp Sum.inl_injective), embeds (hf.comp Sum.inr_injective),
    View.prod, sup_le_iff, Sum.forall]
  exact and_and_and_comm
lemma maskPrice_equiv [Bose.Law]
    (e : α ≃ β)
    {M : α → Mask} {x : α → L → R} {N : β → Mask} {y : β → L → R}
    (hM : ∀ i, M i = N (e i)) (hx : ∀ i, x i = y (e i)) :
    P.maskPrice t V M x = P.maskPrice t V N y :=
  congrArg EReal.toReal
    (Bose.normPress_equiv _ _ ht _ e hM (fun i => congrArg Signal.C (hx i)))
variable [Mask.Law] [Nonempty L] [Nonempty L']
    {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)
include hM
lemma maskPrice_prod {N : β → Mask} (hN : ∀ j, (N j).profile 0 < 0)
    (y : β → L' → R) :
    P.maskPrice t (V.prod W) (Sum.elim M N)
      (Sum.elim (fun i => x i ∘ Prod.fst) (fun j => y j ∘ Prod.snd)) =
      P.maskPrice t V M x + P.maskPrice t W N y := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have h := press_prod P ht V W M x N y
  have hm : ∀ i, (Sum.elim M N i).profile 0 < 0 := Sum.rec hM hN
  rw [P.press_maskBose ht V hM, P.press_maskBose ht W hN, P.press_maskBose ht _ hm,
    ← EReal.coe_add, EReal.coe_eq_coe_iff,
    Fintype.sum_sum_type, add_add_add_comm] at h
  exact add_right_cancel h
lemma maskPrice_prod_labels :
    P.maskPrice t (V.prod W) M (fun i => x i ∘ Prod.fst) =
      P.maskPrice t V M x + P.price.center W := by
  let N : Empty → Mask := Empty.elim
  let y : Empty → L' → R := Empty.elim
  rw [← P.maskPrice_empty ht W N y,
    ← P.maskPrice_prod ht V W hM x (N := N) (fun i => Empty.elim i) y]
  exact P.maskPrice_equiv ht _ (Equiv.sumEmpty α Empty).symm
    (fun _ => rfl) (fun _ => rfl)
lemma maskPrice_fst :
    P.maskPrice t (V.comap (Prod.fst : L × L' → L)) M (fun i => x i ∘ Prod.fst) =
      P.maskPrice t V M x := by
  simpa [View.prod] using P.maskPrice_prod_labels ht V (⊥ : View Plane L') hM x
lemma maskPrice_pow (n : ℕ) :
    P.maskPrice t (V.pow n) (fun i : Fin n × α => M i.2) (fun i l => x i.2 (l i.1)) =
      n * P.maskPrice t V M x := by
  induction n with
  | zero =>
    rw [P.maskPrice_empty ht, Price.center_pow]
    simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => L)
    have h : (V.pow (n + 1)).comap e = V.prod (V.pow n) := by
      apply View.ext; intro _ _ _; simp [Fin.forall_fin_succ, e]
    rw [← P.maskPrice_comap ht _ _ _ e, h, Nat.cast_succ, add_mul, one_mul, add_comm (G := ℝ),
      ← ih,
      ← P.maskPrice_prod ht V _ hM x (N := fun i : Fin n × α => M i.2) (fun i => hM i.2)]
    symm
    apply P.maskPrice_equiv ht _
      (optionProdEquiv.symm.trans (Equiv.prodCongr (finSuccEquiv n).symm (.refl _)))
    · rintro (_ | ⟨_, _⟩) <;> rfl
    · rintro (_ | ⟨_, _⟩) <;> ext <;> simp [e]
end Pricing
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.Extraction ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Finset Graded
private lemma vander (k : Type) [Field k] [Finite k] [DecidableEq k] :
    ∃ L : k → ℕ → k, (∀ j n, L j n ≠ 0 → n < Nat.card k) ∧
      ∀ j x, (∑ n ∈ range (Nat.card k), L j n * x ^ n) = if x = j then 1 else 0 := by
  let := Fintype.ofFinite k
  let p (j : k) := Lagrange.basis univ id j
  have hb (j : k) : (p j).natDegree < Nat.card k := by
    unfold p
    rw [Lagrange.natDegree_basis Function.injective_id.injOn (mem_univ j), card_univ,
      Nat.card_eq_fintype_card]
    exact Nat.sub_lt Fintype.card_pos Nat.zero_lt_one
  refine ⟨fun j => (p j).coeff, fun j n h =>
    (Polynomial.le_natDegree_of_ne_zero h).trans_lt (hb j), ?_⟩
  intro j x
  rw [← Polynomial.eval_eq_sum_range' (hb j)]
  split
  · subst x
    exact Lagrange.eval_basis_self Function.injective_id.injOn (mem_univ j)
  · exact Lagrange.eval_basis_of_ne (v := id) (Ne.symm ‹_›) (mem_univ x)
private lemma extract_graded [Graded.Law] {k : Type} [Field k] [Finite k]
    {K : Type} [Field K] (P : Pricing k K)
    {L X I Y J : Type} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
    (a : Graded K L X I) (b : Graded K L Y J)
    (z : L → k) (v : Plane)
    (r : Deg X I ≃ Deg Y J × ℕ)
    (hl : b.label = a.label ⊔ View.copy v z)
    (hd : (b.degreeView.prod (View.atom v ℕ)).comap r ≤ a.degreeView)
    (hc : ∀ l d, a.coeff l d = b.coeff l (r d).1 * P.map (z l) ^ (r d).2)
    {η : ℝ} (hs : ∀ d, (r d).2 < Nat.card k → b.score (r d).1 ≤ a.score d + η) :
    b.pressure P.price ≤ a.pressure P.price + η := by
  classical
  obtain ⟨w, hw, hw_eval⟩ := vander k
  let U (d : Deg X I) e j := if (r d).1 = e then w j (r d).2 else 0
  have hn (d e j) (h0 : P.map (U d e j) ≠ 0) : (r d).1 = e ∧ (r d).2 < Nat.card k := by
    have h : U d e j ≠ 0 := by intro hh; apply h0; rw [hh, map_zero]
    rcases eq_or_ne (r d).1 e with h' | h'
    · dsimp only [U] at h
      rw [if_pos h'] at h
      exact ⟨h', hw _ _ h⟩
    · exact (h (if_neg h')).elim
  let ext (e : Deg Y J) (n : ℕ) := r.symm (e, n)
  have hinj (e) : Function.Injective (ext e) :=
    fun _ _ h => congrArg Prod.snd (r.symm.injective h)
  have hf (l e j) :
      Function.support (fun d => a.coeff l d * P.map (U d e j)) ⊆
        (range (Nat.card k)).image (ext e) := by
    intro d h
    obtain ⟨rfl, hlt⟩ := hn d e j (right_ne_zero_of_mul h)
    exact mem_image.mpr ⟨_, mem_range.mpr hlt, r.symm_apply_apply d⟩
  refine (Graded.Law.press P.price).kernel_copy a b P.map P.integral
    id a.label.center (fun _ _ _ h => h) v z ?_ (fun _ => U) ?_
    (fun l e j => (finite_toSet _).subset (hf l e j)) ?_ ?_
  · rw [hl]
    intro _ _ _ h
    exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  ·
    let W := a.label.center.prod
      (a.degreeView.prod (b.degreeView.prod (View.atom v k)))
    have hp : W.Pure (fun x => if (r x.2.1).1 = x.2.2.1 then (1 : k) else 0) :=
      View.pure_eq b.degreeView_separates
        (fun _ _ _ h => (hd h.2.1).1) (fun _ _ _ h => h.2.2.1)
    have hh : W.Has v (fun x => w x.2.2.2 (r x.2.1).2) :=
      fun _ _ h => congrArg₂ w (h.2.2.2 rfl) ((hd h.2.1).2 rfl)
    refine (hp.mul hh.pure).congr fun x => ?_
    simp only [U, ite_mul, one_mul, zero_mul]
  · intro l e j
    symm
    rw [finsum_eq_single _ (⟨l, rfl⟩ : {l' // id l' = l})
      (fun x hx => (hx (Subtype.ext x.property)).elim)]
    calc
      ∑ᶠ d, a.coeff l d * P.map (U d e j)
          = b.coeff l e * P.map (∑ n ∈ range (Nat.card k), w j n * z l ^ n) := by
        rw [finsum_eq_sum_of_support_subset _ (hf l e j), sum_image (hinj e).injOn,
          map_sum, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        have he : r (ext e n) = (e, n) := r.apply_symm_apply _
        dsimp only [U]
        rw [hc, he, if_pos rfl, mul_assoc, map_mul, map_pow,
          mul_comm _ (P.map (w j n))]
      _ = _ := by rw [hw_eval]; split <;> simp
  · intro l d e j h
    obtain ⟨rfl, hlt⟩ := hn d e j (right_ne_zero_of_mul h)
    exact hs d hlt
variable {k K L X : Type} [Field K]
private lemma coeff_addTap_C (T : Bose K L X) (a : Pair) (z : L → K)
    (t : ℝ) (w : BoseWeight K L X)
    (l : L) (d : Deg X T.I) (n : ℕ) :
    ((T.addTap a (Signal.C z)).graded t w).coeff l (splitTap.symm (d, n)) =
      (T.graded t w).coeff l d * z l ^ n := by
  change MvPowerSeries.coeff d.1
      (w l * (↑((T.addTap a (Signal.C z)).powers
        (d.2.sumElim (Finsupp.single () n)) l) : MvPowerSeries X K)) = _
  rw [powers_addTap, Pi.mul_apply, Pi.pow_apply, Signal.C_apply, ← map_pow,
    MvPolynomial.coe_mul, MvPolynomial.coe_C, ← mul_assoc, MvPowerSeries.coeff_mul_C]
  rfl
variable [Graded.Law] [Field k] [Finite k] [Finite L] [Finite X]
lemma press_copy_le_tap (T : Bose k L X) (P : Pricing k K)
    {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
    (z : L → k) (v : Plane) {A : ℝ} (hA : 0 ≤ A) :
    (T.setLabel (T.label ⊔ View.copy v z)).press P t w ≤
      (T.addTap ⟨v, -A⟩ (Signal.C z)).press P t w +
        (A * Nat.card k / t : ℝ) := by
  let pressure (U : Bose K L X) := (U.graded t w).pressure P.price
  change pressure ((T.setLabel (T.label ⊔ View.copy v z)).map P.map) ≤
    pressure ((T.addTap ⟨v, -A⟩ (Signal.C z)).map P.map) + _
  rw [map_addTap, Signal.map_C]
  let r : Deg X (T.I ⊕ Unit) ≃ Deg X T.I × ℕ := splitTap.toEquiv
  refine extract_graded P _ _ z v r rfl ?_ ?_ ?_
  · intro s _ _ h
    exact ⟨⟨h.1, fun i => h.2 (.inl i)⟩, h.2 (.inr ())⟩
  · intro l d
    obtain ⟨⟨e, n⟩, rfl⟩ := r.symm.surjective d
    rw [Equiv.apply_symm_apply]
    exact coeff_addTap_C (T.map P.map) _ _ _ _ _ e n
  · intro d
    obtain ⟨⟨e, n⟩, rfl⟩ := r.symm.surjective d
    rw [Equiv.apply_symm_apply]
    intro hn
    change (T.map P.map).score t e ≤
      ((T.map P.map).addTap ⟨v, -A⟩ (Signal.C (P.map ∘ z))).score t
        (splitTap.symm (e, n)) + _
    erw [score_addTap, add_assoc, le_add_iff_nonneg_right]
    change 0 ≤ n * -A / t + _
    rw [mul_neg, neg_div, add_comm, ← sub_eq_add_neg, sub_nonneg, mul_comm (n : ℝ)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.le) hA) ht.le
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.Propagation ===
section
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
private lemma FrobCover.tendsto_deficit {q : ℕ} {f : Plane → ℝ} {v : Plane} {A : ℝ}
    (h : FrobCover q f v A) (hq : 0 < q) (hA : 0 ≤ A)
    (a : Pair) (ha : ∀ P, a P = ⟪v, P⟫_ℝ - A)
    {μ : Measure Plane} (hi : Integrable (fun P => (a P)⁺) μ)
    (g : ℕ → PL)
    (hg0 : ∀ n P, 0 ≤ g n P)
    (hg : ∀ n i : ℕ, i ≤ n → ∀ P, (q : ℝ) ^ i * f (((q : ℝ) ^ i)⁻¹ • P) ≤ g n P) :
    Tendsto (fun n => ∫ P, (a P - g n P)⁺ ∂μ) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero Plane ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
  · exact fun n => ((a.pl.continuous.sub
      (g n).continuous).max continuous_const).aestronglyMeasurable
  · refine fun n => Eventually.of_forall fun P => ?_
    rw [Real.norm_of_nonneg (posPart_nonneg _)]
    exact max_le_max_right _ (sub_le_self _ (hg0 n P))
  · refine Eventually.of_forall fun P => tendsto_const_nhds.congr' ?_
    simp only [ha]
    rcases le_or_gt ⟪v, P⟫_ℝ A with hP | hP
    · exact Eventually.of_forall fun n =>
        (posPart_eq_zero.mpr (sub_nonpos.mpr ((sub_nonpos.mpr hP).trans (hg0 n P)))).symm
    obtain ⟨i, hip⟩ := h P hP
    rw [real_inner_smul_right, inv_mul_le_iff₀ (by positivity)] at hip
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (posPart_eq_zero.mpr (sub_nonpos.mpr
      ((sub_le_self _ hA).trans (hip.trans (hg n i hn P))))).symm
private lemma of_deficits {x y : EReal} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ n, x ≤ y + d n) : x ≤ y := by
  have ht : Tendsto (fun n => y + d n) atTop (𝓝 (y + (0 : ℝ))) :=
    (EReal.continuousAt_add (p := (y, (0 : ℝ))) (by simp) (by simp)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr hd))
  simpa using ge_of_tendsto' ht h
namespace Bose
variable [Mask.Law] {q : ℕ} [Fact q.Prime] {K L X : Type}
    [Field K] [Finite L] [Finite X]
theorem press_frob (T : Bose (ZMod q) L X) (P : Pricing (ZMod q) K)
    {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
    {z : L → ZMod q} {f : PL} (hz : T.Read (Signal.C z) f)
    {A : ℝ} (hA : 0 < A) {v : Plane} (h : FrobCover q f v A) :
    (T.setLabel (T.label ⊔ View.copy v z)).press P t w ≤
      T.press P t w + (A * q / t : ℝ) := by
  have hcopy := T.press_copy_le_tap P ht w z v hA.le
  rw [Nat.card_eq_fintype_card, ZMod.card] at hcopy
  refine hcopy.trans (add_le_add_left ?_ _)
  let G (i : ℕ) := f.rescale (((q : ℝ) ^ i)⁻¹)
  let g (n : ℕ) := 0 ⊔ finSup (fun i : Fin (n + 1) => G i)
  have h0 (n P') : 0 ≤ g n P' := le_max_left ..
  have hr (n) : T.Read (Signal.C z) (g n) := by
    refine .sup ?_ (.finSup fun i => ?_)
    · simpa only [Pair.pl_zero] using Read.tap (Taps.center (T := T) z)
    · have hzpow : z ^ q ^ (i : ℕ) = z := funext fun l => ZMod.pow_card_pow (z l)
      have hz' := hz.frob q i
      rwa [← map_pow, hzpow] at hz'
  let a : Pair := ⟨v, -A⟩
  have ha : a.b < 0 := neg_neg_of_pos hA
  refine of_deficits
    (h.tendsto_deficit (μ := bose t) (Fact.out : q.Prime).pos hA.le
      a (by intro X'; simp only [a, Pair.apply_def, sub_eq_add_neg])
      (integrable_pair_bose t ha) g h0 ?_)
    (fun n => Mask.Law.tap T P ht w a (hr n) (ha.trans_le (h0 n 0)))
  intro n i hi X'
  have hle : G i ≤ g n :=
    le_sup_of_le_right (le_finSup (fun j : Fin (n + 1) => G j) ⟨i, Nat.lt_succ_of_le hi⟩)
  simpa only [G, PL.rescale_apply, div_eq_inv_mul, inv_inv] using hle X'
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.MaskPrice ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable [Mask.Law] {q : ℕ} [Fact q.Prime]
    {K L α : Type} [Field K] [Finite L] [Nonempty L] [Finite α]
theorem Pricing.maskPrice_frob (P : Pricing (ZMod q) K)
    {t : ℝ} (ht : 0 < t)
    {V : View Plane L} {M : α → Mask} {x : α → L → ZMod q}
    (hM : ∀ i, (M i).profile 0 < 0)
    {z : L → ZMod q} {f : PL} (hz : (V.maskBose M x).Read (Signal.C z) f)
    {A : ℝ} (hA : 0 < A) {v : Plane} (h : FrobCover q f v A) :
    P.maskPrice t (V ⊔ View.copy v z) M x ≤ P.maskPrice t V M x + A * q / t := by
  let := Fintype.ofFinite α
  have hf : ((V ⊔ View.copy v z).maskBose M x).press P t ≤
      (V.maskBose M x).press P t + (A * q / t : ℝ) :=
    Bose.press_frob _ P ht 1 hz hA h
  rwa [P.press_maskBose ht _ hM, P.press_maskBose ht _ hM, ← EReal.coe_add, EReal.coe_le_coe_iff,
    add_right_comm _ _ (A * q / t), add_le_add_iff_right] at hf
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Residue ===
section
open OAI.NumberTheory.Transcendence.Tensor Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
variable {R L α K : Type} [CommRing R] [Finite α] [Field K]
lemma IsReduction.maskPrice [Mask.Law] [Finite L] [Nonempty L]
    {P : Pricing R K} {k : Type} [Field k]
    {ρ : R →+* k} {J : ColdPrice k} (h : IsReduction P ρ J)
    {t : ℝ} (ht : 0 < t) (V : View Plane L) {M : α → Mask}
    (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R) :
    (J.pricing.comp ρ).maskPrice t V M x ≤ P.maskPrice t V M x := by
  let := Fintype.ofFinite α
  have h' := (V.maskBose M x).press_le (J.pricing.comp ρ) P t h
  rwa [Pricing.press_maskBose _ ht V hM, P.press_maskBose ht V hM,
    EReal.coe_le_coe_iff, add_le_add_iff_right] at h'
def Reach {R L α : Type} (q : ℕ) (v : ℝ)
    (M : α → Mask) (x : α → L → R) (z : L → R) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (i : α), x i = z ∧
    ∀ p : Plane, p 0 = s / q ^ n → v * p 0 ≤ (M i).profile p
variable {q : ℕ} {v : ℝ} {M : α → Mask} {x : α → L → R} {z : L → R}
private lemma reach_read (h : Reach q v M x z) (hv : 0 < v)
    (ρ : R →+* ZMod q) (V : View Plane L) :
    ∃ (g : PL) (A : ℝ), 0 < A ∧ FrobCover q g (v • axis) A ∧
      (V.maskBose M (fun i => ρ ∘ x i)).Read (Signal.C (ρ ∘ z)) g := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp h
  have : Nonempty {i // x i = z} := by
    obtain ⟨_, i, hi, _⟩ := hs s le_rfl
    exact ⟨⟨i, hi⟩⟩
  let f (i : {i // x i = z}) := (M i).profile
  refine ⟨finSup f, max (v * s) 1, by positivity, ?_, .finSup fun i => ?_⟩
  · intro p hp
    rw [real_inner_smul_left, axis_inner] at hp
    have hsp : s ≤ p 0 :=
      le_of_mul_le_mul_left ((le_max_left ..).trans hp.le) hv
    obtain ⟨n, i, hi, hg⟩ := hs _ hsp
    refine ⟨n, ?_⟩
    rw [real_inner_smul_left, axis_inner]
    refine (hg _ ?_).trans (le_finSup f ⟨i, hi⟩ _)
    simp [div_eq_inv_mul]
  · simpa only [i.property] using V.read_maskBose M (fun j => ρ ∘ x j) i
lemma Reach.copy [Mask.Law] [Finite L] [Nonempty L] [Fact q.Prime]
    (h : Reach q v M x z) (hv : 0 < v)
    (ρ : R →+* ZMod q) (J : ColdPrice (ZMod q))
    (hM : ∀ i, (M i).profile 0 < 0) (V : View Plane L) :
    ∃ c : ℝ, ∀ t : ℝ, 0 < t →
      (J.pricing.comp ρ).maskPrice t (V ⊔ View.copy (v • axis) (ρ ∘ z)) M x ≤
        (J.pricing.comp ρ).maskPrice t V M x + c / t := by
  obtain ⟨g, A, hA, hg, hr⟩ := reach_read h hv ρ V
  refine ⟨A * q, fun t ht => ?_⟩
  rw [← Pricing.maskPrice_map, ← Pricing.maskPrice_map]
  exact J.pricing.maskPrice_frob ht hM hr hA hg
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Kernels ===
section
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R K L C J : Type} [CommRing R] [Field K] [Finite L] [Fintype C]
    (P : Pricing R K) (hp : ∀ x, P.v x ≤ 1)
include hp
private lemma press_decode [Graded.Law] {X : Type} [Finite X]
    (T : Bose R L X) (t : ℝ)
    (V : View Plane L) (W : View Plane (L × C)) (s : Plane) (g : L → J)
    (hW : V.comap Prod.fst ≤ W)
    (hV : T.label ≤ V ⊔ View.copy s g)
    (A : L × C → K) (D : L × C → J → K)
    (hD : W.Has s D)
    (hdecode : ∀ l j, ∑ c, A (l, c) * D (l, c) j = if g l = j then 1 else 0) :
    T.press P t ≤ ((T.comap Prod.fst).setLabel W).press P t := by
  refine Graded.pressure_decode P.price hp _ _ rfl rfl rfl ?_ V s g hW hV A D hD hdecode
  intro l c
  have h := (T.map P.map).powers_comap (Prod.fst : L × C → L)
  ext d
  dsimp [Bose.graded]
  congr 3
  exact congrFun (h d.2) (l, c)
variable [Mask.Law] [Nonempty L] {t : ℝ} (ht : 0 < t) (V : View Plane L)
    {α : Type} [Finite α] {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)
include ht hM
lemma Pricing.maskPrice_decode [Nonempty C]
    (W : View Plane (L × C)) (s : Plane) (g : L → J)
    (hW : V.comap Prod.fst ≤ W)
    (A : L × C → K) (D : L × C → J → K)
    (hD : W.Has s D)
    (hdecode : ∀ l j, ∑ c, A (l, c) * D (l, c) j = if g l = j then 1 else 0) :
    P.maskPrice t (V ⊔ View.copy s g) M x ≤
      P.maskPrice t W M (fun i => x i ∘ Prod.fst) := by
  let := Fintype.ofFinite α
  let U := V ⊔ View.copy s g
  have h := press_decode P hp (U.maskBose M x) t V W s g hW le_rfl A D hD hdecode
  rw [View.comap_maskBose] at h
  change _ ≤ (W.maskBose M (fun i => x i ∘ Prod.fst)).press P t at h
  rwa [P.press_maskBose ht U hM, P.press_maskBose ht W hM, EReal.coe_le_coe_iff,
    add_le_add_iff_right] at h
omit hp ht hM [Mask.Law] in
lemma Price.center_atom {v : AbsoluteValue K ℝ}
    (p : PlanePrice v) (s : Plane) (J : Type) [Finite J] :
    p.center (View.atom s J) = ‖s‖ * Real.log (Nat.card J) := by
  rw [View.atom, ← View.copies_singleton, p.center_copies,
    Flat.Cap.width_pair, dist_zero_left]
lemma Pricing.maskPrice_copy [Finite J] (s : Plane) (g : L → J) :
    P.maskPrice t (V ⊔ View.copy s g) M x ≤
      P.maskPrice t V M x + ‖s‖ * Real.log (Nat.card J) := by
  let := Fintype.ofFinite J
  have : Nonempty J := Nonempty.map g inferInstance
  rw [← P.price.center_atom, ← P.maskPrice_prod_labels ht V _ hM x]
  refine P.maskPrice_decode hp ht V hM x _ s g le_sup_left
    (fun (l, c) => if g l = c then 1 else 0)
    (fun (_, c) j => if c = j then 1 else 0) ?_ ?_
  · intro _ _ h
    exact congrArg (fun c : J => fun j => if c = j then (1 : K) else 0) (h.2 rfl)
  · intro l j
    simp
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Amplify ===
section
open OAI.NumberTheory.Transcendence.Tensor Real
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
variable {R K L : Type} [CommRing R] [Field K]
structure Lane (R L : Type) [CommRing R] where
  S : Sensors R L
  b : Box R
  w : L → b.W
  s : Plane
  d : ℝ
namespace Lane
variable (r : Lane R L)
variable (P : Pricing R K) (t : ℝ)
section
abbrev Relevant :=
  {i : r.S.I // r.S.z i = (fun l => (r.w l : R)) ∧ (r.S.tent i).Small r.d}
def catalyst (i : r.Relevant) := (r.S.tent i).catalyst r.s
theorem catalyst_neg (i : r.Relevant) : (r.catalyst i).profile 0 < 0 :=
  (r.S.tent i).catalyst_neg r.s
def catalystPrice :=
  P.maskPrice t ⊥ r.catalyst (fun _ (z : r.b.Z) => (z : R))
end
private abbrev Target := Fin r.b.B → L × r.b.Z
private abbrev Source := r.Target × r.b.C
private def out (l : r.Target) (i : Fin r.b.B) := r.w (l i).1
private def lines (l : r.Source) (i : Fin r.b.B) :=
  r.b.line (l.1 i).2 l.2 (r.out l.1 i)
variable (V : View Plane L)
private def base : View Plane r.Target := (V.prod ⊥).pow r.b.B
private def src : View Plane r.Source :=
  (r.base V).comap Prod.fst ⊔
    View.copy (-r.d • axis) Prod.snd ⊔
    View.copy (r.d • axis) Prod.snd ⊔
    View.copy r.s Prod.snd ⊔
    View.copy r.s r.lines
private lemma tgt :
    r.base V ⊔ View.copy r.s r.out =
      ((V ⊔ View.copy r.s r.w).prod ⊥).pow r.b.B := by
  apply View.ext; intro _ _ _
  simp [base, out, funext_iff, forall_and]
  intro
  exact forall_comm
private lemma src_has :
    (r.base V).comap Prod.fst ≤ r.src V ∧
    (r.src V).Has (-r.d • axis) Prod.snd ∧
    (r.src V).Has (r.d • axis) Prod.snd ∧
    (r.src V).Has r.s Prod.snd ∧
    (r.src V).Has r.s r.lines := by
  simp only [← View.copy_le_iff, ← sup_le_iff, ← sup_assoc]
  exact le_rfl
private def original : Fin r.b.B × r.S.I → Mask :=
  fun i => r.S.masks i.2
private def originalSignal : Fin r.b.B × r.S.I → r.Target → R :=
  fun i l => r.S.z i.2 (l i.1).1
private lemma original_neg (i) : (r.original i).profile 0 < 0 := r.S.neg _
private def combined : Fin r.b.B × (r.S.I ⊕ r.Relevant) → Mask :=
  fun i => Sum.elim r.S.masks r.catalyst i.2
private def combinedSignal : Fin r.b.B × (r.S.I ⊕ r.Relevant) → r.Target → R :=
  fun i l => Sum.elim
    (fun j => r.S.z j ∘ Prod.fst)
    (fun _ (p : L × r.b.Z) => (p.2 : R)) i.2 (l i.1)
private lemma combined_neg (i) : (r.combined i).profile 0 < 0 := by
  rcases i with ⟨_, i|i⟩
  · exact r.S.neg i
  · exact r.catalyst_neg i
variable [Finite L]
private def rawPrice (U : View Plane r.Source) :=
  P.maskPrice t U r.original (fun i => r.originalSignal i ∘ Prod.fst)
private def fullPrice :=
  P.maskPrice t (r.src V) r.combined (fun i => r.combinedSignal i ∘ Prod.fst)
private def finalPrice :=
  P.maskPrice t (r.base V ⊔ View.copy r.s r.out) r.combined r.combinedSignal
variable [Mask.Law] [Nonempty L]
    (hp : ∀ x, P.v x ≤ 1) (hi : Function.Injective P.map)
    {t} (ht : 0 < t)
include ht
private lemma rawPrice_base :
    r.rawPrice P t ((r.base V).comap Prod.fst) = r.b.B * r.S.price V P t := by
  rw [rawPrice, P.maskPrice_fst ht _ r.original_neg, base]
  have h := P.maskPrice_pow ht (V.prod (⊥ : View Plane r.b.Z)) r.S.neg
    (fun i => r.S.z i ∘ Prod.fst) r.b.B
  rw [P.maskPrice_prod_labels ht V _ r.S.neg, Price.center_bot, add_zero] at h
  exact h
private lemma finalPrice_eq :
    r.finalPrice P t V =
      r.b.B * (r.S.price (V ⊔ View.copy r.s r.w) P t + r.catalystPrice P t) := by
  rw [finalPrice, tgt, Sensors.price, catalystPrice,
    ← P.maskPrice_prod ht _ _ r.S.neg _ r.catalyst_neg]
  exact P.maskPrice_pow ht _ (M := Sum.elim r.S.masks r.catalyst)
    (Sum.rec r.S.neg r.catalyst_neg) _ _
include hp in
private lemma rawPrice_src :
    r.rawPrice P t (r.src V) ≤ r.b.B * r.S.price V P t +
      (2 * |r.d| + ‖r.s‖) * log r.b.C.card + r.b.B * (‖r.s‖ * log r.b.Z'.card) := by
  have step {J : Type} [Finite J] {U : View Plane r.Source} {p : Plane} {g : r.Source → J}
      (a : ℝ) (h : r.rawPrice P t U ≤ a) :
      r.rawPrice P t (U ⊔ View.copy p g) ≤ a + ‖p‖ * log (Nat.card J) :=
    (P.maskPrice_copy hp ht U r.original_neg _ p g).trans (add_le_add_left h _)
  rw [src]
  refine le_trans (step _ (step _ (step _ (step _ (r.rawPrice_base P V ht).le)))) ?_
  simp [norm_smul, log_pow]
  exact le_of_eq (by ring)
include hp hi in
private lemma interpolate :
    r.finalPrice P t V ≤ r.fullPrice P t V := by
  classical
  obtain ⟨D, hD⟩ := exists_decoder (I := Fin r.b.B)
    (f := fun w : r.b.W => P.map w) (hi.comp Subtype.val_injective)
    (s := fun c : r.b.C => P.map c) (hi.comp Subtype.val_injective)
    (fun c h => r.b.zero_notMem_C (by
      have hc : (c : R) = 0 := hi (h.trans (map_zero _).symm)
      rw [← hc]; exact c.2))
    (by simpa using r.b.card)
  obtain ⟨h, _, _, hc, hl⟩ := r.src_has V
  refine P.maskPrice_decode hp ht _ r.combined_neg _ _ _ _ h (fun _ => 1)
    (fun l => D l.2 (fun i => P.map (r.lines l i))) ?_ ?_
  · intro _ _ k
    simp only [hc k, hl k]
  · intro l j
    have hj := hD (r.out l) (fun i => P.map (l i).2) j
    split_ifs at hj ⊢ <;> simpa [lines, Box.line] using hj
omit [Finite L] [Nonempty L] [Mask.Law] ht in
private lemma combined_read (i) :
    ((r.src V).maskBose r.original
      (fun j => r.originalSignal j ∘ Prod.fst)).Read
      (Signal.C (r.combinedSignal i ∘ Prod.fst)) (r.combined i).profile := by
  have h := (r.src V).applied_maskBose r.original
    (fun j => r.originalSignal j ∘ Prod.fst)
  rcases i with ⟨k, i|i⟩
  · exact (h (k, i)).read
  · obtain ⟨_, hn, hp, _, hl⟩ := r.src_has V
    refine i.2.2.read_catalyst (s := r.s) (h (k, i)) (fun l => (l.2 : R))
      (z := fun l => (l.1 k).2) (hn.comp _) (hp.comp _) ?_
    intro x y h
    have hh := congrArg (fun a => ((a k : r.b.Z') : R)) (hl h)
    simpa [originalSignal, i.2.1, lines, out, Box.line] using hh
private lemma full_le :
    r.fullPrice P t V ≤ r.rawPrice P t (r.src V) :=
  P.maskPrice_le_of_read ht _ r.combined_neg _ r.original_neg _ (r.combined_read V)
include hp hi
lemma amplify :
    r.b.B * (r.S.price (V ⊔ View.copy r.s r.w) P t + r.catalystPrice P t) ≤
      r.b.B * r.S.price V P t + (2 * |r.d| + ‖r.s‖) * log r.b.C.card +
      r.b.B * (‖r.s‖ * log r.b.Z'.card) := by
  rw [← r.finalPrice_eq P V ht]
  exact (r.interpolate P V hp hi ht).trans
    ((r.full_le P V ht).trans (r.rawPrice_src P V hp ht))
end Lane
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Final ===
section
open OAI.NumberTheory.Transcendence.Tensor NumberField Filter Real
open scoped Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
private lemma bar_error {f g : ℝ → ℝ} {a b c : ℝ}
    (hf : Tendsto f barFilter (𝓝 a))
    (hg : Tendsto g barFilter (𝓝 b))
    (h : ∀ t : ℝ, 0 < t → f t ≤ g t + c / t) : a ≤ b := by
  have h0 : Tendsto (fun t => c / t) barFilter (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.mono_left barFilter_le)
  simpa using le_of_tendsto_of_tendsto hf (hg.add h0)
    (barFilter_pos.mono h)
variable {A L : Type} [Field A]
variable [Mask.Law]
private lemma lows_le [Sensors.Law] [Finite L] [Nonempty L]
    {K : Type} [Field K] [NumberField K]
    {Q : DigitPrime K} {P : Pricing (𝓞 K) A} {J : ColdPrice (ZMod Q.q)}
    (h : IsReduction P Q.res J) (V : View Plane L)
    {ι : Type} [Fintype ι] (lows : ι → Low Q L) (S : Sensors (𝓞 K) L)
    (hc : ∀ i, S.Covers (lows i).x Q.q (lows i).v) :
    J.center (V.withLows lows) ≤ S.bar V P := by
  let P' := J.pricing.comp Q.res
  calc
    _ ≤ S.bar (V.withLows lows) P' := by
      refine ge_of_tendsto (Sensors.Law.tendsto ..) ?_
      exact barFilter_pos.mono fun _ ht => P'.center_le_maskPrice ht _ S.neg _
    _ ≤ S.bar V P' + ∑ _i : ι, 0 := by
      apply View.price_join_le_add (fun W => S.bar W P')
      intro W _ i
      have hr : Reach Q.q (lows i).v S.masks S.z (lows i).x := by
        filter_upwards [hc i] with s hs
        obtain ⟨n, t, ⟨k, hk, rfl⟩, ht⟩ := hs
        refine ⟨n, k, hk, fun p hp => ?_⟩
        simpa [Sensors.masks, hp] using ht
      obtain ⟨c, hc⟩ := Reach.copy hr (lows i).v_pos Q.res J S.neg W
      rw [add_zero]
      exact bar_error (Sensors.Law.tendsto ..) (Sensors.Law.tendsto ..) hc
    _ ≤ S.bar V P := by
      rw [Finset.sum_const_zero, add_zero]
      exact le_of_tendsto_of_tendsto (Sensors.Law.tendsto ..) (Sensors.Law.tendsto ..)
        (barFilter_pos.mono fun _ ht => h.maskPrice ht V S.neg _)
namespace Lane
variable {R : Type} [CommRing R] {P : Pricing R A} (r : Lane R L)
    {q : ℕ} [Fact q.Prime] {ρ : R →+* ZMod q} {J : ColdPrice (ZMod q)}
    (h : IsReduction P ρ J) (hz : Function.Injective (fun z : r.b.Z => ρ z))
    (hs : r.s = finalSite)
    (hc : r.S.CoversSmall (fun l => (r.w l : R)) q (1 / 100) r.d)
include h hz hs hc
private lemma catalyst_lower :
    ∃ c : ℝ, ∀ t : ℝ, 0 < t →
      ‖r.s‖ * log r.b.Z.card ≤ r.catalystPrice P t + c / t := by
  let z : r.b.Z → R := Subtype.val
  have hr : Reach q (1 / 100) r.catalyst (fun _ => z) z := by
    filter_upwards [hc] with s hc
    obtain ⟨n, u, ⟨k, hk, rfl⟩, hm, hw⟩ := hc
    refine ⟨n, ⟨k, hk, hm⟩, rfl, fun p hp => ?_⟩
    rw [catalyst, Tent.catalyst, Mask.profile_cap]
    simpa [hs, finalSite, real_inner_smul_left, hp] using hw
  obtain ⟨c, he⟩ := Reach.copy hr (by norm_num) ρ J r.catalyst_neg ⊥
  refine ⟨c, fun t ht => ?_⟩
  let P' := J.pricing.comp ρ
  calc
    _ = P'.price.center (⊥ ⊔ View.copy finalSite (ρ ∘ z)) := by
      rw [hs, bot_sup_eq, View.copy_injective _ (ρ ∘ z) hz, Price.center_atom]
      simp
    _ ≤ _ := ((P'.center_le_maskPrice ht _ r.catalyst_neg _).trans (he t ht)).trans
      (add_le_add_left (h.maskPrice ht _ r.catalyst_neg _) _)
private lemma copy_le [Sensors.Law] [Finite L] [Nonempty L]
    (hp : ∀ x, P.v x ≤ 1) (hi : Function.Injective P.map)
    (V : View Plane L) (δ : ℝ)
    (hC : log r.b.C.card ≤ r.b.B * δ)
    (hZ : log r.b.Z'.card ≤ log r.b.Z.card + δ) :
    r.S.bar (V ⊔ View.copy r.s r.w) P ≤
      r.S.bar V P + (2 * |r.d| + 2 * ‖r.s‖) * δ := by
  obtain ⟨c, he⟩ := r.catalyst_lower h hz hs hc
  refine bar_error (c := c) (Sensors.Law.tendsto ..)
    ((Sensors.Law.tendsto ..).add_const _) ?_
  intro t ht
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < r.b.B by exact_mod_cast r.b.pos)
  linear_combination
    amplify r P V hp hi ht +
    (2 * |r.d| + ‖r.s‖) * hC +
    (r.b.B : ℝ) * ‖r.s‖ * hZ +
    (r.b.B : ℝ) * he t ht
end Lane
theorem law [Sensors.Law] : Law := by
  constructor
  intro K _ _ w d ε hw _ hε
  let C := 2 * |d| + 2 * ‖finalSite‖
  have hs : 0 < ‖finalSite‖ := by norm_num [finalSite, norm_smul]
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [exists_box K w hw (ε / C) (by positivity)] with m hm
  obtain ⟨b, hb, hz, hlogC, hlogZ⟩ := hm
  intro A' _ H i Q J hQ p hp ρ J' hρ hm E ι _ _ _ n V lows z S hlows hc hw
  have hz' := hz p hp.out.pos hm ρ
  let r (j : Fin n) : Lane (𝓞 K) E :=
    ⟨S, b, (fun e => ⟨z j e, hb _ (hw j e)⟩), finalSite, d⟩
  let u (j : Fin n) := View.copy finalSite (r j).w
  have hj : View.copy finalSite (fun e j => z j e) = View.join u := by
    apply View.ext; intro _ _ _
    simp [u, r, funext_iff]
    exact forall_comm
  rw [View.withFinal, View.withLows_sup, hj]
  refine (lows_le hQ (V ⊔ View.join u) lows S hlows).trans ?_
  rw [show (n : ℝ) * ε = ∑ _ : Fin n, ε from by simp]
  apply View.price_join_le_add (fun W => S.bar W (H.global i))
  intro W _ j
  rw [← mul_div_cancel₀ ε hC.ne']
  exact (r j).copy_le hρ hz' rfl (hc j) trivAV_le_one
    (i.injective.comp (IsFractionRing.injective (𝓞 K) K)) W _ hlogC hlogZ
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Width ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma width_eq_angular {s : Finset Plane} (hs : s.Nonempty) :
    Flat.width s = ∫ x, s.sup' hs (fun v => ⟪v, x⟫) ∂angular := by
  rw [Flat.Cap.width_eq]
  simp only [Flat.Cap.support, dif_pos hs]
  refine gaussian_mul_integral_eq_angular
    (Continuous.finset_sup'_apply hs (fun _ _ => continuous_const.inner continuous_id)).measurable
    fun t ht x => ?_
  simp only [real_inner_smul_right]
  exact (Finset.apply_sup'_eq_sup'_comp hs (t * ·) (fun a b => mul_max_of_nonneg _ _ ht.le)
    (f := fun v => ⟪v, x⟫)).symm
lemma integral_posPart_inner_angular (v : Plane) :
    ∫ x, max ⟪v, x⟫ 0 ∂angular = ‖v‖ := by
  classical
  have h := width_eq_angular (s := {v, 0}) (Finset.insert_nonempty _ _)
  rw [Flat.Cap.width_pair] at h
  simpa [Finset.sup'_insert (Finset.singleton_nonempty _)] using h.symm
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Accounts ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
open MeasureTheory Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
private def excess (C : Cell) (u : ℝ) (P : Plane) : ℝ :=
  max (u * P 0 - C.support P) 0
private def mass (C : Cell) (u : ℝ) : ℝ :=
  ∫ P, excess C u P ∂angular
section
variable (C : Cell) (u : ℝ)
private lemma excess_nonneg (P : Plane) : 0 ≤ excess C u P :=
  le_max_right _ _
private lemma excess_homog (s : ℝ) (hs : 0 < s) (P : Plane) :
    excess C u (s • P) = s * excess C u P := by
  rw [excess, excess, PiLp.smul_apply, smul_eq_mul, C.homog_support s hs.le,
    mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_left_comm u]
private lemma excess_continuous : Continuous (excess C u) := by
  unfold excess; fun_prop
private lemma mass_nonneg : 0 ≤ mass C u :=
  integral_nonneg (excess_nonneg C u)
private lemma mass_zero : mass C 0 = 0 := by
  have : excess C 0 = fun _ => 0 := by
    ext P
    rw [excess, zero_mul]
    exact max_eq_right (sub_nonpos.mpr (C.support_nonneg_apply P))
  rw [mass, this, integral_zero]
private lemma mass_add {c : ℝ} (hc : 0 ≤ c) :
    mass C (u + c) ≤ mass C u + c := by
  have hi v := (excess_continuous C v).integrable_angular
  have hf : Integrable (fun P : Plane => c * max (P 0) 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  calc
    _ ≤ ∫ P, excess C u P + c * max (P 0) 0 ∂angular := by
      refine integral_mono (hi _) ((hi u).add hf) (fun P => ?_)
      rw [excess, add_mul, add_sub_right_comm]
      exact max_le (add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hc))
        (add_nonneg (excess_nonneg ..) (mul_nonneg hc (le_max_right _ _)))
    _ = _ := by
      have hz : ∫ P : Plane, max (P 0) 0 ∂angular = 1 := by
        simpa using integral_posPart_inner_angular axis
      rw [integral_add (hi u) hf, integral_const_mul, hz, mul_one, mass]
private lemma mass_le (hu : 0 ≤ u) : mass C u ≤ u := by
  simpa only [zero_add, mass_zero] using mass_add C 0 hu
end
variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {E : Type} (r : Resolution) (a : Low Q E)
variable {B b : ℝ}
private lemma length_add_nonneg (hB : 0 ≤ B) :
    0 ≤ log Q.q + B * (8 * r.η) := by
  refine add_nonneg (log_nonneg ?_) ?_
  · exact_mod_cast Q.prime_q.one_lt.le
  · have := r.pos; positivity
private lemma allowance {u : ℝ} (hu : 0 ≤ u) (hcard : a.S.card ≤ B) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ Integrable g radial ∧
      (∫ P, g P ∂radial) ≤ (log Q.q + B * (8 * r.η)) * mass a.cell u ∧
      ∀ (j : r.Index a.S) (P : Plane), 0 ≤ (r.tent a.v_pos j).W (P 0) →
        u * P 0 - a.cell.support P ≤ g P := by
  have hz : ∀ P : Plane, P 0 ≤ 0 → excess a.cell u P = 0 :=
    fun P h => max_eq_right (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hu h).trans (a.cell.support_nonneg_apply P)))
  obtain ⟨g, hg, hi, he, h⟩ := r.widen a.S a.v_pos (excess_continuous ..) (excess_homog _ _)
    (excess_nonneg _ _) hz
  refine ⟨g, hg, hi, ?_, fun j P hp => (le_max_left _ _).trans (h j P hp)⟩
  rw [he, a.fundamental.length]
  refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg a.cell u)
  have := r.pos
  gcongr
lemma install (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) (hv : a.v ≤ B) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ Integrable g radial ∧
      (∫ P, g P ∂radial) ≤ a.charge + 1 / B ∧
      ∀ (j : r.Index a.S) (P : Plane),
        (r.tent a.v_pos j).W (P 0) ≤ a.cell.support P + g P := by
  have hη := r.pos
  have hp := a.v_pos
  have hB := ht.bound_pos
  have hu : 0 ≤ (1 + 4 * r.η) * a.v := by positivity
  obtain ⟨g, hg, hi, he, h⟩ := r.allowance a hu hcard
  refine ⟨g, hg, hi, he.trans ?_, ?_⟩
  ·
    have hm : mass a.cell ((1 + 4 * r.η) * a.v) ≤ mass a.cell a.v + 4 * r.η * B := by
      rw [add_mul, one_mul]
      refine (mass_add a.cell a.v (by positivity)).trans ?_
      gcongr
    let D := B * (8 * r.η)
    calc
      _ ≤ (log Q.q + D) * (mass a.cell a.v + 4 * r.η * B) :=
        mul_le_mul_of_nonneg_left hm (r.length_add_nonneg hB.le)
      _ = a.charge + ((log Q.q + D) * (4 * r.η * B) + D * mass a.cell a.v) := by
        change _ = log Q.q * mass a.cell a.v + _
        ring
      _ ≤ _ := add_le_add_right
        ((add_le_add_right (mul_le_mul_of_nonneg_left ((mass_le _ _ hp.le).trans hv)
          (show 0 ≤ D by unfold D; positivity)) _).trans ht.cost_error) _
  · intro j P
    rcases le_total ((r.tent a.v_pos j).W (P 0)) 0 with hz | hz
    · exact hz.trans (add_nonneg (a.cell.support_nonneg_apply P) (hg P))
    · exact (r.ceiling _ j _).trans (sub_le_iff_le_add'.mp (h j P hz))
lemma low_validCut (j : r.Index a.S) :
    (r.tent a.v_pos j).ValidCut (a.s / 2) :=
  r.validCut _ a.s_pos (fun _ => a.s_le) j
private lemma double {j : r.Index a.S} {P : Plane}
    (h : a.cell.support P < (r.tent a.v_pos j).W (P 0)) :
    a.s * a.v ≤ 4 * (2 * a.v * P 0 - a.cell.support P) := by
  have h0 := (a.cell.support_nonneg_apply P).trans_lt h
  have hx := lt_of_not_ge fun hx => h0.not_ge ((r.low_validCut a j).nonpos hx)
  have hp := a.v_pos
  have hp' := (half_pos a.s_pos).trans hx
  have hsup : a.cell.support P ≤ 3 / 2 * a.v * P 0 := by
    refine h.le.trans ((r.ceiling _ j _).trans ?_)
    gcongr
    exact r.factor_le
  linarith only [hsup, mul_le_mul_of_nonneg_left hx.le hp.le]
lemma lower (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) {α : ℝ} (hα : 0 ≤ α) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ Integrable g radial ∧
      (∫ P, g P ∂radial) ≤ α * b ^ 2 * a.budget ∧
      ∀ (j : r.Index a.S) (P : Plane),
        (r.tent a.v_pos j).W (P 0) ≤ max (a.cell.support P)
          (((r.tent a.v_pos j).lower (α * (a.h + 3 * b))).W (P 0)) + g P := by
  have hv := a.v_pos
  have hs := a.s_pos
  have hh := a.h_nonneg
  have hb : 0 ≤ b := by linarith only [ht.large]
  let δ := α * (a.h + 3 * b)
  let w := δ * 4 / (a.s * a.v)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  obtain ⟨f, hf, hi, he, h⟩ := r.allowance a (show 0 ≤ 2 * a.v by positivity) hcard
  have hn (P) := mul_nonneg hw (hf P)
  refine ⟨fun P => w * f P, hn, hi.const_mul w, ?_, ?_⟩
  ·
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left he hw).trans ?_
    let M := mass a.cell (2 * a.v)
    let L := log Q.q + B * (8 * r.η)
    have hM : 0 ≤ M := mass_nonneg ..
    have hL : 0 ≤ L := r.length_add_nonneg ht.bound_pos.le
    have hh' : a.h + 3 * b ≤ 3 * b * (1 + a.h) := by nlinarith only [ht.large, hh]
    calc
      _ ≤ (α * (3 * b * (1 + a.h)) * 4 / (a.s * a.v)) * (L * M) := by
        change (_ * _ * 4 / _) * (L * M) ≤ _
        gcongr
      _ = α * (b * (L * 12)) * a.budget := by
        change _ = _ * ((1 + a.h) / a.s * (M / a.v))
        ring
      _ ≤ _ := by
        rw [sq]
        have := a.budget_nonneg
        gcongr
        exact ht.length
  · intro j P
    rcases lt_or_ge (a.cell.support P) ((r.tent a.v_pos j).W (P 0)) with hsup | hsup
    · have hd : a.s * a.v ≤ 4 * f P :=
        (r.double a hsup).trans (mul_le_mul_of_nonneg_left
          (h j P ((a.cell.support_nonneg_apply P).trans hsup.le)) (by norm_num))
      refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
      rw [Tent.W_lower, max_eq_left hδ]
      rw [← sub_le_iff_le_add', sub_sub_cancel]
      change δ ≤ δ * 4 / (a.s * a.v) * f P
      rw [div_mul_eq_mul_div, mul_assoc]
      exact (le_div_iff₀ (mul_pos hs hv)).mpr (mul_le_mul_of_nonneg_left hd hδ)
    · exact le_add_of_le_of_nonneg (hsup.trans (le_max_left _ _)) (hn P)
lemma entropy (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) (hs : a.s⁻¹ ≤ B) :
    4 * (∑ _ : r.Index a.S, exp (-(3 * b)) / (a.s / 2)) ≤ 1 / B := by
  have hc : Fintype.card (r.Index a.S) ≤ log Q.q / r.η ^ 2 + B := by
    rw [← a.fundamental.length]
    exact (r.index_card_le a.S).trans (add_le_add_right hcard _)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    div_eq_mul_inv, inv_div, div_eq_mul_inv, ← mul_assoc]
  refine le_trans ?_ ht.entropy
  have := a.s_pos
  have : 0 ≤ log Q.q / r.η ^ 2 + B := (Nat.cast_nonneg _).trans hc
  gcongr
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Expense ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open MeasureTheory Real NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace Sensors
open Filter
variable [Mask.Law] [Sensors.Law]
variable {R L A : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
private lemma bar_empty (V : View Plane L) (P : Pricing R A) :
    empty.bar V P = P.price.center V := by
  have : IsEmpty (empty (R := R) (L := L)).I := inferInstanceAs (IsEmpty Empty)
  refine tendsto_nhds_unique (Law.tendsto _ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [barFilter_pos] with t ht
  exact (P.maskPrice_empty ht V _ _).symm
private lemma grouped
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A)
    {ι : Type} [Fintype ι] (x : ι → L → R) (g : ι → Plane → ℝ)
    (hn : ∀ i X, 0 ≤ g i X) (hi : ∀ i, Integrable (g i) radial)
    (h : ∀ j, ∃ f, (T.bose V).Read (Signal.C (S.z j)) f ∧
      ((∀ X : Plane, (S.tent j).W (X 0) ≤ f X) ∨
        ∃ i, S.z j = x i ∧ ∀ X : Plane, (S.tent j).W (X 0) ≤ f X + g i X)) :
    S.bar V P ≤ T.bar V P + ∑ i, ∫ X, g i X ∂radial := by
  refine le_of_tendsto_of_tendsto (Law.tendsto _ _ _) ((Law.tendsto _ _ _).add_const _) ?_
  filter_upwards [barFilter_pos] with t ht
  suffices S.price V P t ≤ T.price V P t + ∑ i, ∫ X, g i X ∂OAI.NumberTheory.ExtendedRiemannHypothesis.bose t from
    this.trans (add_le_add_right (Finset.sum_le_sum fun i _ =>
      integral_mono_measure (bose_le_radial t) (.of_forall (hn i)) (hi i)) _)
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, price, price, P.coe_maskPrice ht _ S.neg,
    P.coe_maskPrice ht _ T.neg]
  refine Bose.normPress_le_budget _ _ ht _ _ _ _ _ (fun i => Signal.C (x i))
    (fun i => (hi i).mono_measure (bose_le_radial t)) hn ?_
  intro j
  rw [Signal.rename_C]
  obtain ⟨f, hf, h⟩ := h j
  have h₀ : (T.bose V).Read (Signal.C (S.z j)) 0 := by
    rw [← Pair.pl_zero]
    exact .tap (.center _)
  refine ⟨_, hf.sup h₀, (S.neg j).trans_le (le_max_right _ _), ?_⟩
  rcases h with h | ⟨i, he, h⟩
  · exact .inl fun X =>
      ((S.tent j).mask_profile X).le.trans ((h X).trans (le_max_left _ _))
  · exact .inr ⟨i, congrArg _ he, fun X => ((S.tent j).mask_profile X).le.trans
      ((h X).trans (add_le_add_left (le_max_left _ _) _))⟩
end Sensors
namespace LowSensors.Resolution
variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {E ι : Type} [Fintype ι]
variable {r : Resolution} {b B M : ℝ} {n : ℕ}
variable {V : View Plane E} {lows : ι → Low Q E}
variable (ht : r.Tuned (log Q.q) B b) (hok : LowOK V n lows M B)
include hok
private lemma read_support [Finite E] (S : Sensors (𝓞 K) E) (i : ι) :
    (S.bose V).Read (Signal.C (lows i).x) (lows i).cell.support :=
  Bose.Read.sup' _ (fun _ hx => .tap (.holds
    (hok.holds i _ ((lows i).cell.vertices_subset hx))))
include ht
private lemma error : ∑ _ : ι, (1 / B) ≤ n := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  exact (div_le_iff₀ ht.bound_pos).mpr hok.card
private lemma entropy_sum :
    4 * ∑ ij : (r.sensors lows).I, exp (-(3 * b)) / ((lows ij.1).s / 2) ≤ n := by
  change 4 * (∑ ij : Σ i, r.Index (lows i).S, _) ≤ _
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ =>
    r.entropy _ ht (hok.card_S_le i) (hok.inv_s_le i)).trans (error ht hok)
variable [Mask.Law] [Sensors.Law] [Finite E] [Nonempty E] {A : Type} [Field A]
variable (P : Pricing (𝓞 K) A)
lemma cost :
    (r.sensors lows).bar V P ≤ P.price.center V + charge lows + n := by
  choose g hn hi hc hg using fun i =>
    r.install _ ht (hok.card_S_le i) (hok.v_le i)
  refine (Sensors.grouped _ .empty _ _ (fun i => (lows i).x) g hn hi ?_).trans ?_
  · intro j
    exact ⟨_, read_support hok _ j.1, Or.inr ⟨j.1, rfl, hg _ j.2⟩⟩
  · rw [Sensors.bar_empty, add_assoc]
    refine add_le_add_right ((Finset.sum_le_sum fun i _ => hc i).trans ?_) _
    rw [Finset.sum_add_distrib]
    exact add_le_add_right (error ht hok) _
lemma charged {U : ℝ} (hU : b ^ 2 * (n * M) + n ≤ U) :
    (r.sensors lows).Charged V P U := by
  have hb : 0 ≤ b := by linarith only [ht.large]
  refine ⟨fun j => (lows j.1).h, fun _ => 3 * b, fun j => (lows j.1).s / 2,
    fun j => (lows j.1).h_nonneg, fun _ => by positivity, fun j => (lows j.1).width,
    fun j => r.low_validCut (lows j.1) j.2, ?_⟩
  intro T α hα
  choose g hn hi hc hg using fun i => r.lower _ ht (hok.card_S_le i) hα
  let S := (r.sensors lows).lower (fun j => α * ((lows j.1).h + 3 * b))
  rw [sub_le_iff_le_add']
  refine (Sensors.grouped _ (S ++ T) _ _ (fun i => (lows i).x) g hn hi ?_).trans ?_
  · rintro (j | j)
    · refine ⟨_, (read_support hok _ j.1).sup
        (Sensors.Has.read V ((S.has j).inl T)), Or.inr ⟨j.1, rfl, fun X => ?_⟩⟩
      rw [PL.sup_apply, Tent.mask_profile]
      exact hg _ j.2 X
    · exact ⟨_, Sensors.Has.read V ((T.has j).inr S),
        Or.inl fun X => ((T.tent j).mask_profile X).ge⟩
  · refine add_le_add_right ((Finset.sum_le_sum fun i _ => hc i).trans ?_) _
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ?_) hα
    exact (add_le_add (mul_le_mul_of_nonneg_left hok.budget (sq_nonneg b))
      (entropy_sum ht hok)).trans hU
end LowSensors.Resolution
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Final ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
open Momentum Primes Real Set NumberField IsLocalRing
open OAI.NumberTheory.Transcendence.Tensor (Plane)
private lemma eligible (tr : Transfer.Theorem)
    {K : Type} [Field K] [NumberField K]
    {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
    {E ι : Type} [Finite E] [Fintype ι] {n C : ℕ}
    {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    (ha : Admissible Q s C V lows y)
    {S : Sensors (𝓞 K) E} {ρ : ℝ} (hρ : 0 < ρ)
    (hr : ∀ i, Reaches S (lows i) ρ)
    (h : Gal(K/ℚ)) (j : Fin n) :
    High.Eligible s h⁻¹ V S (h • y j) := by
  intro T hT
  refine ⟨ρ, hρ, ?_⟩
  intro v hf hv x hx hℓ
  let I := Icc (exp (log x - ρ)) (exp (log x + ρ))
  let D := Momentum.s ⁻¹' ((fun μ : ℝ => (μ : EReal)) '' I)
  have hc : IsCompact D :=
    ((isCompact_Icc.image continuous_coe_real_ereal).isClosed.preimage continuous_s).isCompact
  let μ (P : Momentum) := P.s.toReal
  have hs : ∀ P ∈ D, P.s = μ P ∧ 0 < μ P ∧ |log (μ P) - log x| ≤ ρ := by
    rintro P ⟨u, hu, e⟩
    unfold μ
    rw [← e, EReal.toReal_coe]
    exact ⟨rfl, mem_log_Icc.mp hu⟩
  have cμ : ContinuousOn μ D := by
    refine EReal.continuousOn_toReal.comp continuous_s.continuousOn ?_
    rintro P ⟨u, -, e⟩
    rw [← e]
    simp
  let gap := fun P => μ P * (3 / 4)
  have hgap (P) (hP : P ∈ D) : 0 < gap P := mul_pos (hs P hP).2.1 (by norm_num)
  apply Bose.VTag.mono (req := fun f => ∀ P ∈ D, ↑(gap P) < f.eval P)
  · refine tr ((T.map v.toWhole).bose V) (residue v.whole) residue_surjective
      (v.resPrime_dvd_whole hf.1) (v.toWhole ∘ (h • y j)) (le_refl s.m)
      D hc gap (cμ.mul continuousOn_const) hgap ?_
    intro P hP
    obtain ⟨he, hp, hd⟩ := hs P hP
    refine pass ha (fun i => (hr i).mono hT) j hf hv he hp hℓ ?_
    have hn : (v.resPrime.val : ℝ) ≠ 0 := by exact_mod_cast v.resPrime.property.ne_zero
    simpa only [mul_comm x, log_mul hn hp.ne', log_mul hn hx.ne', add_sub_add_left_eq_sub]
      using hd
  · intro f hf' Y hY hd
    have := hf' (of Y) ⟨_, mem_log_Icc.mpr ⟨hY, hd⟩, (of_s Y).symm⟩
    simpa only [PL.eval_of, gap, μ, of_s, EReal.toReal_coe, EReal.coe_le_coe_iff,
      mul_comm (Y 0)] using this.le
private lemma ample {n m b : ℝ} (hn : 0 ≤ n) (hm : 1 ≤ m) (hb : 2 ≤ b) :
    b ^ 2 * (n * (m ^ 2 * b ^ 50)) + n ≤ n * (m ^ 2 * b ^ 60) := by
  have hb' : 1 ≤ b := by linarith
  calc
    _ = n * (m ^ 2 * b ^ 52 + 1) := by ring
    _ ≤ n * (m ^ 2 * b ^ 52 * 2) := by
      rw [mul_two]
      gcongr
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (one_le_pow₀ hb')
    _ ≤ n * (m ^ 2 * b ^ 52 * b ^ 8) := by
      gcongr
      exact hb.trans (le_self_pow₀ hb' (by decide))
    _ = _ := by ring
theorem law [Sensors.Law] [Mask.Law] (tr : Transfer.Theorem) : Law := by
  intro K _ _ Q sa C
  filter_upwards [Scale.tendsto_b_real.eventually
    (Resolution.eventually_tuned (log Q.q) (sa.J * C))] with s hs
  obtain ⟨r, ht⟩ := hs
  have ht' : r.Tuned (log Q.q) ((s.m : ℝ) ^ C) s.b := by
    rw [s.m_eq, Nat.cast_pow, ← pow_mul]
    exact ht
  intro A _ P E ι _ _ _ n V lows y ha
  have hρ := pow_pos r.pos 2
  exact ⟨r.sensors lows, Resolution.cost ht' ha.low P,
    Resolution.charged ht' ha.low P
      (ample (Nat.cast_nonneg n) (by exact_mod_cast s.m_pos) ht'.large),
    fun i => (r.reaches lows i).covers hρ.le,
    eligible tr ha hρ (r.reaches lows)⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
end


section
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R1_H1_R2_H3_R1.H4 := by
  intro hMask hSens hGain
  haveI := hMask
  haveI := hSens
  haveI := hGain
  exact ⟨fun hTr => LowSensors.law hTr, High.law, Extraction.law⟩
end
