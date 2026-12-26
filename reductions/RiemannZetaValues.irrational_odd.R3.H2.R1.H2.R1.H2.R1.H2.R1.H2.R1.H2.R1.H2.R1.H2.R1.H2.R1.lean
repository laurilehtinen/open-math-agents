import OMAReductions.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0a7d702,
path lean/OAI/NumberTheory/Transcendence/MixedTate, license Apache-2.0) with a brief bridge to FormalConjectures.Wikipedia.RiemannZetaValues.
This closed atomic reduction tree partitions the 649-module (~6.9 MB stripped)
proof of `RiemannZetaValues.irrational_odd` into 19 reductions and 20 leaf proofs,
each <= 460 KB and <= 290 local definitions per reduction.
(All `set_option`, `attribute`, `notation`, `scl`/`GenericPoint`, and
disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Proof ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
open Mobile Filter
open Real (exp log)
public structure Ladder (c : Config) : Prop where
  hs : 1000 ≤ (c.s:ℝ)
  hg : 2 ≤ c.goodPrec
public def root (s : ℕ) := Real.sqrt (Real.sqrt s)
public def rung (s a : ℕ) := exp ((root s)^a)
namespace Ladder
variable {c : Config}
public def E (_l : Ladder c) := rung c.s
variable (l : Ladder c)
theorem four (a : ℕ) : l.E (4*a) = exp ((c.s:ℝ)^a) := by
  rw [E, rung, pow_mul]
  have : (root c.s)^4 = (c.s:ℝ) := by
    rw [root, show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [this]
include l
theorem g_one : 1 ≤ c.goodPrec := one_le_two.trans l.hg
theorem g_pos : 0 < c.goodPrec := zero_lt_one.trans_le l.g_one
theorem exp_s : exp c.s = l.E 4 := by simpa using (l.four 1).symm
theorem big : 2 ≤ root c.s := by
  refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ((le_trans ?_ l.hs)))
  norm_num
theorem pos (i) : 0 < l.E i := Real.exp_pos _
theorem mono : Monotone l.E := fun _ _ hij =>
  Real.exp_le_exp.mpr (pow_le_pow_right₀ (one_le_two.trans l.big) hij)
theorem two_le (i) : 2 ≤ l.E i := by
  refine le_trans ?_ (l.mono (Nat.zero_le i))
  simpa [E,rung,one_add_one_eq_two] using Real.add_one_le_exp (1:ℝ)
theorem one_le (i) : 1 ≤ l.E i := one_le_two.trans (l.two_le i)
theorem sq (i) : l.E i * l.E i ≤ l.E (i+1) := by
  simp only [E, rung, ← Real.exp_add, pow_succ, Real.exp_le_exp, ← mul_two]
  exact mul_le_mul_of_nonneg_left l.big (pow_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans l.big) _)
variable {i j : ℕ} {x y : ℝ}
theorem prod : l.E i * l.E j ≤ l.E (max i j + 1) :=
  (mul_le_mul (l.mono (le_max_left i j)) (l.mono (le_max_right i j)) (l.pos j).le
    (l.pos _).le).trans (l.sq _)
theorem sum : l.E i + l.E j ≤ l.E (max i j + 1) := by
  refine (add_le_add (l.mono (le_max_left i j)) (l.mono (le_max_right i j))).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (l.two_le _) (l.pos _).le).trans (l.sq _)
public structure Tiny (l : Ladder c) (i : ℕ) (x : ℝ) : Prop where
  nn : 0 ≤ x
  bound : x ≤ l.E i
public structure Cost (l : Ladder c) (i : ℕ) (x : ℝ) : Prop where
  bound : x ≤ l.E i * c.goodPrec
theorem e (i) : l.Tiny i (l.E i) := ⟨(l.pos i).le, le_rfl⟩
theorem s : l.Tiny 4 c.s :=
  ⟨by positivity, ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans l.exp_s.le⟩
theorem ofSmall (hn : 0 ≤ x) (hx : x ≤ c.s) : l.Tiny 4 x := ⟨hn, hx.trans l.s.bound⟩
theorem const (x : ℝ) (hn : 0 ≤ x := by norm_num) (hx : x ≤ 1000 := by norm_num) :
    l.Tiny 4 x := l.ofSmall hn (hx.trans l.hs)
theorem eg (i) : l.Cost i (l.E i * c.goodPrec) := ⟨le_rfl⟩
theorem g : l.Cost 4 c.goodPrec := ⟨le_mul_of_one_le_left l.g_pos.le (l.one_le _)⟩
variable {l}
theorem Tiny.add (a : l.Tiny i x) (b : l.Tiny j y) : l.Tiny (max i j + 1) (x+y) :=
  ⟨add_nonneg a.nn b.nn, (add_le_add a.bound b.bound).trans l.sum⟩
theorem Tiny.mul (a : l.Tiny i x) (b : l.Tiny j y) : l.Tiny (max i j + 1) (x*y) :=
  ⟨mul_nonneg a.nn b.nn, (mul_le_mul a.bound b.bound b.nn (l.pos _).le).trans l.prod⟩
theorem Tiny.le (a : l.Tiny i x) (j) (h : i ≤ j) : x ≤ l.E j := a.bound.trans (l.mono h)
theorem Tiny.cost (a : l.Tiny i x) : l.Cost i x :=
  ⟨a.bound.trans (le_mul_of_one_le_right (l.pos _).le l.g_one)⟩
theorem Tiny.times (a : l.Tiny i x) (b : l.Cost j y) : l.Cost (max i j + 1) (x*y) := by
  refine ⟨(mul_le_mul_of_nonneg_left b.bound a.nn).trans ?_⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ l.g_pos.le
  exact (mul_le_mul_of_nonneg_right a.bound (l.pos _).le).trans l.prod
theorem Cost.add (a : l.Cost i x) (b : l.Cost j y) : l.Cost (max i j + 1) (x+y) := by
  refine ⟨(add_le_add a.bound b.bound).trans ?_⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right l.sum l.g_pos.le
theorem Cost.up (a : l.Cost i x) (j) (h : i ≤ j) : l.Cost j x :=
  ⟨a.bound.trans (mul_le_mul_of_nonneg_right (l.mono h) l.g_pos.le)⟩
theorem Cost.le (a : l.Cost i x) (j) (h : i ≤ j) : x ≤ l.E j * c.goodPrec :=
  (a.up j h).bound
theorem Cost.ceil (a : l.Cost i x) (hx : 0 ≤ x) : l.Cost (i+1) (⌈x⌉₊:ℝ) := by
  have h : l.Cost i 1 := (show l.Tiny i 1 from ⟨zero_le_one, l.one_le _⟩).cost
  exact ⟨(Nat.ceil_lt_add_one hx).le.trans ((a.add h).le _ (by omega))⟩
variable (l)
public def m (_l : Ladder c) : ℕ := ⌈c.goodPrec⌉₊
public def t (i : ℕ) : ℕ := ⌈l.E i * c.goodPrec⌉₊
theorem m_cost : l.Cost 5 l.m := l.g.ceil l.g_pos.le
theorem t_cost (i) : l.Cost (i+1) (l.t i) :=
  (l.eg i).ceil (mul_nonneg (l.pos i).le l.g_pos.le)
theorem le_t (i) : l.E i * c.goodPrec ≤ l.t i := Nat.le_ceil _
theorem t_pos (i) : 0 < l.t i := Nat.ceil_pos.mpr (mul_pos (l.pos _) l.g_pos)
theorem le_m : c.goodPrec ≤ l.m := Nat.le_ceil _
theorem m_ge : 2 ≤ (l.m:ℝ) := l.hg.trans l.le_m
end Ladder
public structure Average (d L₀ : ℕ) : Prop where
  ok (L n : ℕ) : L₀ ≤ L → L ≤ n →
    Nonempty (Fourier.Averager L (d*n/L) (Real.exp (-(n:ℝ)/2)))
namespace Ladder
variable {c : Config} (l : Ladder c)
public def N := l.t 180
public def len := ⌈c.goodPrec / l.E 240⌉₊
public def cover (d : ℕ) : Cover where
  len := l.len
  freq := d*l.N/l.len
  prec := (l.N:ℝ)/2
  width := ⌈l.E 400⌉₊
  rank := (l.E 220)⁻¹
theorem ceil_two {x : ℝ} (h : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  rw [two_mul]
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (add_le_add le_rfl h)
theorem len_le : (l.len:ℝ) ≤ l.m :=
  Nat.cast_le.mpr (Nat.ceil_mono (div_le_self l.g_pos.le (l.one_le _)))
theorem freq_le (d : ℕ) :
    ((l.cover d).freq:ℝ) ≤ d * l.E 181 * l.E 240 := by
  let f := (l.cover d).freq
  have h : (f:ℝ) * l.len ≤ d*l.N := by exact_mod_cast Nat.div_mul_le_self (d*l.N) l.len
  have g : (f:ℝ) * (c.goodPrec / l.E 240) ≤ d * (l.E 181 * c.goodPrec) :=
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg f)).trans
      (h.trans (mul_le_mul_of_nonneg_left (l.t_cost 180).bound (Nat.cast_nonneg d)))
  rw [← mul_div_assoc, div_le_iff₀ (l.pos _), ← mul_assoc,
    mul_right_comm (d * l.E 181) c.goodPrec] at g
  exact le_of_mul_le_mul_right g l.g_pos
theorem cover_valid (I : Type) [Fintype I] {d L₀ : ℕ} (ha : Average d L₀)
    (hI : l.Tiny 4 (Fintype.card I)) (hd : (d:ℝ) ≤ c.s)
    (hn : l.E 1000 ≤ c.n)
    (hL : (L₀ + 1:ℝ) * l.E 240 ≤ c.goodPrec) :
    (l.cover d).Valid I c l.m := by
  have hl : (L₀ + 1:ℝ) ≤ c.goodPrec / l.E 240 := (le_div_iff₀ (l.pos _)).mpr hL
  have w : ((l.cover d).width:ℝ) ≤ l.E 440 :=
    (ceil_two (l.one_le 400)).trans (((l.const 2).mul (l.e 400)).le _ (by decide))
  refine ⟨?_, l.len_le, Nat.ceil_pos.mpr (l.pos _), w.trans (l.four 110).le,
    Nat.cast_le.mp (w.trans ((l.mono (by decide : 440 ≤ 1000)).trans hn)), ?_, ?_, ?_⟩
  · have h₀ : L₀ ≤ l.len := Nat.cast_le.mp
      ((le_add_of_nonneg_right zero_le_one).trans (hl.trans (Nat.le_ceil _)))
    have hN : l.len ≤ l.N :=
      Nat.cast_le.mp (l.len_le.trans ((l.m_cost.le 180 (by decide)).trans (l.le_t _)))
    simpa [cover, neg_div] using ha.ok _ _ h₀ hN
  · have h := ceil_two ((le_add_of_nonneg_left (Nat.cast_nonneg L₀)).trans hl)
    apply (le_inv_mul_iff₀ (l.pos 220)).mpr
    calc
      _ ≤ l.E 220 * (4 * (2 * (c.goodPrec / l.E 240))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (l.pos _).le
      _ = l.E 220 * 8 * (c.goodPrec / l.E 240) := by ring
      _ ≤ l.E 240 * (c.goodPrec / l.E 240) :=
        mul_le_mul_of_nonneg_right (((l.e 220).mul (l.const 8)).le _ (by decide))
          (div_nonneg l.g_pos.le (l.pos _).le)
      _ ≤ _ := by rw [mul_div_cancel₀ _ (l.pos 240).ne']; exact l.le_m
  · apply (le_inv_mul_iff₀ (l.pos 220)).mpr
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (l.freq_le d) (by norm_num : (0:ℝ) ≤ 12)) (l.pos 220).le
    have t := ((l.ofSmall (Nat.cast_nonneg _) hd).mul (l.e 181)).mul (l.e 240)
    exact h.trans ((((l.e 220).mul ((l.const 12).mul t)).le 400 (by decide)).trans (Nat.le_ceil _))
  · apply (mul_inv_le_iff₀ (l.pos 220)).mpr
    rw [Config.rankRatio, Real.exp_neg, ← l.four, le_inv_mul_iff₀ (l.pos _)]
    exact ((l.e 200).mul hI).le _ (by decide)
end Ladder
variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {c : Config} {K : IntermediateField ℚ ℂ} (A : AffRep I B) (L : LogData K I)
namespace Ladder
variable (l : Ladder c)
public structure Inputs [NeZero c.n] (l : Ladder c) (C : Cover) : Prop where
  valid : c.Valid B
  hI : l.Tiny 4 (Fintype.card I)
  cover : C.Valid I c l.m
  prec : l.E 160 * c.goodPrec ≤ C.prec
  hn : log c.n ≤ exp c.s
  hk : log c.k ≤ exp c.s
  dim : log (Fintype.card (Pos I c.n l.m × Joint B c)) ≤ l.m
  eval (i : I) : (flow A c i).evalCost ≤ exp l.m
theorem cover_prec (d : ℕ) : l.E 160 * c.goodPrec ≤ (l.cover d).prec := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [mul_comm _ 2]
  exact (((l.const 2).times (l.eg 160)).le 180 (by decide)).trans (l.le_t 180)
public def H (i : ℕ) := l.E (i+24) * c.goodPrec
public def model (l : Ladder c) (d i : ℕ) : Model A L c l.m := ⟨l.t i, d, l.H i⟩
public def b (i : ℕ) := 99 * l.E 16 * l.t i
theorem b_cost {i : ℕ} (h : 32 ≤ i) : l.Cost (i+3) (l.b i) :=
  (((l.const 99).mul (l.e 16)).times (l.t_cost i)).up _ (by omega)
theorem step_cost {i : ℕ} (h : 32 ≤ i) : l.Cost (i+25) (c.stepPrec (l.H i)) := by
  rw [Config.stepPrec, ← l.four]
  exact ((l.e 40).times (l.eg (i+24))).up _ (by omega)
theorem step_le :
    c.stepPrec (l.H 32) + 1 + l.t 32 ≤ l.t 80 :=
  let h := ((l.step_cost (le_refl 32)).add (l.const 1).cost).add (l.t_cost 32)
  (h.le 80 (by decide)).trans (l.le_t _)
omit [DecidableEq I] in
theorem loss {i : ℕ} {x : ℝ} (hx : l.Cost i x) (hi : 5 ≤ i) (hI : l.Tiny 4 (Fintype.card I)) :
    l.Cost (i+3) (Thread.loss I x l.m) :=
  (hI.times ((hx.add l.m_cost).add (l.const 2).cost)).up _ (by omega)
variable {A L l} [NeZero c.n] {C : Cover}
omit [DecidableEq B] [NeZero c.n] in
theorem k_pos (v : c.Valid B) : 0 < c.k :=
  Nat.cast_pos.mp ((Real.exp_pos _).trans_le v.k_ge)
theorem Inputs.log_joint_le (e : l.Inputs A C) :
    log (Fintype.card (Joint B c)) ≤ l.E 16 := by
  have hB := l.ofSmall (Nat.cast_nonneg _) (Nat.cast_le.mpr e.valid.b_le)
  have a := ((l.const 200).mul hB).add (l.const 1)
  refine (log_joint B c (k_pos e.valid)).trans ?_
  have hk := e.hk.trans l.exp_s.le
  refine (mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_self (by positivity)) hk)
    (by positivity)).trans ?_
  exact (((l.const 3).mul hB).mul (a.add (l.e 4))).le _ (by decide)
theorem Inputs.certify (e : l.Inputs A C) (hf : Fixed A L c.s)
    {d : ℕ} (hd : Den L d) (hs : (d:ℝ) ≤ c.s) (i : ℕ) (hi : 32 ≤ i) (hi' : i ≤ 80) :
    (l.model A L d i).Criteria C (l.b i) := by
  let M := l.model A L d i
  have mid := ((l.b_cost hi).add ((l.const 3).times (l.t_cost i))).add
    (((l.const 17).add l.s).times l.m_cost)
  have slot : l.Cost (i+12) (M.slotCost (l.b i)) :=
    (l.s.cost.add (mid.add l.m_cost)).up _ (by omega)
  have peel : l.Cost (i+12) (M.peelCost (l.b i)) :=
    ((l.s.times l.m_cost).add mid).up _ (by omega)
  have charge := l.loss slot (by omega) e.hI
  refine ⟨l.m_ge, l.t_pos _, l.g_pos.le, hf, hd, e.cover, e.dim, e.eval, ?_, ?_,
    charge.le (i+24) (by omega), ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) (l.pos _).le) (Nat.cast_nonneg _)
  · rw [← Real.log_le_iff_le_exp (Nat.cast_pos.mpr (M.factor_pos hd.pos))]
    have ht := (l.m_cost.le i (by omega)).trans (l.le_t i)
    have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.pos
    exact log_scale (NeZero.pos c.n) hd.pos (l.one_le 16) (Nat.cast_le.mp ht) (l.t_pos i)
      ((e.hn.trans l.exp_s.le).trans (l.mono (by decide)))
      ((Real.log_le_self hd0.le).trans (hs.trans (l.s.le _ (by decide)))) e.log_joint_le
  · have u := (((l.const 9).mul l.s).times l.m_cost).add ((l.const 13).times l.m_cost)
    have v := l.loss ((l.s.mul (l.const 2)).cost.add l.m_cost) (by decide) e.hI
    have g := ((l.s.cost.add u).add l.m_cost).add (l.g.add v)
    exact (g.le i (by omega)).trans (l.le_t i)
  · have u := ((l.s.add (l.s.mul (l.const 2))).cost.add peel).add l.m_cost
    exact ((u.add ((l.step_cost hi).add charge)).le 160 (by omega)).trans e.prec
  · exact l.g.le (i+24) (by omega)
  · rw [← l.four]
    exact (l.eg (i+24)).le 160 (by omega)
end Ladder
public structure Early (A : AffRep I B) (L : LogData K I) (s d : ℕ) : Prop where
  fixed : Fixed A L s
  den : Den L d
  small : (d:ℝ) ≤ s
omit [DecidableEq I] in
theorem eventually_early :
    ∀ᶠ s : ℕ in atTop, ∃ d, Early A L s d := by
  obtain ⟨d,hd⟩ := exists_den L
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_fixed A L),
    eventually_ge_atTop d] with s hf hs
  exact ⟨d, hf, hd, Nat.cast_le.mpr hs⟩
public def sizeConst (I B : Type) [Fintype I] [Fintype B] [DecidableEq B] (c : Config) : ℝ :=
  ((c.n:ℝ) * (2 * (c.k:ℝ)^1000))^(Fintype.card I) * Fintype.card (Joint B c)
public structure Late (A : AffRep I B) (c : Config) : Prop where
  size : sizeConst I B c * c.ℓ ^ Fintype.card I ≤ exp c.ℓ
  eval (i : I) : (flow A c i).evalCost ≤ exp c.ℓ
open Topology
theorem eventually_poly (a : ℝ) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, a * x ^ n ≤ exp x := by
  have h : Tendsto (fun x : ℝ => a * (x ^ n * exp (-x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul a
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with x hx
  change a * (x ^ n * exp (-x)) ≤ 1 at hx
  rwa [← mul_assoc, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at hx
theorem eventually_late (s k n : ℕ) :
    ∀ᶠ ℓ : ℝ in atTop, Late A {s, k, n, ℓ} := by
  let c : Config := {s, k, n, ℓ := 0}
  have h : ∀ᶠ ℓ : ℝ in atTop, ∀ i, (flow A c i).evalCost ≤ exp ℓ :=
    eventually_all.mpr fun _ => Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h, eventually_poly (sizeConst I B c) (Fintype.card I)] with ℓ he hs
  refine ⟨hs, ?_⟩
  intro i
  exact (evalCost_change A (c := c) i ℓ).le.trans (he i)
variable {A L}
theorem Late.size_le [NeZero c.n] (e : Late A c) (l : Ladder c) :
    (Fintype.card (Pos I c.n l.m × Joint B c):ℝ) ≤ exp c.ℓ := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  push_cast
  have hm : (l.m:ℝ) ≤ 2 * c.goodPrec := Ladder.ceil_two l.g_one
  calc
    _ ≤ ((c.n:ℝ) * (2 * c.goodPrec))^Fintype.card I * Fintype.card (Joint B c) := by gcongr
    _ = sizeConst I B c * c.ℓ ^ Fintype.card I := by
      rw [Config.goodPrec, sizeConst, ← mul_assoc 2, ← mul_assoc (c.n:ℝ), mul_pow _ c.ℓ,
        mul_right_comm]
    _ ≤ _ := e.size
theorem Late.position [NeZero c.n] (e : Late A c) (l : Ladder c) :
    (Fintype.card (Pos I c.n l.m):ℝ) ≤ exp c.ℓ := by
  refine le_trans ?_ (e.size_le l)
  rw [Fintype.card_prod, Nat.cast_mul]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Fintype.card_pos)
theorem Late.dim [NeZero c.n] (e : Late A c) (l : Ladder c) (hm : c.ℓ ≤ l.m) :
    log (Fintype.card (Pos I c.n l.m × Joint B c)) ≤ l.m := by
  have : NeZero l.m := ⟨(Nat.ceil_pos.mpr l.g_pos).ne'⟩
  exact le_trans ((Real.log_le_iff_le_exp (by positivity)).mpr (e.size_le l)) hm
theorem build (v : c.Valid B) (hn : log c.n ≤ exp c.s) (hk : log c.k ≤ exp c.s)
    {d L₀ d₁ d₂ : ℕ} (ha : Average d L₀)
    (e₁ : Early A L c.s d₁) (e₂ : Early A (LogData.zero K I) c.s d₂)
    (hs : 1000 ≤ c.s) (hi : Fintype.card I ≤ c.s) (hd : d ≤ c.s)
    (late : Late A c) (hl : 2 ≤ c.ℓ)
    (hl' : (L₀ + 1:ℝ) * rung c.s 240 ≤ c.ℓ) :
    HasWorlds A L c := by
  have hl0 : 0 ≤ c.ℓ := (by norm_num : (0:ℝ) ≤ 2).trans hl
  have hg : c.ℓ ≤ c.goodPrec :=
    le_mul_of_one_le_left hl0 (one_le_pow₀ (by exact_mod_cast Ladder.k_pos v))
  let l : Ladder c := ⟨by exact_mod_cast hs, hl.trans hg⟩
  have hn' : l.E 1000 ≤ c.n := (l.four 250).le.trans v.n_ge
  have : NeZero c.n := ⟨(Nat.cast_pos.mp ((l.pos _).trans_le hn')).ne'⟩
  have hI := l.ofSmall (Nat.cast_nonneg _) (Nat.cast_le.mpr hi)
  have hm : c.ℓ ≤ l.m := hg.trans l.le_m
  have inp : l.Inputs A (l.cover d) :=
    ⟨v, hI, l.cover_valid I ha hI (Nat.cast_le.mpr hd) hn' (hl'.trans hg), l.cover_prec _,
      hn, hk, late.dim l hm, fun i => (late.eval i).trans (Real.exp_le_exp.mpr hm)⟩
  have src := inp.certify e₁.fixed e₁.den e₁.small 32 le_rfl (by decide)
  have tgt := inp.certify e₂.fixed e₂.den e₂.small 80 (by decide) le_rfl
  exact src.worlds tgt (late.position l) hl0 l.step_le
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
open Filter
theorem Spec.assemblyStep : Spec := by
  intro K I B _ _ _ A L
  classical
  obtain ⟨d,L₀,ha⟩ := Fourier.averaging
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_early A L, eventually_early A (LogData.zero K I),
    eventually_ge_atTop 1000, eventually_ge_atTop (Fintype.card I), eventually_ge_atTop d]
    with s e e' hs hi hd k n hn hk
  obtain ⟨_,e⟩ := e
  obtain ⟨_,e'⟩ := e'
  filter_upwards [eventually_late A s k n, eventually_ge_atTop 2,
    eventually_ge_atTop ((L₀ + 1:ℝ) * rung s 240)] with ℓ late hl hl' c v
  exact build v hn hk ⟨ha⟩ e e' hs hi hd late hl hl'
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Algebra ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open scoped Kronecker
open PolyAction
variable {R K : Type}
lemma ite_hMul {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a a' : A) (b : B) :
    (if p then a else a') * b = if p then a * b else a' * b := by split <;> rfl
lemma hMul_ite {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a : A) (b b' : B) :
    a * (if p then b else b') = if p then a * b else a * b' := by split <;> rfl
section Blocks
variable {I J L S U V W : Type}
public def blk (A : Matrix (I × V) (J × U) R) (i : I) (j : J) : Matrix V U R :=
  A.submatrix (Prod.mk i) (Prod.mk j)
lemma blk_apply (A : Matrix (I × V) (J × U) R) (i j v u) :
    blk A i j v u = A (i,v) (j,u) := rfl
lemma blk_ext {A B : Matrix (I × V) (J × U) R}
    (h : ∀ i j, blk A i j = blk B i j) : A = B := by
  ext ⟨i,v⟩ ⟨j,u⟩
  exact congrFun (congrFun (h i j) v) u
section
variable [Semiring R]
lemma blk_mul [Fintype J] [Fintype V]
    (A : Matrix (I × W) (J × V) R) (B : Matrix (J × V) (L × U) R) (i k) :
    blk (A * B) i k = ∑ j, blk A i j * blk B j k := by
  ext w u
  rw [blk_apply, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl
lemma blk_one [DecidableEq I] [DecidableEq U] (i j : I) :
    blk (1 : Matrix (I × U) (I × U) R) i j = if i = j then 1 else 0 := by
  ext
  by_cases h : i = j <;> simp [blk_apply, Matrix.one_apply, h]
lemma blk_kronecker (A : Matrix I J R) (B : Matrix V U R) (i j) :
    blk (A ⊗ₖ B) i j = A i j • B := rfl
lemma blk_routed [DecidableEq S] (p : Equiv.Perm S)
    (A : S → Matrix V U R) (i j) :
    blk (routed p A) i j = if i = p j then A j else 0 := by
  ext
  by_cases h : i = p j <;> simp [blk_apply, routed, h]
lemma blk_copied [DecidableEq S] (A : Matrix (I × V) (I × U) R) (i j : S × I) :
    blk (copied A) i j = if i.1 = j.1 then blk A i.2 j.2 else 0 := by
  ext
  by_cases h : i.1 = j.1 <;> simp [blk_apply, copied, h]
variable [DecidableEq S]
lemma kron_as_routed (A : Matrix V U R) :
    (1 : Matrix S S R) ⊗ₖ A = routed 1 (fun _ => A) := by
  apply blk_ext; intro i j
  rw [blk_kronecker, blk_routed]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
lemma routed_one [DecidableEq U] :
    routed (1 : Equiv.Perm S) (fun _ => (1 : Matrix U U R)) = 1 := by
  apply blk_ext; intro i j
  rw [blk_routed, blk_one]
  rfl
variable [Fintype S] [Fintype V]
lemma blk_mul_routed
    (A : Matrix (I × W) (S × V) R)
    (p : Equiv.Perm S) (B : S → Matrix V U R) (i j) :
    blk (A * routed p B) i j = blk A i (p j) * B j := by
  simp [blk_mul, blk_routed, hMul_ite]
lemma blk_routed_mul
    (p : Equiv.Perm S) (A : S → Matrix W V R)
    (B : Matrix (S × V) (J × U) R) (i j) :
    blk (routed p A * B) (p i) j = A i * blk B i j := by
  simp [blk_mul, blk_routed, ite_hMul]
lemma routed_mul_routed (p q : Equiv.Perm S)
    (A : S → Matrix W V R) (B : S → Matrix V U R) :
    routed p A * routed q B = routed (p*q) (fun i => A (q i) * B i) := by
  apply blk_ext; intro i j
  simp [blk_mul_routed, blk_routed, ite_hMul]; rfl
end
end Blocks
variable {e : Layout} [CommRing R]
public def point (z : e.B → R) (μ : e.Memory → R) : e.MonIdx → R :=
  evalVec e.deg (Sum.elim z μ)
lemma evalVec_ext {σ I : Type} [Fintype σ] {d : ℕ} [Field K] [Infinite K]
    {A B : Matrix I (Mon σ d) K}
    (h : ∀ x, A *ᵥ evalVec d x = B *ᵥ evalVec d x) : A = B := by
  classical
  apply Matrix.toLin'.injective
  apply LinearMap.ext_on (span_evalVec d)
  rintro _ ⟨x, rfl⟩
  exact h x
lemma point_ext {I : Type} [Field K] [Infinite K] {A B : Matrix I e.MonIdx K}
    (h : ∀ z μ, A *ᵥ point z μ = B *ᵥ point z μ) : A = B := by
  apply evalVec_ext; intro x
  rw [← Sum.elim_comp_inl_inr x]
  exact h _ _
lemma read_point (M : Matrix e.Memory e.B R) (b : e.Memory → R) (z μ) :
    readMat M b *ᵥ point z μ = point z (μ + (M *ᵥ z + b)) := by
  rw [readMat, point, point, affMat_mulVec_evalVec]
  simp [fromBlocks_mulVec, ← Sum.elim_add_add, add_comm, add_left_comm]
lemma write_point (P : Matrix e.B e.B R) (z μ) :
    writeMat P *ᵥ point z μ = point (z + P *ᵥ (μ ∘ Sum.inr)) μ := by
  simp [writeMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec, fromCols_mulVec]
lemma shift_point (b : e.B → R) (z μ) :
    shiftMat b *ᵥ point z μ = point (z + b) μ := by
  simp [shiftMat, point, affMat_mulVec_evalVec, ← Sum.elim_add_add]
lemma regPoint_eq (T : Matrix e.B e.B R) (z μ) :
    registerMat e T *ᵥ point z μ = point (T *ᵥ z) μ := by
  simp [registerMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec]
lemma Machine.scanM_mulVec (m : e.Machine R) (b a) (z : e.B → R) :
    m.scanM b a *ᵥ z = (e.n * z m.r) • m.ctl.speed b a := by
  funext i
  simp [scanM, mulVec, dotProduct, ite_mul]
  ring
lemma Machine.scan_point (m : e.Machine R) (b a s z μ) :
    m.scanMat b a s *ᵥ point z μ =
      point z (μ + (e.n * z m.r + m.scanCarry b a s) • m.ctl.speed b a) := by
  rw [scanMat, read_point, scanM_mulVec, add_smul]
section Map
variable [CommRing K] (φ : R →+* K)
public def Control.map (ctl : e.Control R) : e.Control K where
  speed b a := φ ∘ ctl.speed b a
  pen := ctl.pen.map φ
public def Machine.map (m : e.Machine R) : e.Machine K :=
  { m with η := fun i => φ ∘ m.η i
           move := fun v a => (m.move v a).map φ
           ctl := m.ctl.map φ }
lemma map_routed {S U V : Type} [DecidableEq S] (p) (A : S → Matrix V U R) :
    (routed p A).map φ = routed p (fun s => (A s).map φ) := by
  ext; simp [routed, apply_ite φ]
lemma map_copied {S I U V : Type} [DecidableEq S] (A : Matrix (I × V) (I × U) R) :
    (copied (S := S) A).map φ = copied (A.map φ) := by
  ext; simp [copied, apply_ite φ]
lemma map_shiftMat (b : e.B → R) :
    (shiftMat b).map φ = shiftMat (φ ∘ b) := by
  simp only [shiftMat, map_affMat, Matrix.map_one _ (map_zero φ) (map_one φ)]
  congr 1
  ext (i|i) <;> simp
lemma map_readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    (readMat M b).map φ = readMat (M.map φ) (φ ∘ b) := by
  simp only [readMat, map_affMat, fromBlocks_map, Matrix.map_one _ (map_zero φ) (map_one φ),
    Matrix.map_zero _ (map_zero φ)]
  congr 1
  ext (i|i) <;> simp
lemma map_writeMat (P : Matrix e.B e.B R) :
    (writeMat P).map φ = writeMat (P.map φ) := by
  simp only [writeMat, map_affMat_linear, fromBlocks_map, fromCols_map,
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_zero _ (map_zero φ)]
namespace Machine
variable (m : e.Machine R)
lemma map_scanMat (b a s) :
    (m.scanMat b a s).map φ = (m.map φ).scanMat b a s := by
  rw [scanMat, scanMat, map_readMat]
  congr 1
  · ext; simp [scanM, Machine.map, Control.map, apply_ite φ]; rfl
  · ext
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, scanCarry, map_mul, map_sub,
      map_natCast, map_intCast]
    rfl
lemma map_op (a) : (m.op a).map φ = (m.map φ).op a := by
  cases a with
  | step => rw [op, op, map_copied]; rfl
  | scan => simp_rw [op, map_routed, map_scanMat]
  | write => simp_rw [op, map_routed, map_writeMat]; rfl
  | pulse b =>
    simp_rw [op, map_routed, map_shiftMat]
    congr 1; funext s; congr 1
    cases b <;> (ext; simp [Machine.map])
lemma map_run (li) : (m.run li).map φ = (m.map φ).run li := by
  induction li with
  | nil => exact Matrix.map_one _ (map_zero φ) (map_one φ)
  | cons a li ih => rw [run_cons, run_cons, Matrix.map_mul, map_op, ih]
lemma map_full : m.full.map φ = (m.map φ).full :=
  map_run φ m _
end Machine
variable (w : e.WorldData) (z : e.SampleData)
lemma map_family (σ : qbar →+* R) (t : Param w z → R) :
    (family w z σ t).map φ = family w z (φ.comp σ) (φ ∘ t) := by
  unfold family load Machine.map
  congr 1
  · funext i j; exact MvPolynomial.map_eval₂Hom ..
  · funext v a; ext i j; exact MvPolynomial.map_eval₂Hom ..
lemma eval_polyMachine (σ : qbar →+* K) (t : Param w z → K) :
    (polyMachine w z).map (MvPolynomial.eval₂Hom σ t) = family w z σ t := by
  rw [polyMachine, map_family]
  congr 1 <;> ext <;> simp
public def pack (u : w.Param → K) (v : z.Param → K) (ctl : e.Control K) :
    Param w z → K
  | .move a => u a
  | .sample a => v a
  | .speed b a i => ctl.speed b a i
  | .pen i j => ctl.pen i j
lemma family_pack (σ : qbar →+* K) (u v ctl) :
    family w z σ (pack w z u v ctl) = load w z σ u v ctl := rfl
end Map
public structure Gauge (e : Layout) (R : Type) [CommRing R] where
  perm : Equiv.Perm e.Sector
  aff : e.Sector → AGL e.B R
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.ext : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {R : Type} {inst : CommRing.{0} R} {x y : e.Gauge R}, Eq.{1} x.perm y.perm → Eq.{1} x.aff y.aff → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.ext_iff : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {R : Type} {inst : CommRing.{0} R} {x y : e.Gauge R}, Eq.{1} x y ↔ Eq.{1} x.perm y.perm ∧ Eq.{1} x.aff y.aff := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1⟩; exact _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.ext _h0 _h1⟩
public def reg : AGL e.B R →* Matrix e.MonIdx e.MonIdx R where
  toFun f := affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0)
  map_one' := by simp
  map_mul' f g := by
    simp [affMat_mul, AGL.act, fromBlocks_multiply, fromBlocks_mulVec, ← Sum.elim_add_add]
private lemma reg_apply (f : AGL e.B R) :
    reg f = affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0) := rfl
lemma reg_point (f : AGL e.B R) (z μ) :
    reg f *ᵥ point z μ = point (f.act z) μ := by
  simp [reg_apply, point, affMat_mulVec_evalVec, fromBlocks_mulVec, ← Sum.elim_add_add, AGL.act]
lemma reg_linear (g : GL e.B R) :
    reg (AGL.linear g) = registerMat e g.val := by
  simp [reg_apply, registerMat]
lemma reg_shift (d : e.B → R) :
    reg (AGL.shift d) = shiftMat d := by
  simp [reg_apply, shiftMat]
namespace Gauge
variable (g h : e.Gauge R)
public instance : One (e.Gauge R) := ⟨⟨1, fun _ => 1⟩⟩
public instance : Mul (e.Gauge R) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun s => g.aff (h.perm s) * h.aff s⟩⟩
public instance : Inv (e.Gauge R) :=
  ⟨fun g => ⟨g.perm⁻¹, fun s => (g.aff (g.perm⁻¹ s))⁻¹⟩⟩
@[simp] lemma perm_one : (1 : e.Gauge R).perm = 1 := rfl
@[simp] lemma aff_one (s) : (1 : e.Gauge R).aff s = 1 := rfl
@[simp] lemma perm_mul : (g * h).perm = g.perm * h.perm := rfl
@[simp] lemma aff_mul (s) : (g * h).aff s = g.aff (h.perm s) * h.aff s := rfl
@[simp] lemma perm_inv : g⁻¹.perm = g.perm⁻¹ := rfl
@[simp] lemma aff_inv (s) : g⁻¹.aff s = (g.aff (g.perm⁻¹ s))⁻¹ := rfl
public instance : Group (e.Gauge R) where
  mul_assoc g h k := Gauge.ext (mul_assoc ..) (by funext s; simp [mul_assoc])
  one_mul g := Gauge.ext (by simp) (by funext s; simp)
  mul_one g := Gauge.ext (by simp) (by funext s; simp)
  inv_mul_cancel g := Gauge.ext (by simp) (by funext s; simp)
section Representation
variable {V : Type} [Fintype V] [DecidableEq V] (ρ : AGL e.B R →* Matrix V V R)
public def repr : e.Gauge R →* Matrix (e.Sector × V) (e.Sector × V) R where
  toFun g := routed g.perm (fun s => ρ (g.aff s))
  map_one' := by simp [routed_one]
  map_mul' g h := by simp [routed_mul_routed]
lemma repr_def : repr ρ g = routed g.perm (fun s => ρ (g.aff s)) := rfl
end Representation
public def mat (g : e.Gauge R) : Matrix e.Full e.Full R := repr reg g
lemma mat_def : g.mat = routed g.perm (fun s => reg (g.aff s)) := rfl
@[simp] lemma mat_one : (1 : e.Gauge R).mat = 1 := _root_.map_one _
lemma mat_mul : (g * h).mat = g.mat * h.mat := _root_.map_mul _ _ _
@[simp] lemma mat_inv_mul : g⁻¹.mat * g.mat = 1 := by rw [← mat_mul]; simp
@[simp] lemma mat_mul_inv : g.mat * g⁻¹.mat = 1 := by rw [← mat_mul]; simp
end Gauge
public abbrev FullMat (e : Layout) (R : Type) := Matrix e.Full e.Full R
section Twist
variable (g h : e.Gauge R) (A : e.FullMat R)
public def twist : e.FullMat R := g.mat * A * h⁻¹.mat
lemma twist_twist (g' h') :
    twist g h (twist g' h' A) = twist (g * g') (h * h') A := by
  simp [twist, Gauge.mat_mul, mul_assoc]
@[simp] lemma twist_id : twist 1 1 A = A := by simp [twist]
@[simp] lemma twist_cancel : twist g⁻¹ h⁻¹ (twist g h A) = A := by simp [twist_twist]
@[simp] lemma twist_one : twist g g 1 = 1 := by simp [twist]
lemma twist_mul (B : e.FullMat R) (k) :
    twist g h (A * B) = twist g k A * twist k h B := by
  simp only [twist, ← mul_assoc]
  rw [mul_assoc _ k⁻¹.mat k.mat, Gauge.mat_inv_mul, mul_one]
lemma blk_twist (s t) :
    blk (twist g h A) (g.perm s) (h.perm t) =
      reg (g.aff s) * blk A s t * reg (h.aff t)⁻¹ := by
  simp [twist, Gauge.mat_def, blk_mul_routed, blk_routed_mul]
public def MatchAt (B : e.FullMat R) (t : e.Sector) : Prop :=
  ∀ s, reg (g.aff s) * blk A s t =
    blk B (g.perm s) (h.perm t) * reg (h.aff t)
variable {g h A} {B : e.FullMat R} {t : e.Sector}
lemma MatchAt.twist_eq (hm : MatchAt g h A B t) (s) :
    blk (twist g h A) s (h.perm t) = blk B s (h.perm t) := by
  obtain ⟨s, rfl⟩ := g.perm.surjective s
  rw [blk_twist, hm, mul_assoc, ← _root_.map_mul]
  simp
lemma twist_eq_of_match (hm : ∀ t, MatchAt g h A B t) : twist g h A = B := by
  apply blk_ext; intro s t
  obtain ⟨t, rfl⟩ := h.perm.surjective t
  exact (hm t).twist_eq s
lemma match_routed {P Q : e.Sector → Matrix e.MonIdx e.MonIdx R}
    {p q : Equiv.Perm e.Sector}
    (hp : g.perm (p t) = q (h.perm t))
    (hm : reg (g.aff (p t)) * P t = Q (h.perm t) * reg (h.aff t)) :
    MatchAt g h (routed p P) (routed q Q) t := by
  intro s
  rw [blk_routed, blk_routed, ← hp]
  by_cases hst : s = p t
  · subst s; simpa using hm
  · simp [hst]
end Twist
public abbrev Dress (e : Layout) (R : Type) [CommRing R] := Bool → e.Gauge R
public def worn (g : e.Dress R) (ops : e.Inst → e.FullMat R) (a : e.Inst) : e.FullMat R :=
  twist (g a.dst) (g a.src) (ops a)
lemma worn_worn (g h : e.Dress R) (ops) :
    worn g (worn h ops) = worn (g * h) ops :=
  funext fun _ => twist_twist ..
@[simp] lemma worn_id (ops : e.Inst → e.FullMat R) : worn 1 ops = ops :=
  funext fun _ => twist_id _
lemma Walk.twist_prod {v w} {li : List e.Inst} (h : Walk v w li)
    (g : e.Dress R) (ops) :
    twist (g w) (g v) (li.map ops).prod = (li.map (worn g ops)).prod := by
  induction h with
  | nil => exact twist_one _
  | cons a _ ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [twist_mul _ _ _ _ (g a.src), ih]
    rfl
lemma twist_full (g : e.Dress R) (m : e.Machine R) :
    twist (g false) (g false) m.full = (e.recipe.map (worn g m.op)).prod :=
  walk_recipe.twist_prod ..
public abbrev MoveMat (e : Layout) (R : Type) := Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R
public def moveGauge (D : GL e.B R) : e.MoveMat R :=
  (1 : Matrix e.J e.J R) ⊗ₖ registerMat e D.val
lemma moveGauge_def (D : GL e.B R) :
    moveGauge D = routed 1 (fun _ => reg (AGL.linear D)) := by
  rw [moveGauge, kron_as_routed, reg_linear]
lemma moveGauge_mul (D E : GL e.B R) :
    moveGauge (D * E) = moveGauge D * moveGauge E := by
  simp [moveGauge_def, routed_mul_routed]
@[simp] lemma moveGauge_one : moveGauge (1 : GL e.B R) = 1 := by
  simp [moveGauge_def, routed_one]
public def pushMove (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R) (v : Bool)
    (A : e.MoveMat R) : e.MoveMat R :=
  reindexed p⁻¹ v (moveGauge (D (!v)) * A * moveGauge (D v)⁻¹)
omit [CommRing R] in
lemma reindexed_round (p : Bool → Equiv.Perm e.J) (v) (A : e.MoveMat R) :
    reindexed p v (reindexed p⁻¹ v A) = A := by
  ext; simp [reindexed]
lemma pushMove_comm (p D v) (A : e.MoveMat R) :
    moveGauge (D (!v)) * A = reindexed p v (pushMove p D v A) * moveGauge (D v) := by
  rw [pushMove, reindexed_round, mul_assoc, ← moveGauge_mul]
  simp
public def Control.push (ctl : e.Control R) (D : GL e.B R) : e.Control R :=
  { ctl with pen := D.val * ctl.pen }
@[simp] lemma Control.push_one (ctl : e.Control R) : ctl.push 1 = ctl := by
  simp [push]
public structure Alignment (m m' : e.Machine R) (p : Bool → Equiv.Perm e.J)
    (D : Bool → GL e.B R) (g g' h : GL e.B e.Z) : Prop where
  base i : m'.handle false (p false i) * h = g * m.handle false i
  probe i : m'.handle true (p true i) * h = g' * m.handle true i
  finite_obs (x) : (g'.val *ᵥ x) m'.r = x m.r
  obs (x) : ((D true).val *ᵥ x) m'.r = x m.r
  label s : m'.tagLabel s = g.val *ᵥ m.tagLabel s
  eta s : m'.η s = (D false).val *ᵥ m.η s
  ctl : m'.ctl = m.ctl.push (D false)
  step v a : moveGauge (D (!v)) * m.move v a =
    reindexed p v (m'.move v a) * moveGauge (D v)
namespace Alignment
variable (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R)
  (g h : GL e.B e.Z)
public def rename (i : e.Slot) : e.Slot :=
  { i with u := h.val *ᵥ i.u
           S := h.val * i.S * g⁻¹.val }
lemma rename_cancel (i) : rename g⁻¹ h⁻¹ (rename g h i) = i := by
  simp [rename, ← Matrix.mul_assoc]
public def slotPerm : Equiv.Perm e.Slot where
  toFun := rename g h
  invFun := rename g⁻¹ h⁻¹
  left_inv := rename_cancel g h
  right_inv i := by simpa using rename_cancel g⁻¹ h⁻¹ i
public def change (v : Bool) : Equiv.Perm e.Sector :=
  (slotPerm g h).prodCongr (p v)
public def dress : e.Dress R :=
  fun v => ⟨change p g h v, fun _ => AGL.linear (D v)⟩
@[simp] lemma change_fst (v s) : (change p g h v s).1 = slotPerm g h s.1 := rfl
@[simp] lemma change_snd (v s) : (change p g h v s).2 = p v s.2 := rfl
@[simp] lemma perm_dress (v) : (dress p D g h v).perm = change p g h v := rfl
@[simp] lemma aff_dress (v s) : (dress p D g h v).aff s = AGL.linear (D v) := rfl
section
variable {p D g h} {g' : GL e.B e.Z} {m m' : e.Machine R}
    (a : Alignment m m' p D g g' h)
include a
lemma carry (b i s) : m'.scanCarry b i (change p g h true s) = m.scanCarry b i s := by
  have hs : m'.position true (change p g h true s) = g'.val *ᵥ m.position true s := by
    change (m'.handle true (p true s.2)).val *ᵥ (h.val *ᵥ _) = g'.val *ᵥ (_ *ᵥ _)
    rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (fun x : GL e.B e.Z => x.val *ᵥ _) (a.probe s.2)
  rw [Machine.scanCarry, hs, a.finite_obs]
  rfl
lemma pulse (b s) :
    change p g h false (m.pulsePerm b s) = m'.pulsePerm b (change p g h false s) := by
  let f := (m.handle false s.2)⁻¹
  let q := (m'.handle false (p false s.2))⁻¹
  have h1 : h * f = q * g := by
    unfold f
    rw [mul_inv_eq_iff_eq_mul, mul_assoc]
    exact (inv_mul_eq_iff_eq_mul.mpr (a.base s.2).symm).symm
  have h1' : h.val * f.val = q.val * g.val := congrArg Units.val h1
  refine Prod.ext (Slot.ext rfl ?_ ?_ rfl) rfl
  · rw [Machine.pulsePerm_u]
    change h.val *ᵥ (s.1.u + signed b (f.val *ᵥ m.tagLabel s.1.tag)) =
      h.val *ᵥ s.1.u + signed b (q.val *ᵥ m'.tagLabel s.1.tag)
    rw [a.label, signed_mulVec, signed_mulVec, signed_mulVec,
      mulVec_add, mulVec_mulVec, h1', mulVec_mulVec]
  · rw [Machine.pulsePerm_S]
    change h.val * (s.1.S + signed b f.val) * g⁻¹.val =
      h.val * s.1.S * g⁻¹.val + signed b q.val
    cases b <;> simp [mul_add, add_mul, h1']
lemma step_match (v i t) :
    MatchAt (dress p D g h (!v)) (dress p D g h v)
      (m.op (.step v i)) (m'.op (.step v i)) t := by
  intro s
  have h' := congrArg (fun A => blk A s.2 t.2) (a.step v i)
  simp only [Machine.op, blk_copied, aff_dress, perm_dress, change_fst, change_snd,
    EmbeddingLike.apply_eq_iff_eq]
  split
  · rw [moveGauge_def, moveGauge_def] at h'
    rw [show s.2 = (1 : Equiv.Perm e.J) s.2 from rfl, blk_routed_mul, blk_mul_routed] at h'
    exact h'
  · simp
end
lemma exact_op [Field K] [Infinite K]
    {m m' : e.Machine K} {p} {D} {g g' h} (a : Alignment m m' p D g g' h) :
    worn (dress p D g h) m.op = m'.op := by
  funext opcode
  apply twist_eq_of_match; intro t
  cases opcode with
  | step => exact a.step_match _ _ t
  | scan =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec, reg_point,
      Machine.scan_point, a.carry, a.ctl, AGL.act_linear, a.obs]
    rfl
  | pulse b =>
    rw [Machine.op, Machine.op]
    refine match_routed (a.pulse b t) ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec,
      reg_point, shift_point, a.eta, signed_mulVec, AGL.act_linear, mulVec_add]
    rfl
  | write =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, ← mulVec_mulVec, reg_point,
      write_point, a.ctl, Control.push, AGL.act_linear, mulVec_add]
end Alignment
public def remarked (w : e.WorldData) (z : e.SampleData) (σ : GQ) (g : GL e.B e.Z)
    (u : w.Param → ℂ) (v : z.Param → ℂ) (ctl : e.Control ℂ) : e.Machine ℂ :=
  { load w z (conjHom σ) u v ctl with
    tagLabel := fun s => g.val *ᵥ z.label s
    move := w.atPlace refHom u }
lemma remark_op {w : e.WorldData} {σ g} (hr : w.Remarks σ g)
    (z : e.SampleData) {u} (hu : UnitBound u) (v ctl) :
    ∃ (u' : w.Param → ℂ) (G : e.Dress ℂ), UnitBound u' ∧ (∀ b s, (G b).aff s = 1) ∧
      worn G (load w z (conjHom σ) u v ctl).op = (remarked w z σ g u' v ctl).op := by
  obtain ⟨p, ⟨g', h, hb, hp, ho⟩, hr⟩ := hr
  obtain ⟨u', hu', hr⟩ := hr u hu
  refine ⟨u', Alignment.dress p 1 g h, hu', by simp, Alignment.exact_op (g' := g') ?_⟩
  refine ⟨hb, hp, ho, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · simp [remarked, load]
  · simp [remarked, load]
  · simp [remarked, load]
  · simp [remarked, load, hr]
public def Machine.cross (m : e.Machine R) (w' : e.WorldData)
    (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R) (g : GL e.B e.Z) : e.Machine R where
  tagLabel s := g.val *ᵥ m.tagLabel s
  handle := w'.handle
  r := w'.r
  η s := (D false).val *ᵥ m.η s
  move v i := pushMove p D v (m.move v i)
  ctl := m.ctl.push (D false)
lemma cross_op [Field K] [Infinite K] {w w' : e.WorldData} {p g}
    (hm : HandleMatch w w' g p) {D : Bool → GL e.B K}
    (ho : ∀ x, ((D true).val *ᵥ x) w'.r = x w.r)
    (z : e.SampleData) (σ u v ctl) :
    let m := load w z σ u v ctl
    ∃ G : e.Dress K, (∀ b s, (G b).aff s = AGL.linear (D b)) ∧
      worn G m.op = (m.cross w' p D g).op := by
  obtain ⟨g', h, hb, hp, hr⟩ := hm
  exact ⟨Alignment.dress p D g h, fun _ _ => rfl,
    Alignment.exact_op (g' := g') ⟨hb, hp, hr, ho, fun _ => rfl, fun _ => rfl, rfl,
      fun _ _ => pushMove_comm ..⟩⟩
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Clock ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open Real (exp log)
open MatrixApprox
variable {e : Layout}
lemma one_le_s (e : Layout) : 1 ≤ (e.s : ℝ) := by
  exact_mod_cast (Nat.succ_le_of_lt e.valid.b_pos).trans e.valid.b_le
lemma log_cardB (e : Layout) : log (Fintype.card e.B) ≤ e.s :=
  (Real.log_le_self (by positivity)).trans (by exact_mod_cast e.valid.b_le)
public structure Net (w : e.WorldData) (R : ℝ) where
  F : Bool → e.J → GL e.B ℤ
  U : Bool → e.B → Matrix e.J e.J ℂ
  wide : (e.s : ℝ) ≤ R
  bounded : ∀ v i, GLBound R (F v i)
  valid : w.Valid
  active v a i j : U v a i j ≠ 0 →
    glCast e.Z (F (!v) i * (F v j)⁻¹) =
      w.handle (!v) i * (w.handle v j)⁻¹
variable {w : e.WorldData} {R : ℝ}
namespace Net
variable (f : Net w R)
public def chart (v : Bool) (j : e.J) : GL e.B ℂ :=
  w.P v * glCast ℂ (f.F v j)
public def port (v : Bool) (j : e.J) : GL e.B e.Z :=
  (glCast e.Z (f.F v j))⁻¹ * w.handle v j
public def hop (v : Bool) (i j : e.J) : GL e.B ℂ :=
  f.chart (!v) i * (f.chart v j)⁻¹
public def move (v : Bool) (a : e.B) : e.MoveMat ℂ :=
  w.fromFrames v f.F (f.U v a)
public structure Local (m : e.Machine ℂ) : Prop where
  handle : m.handle = w.handle
  r : m.r = w.r
  step : m.move = f.move
include f
lemma range_one : 1 ≤ R := e.one_le_s.trans f.wide
lemma log_le : log (Fintype.card e.B) ≤ R := e.log_cardB.trans f.wide
lemma bound_chart (v j) : GLBound (3*R) (f.chart v j) :=
  ((f.valid.P_bound v).mul (f.bounded v j).complex).mono (by linarith [f.wide, f.log_le])
lemma port_eq {v a i j} (h : f.U v a i j ≠ 0) :
    f.port (!v) i = f.port v j := by
  rw [port, port, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul]
  simpa only [map_mul, map_inv] using (f.active v a i j h).symm
lemma hop_eq (v i j) :
    f.hop v i j = w.action v (f.F (!v) i * (f.F v j)⁻¹) := by
  simp [hop, chart, World.action, mul_assoc]
lemma blk_move (v a i j) :
    blk (f.move v a) i j = f.U v a i j • registerMat e (f.hop v i j).val := by
  rw [hop_eq]
  rfl
lemma blk_step {m} (hm : f.Local m) (v a s t) :
    blk (m.op (.step v a)) s t =
      if s.1 = t.1 then f.U v a s.2 t.2 • registerMat e (f.hop v s.2 t.2).val
      else 0 := by
  rw [Machine.op, blk_copied, hm.step, blk_move]
end Net
lemma exists_net {u precision} (hw : w.Valid) (hr : (e.s : ℝ) ≤ R)
    (h : w.LocalAt u R precision) :
    ∃ f : Net w R, ∀ v a,
      Near (e.moveRank e.B e.J) (-precision) (w.atPlace refHom u v a) (f.move v a) := by
  obtain ⟨F, hf, hu⟩ := h
  choose U hU hn using hu
  exact ⟨⟨F, U, hr, hf, hw, hU⟩, hn⟩
public def Machine.nudge (m : e.Machine ℂ) (P : GL e.B ℂ) (d : e.SampleIdx → e.B → ℤ) :
    e.Machine ℂ :=
  { m with tagLabel := fun i => m.tagLabel i + reduce e.n (d i)
           η := fun i => m.η i - P • frac e.n (d i) }
lemma Net.Local.nudge {f : Net w R} {m} (hm : f.Local m) (P d) :
    f.Local (m.nudge P d) :=
  ⟨hm.handle, hm.r, hm.step⟩
namespace ClockShift
variable (f : Net w R) (d : e.SampleIdx → e.B → ℤ)
public def tick (k : GL e.B e.Z) (i : e.Slot) : e.B → e.Z :=
  k • (i.S *ᵥ reduce e.n (d i.tag))
public def jump (v : Bool) (s : e.Sector) : e.B → ℤ :=
  f.F v s.2 • sawVec (10 * R) (tick d (f.port v s.2) s.1)
public def offset (v : Bool) (s : e.Sector) : e.B → ℂ :=
  -(w.P v • frac e.n (jump f d v s))
public def slot (r : ℝ) (k : GL e.B e.Z) : Equiv.Perm e.Slot where
  toFun i :=
    { i with u := i.u + k⁻¹ • reduce e.n (sawVec (10 * r) (tick d k i)) }
  invFun i :=
    { i with u := i.u - k⁻¹ • reduce e.n (sawVec (10 * r) (tick d k i)) }
  left_inv i := by simp [tick]
  right_inv i := by simp [tick]
public def perm (v : Bool) : Equiv.Perm e.Sector where
  toFun s := (slot d R (f.port v s.2) s.1, s.2)
  invFun s := ((slot d R (f.port v s.2)).symm s.1, s.2)
  left_inv s := by simp
  right_inv s := by simp
public def dress : e.Dress ℂ :=
  fun v => ⟨perm f d v, fun s => AGL.shift (offset f d v s)⟩
lemma bound_jump (v s) : VecSmall (-8 * R) (frac e.n (jump f d v s)) := by
  rw [jump, frac_gsmul]
  exact ((sawVec_bound _ _).gsmul (f.bounded v s.2).complex).mono (by linarith [f.log_le])
lemma bound_offset (v s) : VecSmall 0 (offset f d v s) :=
  ((bound_jump f d v s).gsmul (f.valid.P_bound v)).neg.mono (by
    linarith [f.wide, f.log_le, f.range_one])
lemma offset_eq (v s) :
    offset f d v s = -(f.chart v s.2 •
      frac e.n (sawVec (10 * R) (tick d (f.port v s.2) s.1))) := by
  rw [offset, jump, frac_gsmul, Net.chart, mul_smul]
lemma perm_fst (v s) :
    (perm f d v s).1 = slot d R (f.port v s.2) s.1 := rfl
@[simp] lemma perm_snd (v s) : (perm f d v s).2 = s.2 := rfl
lemma perm_u (v s) :
    (perm f d v s).1.u =
      s.1.u + (w.handle v s.2)⁻¹ • reduce e.n (jump f d v s) := by
  rw [jump, reduce_gsmul, ← mul_smul]
  have h : (w.handle v s.2)⁻¹ * glCast e.Z (f.F v s.2) = (f.port v s.2)⁻¹ := by
    simp [Net.port]
  rw [h]
  rfl
@[simp] lemma perm_jump (v s) :
    jump f d v (perm f d v s) = jump f d v s := rfl
@[simp] lemma dress_perm (v) : (dress f d v).perm = perm f d v := rfl
@[simp] lemma dress_aff (v s) : (dress f d v).aff s = AGL.shift (offset f d v s) := rfl
variable {m : e.Machine ℂ} (hm : f.Local m)
public def Safe (m : e.Machine ℂ) (a : e.Inst) (t : e.Sector) : Prop :=
  MatchAt (dress f d a.dst) (dress f d a.src)
    (m.op a) ((m.nudge (w.P false) d).op a) t
lemma write (m : e.Machine ℂ) (t) : Safe f d m .write t := by
  unfold Safe
  rw [Machine.op, Machine.op]
  refine match_routed rfl ?_
  apply point_ext; intro z μ
  simp only [Inst.dst, Inst.src, dress_aff, Equiv.Perm.one_apply,
    ← mulVec_mulVec, reg_point, write_point, AGL.act_shift]
  rw [add_right_comm]
  rfl
include hm
lemma step (v i t) : Safe f d m (.step v i) t := by
  intro s
  simp only [Inst.src, Inst.dst, dress_aff, dress_perm, f.blk_step hm,
    f.blk_step (hm.nudge _ _), perm_snd, perm_fst]
  by_cases hu : f.U v i s.2 t.2 = 0
  · simp [hu]
  have hp := f.port_eq hu
  simp only [hp, Equiv.apply_eq_iff_eq]
  split
  case isFalse => simp
  rename_i hst
  rw [Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg (_ • ·)
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, reg_point, regPoint_eq, AGL.act_shift, mulVec_add,
    ← gsmul]
  rw [offset_eq, offset_eq, hst, hp, Net.hop, mul_smul, mul_smul]
  simp
lemma perm_position (v s) :
    m.position v (perm f d v s) = m.position v s + reduce e.n (jump f d v s) := by
  simp only [Machine.position, hm.handle, perm_u, perm_snd, ← gsmul,
    smul_add, smul_inv_smul]
lemma scan_at (b i t)
    (he : ((m.position true (perm f d true t) m.r).val : ℤ) =
      (m.position true t m.r).val + jump f d true t m.r) :
    Safe f d m (.scan b i) t := by
  let πt := perm f d true t
  have hc : m.scanCarry b i πt = m.scanCarry b i t + jump f d true t m.r := by
    have hx : ((m.position true πt m.r).val : ℂ) =
        ((m.position true t m.r).val : ℂ) + jump f d true t m.r := by
      exact_mod_cast he
    rw [Machine.scanCarry, Machine.scanCarry, hx,
        show πt.1.guess = t.1.guess from rfl]
    abel
  have hr (x : e.B → ℂ) : (w.P true • x) m.r = x m.r := by
    rw [hm.r]; exact f.valid.reader x
  have hd : (e.n : ℂ) * offset f d true t m.r = -(jump f d true t m.r : ℂ) := by
    rw [offset, Pi.neg_apply, hr, mul_neg, cast_mul_frac]
  unfold Safe
  rw [Machine.op, Machine.op]
  refine match_routed rfl ?_
  change reg (AGL.shift (offset f d true t)) * m.scanMat b i t =
    m.scanMat b i πt * reg (AGL.shift (offset f d true t))
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, reg_point, Machine.scan_point, AGL.act_shift]
  rw [Pi.add_apply, mul_add, hd, hc]
  rw [add_add_add_comm _ (- _), neg_add_cancel, add_zero]
lemma scan (b i) :
    Mostly (exp (-R)) (Safe f d m (.scan b i)) := by
  have hv := mostly_val (perm f d true)
    (fun t => m.position true t m.r)
    (fun t => jump f d true t m.r)
    (fun t => congrFun (perm_position f d hm true t) m.r)
    (by simp)
    (δ := exp (-8 * R))
    (fun t => by simpa only [norm_frac] using bound_jump f d true t m.r)
  exact (hv.imp (scan_at f d hm b i)).mono (Real.exp_le_exp.mpr (by linarith [f.range_one]))
lemma pulse_tick (b t) :
    tick d (f.port false t.2) (m.pulsePerm b t).1 =
      tick d (f.port false t.2) t.1 +
      reduce e.n ((f.F false t.2)⁻¹ • signed b (d t.1.tag)) := by
  rw [tick, tick, Machine.pulsePerm_S, Machine.pulsePerm_tag, hm.handle,
    add_mulVec, smul_add, reduce_gsmul, reduce_signed, map_inv]
  rw [add_right_inj]
  rw [Net.port, mul_smul]
  cases b <;> simp only [signed_false, signed_true, neg_mulVec, ← gsmul, smul_neg, smul_inv_smul]
lemma pulse_at (b t)
    (he : jump f d false (m.pulsePerm b t) = jump f d false t + signed b (d t.1.tag)) :
    Safe f d m (.pulse b) t := by
  unfold Safe
  rw [Machine.op, Machine.op]
  simp only [Inst.src, Inst.dst]
  refine match_routed ?_ ?_
  · simp only [dress_perm]
    refine Prod.ext (Slot.ext rfl ?_ ?_ rfl) rfl
    · rw [Machine.pulsePerm_u, perm_u, perm_u, he, Machine.pulsePerm_u]
      simp only [Machine.nudge, perm_snd, Machine.pulsePerm_j,
        show (perm f d false t).1.tag = t.1.tag from rfl, hm.handle, reduce_add, reduce_signed,
        ← gsmul, smul_add, smul_signed, signed_add]
      abel
    · rw [Machine.pulsePerm_S]
      change (m.pulsePerm b t).1.S = _
      rw [Machine.pulsePerm_S]
      rfl
  · apply point_ext
    intro z μ
    simp only [dress_aff, dress_perm, ← mulVec_mulVec, reg_point, shift_point, AGL.act_shift,
      Machine.nudge, show (perm f d false t).1.tag = t.1.tag from rfl]
    rw [offset, he, frac_add, frac_signed, smul_add, smul_signed, offset]
    apply congrArg (fun z => point z μ)
    cases b <;> simp only [signed_false, signed_true] <;> abel
lemma pulse (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) (b) :
    Mostly (exp (-R)) (Safe f d m (.pulse b)) := by
  have logb := f.log_le
  have hr := f.range_one
  refine Mostly.mono (Mostly.imp (mostly_sawVec (r := 10 * R) (by linarith)
    (s := -50 * R) (m.pulsePerm b)
    (fun t => tick d (f.port false t.2) t.1)
    (fun t => (f.F false t.2)⁻¹ • signed b (d t.1.tag))
    (fun t => pulse_tick f d hm b t)
    (fun t => rfl)
    ?_) ?_) (Real.exp_le_exp.mpr (by linarith))
  · intro t
    rw [frac_gsmul, frac_signed]
    exact (((hd _).signed b).gsmul (f.bounded false t.2).inv.complex).mono (by linarith)
  · intro t ht
    apply pulse_at f d hm
    rw [jump, ht, Machine.pulsePerm_j, smul_add, smul_inv_smul]
    rfl
lemma safe (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) (a : e.Inst) :
    Mostly (exp (-R)) (Safe f d m a) := by
  cases a with
  | step v i => exact mostly_all (by positivity) (step f d hm v i)
  | scan b i => exact scan f d hm b i
  | write => exact mostly_all (by positivity) (write f d m)
  | pulse b => exact pulse f d hm hd b
end ClockShift
lemma lowRank_of_match {K : Type} [Field K] {A B : e.FullMat K} {g h : e.Gauge K} {δ : ℝ}
    (hm : Mostly δ (MatchAt g h A B)) :
    LowRank (δ * Fintype.card e.Full) (twist g h A - B) := by
  obtain ⟨s, hs, hm⟩ := hm
  let bad : Finset e.Full := (s.map h.perm.toEmbedding) ×ˢ Finset.univ
  refine (LowRank.of_cols (· ∈ bad) ?_).mono ?_
  · rintro ⟨i, u⟩ ⟨j, v⟩ hj
    obtain ⟨t, rfl⟩ := h.perm.surjective j
    have ht : t ∉ s := fun ht => hj (Finset.mem_product.mpr
      ⟨Finset.mem_map.mpr ⟨t, ht, rfl⟩, Finset.mem_univ _⟩)
    exact sub_eq_zero.mpr (congrFun (congrFun ((hm t ht).twist_eq i) u) v)
  · rw [Fintype.card_coe, Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    unfold bad
    rw [Finset.card_product, Finset.card_map, Finset.card_univ, Nat.cast_mul]
    gcongr
public structure Gauge.Tame {K : Type} [NormedField K] (g : e.Gauge K) (r : ℝ) : Prop where
  linear (s) : GLBound r (g.aff s).lin
  offset (s) : VecSmall r (g.aff s).offset
  offsetInv (s) : VecSmall r (g.aff s)⁻¹.offset
namespace Gauge.Tame
variable {K : Type} [NormedField K] {g h : e.Gauge K} {r q : ℝ}
lemma mono (hg : g.Tame r) (hrq : r ≤ q) : g.Tame q where
  linear s := (hg.linear s).mono hrq
  offset s := (hg.offset s).mono hrq
  offsetInv s := (hg.offsetInv s).mono hrq
lemma inv (hg : g.Tame r) : g⁻¹.Tame r where
  linear s := (hg.linear _).inv
  offset s := hg.offsetInv _
  offsetInv s := by rw [Gauge.aff_inv, inv_inv]; exact hg.offset _
lemma of_linear (D : e.Sector → GL e.B K) (hb : ∀ s, GLBound r (D s))
    (ha : ∀ s, g.aff s = AGL.linear (D s)) : g.Tame r where
  linear s := by rw [ha]; exact hb s
  offset s := by rw [ha]; exact VecSmall.zero
  offsetInv s := by rw [ha, ← _root_.map_inv]; exact VecSmall.zero
lemma one : (1 : e.Gauge K).Tame 0 :=
  of_linear (fun _ => 1) (fun _ => GLBound.one) (fun _ => rfl)
lemma of_shift (hr : 0 ≤ r) (x : e.Sector → e.B → K) (hb : ∀ s, VecSmall r (x s))
    (ha : ∀ s, g.aff s = AGL.shift (x s)) : g.Tame r where
  linear s := by rw [ha]; exact GLBound.one.mono hr
  offset s := by rw [ha]; exact hb s
  offsetInv s := by rw [ha, ← AGL.shift_neg]; exact (hb s).neg
lemma mul (hg : g.Tame r) (hh : h.Tame q) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    (g*h).Tame (r + q + 2 * e.s) := by
  have logb := e.log_cardB
  have hs := e.one_le_s
  constructor
  · intro i
    exact ((hg.linear _).mul (hh.linear _)).mono (by linarith)
  · intro i
    exact (((hh.offset i).gsmul (hg.linear _)).add (hg.offset _)).mono (by
      rw [← max_add_add_right, max_le_iff]
      constructor <;> linarith)
  · intro i
    rw [Gauge.aff_mul, _root_.mul_inv_rev]
    exact (((hg.offsetInv _).gsmul (hh.linear _).inv).add (hh.offsetInv _)).mono (by
      rw [← max_add_add_right, max_le_iff]
      constructor <;> linarith)
end Gauge.Tame
lemma tiny_nudge {m} {f : Net w R} (hm : f.Local m)
    {d} (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) :
    ∃ g : e.Dress ℂ, (∀ v, (g v).Tame 0) ∧
      ∀ a, LowRank (exp (-R) * Fintype.card e.Full)
        (worn g m.op a - (m.nudge (w.P false) d).op a) :=
  ⟨ClockShift.dress f d,
    fun v => Gauge.Tame.of_shift le_rfl _ (ClockShift.bound_offset f d v) (fun _ => rfl),
    fun a => lowRank_of_match (ClockShift.safe f d hm hd a)⟩
public structure Lifts (m : e.Machine ℂ) (R : ℝ) where
  x : e.SampleIdx → e.B → ℤ
  lifts : ∀ i, reduce e.n (x i) = m.tagLabel i
  bounded : ∀ i, VecSmall R (frac e.n (x i))
public def Lifts.point {m : e.Machine ℂ} (l : Lifts m R) (P : GL e.B ℂ)
    (i : e.SampleIdx) : e.B → ℂ :=
  SumPoint P e.n (m.η i) (l.x i)
public def Tile.addend {r} (t : e.Tile r) (b : Bool) (W : e.B → ℂ) : e.B → ℂ :=
  (glCast ℂ t.frame)⁻¹ • signed b W + fun i => (t.carry i : ℂ)
public def flatBlock (m : e.Machine ℂ) (P : GL e.B ℂ) {r} (t : e.Tile r) (W : e.B → ℂ) :
    e.Inst → Matrix e.MonIdx e.MonIdx ℂ
  | .step .. => 1
  | .write => writeMat ((P * glCast ℂ t.frame)⁻¹.val * m.ctl.pen)
  | .pulse b => shiftMat (t.addend b W)
  | .scan b a => readMat (m.scanM b a * (glCast ℂ t.frame).val)
      ((e.n * ((t.carry m.r : ℂ) - t.guess.val)) • m.ctl.speed b a)
namespace Net
variable (f : Net w R)
public def liftPort (v : Bool) (s : e.Sector) : e.B → ℤ :=
  vals (f.port v s.2 • s.1.u)
public def flat : e.Dress ℂ :=
  fun v => ⟨1, fun s => ⟨(f.chart v s.2)⁻¹, frac e.n (f.liftPort v s)⟩⟩
lemma act_flat (v s z) :
    ((f.flat v).aff s).act z = (f.chart v s.2)⁻¹ • z + frac e.n (f.liftPort v s) := rfl
lemma tame_flat (v) : (f.flat v).Tame (5 * R) := by
  have hr := f.range_one
  constructor
  · exact fun s => (f.bound_chart v s.2).inv.mono (by linarith)
  · exact fun _ => (vals_bound _).mono (by linarith)
  · intro s
    rw [AGL.offset_inv]
    exact ((vals_bound _).gsmul (f.bound_chart v s.2).inv.inv).neg.mono (by
      linarith [f.log_le])
lemma flat_worn (m : e.Machine ℂ) (a s t) :
    blk (worn f.flat m.op a) s t =
      reg ((f.flat a.dst).aff s) * blk (m.op a) s t * reg ((f.flat a.src).aff t)⁻¹ :=
  blk_twist (f.flat a.dst) (f.flat a.src) (m.op a) s t
lemma flat_eq (m : e.Machine ℂ) (a s t) {B}
    (h : reg ((f.flat a.dst).aff s) * blk (m.op a) s t =
      B * reg ((f.flat a.src).aff t)) :
    blk (worn f.flat m.op a) s t = B := by
  rw [flat_worn, h, mul_assoc, ← _root_.map_mul]; simp
lemma carried (v j) {x : e.B → ℤ} (hx : VecSmall (6 * R) (frac e.n x))
    (g : e.Carry) :
    ∃ τ : e.Tile (7 * R), τ.frame = f.F v j ∧ τ.carry = excess e.n x ∧ τ.guess = g := by
  have hr := f.range_one
  refine ⟨⟨f.F v j, excess e.n x, g, (f.bounded v j).mono (by linarith),
      (excess_bound hx).mono ?_⟩, rfl, rfl, rfl⟩
  rw [max_eq_right (by linarith : 0 ≤ 6 * R)]
  linarith
lemma blank (v j) :
    ∃ τ : e.Tile (7 * R), τ.frame = f.F v j := by
  obtain ⟨τ, hτ, -⟩ := f.carried v j (x := 0) (by rw [frac_zero]; exact VecSmall.zero)
    (Classical.ofNonempty)
  exact ⟨τ, hτ⟩
variable {m : e.Machine ℂ} (l : Lifts m R)
public def Colored (a : e.Inst) : Prop :=
  ∀ s t, blk (m.op a) s t ≠ 0 → s.1.tag = t.1.tag ∧
    ∃ (τ : e.Tile (7 * R)) (c : ℂ), blk (worn f.flat m.op a) s t =
      c • flatBlock m (w.P false) τ (l.point (w.P false) t.1.tag) a
lemma colored_write : f.Colored l .write := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = t := by by_contra hn; simp [hn] at h
  subst s
  obtain ⟨τ, hτ⟩ := f.blank false t.2
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, Equiv.Perm.one_apply, if_pos rfl, flatBlock, hτ, one_smul]
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, write_point, reg_point, act_flat, smul_add, Inst.dst, Inst.src]
  rw [add_right_comm]
  rfl
variable (hm : f.Local m)
include hm
lemma colored_step (v i) : f.Colored l (.step v i) := by
  intro s t h
  rw [f.blk_step hm] at h
  have hst : s.1 = t.1 := by by_contra hn; simp [hn] at h
  have hu : f.U v i s.2 t.2 ≠ 0 := by intro hn; simp [hn] at h
  obtain ⟨τ, -⟩ := f.blank v t.2
  refine ⟨by rw [hst], τ, f.U v i s.2 t.2, ?_⟩
  apply f.flat_eq
  rw [f.blk_step hm, if_pos hst, flatBlock, Matrix.mul_smul, Matrix.smul_mul, one_mul]
  apply congrArg (f.U v i s.2 t.2 • ·)
  apply point_ext; intro z μ
  rw [← mulVec_mulVec, regPoint_eq, reg_point, reg_point, act_flat, act_flat, Inst.dst,
    Inst.src, ← gsmul, hop, mul_smul, inv_smul_smul, liftPort, liftPort, f.port_eq hu, hst]
lemma colored_scan (b a) : f.Colored l (.scan b a) := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = t := by by_contra hn; simp [hn] at h
  subst s
  let x := f.F true t.2 • f.liftPort true t
  have hx : VecSmall (6 * R) (frac e.n x) := by
    unfold x
    rw [frac_gsmul]
    exact ((vals_bound _).gsmul (f.bounded true t.2).complex).mono (by
      linarith [f.log_le, f.range_one])
  have hx' : reduce e.n x = m.position true t := by
    unfold x
    rw [reduce_gsmul, liftPort, reduce_vals, port, mul_smul, smul_inv_smul,
      Machine.position, hm.handle]
    rfl
  obtain ⟨τ, hτ, hc, hg⟩ := f.carried true t.2 hx (t.1.guess b a)
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, Equiv.Perm.one_apply, if_pos rfl, flatBlock, hτ, hc, hg, one_smul]
  apply point_ext; intro z μ
  have hr (y : e.B → ℂ) : (w.P true • y) m.r = y m.r := by
    rw [hm.r]; exact f.valid.reader y
  have hz : glCast ℂ (f.F true t.2) • (((f.flat true).aff t).act z) =
      SumPoint (w.P true) e.n z x := by
    unfold x
    rw [act_flat, chart, _root_.mul_inv_rev, mul_smul, smul_add, smul_inv_smul, sumPoint_def,
      frac_gsmul]
  rw [Inst.dst, Inst.src, ← mulVec_mulVec, ← mulVec_mulVec, Machine.scan_point, reg_point,
    reg_point, read_point, ← mulVec_mulVec, ← gsmul, hz, Machine.scanM_mulVec,
    scan_read m b a hr hx', mul_add, add_smul]
lemma colored_pulse (b) : f.Colored l (.pulse b) := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = m.pulsePerm b t := by by_contra hn; simp [hn] at h
  subst s
  let x := f.liftPort false t + (f.F false t.2)⁻¹ • signed b (l.x t.1.tag)
  have hx : VecSmall (6 * R) (frac e.n x) := by
    unfold x
    rw [frac_add, frac_gsmul, frac_signed]
    exact ((vals_bound _).add (((l.bounded _).signed b).gsmul (f.bounded false t.2).inv.complex)).mono
      (by
        rw [← max_add_add_right]
        apply max_le <;> linarith [f.log_le, f.range_one])
  have hx' : f.liftPort false (m.pulsePerm b t) = vals (reduce e.n x) := by
    unfold x
    rw [reduce_add, reduce_gsmul, reduce_signed, l.lifts, map_inv,
      liftPort, liftPort, reduce_vals, Machine.pulsePerm_j, Machine.pulsePerm_u, hm.handle,
      smul_add, smul_signed, ← gsmul]
    rw [port, mul_smul, mul_smul, smul_inv_smul, smul_signed]
  obtain ⟨τ, hτ, hc, -⟩ := f.carried false t.2 hx (Classical.ofNonempty)
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, if_pos rfl, flatBlock, one_smul]
  have he : (fun i => (τ.carry i : ℂ)) =
      frac e.n (f.liftPort false (m.pulsePerm b t)) - frac e.n x := by
    rw [hx', hc]
    exact funext (cast_excess x)
  apply point_ext; intro z μ
  rw [← mulVec_mulVec, ← mulVec_mulVec, shift_point, reg_point, reg_point, shift_point,
    Inst.dst, Inst.src, act_flat, act_flat, Machine.pulsePerm_j, Tile.addend, hτ, he]
  apply congrArg (fun z => point z μ)
  unfold x
  simp only [chart, Lifts.point, sumPoint_def, frac_add, frac_gsmul, frac_signed,
    signed_add, smul_add, smul_signed, _root_.mul_inv_rev, map_inv, mul_smul]
  abel
lemma flat_colored (a s t) (h : blk (worn f.flat m.op a) s t ≠ 0) :
    s.1.tag = t.1.tag ∧
    ∃ (τ : e.Tile (7 * R)) (c : ℂ), blk (worn f.flat m.op a) s t =
      c • flatBlock m (w.P false) τ (l.point (w.P false) t.1.tag) a := by
  have h0 : blk (m.op a) s t ≠ 0 := fun he => h (by rw [flat_worn, he, mul_zero, zero_mul])
  suffices f.Colored l a from this s t h0
  cases a with
  | write => exact f.colored_write l
  | step v i => exact f.colored_step l hm v i
  | scan b a => exact f.colored_scan l hm b a
  | pulse b => exact f.colored_pulse l hm b
end Net
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Ideal ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open Real (exp log)
open MatrixApprox
open Compiler (Plays)
section Play
variable {S U V W : Type} [Fintype U] [Fintype V]
public def Sends (A : Matrix (S × V) (S × U) ℂ) (s : S) (x : U → ℂ) (t : S) (y : V → ℂ) : Prop :=
  Plays Aᵀ s x t y
namespace Sends
variable {A : Matrix (S × V) (S × U) ℂ} {s t : S} {x : U → ℂ} {y : V → ℂ}
lemma one [DecidableEq (S × U)] (s : S) (x : U → ℂ) : Sends 1 s x s x := by
  rw [Sends, transpose_one]
  exact Plays.one _ _
lemma then_mul [Fintype S] (h : Sends A s x t y)
    {B : Matrix (S × W) (S × V) ℂ} {u z} (h' : Sends B t y u z) :
    Sends (B * A) s x u z := by
  rw [Sends, transpose_mul]
  exact Plays.mul h h'
variable [DecidableEq S]
omit [Fintype V]
lemma iff_blk :
    Sends A s x t y ↔ ∀ i, blk A i s *ᵥ x = if i = t then y else 0 := by
  constructor
  · intro h i
    funext j
    have e := Plays.coeff h i j
    by_cases hi : t = i
    · subst t; simpa [mulVec, dotProduct, blk_apply, mul_comm] using e
    · simpa [mulVec, dotProduct, blk_apply, mul_comm, hi, Ne.symm hi] using e
  · intro h i j
    have e := congrFun (h i) j
    by_cases hi : t = i
    · subst t; simpa [mulVec, dotProduct, blk_apply, mul_comm] using e
    · simpa [mulVec, dotProduct, blk_apply, mul_comm, hi, Ne.symm hi] using e
lemma route (p : Equiv.Perm S) (B : S → Matrix V U ℂ) (h : B s *ᵥ x = y) :
    Sends (routed p B) s x (p s) y := by
  rw [iff_blk]
  intro i
  rw [blk_routed]
  split
  · exact h
  · simp
end Sends
end Play
variable {e : Layout}
lemma sends_gauge (g : e.Gauge ℂ) (s z μ) :
    Sends g.mat s (point z μ) (g.perm s) (point ((g.aff s).act z) μ) :=
  Sends.route g.perm (fun s => reg (g.aff s)) (reg_point ..)
public structure Paths (w : e.WorldData) where
  T : e.B → GL e.B ℤ
  p : e.B → Equiv.Perm e.J
  L : Matrix e.B e.B ℂ
  bound_T : ∀ a, GLBound e.s (T a)
  bound_L : MatSmall e.s L
  reads_ok : L * reads w.r T = 1
  transport (a j) : w.handle true (p a j) = glCast e.Z (T a) * w.handle false j
  valid : w.Valid
namespace Paths
variable {w : e.WorldData} (f : Paths w)
public def move : Bool → e.B → e.MoveMat ℂ
  | false, a => w.ideal false (f.T a) (f.p a)
  | true, a => w.ideal true (f.T a)⁻¹ (f.p a).symm
public def Simulated (u : w.Param → ℂ) : Prop :=
  ∀ v a, Near (e.moveRank e.B e.J) (-e.goodPrec) (w.atPlace refHom u v a) (f.move v a)
lemma exists_simulated (hw : w.Valid) {u} (h : w.GoodAt u) :
    ∃ f : Paths w, f.Simulated u := by
  obtain ⟨T, p, bt, ⟨L, bl, hl⟩, ht, ho, hr⟩ := h
  refine ⟨⟨T, p, L, bt, bl, hl, ht, hw⟩, ?_⟩
  rintro (_ | _) a
  · exact ho a
  · exact hr a
public def Tdr (a : e.B) := w.action false (f.T a)
public def perm (a : e.B) : Equiv.Perm e.Sector :=
  Equiv.prodCongr (Equiv.refl _) (f.p a)
lemma copied_ideal (v) (T : GL e.B ℤ) (p : Equiv.Perm e.J) :
    copied (w.ideal v T p) =
      routed (Equiv.prodCongr (Equiv.refl e.Slot) p)
        (fun _ => registerMat e (w.action v T).val) := by
  ext ⟨⟨s,i⟩,u⟩ ⟨⟨t,j⟩,x⟩
  by_cases h : s = t <;> simp [copied, World.ideal, routed, h]
variable (M : Matrix e.B e.B ℂ)
public def memoryGain : Bool → Matrix e.Memory e.B ℂ
  | false => Matrix.fromRows M (-1)
  | true => Matrix.fromRows (-M) 0
public def dial : e.Control ℂ where
  speed b a i := (memoryGain M b * f.L) i a / e.n
  pen := (w.P false).val
lemma bound_speed {r} (hr : 0 ≤ r) (hm : MatSmall r M) (b a) :
    VecSmall (r + 2 * e.s) ((f.dial M).speed b a) := by
  have hmem : MatSmall r (memoryGain M b) := by
    cases b
    · rintro (i | i)
      · exact hm i
      · exact (MatSmall.one.neg.mono hr) i
    · rintro (i | i)
      · exact hm.neg i
      · exact MatSmall.zero i
  have hp : MatSmall (r + 2 * e.s) (memoryGain M b * f.L) :=
    (hmem.mul f.bound_L).mono (by linarith [e.log_cardB])
  intro i
  rw [dial, norm_div, Complex.norm_natCast]
  exact le_trans (div_le_self (norm_nonneg _) (by exact_mod_cast NeZero.one_le ..)) (hp i a)
public def gain (b : Bool) (Z : e.B → ℂ) (a : e.B) : e.Memory → ℂ :=
  ((e.n : ℂ) * (glCast ℂ (f.T a) • Z) w.r) • (f.dial M).speed b a
lemma sum_gain (b Z) : ∑ a, f.gain M b Z a = memoryGain M b *ᵥ Z := by
  have h := show (memoryGain M b * f.L) *ᵥ (reads w.r f.T *ᵥ Z) = memoryGain M b *ᵥ Z by
    rw [mulVec_mulVec, Matrix.mul_assoc, f.reads_ok, Matrix.mul_one]
  rw [← h]
  funext i
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  change ((e.n : ℂ) * (reads w.r f.T *ᵥ Z) a) * ((memoryGain M b * f.L) i a / e.n) =
    (memoryGain M b * f.L) i a * (reads w.r f.T *ᵥ Z) a
  have hn : (e.n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne e.n
  rw [mul_comm (e.n : ℂ), mul_assoc, mul_div_cancel₀ _ hn, mul_comm]
public structure Ideal (m : e.Machine ℂ) : Prop where
  handle : m.handle = w.handle
  r : m.r = w.r
  move : m.move = f.move
  ctl : m.ctl = f.dial M
public structure Correct (m : e.Machine ℂ) (s : e.Sector) (b : Bool) (x : e.B → ℤ) : Prop where
  lift : reduce e.n x = m.position false s
  guess (a) : (s.1.guess b a).val = excess e.n (f.T a • x) w.r
namespace Ideal
variable {f M} {m : e.Machine ℂ} (hi : f.Ideal M m)
include hi
lemma sends_out (a s z μ) :
    Sends (m.op (.step false a)) s (point z μ)
      (f.perm a s) (point (f.Tdr a • z) μ) := by
  rw [Machine.op, hi.move, Paths.move, copied_ideal]
  exact Sends.route _ _ (regPoint_eq ..)
lemma sends_return (a s z μ) :
    Sends (m.op (.step true a)) (f.perm a s) (point (f.Tdr a • z) μ)
      s (point z μ) := by
  have h : w.action true (f.T a)⁻¹ = (f.Tdr a)⁻¹ := by
    simp [Tdr, World.action, mul_assoc]
  rw [Machine.op, hi.move, Paths.move, copied_ideal, h]
  generalize he : (f.perm a) s = t
  rw [← (f.perm a).symm_apply_apply s, he]
  apply Sends.route
  rw [regPoint_eq, ← gsmul, inv_smul_smul]
variable {s : e.Sector} {b : Bool} {x : e.B → ℤ}
lemma sends_scan (hc : f.Correct m s b x) (a z μ) :
    Sends (m.op (.scan b a)) (f.perm a s) (point (f.Tdr a • z) μ)
      (f.perm a s)
      (point (f.Tdr a • z) (μ + f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  rw [Machine.op]
  apply Sends.route
  have hx : reduce e.n (f.T a • x) = m.position true (f.perm a s) := by
    rw [reduce_gsmul, hc.lift, Machine.position, Machine.position, hi.handle]
    change glCast e.Z (f.T a) • (w.handle false s.2 • s.1.u) =
      w.handle true (f.p a s.2) • s.1.u
    rw [f.transport, mul_smul]
  have hp (y : e.B → ℂ) : (w.P (!false) • y) m.r = y m.r := by
    rw [hi.r]; exact f.valid.reader y
  rw [Machine.scan_point, scan_read m b a hp hx, hi.r,
    show (f.perm a s).1 = s.1 from rfl, hc.guess, sub_self, add_zero, Tdr,
    sumPoint_action, hi.ctl]
  rfl
lemma sends_scanList (hc : f.Correct m s b x) (a z μ) :
    Sends (m.run (scanList b a)) s (point z μ)
      s (point z (μ + f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  simp only [scanList, Machine.run_cons, Machine.run_nil, mul_one]
  exact ((hi.sends_out a s z μ).then_mul (hi.sends_scan hc a z μ)).then_mul
    (hi.sends_return a s z _)
lemma sends_many (hc : f.Correct m s b x) (z μ) (l : List e.B) (hl : l.Nodup) :
    Sends (m.run (l.flatMap (scanList b))) s (point z μ)
      s (point z (μ + ∑ a ∈ l.toFinset, f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  induction l with
  | nil =>
    simp only [List.flatMap_nil, Machine.run_nil, List.toFinset_nil, Finset.sum_empty, add_zero]
    exact Sends.one _ _
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, Machine.run_append, List.toFinset_cons,
      Finset.sum_insert (by simpa), add_comm (f.gain M b _ a), ← add_assoc]
    exact (ih hl).then_mul (hi.sends_scanList hc a z _)
end Ideal
public def place (w : e.WorldData) (x : e.B → ℤ) (Z : e.B → ℂ) : e.B → ℂ :=
  w.P false • (Z - frac e.n x)
lemma sumPoint_place (x Z) :
    SumPoint (w.P false) e.n (place w x Z) x = Z := by simp [sumPoint_def, place]
namespace Ideal
variable {f M} {m : e.Machine ℂ} (hi : f.Ideal M m)
  {s : e.Sector} {x : e.B → ℤ}
include hi
lemma sweep {b} (hc : f.Correct m s b x) (Z μ) :
    Sends (m.run (e.sweepList b)) s (point (place w x Z) μ)
      s (point (place w x Z) (μ + memoryGain M b *ᵥ Z)) := by
  simpa only [sweepList, Finset.toList_toFinset, sumPoint_place, sum_gain] using
    hi.sends_many hc (place w x Z) μ Finset.univ.toList (Finset.nodup_toList _)
lemma write (s x Z p q) :
    Sends (m.op .write) s (point (place w x Z) (Sum.elim p q))
      s (point (place w x (Z+q)) (Sum.elim p q)) := by
  rw [Machine.op, hi.ctl]
  apply Sends.route
  rw [write_point, Sum.elim_comp_inr]
  unfold place
  rw [add_sub_right_comm, smul_add]
  rfl
omit hi in
lemma pulse_pair (w : e.WorldData) (m : e.Machine ℂ) (s : e.Sector) (x y Z) :
    let t := m.pulsePerm false s
    let W := SumPoint (w.P false) e.n (m.η s.1.tag) y
    let z := place w x Z
    let z' := place w (x+y) (Z+W)
    (∀ μ, Sends (m.op (.pulse false)) s (point z μ) t (point z' μ)) ∧
    (∀ μ, Sends (m.op (.pulse true)) t (point z' μ) s (point z μ)) := by
  intro t W z z'
  have hz : z' = z + m.η s.1.tag := by
    unfold z z' W place
    simp only [sumPoint_def, frac_add, smul_sub, smul_add, smul_inv_smul]
    abel
  constructor
  · intro μ
    rw [Machine.op]
    apply Sends.route
    rw [shift_point, signed_false, hz]
  · intro μ
    have hst : m.pulsePerm true t = s := m.pulsePerm_cancel _
    rw [Machine.op]
    conv => arg 4; rw [← hst]
    apply Sends.route
    rw [shift_point, signed_true, show t.1.tag = s.1.tag from rfl, hz, add_neg_cancel_right]
lemma execution {y}
    (hc : f.Correct m s false x)
    (hc' : f.Correct m (m.pulsePerm false s) true (x+y))
    (v p q) :
    let W := SumPoint (w.P false) e.n (m.η s.1.tag) y
    Sends m.full s (point (place w x (-v)) (Sum.elim p q))
      s (point (place w x q) (Sum.elim (p - M *ᵥ W) v)) := by
  intro W
  let Z := -v + q
  have hw := hi.write s x (-v) p q
  have h1 := hi.sweep hc Z (Sum.elim p q)
  have e1 : Sum.elim p q + memoryGain M false *ᵥ Z = Sum.elim (p + M *ᵥ Z) v := by
    rw [memoryGain, fromRows_mulVec, neg_mulVec, one_mulVec, ← Sum.elim_add_add,
      show q + -Z = v by unfold Z; abel]
  rw [e1] at h1
  obtain ⟨hp, hp'⟩ := pulse_pair w m s x y Z
  have h2 := hi.sweep hc' (Z+W) (Sum.elim (p + M *ᵥ Z) v)
  have e2 : Sum.elim (p + M *ᵥ Z) v + memoryGain M true *ᵥ (Z+W) =
      Sum.elim (p - M *ᵥ W) v := by
    rw [memoryGain, fromRows_mulVec, neg_mulVec, zero_mulVec, mulVec_add M Z W,
      ← Sum.elim_add_add, add_zero]
    exact congrArg (fun u => Sum.elim u v) (by abel)
  rw [e2] at h2
  have hw' := hi.write s x Z (p - M *ᵥ W) v
  rw [show Z + v = q by unfold Z; abel] at hw'
  simp only [Machine.full, recipe, Machine.run_append, Machine.run_cons,
    Machine.run_nil, mul_one, mul_assoc]
  exact ((((hw.then_mul h1).then_mul (hp _)).then_mul h2).then_mul (hp' _)).then_mul hw'
end Ideal
end Paths
public abbrev Idle (e : Layout) := (e.B → e.Z) × e.Clock × e.J
public abbrev Aux (e : Layout) := e.Idle × e.Guess
public def form (tag : e.SampleIdx) (q : e.Aux) : e.Sector :=
  (⟨tag, q.1.1, q.1.2.1, q.2⟩, q.1.2.2)
public def idle (s : e.Sector) : e.Idle := (s.1.u, s.1.S, s.2)
public def aux (s : e.Sector) : e.Aux := (idle s, s.1.guess)
public def sectorEquiv (e : Layout) : e.Sector ≃ e.SampleIdx × e.Aux where
  toFun s := (s.1.tag, aux s)
  invFun p := form p.1 p.2
@[simp] lemma form_tag (t : e.SampleIdx) (q) : (form t q).1.tag = t := rfl
@[simp] lemma aux_form (t : e.SampleIdx) (q) : aux (form t q) = q := rfl
@[simp] lemma form_aux (s : e.Sector) : form s.1.tag (aux s) = s := rfl
lemma sum_sector {X : Type} [AddCommMonoid X] (f : e.Sector → X) :
    ∑ s, f s = ∑ t : e.SampleIdx, ∑ q : e.Aux, f (form t q) := by
  rw [← Equiv.sum_comp e.sectorEquiv.symm f, Fintype.sum_prod_type]
  rfl
namespace Paths
public def posLift (w : e.WorldData) (i : e.Idle) : e.B → ℤ :=
  vals (w.handle false i.2.2 • i.1)
public def guesses {w : e.WorldData} (f : Paths w) (i : e.Idle) (y : e.B → ℤ)
    (hy : VecSmall e.s (frac e.n y)) :
    {g : e.Guess // ∀ b a, (g b a).val =
      excess e.n (f.T a • (if b then posLift w i + y else posLift w i)) w.r} := by
  let u (b : Bool) := if b then posLift w i + y else posLift w i
  suffices h : ∀ b a, ‖excess e.n (f.T a • u b) w.r‖ ≤ exp (5 * e.s) from
    ⟨fun b a => mkCarry e (h b a), fun _ _ => rfl⟩
  have hs := e.one_le_s
  intro b a
  have hp : VecSmall 0 (frac e.n (posLift w i)) := vals_bound _
  have hu : VecSmall ((e.s : ℝ) + 1) (frac e.n (u b)) := by
    cases b
    · exact hp.mono (by positivity)
    · unfold u; rw [if_pos rfl, frac_add]
      exact (hp.add hy).mono (by rw [max_eq_right (by positivity : (0:ℝ) ≤ e.s)])
  have hv : VecSmall (4*e.s) (frac e.n (f.T a • u b)) := by
    rw [frac_gsmul]
    exact (hu.gsmul (f.bound_T a).complex).mono (by linarith [e.log_cardB])
  exact (excess_bound hv).mono (by rw [← max_add_add_right]; apply max_le <;> linarith) w.r
public def output (w : e.WorldData) : e.Gauge ℂ where
  perm := 1
  aff s := ⟨(w.P false)⁻¹, frac e.n (posLift w (idle s))⟩
public def encoder (w : e.WorldData) : e.Gauge ℂ where
  perm := 1
  aff s := ⟨-w.P false, -(w.P false • frac e.n (posLift w (idle s)))⟩
lemma act_output (w : e.WorldData) (s Z) :
    ((output w).aff s).act (place w (posLift w (idle s)) Z) = Z :=
  sumPoint_place (w := w) _ _
lemma act_encoder (w : e.WorldData) (s v) :
    ((encoder w).aff s).act v = place w (posLift w (idle s)) (-v) := by
  simp only [encoder, place, smul_sub, smul_neg, AGL.act, Units.val_neg, neg_mulVec]
  rfl
lemma output_tame {w : e.WorldData} (hw : w.Valid) : (output w).Tame (5 * e.s) := by
  have h := (hw.P_bound false).inv
  have hs := e.one_le_s
  constructor
  · exact fun _ => h.mono (by linarith)
  · exact fun _ => (vals_bound _).mono (by positivity)
  · intro s; rw [AGL.offset_inv]
    exact ((vals_bound _).gsmul h.inv).neg.mono (by linarith [e.log_cardB])
lemma encoder_tame {w : e.WorldData} (hw : w.Valid) : (encoder w).Tame (5 * e.s) := by
  have h := hw.P_bound false
  have hs := e.one_le_s
  have hn : GLBound e.s (-w.P false) := by
    constructor
    · exact h.mat.neg
    · rw [_root_.inv_neg]
      exact h.inv.mat.neg
  have hv (s : e.Sector) : VecSmall (2 * e.s) ((encoder w).aff s).offset :=
    ((vals_bound _).gsmul h).neg.mono (by linarith [e.log_cardB])
  constructor
  · exact fun _ => hn.mono (by linarith)
  · exact fun s => (hv s).mono (by linarith)
  · intro s; rw [AGL.offset_inv]
    exact ((hv s).gsmul hn.inv).neg.mono (by linarith [e.log_cardB])
variable {w : e.WorldData} {m : e.Machine ℂ} (f : Paths w)
public def pick (l : Lifts m e.s) : (e.Idle × e.SampleIdx) ↪ e.Sector where
  toFun u := form u.2 (u.1, (f.guesses u.1 (l.x u.2) (l.bounded u.2)).val)
  inj' _ _ h := Prod.ext (congrArg idle h) (congrArg (fun s : e.Sector => s.1.tag) h)
lemma pick_tag (l : Lifts m e.s) (i t) : (f.pick l (i,t)).1.tag = t := rfl
variable {f} {M : Matrix e.B e.B ℂ}
lemma Ideal.sends (hi : f.Ideal M m) (l : Lifts m e.s) (i t v p q) :
    let s := f.pick l (i,t)
    Sends (twist (output w) (encoder w)⁻¹ m.full)
      s (point v (Sum.elim p q))
      s (point q (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)) := by
  intro s
  let x := posLift w i
  have hx : reduce e.n x = m.position false s := by
    rw [Machine.position, hi.handle]
    exact reduce_vals _
  have hg := (f.guesses i (l.x t) (l.bounded t)).property
  have hc : f.Correct m s false x := ⟨hx, hg false⟩
  have hc' : f.Correct m (m.pulsePerm false s) true (x + l.x t) := by
    refine ⟨?_, hg true⟩
    rw [Machine.position_pulsePerm, reduce_add, hx, l.lifts]
    rfl
  have he := sends_gauge (encoder w) s v (Sum.elim p q)
  rw [act_encoder] at he
  have ho := sends_gauge (output w) s (place w (posLift w (idle s)) q)
    (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)
  rw [act_output] at ho
  rw [twist, inv_inv, mul_assoc]
  exact (he.then_mul (hi.execution hc hc' v p q)).then_mul ho
end Paths
public def mask (T : Finset e.SampleIdx) : e.FullMat ℂ :=
  diagonal (fun i => if i.1.1.tag ∈ T then 1 else 0)
lemma mul_mask (A : e.FullMat ℂ) (T : Finset e.SampleIdx) (i j) :
    (A * mask T) i j = if j.1.1.tag ∈ T then A i j else 0 := by
  simp [mask, mul_ite]
lemma mask_univ : mask (Finset.univ : Finset e.SampleIdx) = 1 := by
  ext; simp [mask, diagonal_apply, Matrix.one_apply]
lemma mask_bound (T : Finset e.SampleIdx) : MatSmall 0 (mask T) := by
  apply MatSmall.diagonal; intro i
  split <;> simp
lemma blk_mask (T : Finset e.SampleIdx) (A : e.FullMat ℂ) (i j) :
    blk (A * mask T) i j = if j.1.tag ∈ T then blk A i j else 0 := by
  ext
  rw [blk_apply, mul_mask]
  split <;> rfl
lemma Paths.Ideal.sends_mask {w : e.WorldData} {f : Paths w} {M m}
    (hi : f.Ideal M m) (l : Lifts m e.s) {T : Finset e.SampleIdx} (i) {t} (ht : t ∈ T) (v p q) :
    let s := f.pick l (i,t)
    Sends (twist (Paths.output w) (Paths.encoder w)⁻¹ (m.full * mask T))
      s (point v (Sum.elim p q))
      s (point q (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)) := by
  intro s
  rw [Sends.iff_blk]
  intro j
  have h := Sends.iff_blk.mp (hi.sends l i t v p q) j
  have hb (A) : blk (twist (Paths.output w) (Paths.encoder w)⁻¹ A) j s =
      reg ((Paths.output w).aff j) * blk A j s * reg ((Paths.encoder w)⁻¹.aff s)⁻¹ :=
    blk_twist (Paths.output w) (Paths.encoder w)⁻¹ A j s
  rw [hb, blk_mask, if_pos (show s.1.tag ∈ T from ht), ← hb]
  exact h
section Mixer
open scoped Kronecker
public def sampleMatrix (L : Matrix e.SampleIdx e.SampleIdx ℂ) :
    Matrix e.Sector e.Sector ℂ :=
  Matrix.of fun i j => if aux i = aux j then L i.1.tag j.1.tag else 0
public def mixer (L : Matrix e.SampleIdx e.SampleIdx ℂ) : e.FullMat ℂ :=
  sampleMatrix L ⊗ₖ (1 : Matrix e.MonIdx e.MonIdx ℂ)
lemma mixer_bound {r} {L : Matrix e.SampleIdx e.SampleIdx ℂ}
    (h : MatSmall r L) : MatSmall r (mixer L) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  simp only [mixer, sampleMatrix, kroneckerMap_apply, of_apply, Matrix.one_apply]
  split
  · split
    · rw [mul_one]; exact h ..
    · simpa using (Real.exp_pos r).le
  · simpa using (Real.exp_pos r).le
variable (L R : Matrix e.SampleIdx e.SampleIdx ℂ) (A : e.FullMat ℂ)
lemma mixer_left (i j u v) :
    blk (mixer L * A) (form i u) (form j v) =
      ∑ k, L i k • blk A (form k u) (form j v) := by
  rw [blk_mul, sum_sector]
  simp only [mixer, blk_kronecker, sampleMatrix]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_eq_single u]
  · simp
  · intro q h
    simp [Ne.symm h]
lemma mixer_right (i j u v) :
    blk (A * mixer R) (form i u) (form j v) =
      ∑ k, R k j • blk A (form i u) (form k v) := by
  rw [blk_mul, sum_sector]
  simp only [mixer, blk_kronecker, sampleMatrix]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_eq_single v]
  · simp
  · intro q h
    simp [h]
end Mixer
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Resample ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix Grid MatrixApprox MvPolynomial
variable {B : Type} [Fintype B]
variable {D d : ℕ} {h : ℝ}
variable {x : B → Fin D → ℂ} {y : B → Fin d → ℂ}
private def kernel (x : B → Fin D → ℂ) (y : B → Fin d → ℂ) :
    Matrix (B → Fin d) (B → Fin D) ℂ :=
  .of fun i j => eval (fun b => y b (i b)) (mvL x j)
private lemma equation [DecidableEq B]
    (hx : ∀ b, Function.Injective (x b)) (hy : ∀ b, Function.Injective (y b))
    (f : MvPolynomial B ℂ) (hf : f.totalDegree + d ≤ D) (i j : B → Fin d) :
    ∑ t : B → Fin D, kernel x y i t * eval (fun b => x b (t b)) f * kernel y x t j
      = if i = j then eval (fun b => y b (i b)) f else 0 := by
  have deg (b : B) : degreeOf b (f * mvL y j) < Fintype.card (Fin D) := by
    rw [Fintype.card_fin]
    apply (degreeOf_mul_le ..).trans_lt
    refine lt_of_lt_of_le ?_ hf
    apply add_lt_add_of_le_of_lt (degreeOf_le_totalDegree ..)
    simpa only [Fintype.card_fin] using degreeOf_mvL y j b
  have H := eval_mvL_interp hx deg (fun b => y b (i b))
  simp only [map_mul, eval_mvL_grid _ hy, mul_ite, mul_one, mul_zero] at H
  rw [← H]
  apply Finset.sum_congr rfl
  intro t _
  simp only [kernel, of_apply]
  ac_rfl
private lemma kernel_small {A : ℕ} (ha : 2 ≤ A) (hb : Fintype.card B ≤ A)
    (hh : 1 ≤ h) (hx : ∀ b, Tame h (x b)) (hy : ∀ b, Tame h (y b)) (hD : D ≤ A) :
    MatSmall ((A : ℝ)^6 * h) (kernel x y) := by
  have hn : 0 ≤ h := zero_le_one.trans hh
  intro i j
  refine (norm_eval_mvL hx hn (fun b => (hy b).norm_le (i b)) j).trans
    (Real.exp_le_exp.mpr ?_)
  rw [Fintype.card_fin]
  calc
    _ ≤ A * ((A:ℝ) * (4*h) + (A:ℝ)*h) := by
      gcongr
      · linarith only [hh]
      · omega
    _ = (A:ℝ)^2 * 5 * h := by ring
    _ ≤ (A:ℝ)^2 * (A:ℝ)^4 * h := by
      have : (5:ℝ) ≤ (A:ℝ)^4 := (show (5:ℝ) ≤ 2^4 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ha) _)
      gcongr
    _ = _ := by ring
theorem resample [DecidableEq B]
    (hD : 2 ≤ D) (hb : Fintype.card B ≤ D) (hh : 1 ≤ h) (hd : d + d ≤ D)
    (hx : ∀ b, Tame h (x b)) (hy : ∀ b, Tame h (y b)) :
    ∃ (L : Matrix (B → Fin d) (B → Fin D) ℂ) (R : Matrix (B → Fin D) (B → Fin d) ℂ),
      MatSmall ((D : ℝ)^6 * h) L ∧ MatSmall ((D : ℝ)^6 * h) R ∧
      ∀ f : MvPolynomial B ℂ, f.totalDegree ≤ D / 2 → ∀ i j,
        ∑ t : B → Fin D, L i t * eval (fun b => x b (t b)) f * R t j
          = if i = j then eval (fun b => y b (i b)) f else 0 := by
  refine ⟨_, _, kernel_small hD hb hh hx hy le_rfl,
    kernel_small hD hb hh hy hx (by omega), fun f hf =>
    equation (fun b => (hx b).injective) (fun b => (hy b).injective) f (by omega)⟩
end OAI.NumberTheory.Transcendence.Mobile
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Polynomial ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open PolyAction
open Compiler (Kernel Expands)
open MvPolynomial (totalDegree eval C)
variable {e : Layout}
public abbrev Coeff (e : Layout) := MvPolynomial e.B ℂ
public abbrev PBlock (e : Layout) := Matrix e.MonIdx e.MonIdx e.Coeff
public structure BlockDeg (k : ℕ) (A : e.PBlock) : Prop where
  triangular : ∀ m n, A m n ≠ 0 → n.val.degree ≤ m.val.degree
  row : ∀ m n, (A m n).totalDegree ≤ m.val.degree * k
namespace BlockDeg
variable {A B : e.PBlock} {k l : ℕ}
lemma zero : BlockDeg k (0 : e.PBlock) where
  triangular := by simp
  row := by simp
lemma add (ha : BlockDeg k A) (hb : BlockDeg k B) : BlockDeg k (A+B) where
  triangular m n h := by
    by_cases h' : A m n = 0
    · exact hb.triangular m n (by simpa [h'] using h)
    · exact ha.triangular m n h'
  row m n := (MvPolynomial.totalDegree_add ..).trans (max_le (ha.row m n) (hb.row m n))
lemma sum {I : Type} [Fintype I] {A : I → e.PBlock} (h : ∀ i, BlockDeg k (A i)) :
    BlockDeg k (∑ i, A i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)
lemma mul (ha : BlockDeg k A) (hb : BlockDeg l B) : BlockDeg (k+l) (A*B) where
  triangular m n h := by
    rw [mul_apply] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (hb.triangular _ _ (right_ne_zero_of_mul hi)).trans
      (ha.triangular _ _ (left_ne_zero_of_mul hi))
  row m n := by
    rw [mul_apply, Nat.mul_add]
    apply (MvPolynomial.totalDegree_finsetSum ..).trans
    apply Finset.sup_le; intro i _
    by_cases h : A m i = 0
    · simp [h]
    · exact (MvPolynomial.totalDegree_mul ..).trans (add_le_add (ha.row ..)
        ((hb.row ..).trans (Nat.mul_le_mul_right l (ha.triangular _ _ h))))
lemma base (A : Matrix e.MonIdx e.MonIdx ℂ)
    (h : ∀ m n, A m n ≠ 0 → n.val.degree ≤ m.val.degree) :
    BlockDeg k (A.map C) where
  triangular m n h' := h m n (by intro he; simp [he] at h')
  row := by simp
lemma shift {z : e.B → e.Coeff} (hz : ∀ i, (z i).totalDegree ≤ k) :
    BlockDeg k (shiftMat z) where
  triangular _ _ h := degree_le_of_affMat h
  row m n := by
    rw [shiftMat, affMat]
    apply totalDegree_subMat_le
    intro i
    apply coeff_affine_prop (fun f => totalDegree f ≤ k) (by simp)
    · intro j
      rw [Matrix.one_apply]
      split <;> simp
    · cases i <;> simp [hz]
end BlockDeg
public def shiftPoly (A : Matrix e.B e.B ℂ) (b : Bool) (c : e.B → ℂ) : e.PBlock :=
  shiftMat (affine (signed b A) c)
lemma shiftPoly_deg (A : Matrix e.B e.B ℂ) (b c) :
    BlockDeg 1 (shiftPoly A b c) :=
  BlockDeg.shift (totalDegree_affine_le _ _)
lemma eval_shiftPoly (A : Matrix e.B e.B ℂ) (b c) (x : e.B → ℂ) :
    (shiftPoly A b c).map (eval x) = shiftMat (signed b (A *ᵥ x) + c) := by
  rw [shiftPoly, map_shiftMat]
  congr 1
  funext i
  rw [Function.comp_apply, eval_affine]
  cases b <;> simp [neg_mulVec]
lemma eval_const {I J : Type} (A : Matrix I J ℂ) (x : e.B → ℂ) :
    (A.map C).map (eval x) = A := by ext; simp
lemma expands_of_colored {S B U V : Type} {W : S → B → ℂ}
    {K : Kernel B V U} {A : Matrix (S × V) (S × U) ℂ}
    (h : ∀ i j, blk A i j ≠ 0 → W i = W j ∧
      ∃ (t : K.Tag) (c : ℂ), blk A i j = c • (K.ker t).map (eval (W j))) :
    Expands W K A := by
  classical
  have he (i j : S) : ∃ f : K.Tag → ℂ, (∀ t, f t ≠ 0 → W i = W j) ∧
      ∀ v u, blk A i j v u = ∑ t, f t * eval (W i) (K.ker t v u) := by
    by_cases hz : blk A i j = 0
    · exact ⟨fun _ => 0, by simp, by simp [hz]⟩
    obtain ⟨hw, t, c, hb⟩ := h i j hz
    exact ⟨fun x => if t = x then c else 0, fun _ _ => hw, by simp [hb, ite_mul, hw]⟩
  choose f hf heq using he
  exact ⟨fun t => Matrix.of (fun i j => f i j t), fun t i j => hf i j t, heq⟩
lemma flat_poly (m : e.Machine ℂ) (P : GL e.B ℂ) {r} (t : e.Tile r) (a) :
    ∃ Q : e.PBlock, (∀ i j, (Q i j).totalDegree ≤ e.deg) ∧
      ∀ W, Q.map (eval W) = flatBlock m P t W a := by
  cases a
  case pulse b =>
    refine ⟨shiftPoly (glCast ℂ t.frame)⁻¹.val b (fun i => t.carry i), ?_, ?_⟩
    · intro i j
      exact ((shiftPoly_deg ..).row i j).trans (by simpa using i.le)
    · intro W
      rw [eval_shiftPoly, flatBlock, Tile.addend, smul_signed, gsmul]
  all_goals
    simp only [flatBlock]
    refine ⟨Matrix.map _ C, ?_, fun W => eval_const _ W⟩
    simp
namespace Net
variable {w : e.WorldData} {R : ℝ} (f : Net w R) {m : e.Machine ℂ}
lemma opcode_expands (l : Lifts m R) (hm : f.Local m) (a) :
    ∃ K : Kernel e.B e.MonIdx e.MonIdx, K.LowDeg e.deg ∧
      K.size = Fintype.card (e.Tile (7 * R)) ∧
      Expands (fun s => l.point (w.P false) s.1.tag) K (worn f.flat m.op a) := by
  choose Q hq he using fun t : e.Tile (7 * R) => flat_poly m (w.P false) t a
  refine ⟨⟨_, Q⟩, hq, rfl, expands_of_colored ?_⟩
  intro i j h
  obtain ⟨hw, t, c, hb⟩ := f.flat_colored l hm a i j h
  rw [← he] at hb
  exact ⟨congrArg _ hw, t, c, hb⟩
lemma flat_expands (l : Lifts m R) (hm : f.Local m) :
    ∃ K : Kernel e.B e.MonIdx e.MonIdx, K.LowDeg (e.recipe.length * e.deg) ∧
      K.size = (Fintype.card (e.Tile (7 * R))) ^ e.recipe.length ∧
      Expands (fun s => l.point (w.P false) s.1.tag) K
        (twist (f.flat false) (f.flat false) m.full) := by
  rw [twist_full]
  generalize e.recipe = li
  induction li with
  | nil =>
    simp only [List.length_nil, zero_mul, pow_zero, List.map_nil, List.prod_nil]
    exact ⟨Kernel.constant _ 1, Kernel.constant_lowDeg _ _, Kernel.size_constant .., Expands.one⟩
  | cons a li ih =>
    obtain ⟨K, dk, sk, hk⟩ := f.opcode_expands l hm a
    obtain ⟨L, dl, sl, hl⟩ := ih
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ e.deg]
    exact ⟨_, dk.mul dl, by rw [Kernel.size_mul, sk, sl, pow_succ'], hk.mul hl⟩
end Net
public abbrev Points (e : Layout) := e.SampleIdx → e.B → ℂ
public def Machine.playfield (m : e.Machine ℂ) (N : Matrix e.B e.B ℂ) (W : e.Points) :
    e.Machine ℂ :=
  { m with tagLabel := 0
           η := fun i => N *ᵥ W i }
public def Slices (k : ℕ) (A : e.Points → e.FullMat ℂ) : Prop :=
  ∀ u v : e.Aux, ∃ Q : e.PBlock,
    BlockDeg k Q ∧
    ∀ W i j, blk (A W) (form i u) (form j v) =
      if i = j then Q.map (eval (W j)) else 0
lemma Slices.mul {k l} {A B : e.Points → e.FullMat ℂ}
    (hA : Slices k A) (hB : Slices l B) : Slices (k+l) (fun W => A W * B W) := by
  intro u v
  choose P dp hp using fun w => hA u w
  choose Q dq hq using fun w => hB w v
  refine ⟨∑ w, P w * Q w, BlockDeg.sum (fun w => (dp w).mul (dq w)), ?_⟩
  intro W i j
  rw [blk_mul, sum_sector, Finset.sum_comm]
  simp only [hp, hq, hMul_ite, Matrix.mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split
  · simp only [← RingHom.mapMatrix_apply, _root_.map_sum, _root_.map_mul]
  · simp
lemma slices_of {k} {A : e.Points → e.FullMat ℂ}
    (h : ∀ u v : e.Aux, ∃ (p : Prop) (_ : Decidable p) (Q : e.PBlock),
      BlockDeg k Q ∧
      ∀ W i j, blk (A W) (form i u) (form j v) =
        if i = j ∧ p then Q.map (eval (W j)) else 0) :
    Slices k A := by
  intro u v
  obtain ⟨p, _, Q, dq, hq⟩ := h u v
  by_cases hp : p
  · exact ⟨Q, dq, by simp [hq, hp]⟩
  · exact ⟨0, BlockDeg.zero, by simp [hq, hp]⟩
lemma form_eq_iff (i j : e.SampleIdx) (u v) :
    form i u = form j v ↔ i = j ∧ u = v :=
  (e.sectorEquiv.symm.injective.eq_iff (a := (i,u)) (b := (j,v))).trans (by simp)
lemma slices_one : Slices 0 (fun _ : e.Points => 1) := by
  apply slices_of
  intro u v
  refine ⟨u = v, inferInstance, Matrix.map 1 C, BlockDeg.base 1 ?_, ?_⟩
  · intro i j h
    have : i = j := by by_contra he; simp [he] at h
    subst i; exact le_rfl
  · intro W i j
    simp only [blk_one, form_eq_iff, eval_const]
public instance k_pos : NeZero e.k := by
  have : (0:ℝ) < e.k := (Real.exp_pos _).trans_le e.valid.k_ge
  exact ⟨by exact_mod_cast this.ne'⟩
public instance deg_pos : NeZero (e.D e.B) := by
  constructor
  have hb := e.valid.b_pos
  have hk := NeZero.pos e.k
  unfold Config.D
  positivity
namespace Machine
variable (m : e.Machine ℂ) (N : Matrix e.B e.B ℂ)
lemma slices_write : Slices 0 (fun W => (m.playfield N W).op .write) := by
  apply slices_of
  intro u v
  refine ⟨u = v, inferInstance, (writeMat m.ctl.pen).map C,
    BlockDeg.base _ (fun _ _ h => degree_le_of_affMat h), ?_⟩
  intro W i j
  simp only [op, blk_routed, Equiv.Perm.one_apply, form_eq_iff, eval_const]
  rfl
lemma slices_scan (b a) : Slices 0 (fun W => (m.playfield N W).op (.scan b a)) := by
  apply slices_of
  intro u v
  refine ⟨u = v, inferInstance, (m.scanMat b a (form (fun _ => 0) v)).map C,
    BlockDeg.base _ (fun _ _ h => degree_le_of_affMat h), ?_⟩
  intro W i j
  simp only [op, blk_routed, Equiv.Perm.one_apply, form_eq_iff, eval_const]
  rfl
lemma slices_pulse (b) : Slices 1 (fun W => (m.playfield N W).op (.pulse b)) := by
  apply slices_of
  intro u v
  let v' := aux ((m.playfield N 0).pulsePerm b (form (fun _ => 0) v))
  refine ⟨u = v', inferInstance, shiftPoly N b 0, shiftPoly_deg N b 0, ?_⟩
  intro W i j
  have e' : (m.playfield N W).pulsePerm b (form j v) = form j v' := rfl
  simp only [op, blk_routed, e', form_eq_iff, eval_shiftPoly, add_zero]
  rfl
variable {m} {w : e.WorldData} {R : ℝ} {f : Net w R}
    (h : m.move = f.move)
include h
lemma slices_step (s a) : Slices 0 (fun W => (m.playfield N W).op (.step s a)) := by
  apply slices_of
  intro u v
  let t : e.SampleIdx := fun _ => 0
  let P := blk (m.move s a) (form t u).2 (form t v).2
  refine ⟨(form t u).1 = (form t v).1, inferInstance, P.map C, BlockDeg.base _ ?_, ?_⟩
  · intro i j hp
    unfold P at hp
    rw [h, Net.blk_move, Matrix.smul_apply, smul_eq_mul] at hp
    exact degree_le_of_affMat (right_ne_zero_of_mul hp)
  · intro W i j
    have e' : (form i u).1 = (form j v).1 ↔ i = j ∧ (form t u).1 = (form t v).1 := by
      simp [form]
    simp only [op, blk_copied, e', eval_const]
    rfl
lemma slices_sweep (b) : Slices 0 (fun W => (m.playfield N W).run (e.sweepList b)) := by
  unfold sweepList
  generalize (Finset.univ : Finset e.B).toList = li
  induction li with
  | nil => exact slices_one
  | cons a li ih =>
    exact (slices_step N h true a).mul
      ((slices_scan m N b a).mul ((slices_step N h false a).mul ih))
lemma slices : Slices 2 (fun W => (m.playfield N W).full) := by
  simp only [full, recipe, run_append, run_cons, run_nil, mul_one]
  exact (((((slices_write m N).mul (slices_pulse m N true)).mul
    (slices_sweep N h true)).mul (slices_pulse m N false)).mul
    (slices_sweep N h false)).mul (slices_write m N)
end Machine
open MatrixApprox
public def edge (e : Layout) : ℕ := 20 * Fintype.card e.B * e.k
lemma deg_eq (e : Layout) : e.deg = 10 * e.edge := by unfold deg Config.D edge; ring
public abbrev SubSamples (e : Layout) := e.B → Fin e.edge
public def front1 (e : Layout) : Fin e.edge ↪ Fin e.deg :=
  Fin.castLEEmb (by rw [e.deg_eq]; omega)
public def front (e : Layout) : e.SubSamples ↪ e.SampleIdx where
  toFun i := e.front1 ∘ i
  inj' _ _ h := funext (fun _ => e.front1.injective (congrFun h _))
public def keep (e : Layout) : Finset e.SampleIdx := Finset.univ.map e.front
lemma front_kept (e : Layout) (i) : e.front i ∈ e.keep := by
  simp [keep]
public def Lattice (h : ℝ) (W : e.Points) : Prop :=
  ∃ z : e.B → Fin e.deg → ℂ, (∀ b, Grid.Tame h (z b)) ∧ W = fun i b => z b (i b)
namespace Lattice
variable {W : e.Points} {h : ℝ}
lemma mono (hw : Lattice h W) {r} (hr : h ≤ r) : Lattice r W := by
  obtain ⟨z, hz, he⟩ := hw
  exact ⟨z, fun b => (hz b).mono hr, he⟩
lemma bound (hw : Lattice h W) (i) : VecSmall h (W i) := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact fun b => (hz b).norm_le _
lemma exists_standard (e : Layout) : ∃ W : e.Points, Lattice e.deg W :=
  ⟨_, (show Lattice _ (fun i b => ((i b).val : ℂ)) from
    ⟨_, fun _ => Grid.tame_natCast _, rfl⟩)⟩
lemma small_grid (hw : Lattice h W) :
    ∃ z : e.B → Fin e.edge → ℂ,
      (∀ b, Grid.Tame h (z b)) ∧ ∀ i, W (e.front i) = fun b => z b (i b) := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨fun b => z b ∘ e.front1, fun b =>
    ⟨(hz b).nonneg, fun _ => (hz b).norm_le _,
      fun _ _ ne => (hz b).sep _ _ (e.front1.injective.ne ne)⟩, fun _ => rfl⟩
lemma solves (hw : Lattice h W) {d} (hd : d < e.edge) :
    Compiler.Samples.Resolves d (Fintype.card e.B * (((d:ℝ)+1) * (2*h+3))) (W ∘ e.front) := by
  obtain ⟨z, hz, he⟩ := hw.small_grid
  rw [Function.comp_def]
  simp_rw [he]
  exact Compiler.Samples.resolves_grid hz (by simpa)
lemma resampling {Y : e.Points} (hw : Lattice h W) (hy : Lattice h Y) (hh : 1 ≤ h) :
    ∃ L R : Matrix e.SampleIdx e.SampleIdx ℂ,
      MatSmall ((e.deg:ℝ)^6*h) L ∧ MatSmall ((e.deg:ℝ)^6*h) R ∧
      ∀ f : e.Coeff, f.totalDegree ≤ e.deg / 2 → ∀ i j,
        ∑ t, L i t * eval (W t) f * R t j =
          if j ∈ e.keep ∧ i = j then eval (Y i) f else 0 := by
  have hl : 20 * Fintype.card e.B ≤ e.edge :=
    Nat.le_mul_of_pos_right _ (NeZero.pos _)
  have hs := e.valid.b_pos
  have hd := e.deg_eq
  obtain ⟨z, hz, he⟩ := hw
  obtain ⟨y, hy, he'⟩ := hy.small_grid
  obtain ⟨A, B, ha, hb, hab⟩ := Mobile.resample (by omega) (by omega) hh (by omega) hz hy
  let L : Matrix e.SampleIdx e.SampleIdx ℂ :=
    Matrix.of fun i t => Function.extend e.front (fun j => A j t) (fun _ => 0) i
  let R : Matrix e.SampleIdx e.SampleIdx ℂ :=
    Matrix.of fun t i => Function.extend e.front (B t) (fun _ => 0) i
  have ba i t : L (e.front i) t = A i t :=
    e.front.injective.extend_apply (fun j => A j t) (fun _ => 0) i
  have bb i t : R t (e.front i) = B t i :=
    e.front.injective.extend_apply (B t) (fun _ => 0) i
  have za i (hi : ¬∃ j, e.front j = i) t : L i t = 0 :=
    Function.extend_apply' (fun j => A j t) (fun _ => 0) i hi
  have zb i (hi : ¬∃ j, e.front j = i) t : R t i = 0 :=
    Function.extend_apply' (B t) (fun _ => 0) i hi
  refine ⟨L, R, ?_, ?_, ?_⟩
  · intro i t
    by_cases hi : ∃ j, e.front j = i
    · obtain ⟨i, rfl⟩ := hi; rw [ba]; exact ha i t
    · rw [za i hi, norm_zero]; positivity
  · intro t i
    by_cases hi : ∃ j, e.front j = i
    · obtain ⟨i, rfl⟩ := hi; rw [bb]; exact hb t i
    · rw [zb i hi, norm_zero]; positivity
  · intro f hf i j
    by_cases hj : ∃ a, e.front a = j
    · obtain ⟨j, rfl⟩ := hj
      by_cases hi : ∃ a, e.front a = i
      · obtain ⟨i, rfl⟩ := hi
        simp [ba, bb, he, he', front_kept, hab f hf]
      · have : i ≠ e.front j := fun h => hi ⟨j,h.symm⟩
        simp [za i hi, this]
    · have : j ∉ e.keep := by simp [keep]; exact fun a ha => hj ⟨a,ha⟩
      simp [zb j hj, this]
end Lattice
public def LowRows (A B : e.FullMat ℂ) : Prop :=
  ∀ i j m n, m.val.degree ≤ 2 * e.edge → blk A i j m n = blk B i j m n
lemma Slices.mix {A : e.Points → e.FullMat ℂ} (ha : Slices 2 A)
    {W Y : e.Points} {h : ℝ} (hh : 1 ≤ h)
    (hw : Lattice h W) (hy : Lattice h Y) :
    ∃ L R : Matrix e.SampleIdx e.SampleIdx ℂ,
      MatSmall ((e.deg:ℝ)^6*h) L ∧ MatSmall ((e.deg:ℝ)^6*h) R ∧
      LowRows (mixer L * A W * mixer R) (A Y * mask e.keep) := by
  obtain ⟨L, R, hl, hr, he⟩ := hw.resampling hy hh
  refine ⟨L, R, hl, hr, ?_⟩
  suffices ∀ i j u v (m n : e.MonIdx), m.val.degree ≤ 2 * e.edge →
      blk (mixer L * A W * mixer R) (form i u) (form j v) m n =
      blk (A Y * mask e.keep) (form i u) (form j v) m n from
    fun s t => this s.1.tag t.1.tag (aux s) (aux t)
  intro i j u v m n hm
  obtain ⟨Q, dq, hq⟩ := ha u v
  rw [mixer_right, blk_mask]
  simp only [form_tag, mixer_left, hq, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm (R _ _)]
  rw [he (Q m n) ((dq.row m n).trans (by have := e.deg_eq; omega))]
  by_cases h : j ∈ e.keep
  · by_cases hij : i = j <;> simp [h, hij]
  · simp [h]
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Rect ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction.Rect
open Matrix
open scoped Kronecker
variable {I J K R : Type*}
open Classical in
public def select (R : Type*) [Zero R] [One R] (f : I → J) : Matrix I J R :=
  (1 : Matrix J J R).submatrix f id
section
variable [Semiring R]
lemma select_apply [DecidableEq J] (f : I → J) (i j) :
    select R f i j = if f i = j then (1 : R) else 0 := by
  unfold select
  simp [Matrix.one_apply]
lemma select_mulVec [Fintype J] (f : I → J) (x : J → R) :
    select R f *ᵥ x = x ∘ f := by
  classical
  ext
  simp [mulVec, dotProduct, select_apply]
lemma select_mul_apply [Fintype J] (f : I → J) (A : Matrix J K R) (i k) :
    (select R f * A) i k = A (f i) k := by
  classical
  simp [Matrix.mul_apply, select_apply]
lemma mul_select_apply [Fintype I] (A : Matrix K I R) (f : I ↪ J) (k i) :
    (A * select R f) k (f i) = A k i := by
  classical
  simp [Matrix.mul_apply, select_apply]
lemma mul_select_notMem [Fintype I] (A : Matrix K I R) (f : I → J) (k)
    {j} (hj : j ∉ Set.range f) :
    (A * select R f) k j = 0 := by
  classical
  simp [Matrix.mul_apply, select_apply, show ∀ i, f i ≠ j from fun i h => hj ⟨i,h⟩]
lemma map_select {S : Type*} [Semiring S] (φ : R →+* S) (f : I → J) :
    (select R f).map φ = select S f := by
  classical
  ext
  simp [select_apply, apply_ite φ]
lemma select_prod {L : Type*} (f : I → J) (g : K → L) :
    select R (Prod.map f g) = select R f ⊗ₖ select R g := by
  classical
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [select_apply, ← ite_and, and_comm]
lemma select_id [DecidableEq I] :
    select R (id : I → I) = 1 := by
  ext
  simp [select_apply, Matrix.one_apply]
end
variable {σ τ : Type*} [Fintype σ] [Fintype τ] {a b d : ℕ}
lemma degree_sumElim (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (m.sumElim n).degree = m.degree + n.degree := by
  simp [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
public def fuse (h : a+b ≤ d) : Mon σ a × Mon τ b ↪ Mon (σ ⊕ τ) d where
  toFun mn := ⟨mn.1.val.sumElim mn.2.val, by
    rw [degree_sumElim]
    exact (add_le_add mn.1.le mn.2.le).trans h⟩
  inj' := by
    intro p q e
    have : (p.1.val, p.2.val) = (q.1.val, q.2.val) :=
      Finsupp.sumFinsuppEquivProdFinsupp.symm.injective (congrArg Mon.val e)
    exact Prod.ext (Mon.ext (congrArg Prod.fst this)) (Mon.ext (congrArg Prod.snd this))
lemma degree_fuse (h : a+b ≤ d) (mn : Mon σ a × Mon τ b) :
    (fuse h mn).val.degree = mn.1.val.degree + mn.2.val.degree :=
  degree_sumElim _ _
public def split : Mon (σ ⊕ τ) d ↪ Mon σ d × Mon τ d where
  toFun m :=
    let p := Finsupp.sumFinsuppEquivProdFinsupp m.val
    have h : p.1.degree + p.2.degree ≤ d := by
      rw [← degree_sumElim, show p.1.sumElim p.2 = m.val from
        Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply _]
      exact m.le
    (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  inj' := by
    intro m m' e
    apply Mon.ext
    exact Finsupp.sumFinsuppEquivProdFinsupp.injective
      (congrArg (Prod.map Mon.val Mon.val) e)
public def ev [CommMonoid R] (a b : ℕ) (x : σ → R) (y : τ → R)
    (mn : Mon σ a × Mon τ b) : R :=
  evalVec a x mn.1 * evalVec b y mn.2
section
variable [CommSemiring R]
private lemma fuse_apply (h : a+b ≤ d) (mn : Mon σ a × Mon τ b) :
    (fuse h mn).val = mn.1.val.sumElim mn.2.val := rfl
lemma select_fuse_evalVec (h : a+b ≤ d) (x : σ → R) (y : τ → R) :
    select R (fuse h) *ᵥ evalVec d (Sum.elim x y) = ev a b x y := by
  rw [select_mulVec]
  ext
  simp [fuse_apply, ev, evalVec_prod, Fintype.prod_sum_type]
lemma select_split_ev (x : σ → R) (y : τ → R) :
    select R split *ᵥ ev d d x y = evalVec d (Sum.elim x y) := by
  rw [select_mulVec]
  ext
  simp [Rect.split, ev, evalVec_prod, Fintype.prod_sum_type, Finsupp.sumElim]
lemma affMat_one_mulVec_ev [DecidableEq τ]
    (M : Matrix σ σ R) (c : σ → R) (x : σ → R) (y : τ → R) :
    (affMat a M c ⊗ₖ (1 : Matrix (Mon τ b) _ R)) *ᵥ ev a b x y =
    ev a b (M *ᵥ x + c) y := by
  ext ⟨m,n⟩
  rw [ev, ← affMat_mulVec_evalVec]
  simp [mulVec, dotProduct, ev, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_mul, mul_assoc]
end
lemma ev_ext [Field K] [Infinite K] {A B : Matrix I (Mon σ a × Mon τ b) K}
    (h : ∀ x y, A *ᵥ ev a b x y = B *ᵥ ev a b x y) : A = B := by
  classical
  let S : Matrix (Mon σ a × Mon τ b) (Mon (σ ⊕ τ) (a + b)) K := select K (fuse le_rfl)
  have : A * S = B * S := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext_on (span_evalVec (a+b))
    rintro _ ⟨x, rfl⟩
    rw [← Sum.elim_comp_inl_inr x]
    simp only [Matrix.toLin'_apply, S, ← mulVec_mulVec, select_fuse_evalVec]
    exact h _ _
  ext i j
  rw [← mul_select_apply A (fuse le_rfl), ← mul_select_apply B (fuse le_rfl)]
  exact congrFun (congrFun this i) (fuse le_rfl j)
end OAI.NumberTheory.Transcendence.PolyAction.Rect
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.TapeAlgebra ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open scoped Kronecker Polynomial PowerSeries
variable {K I J S T : Type}
section Pack
variable [CommSemiring K]
public def pack (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix (Fin n × I) J K :=
  Matrix.of fun i j => PowerSeries.coeff i.1 (A i.2 j)
theorem pack_apply (n : ℕ) (A : Matrix I J K⟦X⟧) (i j) :
    pack n A i j = PowerSeries.coeff i.1 (A i.2 j) := rfl
public def asSeries (A : Matrix I J K[X]) : Matrix I J K⟦X⟧ :=
  A.map Polynomial.coeToPowerSeries.ringHom
public def packPoly (n : ℕ) (A : Matrix I J K[X]) : Matrix (Fin n × I) J K :=
  pack n (asSeries A)
theorem packPoly_apply (n : ℕ) (A : Matrix I J K[X]) (i j) :
    packPoly n A i j = (A i.2 j).coeff i.1 :=
  Polynomial.coeff_coe ..
@[simp] theorem asSeries_apply (A : Matrix I J K[X]) (i j) :
    asSeries A i j = A i j := rfl
theorem asSeries_mul [Fintype S] (A : Matrix I S K[X]) (B : Matrix S J K[X]) :
    asSeries (A * B) = asSeries A * asSeries B :=
  Matrix.map_mul (f := Polynomial.coeToPowerSeries.ringHom) ..
variable {n : ℕ}
public def unpack (M : Matrix (Fin n × I) J K) : Matrix I J K[X] :=
  Matrix.of fun i j => ∑ k, Polynomial.monomial (k : Fin n) (M (k,i) j)
theorem coeff_unpack (M : Matrix (Fin n × I) J K) (i j) (k : ℕ) :
    (unpack M i j).coeff k = if h : k < n then M (⟨k,h⟩, i) j else 0 := by
  simp only [unpack, Matrix.of_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  split
  · next h =>
      have (x : Fin n) : x.val = k ↔ x = ⟨k,h⟩ := by rw [Fin.ext_iff]
      simp [this]
  · exact Finset.sum_eq_zero fun _ _ => if_neg (by omega)
theorem degree_unpack (M : Matrix (Fin n × I) J K) (i j) :
    (unpack M i j).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  exact fun k hk => by rw [coeff_unpack, dif_neg (not_lt.mpr hk)]
@[simp] theorem packPoly_unpack (M : Matrix (Fin n × I) J K) :
    packPoly n (unpack M) = M := by
  ext ⟨k,i⟩ j
  simp [packPoly_apply, coeff_unpack]
theorem unpack_packPoly (A : Matrix I J K[X]) (h : ∀ i j, (A i j).degree < n) :
    unpack (packPoly n A) = A := by
  ext i j k
  rw [coeff_unpack]
  split
  · exact packPoly_apply ..
  · exact ((Polynomial.degree_lt_iff_coeff_zero ..).mp (h i j) k (by omega)).symm
end Pack
section Conv
open PowerSeries
variable [CommSemiring K] {n m l : ℕ}
theorem coeff_mul_range (d n : ℕ) (a b : K⟦X⟧)
    (h : ∀ k, n ≤ k → k ≤ d → coeff k b = 0) :
    (∑ k : Fin n, (if k.val ≤ d then coeff (d-k) a else 0) * coeff k b)
      = coeff d (a*b) := by
  rw [mul_comm a, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr_of_eq_on_inter <;>
    simp only [Finset.mem_range] <;> intro k hk hk'
  · simp [hk, show ¬k ≤ d by omega]
  · rw [h k (by omega) (by omega), zero_mul]
  · simp only [hk, ↓reduceDIte, show k ≤ d by omega, ↓reduceIte, mul_comm]
theorem conv_mul_pack_of_vanish [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧)
    (h : ∀ i j k, n ≤ k → k < m → coeff k (B i j) = 0) :
    conv m n A * pack n B = pack m (A*B) := by
  ext ⟨d,i⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, pack_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ =>
    coeff_mul_range d n (A i s) (B s j) (fun k hk hkd => h s j k hk (by omega))
theorem conv_mul_pack [Fintype S] (hm : m ≤ n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    conv m n A * pack n B = pack m (A*B) :=
  conv_mul_pack_of_vanish A B (by intros; omega)
theorem conv_mul_packPoly [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K[X]) (h : ∀ i j, (B i j).degree < n) :
    conv m n A * packPoly n B = pack m (A * asSeries B) :=
  conv_mul_pack_of_vanish A (asSeries B) fun i j k hk _ => by
    simpa using (Polynomial.degree_lt_iff_coeff_zero ..).mp (h i j) k hk
theorem conv_mul [Fintype S] (A : Matrix I S K⟦X⟧) (M : Matrix (Fin n × S) J K) :
    conv m n A * M = pack m (A * asSeries (unpack M)) := by
  simpa using conv_mul_packPoly (m := m) A (unpack M) (degree_unpack M)
theorem conv_eq_pack (A : Matrix I J K⟦X⟧) :
    conv m n A = pack m (Matrix.of fun i j => A i j.2 * X^j.1.val) := by
  ext ⟨d,i⟩ ⟨e,j⟩
  simp [conv, pack_apply, coeff_mul_X_pow']
theorem conv_mul_conv [Fintype S] (hm : m ≤ n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    conv m n A * conv n l B = conv m l (A*B) := by
  rw [conv_eq_pack B, conv_eq_pack (A*B), conv_mul_pack hm]
  congr 1
  ext i j : 1
  simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
theorem conv_map_C (A : Matrix I J K) :
    conv n n (A.map C) = (1 : Matrix (Fin n) (Fin n) K) ⊗ₖ A := by
  ext ⟨d,i⟩ ⟨e,j⟩
  by_cases h : d = e
  · simp [h, conv]
  · simp only [conv, Matrix.of_apply, Matrix.map_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, h, ↓reduceIte, zero_mul]
    split
    · rw [coeff_C, if_neg (by omega)]
    · rfl
@[simp] theorem conv_one [DecidableEq I] :
    conv n n (1 : Matrix I I K⟦X⟧) = 1 := by
  simpa using conv_map_C (n := n) (1 : Matrix I I K)
theorem conv_add (A B : Matrix I J K⟦X⟧) :
    conv m n (A + B) = conv m n A + conv m n B := by
  ext; simp only [conv, Matrix.of_apply, Matrix.add_apply, map_add]
  split <;> simp
@[simp] theorem conv_zero : conv m n (0 : Matrix I J K⟦X⟧) = 0 := by
  ext; simp [conv]
theorem conv_smul (a : K) (A : Matrix I J K⟦X⟧) :
    conv m n (a • A) = a • conv m n A := by
  ext
  simp only [conv, Matrix.of_apply, Matrix.smul_apply, map_smul]
  split <;> simp
public def convLinear (m n : ℕ) :
    Matrix I J K⟦X⟧ →ₗ[K] Matrix (Fin m × I) (Fin n × J) K where
  toFun := conv m n
  map_add' := conv_add
  map_smul' := conv_smul
theorem conv_sum {α : Type*} (s : Finset α) (A : α → Matrix I J K⟦X⟧) :
    conv m n (∑ i ∈ s, A i) = ∑ i ∈ s, conv m n (A i) :=
  map_sum (convLinear m n) ..
public def probe (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix I (Fin n × J) K :=
  Matrix.of fun i j => coeff j.1.rev (A i j.2)
theorem probe_apply (A : Matrix I J K⟦X⟧) (i j) :
    probe n A i j = coeff j.1.rev (A i j.2) := rfl
theorem probe_transpose (A : Matrix I J K⟦X⟧) :
    (probe n A).transpose =
      (pack n A.transpose).submatrix (Fin.revPerm.prodCongr (Equiv.refl J)) id := rfl
theorem probe_eq_submatrix (hn : 0 < n) (A : Matrix I J K⟦X⟧) :
    probe n A = (conv n n A).submatrix (fun i => (⟨n-1, by omega⟩, i)) id := by
  ext i ⟨j,k⟩
  simp only [probe_apply, conv, Fin.val_rev, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    show j.val ≤ n-1 by omega, ↓reduceIte]
  rw [show n - (j.val + 1) = n - 1 - j.val by omega]
theorem probe_mul_pack [Fintype S] (hn : 0 < n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) (i j) :
    (probe n A * pack n B) i j = coeff (n-1) ((A*B) i j) := by
  rw [probe_eq_submatrix hn]
  exact Matrix.ext_iff.mpr (conv_mul_pack (le_refl n) A B) (⟨n-1, by omega⟩,i) j
theorem probe_mul_conv [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    probe n A * conv n n B = probe n (A*B) := by
  ext i j
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j.1)
  rw [probe_eq_submatrix hn, probe_eq_submatrix hn, ← conv_mul_conv (le_refl n)]
  rfl
end Conv
section Shift
open Polynomial
variable [CommSemiring K] {n m : ℕ}
public def move (x : K) (A : Matrix I J K[X]) := A.map (taylor x)
@[simp] theorem move_apply (x : K) (A : Matrix I J K[X]) (i j) :
    move x A i j = taylor x (A i j) := rfl
@[simp] theorem move_zero (A : Matrix I J K[X]) : move 0 A = A := by ext; simp
theorem move_move (x y : K) (A : Matrix I J K[X]) :
    move x (move y A) = move (x + y) A := by
  ext; simp [taylor_taylor]
theorem move_mul [Fintype S] (x : K) (A : Matrix I S K[X]) (B : Matrix S J K[X]) :
    move x (A * B) = move x A * move x B :=
  Matrix.map_mul (f := taylorAlgHom x) ..
theorem shiftMatrix_mulVec_monomials (m : ℕ) (x : K) (a : Fin n → K) (i : Fin m) :
    (shiftMatrix m n x).mulVec a i =
      (taylor x (∑ j : Fin n, monomial j (a j))).coeff i := by
  rw [Matrix.mulVec, dotProduct, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_monomial, coeff_C_mul, coeff_X_add_C_pow, shiftMatrix, Matrix.of_apply]
  ac_rfl
theorem shiftMatrix_mulVec (m : ℕ) (x : K) (p : K[X]) (h : p.degree < n)
    (i : Fin m) :
    (shiftMatrix m n x).mulVec (fun j => p.coeff j) i = (taylor x p).coeff i := by
  rw [shiftMatrix_mulVec_monomials]
  suffices (∑ j : Fin n, monomial j (p.coeff j)) = p by rw [this]
  simpa [unpack, packPoly_apply] using Matrix.ext_iff.mpr
    (unpack_packPoly (Matrix.of (fun _ _ => p)) (fun _ _ => h)) () ()
theorem shiftMatrix_mul_shiftMatrix {l : ℕ} (m : ℕ) (hn : l ≤ n) (x y : K) :
    shiftMatrix m n x * shiftMatrix n l y = shiftMatrix m l (x+y) := by
  ext i j
  rw [Matrix.mul_apply]
  have hm (x : K) {n : ℕ} (i : Fin n) :
      shiftMatrix n l x i j = (taylor x (X^j.val)).coeff i := by
    simp [shiftMatrix, coeff_X_add_C_pow, mul_comm]
  simp_rw [hm]
  rw [← taylor_taylor]
  refine shiftMatrix_mulVec m x (taylor y (X^j.val)) ?_ i
  rw [degree_taylor]
  exact lt_of_le_of_lt (degree_X_pow_le _) (Nat.cast_lt.mpr (by omega))
theorem shiftMatrix_zero_apply (i : Fin m) (j : Fin n) :
    shiftMatrix m n (0:K) i j = if i.val = j.val then 1 else 0 := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [shiftMatrix, h.ne, zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp [shiftMatrix, h]
  · simp [shiftMatrix, h.ne', Nat.choose_eq_zero_of_lt h]
@[simp] theorem shiftMatrix_zero : shiftMatrix n n (0:K) = 1 := by
  ext
  simp [shiftMatrix_zero_apply, Matrix.one_apply, Fin.ext_iff]
variable [Fintype I] [DecidableEq I]
theorem shiftMatrix_mul_packPoly (m : ℕ) (x : K) (A : Matrix I J K[X])
    (h : ∀ i j, (A i j).degree < n) :
    (shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * packPoly n A = packPoly m (move x A) := by
  ext ⟨k,i⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, packPoly_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact shiftMatrix_mulVec m x (A i j) (h i j) k
theorem shiftMatrix_mul (m : ℕ) (x : K) (M : Matrix (Fin n × I) J K) :
    (shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * M = packPoly m (move x (unpack M)) := by
  simpa using shiftMatrix_mul_packPoly m x _ (degree_unpack M)
end Shift
section Trim
variable [CommRing K] (m n : ℕ)
@[simp] theorem shiftMatrix_mul_neg (x : K) :
    shiftMatrix m m x * shiftMatrix m m (-x) = 1 := by
  rw [shiftMatrix_mul_shiftMatrix _ le_rfl, add_neg_cancel, shiftMatrix_zero]
@[simp] theorem shiftMatrix_neg_mul (x : K) :
    shiftMatrix m m (-x) * shiftMatrix m m x = 1 := by
  rw [shiftMatrix_mul_shiftMatrix _ le_rfl, neg_add_cancel, shiftMatrix_zero]
theorem shiftMatrix_mul_trim (x : K) :
    shiftMatrix m m x * trim m n x = shiftMatrix m n x := by
  rw [trim, ← Matrix.mul_assoc, shiftMatrix_mul_neg, Matrix.one_mul]
theorem trim_of_le (h : n ≤ m) (x : K) : trim m n x = shiftMatrix m n 0 := by
  rw [trim, shiftMatrix_mul_shiftMatrix _ h, neg_add_cancel]
@[simp] theorem trim_self (x : K) : trim m m x = 1 := by
  rw [trim_of_le _ _ le_rfl, shiftMatrix_zero]
end Trim
section Layout
variable {X Y P Q U : Type}
theorem layout_apply (A : Matrix (I × X × P) (J × Y × Q) K) (i j) :
    layout A i j = A (i.1.1, i.1.2, i.2) (j.1.1, j.1.2, j.2) := rfl
@[simp] theorem layout_one [Zero K] [One K] [DecidableEq I] [DecidableEq X] [DecidableEq P] :
    layout (1 : Matrix (I × X × P) (I × X × P) K) = 1 :=
  Matrix.submatrix_one_equiv _
theorem layout_mul [AddCommMonoid K] [Mul K] [Fintype S] [Fintype T] [Fintype U]
    (A : Matrix (I × X × P) (S × T × U) K) (B : Matrix (S × T × U) (J × Y × Q) K) :
    layout (A * B) = layout A * layout B :=
  (Matrix.submatrix_mul_equiv ..).symm
theorem layout_tensor [Semigroup K] (A : Matrix I J K)
    (B : Matrix X Y K) (C : Matrix P Q K) :
    layout (A ⊗ₖ (B ⊗ₖ C)) = (A ⊗ₖ B) ⊗ₖ C :=
  Matrix.ext fun _ _ => (mul_assoc ..).symm
theorem layout_tensor_one [Semiring K] [DecidableEq X] [DecidableEq P] (A : Matrix I J K) :
    layout (A ⊗ₖ (1 : Matrix (X × P) (X × P) K)) = (A ⊗ₖ 1) ⊗ₖ 1 := by
  rw [← layout_tensor, Matrix.one_kronecker_one]
theorem layout_conv_tensor [CommSemiring K] (m n : ℕ)
    (A : Matrix I J K⟦X⟧) (B : Matrix P Q K) :
    layout (conv m n (A ⊗ₖ (B.map PowerSeries.C))) = conv m n A ⊗ₖ B := by
  ext
  simp only [layout_apply, conv, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  split <;> simp
theorem layout_conv_tensor_one [CommSemiring K] [DecidableEq P] (m n : ℕ)
    (A : Matrix I J K⟦X⟧) :
    layout (conv m n (A ⊗ₖ (1 : Matrix P P K⟦X⟧))) = conv m n A ⊗ₖ 1 := by
  simpa using layout_conv_tensor m n A (1 : Matrix P P K)
theorem layout_sandwich [Ring K]
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    (t : Tape K) (m i : ℕ) (F : Matrix (X × P) (Y × Q) K⟦X⟧) :
    layout (t.sandwich m i F) =
      ((t.shifts m i t.depth ⊗ₖ (1 : Matrix X X K)) ⊗ₖ (1 : Matrix P P K)) * layout (conv (t.len m t.depth) m F) := by
  rw [Tape.sandwich, layout_mul, layout_tensor_one]
end Layout
namespace Tape
variable [Ring K] (t : Tape K) (m : ℕ)
variable {V M : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
theorem exec_zero (F : ∀ i, Matrix (V (i+1)) (V i) K⟦X⟧) :
    t.exec m 0 F = 1 := rfl
theorem exec_succ (s : ℕ) (F : ∀ i, Matrix (V (i+1)) (V i) K⟦X⟧) :
    t.exec m (s+1) F = t.sandwich m s (F s) * t.exec m s F := by
  rw [exec, exec, msteps]
theorem gate_zero (F : Steps V M K⟦X⟧) : t.gate m 0 F = 1 := by
  rw [gate, exec_zero, layout_one]
theorem gate_succ (s : ℕ) (F : Steps V M K⟦X⟧) :
    t.gate m (s+1) F = layout (t.sandwich m s (F s)) * t.gate m s F := by
  rw [gate, gate, exec_succ, layout_mul]
end Tape
section Memory
variable {P Q : Type}
public def band (A : Matrix (I × P) (J × Q) K) (p : P) (q : Q) : Matrix I J K :=
  Matrix.of fun i j => A (i,p) (j,q)
theorem band_tensor_left [Semiring K] [Fintype S] [Fintype P] [DecidableEq P]
    (A : Matrix I S K) (B : Matrix (S × P) (J × Q) K) (p q) :
    band ((A ⊗ₖ (1 : Matrix P P K)) * B) p q = A * band B p q := by
  ext
  simp [band, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
theorem band_tensor_right [Semiring K] [Fintype S] [Fintype Q] [DecidableEq Q]
    (A : Matrix (I × P) (S × Q) K) (B : Matrix S J K) (p q) :
    band (A * (B ⊗ₖ (1 : Matrix Q Q K))) p q = band A p q * B := by
  ext
  simp [band, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
theorem band_layout_conv [Semiring K]
    (A : Matrix (I × P) (J × Q) K⟦X⟧) (m n : ℕ) (p q) :
    band (layout (conv m n A)) p q = conv m n (band A p q) := rfl
end Memory
section Map
variable [CommSemiring K] {L : Type} [CommSemiring L] (f : K →+* L)
theorem map_pack (n : ℕ) (A : Matrix I J K⟦X⟧) :
    (pack n A).map f = pack n (A.map (PowerSeries.map f)) := by
  ext; simp [pack_apply]
theorem map_packPoly (n : ℕ) (A : Matrix I J K[X]) :
    (packPoly n A).map f = packPoly n (A.map (Polynomial.map f)) := by
  ext; simp [packPoly_apply]
theorem map_probe (n : ℕ) (A : Matrix I J K⟦X⟧) :
    (probe n A).map f = probe n (A.map (PowerSeries.map f)) := by
  ext; simp [probe_apply]
theorem map_asSeries (A : Matrix I J K[X]) :
    (asSeries A).map (PowerSeries.map f) = asSeries (A.map (Polynomial.map f)) := by
  ext; simp
theorem map_move (A : Matrix I J K[X]) (x : K) :
    (move x A).map (Polynomial.map f) = move (f x) (A.map (Polynomial.map f)) := by
  ext i j : 1
  simp [Polynomial.taylor_apply, Polynomial.map_comp]
end Map
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Endpoint ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor
variable (e : Layout)
public abbrev Y (d) := Mon e.B d
public abbrev M (d) := Mon e.Memory d
public abbrev State (d) := e.Sector × e.Y d
public abbrev Port (d) := e.Y d × e.M d
public abbrev Band (d) := e.Sector × e.Port d
lemma edge2_le : e.edge + e.edge ≤ e.deg := by rw [e.deg_eq]; omega
variable (R : Type) [CommRing R]
public def head : Matrix e.MonIdx (e.Port e.deg) R :=
  select R Rect.split
public def tail : Matrix (e.Port e.edge) e.MonIdx R :=
  select R (fuse e.edge2_le)
public def entry : Matrix e.Full (e.Band e.deg) R :=
  (1 : Matrix e.Sector e.Sector R) ⊗ₖ e.head R
public def exit : Matrix (e.Band e.edge) e.Full R :=
  (1 : Matrix e.Sector e.Sector R) ⊗ₖ e.tail R
public def beginIdx : e.Full ↪ e.Band e.deg :=
  (Function.Embedding.refl _).prodMap Rect.split
public def endIdx : e.Band e.edge ↪ e.Full :=
  (Function.Embedding.refl _).prodMap (fuse e.edge2_le)
lemma entry_select : e.entry R = select R e.beginIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl
lemma exit_select : e.exit R = select R e.endIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl
public abbrev ports : Ports := ⟨e.State e.edge, e.M e.edge, e.State e.deg, e.M e.deg⟩
variable {e R}
public def rectified (A : e.FullMat R) : Matrix (e.Band e.edge) (e.Band e.deg) R :=
  e.exit R * A * e.entry R
public def formatted (A : e.FullMat R) : Gate e.ports R :=
  layout (rectified A)ᵀ
lemma map_formatted {R' : Type} [CommRing R'] (φ : R →+* R') (A : e.FullMat R) :
    (formatted A).map φ = formatted (A.map φ) := by
  have : (rectified A).map φ = rectified (A.map φ) := by
    simp only [rectified, entry_select, exit_select, Matrix.map_mul, map_select]
  unfold formatted
  rw [← this]
  rfl
lemma formatted_add (A B : e.FullMat R) :
    formatted (A+B) = formatted A + formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_add, Matrix.add_mul]
  rfl
lemma formatted_sub (A B : e.FullMat R) :
    formatted (A-B) = formatted A - formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_sub, Matrix.sub_mul]
  rfl
variable {K : Type} {r a : ℝ}
lemma formatted_small [NormedField K] {A : e.FullMat K}
    (h : MatSmall a A) : MatSmall a (formatted A) := by
  suffices MatSmall a (rectified A) from this.transpose.submatrix _ _
  intro i j
  rw [rectified, entry_select, exit_select]
  by_cases hj : j ∈ Set.range e.beginIdx
  · obtain ⟨j, rfl⟩ := hj
    rw [mul_select_apply, select_mul_apply]
    exact h _ _
  · rw [mul_select_notMem _ _ _ hj]
    simpa using (Real.exp_pos a).le
lemma formatted_rank [Field K] {A : e.FullMat K}
    (h : LowRank r A) : LowRank r (formatted A) :=
  (((h.mul_left _).mul_right _).transpose.submatrix _ _)
lemma LowRows.formatted {A B : e.FullMat ℂ} (h : LowRows A B) :
    formatted A = formatted B := by
  suffices e.exit ℂ * A = e.exit ℂ * B by simp [Layout.formatted, rectified, this]
  ext ⟨i,u,v⟩ ⟨j,n⟩
  rw [exit_select, select_mul_apply, select_mul_apply]
  exact h i j (fuse _ (u,v)) n (by rw [degree_fuse, two_mul]; exact add_le_add u.le v.le)
lemma head_ev (z : e.B → R) (x : e.Memory → R) :
    e.head R *ᵥ ev e.deg e.deg z x = point z x :=
  select_split_ev z x
lemma tail_point (z : e.B → R) (x : e.Memory → R) :
    e.tail R *ᵥ point z x = ev e.edge e.edge z x :=
  select_fuse_evalVec e.edge2_le z x
lemma reads_rectified {A : e.FullMat ℂ} {s w}
    (h : ∀ v x t, Sends A s (point v (Sum.elim x t)) s (point t (Sum.elim (x - w) v))) :
    Reads (rectified A)ᵀ Mon.val Mon.val Mon.val Mon.val s w := by
  intro v x t
  have h₀ : Sends (e.entry ℂ) s (ev _ _ v (Sum.elim x t)) s (point v (Sum.elim x t)) := by
    rw [entry, kron_as_routed]
    exact Sends.route _ _ (head_ev _ _)
  have h₁ : Sends (e.exit ℂ) s (point t (Sum.elim (x - w) v)) s
      (ev _ _ t (Sum.elim (x - w) v)) := by
    rw [exit, kron_as_routed]
    exact Sends.route _ _ (tail_point _ _)
  exact h₀.then_mul ((h v x t).then_mul h₁)
lemma expands_rectified {W : e.Sector → e.B → ℂ} {A : e.FullMat ℂ} {κ d}
    (h : Expands W κ A) (hd : κ.LowDeg d) :
    ∃ κ', Expands W κ' (rectified A)ᵀ ∧ κ'.LowDeg d ∧ κ'.size = κ.size := by
  have hw (i j : e.Sector) (hn : (1 : Matrix _ _ ℂ) i j ≠ 0) : W i = W j := by
    simp [Matrix.one_apply] at hn
    exact congrArg W hn
  refine ⟨_, (((Expands.kron _ _ hw).mul h).mul (Expands.kron _ _ hw)).transpose,
    (((Kernel.constant_lowDeg _ _).mul hd).mul (Kernel.constant_lowDeg _ _)).transpose.mono
      (by simp), by simp⟩
public def Vertical {d} (X : Matrix (e.Band d) (e.Band d) R) : Prop :=
  ∃ L, layout X = L ⊗ₖ (1 : Matrix (e.M d) (e.M d) R)
public def Slides (X : e.FullMat R) : Prop :=
  (∃ H : Matrix (e.Band e.deg) (e.Band e.deg) R, Vertical H ∧ X * e.entry R = e.entry R * H) ∧
  (∃ T : Matrix (e.Band e.edge) (e.Band e.edge) R, Vertical T ∧ e.exit R * X = T * e.exit R)
lemma slides_sector (X : Matrix e.Sector e.Sector R) :
    Slides (X ⊗ₖ (1 : Matrix e.MonIdx e.MonIdx R)) := by
  constructor <;>
    refine ⟨_, ⟨_, MumfordTate.L.layout_tensor_one X⟩, ?_⟩
  · simp [entry, ← mul_kronecker_mul]
  · simp [exit, ← mul_kronecker_mul]
public def regPort (d) (f : AGL e.B R) : Matrix (e.Port d) (e.Port d) R :=
  (AGL.sym d f).val ⊗ₖ (1 : Matrix (e.M d) (e.M d) R)
lemma regPort_ev (d) (f : AGL e.B R) (z x) :
    regPort d f *ᵥ ev d d z x = ev d d (f.act z) x :=
  affMat_one_mulVec_ev _ _ _ _
lemma vertical_regPort (g : e.Gauge R) (d) :
    Vertical (routed g.perm fun s => regPort d (g.aff s)) := by
  refine ⟨routed g.perm (fun s => (AGL.sym d (g.aff s)).val), ?_⟩
  ext
  simp [MumfordTate.L.layout_apply, routed, regPort, ite_mul]
lemma slides_gauge [Field K] [Infinite K] (g : e.Gauge K) : Slides g.mat := by
  constructor <;> refine ⟨_, vertical_regPort g _, ?_⟩ <;> rw [g.mat_def]
  · rw [entry, kron_as_routed, routed_mul_routed, routed_mul_routed, mul_one, one_mul]
    congr 1
    funext s
    apply ev_ext; intro z x
    simp only [← mulVec_mulVec, head_ev, regPort_ev, reg_point]
    rfl
  · rw [exit, kron_as_routed, routed_mul_routed, routed_mul_routed, one_mul, mul_one]
    congr 1
    funext s
    apply point_ext; intro z x
    simp only [← mulVec_mulVec, reg_point, tail_point, regPort_ev]
    rfl
public def setup (e : Layout) : Setup where
  B := e.B
  H := e.B
  I := e.Idle
  k := e.k
  Λ := (e.s : ℝ) ^ 3
  L := (e.k : ℝ) ^ 10 * e.ℓ
section
variable [Field K] [CharZero K] {G : Strategy e.setup} {t : ℝ} {A : e.FullMat K}
public def Down (G : Strategy e.setup) (t r : ℝ) (A : e.FullMat K) : Prop :=
  G.toGame.lost t r (formatted A)
lemma Down.mono (h : Down G t r A) {t' r'} (ht : t' ≤ t) (hr : r' ≤ r) : Down G t' r' A :=
  Game.lost.mono h ht hr
lemma Down.add_rank (h : Down G t r A) {X d r'} (hx : LowRank d X) (hr : r' + d ≤ r) :
    Down G t r' (A + X) := by
  rw [Down, formatted_add]
  exact Game.lost.add_rank h (formatted_rank hx) hr
lemma Down.sides (h : Down G t r A) {L R : e.FullMat K} (hl : Slides L) (hr : Slides R) :
    Down G t r (L * A * R) := by
  obtain ⟨l, ⟨x,hx⟩,hel⟩ := hl.2
  obtain ⟨q, ⟨y,hy⟩,heq⟩ := hr.1
  have : rectified (L*A*R) = l * rectified A * q := by
    unfold rectified
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hel]
    simp only [Matrix.mul_assoc, heq]
  rw [Down, formatted, this]
  change G.toGame.lost t r (layout _)ᵀ
  rw [MumfordTate.L.layout_mul, MumfordTate.L.layout_mul, hx, hy, transpose_mul, transpose_mul,
    ← Matrix.mul_assoc]
  exact Game.lost.transform h yᵀ (1 : Matrix _ _ K)ᵀ xᵀ (1 : Matrix _ _ K)ᵀ
lemma Down.wear (h : Down G t r A) (g g') : Down G t r (twist g g' A) :=
  h.sides (slides_gauge _) (slides_gauge _)
lemma Down.unwear {g g'} (h : Down G t r (twist g g' A)) : Down G t r A := by
  simpa only [twist_cancel] using h.wear g⁻¹ g'⁻¹
end
variable [NormedField K] [CharZero K] {G : Strategy e.setup} {t p : ℝ} {A B : e.FullMat K}
public def CloseDown (G : Strategy e.setup) (t r p : ℝ) (A : e.FullMat K) : Prop :=
  ∃ B, Down G t r B ∧ MatSmall (-p) (A - B)
lemma Down.close (h : Down G t r A) (p) : CloseDown G t r p A :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩
lemma Down.near (h : Down G t r A) {d r'} (hn : Near d (-p) A B) (hr : r' + d ≤ r) :
    CloseDown G t r' p B := by
  obtain ⟨C,hc,hca⟩ := hn.symm.corrected
  exact ⟨C, by simpa using h.add_rank hca hr, hc⟩
lemma CloseDown.mono (h : CloseDown G t r p A) {t' r' p'}
    (ht : t' ≤ t) (hr : r' ≤ r) (hp : p' ≤ p) : CloseDown G t' r' p' A := by
  obtain ⟨C,hc,ha⟩ := h
  exact ⟨_, hc.mono ht hr, ha.mono (neg_le_neg hp)⟩
lemma CloseDown.near (h : CloseDown G t r p A) {d q r' p'}
    (hn : Near d (-q) A B) (hr : r' + d ≤ r)
    (hp : p' + 1 ≤ p) (hq : p' + 1 ≤ q) :
    CloseDown G t r' p' B := by
  obtain ⟨_,hc,ha⟩ := h
  exact hc.near ((ha.near.symm.trans hn).mono (zero_add _).le
    (by rw [← le_sub_iff_add_le, max_le_iff]; constructor <;> linarith)) hr
public def volume (e : Layout) : ℝ := Fintype.card e.Full
public def bits (e : Layout) : ℝ := Real.log e.volume
lemma CloseDown.sides (h : CloseDown G t r p A) {L R : e.FullMat K} {p'}
    (hl : Slides L) (hr : Slides R)
    (ml : MatSmall a L) (mr : MatSmall a R) (hp : p' + 2*a + 2*e.bits ≤ p) :
    CloseDown G t r p' (L * A * R) := by
  obtain ⟨_,hc,ha⟩ := h
  refine ⟨_, hc.sides hl hr, ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact ((ml.mul ha).mul mr).mono (by unfold bits volume at hp; linarith)
lemma CloseDown.transfer (h : CloseDown G t r p A) (he : formatted A = formatted B) :
    CloseDown G t r p B := by
  obtain ⟨C,hc,ha⟩ := h
  refine ⟨B - (A-C), ?_, by simpa using ha⟩
  rw [Down, formatted_sub, formatted_sub, he, sub_sub_cancel]
  exact hc
lemma CloseDown.surface (h : CloseDown G t r p A) :
    ∃ X : Gate e.ports K, G.toGame.lost t r X ∧ MatSmall (-p) (formatted A - X) := by
  obtain ⟨_,hc,ha⟩ := h
  exact ⟨_, hc, by rw [← formatted_sub]; exact formatted_small ha⟩
lemma CloseDown.obstruction {A : e.FullMat ℂ} {q}
    (h : CloseDown G 0 0 (e.setup.threshold q) A)
    (demo : e.setup.Demonstration (rectified A)ᵀ q) : False := by
  obtain ⟨_,hx,ha⟩ := h.surface
  exact G.good demo ha.near.symm hx
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Costs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)
variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}
section Blocks
lemma small_z : ‖(0 : K)‖ ≤ exp a := by simpa using Real.exp_nonneg a
lemma small_elim {x : I → K} {y : J → K} (hx : VecSmall a x) (hy : VecSmall a y) :
    VecSmall a (Sum.elim x y) := by
  rintro (i | j)
  · exact hx _
  · exact hy _
lemma small_blocks {A : Matrix I U K} {B : Matrix I V K}
    {C : Matrix J U K} {D : Matrix J V K}
    (ha : MatSmall a A) (hb : MatSmall a B) (hc : MatSmall a C) (hd : MatSmall a D) :
    MatSmall a (Matrix.fromBlocks A B C D) := by
  rintro (_|_) (_|_)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _
lemma small_cols {A : Matrix I U K} {B : Matrix I V K}
    (ha : MatSmall a A) (hb : MatSmall a B) : MatSmall a (Matrix.fromCols A B) := by
  rintro _ (_|_)
  · exact ha _ _
  · exact hb _ _
lemma copied_kron [DecidableEq S] (A : Matrix (I × V) (I × U) K) :
    copied A =
      ((1 : Matrix S S K) ⊗ₖ A).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
  ext; simp [copied, Matrix.one_apply, ite_mul]
variable [DecidableEq S]
lemma small_copied {A : Matrix (I × V) (I × U) K}
    (h : MatSmall a A) : MatSmall a (copied (S := S) A) := by
  intro i j
  rw [copied, of_apply]
  split
  · exact h _ _
  · exact small_z
lemma near_copied [Fintype S] [Fintype I] [Fintype U] [Fintype V]
    {A B : Matrix (I × V) (I × U) K}
    (h : Near a b A B) : Near (Fintype.card S * a) b (copied (S := S) A) (copied B) := by
  rw [copied_kron, copied_kron, ← zero_add b]
  exact (h.kronecker_left MatSmall.one).submatrix _ _
lemma small_routed (p : Equiv.Perm S) {A : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (routed p A) := by
  intro i j
  rw [routed, of_apply]
  split
  · exact h _ _ _
  · exact small_z
lemma small_sub_routed (p : Equiv.Perm S) {A B : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i - B i)) : MatSmall a (routed p A - routed p B) := by
  convert small_routed p h using 1
  ext i j; by_cases h : i.1 = p j.1 <;> simp [routed, h]
end Blocks
public def Fee (K : Type) [NormedField K] (δ : ℝ) : Prop :=
  δ = 1 ∨ δ = 0 ∧ IsUltrametricDist K
lemma fee_one : Fee K 1 := .inl rfl
lemma Fee.nonneg (h : Fee K δ) : 0 ≤ δ := by rcases h with rfl|⟨rfl,-⟩ <;> norm_num
public def padding (e : Layout) : ℝ := e.ℓ + 5*e.s + 2
lemma padding_ge (e : Layout) : e.ℓ ≤ e.padding := by
  unfold padding; linarith [e.one_le_s]
lemma padding_nonneg (e : Layout) : 0 ≤ e.padding :=
  le_trans (le_trans (by positivity) e.valid.ell_ge) e.padding_ge
lemma Fee.int (hδ : Fee K δ) {x : ℤ} (hx : ‖(x : ℝ)‖ ≤ exp a) :
    ‖(x : K)‖ ≤ exp (a * δ) := by
  rcases hδ with rfl | ⟨rfl,h⟩
  · rw [mul_one]
    exact le_trans (by simpa [Int.norm_eq_abs] using norm_zsmul_le x (1 : K)) hx
  · simpa using IsUltrametricDist.norm_intCast_le_one K x
lemma Fee.level (e : Layout) (hδ : Fee K δ) : ‖(e.n : K)‖ ≤ exp (e.padding * δ) := by
  rw [← Int.cast_natCast]
  apply hδ.int
  simpa using e.valid.n_le.trans (Real.exp_le_exp.mpr e.padding_ge)
lemma Fee.carry (hδ : Fee K δ) (m : e.Machine K) (b i s) :
    ‖m.scanCarry b i s‖ ≤ exp (e.padding * δ) := by
  rw [Machine.scanCarry, ← Int.cast_natCast, ← Int.cast_natCast e.n,
    ← Int.cast_mul, ← Int.cast_sub]
  apply hδ.int
  push_cast
  rw [sub_eq_add_neg]
  refine le_trans (norm_add_le_exp (a := e.ℓ) (b := e.ℓ + (5*e.s + 1)) ?_ ?_) ?_
  · rw [Real.norm_natCast]
    exact (Nat.cast_le.mpr (ZMod.val_lt _).le).trans e.valid.n_le
  · rw [norm_neg]
    exact norm_mul_le_exp (by simpa using e.valid.n_le) (carry_bound _)
  · rw [max_eq_right (by linarith [e.one_le_s])]
    unfold padding; exact le_of_eq (by ring_nf)
public def toll (e : Layout) (a δ : ℝ) : ℝ :=
  e.deg * (a + e.padding * δ + Fintype.card e.JointIdx * δ)
lemma small_aff (hδ : Fee K δ) (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall (a + e.padding * δ) M) (hx : VecSmall (a + e.padding * δ) x) :
    MatSmall (e.toll a δ) (affMat e.deg M x) := by
  intro i j
  rw [toll, Real.exp_nat_mul]
  have hB := Real.one_le_exp (add_nonneg ha (mul_nonneg e.padding_nonneg hδ.nonneg))
  rcases hδ with rfl | ⟨rfl,h⟩
  · apply le_trans (norm_affMat_le hB hM hx _ _)
    conv_rhs => rw [Real.exp_add, mul_comm (exp _)]
    gcongr
    rw [mul_one]
    exact Real.add_one_le_exp _
  · rw [mul_zero (Fintype.card e.JointIdx : ℝ), add_zero]
    exact seminorm_affMat_nonarch_le (v := SeminormedRing.toRingSeminorm K)
      IsUltrametricDist.isNonarchimedean_norm (by simp) hB hM hx i j
lemma small_aff_plain (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall a M) (hx : VecSmall a x) :
    MatSmall (e.toll a 1) (affMat e.deg M x) :=
  have h : a ≤ a + e.padding * 1 := by simpa using e.padding_nonneg
  small_aff fee_one ha (hM.mono h) (hx.mono h)
lemma small_register (ha : 0 ≤ a) {M : Matrix e.B e.B K} (hM : MatSmall a M) :
    MatSmall (e.toll a 1) (registerMat e M) :=
  small_aff_plain ha (small_blocks hM .zero .zero (MatSmall.one.mono ha)) VecSmall.zero
lemma small_moveGauge (ha : 0 ≤ a) {D : GL e.B K} (h : GLBound a D) :
    MatSmall (e.toll a 1) (moveGauge D) := by
  rw [moveGauge, kron_as_routed]
  exact small_routed _ (fun _ => small_register ha h.mat)
lemma Gauge.Tame.small {g : e.Gauge K} (hg : g.Tame a) (ha : 0 ≤ a) :
    MatSmall (e.toll a 1) g.mat :=
  small_routed _ fun s => small_aff_plain ha
    (small_blocks (hg.linear s).mat .zero .zero (MatSmall.one.mono ha))
    (small_elim (hg.offset s) .zero)
public structure Control.Small (ctl : e.Control K) (a : ℝ) : Prop where
  speed b i : VecSmall a (ctl.speed b i)
  pen : MatSmall a ctl.pen
lemma Control.Small.mono {ctl : e.Control K} (h : ctl.Small a) (ha : a ≤ b) :
    ctl.Small b :=
  ⟨fun _ _ => (h.speed _ _).mono ha, h.pen.mono ha⟩
namespace Machine
public structure Small (m : e.Machine K) (a b : ℝ) : Prop where
  eta s : VecSmall a (m.η s)
  ctl : m.ctl.Small a
  move v i : MatSmall b (m.move v i)
lemma Small.mono (h : m.Small a b) {d} (ha : a ≤ c) (hb : b ≤ d) : m.Small c d :=
  ⟨fun _ => (h.eta _).mono ha, h.ctl.mono ha, fun _ _ => (h.move _ _).mono hb⟩
public def OpBound (m : e.Machine K) (a : ℝ) : Prop :=
  ∀ i, MatSmall a (m.op i)
lemma Small.ops (h : m.Small a b) (hδ : Fee K δ) (ha : 0 ≤ a)
    (hcost : e.toll a δ ≤ c) (hb : b ≤ c) :
    m.OpBound c := by
  have ha' : a ≤ a + e.padding * δ :=
    le_add_of_nonneg_right (mul_nonneg e.padding_nonneg hδ.nonneg)
  have one {X : Type} [DecidableEq X] :
      MatSmall (a + e.padding * δ) (1 : Matrix X X K) :=
    MatSmall.one.mono (ha.trans ha')
  intro o
  cases o with
  | step => rw [op]; exact (small_copied (h.move _ _)).mono hb
  | write =>
    rw [op]; unfold writeMat
    exact small_routed _ (fun _ => (small_aff hδ ha
      (small_blocks one (small_cols .zero (h.ctl.pen.mono ha')) .zero one) .zero).mono hcost)
  | pulse =>
    rw [op]; unfold shiftMat
    exact small_routed _ (fun _ => (small_aff hδ ha one
      (small_elim (((h.eta _).signed _).mono ha') .zero)).mono hcost)
  | scan v i =>
    have hM : MatSmall (a + e.padding * δ) (m.scanM v i) := by
      intro x y
      rw [scanM, of_apply]
      split
      · exact norm_mul_le_exp (h.ctl.speed v i x) (hδ.level e)
      · exact small_z
    rw [op]; unfold scanMat readMat
    refine small_routed _ (fun s => (small_aff hδ ha
      (small_blocks one .zero hM one) (small_elim .zero ?_)).mono hcost)
    rw [add_comm]
    exact (h.ctl.speed v i).smul (hδ.carry _ _ _ _)
lemma OpBound.full (h : m.OpBound a) (hδ : Fee K δ) :
    MatSmall (e.recipe.length * (a + log (Fintype.card e.Full) * δ)) m.full := by
  rcases hδ with rfl | ⟨rfl,hu⟩
  · rw [mul_one]
    exact MatSmall.list_prod (fun _ _ => h _)
  · rw [mul_zero, add_zero]
    exact MatSmall.list_prod_ultra (fun _ _ => h _)
end Machine
lemma shift_sub {x y : e.B → K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : VecSmall a x) (hxy : VecSmall (-b) (y - x)) :
    MatSmall (e.deg * (a+3) - b) (shiftMat x - shiftMat y) := by
  have hy : VecSmall (a+1) y := by
    simpa [max_eq_right (show -b ≤ a by linarith)] using hxy.add hx
  have hB := Real.one_le_exp (show 0 ≤ a+2 by linarith)
  have aux {z : e.B → K} (hz : VecSmall (a+1) z) (i : e.JointIdx) :
      (∑ j, ‖(1 : Matrix e.JointIdx e.JointIdx K) i j‖) +
        ‖Sum.elim z (0 : e.Memory → K) i‖ ≤ exp (a+2) := by
    apply le_trans (add_le_add le_rfl (small_elim hz .zero i))
    simp only [Matrix.one_apply, apply_ite norm, norm_one, norm_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_nonneg (a+1))
    rw [← Real.exp_add, add_assoc] at h
    norm_num at h
    linarith [Real.one_le_exp (show 0 ≤ a+1 by linarith)]
  intro i j
  rw [Matrix.sub_apply, norm_sub_rev, shiftMat, shiftMat]
  refine le_trans (norm_affMat_sub_le_of_sum hB (Real.exp_nonneg (-b)) (aux hy)
    (aux (hx.mono (by linarith))) ?_ i j) ?_
  · rintro (k|k)
    · simpa using hxy k
    · simpa using Real.exp_nonneg (-b)
  · rw [show (e.deg:ℝ) * (a+3) - b = (e.deg + e.deg * (a+2)) + -b by ring,
      Real.exp_add _ (-b), Real.exp_add (e.deg:ℝ), Real.exp_nat_mul]
    gcongr
    · linarith [Real.add_one_le_exp (e.deg:ℝ)]
    · omega
namespace Machine
public def Approx (r p : ℝ) (m m' : e.Machine K) : Prop :=
  ∀ i, Near r (-p) (m.op i) (m'.op i)
variable {r p r' p' : ℝ}
lemma Approx.symm (h : Approx r p m m') : Approx r p m' m :=
  fun i => (h i).symm
lemma Approx.mono (h : Approx r p m m') (hr : r ≤ r') (hp : p' ≤ p) :
    Approx r' p' m m' :=
  fun i => (h i).mono hr (neg_le_neg hp)
lemma Approx.trans (h : Approx r p m m') {m''} (h' : Approx r' p' m' m'')
    {r'' p''} (hr : r + r' ≤ r'') (hp : p'' + 1 ≤ p) (hp' : p'' + 1 ≤ p') :
    Approx r'' p'' m m'' :=
  fun i => ((h i).trans (h' i)).mono hr (by
    rw [← max_add_add_right]; apply max_le <;> linarith)
end Machine
public def dust (e : Layout) : ℝ := e.rankRatio * Fintype.card e.Full
lemma dust_nonneg (e : Layout) : 0 ≤ e.dust := by
  unfold dust Config.rankRatio; positivity
lemma dust_eq (e : Layout) :
    e.dust = Fintype.card e.Slot * (e.moveRank e.B e.J) := by
  rw [dust, Config.moveRank]
  change _ = _ * (_ * (Fintype.card (e.J × e.MonIdx) : ℝ))
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring
namespace Machine
variable {p : ℝ}
lemma approx_of_shift
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hs : ∀ s v, MatSmall (-p) (shiftMat (signed v (m.η s)) - shiftMat (signed v (m'.η s)))) :
    Approx e.dust p m m' := by
  cases m; cases m'
  dsimp only at hl hh hr hc
  subst_vars
  intro o
  cases o with
  | step =>
    rw [op, op, dust_eq]
    exact near_copied (hm _ _)
  | write => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | scan => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | pulse =>
    rw [op, op]
    refine (small_sub_routed _ ?_).near.mono e.dust_nonneg le_rfl
    exact fun _ => hs _ _
lemma approx_move
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl) (he : m.η = m'.η)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i)) :
    Approx e.dust p m m' :=
  approx_of_shift hl hh hr hc hm fun s v => by rw [he, sub_self]; exact MatSmall.zero
lemma approx
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hx : ∀ s, VecSmall a (m.η s)) (he : ∀ s, VecSmall (-b) (m'.η s - m.η s))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcst : p + e.deg * (a+3) ≤ b) :
    Approx e.dust p m m' := by
  refine approx_of_shift hl hh hr hc hm fun s v =>
    (shift_sub ha hb ((hx s).signed v) ?_).mono (by linarith)
  have h : signed v (-m.η s) = - signed v (m.η s) := by cases v <;> rfl
  simpa [sub_eq_add_neg, signed_add, h] using (he s).signed v
end Machine
lemma near_pushMove
    {p : Bool → Equiv.Perm e.J} {D : Bool → GL e.B K} {v : Bool}
    {A B : e.MoveMat K}
    (h : MatSmall (-b) (moveGauge (D (!v)) * A - reindexed p v B * moveGauge (D v)))
    (hD : GLBound a (D v)) (ha : 0 ≤ a)
    (hc : c + e.toll a 1 + log (Fintype.card (e.J × e.MonIdx)) ≤ b) :
    Near (e.moveRank e.B e.J) (-c) (pushMove p D v A) B := by
  have hs : MatSmall (-c) (reindexed p v (pushMove p D v A) - reindexed p v B) := by
    rw [pushMove_comm p D] at h
    have := (h.mul (small_moveGauge ha hD.inv)).mono
      (show _ ≤ -c by linarith)
    rw [← Matrix.sub_mul, Matrix.mul_assoc, ← moveGauge_mul, mul_inv_cancel,
      moveGauge_one, Matrix.mul_one] at this
    exact this
  refine (MatSmall.near ?_).mono (by unfold Config.moveRank Config.rankRatio; positivity) le_rfl
  rintro ⟨i,k⟩ ⟨j,l⟩
  obtain ⟨i,rfl⟩ := (p (!v)).surjective i
  obtain ⟨j,rfl⟩ := (p v).surjective j
  exact hs (i,k) (j,l)
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Trail ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix MatrixApprox Compiler
open Real (exp log)
variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}
public def dye (e : Layout) (a : ℝ) :=
  2 * e.toll a 1 + 2 * e.bits
public def gas (e : Layout) (a : ℝ) :=
  e.recipe.length * (a + e.bits + 2)
lemma gas_nonneg (ha : 0 ≤ a) : 0 ≤ e.gas a := by
  have : 0 ≤ e.bits := Real.log_natCast_nonneg _
  unfold gas
  positivity
lemma near_full {ops : e.Inst → e.FullMat K}
    (hm : m.OpBound a) (ha : 0 ≤ a)
    (hn : ∀ i, Near r (-p) (m.op i) (ops i))
    (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near (e.recipe.length*r) (-p') m.full (e.recipe.map ops).prod := by
  have hp₀ : 0 ≤ p := le_trans (add_nonneg hpr (gas_nonneg ha)) hp
  refine (Near.list_prod hp₀ (fun i _ => (hn i).mono le_rfl (by linarith))
    (fun i _ => hm i)).mono le_rfl ?_
  change e.gas a - p ≤ _
  linarith
lemma Machine.Approx.full (h : Approx r p m m') (hm : m.OpBound a) (ha : 0 ≤ a)
    (hr : e.recipe.length*r ≤ r') (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near r' (-p') m.full m'.full :=
  (near_full hm ha h hpr hp).mono hr le_rfl
lemma near_undress {A B : e.FullMat K} {g h : e.Gauge K}
    (hn : Near r (-p) (twist g h A) B) (hg : g.Tame a) (hh : h.Tame a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) : Near r (-p') A (twist g⁻¹ h⁻¹ B) := by
  rw [← twist_cancel g h A]
  refine ((hn.mul_left (hg.inv.small ha)).mul_right (hh.inv.inv.small ha)).mono le_rfl ?_
  unfold dye bits volume at hp
  linarith
variable [CharZero K]
public def Trail (G : Strategy e.setup) (t R r p : ℝ) (m : e.Machine K) : Prop :=
  ∃ ops : e.Inst → e.FullMat K,
    (∀ i, Near r (-p) (m.op i) (ops i)) ∧ Down G t R (e.recipe.map ops).prod
lemma Down.trail_after (h : Down G t R m'.full) (hn : Machine.Approx r p m m') :
    Trail G t R r p m :=
  ⟨m'.op, hn, h⟩
namespace Trail
lemma mono (h : Trail G t R r p m) (hr : r ≤ r') (hp : p' ≤ p) :
    Trail G t R r' p' m :=
  let ⟨ops, hn, hd⟩ := h
  ⟨ops, fun i => (hn i).mono hr (neg_le_neg hp), hd⟩
lemma close (h : Trail G t R r p m) (hm : m.OpBound a) (ha : 0 ≤ a)
    (hr : r' + e.recipe.length*r ≤ R) (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    CloseDown G t r' p' m.full := by
  obtain ⟨ops,hn,hd⟩ := h
  exact hd.near (near_full hm ha hn hpr hp).symm hr
lemma approx (h : Trail G t R r p m') {d q} (hn : Machine.Approx d q m m')
    (hr : d + r ≤ r') (hp : p' + 1 ≤ p) (hq : p' + 1 ≤ q) :
    Trail G t R r' p' m := by
  obtain ⟨ops,h',hd⟩ := h
  refine ⟨ops, fun i => ((hn i).trans (h' i)).mono hr ?_, hd⟩
  rw [← max_add_add_right]; apply max_le <;> linarith
lemma wear (h : Trail G t R r p m') {g : e.Dress K} {d}
    (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (he : ∀ i, LowRank d (worn g m.op i - m'.op i))
    (hr : r + d ≤ r') (hp : p' + e.dye a ≤ p) :
    Trail G t R r' p' m := by
  obtain ⟨ops,hn,hd⟩ := h
  refine ⟨worn g⁻¹ ops, fun i => ?_, ?_⟩
  · have he' := (he i).neg
    rw [neg_sub] at he'
    exact near_undress (((hn i).symm.trans_lowRank he').symm.mono hr le_rfl) (hg _) (hg _) ha hp
  · rw [← walk_recipe.twist_prod]
    exact hd.wear _ _
lemma align (h : Trail G t R r p m') {g : e.Dress K}
    (he : worn g m.op = m'.op) (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) :
    Trail G t R r p' m :=
  h.wear hg ha (fun _ => by rw [he, sub_self]; exact LowRank.zero) (add_zero _).le hp
end Trail
lemma CloseDown.wear {A : e.FullMat K} (h : CloseDown G t r p A) {g g'}
    (hg : Gauge.Tame g a) (hg' : Gauge.Tame g' a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) : CloseDown G t r p' (twist g g' A) :=
  h.sides (slides_gauge _) (slides_gauge _) (hg.small ha) (hg'.inv.small ha)
    (by rw [add_assoc]; exact hp)
lemma CloseDown.rank {A B : e.FullMat K} (h : CloseDown G t r p A)
    {d} (he : LowRank d (A - B)) (hr : r' + d ≤ r) :
    CloseDown G t r' p B := by
  obtain ⟨C,hc,hs⟩ := h
  exact ⟨_, hc.add_rank he.neg hr, by rwa [show B - (C + -(A-B)) = A-C by abel]⟩
lemma CloseDown.push (h : CloseDown G t r p m.full) {g : e.Dress K} {d}
    (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (he : ∀ i, LowRank d (worn g m.op i - m'.op i))
    (hr : r' + e.recipe.length*d ≤ r) (hp : p' + e.dye a ≤ p) :
    CloseDown G t r' p' m'.full := by
  refine (h.wear (hg false) (hg false) ha hp).rank ?_ hr
  rw [twist_full]
  exact LowRank.list_prod_sub (fun i _ => he i)
lemma CloseDown.mix {A B : e.FullMat ℂ} (h : CloseDown G t r p A)
    {L R} (hl : MatSmall a L) (hr : MatSmall a R)
    (he : LowRows (mixer L * A * mixer R) B)
    (hp : p' + 2*a + 2*e.bits ≤ p) :
    CloseDown G t r p' B := by
  refine (h.sides ?_ ?_ (mixer_bound hl) (mixer_bound hr) hp).transfer he.formatted
  · exact slides_sector _
  · exact slides_sector _
lemma near_mask {A B : e.FullMat ℂ} (h : Near r a A B) (T) :
    Near r a (A * mask T) (B * mask T) := by
  obtain ⟨X,hx,he⟩ := h
  refine ⟨_, hx.mul_right (mask T), ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.sub_mul]
  intro i j
  rw [mul_mask]
  split
  · exact he _ _
  · exact small_z
variable {w : e.WorldData} {u : w.Param → ℂ}
lemma Paths.dial_small (f : Paths w) {M} (hm : MatSmall a M) (ha : 0 ≤ a) :
    (f.dial M).Small (a + 2*e.s) :=
  ⟨f.bound_speed M ha hm, (f.valid.P_bound false).mat.mono (by linarith [e.one_le_s])⟩
lemma small_ideal (hw : w.Valid) {T : GL e.B ℤ} (hT : GLBound e.s T) (v perm) :
    MatSmall (e.toll (5*e.s) 1) (w.ideal v T perm) := by
  have h := ((hw.P_bound (!v)).mul hT.complex).mul (hw.P_bound v).inv
  have h' : GLBound (5*e.s) (w.action v T) := h.mono (by linarith [e.log_cardB])
  exact small_routed perm (fun _ => small_register (by positivity) h'.mat)
lemma Paths.move_small (f : Paths w) (v i) :
    MatSmall (e.toll (5*e.s) 1) (f.move v i) := by
  cases v
  · exact small_ideal f.valid (f.bound_T _) _ _
  · exact small_ideal f.valid (f.bound_T _).inv _ _
public structure Tray (e : Layout) where
  label : e.SampleIdx → e.B → e.Z
  η : e.Points
namespace Tray
variable (v : e.Tray)
public def mkMachine (w : e.WorldData) (ctl : e.Control ℂ)
    (move : Bool → e.B → e.MoveMat ℂ) : e.Machine ℂ :=
  ⟨v.label, w.handle, w.r, v.η, move, ctl⟩
public def actual (w : e.WorldData) (ctl : e.Control ℂ) (u : w.Param → ℂ) : e.Machine ℂ :=
  v.mkMachine w ctl (w.atPlace refHom u)
public def localized (f : Net w R) (ctl : e.Control ℂ) : e.Machine ℂ :=
  v.mkMachine w ctl f.move
public def ideal (f : Paths w) (M : Matrix e.B e.B ℂ) : e.Machine ℂ :=
  v.mkMachine w (f.dial M) f.move
lemma localized_local (f : Net w R) (ctl) :
    f.Local (v.localized f ctl) :=
  ⟨rfl,rfl,rfl⟩
lemma ideal_ideal (f : Paths w) (M) :
    f.Ideal M (v.ideal f M) :=
  ⟨rfl,rfl,rfl,rfl⟩
lemma approx_ideal {f : Paths w} (hf : f.Simulated u) (M) :
    Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) (v.ideal f M) :=
  Machine.approx_move rfl rfl rfl rfl rfl hf
lemma find_net (hw : w.Valid) (hr : (e.s : ℝ) ≤ R) (h : w.LocalAt u R p) :
    ∃ f : Net w R, ∀ (v : e.Tray) ctl,
      Machine.Approx e.dust p (v.actual w ctl u) (v.localized f ctl) := by
  obtain ⟨f,hf⟩ := exists_net hw hr h
  exact ⟨f, fun _ _ => Machine.approx_move rfl rfl rfl rfl rfl hf⟩
public def nudge (P : GL e.B ℂ) (d : e.SampleIdx → e.B → ℤ) : e.Tray :=
  ⟨fun i => v.label i + reduce e.n (d i), fun i => v.η i - P • frac e.n (d i)⟩
lemma localized_nudge (f : Net w R) (ctl) {d}
    (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i)))
    (hr : (e.s : ℝ)^50 ≤ R) :
    ∃ g : e.Dress ℂ, (∀ i, (g i).Tame 0) ∧
      ∀ op, LowRank e.dust (worn g (v.localized f ctl).op op -
        ((v.nudge (w.P false) d).localized f ctl).op op) := by
  obtain ⟨g,hg,h⟩ := tiny_nudge (v.localized_local f ctl) hd
  refine ⟨g,hg,fun op => (h op).mono ?_⟩
  unfold dust Config.rankRatio
  gcongr
public def clean (P M : GL e.B ℂ) (X : e.Points) : e.Tray :=
  ⟨0, fun i => (P * M⁻¹) • X i⟩
lemma clean_slices (P M : GL e.B ℂ) (f : Net w R) (ctl) :
    Slices 2 (fun X => ((clean P M X).localized f ctl).full) :=
  Machine.slices (m := (clean P M 0).localized f ctl) (f := f) (P * M⁻¹).val ((clean P M 0).localized_local f ctl).step
public def Realizes (P : GL e.B ℂ) (M : Matrix e.B e.B ℂ) (X : e.Points) (a : ℝ) : Prop :=
  ∃ x : e.SampleIdx → e.B → ℤ, (∀ i, reduce e.n (x i) = v.label i) ∧
    (∀ i, VecSmall a (frac e.n (x i))) ∧
    ∀ i, M *ᵥ SumPoint P e.n (v.η i) (x i) = X i
lemma Realizes.mono {v : e.Tray} {P M X} (h : v.Realizes P M X a) {b} (ha : a ≤ b) :
    v.Realizes P M X b :=
  let ⟨x,h1,h2,h3⟩ := h
  ⟨x,h1,fun i => (h2 i).mono ha,h3⟩
lemma clean_realizes (P M : GL e.B ℂ) (X : e.Points) (a) :
    (clean P M X).Realizes P M.val X a := by
  refine ⟨fun _ => 0, fun i => reduce_zero _, fun i => ?_, fun i => ?_⟩
  · rw [frac_zero]; exact VecSmall.zero
  · simp [clean, ← gsmul, sumPoint_def, frac_zero, mul_smul]
lemma Realizes.clean {v : e.Tray} {P M : GL e.B ℂ} {X} (h : v.Realizes P M.val X a) :
    ∃ d, (∀ i, VecSmall a (frac e.n (d i))) ∧ v.nudge P d = Tray.clean P M X := by
  obtain ⟨x,hx,hb,he⟩ := h
  refine ⟨fun i => -x i, fun i => by rw [frac_neg]; exact (hb i).neg, ?_⟩
  unfold nudge Tray.clean
  congr 1
  · funext i
    rw [reduce_neg, hx, add_neg_cancel]
    rfl
  · funext i
    rw [frac_neg, ← he]
    simp [← gsmul, sumPoint_def, mul_smul, smul_add]
lemma Realizes.sends {v : e.Tray} {f : Paths w} {M X}
    (h : v.Realizes (w.P false) M X e.s) {T} (ht : e.keep ⊆ T) :
    ∃ pick : (e.Idle × e.SubSamples) ↪ e.Sector, ∀ i j,
      Reads (rectified (twist (Paths.output w) (Paths.encoder w)⁻¹
        ((v.ideal f M).full * mask T)))ᵀ
        PolyAction.Mon.val PolyAction.Mon.val PolyAction.Mon.val PolyAction.Mon.val
        (pick (i,j)) (X (e.front j)) := by
  obtain ⟨x,hx,hb,he⟩ := h
  let l : Lifts (v.ideal f M) e.s := ⟨x,hx,hb⟩
  refine ⟨((Function.Embedding.refl _).prodMap e.front).trans (f.pick l), fun i j => ?_⟩
  rw [← he]
  exact reads_rectified ((v.ideal_ideal f M).sends_mask l i (ht (e.front_kept j)))
end Tray
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Scales ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
public class Big (e : Layout) : Prop where
  large : exp 100 ≤ e.s
variable (e : Layout) [Big e]
lemma large : exp 100 ≤ e.s := Big.large
lemma s_ge_big : (10 ^ 20 : ℝ) ≤ e.s := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2p : (2 : ℝ) ^ 100 ≤ exp 100 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 100
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at this
  exact le_trans (by norm_num) (h2p.trans e.large)
lemma s_pos : (0 : ℝ) < e.s := lt_of_lt_of_le (by norm_num) e.s_ge_big
lemma one_le_s' : (1 : ℝ) ≤ e.s := le_trans (by norm_num) e.s_ge_big
lemma kScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k :=
  ⟨e.large, e.valid.k_ge⟩
lemma k_ge_exp_s1000 : exp ((e.s:ℝ)^1000) ≤ e.k := e.valid.k_ge
lemma s_pow_le_k (m : ℕ) (hm : m ≤ 1000) : (e.s : ℝ) ^ m ≤ e.k := by
  have hs1 : (1 : ℝ) ≤ e.s := e.one_le_s'
  have h1 : (e.s : ℝ) ^ m ≤ (e.s : ℝ) ^ 1000 := pow_le_pow_right₀ hs1 hm
  have h2 : (e.s : ℝ) ^ 1000 ≤ exp ((e.s : ℝ) ^ 1000) := by linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 1000)]
  exact h1.trans (h2.trans e.valid.k_ge)
lemma k_ge_big : (10 ^ 20 : ℝ) ≤ e.k :=
  e.s_ge_big.trans (by simpa using e.s_pow_le_k 1 (by omega))
lemma one_le_k : (1 : ℝ) ≤ e.k := le_trans (by norm_num) e.k_ge_big
lemma k_pos_real : (0 : ℝ) < e.k := lt_of_lt_of_le (by norm_num) e.k_ge_big
lemma s1000_le_log_k : (e.s : ℝ) ^ 1000 ≤ log e.k := by
  rw [← Real.log_exp ((e.s : ℝ) ^ 1000)]
  exact Real.log_le_log (Real.exp_pos _) e.valid.k_ge
lemma exp_s3_le_k : exp ((e.s : ℝ) ^ 3) ≤ e.k := by
  have hs1 : (1 : ℝ) ≤ e.s := e.one_le_s'
  exact (Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by omega))).trans e.valid.k_ge
lemma exp_s100_le_k : exp ((e.s : ℝ) ^ 100) ≤ e.k := by
  have hs1 : (1 : ℝ) ≤ e.s := e.one_le_s'
  exact (Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by omega))).trans e.valid.k_ge
lemma k_pow_11_le_ell : (e.k : ℝ) ^ 11 ≤ e.ℓ := by
  have h1 : 11 ≤ Fintype.card e.B + 10 := by have := e.valid.b_pos; omega
  exact (pow_le_pow_right₀ e.one_le_k h1).trans e.valid.ell_ge
lemma ellScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ :=
  ⟨e.large, e.valid.k_ge, (one_le_pow₀ e.one_le_k).trans e.k_pow_11_le_ell⟩
lemma bScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ ∧
    0 < Fintype.card e.B ∧ Fintype.card e.B ≤ e.s :=
  ⟨e.large, e.valid.k_ge, e.ellScale.2.2, e.valid.b_pos, e.valid.b_le⟩
lemma ell_pos : 0 < e.ℓ := lt_of_lt_of_le zero_lt_one e.ellScale.2.2
lemma b_le_s_real : (Fintype.card e.B : ℝ) ≤ e.s := by exact_mod_cast e.valid.b_le
lemma one_le_b_real : (1 : ℝ) ≤ Fintype.card e.B := by exact_mod_cast e.valid.b_pos
lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]
omit [Big e] in
lemma idle_pos : 0 < Fintype.card e.Idle := Fintype.card_pos
lemma idle_size :
    (Fintype.card e.Idle : ℝ) ≤ exp (e.k * e.ℓ) := by
  have eq : Fintype.card e.Clock = (e.n ^ Fintype.card e.B) ^ Fintype.card e.B := by
    rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card]
  unfold Idle
  rw [Fintype.card_prod, Fintype.card_prod, eq, Fintype.card_fun, ZMod.card]
  push_cast
  have hn_pos : (0 : ℝ) ≤ e.n := Nat.cast_nonneg _
  have h1 : (((e.n : ℝ) ^ Fintype.card e.B) ^ Fintype.card e.B) ≤
      exp ((Fintype.card e.B * Fintype.card e.B : ℕ) * e.ℓ) := by
    rw [← pow_mul, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hn_pos e.valid.n_le _
  have h2 : (e.n : ℝ) ^ Fintype.card e.B ≤ exp ((Fintype.card e.B : ℕ) * e.ℓ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hn_pos e.valid.n_le _
  have hprod : (e.n : ℝ) ^ Fintype.card e.B *
      (((e.n : ℝ) ^ Fintype.card e.B) ^ Fintype.card e.B * (Fintype.card e.J : ℝ)) ≤
      exp ((Fintype.card e.B : ℕ) * e.ℓ) *
      (exp ((Fintype.card e.B * Fintype.card e.B : ℕ) * e.ℓ) * exp e.ℓ) := by
    gcongr; exact e.cardJ
  refine hprod.trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hB : (Fintype.card e.B : ℝ) ≤ e.s := e.b_le_s_real
  have hs3 : 1 + (e.s : ℝ) ^ 2 + e.s ≤ e.k := by
    have hsq := e.s_pow_le_k 3 (by omega)
    have hs := e.s_ge_big
    nlinarith [sq_nonneg ((e.s : ℝ) - 1)]
  push_cast
  have hbb : (Fintype.card e.B : ℝ) * (Fintype.card e.B : ℝ) ≤ (e.s : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul hB hB (by positivity) e.s_pos.le
  have hcoef : 1 + (Fintype.card e.B : ℝ) * (Fintype.card e.B : ℝ) + (Fintype.card e.B : ℝ) ≤ e.k := by
    linarith
  have := mul_le_mul_of_nonneg_right hcoef e.ell_pos.le
  linarith
lemma setup_valid : e.setup.Valid where
  pos := e.valid.b_pos
  idle := inferInstanceAs (Nonempty e.Idle)
  slack := by
    change 100 + (Fintype.card e.B : ℝ) + Fintype.card e.B ≤ (e.s:ℝ)^3
    have hB := e.b_le_s_real
    have hs := e.s_ge_big
    nlinarith [sq_nonneg (e.s : ℝ)]
  size := by
    change ((e.s:ℝ)^3)^100 ≤ log e.k
    rw [← pow_mul]
    exact (pow_le_pow_right₀ e.one_le_s' (by omega)).trans e.s1000_le_log_k
  length := by
    change 10 * ((e.k:ℝ)^(Fintype.card e.B + 1) + log (Fintype.card e.Idle)) ≤
      (e.k:ℝ)^10 * e.ℓ
    have h1 : (e.k : ℝ) ^ (Fintype.card e.B + 1) ≤ e.ℓ :=
      (pow_le_pow_right₀ e.one_le_k (by omega)).trans e.valid.ell_ge
    have h2 : log (Fintype.card e.Idle) ≤ e.k * e.ℓ := by
      have hi : (0 : ℝ) < Fintype.card e.Idle := by exact_mod_cast e.idle_pos
      simpa [Real.log_exp] using Real.log_le_log hi e.idle_size
    have hk : (100 : ℝ) ≤ e.k := le_trans (by norm_num) e.k_ge_big
    have hk10 : 20 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 10 := by
      have h2' : (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
      nlinarith
    have hkl : 10 * (e.ℓ + e.k * e.ℓ) ≤ 20 * (e.k : ℝ) * e.ℓ := by
      have := mul_le_mul_of_nonneg_right e.one_le_k e.ell_pos.le
      nlinarith
    have hkl2 : 20 * (e.k : ℝ) * e.ℓ ≤ (e.k : ℝ) ^ 10 * e.ℓ :=
      mul_le_mul_of_nonneg_right hk10 e.ell_pos.le
    linarith
omit [Big e] in
lemma mem_card :
    Fintype.card e.Memory = 2 * Fintype.card e.B := by
  rw [Fintype.card_sum, two_mul]
omit [Big e] in
lemma joint_card :
    Fintype.card e.JointIdx = 3 * Fintype.card e.B := by
  rw [Fintype.card_sum, mem_card]; omega
lemma format_aux (m : ℕ) (hm : m ≤ 3 * e.s) :
    ((e.deg + 1 : ℝ)^m) ≤ exp ((e.s:ℝ)^3 / 2) * (e.k:ℝ)^m := by
  calc
    _ ≤ ((e.s:ℝ)^2 * e.k)^m := by
      gcongr
      change (200 * Fintype.card e.B * e.k : ℕ) + (1 : ℝ) ≤ (e.s : ℝ) ^ 2 * e.k
      push_cast
      have hB := e.b_le_s_real
      have hs := e.s_ge_big
      have hk := e.one_le_k
      have h1 : 200 * (Fintype.card e.B : ℝ) + 1 ≤ (e.s : ℝ) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 e.k_pos_real.le
      nlinarith
    _ ≤ _ := by
      rw [mul_pow]; gcongr
      rw [← pow_mul]
      have hlog : (2 * m : ℝ) * log e.s ≤ (e.s : ℝ) ^ 3 / 2 := by
        have hm' : (m : ℝ) ≤ 3 * e.s := by exact_mod_cast hm
        have hls : log e.s ≤ e.s := log_le_self_of_pos e.s_pos
        have hs := e.s_ge_big
        have h2m : (2 * m : ℝ) ≤ 6 * e.s := by linarith
        have hlog_nn : 0 ≤ log e.s := Real.log_nonneg e.one_le_s'
        have hmul : (2 * m : ℝ) * log e.s ≤ 6 * e.s * e.s :=
          mul_le_mul h2m hls hlog_nn (by positivity)
        nlinarith [sq_nonneg (e.s : ℝ)]
      have hpow : (e.s : ℝ) ^ (2 * m) = exp ((2 * m : ℝ) * log e.s) := by
        rw [show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log e.s_pos]
      rw [hpow]
      exact Real.exp_le_exp.mpr hlog
lemma format_mon (X : Type) [Fintype X] {d : ℕ} (hd : d ≤ e.deg)
    (hm : Fintype.card X ≤ 3 * e.s) :
    (Fintype.card (Mon X d) : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^Fintype.card X := by
  calc
    _ ≤ (d + 1 : ℝ)^Fintype.card X := by exact_mod_cast Mon.card_le X d
    _ ≤ (e.deg + 1 : ℝ)^Fintype.card X := by gcongr
    _ ≤ _ := (e.format_aux _ hm).trans (by gcongr; linarith [pow_nonneg e.s_pos.le 3])
lemma format_Y {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.Y d) : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^Fintype.card e.B :=
  e.format_mon _ hd (by have := e.valid.b_le; omega)
lemma format_joint :
    (Fintype.card e.MonIdx : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^(3 * Fintype.card e.B) := by
  rw [← joint_card]
  exact e.format_mon _ le_rfl (by rw [joint_card]; gcongr; exact e.valid.b_le)
lemma guess_size :
    (Fintype.card e.Guess : ℝ) ≤ exp ((e.s:ℝ)^3 / 2) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Int.card_Icc]
  have hr : (0 : ℝ) < exp (5 * e.s : ℝ) := Real.exp_pos _
  have hcr : (e.carryRadius : ℝ) ≤ exp (5 * e.s : ℝ) + 1 := by
    unfold carryRadius
    exact (Int.ceil_lt_add_one _).le
  have hbase : ((e.carryRadius + 1 - -e.carryRadius).toNat : ℝ) ≤ exp (6 * e.s : ℝ) := by
    have hnn : 0 ≤ e.carryRadius + 1 - -e.carryRadius := by
      unfold carryRadius
      have : (0 : ℤ) ≤ ⌈exp (5 * e.s : ℝ)⌉ := Int.ceil_nonneg hr.le
      omega
    have hcast : ((e.carryRadius + 1 - -e.carryRadius).toNat : ℝ) =
        ((e.carryRadius + 1 - -e.carryRadius : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]
    push_cast
    have h1 : (2 : ℝ) * (exp (5 * e.s : ℝ) + 1) + 1 ≤ exp (e.s : ℝ) * exp (5 * e.s : ℝ) := by
      have he : (10 : ℝ) ≤ exp (e.s : ℝ) := by
        have := e.s_ge_big; linarith [Real.add_one_le_exp (e.s : ℝ)]
      have he5 : (1 : ℝ) ≤ exp (5 * e.s : ℝ) := Real.one_le_exp (by positivity)
      nlinarith
    have h2 : exp (e.s : ℝ) * exp (5 * e.s : ℝ) = exp (6 * e.s : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hpow : (((e.carryRadius + 1 - -e.carryRadius).toNat : ℝ) ^ Fintype.card e.B) ^ 2 ≤
      exp (6 * e.s : ℝ) ^ (2 * Fintype.card e.B) := by
    rw [← pow_mul, mul_comm (Fintype.card e.B) 2]
    exact pow_le_pow_left₀ (by positivity) hbase _
  have hcast2 : ((((e.carryRadius + 1 - -e.carryRadius).toNat ^ Fintype.card e.B) ^ 2 : ℕ) : ℝ) =
      (((e.carryRadius + 1 - -e.carryRadius).toNat : ℝ) ^ Fintype.card e.B) ^ 2 := by push_cast; rfl
  rw [hcast2]
  refine hpow.trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have hB := e.b_le_s_real
  have hs := e.s_ge_big
  nlinarith [sq_nonneg (e.s : ℝ)]
lemma format_sector :
    (Fintype.card e.Sector : ℝ) ≤ exp ((e.s:ℝ)^3) *
      Fintype.card e.Idle * (e.k:ℝ)^Fintype.card e.B := by
  rw [Fintype.card_congr e.sectorEquiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  have aux : (e.deg:ℝ)^Fintype.card e.B ≤ _ :=
    le_trans (by gcongr; simp)
      (e.format_aux (Fintype.card e.B) (by have := e.valid.b_le; omega))
  push_cast
  refine le_trans (mul_le_mul aux (mul_le_mul_of_nonneg_left e.guess_size (by positivity))
    (by positivity) (by positivity)) ?_
  nth_rw 3 [show (e.s:ℝ)^3 = (e.s:ℝ)^3/2 + (e.s:ℝ)^3/2 by ring]
  rw [Real.exp_add]
  exact le_of_eq (by ring)
lemma format_volume :
    e.volume ≤ exp (2 * (e.s:ℝ)^3) * Fintype.card e.Idle *
      (e.k:ℝ)^(4 * Fintype.card e.B) := by
  rw [volume, Fintype.card_prod, Nat.cast_mul]
  refine le_trans (mul_le_mul e.format_sector e.format_joint (by positivity) (by positivity)) ?_
  rw [two_mul, Real.exp_add, show 4 * Fintype.card e.B = Fintype.card e.B + 3 * Fintype.card e.B by omega, pow_add]
  exact le_of_eq (by ring)
omit [Big e] in
lemma slot_pos : 0 < Fintype.card e.Slot := by
  rw [Fintype.card_congr e.slotEquiv]
  exact Fintype.card_pos
omit [Big e] in
lemma volume_pos : 0 < e.volume := by
  have := Fintype.card_pos_iff.mp e.slot_pos
  unfold volume
  exact Nat.cast_pos.mpr Fintype.card_pos
lemma bit_cap : e.volume ≤ exp ((e.k:ℝ)^2*e.ℓ) := by
  refine e.format_volume.trans ?_
  have h1 : exp (2 * (e.s : ℝ) ^ 3) * Fintype.card e.Idle * (e.k : ℝ) ^ (4 * Fintype.card e.B) ≤
      exp (2 * (e.s : ℝ) ^ 3) * exp (e.k * e.ℓ) * exp (4 * (Fintype.card e.B : ℝ) * log e.k) := by
    have hpow : (e.k : ℝ) ^ (4 * Fintype.card e.B) = exp (4 * (Fintype.card e.B : ℝ) * log e.k) := by
      rw [show 4 * (Fintype.card e.B : ℝ) = ((4 * Fintype.card e.B : ℕ) : ℝ) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log e.k_pos_real]
    rw [hpow]
    gcongr
    exact e.idle_size
  refine h1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs3 : 2 * (e.s : ℝ) ^ 3 ≤ e.k * e.ℓ := by
    have hsk := e.s_pow_le_k 4 (by omega)
    have hs := e.s_ge_big
    have hl := e.ellScale.2.2
    have h2s : 2 * (e.s : ℝ) ^ 3 ≤ e.k := by nlinarith [sq_nonneg (e.s : ℝ)]
    nlinarith
  have h4b : 4 * (Fintype.card e.B : ℝ) * log e.k ≤ e.k * e.ℓ := by
    have hlk : log e.k ≤ e.k := log_le_self_of_pos e.k_pos_real
    have hB : 4 * (Fintype.card e.B : ℝ) ≤ e.ℓ := by
      have h1' : (Fintype.card e.B : ℝ) ≤ e.s := e.b_le_s_real
      have h2' : 4 * (e.s : ℝ) ≤ e.k := by have := e.s_pow_le_k 2 (by omega); have := e.s_ge_big; nlinarith
      have h3' : (e.k : ℝ) ≤ e.ℓ := (le_self_pow₀ e.one_le_k (by norm_num : 11 ≠ 0)).trans e.k_pow_11_le_ell
      linarith
    exact mul_le_mul hB hlk (Real.log_nonneg e.one_le_k) e.ell_pos.le |>.trans_eq (mul_comm _ _)
  have hk := e.k_ge_big
  have hkl : 3 * (e.k : ℝ) * e.ℓ ≤ (e.k : ℝ) ^ 2 * e.ℓ := by
    have : 3 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 2 := by nlinarith
    nlinarith [e.ell_pos]
  linarith
lemma bit_size : e.bits ≤ (e.k:ℝ)^2*e.ℓ := by
  simpa [bits] using Real.log_le_log e.volume_pos e.bit_cap
omit [Big e] in
lemma move_bits : log (Fintype.card (e.J × e.MonIdx)) ≤ e.bits := by
  apply Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
  rw [volume, Nat.cast_le, Fintype.card_prod e.Sector, Fintype.card_prod e.Slot,
    Fintype.card_prod, Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ e.slot_pos
public def quota : ℝ := (e.k:ℝ)^10 * e.ℓ
lemma sectors_quota : (Fintype.card e.Sector : ℝ) ≤ exp e.quota := by
  apply le_trans (b := e.volume)
  · rw [volume, Nat.cast_le, Fintype.card_prod e.Sector]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  · refine e.bit_cap.trans (Real.exp_le_exp.mpr ?_)
    unfold quota
    have := pow_le_pow_right₀ e.one_le_k (show 2 ≤ 10 by omega)
    exact mul_le_mul_of_nonneg_right this e.ell_pos.le
private lemma mon_quota (X : Type) [Fintype X] {d : ℕ} (hd : d ≤ e.deg)
    (hm : Fintype.card X ≤ 3 * e.s) :
    (Fintype.card (Mon X d) : ℝ) ≤ exp e.quota := by
  refine (e.format_mon X hd hm).trans ?_
  have hpow : (e.k : ℝ) ^ Fintype.card X = exp ((Fintype.card X : ℝ) * log e.k) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log e.k_pos_real, Real.rpow_natCast]
  rw [hpow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold quota
  have hX : (Fintype.card X : ℝ) ≤ 3 * e.s := by exact_mod_cast hm
  have hlk : log e.k ≤ e.k := log_le_self_of_pos e.k_pos_real
  have hs3 : (e.s : ℝ) ^ 3 ≤ e.k := e.s_pow_le_k 3 (by omega)
  have h3s : 3 * (e.s : ℝ) ≤ e.k := by have := e.s_pow_le_k 2 (by omega); have := e.s_ge_big; nlinarith
  have h1 : (Fintype.card X : ℝ) * log e.k ≤ (e.k : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul (hX.trans h3s) hlk (Real.log_nonneg e.one_le_k) e.k_pos_real.le
  have hk := e.k_ge_big
  have hk10 : (e.k : ℝ) + (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := by
    have : (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
    nlinarith
  have := mul_le_mul_of_nonneg_left e.ellScale.2.2 (pow_nonneg e.k_pos_real.le 10)
  linarith
lemma Y_quota {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.Y d) : ℝ) ≤ exp e.quota :=
  e.mon_quota _ hd (by have := e.valid.b_le; omega)
lemma M_quota {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.M d) : ℝ) ≤ exp e.quota :=
  e.mon_quota _ hd (by rw [mem_card]; have := e.valid.b_le; omega)
lemma quota_pos : 0 < e.quota := by
  unfold quota; have := e.k_pos_real; have := e.ell_pos; positivity
lemma degree_lt_edge : e.setup.degree < e.edge := by
  change 4 * (Fintype.card e.B + Fintype.card e.B) * e.k < 20 * Fintype.card e.B * e.k
  have hb := e.valid.b_pos
  have hk : 0 < e.k := by exact_mod_cast e.k_pos_real
  nlinarith
omit [Big e] in
lemma edge_le_deg : e.edge ≤ e.deg := by rw [e.deg_eq]; omega
lemma threshold_le :
    e.setup.threshold e.quota ≤ (e.k:ℝ)^20*e.ℓ := by
  change (((e.s:ℝ)^3)^10)^101 * (e.quota + e.quota) ≤ (e.k:ℝ)^20 * e.ℓ
  unfold quota
  rw [← pow_mul, ← pow_mul]
  have hs3030 : (e.s : ℝ) ^ 3030 * 2 ≤ (e.k : ℝ) ^ 10 := by
    have h1 : (e.s : ℝ) ^ 1000 ≤ e.k := e.s_pow_le_k 1000 le_rfl
    have h2 : ((e.s : ℝ) ^ 1000) ^ 4 ≤ (e.k : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
    rw [← pow_mul] at h2
    have h3 : (e.s : ℝ) ^ 3030 * 2 ≤ (e.s : ℝ) ^ 4000 := by
      have hs := e.s_ge_big
      have hle : (e.s : ℝ) ^ 3031 ≤ (e.s : ℝ) ^ 4000 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have : (e.s : ℝ) ^ 3030 * 2 ≤ (e.s : ℝ) ^ 3030 * e.s := by gcongr; linarith
      rw [← pow_succ] at this
      exact this.trans hle
    have h4 : (e.k : ℝ) ^ 4 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
    exact h3.trans (h2.trans h4)
  have hmul := mul_le_mul_of_nonneg_right hs3030 (mul_nonneg (pow_nonneg e.k_pos_real.le 10) e.ell_pos.le)
  have heq1 : (e.s : ℝ) ^ (3 * 10 * 101) * ((e.k : ℝ) ^ 10 * e.ℓ + (e.k : ℝ) ^ 10 * e.ℓ) =
      ((e.s : ℝ) ^ 3030 * 2) * ((e.k : ℝ) ^ 10 * e.ℓ) := by ring
  have heq2 : (e.k : ℝ) ^ 10 * ((e.k : ℝ) ^ 10 * e.ℓ) = (e.k : ℝ) ^ 20 * e.ℓ := by ring
  linarith
public def chip : ℝ := e.recipe.length * e.dust
omit [Big e] in
lemma chip_nonneg : 0 ≤ e.chip :=
  mul_nonneg (by positivity) e.dust_nonneg
lemma chips_fit :
    (e.maxDepth + 2) * (4 * e.chip) ≤ e.setup.budget := by
  change (_ + _) * (4 * (e.recipe.length * (e.rankRatio * e.volume))) ≤
    exp (-(((e.s:ℝ)^3)^12)) * Fintype.card e.Idle *
      (e.k:ℝ)^(2 * (Fintype.card e.B + Fintype.card e.B))
  rw [show 2 * (Fintype.card e.B + Fintype.card e.B) = 4 * Fintype.card e.B by omega]
  calc
    _ ≤ (e.maxDepth + 2) * (4 * (e.recipe.length * (e.rankRatio *
        (exp (2 * (e.s:ℝ)^3) * Fintype.card e.Idle * (e.k:ℝ)^(4 * Fintype.card e.B))))) := by
        have hr : 0 ≤ e.rankRatio := Real.exp_nonneg _
        have hd : 0 ≤ e.maxDepth := Real.exp_nonneg _
        gcongr
        exact e.format_volume
    _ = ((e.maxDepth + 2) * 4 * e.recipe.length * e.rankRatio * exp (2 * (e.s:ℝ)^3)) *
        Fintype.card e.Idle * (e.k:ℝ)^(4 * Fintype.card e.B) := by simp only [mul_assoc]
    _ ≤ _ := by
      gcongr
      rw [recipe_length]
      unfold Config.maxDepth Config.rankRatio
      have hmd : exp (2 * (e.s : ℝ) ^ 2) + 2 ≤ exp (3 * (e.s : ℝ) ^ 2) := by
        have h1 : (2 : ℝ) ≤ exp (2 * (e.s : ℝ) ^ 2) := by
          have hs := e.s_ge_big; nlinarith [Real.add_one_le_exp (2 * (e.s : ℝ) ^ 2)]
        have h2 : (3 : ℝ) ≤ exp ((e.s : ℝ) ^ 2) := by
          have hs := e.s_ge_big; nlinarith [Real.add_one_le_exp ((e.s : ℝ) ^ 2)]
        have h3 : exp (3 * (e.s : ℝ) ^ 2) = exp (2 * (e.s : ℝ) ^ 2) * exp ((e.s : ℝ) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (2 * (e.s : ℝ) ^ 2)]
      have hrec : 4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) ≤ exp (e.s : ℝ) := by
        push_cast
        have hB := e.b_le_s_real
        have hs := e.s_ge_big
        have h1 : 4 * (6 * (e.s : ℝ) + 4) ≤ (e.s : ℝ) ^ 2 := by nlinarith
        have h2 : (e.s : ℝ) ^ 2 ≤ exp (e.s : ℝ) := by
          have := Real.pow_div_factorial_le_exp (e.s : ℝ) e.s_pos.le 3
          norm_num [Nat.factorial] at this
          nlinarith
        nlinarith
      have hprod : (exp (2 * (e.s : ℝ) ^ 2) + 2) * 4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) *
          exp (-(e.s : ℝ) ^ 50) * exp (2 * (e.s : ℝ) ^ 3) ≤
          exp (3 * (e.s : ℝ) ^ 2) * exp (e.s : ℝ) * exp (-(e.s : ℝ) ^ 50) * exp (2 * (e.s : ℝ) ^ 3) := by
        have : (exp (2 * (e.s : ℝ) ^ 2) + 2) * 4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) =
            (exp (2 * (e.s : ℝ) ^ 2) + 2) * (4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ)) := by ring
        rw [this]
        have hmul : (exp (2 * (e.s : ℝ) ^ 2) + 2) * (4 * ((6 * Fintype.card e.B + 4 : ℕ) : ℝ)) ≤
            exp (3 * (e.s : ℝ) ^ 2) * exp (e.s : ℝ) :=
          mul_le_mul hmd hrec (by positivity) (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)) (Real.exp_nonneg _)
      refine hprod.trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← pow_mul]
      apply Real.exp_le_exp.mpr
      have hs := e.s_ge_big
      have h36 : (e.s : ℝ) ^ 36 ≤ (e.s : ℝ) ^ 49 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h3 : (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 49 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h2 : (e.s : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 49 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h1 : (e.s : ℝ) ≤ (e.s : ℝ) ^ 49 := by simpa using pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 49 by omega)
      have h50 : (e.s : ℝ) ^ 50 = (e.s : ℝ) * (e.s : ℝ) ^ 49 := by rw [← pow_succ']
      have h36' : (e.s : ℝ) ^ (3 * 12) = (e.s : ℝ) ^ 36 := by norm_num
      rw [h36']
      nlinarith [pow_pos e.s_pos 49]
public def cap : ℝ := (e.k:ℝ)^3 * e.ℓ
lemma cap_pos : 0 < e.cap := by
  unfold cap; have := e.k_pos_real; have := e.ell_pos; positivity
lemma bits_le_quota : e.bits ≤ e.quota := by
  refine e.bit_size.trans ?_
  unfold quota
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.one_le_k (by omega)) e.ell_pos.le
lemma toll_le {a : ℝ} (h : a ≤ e.cap) :
    e.toll a 1 ≤ e.quota / 10 := by
  unfold toll
  rw [joint_card]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h le_rfl) le_rfl) (by positivity))
  unfold deg Config.D cap padding quota
  push_cast
  have hB := e.b_le_s_real
  have hs := e.s_ge_big
  have hk := e.k_ge_big
  have hl := e.ell_pos
  have hsk : (e.s : ℝ) ≤ e.k := by simpa using e.s_pow_le_k 1 (by omega)
  have hdeg : 200 * (Fintype.card e.B : ℝ) * e.k ≤ 200 * (e.k : ℝ) ^ 2 := by
    have : (Fintype.card e.B : ℝ) ≤ e.k := hB.trans hsk
    nlinarith
  have hinner : (e.k : ℝ) ^ 3 * e.ℓ + (e.ℓ + 5 * (e.s : ℝ) + 2) * 1 + 3 * (Fintype.card e.B : ℝ) * 1 ≤
      2 * (e.k : ℝ) ^ 3 * e.ℓ := by
    have h1 : 5 * (e.s : ℝ) + 2 + 3 * (Fintype.card e.B : ℝ) ≤ 10 * (e.k : ℝ) := by linarith
    have h2 : (e.ℓ + 10 * (e.k : ℝ)) ≤ (e.k : ℝ) ^ 3 * e.ℓ := by
      have hk3 : 11 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 3 := by
        have : (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 3 := pow_le_pow_right₀ e.one_le_k (by omega)
        nlinarith
      nlinarith [e.ellScale.2.2]
    linarith
  have hmul : 200 * (Fintype.card e.B : ℝ) * e.k *
      ((e.k : ℝ) ^ 3 * e.ℓ + (e.ℓ + 5 * (e.s : ℝ) + 2) * 1 + 3 * (Fintype.card e.B : ℝ) * 1) ≤
      (200 * (e.k : ℝ) ^ 2) * (2 * (e.k : ℝ) ^ 3 * e.ℓ) :=
    mul_le_mul hdeg hinner (by positivity) (by positivity)
  have h5 : (200 * (e.k : ℝ) ^ 2) * (2 * (e.k : ℝ) ^ 3 * e.ℓ) ≤ (e.k : ℝ) ^ 10 * e.ℓ / 10 := by
    have hk5 : 4000 * (e.k : ℝ) ^ 5 ≤ (e.k : ℝ) ^ 10 := by
      have : (e.k : ℝ) ^ 6 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
      have : (e.k : ℝ) ^ 6 = (e.k : ℝ) * (e.k : ℝ) ^ 5 := by ring
      nlinarith [pow_pos e.k_pos_real 5]
    have := mul_le_mul_of_nonneg_right hk5 e.ell_pos.le
    linarith
  exact hmul.trans h5
lemma dye_le {a : ℝ} (h : a ≤ e.cap) :
    e.dye a ≤ e.quota := by
  have hb : e.bits ≤ e.quota / 10 := by
    refine e.bit_size.trans ?_
    unfold quota
    have hk := e.k_ge_big
    have hk10 : 10 * (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := by
      have : (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
      nlinarith [pow_pos e.k_pos_real 2]
    have := mul_le_mul_of_nonneg_right hk10 e.ell_pos.le
    linarith
  unfold dye; linarith [e.toll_le h, e.quota_pos]
lemma shift_le : e.deg * (e.cap + 3) ≤ e.quota := by
  unfold deg Config.D cap quota
  push_cast
  have hB := e.b_le_s_real
  have hsk : (e.s : ℝ) ≤ e.k := by simpa using e.s_pow_le_k 1 (by omega)
  have hk := e.k_ge_big
  have hdeg : 200 * (Fintype.card e.B : ℝ) * e.k ≤ 200 * (e.k : ℝ) ^ 2 := by
    have : (Fintype.card e.B : ℝ) ≤ e.k := hB.trans hsk
    nlinarith
  have hcap3 : (e.k : ℝ) ^ 3 * e.ℓ + 3 ≤ 2 * (e.k : ℝ) ^ 3 * e.ℓ := by
    have : (3 : ℝ) ≤ (e.k : ℝ) ^ 3 * e.ℓ := by
      have : (3 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
        have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 3 by omega); linarith
      nlinarith [e.ellScale.2.2]
    linarith
  have hmul := mul_le_mul hdeg hcap3 (by have := e.ell_pos; positivity) (by positivity)
  have h5 : 200 * (e.k : ℝ) ^ 2 * (2 * (e.k : ℝ) ^ 3 * e.ℓ) ≤ (e.k : ℝ) ^ 10 * e.ℓ := by
    have hk5 : 400 * (e.k : ℝ) ^ 5 ≤ (e.k : ℝ) ^ 10 := by
      have : (e.k : ℝ) ^ 6 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
      have : (e.k : ℝ) ^ 6 = (e.k : ℝ) * (e.k : ℝ) ^ 5 := by ring
      nlinarith [pow_pos e.k_pos_real 5]
    have := mul_le_mul_of_nonneg_right hk5 e.ell_pos.le
    linarith
  exact hmul.trans h5
lemma gas_le {a : ℝ} (h : e.quota ≤ a) : e.gas a ≤ (e.s:ℝ)^2 * a := by
  unfold gas
  rw [recipe_length]
  have hq : 2 ≤ e.quota := by
    unfold quota
    have hk : (2 : ℝ) ≤ (e.k : ℝ) ^ 10 := by
      have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 10 by omega); linarith [e.k_ge_big]
    nlinarith [e.ellScale.2.2]
  have hB := e.b_le_s_real
  have hs := e.s_ge_big
  have ha : 0 ≤ a := by linarith
  have hinner : a + e.bits + 2 ≤ 3 * a := by linarith [e.bits_le_quota]
  have hlen : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * 3 ≤ (e.s : ℝ) ^ 2 := by
    push_cast; nlinarith
  have hmul : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * (a + e.bits + 2) ≤
      ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * (3 * a) := by gcongr
  have hmul2 : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * 3 * a ≤ (e.s : ℝ) ^ 2 * a :=
    mul_le_mul_of_nonneg_right hlen ha
  linarith
lemma toll_to_quota {a : ℝ} (h : a ≤ e.cap) : e.toll a 1 ≤ e.quota :=
  (e.toll_le h).trans (by linarith [e.quota_pos])
lemma ell_le_cap : e.ℓ ≤ e.cap := by
  unfold cap
  have : (1 : ℝ) ≤ (e.k : ℝ) ^ 3 := one_le_pow₀ e.one_le_k
  nlinarith [e.ell_pos]
lemma s_le_ell : 10*(e.s:ℝ) ≤ e.ℓ := by
  have hs : 10 * (e.s : ℝ) ≤ e.k := by
    have := e.s_pow_le_k 2 (by omega); have := e.s_ge_big; nlinarith
  have hk : (e.k : ℝ) ≤ e.ℓ := (le_self_pow₀ e.one_le_k (by norm_num : 11 ≠ 0)).trans e.k_pow_11_le_ell
  linarith
lemma quota_le_goodPrec : e.quota ≤ e.goodPrec := by
  unfold quota Config.goodPrec
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.one_le_k (by omega)) e.ell_pos.le
lemma Machine.Small.opBound {e : Layout} [Big e]
    {K : Type} [NormedField K] {m : e.Machine K} {a : ℝ}
    (h : m.Small e.cap a) (ha : e.quota ≤ a) :
    m.OpBound a :=
  h.ops fee_one e.cap_pos.le ((e.toll_to_quota le_rfl).trans ha) le_rfl
private lemma alphabet_cost :
    log ((Fintype.card (e.Tile (7*e.frameBound)) ^ e.recipe.length : ℕ) : ℝ)^4 ≤ log e.k := by
  rw [recipe_length]
  have h := e.card_tile (r := 7 * e.frameBound) (by unfold Config.frameBound; positivity)
  have hlog_tile : log (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) ≤
      ((Fintype.card e.B : ℝ) ^ 2 + Fintype.card e.B) * (7 * e.frameBound + 5) + (5 * e.s + 5) := by
    by_cases hc : (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) = 0
    · rw [hc, Real.log_zero]; unfold Config.frameBound; positivity
    · have hpos : 0 < (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) :=
        lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc)
      simpa [Real.log_exp] using Real.log_le_log hpos h
  have hpow : log ((Fintype.card (e.Tile (7 * e.frameBound)) ^ (6 * Fintype.card e.B + 4) : ℕ) : ℝ) =
      ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * log (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hpow]
  have hB := e.b_le_s_real
  have hs := e.s_ge_big
  have hnn : 0 ≤ ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * log (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hbound : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * log (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) ≤
      (e.s : ℝ) ^ 210 := by
    unfold Config.frameBound at hlog_tile
    have h1 : ((Fintype.card e.B : ℝ) ^ 2 + Fintype.card e.B) * (7 * (e.s : ℝ) ^ 200 + 5) + (5 * e.s + 5) ≤
        20 * (e.s : ℝ) ^ 202 := by
      have hb2 : (Fintype.card e.B : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 2 := by
        rw [sq, sq]; exact mul_le_mul hB hB (by positivity) e.s_pos.le
      have h200 : (e.s : ℝ) ≤ (e.s : ℝ) ^ 200 := by simpa using pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 200 by omega)
      have h202 : (e.s : ℝ) ^ 202 = (e.s : ℝ) ^ 2 * (e.s : ℝ) ^ 200 := by ring
      have h200' : (1 : ℝ) ≤ (e.s : ℝ) ^ 200 := one_le_pow₀ e.one_le_s'
      have h2' : (1 : ℝ) ≤ (e.s : ℝ) ^ 2 := one_le_pow₀ e.one_le_s'
      have hprod1 : ((Fintype.card e.B : ℝ) ^ 2 + Fintype.card e.B) * (7 * (e.s : ℝ) ^ 200 + 5) ≤
          (2 * (e.s : ℝ) ^ 2) * (8 * (e.s : ℝ) ^ 200) := by
        apply mul_le_mul
        · nlinarith
        · nlinarith
        · positivity
        · positivity
      nlinarith
    have h2 : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) ≤ 10 * e.s := by push_cast; linarith
    have h3 : ((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * log (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ) ≤
        (10 * e.s) * (20 * (e.s : ℝ) ^ 202) :=
      mul_le_mul h2 (hlog_tile.trans h1) (Real.log_natCast_nonneg _) (by positivity)
    have h4 : (10 * e.s) * (20 * (e.s : ℝ) ^ 202) = 200 * (e.s : ℝ) ^ 203 := by ring
    have h5 : 200 * (e.s : ℝ) ^ 203 ≤ (e.s : ℝ) ^ 210 := by
      have : (e.s : ℝ) ^ 204 ≤ (e.s : ℝ) ^ 210 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have : (e.s : ℝ) ^ 204 = (e.s : ℝ) * (e.s : ℝ) ^ 203 := by ring
      nlinarith [pow_pos e.s_pos 203]
    linarith
  have hpow4 : (((6 * Fintype.card e.B + 4 : ℕ) : ℝ) * log (Fintype.card (e.Tile (7 * e.frameBound)) : ℝ)) ^ 4 ≤
      ((e.s : ℝ) ^ 210) ^ 4 := pow_le_pow_left₀ hnn hbound 4
  rw [← pow_mul] at hpow4
  exact hpow4.trans ((pow_le_pow_right₀ e.one_le_s' (by omega)).trans e.s1000_le_log_k)
private lemma degree_cost :
    ((e.recipe.length * e.deg : ℕ) : ℝ) ≤ exp ((e.s:ℝ)^3) * e.k := by
  rw [recipe_length]
  unfold deg Config.D
  push_cast
  have hB := e.b_le_s_real
  have hs := e.s_ge_big
  have h1 : (6 * (Fintype.card e.B : ℝ) + 4) * (200 * (Fintype.card e.B : ℝ)) ≤ (e.s : ℝ) ^ 3 := by
    have ha1 : 6 * (Fintype.card e.B : ℝ) + 4 ≤ 10 * e.s := by linarith
    have ha2 : 200 * (Fintype.card e.B : ℝ) ≤ 200 * e.s := by linarith
    have hmul := mul_le_mul ha1 ha2 (by positivity) (by positivity)
    nlinarith [sq_nonneg (e.s : ℝ)]
  have h2 : (e.s : ℝ) ^ 3 ≤ exp ((e.s : ℝ) ^ 3) := by linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 3)]
  have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) e.k_pos_real.le
  linarith
private lemma plane_cost :
    e.planeCount * (e.k:ℝ)^(Fintype.card e.B - 1) ≤
      exp (((Fintype.card e.B : ℝ) - ((e.s:ℝ)^3)⁻¹) * log e.k) := by
  have hk : 0 < (e.k:ℝ) := e.k_pos_real
  have hk' : 0 ≤ log e.k := Real.log_natCast_nonneg _
  rw [Config.planeCount, ← Real.rpow_natCast, ← Real.rpow_add hk,
    Real.rpow_def_of_pos hk, mul_comm (log _), Nat.cast_sub e.valid.b_pos]
  gcongr
  have hs := e.s_ge_big
  have hinv : ((e.s : ℝ) ^ 3)⁻¹ ≤ (e.s : ℝ)⁻¹ :=
    inv_anti₀ e.s_pos (by simpa using pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 3 by omega))
  linarith
lemma down_terminal {e : Layout} [Big e] (G : Strategy e.setup)
    {w : e.WorldData} {f : Net w e.frameBound} {m : e.Machine ℂ}
    (hm : f.Local m)
    (l : Lifts m e.frameBound)
    {g : e.B → ℂ} (hg : g ≠ 0) {vals : Finset ℂ}
    (hv : (vals.card : ℝ) ≤ e.planeCount)
    (hc : ∀ i, g ⬝ᵥ l.point (w.P false) i ∈ vals)
    {t r} (ht : t ≤ 1) (hr : r ≤ e.setup.budget) :
    Down G t r m.full := by
  obtain ⟨_,hd,hsize,h⟩ := f.flat_expands l hm
  obtain ⟨_,h',hd',he⟩ := expands_rectified h hd
  refine Down.unwear (g := f.flat false) (g' := f.flat false) ?_
  exact G.terminal_of_expands h' e.format_sector (e.format_Y e.edge_le_deg)
    (e.format_Y le_rfl) hd' e.degree_cost
    (by rw [he,hsize]; exact e.alphabet_cost)
    (Compiler.Samples.covered_of_hyperplanes g hg vals hv (fun s => hc s.1.tag))
    (Nat.sub_le ..) e.plane_cost ht hr
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Steps ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith
variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]
public def LostAll (G : Strategy e.setup) (w : e.WorldData) (z : e.SampleData) (t r : ℝ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (σ : qbar →+* K) u y ctl, Down G t r (load w z σ u y ctl).full
public def LocalStep (G : Strategy e.setup) (w : e.WorldData) (z : e.SampleData)
    (t r : ℝ) (σ : qbar →+* K) : Prop :=
  ∀ {u y}, UnitBound u → UnitBound y →
    (∀ i, VecSmall (e.k * e.ℓ) (z.atPlace σ y i)) →
    ∀ ctl, Trail G t r (4*e.dust) (e.stepPrec w.H / 2) (load w z σ u y ctl)
variable [Big e]
lemma one_le_quota (e : Layout) [Big e] : 1 ≤ e.quota := by
  unfold quota; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ e.one_le_k) e.ellScale.2.2
lemma charge_floor (hw : w.Valid) : e.quota ≤ w.H := e.quota_le_goodPrec.trans hw.H_ge
lemma precision_room (hw : w.Valid) : 100 * e.quota ≤ e.stepPrec w.H := by
  unfold Config.stepPrec
  have h1 : (100 : ℝ) ≤ exp ((e.s : ℝ) ^ 10) := by
    have hs := e.s_ge_big
    have h10 : (100 : ℝ) ≤ (e.s : ℝ) ^ 10 := by
      have := pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 10 by omega); linarith
    linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 10)]
  exact mul_le_mul h1 (charge_floor hw) e.quota_pos.le (Real.exp_nonneg _)
lemma prec_nonneg (hw : w.Valid) : 0 ≤ e.stepPrec w.H := by
  linarith [precision_room hw, e.quota_pos]
lemma bridge_step (hw : w.Valid)
    {σ : qbar →+* K} (h : Bridge w w' z z' σ) (hl : LostAll G w' z' t r) :
    LocalStep G w z t r σ := by
  intro u y hu hy hb ctl
  obtain ⟨τ,D,g,⟨hD,ho,p,hh,hm⟩,hlabel,hs⟩ := h
  obtain ⟨u',hm⟩ := hm _ hu
  obtain ⟨y',hs⟩ := hs _ hy
  let n := (load w z σ u y ctl).cross w' p D g
  have hnb (i) : VecSmall e.cap (n.η i) := ((hb i).gsmul (hD false)).mono
    (by
    unfold cap
    have hb1 : log (Fintype.card e.B : ℝ) ≤ e.s := (log_le_self_of_pos (by exact_mod_cast e.valid.b_pos)).trans e.b_le_s_real
    have h1 : e.k * e.ℓ + e.ℓ + log (Fintype.card e.B : ℝ) ≤ 3 * (e.k : ℝ) * e.ℓ := by
      have h1a : (e.ℓ : ℝ) ≤ e.k * e.ℓ := by nlinarith [e.one_le_k, e.ell_pos]
      have h2a : (e.s : ℝ) ≤ e.k * e.ℓ := by linarith [e.s_le_ell, e.ell_pos]
      linarith
    have hk3 : 3 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have := pow_le_pow_right₀ e.one_le_k (show 2 ≤ 3 by omega); have := e.k_ge_big; nlinarith
    nlinarith [e.ell_pos])
  have happrox : Machine.Approx e.dust (e.stepPrec w.H - 2*e.quota) n
      (load w' z' τ u' y' n.ctl) := by
    refine Machine.approx (funext hlabel).symm rfl rfl rfl ?_ hnb hs e.cap_pos.le
      (prec_nonneg hw) (by linarith only [e.shift_le, e.quota_pos])
    intro v i
    exact near_pushMove (hm v i) (hD v) e.ell_pos.le (by
      linarith only [e.toll_to_quota e.ell_le_cap, e.move_bits.trans e.bits_le_quota])
  obtain ⟨_,ha,he⟩ := cross_op hh ho z σ u y ctl
  have ht := (hl τ u' y' n.ctl).trail_after happrox
  refine (ht.align he ?_ e.ell_pos.le ?_).mono (by linarith only [e.dust_nonneg]) le_rfl
  · exact fun v => Gauge.Tame.of_linear (fun _ => D v) (fun _ => hD v) (ha v)
  · linarith only [e.dye_le e.ell_le_cap, precision_room hw, e.quota_pos]
variable {σ : GQ} {g : GL e.B e.Z}
public def marked (z : e.SampleData) (σ : GQ) (g : GL e.B e.Z) (y : z.Param → ℂ) : e.Tray :=
  ⟨fun i => g.val *ᵥ z.label i, z.atPlace (conjHom σ) y⟩
lemma via_local (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (cont : ∀ y, UnitBound y →
      let v := marked z σ g y
      (∀ i, VecSmall (e.k * e.ℓ) (v.η i)) →
      ∀ ctl u (f : Net w e.frameBound),
      (∀ v' : e.Tray, Machine.Approx e.dust (e.stepPrec w.H) (v'.actual w ctl u) (v'.localized f ctl)) →
      Trail G t r (3*e.dust) (e.stepPrec w.H - 5*e.quota) (v.localized f ctl)) :
    LocalStep G w z t r (conjHom σ) := by
  intro u y hu hy hb ctl
  obtain ⟨u',_,hu',ha,he⟩ := remark_op hr z hu y ctl
  have hloc : w.LocalAt u' e.frameBound (e.stepPrec w.H) := hl _ hu'
  obtain ⟨f,hf⟩ := Tray.find_net hw (by
    unfold Config.frameBound
    simpa using pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 200 by omega)) hloc
  have ht := cont y hy hb ctl u' f (fun v => hf v ctl)
  have ht' : Trail G t r (4*e.dust) (e.stepPrec w.H - 6*e.quota)
      (remarked w z σ g u' y ctl) := by
    refine ht.approx (hf (marked z σ g y) ctl) ?_ ?_ ?_ <;> linarith only [e.one_le_quota]
  refine ht'.align he (a := 0) ?_ le_rfl ?_
  · intro b
    exact Gauge.Tame.of_linear (fun _ => 1) (fun _ => GLBound.one) (fun s => by simp [ha])
  · linarith only [e.dye_le e.cap_pos.le, precision_room hw, e.quota_pos]
lemma terminal_step (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (h : Terminal z (w.P false) σ g) (ht : t ≤ 1) (hbudget : r ≤ e.setup.budget) :
    LocalStep G w z t r (conjHom σ) := by
  apply via_local hw hl hr
  intro y hy v _ ctl _ f _
  obtain ⟨x,_,_,hx,hb,hg,hv,hc⟩ := h y hy
  have hd := down_terminal G (v.localized_local f ctl) ⟨x,hx,hb⟩ hg hv hc ht hbudget
  exact hd.trail_after (fun _ => (Near.refl _ _).mono (by linarith only [e.dust_nonneg]) le_rfl)
private lemma nudge_bound (hw : w.Valid) {v : e.Tray} (hv : ∀ i, VecSmall (e.k * e.ℓ) (v.η i))
    {d} (hd : ∀ i, VecSmall (-100 * e.frameBound) (frac e.n (d i))) (i) :
    VecSmall e.cap ((v.nudge (w.P false) d).η i) := by
  refine ((hv i).sub ((hd i).gsmul (hw.P_bound false))).mono ?_
  unfold cap Config.frameBound
  have hlog : log (Fintype.card e.B : ℝ) ≤ e.s :=
    (log_le_self_of_pos (by exact_mod_cast e.valid.b_pos)).trans e.b_le_s_real
  have h1 : e.k * e.ℓ ≤ (e.k : ℝ) ^ 3 * e.ℓ / 2 := by
    have hk := e.k_ge_big
    have : 2 * (e.k : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have := pow_le_pow_right₀ e.one_le_k (show 2 ≤ 3 by omega); nlinarith
    nlinarith [e.ell_pos]
  have h2 : ((e.s : ℝ) + -100 * (e.s : ℝ) ^ 200 + log (Fintype.card e.B : ℝ)) ≤ (e.k : ℝ) ^ 3 * e.ℓ / 2 := by
    have hfb : (0 : ℝ) ≤ (e.s : ℝ) ^ 200 := by positivity
    have hl : e.ℓ ≤ (e.k : ℝ) ^ 3 * e.ℓ / 4 := by
      have hk := e.k_ge_big
      have : (4 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
        have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 3 by omega); linarith
      nlinarith [e.ell_pos]
    linarith [e.s_le_ell]
  have hmax : max (e.k * e.ℓ) ((e.s : ℝ) + -100 * (e.s : ℝ) ^ 200 + log (Fintype.card e.B : ℝ)) ≤ (e.k : ℝ) ^ 3 * e.ℓ / 2 :=
    max_le h1 h2
  have h1le : (1 : ℝ) ≤ (e.k : ℝ) ^ 3 * e.ℓ / 2 := by
    have hk := e.k_ge_big
    have : (2 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 3 by omega); linarith
    nlinarith [e.ellScale.2.2]
  linarith [e.s_le_ell]
lemma arch_step (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (h : Tiny z z' (w.P false) w.H σ g) (hlost : LostAll G w z' t r) :
    LocalStep G w z t r (conjHom σ) := by
  apply via_local hw hl hr
  intro y hy v hv ctl u f hf
  obtain ⟨y',d,hlabel,hd,heta⟩ := h y hy
  have hb (i) : VecSmall (-100 * e.frameBound) (frac e.n (d i)) :=
    fun j => (hd i j).trans (by
      unfold Config.tiny Config.frameBound
      apply Real.exp_le_exp.mpr
      have hs := e.s_ge_big
      have h200 : (e.s : ℝ) ^ 200 ≤ (e.s : ℝ) ^ 249 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h250 : (e.s : ℝ) ^ 250 = (e.s : ℝ) * (e.s : ℝ) ^ 249 := by rw [← pow_succ']
      nlinarith [pow_pos e.s_pos 249])
  let v' := v.nudge (w.P false) d
  have ht1 : Trail G t r e.dust (e.stepPrec w.H - e.quota) (v'.actual w ctl u) := by
    apply (hlost refHom u y' ctl).trail_after
    refine Machine.approx (funext hlabel) rfl rfl rfl ?_ (nudge_bound hw hv hb) heta
      e.cap_pos.le (prec_nonneg hw) (by linarith only [e.shift_le])
    exact fun _ _ => (Near.refl _ _).mono
      (by unfold Config.moveRank Config.rankRatio; positivity) le_rfl
  have ht2 : Trail G t r (2*e.dust) (e.stepPrec w.H - 2*e.quota) (v'.localized f ctl) := by
    refine ht1.approx (hf v').symm ?_ ?_ ?_ <;> linarith only [e.one_le_quota]
  obtain ⟨_,hg,he⟩ := v.localized_nudge f ctl hb (by
      unfold Config.frameBound
      exact pow_le_pow_right₀ e.one_le_s' (by omega))
  refine ht2.wear hg le_rfl he ?_ ?_
  · exact le_of_eq (by ring)
  · linarith only [e.dye_le e.cap_pos.le, e.one_le_quota]
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Good ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
variable {e : Layout} [Big e] {w : e.WorldData} {G : Strategy e.setup}
section Demo
lemma demo_obstruction {A : e.FullMat ℂ}
    {X : e.Points} (hx : Lattice e.ℓ X) {pick : e.Idle × e.SubSamples ↪ e.Sector}
    (ha : ∀ i j, Reads (rectified A)ᵀ Mon.val Mon.val Mon.val Mon.val
      (pick (i,j)) (X (e.front j)))
    (hd : CloseDown G 0 0 (e.setup.threshold e.quota) A) : False := by
  have small : e.ℓ ≤ e.quota / e.k := by
    unfold quota
    rw [le_div_iff₀ e.k_pos_real]
    have : (e.k : ℝ) ≤ (e.k : ℝ) ^ 10 := by simpa using pow_le_pow_right₀ e.one_le_k (show 1 ≤ 10 by omega)
    nlinarith [e.ell_pos]
  have width : (e.k:ℝ) * e.deg ≤ e.quota := by
    unfold deg Config.D quota
    push_cast
    have hB := e.b_le_s_real
    have hsk : (e.s : ℝ) ≤ e.k := by simpa using e.s_pow_le_k 1 (by omega)
    have hk := e.k_ge_big
    have h1 : 200 * (Fintype.card e.B : ℝ) * (e.k : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 10 := by
      have h3 : (e.k : ℝ) ^ 4 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
      have hB' : (Fintype.card e.B : ℝ) ≤ e.k := hB.trans hsk
      have hmul : 200 * (Fintype.card e.B : ℝ) ≤ (e.k : ℝ) ^ 2 := by nlinarith
      have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg e.k_pos_real.le 2)
      have heq : (e.k : ℝ) ^ 2 * (e.k : ℝ) ^ 2 = (e.k : ℝ) ^ 4 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left e.ellScale.2.2 (pow_nonneg e.k_pos_real.le 10)
    linarith
  exact hd.obstruction {
    y' := Mon.val
    y := Mon.val
    m' := Mon.val
    m := Mon.val
    states m hm := ⟨⟨m,hm.trans e.degree_lt_edge.le⟩,rfl⟩
    memory m hm := ⟨⟨m,hm.trans e.degree_lt_edge.le⟩,rfl⟩
    J := e.SubSamples
    pick := pick
    inj := pick.injective
    sample _ := X ∘ e.front
    action := ha
    solves _ := (hx.solves e.degree_lt_edge).mono (by
      unfold quota
      have hd : (e.setup.degree : ℝ) + 1 ≤ (e.edge : ℝ) := by exact_mod_cast e.degree_lt_edge
      have hB := e.b_le_s_real
      have hsk : (e.s : ℝ) ≤ e.k := by simpa using e.s_pow_le_k 1 (by omega)
      have hk := e.k_ge_big
      have hB' : (Fintype.card e.B : ℝ) ≤ e.k := hB.trans hsk
      have hedge : (e.edge : ℝ) ≤ 20 * (e.k : ℝ) ^ 2 := by
        unfold edge; push_cast; nlinarith
      have h1 : ((e.setup.degree : ℝ) + 1) * (2 * e.ℓ + 3) ≤ 20 * (e.k : ℝ) ^ 2 * (5 * e.ℓ) := by
        have h2l : 2 * e.ℓ + 3 ≤ 5 * e.ℓ := by linarith [e.ellScale.2.2]
        exact mul_le_mul (hd.trans hedge) h2l (by linarith [e.ell_pos]) (by positivity)
      have h2 : (Fintype.card e.B : ℝ) * (((e.setup.degree : ℝ) + 1) * (2 * e.ℓ + 3)) ≤
          e.k * (20 * (e.k : ℝ) ^ 2 * (5 * e.ℓ)) :=
        mul_le_mul hB' h1 (by have := e.ell_pos; positivity) e.k_pos_real.le
      have h3 : 100 * (e.k : ℝ) ^ 3 ≤ (e.k : ℝ) ^ 10 := by
        have h4 : (e.k : ℝ) ^ 4 ≤ (e.k : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_k (by omega)
        have h4' : (e.k : ℝ) ^ 4 = (e.k : ℝ) * (e.k : ℝ) ^ 3 := by ring
        nlinarith [pow_pos e.k_pos_real 3]
      have h4 := mul_le_mul_of_nonneg_right h3 e.ell_pos.le
      linarith)
    size _ j l := ((hx.bound (e.front j)).mono small) l
    sufficient := e.quota_pos.le
    widths := ⟨e.deg,width,Mon.le,Mon.le⟩
    sectors := e.sectors_quota
    stateIn := e.Y_quota e.edge_le_deg
    stateOut := e.Y_quota le_rfl
    memIn := e.M_quota e.edge_le_deg
    memOut := e.M_quota le_rfl
  }
variable {f : Paths w} {M : Matrix e.B e.B ℂ} {v : e.Tray} {T : Finset e.SampleIdx}
  {X : e.Points}
lemma ideal_obstruction
    (hx : Lattice e.ℓ X) (hr : v.Realizes (w.P false) M X e.s)
    (ht : e.keep ⊆ T)
    (hd : CloseDown G 0 0 (e.goodPrec/4) ((v.ideal f M).full * mask T)) : False := by
  obtain ⟨pick,hp⟩ := hr.sends (f := f) ht
  refine demo_obstruction hx hp (hd.wear (Paths.output_tame f.valid)
    (Paths.encoder_tame f.valid).inv (by positivity) ?_)
  have hc : 5 * (e.s:ℝ) ≤ e.cap := by linarith [e.ell_le_cap, e.s_le_ell]
  have ht := e.threshold_le
  have hdye := e.dye_le hc
  unfold Config.goodPrec quota at *
  have hk := e.k_ge_big
  have h1 : (e.k : ℝ) ^ 20 + (e.k : ℝ) ^ 10 ≤ (e.k : ℝ) ^ 1000 / 4 := by
    have h20 : (e.k : ℝ) ^ 20 ≤ (e.k : ℝ) ^ 999 := pow_le_pow_right₀ e.one_le_k (by omega)
    have h10 : (e.k : ℝ) ^ 10 ≤ (e.k : ℝ) ^ 999 := pow_le_pow_right₀ e.one_le_k (by omega)
    have h1000 : (e.k : ℝ) ^ 1000 = (e.k : ℝ) * (e.k : ℝ) ^ 999 := by rw [← pow_succ']
    nlinarith [pow_pos e.k_pos_real 999]
  have := mul_le_mul_of_nonneg_right h1 e.ell_pos.le
  linarith
lemma Paths.dial_cap (f : Paths w) (hm : MatSmall e.ℓ M) : (f.dial M).Small e.cap :=
  (f.dial_small hm e.ell_pos.le).mono (by
    unfold cap
    have hk := e.k_ge_big
    have hk3 : (100 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 3 by omega); linarith
    have hs := e.s_le_ell
    nlinarith [e.ell_pos])
lemma ideal_bound (f : Paths w) (hm : MatSmall e.ℓ M)
    (hv : ∀ i, VecSmall e.cap (v.η i)) : (v.ideal f M).OpBound e.quota :=
  have hc : 5 * (e.s:ℝ) ≤ e.cap := by linarith [e.ell_le_cap, e.s_le_ell]
  Machine.Small.opBound ⟨hv, f.dial_cap hm,
    fun i a => (f.move_small i a).mono (e.toll_to_quota hc)⟩ le_rfl
lemma executed_obstruction {u} (hf : f.Simulated u)
    (hx : Lattice e.ℓ X) (hr : v.Realizes (w.P false) M X e.s)
    (ht : e.keep ⊆ T)
    (hm : MatSmall e.ℓ M) (hv : ∀ i, VecSmall e.cap (v.η i))
    {m : e.Machine ℂ}
    (hn : Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) m)
    (hd : CloseDown G 0 (2*e.chip) e.goodPrec (m.full * mask T)) : False := by
  have hp : 100 ≤ e.goodPrec := by
    unfold Config.goodPrec
    have : (100 : ℝ) ≤ (e.k : ℝ) ^ 1000 := by
      have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 1000 by omega); linarith [e.k_ge_big]
    nlinarith [e.ellScale.2.2]
  have hc : e.gas e.quota ≤ e.goodPrec/4 := (e.gas_le le_rfl).trans (by
    unfold Config.goodPrec quota
    have hs : (e.s : ℝ) ^ 2 ≤ e.k := e.s_pow_le_k 2 (by omega)
    have hk := e.k_ge_big
    have h1 : 4 * (e.s : ℝ) ^ 2 * (e.k : ℝ) ^ 10 ≤ (e.k : ℝ) ^ 1000 := by
      have h12 : (e.k : ℝ) ^ 12 ≤ (e.k : ℝ) ^ 1000 := pow_le_pow_right₀ e.one_le_k (by omega)
      have h11 : 4 * (e.k : ℝ) ^ 11 ≤ (e.k : ℝ) ^ 12 := by
        have : (e.k : ℝ) ^ 12 = (e.k : ℝ) * (e.k : ℝ) ^ 11 := by ring
        nlinarith [pow_pos e.k_pos_real 11]
      have : 4 * (e.s : ℝ) ^ 2 * (e.k : ℝ) ^ 10 ≤ 4 * (e.k : ℝ) * (e.k : ℝ) ^ 10 := by
        have := mul_le_mul_of_nonneg_right hs (pow_nonneg e.k_pos_real.le 10); linarith
      have : 4 * (e.k : ℝ) * (e.k : ℝ) ^ 10 = 4 * (e.k : ℝ) ^ 11 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right h1 e.ell_pos.le
    linarith)
  have ap : Machine.Approx (2*e.dust) (e.goodPrec-1) (v.ideal f M) m :=
    (v.approx_ideal hf M).symm.trans hn (two_mul _).ge (by linarith) (by linarith)
  have h : Near (2*e.chip) (-(e.goodPrec/2)) (v.ideal f M).full m.full :=
    ap.full (ideal_bound f hm hv) e.quota_pos.le
      (by rw [chip, mul_left_comm]) (by linarith) (by linarith)
  exact ideal_obstruction hx hr ht
    (hd.near (near_mask h.symm T) (zero_add _).le (by linarith) (by linarith))
end Demo
variable {z : e.SampleData}
public def Victory (G : Strategy e.setup) (w : e.WorldData) (z : e.SampleData) : Prop :=
  ∃ u y ctl, ¬ Down G 0 (4*e.chip) (load w z refHom u y ctl).full
lemma victory (G : Strategy e.setup) (hw : w.Valid) (h : w.Good) (hz : z.Good (w.P false)) :
    Victory G w z := by
  obtain ⟨T,p,u,h⟩ := h
  obtain ⟨f,hf⟩ := Paths.exists_simulated hw (show w.GoodAt u from ⟨T,p,h⟩)
  obtain ⟨y,x,M,grid,hy,hx,hb,hm,he,hg,hsep⟩ := hz
  refine ⟨u,y,f.dial M, fun hd => ?_⟩
  let v : e.Tray := ⟨z.label,z.atPlace refHom y⟩
  let X : e.Points := fun i b => grid b (i b)
  have hl : Lattice e.ℓ X :=
    ⟨grid, fun b => ⟨e.ell_pos.le, hg b, hsep b⟩, rfl⟩
  have hr : v.Realizes (w.P false) M X e.s :=
    ⟨x,hx,hb, fun i => funext (he i)⟩
  have hv (i) : VecSmall e.cap (v.η i) := VecSmall.mono (hy i) e.ell_le_cap
  refine executed_obstruction hf hl hr (Finset.subset_univ _) hm hv
    (fun _ => (Near.refl _ _).mono e.dust_nonneg le_rfl) (G := G) ?_
  rw [mask_univ, Matrix.mul_one]
  exact (hd.mono le_rfl (by linarith [e.chip_nonneg])).close _
variable {F U : ℝ}
lemma Tray.clean_bound {M} (hw : w.Valid) (hm : GLBound (B := e.B) (K := ℂ) e.ℓ M)
    {Y} (hy : Lattice e.ℓ Y) (i) :
    VecSmall e.cap ((Tray.clean (w.P false) M Y).η i) :=
  ((hy.bound i).gsmul ((hw.P_bound false).mul hm.inv)).mono
    (by
    unfold cap
    have hlog : log (Fintype.card e.B : ℝ) ≤ e.s :=
      (log_le_self_of_pos (by exact_mod_cast e.valid.b_pos)).trans e.b_le_s_real
    have hs := e.s_le_ell
    have hk := e.k_ge_big
    have hk3 : (100 : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      have := pow_le_pow_right₀ e.one_le_k (show 1 ≤ 3 by omega); linarith
    nlinarith [e.ell_pos])
lemma amplify_obstruction (h : e.ValidAmp F U)
    {v : e.Tray} {u} {f : Paths w} (hf : f.Simulated u)
    (hloc : w.LocalAt u F ((e.k:ℝ)^100*U))
    {M : GL e.B ℂ} (hm : GLBound e.ℓ M)
    {X} (hx : Lattice U X)
    (hr : v.Realizes (w.P false) M.val X (-100 * F))
    (hb : (v.actual w (f.dial M.val) u).OpBound U)
    (hd : Down G 0 (4*e.chip) (v.actual w (f.dial M.val) u).full) : False := by
  have hq : e.quota ≤ U := e.quota_le_goodPrec.trans h.ample
  have hell : e.ℓ ≤ U := (show e.ℓ ≤ e.quota by
    unfold quota; exact le_mul_of_one_le_left e.ell_pos.le (one_le_pow₀ e.one_le_k)).trans hq
  have hU : 1 ≤ U := e.ellScale.2.2.trans hell
  let ctl := f.dial M.val
  obtain ⟨g,hg⟩ := Tray.find_net f.valid (by
    have h1 : (e.s : ℝ) ≤ (e.s : ℝ) ^ 250 := by simpa using pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 250 by omega)
    exact h1.trans h.frame) hloc
  have h1 : CloseDown G 0 (3*e.chip) ((e.k:ℝ)^80*U) (v.localized g ctl).full := by
    refine hd.near ((hg v ctl).full hb (by linarith only [hU]) le_rfl ?_ ?_) ?_
    · have := e.k_pos_real; positivity
    · have hgas := e.gas_le hq
      have hs : (e.s : ℝ) ^ 2 ≤ e.k := e.s_pow_le_k 2 (by omega)
      have hk := e.k_ge_big
      have h1 : (e.k : ℝ) ^ 80 + (e.s : ℝ) ^ 2 ≤ (e.k : ℝ) ^ 100 := by
        have h80 : (e.k : ℝ) ^ 80 ≤ (e.k : ℝ) ^ 99 := pow_le_pow_right₀ e.one_le_k (by omega)
        have h1' : (e.k : ℝ) ≤ (e.k : ℝ) ^ 99 := by simpa using pow_le_pow_right₀ e.one_le_k (show 1 ≤ 99 by omega)
        have h100 : (e.k : ℝ) ^ 100 = (e.k : ℝ) * (e.k : ℝ) ^ 99 := by rw [← pow_succ']
        nlinarith [pow_pos e.k_pos_real 99]
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ U by linarith)
      linarith
    · unfold chip; exact le_of_eq (by ring)
  let v' := Tray.clean (w.P false) M
  have h2 : CloseDown G 0 (2*e.chip) ((e.k:ℝ)^60*U) ((v' X).localized g ctl).full := by
    obtain ⟨d,hd',he⟩ := hr.clean
    obtain ⟨_,ht,hchange⟩ := v.localized_nudge g ctl hd' (by
      exact (pow_le_pow_right₀ e.one_le_s' (by omega)).trans h.frame)
    rw [he] at hchange
    refine h1.push ht le_rfl hchange ?_ ?_
    · unfold chip; exact le_of_eq (by ring)
    · have hdye : e.dye 0 ≤ U := (e.dye_le e.cap_pos.le).trans hq
      have hk := e.k_ge_big
      have h1 : (e.k : ℝ) ^ 60 + 1 ≤ (e.k : ℝ) ^ 80 := by
        have h60 : (e.k : ℝ) ^ 60 ≤ (e.k : ℝ) ^ 79 := pow_le_pow_right₀ e.one_le_k (by omega)
        have h1' : (1 : ℝ) ≤ (e.k : ℝ) ^ 79 := one_le_pow₀ e.one_le_k
        have h80 : (e.k : ℝ) ^ 80 = (e.k : ℝ) * (e.k : ℝ) ^ 79 := by rw [← pow_succ']
        nlinarith
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ U by linarith)
      linarith
  obtain ⟨Y,hy⟩ : ∃ Y : e.Points, Lattice e.ℓ Y := by
    obtain ⟨Y,hy⟩ := Lattice.exists_standard e
    exact ⟨Y,hy.mono (by
      unfold deg Config.D
      have hB := e.b_le_s_real
      have hsk : (e.s : ℝ) ≤ e.k := by simpa using e.s_pow_le_k 1 (by omega)
      have hk := e.k_ge_big
      have h1 : ((200 * Fintype.card e.B * e.k : ℕ) : ℝ) ≤ (e.k : ℝ) ^ 3 := by
        push_cast; have hB' : (Fintype.card e.B : ℝ) ≤ e.k := hB.trans hsk
        have : 200 * (Fintype.card e.B : ℝ) * e.k ≤ 200 * (e.k : ℝ) ^ 2 := by nlinarith
        nlinarith [pow_pos e.k_pos_real 2]
      have h2 : (e.k : ℝ) ^ 3 ≤ e.ℓ :=
        (pow_le_pow_right₀ e.one_le_k (by omega)).trans e.k_pow_11_le_ell
      exact h1.trans h2)⟩
  have h3 : CloseDown G 0 (2*e.chip) e.goodPrec (((v' Y).localized g ctl).full * mask e.keep) := by
    obtain ⟨_,_,hl,hr,hrows⟩ := (Tray.clean_slices (w.P false) M g ctl).mix hU hx (hy.mono hell)
    refine h2.mix hl hr hrows ?_
    have hbits : e.bits ≤ U := e.bits_le_quota.trans hq
    have hamp := h.ample
    unfold deg Config.D
    have hB := e.b_le_s_real
    have hsk : (e.s : ℝ) ≤ e.k := by simpa using e.s_pow_le_k 1 (by omega)
    have hk := e.k_ge_big
    have hdeg3 : ((200 * Fintype.card e.B * e.k : ℕ) : ℝ) ≤ (e.k : ℝ) ^ 3 := by
      push_cast; have hB' : (Fintype.card e.B : ℝ) ≤ e.k := hB.trans hsk
      have : 200 * (Fintype.card e.B : ℝ) * e.k ≤ 200 * (e.k : ℝ) ^ 2 := by nlinarith
      nlinarith [pow_pos e.k_pos_real 2]
    have hdeg6 : ((200 * Fintype.card e.B * e.k : ℕ) : ℝ) ^ 6 ≤ (e.k : ℝ) ^ 18 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hdeg3 6
      rwa [← pow_mul] at h
    have hU0 : 0 ≤ U := by linarith
    have h60 : 1 + 2 * (e.k : ℝ) ^ 18 + 2 ≤ (e.k : ℝ) ^ 60 := by
      have h18 : (e.k : ℝ) ^ 18 ≤ (e.k : ℝ) ^ 59 := pow_le_pow_right₀ e.one_le_k (by omega)
      have h1' : (1 : ℝ) ≤ (e.k : ℝ) ^ 59 := one_le_pow₀ e.one_le_k
      have h60' : (e.k : ℝ) ^ 60 = (e.k : ℝ) * (e.k : ℝ) ^ 59 := by rw [← pow_succ']
      nlinarith
    have hmul1 : ((200 * Fintype.card e.B * e.k : ℕ) : ℝ) ^ 6 * U ≤ (e.k : ℝ) ^ 18 * U :=
      mul_le_mul_of_nonneg_right hdeg6 hU0
    have hmul2 := mul_le_mul_of_nonneg_right h60 hU0
    linarith
  have hback := (hg (v' Y) ctl).mono le_rfl
    (show e.goodPrec ≤ _ by
      have hk := e.one_le_k
      have h1 : (1 : ℝ) ≤ (e.k : ℝ) ^ 100 := one_le_pow₀ hk
      exact h.ample.trans (le_mul_of_one_le_left (by linarith) h1))
  exact executed_obstruction hf hy (Tray.clean_realizes ..) (Finset.Subset.refl _) hm.mat
    (Tray.clean_bound f.valid hm hy) hback h3
lemma victory_amp (G : Strategy e.setup) (ha : e.ValidAmp F U) (hw : w.Valid)
    (h : w.GoodAmp F U) (hz : z.GoodAmp (w.P false) F U) : Victory G w z := by
  obtain ⟨u,h,hu,hloc⟩ := h
  obtain ⟨f,hf⟩ := Paths.exists_simulated hw h
  obtain ⟨y,x,M,grid,hy,hx,hb,hm,he,hg,hsep⟩ := hz
  refine ⟨u,y,f.dial M.val, fun hd => ?_⟩
  let v : e.Tray := ⟨z.label,z.atPlace refHom y⟩
  let X : e.Points := fun i b => grid b (i b)
  have hq : e.quota ≤ U := e.quota_le_goodPrec.trans ha.ample
  have hell : e.ℓ ≤ U := (show e.ℓ ≤ e.quota by
    unfold quota; exact le_mul_of_one_le_left e.ell_pos.le (one_le_pow₀ e.one_le_k)).trans hq
  have hl : Lattice U X :=
    ⟨grid, fun b => ⟨e.ell_pos.le.trans hell,
      fun j => (hg b j).trans (Real.exp_le_exp.mpr hell), hsep b⟩, rfl⟩
  have hr : v.Realizes (w.P false) M.val X (-100 * F) :=
    ⟨x,hx,hb, fun i => funext (he i)⟩
  have hv (i) : VecSmall e.cap (v.η i) := VecSmall.mono (hy i) e.ell_le_cap
  exact amplify_obstruction ha hf hloc hm hl hr
    (Machine.Small.opBound ⟨hv,f.dial_cap hm.mat,hu⟩ hq) hd
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Often ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory
open scoped Often
namespace Emb
lemma exists_comp_galois {L : Type*} [Field L] [CharZero L] (κ σ : qbar →+* L) :
    ∃ g : GQ, κ.comp (g : qbar →+* qbar) = σ := by
  let := κ.toAlgebra
  let f : qbar →ₐ[ℚ] L := { σ with commutes' := by simp }
  exact ⟨f.restrictNormal' qbar,
    RingHom.ext (f.restrictNormal_commutes qbar)⟩
lemma _root_.OAI.NumberTheory.Transcendence.exists_galois_stabilizer {s : Set GQ} (hs : IsClopen s) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ IsGalois ℚ K ∧
      ∀ x ∈ s, ∀ y, x⁻¹ * y ∈ GK K → y ∈ s := by
  obtain ⟨V, hV, hmul⟩ := compact_open_separated_mul_right hs.isClosed.isCompact hs.isOpen
    (Set.Subset.refl s)
  obtain ⟨K, hn, hg, -, hK⟩ := exists_galois_GK_subset ⊥ hV
  refine ⟨K, hn, hg, fun x hx y hy => ?_⟩
  simpa only [mul_inv_cancel_left] using hmul (Set.mul_mem_mul hx (hK hy))
lemma mass_finite_preimage {I : Type} [Fintype I] (f : GQ → I)
    (hf : Function.Surjective f) (H : Subgroup GQ) (hH : IsOpen (H : Set GQ))
    (fib : ∀ g g', g⁻¹ * g' ∈ H ↔ f g' = f g) (s : Set I) :
    haarGQ.real (f ⁻¹' s) = ∑ i, s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
  let F (i : I) := {g | f g = i ∧ i ∈ s}
  have union : f ⁻¹' s = ⋃ i, F i := by ext; simp [F]
  have eq (i : I) : MeasurableSet (F i) ∧
      haarGQ.real (F i) = s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
    by_cases hi : i ∈ s
    · obtain ⟨g, rfl⟩ := hf i
      have ei : F (f g) = (g⁻¹ * ·) ⁻¹' H := by
        ext g'
        exact (and_iff_left hi).trans (fib g g').symm
      rw [ei, Set.indicator_of_mem hi, Measure.real_def, measure_preimage_mul]
      exact ⟨(hH.preimage (by fun_prop)).measurableSet, Often.mass_subgroup _ hH⟩
    · simp [F, hi]
  rw [union, measureReal_iUnion_fintype _ (fun i => (eq i).1)]
  · exact Finset.sum_congr rfl fun i _ => (eq i).2
  · exact fun i j hij => Set.disjoint_left.mpr
      fun _ h h' => hij (h.1.symm.trans h'.1)
variable (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
private theorem exists_desc :
    ∃ σ : qbar →+* closureAt p, (algebraMap _ _).comp σ = κ := by
  let σ : qbar →ₐ[ℚ] closureAt p := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_comp_galois ((algebraMap _ _).comp σ.toRingHom) κ
  exact ⟨σ.toRingHom.comp (g : qbar →+* qbar), hg⟩
public def descend : qbar →+* closureAt p := (exists_desc p κ).choose
public def galois (g : GQ) : Emb qbar :=
  ⟨p, (descend p κ).comp (g : qbar →+* qbar)⟩
@[simp] public lemma base_galois (g : GQ) : (galois p κ g).base = p := rfl
lemma cHom_galois (g : GQ) : (galois p κ g).cHom = κ.comp (g : qbar →+* qbar) :=
  congrArg (fun f : qbar →+* completedAt p => f.comp (g : qbar →+* qbar)) (exists_desc p κ).choose_spec
lemma galois_injective : Function.Injective (galois p κ) := by
  intro g g' e
  have eq : (descend p κ).comp (g : qbar →+* qbar) = (descend p κ).comp (g' : qbar →+* qbar) :=
    eq_of_heq (mk.inj e).2
  exact AlgEquiv.ext fun x => (descend p κ).injective (RingHom.congr_fun eq x)
lemma galois_onto (σ : qbar →+* closureAt p) :
    ∃ g, galois p κ g = ⟨p, σ⟩ := by
  obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
  exact ⟨g, rfl⟩
lemma contribution_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    contribution p ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  obtain ⟨K, hn, -, hK⟩ := exists_galois_stabilizer hs
  let i := (inclQbar K).toRingHom
  let f (g : GQ) : K →+* closureAt p := (galois p κ g).hom.comp i
  have sur : Function.Surjective f := by
    intro τ
    obtain ⟨σ, rfl⟩ := exists_comp_eq i τ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    exact ⟨g, rfl⟩
  have fib (g g' : GQ) : g⁻¹ * g' ∈ GK K ↔ f g' = f g := by
    rw [mem_GK_iff_incl, RingHom.ext_iff]
    apply forall_congr'
    intro x
    change g.symm (g' (i x)) = i x ↔
      descend p κ (g' (i x)) = descend p κ (g (i x))
    rw [(descend p κ).injective.eq_iff, ← g.injective.eq_iff (a := g.symm _), g.apply_symm_apply]
  have sat : f ⁻¹' (f '' s) = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image ..)
    rintro g ⟨g', hg', e⟩
    exact hK g' hg' g ((fib ..).mpr e.symm)
  let T := (f '' s).indicator fun _ => c
  have eq : (fun σ => (galois p κ '' s).indicator (fun _ => c) ⟨p, σ⟩) =
      fun σ => T (σ.comp i) := by
    funext σ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    change (galois p κ '' s).indicator _ (galois p κ g) = (f '' s).indicator _ (f g)
    have hg : f g ∈ f '' s ↔ g ∈ s := Iff.of_eq (congrArg (g ∈ ·) sat)
    classical
    unfold Set.indicator
    exact if_congr ((galois_injective p κ).mem_set_image.trans hg.symm) rfl rfl
  have ms := mass_finite_preimage f sur _ (isOpen_GK K) fib (f '' s)
  rw [sat, index_GK] at ms
  rw [contribution_apply, eq, localMean_comp i T, Fintype.expect_eq_sum_div_card,
    Finset.sum_div, NumberField.Embeddings.card, ms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [T, Set.indicator, div_eq_mul_inv]
  split
  · rfl
  · rw [zero_mul, mul_zero]
lemma mean_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    mean qbar ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  rw [← contribution_galois p κ s hs]
  apply mean_eq_of_hasSum
  apply hasSum_single p
  intro b hb
  rw [contribution_apply, ← map_zero (localMean qbar b)]
  congr 1
  funext σ
  apply Set.indicator_of_notMem
  rintro ⟨g, -, e⟩
  exact hb (congrArg Emb.base e.symm)
lemma light_galois (s : Set GQ) (c : ℝ) :
    light ((galois p κ '' s).indicator fun _ => c) := by
  refine ⟨fun b => if b = p then |c| else 0, (hasSum_single p ?_).summable, fun v => ?_⟩
  · exact fun _ h => if_neg h
  · by_cases h : v ∈ galois p κ '' s
    · rw [Set.indicator_of_mem h]
      obtain ⟨g, -, rfl⟩ := h
      simp
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact ite_nonneg (abs_nonneg _) le_rfl
end Emb
lemma Often.alloc (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
    {P : GQ → Prop} {δ K : ℝ} (h : Often δ P) (hK : 0 ≤ K) :
    ∃ k : Emb qbar → ℝ, Emb.light k ∧ K * δ ≤ Emb.mean qbar k ∧ (∀ v, 0 ≤ k v) ∧
      ∀ v, 0 < k v → k v = K ∧ ∃ g, P g ∧ v = Emb.galois p κ g := by
  obtain ⟨s, hs, hmass, h⟩ := h
  refine ⟨_, Emb.light_galois p κ s K, ?_, fun _ => Set.indicator_nonneg (fun _ _ => hK) _,
    fun v hv => ?_⟩
  · rw [Emb.mean_galois _ _ _ hs]
    exact mul_le_mul_of_nonneg_left hmass hK
  · by_cases hi : v ∈ Emb.galois p κ '' s
    · refine ⟨Set.indicator_of_mem hi _, ?_⟩
      obtain ⟨g, hg, e⟩ := hi
      exact ⟨g, h g hg, e.symm⟩
    · rw [Set.indicator_of_notMem hi] at hv
      exact False.elim (lt_irrefl _ hv)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb
private lemma thin {P : Emb qbar → Prop} {δ c M : ℝ}
    {k : Emb qbar → ℝ}
    (lk : light k) (mk : c * δ ≤ mean qbar k) (nk : ∀ v, 0 ≤ k v)
    (hk : ∀ v, 0 < k v → k v = c ∧ P v)
    {d : Emb qbar → ℝ} (ld : light d) (nd : ∀ v, 0 ≤ d v)
    (md : mean qbar d ≤ M * δ / 2) (hc : 0 ≤ c) (hm : 0 < M) :
    ∃ j : Emb qbar → ℝ, light j ∧ c * δ / 2 ≤ mean qbar j ∧ (∀ v, 0 ≤ j v) ∧
      ∀ v, 0 < j v → d v ≤ M ∧ j v = c ∧ P v := by
  let j := {v | d v ≤ M}.indicator k
  have lj : light j := lk.indicator _
  have nj (v) : 0 ≤ j v := Set.indicator_nonneg (fun v _ => nk v) _
  refine ⟨j, lj, ?_, nj, ?_⟩
  · have aux (v) : M * (k v - j v) ≤ c * d v := by
      by_cases h : d v ≤ M
      · simpa [j,h] using mul_nonneg hc (nd v)
      · have hk' : k v ≤ c :=
          (le_or_gt (k v) 0).elim (fun h => h.trans hc) (fun h => (hk v h).1.le)
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left (show _ ≤ c by linarith [nj v]) hm.le |>.trans
          (mul_le_mul_of_nonneg_right (not_le.mp h).le hc)
    have := mean_mono ((lk.sub lj).const_mul M) (ld.const_mul c) aux
    rw [mean_const_mul, mean_sub, mean_const_mul] at this
    apply le_of_mul_le_mul_left _ hm
    linarith [mul_le_mul_of_nonneg_left md hc, mul_le_mul_of_nonneg_left mk hm.le]
  · intro v hv
    by_cases h : d v ≤ M
    · have e : j v = k v := by simp [j,h]
      rw [e] at hv ⊢
      exact ⟨h, hk v hv⟩
    · simp [j,h] at hv
variable {e : Layout} {w : e.WorldData} {z : e.SampleData} {G : Strategy e.setup}
  {t r : ℝ}
public def Apt {K : Type} [NormedField K] (w : e.WorldData) (z : e.SampleData) (σ : qbar →+* K) (d : ℝ) : Prop :=
  ∀ x, UnitBound x → (family w z σ x).Small (e.ℓ * d) (w.H * d)
variable [Big e]
lemma apt_weights (hw : w.Valid) (hz : z.Valid) :
    ∃ d : Emb qbar → ℝ, light d ∧ mean qbar d ≤ 3 ∧ (∀ v, v.arch 1 ≤ d v) ∧
      ∀ v, Apt w z v.cHom (d v) := by
  obtain ⟨h,lh,nh,mh,hh⟩ := hw.height
  obtain ⟨k,lk,nk,mk,hk⟩ := hz
  have hpos : 0 < w.H := e.quota_pos.trans_le (charge_floor hw)
  have epos := e.ell_pos
  let d (v : Emb qbar) := v.arch 1 + w.H⁻¹ * h v + e.ℓ⁻¹ * k v
  have bounds (v) : v.arch 1 ≤ d v ∧ h v ≤ w.H * d v ∧ k v ≤ e.ℓ * d v := by
    have hp := mul_nonneg (inv_nonneg.mpr hpos.le) (nh v)
    have kp := mul_nonneg (inv_nonneg.mpr epos.le) (nk v)
    have ap := v.arch_nonneg zero_le_one
    rw [← inv_mul_le_iff₀ hpos, ← inv_mul_le_iff₀ epos]
    unfold d
    constructor
    · linarith only [hp, kp]
    constructor <;> linarith only [ap, hp, kp]
  refine ⟨d, ((light_arch _).add (lh.const_mul _)).add (lk.const_mul _), ?_,
    fun v => (bounds v).1, ?_⟩
  · have bh : w.H⁻¹ * mean qbar h ≤ 1 := by rwa [inv_mul_le_iff₀ hpos, mul_one]
    have bk : e.ℓ⁻¹ * mean qbar k ≤ 1 := by rwa [inv_mul_le_iff₀ epos, mul_one]
    unfold d
    rw [mean_add, mean_add, mean_arch, mean_const_mul, mean_const_mul]
    linarith only [bh, bk]
  · intro v x hx
    obtain ⟨_,bh,bk⟩ := bounds v
    have hb := Real.one_le_exp ((nk v).trans bk)
    exact {
      eta i := VecSmall.mono (hk v (fun i => x (.sample i)) (fun _ => hx _) i) bk
      ctl := ⟨fun v i j => (hx (.speed v i j)).trans hb, fun i j => (hx (.pen i j)).trans hb⟩
      move p a := (hh v (fun i => x (.move i)) (fun _ => hx _) p a).mono bh
    }
lemma family_height (hw : w.Valid) {v : Emb qbar} {d : ℝ} (hb : v.arch 1 ≤ d)
    (hd : Apt w z v.cHom d) {x} (hx : UnitBound x) :
    MatSmall ((e.s:ℝ)^2*w.H*d) (family w z v.cHom x).full := by
  have h0 := (v.arch_nonneg zero_le_one).trans hb
  have hfee : Fee (completedAt v.base) (v.arch 1) := by
    unfold arch
    split
    · exact fee_one
    · rename_i h
      exact Or.inr ⟨rfl, completedAt.isUltrametricDist h⟩
  have hq := charge_floor hw
  have ht : e.toll (e.ℓ*d) (v.arch 1) ≤ w.H*d := by
    apply le_trans (b := e.toll e.ℓ 1 * d)
    · unfold toll
      simp only [mul_assoc, add_mul, one_mul]
      have := e.padding_nonneg
      gcongr
    · exact mul_le_mul_of_nonneg_right ((e.toll_to_quota e.ell_le_cap).trans hq) h0
  have h := (hd x hx).ops hfee (mul_nonneg e.ell_pos.le h0) ht le_rfl
  refine (h.full hfee).mono ?_
  change e.recipe.length * (_ + e.bits * _) ≤ _
  have hc : e.bits * v.arch 1 ≤ w.H*d := mul_le_mul (e.bits_le_quota.trans hq) hb
    (v.arch_nonneg zero_le_one) (e.quota_pos.le.trans hq)
  apply le_trans (b := e.recipe.length * (w.H*d + w.H*d))
  · gcongr
  rw [← two_mul, ← mul_assoc, mul_assoc _ w.H d, recipe_length]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (e.quota_pos.le.trans hq) h0)
  push_cast
  have hB := e.b_le_s_real
  have hs := e.s_ge_big
  nlinarith
lemma close_family {K : Type} [NormedField K] [CharZero K] {σ : qbar →+* K}
    (hw : w.Valid) {d : ℝ} (hb : d ≤ exp ((e.s:ℝ)^3)) (hd : Apt w z σ d)
    (h : LocalStep G w z t (r+4*e.chip) σ) {x} (hx : UnitBound x) :
    CloseDown G t r (e.stepPrec w.H/4) (family w z σ x).full := by
  have ha : e.ℓ*d ≤ e.k*e.ℓ := by
    have hd : d ≤ e.k := hb.trans e.exp_s3_le_k
    nlinarith [e.ell_pos]
  have hpos := e.quota_pos.trans_le (charge_floor hw)
  have hg : e.quota ≤ w.H * exp ((e.s:ℝ)^3) :=
    (charge_floor hw).trans (le_mul_of_one_le_right hpos.le (Real.one_le_exp (by positivity)))
  have hs := hd x hx
  have ht : Trail G t (r+4*e.chip) (4*e.dust) (e.stepPrec w.H/2) (family w z σ x) :=
    h (u := fun i => x (.move i)) (y := fun i => x (.sample i))
      (fun _ => hx _) (fun _ => hx _) (fun i => (hs.eta i).mono ha) (family w z σ x).ctl
  have hOp := (hs.mono (ha.trans (by
      unfold cap
      have : (e.k : ℝ) ≤ (e.k : ℝ) ^ 3 := by simpa using pow_le_pow_right₀ e.one_le_k (show 1 ≤ 3 by omega)
      nlinarith [e.ell_pos]))
    (mul_le_mul_of_nonneg_left hb hpos.le)).opBound hg
  refine ht.close hOp (e.quota_pos.le.trans hg) ?_ (by linarith only [prec_nonneg hw]) ?_
  · rw [chip, mul_left_comm]
  · have hgas := e.gas_le hg
    unfold Config.stepPrec
    have hs := e.s_ge_big
    have h1 : (e.s : ℝ) ^ 2 * exp ((e.s : ℝ) ^ 3) ≤ exp ((e.s : ℝ) ^ 10) / 4 := by
      have hs2 : (e.s : ℝ) ^ 2 ≤ exp ((e.s : ℝ) ^ 3) := by
        have h23 : (e.s : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 3 := pow_le_pow_right₀ e.one_le_s' (by omega)
        linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 3)]
      have h4 : (4 : ℝ) ≤ exp ((e.s : ℝ) ^ 3) := by
        have : (4 : ℝ) ≤ (e.s : ℝ) ^ 3 := by
          have := pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 3 by omega); linarith
        linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 3)]
      have hprod : 4 * ((e.s : ℝ) ^ 2 * exp ((e.s : ℝ) ^ 3)) ≤ exp ((e.s : ℝ) ^ 3) * (exp ((e.s : ℝ) ^ 3) * exp ((e.s : ℝ) ^ 3)) := by
        have h1' := mul_le_mul_of_nonneg_right hs2 (Real.exp_nonneg ((e.s : ℝ) ^ 3))
        exact mul_le_mul h4 h1' (by positivity) (Real.exp_nonneg _)
      have h3 : exp ((e.s : ℝ) ^ 3) * (exp ((e.s : ℝ) ^ 3) * exp ((e.s : ℝ) ^ 3)) = exp (3 * (e.s : ℝ) ^ 3) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h310 : 3 * (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 10 := by
        have h9 : (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 9 := pow_le_pow_right₀ e.one_le_s' (by omega)
        have h10 : (e.s : ℝ) ^ 10 = (e.s : ℝ) * (e.s : ℝ) ^ 9 := by rw [← pow_succ']
        nlinarith [pow_pos e.s_pos 9]
      linarith [Real.exp_le_exp.mpr h310]
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    linarith
public def tick (e : Layout) := exp (-((e.s:ℝ)^3))
omit [Big e] in
lemma tick_nonneg (e : Layout) : 0 ≤ e.tick := Real.exp_nonneg _
private lemma pay (hw : w.Valid) {a b : ℝ} (ha : a ≤ 3)
    (hb : (e.stepPrec w.H/4) * e.mass / 2 ≤ b) :
    e.setup.cost * (e.setup.L + (e.s:ℝ)^2*w.H*a) ≤ e.tick * b := by
  change (((e.s:ℝ)^3)^10)^100 * (e.quota + _) ≤ _
  have hpos := e.quota_pos.le.trans (charge_floor hw)
  apply le_trans (b := (((e.s:ℝ)^3)^10)^100 * (w.H + (e.s:ℝ)^2*w.H*3))
  · gcongr
    exact charge_floor hw
  apply le_trans _ (mul_le_mul_of_nonneg_left hb e.tick_nonneg)
  unfold Config.stepPrec
  have base :
      (((e.s:ℝ)^3)^10)^100 * (1 + (e.s:ℝ)^2*3) ≤
        e.tick * (exp ((e.s:ℝ)^10) / 4 * e.mass / 2) := by
    unfold tick Config.mass
    rw [← pow_mul, ← pow_mul]
    have hs := e.s_ge_big
    have hpow : 8 * ((e.s : ℝ) ^ 3000 * (1 + (e.s : ℝ) ^ 2 * 3)) ≤ exp ((e.s : ℝ) ^ 5) := by
      have h1 : 8 * ((e.s : ℝ) ^ 3000 * (1 + (e.s : ℝ) ^ 2 * 3)) ≤ (e.s : ℝ) ^ 3005 := by
        have h2 : (1 + (e.s : ℝ) ^ 2 * 3) ≤ 4 * (e.s : ℝ) ^ 2 := by nlinarith
        have h3 : 8 * ((e.s : ℝ) ^ 3000 * (1 + (e.s : ℝ) ^ 2 * 3)) ≤ 32 * (e.s : ℝ) ^ 3002 := by
          have := mul_le_mul_of_nonneg_left h2 (pow_nonneg e.s_pos.le 3000)
          have : (e.s : ℝ) ^ 3000 * (4 * (e.s : ℝ) ^ 2) = 4 * (e.s : ℝ) ^ 3002 := by ring
          linarith
        have h4 : 32 * (e.s : ℝ) ^ 3002 ≤ (e.s : ℝ) ^ 3005 := by
          have : (e.s : ℝ) ^ 3003 ≤ (e.s : ℝ) ^ 3005 := pow_le_pow_right₀ e.one_le_s' (by omega)
          have : (e.s : ℝ) ^ 3003 = (e.s : ℝ) * (e.s : ℝ) ^ 3002 := by rw [← pow_succ']
          nlinarith [pow_pos e.s_pos 3002]
        linarith
      have hlog : (3005 : ℝ) * log e.s ≤ (e.s : ℝ) ^ 5 := by
        have hls := log_le_self_of_pos e.s_pos
        have h4 : (e.s : ℝ) ≤ (e.s : ℝ) ^ 4 := by simpa using pow_le_pow_right₀ e.one_le_s' (show 1 ≤ 4 by omega)
        have h5 : (e.s : ℝ) ^ 5 = (e.s : ℝ) * (e.s : ℝ) ^ 4 := by rw [← pow_succ']
        nlinarith [pow_pos e.s_pos 4]
      have hsp : (e.s : ℝ) ^ 3005 = exp ((3005 : ℝ) * log e.s) := by
        rw [show (3005 : ℝ) = ((3005 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log e.s_pos]
      exact h1.trans (by rw [hsp]; exact Real.exp_le_exp.mpr hlog)
    have hrhs : exp (-(e.s : ℝ) ^ 3) * (exp ((e.s : ℝ) ^ 10) / 4 * exp (-(e.s : ℝ) ^ 2) / 2) =
        exp ((e.s : ℝ) ^ 10 - (e.s : ℝ) ^ 3 - (e.s : ℝ) ^ 2) / 8 := by
      have : exp (-(e.s : ℝ) ^ 3) * exp ((e.s : ℝ) ^ 10) * exp (-(e.s : ℝ) ^ 2) =
          exp ((e.s : ℝ) ^ 10 - (e.s : ℝ) ^ 3 - (e.s : ℝ) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linarith
    rw [hrhs, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have hexp : (e.s : ℝ) ^ 5 ≤ (e.s : ℝ) ^ 10 - (e.s : ℝ) ^ 3 - (e.s : ℝ) ^ 2 := by
      have h5 : (e.s : ℝ) ^ 5 ≤ (e.s : ℝ) ^ 9 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h3 : (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 9 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h2 : (e.s : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 9 := pow_le_pow_right₀ e.one_le_s' (by omega)
      have h10 : (e.s : ℝ) ^ 10 = (e.s : ℝ) * (e.s : ℝ) ^ 9 := by rw [← pow_succ']
      nlinarith [pow_pos e.s_pos 9]
    have h8 : ((e.s : ℝ) ^ (3 * 10 * 100) * (1 + (e.s : ℝ) ^ 2 * 3)) * 8 =
        8 * ((e.s : ℝ) ^ 3000 * (1 + (e.s : ℝ) ^ 2 * 3)) := by ring
    linarith [hpow.trans (Real.exp_le_exp.mpr hexp)]
  convert mul_le_mul_of_nonneg_right base hpos using 1 <;> ring
omit [Big e] in
private lemma eval_family {K : Type} [Field K] (σ : qbar →+* K) (x : Param w z → K) :
    (formatted (polyMachine w z).full).map (MvPolynomial.eval₂Hom σ x) =
      formatted (family w z σ x).full := by
  rw [map_formatted, Machine.map_full, eval_polyMachine]
lemma paid (hw : w.Valid) (hz : z.Valid) (ht : 0 ≤ t) (ht' : t + e.tick ≤ 1)
    (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
    (h : Often e.mass fun a =>
      LocalStep G w z (t + e.tick) (r + 4*e.chip) (κ.comp a.toRingHom)) :
    LostAll G w z t r := by
  obtain ⟨d,ld,md,bd,hd⟩ := apt_weights hw hz
  have nd (v : Emb qbar) := (v.arch_nonneg zero_le_one).trans (bd v)
  have hp : 0 ≤ e.stepPrec w.H/4 := by linarith only [prec_nonneg hw]
  obtain ⟨k,lk,mk,nk,hk⟩ := h.alloc p κ hp
  have bm : mean qbar d ≤ exp ((e.s:ℝ)^3) * e.mass / 2 :=
    md.trans (by
      unfold Config.mass
      rw [← Real.exp_add]
      have hs := e.s_ge_big
      have h1 : (6 : ℝ) ≤ exp ((e.s : ℝ) ^ 3 + -(e.s : ℝ) ^ 2) := by
        have h23 : (e.s : ℝ) ^ 3 = (e.s : ℝ) * (e.s : ℝ) ^ 2 := by rw [← pow_succ']
        have : (6 : ℝ) ≤ (e.s : ℝ) ^ 3 + -(e.s : ℝ) ^ 2 := by nlinarith [pow_pos e.s_pos 2]
        linarith [Real.add_one_le_exp ((e.s : ℝ) ^ 3 + -(e.s : ℝ) ^ 2)]
      linarith)
  obtain ⟨j,lj,mj,nj,hj⟩ := thin lk mk nk hk ld nd bm hp (Real.exp_pos _)
  intro K _ _ σ u y ctl
  rw [Down, ← family_pack, ← eval_family]
  refine G.toGame.step_poly _ _ j ht (le_add_of_nonneg_right e.tick_nonneg) ht'
    (ld.const_mul ((e.s:ℝ)^2 * w.H)) lj ?_ nj ?_ ?_ ?_ σ _
  · exact fun v => mul_nonneg (mul_nonneg (sq_nonneg _)
      (e.quota_pos.le.trans (charge_floor hw))) (nd v)
  · rw [mean_const_mul, add_sub_cancel_left]
    exact pay hw md mj
  · intro v x hx
    rw [eval_family]
    exact formatted_small (family_height hw (bd v) (hd v) hx)
  · intro v hv x hx
    obtain ⟨hb,he,a,ha,hv⟩ := hj v hv
    have hs : LocalStep G w z (t+e.tick) (r+4*e.chip) v.cHom := by
      subst v
      rw [cHom_galois]
      exact ha
    rw [he,eval_family]
    exact (close_family hw hb (hd v) hs hx).surface
lemma lost_on_collapse (G : Strategy e.setup)
    {d : ℕ} (h : Collapse w z d)
    (ht : 0 ≤ t)
    (htick : t + (d+1)*e.tick ≤ 1)
    (hchip : r + (d+1)*(4*e.chip) ≤ e.setup.budget) :
    w.Valid ∧ LostAll G w z t r := by
  induction d generalizing w z t r with
  | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul] at htick hchip
      rw [Collapse] at h
      obtain ⟨hw,hz,hl,ho⟩ := h
      refine ⟨hw, paid hw hz ht htick none refHom (ho.mono le_rfl ?_)⟩
      rintro _ ⟨_,hr,he⟩
      exact terminal_step hw hl hr he htick hchip
  | succ d ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((_+1)*_), ← add_assoc] at htick hchip
      have ht' : t + e.tick ≤ 1 := le_trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) e.tick_nonneg)) htick
      have go {w' z'} (h' : Collapse w' z' d) :
          LostAll G w' z' (t+e.tick) (r+4*e.chip) :=
        (ih h' (add_nonneg ht e.tick_nonneg) htick hchip).2
      rw [Collapse] at h
      obtain ⟨hw,hz,h⟩ := h
      refine ⟨hw, ?_⟩
      rcases h with ⟨hl,ho⟩ | ⟨p,hp,σ,ho⟩
      · refine paid hw hz ht ht' none refHom (ho.mono le_rfl ?_)
        rintro _ ⟨_,_,hr,he,hc⟩
        exact arch_step hw hl hr he (go hc)
      · refine paid hw hz ht ht' (some ⟨p,hp.out⟩) σ (ho.mono le_rfl ?_)
        rintro _ ⟨_,_,hb,hc⟩
        exact bridge_step hw hb (go hc)
private lemma obstruction [Compiler.Principle]
    (hv : ∀ G : Strategy e.setup, w.Valid → Victory G w z)
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) :
    ¬ Collapse w z d := by
  intro h
  obtain ⟨G⟩ := Compiler.Principle.strategy _ e.setup_valid
  have hc : 4*e.chip + (d+1)*(4*e.chip) ≤ e.setup.budget :=
    le_trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hd) e.chip_nonneg]) e.chips_fit
  have ht : 0 + (d+1)*e.tick ≤ 1 := by
    unfold Config.maxDepth at hd
    unfold tick
    have hs := e.s_ge_big
    have h1 : (d : ℝ) + 1 ≤ exp (2 * (e.s : ℝ) ^ 2) + 1 := by linarith
    have h2 : exp (2 * (e.s : ℝ) ^ 2) + 1 ≤ exp ((e.s : ℝ) ^ 3) := by
      have h23 : (e.s : ℝ) ^ 3 = (e.s : ℝ) * (e.s : ℝ) ^ 2 := by rw [← pow_succ']
      have hdiff : 2 * (e.s : ℝ) ^ 2 + 1 ≤ (e.s : ℝ) ^ 3 := by nlinarith [pow_pos e.s_pos 2]
      have h2e : exp (2 * (e.s : ℝ) ^ 2) * 2 ≤ exp (2 * (e.s : ℝ) ^ 2 + 1) := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
      have h1e : (1 : ℝ) ≤ exp (2 * (e.s : ℝ) ^ 2) := Real.one_le_exp (by positivity)
      linarith [Real.exp_le_exp.mpr hdiff]
    have h3 : ((d : ℝ) + 1) * exp (-(e.s : ℝ) ^ 3) ≤ exp ((e.s : ℝ) ^ 3) * exp (-(e.s : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg _)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
    linarith
  obtain ⟨hw,hlose⟩ := lost_on_collapse G h le_rfl ht hc
  obtain ⟨u,y,ctl,hwin⟩ := hv G hw
  exact hwin (hlose refHom u y ctl)
lemma no_collapse [Compiler.Principle]
    (hw : w.Good) (hz : z.Good (w.P false))
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) : ¬ Collapse w z d :=
  obstruction (fun G h => victory G h hw hz) hd
lemma no_collapse_amp [Compiler.Principle]
    {F U} (ha : e.ValidAmp F U) (hw : w.GoodAmp F U) (hz : z.GoodAmp (w.P false) F U)
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) : ¬ Collapse w z d :=
  obstruction (fun G h => victory_amp G ha h hw hz) hd
end OAI.NumberTheory.Transcendence.Mobile.Layout
namespace OAI.NumberTheory.Transcendence.Mobile
theorem AmpPrinciple.assemblyStep [Compiler.Principle] : AmpPrinciple := by
  refine ⟨⌈Real.exp 100⌉₊, ?_⟩
  intro B _ _ c hs hc F U ha J _ _ _ hj w z hw hz d hd
  let e : Layout := ⟨c,B,J,hc,hj⟩
  have : e.Big := ⟨Nat.ceil_le.mp hs⟩
  exact Layout.no_collapse_amp (e := e) ha hw hz hd
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public abbrev Port := Fin 4
public abbrev Dart (V : Type) := V × Port
variable {I V W α β : Type}
public abbrev onDart (f : V → W) (d : Dart V) : Dart W := (f d.1, d.2)
 public structure Map (V : Type) where
  flip : Dart V → Dart V
  involutive : Function.Involutive flip
theorem Map.ext {V : Type} {G H : Map V} (h : G.flip = H.flip) : G = H := by
  cases G; cases H; cases h; rfl
 public structure Env (α : Type) where
  self : α
  nbr : Port → α × Port
theorem Env.ext {α : Type} {x y : Env α} (h1 : x.self = y.self) (h2 : x.nbr = y.nbr) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl
public def Env.map (f : α → β) (e : Env α) : Env β := ⟨f e.self, fun i => onDart f (e.nbr i)⟩
@[simp] theorem Env.self_map (f : α → β) (e : Env α) : (e.map f).self = f e.self := rfl
@[simp] theorem Env.nbr_map (f : α → β) (e : Env α) (i : Port) :
    (e.map f).nbr i = (f (e.nbr i).1, (e.nbr i).2) := rfl
public def Env.equiv : Env α ≃ α × (Port → α × Port) where
  toFun e := (e.self, e.nbr)
  invFun p := ⟨p.1, p.2⟩
public instance [Finite α] : Finite (Env α) := Finite.of_equiv _ Env.equiv.symm
theorem Env.card : Nat.card (Env α) = Nat.card α * (Nat.card α * 4)^4 := by
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_fin]
namespace Map
variable (G : Map V)
@[simp] theorem flip_flip (d : Dart V) : G.flip (G.flip d) = d := G.involutive d
public def env (L : V → α) (v : V) : Env α := ⟨L v, fun i => onDart L (G.flip (v, i))⟩
@[simp] theorem env_self (L : V → α) (v : V) : (G.env L v).self = L v := rfl
@[simp] theorem env_nbr (L : V → α) (v : V) (i : Port) :
    (G.env L v).nbr i = (L (G.flip (v, i)).1, (G.flip (v, i)).2) := rfl
theorem env_map (L : V → α) (f : α → β) (v : V) :
    (G.env L v).map f = G.env (fun v => f (L v)) v := rfl
public def Adj (x y : V) := ∃ i, (G.flip (x, i)).1 = y
public def Reach := Relation.ReflTransGen G.Adj
public def Preconn := ∀ x y, G.Reach x y
theorem adj_flip (d : Dart V) : G.Adj d.1 (G.flip d).1 := ⟨d.2, rfl⟩
variable {G} {x y z : V}
theorem Adj.reach (h : G.Adj x y) : G.Reach x y := .tail .refl h
theorem reach_flip (G : Map V) (d : Dart V) : G.Reach d.1 (G.flip d).1 := (G.adj_flip d).reach
theorem Adj.symm (h : G.Adj x y) : G.Adj y x := by
  rcases h with ⟨i, rfl⟩
  simpa using G.adj_flip (G.flip (x, i))
 theorem Reach.refl (x : V) : G.Reach x x := Relation.ReflTransGen.refl
@[simp] theorem reach_refl (G : Map V) (x : V) : G.Reach x x := .refl x
theorem Reach.trans (h : G.Reach x y) (h' : G.Reach y z) : G.Reach x z :=
  Relation.ReflTransGen.trans h h'
theorem Reach.induct (h : G.Reach x y) {P : V → Prop} (base : P x)
    (step : ∀ (v : V) (i : Port), P v → P (G.flip (v, i)).1) : P y := by
  induction h with
  | refl => exact base
  | tail _ s ih =>
    rcases s with ⟨i, rfl⟩
    exact step _ i ih
theorem Reach.symm (h : G.Reach x y) : G.Reach y x :=
  h.induct (P := (G.Reach · x)) (.refl _) fun v i hv => (G.adj_flip (v, i)).symm.reach.trans hv
theorem Reach.map (h : G.Reach x y) {H : Map W} (f : V → W)
    (he : ∀ d, H.Reach (f d.1) (f (G.flip d).1)) :
    H.Reach (f x) (f y) :=
  h.induct (P := fun y => H.Reach (f x) (f y)) (.refl _) fun v i hv => hv.trans (he (v, i))
theorem Reach.const (h : G.Reach x y) (f : V → α)
    (hc : ∀ d, f d.1 = f (G.flip d).1) : f x = f y :=
  h.induct (P := fun y => f x = f y) rfl fun v i hv => hv.trans (hc (v, i))
public def induce (G : Map V) (p : V → Prop) : Map (Subtype p) := by
  classical
  let f : Dart (Subtype p) → Dart (Subtype p) :=
    fun d => if h : p (G.flip (d.1, d.2)).1 then
      (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2)
    else d
  refine ⟨f, fun d => ?_⟩
  rcases d with ⟨⟨x, hx⟩, i⟩
  by_cases h : p (G.flip (x, i)).1 <;> simp [f, h, hx]
theorem induce_flip_of_pos (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2) := by
  simp [induce, h]
theorem induce_flip_of_neg (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : ¬p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = d := by
  simp [induce, h]
public def Part (G : Map V) (p : V → I) : Prop :=
  ∀ i, (G.induce (p · = i)).Preconn
public def rename (G : Map V) (e : V ≃ W) : Map W where
  flip d := onDart e (G.flip (e.symm d.1, d.2))
  involutive := fun d => by simp [onDart]
theorem rename_flip (G : Map V) (e : V ≃ W) (d : Dart W) :
    (G.rename e).flip d = onDart e (G.flip (e.symm d.1, d.2)) := rfl
theorem rename_flip_apply (G : Map V) (e : V ≃ W) (d : Dart V) :
    (G.rename e).flip (e d.1, d.2) = onDart e (G.flip d) := by simp [rename_flip]
theorem rename_env (G : Map V) (e : V ≃ W) (L : W → α) (v : V) :
    (G.rename e).env L (e v) = G.env (L ∘ e) v := by
  simp [env, rename_flip, onDart]
theorem Preconn.rename (h : G.Preconn) (e : V ≃ W) : (G.rename e).Preconn := by
  intro x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  apply (h x y).map e
  intro d
  simpa [rename_flip, onDart] using (G.rename e).reach_flip (e d.1, d.2)
end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Disk ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
variable {V : Type}
public abbrev Plane := ℚ × ℚ
public def wedge (x y : Plane) : ℚ := x.1 * y.2 - x.2 * y.1
public def area : List Plane → ℚ
  | [] => 0
  | p :: l => area l + wedge p l.sum
public def vertexArea (u : Dart V → Plane) (v : V) : ℚ :=
  area [u (v,0), u (v,1), u (v,2), u (v,3)]
public def totalArea (u : Dart V → Plane) : ℚ := ∑ᶠ v, vertexArea u v
public structure Flow {A : Type} [AddCommGroup A]
    (G : Map V) (boundary : List (Dart V)) (u : Dart V → A) : Prop where
  sum (v : V) : ∑ p, u (v,p) = 0
  neg (d : Dart V) (hd : d ∉ boundary) : u (G.flip d) = - u d
public def Disk (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ u : Dart V → Plane, G.Flow boundary u → totalArea u = area (boundary.map u)
public def OpenLift (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ l : List Plane, l.length = boundary.length → l.sum = 0 →
    ∃ u, G.Flow boundary u ∧ boundary.map u = l ∧ totalArea u = area l
public def Limited (G : Map V) (k : ℕ) : Prop :=
  ∃ test : (Dart V → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ u : Dart V → Plane,
    G.Flow [] u → test (fun d => (u d).1) = 0 → totalArea u = 0
public structure Panel (G : Map V) {b : ℕ} (terminal : V → Option (Fin b)) : Prop where
  preconn : G.Preconn
  each (i : Fin b) : ∃! v, terminal v = some i
  stub (v : V) : terminal v ≠ none → G.flip (v,0) = (v,0)
  disk_of (r : Fin b → V) (hr : ∀ i, terminal (r i) = some i) :
    G.Disk (List.ofFn fun i => (r i,0))
namespace Panel
variable {G : Map V} {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal)
public def root (i : Fin b) : V := (h.each i).exists.choose
theorem terminal_root (i : Fin b) : terminal (h.root i) = some i :=
  (h.each i).exists.choose_spec
theorem eq_root {v : V} {i : Fin b} (hv : terminal v = some i) : v = h.root i :=
  (h.each i).unique hv (h.terminal_root i)
theorem root_injective : Function.Injective h.root :=
  fun i j e => Option.some.inj (by rw [← h.terminal_root, ← h.terminal_root, e])
@[simp] theorem flip_root (i : Fin b) : G.flip (h.root i,0) = (h.root i,0) :=
  h.stub _ (by simp [h.terminal_root])
theorem disk : G.Disk (List.ofFn fun i => (h.root i,0)) :=
  h.disk_of _ h.terminal_root
end Panel
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
section Area
variable (x y z : Plane)
@[simp] theorem wedge_zero : wedge x 0 = 0 := by simp [wedge]
@[simp] theorem zero_wedge : wedge 0 x = 0 := by simp [wedge]
@[simp] theorem wedge_self : wedge x x = 0 := by simp [wedge, mul_comm]
@[simp] theorem wedge_neg : wedge x (-y) = -wedge x y := by simp [wedge]; ring
@[simp] theorem neg_wedge : wedge (-x) y = -wedge x y := by simp [wedge]; ring
theorem wedge_flip : wedge y x = -wedge x y := by unfold wedge; ring
theorem wedge_add : wedge x (y + z) = wedge x y + wedge x z := by simp [wedge]; ring
theorem add_wedge : wedge (x + y) z = wedge x z + wedge y z := by simp [wedge]; ring
variable (a b : List Plane)
@[simp] theorem area_nil : area [] = 0 := rfl
theorem area_cons : area (x::a) = area a + wedge x a.sum := rfl
@[simp] theorem area_singleton : area [x] = 0 := by simp [area_cons]
@[simp] theorem area_cons_zero : area (0::a) = area a := by simp [area_cons]
theorem area_append :
    area (a ++ b) = area a + area b + wedge a.sum b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.cons_append, area_cons, ih, List.sum_append, wedge_add,
      List.sum_cons, add_wedge]
    ring
theorem area_append_closed (h : a.sum + b.sum = 0) :
    area (a ++ b) = area a + area b := by
  rw [area_append]
  simp [eq_neg_of_add_eq_zero_left h]
theorem area_cycle (h : a.sum + b.sum = 0) : area (a ++ b) = area (b ++ a) := by
  rw [area_append_closed _ _ h, area_append_closed, add_comm]
  rwa [add_comm]
theorem area_cons_closed (h : x + a.sum = 0) : area (x::a) = area a := by
  simp [area_cons, eq_neg_of_add_eq_zero_left h]
@[simp] theorem area_reverse : area a.reverse = -area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.reverse_cons, area_append, ih, area_singleton, area_cons,
      List.sum_reverse, List.sum_singleton, wedge_flip]
    ring
theorem sum_map_neg : (a.map (-·)).sum = -a.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]
@[simp] theorem area_map_neg : area (a.map (-·)) = area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, area_cons, ih, area_cons, sum_map_neg]
    simp
@[simp] theorem area_append_zero : area (a ++ 0::b) = area (a ++ b) := by
  simp [area_append]
@[simp] theorem area_concat_zero : area (a ++ [0]) = area a := by simp [area_append]
@[simp] theorem area_replicate_zero (n : ℕ) : area (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih
end Area
section Flow
variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}
theorem Flow.mono (h : G.Flow b u) {b' : List (Dart V)} (hsub : b ⊆ b') :
    G.Flow b' u := ⟨h.sum, fun d hd => h.neg d (mt (@hsub d) hd)⟩
variable [IsAddTorsionFree A]
theorem Flow.zero (h : G.Flow b u) (d : Dart V) (hd : d ∉ b) (hs : G.flip d = d) :
    u d = 0 :=
  neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)
theorem sum_internal_zero [DecidableEq V] [Fintype V]
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    ∑ d ∈ b.toFinsetᶜ, u d = 0 := by
  refine Finset.sum_involution (fun d _ => G.flip d) ?_ ?_ ?_ (fun _ _ => G.flip_flip _)
  · intro d hd
    rw [hn d (by simpa using hd), add_neg_cancel]
  · intro d hd ne eq
    exact ne (neg_eq_self.mp (by simpa [eq] using (hn d (by simpa using hd)).symm))
  · simp only [Finset.mem_compl, List.mem_toFinset]
    intro d hd hm
    exact hd (by rwa [← G.flip_flip d, hs _ hm])
theorem sum_boundary_eq [Fintype V] (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    (b.map u).sum = ∑ v : V, ∑ p, u (v,p) := by
  classical
  rw [← Fintype.sum_prod_type, ← Finset.sum_add_sum_compl b.toFinset,
    sum_internal_zero hs hn, add_zero, List.sum_toFinset _ hb]
theorem Flow.boundary_sum [Finite V] (h : G.Flow b u) (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d) :
    (b.map u).sum = 0 := by
  let := Fintype.ofFinite V
  simp [sum_boundary_eq hb hs h.neg, h.sum]
theorem Disk.closed (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) : G.Disk [] := by
  intro u hu
  have hb : b.map u = List.replicate b.length 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨List.length_map .., ?_⟩
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hu.zero _ (by simp) (hs d hd)
  rw [h u (hu.mono (by simp)), hb, area_replicate_zero]
  rfl
theorem Disk.limited (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) (k : ℕ) :
    G.Limited k :=
  ⟨0, fun u hu _ => h.closed hs u hu⟩
theorem Panel.limited {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : G.Limited 0 := by
  apply h.disk.limited
  simp
end Flow
section Rename
variable {V W : Type} {G : Map V} {b : List (Dart V)} (e : V ≃ W)
theorem totalArea_eq [Fintype V] (u : Dart V → Plane) :
    totalArea u = ∑ v, vertexArea u v :=
  finsum_eq_sum_of_fintype _
theorem totalArea_comp (u : Dart W → Plane) :
    totalArea (u ∘ onDart e) = totalArea u :=
  finsum_comp_equiv e (f := vertexArea u)
theorem flow_rename_iff {A : Type} [AddCommGroup A] (u : Dart W → A) :
    (G.rename e).Flow (b.map (onDart e)) u ↔ G.Flow b (u ∘ onDart e) := by
  have hinj : Function.Injective (onDart e) :=
    fun _ _ h => by simpa [onDart] using congrArg (onDart e.symm) h
  constructor
  · intro h
    refine ⟨fun v => h.sum (e v), ?_⟩
    rintro ⟨v,p⟩ hd
    simp only [Function.comp_apply]
    rw [← rename_flip_apply]
    exact h.neg _ (mt (List.mem_map_of_injective hinj).mp hd)
  · intro h
    constructor
    · intro w
      obtain ⟨v,rfl⟩ := e.surjective w
      exact h.sum v
    · rintro ⟨w,p⟩ hd
      obtain ⟨v,rfl⟩ := e.surjective w
      rw [G.rename_flip_apply e (v,p)]
      exact h.neg (v,p) (fun hm => hd (List.mem_map_of_mem hm))
theorem Disk.rename (h : G.Disk b) : (G.rename e).Disk (b.map (onDart e)) := by
  intro u hu
  rw [← totalArea_comp e, List.map_map]
  exact h _ ((flow_rename_iff e u).mp hu)
theorem OpenLift.rename (h : G.OpenLift b) : (G.rename e).OpenLift (b.map (onDart e)) := by
  intro l hl hs
  obtain ⟨u, hu, he, ha⟩ := h l (by simpa using hl) hs
  have hc : (u ∘ onDart e.symm) ∘ onDart e = u := by funext d; simp [onDart]
  refine ⟨u ∘ onDart e.symm, ?_, ?_, ?_⟩
  · rwa [flow_rename_iff, hc]
  · rwa [List.map_map, hc]
  · rwa [totalArea_comp]
theorem Panel.rename {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : (G.rename e).Panel (terminal ∘ e.symm) := by
  refine ⟨h.preconn.rename e, fun i => ⟨e (h.root i), ?_, ?_⟩, ?_, ?_⟩
  · simpa using h.terminal_root i
  · intro w hw
    rw [← h.eq_root hw, e.apply_symm_apply]
  · intro w hw
    rw [rename_flip]
    simp [onDart, h.stub (e.symm w) hw]
  · intro r hr
    have := (h.disk_of (e.symm ∘ r) hr).rename e
    simpa [List.map_ofFn, Function.comp_def, onDart] using this
end Rename
section Join
variable {I : Type} {V B : I → Type}
    (G : (i : I) → Map (V i))
    (stub : (i : I) → B i → Dart (V i))
    (hinj : ∀ i, Function.Injective (stub i))
    (hfix : ∀ i s, (G i).flip (stub i s) = stub i s)
    (φ : Sigma B → Sigma B)
    (hinv : Function.Involutive φ)
public abbrev embedDart (i : I) : Dart (V i) → Dart (Sigma V) :=
  onDart (Sigma.mk i)
public def embedStub (s : Sigma B) : Dart (Sigma V) :=
  embedDart s.1 (stub s.1 s.2)
public def joinFlip (d : Dart (Sigma V)) : Dart (Sigma V) := by
  classical
  exact if h : (d.1.2,d.2) ∈ Set.range (stub d.1.1) then
    embedStub stub (φ ⟨d.1.1,h.choose⟩)
  else
    embedDart d.1.1 ((G d.1.1).flip (d.1.2,d.2))
include hinj in
private theorem joinFlip_stub (s : Sigma B) :
    joinFlip G stub φ (embedStub stub s) = embedStub stub (φ s) := by
  classical
  have h := Set.mem_range_self (f := stub s.1) s.2
  unfold joinFlip
  split
  · change embedStub stub (φ ⟨s.1,h.choose⟩) = _
    rw [hinj _ h.choose_spec]
  · exact False.elim (by rename_i he; exact he h)
private theorem joinFlip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) :=
  dif_neg hd
theorem dart_cases {P : Dart (Sigma V) → Prop}
    (h : ∀ i d, P (embedDart i d)) : ∀ d, P d :=
  fun d => h d.1.1 (d.1.2,d.2)
theorem stub_cases {P : Dart (Sigma V) → Prop}
    (hs : ∀ s, P (embedStub stub s))
    (ho : ∀ i d, d ∉ Set.range (stub i) → P (embedDart i d)) : ∀ d, P d :=
  dart_cases fun i d => by
    by_cases hd : d ∈ Set.range (stub i)
    · obtain ⟨s,rfl⟩ := hd
      exact hs ⟨i,s⟩
    · exact ho i d hd
public def join : Map (Sigma V) where
  flip := joinFlip G stub φ
  involutive := by
    refine stub_cases stub ?_ ?_
    · intro s
      rw [joinFlip_stub G stub hinj, joinFlip_stub G stub hinj, hinv]
    · intro i d hd
      have he : (G i).flip d ∉ Set.range (stub i) := by
        rintro ⟨s,e⟩
        exact hd ⟨s, (G i).involutive.injective ((hfix i s).trans e)⟩
      rw [joinFlip_other _ _ _ _ _ hd, joinFlip_other _ _ _ _ _ he, flip_flip]
theorem join_flip_stub (s : Sigma B) :
    ((join G stub hinj hfix φ hinv)).flip (embedStub stub s) = embedStub stub (φ s) :=
  joinFlip_stub G stub hinj φ s
theorem join_flip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    ((join G stub hinj hfix φ hinv)).flip (embedDart i d) = embedDart i ((G i).flip d) :=
  joinFlip_other G stub φ i d hd
theorem join_inner (i : I) {x y : V i} (h : (G i).Reach x y) : ((join G stub hinj hfix φ hinv)).Reach ⟨i,x⟩ ⟨i,y⟩ := by
  refine h.map _ ?_
  intro d
  by_cases hd : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := hd
    rw [hfix i s]; exact .refl _
  · have := ((join G stub hinj hfix φ hinv)).reach_flip (embedDart i d)
    rw [join_flip_other _ _ _ _ _ _ _ _ hd] at this
    exact this
public def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i,s⟩).1 = j
theorem join_reach_iff (conn : ∀ i, (G i).Preconn) (x y : Sigma V) :
    ((join G stub hinj hfix φ hinv)).Reach x y ↔ WiringReach φ x.1 y.1 := by
  constructor
  · have step : ∀ d, WiringReach φ d.1.1 (((join G stub hinj hfix φ hinv)).flip d).1.1 := by
      refine stub_cases stub ?_ ?_
      · intro s
        rw [join_flip_stub]
        exact .tail .refl ⟨s.2,rfl⟩
      · intro i d hd
        rw [join_flip_other _ _ _ _ _ _ _ _ hd]
        exact .refl
    intro h
    exact h.induct (P := fun y => WiringReach φ x.1 y.1) .refl
      fun v p ih => Relation.ReflTransGen.trans ih (step (v,p))
  · obtain ⟨j,y⟩ := y
    change WiringReach φ x.1 j → _
    intro h
    induction h with
    | refl =>
      exact join_inner _ _ _ _ _ _ x.1 (conn x.1 x.2 y)
    | @tail i j _ e ih =>
      obtain ⟨s,rfl⟩ := e
      have k := ((join G stub hinj hfix φ hinv)).reach_flip (embedStub stub ⟨i,s⟩)
      rw [join_flip_stub] at k
      exact ((ih _).trans k).trans (join_inner _ _ _ _ _ _ _ (conn _ _ _))
theorem join_preconn_iff [∀ i, Nonempty (V i)] (conn : ∀ i, (G i).Preconn) :
    ((join G stub hinj hfix φ hinv)).Preconn ↔ ∀ i j, WiringReach φ i j :=
  ⟨fun h i j =>
    (join_reach_iff _ _ _ _ _ _ conn _ _).mp
      (h ⟨i,Classical.ofNonempty⟩ ⟨j,Classical.ofNonempty⟩),
   fun h x y => (join_reach_iff _ _ _ _ _ _ conn x y).mpr (h _ _)⟩
theorem totalArea_sigma [Fintype I] [∀ i, Finite (V i)]
    (u : Dart (Sigma V) → Plane) :
    totalArea u = ∑ i, totalArea (u ∘ embedDart i) := by
  let : ∀ i, Fintype (V i) := fun _ => Fintype.ofFinite _
  simp only [totalArea_eq]
  exact Fintype.sum_sigma _
end Join
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Function
namespace Map
variable {I V : Type}
open Classical in
public def arcs (G : Map V) (p : V → I) (s : Finset I) : Finset (I × I) :=
  (s ×ˢ s).filter fun z => z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2
@[simp] theorem mem_arcs (G : Map V) (p : V → I) (s : Finset I) (z : I × I) :
    z ∈ G.arcs p s ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧
      ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2 := by
  simp [arcs, and_assoc]
public def Sparse (G : Map V) (k : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] (p : V → I), G.Part p → ∀ s,
    (G.arcs p s).card ≤ 200 * (s.card + k)
public def cross (G : Map V) (p : V → I) : ℕ :=
  Nat.card {d : Dart V // p d.1 ≠ p (G.flip d).1}
theorem card_range_le_cross_add_one (G : Map V) [Finite V] (h : G.Preconn)
    (p : V → I) : Nat.card (Set.range p) ≤ G.cross p + 1 := by
  cases isEmpty_or_nonempty V
  · exact (Nat.card_le_card_of_surjective (Set.rangeFactorization p)
      Set.rangeFactorization_surjective).trans (by simp)
  let x : V := Classical.arbitrary V
  let f (d : Option {d : Dart V // p d.1 ≠ p (G.flip d).1}) : Set.range p :=
    Set.rangeFactorization p (d.elim x fun d => d.val.1)
  have sur : Surjective f := by
    rintro ⟨_, y, rfl⟩
    apply (h x y).induct (P := fun z => ∃ d, f d = Set.rangeFactorization p z) ⟨none, rfl⟩
    rintro v i ⟨d, hd⟩
    by_cases hc : p v = p (G.flip (v, i)).1
    · exact ⟨d, hd.trans (Subtype.ext hc)⟩
    · exact ⟨some ⟨G.flip (v, i), by simpa using Ne.symm hc⟩, rfl⟩
  simpa [cross] using Nat.card_le_card_of_surjective f sur
end Map
public structure Cut {V I : Type} (G : Map V) (name key : V → I) (a K : ℕ) : Prop where
  part : G.Part key
  leader : ∀ v, ∃ w, key w = key v ∧ name w = key v
  small : ∀ i, Nat.card {v // key v = i} ≤ K
  bound : ∀ k, G.Sparse k → a * G.cross key ≤ Nat.card V + K * k
public structure SepScheme (M a K : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  test : Env (Fin M × alphabet) → Prop
  key : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun v => (n v, c v)) v)
  cut {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n)
    (c : V → alphabet) (hc : ∀ v, test (G.env (fun v => (n v, c v)) v)) :
    Cut G n (fun v => key (c v)) a K
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_SepScheme_finite_0 : ∀ {M a K : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme M a K), Finite self.alphabet := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.finite
public class HasSeparator : Prop where
  scheme (a : ℕ) : ∃ K e : ℕ, 0 < K ∧ ∀ M, ∃ S : SepScheme M a K,
    Nat.card S.alphabet ≤ (M + 2)^e
public structure NameScheme (M : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+2)^10
  test : Env alphabet → Bool → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn) :
    ∃! c, ∀ v, test (G.env c v) (root v)
  sound {V : Type} [Finite V] (G : Map V) (root : V → Bool) (hr : ∃! v, root v = true)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) :
    G.Preconn ∧ Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) (v : V) :
    ∃ w, root w = true
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_NameScheme_finite_0 : ∀ {M : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme M), Finite self.alphabet := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.finite
public structure SumScheme (M B : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+B+2)^10
  test : Env alphabet → Bool → ℕ → Prop
  total : alphabet → ℕ
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn)
    (wt : V → ℕ) (hw : ∀ v, wt v ≤ B) :
    ∃! c, ∀ v, test (G.env c v) (root v) (wt v)
  sound {V : Type} [Fintype V] (G : Map V) (root : V → Bool)
    (hr : ∃! v, root v = true) (wt : V → ℕ)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v) (wt v)) (v : V) :
    total (c v) = ∑ u, wt u
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_SumScheme_finite_0 : ∀ {M B : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme M B), Finite self.alphabet := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.finite
public class HasNames : Prop where
  names (M : ℕ) : Nonempty (NameScheme M)
  sums (M B : ℕ) : Nonempty (SumScheme M B)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public class HasOpenLift : Prop where
  order {V : Type} [Finite V] (G : Map V) (conn : G.Preconn)
      (S : Dart V → Prop) (fixed : ∀ d, S d → G.flip d = d) :
    ∃ (k : ℕ) (stub : Fin k → Dart V), Function.Injective stub ∧
      (∀ d, d ∈ Set.range stub ↔ S d) ∧ G.OpenLift (List.ofFn stub)
public class SparseGenus : Prop where
  sparse {V : Type} [Finite V] {G : Map V} {k : ℕ} :
    G.Limited k → G.Sparse k
theorem Map.Panel.sparse [SparseGenus] {V : Type} [Finite V] {G : Map V}
    {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal) :
    G.Sparse 0 :=
  SparseGenus.sparse h.limited
public structure PanelCert (M b : ℕ) [NeZero b] where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+b+2)^1000
  test : Env (Option (Fin b) × alphabet) → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hm : Nat.card V ≤ M) (h : G.Panel terminal) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun x => (terminal x,c x)) v)
  sound {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hr : ∃! v, terminal v = some 0)
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) :
    G.Panel terminal ∧ Function.Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) (v : V) :
    ∃ w, terminal w = some 0
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PanelCert_finite_0 : ∀ {M b : ℕ} [inst : NeZero b] (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert M b), Finite self.alphabet := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.finite
public class HasPanelCert : Prop where
  scheme (M b : ℕ) [NeZero b] : Nonempty (PanelCert M b)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskEuler ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
open Function Module
open scoped Classical
section Prefix
variable {n : ℕ}
theorem cycle_induction [NeZero n] {P : Fin n → Prop} (base : P 0)
    (step : ∀ i, P i → P (i+1)) (i : Fin n) : P i := by
  obtain _|n := n
  · exact Fin.elim0 i
  exact Fin.induction base (fun j => by simpa [Fin.coeSucc_eq_succ] using step j.castSucc) i
theorem potential_exists [NeZero n] (x : Fin n → ℚ) (h : ∑ i, x i = 0) :
    ∃ c : Fin n → ℚ, ∀ i, c (i+1) - c i = x i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  let c : Fin (n+1) → ℚ := Fin.induction 0 fun i r => r + x i.castSucc
  have aux (i : Fin n) : c (i.castSucc + 1) - c i.castSucc = x i.castSucc := by
    simp [c, Fin.coeSucc_eq_succ]
  refine ⟨c, Fin.lastCases ?_ aux⟩
  have : ∑ i, (c (i+1) - c i) = ∑ i, x i := by
    rw [Finset.sum_sub_distrib, h]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) c)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc x] at this
  simp only [aux] at this
  exact add_left_cancel this
private theorem area_aux (x y c : Fin (n+1) → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn fun i => (x i, y i)) +
      (2*c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ)
      (fun i => hc i.succ)
    have hs : c (Fin.succ 0) - c 0 = x 0 := hc 0
    simp only [comp_apply] at ht
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    simp only [wedge, Prod.fst_sum, Prod.snd_sum]
    linear_combination ht - 2 * (∑ i, y (Fin.succ i)) * hs
theorem area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn fun i => (x i, y i)) = ∑ i, (2*c i + x i) * y i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  have := area_aux x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc)
  simpa [hy] using this
end Prefix
variable {V : Type}
public def rot : Equiv.Perm (Dart V) :=
  (Equiv.refl V).prodCongr (Equiv.addRight 1)
theorem rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl
public def face (G : Map V) : Equiv.Perm (Dart V) :=
  G.involutive.toPerm.trans rot
theorem face_apply (G : Map V) (d : Dart V) :
    face G d = rot (G.flip d) := rfl
public structure Net (V : Type) (b : ℕ) where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn
namespace Net
variable {b : ℕ} (n : Net V b)
public def boundary : List (Dart V) := List.ofFn n.t
theorem mem (i : Fin b) : n.t i ∈ n.boundary := by simp [boundary]
theorem nodup : n.boundary.Nodup := List.nodup_ofFn.mpr n.inj
theorem fixed_of_mem (d : Dart V) (hd : d ∈ n.boundary) : n.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i
theorem other {d : Dart V} (hd : d ∉ n.boundary) : n.g.flip d ∉ n.boundary :=
  fun he => hd (by rwa [← n.g.flip_flip d, n.fixed_of_mem _ he])
public def A : Submodule ℚ (Dart V → ℚ) where
  carrier := {x | ∀ d ∉ n.boundary, x (n.g.flip d) = -x d}
  add_mem' hx hy := fun d hd => by
    simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := fun _ _ => by simp
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]
public def B : n.A →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ p, x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]
theorem flow_iff (x : n.A) : n.g.Flow n.boundary x.val ↔ n.B x = 0 :=
  ⟨fun h => funext h.sum, fun h => ⟨fun v => congrFun h v, x.property⟩⟩
public def C : Submodule ℚ (Dart V → ℚ) where
  carrier := {c | ∀ d ∉ n.boundary, c (face n.g d) = c d}
  add_mem' hx hy := fun d hd => by simp [hx d hd, hy d hd]
  zero_mem' := fun _ _ => rfl
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]
theorem cross (c : n.C) {d : Dart V} (hd : d ∉ n.boundary) :
    c.val (rot d) = c.val (n.g.flip d) := by
  simpa [face_apply] using c.property _ (n.other hd)
public def deriv (c : Dart V → ℚ) (d : Dart V) : ℚ := c (rot d) - c d
theorem flow_deriv (c : n.C) : n.g.Flow n.boundary (deriv c.val) := by
  constructor
  · intro v
    unfold deriv
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun p => c.val (v,p))
  · intro d hd
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp [deriv, h, n.cross c hd]
public def toFlow {x : Dart V → ℚ} (hx : n.g.Flow n.boundary x) : LinearMap.ker n.B :=
  ⟨⟨x,hx.neg⟩, (n.flow_iff _).mp hx⟩
public def D [NeZero b] : n.C →ₗ[ℚ] LinearMap.ker n.B × ℚ where
  toFun c := (n.toFlow (n.flow_deriv c), c.val (n.t 0))
  map_add' x y := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (x.val + y.val) d = deriv x.val d + deriv y.val d
    simp [deriv]; ring
  map_smul' r x := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (r • x.val) d = r • deriv x.val d
    simp [deriv, mul_sub]
theorem D_injective [NeZero b] : Injective n.D := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h₀ : c.val (n.t 0) = 0 := congrArg Prod.snd hc
  have h (d : Dart V) : c.val (rot d) = c.val d :=
    sub_eq_zero.mp (congrArg (fun p => p.1.val.val d) hc)
  have hp' (v : V) : ∀ p : Port, c.val (v,p) = c.val (v,0) := by
    exact cycle_induction rfl (fun p ih => (h (v,p)).trans ih)
  have hp (d : Dart V) : c.val d = c.val (d.1,0) := hp' _ _
  refine Subtype.ext (funext fun d => ?_)
  change c.val d = 0
  rw [← h₀, hp d, hp (n.t 0)]
  refine (n.conn _ _).const (fun v => c.val (v,0)) ?_
  intro d
  by_cases hd : d ∈ n.boundary
  · rw [n.fixed_of_mem d hd]
  · rw [← hp d, ← hp (n.g.flip d), ← n.cross c hd, h]
private def single {α : Type} (a : α) (i : α) : ℚ :=
  if i = a then 1 else 0
private theorem sum_single_port (d : Dart V) (v : V) :
    ∑ p, single d (v,p) = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [single, h]
private theorem dot_single {α : Type} [Fintype α] (a : α) (w : α → ℚ) :
    ∑ i, w i * single a i = w a := by simp [single]
private def endSpike (i : Fin b) : n.A := ⟨single (n.t i), by
  intro d hd
  have h : d ≠ n.t i := by rintro rfl; exact hd (n.mem i)
  have k : n.g.flip d ≠ n.t i := fun e => n.other hd (e.symm ▸ n.mem i)
  simp [single,h,k]⟩
private theorem B_endSpike (i : Fin b) :
    n.B (n.endSpike i) = single (n.t i).1 := funext (sum_single_port _)
private def spike (d : Dart V) : n.A := ⟨single d - single (n.g.flip d), by
  intro p _
  simp [single, n.g.involutive.injective.eq_iff,
    show n.g.flip p = d ↔ p = n.g.flip d from n.g.involutive.eq_iff]
  split_ifs <;> rfl⟩
private theorem B_spike (d : Dart V) :
    n.B (n.spike d) = single d.1 - single (n.g.flip d).1 := by
  ext v
  simp [B, spike, Finset.sum_sub_distrib, sum_single_port]
private theorem endSpike_t (i j : Fin b) : (n.endSpike i).val (n.t j) = single i j := by
  simp [endSpike, single, n.inj.eq_iff]
private theorem spike_t (d : Dart V) (j : Fin b) : (n.spike d).val (n.t j) = 0 := by
  have h : n.t j = n.g.flip d ↔ n.t j = d := by rw [← n.g.involutive.eq_iff, n.fixed]
  simp [spike, single, h]; split_ifs <;> simp
private theorem range_single [NeZero b] (v : V) : ∃ z, n.B z = single v := by
  refine (n.conn (n.t 0).1 v).induct (P := fun w => ∃ z, n.B z = single w) ⟨_, n.B_endSpike _⟩ ?_
  rintro w p ⟨z,hz⟩
  exact ⟨z - n.spike (w,p), by rw [map_sub, hz, B_spike]; simp⟩
theorem B_surjective [Fintype V] [NeZero b] : Surjective n.B := by
  choose z hz using n.range_single
  intro f
  refine ⟨∑ v, f v • z v, ?_⟩
  ext
  simp [map_sum, hz, single]
section Area
variable [Fintype V]
theorem totalFormula (x y c : Dart V → ℚ) (hc : deriv c = x)
    (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = ∑ d, (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := area_formula (fun p => x (v,p)) _ (fun p => c (v,p))
    (fun p => congrFun hc (v,p)) (hy.sum v)
  simpa [vertexArea, Port, List.ofFn_succ] using this
theorem boundarySum {y : Dart V → ℚ} (hy : n.g.Flow n.boundary y) :
    ∑ i, y (n.t i) = 0 := by
  simpa [boundary, List.map_ofFn, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem
theorem outerFormula [NeZero b] (x y : Dart V → ℚ) (z : Fin b → ℚ)
    (hz : ∀ i, z (i+1) - z i = x (n.t i))
    (hy : n.g.Flow n.boundary y) :
    area (n.boundary.map fun d => (x d,y d)) = ∑ i, (2*z i + x (n.t i))*y (n.t i) := by
  rw [boundary, List.map_ofFn]
  exact area_formula _ _ _ hz (n.boundarySum hy)
private def discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ) : n.A →ₗ[ℚ] ℚ where
  toFun y := ∑ d, a d * y.val d - ∑ i, w i * y.val (n.t i)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' r _ := by simp [mul_left_comm _ r, mul_sub, Finset.mul_sum]
private theorem discrepancy_endSpike (a : Dart V → ℚ) (w : Fin b → ℚ) (i : Fin b) :
    n.discrepancy a w (n.endSpike i) = a (n.t i) - w i := by
  simp only [discrepancy, LinearMap.coe_mk, AddHom.coe_mk, endSpike_t, dot_single]
  simp [endSpike, dot_single]
private theorem discrepancy_spike (a : Dart V → ℚ) (w : Fin b → ℚ) (d : Dart V) :
    n.discrepancy a w (n.spike d) = a d - a (n.g.flip d) := by
  simp [discrepancy, spike_t]
  simp [spike, mul_sub, Finset.sum_sub_distrib, dot_single]
variable [NeZero b]
private theorem exact_discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ)
    (h : ∀ y, n.B y = 0 → n.discrepancy a w y = 0) :
    ∃ s : V → ℚ, (∀ i, a (n.t i) - w i = s (n.t i).1) ∧
      (∀ d, a d - a (n.g.flip d) = s d.1 - s (n.g.flip d).1) := by
  have k (y z : n.A) (e : n.B y = n.B z) :
      n.discrepancy a w y = n.discrepancy a w z := by
    rw [← sub_eq_zero, ← map_sub]; exact h _ (by simp [e])
  choose u hu using n.range_single
  refine ⟨fun v => n.discrepancy a w (u v), ?_, ?_⟩
  · intro i
    rw [← n.discrepancy_endSpike]; apply k
    rw [B_endSpike, hu]
  · intro d
    rw [← n.discrepancy_spike, ← map_sub]; apply k
    rw [B_spike, map_sub, hu, hu]
public def Follows (c : Dart V → ℚ) :=
  ∀ i, c (face n.g (n.t i)) = c (n.t (i+1))
theorem integrate (h : n.g.Disk n.boundary) (x : Dart V → ℚ)
    (hx : n.g.Flow n.boundary x) (r : ℚ) :
    ∃ c : n.C, deriv c.val = x ∧ c.val (n.t 0) = r ∧ n.Follows c.val := by
  obtain ⟨c, hc⟩ : ∃ c, deriv c = x := by
    choose p hp using fun v => potential_exists _ (hx.sum v)
    exact ⟨fun d => p d.1 d.2, funext (fun d => hp _ _)⟩
  have hc' (d : Dart V) : c (rot d) - c d = x d := congrFun hc d
  obtain ⟨z,hz⟩ := potential_exists (fun i => x (n.t i)) (n.boundarySum hx)
  let a (d : Dart V) := 2*c d + x d
  let w (i : Fin b) := 2*z i + x (n.t i)
  have hd (y : n.A) (hy' : n.B y = 0) : n.discrepancy a w y = 0 := by
    have hy := (n.flow_iff y).mpr hy'
    let u (d : Dart V) := (x d, y.val d)
    have hu : n.g.Flow n.boundary u := by
      constructor
      · intro v
        ext <;> simp [u,Prod.fst_sum,Prod.snd_sum,hx.sum,hy.sum]
      · intro d dmem; exact Prod.ext (hx.neg d dmem) (hy.neg d dmem)
    exact sub_eq_zero.mpr <| (n.totalFormula _ _ _ hc hy).symm.trans <|
      (h u hu).trans (n.outerFormula _ _ _ hz hy)
  obtain ⟨s, hs, he⟩ := n.exact_discrepancy a w hd
  dsimp [a,w] at hs he
  let c' (d : Dart V) := c d - s d.1/2 + (r-z 0)
  have mem : c' ∈ n.C := by
    intro d hnot
    rw [face_apply]
    have hr (d : Dart V) : (rot d).1 = d.1 := rfl
    simp only [c', hr]
    linear_combination hc' (n.g.flip d) - he d / 2 + hx.neg d hnot / 2
  have trace (i : Fin b) : c' (n.t i) = z i + (r-z 0) := by
    dsimp [c']; linear_combination hs i / 2
  have gradient (d : Dart V) : c' (rot d) - c' d = x d := by
    simpa [c', rot_apply] using hc' d
  refine ⟨⟨c',mem⟩, funext gradient, ?_, ?_⟩
  · change c' (n.t 0) = r
    rw [trace]; ring
  · intro i
    rw [face_apply, n.fixed]
    change c' (rot (n.t i)) = c' (n.t (i+1))
    linear_combination gradient (n.t i) + trace i - trace (i+1) - hz i
theorem integrated_area (c : n.C) (hf : n.Follows c.val)
    (x y : Dart V → ℚ) (hx : deriv c.val = x) (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = area (n.boundary.map fun d => (x d,y d)) := by
  subst x
  let z (i : Fin b) := c.val (n.t i)
  have hz (i : Fin b) : z (i+1) - z i = deriv c.val (n.t i) := by
    simp [z, ← hf i, face_apply, n.fixed, deriv]
  rw [n.totalFormula _ _ _ rfl hy, n.outerFormula _ _ _ hz hy]
  let f d := (2*c.val d + deriv c.val d)*y d
  have hn (d : Dart V) (hd : d ∉ n.boundary) : f (n.g.flip d) = - f d := by
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp only [f, hy.neg d hd, deriv, h, n.cross c hd]
    ring
  have hs := sum_boundary_eq n.nodup n.fixed_of_mem hn
  rw [← Fintype.sum_prod_type, boundary, List.map_ofFn, List.sum_ofFn] at hs
  exact hs.symm
theorem disk_iff :
    n.g.Disk n.boundary ↔ Surjective n.D ∧ ∀ c : n.C, n.Follows c.val := by
  constructor
  · intro h
    have g (p : LinearMap.ker n.B × ℚ) : ∃ c, n.D c = p ∧ n.Follows c.val := by
      obtain ⟨c,h₁,h₂,h₃⟩ := n.integrate h _ ((n.flow_iff p.1.val).mpr p.1.property) p.2
      exact ⟨c, Prod.ext (Subtype.ext <| Subtype.ext h₁) h₂, h₃⟩
    refine ⟨fun p => ?_, fun c => ?_⟩
    · obtain ⟨c,hc,_⟩ := g p; exact ⟨c,hc⟩
    · obtain ⟨c',hc',hf⟩ := g (n.D c)
      rwa [← n.D_injective hc']
  · rintro ⟨hs,hf⟩ u hu
    have hx : n.g.Flow n.boundary (fun d => (u d).1) :=
      ⟨fun v => by rw [← Prod.fst_sum,hu.sum]; rfl, fun d hd => congrArg Prod.fst (hu.neg d hd)⟩
    have hy : n.g.Flow n.boundary (fun d => (u d).2) :=
      ⟨fun v => by rw [← Prod.snd_sum,hu.sum]; rfl, fun d hd => congrArg Prod.snd (hu.neg d hd)⟩
    obtain ⟨c,hc⟩ := hs (n.toFlow hx,0)
    exact n.integrated_area c (hf c) _ _ (congrArg (fun p => p.1.val.val) hc) hy
end Area
private theorem surj_iff {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module ℚ U] [Module ℚ W] [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (f : U →ₗ[ℚ] W × ℚ) (hi : Injective f) :
    Surjective f ↔ finrank ℚ U = finrank ℚ W + 1 := by
  rw [← finrank_self ℚ, ← finrank_prod]
  exact ⟨fun h => (LinearEquiv.ofBijective f ⟨hi,h⟩).finrank_eq,
   fun h => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩
theorem criterion [NeZero b] [Fintype V] :
    n.g.Disk n.boundary ↔
      (finrank ℚ n.C + Nat.card V = finrank ℚ n.A + 1) ∧
      (∀ c : n.C, n.Follows c.val) := by
  rw [disk_iff]
  apply and_congr_left'
  have hh := surj_iff (U := n.C) (W := LinearMap.ker n.B) n.D n.D_injective
  rw [hh, ← n.B.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr n.B_surjective, finrank_top, finrank_pi,
    Nat.card_eq_fintype_card]
  omega
theorem finrank_restrict [Fintype V] (S : Submodule ℚ (Dart V → ℚ)) (P : Dart V → Prop)
    (h : Bijective (fun c : S => fun d : Subtype P => c.val d.val)) :
    finrank ℚ S = Nat.card (Subtype P) := by
  let f : S →ₗ[ℚ] (Subtype P → ℚ) := {
    toFun := fun c d => c.val d.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  rw [(LinearEquiv.ofBijective f h).finrank_eq, finrank_pi, Nat.card_eq_fintype_card]
theorem finrank_A [Fintype V] {K : Type} [LinearOrder K]
    (key : Dart V → K) (hi : Injective key) (P : Dart V → Prop)
    (hp : ∀ d, P d ↔ d ∈ n.boundary ∨ key d < key (n.g.flip d)) :
    finrank ℚ n.A = Nat.card (Subtype P) := by
  rw [finrank_restrict n.A P]
  constructor
  · intro x y e
    have h d (hd : P d) : x.val d = y.val d := congrFun e ⟨d,hd⟩
    ext d
    by_cases hd : d ∈ n.boundary
    · exact h d ((hp d).mpr (.inl hd))
    rcases lt_trichotomy (key d) (key (n.g.flip d)) with hlt|he|hgt
    · exact h d ((hp d).mpr (.inr hlt))
    · have zero (z : n.A) : z.val d = 0 := neg_eq_self.mp
        (by rw [← z.property _ hd, ← hi he])
      rw [zero, zero]
    · rw [← neg_inj, ← x.property d hd, ← y.property d hd]
      apply h; rw [hp, flip_flip]; exact .inr hgt
  · intro f
    let x d := if h : P d then f ⟨d,h⟩ else
      if h : P (n.g.flip d) then -f ⟨_,h⟩ else 0
    refine ⟨⟨x,?_⟩, ?_⟩
    · intro d hd
      simp only [x, flip_flip]
      have : P d → ¬ P (n.g.flip d) := by
        simp [hp, hd, n.other hd]
        exact fun h => h.le
      split_ifs <;> simp_all
    · funext d
      exact dif_pos d.property
end Net
public structure Runs (D : Type) (M b : ℕ) where
  perm : Equiv.Perm D
  mark : D → Option (Fin b)
  key : D → Fin M
  inj : Injective key
  priority : ∀ d e, mark d ≠ none → mark e = none → key d ≤ key e
namespace Runs
public abbrev Label (M b : ℕ) := Fin M × Fin M × Option (Fin b)
variable {D : Type} {M b : ℕ} (r : Runs D M b)
public structure Check (key : Fin M) (mark : Option (Fin b)) (l l' : Label M b) : Prop where
  le : l.1 ≤ key
  here : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  there : l.1 ≠ key → mark = none ∧ l.2.1.val = l'.2.1.val + 1
  carry : mark = none → l'.1 = l.1 ∧ l'.2.2 = l.2.2
include r in theorem finite : _root_.Finite D := Finite.of_injective _ r.inj
public def step (d : D) := if r.mark d = none then r.perm d else d
public def orbit (d : D) : Set D := Set.range fun n => r.step^[n] d
theorem orbit_self (d : D) : d ∈ r.orbit d := ⟨0,rfl⟩
theorem best (d : D) :
    ∃ e ∈ r.orbit d, ∀ f ∈ r.orbit d, r.key e ≤ r.key f := by
  have := r.finite
  let := Fintype.ofFinite D
  simpa using Finset.exists_min_image (r.orbit d).toFinset r.key
    ⟨d,Set.mem_toFinset.mpr (r.orbit_self d)⟩
public def root (d : D) := (r.best d).choose
theorem mem (d : D) : r.root d ∈ r.orbit d := (r.best d).choose_spec.1
theorem optimal (d e : D) (h : e ∈ r.orbit d) : r.key (r.root d) ≤ r.key e :=
  (r.best d).choose_spec.2 e h
theorem next_le (d : D) : r.key (r.root (r.step d)) ≤ r.key d := by
  have := r.finite
  by_cases hd : r.mark d = none
  swap
  · rw [show r.step d = d by simp [step,hd]]
    exact r.optimal _ _ (r.orbit_self d)
  let S := r.orbit (r.step d)
  by_cases h : ∃ e ∈ S, r.mark e ≠ none
  · obtain ⟨e,hem,he⟩ := h
    exact (r.optimal _ e hem).trans (r.priority e d he hd)
  have closed : Set.MapsTo r.perm S S := by
    intro e he
    have m : r.mark e = none := by_contra fun ne => h ⟨e,he,ne⟩
    rw [show r.perm e = r.step e by simp [step,m]]
    obtain ⟨i,rfl⟩ := he
    exact ⟨i+1, iterate_succ_apply' ..⟩
  let p (e : S) : S := ⟨r.perm e, closed e.property⟩
  have sur : Surjective p := Finite.surjective_of_injective
    fun _ _ eq => Subtype.ext (r.perm.injective (congrArg Subtype.val eq))
  obtain ⟨e,he⟩ := sur ⟨_,r.orbit_self (r.step d)⟩
  have eq : r.perm e = r.step d := congrArg Subtype.val he
  have ed : e.val = d := r.perm.injective (by simpa [step,hd] using eq)
  apply r.optimal
  exact (show d ∈ S from ed ▸ e.property)
theorem root_step (d : D) : r.root (r.step d) = r.root d := by
  apply r.inj
  apply le_antisymm
  · obtain ⟨i,hi⟩ := r.mem d
    cases i with
    | zero =>
      have : d = r.root d := hi
      exact (r.next_le d).trans_eq (congrArg _ this)
    | succ i => exact r.optimal _ _ ⟨i,hi⟩
  · obtain ⟨i,hi⟩ := r.mem (r.step d)
    exact r.optimal _ _ ⟨i+1, hi⟩
theorem root_next (d : D) (hd : r.mark d = none) : r.root (r.perm d) = r.root d := by
  simpa [step,hd] using r.root_step d
theorem root_stop (d : D) (hd : r.mark d ≠ none) : r.root d = d := by
  obtain ⟨i,hi⟩ := r.mem d
  exact hi.symm.trans (iterate_fixed (show r.step d = d by simp [step,hd]) i)
theorem invariant {α : Type} (f : D → α)
    (hf : ∀ d, r.mark d = none → f (r.perm d) = f d) (d : D) :
    f (r.root d) = f d := by
  suffices h : ∀ i, f (r.step^[i] d) = f d by
    obtain ⟨i,hi⟩ := r.mem d
    rw [← hi]; exact h i
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact Eq.trans (show f (r.step _) = f _ by unfold step; split; exact hf _ ‹_›; rfl) ih
theorem root_root (d : D) : r.root (r.root d) = r.root d :=
  r.invariant r.root r.root_next d
theorem reaches (d : D) : ∃ i, r.step^[i] d = r.root d := r.mem d
public def distance (d : D) := Nat.find (r.reaches d)
theorem distance_spec (d : D) : r.step^[r.distance d] d = r.root d :=
  Nat.find_spec (r.reaches d)
theorem distance_zero (d : D) (hd : r.root d = d) : r.distance d = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.find_min' (r.reaches d) (by rw [hd]; rfl)
theorem distance_step (d : D) (hd : r.root d ≠ d) :
    r.distance d = r.distance (r.step d) + 1 := by
  apply le_antisymm
  · exact Nat.find_min' (r.reaches d) ((r.distance_spec (r.step d)).trans (r.root_step d))
  · have h := r.distance_spec d
    cases e : r.distance d with
    | zero =>
      rw [e, iterate_zero_apply] at h; exact (hd h.symm).elim
    | succ i =>
      apply Nat.succ_le_succ
      exact Nat.find_min' (r.reaches (r.step d)) (by rw [r.root_step, ← h, e]; rfl)
theorem bounded (d : D) : r.distance d < M := by
  have aux (i : ℕ) : i ≤ r.distance d →
      r.distance (r.step^[i] d) + i = r.distance d := by
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      rw [iterate_succ_apply']
      have := ih (by omega)
      have hn : r.root (r.step^[i] d) ≠ r.step^[i] d :=
        fun he => by have := r.distance_zero _ he; omega
      have := r.distance_step _ hn
      omega
  let f (i : Fin (r.distance d+1)) := r.step^[i.val] d
  have hinj : Injective f := by
    intro i j e
    unfold f at e
    have hi := aux i (by omega)
    have hj := aux j (by omega)
    rw [e] at hi
    exact Fin.ext (by omega)
  rw [Nat.lt_iff_add_one_le]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ (r.inj.comp hinj)
public def label (d : D) : Label M b :=
  (r.key (r.root d), ⟨r.distance d,r.bounded d⟩, r.mark (r.root d))
theorem valid (d : D) : Check (r.key d) (r.mark d) (r.label d) (r.label (r.perm d)) := by
  unfold label
  constructor
  · exact r.optimal _ _ (r.orbit_self d)
  · intro e
    have he := r.inj (show r.key (r.root d) = r.key d from e)
    exact ⟨r.distance_zero d he, congrArg _ he⟩
  · intro e
    have he : r.root d ≠ d := fun h => e (congrArg _ h)
    have hm : r.mark d = none := by_contra fun h => he (r.root_stop d h)
    exact ⟨hm, by simpa [step,hm] using r.distance_step d he⟩
  · intro hm; simp [r.root_next d hm]
theorem unique (l : D → Label M b)
    (h : ∀ d, Check (r.key d) (r.mark d) (l d) (l (r.perm d))) :
    l = r.label := by
  let s := r.label
  have hs := r.valid
  have mono (a c : D → Label M b)
      (ha : ∀ d, Check (r.key d) (r.mark d) (a d) (a (r.perm d)))
      (hc : ∀ d, Check (r.key d) (r.mark d) (c d) (c (r.perm d)))
      (d : D) : (c d).1 ≤ (a d).1 := by
    induction d using (measure (fun d => (a d).2.1.val)).wf.induction with
    | h d ih =>
      by_cases e : (a d).1 = r.key d
      · rw [e]; exact (hc d).le
      obtain ⟨m,k⟩ := (ha d).there e
      rw [← ((ha d).carry m).1, ← ((hc d).carry m).1]
      exact ih _ (show (a (r.perm d)).2.1.val < (a d).2.1.val by omega)
  have he (d : D) : (l d).1 = (r.label d).1 :=
    le_antisymm (mono s l hs h d) (mono l s h hs d)
  funext d
  induction d using (measure (fun d => (l d).2.1.val)).wf.induction with
  | h d ih =>
    refine Prod.ext (he d) ?_
    by_cases e : (l d).1 = r.key d
    · obtain ⟨k,f⟩ := (h d).here e
      obtain ⟨k',f'⟩ := (hs d).here (by rwa [← he])
      exact Prod.ext (Fin.ext (k.trans k'.symm)) (f.trans f'.symm)
    · obtain ⟨m,k⟩ := (h d).there e
      have k' := ((hs d).there (by rwa [← he])).2
      have eq := ih (r.perm d) (show (l (r.perm d)).2.1.val < (l d).2.1.val by omega)
      refine Prod.ext (Fin.ext (by rw [k,k',eq])) ?_
      rw [← ((h d).carry m).2, ← ((hs d).carry m).2, eq]
theorem at_root (d : D) : (r.label d).1 = r.key d ↔ r.root d = d :=
  r.inj.eq_iff
variable [NeZero b]
public def Ordered : Prop :=
  ∀ d i, r.mark d = some i → (r.label (r.perm d)).2.2 = some (i+1)
theorem Ordered.each {r : Runs D M b} (h : r.Ordered) (h₀ : ∃! d, r.mark d = some 0)
    (i : Fin b) : ∃! d, r.mark d = some i := by
  have := r.finite
  let := Fintype.ofFinite D
  let w (i : Fin b) (d : D) : ℕ := if r.mark d = some i then 1 else 0
  have hs (j : Fin b) : (∃! d, r.mark d = some j) ↔ ∑ d, w j d = 1 := by
    simp [w, Finset.card_eq_one, Finset.ext_iff]
    apply exists_congr
    intro d
    change (r.mark d = some j ∧ ∀ d', r.mark d' = some j → d' = d) ↔ _
    exact ⟨fun ⟨hd,hu⟩ d' => ⟨hu d', by rintro rfl; exact hd⟩,
      fun e => ⟨(e d).mpr rfl, fun d' => (e d').mp⟩⟩
  refine cycle_induction (P := fun i => ∃! d, r.mark d = some i) h₀ ?_ i
  intro j hj
  let g d := w (j+1) (r.root d)
  have he (d : D) : w (j+1) d + g (r.perm d) = w j d + g d := by
    cases e : r.mark d with
    | none => simp [g,w,e,r.root_next d e]
    | some k =>
      have next : r.mark (r.root (r.perm d)) = some (k+1) := h d k e
      simp [g,w,e,r.root_stop d (by simp [e]),next,add_comm]
  rw [hs] at hj ⊢
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => he d)
  simpa [Finset.sum_add_distrib, Equiv.sum_comp r.perm, hj] using sum
end Runs
namespace Net
variable {M b : ℕ} (n : Net V b) (r : Runs (Dart V) M b)
    (perm : r.perm = face n.g)
    (mark : ∀ d i, r.mark d = some i ↔ d = n.t i)
include mark
theorem marked (d : Dart V) : d ∈ n.boundary ↔ r.mark d ≠ none := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp [(mark (n.t i) i).mpr rfl]
  · intro h
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h
    rw [(mark _ i).mp hi]
    exact n.mem i
include perm
theorem mem_C (c : Dart V → ℚ) :
    c ∈ n.C ↔ ∀ d, c (r.root d) = c d := by
  constructor
  · intro hc
    apply r.invariant
    intro d hd
    rw [perm]
    exact hc d (by simp [n.marked r mark,hd])
  · intro hc d hd
    have : r.mark d = none := by simpa [n.marked r mark] using hd
    rw [← perm, ← hc (r.perm d), r.root_next d this, hc]
theorem finrank_C [Fintype V] :
    finrank ℚ n.C = Nat.card {d // r.root d = d} := by
  apply finrank_restrict
  constructor
  · intro c c' e
    ext d
    rw [← (n.mem_C r perm mark _).mp c.property d, ← (n.mem_C r perm mark _).mp c'.property d]
    exact congrFun e ⟨_, r.root_root _⟩
  · intro f
    let c d := f ⟨r.root d, r.root_root d⟩
    have hc : c ∈ n.C :=
      (n.mem_C r perm mark _).mpr fun d => congrArg f (Subtype.ext (r.root_root d))
    exact ⟨⟨c,hc⟩, funext fun d => congrArg f (Subtype.ext d.property)⟩
variable [NeZero b]
theorem follows_iff : (∀ c : n.C, n.Follows c.val) ↔ r.Ordered := by
  constructor
  · intro h d i hi
    obtain rfl := (mark d i).mp hi
    change r.mark (r.root _) = _
    rw [mark]
    let c (d : Dart V) : ℚ := if r.root d = n.t (i+1) then 1 else 0
    have hc : c ∈ n.C := by rw [n.mem_C r perm mark]; simp [c,r.root_root]
    have he : c (r.perm (n.t i)) = c (n.t (i+1)) := by rw [perm]; exact h ⟨c,hc⟩ i
    have k : r.root (n.t (i+1)) = n.t (i+1) :=
      r.root_stop _ ((n.marked r mark _).mp (n.mem _))
    simpa [c,k] using he
  · intro h c i
    have e : r.root (r.perm (n.t i)) = n.t (i+1) :=
      (mark _ _).mp (h _ i ((mark _ i).mpr rfl))
    rw [← perm, ← e, (n.mem_C r perm mark _).mp c.property]
theorem criterion_runs [Fintype V] :
    n.g.Disk n.boundary ↔
      (Nat.card {d // r.root d = d} + Nat.card V =
       Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d)} + 1) ∧
      r.Ordered := by
  rw [criterion, n.finrank_C r perm mark, n.follows_iff r perm mark,
    n.finrank_A r.key r.inj (fun d => r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d))]
  simp [n.marked r mark]
end Net
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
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

namespace OAI.MT
public def M10 : Prop := ∀ [OAI.NumberTheory.Transcendence.Compiler.Principle], OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple
end OAI.MT
namespace OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.MT.M10
def H2 : Prop := OAI.MT.M1 → OAI.MT.M2 → OAI.MT.M3 → OAI.MT.M4 → OAI.MT.M5 → OAI.MT.M6 → OAI.MT.M7 → OAI.MT.M8 → OAI.MT.M9 → OAI.MT.M10 → ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)
theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 h1
end OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
