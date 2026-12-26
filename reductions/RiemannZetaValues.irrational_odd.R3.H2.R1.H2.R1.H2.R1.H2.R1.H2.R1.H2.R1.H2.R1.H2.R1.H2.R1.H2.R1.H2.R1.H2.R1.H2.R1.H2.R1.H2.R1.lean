import OMAReductions.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
namespace Square
open WireGeometry Diagonal Crossing Filter
public abbrev S := Fin 4
public abbrev pair (a b c d : S) (w : ℕ) :=
  (Raw.edge a b (Label w)).prod (Raw.edge c d (Label w))
public abbrev cross := pair 0 2 1 3
public abbrev horiz := pair 0 1 2 3
public abbrev vert := pair 1 2 0 3
lemma pair_allowed {a b c d w} :
    (pair a b c d w).obj.Allowed .mod :=
  (Raw.edge_allowed _ _).mul (Raw.edge_allowed _ _)
lemma pair_pow {a b c d w} : (pair a b c d 1).obj ^ w = (pair a b c d w).obj := by
  have e : (Fin w → Label 1) ≃ Label w :=
    Fintype.equivOfCardEq (by simp [Label])
  simp only [pair, Raw.prod_obj, mul_pow, Raw.edge_pow, Raw.edge_equiv _ _ e]
lemma pair_price {v} (hv : IsPrice Tx v) (a b c d : S) :
    v (ray .mod (pair a b c d 1).obj) = distOf v a b + distOf v c d := by
  rw [pair, Raw.prod_obj, ray_mul (Raw.edge_allowed _ _) (Raw.edge_allowed _ _), hv.mul]
  rfl
public def sides : Basket S .mod Bool where
  letter := fun
    | false => (horiz 1).obj
    | true => (vert 1).obj
  allowed := by rintro (_|_) <;> exact pair_allowed
  weight _ := 1
  pos _ := one_pos
public abbrev boundary (u v) := (horiz u).prod (vert v)
lemma boundary_of_mem {w x} (h : x ∈ sides.traj.atN w) :
    ∃ u v, u + v ≤ w ∧ x = (boundary u v).obj := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨p false, p true, ?_, ?_⟩
  · simp [Basket.cost, sides] at hp
    rw [add_comm]
    exact_mod_cast hp
  · rw [Basket.pack, Fintype.prod_bool, mul_comm]
    exact congrArg₂ (· * ·) pair_pow pair_pow
lemma tx [PriceGeometry]
    (h : ∀ v : Traj S .mod → ℝ, IsPrice Tx v → ¬ NonTree (distOf v)) :
    Tx (ray .mod (cross 1).obj) sides.traj := by
  refine (stable_ray pair_allowed).compare sides.stable (fun v hv => ?_)
  have hx : distOf v 0 2 + distOf v 1 3 ≤
      max (distOf v 0 1 + distOf v 2 3) (distOf v 0 3 + distOf v 2 1) :=
    le_of_not_gt fun g => h v hv ⟨_, _, _, _, g⟩
  rw [pair_price hv]
  rw [hv.wireLaws.comm 2 1, add_comm (distOf v 0 3),
    ← pair_price hv 0 1, ← pair_price hv 1 2] at hx
  have g (i) := sides.price_letter_le hv i
  have he (i) : sides.weight i = 1 := rfl
  simp only [he, one_mul] at g
  exact hx.trans (max_le (g false) (g true))
public def entry (z : GaussianInt) : Bool → Bool → ℤ
  | false, false => z.re
  | false, true => -z.im
  | true, false => z.im
  | true, true => z.re
lemma entry_mul (z w : GaussianInt) (i j : Bool) :
    entry (z * w) i j = ∑ b, entry z i b * entry w b j := by
  rw [Fintype.sum_bool]
  cases i <;> cases j <;> simp only [entry, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
public abbrev Path := Bool × Bool × Bool
public def entryProd (a b c d : GaussianInt) (p : Path) : ℤ :=
  entry a false p.1 * entry b p.1 p.2.1 * entry c p.2.1 p.2.2 * entry d p.2.2 false
lemma re_prod (a b c d : GaussianInt) :
    (a * b * c * d).re = ∑ p, entryProd a b c d p := by
  change entry (a * b * c * d) false false = _
  simp only [mul_assoc, entry_mul, Fintype.sum_prod_type, Finset.mul_sum, entryProd]
lemma entry_le {z : GaussianInt} {k : ℕ} (h : ‖GaussianInt.toComplex z‖ ≤ B k) (i j : Bool) :
    |entry z i j| ≤ 2 ^ k := by
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  rw [GaussianInt.re_toComplex, B] at hr
  rw [GaussianInt.im_toComplex, B] at hi
  cases i <;> cases j <;> simp only [entry, abs_neg] <;>
    [exact_mod_cast hr; exact_mod_cast hi; exact_mod_cast hi; exact_mod_cast hr]
lemma scaled_re {a b c d : GaussianInt} {a' b' c' d' : ℂ} {k : ℕ}
    (ha : 2 ^ k * a' = GaussianInt.toComplex a) (hb : 2 ^ k * b' = GaussianInt.toComplex b)
    (hc : 2 ^ k * c' = GaussianInt.toComplex c) (hd : 2 ^ k * d' = GaussianInt.toComplex d) :
    (a'*b'*c'*d').re = ∑ p, (2:ℝ) ^ (-((k * 4 : ℕ):ℤ)) * (entryProd a b c d p : ℝ) := by
  have eq : ((2 ^ (k * 4):ℝ):ℂ) * (a'*b'*c'*d') = GaussianInt.toComplex (a * b * c * d) := by
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_ofNat,
      map_mul, map_mul, map_mul, ← ha, ← hb, ← hc, ← hd]
    ring
  have h := congrArg Complex.re eq
  rw [Complex.re_ofReal_mul, GaussianInt.re_toComplex, re_prod, Int.cast_sum] at h
  rw [← Finset.mul_sum, ← h, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (by positivity)]
variable {u v w : ℕ}
public abbrev diag (i j : Label u) (a b : Label v) : (boundary u v).X :=
  (((i, i), (j, j)), ((a, a), (b, b)))
public abbrev same (x : Label w) : (cross w).X := ((x, x), (x, x))
lemma diag_sum (g : (boundary u v).X → ℂ) :
    ∑ y, (boundary u v).val y * g y =
      ∑ i, ∑ j, ∑ a, ∑ b, g (diag i j a b) := by
  change ∑ y, (wire _ ℂ y.1.1 * wire _ ℂ y.1.2 *
    (wire _ ℂ y.2.1 * wire _ ℂ y.2.2)) * g y = _
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  simp [wire, diag]
public def amount (t : Term w) (x : (cross w).X) : ℝ :=
  (2:ℝ) ^ t.e * (t.contract x.1.1 x.2.1 x.1.2 x.2.2 : ℝ)
lemma real_tables (g : S → ((boundary u v).X × (cross w).X) → ℂ)
    (hg : ∀ s, ((boundary u v).lay.prod (cross w).lay).At s (g s))
    (hwidth : u + v ≤ w) {k C : ℕ} (hk : k * 4 ≤ C * w)
    (hd : ∀ s x, Dyadic k (g s x)) (hb : ∀ s x, ‖g s x‖ ≤ B k) :
    ∃ t : Path → Term w, (∀ p, (t p).Small C) ∧
      ∀ x, (∑ y, (boundary u v).val y * ∏ s, g s (y, x)).re = ∑ p, amount (t p) x := by
  choose z hz using hd
  let T (s : S) (r r' : Bool) : Table w u v := fun x i a =>
    entry (z s (diag i i a a, same x)) r r'
  have ht s r r' x i a : |T s r r' x i a| ≤ 2 ^ (C * w) := by
    refine entry_le ?_ _ _
    rw [← hz, norm_mul, norm_pow, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (hb _ _) (B_nn k)).trans ?_
    exact le_trans (B_add k k).symm.le (B_mono (by omega))
  refine ⟨(fun p => ⟨u, v, hwidth, T 0 false p.1, T 1 p.1 p.2.1, T 2 p.2.1 p.2.2,
    T 3 p.2.2 false, -((k * 4 : ℕ):ℤ)⟩), fun p => ⟨?_, ht _ _ _, ht _ _ _, ht _ _ _, ht _ _ _⟩, ?_⟩
  · change |-((k * 4 : ℕ):ℤ)| ≤ _
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast hk
  intro x
  rw [diag_sum]
  simp only [Complex.re_sum, Fin.prod_univ_four, amount, Term.contract,
    Int.cast_sum, Finset.mul_sum]
  symm
  change ∑ p : Path, ∑ i, ∑ j, ∑ a, ∑ b,
    (2:ℝ) ^ (-((k * 4 : ℕ):ℤ)) * ((entryProd (z 0 (diag i i b b, same x.1.1))
      (z 1 (diag i i a a, same x.2.1)) (z 2 (diag j j a a, same x.1.2))
      (z 3 (diag j j b b, same x.2.2)) p : ℤ):ℝ) = _
  iterate 4
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
  refine (scaled_re ?_ ?_ ?_ ?_).symm
  all_goals
    rw [← hz]
    refine congrArg _ (hg _ _ _ ?_)
    simp +decide [diag, same, cross, boundary, horiz, vert, pair, Raw.edge, Raw.prod, Raw.of,
      Layout.wire]
lemma tables_of_piece {k C : ℕ} {G : (cross w).X → ℂ}
    (hk : 1 ≤ k) (hc : (roundCost S * k) * 4 ≤ C * w)
    (hb : ∀ x ∈ sides.traj.atN w, x.Bounded k)
    (hg : Avail (sides.traj.atN w) (cross w).lay k G) :
    ∃ (F : (cross w).X → ℂ) (t : Path → Term w), (∀ p, (t p).Small C) ∧
      (∀ x, Close .mod k (G x) (F x)) ∧
      (∀ x, (F x).re = ∑ p, amount (t p) x) := by
  obtain ⟨r, hr, hg⟩ := hg
  obtain ⟨u, v, hwidth, eq⟩ := boundary_of_mem hr
  have hbk : (boundary u v).Bounded k :=
    Obj.bounded_obj.mp (hb _ (eq ▸ hr))
  obtain ⟨g, ha, hd, hb', he⟩ := (hg.source eq).round_factors hk hbk
  obtain ⟨t, ht, ht'⟩ := real_tables g ha hwidth hc hd hb'
  exact ⟨_, t, ht, he, ht'⟩
lemma close_real {x y : ℂ} {p : ℕ} (h : Close .mod p x y) :
    ∃ z : ℤ, |x.re-y.re - 2 ^ p * z| ≤ (B p)⁻¹ := by
  obtain ⟨a, ha⟩ := h
  have g := (Complex.abs_re_le_norm _).trans ha
  rw [Complex.sub_re, Complex.sub_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, GaussianInt.re_toComplex] at g
  exact ⟨_, g⟩
lemma crossingRule (htx : Tx (ray .mod (cross 1).obj) sides.traj) : CrossingRule := by
  intro A D hD
  obtain ⟨L, hL⟩ := htx (A + 1) (D * 2) (by omega)
  obtain ⟨M, hM⟩ := sides.traj.bound
  let K := L + M + (A + 2)
  let C := 4 * (roundCost S * K)
  refine ⟨C, ?_⟩
  filter_upwards [hL, hM, eventually_ge_atTop (6 * D)] with w hL hM hw
  have hk : A * w + 1 + w / (D * 2) ≤ K * w := by
    unfold K
    rw [add_mul, add_mul A]
    have := Nat.div_le_self w (D * 2)
    omega
  have hc : (roundCost S * (K * w)) * 4 ≤ C * w := by
    unfold C
    rw [mul_comm, mul_assoc, mul_assoc]
  have hb : ∀ x ∈ sides.traj.atN w, x.Bounded (K * w) := fun x hx =>
    (hM x hx).mono (Nat.mul_le_mul_right _ (by unfold K; omega))
  have g := hL (cross w) (by unfold cross; rw [ray_atN pair_allowed, pair_pow]; exact Set.mem_singleton _)
  obtain ⟨I, _, G, hI, hG, he⟩ := g.mono (q := A * w + 1) (by rw [add_mul]; omega)
    le_rfl (Nat.mul_le_mul_right w (show L ≤ K by unfold K; omega))
  have hk1 : 1 ≤ K * w := Nat.mul_pos (by unfold K; omega) (by omega)
  choose F t hs hGF hF using fun i => tables_of_piece hk1 hc hb (hG i)
  let e := (Fintype.equivFin (I × Path)).symm
  refine ⟨_, (fun j => t (e j).1 (e j).2), ?_, (fun _ => hs _ _), ?_⟩
  · rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, show Fintype.card Path = 2 ^ 3 by simp [Path]]
    refine (Nat.mul_le_mul_right _ hI).trans ?_
    rw [← pow_add, ← Nat.div_div_eq_div_mul]
    have := (Nat.le_div_iff_mul_le hD).mpr hw
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro x₁ x₂ x₃ x₄
    let x : (cross w).X := ((x₁, x₃), (x₂, x₄))
    have heq : ((cross w).val x).re = if x₁=x₃ ∧ x₂=x₄ then 1 else 0 := by
      change (wire _ ℂ x.1 * wire _ ℂ x.2).re = _
      by_cases h₁ : x₁=x₃ <;> by_cases h₂ : x₂=x₄ <;> simp [wire, x, h₁, h₂]
    have h := close_real ((he x).trans (.sum hI (fun i => (hGF i x).mono hk)))
    have he' : ∑ j, amount (t (e j).1 (e j).2) x = (∑ i, F i x).re := by
      rw [e.sum_comp (fun y => amount (t y.1 y.2) x), Fintype.sum_prod_type,
        Complex.re_sum]
      simp_rw [hF]
    rw [heq, ← he'] at h
    exact h
lemma nonTree [PriceGeometry] [NoCrossing] :
    ∃ d : Distance S, (wireFamily .mod).good d ∧ NonTree d := by
  by_contra! h
  exact NoCrossing.impossible (crossingRule (tx (fun v hv => h _ ⟨v, hv, rfl⟩)))
end Square
open WireGeometry Diagonal
theorem assemblyStepBlock [PriceGeometry] [MetricResults] [NoCrossing] :
    BlockObstruction := by
  obtain ⟨d, hd, hnt⟩ := Square.nonTree
  exact obstruction fun _ _ _ p => MetricResults.plane _ hd hnt p
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Compound ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CauchyBinet
open Matrix Polynomial
variable {R m n : Type*} [CommRing R]
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem coeff_det_one_add_X_smul_card (M : Matrix n n R) :
    (Matrix.det (1 + (X : R[X]) • M.map C)).coeff (Fintype.card n) = M.det := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have hsets : (Finset.univ : Finset n).powersetCard (Fintype.card n) =
      {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    exact Finset.card_eq_iff_eq_univ s
  rw [hsets, Finset.sum_singleton]
  let e : (Finset.univ : Finset n) ≃ n :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Matrix.det_submatrix_equiv_self e M
theorem det_one_add_X_mul_comm (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (1 + (X : R[X]) • (A * B).map C) =
      Matrix.det (1 + (X : R[X]) • (B * A).map C) := by
  simpa only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul] using
    Matrix.det_one_add_mul_comm ((X : R[X]) • A.map C) (B.map C)
theorem det_mul_eq_sum_principal_minors (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (A * B) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card n),
        Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := by
  rw [← coeff_det_one_add_X_smul_card (A * B), det_one_add_X_mul_comm A B,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
end OAI.NumberTheory.Transcendence.CauchyBinet
section
open Set (powersetCard)
variable {m n p R S : Type*} {k l : ℕ}
namespace OAI.NumberTheory.Transcendence
public def enumSubEquiv (I : powersetCard m k) : Fin k ≃ (I.val : Finset m) :=
  Fintype.equivOfCardEq (by simp)
public def enumSub (I : powersetCard m k) : Fin k ↪ m :=
  (enumSubEquiv I).toEmbedding.trans (Function.Embedding.subtype _)
@[simp]
theorem coe_enumSubEquiv (I : powersetCard m k) (i : Fin k) :
    (enumSubEquiv I i : m) = enumSub I i :=
  rfl
theorem enumSub_mem (I : powersetCard m k) (i : Fin k) :
    enumSub I i ∈ I :=
  (enumSubEquiv I i).property
@[simp]
theorem range_enumSub (I : powersetCard m k) : Set.range (enumSub I) = I := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact enumSub_mem I i
  · intro hx
    refine ⟨(enumSubEquiv I).symm ⟨x, hx⟩, ?_⟩
    rw [← coe_enumSubEquiv, Equiv.apply_symm_apply]
theorem prod_enumSub {M : Type*} [CommMonoid M] (I : powersetCard m k) (f : m → M) :
    ∏ i, f (enumSub I i) = ∏ x ∈ I.val, f x := by
  exact ((enumSubEquiv I).prod_comp (fun x => f x.val)).trans (Finset.prod_coe_sort _ _)
theorem sum_enumSub {M : Type*} [AddCommMonoid M] (I : powersetCard m k) (f : m → M) :
    ∑ i, f (enumSub I i) = ∑ x ∈ I.val, f x :=
  ((enumSubEquiv I).sum_comp (fun x => f x.val)).trans (Finset.sum_coe_sort _ _)
end OAI.NumberTheory.Transcendence
namespace Matrix
open OAI.NumberTheory.Transcendence
variable [CommRing R]
theorem cauchyBinet [Fintype m] (A : Matrix (Fin k) m R) (B : Matrix m (Fin k) R) :
    (A * B).det = ∑ I : powersetCard m k,
      (A.submatrix id (enumSub I)).det * (B.submatrix (enumSub I) id).det := by
  classical
  rw [CauchyBinet.det_mul_eq_sum_principal_minors, Fintype.card_fin]
  symm
  refine Finset.sum_bij (fun I _ => I.val) (by simp)
    (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro s hs
    exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  · intro I _
    rw [mul_comm, ← det_mul,
      ← det_submatrix_equiv_self (enumSubEquiv I) ((B * A).submatrix _ _)]
    rfl
public def compound (k : ℕ) (A : Matrix m n R) :
    Matrix (powersetCard m k) (powersetCard n k) R :=
  .of fun I J => (A.submatrix (enumSub I) (enumSub J)).det
theorem compound_apply (A : Matrix m n R)
    (I : powersetCard m k) (J : powersetCard n k) :
    A.compound k I J = (A.submatrix (enumSub I) (enumSub J)).det :=
  rfl
theorem compound_mul [Fintype n] (k : ℕ) (A : Matrix m n R) (B : Matrix n p R) :
    (A * B).compound k = A.compound k * B.compound k := by
  ext I J
  exact cauchyBinet (A.submatrix (enumSub I) id) (B.submatrix id (enumSub J))
theorem compound_transpose (k : ℕ) (A : Matrix m n R) :
    A.transpose.compound k = (A.compound k).transpose := by
  ext I J
  exact det_transpose _
theorem compound_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (k : ℕ) (A : Matrix m n R) (f : F) :
    (A.map f).compound k = (A.compound k).map f := by
  ext I J
  exact ((f : R →+* S).map_det (A.submatrix _ _)).symm
theorem compound_diagonal [DecidableEq m] (k : ℕ) (d : m → R) :
    (diagonal d).compound k =
      diagonal (fun I => ∏ x ∈ I.val, d x) := by
  ext I J
  rw [compound_apply]
  by_cases h : I = J
  · subst J
    rw [diagonal_apply_eq, submatrix_diagonal d _ (enumSub I).injective, det_diagonal]
    exact prod_enumSub I d
  · rw [diagonal_apply_ne _ h]
    obtain ⟨x, hx, hx'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne I J).mp h
    obtain ⟨i, rfl⟩ : x ∈ Set.range (enumSub I) := range_enumSub I ▸ hx
    apply det_eq_zero_of_row_eq_zero i
    intro j
    exact diagonal_apply_ne _ (fun he => hx' (he.symm ▸ enumSub_mem J j))
@[simp]
theorem compound_one [DecidableEq m] (k : ℕ) :
    (1 : Matrix m m R).compound k = 1 := by
  simpa using compound_diagonal k (1 : m → R)
section square
variable [DecidableEq m] [Fintype m] {A : Matrix m m R}
theorem compound_isUnit (k : ℕ) (hA : IsUnit A) : IsUnit (A.compound k) := by
  apply IsUnit.of_mul_eq_one (A⁻¹.compound k)
  rw [← compound_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA), compound_one]
theorem compound_isUnit_det (k : ℕ) (hA : IsUnit A.det) : IsUnit (A.compound k).det :=
  (isUnit_iff_isUnit_det _).mp (compound_isUnit k ((isUnit_iff_isUnit_det _).mpr hA))
theorem compound_inv (k : ℕ) (hA : IsUnit A.det) :
    (A⁻¹).compound k = (A.compound k)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← compound_mul, mul_nonsing_inv _ hA, compound_one]
end square
theorem jacobi_blocks [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    (A B : Matrix (m ⊕ n) (m ⊕ n) R) (h : A * B = 1) :
    A.det * B.toBlocks₁₁.det = A.toBlocks₂₂.det := by
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B,
    fromBlocks_multiply, ← fromBlocks_one] at h
  have eq :
      A * fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ (1 : Matrix n n R) =
        fromBlocks (1 : Matrix m m R) A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks A, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add]
    congr 1
    · exact congrArg toBlocks₁₁ h
    · exact congrArg toBlocks₂₁ h
  apply_fun det at eq
  simpa only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one, one_mul]
    using eq
section Jacobi
variable [DecidableEq m] [Fintype m] (h : l + k = Fintype.card m)
public def _root_.OAI.NumberTheory.Transcendence.enumSubCompl (h : l + k = Fintype.card m)
    (I : powersetCard m k) : (Fin k ⊕ Fin l) ≃ m :=
  (Equiv.sumCongr (enumSubEquiv I)
      ((enumSubEquiv (Set.powersetCard.compl h I)).trans
        (Equiv.subtypeEquivRight fun _ => Set.powersetCard.mem_compl))).trans
    (Equiv.sumCompl (fun x => x ∈ I.val))
theorem det_submatrix_equivs [DecidableEq n] [Fintype n] (r c : n ≃ m)
    (A : Matrix m m R) :
    (A.submatrix r c).det = (Equiv.Perm.sign (c.symm.trans r) : ℤ) * A.det := by
  rw [← det_permute, ← det_submatrix_equiv_self c (A.submatrix _ id)]
  congr 1
  ext
  simp
theorem compound_inv_apply {A : Matrix m m R} (hA : IsUnit A.det)
    (I J : powersetCard m k) :
    (Equiv.Perm.sign ((enumSubCompl h I).symm.trans (enumSubCompl h J)) : ℤ) * A.det *
        (A⁻¹).compound k I J =
      A.compound l (Set.powersetCard.compl h J) (Set.powersetCard.compl h I) := by
  rw [← det_submatrix_equivs]
  exact jacobi_blocks _ ((A⁻¹).submatrix (enumSubCompl h I) (enumSubCompl h J)) (by
    rw [submatrix_mul_equiv, mul_nonsing_inv A hA, submatrix_one _ (enumSubCompl h J).injective])
end Jacobi
theorem det_mul_expand_cols [Fintype n] [DecidableEq m] [Fintype m]
    (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ x : m → n, (A.submatrix id x).det * ∏ i, B (x i) i := by
  simp only [det_apply', mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul, submatrix_apply, id_eq, mul_assoc]
  rw [Finset.sum_comm]
section exteriorQuot
public def exteriorQuot (m : Type*) (k : ℕ) (R : Type*) [DecidableEq m] [CommRing R] :
    Matrix (powersetCard m k) (Fin k → m) R :=
  .of fun I x => ((1 : Matrix m m R).submatrix (enumSub I) x).det
variable [DecidableEq m]
theorem exteriorQuot_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) :
    (exteriorQuot m k R).map f = exteriorQuot m k S := by
  ext I x
  have e : (1 : Matrix m m R).map f = 1 :=
    Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)
  simp only [exteriorQuot, map_apply, of_apply]
  rw [← e]
  exact (f : R →+* S).map_det _
variable [Fintype m]
theorem exteriorQuot_right_inv :
    ∃ Q : Matrix (Fin k → m) (powersetCard m k) R, exteriorQuot m k R * Q = 1 := by
  refine ⟨(1 : Matrix (Fin k → m) (Fin k → m) R).submatrix (Equiv.refl _) (fun I => enumSub I), ?_⟩
  rw [Matrix.mul_submatrix_one]
  exact compound_one k
theorem exteriorQuot_surjective : Function.Surjective (exteriorQuot m k R).mulVec := by
  obtain ⟨Q, h⟩ := exteriorQuot_right_inv (m := m) (k := k) (R := R)
  exact fun x => ⟨Q.mulVec x, by rw [mulVec_mulVec, h, one_mulVec]⟩
theorem compound_times_exteriorQuot [Fintype n] [DecidableEq n] (k : ℕ) (A : Matrix m n R) :
    A.compound k * exteriorQuot n k R =
      exteriorQuot m k R * of (fun x y => ∏ i, A (x i) (y i)) := by
  ext I y
  calc
    _ = ((A * (1 : Matrix n n R)).submatrix (enumSub I) y).det :=
      (cauchyBinet (A.submatrix (enumSub I) id) ((1 : Matrix n n R).submatrix id y)).symm
    _ = (((1 : Matrix m m R) * A).submatrix (enumSub I) y).det := by rw [Matrix.mul_one, Matrix.one_mul]
    _ = _ := det_mul_expand_cols ((1 : Matrix m m R).submatrix (enumSub I) id) (A.submatrix id y)
end exteriorQuot
theorem compound_weight_eq {W : Type*} [AddCommMonoid W]
    {w : m → W} {v : n → W} {A : Matrix m n R}
    (h : ∀ i j, A i j ≠ 0 → w i = v j)
    (I : powersetCard m k) (J : powersetCard n k) (hne : A.compound k I J ≠ 0) :
    ∑ x ∈ I.val, w x = ∑ y ∈ J.val, v y := by
  rw [compound_apply, det_apply'] at hne
  obtain ⟨σ, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [← sum_enumSub I, ← sum_enumSub J, ← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro i hi
  apply h
  intro he
  apply hs
  rw [Finset.prod_eq_zero hi he, mul_zero]
end Matrix
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion ===
section
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
namespace Fermion
open Finset
public abbrev State := Finset ℕ
public def weight (S : State) : ℕ := ∑ i ∈ S, (2*i + 1)
theorem mode_lt_weight {S : State} {i : ℕ} (hi : i ∈ S) : i < weight S := by
  have h := Finset.single_le_sum (f := fun j : ℕ ↦ 2*j+1) (fun _ _ ↦ Nat.zero_le _) hi
  unfold weight
  omega
theorem card_le_weight (S : State) : S.card ≤ weight S := by
  simpa only [weight, sum_const, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := S) (f := fun _ : ℕ ↦ 1) (g := fun j ↦ 2*j+1)
      (fun i _ ↦ by omega)
public def states (B : ℤ) : Finset State := ((range B.toNat).powerset).filter (fun S ↦ (weight S : ℤ) ≤ B)
@[simp] theorem mem_states {S : State} {B : ℤ} : S ∈ states B ↔ (weight S : ℤ) ≤ B := by
  simp only [states, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h i hi
  apply mem_range.mpr
  exact (mode_lt_weight hi).trans_le (by omega)
public abbrev Label (H : ℕ) := ↥((states H).erase ∅)
@[simp] theorem empty_mem_states_nat (H : ℕ) : ∅ ∈ states (H : ℤ) := by
  simp [weight]
theorem label_nonempty {H : ℕ} (i : Label H) : i.val.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase i.property)
theorem label_weight_le {H : ℕ} (i : Label H) : weight i.val ≤ H := by
  have h := mem_states.mp (Finset.mem_of_mem_erase i.property)
  exact_mod_cast h
theorem card_label (H : ℕ) : Fintype.card (Label H) = (states H).card - 1 := by
  simp [Label, Finset.card_erase_of_mem (empty_mem_states_nat H)]
end Fermion
end
section
noncomputable section
namespace Fermion
open Finset
open scoped BigOperators Classical
public abbrev ModeMatrix := State → ℤ → State → State → ℤ
public def order (w v : ℕ) := (w+v)/2 - 1
public def multiplier (L a : ℕ) : ℤ := (-1)^a * (L.choose a : ℤ)
public abbrev PlusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H+2*s))
public abbrev MinusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H-2*s))
public def CoefficientIdentity (C : State → State → ℤ) (Y : ModeMatrix) : Prop :=
  ∀ (H E : ℕ) (s : ℤ) (i j : Label H) (_ : i.val.card = j.val.card)
    (α β : ↥(states (E : ℤ))),
    let L := order (weight i.val) (weight j.val)
    C i.val j.val * (if α = β then 1 else 0) =
      ∑ a : Fin (H+1), multiplier L a *
        ((∑ k : PlusStates H E s,
            Y i.val (-s-1-L+a) α.val k.val * Y j.val (s-a) k.val β.val) -
          (-1)^(i.val.card*j.val.card) * ∑ k : MinusStates H E s,
            Y j.val (s-a) α.val k.val * Y i.val (-s-1-L+a) k.val β.val)
public structure Factors (I A P M : Type*) where
  plusLeft : I → A → P → ℤ
  plusRight : I → A → P → ℤ
  minusLeft : I → A → M → ℤ
  minusRight : I → A → M → ℤ
public def Factors.entry {I A P M : Type*} [Fintype P] [Fintype M] (F : Factors I A P M)
    (i j : I) (α β : A) : ℤ :=
  (∑ k, F.plusLeft i α k * F.plusRight j β k) +
    ∑ k, F.minusLeft i β k * F.minusRight j α k
public abbrev BlockTag (H : ℕ) := Fin (H+1) × Fin (H+1)
private def tag {H : ℕ} (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le ((card_le_weight j.val).trans (label_weight_le j))⟩,
   ⟨weight j.val, Nat.lt_succ_of_le (label_weight_le j)⟩)
public abbrev Channel (H : ℕ) (K : Type*) := BlockTag H × (Fin (H+1) × K)
theorem card_channel (H : ℕ) (K : Type*) [Fintype K] :
    Fintype.card (Channel H K) = (H+1)^3 * Fintype.card K := by
  simp only [Channel, BlockTag, Fintype.card_prod, Fintype.card_fin]
  ring
private def split (Y : ModeMatrix) (H E : ℕ) (s : ℤ) :
    Factors (Label H) ↥(states (E : ℤ))
      (Channel H (PlusStates H E s)) (Channel H (MinusStates H E s)) where
  plusLeft i α k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      multiplier L k.2.1 * Y i.val (-s-1-L+k.2.1) α.val k.2.2.val else 0
  plusRight j β k :=
    if k.1 = tag j then Y j.val (s-k.2.1) k.2.2.val β.val else 0
  minusLeft i β k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      -multiplier L k.2.1 * (-1)^(i.val.card*k.1.1.val) *
        Y i.val (-s-1-L+k.2.1) k.2.2.val β.val else 0
  minusRight j α k :=
    if k.1 = tag j then Y j.val (s-k.2.1) α.val k.2.2.val else 0
private theorem split_entry {C : State → State → ℤ} {Y : ModeMatrix}
    (h : CoefficientIdentity C Y)
    (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    {H E : ℕ} {s : ℤ} (i j : Label H) (α β : ↥(states (E : ℤ))) :
    (split Y H E s).entry i j α β = C i.val j.val * (if α = β then 1 else 0) := by
  unfold Factors.entry split
  dsimp only
  conv_lhs => simp only [Channel, mul_ite, mul_zero, Fintype.sum_prod_type, Prod.ext_iff, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, tag]
  by_cases he : i.val.card = j.val.card
  · simp only [if_pos he]
    rw [h H E s i j he α β, ← sum_add_distrib]
    refine sum_congr rfl (fun a _ ↦ ?_)
    simp only [mul_sub, mul_sum]
    congr 1
    · exact sum_congr rfl (fun _ _ ↦ by ring)
    · rw [← Finset.sum_neg_distrib]
      exact sum_congr rfl (fun _ _ ↦ by ring)
  · simp [he, hzero i.val j.val he]
public def Factors.rowMap {I A P M : Type*} [Fintype I] (F : Factors I A P M) (B : Matrix I I ℤ) :
    Factors I A P M where
  plusLeft i α k := ∑ l, B i l * F.plusLeft l α k
  plusRight := F.plusRight
  minusLeft i β k := ∑ l, B i l * F.minusLeft l β k
  minusRight := F.minusRight
theorem Factors.rowMap_entry {I A P M : Type*} [Fintype I] [Fintype P] [Fintype M]
    (F : Factors I A P M) (B : Matrix I I ℤ) (i j : I) (α β : A) :
    (F.rowMap B).entry i j α β = ∑ l, B i l * F.entry l j α β := by
  simp only [Factors.rowMap, Factors.entry, sum_mul, mul_add, mul_sum, mul_assoc, sum_add_distrib]
  congr 1 <;> rw [sum_comm]
theorem exists_integral_factors {C : State → State → ℤ} {Y : ModeMatrix}
    (h : CoefficientIdentity C Y)
    (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    (H E : ℕ) (s : ℤ) (B : Matrix (Label H) (Label H) ℤ)
    (hB : B * (Matrix.of fun i j : Label H ↦ C i.val j.val) = 1) :
    ∃ F : Factors (Label H) ↥(states (E : ℤ)) (Channel H (PlusStates H E s))
      (Channel H (MinusStates H E s)),
      ∀ i j α β, F.entry i j α β = if i=j ∧ α=β then 1 else 0 := by
  refine ⟨(split Y H E s).rowMap B, fun i j α β ↦ ?_⟩
  rw [Factors.rowMap_entry]
  simp_rw [split_entry h hzero, ← mul_assoc]
  rw [← sum_mul]
  change ((B * (Matrix.of fun i j : Label H ↦ C i.val j.val)) i j) * _ = _
  rw [hB, Matrix.one_apply]
  split_ifs <;> simp_all
end Fermion
end
end
section
namespace Fermion
open Matrix Finset
public noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I J : Finset ℕ) : ℤ :=
  if h : J.card = I.card then
    (Matrix.of fun i j : Fin I.card ↦ f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det
  else 0
public noncomputable def pascalMinor := stateMinor (fun i j ↦ (i.choose j : ℤ))
public def pairingSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card.choose 2 + ∑ i ∈ I, i)
public noncomputable def pairing (I J : Finset ℕ) : ℤ :=
  pairingSign I * stateMinor (fun i j ↦ ((i+j).choose i : ℤ)) I J
theorem pascal_gram_entry {N i j : ℕ} (hi : i < N) :
    (∑ k ∈ range N, (i.choose k : ℤ) * (j.choose k : ℤ)) = ((i + j).choose i : ℤ) := by
  have hN : (∑ k ∈ range N, i.choose k * j.choose k) =
      ∑ k ∈ range (i+1), i.choose k * j.choose k := by
    symm
    apply sum_subset_zero_on_sdiff (range_mono hi) <;> simp_all [Nat.choose_eq_zero_of_lt]
  exact_mod_cast hN.trans (by
    rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (mem_range_succ_iff.mp hk), mul_comm])
end Fermion
end
section
namespace Fermion
open Finset Matrix
private theorem principal {k : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix (Fin k) m ℤ) (B : Matrix m (Fin k) ℤ) :
    Matrix.det (A * B) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard k,
        Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := by
  rw [Matrix.cauchyBinet]
  refine Finset.sum_bij (fun I _ => I.val) (by simp)
    (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro s hs
    exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  · intro I _
    rw [mul_comm, ← det_mul,
      ← det_submatrix_equiv_self (enumSubEquiv I) ((B * A).submatrix _ _)]
    rfl
private theorem stateMinor_of_card (f : ℕ → ℕ → ℤ) {I J : Finset ℕ} {k : ℕ}
    (hI : I.card = k) (hJ : J.card = k) :
    stateMinor f I J =
      (Matrix.of fun i j : Fin k ↦ f (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ j)).det := by
  subst k
  rw [stateMinor, dif_pos hJ]
private theorem sum_powersetCard_fin_val {M : Type*} [AddCommMonoid M] (N k : ℕ)
    (F : Finset ℕ → M) :
    ∑ S ∈ (univ : Finset (Fin N)).powersetCard k, F (S.map Fin.valEmbedding) =
      ∑ S ∈ (range N).powersetCard k, F S := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, sum_map]
  rfl
private theorem orderEmb_map_val {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k)
    (i : Fin k) :
    (S.orderEmbOfFin hS i : ℕ) =
      (S.map Fin.valEmbedding).orderEmbOfFin ((card_map _).trans hS) i := by
  apply congrFun (orderEmbOfFin_unique _ _ (Fin.val_strictMono.comp (S.orderEmbOfFin hS).strictMono))
  intro j
  exact mem_map.mpr ⟨_, S.orderEmbOfFin_mem hS j, rfl⟩
theorem pascal_gram_minor {N : ℕ} {I J : Finset ℕ} (hI : I ⊆ range N) :
    stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J =
      ∑ S ∈ (range N).powerset, pascalMinor I S * pascalMinor J S := by
  classical
  by_cases hJ : J.card = I.card
  · let A : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun i k ↦ ((I.orderEmbOfFin rfl i).choose k : ℤ)
    let B : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun j k ↦ ((J.orderEmbOfFin hJ j).choose k : ℤ)
    have hgram : stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J = (A * B.transpose).det := by
      rw [stateMinor_of_card _ rfl hJ]
      congr 1
      ext i j
      change _ = ∑ k : Fin N, _
      exact ((Fin.sum_univ_eq_sum_range _ _).trans <|
        pascal_gram_entry (j := J.orderEmbOfFin hJ j) (mem_range.mp (hI (I.orderEmbOfFin_mem rfl i)))).symm
    rw [hgram, principal]
    let F := fun S ↦ pascalMinor I S * pascalMinor J S
    calc
      _ = ∑ S ∈ (univ : Finset (Fin N)).powersetCard I.card, F (S.map Fin.valEmbedding) := by
        apply sum_congr rfl
        intro S hS
        have hc := (mem_powersetCard.mp hS).2
        let e := (S.orderIsoOfFin hc).toEquiv
        let col := fun i : Fin I.card ↦ S.orderEmbOfFin hc i
        have hA : (A.submatrix id col).det = pascalMinor I (S.map Fin.valEmbedding) := by
          rw [pascalMinor, stateMinor_of_card _ rfl ((card_map _).trans hc)]
          congr 1
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, A, col, orderEmb_map_val]
        have hB : (B.submatrix id col).det = pascalMinor J (S.map Fin.valEmbedding) := by
          rw [pascalMinor, stateMinor_of_card _ hJ ((card_map _).trans hc)]
          congr 1
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, B, col, orderEmb_map_val]
        rw [← Matrix.det_submatrix_equiv_self e]
        change ((B.transpose * A).submatrix col col).det = _
        rw [← Matrix.submatrix_mul_equiv B.transpose A col (Equiv.refl _) col, Matrix.det_mul]
        change ((B.submatrix id col).transpose).det * (A.submatrix id col).det = _
        rw [Matrix.det_transpose, hA, hB, mul_comm]
      _ = ∑ S ∈ (range N).powersetCard I.card, F S := sum_powersetCard_fin_val ..
      _ = _ := by
        apply sum_subset (by simp [powersetCard_eq_filter])
        intro S hS hout
        have hc : S.card ≠ I.card := fun h ↦ hout (mem_powersetCard.mpr ⟨mem_powerset.mp hS, h⟩)
        simp [F, pascalMinor, stateMinor, hc]
  · rw [stateMinor, dif_neg hJ]
    symm
    apply sum_eq_zero
    intro S _
    by_cases hS : S.card = I.card
    · have hSJ : S.card ≠ J.card := fun h ↦ hJ (h.symm.trans hS)
      simp [pascalMinor, stateMinor, hSJ]
    · simp [pascalMinor, stateMinor, hS]
end Fermion
end
section
namespace Fermion
open Finset Matrix
@[simp] theorem pascalMinor_self (I : Finset ℕ) : pascalMinor I I = 1 := by
  classical
  unfold pascalMinor stateMinor
  rw [dif_pos rfl]
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    change i < j at hij
    simp [Nat.choose_eq_zero_of_lt ((I.orderEmbOfFin rfl).strictMono hij)]
private theorem weight_enumeration (S : Finset ℕ) {k : ℕ} (h : S.card = k) :
    weight S = ∑ i : Fin k, (2 * S.orderEmbOfFin h i + 1) := by
  calc
    weight S = ∑ j ∈ univ.map (S.orderEmbOfFin h).toEmbedding, (2*j + 1) := by
      rw [S.map_orderEmbOfFin_univ]
      rfl
    _ = _ := sum_map _ _ _
theorem eq_or_weight_lt_of_pascalMinor_ne_zero {I J : Finset ℕ} (h : pascalMinor I J ≠ 0) :
    I = J ∨ weight J < weight I := by
  classical
  by_cases hc : J.card = I.card
  · simp only [pascalMinor, stateMinor, dif_pos hc, Matrix.det_apply', Matrix.of_apply] at h
    obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
    have hle (i : Fin I.card) : J.orderEmbOfFin hc i ≤ I.orderEmbOfFin rfl (σ i) := by
      by_contra! hn
      have hz := prod_eq_zero (s := univ) (mem_univ i)
        (f := fun j : Fin I.card ↦ (((I.orderEmbOfFin rfl (σ j)).choose (J.orderEmbOfFin hc j)) : ℤ))
        (by simp [Nat.choose_eq_zero_of_lt hn])
      exact hσ (by simp [hz])
    by_cases heq : ∀ i, J.orderEmbOfFin hc i = I.orderEmbOfFin rfl (σ i)
    · left
      symm
      apply eq_of_subset_of_card_le _ hc.ge
      intro n hn
      obtain ⟨i, hi⟩ := (J.orderIsoOfFin hc).surjective ⟨n, hn⟩
      have hi' : J.orderEmbOfFin hc i = n := congrArg Subtype.val hi
      rw [← hi', heq]
      exact I.orderEmbOfFin_mem rfl _
    · right
      push Not at heq
      obtain ⟨i, hi⟩ := heq
      rw [weight_enumeration J hc, weight_enumeration I rfl,
        ← Equiv.sum_comp σ (fun j ↦ 2 * I.orderEmbOfFin rfl j + 1)]
      apply sum_lt_sum (fun j _ ↦ by have := hle j; omega)
      exact ⟨i, mem_univ i, by have := hle i; omega⟩
  · simp [pascalMinor, stateMinor, hc] at h
end Fermion
end
section
namespace Fermion
open Matrix Finset
private noncomputable def pascalMatrix (H : ℕ) : Matrix (Label H) (Label H) ℤ :=
  Matrix.of fun i j ↦ pascalMinor i.val j.val
private theorem det_pascalMatrix (H : ℕ) : (pascalMatrix H).det = 1 := by
  classical
  let w (i : Label H) := weight i.val
  have ht : (pascalMatrix H).transpose.BlockTriangular w := by
    intro i j hj
    change pascalMinor j.val i.val = 0
    by_contra hn
    rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with he | he
    · simp only [w, he, lt_self_iff_false] at hj
    · exact he.not_gt hj
  have hblock (a : ℕ) : ((pascalMatrix H).transpose.toSquareBlock w a) = 1 := by
    ext i j
    by_cases he : i = j
    · subst j
      rw [Matrix.one_apply_eq]
      exact pascalMinor_self i.val.val
    · rw [Matrix.one_apply_ne he]
      change pascalMinor j.val.val i.val.val = 0
      by_contra hn
      rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with hval | hlt
      · exact he (Subtype.ext (Subtype.ext hval.symm))
      · exact hlt.ne (i.property.trans j.property.symm)
  rw [← Matrix.det_transpose, ht.det]
  simp [hblock]
private theorem gram_pairing (H : ℕ) :
    (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) =
      (Matrix.diagonal (fun i : Label H ↦ pairingSign i.val)) *
        (pascalMatrix H * (pascalMatrix H).transpose) := by
  classical
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [Matrix.of_apply, pairing, Matrix.mul_apply,
    Matrix.transpose_apply, pascalMatrix]
  congr 1
  have hset {S : Finset ℕ} (hS : S ∈ (states (H : ℤ)).erase ∅) : S ⊆ range H := by
    intro k hk
    exact mem_range.mpr ((mode_lt_weight hk).trans_le (label_weight_le ⟨S,hS⟩))
  rw [pascal_gram_minor (hset i.property)]
  change _ = ∑ a : Label H, pascalMinor i.val a.val * pascalMinor j.val a.val
  rw [Finset.sum_coe_sort ((states (H : ℤ)).erase ∅) (fun S ↦ pascalMinor i.val S * pascalMinor j.val S)]
  symm
  apply sum_subset (fun S hS ↦ mem_powerset.mpr (hset hS))
  intro S _ hS
  by_cases hn : pascalMinor i.val S = 0
  · simp [hn]
  · apply False.elim (hS _)
    apply mem_erase.mpr
    constructor
    · intro h0
      subst S
      have hc : (∅ : Finset ℕ).card ≠ i.val.card := by
        simpa using (label_nonempty i).card_pos.ne
      exact hn (by rw [pascalMinor, stateMinor, dif_neg hc])
    · rw [mem_states, Int.ofNat_le]
      rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with he | he
      · exact he ▸ label_weight_le i
      · exact he.le.trans (label_weight_le i)
theorem pairing_left_inverse (H : ℕ) :
    ∃ A : Matrix (Label H) (Label H) ℤ,
      A * (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) = 1 := by
  classical
  apply IsUnit.exists_left_inv
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [gram_pairing, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_pascalMatrix, mul_one, mul_one, Matrix.det_diagonal]
  apply IsUnit.prod_univ_iff.mpr
  exact fun i ↦ IsUnit.pow _ (isUnit_one.neg)
end Fermion
end
section
namespace Fermion
open Finset
open scoped BigOperators
public def wedgeSign (r : ℕ) (S : State) : ℤ := (-1) ^ (S.filter (· < r)).card
public def negativeChoose (r j : ℕ) : ℤ := (-1) ^ j * ((r+j).choose j : ℤ)
public def listMode : List ℕ → ℤ → State → State → ℤ
  | [], b, α, β => if b = 0 ∧ α = β then 1 else 0
  | j :: l, b, α, β =>
      (∑ r ∈ α, (r.choose j : ℤ) * wedgeSign r α *
        listMode l (b-r+j) (α.erase r) β) +
      (-1) ^ l.length * ∑ r ∈ β, negativeChoose r j * wedgeSign r β *
        listMode l (b+r+1+j) α (β.erase r)
public def blockMode (I : State) := listMode (I.sort (· ≤ ·))
private theorem weight_erase_add {s : State} {r : ℕ} (hr : r ∈ s) :
    weight (s.erase r) + (2*r+1) = weight s := by
  exact Finset.sum_erase_add _ _ hr
public def listWeight (l : List ℕ) := (l.map (fun r ↦ 2*r+1)).sum
theorem weight_eq_of_listMode_ne_zero {l : List ℕ} {b : ℤ} {α β : State}
    (h : listMode l b α β ≠ 0) : (weight α : ℤ) = weight β + 2*b + listWeight l := by
  induction l generalizing b α β with
  | nil =>
    have he : b = 0 ∧ α = β := by simpa [listMode] using h
    simp [he.1, he.2, listWeight]
  | cons j l ih =>
    rw [listMode] at h
    have step {x y : ℤ} (hne : x + y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by omega
    rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
    rcases step h with hc | ha
    · obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have htail := ih ((mul_ne_zero_iff.mp hterm).2)
      have hw := weight_erase_add hr
      omega
    · obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((mul_ne_zero_iff.mp ha).2)
      have htail := ih ((mul_ne_zero_iff.mp hterm).2)
      have hw := weight_erase_add hr
      omega
private theorem listWeight_sort (I : State) : listWeight (I.sort (· ≤ ·)) = weight I := by
  change (Multiset.map (fun r : ℕ ↦ 2*r+1) (I.sort (· ≤ ·) : Multiset ℕ)).sum = _
  rw [Finset.sort_eq]
  rfl
theorem weight_eq_of_blockMode_ne_zero {I α β : State} {b : ℤ}
    (h : blockMode I b α β ≠ 0) : (weight α : ℤ) = weight β + 2*b + weight I := by
  simpa only [listWeight_sort] using weight_eq_of_listMode_ne_zero h
end Fermion
end
section
namespace Fermion
open Finset Filter
open scoped BigOperators
public def TruncatedIdentity : Prop :=
  ∀ (i j α β : State) (_ : i.Nonempty) (_ : i.card = j.card) (s : ℤ),
    let L := order (weight i) (weight j)
    ∀ᶠ N : ℕ in atTop,
      pairing i j * (if α = β then 1 else 0) =
        ∑ a ∈ range (L+1), multiplier L a *
          ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
            (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
              blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)
private theorem states_subset {B : ℤ} {N : ℕ} (hN : B ≤ N) :
    states B ⊆ (range N).powerset := by
  intro S hS
  apply mem_powerset.mpr
  intro i hi
  have hw := mem_states.mp hS
  exact mem_range.mpr ((mode_lt_weight hi).trans_le (by omega))
theorem coefficientIdentity_of_truncated (h : TruncatedIdentity) :
    CoefficientIdentity pairing blockMode := by
  intro H E s i j hij α β
  have hi := label_weight_le i
  have hj := label_weight_le j
  have hβ := mem_states.mp β.property
  let L := order (weight i.val) (weight j.val)
  have hL : L ≤ H := by dsimp [L, order]; omega
  obtain ⟨N, hN, hN'⟩ := ((h i.val j.val α.val β.val (label_nonempty i) hij s).and
    (eventually_ge_atTop (max (E+H+2*s).toNat (E+H-2*s).toNat))).exists
  let term (U V : Finset State) (a : ℕ) : ℤ := multiplier L a *
    ((∑ k ∈ U, blockMode i.val (-s-1-L+a) α.val k * blockMode j.val (s-a) k β.val) -
      (-1)^(i.val.card*j.val.card) * ∑ k ∈ V,
        blockMode j.val (s-a) α.val k * blockMode i.val (-s-1-L+a) k β.val)
  have hc : α = β ↔ α.val = β.val := Subtype.ext_iff
  rw [if_congr hc rfl rfl, hN]
  dsimp only
  trans ∑ a : Fin (H+1), term (states (E+H+2*s)) (states (E+H-2*s)) a.val
  swap
  · apply sum_congr rfl
    intro a _
    dsimp only [term]
    rw [sum_coe_sort (states (E+H+2*s)) (fun k ↦ blockMode i.val (-s-1-L+a) α.val k *
      blockMode j.val (s-a) k β.val),
      sum_coe_sort (states (E+H-2*s)) (fun k ↦ blockMode j.val (s-a) α.val k *
        blockMode i.val (-s-1-L+a) k β.val)]
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ hL))
  · intro a ha
    have hla : L < a := by
      have hn := (mem_sdiff.mp ha).2
      simpa only [mem_range, not_lt, Nat.succ_le_iff] using hn
    simp [term, multiplier, Nat.choose_eq_zero_of_lt hla]
  · intro a ha
    have haL := mem_range_succ_iff.mp ha
    dsimp only [term]
    congr 1
    congr 1
    · apply (sum_subset (states_subset (B := E+H+2*s) (by omega)) ?_).symm
      intro k _ hk
      rw [mem_states] at hk
      by_cases hmk : blockMode j.val (s-a) k β.val = 0
      · simp [hmk]
      · have hw := weight_eq_of_blockMode_ne_zero hmk
        omega
    · congr 1
      apply (sum_subset (states_subset (B := E+H-2*s) (by omega)) ?_).symm
      intro k _ hk
      rw [mem_states] at hk
      by_cases hmk : blockMode i.val (-s-1-L+a) k β.val = 0
      · exact mul_eq_zero_of_right _ hmk
      · have hw := weight_eq_of_blockMode_ne_zero hmk
        omega
end Fermion
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial
public abbrev FieldLabel := Bool × ℕ
public def fieldExponent (side : Bool) (d : ℤ) : ℤ := if side then d else 0
public def creationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (r.choose f.2 : ℤ) * T (fieldExponent f.1 ((r : ℤ) - f.2))
public def annihilationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (negativeChoose r f.2) * T (fieldExponent f.1 (-(r : ℤ) - 1 - f.2))
public def mixedNormal : List FieldLabel → State → State → LaurentPolynomial ℤ
  | [], α, β => if α = β then 1 else 0
  | f :: l, α, β =>
    (∑ r ∈ α, creationCoeff f r * C (wedgeSign r α) * mixedNormal l (α.erase r) β) +
    (-1) ^ l.length * ∑ r ∈ β,
      annihilationCoeff f r * C (wedgeSign r β) * mixedNormal l α (β.erase r)
public def modeDegree (l : List ℕ) (α β : State) : ℤ :=
  ((weight α : ℤ) - weight β - listWeight l) / 2
theorem modeDegree_of_listMode_ne_zero {l : List ℕ} {α β : State} {b : ℤ}
    (h : listMode l b α β ≠ 0) : modeDegree l α β = b := by
  unfold modeDegree
  have hw := weight_eq_of_listMode_ne_zero h
  omega
end Fermion
end
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial
private theorem weight_erase_cast {α : State} {r : ℕ} (hr : r ∈ α) :
    (weight (α.erase r) : ℤ) + (2 * r + 1) = weight α := by
  exact_mod_cast (Finset.sum_erase_add α (fun i : ℕ ↦ 2*i+1) hr)
private theorem modeDegree_create (l : List ℕ) (j : ℕ) (α β : State) {r : ℕ} (hr : r ∈ α) :
    modeDegree l (α.erase r) β = modeDegree (j :: l) α β - r + j := by
  unfold modeDegree
  rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
  push_cast
  have hw := weight_erase_cast hr
  omega
private theorem modeDegree_annihilate (l : List ℕ) (j : ℕ) (α β : State) {r : ℕ} (hr : r ∈ β) :
    modeDegree l α (β.erase r) = modeDegree (j :: l) α β + r + 1 + j := by
  unfold modeDegree
  rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
  push_cast
  have hw := weight_erase_cast hr
  omega
private theorem combine_modes (x s y d e : ℤ) :
    (C x * T d : LaurentPolynomial ℤ) * C s * (C y * T e) = C (x*s*y) * T (d+e) := by
  rw [T_add, map_mul, map_mul]
  ring
theorem mixedNormal_one_variable (side : Bool) (l : List ℕ) (α β : State) :
    mixedNormal (l.map (Prod.mk side)) α β =
      C (listMode l (modeDegree l α β) α β) * T (fieldExponent side (modeDegree l α β)) := by
  induction l generalizing α β with
  | nil =>
    by_cases he : α = β
    · subst β
      simp [modeDegree, listWeight, fieldExponent, mixedNormal, listMode]
    · simp [mixedNormal, listMode, he]
  | cons j l ih =>
    rw [List.map_cons, mixedNormal, listMode, map_add, add_mul]
    simp only [List.length_map, map_mul, map_pow, map_neg, map_one, map_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ih, creationCoeff, combine_modes, modeDegree_create l j α β hr]
      rw [← map_mul, ← map_mul]
      congr 2
      cases side <;> simp [fieldExponent]
    · rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ih, annihilationCoeff, combine_modes, modeDegree_annihilate l j α β hr]
      rw [← map_mul, ← map_mul]
      congr 2
      cases side <;> simp [fieldExponent]
end Fermion
end
end
section
namespace Fermion
open Finset
open scoped BigOperators
public noncomputable def truncatedRhs (i j α β : State) (s : ℤ) (N : ℕ) : ℤ :=
  let L := order (weight i) (weight j)
  ∑ a ∈ range (L+1), multiplier L a *
    ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
      (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
        blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)
theorem two_mul_order_add {i j : State} (hi : i.Nonempty) (hij : i.card = j.card) :
    2 * (order (weight i) (weight j) : ℤ) + 2 = (weight i : ℤ) + weight j := by
  have hw (S : State) : weight S = 2 * ∑ k ∈ S, k + S.card := by
    simp [weight, sum_add_distrib, mul_sum]
  have hp := card_pos.mpr hi
  simp only [order, hw]
  omega
theorem truncatedRhs_eq_zero_of_weight_ne {i j α β : State}
    (hi : i.Nonempty) (hij : i.card = j.card) (hαβ : weight α ≠ weight β)
    (s : ℤ) (N : ℕ) : truncatedRhs i j α β s N = 0 := by
  let L := order (weight i) (weight j)
  have hL : 2 * (L : ℤ) + 2 = (weight i : ℤ) + weight j := two_mul_order_add hi hij
  have hz {I J : State} {b c : ℤ} (h : (weight I : ℤ) + weight J + 2*(b+c) = 0) :
      ∑ k ∈ (range N).powerset, blockMode I b α k * blockMode J c k β = 0 := by
    apply sum_eq_zero
    intro k _
    by_contra hne
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    have hα := weight_eq_of_blockMode_ne_zero h₁
    have hβ := weight_eq_of_blockMode_ne_zero h₂
    omega
  unfold truncatedRhs
  dsimp only
  apply sum_eq_zero
  intro a _
  change multiplier L a * _ = 0
  rw [hz (I := i) (J := j) (b := -s-1-L+a) (c := s-a) (by omega),
      hz (I := j) (J := i) (b := s-a) (c := -s-1-L+a) (by omega)]
  simp
end Fermion
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick ===
section
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
namespace Fermion
open scoped BigOperators
variable {α k E : Type*} [CommRing k] [Ring E] [Algebra k E]
public def normal (k : Type*) [CommRing k] [Algebra k E] (C A : α → E) : List α → E
  | [] => 1
  | f :: r => C f * normal k C A r + (-1 : k) ^ r.length • (normal k C A r * A f)
private def contractions (C A : α → E) (κ : α → α → k) (x : α) (r : List α) : E :=
  ∑ j : Fin r.length, ((-1 : k) ^ j.val * κ x r[j.val]) • normal k C A (r.eraseIdx j.val)
private theorem contractions_cons (C A : α → E) (κ : α → α → k) (x f : α) (r : List α) :
    contractions C A κ x (f :: r) = κ x f • normal k C A r -
      C f * contractions C A κ x r +
      (-1 : k) ^ r.length • (contractions C A κ x r * A f) := by
  classical
  unfold contractions
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero, List.eraseIdx_zero,
    Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, normal, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hlen : (r.eraseIdx j.val).length + 1 = r.length := by
    have hj := j.isLt
    rw [List.length_eraseIdx_of_lt j.isLt]
    omega
  have hsign : (-1 : k) ^ r.length = -((-1 : k) ^ (r.eraseIdx j.val).length) := by
    conv_lhs => rw [← hlen, pow_succ]
    simp
  simp [hsign, pow_succ, smul_add, smul_smul, mul_comm,
    mul_left_comm]
theorem ann_mul_normal (C A : α → E) (κ : α → α → k)
    (hac : ∀ x y, A x * C y + C y * A x = algebraMap k E (κ x y))
    (haa : ∀ x y, A x * A y + A y * A x = 0) (x : α) (r : List α) :
    A x * normal k C A r = (-1 : k) ^ r.length • (normal k C A r * A x) +
      ∑ j : Fin r.length, ((-1 : k) ^ j.val * κ x r[j.val]) • normal k C A (r.eraseIdx j.val) := by
  change _ = _ + contractions C A κ x r
  induction r with
  | nil => simp [normal, contractions]
  | cons f r ih =>
    have hc := eq_sub_of_add_eq (hac x f)
    have ha := eq_neg_of_add_eq_zero_left (haa x f)
    rw [contractions_cons, normal, List.length_cons, pow_succ]
    simp only [mul_neg, mul_one, neg_smul, mul_add, mul_smul_comm, ← mul_assoc (A x), hc,
      sub_mul, mul_assoc (C f), ih, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      add_mul, smul_add, mul_assoc, ha, mul_neg, smul_neg]
    abel
end Fermion
end
section
namespace Fermion
open scoped BigOperators
variable {α : Type*}
public def Matching : List α → List α → Type
  | [], _ => Unit
  | _ :: l, r => Matching l r ⊕ Σ j : Fin r.length, Matching l (r.eraseIdx j.val)
public instance matchingFintype : (l r : List α) → Fintype (Matching l r)
  | [], _ => inferInstanceAs (Fintype Unit)
  | _ :: l, r => by
    letI := matchingFintype l r
    letI (j : Fin r.length) := matchingFintype l (r.eraseIdx j.val)
    exact inferInstanceAs (Fintype (_ ⊕ Σ _ : Fin r.length, _))
namespace Matching
public def residual : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | x :: _, _, .inl m => x :: residual m
  | _ :: _, _, .inr ⟨_, m⟩ => residual m
public def weight {k : Type*} [CommRing k] (κ : α → α → k) :
    {l r : List α} → Matching l r → k
  | [], _, _ => 1
  | _ :: _, _, .inl m => weight κ m
  | x :: l, r, .inr ⟨j, m⟩ =>
    ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) * weight κ m
theorem residual_sign {k : Type*} [CommRing k] (l r : List α) (p : Matching l r) :
    (-1 : k) ^ (residual p).length = (-1 : k) ^ l.length * (-1 : k) ^ r.length := by
  induction l generalizing r with
  | nil => simp [residual]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simpa [residual, pow_succ, mul_assoc, mul_comm, mul_left_comm] using
        congrArg (fun v : k ↦ v * (-1)) (ih r p)
    · rw [residual, ih]
      have h := j.isLt
      have hlen : (r.eraseIdx j.val).length + 1 = r.length := by
        rw [List.length_eraseIdx_of_lt h]
        omega
      rw [List.length_cons, ← congrArg (fun n : ℕ ↦ (-1 : k) ^ n) hlen, pow_succ, pow_succ]
      ring
end Matching
variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E]
public def wickSum (κ : α → α → k) (H : List α → E) (l r : List α) : E :=
  ∑ p : Matching l r, p.weight κ • H p.residual
private theorem wickSum_cons (κ : α → α → k) (H : List α → E) (x : α) (l r : List α) :
    wickSum κ H (x :: l) r = wickSum κ (fun w ↦ H (x :: w)) l r +
      ∑ j : Fin r.length, ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) •
        wickSum κ H l (r.eraseIdx j.val) := by
  unfold wickSum
  change (∑ p : Matching l r ⊕ (Σ j : Fin r.length, Matching l (r.eraseIdx j.val)), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Matching.residual, Matching.weight, Finset.smul_sum, smul_smul]
variable (C A : α → E) (κ : α → α → k)
private theorem wickSum_normal_cons (x : α) (l r : List α) :
    wickSum κ (fun w ↦ normal k C A (x :: w)) l r =
      C x * wickSum κ (normal k C A) l r + ((-1 : k)^l.length * (-1 : k)^r.length) •
        (wickSum κ (normal k C A) l r * A x) := by
  simp only [wickSum, normal, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [Matching.residual_sign, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul,
    mul_comm (m.weight κ) _]
theorem normal_mul_normal
    (hac : ∀ x y, A x * C y + C y * A x = algebraMap k E (κ x y))
    (haa : ∀ x y, A x * A y + A y * A x = 0) (l r : List α) :
    normal k C A l * normal k C A r =
      ∑ p : Matching l r, p.weight κ • normal k C A p.residual := by
  change _ = wickSum κ (normal k C A) l r
  induction l generalizing r with
  | nil =>
    change (1 : E) * normal k C A r = ∑ _ : Unit, (1 : k) • normal k C A r
    simp
  | cons x l ih =>
    rw [normal, wickSum_cons, wickSum_normal_cons, ← ih]
    simp_rw [← ih]
    rw [add_mul, smul_mul_assoc, mul_assoc, mul_assoc, ann_mul_normal C A κ hac haa, mul_add,
      smul_add, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul, mul_assoc, add_assoc]
    simp only [mul_smul_comm, smul_smul]
end Fermion
end
section
namespace Fermion
variable (k : Type*) {α E : Type*} [CommRing k] [Ring E] [Algebra k E]
variable (C A : α → E)
variable (hcc : ∀ x y, C x * C y + C y * C x = 0)
variable (haa : ∀ x y, A x * A y + A y * A x = 0)
private theorem normal_prefix_smul (p l r : List α) (a : k) (hlen : l.length = r.length)
    (h : normal k C A l = a • normal k C A r) :
    normal k C A (p ++ l) = a • normal k C A (p ++ r) := by
  induction p with
  | nil => exact h
  | cons x p ih =>
    simp only [List.cons_append, normal, ih, List.length_append, hlen,
      mul_smul_comm, smul_mul_assoc, smul_add]
    rw [smul_comm]
include hcc haa in
theorem normal_swap_adjacent (p : List α) (x y : α) (s : List α) :
    normal k C A (p ++ x :: y :: s) = -normal k C A (p ++ y :: x :: s) := by
  have hc := eq_neg_of_add_eq_zero_left (hcc x y)
  have ha := eq_neg_of_add_eq_zero_left (haa y x)
  rw [← neg_one_smul k]
  apply normal_prefix_smul <;> try rfl
  simp only [normal, one_smul, List.length_cons, pow_succ, mul_neg, mul_one, neg_smul,
    mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, ← mul_assoc (C x) (C y), hc,
    neg_mul, mul_assoc, ha, smul_neg]
  abel
include hcc haa in
private theorem normal_move_one (p : List α) (x : α) (r s : List α) :
    normal k C A (p ++ x :: (r ++ s)) =
      (-1 : k) ^ r.length • normal k C A (p ++ r ++ x :: s) := by
  induction r generalizing p with
  | nil => simp
  | cons y r ih =>
    simp only [List.cons_append, List.length_cons, pow_succ, mul_neg, mul_one, neg_smul]
    rw [normal_swap_adjacent k C A hcc haa]
    simpa [List.append_assoc] using congrArg Neg.neg (ih (p ++ [y]))
include hcc haa in
theorem normal_swap_blocks (p l r s : List α) :
    normal k C A (p ++ l ++ r ++ s) =
      (-1 : k) ^ (l.length * r.length) • normal k C A (p ++ r ++ l ++ s) := by
  induction l generalizing p with
  | nil => simp
  | cons x l ih =>
    have step₁ := ih (p ++ [x])
    have step₂ := normal_move_one k C A hcc haa p x r (l ++ s)
    simp only [List.append_assoc, List.nil_append, List.cons_append] at step₁
    simp only [List.append_assoc, List.length_cons, Nat.succ_mul, pow_add, List.cons_append] at step₂ ⊢
    rw [step₁, step₂, smul_smul]
include hcc haa in
theorem normal_append_swap (l r : List α) :
    normal k C A (l ++ r) = (-1 : k) ^ (l.length * r.length) • normal k C A (r ++ l) := by
  simpa using normal_swap_blocks k C A hcc haa [] l r []
end Fermion
end
section
namespace Fermion.Matching
variable {α : Type*}
public def skipCol (x : α) : {l r : List α} → Matching l r → Matching l (x :: r)
  | [], _, _ => ()
  | _ :: _, _, .inl p => .inl (skipCol x p)
  | _ :: _, _, .inr ⟨j, p⟩ => .inr ⟨j.succ, skipCol x p⟩
public def pairAt (x : α) : {l r : List α} → (j : Fin l.length) →
    Matching (l.eraseIdx j.val) r → Matching l (x :: r)
  | [], _, j, _ => Fin.elim0 j
  | _ :: _, _, ⟨0, _⟩, p => .inr ⟨0, p⟩
  | _ :: l, r, ⟨j+1, h⟩, p =>
    match (p : Matching (_ :: l.eraseIdx j) r) with
    | .inl q => .inl (pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q)
    | .inr ⟨k,q⟩ => .inr ⟨k.succ, pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q⟩
public def noCols : (l : List α) → Matching l []
  | [] => ()
  | _ :: l => .inl (noCols l)
public def reverse : {l r : List α} → Matching l r → Matching r l
  | [], r, _ => noCols r
  | x :: _, _, .inl p => skipCol x (reverse p)
  | x :: _, _, .inr ⟨j,p⟩ => pairAt x j (reverse p)
end Fermion.Matching
end
section
namespace Fermion.Matching
variable {α : Type*}
public def leftRest : {l r : List α} → Matching l r → List α
  | [], _, _ => []
  | x :: _, _, .inl p => x :: leftRest p
  | _ :: _, _, .inr ⟨_,p⟩ => leftRest p
public def rightRest : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | _ :: _, _, .inl p => rightRest p
  | _ :: _, _, .inr ⟨_,p⟩ => rightRest p
theorem residual_eq_append {l r : List α} (p : Matching l r) :
    p.residual = p.leftRest ++ p.rightRest := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [residual, leftRest, rightRest, ih]
private theorem rest_skipCol (x : α) {l r : List α} (p : Matching l r) :
    (skipCol x p).leftRest = p.leftRest ∧ (skipCol x p).rightRest = x :: p.rightRest := by
  induction l generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [skipCol, leftRest, rightRest, (ih p).1, (ih p).2]
private theorem rest_pairAt (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    (pairAt x j p).leftRest = p.leftRest ∧ (pairAt x j p).rightRest = p.rightRest := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · exact ⟨rfl,rfl⟩
    · change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩ <;>
        simpa [pairAt, leftRest, rightRest] using ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩ p
private theorem rest_noCols (l : List α) :
    (noCols l).leftRest = l ∧ (noCols l).rightRest = [] := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih => simp [noCols, leftRest, rightRest, ih]
private theorem rest_reverse {l r : List α} (p : Matching l r) :
    p.reverse.leftRest = p.rightRest ∧ p.reverse.rightRest = p.leftRest := by
  induction l generalizing r with
  | nil => exact rest_noCols r
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, leftRest, rightRest, (rest_skipCol x p.reverse).1,
        (rest_skipCol x p.reverse).2, (ih p).1, (ih p).2, and_self]
    · simpa only [reverse, leftRest, rightRest, (rest_pairAt x j p.reverse).1,
        (rest_pairAt x j p.reverse).2] using ih p
@[simp] theorem leftRest_reverse {l r : List α} (p : Matching l r) :
    p.reverse.leftRest = p.rightRest := (rest_reverse p).1
@[simp] theorem rightRest_reverse {l r : List α} (p : Matching l r) :
    p.reverse.rightRest = p.leftRest := (rest_reverse p).2
end Fermion.Matching
end
section
namespace Fermion.Matching
variable {α k : Type*} [CommRing k]
public def edges : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => edges p
  | _ :: _, _, .inr ⟨_,p⟩ => edges p + 1
theorem edges_le {l r : List α} (p : Matching l r) : edges p ≤ l.length ∧ edges p ≤ r.length := by
  induction l generalizing r with
  | nil => simp [edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · have := ih p
      simp only [edges, List.length_cons]
      omega
    · have h := ih p
      rw [List.length_eraseIdx_of_lt j.isLt] at h
      have := j.isLt
      simp only [edges, List.length_cons]
      omega
@[simp] theorem edges_skipCol (x : α) {l r : List α} (p : Matching l r) :
    edges (skipCol x p) = edges p := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [skipCol, edges, ih]
@[simp] theorem edges_pairAt (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) : edges (pairAt x j p) = edges p + 1 := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · rfl
    · change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩ <;> simp [pairAt, edges, ih]
@[simp] theorem edges_noCols (l : List α) : edges (noCols l) = 0 := by
  induction l <;> simp [noCols, edges, *]
@[simp] theorem edges_reverse {l r : List α} (p : Matching l r) : edges (reverse p) = edges p := by
  induction l generalizing r with
  | nil => simp [reverse, edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [reverse, edges, ih]
theorem weight_skipCol (κ : α → α → k) (x : α) {l r : List α} (p : Matching l r) :
    weight κ (skipCol x p) = (-1 : k) ^ edges p * weight κ p := by
  induction l generalizing r with
  | nil => simp [weight, edges]
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩
    · simp [skipCol, weight, edges, ih]
    · simp only [skipCol, weight, edges, Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, ih, pow_succ]
      ring
theorem weight_pairAt (κ : α → α → k) (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    weight κ (pairAt x j p) = (-1 : k) ^ (l.length - (j.val + 1)) * κ l[j.val] x * weight κ p := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · simp [pairAt, weight]
    · change Matching (y :: l.eraseIdx j) r at p
      have hlt : j < l.length := Nat.lt_of_succ_lt_succ hj
      have hlen : l.length = (l.eraseIdx j).length + 1 := by rw [List.length_eraseIdx_of_lt hlt]; omega
      rcases p with p | ⟨t,p⟩
      · simp [pairAt, weight, ih]
      · simp only [pairAt, weight, Fin.val_succ, List.getElem_cons_succ, List.length_cons,
          Nat.add_sub_add_right, List.eraseIdx_cons_succ, ih, pow_succ]
        rw [show (-1 : k)^l.length = (-1)^(l.eraseIdx j).length * (-1) by rw [hlen, pow_succ]]
        ring
@[simp] theorem weight_noCols (κ : α → α → k) (l : List α) : weight κ (noCols l) = 1 := by
  induction l <;> simp [noCols, weight, *]
private theorem sign_skip {l r q : ℕ} (hl : q ≤ l) (hr : q ≤ r) :
    (-1 : k)^q * (-1)^(l*r + (l-q)*(r-q)) =
      (-1)^((l+1)*r + (l+1-q)*(r-q)) := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (R := k) ((l+1)*r + _)]
  congr 1
  rw [show l+1-q = (l-q)+1 by omega, Nat.add_mul, Nat.add_mul]
  simp only [one_mul]
  omega
private theorem sign_pair {l r q j : ℕ} (hj : j ≤ r) :
    ((-1 : k)^(r-j) * (-1)) * (-1)^(l*r + (l-q)*(r-q)) =
      (-1)^((l+1)*(r+1) + (l-q)*(r-q)) * ((-1)^l * (-1)^j) := by
  rw [← pow_succ, ← pow_add, ← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (R := k) ((l+1)*(r+1) + (l-q)*(r-q) + _)]
  congr 1
  simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
  omega
theorem weight_reverse (κ : α → α → k) {l r : List α} (p : Matching l r) :
    weight (fun x y ↦ -κ y x) (reverse p) =
      (-1 : k)^(l.length*r.length + (l.length-edges p)*(r.length-edges p)) * weight κ p := by
  induction l generalizing r with
  | nil => simp [reverse, weight, edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, weight_skipCol, edges_reverse, ih, edges, weight, List.length_cons,
        ← mul_assoc, sign_skip (edges_le p).1 (edges_le p).2]
    · simp only [reverse, weight_pairAt, ih, edges, weight, List.length_cons]
      let t := (r.eraseIdx j.val).length
      have ht : r.length = t + 1 := by
        dsimp [t]
        rw [List.length_eraseIdx_of_lt j.isLt]
        have := j.isLt
        omega
      have hj : j.val ≤ t := by have := j.isLt; omega
      have he := sign_pair (k := k) (l := l.length) (q := edges p) hj
      have hr : r.length - (j.val+1) = t-j.val := by omega
      have hb : r.length - (edges p+1) = t-edges p := by omega
      rw [hr, hb, Nat.add_sub_add_right]
      rw [show (l.length+1)*r.length = (l.length+1)*(t+1) by rw [ht]]
      change (-1 : k) ^ (t-↑j) * -κ x r[↑j] *
          ((-1) ^ (l.length*t + (l.length-edges p)*(t-edges p)) * weight κ p) = _
      linear_combination he * κ x r[↑j] * weight κ p
end Fermion.Matching
end
section
namespace Fermion.Matching
variable {α : Type*}
private theorem length_rest_add_edges {l r : List α} (p : Matching l r) :
    p.leftRest.length + p.edges = l.length ∧ p.rightRest.length + p.edges = r.length := by
  induction l generalizing r with
  | nil => simp [leftRest, rightRest, edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · obtain ⟨hl, hr⟩ := ih p
      simp only [leftRest, rightRest, edges, List.length_cons]
      omega
    · obtain ⟨hl, hr⟩ := ih p
      rw [List.length_eraseIdx_of_lt j.isLt] at hr
      have := j.isLt
      simp only [leftRest, rightRest, edges, List.length_cons]
      omega
theorem leftRest_length {l r : List α} (p : Matching l r) :
    p.leftRest.length = l.length - p.edges := by
  have := (length_rest_add_edges p).1
  omega
theorem rightRest_length {l r : List α} (p : Matching l r) :
    p.rightRest.length = r.length - p.edges := by
  have := (length_rest_add_edges p).2
  omega
end Fermion.Matching
end
section
namespace Fermion.Matching
variable {α : Type*}
@[simp] theorem reverse_skipCol (x : α) (l r : List α) (p : Matching l r) :
    reverse (skipCol x p) = (.inl (reverse p) : Matching (x :: r) l) := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [skipCol, reverse, ih]; rfl
    · exact (congrArg (pairAt (l := x :: r) (r := l) y j.succ) (ih _ p)).trans rfl
@[simp] theorem reverse_pairAt (x : α) (l r : List α) (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    reverse (pairAt x j p) = (.inr ⟨j, reverse p⟩ : Matching (x :: r) l) := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨j, hj⟩ := j
    cases j with
    | zero => rfl
    | succ j =>
      change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩
      · simp only [pairAt, reverse, skipCol, ih]
        rfl
      · exact (congrArg (pairAt (l := x :: r) (r := l) y k.succ)
          (ih _ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ p)).trans rfl
@[simp] theorem reverse_reverse (l r : List α) (p : Matching l r) : reverse (reverse p) = p := by
  induction l generalizing r with
  | nil => exact Subsingleton.elim (α := Unit) _ _
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, reverse_skipCol, ih]; rfl
    · simp only [reverse, reverse_pairAt, ih]; rfl
public def reverseEquiv (l r : List α) : Matching l r ≃ Matching r l where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse l r
  right_inv := reverse_reverse r l
end Fermion.Matching
end
section
namespace Fermion
variable {α k E : Type*} [CommRing k] [Ring E] [Algebra k E]
variable (C A : α → E)
variable (hcc : ∀ x y, C x * C y + C y * C x = 0)
variable (haa : ∀ x y, A x * A y + A y * A x = 0)
include hcc haa in
theorem wickTerm_reverse (κ : α → α → k) {l r : List α} (p : Matching l r) :
    p.reverse.weight (fun x y ↦ -κ y x) • normal k C A p.reverse.residual =
      (-1 : k)^(l.length*r.length) • (p.weight κ • normal k C A p.residual) := by
  rw [Matching.weight_reverse, p.reverse.residual_eq_append, p.residual_eq_append,
    Matching.leftRest_reverse, Matching.rightRest_reverse,
    normal_append_swap k C A hcc haa p.leftRest p.rightRest, p.leftRest_length, p.rightRest_length,
    pow_add, smul_smul, smul_smul]
  congr 1
  ring
include hcc haa in
theorem wickSum_reverse (κ : α → α → k) (l r : List α) :
    wickSum (fun x y ↦ -κ y x) (normal k C A) r l =
      (-1 : k)^(l.length*r.length) • wickSum κ (normal k C A) l r := by
  unfold wickSum
  rw [Finset.smul_sum, ← (Matching.reverseEquiv l r).sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  exact wickTerm_reverse C A hcc haa κ p
end Fermion
end
section
namespace Fermion
open Finset
variable {k E ι : Type*} [CommRing k] [Ring E] [Algebra k E] [Fintype ι]
private theorem weighted_anticommutator (a c : ι → E) (v w : ι → k) :
    (∑ i, v i • a i) * (∑ j, w j • c j) + (∑ j, w j • c j) * (∑ i, v i • a i) =
      ∑ i, ∑ j, (v i * w j) • (a i * c j + c j * a i) := by
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, smul_add]
  rw [Finset.sum_comm (f := fun j i ↦ (w j * v i) • (a i * c j)),
    ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by simp [Finset.sum_add_distrib, mul_comm]
theorem weighted_same_modes (a : ι → E) (h : ∀ i j, a i * a j + a j * a i = 0)
    (v w : ι → k) :
    (∑ i, v i • a i) * (∑ j, w j • a j) + (∑ j, w j • a j) * (∑ i, v i • a i) = 0 := by
  rw [weighted_anticommutator]
  simp [h]
theorem weighted_mixed_modes [DecidableEq ι] (a c : ι → E)
    (h : ∀ i j, a i * c j + c j * a i = if i = j then 1 else 0) (v w : ι → k) :
    (∑ i, v i • a i) * (∑ j, w j • c j) + (∑ j, w j • c j) * (∑ i, v i • a i) =
      algebraMap k E (∑ i, v i * w i) := by
  rw [weighted_anticommutator]
  simp [h, smul_ite, Algebra.algebraMap_eq_smul_one]
end Fermion
end
section
namespace Fermion
open Finset
theorem wedgeSign_insert (i : ℕ) {s : State} {j : ℕ} (hj : j ∉ s) :
    wedgeSign i (insert j s) = (if j < i then -1 else 1) * wedgeSign i s := by
  by_cases hji : j < i
  · simp [wedgeSign, filter_insert, hji, Finset.notMem_mono (filter_subset _ _) hj, pow_succ]
  · simp [wedgeSign, filter_insert, hji]
theorem wedgeSign_erase (i : ℕ) {s : State} {j : ℕ} (hj : j ∈ s) :
    wedgeSign i (s.erase j) = (if j < i then -1 else 1) * wedgeSign i s := by
  have h := wedgeSign_insert i (s := s.erase j) (j := j) (notMem_erase _ _)
  rw [insert_erase hj] at h
  rw [h]
  split <;> simp
theorem wedgeSign_mul_self (i : ℕ) (s : State) : wedgeSign i s * wedgeSign i s = 1 := by
  simp [wedgeSign, ← mul_pow]
end Fermion
end
section
namespace Fermion
open Finset
open scoped BigOperators
public abbrev FockState (N : ℕ) := ↥((range N).powerset)
public def FockState.erase {N : ℕ} (S : FockState N) (r : ℕ) : FockState N :=
  ⟨S.val.erase r, mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp S.property))⟩
public def FockState.insert {N : ℕ} (S : FockState N) (r : Fin N) : FockState N :=
  ⟨Insert.insert r.val S.val, mem_powerset.mpr <|
    insert_subset (mem_range.mpr r.isLt) (mem_powerset.mp S.property)⟩
variable (K : Type*) [CommRing K] {N : ℕ}
public def creation (r : Fin N) : Matrix (FockState N) (FockState N) K := Matrix.of fun α β ↦
  if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0
public def annihilation (r : Fin N) : Matrix (FockState N) (FockState N) K := (creation K r).transpose
theorem creation_apply (r : Fin N) (α β : FockState N) :
    creation K r α β =
      if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0 := rfl
theorem annihilation_apply (r : Fin N) (α β : FockState N) :
    annihilation K r α β =
      if r.val ∈ α.val then 0 else if α.insert r = β then (wedgeSign r α.val : K) else 0 := by
  change creation K r β α = _
  rw [creation_apply]
  by_cases hβ : r.val ∈ β.val
  · by_cases h : β.erase r = α
    · subst α
      have he : (β.erase r).insert r = β := Subtype.ext (insert_erase hβ)
      simp [hβ, he, show (β.erase r).val = β.val.erase r.val from rfl, wedgeSign_erase _ hβ]
    · by_cases ha : r.val ∈ α.val
      · simp [hβ, h, ha]
      · have hi : α.insert r ≠ β := by
          intro he
          apply h
          apply Subtype.ext
          have he' := congrArg Subtype.val he
          change insert r.val α.val = β.val at he'
          change β.val.erase r.val = α.val
          rw [← he', erase_insert ha]
        simp [hβ, h, ha, hi]
  · have hi : α.insert r ≠ β := by
      intro he
      apply hβ
      rw [← he]
      exact mem_insert_self _ _
    simp [hβ, hi]
theorem creation_mul_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (creation K r * B) α β =
      if r.val ∈ α.val then (wedgeSign r α.val : K) * B (α.erase r) β else 0 := by
  classical
  by_cases h : r.val ∈ α.val <;> simp [Matrix.mul_apply, creation_apply, h, ite_mul]
theorem mul_annihilation_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (B * annihilation K r) α β =
      if r.val ∈ β.val then B α (β.erase r) * (wedgeSign r β.val : K) else 0 := by
  classical
  by_cases h : r.val ∈ β.val <;>
    simp [Matrix.mul_apply, annihilation, creation_apply, h, mul_ite]
theorem annihilation_mul_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (annihilation K r * B) α β =
      if r.val ∈ α.val then 0 else (wedgeSign r α.val : K) * B (α.insert r) β := by
  classical
  by_cases h : r.val ∈ α.val <;> simp [Matrix.mul_apply, annihilation_apply, h, ite_mul]
theorem creation_mul_creation (i j : Fin N) :
    creation K i * creation K j + creation K j * creation K i = 0 := by
  ext α β
  change (creation K i * creation K j) α β + (creation K j * creation K i) α β = 0
  simp only [creation_mul_apply, creation_apply]
  have herase (r s : ℕ) : (α.erase r).erase s = (α.erase s).erase r :=
    Subtype.ext erase_right_comm
  have hval (r : ℕ) : (α.erase r).val = α.val.erase r := rfl
  by_cases hij : i.val = j.val
  · have h : i = j := Fin.ext hij
    subst j
    simp [hval]
  · have hji := Ne.symm hij
    by_cases hi : i.val ∈ α.val <;> by_cases hj : j.val ∈ α.val <;>
      simp [hi, hj, hval, hij, hji, herase i j]
    split
    · rw [wedgeSign_erase _ hi, wedgeSign_erase _ hj]
      rcases lt_or_gt_of_ne hij with h | h <;> simp [h, not_lt.mpr h.le] <;> ring
    · simp
theorem annihilation_mul_annihilation (i j : Fin N) :
    annihilation K i * annihilation K j + annihilation K j * annihilation K i = 0 := by
  simpa only [annihilation, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_zero]
    using congrArg Matrix.transpose (creation_mul_creation K j i)
theorem annihilation_mul_creation (r s : Fin N) :
    annihilation K r * creation K s + creation K s * annihilation K r =
      if r = s then 1 else 0 := by
  classical
  ext α β
  rw [Matrix.add_apply, annihilation_mul_apply, creation_mul_apply]
  by_cases hrs : r = s
  · subst s
    rw [if_pos (rfl : r = r), Matrix.one_apply]
    have hsq : (wedgeSign r α.val : K) * (wedgeSign r α.val : K) = 1 := by
      rw [← Int.cast_mul, wedgeSign_mul_self, Int.cast_one]
    by_cases h : r.val ∈ α.val
    · have he : (α.erase r).insert r = α := Subtype.ext (insert_erase h)
      simp [h, annihilation_apply, show (α.erase r).val = α.val.erase r.val from rfl,
        he, wedgeSign_erase _ h, mul_ite, hsq]
    · have he : (α.insert r).erase r = α := Subtype.ext (erase_insert h)
      simp [h, creation_apply, show (α.insert r).val = insert r.val α.val from rfl,
        he, wedgeSign_insert _ h, mul_ite, hsq]
  · have hn : r.val ≠ s.val := fun h ↦ hrs (Fin.ext h)
    have hins : (α.insert r).val = insert r.val α.val := rfl
    have hera : (α.erase s).val = α.val.erase s.val := rfl
    have hcomm : (α.insert r).erase s = (α.erase s).insert r := Subtype.ext (erase_insert_of_ne hn)
    rw [if_neg hrs, Matrix.zero_apply]
    by_cases hr : r.val ∈ α.val <;> by_cases hs : s.val ∈ α.val <;>
      simp [hr, hs, creation_apply, annihilation_apply, hins, hera, hn, hn.symm, hcomm]
    by_cases hb : (α.erase s).insert r = β
    · rw [if_pos hb, if_pos hb, wedgeSign_insert _ hr, wedgeSign_erase _ hs]
      rcases lt_or_gt_of_ne hn with h | h
      · simp [h, not_lt_of_gt h, mul_comm]
      · simp [h, not_lt_of_gt h, mul_comm]
    · simp [hb]
end Fermion
end
section
namespace Fermion
public noncomputable def contractionPolynomial (N : ℕ) (f g : FieldLabel) : LaurentPolynomial ℤ :=
  ∑ r : Fin N, annihilationCoeff f r.val * creationCoeff g r.val
end Fermion
end
section
noncomputable section
namespace Fermion
public def creationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, creationCoeff f r.val • creation (LaurentPolynomial ℤ) r
public def annihilationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, annihilationCoeff f r.val • annihilation (LaurentPolynomial ℤ) r
end Fermion
end
end
section
noncomputable section
namespace Fermion
open scoped BigOperators
theorem creationField_anticommute (N : ℕ) (f g : FieldLabel) :
    creationField N f * creationField N g + creationField N g * creationField N f = 0 :=
  weighted_same_modes _ (creation_mul_creation (LaurentPolynomial ℤ)) _ _
theorem annihilationField_anticommute (N : ℕ) (f g : FieldLabel) :
    annihilationField N f * annihilationField N g + annihilationField N g * annihilationField N f = 0 :=
  weighted_same_modes _ (annihilation_mul_annihilation (LaurentPolynomial ℤ)) _ _
theorem annihilationField_creationField (N : ℕ) (f g : FieldLabel) :
    annihilationField N f * creationField N g + creationField N g * annihilationField N f =
      algebraMap (LaurentPolynomial ℤ) _ (contractionPolynomial N f g) :=
  weighted_mixed_modes _ _ (annihilation_mul_creation (LaurentPolynomial ℤ)) _ _
theorem finite_normal_mul_normal (N : ℕ) (l r : List FieldLabel) :
    normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) l *
      normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) r =
      ∑ p : Matching l r, p.weight (contractionPolynomial N) •
        normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) p.residual :=
  normal_mul_normal _ _ _ (annihilationField_creationField N) (annihilationField_anticommute N) l r
theorem finite_normal_append_swap (N : ℕ) (l r : List FieldLabel) :
    normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (l ++ r) =
      (-1 : LaurentPolynomial ℤ) ^ (l.length * r.length) •
        normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (r ++ l) :=
  normal_append_swap _ _ _ (creationField_anticommute N) (annihilationField_anticommute N) l r
end Fermion
end
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Kernel ===
section
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
noncomputable section
namespace Fermion
open PowerSeries
open scoped PowerSeries
public def kernelNumerator (i j : ℕ) : ℤ := (-1)^i * ((i+j).choose i : ℤ)
public def forwardKernel (k : ℕ) : ℤ → ℤ
  | .ofNat n => coeff n (invOneSubPow ℤ k).val
  | .negSucc _ => 0
public def reverseKernel (k : ℕ) (s : ℤ) : ℤ := (-1)^k * forwardKernel k (-s-k)
theorem forwardKernel_succ_nat (k n : ℕ) :
    forwardKernel (k+1) n = ((k+n).choose k : ℤ) := by
  simp [forwardKernel, invOneSubPow_val_succ_eq_mk_add_choose]
theorem differentiated_kernel (r i j : ℕ) :
    negativeChoose r i * (r.choose j : ℤ) =
      kernelNumerator i j * forwardKernel (i+j+1) ((r : ℤ)-j) := by
  by_cases h : j ≤ r
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, add_sub_cancel_left, forwardKernel_succ_nat]
    have hn := Nat.choose_mul (n := i+j+t) (k := i+j) (s := i) (by omega)
    have hsub : i+j+t-i = j+t := by omega
    rw [hsub, Nat.add_sub_cancel_left] at hn
    have hn' : ((j+t+i).choose i : ℤ) * (j+t).choose j =
        ((i+j).choose i : ℤ) * (i+j+t).choose (i+j) := by
      exact_mod_cast (by simpa [add_assoc, add_comm, add_left_comm, mul_comm] using hn.symm :
        (j+t+i).choose i * (j+t).choose j = (i+j).choose i * (i+j+t).choose (i+j))
    simpa only [negativeChoose, kernelNumerator, mul_assoc] using congrArg ((-1:ℤ)^i * ·) hn'
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < j)]
    have he : (r : ℤ)-j = .negSucc (j-r-1) := by omega
    simp [he, forwardKernel]
public def kernelDifference (f : ℤ → ℤ) (s : ℤ) := f s - f (s-1)
private theorem annihilate (k : ℕ) : (1 - (X : ℤ⟦X⟧)) * (invOneSubPow ℤ (k+1)).val =
    (invOneSubPow ℤ k).val := by
  simpa using one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ k 1
theorem difference_forwardKernel (k : ℕ) :
    kernelDifference (forwardKernel (k+1)) = forwardKernel k := by
  funext s
  cases s with
  | negSucc n =>
    have he : Int.negSucc n - 1 = .negSucc (n+1) := by omega
    simp [kernelDifference, forwardKernel, he]
  | ofNat n =>
    have h := congrArg (coeff n) (annihilate k)
    cases n with
    | zero =>
      change coeff 0 (invOneSubPow ℤ (k+1)).val - 0 = coeff 0 (invOneSubPow ℤ k).val
      simpa [sub_mul] using h
    | succ n =>
      unfold kernelDifference
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by simp [Int.ofNat_eq_natCast]]
      change coeff (n+1) (invOneSubPow ℤ (k+1)).val - coeff n (invOneSubPow ℤ (k+1)).val =
        coeff (n+1) (invOneSubPow ℤ k).val
      simpa [sub_mul] using h
theorem difference_reverseKernel (k : ℕ) :
    kernelDifference (reverseKernel (k+1)) = reverseKernel k := by
  funext s
  have h := congrFun (difference_forwardKernel k) (-s-k)
  unfold kernelDifference at h
  simp only [kernelDifference, reverseKernel, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [show -s - ((k : ℤ)+1) = -s-k-1 by ring,
    show -(s-1) - ((k : ℤ)+1) = -s-k by ring, ← h]
  ring
private theorem iterate_forwardKernel (n k : ℕ) :
    kernelDifference^[n] (forwardKernel (k+n)) = forwardKernel k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change kernelDifference^[n] (kernelDifference (forwardKernel ((k+n)+1))) = _
    rw [difference_forwardKernel, ih]
private theorem iterate_reverseKernel (n k : ℕ) :
    kernelDifference^[n] (reverseKernel (k+n)) = reverseKernel k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change kernelDifference^[n] (kernelDifference (reverseKernel ((k+n)+1))) = _
    rw [difference_reverseKernel, ih]
theorem kernel_zero_equal : forwardKernel 0 = reverseKernel 0 := by
  funext s
  unfold reverseKernel
  simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
  rcases s with (_ | n) | n
  · rfl
  · rw [show -Int.ofNat (n+1) = Int.negSucc n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow_zero]
  · rw [show -Int.negSucc n = Int.ofNat (n+1) by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow_zero]
theorem kernel_partial_cancellation (L k : ℕ) (h : k ≤ L) :
    kernelDifference^[L] (forwardKernel k) = kernelDifference^[L] (reverseKernel k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm k n, Function.iterate_add_apply, Function.iterate_add_apply]
  rw [show kernelDifference^[k] (forwardKernel k) = forwardKernel 0 by
        simpa using iterate_forwardKernel k 0,
      show kernelDifference^[k] (reverseKernel k) = reverseKernel 0 by
        simpa using iterate_reverseKernel k 0, kernel_zero_equal]
theorem kernel_full_delta (L : ℕ) (s : ℤ) :
    (kernelDifference^[L] (forwardKernel (L+1))) s -
      (kernelDifference^[L] (reverseKernel (L+1))) s = 1 := by
  rw [add_comm L 1, iterate_forwardKernel, iterate_reverseKernel]
  rcases s with n | n
  · rw [reverseKernel, show -Int.ofNat n - (↑(1:ℕ) : ℤ) = Int.negSucc n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega]
    simp [forwardKernel, invOneSubPow]
  · rw [reverseKernel, show -Int.negSucc n - (↑(1:ℕ) : ℤ) = Int.ofNat n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow]
end Fermion
end
end
section
noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators
public def poleEmbed (rev : Bool) (k : ℕ) (P : Polynomial ℤ) : LaurentPolynomial ℤ :=
  if rev then LaurentPolynomial.C ((-1)^k) * (T (-(k:ℤ)) * invert P.toLaurent)
  else P.toLaurent
private theorem poleEmbed_mul (rev : Bool) (k l : ℕ) (P Q : Polynomial ℤ) :
    poleEmbed rev (k+l) (P*Q) = poleEmbed rev k P * poleEmbed rev l Q := by
  cases rev
  · simp [poleEmbed]
  · simp only [poleEmbed, ite_true, pow_add, map_mul, Nat.cast_add, neg_add, T_add]
    ring
public def PoleApprox (rev : Bool) (k : ℕ) (c : ℤ) (p : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∃ P : ℕ → Polynomial ℤ, (∀ N, p N = poleEmbed rev k (P N)) ∧
    ∀ n : ℕ, ∀ᶠ N in atTop, (P N).coeff n = c * forwardKernel k n
namespace PoleApprox
theorem constant (rev : Bool) (c : ℤ) :
    PoleApprox rev 0 c (fun _ ↦ LaurentPolynomial.C c) := by
  refine ⟨fun _ ↦ Polynomial.C c, fun N ↦ ?_, fun n ↦ Eventually.of_forall fun N ↦ ?_⟩
  · cases rev <;> simp [poleEmbed]
  · change (Polynomial.C c).coeff n = c * PowerSeries.coeff n _
    rw [Polynomial.coeff_C, invOneSubPow_zero]
    simp [mul_ite]
theorem mul {rev : Bool} {k l : ℕ} {c d : ℤ} {p q : ℕ → LaurentPolynomial ℤ}
    (hp : PoleApprox rev k c p) (hq : PoleApprox rev l d q) :
    PoleApprox rev (k+l) (c*d) (fun N ↦ p N*q N) := by
  obtain ⟨P,hP,cp⟩ := hp
  obtain ⟨Q,hQ,cq⟩ := hq
  refine ⟨fun N ↦ P N * Q N, fun N ↦ by dsimp only; rw [hP, hQ, poleEmbed_mul], fun n ↦ ?_⟩
  filter_upwards [(eventually_all_finset (Finset.HasAntidiagonal.antidiagonal n)).mpr
      (fun (t : ℕ × ℕ) _ ↦ (cp t.1).and (cq t.2))] with N hN
  rw [Polynomial.coeff_mul]
  change _ = (c*d)*coeff n (invOneSubPow ℤ (k+l)).val
  rw [invOneSubPow_add, Units.val_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(hN t ht).1, (hN t ht).2]
  unfold forwardKernel
  ring
end PoleApprox
public def trimPole (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) : LaurentPolynomial ℤ :=
  if rev then ∑ t ∈ Finset.range n,
    LaurentPolynomial.C ((-1)^k * c * forwardKernel k (t:ℤ)) * T (-(t:ℤ)-k)
  else ∑ t ∈ Finset.range n, LaurentPolynomial.C (c * forwardKernel k (t:ℤ)) * T t
private def approxPoly (k : ℕ) (c : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range n, Polynomial.monomial t (c*forwardKernel k t)
private theorem trimPole_eq_embed (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) :
    trimPole rev k c n = poleEmbed rev k (approxPoly k c n) := by
  cases rev
  · simp [trimPole, poleEmbed, approxPoly, map_sum]
  · simp only [trimPole, poleEmbed, ite_true, approxPoly, map_sum, Polynomial.toLaurent_C_mul_T,
      map_mul, invert_C, invert_T, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [sub_eq_add_neg, T_add]
    ring
theorem PoleApprox.trim (rev : Bool) (k : ℕ) (c : ℤ) (d : ℕ) :
    PoleApprox rev k c (fun N ↦ trimPole rev k c (N-d)) := by
  refine ⟨fun N ↦ approxPoly k c (N-d), fun N ↦ trimPole_eq_embed _ _ _ _, fun n ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (n+d+1)] with N hN
  have hn : n < N-d := by omega
  simp [approxPoly, Polynomial.coeff_monomial, hn]
private theorem coeff_toLaurent_nat (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff n = P.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ n
private theorem coeff_toLaurent_neg (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff (.negSucc n) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_not_mem_image_support
  rintro ⟨a, _, ha⟩
  change (a:ℤ) = .negSucc n at ha
  omega
theorem PoleApprox.coeff {rev : Bool} {k : ℕ} {c : ℤ} {p : ℕ → LaurentPolynomial ℤ}
    (h : PoleApprox rev k c p) (s : ℤ) :
    ∀ᶠ N in atTop, (p N).coeff s = c * (if rev then reverseKernel else forwardKernel) k s := by
  obtain ⟨P,hP,cp⟩ := h
  have hcoeff (t : ℤ) : ∀ᶠ N in atTop, (P N).toLaurent.coeff t = c * forwardKernel k t := by
    cases t with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, coeff_toLaurent_nat] using cp n
    | negSucc n => exact Eventually.of_forall fun N ↦ by rw [coeff_toLaurent_neg]; simp [forwardKernel]
  cases rev
  · simpa [hP, poleEmbed] using hcoeff s
  · filter_upwards [hcoeff (-s-k)] with N hN
    rw [hP]
    simp only [poleEmbed, ite_true, reverseKernel]
    change (AddMonoidAlgebra.single 0 ((-1:ℤ)^k) *
      (AddMonoidAlgebra.single (-(k:ℤ)) 1 * invert (P N).toLaurent)).coeff s = _
    simp only [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, neg_neg,
      one_mul, invert_apply]
    rw [show -((k:ℤ)+s) = -s-k by ring, hN]
    ring
end Fermion
end
end
section
namespace Fermion
open LaurentPolynomial Finset
noncomputable section
theorem contractionPolynomial_forward (N i j : ℕ) :
    contractionPolynomial N (false, i) (true, j) =
      ∑ t ∈ range (N - j), C (kernelNumerator i j * forwardKernel (i + j + 1) (t : ℤ)) *
        T (t : ℤ) := by
  rw [contractionPolynomial, Fin.sum_univ_eq_sum_range
    (fun r ↦ annihilationCoeff (false, i) r * creationCoeff (true, j) r)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    by_cases hj : j ≤ N
    · rw [show N + 1 - j = (N - j) + 1 by omega, sum_range_succ]
      congr 1
      simp only [annihilationCoeff, creationCoeff, fieldExponent, Bool.false_eq_true, ite_false,
        ite_true, T_zero, mul_one, Nat.cast_sub hj, ← mul_assoc, ← map_mul, differentiated_kernel]
    · have h₀ : N.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [show N + 1 - j = 0 by omega, show N - j = 0 by omega, creationCoeff, h₀]
end
end Fermion
end
section
namespace Fermion
open LaurentPolynomial
private theorem reverse_kernelNumerator (i j : ℕ) :
    -kernelNumerator j i = (-1) ^ (i + j + 1) * kernelNumerator i j := by
  have hsign : (-1 : ℤ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  unfold kernelNumerator
  rw [add_comm j i, ← Nat.choose_symm_add (a := i) (b := j), pow_succ, pow_add]
  linear_combination ((-1 : ℤ)^j * ((i+j).choose i : ℤ)) * hsign
private theorem reverse_contraction_mode (i j t : ℕ) :
    -(annihilationCoeff (true,j) (i+t) * creationCoeff (false,i) (i+t)) =
      C (((-1) ^ (i+j+1) : ℤ) * kernelNumerator i j * forwardKernel (i+j+1) (t : ℤ)) *
        T (-(t : ℤ) - i - j - 1) := by
  have hd := differentiated_kernel (i+t) j i
  rw [Nat.cast_add, add_sub_cancel_left, add_comm j i] at hd
  simp only [annihilationCoeff, creationCoeff, fieldExponent, ite_true, Bool.false_eq_true, ite_false,
    T_zero, mul_one, Nat.cast_add]
  rw [mul_right_comm (C _) (T _) (C _), ← map_mul, ← neg_mul, ← map_neg, hd, ← neg_mul,
    reverse_kernelNumerator]
  congr 2
  ring
theorem neg_contractionPolynomial_reverse (N i j : ℕ) :
    -contractionPolynomial N (true,j) (false,i) =
      ∑ t ∈ Finset.range (N-i),
        C (((-1)^(i+j+1) : ℤ) * kernelNumerator i j * forwardKernel (i+j+1) (t:ℤ)) *
          T (-(t:ℤ)-i-j-1) := by
  unfold contractionPolynomial
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ annihilationCoeff (true,j) r * creationCoeff (false,i) r),
    ← Finset.sum_neg_distrib]
  have hvanish (n : ℕ) (hn : n ≤ i) :
      ∑ r ∈ Finset.range n, -(annihilationCoeff (true,j) r * creationCoeff (false,i) r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    simp [creationCoeff, Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hr).trans_le hn)]
  rcases le_total N i with hN | hN
  · rw [hvanish N hN, Nat.sub_eq_zero_of_le hN]
    simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Finset.sum_range_add, hvanish i le_rfl, zero_add, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun t _ ↦ reverse_contraction_mode i j t
end Fermion
end
section
namespace Fermion
theorem poleApprox_contractionPolynomial (rev : Bool) (i j : ℕ) :
    PoleApprox rev (i+j+1) (kernelNumerator i j)
      (fun N ↦ if rev then -contractionPolynomial N (true,j) (false,i)
        else contractionPolynomial N (false,i) (true,j)) := by
  cases rev
  · simpa only [Bool.false_eq_true, ite_false, contractionPolynomial_forward, trimPole] using
      PoleApprox.trim false (i+j+1) (kernelNumerator i j) j
  · simpa only [ite_true, neg_contractionPolynomial_reverse, trimPole, Nat.cast_add, Nat.cast_one,
      sub_add_eq_sub_sub] using PoleApprox.trim true (i+j+1) (kernelNumerator i j) i
end Fermion
end
section
namespace Fermion
variable {α : Type*}
public def wordWeight (mode : α → ℕ) (l : List α) : ℕ := (l.map (fun x ↦ 2 * mode x + 1)).sum
theorem wordWeight_eq (mode : α → ℕ) (l : List α) :
    wordWeight mode l = 2 * (l.map mode).sum + l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [wordWeight, List.map_cons, List.sum_cons, List.length_cons] at *
    omega
private theorem wordWeight_erase (mode : α → ℕ) (l : List α) (j : Fin l.length) :
    wordWeight mode (l.eraseIdx j.val) + (2 * mode l[j.val] + 1) = wordWeight mode l := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons x l ih =>
    cases j using Fin.cases with
    | zero => simp [wordWeight, Nat.add_comm]
    | succ k =>
      have h := ih k
      simp only [wordWeight, List.map_cons, List.sum_cons, Fin.val_succ,
        List.eraseIdx_cons_succ, List.getElem_cons_succ] at *
      omega
namespace Matching
public def poleOrder (mode : α → ℕ) : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => poleOrder mode p
  | x :: _, r, .inr ⟨j, p⟩ => mode x + mode r[j.val] + 1 + poleOrder mode p
theorem twice_poleOrder_add_residual (mode : α → ℕ) (l r : List α) (p : Matching l r) :
    2 * p.poleOrder mode + wordWeight mode p.residual = wordWeight mode l + wordWeight mode r := by
  induction l generalizing r with
  | nil => simp [poleOrder, residual, wordWeight]
  | cons x l ih =>
    rcases p with p | ⟨j, p⟩
    · have h := ih r p
      simp only [poleOrder, residual, wordWeight, List.map_cons, List.sum_cons] at *
      omega
    · have h := ih _ p
      have h' := wordWeight_erase mode r j
      simp only [poleOrder, residual, wordWeight, List.map_cons, List.sum_cons] at *
      omega
theorem poleOrder_le_of_residual_ne_nil (mode : α → ℕ) {l r : List α}
    (p : Matching l r) (hlr : l.length = r.length) (hp : p.residual ≠ []) :
    p.poleOrder mode ≤ order (wordWeight mode l) (wordWeight mode r) := by
  have h := p.twice_poleOrder_add_residual mode ..
  rw [wordWeight_eq, wordWeight_eq mode l, wordWeight_eq mode r] at h
  have hn : 0 < p.residual.length := List.length_pos_iff.mpr hp
  simp only [order, wordWeight_eq]
  omega
theorem poleOrder_eq_of_residual_nil (mode : α → ℕ) {l r : List α}
    (p : Matching l r) (hlr : l.length = r.length) (hl : l ≠ []) (hp : p.residual = []) :
    p.poleOrder mode = order (wordWeight mode l) (wordWeight mode r) + 1 := by
  have h := p.twice_poleOrder_add_residual mode ..
  rw [hp] at h
  have hn : 0 < l.length := List.length_pos_iff.mpr hl
  simp only [show wordWeight mode [] = 0 from rfl, add_zero, wordWeight_eq] at h
  simp only [order, wordWeight_eq]
  omega
end Matching
end Fermion
end
section
namespace Fermion.Matching
open LaurentPolynomial
noncomputable section
theorem weight_product_estimate {α : Type*} (mode : α → ℕ)
    (R : ℕ → ℤ → (ℕ → LaurentPolynomial ℤ) → Prop)
    (hC : ∀ c, R 0 c (fun _ ↦ C c))
    (hmul : ∀ {i j c d f g}, R i c f → R j d g → R (i+j) (c*d) (fun N ↦ f N * g N))
    (num : α → α → ℤ) (kern : ℕ → α → α → LaurentPolynomial ℤ)
    (l r : List α) (p : Matching l r)
    (hatom : ∀ x ∈ l, ∀ y ∈ r, R (mode x + mode y + 1) (num x y) (fun N ↦ kern N x y)) :
    R (p.poleOrder mode) (p.weight num) (fun N ↦ p.weight (kern N)) := by
  induction l generalizing r with
  | nil => simpa [poleOrder, weight] using hC 1
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · exact ih _ p (fun y hy ↦ hatom y (List.mem_cons_of_mem _ hy))
    · have htail := ih _ p (fun y hy z hz ↦
        hatom y (List.mem_cons_of_mem _ hy) z (List.mem_of_mem_eraseIdx hz))
      have hpair := hatom x List.mem_cons_self _ (List.getElem_mem j.isLt)
      have hsign := hC (((-1:ℤ)^l.length) * ((-1:ℤ)^j.val))
      have hprod := hmul (hmul hsign hpair) htail
      simpa only [poleOrder, weight, Nat.zero_add, map_mul, map_pow, map_neg, map_one,
        mul_assoc] using hprod
end
end Fermion.Matching
end
section
namespace Fermion.Matching
theorem weightPoleApprox (rev : Bool) (l r : List FieldLabel) (p : Matching l r)
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) :
    PoleApprox rev (p.poleOrder Prod.snd) (p.weight (fun x y ↦ kernelNumerator x.2 y.2))
      (fun N ↦ p.weight (fun x y ↦ if rev then -contractionPolynomial N y x
        else contractionPolynomial N x y)) := by
  apply weight_product_estimate Prod.snd (PoleApprox rev) (PoleApprox.constant rev)
    (fun h g ↦ PoleApprox.mul h g)
  intro x hx y hy
  have hxy := poleApprox_contractionPolynomial rev x.2 y.2
  obtain ⟨side, i⟩ := x
  obtain ⟨other, j⟩ := y
  have hs : side = false := hl _ hx
  have ht : other = true := hr _ hy
  subst side other
  exact hxy
end Fermion.Matching
end
section
noncomputable section
namespace Fermion
open Filter LaurentPolynomial
public def laurentAction (P : LaurentPolynomial ℤ) (f : ℤ → ℤ) (s : ℤ) : ℤ :=
  ∑ t ∈ P.coeff.support, f (s-t) * P.coeff t
theorem laurentAction_coeff (P Q : LaurentPolynomial ℤ) (s : ℤ) :
    (Q * P).coeff s = laurentAction P Q.coeff s := by
  simpa only [laurentAction, Finsupp.sum, sub_eq_add_neg] using
    AddMonoidAlgebra.coeff_mul_apply_right Q P s
theorem eventually_coeff_mul_residual (p : ℕ → LaurentPolynomial ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = f s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, (p N * P).coeff s = laurentAction P f s := by
  have hall : ∀ᶠ N : ℕ in atTop, ∀ t ∈ P.coeff.support, (p N).coeff (s-t) = f (s-t) :=
    (eventually_all_finset _).mpr (fun t _ => h (s-t))
  filter_upwards [hall] with N hN
  rw [laurentAction_coeff]
  exact Finset.sum_congr rfl fun t ht => congrArg (· * P.coeff t) (hN t ht)
theorem coeff_clear_pow (Q : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ((1 - T 1)^L * Q).coeff s = (kernelDifference^[L] Q.coeff) s := by
  induction L generalizing s with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul, Function.iterate_succ_apply']
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    simp only [kernelDifference, T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, ← ih]
    rw [show -(1 : ℤ) + s = s - 1 by omega]
private theorem eventually_kernelDifference_iterate (p : ℕ → ℤ → ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, p N s = f s) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, (kernelDifference^[L] (p N)) s = (kernelDifference^[L] f) s := by
  induction L generalizing s with
  | zero => exact h s
  | succ L ih =>
    filter_upwards [ih s, ih (s-1)] with N h₁ h₂
    simp only [Function.iterate_succ_apply', kernelDifference, h₁, h₂]
theorem eventually_coeff_clear_residual (p : ℕ → LaurentPolynomial ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = f s)
    (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s =
      laurentAction P (kernelDifference^[L] f) s := by
  simp_rw [← mul_assoc]
  apply eventually_coeff_mul_residual
  intro t
  simp_rw [coeff_clear_pow]
  exact eventually_kernelDifference_iterate (fun N => (p N).coeff) f h L t
theorem laurentAction_kernel_partial_cancellation (P : LaurentPolynomial ℤ) (L k : ℕ)
    (h : k ≤ L) (s : ℤ) :
    laurentAction P (kernelDifference^[L] (forwardKernel k)) s =
      laurentAction P (kernelDifference^[L] (reverseKernel k)) s := by
  rw [kernel_partial_cancellation L k h]
theorem laurentAction_kernel_full_delta (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    laurentAction P (kernelDifference^[L] (forwardKernel (L+1))) s -
      laurentAction P (kernelDifference^[L] (reverseKernel (L+1))) s =
      ∑ t ∈ P.coeff.support, P.coeff t := by
  unfold laurentAction
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [← sub_mul, kernel_full_delta, one_mul]
theorem iterate_kernelDifference_const_mul (a : ℤ) (f : ℤ → ℤ) (L : ℕ) :
    kernelDifference^[L] (fun s => a * f s) = fun s => a * (kernelDifference^[L] f) s := by
  induction L with
  | zero => rfl
  | succ L ih =>
    funext s
    simp only [Function.iterate_succ_apply', ih, kernelDifference, mul_sub]
theorem laurentAction_const_mul (P : LaurentPolynomial ℤ) (a : ℤ) (f : ℤ → ℤ) (s : ℤ) :
    laurentAction P (fun t => a * f t) s = a * laurentAction P f s := by
  simp only [laurentAction, Finset.mul_sum, mul_assoc]
theorem eventually_coeff_clear_residual_const_mul (p : ℕ → LaurentPolynomial ℤ)
    (a : ℤ) (f : ℤ → ℤ) (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * f s)
    (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s =
      a * laurentAction P (kernelDifference^[L] f) s := by
  simpa only [iterate_kernelDifference_const_mul, laurentAction_const_mul] using
    eventually_coeff_clear_residual p _ h P L s
theorem eventually_coeff_clear_partial (p q : ℕ → LaurentPolynomial ℤ) (a : ℤ)
    (k L : ℕ) (hk : k ≤ L)
    (hp : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * forwardKernel k s)
    (hq : ∀ s, ∀ᶠ N : ℕ in atTop, (q N).coeff s = a * reverseKernel k s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s -
      ((1 - T 1)^L * (q N * P)).coeff s = 0 := by
  filter_upwards [eventually_coeff_clear_residual_const_mul p a _ hp P L s,
    eventually_coeff_clear_residual_const_mul q a _ hq P L s] with N h₁ h₂
  rw [h₁, h₂, laurentAction_kernel_partial_cancellation P L k hk, sub_self]
theorem eventually_coeff_clear_full (p q : ℕ → LaurentPolynomial ℤ) (a : ℤ) (L : ℕ)
    (hp : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * forwardKernel (L+1) s)
    (hq : ∀ s, ∀ᶠ N : ℕ in atTop, (q N).coeff s = a * reverseKernel (L+1) s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s -
      ((1 - T 1)^L * (q N * P)).coeff s = a * ∑ t ∈ P.coeff.support, P.coeff t := by
  filter_upwards [eventually_coeff_clear_residual_const_mul p a _ hp P L s,
    eventually_coeff_clear_residual_const_mul q a _ hq P L s] with N h₁ h₂
  rw [h₁, h₂, ← mul_sub, laurentAction_kernel_full_delta]
end Fermion
end
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial Filter
private theorem sum_empty_residual (α β : State) :
    ∑ t ∈ (mixedNormal [] α β).coeff.support, (mixedNormal [] α β).coeff t =
      (if α = β then 1 else 0) := by
  by_cases h : α = β
  · simp only [mixedNormal, if_pos h, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.support_single _ (one_ne_zero : (1 : ℤ) ≠ 0), Finset.sum_singleton,
      Finsupp.single_eq_same]
  · simp [mixedNormal, h]
theorem Matching.eventually_clear_of_coeff {l r : List FieldLabel} (p : Matching l r)
    (hlen : l.length = r.length) (hne : l ≠ [])
    (f g : ℕ → LaurentPolynomial ℤ) (a : ℤ)
    (hf : ∀ t, ∀ᶠ N in atTop, (f N).coeff t = a * forwardKernel (p.poleOrder Prod.snd) t)
    (hg : ∀ t, ∀ᶠ N in atTop, (g N).coeff t = a * reverseKernel (p.poleOrder Prod.snd) t)
    (α β : State) (s : ℤ) :
    let L := order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
    let P := mixedNormal p.residual α β
    ∀ᶠ N in atTop, ((1-T 1)^L * (f N * P)).coeff s -
      ((1-T 1)^L * (g N * P)).coeff s =
      if p.residual = [] then a * (if α = β then 1 else 0) else 0 := by
  dsimp only
  by_cases hp : p.residual = []
  · have hk := p.poleOrder_eq_of_residual_nil Prod.snd hlen hne hp
    rw [hk] at hf hg
    simpa only [hp, ite_true, sum_empty_residual] using
      eventually_coeff_clear_full f g a _ hf hg (mixedNormal p.residual α β) s
  · simpa only [if_neg hp] using eventually_coeff_clear_partial f g a _ _
      (p.poleOrder_le_of_residual_ne_nil Prod.snd hlen hp) hf hg (mixedNormal p.residual α β) s
end Fermion
end
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial Filter
theorem Matching.eventually_clear_term {l r : List FieldLabel} (p : Matching l r)
    (hlen : l.length = r.length) (hne : l ≠ [])
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) (α β : State) (s : ℤ) :
    let L := order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
    let P := mixedNormal p.residual α β
    ∀ᶠ N in atTop, ((1-T 1)^L * (p.weight (contractionPolynomial N) * P)).coeff s -
      ((1-T 1)^L * (p.weight (fun x y => -contractionPolynomial N y x) * P)).coeff s =
      if p.residual = [] then p.weight (fun x y => kernelNumerator x.2 y.2) *
        (if α = β then 1 else 0) else 0 := by
  apply p.eventually_clear_of_coeff hlen hne
  · intro t
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      (Matching.weightPoleApprox false l r p hl hr).coeff t
  · intro t
    simpa only [↓reduceIte] using (Matching.weightPoleApprox true l r p hl hr).coeff t
end Fermion
end
end
section
namespace Fermion
open Finset LaurentPolynomial
private theorem multiplier_succ_succ (L a : ℕ) :
    multiplier (L+1) (a+1) = multiplier L (a+1) - multiplier L a := by
  simp only [multiplier, pow_succ, Nat.choose_succ_succ, Nat.cast_add]
  ring
theorem iterate_kernelDifference_eq_sum (f : ℤ → ℤ) (L : ℕ) (s : ℤ) :
    (kernelDifference^[L] f) s = ∑ a ∈ range (L+1), multiplier L a * f (s-a) := by
  induction L generalizing s with
  | zero => simp [multiplier]
  | succ L ih =>
    rw [Function.iterate_succ_apply', kernelDifference, ih, ih, sum_range_succ' (n := L+1)]
    simp_rw [multiplier_succ_succ, sub_mul]
    rw [sum_sub_distrib]
    have hsum : (∑ a ∈ range (L+1), multiplier L (a+1) * f (s-(a+1 : ℕ))) +
        multiplier L 0 * f (s-(0 : ℕ)) = ∑ a ∈ range (L+1), multiplier L a * f (s-a) := by
      rw [← sum_range_succ' (fun a ↦ multiplier L a * f (s-a))]
      rw [sum_range_succ]
      simp [multiplier]
    have hshift (a : ℕ) : s-(a+1 : ℕ) = s-1-a := by push_cast; ring
    simp only [hshift] at *
    simp only [multiplier, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.cast_zero, sub_zero] at *
    omega
theorem iterate_kernelDifference_eq_fin_sum (f : ℤ → ℤ) {L H : ℕ} (h : L ≤ H) (s : ℤ) :
    (kernelDifference^[L] f) s = ∑ a : Fin (H+1), multiplier L a * f (s-a) := by
  rw [iterate_kernelDifference_eq_sum, Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ multiplier L a * f (s-a))]
  apply sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
  · intro a ha
    have hla : L < a := by simpa using (mem_sdiff.mp ha).2
    simp [multiplier, Nat.choose_eq_zero_of_lt hla]
  · intro _ _
    rfl
theorem coeff_clear_pow_multiplier (f : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ((1 - T 1)^L * f).coeff s = ∑ a ∈ range (L+1), multiplier L a * f.coeff (s-a) := by
  rw [coeff_clear_pow, iterate_kernelDifference_eq_sum]
end Fermion
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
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

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Energy ===
section
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
open Finset Real
noncomputable section
public def fermionEnergy (s : Finset ℕ) : ℝ := ∑ i ∈ s, ((i : ℝ) + 1 / 2)
theorem fermionEnergy_nonneg (s : Finset ℕ) : 0 ≤ fermionEnergy s :=
  Finset.sum_nonneg (fun i _ ↦ by positivity)
theorem Fermion.weight_eq_twice_energy (s : State) : (weight s : ℝ) = 2 * fermionEnergy s := by
  simp only [weight, fermionEnergy, Nat.cast_sum, Finset.mul_sum, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
public def fermionStates (H : ℝ) : Finset (Finset ℕ) := Fermion.states ⌊2 * H⌋
@[simp] theorem mem_fermionStates {s : Finset ℕ} {H : ℝ} :
    s ∈ fermionStates H ↔ fermionEnergy s ≤ H := by
  rw [fermionStates, Fermion.mem_states, Int.le_floor, Int.cast_natCast,
    Fermion.weight_eq_twice_energy]
  constructor <;> intro h <;> linarith
theorem Fermion.states_eq_fermionStates (B : ℤ) : states B = fermionStates ((B : ℝ) / 2) := by
  rw [fermionStates, show 2 * ((B : ℝ) / 2) = B by ring, Int.floor_intCast]
public def fermionCount (H : ℝ) : ℕ := (fermionStates H).card
theorem fermionCount_pos {H : ℝ} (hH : 0 ≤ H) : 0 < fermionCount H :=
  Finset.card_pos.mpr ⟨∅, mem_fermionStates.mpr (by simpa [fermionEnergy] using hH)⟩
public def fermionLogPartition (a : ℝ) : ℝ :=
  ∑' i : ℕ, Real.log (1 + Real.exp (-a * ((i : ℝ) + 1 / 2)))
private theorem summable_modeWeight {a : ℝ} (ha : 0 < a) :
    Summable (fun i : ℕ ↦ Real.exp (-a * ((i : ℝ) + 1 / 2))) :=
  Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (fun _ ↦ by linarith)
theorem summable_fermionWeight {a : ℝ} (ha : 0 < a) :
    Summable (fun s : Finset ℕ ↦ Real.exp (-a * fermionEnergy s)) := by
  simpa only [fermionEnergy, Finset.mul_sum, Real.exp_sum] using
    summable_finsetProd_of_summable_nonneg (fun i ↦ Real.exp_nonneg _) (summable_modeWeight ha)
theorem tsum_fermionWeight {a : ℝ} (ha : 0 < a) :
    ∑' s : Finset ℕ, Real.exp (-a * fermionEnergy s) = Real.exp (fermionLogPartition a) := by
  rw [fermionLogPartition, Real.rexp_tsum_eq_tprod (fun _ ↦ by positivity)
    (Real.summable_log_one_add_of_summable (summable_modeWeight ha)),
    tprod_one_add (summable_finsetProd_of_summable_nonneg (fun _ ↦ Real.exp_nonneg _)
      (summable_modeWeight ha))]
  simp only [fermionEnergy, Finset.mul_sum, Real.exp_sum]
theorem fermionCount_le_exp {a : ℝ} (ha : 0 < a) (H : ℝ) :
    (fermionCount H : ℝ) ≤ Real.exp (a * H + fermionLogPartition a) := by
  have hsum := (summable_fermionWeight ha).sum_le_tsum (fermionStates H)
    (fun s _ ↦ (Real.exp_pos _).le)
  rw [tsum_fermionWeight ha] at hsum
  have hmin : ∑ s ∈ fermionStates H, Real.exp (-a * H) ≤
      ∑ s ∈ fermionStates H, Real.exp (-a * fermionEnergy s) :=
    Finset.sum_le_sum fun s hs ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (mem_fermionStates.mp hs) (by linarith))
  have h := hmin.trans hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  rw [Real.exp_add]
  simpa [fermionCount, ← Real.exp_add, mul_assoc, mul_comm (Real.exp (a * H))] using
    mul_le_mul_of_nonneg_right h (Real.exp_pos (a * H)).le
end
end
section
open Filter Real
open scoped Topology
private theorem exists_tilt_near_one {s c : ℝ} (hc : c < 2 * s) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ c < s * q + s * q ^ 3 := by
  have ht : Tendsto (fun q : ℝ ↦ s * q + s * q ^ 3) (𝓝[<] 1) (𝓝 (2 * s)) := by
    have h : Continuous (fun q : ℝ ↦ s * q + s * q ^ 3) := by fun_prop
    simpa [two_mul] using h.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Iio 1))
  have hp : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q := nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)
  have hlt : ∀ᶠ q : ℝ in 𝓝[<] 1, q < 1 := self_mem_nhdsWithin
  exact (hp.and (hlt.and (ht.eventually (eventually_gt_nhds hc)))).exists
theorem tendsto_log_fermionCount_div_sqrt_of_partition {A : ℝ} (hA : 0 < A)
    (hF : ∀ k : ℝ, 0 < k → Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X)
      atTop (𝓝 (A / k)))
    (hlower : ∀ q : ℝ, 0 < q → q < 1 → ∀ᶠ X : ℝ in atTop,
      fermionLogPartition ((√A / q) / X) + (√A * q ^ 3) * X - log 2 ≤
        log (fermionCount (X ^ 2))) :
    Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 (2 * √A)) := by
  have hs : 0 < √A := sqrt_pos.mpr hA
  have hsq := sq_sqrt hA.le
  have hX : ∀ᶠ X : ℝ in atTop, 0 < X := eventually_gt_atTop 0
  have hscaled : Tendsto (fun X : ℝ ↦ log (fermionCount (X ^ 2)) / X) atTop (𝓝 (2 * √A)) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      obtain ⟨q, hq, hq1, hqc⟩ := exists_tilt_near_one hc
      have hquot : A / (√A / q) = √A * q := by field_simp; nlinarith
      have hzero : Tendsto (fun X : ℝ ↦ log 2 / X) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have ht := ((hF (√A / q) (div_pos hs hq)).add_const (√A * q ^ 3)).sub hzero
      rw [hquot, sub_zero] at ht
      filter_upwards [ht.eventually (eventually_gt_nhds hqc), hlower q hq hq1, hX] with X h₁ h₂ hpos
      apply lt_of_lt_of_le h₁
      calc
        fermionLogPartition ((√A / q) / X) / X + √A * q ^ 3 - log 2 / X =
            (fermionLogPartition ((√A / q) / X) + (√A * q ^ 3) * X - log 2) / X := by
              field_simp
        _ ≤ _ := div_le_div_of_nonneg_right h₂ hpos.le
    · intro c hc
      have ht := (hF (√A) hs).const_add (√A)
      have heq : √A + A / √A = 2 * √A := by field_simp; nlinarith
      rw [heq] at ht
      filter_upwards [ht.eventually (eventually_lt_nhds hc), hX] with X hbound hpos
      apply lt_of_le_of_lt _ hbound
      have hcount : 0 < (fermionCount (X ^ 2) : ℝ) := by
        exact_mod_cast fermionCount_pos (sq_nonneg X)
      have hlog := (log_le_log hcount (fermionCount_le_exp (div_pos hs hpos) (X ^ 2)))
      rw [log_exp] at hlog
      calc
        log (fermionCount (X ^ 2)) / X ≤
            ((√A / X) * X ^ 2 + fermionLogPartition (√A / X)) / X :=
              div_le_div_of_nonneg_right hlog hpos.le
        _ = √A + fermionLogPartition (√A / X) / X := by field_simp
  apply (hscaled.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
  simp [Function.comp_apply, sq_sqrt hH]
theorem tendsto_logb_fermionCount_div_sqrt_of_log {L : ℝ}
    (h : Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 L)) :
    Tendsto (fun H : ℝ ↦ logb 2 (fermionCount H) / √H) atTop (𝓝 (L / log 2)) := by
  simpa only [logb, div_right_comm (log _) (log 2)] using h.div_const (log 2)
end
section
noncomputable section
section
open MeasureTheory Real Set Filter Topology
public def fermionProfile (x : ℝ) : ℝ := log (1 + exp (-x))
public def fermionFreeEnergy : ℝ := ∫ x in Ioi (0 : ℝ), fermionProfile x
theorem fermionProfile_pos (x : ℝ) : 0 < fermionProfile x :=
  log_pos (by simpa using exp_pos (-x))
private theorem antitone_fermionProfile : Antitone fermionProfile := by
  intro x y hxy
  exact log_le_log (by positivity) (add_le_add_right (exp_le_exp.mpr (neg_le_neg hxy)) 1)
private theorem summable_profile_nat {a : ℝ} (ha : 0 < a) :
    Summable (fun i : ℕ ↦ fermionProfile (a * i)) := by
  simpa only [fermionProfile, neg_mul] using Real.summable_log_one_add_of_summable
    (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (fun i : ℕ ↦ le_refl (i : ℝ)))
private theorem integrable_profile_scaled {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ fermionProfile (a * x)) (Ioi 0) :=
  (antitone_fermionProfile.comp_monotone (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha.le)).antitoneOn (Ici 0)
    |>.integrableOn_Ioi_zero_of_summable (summable_profile_nat ha) (fun x _ ↦ (fermionProfile_pos (a * x)).le)
theorem fermionFreeEnergy_pos : 0 < fermionFreeEnergy := by
  have hi : IntegrableOn fermionProfile (Ioi 0) := by
    simpa using integrable_profile_scaled zero_lt_one
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x ↦ (fermionProfile_pos x).le) hi).mpr
  have hs : Function.support fermionProfile = univ :=
    Set.eq_univ_of_forall fun x ↦ (fermionProfile_pos x).ne'
  rw [hs, univ_inter]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi
theorem fermionLogPartition_integral_bounds {a : ℝ} (ha : 0 < a) :
    fermionFreeEnergy - a * fermionProfile 0 ≤ a * fermionLogPartition a ∧
    a * fermionLogPartition a ≤ fermionFreeEnergy + a * fermionProfile 0 := by
  let F (x : ℝ) := fermionProfile (a * x)
  have anti : Antitone F := antitone_fermionProfile.comp_monotone
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha.le)
  have nonneg (x : ℝ) : 0 ≤ F x := (fermionProfile_pos _).le
  have hs : Summable (fun i : ℕ ↦ F i) := summable_profile_nat ha
  have hm : Summable (fun i : ℕ ↦ F (i + 1 / 2)) :=
    hs.of_nonneg_of_le (fun i ↦ nonneg _) (fun i ↦ anti (by linarith))
  have hl : ∑' i : ℕ, F (i + 1 / 2) ≤ ∑' i : ℕ, F i :=
    hm.tsum_le_tsum (fun i ↦ anti (by linarith)) hs
  have hr : ∑' i : ℕ, F (i + 1 : ℕ) ≤ ∑' i : ℕ, F (i + 1 / 2) :=
    (summable_nat_add_iff 1 |>.mpr hs).tsum_le_tsum (fun i ↦ anti (by push_cast; linarith)) hm
  have h₁ := (anti.antitoneOn (Ici 0)).tsum_le_integral (integrable_profile_scaled ha) (fun x _ ↦ nonneg x)
  have h₂ := (anti.antitoneOn (Ici 0)).integral_le_tsum hs (fun x _ ↦ nonneg x)
  have heq := hs.tsum_eq_zero_add
  have hi : a * (∫ x in Ioi 0, F x) = fermionFreeEnergy := by
    unfold F
    rw [integral_comp_mul_left_Ioi fermionProfile _ ha, smul_eq_mul, mul_inv_cancel_left₀ ha.ne', mul_zero]
    rfl
  have hmEq : (∑' i : ℕ, F (i + 1 / 2)) = fermionLogPartition a := by
    simp only [F, fermionProfile, fermionLogPartition, neg_mul]
  have hF : F 0 = fermionProfile 0 := by simp [F]
  rw [← hmEq, ← hi, ← hF]
  constructor
  · rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ ha.le
    change (∑' i : ℕ, F (i : ℝ)) = F (0 : ℕ) + ∑' i : ℕ, F (i + 1 : ℕ) at heq
    norm_cast at heq
    linarith
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith
theorem tendsto_fermionFreeEnergy :
    Tendsto (fun a : ℝ ↦ a * fermionLogPartition a) (𝓝[>] 0) (𝓝 fermionFreeEnergy) := by
  have h0 : Tendsto (fun a : ℝ ↦ a * fermionProfile 0) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const
      (fermionProfile 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h0.const_sub fermionFreeEnergy) (by simpa using h0.const_add fermionFreeEnergy)
  · filter_upwards [self_mem_nhdsWithin] with a ha using (fermionLogPartition_integral_bounds ha).1
  · filter_upwards [self_mem_nhdsWithin] with a ha using (fermionLogPartition_integral_bounds ha).2
end
end
end
section
open Filter Real
open scoped Topology
theorem eventually_exp_le_exp_div_of_rate {F G : ℝ → ℝ} {c : ℝ} (hc : c < 0)
    (h : Tendsto (fun X ↦ (F X - G X) / X) atTop (𝓝 c)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ X in atTop, exp (F X) ≤ exp (G X) / d := by
  have hz : Tendsto (fun X : ℝ ↦ -log d / X) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-log d)
  filter_upwards [h.eventually_lt hz hc, eventually_gt_atTop (0 : ℝ)] with X hX hpos
  have hsub := (div_lt_div_iff_of_pos_right hpos).mp hX
  rw [← exp_log hd, ← exp_sub]
  exact exp_le_exp.mpr (by linarith)
private theorem eventually_fermion_tilt {A k t w : ℝ} (hk : 0 < k) (ht : 0 < t)
    (hF : ∀ k : ℝ, 0 < k →
      Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (A / k)))
    (hgap : (t - k) * w + A / t - A / k < 0) :
    ∀ᶠ X : ℝ in atTop, exp ((t / X - k / X) * (w * X ^ 2) + fermionLogPartition (t / X)) ≤
      exp (fermionLogPartition (k / X)) / 4 := by
  apply eventually_exp_le_exp_div_of_rate hgap _ (by norm_num)
  refine (((hF t ht).const_add ((t - k) * w)).sub (hF k hk)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  field_simp
theorem eventually_fermion_tilt_tails {A q : ℝ} (hA : 0 < A)
    (hF : ∀ k : ℝ, 0 < k →
      Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (A / k)))
    (hq : 0 < q) (hq1 : q < 1) :
    let k := sqrt A / q
    let a := q * k
    let b := k / q
    ∀ᶠ X : ℝ in atTop, 0 < X ∧
      exp ((b / X - k / X) * (q ^ 4 * X ^ 2) + fermionLogPartition (b / X)) ≤
        exp (fermionLogPartition (k / X)) / 4 ∧
      exp ((a / X - k / X) * X ^ 2 + fermionLogPartition (a / X)) ≤
        exp (fermionLogPartition (k / X)) / 4 := by
  dsimp only
  let k := sqrt A / q
  have hk : 0 < k := div_pos (sqrt_pos.mpr hA) hq
  have hAk : A = (q * k) ^ 2 := by
    rw [show q * k = sqrt A by dsimp [k]; field_simp, sq_sqrt hA.le]
  have gap₁ : (k / q - k) * q ^ 4 + A / (k / q) - A / k < 0 := by
    rw [show (k / q - k) * q ^ 4 + A / (k / q) - A / k = -(1 - q) ^ 2 * k * q ^ 2 by
      rw [hAk]; field_simp; ring]
    have hp : 0 < (1 - q) ^ 2 * k * q ^ 2 := by positivity
    linarith
  have gap₂ : (q * k - k) * 1 + A / (q * k) - A / k < 0 := by
    rw [show (q * k - k) * 1 + A / (q * k) - A / k = -(1 - q) ^ 2 * k by
      rw [hAk]; field_simp; ring]
    have hp : 0 < (1 - q) ^ 2 * k := by positivity
    linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_fermion_tilt hk (div_pos hk hq) hF gap₁,
    eventually_fermion_tilt hk (mul_pos hq hk) hF gap₂] with X hX h₁ h₂
  exact ⟨hX, h₁, by simpa only [one_mul] using h₂⟩
end
section
open Real
theorem fermionPartition_le_window {a w b : ℝ} (ha : 0 < a) (haw : a < w) (hwb : w < b)
    (L H : ℝ) : exp (fermionLogPartition w) ≤
    exp ((b - w) * L + fermionLogPartition b) + fermionCount H * exp (-w * L) +
      exp ((a - w) * H + fermionLogPartition a) := by
  classical
  let mid (s : Finset ℕ) := if s ∈ fermionStates H then exp (-w * L) else 0
  have hm : HasSum mid ((fermionCount H : ℝ) * exp (-w * L)) := by
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := fermionStates H) (f := mid)
      (fun s hs ↦ by simp only [mid, hs, ↓reduceIte])
    have hh : ∑ s ∈ fermionStates H, mid s = (fermionCount H : ℝ) * exp (-w * L) := calc
      _ = ∑ _s ∈ fermionStates H, exp (-w * L) :=
        Finset.sum_congr rfl (fun s hs ↦ by simp only [mid, hs, ↓reduceIte])
      _ = _ := by simp [fermionCount]
    exact hh ▸ h
  have hw (c : ℝ) (hc : 0 < c) : HasSum (fun s : Finset ℕ ↦ exp (-c * fermionEnergy s))
      (exp (fermionLogPartition c)) := tsum_fermionWeight hc ▸ (summable_fermionWeight hc).hasSum
  have hb := ((hw b (ha.trans (haw.trans hwb))).mul_left (exp ((b - w) * L)))
  have hr := ((hw a ha).mul_left (exp ((a - w) * H)))
  rw [exp_add, exp_add]
  apply hasSum_le _ (hw w (ha.trans haw)) ((hb.add hm).add hr)
  intro s
  have hmid : 0 ≤ mid s := by simp only [mid]; split <;> positivity
  have hlow : 0 ≤ exp ((b - w) * L) * exp (-b * fermionEnergy s) := by positivity
  have hhigh : 0 ≤ exp ((a - w) * H) * exp (-a * fermionEnergy s) := by positivity
  rcases le_total (fermionEnergy s) L with h | h
  · have he : -w * fermionEnergy s ≤ (b - w) * L + -b * fermionEnergy s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hwb.le) (sub_nonneg.mpr h)]
    have hh := Real.exp_le_exp.mpr he
    rw [exp_add] at hh
    linarith
  by_cases hs : fermionEnergy s ≤ H
  · have hle : exp (-w * fermionEnergy s) ≤ mid s := by
      simp only [mid, mem_fermionStates.mpr hs, ↓reduceIte]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith))
    linarith
  · have he : -w * fermionEnergy s ≤ (a - w) * H + -a * fermionEnergy s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr haw.le) (sub_nonneg.mpr (le_of_not_ge hs))]
    have hh := Real.exp_le_exp.mpr he
    rw [exp_add] at hh
    linarith
end
section
open Filter Real
open scoped Topology
private theorem tendsto_fermionLogPartition_scaled (k : ℝ) (hk : 0 < k) :
    Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (fermionFreeEnergy / k)) := by
  have ht : Tendsto (fun X : ℝ ↦ k / X) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.const_div_atTop k, (eventually_gt_atTop (0 : ℝ)).mono
      (fun _ hx ↦ div_pos hk hx)⟩
  refine ((tendsto_fermionFreeEnergy.comp ht).div_const k).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
  dsimp only [Function.comp_apply]
  field_simp
private theorem eventually_fermionCount_sqrt_lower (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ∀ᶠ X : ℝ in atTop, fermionLogPartition ((√fermionFreeEnergy / q) / X) +
      (√fermionFreeEnergy * q ^ 3) * X - log 2 ≤ log (fermionCount (X ^ 2)) := by
  let k := √fermionFreeEnergy / q
  let a := q * k
  let b := k / q
  have hk : 0 < k := div_pos (sqrt_pos.mpr fermionFreeEnergy_pos) hq
  have ha : 0 < a := mul_pos hq hk
  have haw : a < k := by dsimp [a]; nlinarith [mul_pos (sub_pos.mpr hq1) hk]
  have hwb : k < b := (lt_div_iff₀ hq).mpr (by simpa [mul_comm] using haw)
  filter_upwards [eventually_fermion_tilt_tails fermionFreeEnergy_pos
    tendsto_fermionLogPartition_scaled hq hq1] with X ⟨hX, hlow, hhigh⟩
  have hwindow := fermionPartition_le_window (div_pos ha hX)
    ((div_lt_div_iff_of_pos_right hX).mpr haw) ((div_lt_div_iff_of_pos_right hX).mpr hwb)
    (q ^ 4 * X ^ 2) (X ^ 2)
  have half : exp (fermionLogPartition (k / X)) / 2 ≤
      (fermionCount (X ^ 2) : ℝ) * exp (-(k / X) * (q ^ 4 * X ^ 2)) := by
    linarith only [hwindow, hlow, hhigh]
  have key : -(k / X) * (q ^ 4 * X ^ 2) = -((√fermionFreeEnergy * q ^ 3) * X) := by
    dsimp [k]
    field_simp
  rw [key, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at half
  rw [le_log_iff_exp_le (by exact_mod_cast fermionCount_pos (sq_nonneg X)), exp_sub, exp_add,
    exp_log (by norm_num : (0 : ℝ) < 2)]
  linarith only [half]
theorem tendsto_log_fermionCount_div_sqrt :
    Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 (2 * √fermionFreeEnergy)) :=
  tendsto_log_fermionCount_div_sqrt_of_partition fermionFreeEnergy_pos
    tendsto_fermionLogPartition_scaled eventually_fermionCount_sqrt_lower
theorem tendsto_logb_fermionCount_div_sqrt :
    Tendsto (fun H : ℝ ↦ logb 2 (fermionCount H) / √H) atTop
      (𝓝 (2 * √fermionFreeEnergy / log 2)) :=
  tendsto_logb_fermionCount_div_sqrt_of_log tendsto_log_fermionCount_div_sqrt
end
section
namespace Fermion
open Filter Real
open scoped Topology
theorem tendsto_label_log_of_states {H : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun n : ℕ ↦ logb 2 ((states (H n)).card) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ logb 2 (Fintype.card (Label (H n))) / n) atTop (𝓝 t) := by
  have hcount : ∀ᶠ n : ℕ in atTop, 2 ≤ (states (H n)).card := by
    filter_upwards [h.eventually (eventually_gt_nhds ht)] with n hn
    by_contra! hsmall
    interval_cases (states (H n)).card <;> simp at hn
  have hbounds : ∀ᶠ n : ℕ in atTop,
      logb 2 (states (H n)).card - 1 ≤ logb 2 (Fintype.card (Label (H n))) ∧
      logb 2 (Fintype.card (Label (H n))) ≤ logb 2 (states (H n)).card := by
    filter_upwards [hcount] with n hn
    rw [card_label]
    have hc : (2 : ℝ) ≤ (states (H n)).card := by exact_mod_cast hn
    have hp : (0 : ℝ) < (states (H n)).card - 1 := by linarith
    rw [Nat.cast_sub (by omega : 1 ≤ (states (H n)).card), Nat.cast_one]
    constructor
    · have hhalf := logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
          (show 0 < ((states (H n)).card : ℝ) / 2 by positivity)
          (show ((states (H n)).card : ℝ) / 2 ≤ (states (H n)).card - 1 by linarith)
      simpa [logb_div (show ((states (H n)).card : ℝ) ≠ 0 by positivity) (by norm_num : (2 : ℝ) ≠ 0),
        logb_self_eq_one] using hhalf
    · exact logb_le_logb_of_le (by norm_num) hp (by linarith)
  have hlow := h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h
  · filter_upwards [hbounds] with n hn
    simpa only [sub_div] using div_le_div_of_nonneg_right hn.1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  · filter_upwards [hbounds] with n hn
    exact div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg n)
theorem tendsto_logb_cube_overhead {H : ℕ → ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hH : ∀ n : ℕ, (H n : ℝ) ≤ q * (n : ℝ) ^ 2) :
    Tendsto (fun n : ℕ ↦ logb 2 ((H n + 1 : ℕ) ^ 3) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ logb 2 (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hup := (tendsto_const_div_atTop_nhds_zero_nat (logb 2 (q + 1))).add (hlog.const_mul 2)
  have hupper := hup.const_mul 3
  simp only [mul_zero, add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Filter.Eventually.of_forall fun n ↦ div_nonneg
      (logb_nonneg (by norm_num) (by exact_mod_cast (Nat.one_le_pow 3 _ (by omega) : 1 ≤ (H n + 1) ^ 3)))
      (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hq' : 0 < q + 1 := by linarith
    have hm := logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
      (show 0 < (H n : ℝ) + 1 by positivity)
      (show (H n : ℝ) + 1 ≤ (q + 1) * (n : ℝ) ^ 2 by nlinarith [hH n])
    rw [logb_mul hq'.ne' (by positivity), logb_pow] at hm
    push_cast
    rw [logb_pow]
    push_cast at hm ⊢
    have hh := div_le_div_of_nonneg_right hm (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simpa only [add_div, mul_div_assoc] using
      mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3)
end Fermion
end
section
noncomputable section
namespace Fermion
open Filter Real
open scoped Topology
private abbrev countCoefficient : ℝ := 2 * √fermionFreeEnergy / log 2
private theorem countCoefficient_pos : 0 < countCoefficient :=
  div_pos (mul_pos (by norm_num) (sqrt_pos.mpr fermionFreeEnergy_pos)) (log_pos (by norm_num))
private theorem tendsto_natCast_sq :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
private theorem tendsto_floor_scaled (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (⌊a * (n : ℝ) ^ 2⌋ : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  have he : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_sq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub he)
    (tendsto_const_nhds (x := a))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hn', sub_mul, inv_mul_cancel₀ hn'.ne']
    linarith [Int.lt_floor_add_one (a * (n : ℝ)^2)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
private theorem tendsto_states_log {B : ℕ → ℤ} {w : ℝ} (hw : 0 < w)
    (hB : Tendsto (fun n : ℕ ↦ (B n : ℝ) / 2 / (n : ℝ)^2) atTop
      (𝓝 (w / countCoefficient ^ 2))) :
    Tendsto (fun n : ℕ ↦ logb 2 ((states (B n)).card) / n) atTop (𝓝 (√w)) := by
  have hc := countCoefficient_pos
  let X (n : ℕ) : ℝ := (B n : ℝ) / 2
  have hp : 0 < w / countCoefficient ^ 2 := by positivity
  have hX : Tendsto X atTop atTop := by
    refine (hB.pos_mul_atTop hp tendsto_natCast_sq).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hs : Tendsto (fun n : ℕ ↦ √(X n) / n) atTop (𝓝 (√w / countCoefficient)) := by
    simpa only [Real.sqrt_div (show 0 ≤ w from hw.le), Real.sqrt_sq hc.le,
      Real.sqrt_div' _ (sq_nonneg (_ : ℝ)), Real.sqrt_sq (Nat.cast_nonneg _)] using hB.sqrt
  have ha := (tendsto_logb_fermionCount_div_sqrt.comp hX).mul hs
  change Tendsto _ _ (𝓝 (countCoefficient * (√w / countCoefficient))) at ha
  rw [show countCoefficient * (√w / countCoefficient) = √w by rw [mul_comm, div_mul_cancel₀ _ hc.ne']] at ha
  refine ha.congr' ?_
  filter_upwards [hX.eventually_gt_atTop 0] with n hn
  change logb 2 (fermionCount (X n)) / √(X n) * (√(X n) / n) = _
  rw [states_eq_fermionStates]
  unfold fermionCount
  field_simp [ne_of_gt (sqrt_pos.mpr hn)]
  rfl
private def scaledCutoff (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋₊
private def scaledShift (δ : ℝ) (n : ℕ) : ℤ :=
  ⌊(δ / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋
private theorem scaledCutoff_le (x : ℝ) (n : ℕ) :
    (scaledCutoff x n : ℝ) ≤ (2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ)^2 :=
  Nat.floor_le (by positivity)
private theorem tendsto_scaledCutoff (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (scaledCutoff x n : ℝ) / 2 / (n : ℝ)^2) atTop
      (𝓝 (x ^ 2 / countCoefficient ^ 2)) := by
  have h := ((tendsto_nat_floor_mul_div_atTop
    (show 0 ≤ 2 * x ^ 2 / countCoefficient ^ 2 by positivity)).comp tendsto_natCast_sq).div_const 2
  convert h using 1
  · funext n
    dsimp [scaledCutoff]
    ring
  · congr 1
    ring
private theorem tendsto_scaledShift (δ : ℝ) :
    Tendsto (fun n : ℕ ↦ (scaledShift δ n : ℝ) / (n : ℝ)^2) atTop
      (𝓝 (δ / countCoefficient ^ 2)) :=
  tendsto_floor_scaled _
private theorem tendsto_shifted_cutoffs (t u δ : ℝ) :
    Tendsto (fun n : ℕ ↦ (((scaledCutoff u n : ℤ) + scaledCutoff t n +
      2 * scaledShift δ n : ℤ) : ℝ) / 2 / (n : ℝ)^2) atTop
        (𝓝 ((t^2 + u^2 + δ) / countCoefficient ^ 2)) ∧
    Tendsto (fun n : ℕ ↦ (((scaledCutoff u n : ℤ) + scaledCutoff t n -
      2 * scaledShift δ n : ℤ) : ℝ) / 2 / (n : ℝ)^2) atTop
        (𝓝 ((t^2 + u^2 - δ) / countCoefficient ^ 2)) := by
  have h := (tendsto_scaledCutoff t).add (tendsto_scaledCutoff u)
  constructor
  · convert h.add (tendsto_scaledShift δ) using 1
    · funext n
      push_cast
      ring
    · congr 1
      ring
  · convert h.sub (tendsto_scaledShift δ) using 1
    · funext n
      push_cast
      ring
    · congr 1
      ring
private theorem eventually_dim_pos {D : ℕ → ℕ} {l : ℝ} (hl : 0 < l)
    (h : Tendsto (fun n : ℕ ↦ logb 2 (D n) / n) atTop (𝓝 l)) :
    ∀ᶠ n in atTop, 0 < D n := by
  filter_upwards [h.eventually_const_lt hl] with n hn
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hn
private theorem tendsto_logb_product {D Q : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (hD : Tendsto (fun n : ℕ ↦ logb 2 (D n) / n) atTop (𝓝 w))
    (hQ : Tendsto (fun n : ℕ ↦ logb 2 (Q n) / n) atTop (𝓝 0)) (hq : ∀ n, 0 < Q n) :
    Tendsto (fun n : ℕ ↦ logb 2 (Q n * D n : ℕ) / n) atTop (𝓝 w) := by
  refine (by simpa using hQ.add hD : Tendsto _ _ (𝓝 w)).congr' ?_
  filter_upwards [eventually_dim_pos hw hD] with n hn
  simp only [Nat.cast_mul, logb_mul (b := 2) (x := (Q n : ℝ)) (y := (D n : ℝ))
    (by exact_mod_cast (hq n).ne') (by exact_mod_cast hn.ne'), add_div]
theorem exists_scaled_dimensions (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2 + u^2) < δ) (hhi : δ < t^2 + u^2) :
    ∃ (H E : ℕ → ℕ) (s : ℕ → ℤ),
      (∀ᶠ n in atTop, 0 < Fintype.card (Label (H n)) ∧ 0 < (states (E n)).card) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (Fintype.card (Label (H n))) / n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ ↦ logb 2 ((states (E n)).card) / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (((H n+1)^3 * (states ((E n : ℤ) + H n + 2*s n)).card : ℕ)) / n)
        atTop (𝓝 (√(t^2 + u^2 + δ))) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (((H n+1)^3 * (states ((E n : ℤ) + H n - 2*s n)).card : ℕ)) / n)
        atTop (𝓝 (√(t^2 + u^2 - δ))) := by
  let H := scaledCutoff t
  let E := scaledCutoff u
  let s := scaledShift δ
  have hstate (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n : ℕ ↦ logb 2 ((states (scaledCutoff x n)).card) / n) atTop (𝓝 x) := by
    have hx' := @tendsto_states_log (fun n ↦ (scaledCutoff x n : ℤ)) (x^2) (by positivity)
      (by simpa only [Int.cast_natCast] using tendsto_scaledCutoff x)
    simpa only [sqrt_sq hx.le] using hx'
  have hlabel := tendsto_label_log_of_states ht (hstate t ht)
  have htag := tendsto_logb_cube_overhead (by positivity : 0 ≤ 2 * t^2 / countCoefficient^2)
    (scaledCutoff_le t)
  obtain ⟨hp, hm⟩ := tendsto_shifted_cutoffs t u δ
  refine ⟨H, E, s, (eventually_dim_pos ht hlabel).and (eventually_dim_pos hu (hstate u hu)),
    hlabel, hstate u hu, ?_, ?_⟩
  · exact tendsto_logb_product (sqrt_pos.mpr (by linarith)) (tendsto_states_log (by linarith) hp)
      (by simpa only [H, Nat.cast_pow] using htag) (fun _ ↦ by positivity)
  · exact tendsto_logb_product (sqrt_pos.mpr (by linarith)) (tendsto_states_log (by linarith) hm)
      (by simpa only [H, Nat.cast_pow] using htag) (fun _ ↦ by positivity)
end Fermion
end
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
public structure FieldLogPrice (K : Type) [Field K] (S : Type) where
  val : ∀ {X : Type} [Finite X], Layout S X → (X → K) → ℝ
  d : Distance S
  penalty : ℝ
  penalty_nonneg : 0 ≤ penalty
  restriction : ∀ {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S X} {T : X → K} {M : Layout S Y} {U : Y → K},
    U ≠ 0 → L.Res T M U → val M U ≤ val L T
  prod : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T : X → K} {U : Y → K},
    T ≠ 0 → U ≠ 0 → val (L.prod M) (tmul T U) = val L T + val M U
  pow : ∀ {X : Type} [Finite X] (L : Layout S X) {T : X → K},
    T ≠ 0 → ∀ n, val (L.pow n) (tpow T n) = n * val L T
  wire : ∀ (s t : S) (X : Type) [Finite X] [Nonempty X],
    val (Layout.wire s t X) (wire X K) = d s t * bits X
  add : ∀ {X : Type} [Finite X] (L : Layout S X) {T U : X → K},
    T ≠ 0 → U ≠ 0 → T + U ≠ 0 → val L (T + U) ≤ max (val L T) (val L U) + penalty
open Filter Topology
variable {K : Type} [Field K]
public abbrev W (K : Type) [Field K] (X : Type) := wire X K
public abbrev wl {S : Type} := @Layout.wire S
public abbrev Quad (X Y : Type) := (X × X) × (Y × Y)
public def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)
variable {X Y R R' : Type}
public structure Cut (K : Type) (X Y R : Type) where
  left : X → Y → R → K
  right : X → Y → R → K
public def Cut.eval [Fintype R] (f : Cut K X Y R) (q : Quad X Y) : K :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r
public def Works [Fintype R] [Fintype R'] (f : Cut K X Y R) (g : Cut K X Y R') :=
  tmul (W K X) (W K Y) = f.eval + g.eval ∘ rev
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
public def CutSizes (K : Type) [Field K] (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut K X Y R) (g : Cut K X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g
theorem shifted (K : Type) [Field K] (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hl : -(t^2 + u^2) < δ) (hr : δ < t^2 + u^2) :
    ∃ x y r r' : ℕ → ℝ,
      Tendsto x atTop (𝓝 t) ∧ Tendsto y atTop (𝓝 u) ∧
      Tendsto r atTop (𝓝 (Real.sqrt (t^2 + u^2 + δ))) ∧
      Tendsto r' atTop (𝓝 (Real.sqrt (t^2 + u^2 - δ))) ∧
      ∀ᶠ n in atTop, CutSizes K (x n) (y n) (r n) (r' n) n := by
  obtain ⟨H,E,s, _, hx,hy,hp,hm⟩ := exists_scaled_dimensions t u δ ht hu hl hr
  refine ⟨_,_,_,_, hx,hy,hp,hm, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨B,hB⟩ := pairing_left_inverse (H n)
  have h := coefficientIdentity_of_truncated
    (truncatedIdentity_of_laurent laurentCrossingIdentity)
  obtain ⟨F,hF⟩ := exists_integral_factors h
    (fun i j hij => by simp [pairing, stateMinor, Ne.symm hij]) (H n) (E n) (s n) B hB
  refine ⟨_,_,_,_, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun i a k => F.plusLeft i a k, fun j b k => F.plusRight j b k⟩,
    ⟨fun i a k => F.minusLeft i a k, fun j b k => F.minusRight j b k⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [bits_eq, div_mul_cancel₀ _ (by positivity)]
  · rw [Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · funext ⟨⟨i,j⟩,a,b⟩
    by_cases he : a = b <;> by_cases he' : i = j <;>
      simpa [W, wire, Cut.eval, rev, Factors.entry, he, he'] using congrArg (Int.cast : ℤ → K) (hF i j a b).symm
theorem nonempty_of_bits_eq {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x)
    (he : bits X = x * n) : Nonempty X := by
  by_contra! he'
  rw [bits_subsingleton] at he
  exact (mul_pos hx (by exact_mod_cast hn)).ne he
public def Cut.sub {X' : Type} (f : Cut K X Y R) (i : X' → X) : Cut K X' Y R :=
  ⟨f.left ∘ i, f.right ∘ i⟩
theorem Works.sub {X' : Type} [Fintype R] [Fintype R'] {f : Cut K X Y R} {g : Cut K X Y R'}
    (h : Works f g) {i : X' → X} (hi : Function.Injective i) :
    Works (f.sub i) (g.sub i) := by
  funext ⟨⟨a,b⟩,q⟩
  classical
  have he : W K X' (a,b) = W K X (i a, i b) := if_congr hi.eq_iff.symm rfl rfl
  rw [tmul_apply, he]
  exact congrFun h ((i a, i b), q)
theorem unbalanced (K : Type) [Field K] (X : Type) [Fintype X] (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∃ (Y R R' : Type) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
        (_ : Nonempty Y) (_ : Nonempty R) (_ : Nonempty R')
        (f : Cut K (Fin n → X) Y R) (g : Cut K (Fin n → X) Y R'),
        Works f g ∧ bits R ≤ bits Y + (c + ε)*n ∧ bits R' ≤ bits Y + (-c + ε)*n := by
  obtain ⟨t,htx,htc⟩ := exists_gt (max (bits X) |c|) |>.imp fun _ => max_lt_iff.mp
  have ht := (bits_nonneg _).trans_lt htx
  have hsq : c^2 < t^2 := by simpa using pow_lt_pow_left₀ htc (abs_nonneg c) (two_ne_zero)
  obtain ⟨u,hu⟩ := exists_gt (max t (t^2 / (2*ε)))
  rw [max_lt_iff, div_lt_iff₀ (by positivity : 0 < 2*ε)] at hu
  have hp : 0 < t^2 + u^2 + 2*u*c := by linarith only [hsq, sq_nonneg (u+c)]
  have hm : 0 < t^2 + u^2 - 2*u*c := by linarith only [hsq, sq_nonneg (u-c)]
  obtain ⟨x,y,r,r', hx,hy,hr,hr', hs⟩ := shifted K t u (2*u*c) ht (ht.trans hu.1)
    (by linarith only [hp]) (by linarith only [hm])
  have hpr : Real.sqrt (t^2 + u^2 + 2*u*c) < u + (c+ε) := by
    rw [Real.sqrt_lt' (by linarith only [hu.1,(abs_lt.mp htc).1,hε])]
    linarith only [hu.2, sq_nonneg (c+ε)]
  have hmr : Real.sqrt (t^2 + u^2 - 2*u*c) < u + (-c+ε) := by
    rw [Real.sqrt_lt' (by linarith only [hu.1,(abs_lt.mp htc).2,hε])]
    linarith only [hu.2, sq_nonneg (-c+ε)]
  filter_upwards [eventually_gt_atTop 0, hs, hx.eventually_const_lt htx,
    hy.eventually_const_lt (ht.trans hu.1), hr.eventually_const_lt (Real.sqrt_pos.mpr hp),
    hr'.eventually_const_lt (Real.sqrt_pos.mpr hm),
    hr.eventually_lt (hy.add_const _) hpr, hr'.eventually_lt (hy.add_const _) hmr]
    with n hn hcut hx' hy' hr0 hr'0 hrn hr'n
  obtain ⟨Z,Y,R,R',_,_,_,_,f,g,hZ,hY,hR,hR',h⟩ := hcut
  have := nonempty_of_bits_eq hn ((bits_nonneg _).trans_lt hx') hZ
  classical
  have hc : bits (Fin n → X) ≤ bits Z := by
    rw [bits_fun, Nat.card_fin, mul_comm, hZ]
    gcongr
  have he := (card_le_rpow_bits (Fin n → X)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc)
  rw [rpow_bits] at he
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (Nat.cast_le.mp he)
  refine ⟨Y,R,R',inferInstance,_,_, nonempty_of_bits_eq hn hy' hY, nonempty_of_bits_eq hn hr0 hR,
    nonempty_of_bits_eq hn hr'0 hR', _, _, h.sub e.injective, ?_, ?_⟩
  · rw [hY,hR, ← add_mul]; exact mul_le_mul_of_nonneg_right hrn.le (by positivity)
  · rw [hY,hR', ← add_mul]; exact mul_le_mul_of_nonneg_right hr'n.le (by positivity)
theorem w_ne (K : Type) [Field K] (X : Type) [Nonempty X] : W K X ≠ 0 := by
  intro h
  let x : X := Classical.ofNonempty
  simpa [W, wire] using congrFun h (x,x)
theorem tmul_ne {T : X → K} {U : Y → K} :
    tmul T U ≠ 0 ↔ T ≠ 0 ∧ U ≠ 0 := by
  simp [Function.ne_iff, exists_and_right, exists_and_left]
namespace FieldLogPrice
variable {S : Type} (P : FieldLogPrice K S)
public def Charge [Finite X] (L : Layout S X) (T : X → K) (p : ℝ) : Prop :=
  T ≠ 0 → P.val L T ≤ p
section Calculus
variable [Finite X]
variable {L : Layout S X} {T : X → K} {M : Layout S Y} {U : Y → K} {p q : ℝ}
theorem bound (L : Layout S X) (T : X → K) : P.Charge L T (P.val L T) := fun _ => le_rfl
theorem winner (L : Layout S X) {T' : X → K} (h : T + T' ≠ 0) :
    (T ≠ 0 ∧ P.val L (T+T') ≤ P.val L T + P.penalty) ∨
    (T' ≠ 0 ∧ P.val L (T+T') ≤ P.val L T' + P.penalty) := by
  by_cases hT : T = 0
  · rw [hT, zero_add] at h ⊢
    exact Or.inr ⟨h, le_add_of_nonneg_right P.penalty_nonneg⟩
  by_cases hT' : T' = 0
  · rw [hT', add_zero]
    exact Or.inl ⟨hT, le_add_of_nonneg_right P.penalty_nonneg⟩
  have hv := P.add L hT hT' h
  rcases le_total (P.val L T') (P.val L T) with hle|hle
  · rw [max_eq_left hle] at hv; exact Or.inl ⟨hT,hv⟩
  · rw [max_eq_right hle] at hv; exact Or.inr ⟨hT',hv⟩
variable {P}
theorem Charge.res [Finite Y] (h : P.Charge L T p) (hr : L.Res T M U) : P.Charge M U p := by
  intro hu
  apply (P.restriction hu hr).trans
  apply h
  rintro rfl
  obtain ⟨f,_,he⟩ := hr
  apply hu
  funext y
  simp [he]
theorem Charge.pull [Finite Y] (h : P.Charge L T p) {f : Y → X} (hf : M.Local L f) :
    P.Charge M (fun y => T (f y)) p :=
  h.res (Layout.res_pull _ hf)
theorem Charge.contract [Fintype Y] {V : X × Y → K} (h : P.Charge (L.prod M) V p) :
    P.Charge L (fun x => ∑ y, V (x,y)) p :=
  h.res (Layout.res_contract ..)
theorem Charge.mul {T' : X → K} (h : P.Charge L T p) (k : P.Charge L T' q) :
    P.Charge L (fun x => T x * T' x) (p+q) := by
  apply Charge.pull (T := tmul T T') _ (L.local_id.prod L.local_id)
  intro he
  obtain ⟨he,he'⟩ := tmul_ne.mp he
  rw [P.prod _ _ he he']
  exact add_le_add (h he) (k he')
theorem Charge.add {T' : X → K} (h : P.Charge L T p) (k : P.Charge L T' q) :
    P.Charge L (T+T') (max p q + P.penalty) := by
  intro he
  rcases P.winner L he with ha|ha
  · exact ha.2.trans (add_le_add_left ((h ha.1).trans (le_max_left ..)) _)
  · exact ha.2.trans (add_le_add_left ((k ha.1).trans (le_max_right ..)) _)
variable (P)
theorem equiv [Finite Y] {e : Y ≃ X} (he : M.Local L e) (hne : T ≠ 0)
    (h : ∀ y, U y = T (e y)) :
    U ≠ 0 ∧ P.val M U = P.val L T := by
  have hr : T = fun x => U (e.symm x) := by funext; simp [h]
  have hu : U ≠ 0 := fun hv => hne (by rw [hr, hv]; rfl)
  refine ⟨hu, le_antisymm (P.restriction hu ?_) (P.restriction hne ?_)⟩
  · rw [funext h]; exact Layout.res_pull _ he
  · rw [hr]; exact Layout.res_pull _ he.symm
theorem wire_charge (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.Charge (wl a b X) (W K X) (P.d a b * bits X) :=
  fun _ => (P.wire ..).le
theorem at_charge {a : S} (h : L.At a T) : P.Charge L T 0 := by
  have hr := Layout.res_pull_mul (W K Unit) (L.local_const (wl a a Unit) ((),())) h.pure
  simpa [W, Tensor.wire, bits_subsingleton] using (P.wire_charge a a Unit).res hr
variable {P}
theorem Charge.send [Fintype Y] [Nonempty Y] {a b : S} {T : X × Y → K}
    (h : P.Charge (L.prod (.atom b Y)) T p) {f : X → Y} (hf : L.At a f) :
    P.Charge L (fun x => T (x,f x)) (p + P.d a b * bits Y) := by
  have hk : (L.prod (.atom b Y)).Local (wl a b Y) (fun x => (f x.1, x.2)) :=
    (hf.local_atom.comp (Layout.local_fst _ _)).prod (Layout.local_snd _ _)
  classical
  simpa [W, Tensor.wire] using (h.mul ((P.wire_charge _ _ _).pull hk)).contract
end Calculus
theorem move_first [Fintype X] [Nonempty X] [Finite Y] (a b : S) (L : Layout S Y)
    {T : X × Y → K} (ht : T ≠ 0) :
    P.val ((Layout.atom a X).prod L) T ≤
    P.val ((Layout.atom b X).prod L) T + P.d a b * bits X := by
  have he : (((Layout.atom a X).prod L).prod (.atom b X)).Local ((Layout.atom b X).prod L)
      (fun x => (x.2, x.1.2)) := fun _ _ _ h => ⟨h.2,h.1.2⟩
  have hf : ((Layout.atom a X).prod L).At a Prod.fst := fun _ _ h => h.1 rfl
  exact (((P.bound _ T).pull he).send hf) ht
theorem triangle (a b c : S) : P.d a c ≤ P.d a b + P.d b c := by
  have h := P.move_first a b (.atom c Bool) (w_ne K Bool)
  change P.val (Layout.wire _ _ Bool) (Tensor.wire Bool K) ≤ P.val (Layout.wire _ _ Bool) (Tensor.wire Bool K) + _ at h
  rwa [P.wire, P.wire, bits_bool, mul_one, mul_one, mul_one, add_comm] at h
theorem comm (a b : S) : P.d a b = P.d b a := by
  have he : (Layout.wire a b Bool).Local (Layout.wire b a Bool) (Equiv.prodComm ..) :=
    fun _ _ _ h => ⟨h.2,h.1⟩
  have h := (P.equiv he (w_ne K Bool) (U := W K Bool)
    (fun _ => by simp [W, Tensor.wire, eq_comm])).2
  unfold W at h
  simpa [P.wire] using h
theorem self (a : S) : P.d a a = 0 := by
  have ha : (Layout.wire a a Bool).At a (Tensor.wire Bool K) :=
    fun _ _ h => congrArg _ (Prod.ext (h.1 rfl) (h.2 rfl))
  have he := P.at_charge ha (w_ne K _)
  rw [P.wire, bits_bool, mul_one] at he
  linarith only [he, P.triangle a a a]
theorem nonneg (a b : S) : 0 ≤ P.d a b := by
  linarith only [P.triangle a b a, P.self a, P.comm a b]
section Cut
variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
theorem centered {I : Type} [Finite I] {L : Layout S I} (f : X → Y → R → K)
    {i : I → X} {j : I → Y} {r : I → R} {x y p : S}
    (hi : L.At x i) (hj : L.At y j) (hr : L.At p r) :
    P.Charge L (fun a => f (i a) (j a) (r a)) (P.d x p * bits X + P.d y p * bits Y) := by
  have h : ((L.prod (.atom p Y)).prod (.atom p X)).At p
      (fun a => f a.2 a.1.2 (r a.1.1)) :=
    fun _ _ he => by dsimp only; rw [he.2 rfl, he.1.2 rfl, hr _ _ he.1.1]
  simpa only [zero_add] using
    ((P.at_charge h).send (hi.pull (L.local_fst _))).send hj
public def cost (x y z w p p' : S) (t u v : ℝ) :=
  t * (P.d x p + P.d y p') + u * (P.d z p + P.d w p') + v * P.d p p'
theorem cut [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p p' : S) :
    P.Charge ((wl x y X).prod (wl z w Y)) f.eval
      (P.cost x y z w p p' (bits X) (bits Y) (bits R)) := by
  let L := ((wl x y X).prod (wl z w Y)).prod (.atom p R)
  have hr : L.At p Prod.snd := fun _ _ h => h.2 rfl
  have hl := P.centered f.left (i := fun a : Quad X Y × R => a.1.1.1)
    (j := fun a => a.1.2.1) (x := x) (y := z) (L := L)
    (fun _ _ h => h.1.1.1 rfl) (fun _ _ h => h.1.2.1 rfl) hr
  have hh := P.centered f.right (L := L.prod (.atom p' R))
    (i := fun a => a.1.1.1.2) (j := fun a => a.1.1.2.2) (r := Prod.snd)
    (x := y) (y := w) (p := p')
    (fun _ _ h => h.1.1.1.2 rfl) (fun _ _ h => h.1.1.2.2 rfl) (fun _ _ h => h.2 rfl)
  convert (hl.mul (hh.send hr)).contract using 1
  · rfl
  · unfold cost; ring
theorem cut_rev [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p p' : S) :
    P.Charge ((wl x y X).prod (wl z w Y)) (f.eval ∘ rev)
      (P.cost x y w z p p' (bits X) (bits Y) (bits R)) :=
  (P.cut f x y w z _ _).pull (f := rev) (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩)
end Cut
theorem crossing (x y z w : S) (t u δ : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hl : -(t^2+u^2) < δ) (hr : δ < t^2+u^2)
    (p p' m m' : S) :
    t * P.d x y + u * P.d z w ≤
      max (P.cost x y z w p p' t u (Real.sqrt (t^2+u^2+δ)))
          (P.cost x y w z m m' t u (Real.sqrt (t^2+u^2-δ))) := by
  obtain ⟨t',u',r,s,ht',hu',hr',hs,h⟩ := shifted K t u δ ht hu hl hr
  have cp (z w p p' : S) {v : ℝ} {v' : ℕ → ℝ} (hv : Tendsto v' atTop (𝓝 v)) :
      Tendsto (fun n => P.cost x y z w p p' (t' n) (u' n) (v' n)) atTop
        (𝓝 (P.cost x y z w p p' t u v)) :=
    ((ht'.mul_const _).add (hu'.mul_const _)).add (hv.mul_const _)
  rw [← add_zero (max _ _)]
  apply le_of_tendsto_of_tendsto ((ht'.mul_const _).add (hu'.mul_const _))
    (((cp z w p p' hr').max (cp w z m m' hs)).add
      (tendsto_const_nhds.div_atTop (a := P.penalty) tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0, ht'.eventually_const_lt ht, hu'.eventually_const_lt hu,
    hr'.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hl])),
    hs.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hr])), h]
    with n hn ha hb hc hd he
  obtain ⟨X,Y,R,R',_,_,_,_,f,g,hX,hY,hR,hR',hw⟩ := he
  have := nonempty_of_bits_eq hn ha hX
  have := nonempty_of_bits_eq hn hb hY
  have := nonempty_of_bits_eq hn hc hR
  have := nonempty_of_bits_eq hn hd hR'
  have hq := (P.cut f x y z w p p').add (P.cut_rev g x y z w m m')
  rw [← hw] at hq
  have hv := hq (tmul_ne.mpr ⟨w_ne K _,w_ne K _⟩)
  rw [P.prod _ _ (w_ne K _) (w_ne K _)] at hv
  unfold W wl at hv
  rw [P.wire,P.wire,hX,hY,hR,hR'] at hv
  have hnp : 0 < (n : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hnp
  rw [add_mul (max _ _), div_mul_cancel₀ _ hnp.ne', max_mul_of_nonneg _ _ hnp.le]
  refine le_trans (le_of_eq (by ring)) (hv.trans_eq ?_)
  simp only [cost]
  congr 1
  congr 1 <;> ring
variable {Z I : Type}
public abbrev placed (X Z : Type) (L : Layout S I) (x y : S) :=
  (Layout.atom x X).prod ((Layout.atom y Z).prod L)
public def Landscape (f : S → S → ℝ) : Prop :=
  ∃ (X Z I : Type) (_ : Fintype X) (_ : Fintype Z) (_ : Fintype I)
    (L : Layout S I) (T : X × Z × I → K) (k b : ℝ),
    T ≠ 0 ∧ 0 < k ∧ ∀ x y, P.val (placed X Z L x y) T = k * f x y + b
theorem landscape_d : P.Landscape P.d := by
  let L := Layout.subsingle S Unit
  let e : Bool × Bool × Unit ≃ Bool × Bool :=
    ⟨fun v => (v.1,v.2.1), fun v => (v.1,v.2,()), fun _ => rfl, fun _ => rfl⟩
  refine ⟨_,_,_, inferInstance, inferInstance, inferInstance,
    L, W K Bool ∘ e, 1, 0, ?_, zero_lt_one, ?_⟩
  · intro h
    apply w_ne K Bool
    funext v
    obtain ⟨v,rfl⟩ := e.surjective v
    exact congrFun h v
  · intro x y
    have he : (placed Bool Bool L x y).Local (Layout.wire x y Bool) e :=
      fun _ _ _ h => ⟨h.1,h.2.1⟩
    simpa [W,P.wire] using (P.equiv he (w_ne K Bool) (U := W K Bool ∘ e) (fun _ => rfl)).2
variable {P} {f : S → S → ℝ}
theorem Landscape.swap [Nonempty S] (h : P.Landscape f) :
    P.Landscape (fun y x => f x y) := by
  obtain ⟨X,Z,I,_,_,_,L,T,k,b,ht,hk,h⟩ := h
  let e : Z × X × I ≃ X × Z × I :=
    ⟨fun v => (v.2.1,v.1,v.2.2), fun v => (v.2.1,v.1,v.2.2), fun _ => rfl, fun _ => rfl⟩
  have he (x y : S) := P.equiv
    (show (placed Z X L y x).Local (placed X Z L x y) e from
      fun _ _ _ h => ⟨h.2.1,h.1,h.2.2⟩)
    ht (U := T ∘ e) (fun _ => rfl)
  let s : S := Classical.ofNonempty
  exact ⟨_,_,_, inferInstance, inferInstance, inferInstance, L, T ∘ e, k, b, (he s s).1, hk,
    fun y x => (he x y).2.trans (h x y)⟩
variable (P)
public def PullTo (a b : S) (f g : S → S → ℝ) (c : ℝ) : Prop :=
  ∀ {x : S} {t : ℝ}, t ∈ Set.Icc (0:ℝ) 1 → Between P.d a b x t → ∀ y,
    g x y ≤ f x y ∧ g x y ≤ f b y + (1-t)*c
theorem null_pull (h : P.Landscape f) {a b : S} (he : P.d a b = 0) {c : ℝ} (hc : 0 ≤ c) :
    P.PullTo a b f f c := by
  obtain ⟨X,Z,I,_,_,_,L,T,k,b₀,ht,hk,h⟩ := h
  have : Nonempty X := ⟨(Function.ne_iff.mp ht).choose.1⟩
  intro x t ht' hx y
  refine ⟨le_rfl, le_add_of_le_of_nonneg ?_ (mul_nonneg (by exact sub_nonneg.mpr ht'.2) hc)⟩
  have hv := P.move_first x b ((Layout.atom y Z).prod L) ht
  unfold placed at h
  rwa [h,h,hx.2,he,mul_zero,zero_mul,add_zero, add_le_add_iff_right, mul_le_mul_iff_right₀ hk] at hv
theorem pull_of_routes {a b : S} {g : S → S → ℝ} {k u v c : ℝ}
    (hk : 0 < k) (hv : (v-u)*P.d a b ≤ k*c)
    (hr : ∀ x y z, k * g x y + P.d a b * u ≤
      k * f z y + u*(P.d a x + P.d b z) + v*P.d x z) :
    P.PullTo a b f g c := by
  intro x t ht hx y
  constructor
  · have h := hr x y x
    rw [P.self,P.comm b x,hx.1,hx.2] at h
    apply le_of_mul_le_mul_left _ hk
    linarith only [h]
  · have h := hr x y b
    rw [P.self,hx.1,hx.2] at h
    apply le_of_mul_le_mul_left _ hk
    linarith only [h, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht.2)]
public def SplitGoal (f : S → S → ℝ) (a b x y : S) (c ε : ℝ) : Prop :=
  ∃ g, P.Landscape g ∧ f x y ≤ g x y + ε ∧
    (P.PullTo a b f g (c+ε) ∨ P.PullTo b a f g (-c+ε))
section Split
variable [Fintype X]
public def insertCut (T : X × Z × I → K) (V : Quad X Y → K)
    (w : X × Z × I × (Y × Y)) :=
  ∑ j, T (j,w.2.1,w.2.2.1) * V ((w.1,j),w.2.2.2)
variable [Fintype Z] [Fintype I] [Fintype Y]
theorem charge_insert (L : Layout S I) (T : X × Z × I → K)
    {x z a b : S} (y : S) {V : Quad X Y → K} {q : ℝ}
    (h : P.Charge ((wl x z X).prod (wl a b Y)) V q) :
    P.Charge (placed X Z (L.prod (wl a b Y)) x y)
      (insertCut T V) (P.val (placed X Z L z y) T + q) := by
  let M := (placed X Z (L.prod (wl a b Y)) x y).prod (.atom z X)
  have h₁ : M.Local (placed X Z L z y) (fun w => (w.2,w.1.2.1,w.1.2.2.1)) :=
    fun _ _ _ hw => ⟨hw.2,hw.1.2.1,hw.1.2.2.1⟩
  have h₂ : M.Local ((wl x z X).prod (wl a b Y)) (fun w => ((w.1.1,w.2),w.1.2.2.2)) :=
    fun _ _ _ hw => ⟨⟨hw.1.1,hw.2⟩, hw.1.2.2.2⟩
  exact (((P.bound _ T).pull h₁).mul (h.pull h₂)).contract
variable [Nonempty Y]
theorem price_insert_sum {V V' : Quad X Y → K}
    (hv : tmul (W K X) (W K Y) = V + V')
    (L : Layout S I) {T : X × Z × I → K} (ht : T ≠ 0)
    (a b x y : S) :
    insertCut T V + insertCut T V' ≠ 0 ∧
    P.val (placed X Z (L.prod (wl a b Y)) x y) (insertCut T V + insertCut T V') =
      P.val (placed X Z L x y) T + P.d a b * bits Y := by
  rw [← P.wire, ← P.prod _ _ ht (w_ne K _)]
  let e : (X × Z × I × (Y × Y)) ≃ (X × Z × I) × (Y × Y) :=
    ⟨fun w => ((w.1,w.2.1,w.2.2.1),w.2.2.2),
     fun w => (w.1.1,w.1.2.1,w.1.2.2,w.2), fun _ => rfl, fun _ => rfl⟩
  refine P.equiv (e := e) (fun _ _ _ hw => ⟨⟨hw.1,hw.2.1,hw.2.2.1⟩,hw.2.2.2⟩)
    (tmul_ne.mpr ⟨ht,w_ne K _⟩) ?_
  intro w
  have he := congrFun hv
  unfold W at he
  simp only [tmul_apply, Pi.add_apply] at he
  classical
  simp only [Pi.add_apply, insertCut, ← Finset.sum_add_distrib, ← mul_add, ← he]
  simp [Tensor.wire, e]
theorem split_finite
    [Fintype R] [Nonempty R] [Fintype R'] [Nonempty R']
    {T : X × Z × I → K} (ht : T ≠ 0) {k B : ℝ} (hk : 0 < k) (L : Layout S I)
    (h : ∀ x y, P.val (placed X Z L x y) T = k * f x y + B)
    {a b : S} (x₀ y₀ : S) {F : Cut K X Y R} {G : Cut K X Y R'} (hw : Works F G)
    {c ε : ℝ} (hp : (bits R - bits Y) * P.d a b ≤ k*(c+ε))
    (hm : (bits R' - bits Y) * P.d a b ≤ k*(-c+ε))
    (hpen : P.penalty ≤ k*ε) :
    P.SplitGoal f a b x₀ y₀ c ε := by
  have : Nonempty X := ⟨(Function.ne_iff.mp ht).choose.1⟩
  let M := L.prod (wl a b Y)
  let B' := B + P.d a b * bits Y
  let pr := fun V x y => P.val (placed X Z M x y) (insertCut T V)
  let g := fun V x y => (pr V x y - B') / k
  have hg V x y : pr V x y = k * g V x y + B' := by
    unfold g
    rw [mul_div_cancel₀ _ hk.ne', sub_add_cancel]
  have win (V : Quad X Y → K)
      (hw : insertCut T V ≠ 0 ∧
        k * f x₀ y₀ + B + P.d a b * bits Y ≤ pr V x₀ y₀ + P.penalty)
      (hp : P.PullTo a b f (g V) (c+ε) ∨ P.PullTo b a f (g V) (-c+ε)) :
      P.SplitGoal f a b x₀ y₀ c ε := by
    refine ⟨_, ⟨_,_,_, inferInstance, inferInstance, inferInstance,
      M,_,_,_,hw.1,hk,hg V⟩, ?_, hp⟩
    have hv := hg V x₀ y₀
    unfold B' at hv
    apply le_of_mul_le_mul_left _ hk
    linarith only [hw.2,hv,hpen]
  obtain ⟨hne,hv⟩ := P.price_insert_sum hw L ht a b x₀ y₀
  have hor := P.winner (placed X Z M x₀ y₀) hne
  unfold M at hor
  rw [hv,h] at hor
  rcases hor with hw | hw
  · apply win F.eval hw
    left
    apply P.pull_of_routes hk hp
    intro x y z
    have hh := P.charge_insert L T y (P.cut F x z a b x z) hw.1
    change pr F.eval x y ≤ _ at hh
    rw [hg,h] at hh
    unfold B' cost at hh
    rw [P.self,P.self] at hh
    linarith only [hh]
  · apply win (G.eval ∘ rev) hw
    right
    rw [P.comm] at hm
    apply P.pull_of_routes hk hm
    intro x y z
    have hh := P.charge_insert L T y (P.cut_rev G x z a b x z) hw.1
    change pr (G.eval ∘ rev) x y ≤ _ at hh
    rw [hg,h] at hh
    unfold B' cost at hh
    rw [P.self,P.self,P.comm a b] at hh
    linarith only [hh]
end Split
variable {P}
theorem Landscape.split (hf : P.Landscape f) (a b x y : S) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    P.SplitGoal f a b x y c ε := by
  rcases (P.nonneg a b).eq_or_lt with he|he
  · refine ⟨f,hf,le_add_of_nonneg_right hε.le, ?_⟩
    rcases le_total 0 c with h|h
    · exact Or.inl (P.null_pull hf he.symm (add_nonneg h hε.le))
    · exact Or.inr (P.null_pull hf ((P.comm _ _).trans he.symm)
        (add_nonneg (neg_nonneg.mpr h) hε.le))
  obtain ⟨X,Z,I,_,_,_,L,T,k,B,ht,hk,h⟩ := hf
  let s := k / P.d a b
  have hs : 0 < s := div_pos hk he
  obtain ⟨n,hn,hpen,Y,R,R',_,_,_,_,_,_,F,G,hw,hp,hm⟩ := (eventually_gt_atTop (0:ℕ)).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (P.penalty/(k*ε)))).and
      (unbalanced K X (s*c) (mul_pos hs hε))) |>.exists
  let e : ((Fin n → X) × (Fin n → Z) × (Fin n → I)) ≃ (Fin n → X × Z × I) :=
    ⟨fun w i => (w.1 i,w.2.1 i,w.2.2 i),
     fun w => (fun i => (w i).1, fun i => (w i).2.1, fun i => (w i).2.2),
     fun _ => rfl, fun _ => rfl⟩
  have hne : tpow T n ≠ 0 := by
    obtain ⟨w,hw⟩ := Function.ne_iff.mp ht
    exact Function.ne_iff.mpr ⟨fun _ => w, Finset.prod_ne_zero_iff.mpr (fun _ _ => hw)⟩
  have hl (x y : S) := P.equiv
    (show (placed _ _ (L.pow n) x y).Local ((placed X Z L x y).pow n) e from
      fun _ _ _ hv i => ⟨fun h => congrFun (hv.1 h) i, fun h => congrFun (hv.2.1 h) i, hv.2.2 i⟩)
    hne (U := tpow T n ∘ e) (fun _ => rfl)
  classical
  have hdim {D u : ℝ} (hd : D ≤ bits Y + (s*u + s*ε)*n) :
      (D - bits Y)*P.d a b ≤ (n*k)*(u+ε) := by
    rw [← mul_add] at hd
    rw [← show s * P.d a b = k from div_mul_cancel₀ _ he.ne']
    linarith only [mul_le_mul_of_nonneg_right hd he.le]
  rw [← mul_neg] at hm
  refine P.split_finite (k := n*k) (B := n*B) (hl x y).1 (by positivity) (L.pow n) ?_
    x y hw (hdim hp) (hdim hm) ?_
  · intro x y
    rw [(hl x y).2,P.pow _ ht,h]
    ring
  · rw [mul_assoc]
    exact (div_le_iff₀ (mul_pos hk hε)).mp hpen
open Set
variable {a b z a' b' z' : S} {t : ℝ}
theorem Landscape.single (hf : P.Landscape f)
    (ht : t ∈ Icc (0:ℝ) 1) (hz : Between P.d a b z t) (y : S) :
    f z y ≤ (1-t) * f a y + t * f b y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, _, h, hp|hp⟩ := hf.split a b z y (f a y - f b y) (half_pos hε)
  · linarith only [h, (hp ht hz y).2, mul_nonneg ht.1 hε.le]
  · have ht' : 1-t ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have hz' : Between P.d b a z (1-t) := by
      unfold Between
      rw [P.comm b z, P.comm z a, P.comm b a, sub_sub_cancel]
      exact ⟨hz.2,hz.1⟩
    linarith only [h, (hp ht' hz' y).2, mul_nonneg ht'.1 hε.le]
variable {g : S → S → ℝ} {c ε : ℝ}
theorem PullTo.start (h : P.PullTo a b f g c) (y : S) :
    g a y ≤ f a y ∧ g a y ≤ f b y + c := by
  simpa using h (left_mem_Icc.mpr zero_le_one)
    (show Between P.d a b a 0 by simp [Between,P.self]) y
theorem PullTo.stop (h : P.PullTo a b f g c) (y : S) : g b y ≤ f b y :=
  (h (right_mem_Icc.mpr zero_le_one)
    (show Between P.d a b b 1 by simp [Between,P.self]) y).1
theorem Landscape.couple (hf : P.Landscape f)
    (a b z a' b' z' : S) (hε : 0 < ε) :
    ∃ g, P.Landscape g ∧ f z z' ≤ g z z' + ε ∧
      g a a' ≤ f a a' ∧ g b b' ≤ f b b' ∧
      g a b' + g b a' ≤ (f a a' + f b b' + f a b' + f b a')/2 + ε := by
  obtain ⟨g,hg,h,hp|hp⟩ := hf.split a b z z' ((f a a' - f b a' + f a b' - f b b')/2) hε
  · refine ⟨_,hg,h,(hp.start _).1,hp.stop _, ?_⟩
    linarith only [(hp.start b').2, hp.stop a']
  · refine ⟨_,hg,h,hp.stop _,(hp.start _).1, ?_⟩
    linarith only [(hp.start a').2, hp.stop b']
theorem Landscape.joint [Nonempty S] (hf : P.Landscape f)
    (ht : t ∈ Icc (0:ℝ) 1) (hz : Between P.d a b z t)
    (hz' : Between P.d a' b' z' t) :
    f z z' ≤ (1-t)*f a a' + t*f b b' := by
  let u := fun n : ℕ => (1-t)*t*(1/2:ℝ)^n
  let avg := fun (r : ℝ) (f : S → S → ℝ) =>
    (1-t-r)*f a a' + (t-r)*f b b' + r*(f a b' + f b a')
  suffices h : ∀ n, f z z' ≤ avg (u n) f by
    have hu : Tendsto u atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).const_mul ((1-t)*t)
    have hc : Continuous (fun r => avg r f) := by unfold avg; fun_prop
    simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  intro n
  induction n generalizing f with
  | zero =>
    unfold avg u
    linarith only [hf.single ht hz z',
      mul_le_mul_of_nonneg_left (hf.swap.single ht hz' a) h1,
      mul_le_mul_of_nonneg_left (hf.swap.single ht hz' b) ht.1]
  | succ n ih =>
    have h0 : 0 ≤ u n := mul_nonneg (mul_nonneg h1 ht.1) (by positivity)
    have hu : u n ≤ (1-t)*t := mul_le_of_le_one_right (mul_nonneg h1 ht.1)
      (pow_le_one₀ (by norm_num) (by norm_num))
    have hl : 0 ≤ 1-t-u n :=
      sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right h1 ht.2))
    have hr : 0 ≤ t-u n := by linarith only [hu, sq_nonneg t]
    have he : u n ≤ 1 := (sub_nonneg.mp hr).trans ht.2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨g,hg,hz,ha,hb,hc⟩ := hf.couple a b z a' b' z' (half_pos hε)
    rw [show u (n+1) = u n * (1/2) by simp only [u,pow_succ,mul_assoc]]
    have hi := ih hg
    unfold avg at hi ⊢
    linarith only [hz, hi, mul_le_mul_of_nonneg_left ha hl, mul_le_mul_of_nonneg_left hb hr,
      mul_le_mul_of_nonneg_left hc h0, mul_le_mul_of_nonneg_right he hε.le]
end FieldLogPrice
theorem FieldLogPrice.laws {S : Type} [Nonempty S] (P : FieldLogPrice K S) :
    WireLaws P.d where
  self := P.self
  comm := P.comm
  triangle := P.triangle
  convex := fun _ _ _ _ _ _ _ => P.landscape_d.joint
  crossing := P.crossing
theorem PriceGeometry.assemblyStep : PriceGeometry where
  laws {S} _ _ P := FieldLogPrice.laws ({ P with } : FieldLogPrice ℂ S)
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Sector ===
section
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
public def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y
public def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y
end
section
open Set
variable {X : Type*} [MetricSpace X]
public def SectorFraction (a b z : X) (t : ℝ) : Prop :=
  dist a z = t * dist a b ∧ dist z b = (1-t) * dist a b
public def SectorBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b a' b' z w : X, ∀ t ∈ Icc (0 : ℝ) 1,
    SectorFraction a b z t → SectorFraction a' b' w t →
    dist z w ≤ (1-t) * dist a a' + t * dist b b'
public noncomputable def sectorSegment (g : IsGeodesic X) (a b : X) : ℝ → X := (g a b).choose
theorem sectorSegment_fraction (g : IsGeodesic X) (a b : X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    SectorFraction a b (sectorSegment g a b t) t := by
  have h : IsSegment (sectorSegment g a b) a b := (g a b).choose_spec
  constructor
  · calc
      dist a _ = dist (sectorSegment g a b 0) (sectorSegment g a b t) := by rw [h.1]
      _ = _ := by simpa [abs_of_nonneg ht.1] using h.2.2 0 (by norm_num) t ht
  · calc
      dist _ b = dist (sectorSegment g a b t) (sectorSegment g a b 1) := by rw [h.2.1]
      _ = _ := by simpa [abs_of_nonpos (sub_nonpos.mpr ht.2)] using h.2.2 t ht 1 (by norm_num)
theorem SectorBusemann.fraction_unique (hB : SectorBusemann X) {a b z w : X} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hz : SectorFraction a b z t) (hw : SectorFraction a b w t) :
    z = w := by
  exact dist_le_zero.mp (by simpa using hB a b a b z w t ht hz hw)
public def sectorDomain (D : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ D}
private theorem sectorRatio_mem {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    v / (u+v) ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · simp [← h]
  exact ⟨div_nonneg hv h.le, (div_le_one h).mpr (by linarith)⟩
public noncomputable def sectorMap (g : IsGeodesic X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  sectorSegment g (a (p.1+p.2)) (b (p.1+p.2)) (p.2/(p.1+p.2))
theorem sectorMap_boundary_dist (g : IsGeodesic X) {a b : ℝ → X} {D : Set ℝ} {c : ℝ}
    (hsep : ∀ r ∈ D, dist (a r) (b r) = c*r) {p : ℝ × ℝ} (hp : p ∈ sectorDomain D) :
    dist (a (p.1+p.2)) (sectorMap g a b p) = c*p.2 ∧
    dist (sectorMap g a b p) (b (p.1+p.2)) = c*p.1 := by
  obtain ⟨hu, hv, hD⟩ := hp
  obtain ⟨ha, hb⟩ := sectorSegment_fraction g (a (p.1+p.2)) (b (p.1+p.2))
    (sectorRatio_mem hu hv)
  change dist _ (sectorMap g a b p) = _ at ha
  change dist (sectorMap g a b p) _ = _ at hb
  rw [hsep _ hD] at ha hb
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · have hu0 : p.1 = 0 := by linarith
    have hv0 : p.2 = 0 := by linarith
    simpa [hu0, hv0] using And.intro ha hb
  · constructor
    · rw [ha]
      field_simp
    · rw [hb]
      field_simp
      ring
private theorem radial_fraction {a : ℝ → X} {D : Set ℝ} {A : ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    {r s t : ℝ} (hr : r ∈ D) (hs : s ∈ D) (ht : t ∈ Icc 0 1)
    (hi : (1-t)*r+t*s ∈ D) :
    SectorFraction (a r) (a s) (a ((1-t)*r+t*s)) t := by
  constructor
  · rw [ha _ hr _ hi, ha _ hr _ hs, show r-((1-t)*r+t*s) = t*(r-s) by ring,
      abs_mul, abs_of_nonneg ht.1]
    ring
  · rw [ha _ hi _ hs, ha _ hr _ hs, show (1-t)*r+t*s-s = (1-t)*(r-s) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
theorem sectorMap_affine (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {D : Set ℝ} (hD : Convex ℝ D) {A B c : ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ D, ∀ s ∈ D, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ D, dist (a r) (b r) = c*r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain D) (hq : q ∈ sectorDomain D)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    sectorMap g a b ((1-t) • p + t • q) =
      sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t := by
  let k := (1-t) • p + t • q
  let w := sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t
  have hw : SectorFraction (sectorMap g a b p) (sectorMap g a b q) w t :=
    sectorSegment_fraction g _ _ ht
  have hk₁ : k.1 = (1-t)*p.1+t*q.1 := rfl
  have hk₂ : k.2 = (1-t)*p.2+t*q.2 := rfl
  have hr : k.1+k.2 = (1-t)*(p.1+p.2)+t*(q.1+q.2) := by rw [hk₁, hk₂]; ring
  have ht' := sub_nonneg.mpr ht.2
  have hsum : (1-t)*(p.1+p.2)+t*(q.1+q.2) ∈ D :=
    hD hp.2.2 hq.2.2 ht' ht.1 (by ring)
  have hk : k ∈ sectorDomain D := ⟨add_nonneg (mul_nonneg ht' hp.1) (mul_nonneg ht.1 hq.1),
    add_nonneg (mul_nonneg ht' hp.2.1) (mul_nonneg ht.1 hq.2.1), hr ▸ hsum⟩
  have hp' := sectorMap_boundary_dist g hsep hp
  have hq' := sectorMap_boundary_dist g hsep hq
  have hleft := hB _ _ _ _ _ _ t ht (radial_fraction ha hp.2.2 hq.2.2 ht hsum) hw
  have hright := hB _ _ _ _ _ _ t ht hw (radial_fraction hb hp.2.2 hq.2.2 ht hsum)
  rw [←hr, hp'.1, hq'.1] at hleft
  rw [←hr, hp'.2, hq'.2] at hright
  rw [show (1-t)*(c*p.2)+t*(c*q.2) = c*k.2 by rw [hk₂]; ring] at hleft
  rw [show (1-t)*(c*p.1)+t*(c*q.1) = c*k.1 by rw [hk₁]; ring] at hright
  have htr := dist_triangle (a (k.1+k.2)) w (b (k.1+k.2))
  rw [hsep _ hk.2.2] at htr
  have hval := sectorMap_boundary_dist g hsep hk
  have hfra := sectorSegment_fraction g (a (k.1+k.2)) (b (k.1+k.2)) (sectorRatio_mem hk.1 hk.2.1)
  apply hB.fraction_unique (sectorRatio_mem hk.1 hk.2.1) hfra
  constructor
  · rw [←hfra.1]
    change dist _ w = dist _ (sectorMap g a b k)
    rw [hval.1]
    linarith only [hleft, hright, htr]
  · rw [←hfra.2]
    change dist w _ = dist (sectorMap g a b k) _
    rw [hval.2]
    linarith only [hleft, hright, htr]
theorem sectorMap_axes (g : IsGeodesic X) {a b : ℝ → X} {D : Set ℝ} {c r : ℝ}
    (hsep : ∀ s ∈ D, dist (a s) (b s) = c*s) (hr : 0 ≤ r) (hrD : r ∈ D) :
    sectorMap g a b (r,0) = a r ∧ sectorMap g a b (0,r) = b r := by
  have h₁ := (sectorMap_boundary_dist g hsep (p := (r,0)) ⟨hr, le_rfl, by simpa⟩).1
  have h₂ := (sectorMap_boundary_dist g hsep (p := (0,r)) ⟨le_rfl, hr, by simpa⟩).2
  constructor
  · exact (dist_eq_zero.mp (by simpa using h₁)).symm
  · exact dist_eq_zero.mp (by simpa using h₂)
end
section
open Set Filter
open scoped Topology
variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : Set E} (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q))
include hseg hcon
theorem convex_chord_dist_le {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s - r)) : dist (H p) (H q) ≤ c * dist (H r) (H s) := by
  let z (t : ℝ) := (1-t)⁻¹ • (p - t • r)
  have hcont : ContinuousAt z 0 := by dsimp [z]; fun_prop (disch := norm_num)
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ C := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont (mem_interior_iff_mem_nhds.1 ?_)
    simpa [z] using hp
  have ht₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  have htc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc)
  have ht₀ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hz,ht₁,htc,ht₀⟩ := (hz.and (ht₁.and (htc.and ht₀))).exists
  have hbase : (1-t) • z t + t • r = p := by
    simp [z, smul_smul, sub_ne_zero.mpr ht₁.ne']
  have htI : t / c ∈ Icc 0 1 := ⟨div_nonneg ht₀.le hc.le, (div_le_one hc).2 htc.le⟩
  have htq : (t / c) • (q - p) = t • (s - r) := by
    rw [he, smul_smul, div_mul_cancel₀ _ hc.ne']
  have hend : (1-t) • z t + t • s = (1 - t/c) • p + (t/c) • q := by
    calc
      (1-t) • z t + t • s = ((1-t) • z t + t • r) + t • (s-r) := by rw [smul_sub]; abel
      _ = p + (t / c) • (q - p) := by rw [hbase, htq]
      _ = _ := by rw [smul_sub, sub_smul, one_smul]; abel
  have h := hcon (z t) hz r hr s hs t ⟨ht₀.le,ht₁.le⟩
  rw [hbase, hend, hseg p (interior_subset hp) q hq _ htI] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h'
  apply le_of_mul_le_mul_left _ ht₀
  convert h' using 1
  ring
theorem convex_chord_dist_eq {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ interior C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s-r)) : dist (H p) (H q) = c * dist (H r) (H s) := by
  refine le_antisymm (convex_chord_dist_le H hseg hcon hp hq (interior_subset hr) hs hc he) ?_
  have he' : s - r = c⁻¹ • (q-p) := by rw [he, inv_smul_smul₀ hc.ne']
  have h := convex_chord_dist_le H hseg hcon hr hs (interior_subset hp) hq (inv_pos.mpr hc) he'
  simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_le_mul_of_nonneg_left h hc.le
end
section
open Filter Set
open scoped Topology
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]
theorem convex_chord_dist_boundary {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1-t) • p + t • q)) = t * dist (H p) (H q))
    (N : Seminorm ℝ E) (hN : ∀ p ∈ interior C, ∀ q ∈ interior C,
      dist (H p) (H q) = N (p-q)) :
    ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨o, ho⟩ := hI
  let chord (x : E) (t : ℝ) := (1-t) • x + t • o
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hzero : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim (x : E) (hx : x ∈ C) :
      Tendsto (fun t ↦ H (chord x t)) (𝓝[>] 0) (𝓝 (H x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := hzero.mul_const (dist (H x) (H o))
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [hsmall] with t ht
    exact (hseg x hx o (interior_subset ho) t ⟨ht.1.le, ht.2.le⟩).symm.trans (dist_comm _ _)
  have hint (x : E) (hx : x ∈ C) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      chord x t ∈ interior C :=
    hC.openSegment_self_interior_subset_interior hx ho
      ⟨1-t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  intro p hp q hq
  have hnorm := ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul_const (N (p-q))
  apply tendsto_nhds_unique ((hlim p hp).dist (hlim q hq))
  simp only [sub_zero, one_mul] at hnorm
  apply hnorm.congr'
  filter_upwards [hsmall] with t ht
  rw [hN _ (hint p hp t ht) _ (hint q hq t ht)]
  simp only [chord, add_sub_add_right_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
end
section
open Filter Set Topology
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]
private theorem seminorm_of_interior_chords {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (H : E → X)
    (hchord : ∀ {p q r s : E}, p ∈ U → q ∈ U → r ∈ U → s ∈ U →
      ∀ {c : ℝ}, 0 < c → q - p = c • (s - r) → dist (H p) (H q) = c * dist (H r) (H s)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ U, ∀ q ∈ U, dist (H p) (H q) = N (p - q) := by
  classical
  obtain ⟨o, ho⟩ := hne
  have shrink (v : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, o + t • v ∈ U := by
    have hlim : Tendsto (fun t : ℝ ↦ o + t • v) (𝓝[>] 0) (𝓝 o) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul_const v).const_add o
    exact hlim (hU.mem_nhds ho)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  choose k hk hkU using fun v ↦ (hpos.and (shrink v)).exists
  let f (v : E) := dist (H o) (H (o + k v • v)) / k v
  have rep {p q : E} (hp : p ∈ U) (hq : q ∈ U) {c : ℝ} (hc : 0 < c) (v : E)
      (he : q - p = c • v) : dist (H p) (H q) = c * f v := by
    calc
      _ = (c / k v) * dist (H o) (H (o + k v • v)) := by
        apply hchord hp hq ho (hkU v) (div_pos hc (hk v))
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hk v).ne', he]
      _ = _ := by dsimp [f]; ring
  have fzero : f 0 = 0 := by simp [f]
  have fneg (v : E) : f (-v) = f v := by
    have h := rep (hkU v) ho (hk v) (-v) (by simp)
    rw [dist_comm, rep ho (hkU v) (hk v) v (by simp)] at h
    exact (mul_left_cancel₀ (hk v).ne' h).symm
  have fpos (a : ℝ) (ha : 0 < a) (v : E) : f (a • v) = a * f v := by
    let t := k (a • v)
    have ht : 0 < t := hk _
    have h : o + t • (a • v) ∈ U := hkU _
    have hd := rep ho h ht (a • v) (by simp)
    rw [rep ho h (mul_pos ht ha) v (by rw [add_sub_cancel_left, smul_smul]), mul_assoc] at hd
    exact (mul_left_cancel₀ ht.ne' hd).symm
  have fadd (v w : E) : f (v + w) ≤ f v + f w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((shrink v).and (shrink (v+w)))).exists
    have hd := dist_triangle (H o) (H (o+t • v)) (H (o+t • (v+w)))
    rw [rep ho hvw ht (v+w) (by simp), rep ho hv ht v (by simp),
      rep hv hvw ht w (by simp [smul_add]), ← mul_add] at hd
    exact le_of_mul_le_mul_left hd ht
  refine ⟨Seminorm.of f fadd (fun a v ↦ ?_), fun p hp q hq ↦ ?_⟩
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · have h := fpos (-a) (neg_pos.mpr ha) v
      rw [neg_smul, fneg] at h
      simpa [Real.norm_eq_abs, abs_of_neg ha] using h
    · simp [fzero]
    · rw [Real.norm_of_nonneg ha.le, fpos a ha]
  · change dist (H p) (H q) = f (p-q)
    rw [dist_comm]
    simpa using rep hq hp zero_lt_one (p-q) (by simp)
theorem convex_seminorm_of_affine {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨N, hN⟩ := seminorm_of_interior_chords isOpen_interior hI H
    (fun {_ _ _ _} hp hq hr hs {_} hc he ↦ convex_chord_dist_eq H hseg hcon hp (interior_subset hq)
      hr (interior_subset hs) hc he)
  exact ⟨N, convex_chord_dist_boundary hC hI H hseg N hN⟩
end
section
open Set
theorem convex_sectorDomain {D : Set ℝ} (hD : Convex ℝ D) : Convex ℝ (sectorDomain D) := by
  intro p hp q hq a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
  change (a*p.1+b*q.1)+(a*p.2+b*q.2) ∈ D
  rw [show (a*p.1+b*q.1)+(a*p.2+b*q.2) = a*(p.1+p.2)+b*(q.1+q.2) by ring]
  exact hD hp.2.2 hq.2.2 ha hb hab
theorem sectorDomain_Icc_interior_nonempty {R : ℝ} (hR : 0 < R) :
    (interior (sectorDomain (Icc 0 R))).Nonempty := by
  let U := Ioo 0 (R/2) ×ˢ Ioo 0 (R/2)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub : U ⊆ sectorDomain (Icc 0 R) := by
    intro p hp
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hp
    exact ⟨hx.le, hy.le, add_nonneg hx.le hy.le, by linarith⟩
  refine ⟨(R/4,R/4), interior_maximal hsub hU ?_⟩
  have hquarter : R/4 ∈ Ioo 0 (R/2) := ⟨by linarith, by linarith⟩
  exact ⟨hquarter, hquarter⟩
variable {X : Type*} [MetricSpace X]
theorem sectorMap_triangle_seminorm (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {A B c R : ℝ} (hR : 0 < R)
    (ha : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ Icc 0 R, dist (a r) (b r) = c*r) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p ∈ sectorDomain (Icc 0 R), ∀ q ∈ sectorDomain (Icc 0 R),
      dist (sectorMap g a b p) (sectorMap g a b q) = N (p-q) := by
  let H := sectorMap g a b
  have hfrac {p q : ℝ × ℝ} (hp : p ∈ sectorDomain (Icc 0 R))
      (hq : q ∈ sectorDomain (Icc 0 R)) {t : ℝ} (ht : t ∈ Icc 0 1) :
      SectorFraction (H p) (H q) (H ((1-t) • p + t • q)) t := by
    change SectorFraction _ _ (sectorMap g a b _) _
    rw [sectorMap_affine g hB (convex_Icc _ _) ha hb hsep hp hq ht]
    exact sectorSegment_fraction g _ _ ht
  apply convex_seminorm_of_affine (convex_sectorDomain (convex_Icc _ _))
    (sectorDomain_Icc_interior_nonempty hR) H
  · exact fun _ hp _ hq _ ht ↦ (hfrac hp hq ht).1
  · intro z hz p hp q hq t ht
    simpa using hB _ _ _ _ _ _ t ht (hfrac hz hp ht) (hfrac hz hq ht)
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Set OAI.NumberTheory.Transcendence.Shared.SpectralBooks
variable {I J : Type}
theorem IsPseudo.nonneg {d : Distance I} (h : IsPseudo d) (x y : I) : 0 ≤ d x y := by
  let := h.space
  exact @dist_nonneg I _ x y
theorem Distance.of_pull_eq {d : Distance J} {e : Distance I} {f : I → J}
    (h : d.pull f = e) (x y : I) : d (f x) (f y) = e x y :=
  congrFun (congrFun h x) y
theorem Distance.continuous_pull (f : I → J) :
    Continuous (fun d : Distance J => d.pull f) := by unfold pull; fun_prop
public def Local (F : Family) (d : Distance I) : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (p : J → I), F.good (d.pull p)
variable {F : Family}
theorem Local.laws {d : Distance I} (h : Local F d) : WireLaws d where
  self x := (F.laws (h ![x])).self 0
  comm x y := (F.laws (h ![x, y])).comm 0 1
  triangle x y z := (F.laws (h ![x, y, z])).triangle 0 1 2
  convex a b z a' b' z' t ht hz hz' :=
    (F.laws (h ![a, b, z, a', b', z'])).convex 0 1 2 3 4 5 t ht hz hz'
  crossing x y z w t u δ ht hu hl hr p p' m m' :=
    (F.laws (h ![x, y, z, w, p, p', m, m'])).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
theorem Local.busemann [MetricSpace I] (h : Local F (dist : Distance I)) :
    SectorBusemann I :=
  fun _ _ _ _ _ _ => h.laws.convex _ _ _ _ _ _
theorem local_closed : IsClosed {d : Distance I | Local F d} := by
  simp only [Local, Set.ofPred_forall]
  exact isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun p => (F.closed J).preimage (Distance.continuous_pull p)
public inductive Term (I : Type) where
| leaf (i : I)
| mix (a b : Term I) (t : Icc (0 : ℝ) 1)
open Term
public def height : Term I → ℕ
| .leaf _ => 0
| .mix a b _ => max (height a) (height b) + 1
public structure Request (I : Type) where
  a : Term I
  b : Term I
  t : Icc (0 : ℝ) 1
public def Request.z (v : Request I) := mix v.a v.b v.t
theorem Request.lt (v : Request I) :
    height v.a < height v.z ∧ height v.b < height v.z := by
  simp only [z, height]; omega
public def req (v : Request I) : Set (Distance (Term I)) :=
  {d | Between d v.a v.b v.z v.t}
theorem req_closed (v : Request I) : IsClosed (req v) :=
  (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))
variable [Fintype I] [Nonempty I]
theorem satisfy_finite {d : Distance I} (hd : F.good d) {M : ℝ} (hdM : ∀ x y, d x y ≤ M)
    (s : Finset (Request I)) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (e : Distance J) (f : Term I → J),
      F.good e ∧ (∀ x y, e x y ≤ M) ∧ e.pull (f ∘ leaf) = d ∧
      ∀ v ∈ s, e.pull f ∈ req v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hne
    · let f : Term I → I
        | .leaf i => i
        | .mix .. => Classical.arbitrary _
      exact ⟨I, inferInstance, inferInstance, d, f, hd, hdM, rfl, by simp [he]⟩
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image (fun v => height v.z) hne
    obtain ⟨J, _, _, e, f, he, heM, hef, hi⟩ := ih _ (Finset.erase_ssubset hv)
    obtain ⟨e', he', hp, hz⟩ := F.insert he (f v.a) (f v.b) v.t v.t.property
    have hd' := Distance.of_pull_eq hp
    let f' (u : Term I) := if u = v.z then none else some (f u)
    refine ⟨Option J, inferInstance, inferInstance, e', f', he', ?_, ?_, ?_⟩
    · have h := F.laws he'
      have hh (x : J) : e' none (some x) ≤ M := by
        apply le_trans (h.convex _ _ _ (some x) (some x) _ _ v.t.property hz
          (by simp [Between, h.self]))
        rw [hd', hd']
        exact le_trans (add_le_add
          (mul_le_mul_of_nonneg_left (heM ..) (sub_nonneg.mpr v.t.property.2))
          (mul_le_mul_of_nonneg_left (heM ..) v.t.property.1)) (by linarith)
      rintro (_ | x) (_ | y)
      · simpa [h.self, (F.laws he).self] using heM (f v.a) (f v.a)
      · exact hh y
      · rw [h.comm]; exact hh x
      · rw [hd']; exact heM x y
    · rw [← hef]
      funext i j
      simp [Distance.pull, f', Request.z, hd']
    · intro w hw
      change Between e' (f' _) (f' _) (f' _) _
      have ha : w.a ≠ v.z := ne_of_apply_ne _ (lt_of_lt_of_le w.lt.1 (hmax w hw)).ne
      have hb : w.b ≠ v.z := ne_of_apply_ne _ (lt_of_lt_of_le w.lt.2 (hmax w hw)).ne
      by_cases hwv : w = v
      · subst w
        simpa [f', ha, hb] using hz
      · have hzw : w.z ≠ v.z := by cases w; cases v; simpa [Request.z] using hwv
        simp only [f', if_neg ha, if_neg hb, if_neg hzw, Between, hd']
        exact hi w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
theorem satisfy_all {d : Distance I} (hd : F.good d) :
    ∃ e : Distance (Term I), Local F e ∧ e.pull leaf = d ∧ ∀ v, e ∈ req v := by
  obtain ⟨M, hM⟩ := (finite_range (Function.uncurry d)).bddAbove
  have hc : IsCompact ({e : Distance (Term I) | ∀ x y, e x y ∈ Icc 0 M} ∩
      {e | Local F e ∧ e.pull leaf = d}) :=
    (isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc).inter_right
      (local_closed.inter (isClosed_eq (Distance.continuous_pull leaf) continuous_const))
  obtain ⟨e, ⟨-, he, he'⟩, hreq⟩ := hc.inter_iInter_nonempty req req_closed fun s => by
    obtain ⟨J, _, _, e, f, he, hM, hl, hr⟩ := satisfy_finite hd
      (fun x y => hM (mem_range_self (x, y))) s
    refine ⟨e.pull f, ⟨?_, fun p => F.pull he (f ∘ p), hl⟩, mem_iInter₂.mpr hr⟩
    exact fun x y => ⟨(F.laws he).nonneg _ _, hM ..⟩
  exact ⟨e, he, he', mem_iInter.mp hreq⟩
theorem geodesic_of_fraction {X : Type} [MetricSpace X] (hb : SectorBusemann X)
    (h : ∀ x y : X, ∀ t ∈ Icc (0 : ℝ) 1, ∃ z, SectorFraction x y z t) :
    IsGeodesic X := by
  intro x y
  have hz (t : ℝ) : ∃ z, t ∈ Icc (0 : ℝ) 1 → SectorFraction x y z t := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simpa [ht] using h x y t ht
    · exact ⟨x, fun h => (ht h).elim⟩
  choose f hf using hz
  refine ⟨f, ?_, ?_, ?_⟩
  · exact (dist_eq_zero.mp (by simpa using (hf 0 (by simp)).1)).symm
  · exact dist_eq_zero.mp (by simpa using (hf 1 (by simp)).2)
  have hh {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
      dist (f s) (f t) = (t - s) * dist x y := by
    have htp : 0 < t := lt_of_le_of_lt hs.1 hst
    obtain ⟨z, hz, hz'⟩ := h x (f t) (s/t) ⟨div_nonneg hs.1 ht.1, (div_le_one htp).mpr hst.le⟩
    rw [(hf t ht).1, ← mul_assoc, div_mul_cancel₀ _ htp.ne'] at hz
    rw [(hf t ht).1, ← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ htp.ne'] at hz'
    have he : f s = z := hb.fraction_unique hs (hf s hs) ⟨hz, by
      linarith only [hz, hz', (hf t ht).2, dist_triangle z (f t) y, dist_triangle x z y]⟩
    rwa [he]
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hst), hh hs ht hst]
  · simp
  · rw [abs_of_pos (sub_pos.mpr hts), dist_comm, hh ht hs hts]
theorem Family.realize (F : Family) {d : Distance I} (hd : F.good d) :
    ∃ (X : Type) (_ : MetricSpace X) (f : I → X),
      Local F (dist : Distance X) ∧ (∀ x y, dist (f x) (f y) = d x y) ∧ IsGeodesic X := by
  obtain ⟨e, he, hl, hr⟩ := satisfy_all hd
  let := he.laws.space
  let X := SeparationQuotient (Term I)
  let π : Term I → X := SeparationQuotient.mk
  have hp : Function.Surjective π := SeparationQuotient.surjective_mk
  have hX : Local F (dist : Distance X) := by
    intro J _ _ p
    choose q hq using fun j => hp (p j)
    rw [show p = π ∘ q from (funext hq).symm]
    exact he q
  refine ⟨X, inferInstance, π ∘ leaf, hX, Distance.of_pull_eq hl, ?_⟩
  apply geodesic_of_fraction hX.busemann
  intro x y t ht
  obtain ⟨a, rfl⟩ := hp x
  obtain ⟨b, rfl⟩ := hp y
  let v : Request I := ⟨a, b, t, ht⟩
  exact ⟨π v.z, hr v⟩
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Rigidity ===
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
noncomputable section
open Filter Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ∀ p m : E,
    t + u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))
private theorem exists_positive_direction (L : E →L[ℝ] ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : r < ‖L‖) : ∃ z : E, r * ‖z‖ < L z := by
  obtain ⟨z, hz⟩ := L.exists_mul_lt_of_lt_opNorm hr h
  rw [Real.norm_eq_abs, lt_abs] at hz
  rcases hz with h | h
  · exact ⟨z, h⟩
  · exact ⟨-z, by simpa using h⟩
private theorem eventually_cost_lt {x y z : E} {f g : E →L[ℝ] ℝ} {t u r : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hz : r * ‖z‖ < t * f z + u * g z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ‖ε • z‖ * r < t + u := by
  let cost (ε : ℝ) := t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * (‖z‖ * r)
  have dx : HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hf.hasLineDerivAt (-z)
  have dy : HasDerivAt (fun ε : ℝ => ‖y - ε • z‖) (-g z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hg.hasLineDerivAt (-z)
  have hd : HasDerivAt cost (t * -f z + u * -g z + ‖z‖ * r) 0 := by
    simpa [cost, Pi.add_def] using ((dx.const_mul t).add (dy.const_mul u)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (‖z‖ * r))
  have hs := hd.hasDerivWithinAt (s := Set.Ioi (0 : ℝ)) |>.limsup_slope_le'
    (Set.notMem_Ioi.mpr le_rfl) (show t * -f z + u * -g z + ‖z‖ * r < 0 by linarith)
  filter_upwards [hs, self_mem_nhdsWithin] with ε hε hpos
  have hp : 0 < ε := hpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul, sub_lt_zero] at hε
  simpa [cost, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_assoc, hx, hy] using hε
theorem ShiftedCrossingCost.smooth_dual {x y : E} {f g : E →L[ℝ] ℝ}
    (cost : ShiftedCrossingCost E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  let A := ‖t • f + u • g‖
  let B := ‖t • f - u • g‖
  let S := t ^ 2 + u ^ 2
  have htf : ‖t • f‖ ≤ t := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
      mul_le_mul_of_nonneg_left (hf.le_of_lipschitz lipschitzWith_one_norm) ht.le
  have hug : ‖u • g‖ ≤ u := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hu] using
      mul_le_mul_of_nonneg_left (hg.le_of_lipschitz lipschitzWith_one_norm) hu.le
  have hA : A ≤ t + u := (norm_add_le _ _).trans (add_le_add htf hug)
  have hB : B ≤ t + u := (norm_sub_le _ _).trans (add_le_add htf hug)
  have hA₀ : 0 ≤ A := norm_nonneg _
  have hB₀ : 0 ≤ B := norm_nonneg _
  have hA₂ : A ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ A) hA, sq_nonneg (t-u)]
  have hB₂ : B ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ B) hB, sq_nonneg (t-u)]
  change A ^ 2 + B ^ 2 ≤ 2 * S
  by_contra! hfail
  let δ := (A ^ 2 - B ^ 2) / 2
  have hmin : -S < δ := by dsimp [δ]; linarith
  have hmax : δ < S := by dsimp [δ]; linarith
  have hplus : Real.sqrt (S + δ) < A := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S + δ by linarith), show S + δ < A ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S + δ)]
  have hminus : Real.sqrt (S - δ) < B := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S - δ by linarith), show S - δ < B ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S - δ)]
  obtain ⟨p, hp⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hplus
  obtain ⟨m, hm⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hminus
  have hg' : HasFDerivAt (‖·‖) (-g) (-y) := by
    simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)
  have ep := eventually_cost_lt hx hy hf hg (t := t) (u := u) (z := p) (by simpa using hp)
  have em := eventually_cost_lt hx (norm_neg y ▸ hy) hf hg' (t := t) (u := u) (z := m)
    (by simpa [sub_eq_add_neg] using hm)
  obtain ⟨ε, h₁, h₂⟩ := (ep.and em).exists
  exact (not_lt_of_ge (cost x y hx hy t u δ ht hu hmin hmax (ε • p) (ε • m)))
    (max_lt h₁ h₂)
end
end
end
section
open Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def smoothNormDerivatives (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] ℝ) :=
  {f | ∃ x : E, ‖x‖ = 1 ∧ HasFDerivAt (fun z : E => ‖z‖) f x}
theorem smoothNormDerivatives_norm_le_one {f : E →L[ℝ] ℝ}
    (hf : f ∈ smoothNormDerivatives E) : ‖f‖ ≤ 1 := by
  obtain ⟨x, _, hx⟩ := hf
  rw [← hx.fderiv]
  exact NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E))
theorem exists_smoothNormDerivative_gt [FiniteDimensional ℝ E] [Nontrivial E]
    (v : E) {r : ℝ} (hr : r < ‖v‖) :
    ∃ f ∈ smoothNormDerivatives E, r < f v := by
  obtain ⟨x, hxv, hx⟩ := Metric.dense_iff.mp (dense_differentiableAt_norm (E := E))
    v ((‖v‖ - r) / 2) (by linarith)
  change DifferentiableAt ℝ (fun z : E => ‖z‖) x at hx
  have hx0 : x ≠ 0 := fun h => not_differentiableAt_norm_zero E (h ▸ hx)
  let f := fderiv ℝ (fun z : E => ‖z‖) x
  have hmem : f ∈ smoothNormDerivatives E :=
    ⟨‖x‖⁻¹ • x, norm_smul_inv_norm (𝕜 := ℝ) hx0,
      hx.hasFDerivAt.hasFDerivAt_norm_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hx0))⟩
  refine ⟨f, hmem, ?_⟩
  have hdiff : f (x - v) ≤ ‖x - v‖ := calc
    f (x - v) ≤ ‖f (x - v)‖ := le_norm_self _
    _ ≤ ‖f‖ * ‖x - v‖ := f.le_opNorm _
    _ ≤ 1 * ‖x - v‖ := by gcongr; exact smoothNormDerivatives_norm_le_one hmem
    _ = ‖x - v‖ := one_mul _
  rw [map_sub, show f x = ‖x‖ from hx.fderiv_norm_self] at hdiff
  rw [Metric.mem_ball, dist_eq_norm] at hxv
  have htri := norm_sub_norm_le v x
  rw [norm_sub_rev] at htri
  linarith
end
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem mem_closure_convexHull_of_norming {S : Set (E →L[ℝ] ℝ)}
    (hS : ∀ x : E, ∀ r < ‖x‖, ∃ g ∈ S, r < g x) {f : E →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) :
    f ∈ closure (convexHull ℝ S) := by
  by_contra hout
  obtain ⟨L, r, hsep, hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S).closure isClosed_closure hout
  let L' : Module.Dual ℝ (Module.Dual ℝ E) :=
    L.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  let x := (Module.evalEquiv ℝ E).symm L'
  have heval (g : E →L[ℝ] ℝ) : g x = L g :=
    Module.apply_evalEquiv_symm_apply ℝ E g.toLinearMap L'
  have hfx : f x ≤ ‖x‖ := calc
    f x ≤ ‖f x‖ := le_abs_self _
    _ ≤ 1 * ‖x‖ := f.le_of_opNorm_le hf x
    _ = ‖x‖ := one_mul _
  rw [← heval f] at hr
  obtain ⟨g, hg, hrg⟩ := hS x r (hr.trans_le hfx)
  rw [heval g] at hrg
  exact (hsep g (subset_closure (subset_convexHull ℝ S hg))).not_gt hrg
end
section
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem crossingBound_closure_convexHull (S : Set E) (t u C : ℝ)
    (h : ∀ f ∈ S, ∀ g ∈ S, ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C)
    {f g : E} (hf : f ∈ closure (convexHull ℝ S)) (hg : g ∈ closure (convexHull ℝ S)) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C := by
  let plus : E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E + u • LinearMap.snd ℝ E E
  let minus : E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E - u • LinearMap.snd ℝ E E
  let A := {p : E × E | ‖t • p.1 + u • p.2‖ ^ 2 + ‖t • p.1 - u • p.2‖ ^ 2 ≤ C}
  have hsq : ConvexOn ℝ univ (fun x : E ↦ ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hplus : ConvexOn ℝ univ (fun p : E × E ↦ ‖plus p‖ ^ 2) := hsq.comp_linearMap plus
  have hminus : ConvexOn ℝ univ (fun p : E × E ↦ ‖minus p‖ ^ 2) := hsq.comp_linearMap minus
  have hc : Convex ℝ A := by
    simpa [A, plus, minus] using (hplus.add hminus).convex_le C
  have hclosed : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hp : (f, g) ∈ closure (convexHull ℝ (S ×ˢ S)) := by
    rw [convexHull_prod, closure_prod_eq]
    exact ⟨hf, hg⟩
  exact closure_minimal (convexHull_min (fun p hp ↦ h p.1 hp.1 p.2 hp.2) hc) hclosed hp
variable [FiniteDimensional ℝ E] [Nontrivial E]
theorem closure_convexHull_smoothNormDerivatives :
    closure (convexHull ℝ (smoothNormDerivatives E)) = Metric.closedBall 0 1 := by
  apply Subset.antisymm
  · apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall ..)
    intro f hf
    simpa using smoothNormDerivatives_norm_le_one hf
  · exact fun _ hf ↦ mem_closure_convexHull_of_norming
      (fun x _ hr ↦ exists_smoothNormDerivative_gt x hr) (by simpa using hf)
theorem dualBall_crossingBound_of_smooth (t u : ℝ)
    (h : ∀ (x y : E) (f g : E →L[ℝ] ℝ), ‖x‖ = 1 → ‖y‖ = 1 →
      HasFDerivAt (fun z : E ↦ ‖z‖) f x → HasFDerivAt (fun z : E ↦ ‖z‖) g y →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))
    (f g : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  apply crossingBound_closure_convexHull (smoothNormDerivatives E) t u
  · rintro a ⟨x, hx, ha⟩ b ⟨y, hy, hb⟩
    exact h x y a b hx hy ha hb
  · simpa [closure_convexHull_smoothNormDerivatives] using hf
  · simpa [closure_convexHull_smoothNormDerivatives] using hg
end
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem parallelogram_eq_of_le (h : ∀ a b : V,
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) (x y : V) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine le_antisymm (h x y) ?_
  have h' := h (x + y) (x - y)
  have hp : x + y + (x - y) = (2 : ℝ) • x := by rw [two_smul]; abel
  have hm : x + y - (x - y) = (2 : ℝ) • y := by rw [two_smul]; abel
  rw [hp, hm, norm_smul, norm_smul, Real.norm_ofNat] at h'
  linarith
theorem innerProductSpace_of_dualParallelogramLe
    (h : ∀ a b : StrongDual ℝ V,
      ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :
    Nonempty (InnerProductSpace ℝ V) := by
  let : InnerProductSpace ℝ (StrongDual ℝ V) :=
    InnerProductSpace.ofNorm ℝ fun a b ↦ by simpa [sq] using parallelogram_eq_of_le h a b
  let j := NormedSpace.inclusionInDoubleDualLi (E := V) ℝ
  let r := (InnerProductSpace.toDual ℝ (StrongDual ℝ V)).symm
  refine ⟨InnerProductSpace.ofNorm ℝ fun x y ↦ ?_⟩
  simpa only [← r.map_add, ← r.map_sub, ← j.map_add, ← j.map_sub,
    LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
    using parallelogram_law_with_norm_mul ℝ (r (j x)) (r (j y))
theorem innerProductSpace_of_dualBallParallelogramLe
    (h : ∀ (t u : ℝ), 0 < t → 0 < u → ∀ f g : StrongDual ℝ V, ‖f‖ ≤ 1 → ‖g‖ ≤ 1 →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2)) :
    Nonempty (InnerProductSpace ℝ V) := by
  apply innerProductSpace_of_dualParallelogramLe
  intro a b
  by_cases ha : a = 0
  · subst a; simp; linarith
  by_cases hb : b = 0
  · subst b; simp; linarith
  have normed (v : StrongDual ℝ V) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hv)]
  simpa [smul_smul, norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hb] using
    h ‖a‖ ‖b‖ (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
      (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) (normed a ha) (normed b hb)
end
section
theorem ShiftedCrossingCost.innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (cost : ShiftedCrossingCost E) :
    Nonempty (InnerProductSpace ℝ E) := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    refine ⟨InnerProductSpace.ofNorm ℝ (fun a b ↦ ?_)⟩
    simp [Subsingleton.elim a 0, Subsingleton.elim b 0]
  | inr h =>
    apply innerProductSpace_of_dualBallParallelogramLe
    exact fun t u ht hu ↦ dualBall_crossingBound_of_smooth t u
      (fun _ _ _ _ hx hy hf hg ↦ cost.smooth_dual hx hy hf hg ht hu)
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Set Filter Topology OAI.NumberTheory.Transcendence.Shared.SpectralBooks
variable {F : Family}
public def HasPlane (F : Family) : Prop :=
  Local F (dist : Distance (EuclideanSpace ℝ (Fin 2)))
section Linear
variable {E : Type} [NormedAddCommGroup E]
theorem Local.shifted [NormedSpace ℝ E] (h : Local F (dist : Distance E)) :
    ShiftedCrossingCost E := by
  intro x y hx hy t u δ ht hu hl hr p m
  have ha (z : E) : dist z (-z) = 2 * ‖z‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat]
  have hh := h.laws.crossing x (-x) y (-y) t u δ ht hu hl hr p (-p) m (-m)
  rw [ha, ha, ha, ha, hx, hy, dist_neg_neg, dist_neg_neg, dist_neg_neg,
    show dist y (-m) = dist (-y) m by simpa using dist_neg_neg (-y) m] at hh
  simp only [dist_eq_norm, le_max_iff] at hh
  rw [le_max_iff]
  rcases hh with h'|h'
  · left; linarith only [h']
  · right; linarith only [h']
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem isometry_of_dim {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (h : Module.finrank ℝ E ≤ Module.finrank ℝ E') :
    Nonempty (E →ₗᵢ[ℝ] E') := by
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp h
  let e := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ f.range)
    (finCongr (LinearMap.finrank_range_of_inj hf).symm)
  exact ⟨f.range.subtypeₗᵢ.comp e.toLinearIsometry⟩
theorem Local.line (h : Local F (dist : Distance E)) (hn : ¬HasPlane F) :
    Nonempty (E →ₗᵢ[ℝ] ℝ) := by
  apply isometry_of_dim
  rw [Module.finrank_self]
  by_contra! hdim
  have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤ Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨e⟩ := isometry_of_dim this
  apply hn
  intro I _ _ p
  convert h (e ∘ p) using 1
  funext x y
  exact (e.dist_map _ _).symm
theorem Local.acute (h : Local F (dist : Distance E)) (hn : ¬HasPlane F) (x y : E)
    (hlt : ‖x-y‖ < ‖x‖ + ‖y‖) : ‖x-y‖^2 < ‖x‖^2 + ‖y‖^2 := by
  obtain ⟨e⟩ := h.line hn
  rw [← e.norm_map, ← e.norm_map x, ← e.norm_map y, map_sub] at *
  simp only [Real.norm_eq_abs] at *
  have hh := pow_lt_pow_left₀ hlt (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs, add_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at hh
  have hp : 0 < e x * e y := by
    by_contra! hh'
    rw [abs_of_nonpos hh'] at hh
    linarith only [hh]
  simp only [sq_abs]
  linarith only [hp]
end Linear
public structure SectorLaws (F : Family) (a c d : ℝ) (D : ℝ → ℝ) : Prop where
  quadratic : ∀ t ∈ Icc (0 : ℝ) 1, D t ^2 = (1-t)*a^2 + t*d^2 - t*(1-t)*c^2
  acute : ¬HasPlane F → d < a+c → d^2 < a^2+c^2
theorem sector_E {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : Local F (dist : Distance E))
    (x y : E) {D : ℝ → ℝ} (hD : ∀ t ∈ Icc (0 : ℝ) 1, D t = ‖x - t • y‖) :
    SectorLaws F ‖x‖ ‖y‖ ‖x-y‖ D := by
  let : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ (by
    obtain ⟨_⟩ := h.shifted.innerProductSpace
    exact parallelogram_law_with_norm_mul ℝ)
  refine ⟨?_, fun hn => h.acute hn x y⟩
  intro t ht
  rw [hD t ht, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1]
  ring
theorem sector_N {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (N : Seminorm ℝ E) (h : Local F (fun x y => N (x-y)))
    (x y : E) {D : ℝ → ℝ} (hD : ∀ t ∈ Icc (0 : ℝ) 1, D t = N (x - t • y)) :
    SectorLaws F (N x) (N y) (N (x-y)) D := by
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ E := ⟨fun r z => (map_smul_eq_mul N r z).le⟩
  let π := (SeparationQuotient.mkCLM ℝ E).toLinearMap
  have hs : Function.Surjective π := SeparationQuotient.surjective_mk
  let := FiniteDimensional.of_surjective π hs
  have hn (z : E) : N z = ‖π z‖ := rfl
  rw [hn, hn y, hn (x-y), map_sub]
  refine sector_E ?_ _ _ fun t ht => ?_
  · intro I _ _ p
    choose q hq using fun i => hs (p i)
    convert h q using 1
    funext i j
    change dist _ _ = N _
    rw [hn, map_sub, hq, hq, dist_eq_norm]
  · rw [hD t ht, hn, map_sub, map_smul]
variable {X : Type} [MetricSpace X]
theorem patch (h : Local F (dist : Distance X))
    {C : Set (ℝ × ℝ)} (hc : (interior C).Nonempty)
    (H : ℝ × ℝ → X) (N : Seminorm ℝ (ℝ × ℝ))
    (hN : ∀ x ∈ C, ∀ y ∈ C, dist (H x) (H y) = N (x-y)) :
    Local F (fun x y => N (x-y)) := by
  intro I _ _ p
  obtain ⟨z, hz⟩ := hc
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, z + r • p i ∈ C := by
    apply eventually_all.mpr
    intro i
    have hh : ContinuousAt (fun r : ℝ => z + r • p i) 0 := by fun_prop
    apply hh.continuousWithinAt
    simpa using mem_interior_iff_mem_nhds.mp hz
  obtain ⟨r, hpos, hr⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have hr0 : 0 < r := hpos
  convert F.smul (h (fun i => H (z + r • p i))) (r⁻¹) (inv_pos.mpr hr0) using 1
  funext i j
  change N _ = r⁻¹ * dist (H _) (H _)
  rw [hN _ (hr i) _ (hr j), add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg hr0.le, inv_mul_cancel_left₀ hr0.ne']
theorem sector (h : Local F (dist : Distance X)) (g : IsGeodesic X)
    {o x z : X} {a b : ℝ → X} (ha : IsSegment a o x) (hb : IsSegment b o z)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, dist (a t) (b t) = dist x z * t) :
    SectorLaws F (dist o x) (dist o z) (dist x z) (fun t => dist x (b t)) := by
  obtain ⟨N, hN⟩ := sectorMap_triangle_seminorm g h.busemann zero_lt_one ha.2.2 hb.2.2 hs
  have haxes (s) (hs' : s ∈ Icc (0 : ℝ) 1) (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (a s) (b t) = N ((s,0)-(0,t)) := by
    rw [← (sectorMap_axes g hs hs'.1 hs').1, ← (sectorMap_axes g hs ht.1 ht).2, hN]
    · exact ⟨hs'.1, le_rfl, by simpa⟩
    · exact ⟨le_rfl, ht.1, by simpa⟩
  have hx : dist o x = N (1,0) := by
    rw [dist_comm]
    simpa [ha.2.1, hb.1, ← Prod.zero_eq_mk] using haxes 1 (by simp) 0 (by simp)
  have hz : dist o z = N (0,1) := by
    simpa only [ha.1, hb.2.1, ← Prod.zero_eq_mk, zero_sub, map_neg_eq_map] using haxes 0 (by simp) 1 (by simp)
  have hxz := haxes 1 (by simp) 1 (by simp)
  rw [ha.2.1, hb.2.1] at hxz
  rw [hx, hz, hxz]
  refine sector_N N (patch h (sectorDomain_Icc_interior_nonempty zero_lt_one) _ _ hN)
    _ _ fun t ht => ?_
  simpa [ha.2.1, Prod.smul_mk] using haxes 1 (by simp) t ht
variable {I : Type} [Fintype I] [Nonempty I] {d : Distance I}
public def Tight (F : Family) (o x y : I) (d : Distance I) : Prop :=
  ∀ e : Distance I, F.good e → e ≤ d → e o = d o → e x y = d x y → e = d
theorem tighten (hd : F.good d) (o x y : I) :
    ∃ e : Distance I, F.good e ∧ e ≤ d ∧ e o = d o ∧ e x y = d x y ∧ Tight F o x y e := by
  let K := Icc 0 d ∩ {e | F.good e ∧ e o = d o ∧ e x y = d x y}
  have hc : IsCompact K := isCompact_Icc.inter_right ((F.closed _).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)))
  have hk : d ∈ K := ⟨⟨(F.laws hd).nonneg, le_rfl⟩, hd, rfl, rfl⟩
  obtain ⟨e, ⟨⟨-, he⟩, hg, ho, hxy⟩, hm⟩ := hc.exists_isMinOn ⟨d, hk⟩
    (f := fun e => ∑ p : I × I, e p.1 p.2) (by fun_prop)
  refine ⟨e, hg, he, ho, hxy, ?_⟩
  intro b hb hle hbo hbxy
  funext i j
  by_contra hne
  refine not_lt_of_ge (isMinOn_iff.mp hm b
    ⟨⟨(F.laws hb).nonneg, hle.trans he⟩, hb, hbo.trans ho, hbxy.trans hxy⟩) ?_
  exact Finset.sum_lt_sum (fun _ _ => hle _ _) ⟨(i,j), Finset.mem_univ _, (hle i j).lt_of_ne hne⟩
variable {o x y : I}
theorem Tight.scaling (htg : Tight F o x y d) (hs : d o x + d o y = d x y)
    (h : Local F (dist : Distance X)) {p : I → X} (hp : ∀ i j, dist (p i) (p j) = d i j)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : I → X}
    (hq : ∀ i, SectorFraction (p o) (p i) (q i) t) (i j : I) :
    dist (q i) (q j) = t * d i j := by
  have hle (a b) : dist (q a) (q b) ≤ t * d a b := by
    simpa [dist_self, ← hp] using h.busemann _ _ _ _ _ _ _ ht (hq a) (hq b)
  rcases ht.1.eq_or_lt with h0|ht0
  · exact (hle i j).antisymm (by rw [← h0, zero_mul]; exact dist_nonneg)
  let e : Distance I := fun a b => t⁻¹ * dist (q a) (q b)
  have hed : e ≤ d := fun a b => (inv_mul_le_iff₀ ht0).mpr (hle a b)
  have hor : e o = d o := by
    funext a
    have he : p o = q o := dist_eq_zero.mp (by simpa using (hq o).1)
    dsimp [e]
    rw [← he, (hq a).1, hp, inv_mul_cancel_left₀ ht0.ne']
  have hxy : e x y = d x y := by
    refine (hed x y).antisymm ((le_inv_mul_iff₀ ht0).mpr ?_)
    have hx := dist_triangle (p x) (q x) (p y)
    rw [hp, dist_comm (p x), (hq x).2, hp] at hx
    have hy := dist_triangle (q x) (q y) (p y)
    rw [(hq y).2, hp] at hy
    rw [← hs] at hx ⊢
    linarith only [hx, hy]
  rw [← htg e (F.smul (h q) _ (inv_pos.mpr ht0)) hed hor hxy]
  exact (mul_inv_cancel_left₀ ht0.ne' _).symm
theorem glue {t L c dx dy : ℝ} {D E : ℝ → ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L)
    (hx : SectorLaws F (t*L) c dx D)
    (hy : SectorLaws F ((1-t)*L) c dy E)
    (hsum : ∀ s, L ≤ D s + E s) :
    c^2 ≤ (1-t)*dx^2 + t*dy^2 - t*(1-t)*L^2 ∧
      (¬HasPlane F → t*L+c ≤ dx ∨ (1-t)*L+c ≤ dy) := by
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have he : c^2 ≤ (1-t)*dx^2 + t*dy^2 - t*(1-t)*L^2 := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        (1-s)*c^2 ≤ (1-t)*dx^2 + t*dy^2 - t*(1-t)*L^2 := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      have hw : t*(1-t)*L^2 ≤ (1-t)*D s^2 + t*E s^2 := by
        linear_combination t*(1-t) * (pow_le_pow_left₀ hL (hsum s) 2)
          + sq_nonneg ((1-t)*D s - t*E s)
      rw [hx.quadratic s ⟨hs.1.le,hs.2⟩, hy.quadratic s ⟨hs.1.le,hs.2⟩] at hw
      apply le_of_mul_le_mul_left _ hs.1
      linear_combination hw
    have hcont : ContinuousAt (fun s : ℝ => (1-s)*c^2) 0 := by fun_prop
    simpa using le_of_tendsto hcont.continuousWithinAt hev
  refine ⟨he, fun hn => ?_⟩
  by_contra! hh
  have hxa := hx.acute hn hh.1
  have hya := hy.acute hn hh.2
  rcases h0.eq_or_lt with h | h
  · rw [← h] at he hxa
    linarith only [he, hxa]
  · linarith only [he, mul_le_mul_of_nonneg_left hxa.le h1, mul_lt_mul_of_pos_left hya h]
theorem comparisons (hd : F.good d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : Between d x y o t) (z : I) :
    d o z^2 ≤ (1-t)*d x z^2 + t*d y z^2 - t*(1-t)*d x y^2 ∧
      (¬HasPlane F → d o x + d o z ≤ d x z ∨ d o y + d o z ≤ d y z) := by
  obtain ⟨e, he, hle, hor, hxy, htg⟩ := tighten hd o x y
  have hx : d o x = t * d x y := ((F.laws hd).comm o x).trans ho.1
  have hs : e o x + e o y = e x y := by rw [hor, hx, ho.2, hxy]; ring
  obtain ⟨X, _, p, hX, hp, g⟩ := F.realize he
  let f (i : I) := sectorSegment g (p o) (p i)
  have hf (i : I) : IsSegment (f i) (p o) (p i) := (g (p o) (p i)).choose_spec
  have hlaws (i : I) : SectorLaws F (d o i) (d o z) (e i z)
      (fun s => dist (p i) (f z s)) := by
    rw [← hor, ← hp, ← hp o z, ← hp i z]
    apply sector hX g (hf i) (hf z)
    intro s hs'
    rw [hp, mul_comm]
    exact htg.scaling hs hX hp hs' (q := fun j => f j s)
      (fun _ => sectorSegment_fraction g _ _ hs') i z
  have hxl := hlaws x
  have hyl := hlaws y
  rw [hx] at hxl
  rw [ho.2] at hyl
  obtain ⟨hc, ha⟩ := glue ht ((F.laws hd).nonneg _ _) hxl hyl fun s => by
    rw [← hxy, ← hp]; exact dist_triangle_right ..
  have hsq (i : I) : e i z^2 ≤ d i z^2 :=
    pow_le_pow_left₀ ((F.laws he).nonneg ..) (hle i z) 2
  rw [hx, ho.2]
  exact ⟨hc.trans (sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (hsq x) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hsq y) ht.1)) le_rfl),
    fun hn => (ha hn).imp (·.trans (hle x z)) (·.trans (hle y z))⟩
theorem Family.cat (F : Family) (hd : F.good d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : Between d x y o t) (z : I) :
    d o z^2 ≤ (1-t)*d x z^2 + t*d y z^2 - t*(1-t)*d x y^2 :=
  (comparisons hd ht ho z).1
theorem Family.plane (F : Family) (hd : F.good d) (hnt : NonTree d)
    {J : Type} [Fintype J] [Nonempty J] (p : J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y)) := by
  suffices h : HasPlane F from h p
  obtain ⟨x, y, z, w, h⟩ := hnt
  rw [max_lt_iff] at h
  have hL := F.laws hd
  have hp : 0 < d x y := by
    linarith only [h.1, hL.triangle z x w, hL.triangle x y w, hL.comm x z]
  let a := (d x z - d y z + d x y)/2
  have ha : a ∈ Icc 0 (d x y) := by
    unfold a
    constructor <;> linarith only [hL.triangle x y z, hL.triangle y x z, hL.comm x y]
  have ht : a / d x y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ha.1 hp.le, (div_le_one hp).mpr ha.2⟩
  obtain ⟨e, he, hef, ho⟩ := F.insert hd x y _ ht
  by_contra hn
  have heq := Distance.of_pull_eq hef
  have hLe := F.laws he
  have hx : e none (some x) = a := by
    rw [hLe.comm, ho.1, heq, div_mul_cancel₀ _ hp.ne']
  have hy : e none (some y) = d x y - a := by
    rw [ho.2, heq, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  have hz := (comparisons he ht ho (some z)).2 hn
  have hw := (comparisons he ht ho (some w)).2 hn
  rw [heq, heq, hx, hy] at hz hw
  have hzw := hLe.triangle (some z) none (some w)
  rw [heq, hLe.comm (some z)] at hzw
  unfold a at hz hw
  rcases hz with hz | hz <;> rcases hw with hw | hw <;>
    linarith only [hz, hw, hzw, h.1, h.2]
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Set Filter Topology AffineMap
variable {F : Family} {A : Type} (C : Constraint F A)
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem dist_move (x y z : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (lineMap x y t) z ^ 2 =
      (1-t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1-t) * dist x y ^ 2 := by
  rw [dist_comm, dist_comm x z, dist_comm y z, dist_comm x y]
  simp only [dist_eq_norm]
  rw [show z - lineMap x y t = z - x - t • (y - x) by
        simp [lineMap_apply]; abel, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht, show z - y = z - x - (y - x) by abel]
  rw [norm_sub_sq_real (x := z - x)]
  ring
theorem min_flip (x y z : E)
    (h : ∀ t ∈ Icc (0:ℝ) 1, dist x z ≤ dist (lineMap x y t) z)
    {t : ℝ} (ht : 0 ≤ t) : dist x y ≤ dist (lineMap x z t) y := by
  have he : dist x y ^ 2 ≤ dist y z ^ 2 - dist x z ^ 2 := by
    have ha : Continuous (fun t : ℝ => (1-t) * dist x y ^ 2) := by fun_prop
    simpa using le_of_tendsto (ha.continuousWithinAt (x := 0) (s := Ioi 0)) (b := dist y z ^ 2 - dist x z ^ 2) (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      apply le_of_mul_le_mul_left _ hs.1
      have := pow_le_pow_left₀ dist_nonneg (h s ⟨hs.1.le, hs.2⟩) 2
      rw [dist_move _ _ _ hs.1.le] at this
      linarith only [this])
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_move _ _ _ ht, dist_comm z y]
  linarith only [mul_le_mul_of_nonneg_left he ht, mul_nonneg (sq_nonneg t) (sq_nonneg (dist x z))]
section Insert
public def feasible (i : A → I) (d : Distance I) (p : I → E)
    (x : E) (e : Distance (Option I)) : Prop :=
  C.holds (some ∘ i) e ∧ e.pull some = d ∧
  ∀ a, e none (some a) ≤ dist x (p a)
variable {C} {i : A → I} {d : Distance I} {p : I → E}
theorem feasible.compact [FiniteDimensional ℝ E] (z : E) (R : ℝ) :
    IsCompact {P : E × Distance (Option I) | dist P.1 z ≤ R ∧ feasible C i d p P.1 P.2} := by
  let b : Distance (Option I)
    | none, none => 0
    | some a, none => R + dist z (p a)
    | none, some a => R + dist z (p a)
    | some a, some b => d a b
  let := FiniteDimensional.proper_real E
  apply ((isCompact_closedBall z R).prod
    (isCompact_Icc (a := 0) (b := b))).of_isClosed_subset
  · refine (isClosed_le (by fun_prop) continuous_const).and
      (((C.closed _).preimage continuous_snd).and
      ((isClosed_eq ((Distance.continuous_pull _).comp continuous_snd) continuous_const).and
        ?_))
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop)
  · rintro ⟨x, e⟩ ⟨hx, he, hed, hr⟩
    change dist x z ≤ R at hx
    have hl : WireLaws e := F.laws (C.good he)
    refine ⟨hx, hl.nonneg, ?_⟩
    change e ≤ b
    have hub (a : I) : e none (some a) ≤ R + dist z (p a) :=
      (hr a).trans ((dist_triangle _ z _).trans (by gcongr))
    rintro (_|a) (_|c)
    · exact (hl.self _).le
    · exact hub _
    · rw [hl.comm]
      exact hub _
    · exact (Distance.of_pull_eq hed _ _).le
theorem feasible.move (hd : ∀ a b, d a b ≤ dist (p a) (p b))
    {x : E} {e : Distance (Option I)} (h : feasible C i d p x e)
    {a : I} (ha : e none (some a) = dist x (p a))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ e', feasible C i d p (lineMap x (p a) t) e' := by
  obtain ⟨e', he', he, hb⟩ := C.insert h.1 none (some a) _ ht
  let g : Option I → Option (Option I) := Option.map some
  refine ⟨e'.pull g, C.pull _ _ he', ?_, ?_⟩
  · change (e'.pull some).pull some = d
    rw [he, h.2.1]
  · intro b
    have hc := F.cat (C.good he') ht hb (some (some b))
    simp only [Distance.of_pull_eq he] at hc
    rw [ha] at hc
    apply le_of_sq_le_sq (hc.trans _) dist_nonneg
    rw [dist_move _ _ _ ht.1]
    have hpos := (F.laws (C.good h.1)).nonneg
    have ht' := sub_nonneg.mpr ht.2
    have ht0 := ht.1
    gcongr
    · exact hpos _ _
    · exact h.2.2 b
    · exact hpos _ _
    · rw [Distance.of_pull_eq h.2.1]
      exact hd _ _
theorem insert [FiniteDimensional ℝ E] (hc : C.holds i d)
    (hd : ∀ a b, d a b ≤ dist (p a) (p b)) (z : E) :
    ∃ e, feasible C i d p z e := by
  let a₀ : I := Classical.ofNonempty
  let g : Option I → I := (·.getD a₀)
  have hf : feasible C i d p (p a₀) (d.pull g) := ⟨C.pull _ _ hc, rfl, hd _⟩
  obtain ⟨⟨x,e⟩, ⟨hx, h⟩, hmin⟩ := (feasible.compact z (dist (p a₀) z)).exists_isMinOn
    ⟨(p a₀, _), le_rfl, hf⟩ (continuous_fst.dist (continuous_const (y := z))).continuousOn
  change feasible C i d p x e at h
  have hm {y e'} (hy : feasible C i d p y e') : dist x z ≤ dist y z := by
    rcases le_total (dist y z) (dist (p a₀) z) with hy' | hy'
    · exact @hmin (y,e') ⟨hy',hy⟩
    · exact hx.trans hy'
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a, e none (some a) ≤ dist (lineMap x z t) (p a) := by
    rw [eventually_all]
    intro a
    rcases (h.2.2 a).lt_or_eq with ha | ha
    · have ct : Continuous (fun t : ℝ => dist (lineMap x z t) (p a)) := by fun_prop
      exact ct.continuousWithinAt.eventually (le_mem_nhds (by simpa))
    · rw [ha]
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply min_flip x _ _ _ (le_of_lt ht)
      intro s hs
      obtain ⟨_, hf'⟩ := h.move hd ha hs
      exact hm hf'
  obtain ⟨t, hr, ht⟩ := (hr.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))).exists
  have hle := hm ⟨h.1, h.2.1, hr⟩
  rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at hle
  have he : x = z := by
    by_contra hne
    linarith only [hle, mul_pos ht.1 (dist_pos.mpr hne)]
  rw [← he]
  exact ⟨_, h⟩
end Insert
variable [FiniteDimensional ℝ E]
open Function
theorem extend (p : J → E) {I : Type} [Fintype I] [Nonempty I]
    {i : A → I} {d : Distance I} (hc : C.holds i d)
    (f : I → J) (hf : Injective f)
    (hd : ∀ a b, d a b ≤ dist (p (f a)) (p (f b))) :
    ∃ e : Distance J, C.holds (f ∘ i) e ∧ e.pull f = d ∧
      ∀ a b, e a b ≤ dist (p a) (p b) := by
  by_cases hs : Surjective f
  · obtain ⟨g, hg⟩ := hs.hasRightInverse
    have hl := hg.leftInverse_of_injective hf
    refine ⟨d.pull g, C.pull _ _ ?_, ?_, ?_⟩
    · simpa only [← comp_assoc, hl.id, id_comp]
    · funext a b; simp [Distance.pull, hl a, hl b]
    · intro a b; simpa only [Distance.pull, hg a, hg b] using hd (g a) (g b)
  simp only [Surjective, not_forall, not_exists] at hs
  obtain ⟨y, hy⟩ := hs
  let g : Option I → J := Option.elim' y f
  have hg : Injective g := by
    rintro (_|a) (_|b) h
    · rfl
    · exact (hy _ h.symm).elim
    · exact (hy _ h).elim
    · exact congrArg some (hf h)
  obtain ⟨e, he, heq, hr⟩ := insert hc (p := p ∘ f) hd (p y)
  have hl := F.laws (C.good he)
  have hd' : ∀ a b, e a b ≤ dist (p (g a)) (p (g b)) := by
    rintro (_|a) (_|b)
    · rw [hl.self]; exact dist_nonneg
    · exact hr _
    · rw [hl.comm, dist_comm]; exact hr _
    · rw [Distance.of_pull_eq heq]; exact hd _ _
  obtain ⟨e', he', he'e, hr'⟩ := extend p he g hg hd'
  refine ⟨e', he', ?_, hr'⟩
  change (e'.pull g).pull some = _
  rw [he'e, heq]
termination_by Fintype.card J - Fintype.card I
decreasing_by
  have := Fintype.card_le_of_injective _ hg
  rw [Fintype.card_option] at this ⊢
  omega
theorem MetricResults.assemblyStep : MetricResults where
  plane := by intro F _ _ _ _ hd hnt _ _ _ p; exact F.plane hd hnt p
  extend := by
    intro F A C I J _ _ _ _ d i h f hf p s hs hd
    simpa only [dist_smul₀, Real.norm_of_nonneg hs] using
      WireGeometry.extend C (fun j => s • p j) h f hf (fun a b => by
        simpa only [dist_smul₀, Real.norm_of_nonneg hs] using hd a b)
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Kalman.Game ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Matrix Arith Function Submodule
variable {ι : Type} [Fintype ι]
lemma card_by_torsion {m n : ℕ} [NeZero n] (hm : 0 < m) {X : Type} (f : X → ι → ZMod n)
    (hf : Injective f) (ht : ∀ x i, m • f x i = 0) :
    Nat.card X ≤ m ^ Fintype.card ι := by
  let g (x : X) (i : ι) : {a : ZMod n // m • a = 0} := ⟨f x i, ht x i⟩
  refine (Nat.card_le_card_of_injective g (fun x y h =>
    hf (funext fun i => congrArg Subtype.val (congrFun h i)))).trans ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Nat.pow_le_pow_left (IsAddCyclic.card_nsmul_eq_zero_le hm) _
lemma card_color {m n : ℕ} [NeZero n] (hm : 0 < m)
    (L : Submodule (ZMod n) (ι → ZMod n)) :
    ∃ f : L → Fin (m ^ Fintype.card ι), ∀ x y, f x = f y →
      ∃ z : L, m • z.val = x.val - y.val := by
  let a : L →+ L := nsmulAddMonoidHom m
  let Q := L ⧸ a.range
  have hc : Nat.card Q ≤ m ^ Fintype.card ι := by
    change a.range.index ≤ _
    rw [AddSubgroup.index_range]
    apply card_by_torsion hm (fun x => x.val.val)
    · intro x y h; exact Subtype.ext (Subtype.ext h)
    · intro x i
      exact congrFun (congrArg Subtype.val (show a x.val = 0 from x.prop)) i
  let f (q : Q) := Fin.castLE hc (Finite.equivFin Q q)
  have hf : Injective f := (Fin.castLE_injective hc).comp (Finite.equivFin Q).injective
  refine ⟨fun x => f ↑x, fun x y h => ?_⟩
  obtain ⟨z, hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp (hf h)
  exact ⟨z, congrArg Subtype.val hz⟩
variable {s : ℕ} {p : Nat.Primes} {K : IntermediateField ℚ ℂ}
public def proj (x : ι → ZMod (level s p)) : ι → ZMod (primary s p) :=
  fun i => project s p (x i)
lemma card_null :
    ({x : ι → ZMod (level s p) | proj x = 0} : Set _).ncard ≤ extra s ^ Fintype.card ι := by
  rw [← Nat.card_coe_set_eq]
  apply card_by_torsion (NeZero.pos _) _ Subtype.val_injective
  rintro ⟨x, hx⟩ i
  change extra s • x i = 0
  have h : (x i).cast = (0 : ZMod (primary s p)) := congrFun hx i
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val (x i), nsmul_eq_mul, mul_comm, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  exact mul_dvd_mul_right h _
open MeasureTheory in
open scoped Arith.Often in
lemma often_cover [NumberField K] {n : ℕ} (r : Fin n → GK K)
    {P : Set (GK K)} (hP : IsClopen P) (hc : ∀ g : GK K, ∃ i, r i * g ∈ P) :
    Often ((n * (Module.finrank ℚ K : ℝ))⁻¹) fun g =>
      ∃ hg : g ∈ GK K, (⟨g, hg⟩ : GK K) ∈ P := by
  let S := Subtype.val '' P
  have hS : IsClopen S :=
    ⟨(isClosed_GK K).isClosedEmbedding_subtypeVal.isClosedMap _ hP.1,
      (isOpen_GK K).isOpenEmbedding_subtypeVal.isOpenMap _ hP.2⟩
  have h : (GK K : Set GQ) ⊆ ⋃ i, ((r i : GQ) * ·) ⁻¹' S := by
    intro g hg
    obtain ⟨i, hi⟩ := hc ⟨g, hg⟩
    exact Set.mem_iUnion.mpr ⟨i, _, hi, rfl⟩
  have hmass := (measureReal_mono (μ := haarGQ) h).trans (measureReal_iUnion_fintype_le _)
  rw [Often.mass_subgroup _ (isOpen_GK K), index_GK] at hmass
  simp only [Measure.real_def, measure_preimage_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hmass
  have hn : (0 : ℝ) < n := by obtain ⟨i, -⟩ := hc 1; exact_mod_cast i.pos
  refine ⟨S, hS, ?_, ?_⟩
  · rwa [mul_inv, inv_mul_le_iff₀ hn]
  · rintro _ ⟨g, hg, rfl⟩; exact ⟨g.prop, hg⟩
public structure Plant (s : ℕ) (p : Nat.Primes) (K : IntermediateField ℚ ℂ)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  gal : GK K →* GL ι (ZMod (level s p))
  e : ι → ℤ
  continuous : Continuous gal
  mass : Real.exp (-((s:ℝ)^2)) ≤ ((↑(p.val ^ Fintype.card ι) : ℝ) * Module.finrank ℚ K)⁻¹
namespace Plant
variable [DecidableEq ι] (V : Plant s p K ι)
public def act (g : GK K) : (ι → (ZMod (primary s p))) →ₗ[(ZMod (primary s p))] (ι → (ZMod (primary s p))) :=
  ((V.gal g).val.map (project s p)).mulVecLin
public def impulse : ι → (ZMod (primary s p)) := fun i => (V.e i : (ZMod (primary s p)))
public def dir (j : ℕ) (g : GK K) : ι → (ZMod (primary s p)) :=
  ((p.val : (ZMod (primary s p)))^j) • V.act g V.impulse
public def layer (j : ℕ) : Submodule (ZMod (primary s p)) (ι → (ZMod (primary s p))) :=
  span _ (Set.range (V.dir j))
lemma layer_mem (j : ℕ) (g : GK K) : V.dir j g ∈ V.layer j :=
  subset_span (Set.mem_range_self _)
lemma layer_zero : V.layer 0 = reachable s p K V.gal V.e := by
  unfold layer dir
  simp only [pow_zero, one_smul]
  rfl
lemma layer_last : V.layer (digits s) = ⊥ := by
  have h : (p.val : (ZMod (primary s p))) ^ digits s = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  simp [layer, dir, h]
variable (j : ℕ)
lemma dir_next (g : GK K) : (p.val : (ZMod (primary s p))) • V.dir j g = V.dir (j+1) g := by
  rw [dir, dir, pow_succ', mul_smul]
lemma layer_next : V.layer (j+1) ≤ V.layer j := by
  apply span_le.mpr
  rintro _ ⟨g, rfl⟩
  rw [← dir_next]
  exact smul_mem _ _ (V.layer_mem j g)
lemma layer_times {x : ι → (ZMod (primary s p))} (hx : x ∈ V.layer j) :
    p.val • x ∈ V.layer (j+1) := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (primary s p))]
  have H : V.layer j ≤ (V.layer (j+1)).comap ((p.val : (ZMod (primary s p))) • LinearMap.id) := by
    apply span_le.mpr
    rintro _ ⟨g, rfl⟩
    change (p.val : (ZMod (primary s p))) • V.dir j g ∈ V.layer (j+1)
    rw [dir_next]
    exact V.layer_mem _ _
  exact H hx
lemma dir_one : V.dir j 1 ∈ (ZMod (primary s p)) ∙ V.impulse := by
  apply mem_span_singleton.mpr
  exact ⟨(p.val : (ZMod (primary s p)))^j, by simp [dir, act]⟩
lemma act_dir (g h : GK K) : V.act g (V.dir j h) = V.dir j (g*h) := by
  rw [dir, dir, map_smul]
  simp [act, Matrix.map_mul]
lemma act_layer (g : GK K) : V.layer j ≤ (V.layer j).comap (V.act g) := by
  apply span_le.mpr
  rintro _ ⟨h, rfl⟩
  change V.act g _ ∈ V.layer j
  rw [act_dir]
  exact V.layer_mem _ _
lemma representatives :
    ∃ r : Fin ((p.val ^ Fintype.card ι)) → GK K, ∀ g : GK K, ∃ i, V.dir j g - V.dir j (r i) ∈ V.layer (j+1) := by
  obtain ⟨f, hf⟩ := card_color p.2.pos (V.layer j)
  let x (g : GK K) : V.layer j := ⟨_, V.layer_mem j g⟩
  let c := f ∘ x
  refine ⟨invFun c, fun g => ⟨c g, ?_⟩⟩
  obtain ⟨z, hz⟩ := hf (x g) (x (invFun c (c g))) (invFun_eq (f := c) ⟨g, rfl⟩).symm
  exact hz ▸ V.layer_times j z.prop
lemma continuous_dir : Continuous (V.dir j) := by
  unfold dir act
  refine Continuous.comp (f := V.gal)
    (g := fun g => (p.val : (ZMod (primary s p)))^j • (((g.val.map (project s p)).mulVecLin) V.impulse))
    continuous_of_discreteTopology V.continuous
lemma swing [NumberField K] (w : GK K) :
    Often (Real.exp (-((s:ℝ)^2))) fun g => ∃ hg : g ∈ GK K,
      V.act ⟨g, hg⟩ (V.dir j w) - V.dir j 1 ∈ V.layer (j+1) := by
  simp only [act_dir]
  let P := (fun g : GK K => V.dir j (g*w) - V.dir j 1) ⁻¹' (V.layer (j+1) : Set _)
  have hP : IsClopen P :=
    (isClopen_discrete _).preimage
      (((V.continuous_dir j).comp (continuous_id.mul continuous_const)).sub continuous_const)
  obtain ⟨r, hr⟩ := V.representatives j
  refine (often_cover (fun i => (r i)⁻¹) hP ?_).mono V.mass (fun _ => id)
  intro g
  obtain ⟨i, hi⟩ := hr (g*w)
  have h := V.act_layer (j+1) (r i)⁻¹ hi
  rw [mem_comap, map_sub, act_dir, act_dir, inv_mul_cancel, ← mul_assoc] at h
  exact ⟨i, h⟩
public def Good (d : ℕ) (L : Submodule (ZMod (primary s p)) (ι → (ZMod (primary s p)))) : Prop :=
  Win s p K V.gal V.e d {x | proj x ∈ L}
lemma extend {d : ℕ} {L : Submodule (ZMod (primary s p)) (ι → (ZMod (primary s p)))}
    (h : Often (Real.exp (-((s:ℝ)^2))) fun g => ∃ hg : g ∈ GK K,
      ∃ L', V.Good d L' ∧ L ≤ (L' ⊔ (ZMod (primary s p)) ∙ V.impulse).comap (V.act ⟨g, hg⟩)) :
    V.Good (d+1) L := by
  rw [Good, Win]
  apply h.mono le_rfl
  rintro g ⟨hg, L', win, le⟩
  refine ⟨hg, _, win, ?_⟩
  let σ : GK K := ⟨g, hg⟩
  intro x hx
  obtain ⟨y, hy, z, hz, eq⟩ := mem_sup.mp (mem_comap.mp (le hx))
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
  let c := (-a).val
  have hc : (c : (ZMod (primary s p))) = -a := ZMod.natCast_zmod_val _
  have move :
      proj ((V.gal σ).val *ᵥ x + fun i => c * (V.e i : ZMod (level s p))) =
      V.act σ (proj x) + (-a) • V.impulse := by
    funext i
    rw [proj, Pi.add_apply, map_add, RingHom.map_mulVec, map_mul, map_natCast, map_intCast, hc]
    rfl
  rw [show σ = ⟨g, hg⟩ from rfl, ← eq, neg_smul, add_neg_cancel_right] at move
  subst y
  exact ⟨c, (ZMod.val_lt _).le, hy⟩
public def packet {k : ℕ} (w : Fin k → GK K) : Submodule (ZMod (primary s p)) (ι → (ZMod (primary s p))) :=
  V.layer (j+1) ⊔ span (ZMod (primary s p)) (Set.range (V.dir j ∘ w))
lemma base_packet {k : ℕ} (w : Fin k → GK K) : V.layer (j+1) ≤ V.packet j w :=
  le_sup_left
lemma mem_packet {k : ℕ} (w : Fin k → GK K) (i : Fin k) :
    V.dir j (w i) ∈ V.packet j w :=
  mem_sup_right (subset_span ⟨i, rfl⟩)
lemma full_packet : ∃ w : Fin ((p.val ^ Fintype.card ι)) → GK K, V.layer j = V.packet j w := by
  obtain ⟨w, hw⟩ := V.representatives j
  refine ⟨w, le_antisymm (span_le.mpr ?_) (sup_le (V.layer_next j) (span_le.mpr ?_))⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨i, hi⟩ := hw g
    exact (sub_mem_iff_left _ (V.mem_packet j w i)).mp (V.base_packet j w hi)
  · rintro _ ⟨i, rfl⟩
    exact V.layer_mem _ _
lemma from_next [NumberField K] {d : ℕ} (h : V.Good d (V.layer (j+1))) :
    V.Good (d + ((p.val ^ Fintype.card ι))) (V.layer j) := by
  suffices hpacket : ∀ k (w : Fin k → GK K), V.Good (d+k) (V.packet j w) by
    obtain ⟨w, hw⟩ := V.full_packet j
    rw [hw]
    exact hpacket ((p.val ^ Fintype.card ι)) w
  intro k
  induction k with
  | zero => simpa [packet]
  | succ k ih =>
    intro w
    apply V.extend
    apply (V.swing j (w 0)).mono le_rfl
    rintro g ⟨hg, hs⟩
    let σ : GK K := ⟨g, hg⟩
    let w' (i : Fin k) := σ * w i.succ
    refine ⟨hg, _, ih w', sup_le ?_ (span_le.mpr ?_)⟩
    · exact (V.act_layer _ σ).trans (comap_mono ((V.base_packet j w').trans le_sup_left))
    rintro _ ⟨i, rfl⟩
    change V.act σ (V.dir j (w i)) ∈ V.packet j w' ⊔ (ZMod (primary s p)) ∙ V.impulse
    cases i using Fin.cases with
    | zero =>
      exact mem_sup.mpr ⟨_, V.base_packet j w' hs, _, V.dir_one j, sub_add_cancel ..⟩
    | succ i =>
      rw [act_dir]
      exact mem_sup_left (V.mem_packet j w' i)
lemma finish [NumberField K] (h : extra s ^ Fintype.card ι ≤ lastWidth s) :
    V.Good (digits s * ((p.val ^ Fintype.card ι))) (reachable s p K V.gal V.e) := by
  suffices haux : ∀ j ≤ digits s, V.Good ((digits s - j) * ((p.val ^ Fintype.card ι))) (V.layer j) by
    simpa [layer_zero] using haux 0 (Nat.zero_le _)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [layer_last, Nat.sub_self, zero_mul, Good, Win]
    simp only [mem_bot]
    exact card_null.trans h
  | of_succ j hj ih =>
    rw [show digits s - j = digits s - (j+1) + 1 by omega, add_one_mul]
    exact V.from_next _ ih
end Plant
lemma extra_bound {b : ℕ} (hs : 2 ≤ s) (hb : b ≤ s) : extra s ^ b ≤ lastWidth s := by
  rw [extra_def, lastWidth_def]
  have h : 5000 + 1 + 1 ≤ (6000 : ℕ) := by decide
  generalize 5000 = n at h ⊢
  generalize 6000 = m at h ⊢
  have h₂ : 2 ^ (s ^ n) + 1 ≤ 2 ^ (s ^ (n+1)) :=
    Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right hs (Nat.lt_succ_self n))
  calc
    _ ≤ (2 ^ (s ^ (n+1))) ^ s :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) hb).trans (Nat.pow_le_pow_left h₂ _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) h)
lemma depth_bound {b k : ℕ} {x : ℝ} (hp : p.val ≤ s) (hk : b + k ≤ s)
    (hx : x ≤ Real.exp s ^ k) :
    (↑(p.val ^ b) : ℝ) * x ≤ Real.exp ((s:ℝ)^2) := by
  have hp' : (p.val : ℝ) ≤ Real.exp s :=
    (Nat.cast_le.mpr hp).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [Nat.cast_pow]
  calc
    _ ≤ Real.exp s ^ b * Real.exp s ^ k :=
      mul_le_mul_of_nonneg (pow_le_pow_left₀ (by positivity) hp' _) hx (by positivity)
        (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← Real.exp_nat_mul, sq]
      gcongr
theorem ReachLaw.assemblyStep : ReachLaw := by
  filter_upwards [Filter.eventually_ge_atTop 40000] with s hs
  intro p hp K hK hdeg ι _ _ hb gal hg e
  have hb' : Fintype.card ι + 20000 ≤ s := by nlinarith only [hb, hs, sq_nonneg ((Fintype.card ι : ℤ)-1)]
  have mass : Real.exp (-((s:ℝ)^2)) ≤
      ((↑(p.val ^ Fintype.card ι) : ℝ) * Module.finrank ℚ K)⁻¹ := by
    have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
    have := p.2.pos
    rw [Real.exp_neg]
    apply inv_anti₀ (by positivity)
    refine depth_bound (k := 1) hp (by omega) ((Nat.cast_le.mpr hdeg).trans ?_)
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_one]
    conv_rhs => rw [← mul_one (s:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
  let V : Plant s p K ι := ⟨gal, e, hg, mass⟩
  refine ⟨_, ?_, V.finish (extra_bound (by omega) (by omega))⟩
  rw [Nat.cast_mul, mul_comm]
  apply depth_bound hp hb'
  rw [digits_def, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Defs ===
section
noncomputable section
open Path.Homotopic.Quotient
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
variable {A : Finset ℂ}
public structure Geometry (A : Finset ℂ) (R : ℝ) : Prop where
  large : 100 ≤ R
  card_le : (A.card : ℝ) ≤ R
  norm_le {a : ℂ} : a ∈ A → ‖a‖ ≤ R / 4
  sep {a b : ℂ} : a ∈ A → b ∈ A → a ≠ b → 4 / R ≤ dist a b
public structure InCore (R : ℝ) (x : U A) : Prop where
  norm_le : ‖(x : ℂ)‖ ≤ R
  le_dist {a : ℂ} : a ∈ A → 1 / R ≤ dist (x : ℂ) a
public def core (A : Finset ℂ) (R : ℝ) : Set (U A) := {x | InCore R x}
public structure Edge (R : ℝ) (x y : U A) : Prop where
  source : InCore R x
  target : InCore R y
  left {a : ℂ} : a ∈ A → dist x y ≤ dist (x : ℂ) a / 2
  right {a : ℂ} : a ∈ A → dist x y ≤ dist (y : ℂ) a / 2
public inductive Short (R : ℝ) {x : U A} : ℕ → {y : U A} → πpath x y → Prop where
| refl (hx : InCore R x) : Short R 0 (.refl x)
| step {n : ℕ} {y z : U A} {p : πpath x y} (hp : Short R n p) (h : Edge R y z) :
    Short R (n + 1) (p.trans (direct y z))
public def overhead (R : ℝ) : ℝ := R ^ 200
public def testRadius (R X : ℝ) : ℝ := Real.exp (overhead R * X)
section
variable {M : Type*}
public def Poly [AddCommMonoid M] [Module ℂ M] (n : ℕ) (P : ℂ → M) : Prop :=
  ∃ f : ℕ → M, ∀ z, P z = ∑ i ∈ Finset.range (n + 1), z ^ i • f i
public structure Extends [AddCommGroup M] [Module ℂ M] (K : Set (U A))
    (N : U A → Seminorm ℂ M) (n : ℕ) (B : ℝ) : Prop where
  sep {y} : y ∈ K → ∀ m : M, N y m = 0 → m = 0
  poly {y} : y ∈ K → ∀ m : M, ∃ P : ℂ → M,
    Poly n P ∧ P y = m ∧ ∀ z ∈ K, N z (P z) ≤ B * N y m
variable [NormedAddCommGroup M] [NormedSpace ℂ M] {x : U A}
public structure Test (R X : ℝ) (h : ℕ) (N : U A → Seminorm ℂ M)
    (q : ∀ y, πpath x y → M) : Prop where
  extn : Extends (core A (testRadius R X)) N h (Real.exp (X * h))
  analytic {y} (p : πpath x y) :
    AnalyticAt ℂ (fun z => q _ (p.trans (direct y (toU A z)))) (y : ℂ)
  growth {n : ℕ} {y} {p : πpath x y} : Short (testRadius R X) n p →
    N y (q y p) ≤ Real.exp (X * h + (n : ℝ) * h / (overhead R * X))
end
public structure Packet (A : Finset ℂ) (R X : ℝ) (h : ℕ) where
  w : ∀ x y : U A, πpath x y →₀ ℂ
  short {x y p} : p ∈ (w x y).support → Short R ⌈overhead R * X ^ 2⌉₊ p
  diag {x : U A} : InCore R x → w x x = Finsupp.single (.refl x) 1
  mass (x y : U A) : ∑ p ∈ (w x y).support, ‖w x y p‖ ≤ Real.exp (overhead R * h)
  direct_lower {x y : U A} : InCore R x → InCore R y → dist x y ≤ 1 / overhead R →
    Real.exp (-overhead R * h) ≤ ‖w x y (direct x y)‖
  off_direct {x y : U A} : InCore R x → InCore R y → dist x y ≤ 1 / overhead R →
    ∀ s : Finset (πpath x y), direct x y ∉ s →
    ∑ p ∈ s, ‖w x y p‖ ≤ Real.exp (-(h : ℝ)) * ‖w x y (direct x y)‖
  localize {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {x : U A} {N : U A → Seminorm ℂ M} {q : ∀ y, πpath x y → M} :
    InCore R x → Test R X h N q → ∃ P : ℂ → M, Poly ⌈overhead R * h⌉₊ P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y →
        N y (P y - ∑ p ∈ (w x y).support, w x y p • q y p) ≤ Real.exp (-X * h)
public class KernelClaim : Prop where
  packet {A : Finset ℂ} {R X : ℝ} {h : ℕ} :
    Geometry A R → 1 ≤ X → 4 ≤ h → Nonempty (Packet A R X h)
public def SeparatorClaim.{u} : Prop :=
  ∀ {A : Finset ℂ} {S : U A → Type u}
    (T : ∀ {x y}, πpath x y → S x ≃ S y),
    (∀ x, T (.refl x) = .refl _) →
    (∀ {x y z} (p : πpath x y) (q : πpath y z), T (p.trans q) = (T p).trans (T q)) →
    ∀ (x : U A) (s : S x), ∃ F : ∀ y, S y → ℂ,
      F x s = 1 ∧ (∀ i, i ≠ s → F x i = 0) ∧
      (∀ y i, AnalyticAt ℂ (fun z => F _ (T (direct y (toU A z)) i)) (y : ℂ)) ∧
      ∃ (d : ℕ) (B : ℝ), 0 < B ∧ ∀ y i, ‖F y i‖ ≤ B * (1 + ‖(y : ℂ)‖) ^ d
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.JetMat ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open scoped Kronecker
variable {α β γ R S : Type*}
section jetMat
open PowerSeries
variable [Semiring R]
public def jetMat (n : ℕ) (f : Matrix α β R⟦X⟧) : Matrix (α × Fin n) (β × Fin n) R :=
  Matrix.of (fun i j => coeff i.2 (f i.1 j.1 * X ^ (j.2 : ℕ)))
variable (n : ℕ) (f : Matrix α β R⟦X⟧)
theorem jetMat_apply (i j) : jetMat n f i j =
    if (j.2 : ℕ) ≤ i.2 then coeff ((i.2 : ℕ) - j.2) (f i.1 j.1) else 0 :=
  coeff_mul_X_pow' ..
theorem jetMat_apply' (i j) :
    jetMat n f i j = coeff i.2 (f i.1 j.1 * X ^ (j.2 : ℕ)) := rfl
@[simp] theorem jetMat_zero : jetMat n (0 : Matrix α β R⟦X⟧) = 0 := by
  ext
  simp [jetMat]
theorem jetMat_add (g) : jetMat n (f + g) = jetMat n f + jetMat n g := by
  ext
  simp [jetMat, add_mul]
theorem jetMat_map [Semiring S] (φ : R →+* S) :
    jetMat n (f.map (PowerSeries.map φ)) = (jetMat n f).map φ := by
  ext
  simp [jetMat_apply, apply_ite φ]
theorem jetMat_C (g : Matrix α β R) :
    jetMat n (g.map PowerSeries.C) = g ⊗ₖ 1 := by
  ext
  simp [jetMat, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Matrix.one_apply,
    Fin.ext_iff]
@[simp] theorem jetMat_one [DecidableEq α] :
    jetMat n (1 : Matrix α α R⟦X⟧) = 1 := by
  simpa [Matrix.one_kronecker_one] using jetMat_C n (1 : Matrix α α R)
theorem coeff_mul_jet (i : Fin n) (p q : R⟦X⟧) :
    coeff i (p * q) =
      ∑ j : Fin n, coeff i (p * X ^ (j : ℕ)) * coeff j q := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun j => coeff i (p * X ^ j) * coeff j q)]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono i.isLt) ?_ ?_
  · intro j hj
    have hij : ¬ j ≤ i.val := by simpa using (Finset.mem_sdiff.mp hj).2
    rw [coeff_mul_X_pow', if_neg hij, zero_mul]
  · intro j hj
    rw [coeff_mul_X_pow', if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rfl
theorem jetMat_mul [Fintype β] (g : Matrix β γ R⟦X⟧) :
    jetMat n (f * g) = jetMat n f * jetMat n g := by
  ext
  simp only [jetMat_apply', Matrix.mul_apply, Finset.sum_mul, map_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coeff_mul_jet n]
public def jetCols (n : ℕ) (f : Matrix α β R⟦X⟧) : Matrix (α × Fin n) β R :=
  Matrix.of (fun i j => coeff i.2 (f i.1 j))
@[simp] theorem jetCols_apply (i j) :
    jetCols n f i j = coeff i.2 (f i.1 j) := rfl
theorem jetCols_mul [Fintype β] (g : Matrix β γ R⟦X⟧) :
    jetCols n (f * g) = jetMat n f * jetCols n g := by
  ext
  simp only [jetCols_apply, jetMat_apply', Matrix.mul_apply, map_sum,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => coeff_mul_jet ..
theorem jetMat_submatrix {ι κ : Type*} (a : ι → α) (b : κ → β) :
    jetMat n (f.submatrix a b) =
      (jetMat n f).submatrix (Prod.map a id) (Prod.map b id) := rfl
theorem jetMat_eq_of_coeff_eq (g)
    (h : ∀ i j, ∀ k < n, coeff k (f i j) = coeff k (g i j)) :
    jetMat n f = jetMat n g := by
  ext i j
  rw [jetMat_apply, jetMat_apply, h _ _ _ (lt_of_le_of_lt (Nat.sub_le ..) i.2.isLt)]
theorem jetMat_submatrix_of_le {m : ℕ} (h : n ≤ m) :
    (jetMat m f).submatrix (Prod.map id (Fin.castLE h)) (Prod.map id (Fin.castLE h)) =
      jetMat n f := rfl
end jetMat
section translateMat
variable [CommSemiring R]
open Polynomial
public def translateMat (m n : ℕ) (a : R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of (fun i j => (taylor a (X ^ (j : ℕ))).coeff i)
variable (m n : ℕ) (a : R)
theorem translateMat_apply (i j) :
    translateMat m n a i j = j.val.choose i.val * a ^ (j.val - i.val) := by
  rw [translateMat, Matrix.of_apply, taylor_coeff, ← monomial_one_right_eq_X_pow,
    hasseDeriv_monomial, eval_monomial, mul_one]
theorem translateMat_zero_apply (i j) :
    translateMat m n (0 : R) i j = if i.val = j.val then 1 else 0 := by
  simp [translateMat, coeff_X_pow]
@[simp] theorem translateMat_zero : translateMat m m (0 : R) = 1 := by
  ext
  simp [translateMat_zero_apply, Matrix.one_apply, Fin.ext_iff]
theorem translateMat_map [CommSemiring S] (φ : R →+* S) :
    translateMat m n (φ a) = (translateMat m n a).map φ := by
  ext
  simp [translateMat_apply]
theorem coeff_taylor_eq_sum_translateMat (p : R[X]) (hp : p.natDegree < n) (i : Fin m) :
    (taylor a p).coeff i = ∑ j, translateMat m n a i j * p.coeff j.val := by
  have H := p.as_sum_range_C_mul_X_pow' hp
  rw [← Fin.sum_univ_eq_sum_range] at H
  conv_lhs => rw [H, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_mul, taylor_C, coeff_C_mul, mul_comm]
  rfl
theorem translateMat_mul {ℓ m n : ℕ} (h : n ≤ m) (a b : R) :
    translateMat ℓ m a * translateMat m n b = translateMat ℓ n (a + b) := by
  ext i j
  symm
  rw [Matrix.mul_apply]
  rw [translateMat, Matrix.of_apply, ← taylor_taylor]
  rw [coeff_taylor_eq_sum_translateMat ℓ m]
  · rfl
  · rw [natDegree_taylor]
    exact (natDegree_X_pow_le j.val).trans_lt (j.isLt.trans_le h)
theorem translateMat_zero_mul {ℓ m n : ℕ} (h : ℓ ≤ m) (a : R) :
    translateMat ℓ m (0 : R) * translateMat m n a = translateMat ℓ n a := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h i)]
  · rw [translateMat_zero_apply, if_pos (by rfl), one_mul]
    rfl
  · intro k _ hk
    rw [translateMat_zero_apply, if_neg (fun h => hk (Fin.ext h.symm)), zero_mul]
  · simp
end translateMat
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.TaylorSeries ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Filter PowerSeries Metric
open scoped Topology
public def taylorSeries (x : ℂ) (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial
variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}
lemma coeff_taylorSeries (x f) (n : ℕ) :
    coeff n (taylorSeries x f) = iteratedDeriv n f x / n.factorial :=
  coeff_mk ..
@[simp] lemma constantCoeff_taylorSeries (x f) :
    constantCoeff (taylorSeries x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries]
  simp
@[simp] lemma coeff_one_taylorSeries (x f) :
    coeff 1 (taylorSeries x f) = deriv f x := by
  simp [coeff_taylorSeries]
lemma iteratedDeriv_eq_factorial_mul_coeff_taylorSeries (n : ℕ) (f) (x) :
    iteratedDeriv n f x = n.factorial * coeff n (taylorSeries x f) := by
  rw [coeff_taylorSeries]
  field_simp [Nat.factorial_ne_zero]
lemma taylorSeries_congr (h : f =ᶠ[𝓝 x] g) : taylorSeries x f = taylorSeries x g := by
  ext
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq]
@[simp] lemma taylorSeries_const (x c) :
    taylorSeries x (fun _ => c) = C c := by
  ext n
  cases n <;> simp [coeff_taylorSeries, coeff_C, iteratedDeriv_const]
@[simp] lemma taylorSeries_zero (x) : taylorSeries x 0 = 0 :=
  (taylorSeries_const x 0).trans (map_zero _)
@[simp] lemma taylorSeries_one (x) : taylorSeries x 1 = 1 :=
  (taylorSeries_const x 1).trans (map_one _)
@[simp] lemma taylorSeries_id (x) :
    taylorSeries x id = X + C x := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_id, map_add, coeff_X, coeff_C]
  match n with
  | 0 | 1 | _ + 2 => simp
@[simp] lemma taylorSeries_fun_id (x) :
    taylorSeries x (fun z => z) = X + C x := taylorSeries_id x
lemma taylorSeries_smul (x) (c : ℂ) (f) :
    taylorSeries x (c • f) = c • taylorSeries x f := by
  ext
  simp [coeff_taylorSeries, iteratedDeriv_const_smul_field, mul_div_assoc]
lemma taylorSeries_const_mul (x c f) :
    taylorSeries x (fun z => c * f z) = C c * taylorSeries x f := by
  rw [← smul_eq_C_mul]
  exact taylorSeries_smul ..
@[simp] lemma taylorSeries_neg (x f) :
    taylorSeries x (-f) = -taylorSeries x f := by simpa using taylorSeries_smul x (-1) f
lemma taylorSeries_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f + g) = taylorSeries x f + taylorSeries x g := by
  ext
  simp only [coeff_taylorSeries, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, map_add, add_div]
lemma taylorSeries_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f - g) = taylorSeries x f - taylorSeries x g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, taylorSeries_add hf hg.neg, taylorSeries_neg]
@[simp] lemma taylorSeries_fun_sub_center (x) :
    taylorSeries x (fun z => z - x) = X := by
  change taylorSeries x (id - fun _ => x) = X
  rw [taylorSeries_sub analyticAt_id analyticAt_const, taylorSeries_id,
    taylorSeries_const, add_sub_cancel_right]
lemma taylorSeries_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f * g) = taylorSeries x f * taylorSeries x g := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]
lemma taylorSeries_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (f ^ n) = taylorSeries x f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, taylorSeries_mul (hf.pow n) hf, ih, pow_succ]
lemma taylorSeries_deriv (x f) :
    taylorSeries x (deriv f) = PowerSeries.derivative ℂ (taylorSeries x f) := by
  ext n
  rw [coeff_taylorSeries, coeff_derivative, coeff_taylorSeries, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_succ]
  field_simp
lemma taylorSeries_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x f⁻¹ = (taylorSeries x f)⁻¹ := by
  apply left_inv_eq_right_inv _ (PowerSeries.mul_inv_cancel _ (by simpa))
  rw [← taylorSeries_mul (hf.inv hn) hf, ← taylorSeries_one x]
  refine taylorSeries_congr ?_
  filter_upwards [hf.continuousAt.eventually_ne hn] with _ h using inv_mul_cancel₀ h
lemma taylorSeries_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (f / g) = taylorSeries x f * (taylorSeries x g)⁻¹ := by
  rw [div_eq_mul_inv, taylorSeries_mul hf (hg.inv hn), taylorSeries_inv hg hn]
lemma taylorSeries_prod {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∏ i ∈ s, f i) = ∏ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      taylorSeries_mul h.1 (s.analyticAt_prod h.2), ih h.2]
lemma taylorSeries_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∑ i ∈ s, f i) = ∑ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylorSeries_add h.1 (s.analyticAt_sum h.2), ih h.2]
@[simp] lemma taylorSeries_fun_neg (x f) :
    taylorSeries x (fun z => -f z) = -taylorSeries x f := taylorSeries_neg x f
lemma taylorSeries_fun_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z + g z) = taylorSeries x f + taylorSeries x g := taylorSeries_add hf hg
lemma taylorSeries_fun_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z - g z) = taylorSeries x f - taylorSeries x g := taylorSeries_sub hf hg
lemma taylorSeries_fun_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z * g z) = taylorSeries x f * taylorSeries x g := taylorSeries_mul hf hg
lemma taylorSeries_fun_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (fun z => f z ^ n) = taylorSeries x f ^ n := taylorSeries_pow hf n
lemma taylorSeries_fun_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x (fun z => (f z)⁻¹) = (taylorSeries x f)⁻¹ := taylorSeries_inv hf hn
lemma taylorSeries_fun_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (fun z => f z / g z) = taylorSeries x f * (taylorSeries x g)⁻¹ := taylorSeries_div hf hg hn
lemma taylorSeries_fun_prod {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, taylorSeries x (f i) := by
  have heq : (fun z => ∏ i ∈ s, f i z) = (∏ i ∈ s, f i) := funext fun z => (Finset.prod_apply z s f).symm
  rw [heq]; exact taylorSeries_prod h
lemma taylorSeries_fun_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeries x (f i) := by
  have heq : (fun z => ∑ i ∈ s, f i z) = (∑ i ∈ s, f i) := funext fun z => (Finset.sum_apply z s f).symm
  rw [heq]; exact taylorSeries_sum h
public def analyticAtSubalgebra (x : ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  algebraMap_mem' _ := analyticAt_const
@[simp] lemma mem_analyticAtSubalgebra : f ∈ analyticAtSubalgebra x ↔ AnalyticAt ℂ f x := .rfl
public def taylorSeriesHom (x : ℂ) : analyticAtSubalgebra x →ₐ[ℂ] PowerSeries ℂ where
  toFun f := taylorSeries x f
  map_one' := taylorSeries_one x
  map_zero' := taylorSeries_zero x
  map_mul' f g := taylorSeries_mul f.2 g.2
  map_add' f g := taylorSeries_add f.2 g.2
  commutes' r := taylorSeries_const x r
lemma taylorSeriesHom_apply (x f) : taylorSeriesHom x f = taylorSeries x f := rfl
lemma natCast_le_analyticOrderAt_iff_coeff_taylorSeries (hf : AnalyticAt ℂ f x) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f x ↔ ∀ i < n, coeff i (taylorSeries x f) = 0 := by
  simp [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf, coeff_taylorSeries,
    div_eq_zero_iff, Nat.factorial_ne_zero]
lemma order_taylorSeries (hf : AnalyticAt ℂ f x) :
    (taylorSeries x f).order = analyticOrderAt f x := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries hf]
  exact ⟨fun h i hi => coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h), nat_le_order _ _⟩
lemma taylorSeries_eq_zero_iff (hf : AnalyticAt ℂ f x) :
    taylorSeries x f = 0 ↔ f =ᶠ[𝓝 x] 0 := by
  rw [← order_eq_top, order_taylorSeries hf, analyticOrderAt_eq_top]
  rfl
lemma taylorSeries_eq_iff (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x f = taylorSeries x g ↔ f =ᶠ[𝓝 x] g := by
  rw [← sub_eq_zero, ← taylorSeries_sub hf hg, taylorSeries_eq_zero_iff (hf.sub hg)]
  simp [EventuallyEq, sub_eq_zero]
variable {r C₀ : ℝ}
lemma norm_coeff_taylorSeries_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    (hC : ∀ z ∈ sphere x r, ‖f z‖ ≤ C₀) (n : ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n := by
  rw [coeff_taylorSeries, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC
lemma hasSum_taylorSeries (hf : DifferentiableOn ℂ f (ball x r)) {z : ℂ} (hz : z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  simpa [coeff_taylorSeries, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz
open scoped NNReal ENNReal
variable {a : ℕ → ℂ}
lemma hasFPowerSeriesOnBall_of_hasSum {r : ℝ≥0} (hr : 0 < r)
    (h : ∀ z ∈ ball x (r : ℝ), HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) x r := by
  constructor
  · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    apply FormalMultilinearSeries.le_radius_of_summable
    have hs' : x + s ∈ ball x (r : ℝ) := by simpa [mem_ball, dist_eq_norm] using hs
    simpa [FormalMultilinearSeries.ofScalars_norm] using (h _ hs').summable.norm
  · positivity
  · intro y hy
    have hy' : x + y ∈ ball x (r : ℝ) := by
      simpa [eball_coe, mem_ball, dist_eq_norm] using hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_sub_cancel_left]
      using h _ hy'
lemma analyticOnNhd_ball_of_hasSum
    (h : ∀ z ∈ ball x r, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticOnNhd ℂ f (ball x r) := by
  intro z hz
  have hr := pos_of_mem_ball hz
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr h).analyticOnNhd z (by rwa [eball_coe])
lemma eventually_hasSum_taylorSeries (hf : AnalyticAt ℂ f x) :
    ∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  obtain ⟨r, hr, ha⟩ := nhds_basis_ball.eventually_iff.mp hf.eventually_analyticAt
  exact mem_of_superset (ball_mem_nhds _ hr) fun z hz =>
    hasSum_taylorSeries (AnalyticOnNhd.differentiableOn ha) hz
lemma hasFPowerSeriesAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) x := by
  obtain ⟨r, hr, h⟩ := nhds_basis_ball.eventually_iff.mp h
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr (fun _ hz => h hz)).hasFPowerSeriesAt
lemma hasFPowerSeriesAt_taylorSeries (hf : AnalyticAt ℂ f x) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      (fun n => coeff n (taylorSeries x f))) x :=
  hasFPowerSeriesAt_of_eventually_hasSum (eventually_hasSum_taylorSeries hf)
lemma coeff_taylorSeries_of_hasFPowerSeriesAt {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p x) (n : ℕ) :
    coeff n (taylorSeries x f) = p.coeff n := by
  rw [h.eq_formalMultilinearSeries (hasFPowerSeriesAt_taylorSeries h.analyticAt),
    FormalMultilinearSeries.coeff_ofScalars]
lemma analyticAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticAt ℂ f x := (hasFPowerSeriesAt_of_eventually_hasSum h).analyticAt
lemma coeff_taylorSeries_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) (n : ℕ) :
    coeff n (taylorSeries x f) = a n := by
  rw [coeff_taylorSeries_of_hasFPowerSeriesAt (hasFPowerSeriesAt_of_eventually_hasSum h),
    FormalMultilinearSeries.coeff_ofScalars]
lemma eventually_hasSum_iff {p : PowerSeries ℂ} :
    (∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n p * (z - x) ^ n) (f z)) ↔
      AnalyticAt ℂ f x ∧ taylorSeries x f = p := by
  constructor
  · exact fun h => ⟨analyticAt_of_eventually_hasSum h,
      PowerSeries.ext (coeff_taylorSeries_of_eventually_hasSum h)⟩
  · rintro ⟨hf, rfl⟩
    exact eventually_hasSum_taylorSeries hf
lemma taylorSeries_comp_const_add (x c f) :
    taylorSeries x (fun z => f (c + z)) = taylorSeries (c + x) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_const_add]
lemma taylorSeries_comp_add_const (x c f) :
    taylorSeries x (fun z => f (z + c)) = taylorSeries (x + c) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_add_const]
lemma taylorSeries_zero_polynomial (p : Polynomial ℂ) :
    taylorSeries 0 (fun z => p.eval z) = p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    rw [taylorSeries_fun_add (AnalyticOnNhd.eval_polynomial p 0 trivial)
      (AnalyticOnNhd.eval_polynomial q 0 trivial), ip, iq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow (f := fun z => z) analyticAt_id]
    simp
lemma taylorSeries_polynomial (x) (p : Polynomial ℂ) :
    taylorSeries x (fun z => p.eval z) = Polynomial.taylor x p := by
  rw [← taylorSeries_zero_polynomial]
  simp_rw [Polynomial.taylor_eval]
  simpa using (taylorSeries_comp_add_const 0 x (fun z => p.eval z)).symm
private lemma split_center (hf : AnalyticAt ℂ f x) :
    ∃ h, AnalyticAt ℂ h x ∧ f =ᶠ[𝓝 x] (fun z => f x + (z - x) * h z) := by
  have ha : AnalyticAt ℂ (fun z => f z - f x) x := hf.sub analyticAt_const
  have ho : (1 : ℕ) ≤ analyticOrderAt (fun z => f z - f x) x := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    simp
  obtain ⟨h, hh, eq⟩ := (natCast_le_analyticOrderAt ha).mp ho
  refine ⟨h, hh, ?_⟩
  simpa [EventuallyEq, sub_eq_iff_eq_add'] using eq
lemma taylorSeries_comp (hf : AnalyticAt ℂ f (g x)) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f ∘ g) =
      (taylorSeries (g x) f).subst (taylorSeries x g - C (g x)) := by
  let b := taylorSeries x g - C (g x)
  have b0 : constantCoeff b = 0 := by simp [b]
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero b0
  change taylorSeries x (f ∘ g) = (taylorSeries (g x) f).subst b
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨h, hh, he⟩ := split_center hf
    have e1 : taylorSeries (g x) f =
        C (f (g x)) + X * taylorSeries (g x) h := by
      have ha : AnalyticAt ℂ (fun z => z - g x) (g x) := analyticAt_id.sub analyticAt_const
      rw [taylorSeries_congr he, taylorSeries_fun_add analyticAt_const (ha.fun_mul hh),
        taylorSeries_const, taylorSeries_fun_mul ha hh, taylorSeries_fun_sub_center]
    have e2 : taylorSeries x (f ∘ g) =
        C (f (g x)) + b * taylorSeries x (h ∘ g) := by
      have ha : AnalyticAt ℂ (fun z => g z - g x) x := hg.sub analyticAt_const
      rw [taylorSeries_congr (he.comp_tendsto hg.continuousAt)]
      change taylorSeries x (fun z => _ + _ * (h ∘ g) z) = _
      rw [taylorSeries_fun_add analyticAt_const (ha.fun_mul (hh.comp hg)),
        taylorSeries_const, taylorSeries_fun_mul ha (hh.comp hg),
        taylorSeries_fun_sub hg analyticAt_const, taylorSeries_const]
    have e3 : ((taylorSeries (g x) f).subst b : PowerSeries ℂ) =
        C (f (g x)) + b * ((taylorSeries (g x) h).subst b : PowerSeries ℂ) := by
      rw [e1, subst_add hb, subst_mul hb, subst_C, subst_X hb]
      rfl
    rw [e2, e3, map_add, map_add, coeff_mul, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hij
    have : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : i = 0
    · simp [hi, b0]
    · rw [ih j (by omega) hh]
lemma taylorSeries_comp_zero (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g x)
    (h : g x = 0) :
    taylorSeries x (f ∘ g) = (taylorSeries 0 f).subst (taylorSeries x g) := by
  rw [taylorSeries_comp (h.symm ▸ hf) hg, h, map_zero, sub_zero]
variable {R : Type*} [CommSemiring R] [Algebra R ℂ]
lemma taylorSeries_aeval_polynomial (hf : AnalyticAt ℂ f x) (p : Polynomial R) :
    taylorSeries x (fun z => Polynomial.aeval (f z) p) =
      Polynomial.aeval (taylorSeries x f) p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (hf.aeval_polynomial p) (hf.aeval_polynomial q), ip, iq]
  | monomial n c =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow hf, PowerSeries.algebraMap_apply]
lemma taylorSeries_aeval_mvPolynomial {f : ℂ → ι → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) x) (p : MvPolynomial ι R) :
    taylorSeries x (fun z => MvPolynomial.aeval (f z) p) =
      MvPolynomial.aeval (fun i => taylorSeries x (fun z => f z i)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [PowerSeries.algebraMap_apply]
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (.aeval_mvPolynomial hf p) (.aeval_mvPolynomial hf q), ip, iq]
  | mul_X p i ih =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    rw [taylorSeries_fun_mul (.aeval_mvPolynomial hf p) (hf i), ih]
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Spec ===
section
noncomputable section
open Filter
open scoped Kronecker
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel MatrixApprox
public structure System (A : Finset ℂ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  T : ∀ {x y : U A}, πpath x y → Matrix ι ι ℂ
  refl (x) : T (.refl x) = 1
  trans {x y z} (p : πpath x y) (q : πpath y z) : T (p.trans q) = T q * T p
  analytic (x : U A) (i j : ι) :
    AnalyticAt ℂ (fun z => T (direct x (toU A z)) i j) (x : ℂ)
  analytic_rev (x : U A) (i j : ι) :
    AnalyticAt ℂ (fun z => T (direct (toU A z) x) i j) (x : ℂ)
variable {A : Finset ℂ} {ι ι' ι'' : Type*} [Fintype ι] [DecidableEq ι]
public def System.H (s : System A ι) (x : U A) : Matrix ι ι (PowerSeries ℂ) :=
  Matrix.of fun i j => taylorSeries x (fun z => s.T (direct x (toU A z)) i j)
public def System.I (s : System A ι) (x : U A) : Matrix ι ι (PowerSeries ℂ) :=
  Matrix.of fun i j => taylorSeries x (fun z => s.T (direct (toU A z) x) i j)
public structure Chain (R δ : ℝ) (t : ℕ) (z : ℕ → U A) : Prop where
  inCore {i : ℕ} (hi : i ≤ t) : InCore R (z i)
  dist_le {i : ℕ} (hi : i < t) : dist (z i) (z (i+1)) ≤ δ
public def path : (t : ℕ) → (z : ℕ → U A) → πpath (z 0) (z t)
  | 0, z => .refl (z 0)
  | t+1, z => (direct (z 0) (z 1)).trans (path t (fun i => z (i+1)))
public def len (m : ℕ) : ℕ → ℕ
  | 0 => m
  | t+1 => 2 * len m t
lemma len_eq (m t : ℕ) : len m t = 2^t * m := by
  induction t with
  | zero => simp [len]
  | succ t ih => rw [len, ih, pow_succ', mul_assoc]
public def tau {K : Type*} [CommRing K] (m : ℕ) :
    (t : ℕ) → (ℕ → K) → Matrix (Fin m) (Fin (len m t)) K
  | 0, _ => (1 : Matrix (Fin m) (Fin m) K)
  | t+1, z =>
    tau m t (fun i => z (i+1)) * translateMat (len m t) (len m (t+1)) (z 1 - z 0)
public def System.full (s : System A ι) (m t : ℕ) (z : ℕ → U A) :
    Matrix (ι × Fin m) (ι × Fin (len m t)) ℂ :=
  jetMat m (s.I (z t)) *
    ((1 : Matrix ι ι ℂ) ⊗ₖ tau m t (fun i => (z i : ℂ))) *
    jetMat (len m t) (s.H (z 0))
public def System.fullG (s : System A ι) (m t : ℕ) (z : ℕ → U A)
    (a : Matrix ι ι' ℂ) (b : Matrix ι'' ι ℂ) :
    Matrix (ι'' × Fin m) (ι' × Fin (len m t)) ℂ :=
  (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * s.full m t z *
    (a ⊗ₖ (1 : Matrix (Fin (len m t)) (Fin (len m t)) ℂ))
variable {m n : ℕ} [Fintype ι'] [DecidableEq ι']
public def allowed (m n : ℕ) (S : Set (Matrix ι'' ι' ℂ)) :
    Submodule ℂ (Matrix (ι'' × Fin m) (ι' × Fin n) ℂ) :=
  Submodule.span ℂ {M | ∃ a ∈ S, ∃ b : Matrix (Fin m) (Fin n) ℂ, M = a ⊗ₖ b}
public def cut {K : Type*} [CommSemiring K] (d : K)
    (M : Matrix (ι'' × Fin m) (ι' × Fin n) K) :
    Matrix (ι'' × Fin m) (ι' × Fin m) K :=
  M * ((1 : Matrix ι' ι' K) ⊗ₖ translateMat n m d)
public def HasModel (h e r j : ℝ) (S : Set (Matrix ι'' ι' ℂ)) (d : ℂ)
    (g : Matrix ι'' ι' ℂ) (F : Matrix (ι'' × Fin m) (ι' × Fin n) ℂ) : Prop :=
  MatSmall h F ∧
  MatSmall j (cut d F - g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) ∧
  ∃ M ∈ allowed m n S,
    MatSmall h M ∧ MatSmall j (cut d M - g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) ∧ Near r e F M
public def ContinuationClaim : Prop :=
  ∀ (R k : ℝ), 100 ≤ R → 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ X : ℝ in atTop, ∀ (m : ℕ) (_ : X^20 ≤ m)
        {A : Finset ℂ} (_ : Geometry A R)
        {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
        (s : System A ι) (z : ℕ → U A) (_ : Chain R δ t z)
        (a : Matrix ι ι' ℂ) (b : Matrix ι'' ι ℂ),
        (Fintype.card ι : ℝ) ≤ Real.exp (m / X^20) →
        (∀ {x y}, Edge (Real.exp (X^20)) x y → MatSmall (m / X^20) (s.T (direct x y))) →
        MatSmall (m / X^20) a →
        MatSmall (m / X^20) b →
        HasModel (C * m) (-X * m) (Fintype.card ι * (m : ℝ) / X) (-k * m)
          {g | ∃ p : πpath (z 0) (z t), Short (4 * R) ⌈X^20⌉₊ p ∧ g = b * s.T p * a}
          ((z 0 : ℂ) - z t) (b * s.T (path t z) * a) (s.fullG m t z a b)
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Set Filter Topology
variable {X : Type*} [TopologicalSpace X] {x y z : X}
open Path.Homotopic in
theorem path_class_induction {P : ∀ {x y : X}, πpath x y → Prop}
    (small : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ ⦃y z : X⦄ (p : Path y z),
      (∀ t, p t ∈ U) → P (.mk p))
    (trans : ∀ ⦃x y z⦄ (γ : πpath x y) (δ : πpath y z), P γ → P δ → P (γ.trans δ))
    (γ : πpath x y) : P γ := by
  have eq : P γ = P (.refl x) := by
    refine PathFn.constant (F := fun _ δ => P δ) fun z δ => ?_
    obtain ⟨U, hU, h⟩ := small z
    refine ⟨U, hU, fun _ p hp => propext ⟨?_, fun t => trans _ _ t (h p hp)⟩⟩
    intro t
    simpa using trans _ _ t (h p.symm (fun _ => hp _))
  rw [eq]
  obtain ⟨_, hU, h⟩ := small x
  exact h (Path.refl x) (fun _ => mem_of_mem_nhds hU)
variable [Plots X]
public structure Sits (p : Path x y) : Prop where
  smooth (t) : SmoothAt p.extend t
  source : ∀ᶠ t in 𝓝 (0:ℝ), p.extend t = x
  target : ∀ᶠ t in 𝓝 (1:ℝ), p.extend t = y
lemma Sits.trans {p : Path x y} {q : Path y z} (hp : Sits p) (hq : Sits q) :
    Sits (p.trans q) := by
  have d₁ (t : ℝ) : SmoothAt (fun s => 2*s) t :=
    smoothAt_of_contDiff (by fun_prop)
  have d₂ (t : ℝ) : SmoothAt (fun s => 2*s-1) t :=
    smoothAt_of_contDiff (by fun_prop)
  have left {t : ℝ} (ht : t < 1/2) :
      (p.trans q).extend =ᶠ[𝓝 t] (p.extend ∘ fun s => 2*s) :=
    (gt_mem_nhds ht).mono fun _ hs => p.extend_trans_of_le_half q hs.le
  have right {t : ℝ} (ht : 1/2 < t) :
      (p.trans q).extend =ᶠ[𝓝 t] (q.extend ∘ fun s => 2*s-1) :=
    (lt_mem_nhds ht).mono fun _ hs => p.extend_trans_of_half_le q hs.le
  constructor
  · intro t
    rcases lt_trichotomy t (1/2) with ht|rfl|ht
    · exact ((hp.smooth _).comp (d₁ t)).congr (left ht).symm
    · refine (regAt_const (c := y)).congr ?_
      filter_upwards [
        (d₁ (1/2)).continuousAt.tendsto.eventually (by norm_num; exact hp.target),
        (d₂ (1/2)).continuousAt.tendsto.eventually (by norm_num; exact hq.source)]
        with s h₁ h₂
      rcases le_total s (1/2) with h|h
      · rw [p.extend_trans_of_le_half q h, h₁]
      · rw [p.extend_trans_of_half_le q h, h₂]
    · exact ((hq.smooth _).comp (d₂ t)).congr (right ht).symm
  · exact (left (by norm_num)).trans
      ((d₁ 0).continuousAt.tendsto.eventually (show ∀ᶠ t in _, p.extend t = x by simpa using hp.source))
  · exact (right (by norm_num)).trans
      ((d₂ 1).continuousAt.tendsto.eventually (show ∀ᶠ t in _, q.extend t = z by norm_num; exact hq.target))
open scoped unitInterval
omit [Plots X] in
lemma path_mk_eq_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph X E) {s : Set E} (hs : Convex ℝ s) (h : s ⊆ e.target)
    (p q : Path x y) (hp : ∀ t, p t ∈ e.source ∧ e (p t) ∈ s)
    (hq : ∀ t, q t ∈ e.source ∧ e (q t) ∈ s) :
    Path.Homotopic.Quotient.mk p = .mk q := by
  refine Path.Homotopic.Quotient.eq.mpr ⟨{
    toFun := fun z => e.symm (AffineMap.lineMap (e (p z.2)) (e (q z.2)) (z.1 : ℝ))
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · refine e.symm.continuousOn.comp_continuous ?_ (fun z =>
      h (hs.lineMap_mem (hp z.2).2 (hq z.2).2 z.1.2))
    have cp : Continuous (fun z : I × I => e (p z.2)) :=
      e.continuousOn.comp_continuous (by fun_prop) (fun z => (hp z.2).1)
    have : Continuous (fun z : I × I => e (q z.2)) :=
      e.continuousOn.comp_continuous (by fun_prop) (fun z => (hq z.2).1)
    simp only [AffineMap.lineMap_apply_module']
    exact ((continuous_subtype_val.comp continuous_fst).smul (this.sub cp)).add cp
  · intro t; simp [e.left_inv (hp t).1]
  · intro t; simp [e.left_inv (hq t).1]
  · intro t u hu
    have : q u = p u := by rcases hu with rfl | rfl <;> simp
    simp [this, e.left_inv (hp u).1]
open Real
theorem exists_sits_path [CManifold X] (γ : πpath x y) :
    ∃ p : Path x y, Path.Homotopic.Quotient.mk p = γ ∧ Sits p := by
  refine path_class_induction (P := fun {x y} (γ : πpath x y) => ∃ p : Path x y, Path.Homotopic.Quotient.mk p = γ ∧ Sits p) ?_ ?_ γ
  · intro x
    obtain ⟨n, e, hx⟩ := CManifold.exists_dim x
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
    refine ⟨_, inter_mem (e.open_source.mem_nhds hx)
      ((e.continuousAt hx) (Metric.ball_mem_nhds (e x) hr)), ?_⟩
    intro y z p hp
    have hp' : ∀ t, p t ∈ e.source ∧ e (p t) ∈ Metric.ball (e x) r := hp
    have hy := hp' 0; rw [p.source] at hy
    have hz := hp' 1; rw [p.target] at hz
    let g (t : ℝ) := AffineMap.lineMap (e y) (e z) (smoothTransition (3*t-1))
    have hg (t) : g t ∈ Metric.ball (e x) r :=
      (convex_ball ..).lineMap_mem hy.2 hz.2 ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    let f := e.symm ∘ g
    have df (t) : SmoothAt f t := by
      refine (e.symm.smoothAt (h (hg t))).comp (smoothAt_of_contDiff ?_)
      simp only [g, AffineMap.lineMap_apply_module']
      fun_prop
    have cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
    have left (t : ℝ) (ht : t < 1/3) : f t = y := by
      simp [f, g, smoothTransition.zero_of_nonpos (show 3*t-1 ≤ 0 by linarith), e.left_inv hy.1]
    have right (t : ℝ) (ht : 2/3 < t) : f t = z := by
      simp [f, g, smoothTransition.one_of_one_le (show 1 ≤ 3*t-1 by linarith), e.left_inv hz.1]
    let q : Path y z := ⟨⟨_, cont.comp continuous_subtype_val⟩,
      left 0 (by norm_num), right 1 (by norm_num)⟩
    have eq (t : ℝ) : q.extend t = f t := by
      rcases lt_or_ge t 0 with ht | ht
      · rw [q.extend_of_le_zero ht.le, left t (by linarith)]
      rcases lt_or_ge 1 t with ht' | ht'
      · rw [q.extend_of_one_le ht'.le, right t (by linarith)]
      rw [q.extend_apply ⟨ht, ht'⟩]
      rfl
    refine ⟨q, (path_mk_eq_of_convex e.toOpenPartialHomeomorph (convex_ball ..) h p q hp' ?_).symm,
      ⟨fun t => (df t).congr (.of_forall fun u => (eq u).symm), ?_, ?_⟩⟩
    · intro t
      refine ⟨e.map_target (h (hg t)), ?_⟩
      change e (e.symm (g t)) ∈ _
      rw [e.right_inv (h (hg t))]
      exact hg t
    · exact (gt_mem_nhds (by norm_num)).mono fun t ht => (eq t).trans (left t ht)
    · exact (lt_mem_nhds (by norm_num)).mono fun t ht => (eq t).trans (right t ht)
  · rintro _ _ _ _ _ ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
    exact ⟨p.trans q, rfl, hp.trans hq⟩
variable {T : Type*} [TopologicalSpace T]
omit [Plots X] in
lemma BranchAt.continuousAt {c : T → X} {γ : ∀ t, πpath x (c t)} {t}
    (h : BranchAt c γ t) : ContinuousAt c t := by
  intro U hU
  change ∀ᶠ s in 𝓝 t, c s ∈ U
  filter_upwards [h U hU] with s hs
  obtain ⟨p, hp, -⟩ := hs
  simpa using hp 1
lemma HasPathDerivAt.branch_continuous [IsAnalyticCurve X]
    {c : T → X} {γ : ∀ t, πpath x (c t)} {t}
    {F : PathFn x ℂ} {ω : (ℂ → X) → ℂ → ℂ}
    (d : HasPathDerivAt F (γ t) ω)
    (h : BranchAt c γ t) :
    ContinuousAt (fun s => F (γ s)) t := by
  obtain ⟨e, he⟩ := IsAnalyticCurve.charts (c t)
  obtain ⟨g, hg, d⟩ := d
  have := (d (e.left_inv he) (e.symm_regAt (e.map_source he))).continuousAt.comp
    (f := e ∘ c) ((e.continuousAt he).comp h.continuousAt)
  refine this.congr ?_
  filter_upwards [h.continuousAt.tendsto.eventually (e.eventually_left_inv he), hg.branch h]
    with s e₁ e₂
  exact (congrArg g e₁).trans e₂.symm
lemma iteratedIntegral_continuousAt [IsAnalyticCurve X]
    {c : T → X} {γ : ∀ t, πpath x (c t)} {t}
    (h : BranchAt c γ t) (l) :
    ContinuousAt (fun s => iteratedIntegral (γ s) l) t :=
  (iteratedIntegral_deriv _ l).branch_continuous h
lemma HasPathDerivAt.branch_real
    {c : ℝ → X} {γ : ∀ t, πpath x (c t)} {t}
    {F : PathFn x ℂ} {ω : (ℂ → X) → ℂ → ℂ}
    (d : HasPathDerivAt F (γ t) ω) (h : BranchAt c γ t)
    {p : ℂ → X} {u : ℝ → ℂ} {v : ℂ}
    (hp : HolAt p (u t)) (du : HasDerivAt u v t)
    (eq : c =ᶠ[𝓝 t] p ∘ u) :
    HasDerivAt (fun s => F (γ s)) (ω p (u t) * v) t := by
  obtain ⟨g, hg, d⟩ := d
  exact ((d eq.self_of_nhds.symm hp).comp t du).congr_of_eventuallyEq <|
    (show _ =ᶠ[𝓝 t] (g ∘ c) from hg.branch h).trans (eq.fun_comp _)
private lemma subdivision_mem {n : ℕ} {t : ℕ → ℝ}
    (ht₀ : t 0 = 0) (ht₁ : t n = 1) (h : ∀ i, i < n → t i < t (i+1)) :
    ∀ i, i ≤ n → t i ∈ Icc 0 1 := by
  have : MonotoneOn t (Iic n) :=
    monotoneOn_of_le_succ ordConnected_Iic (fun i _ _ hi => (h i hi).le)
  intro i hi
  rw [← ht₀, ← ht₁]
  exact ⟨this (Nat.zero_le _) hi (Nat.zero_le _), this hi self_mem_Iic hi⟩
lemma eq_wordIntegral {α : Type*} (w : α → ℝ → ℂ)
    (F : List α → ℝ → ℂ) (hF : ∀ l, ContinuousOn (F l) (Icc 0 1))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, F [] t = 1) (h0 : ∀ a l, F (a :: l) 0 = 0)
    {n : ℕ} (t : ℕ → ℝ) (ht₀ : t 0 = 0) (ht₁ : t n = 1)
    (piece : ∀ i, i < n → t i < t (i+1) ∧ ∀ a,
      IntervalIntegrable (w a) MeasureTheory.volume (t i) (t (i+1)) ∧
      ∀ l, ∀ s ∈ Ioo (t i) (t (i+1)), HasDerivAt (F (a :: l)) (w a s * F l s) s)
    (l : List α) :
    EqOn (F l) (wordIntegral w l) (Icc 0 1) := by
  have mem := subdivision_mem ht₀ ht₁ (fun i hi => (piece i hi).1)
  induction l with
  | nil => simpa only [EqOn, wordIntegral] using hn
  | cons a l ih =>
    let f := fun s => w a s * F l s
    have aux (i) (hi : i ≤ n) : ∀ s ∈ Icc (0:ℝ) (t i),
        IntervalIntegrable f MeasureTheory.volume 0 s ∧
        F (a :: l) s = ∫ u in (0:ℝ)..s, f u := by
      induction i with
      | zero => simp [ht₀, h0]
      | succ i IH =>
        intro s hs
        rcases le_total s (t i) with h | h
        · exact IH (by omega) s ⟨hs.1, h⟩
        have hi' := (mem i (by omega)).1
        have sub := Icc_subset_Icc hi' (hs.2.trans (mem _ hi).2)
        obtain ⟨pre, eq⟩ := IH (by omega) _ ⟨hi', le_rfl⟩
        obtain ⟨integ, der⟩ := (piece i hi).2 a
        have int : IntervalIntegrable f MeasureTheory.volume (t i) s := by
          refine (integ.mono_set ?_).mul_continuousOn ?_
          · rw [uIcc_of_le h, uIcc_of_le (h.trans hs.2)]
            exact Icc_subset_Icc le_rfl hs.2
          · rw [uIcc_of_le h]
            exact (hF l).mono sub
        refine ⟨pre.trans int, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals pre int, ← eq,
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
            ((hF (a::l)).mono sub)
            (fun x hx => der l x ⟨hx.1, hx.2.trans_le hs.2⟩) int]
        abel
    intro s hs
    rw [(aux n le_rfl s (by rwa [ht₁])).2, wordIntegral]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact fun _ ht => congrArg (_ * ·) (ih ⟨ht.1, ht.2.trans hs.2⟩)
omit [Plots X] in
public def segmentTo (p : Path x y) (t : ℝ) : πpath (p 0) (p.extend t) :=
  .mk (p.subpath 0 (projIcc (0:ℝ) 1 zero_le_one t))
omit [Plots X] in
lemma branchAt_segmentTo (p : Path x y) (t : ℝ) :
    BranchAt p.extend (segmentTo p) t :=
  (branchAt_subpath p 0 _).comp continuous_projIcc.continuousAt
lemma iteratedIntegral_cast_fun (γ : πpath x y) {x' y' : X} (hx : x' = x) (hy : y' = y) :
    iteratedIntegral (γ.cast hx hy) = iteratedIntegral γ := by
  subst_vars; simp
lemma iteratedIntegral_segmentTo (p : Path x y) (t : I) :
    iteratedIntegral (segmentTo p t) = iteratedIntegral (.mk (p.subpath 0 t)) := by
  change iteratedIntegral (.mk (p.subpath 0 (projIcc _ _ _ t))) = _
  rw [projIcc_of_mem _ t.2]
@[simp] lemma iteratedIntegral_segmentTo_zero (p : Path x y) :
    iteratedIntegral (segmentTo p 0) = iteratedIntegral (.refl x) := by
  rw [show (0:ℝ) = (0:I) from rfl, iteratedIntegral_segmentTo, Path.subpath_self]
  exact congrArg (fun x => iteratedIntegral (.refl x)) p.source
@[simp] lemma iteratedIntegral_segmentTo_one (p : Path x y) :
    iteratedIntegral (segmentTo p 1) = iteratedIntegral (.mk p) := by
  rw [show (1:ℝ) = (1:I) from rfl, iteratedIntegral_segmentTo, Path.subpath_zero_one]
  exact iteratedIntegral_cast_fun (.mk p) p.source p.target
public class CurveCoord : Prop where
  coordinate {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {ι : k →+* ℂ} (x : Sol ι A) :
    ∃ e : Chart (Sol ι A) ℂ, x ∈ e.source ∧ ∃ a : A, ∀ y ∈ e.source, e y = y a
open KaehlerDifferential
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y : Sol ι A}
lemma PiecewiseSmooth.of_smoothAt {c : ℝ → Sol ι A} (h : ∀ t, SmoothAt c t) :
    PiecewiseSmooth c := by
  refine ⟨fun t _ => (h t).continuousAt.continuousWithinAt,
    1, fun n => n, by simp, by simp, fun i _ => ⟨by simp, fun a t _ => ?_⟩⟩
  exact (((Sol.regAt_apply _ a).comp (h t)).contDiffAt.of_le (by simp)).contDiffWithinAt
lemma pullCoeff_integrable {c : ℝ → Sol ι A} {s t : ℝ} (hst : s < t)
    (h : ∀ a : A, ContDiffOn ℝ 1 (fun r => c r a) (Icc s t))
    (l : List (A × A)) :
    IntervalIntegrable (pullCoeff c l) MeasureTheory.volume s t := by
  induction l with
  | nil => exact intervalIntegrable_const
  | cons p l ih =>
    have d := (h p.2).continuousOn_derivWithin (uniqueDiffOn_Icc hst) le_rfl
    have cont := (h p.1).continuousOn.mul d
    rw [← uIcc_of_le hst.le] at cont
    apply (cont.intervalIntegrable.add ih).congr_uIoo
    rw [uIoo_of_le hst.le, uIcc_of_le hst.le]
    intro r hr
    simp only [Pi.mul_apply, pullCoeff, List.map_cons, List.sum_cons]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
lemma pullCoeff_eval {c : ℝ → Sol ι A} {p : ℂ → Sol ι A} {t : ℝ}
    {u : ℝ → ℂ} {v : ℂ} (hp : HolAt p (u t)) (du : HasDerivAt u v t)
    (eq : c =ᶠ[𝓝 t] p ∘ u) (l : List (A × A)) :
    pullCoeff c l t = (oneForm ι (omegaExpr k l)).eval p (u t) * v := by
  induction l with
  | nil => simp [pullCoeff, omegaExpr]
  | cons a l ih =>
    have hd : HasDerivAt (fun s => c s a.2) _ t :=
      (((analytic_eval hp a.2).differentiableAt.hasDerivAt).comp t du).congr_of_eventuallyEq
        (eq.fun_comp (fun r => r a.2))
    have he : c t = p (u t) := eq.self_of_nhds
    simp only [pullCoeff, omegaExpr, List.map_cons, List.sum_cons] at ih ⊢
    rw [hd.deriv, ih, he, map_add, OneForm.add_eval, add_mul, oneForm_eval_smul,
      oneForm_eval_D _ hp, mul_assoc]
lemma CurveCoord.curve [CurveCoord] [SmoothCurve k A] :
    IsAnalyticCurve (Sol ι A) :=
  ⟨fun x => by obtain ⟨e, hx, -⟩ := CurveCoord.coordinate x; exact ⟨e, hx⟩⟩
lemma regularWord_branch [CurveCoord] [SmoothCurve k A]
    {c c' : ℝ → Sol ι A} {γ : ∀ t, πpath x (c t)} {t : ℝ}
    (h : BranchAt c γ t)
    (eq : c =ᶠ[𝓝 t] c') (d : ∀ a, DifferentiableAt ℝ (fun s => c' s a) t)
    (w : List (A × A)) (l : List Ω[A⁄k]) :
    HasDerivAt (fun s => regularWord (γ s) (omegaExpr k w :: l))
      (pullCoeff c' w t * regularWord (γ t) l) t := by
  have : IsAnalyticCurve (Sol ι A) := CurveCoord.curve
  obtain ⟨e, he, a, ha⟩ := CurveCoord.coordinate (c t)
  have du : DifferentiableAt ℝ (e ∘ c) t := by
    apply (d a).congr_of_eventuallyEq
    filter_upwards [h.continuousAt (e.open_source.mem_nhds he), eq] with s hs eq
    exact (ha _ hs).trans (eq ▸ rfl)
  have hp := e.symm_regAt (e.map_source he)
  have hp' : c =ᶠ[𝓝 t] e.symm ∘ (e ∘ c) :=
    (h.continuousAt.tendsto.eventually (e.eventually_left_inv he)).mono fun _ h => h.symm
  rw [pullCoeff_eval hp du.hasDerivAt (eq.symm.trans hp'), mul_right_comm]
  exact (iteratedIntegral_deriv_cons (γ t) _ _).branch_real h hp du.hasDerivAt hp'
lemma regularWord_eq [CurveCoord] [SmoothCurve k A]
    (p : Path x y) {c : ℝ → Sol ι A} (hc : PiecewiseSmooth c)
    (h : ∀ t : I, p t = c t) (l : List (List (A × A))) :
    EqOn (fun s => regularWord (segmentTo p s) (l.map (omegaExpr k)))
      (wordIntegral (pullCoeff c) l) (Icc 0 1) := by
  have : IsAnalyticCurve (Sol ι A) := CurveCoord.curve
  obtain ⟨n, t, ht₀, ht₁, piece⟩ := hc.2
  have mem := subdivision_mem ht₀ ht₁ (fun i hi => (piece i hi).1)
  refine eq_wordIntegral _ (fun l s => regularWord (segmentTo p s) (l.map (omegaExpr k)))
    ?_ (fun _ _ => regularWord.nil _) ?_ t ht₀ ht₁ ?_ l
  · exact fun _ s _ => (iteratedIntegral_continuousAt (branchAt_segmentTo p s) _).continuousWithinAt
  · intros; simp [regularWord]
  · intro i hi
    obtain ⟨lt, d⟩ := piece i hi
    refine ⟨lt, fun a => ⟨pullCoeff_integrable lt d a, fun l s hs => ?_⟩⟩
    refine regularWord_branch (branchAt_segmentTo p s) ?_ ?_ a _
    · filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
      have : u ∈ I := ⟨(mem i hi.le).1.trans hu.1, hu.2.trans (mem _ hi).2⟩
      exact (p.extend_apply this).trans (h _)
    · exact fun f => ((d f).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by simp)
theorem IteratedComparison.assemblyStep [CurveCoord] : IteratedComparison where
  word p _ hc h l := by
    simpa only [regularWord, iteratedIntegral_segmentTo_one] using
      regularWord_eq p hc h l (right_mem_Icc.mpr zero_le_one)
  smooth {k A} _ _ _ _ {ι} _ _ γ := by
    have : CManifold (Sol ι A) := (isAnalyticCurve_iff.mp CurveCoord.curve).cManifold
    obtain ⟨p, hp, h⟩ := exists_sits_path γ
    exact ⟨p, hp, h.smooth, PiecewiseSmooth.of_smoothAt h.smooth⟩
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Geometry ===
section
noncomputable section
open Set Filter Path.Homotopic.Quotient Metric
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
variable {A : Finset ℂ} {R S X : ℝ}
lemma Geometry.one_le (h : Geometry A R) : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 100).trans h.large
lemma Geometry.pos (h : Geometry A R) : 0 < R := one_pos.trans_le h.one_le
lemma Geometry.mono (h : Geometry A R) (hrs : R ≤ S) : Geometry A S where
  large := h.large.trans hrs
  card_le := h.card_le.trans hrs
  norm_le ha := (h.norm_le ha).trans (by gcongr)
  sep ha hb hab := le_trans (div_le_div_of_nonneg_left (by norm_num) h.pos hrs) (h.sep ha hb hab)
lemma eventually_geometry (A : Finset ℂ) : ∀ᶠ R in atTop, Geometry A R := by
  have h₁ : ∀ᶠ R in atTop, ∀ a ∈ A, ‖a‖ ≤ R / 4 := by
    exact A.eventually_all.mpr fun a _ =>
      (eventually_ge_atTop (‖a‖ * 4)).mono fun _ => (le_div_iff₀ (by norm_num)).mpr
  have h₂ : ∀ᶠ R in atTop, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 4 / R ≤ dist a b := by
    refine A.eventually_all.mpr fun a _ => A.eventually_all.mpr fun b _ => ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (4 / dist a b)]
      with R hR h hab
    exact (div_le_iff₀' hR).mpr ((div_le_iff₀ (dist_pos.mpr hab)).mp h)
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (A.card : ℝ), h₁, h₂]
    with R hR h hc hs
  exact ⟨hR, h, fun {_} => hc _, fun ha => hs _ ha _⟩
lemma Geometry.subset (h : Geometry A R) {B : Finset ℂ} (hBA : B ⊆ A) : Geometry B R where
  large := h.large
  card_le := (Nat.cast_le.mpr (Finset.card_le_card hBA)).trans h.card_le
  norm_le ha := h.norm_le (hBA ha)
  sep ha hb := h.sep (hBA ha) (hBA hb)
lemma overhead_mono (hR : 0 ≤ R) (hrs : R ≤ S) : overhead R ≤ overhead S :=
  pow_le_pow_left₀ hR hrs _
lemma overhead_ge (hR : 1 ≤ R) : R ≤ overhead R :=
  le_self_pow₀ hR (by decide)
lemma overhead_pos (hR : 0 < R) : 0 < overhead R :=
  pow_pos hR _
lemma testRadius_pos (R X : ℝ) : 0 < testRadius R X := Real.exp_pos _
lemma testRadius_ge (hR : 1 ≤ R) (hX : 1 ≤ X) : R ≤ testRadius R X := calc
  _ ≤ overhead R := overhead_ge hR
  _ ≤ overhead R * X := le_mul_of_one_le_right (overhead_pos (one_pos.trans_le hR)).le hX
  _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
variable {x y z : U A}
@[simp] lemma mem_core : x ∈ core A R ↔ InCore R x := .rfl
lemma InCore.mono (hx : InCore R x) (hR : 0 < R) (hrs : R ≤ S) : InCore S x where
  norm_le := hx.norm_le.trans hrs
  le_dist ha := (one_div_le_one_div_of_le hR hrs).trans (hx.le_dist ha)
lemma core_mono (hR : 0 < R) (hrs : R ≤ S) : core A R ⊆ core A S :=
  fun _ hx => InCore.mono hx hR hrs
lemma dist_pos_puncture (x : U A) {a : ℂ} (ha : a ∈ A) :
    0 < dist (x : ℂ) a :=
  dist_pos.mpr fun he => x.prop (he.symm ▸ ha)
lemma mem_U_of_separated (hR : 0 < R) {z : ℂ}
    (h : ∀ a ∈ A, 1 / R ≤ dist z a) : z ∈ U A :=
  fun hz => (one_div_pos.mpr hR).not_ge ((h z hz).trans_eq (dist_self _))
lemma image_val_core (A : Finset ℂ) (hR : 0 < R) :
    Subtype.val '' core A R = closedBall 0 R ∩ ⋂ a ∈ A, {z | 1 / R ≤ dist z a} := by
  ext w
  simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw.norm_le, fun _ => hw.le_dist⟩
  · rintro ⟨hn, hd⟩
    exact ⟨⟨w, mem_U_of_separated hR hd⟩, ⟨hn, fun {_} => hd _⟩, rfl⟩
lemma isCompact_core (A : Finset ℂ) (hR : 0 < R) :
    IsCompact (core A R) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_val_core A hR]
  exact (isCompact_closedBall ..).inter_right
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
lemma eventually_subset_core {K : Set (U A)} (hK : IsCompact K) :
    ∀ᶠ R in atTop, K ⊆ core A R := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_subtype_val.norm.continuousOn
  have hd : ∀ᶠ R in atTop, ∀ a ∈ A, ∀ y ∈ K, 1 / R ≤ dist (y : ℂ) a := by
    refine A.eventually_all.mpr fun a ha => ?_
    obtain ⟨d, hd, hd'⟩ := hK.exists_forall_le'
      (continuous_subtype_val.dist continuous_const).continuousOn
      (fun y _ => dist_pos_puncture y ha)
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (1 / d)] with R hR h y hy
    exact ((div_le_iff₀' hR).mpr ((div_le_iff₀ hd).mp h)).trans (hd' y hy)
  filter_upwards [eventually_ge_atTop B, hd] with R hR hd y hy
  exact ⟨(hB (mem_image_of_mem _ hy)).trans hR, fun ha => hd _ ha y hy⟩
lemma eventually_inCore (x : U A) : ∀ᶠ R in atTop, InCore R x := by
  filter_upwards [eventually_subset_core (K := {x}) isCompact_singleton]
    with R h using h (mem_singleton x)
lemma InCore.ball_subset (hx : InCore R x) : ball (x : ℂ) (1 / R) ⊆ U A :=
  fun _ hz h => (hx.le_dist h).not_gt (mem_ball'.mp hz)
lemma InCore.of_near (hx : InCore R x) {d : ℝ} (hxy : dist x y ≤ d)
    (hn : R + d ≤ S) (hd : 1 / S + d ≤ 1 / R) : InCore S y where
  norm_le := by
    calc
      _ ≤ ‖(x : ℂ)‖ + dist (x : ℂ) y := by
        rw [dist_comm, dist_eq_norm]
        exact norm_le_insert' ..
      _ ≤ R + d := add_le_add hx.norm_le hxy
      _ ≤ _ := hn
  le_dist {a} ha := by
    have h := hd.trans (hx.le_dist ha)
    change dist (x : ℂ) y ≤ d at hxy
    linarith [dist_triangle (x : ℂ) y a]
lemma InCore.of_close (hx : InCore R x) (hR : 1 ≤ R)
    (hxy : dist x y ≤ 1 / R / 2) : InCore (2 * R) y := by
  apply hx.of_near hxy
  · linarith [one_div_le_one_div_of_le one_pos hR]
  · rw [mul_comm 2, ← div_div]; linarith
lemma core_subset_interior (A : Finset ℂ) (hR : 0 < R) (hrs : R < S) :
    core A R ⊆ interior (core A S) := by
  intro x hx
  let d := min (S - R) (1 / R - 1 / S)
  have hd : 0 < d := lt_min (sub_pos.mpr hrs)
    (sub_pos.mpr (one_div_lt_one_div_of_lt hR hrs))
  refine mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ball_mem_nhds x hd) fun y hy => ?_)
  exact InCore.of_near hx (mem_ball'.mp hy).le
    (le_sub_iff_add_le'.mp (min_le_left ..))
    (le_sub_iff_add_le'.mp (min_le_right ..))
lemma Edge.refl (hx : InCore R x) : Edge R x x := by
  refine ⟨hx, hx, ?_, ?_⟩ <;> intro _ _ <;> rw [dist_self] <;> positivity
lemma Edge.symm (h : Edge R x y) : Edge R y x :=
  ⟨h.target, h.source,
    fun ha => (dist_comm y x).trans_le (h.right ha),
    fun ha => (dist_comm y x).trans_le (h.left ha)⟩
lemma Edge.mono (h : Edge R x y) (hR : 0 < R) (hrs : R ≤ S) : Edge S x y :=
  ⟨h.source.mono hR hrs, h.target.mono hR hrs, h.left, h.right⟩
lemma Edge.of_dist (hx : InCore R x) (hy : InCore R y)
    (hxy : dist x y ≤ 1 / R / 2) : Edge R x y :=
  ⟨hx, hy,
    fun ha => hxy.trans (by gcongr; exact hx.le_dist ha),
    fun ha => hxy.trans (by gcongr; exact hy.le_dist ha)⟩
lemma Edge.of_close (hx : InCore R x) (hR : 1 ≤ R)
    (hxy : dist x y ≤ 1 / R / 4) : Edge (2 * R) x y := by
  have hr := one_pos.trans_le hR
  exact .of_dist (hx.mono hr (by linarith)) (hx.of_close hR (by
      linarith [one_div_pos.mpr hr]))
    (by rw [mul_comm 2, ← div_div]; linarith)
lemma isCompact_edges (A : Finset ℂ) (hR : 0 < R) :
    IsCompact {p : U A × U A | Edge R p.1 p.2} := by
  let K := core A R
  have heq : {p : U A × U A | Edge R p.1 p.2} = K ×ˢ K ∩ ⋂ a ∈ A,
      ({p | dist p.1 p.2 ≤ dist (p.1 : ℂ) a / 2} ∩ {p | dist p.1 p.2 ≤ dist (p.2 : ℂ) a / 2}) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iInter]
    exact ⟨fun h => ⟨⟨h.source, h.target⟩, fun _ ha => ⟨h.left ha, h.right ha⟩⟩,
      fun h => ⟨h.1.1, h.1.2, fun ha => (h.2 _ ha).1, fun ha => (h.2 _ ha).2⟩⟩
  rw [heq]
  refine ((isCompact_core A hR).prod (isCompact_core A hR)).inter_right ?_
  refine isClosed_iInter fun a => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
  all_goals exact isClosed_le (continuous_fst.dist continuous_snd) (by fun_prop)
public def bubble (x : U A) : Set ℂ :=
  ⋂ a ∈ A, ball (x : ℂ) (dist (x : ℂ) a)
lemma mem_bubble {t : ℂ} :
    t ∈ bubble x ↔ ∀ a ∈ A, dist (x : ℂ) t < dist (x : ℂ) a := by
  simp only [bubble, mem_iInter, mem_ball']
lemma isOpen_bubble (x : U A) : IsOpen (bubble x) :=
  isOpen_biInter_finset fun _ _ => isOpen_ball
lemma convex_bubble (x : U A) : Convex ℝ (bubble x) :=
  convex_iInter fun _ => convex_iInter fun _ => convex_ball ..
lemma self_mem_bubble (x : U A) : (x : ℂ) ∈ bubble x :=
  mem_bubble.mpr fun _ ha => (dist_self _).trans_lt (dist_pos_puncture x ha)
lemma bubble_subset (x : U A) : bubble x ⊆ U A :=
  fun _ ht ha => lt_irrefl _ (mem_bubble.mp ht _ ha)
lemma Edge.mem_bubble (h : Edge R x y) : (y : ℂ) ∈ bubble x :=
  Kernel.mem_bubble.mpr fun _ ha =>
    (h.left ha).trans_lt (half_lt_self (dist_pos_puncture x ha))
lemma Edge.segment_subset (h : Edge R x y) :
    segment ℝ (x : ℂ) y ⊆ U A :=
  ((convex_bubble x).segment_subset (self_mem_bubble x) h.mem_bubble).trans (bubble_subset x)
lemma Edge.direct_trans (h : Edge R x y) (g : Edge S y z) :
    (direct x y).trans (direct y z) = direct x z :=
  Curves.direct_trans (convex_bubble y) (bubble_subset y)
    h.symm.mem_bubble (self_mem_bubble y) g.mem_bubble
lemma Edge.segment_core (h : Edge R x y) {t : U A}
    (ht : (t : ℂ) ∈ segment ℝ (x : ℂ) y) : InCore (2 * R) t where
  norm_le := by
    have hx := h.source.norm_le
    have ht' : ‖(t : ℂ)‖ ≤ R :=
      mem_closedBall_zero_iff.mp ((convex_closedBall (0 : ℂ) R).segment_subset
        (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr h.target.norm_le) ht)
    linarith [norm_nonneg (x : ℂ)]
  le_dist {a} ha := by
    have hxt : dist (x : ℂ) t ≤ dist (x : ℂ) a / 2 :=
      mem_closedBall'.mp ((convex_closedBall (x : ℂ) (dist (x : ℂ) a / 2)).segment_subset
        (mem_closedBall_self (by positivity)) (mem_closedBall'.mpr (h.left ha)) ht)
    rw [mul_comm 2, ← div_div]
    linarith [dist_triangle (x : ℂ) t a, h.source.le_dist ha]
variable {n m : ℕ} {p : πpath x y}
lemma Short.source (hp : Short R n p) : InCore R x := by
  induction hp with
  | refl hx => exact hx
  | step _ _ ih => exact ih
lemma Short.target (hp : Short R n p) : InCore R y := by
  cases hp with
  | refl hx => exact hx
  | step _ h => exact h.target
lemma Edge.short (h : Edge R x y) : Short R 1 (direct x y) := by
  simpa only [refl_trans] using (Short.refl h.source).step h
lemma Short.trans (hp : Short R n p) {q : πpath y z} (hq : Short R m q) :
    Short R (n + m) (p.trans q) := by
  induction hq with
  | refl _ => simpa only [trans_refl, Nat.add_zero] using hp
  | step _ h ih =>
    rw [← trans_assoc, ← Nat.add_assoc]
    exact ih.step h
lemma Short.symm (hp : Short R n p) : Short R n p.symm := by
  induction hp with
  | refl hx => exact Short.refl hx
  | step _ h ih =>
    rw [πpath.symm_of_trans, direct_symm, Nat.add_comm]
    exact h.symm.short.trans ih
lemma Short.cast (hp : Short R n p) {x' y' : U A}
    (hx : x' = x) (hy : y' = y) : Short R n (p.cast hx hy) := by
  subst x' y'
  simpa using hp
lemma Short.mono_length (hp : Short R n p) (hnm : n ≤ m) : Short R m p := by
  induction m, hnm using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih =>
    simpa only [direct_refl, trans_refl] using ih.step (Edge.refl hp.target)
lemma Short.mono_radius (hp : Short R n p) (hR : 0 < R) (hrs : R ≤ S) : Short S n p := by
  induction hp with
  | refl hx => exact Short.refl (hx.mono hR hrs)
  | step _ h ih => exact ih.step (h.mono hR hrs)
lemma Short.mono (hp : Short R n p) (hR : 0 < R) (hrs : R ≤ S) (hnm : n ≤ m) : Short S m p :=
  (hp.mono_length hnm).mono_radius hR hrs
section
variable {B : Finset ℂ}
lemma InCore.inclusion (hx : InCore R x) (hAB : U A ⊆ U B) :
    InCore R (inclusion hAB x) :=
  let h : (B : Set ℂ) ⊆ A := compl_subset_compl.mp hAB
  ⟨hx.norm_le, fun ha => hx.le_dist (h ha)⟩
lemma Edge.inclusion (h : Edge R x y) (hAB : U A ⊆ U B) :
    Edge R (inclusion hAB x) (inclusion hAB y) :=
  let hh : (B : Set ℂ) ⊆ A := compl_subset_compl.mp hAB
  ⟨h.source.inclusion hAB, h.target.inclusion hAB,
    fun ha => h.left (hh ha), fun ha => h.right (hh ha)⟩
lemma Short.inclusion (hp : Short R n p) (hAB : U A ⊆ U B) :
    Short R n (p.map (.inclusion hAB)) := by
  induction hp with
  | refl hx => exact Short.refl (hx.inclusion hAB)
  | step _ h ih =>
    rw [πpath.map_trans, direct_inclusion hAB h.segment_subset]
    exact ih.step (h.inclusion hAB)
end
lemma iterate_unit (P : ℕ → unitInterval → Prop) (hn : 0 < n)
    (h₀ : P 0 0)
    (hstep : ∀ k < n, ∀ a b : unitInterval, a ≤ b → dist a b ≤ 1 / (n : ℝ) →
        P k a → P (k + 1) b) :
    P n 1 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let t (k : ℕ) (hk : k ≤ n) : unitInterval :=
    ⟨k / (n : ℝ), by positivity, (div_le_one hn').mpr (by exact_mod_cast hk)⟩
  have H (k : ℕ) (hk : k ≤ n) : P k (t k hk) := by
    induction k with
    | zero =>
      simpa [t] using h₀
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have he : (t k hk' : ℝ) ≤ t (k + 1) hk :=
        show (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n by gcongr; exact Nat.le_succ _
      refine hstep _ hk _ _ he ?_ (ih hk')
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr he)]
      dsimp [t]
      rw [← sub_div]
      simp
  simpa [t, hn'.ne'] using H n le_rfl
lemma short_of_motion {γ : Path x y} (hn : 0 < n)
    (h : ∀ s t : unitInterval, dist s t ≤ 1 / (n : ℝ) → Edge R (γ s) (γ t)) :
    Short R n (mk γ) := by
  have H : Short R n (mk (γ.subpath 0 1)) := by
    refine iterate_unit (fun k t => Short R k (mk (γ.subpath 0 t))) hn ?_ ?_
    · rw [γ.subpath_self, mk_refl]
      exact Short.refl (h 0 0 (by rw [dist_self]; positivity)).source
    · intro k _ s t hst hd hk
      have heq : mk (γ.subpath s t) = direct (γ s) (γ t) := by
        refine eq_direct (convex_bubble (γ s)) (bubble_subset _) ?_
        intro b
        obtain ⟨u, hu, hu'⟩ := (γ.range_subpath_of_le s t hst).le (mem_range_self b)
        have hd' : dist s u ≤ dist s t := by
          rw [Subtype.dist_eq, Subtype.dist_eq]
          exact Real.dist_le_of_mem_uIcc left_mem_uIcc (Icc_subset_uIcc hu)
        rw [← hu']
        exact (h s u (hd'.trans hd)).mem_bubble
      have heq' : mk ((γ.subpath 0 s).trans (γ.subpath s t)) = mk (γ.subpath 0 t) :=
        eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩
      rw [← heq', mk_trans, heq]
      exact hk.step (h s t hd)
  rw [γ.subpath_zero_one, mk_cast] at H
  simpa using H.cast γ.source.symm γ.target.symm
lemma exists_short_of_inCore {γ : Path x y} (hR : 0 < R)
    (h : ∀ t, InCore R (γ t)) : ∃ n, Short R n (mk γ) := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) (1 / R / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n + 1, short_of_motion (by omega) ?_⟩
  intro s t hst
  exact .of_dist (h s) (h t) (hcont (hst.trans_lt (by simpa using hn))).le
lemma exists_short (p : πpath x y) :
    ∃ R, Geometry A R ∧ ∃ n, Short R n p := by
  induction p using πpath.ind with
  | mk γ =>
    obtain ⟨R, hR, h⟩ := ((eventually_geometry A).and
      (eventually_subset_core (isCompact_range γ.continuous))).exists
    exact ⟨R, hR, exists_short_of_inCore hR.pos fun t => h (mem_range_self t)⟩
lemma eventually_short (p : πpath x y) :
    ∀ᶠ R in atTop, Short R ⌈R⌉₊ p := by
  obtain ⟨S, hS, n, h⟩ := exists_short p
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop (n : ℝ)] with R hrs hn
  exact h.mono hS.pos hrs (Nat.cast_le.mp (hn.trans (Nat.le_ceil R)))
lemma eventually_short_nat (p : πpath x y) :
    ∀ᶠ n : ℕ in atTop, Short n n p := by
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_short p)
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.CarrierSpec ===
section
noncomputable section
open Set Path.Homotopic.Quotient
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
variable {A : Finset ℂ}
variable {x y z : U A} {p : πpath x y} {n m : ℕ}
public def polygon (v : Fin (n + 1) → U A) : πpath (v 0) (v (Fin.last n)) :=
  Fin.dfoldl n (fun i => πpath (v 0) (v i))
    (fun i q => q.trans (direct (v i.castSucc) (v i.succ))) (.refl (v 0))
lemma polygon_zero (v : Fin 1 → U A) : polygon v = refl (v 0) := by
  rw [polygon, Fin.dfoldl_zero]
lemma polygon_succ (v : Fin (n + 2) → U A) :
    polygon v =
      (polygon (v ∘ Fin.castSucc)).trans
        (direct (v (Fin.last n).castSucc) (v (Fin.last (n + 1)))) := by
  rw [polygon, Fin.dfoldl_succ_last]
  rfl
lemma concat_eq_polygon (v : Fin (n + 1) → U A)
    (F : (i : Fin n) → Path (v i.castSucc) (v i.succ))
    (h : ∀ i, mk (F i) = direct _ _) :
    mk (Path.concat v F) = polygon v := by
  induction n with
  | zero => erw [Path.concat_zero, mk_refl, polygon_zero]
  | succ n ih =>
    erw [Path.concat_succ, mk_trans, polygon_succ, h, ih _ _ (fun i => h _)]
    rfl
lemma polygon_eq_concat (v : Fin (n + 1) → U A)
    (h : ∀ i : Fin n,
      segment ℝ (v i.castSucc : ℂ) (v i.succ) ⊆ U A) :
    polygon v = mk (Path.concat v fun i => segPathRep _ _ (h i)) :=
  (concat_eq_polygon v _ fun i => (direct_eq (h i)).symm).symm
lemma polygon_congr {v w : Fin (n + 1) → U A} (h : v = w) :
    (polygon v).cast (congrFun h.symm 0) (congrFun h.symm _) = polygon w := by
  subst v; simp
public inductive Link (V : U A → Prop) (E : U A → U A → Prop) {x : U A} :
    ℕ → {y : U A} → πpath x y → Prop where
| refl : Link V E 0 (.refl x)
| step {n : ℕ} {y z : U A} {p : πpath x y} (hp : Link V E n p)
    (hy : 0 < n → V y) (e : E y z) :
    Link V E (n + 1) (p.trans (direct y z))
namespace Link
variable {V : U A → Prop} {E : U A → U A → Prop}
lemma cast (hp : Link V E n p) {x' y' : U A} (hx : x' = x) (hy : y' = y) :
    Link V E n (p.cast hx hy) := by
  subst x' y'
  simpa using hp
lemma one (e : E x y) : Link V E 1 (direct x y) := by
  simpa only [refl_trans] using (refl (V := V)).step (by simp) e
lemma mono (hp : Link V E n p) {W : U A → Prop} {F : U A → U A → Prop}
    (hw : ∀ x, V x → W x) (hf : ∀ x y, E x y → F x y) :
    Link W F n p := by
  induction hp with
  | refl => exact .refl
  | step _ hy e ih => exact ih.step (fun hn => hw _ (hy hn)) (hf _ _ e)
lemma trans' (hp : Link V E n p) {q : πpath y z} (hq : Link V E m q)
    (hy : 0 < n → 0 < m → V y) : Link V E (n + m) (p.trans q) := by
  induction hq with
  | refl => simpa only [Nat.add_zero, trans_refl] using hp
  | @step m z _ _ hq hz e ih =>
    rw [← Nat.add_assoc, ← trans_assoc]
    have hy' : 0 < n → V y := fun hn => hy hn (Nat.zero_lt_succ _)
    refine (ih fun hn _ => hy' hn).step ?_ e
    intro hnm
    cases m with
    | zero =>
      cases hq
      exact hy' hnm
    | succ => exact hz (Nat.zero_lt_succ _)
lemma trans (hp : Link V E n p) {q : πpath y z} (hq : Link V E m q)
    (hy : V y) : Link V E (n + m) (p.trans q) := hp.trans' hq fun _ _ => hy
lemma symm (hp : Link V E n p) (h : ∀ x y, E x y → E y x) :
    Link V E n p.symm := by
  induction hp with
  | refl => exact .refl
  | step _ hy e ih =>
    rw [Nat.add_comm, πpath.symm_of_trans, direct_symm]
    exact (one (h _ _ e)).trans' ih fun _ => hy
lemma mono_length (hp : Link V E n p) (hnm : n ≤ m) (hy : V y) (e : E y y) :
    Link V E m p := by
  induction m, hnm using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih => simpa only [direct_refl, trans_refl] using ih.step (fun _ => hy) e
lemma short {R : ℝ} (hp : Link V (Edge R) n p) (hx : InCore R x) :
    Short R n p := by
  induction hp with
  | refl => exact .refl hx
  | step _ _ e ih => exact ih.step e
lemma of_polygon (v : Fin (n + 1) → U A)
    (hV : ∀ i, 0 < i.val → i.val < n → V (v i))
    (hE : ∀ i : Fin n, E (v i.castSucc) (v i.succ)) :
    Link V E n (polygon v) := by
  induction n with
  | zero => rw [polygon_zero]; exact .refl
  | succ n ih =>
    rw [polygon_succ]
    exact step
      (ih _ (fun i hi hi' => hV i.castSucc hi (Nat.lt_succ_of_lt hi'))
        (fun i => hE i.castSucc))
      (fun hn => hV (Fin.last n).castSucc hn (Nat.lt_succ_self n))
      (hE (Fin.last n))
lemma polygon (hp : Link V E n p) :
    ∃ (v : Fin (n + 1) → U A) (hx : x = v 0) (hy : y = v (Fin.last n)),
      (polygon v).cast hx hy = p ∧
      (∀ i, 0 < i.val → i.val < n → V (v i)) ∧
      ∀ i : Fin n, E (v i.castSucc) (v i.succ) := by
  induction hp with
  | refl =>
    refine ⟨fun _ => x, rfl, rfl, ?_, by simp, Fin.elim0⟩
    simp [polygon_zero]
  | @step n y z p _ hy e ih =>
    obtain ⟨v, rfl, rfl, rfl, hv, hE⟩ := ih
    let w : Fin (n + 2) → U A := Fin.snoc v z
    have hc (i) : w i.castSucc = v i := Fin.snoc_castSucc ..
    have hl : w (Fin.last _) = z := Fin.snoc_last ..
    have eqn : w ∘ Fin.castSucc = v := funext hc
    refine ⟨w, (hc 0).symm, hl.symm, ?_, ?_, ?_⟩
    · erw [polygon_succ, πpath.cast_trans _ _ _ (hc (Fin.last n)).symm, direct_cast,
        polygon_congr eqn, cast_rfl_rfl]
    · refine Fin.lastCases (by simp) ?_
      intro i hi hi'
      rw [hc]
      by_cases h : i.val < n
      · exact hv i hi h
      · have he : i = Fin.last n := Fin.ext (show i.val = n by omega)
        subst i
        exact hy hi
    · refine Fin.lastCases ?_ ?_
      · change E _ (w (Fin.last _))
        rwa [hc, hl]
      · intro i
        change E _ (w i.succ.castSucc)
        rw [hc, hc]
        exact hE i
end Link
lemma Short.link {R : ℝ} (hp : Short R n p) :
    Link (InCore R) (Edge R) n p := by
  induction hp with
  | refl => exact .refl
  | step _ e ih => exact ih.step (fun _ => e.source) e
section
variable {X : Type*} [TopologicalSpace X] {a : X}
variable {L : Finset (πpath a a)} {p q : πpath a a}
open Classical in
public def words (L : Finset (πpath a a)) : ℕ → Finset (πpath a a)
| 0 => {refl a}
| n + 1 => (words L n ×ˢ L).image (fun t => t.1.trans t.2)
@[simp] lemma mem_words_zero : p ∈ words L 0 ↔ p = refl a := by simp [words]
lemma mem_words_succ :
    p ∈ words L (n + 1) ↔ ∃ r ∈ words L n, ∃ q ∈ L, r.trans q = p := by
  simp [words, and_assoc]
lemma words_step (hp : p ∈ words L n) (hq : q ∈ L) :
    p.trans q ∈ words L (n + 1) :=
  mem_words_succ.mpr ⟨p, hp, q, hq, rfl⟩
@[simp] lemma words_one (L : Finset (πpath a a)) : words L 1 = L := by
  ext; simp [mem_words_succ]
lemma words_induction {P : ℕ → πpath a a → Prop}
    (h₀ : P 0 (refl a))
    (hstep : ∀ n p, P n p → ∀ q ∈ L, P (n + 1) (p.trans q))
    {n p} (hp : p ∈ words L n) : P n p := by
  induction n generalizing p with
  | zero => rw [mem_words_zero.mp hp]; exact h₀
  | succ n ih =>
    obtain ⟨r, hr, q, hq, rfl⟩ := mem_words_succ.mp hp
    exact hstep n r (ih hr) q hq
lemma words_trans (hp : p ∈ words L n) (hq : q ∈ words L m) :
    p.trans q ∈ words L (n + m) := by
  refine words_induction (P := fun m q => p.trans q ∈ words L (n + m)) ?_ ?_ hq
  · simpa
  · intro m q h r hr
    rw [← trans_assoc, ← Nat.add_assoc]
    exact words_step h hr
lemma words_symm (hL : ∀ p ∈ L, p.symm ∈ L) (hp : p ∈ words L n) :
    p.symm ∈ words L n := by
  refine words_induction (P := fun n p => p.symm ∈ words L n) (by simp) ?_ hp
  intro n p h q hq
  rw [πpath.symm_of_trans, Nat.add_comm]
  exact words_trans (by rw [words_one]; exact hL q hq) h
lemma card_words (L : Finset (πpath a a)) (n : ℕ) :
    (words L n).card ≤ L.card ^ n := by
  classical
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_succ]
    gcongr
end
section
variable {X : Type*} [TopologicalSpace X] {b x y z : X}
variable (j : ∀ x, πpath b x)
public def rebase (p : πpath x y) : πpath b b :=
  (j x).trans (p.trans (j y).symm)
@[simp] lemma rebase_refl (x : X) : rebase j (refl x) = refl b := by simp [rebase]
lemma rebase_trans (p : πpath x y) (q : πpath y z) :
    rebase j (p.trans q) = (rebase j p).trans (rebase j q) := by
  simp [rebase]
lemma rebase_symm (p : πpath x y) :
    rebase j p.symm = (rebase j p).symm := by simp [rebase]
lemma rebase_through (p : πpath x y) :
    (j x).symm.trans ((rebase j p).trans (j y)) = p := by simp [rebase]
lemma rebase_injective : Function.Injective (rebase (x := x) (y := y) j) := by
  intro p q h
  rw [← rebase_through j p, ← rebase_through j q, h]
end
lemma Link.rebase_words {V : U A → Prop} {E : U A → U A → Prop} {b : U A}
    (hp : Link V E n p) (j : ∀ x, πpath b x) {L : Finset (πpath b b)}
    (h : ∀ x y, E x y → rebase j (direct x y) ∈ L) :
    rebase j p ∈ words L n := by
  induction hp with
  | refl => simp
  | step _ _ e ih =>
    rw [rebase_trans]
    exact words_step ih (h _ _ e)
public def GridPoint (D H : ℕ) (z : ℂ) : Prop :=
  ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧ z = (↑u + ↑v * Complex.I) / ↑D
public def Vertex (R : ℝ) (b x : U A) : Prop :=
  x = b ∨ GridPoint ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊ x
public structure Carrier (R : ℝ) (b : U A) where
  geometry : Geometry A R
  base : InCore R b
  letters : Finset (πpath b b)
  card_letters : (letters.card : ℝ) ≤ R ^ 2000
  letter_grid {p : πpath b b} : p ∈ letters → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ p
  symm_mem {p : πpath b b} : p ∈ letters → p.symm ∈ letters
  spoke : ∀ y, πpath b y
  spoke_grid {y : U A} : InCore R y → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ (spoke y)
  spoke_base : spoke b = .refl b
  edge {S : ℝ} {x y : U A} : Edge S x y → rebase spoke (direct x y) ∈ letters
public class CarrierClaim : Prop where
  carrier {A : Finset ℂ} {R : ℝ} {b : U A} :
    Geometry A R → InCore R b → Nonempty (Carrier R b)
variable {R S : ℝ}
namespace Carrier
variable {b : U A} (C : Carrier R b)
lemma letter_short {p : πpath b b} (hp : p ∈ C.letters) :
    Short R ⌈R ^ 30⌉₊ p :=
  (C.letter_grid hp).short C.base
lemma spoke_short (hy : InCore R y) :
    Short R ⌈R ^ 30⌉₊ (C.spoke y) :=
  (C.spoke_grid hy).short C.base
lemma refl_mem : refl b ∈ C.letters := by
  simpa using C.edge (Edge.refl C.base)
@[simp] lemma rebase_loop (p : πpath b b) : rebase C.spoke p = p := by
  simp [rebase, C.spoke_base]
lemma rebase_short (hp : Short S n p) :
    rebase C.spoke p ∈ words C.letters n :=
  hp.link.rebase_words C.spoke fun _ _ => C.edge
lemma loop_short {p : πpath b b} (hp : Short S n p) :
    p ∈ words C.letters n := by
  simpa using C.rebase_short hp
lemma word_exists (p : πpath b b) : ∃ n, p ∈ words C.letters n := by
  obtain ⟨S, _, n, h⟩ := exists_short p
  exact ⟨n, C.loop_short h⟩
lemma word_short {p : πpath b b} (hp : p ∈ words C.letters n) :
    Short R (n * ⌈R ^ 30⌉₊) p := by
  refine words_induction (P := fun n => Short R (n * ⌈R ^ 30⌉₊)) ?_ ?_ hp
  · rw [zero_mul]; exact .refl C.base
  · intro n p h q hq
    rw [Nat.succ_mul]
    exact h.trans (C.letter_short hq)
include C
lemma shrink (hp : Short S n p) (hx : InCore R x) (hy : InCore R y) :
    Short R ((n + 2) * ⌈R ^ 30⌉₊) p := by
  have h := C.word_short (C.rebase_short hp)
  rw [← rebase_through C.spoke p, Nat.succ_mul, Nat.succ_mul, Nat.add_comm]
  exact (C.spoke_short hx).symm.trans (h.trans (C.spoke_short hy))
lemma finite_count {s : Set (πpath x y)}
    (hs : ∀ p ∈ s, ∃ S, Short S n p) :
    s.Finite ∧ (s.ncard : ℝ) ≤ (R ^ 2000) ^ n := by
  have hm : MapsTo (rebase C.spoke) s (words C.letters n) := by
    intro p hp
    obtain ⟨S, h⟩ := hs p hp
    exact C.rebase_short h
  have hi := (rebase_injective C.spoke).injOn (s := s)
  have ht := (words C.letters n).finite_toSet
  refine ⟨ht.of_injOn hm hi, ?_⟩
  have h : s.ncard ≤ (words C.letters n).card := by
    simpa using Set.ncard_le_ncard_of_injOn _ (fun _ hx => hm hx) hi ht
  have h' := h.trans (card_words _ _)
  exact (Nat.cast_le.mpr h').trans (by
    rw [Nat.cast_pow]
    gcongr
    exact C.card_letters)
end Carrier
lemma Geometry.core_nonempty (h : Geometry A R) : (core A R).Nonempty := by
  have he : ‖(R : ℂ)‖ = R := by simp [abs_of_pos h.pos]
  have hd : ∀ a ∈ A, 1 / R ≤ dist (R : ℂ) a := by
    intro a ha
    rw [dist_eq_norm]
    linarith [norm_le_norm_sub_add (R : ℂ) a, h.norm_le ha, h.large,
      one_div_le_one_div_of_le one_pos h.one_le]
  exact ⟨⟨_, mem_U_of_separated h.pos hd⟩, he.le, fun {_} => hd _⟩
section
variable [CarrierClaim]
lemma Short.shrink (hp : Short S n p) (h : Geometry A R) (hx : InCore R x)
    (hy : InCore R y) : Short R ((n + 2) * ⌈R ^ 30⌉₊) p :=
  let ⟨C⟩ := CarrierClaim.carrier h hx
  C.shrink hp hx hy
lemma exists_short_core (h : Geometry A R) (hx : InCore R x) (hy : InCore R y)
    (p : πpath x y) : ∃ n, Short R n p := by
  obtain ⟨_, _, _, hp⟩ := exists_short p
  exact ⟨_, hp.shrink h hx hy⟩
lemma exists_path_short (h : Geometry A R) (hx : InCore R x) (hy : InCore R y) :
    ∃ p : πpath x y, Short R ⌈R ^ 30⌉₊ p :=
  let ⟨C⟩ := CarrierClaim.carrier h hx
  ⟨_, C.spoke_short hy⟩
lemma finite_short (S : ℝ) (x y : U A) (n : ℕ) :
    {p : πpath x y | Short S n p}.Finite := by
  obtain ⟨_, h, hx⟩ := ((eventually_geometry A).and (eventually_inCore x)).exists
  obtain ⟨C⟩ := CarrierClaim.carrier h hx
  exact (C.finite_count (n := n) (fun _ hp => ⟨S, hp⟩)).1
lemma ncard_short (h : Geometry A R) (S : ℝ) (x y : U A) (n : ℕ) :
    ({p : πpath x y | Short S n p}.ncard : ℝ) ≤ (R ^ 2000) ^ n := by
  obtain ⟨b, hb⟩ := h.core_nonempty
  obtain ⟨C⟩ := CarrierClaim.carrier h hb
  exact (C.finite_count (n := n) (fun _ hp => ⟨S, hp⟩)).2
lemma card_le_of_short (h : Geometry A R) {s : Finset (πpath x y)}
    (hs : ∀ p ∈ s, Short S n p) : (s.card : ℝ) ≤ (R ^ 2000) ^ n := by
  obtain ⟨b, hb⟩ := h.core_nonempty
  obtain ⟨C⟩ := CarrierClaim.carrier h hb
  simpa using (C.finite_count (s := ↑s) fun p hp => ⟨_, hs p hp⟩).2
end
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.M.RHRadial ===
section
section
noncomputable section
open Filter Asymptotics Set
open scoped Topology
namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH
open Curves
variable {E : Type*} [NormedAddCommGroup E]
public def Moderate (f : ℂ → E) (a : ℂ) : Prop :=
  ∃ n : ℕ, f =O[𝓝[≠] a] (fun z => (z - a)⁻¹ ^ n)
variable {a : ℂ}
namespace Moderate
variable {f g : ℂ → E}
theorem congr (hf : Moderate f a) (e : f =ᶠ[𝓝[≠] a] g) : Moderate g a :=
  hf.imp fun _ h => h.congr' e .rfl
theorem of_isBigO {F : Type*} [NormedAddCommGroup F] {k : ℂ → F}
    (hf : Moderate f a) (h : k =O[𝓝[≠] a] f) : Moderate k a :=
  hf.imp fun _ => h.trans
theorem of_continuousAt (h : ContinuousAt f a) : Moderate f a :=
  ⟨0, by simpa using (h.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ⟩
protected theorem const (y : E) : Moderate (fun _ => y) a := of_continuousAt continuousAt_const
theorem eventually (hf : Moderate f a) :
    ∀ᶠ n : ℕ in atTop, f =O[𝓝[≠] a] (fun z => (z - a)⁻¹ ^ n) := by
  obtain ⟨m, hm⟩ := hf
  filter_upwards [eventually_ge_atTop m] with n hn
  refine hm.trans (.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a zero_lt_one)] with z hz hz'
  have hp : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hl := (mem_ball_iff_norm.mp hz').le
  rw [one_mul, norm_pow, norm_pow, norm_inv]
  exact pow_le_pow_right₀ ((one_le_inv₀ hp).mpr hl) hn
theorem add (hf : Moderate f a) (hg : Moderate g a) :
    Moderate (fun z => f z + g z) a := by
  obtain ⟨n, hn, hn'⟩ := (hf.eventually.and hg.eventually).exists
  exact ⟨n, hn.add hn'⟩
theorem neg (hf : Moderate f a) : Moderate (fun z => -f z) a :=
  hf.imp fun _ h => h.neg_left
theorem mul {F : Type*} [NormedRing F] {u v : ℂ → F}
    (hu : Moderate u a) (hv : Moderate v a) : Moderate (fun z => u z * v z) a := by
  obtain ⟨m, hm⟩ := hu
  obtain ⟨n, hn⟩ := hv
  exact ⟨m + n, by simpa only [pow_add] using hm.mul hn⟩
theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℂ → E}
    (h : ∀ i ∈ s, Moderate (u i) a) : Moderate (fun z => ∑ i ∈ s, u i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
end Moderate
lemma power_bound [NormedSpace ℝ E] {f : ℝ → E} {K R C : ℝ} {n : ℕ}
    (h : ∀ t, R ≤ t → ∃ d, HasDerivAt f d t ∧ t * ‖d‖ ≤ K * ‖f t‖)
    (hR : 0 < R) (hC : 0 < C) (h0 : ‖f R‖ ≤ C * R ^ n) (hn : K < n) :
    ∀ u, R ≤ u → ‖f u‖ ≤ C * u ^ n := by
  intro u hu
  have d (t : ℝ) (ht : R ≤ t) : HasDerivAt f (deriv f t) t := by
    obtain ⟨y, hy, -⟩ := h t ht
    rw [hy.deriv]
    exact hy
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (fun t ht => (d t ht.1).continuousAt.continuousWithinAt)
    (f' := deriv f)
    (fun t ht => (d t ht.1).hasDerivWithinAt)
    (B := fun t => C * t ^ n) (B' := fun t => C * (n * t ^ (n - 1))) h0
    (fun t => (hasDerivAt_pow n t).const_mul C) ?_
    (right_mem_Icc.mpr hu)
  intro t ht he
  have hp := hR.trans_le ht.1
  obtain ⟨y, hy, hy'⟩ := h t ht.1
  rw [hy.deriv, ← mul_lt_mul_iff_right₀ hp]
  apply hy'.trans_lt
  rw [he]
  apply (mul_lt_mul_of_pos_right hn (mul_pos hC (pow_pos hp n))).trans_eq
  cases n with
  | zero => simp
  | succ n => rw [pow_succ, Nat.add_sub_cancel]; ring
variable {S : Finset ℂ} {x : U S}
open Path.Homotopic.Quotient Metric in
lemma continue_on_convex [NormedSpace ℝ E] {s : Set E} {y : E → U S} {u : E}
    (hs : Convex ℝ s) (ho : IsOpen s) (hy : ContinuousOn y s)
    (hu : u ∈ s) (p : πpath x (y u)) :
    ∃ q : ∀ t, πpath x (y t), q u = p ∧
      ∀ t ∈ s, ∀ᶠ t' in 𝓝 t, q t' = (q t).trans (direct (y t) (y t')) := by
  classical
  let Y : C(s, U S) := ⟨fun t => y t, hy.domRestrict⟩
  let path (t t' : s) := segPath t t' (hs.segment_subset t.prop t'.prop)
  let q (t : E) : πpath x (y t) := if ht : t ∈ s then
    p.trans ((path ⟨u, hu⟩ ⟨t, ht⟩).map Y) else direct x _
  refine ⟨q, ?_, fun t ht => ?_⟩
  · simp [q, hu, path]
    exact trans_refl p
  obtain ⟨r, hr, hr'⟩ := isOpen_iff.mp (isOpen_U S) _ (y t).prop
  have h := (continuous_subtype_val.continuousAt.comp
    (hy.continuousAt (ho.mem_nhds ht))).preimage_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ho.mem_nhds ht, ball_mem_nhds t hδ] with t' ht' ht'δ
  have e : (path ⟨t, ht⟩ ⟨t', ht'⟩).map Y = direct (y t) (y t') := by
    dsimp only [path]
    rw [segPath, ← mk_map]
    refine eq_direct (convex_ball ..) hr' fun b => ?_
    exact hδ' ((convex_ball ..).segment_subset (mem_ball_self hδ) ht'δ
      (segPathRep_mem (x := (⟨t, ht⟩ : s)) (y := ⟨t', ht'⟩) _ b))
  dsimp only [q]
  rw [dif_pos ht, dif_pos ht', ← e, trans_assoc, ← πpath.map_trans]
  congr 2
  exact πpath.allEq_of_convex hs _ _
variable {y : ℂ → U S} {f : ∀ z, πpath x (y z) → E}
lemma compact_branch_bound {s : Set ℂ} (hs : IsCompact s)
    (h : ∀ z ∈ s, ∃ p : πpath x (y z),
      ContinuousAt (fun w => f w (p.trans (direct (y z) (y w)))) z) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ s, ∃ p, ‖f z p‖ ≤ M := by
  refine hs.induction_on (p := fun t => ∃ M : ℝ, 0 < M ∧ ∀ z ∈ t, ∃ p, ‖f z p‖ ≤ M)
    ⟨1, zero_lt_one, by simp⟩ ?_ ?_ ?_
  · rintro u v huv ⟨M, hM, hb⟩
    exact ⟨M, hM, fun z hz => hb z (huv hz)⟩
  · rintro u v ⟨M, hM, hu⟩ ⟨N, _, hv⟩
    refine ⟨max M N, lt_max_of_lt_left hM, ?_⟩
    rintro z (hz|hz)
    · exact (hu z hz).imp fun _ => le_max_of_le_left
    exact (hv z hz).imp fun _ => le_max_of_le_right
  · intro z hz
    obtain ⟨p, hp⟩ := h z hz
    obtain ⟨M, hM⟩ := exists_gt ‖f z (p.trans (direct (y z) (y z)))‖
    exact ⟨_, hp.norm.continuousWithinAt.preimage_mem_nhdsWithin (gt_mem_nhds hM),
      M, (norm_nonneg _).trans_lt hM, fun _ hw => ⟨_, le_of_lt hw⟩⟩
open Metric
variable [NormedSpace ℂ E]
theorem moderate_branch {K : ℝ}
    (h : ∀ᶠ z in 𝓝[≠] a, ContinuousAt y z ∧ ∀ p : πpath x (y z), ∃ d,
      HasDerivAt (fun w => f w (p.trans (direct (y z) (y w)))) d z ∧
      ‖z - a‖ * ‖d‖ ≤ K * ‖f z p‖) :
    ∃ p : ∀ z, πpath x (y z), Moderate (fun z => f z (p z)) a := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨n, hn⟩ := exists_nat_gt K
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp h
  have hrp := inv_pos.mpr hr
  obtain ⟨R, hR⟩ := exists_gt r⁻¹
  have hRp := hrp.trans hR
  have hδ := inv_pos.mpr hRp
  obtain ⟨M, hM, hM'⟩ := compact_branch_bound (f := f) (isCompact_sphere a R⁻¹) (by
    intro z hz
    have hz' : z ∈ ball a r ∩ {a}ᶜ := by
      rw [mem_sphere] at hz
      refine ⟨?_, dist_pos.mp (hδ.trans_eq hz.symm)⟩
      rwa [mem_ball, hz, inv_lt_comm₀ hRp hr]
    obtain ⟨d, hd, -⟩ := (hr' hz').2 (direct x _)
    exact ⟨_, hd.continuousAt⟩)
  let C := M / R ^ n
  have hC : 0 < C := div_pos hM (pow_pos hRp n)
  have hC' : C * R ^ n = M := div_mul_cancel₀ M (pow_pos hRp n).ne'
  suffices bound : ∀ z ∈ ball a R⁻¹ ∩ {a}ᶜ, ∃ p, ‖f z p‖ ≤ C * ‖z - a‖⁻¹ ^ n by
    let : ∀ z, Nonempty (πpath x (y z)) := fun _ => ⟨direct _ _⟩
    choose! p hp using bound
    refine ⟨p, n, .of_bound C (Metric.mem_nhdsWithin_iff.mpr ⟨_, hδ, fun z hz => ?_⟩)⟩
    simpa only [Set.mem_ofPred_eq, norm_pow, norm_inv] using hp z hz
  intro z hz
  let u := ‖z - a‖⁻¹
  have hz' : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  have hu : R ≤ u := ((lt_inv_comm₀ hRp hz').mpr (mem_ball_iff_norm.mp hz.1)).le
  let v := u • (z - a)
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (hRp.le.trans hu)]
    exact inv_mul_cancel₀ hz'.ne'
  let w (t : ℝ) := a + t⁻¹ • v
  have hwu : w u = z := by
    dsimp only [w, v]
    rw [inv_smul_smul₀ (hRp.trans_le hu).ne', add_sub_cancel]
  have rad {t : ℝ} (ht : 0 < t) : ‖w t - a‖ = t⁻¹ := by
    dsimp only [w]
    rw [add_sub_cancel_left, norm_smul, hv, mul_one]
    exact Real.norm_of_nonneg (inv_pos.mpr ht).le
  have der {t : ℝ} (ht : 0 < t) :
      HasDerivAt w ((-(t ^ 2)⁻¹) • v) t :=
    ((hasDerivAt_inv ht.ne').smul_const v).const_add a
  have disk {t : ℝ} (ht : r⁻¹ < t) : w t ∈ ball a r ∩ {a}ᶜ := by
    have ht' := hrp.trans ht
    constructor
    · rwa [mem_ball_iff_norm, rad ht', inv_lt_comm₀ ht' hr]
    exact dist_pos.mp (by rw [dist_eq_norm, rad ht']; exact inv_pos.mpr ht')
  have sphereR : w R ∈ sphere a R⁻¹ := mem_sphere_iff_norm.mpr (rad hRp)
  obtain ⟨p, hp⟩ := hM' _ sphereR
  have cont : ContinuousOn (fun t => y (w t)) (Ioi r⁻¹) :=
    fun _ ht => ((hr' (disk ht)).1.comp (der (hrp.trans ht)).continuousAt).continuousWithinAt
  obtain ⟨q, hqR, hq⟩ := continue_on_convex (convex_Ioi _) isOpen_Ioi cont hR p
  suffices ∃ p, ‖f (w u) p‖ ≤ C * u ^ n by rwa [hwu] at this
  refine ⟨q u, power_bound (f := fun t => f (w t) (q t)) ?_ hRp hC
    (by rwa [hqR, hC']) hn _ hu⟩
  intro t ht
  have ht1 := hR.trans_le ht
  have ht0 := hrp.trans ht1
  obtain ⟨d, hd, hd'⟩ := (hr' (disk ht1)).2 (q t)
  refine ⟨_, (hd.scomp _ (der ht0)).congr_of_eventuallyEq ?_, ?_⟩
  · exact (hq _ ht1).mono fun t' ht' => congrArg (f (w t')) ht'
  rw [norm_smul, norm_smul, hv, mul_one, norm_neg, norm_inv, Real.norm_of_nonneg (sq_nonneg t),
    ← mul_assoc, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
  rwa [rad ht0] at hd'
end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.Space ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves
open Matrix
open Path.Homotopic.Quotient
open Polynomial in
public structure Base where
  line : Line ℚ
  sep : line.d.Separable
  shape : ∃ Q : ℤ[X], Q.coeff 0 = 1 ∧ line.d = X * Q.map (algebraMap ℤ ℚ)
  card : 2 ≤ (line.poles (algebraMap ℚ ℂ)).card
  a : ℚ
  pos : 0 < a
  small : 10 * a ≤ 1
  clear : ∀ z ∈ line.poles (algebraMap ℚ ℂ), z ≠ 0 → 10 * (a:ℝ) < ‖z‖
namespace Base
variable (B : Base)
public abbrev poles : Finset ℂ := B.line.poles (algebraMap ℚ ℂ)
public abbrev plane : Set ℂ := U B.poles
lemma pos_real : 0 < (B.a:ℝ) := by exact_mod_cast B.pos
lemma norm_a : ‖(B.a:ℂ)‖ = (B.a:ℝ) := by
  simp [abs_of_pos B.pos_real]
lemma zero_mem : (0:ℂ) ∈ B.poles := by
  obtain ⟨Q, -, hd⟩ := B.shape
  rw [poles, B.line.mem_poles, hd, Polynomial.eval₂_mul, Polynomial.eval₂_X, zero_mul]
lemma ne_zero (z : B.plane) : (z:ℂ) ≠ 0 :=
  fun h => z.prop (h.symm ▸ B.zero_mem)
lemma mem_plane {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ 10 * (B.a:ℝ)) :
    z ∈ B.plane :=
  fun h => (B.clear z h hz).not_ge hz'
public abbrev anchor : B.plane :=
  ⟨B.a, B.mem_plane (by exact_mod_cast B.pos.ne') (by rw [B.norm_a]; linarith [B.pos_real])⟩
public abbrev Loop := πpath B.anchor B.anchor
public def InCusp {x y : B.plane} (p : Path x y) : Prop :=
  ∀ t, ‖(p t : ℂ)‖ < 2 * (B.a:ℝ)
end Base
public structure FlatData (T F : Type) [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    extends Base where
  M : toBase.Loop → GL (F ⊕ T) ℤ
  R : F ⊕ T → ℤ
  W : F → ℂ
variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
namespace FlatData
variable (C : FlatData T F)
public abbrev MC (p : C.Loop) : GL (F ⊕ T) ℂ :=
  GeneralLinearGroup.map (algebraMap ℤ ℂ) (C.M p)
public def readRow (p : C.Loop) : F ⊕ T → ℤ := C.R ᵥ* (C.M p)⁻¹.val
public def readC (p : C.Loop) : F ⊕ T → ℂ := fun i => ↑(C.readRow p i)
public def writeCol (p : C.Loop) : F → ℂ :=
  (C.MC p).val.toBlocks₁₁ *ᵥ C.W
end FlatData
public def PSDenom (s : PowerSeries ℚ) : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∀ j, IsIntegral ℤ ((d:ℚ) * PowerSeries.coeff j s)
public structure Core (T F : Type) [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    extends FlatData T F where
  reader_ne : ∃ i : F, R (.inl i) ≠ 0
  reader_span : Submodule.span ℂ (Set.range toFlatData.readC) = ⊤
  writer_span : Submodule.span ℂ (Set.range toFlatData.writeCol) = ⊤
  P : GL T ℂ
  A : {x : toFlatData.plane} → πpath toFlatData.anchor x → GL (F ⊕ T) ℂ
  A_mon (p : toFlatData.Loop) {x} (q : πpath toFlatData.anchor x) :
    A (p.trans q) = A q * toFlatData.MC p
  A₂₁ {x} (p : πpath toFlatData.anchor x) : (A p).val.toBlocks₂₁ = 0
  A₂₂ {x} (p : πpath toFlatData.anchor x) : (A p).val.toBlocks₂₂ = P.val
  A_analytic {x} (p : πpath toFlatData.anchor x) (i j) :
    AnalyticAt ℂ (fun y => (A (p.trans (direct x (toU _ y)))).val i j) (x : ℂ)
  rd : F ⊕ T → PowerSeries ℚ
  wd : F → PowerSeries ℚ
  rd_denom (i) : PSDenom (rd i)
  wd_denom (i) : PSDenom (wd i)
  matches_cusp : ∃ δ : ℝ, 0 < δ ∧
    ∀ (x : toFlatData.plane), ‖(x:ℂ)‖ < δ →
    ∀ p : Path toFlatData.anchor x, toFlatData.InCusp p →
      (∀ i, HasSum (fun j => ((PowerSeries.coeff j (rd i):ℚ) : ℂ) * (x:ℂ)^j)
        (((fun i => (R i : ℂ)) ᵥ* (A (mk p))⁻¹.val) i)) ∧
      (∀ i, HasSum (fun j => ((PowerSeries.coeff j (wd i):ℚ) : ℂ) * (x:ℂ)^j)
        (((A (mk p)).val.toBlocks₁₁ *ᵥ W) i))
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Liouville ===
section
section
noncomputable section
open Bornology Filter Asymptotics Polynomial
namespace Differentiable
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]
theorem exists_sum_of_isBigO_pow {f : ℂ → E} {n : ℕ} (h : Differentiable ℂ f)
    (hb : f =O[cobounded ℂ] (· ^ n)) :
    ∃ c : ℕ → E, ∀ z, f z = ∑ i ∈ Finset.range (n + 1), z ^ i • c i := by
  induction n generalizing f with
  | zero =>
    rw [Metric.cobounded_eq_cocompact] at hb
    obtain ⟨C, hC⟩ := hb.bound
    simp only [pow_zero, norm_one, mul_one] at hC
    obtain ⟨s, hs, ho⟩ := mem_cocompact.mp hC
    obtain ⟨D, hD⟩ := hs.exists_bound_of_continuousOn h.continuous.continuousOn
    have b : Bornology.IsBounded (Set.range f) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨max C D, ?_⟩
      rintro _ ⟨z, rfl⟩
      by_cases hz : z ∈ s
      · exact le_max_of_le_right (hD z hz)
      exact le_max_of_le_left (ho hz)
    exact ⟨fun _ => f 0, fun z => by simpa using h.apply_eq_apply_of_bounded b z 0⟩
  | succ n ih =>
    have d : Differentiable ℂ (dslope f 0) := by
      rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
      exact h.differentiableOn
    have b : dslope f 0 =O[cobounded ℂ] (· ^ n) := by
      obtain ⟨C, hC⟩ := hb.bound
      refine isBigO_iff.mpr ⟨C + ‖f 0‖, ?_⟩
      filter_upwards [hC, tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z hz h1
      replace h1 : 1 ≤ ‖z‖ := h1
      rw [← mul_le_mul_iff_right₀ (zero_lt_one.trans_le h1), ← norm_smul]
      have e := sub_smul_dslope f 0 z
      rw [sub_zero] at e
      rw [e, mul_left_comm, ← norm_mul, ← pow_succ', add_mul]
      apply (norm_sub_le ..).trans
      refine add_le_add hz (le_mul_of_one_le_right (norm_nonneg _) ?_)
      rw [norm_pow]
      exact one_le_pow₀ h1
    obtain ⟨c, hc⟩ := ih d b
    refine ⟨(Nat.casesOn · (f 0) c), fun z => ?_⟩
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ', mul_smul, ← Finset.smul_sum, pow_zero, one_smul]
    change f z = z • (∑ i ∈ Finset.range (n + 1), z ^ i • c i) + f 0
    rw [← hc]
    exact (eq_add_of_sub_eq (by simpa using (sub_smul_dslope f 0 z).symm))
theorem exists_polynomial_of_isBigO {f : ℂ → ℂ} {n : ℕ} (h : Differentiable ℂ f)
    (hb : f =O[cobounded ℂ] (· ^ n)) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, f z = p.eval z := by
  obtain ⟨c, hc⟩ := h.exists_sum_of_isBigO_pow hb
  refine ⟨∑ i ∈ Finset.range (n + 1), monomial i (c i), ?_, fun z => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ (fun i hi =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  · simp only [hc, smul_eq_mul, eval_finsetSum, eval_monomial, mul_comm]
end Differentiable
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.M.RHPV ===
section
section
noncomputable section
open Polynomial Filter
open scoped Topology
namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH
open Curves
public structure Route (B : L.Base) where
  x : B.plane
  path : πpath B.anchor x
variable {B : L.Base}
namespace Route
public abbrev z (r : Route B) : ℂ := r.x
public abbrev base : Route B := ⟨_, .refl _⟩
public def near (r : Route B) (w : ℂ) : Route B :=
  ⟨toU _ w, r.path.trans (direct _ _)⟩
@[simp] lemma near_self (r : Route B) : r.near r.z = r := by
  rw [near, toU_coe r.x, direct_refl, Path.Homotopic.Quotient.trans_refl]
lemma eventually_z_near (r : Route B) : ∀ᶠ w in 𝓝 r.z, (r.near w).z = w :=
  eventually_coe_toU r.x
end Route
public abbrev evQ (z : ℂ) : ℚ[X] →+* ℂ := eval₂RingHom (algebraMap ℚ ℂ) z
lemma evQ_eq (z : ℂ) (p : ℚ[X]) : evQ z p = (p.map (algebraMap ℚ ℂ)).eval z :=
  (eval_map ..).symm
lemma pole_iff (z : ℂ) : z ∈ B.poles ↔ evQ z B.line.d = 0 :=
  B.line.mem_poles ..
lemma plane_iff (z : ℂ) : z ∈ B.plane ↔ evQ z B.line.d ≠ 0 :=
  not_congr (pole_iff z)
namespace Route
public abbrev ev (r : Route B) := evQ r.z
public abbrev d (r : Route B) := r.ev B.line.d
theorem d_ne (r : Route B) : r.d ≠ 0 :=
  (plane_iff _).mp r.x.prop
end Route
public def Single {E : Type*} (f : Route B → E) : Prop :=
  ∀ r s : Route B, r.z = s.z → f r = f s
public def HasD {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [ContinuousSMul ℂ E] (f f' : Route B → E) : Prop :=
  ∀ r : Route B, HasDerivAt (fun w => f (r.near w)) (f' r) r.z
namespace HasD
theorem eval (p : ℂ[X]) :
    HasD (B := B) (fun r => p.eval r.z) (fun r => (derivative p).eval r.z) :=
  fun r => (p.hasDerivAt _).congr_of_eventuallyEq
    (r.eventually_z_near.mono fun _ e => congrArg (p.eval ·) e)
theorem ev (p : ℚ[X]) :
    HasD (B := B) (fun r => r.ev p) (fun r => r.ev (derivative p)) :=
  fun r => (p.hasDerivAt_aeval _).congr_of_eventuallyEq
    (r.eventually_z_near.mono fun _ e => congrArg (fun z => evQ z p) e)
end HasD
public structure PV (S : Subalgebra ℚ (Route B → ℂ)) : Prop where
  poly (p : ℚ[X]) : (fun r => r.ev p) ∈ S
  rat : ∀ f ∈ S, f .base ∈ Set.range (algebraMap ℚ ℂ)
  diff : ∀ f ∈ S, ∃ g ∈ S, HasD f g
  growth : ∀ a ∈ B.poles, ∃ s : ℂ → Route B, (∀ᶠ z in 𝓝[≠] a, (s z).z = z) ∧
    ∀ f ∈ S, Moderate (fun z => f (s z)) a
  growthInv : ∃ s : ℂ → Route B, (∀ᶠ z in 𝓝[≠] (0 : ℂ), (s z).z = z⁻¹) ∧
    ∀ f ∈ S, Moderate (fun z => f (s z)) 0
namespace PV
variable {S : Subalgebra ℚ (Route B → ℂ)} (h : PV S)
include h
theorem rational {p : ℂ[X]} (hp : (fun r => p.eval r.z) ∈ S) :
    ∃ q : ℚ[X], q.map (algebraMap ℚ ℂ) = p := by
  have hd (n : ℕ) : (fun r => (derivative^[n] p).eval r.z) ∈ S := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      obtain ⟨g, hg, hg'⟩ := h.diff _ ih
      have e := funext fun r => (hg' r).unique (HasD.eval _ r)
      rw [e] at hg
      simpa only [Function.iterate_succ_apply'] using hg
  let b := algebraMap ℚ ℂ B.a
  have lift : taylor b p ∈ Polynomial.lifts (algebraMap ℚ ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [taylor_coeff]
    obtain ⟨c, hc⟩ := h.rat _ (hd n)
    change algebraMap ℚ ℂ c = (evalRingHom b) (derivative^[n] p) at hc
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, map_nsmul] at hc
    refine ⟨c / n.factorial, ?_⟩
    rw [map_div₀, hc, map_natCast, nsmul_eq_mul, mul_div_cancel_left₀]
    · rfl
    exact_mod_cast n.factorial_ne_zero
  obtain ⟨q, hq⟩ := (lifts_iff_set_range _).mp lift
  refine ⟨taylor (-B.a) q, ?_⟩
  rw [map_taylor, hq, taylor_taylor, map_neg, neg_add_cancel]
  simp
open Asymptotics Bornology
omit h in
private lemma pole_extend {a : ℂ} {d f : ℂ → ℂ}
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
theorem cleared {f : Route B → ℂ} (hf : f ∈ S) (hs : Single f) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℚ[X], ∀ r : Route B, r.ev q = r.d ^ n * f r := by
  let f0 (z : ℂ) := f ((Route.base (B := B)).near z)
  have f0_eq (r : Route B) : f0 r.z = f r := hs _ _ (coe_toU r.x.prop)
  let d (z : ℂ) := evQ z B.line.d
  have dd (z : ℂ) : DifferentiableAt ℂ d z :=
    (B.line.d.hasDerivAt_aeval z).differentiableAt
  let G (n : ℕ) (z : ℂ) := d z ^ n * f0 z
  have Gz (n) (r : Route B) : G n r.z = r.d ^ n * f r :=
    congrArg (_ * ·) (f0_eq r)
  have aux : ∀ᶠ n in atTop, ∀ a ∈ B.poles, DifferentiableAt ℂ (G n) a := by
    refine (eventually_all_finite B.poles.finite_toSet).mpr fun a ha => ?_
    obtain ⟨s, he, hm⟩ := h.growth a ha
    exact pole_extend (dd a) ((pole_iff _).mp ha)
      ((hm f hf).congr (he.mono fun z hz => ((f0_eq (s z)).symm.trans (congrArg f0 hz))))
  filter_upwards [aux] with n hn
  have hG : (fun r => G n r.z) ∈ S := by
    simp_rw [Gz]
    exact S.mul_mem (S.pow_mem (h.poly _) n) hf
  have ent : Differentiable ℂ (G n) := by
    intro z
    by_cases hz : z ∈ B.poles
    · exact hn z hz
    let r : Route B := ⟨⟨z, hz⟩, direct _ _⟩
    obtain ⟨_, _, h'⟩ := h.diff _ hG
    exact ((h' r).congr_of_eventuallyEq
      (r.eventually_z_near.mono fun _ e => congrArg (G n) e.symm)).differentiableAt
  obtain ⟨s, he, hm⟩ := h.growthInv
  have inv : Moderate (fun z => G n z⁻¹) 0 :=
    (hm _ hG).congr (he.mono fun _ e => congrArg (G n) e)
  obtain ⟨k, hk⟩ := inv
  have big : G n =O[cobounded ℂ] (· ^ k) := by
    simpa only [Function.comp_def, inv_inv, sub_zero] using
      hk.comp_tendsto tendsto_inv₀_cobounded'
  obtain ⟨p, -, hp⟩ := ent.exists_polynomial_of_isBigO big
  simp_rw [hp] at hG
  obtain ⟨q, hq⟩ := h.rational hG
  exact ⟨q, fun r => by rw [Route.ev, evQ_eq, hq, ← hp, Gz]⟩
end PV
open Asymptotics in
theorem Moderate.of_meromorphicAt {a : ℂ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (h : MeromorphicAt f a) : Moderate f a := by
  obtain ⟨n, hn⟩ := h
  have hb := ((hn.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {a}ᶜ))).isBigO_one ℂ)
  refine ⟨n, ((isBigO_refl (fun z => (z - a)⁻¹ ^ n) _).smul hb).congr' ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [inv_pow, inv_smul_smul₀ (pow_ne_zero _ (sub_ne_zero.mpr hz))]
  exact Eventually.of_forall fun _ => mul_one _
lemma meromorphic_evQ {a : ℂ} {f : ℂ → ℂ}
    (hf : MeromorphicAt f a) (p : ℚ[X]) :
    MeromorphicAt (fun z => evQ (f z) p) a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | monomial n c =>
    simp_rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp only [evQ, coe_eval₂RingHom, eval₂_C, eval₂_X]
    exact (MeromorphicAt.const _ _).mul (hf.pow _)
lemma ev_base (p : ℚ[X]) :
    (Route.base (B := B)).ev p = algebraMap ℚ ℂ (p.eval B.a) := by
  rw [← eval₂_at_apply]
  rfl
public def generated (s : Set (Route B → ℂ)) : Subalgebra ℚ (Route B → ℂ) :=
  Algebra.adjoin ℚ (insert (fun r => r.d⁻¹)
    ((Set.range fun p => fun r => r.ev p) ∪ s))
namespace generated
variable (s : Set (Route B → ℂ))
lemma mem {f : Route B → ℂ} (hf : f ∈ s) : f ∈ generated s :=
  Algebra.subset_adjoin (.inr (.inr hf))
lemma poly (p : ℚ[X]) : (fun r => r.ev p) ∈ generated s :=
  Algebra.subset_adjoin (.inr (.inl ⟨p, rfl⟩))
lemma denom : (fun r => r.d⁻¹) ∈ generated s :=
  Algebra.subset_adjoin (.inl rfl)
lemma rat (h : ∀ f ∈ s, f .base ∈ Set.range (algebraMap ℚ ℂ)) :
    ∀ f ∈ generated s, f .base ∈ Set.range (algebraMap ℚ ℂ) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨p, rfl⟩ | hf)
    · exact ⟨_, (map_inv₀ ..).trans (congrArg Inv.inv (ev_base _).symm)⟩
    · exact ⟨_, (ev_base _).symm⟩
    exact h f hf
  | algebraMap c => exact ⟨c, rfl⟩
  | add f g _ _ hf hg => exact (algebraMap ℚ ℂ).range.add_mem hf hg
  | mul f g _ _ hf hg => exact (algebraMap ℚ ℂ).range.mul_mem hf hg
lemma diff (h : ∀ f ∈ s, ∃ g ∈ generated s, HasD f g) :
    ∀ f ∈ generated s, ∃ g ∈ generated s, HasD f g := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨p, rfl⟩ | hf)
    · refine ⟨_, (generated s).mul_mem ((generated s).neg_mem
        (poly s (derivative B.line.d))) ((generated s).pow_mem (denom s) 2), fun r => ?_⟩
      have k := (HasD.ev B.line.d r).inv (r.near r.z).d_ne
      rw [r.near_self, div_eq_mul_inv, ← inv_pow] at k
      exact k
    · exact ⟨_, poly s _, HasD.ev _⟩
    exact h _ hf
  | algebraMap c =>
    exact ⟨0, (generated s).zero_mem, fun _ => hasDerivAt_const _ _⟩
  | add f g _ _ hf hg =>
    obtain ⟨_, hf', hf''⟩ := hf
    obtain ⟨_, hg', hg''⟩ := hg
    exact ⟨_, (generated s).add_mem hf' hg', fun r => (hf'' r).add (hg'' r)⟩
  | mul f g h1 h2 hf hg =>
    obtain ⟨_, hf', hf''⟩ := hf
    obtain ⟨_, hg', hg''⟩ := hg
    refine ⟨_, (generated s).add_mem ((generated s).mul_mem hf' h2)
      ((generated s).mul_mem h1 hg'), fun r => ?_⟩
    have k := (hf'' r).mul (hg'' r)
    rw [r.near_self] at k
    exact k
lemma growth {a : ℂ} {t : ℂ → Route B} (ht : MeromorphicAt (fun z => (t z).z) a)
    (h : ∀ f ∈ s, Moderate (fun z => f (t z)) a) :
    ∀ f ∈ generated s, Moderate (fun z => f (t z)) a := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨p, rfl⟩ | hf)
    · exact .of_meromorphicAt (meromorphic_evQ ht _).inv
    · exact .of_meromorphicAt (meromorphic_evQ ht _)
    exact h f hf
  | algebraMap c => exact .const _
  | add _ _ _ _ hf hg => exact hf.add hg
  | mul _ _ _ _ hf hg => exact hf.mul hg
end generated
lemma cofinite_plane (B : L.Base) : ∀ᶠ z in cofinite, z ∈ B.plane :=
  mem_cofinite.mpr (by simpa only [Set.ofPred_mem_eq, L.Base.plane, U, compl_compl]
    using B.poles.finite_toSet)
lemma simple_pole {a : ℂ} (ha : a ∈ B.poles) : evQ a (derivative B.line.d) ≠ 0 :=
  B.sep.aeval_derivative_ne_zero ((pole_iff _).mp ha)
lemma cofinite_evQ_ne {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ᶠ z in cofinite, evQ z p ≠ 0 :=
  mem_cofinite.mpr (by
    by_contra hinf
    exact Polynomial.map_ne_zero hp (eq_zero_of_infinite_isRoot
      (p.map (algebraMap ℚ ℂ)) ((show Set.Infinite _ from hinf).mono fun z hz =>
        (evQ_eq z p).symm.trans (not_not.mp hz))))
lemma eq_of_routes (B : L.Base) {p q : ℚ[X]} (h : ∀ r : Route B, r.ev p = r.ev q) :
    p = q := by
  by_contra he
  obtain ⟨z, hz, hz'⟩ := ((cofinite_plane B).and (cofinite_evQ_ne (sub_ne_zero.mpr he))).exists
  rw [map_sub] at hz'
  exact hz' (sub_eq_zero.mpr (h ⟨⟨z, hz⟩, direct _ _⟩))
public abbrev Route.evR (r : Route B) : B.line.R →+* ℂ :=
  (B.line.eval (algebraMap ℚ ℂ) r.z r.d_ne.isUnit).toRingHom
lemma Route.evR_poly (r : Route B) (p : ℚ[X]) :
    r.evR (algebraMap ℚ[X] B.line.R p) = r.ev p := by
  erw [evR, Sol.coe_toRingHom, Line.sol_poly, Line.eval_t]
  rfl
lemma meromorphic_evR {a : ℂ} {t : ℂ → Route B}
    (ht : MeromorphicAt (fun z => (t z).z) a) (p : B.line.R) :
    MeromorphicAt (fun z => (t z).evR p) a := by
  obtain ⟨n, q, h⟩ := IsLocalization.Away.surj B.line.d p
  refine ((meromorphic_evQ ht q).div ((meromorphic_evQ ht B.line.d).pow n)).congr
    (Eventually.of_forall fun z => ?_)
  have e := congrArg (t z).evR h
  rw [map_mul, map_pow, Route.evR_poly, Route.evR_poly] at e
  exact (div_eq_of_eq_mul (pow_ne_zero n (t z).d_ne) e.symm)
end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
end
end
end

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

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.Split ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open Function
variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
public def pullFiber (f : A →ₐ[L.R] T) {K : Type*} [CommRing K] {ι : k →+* K} {x : K}
    (p : T.Fiber ι x) : A.Fiber ι x :=
  ⟨pull f p.1, (z_pull ..).trans p.2⟩
@[simp]
theorem pullFiber_apply (f : A →ₐ[L.R] T) {K : Type*} [CommRing K]
    {ι : k →+* K} {x : K} (p : T.Fiber ι x) (a : A) :
    (pullFiber f p).1 a = p.1 (f a) := rfl
public def Splits {I : Type*} (f : I → A →ₐ[L.R] T) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] {ι : k →+* K} {x : K}
    (p : T.Fiber ι x), Bijective (fun i => pullFiber (f i) p)
public def SplitBy (A T : Cover L) : Prop :=
  ∃ f : Fin A.deg → A →ₐ[L.R] T, Splits f
public def Regular (T : Cover L) : Prop := T.SplitBy T ∧ T.deg ≠ 0
theorem Splits.splitBy {I : Type*} {f : I → A →ₐ[L.R] T} (h : Splits f)
    (hi : I ≃ Fin A.deg) : A.SplitBy T :=
  ⟨fun i => f (hi.symm i), fun p => (h p).comp hi.symm.bijective⟩
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Monodromy ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Set Function Filter Topology
variable {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)
public abbrev projC : C(A.Pt ι, U (L.poles ι)) := ⟨_, A.continuous_proj ι⟩
public def pathAction : PathAction (fun x : U (L.poles ι) => A.Fiber ι x) :=
  (Covering.action (A.isCoveringMap ι)).rename (A.projFiber ι)
public def pathActionIso :
    (Covering.action (A.isCoveringMap ι)).Iso (A.pathAction ι) :=
  (Covering.action (A.isCoveringMap ι)).renameIso (A.projFiber ι)
variable {ι} {x y w : U (L.poles ι)}
public def monodromy (γ : πpath x y) : A.Fiber ι x ≃ A.Fiber ι y :=
  (A.pathAction ι).act γ
@[simp] theorem monodromy_trans (γ : πpath x y) (δ : πpath y w) (a : A.Fiber ι x) :
    A.monodromy (γ.trans δ) a = A.monodromy δ (A.monodromy γ a) :=
  (A.pathAction ι).act_trans γ δ a
@[simp] theorem monodromy_refl (x : U (L.poles ι)) :
    A.monodromy (.refl x) = .refl _ :=
  (A.pathAction ι).act_refl x
@[simp] theorem monodromy_symm (γ : πpath x y) :
    A.monodromy γ.symm = (A.monodromy γ).symm :=
  (A.pathAction ι).act_symm γ
theorem proj_eq (a : A.Fiber ι x) : A.proj ι a.val = x :=
  Subtype.ext a.property
theorem monodromy_eq_iff (γ : πpath x y) (a : A.Fiber ι x) (b : A.Fiber ι y) :
    A.monodromy γ a = b ↔ ∃ Γ : πpath a.val b.val,
      Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b) := by
  rw [← (A.projFiber ι y).symm.injective.eq_iff]
  exact Covering.monodromy_eq_iff (A.isCoveringMap ι) _
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)
public def lift (γ : πpath x y) (a : A.Fiber ι x) :
    πpath a.val (A.monodromy γ a).val :=
  (A.isCoveringMap ι).liftPathQuotient γ ((A.projFiber ι x).symm a)
theorem proj_map_injective {a b : A.Pt ι} :
    Injective ((·.map (A.projC ι)) : πpath a b → _) :=
  (A.isCoveringMap ι).injective_path_homotopic_map _ _
theorem proj_lift (γ : πpath x y) (a : A.Fiber ι x) :
    (A.lift γ a).map (A.projC ι) =
      γ.cast (A.proj_eq a) (A.proj_eq (A.monodromy γ a)) :=
  (A.isCoveringMap ι).map_liftPathQuotient γ ((A.projFiber ι x).symm a)
theorem monodromy_eq (γ : πpath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : πpath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.monodromy γ a = b :=
  (A.monodromy_eq_iff γ a b).mpr ⟨Γ,h⟩
theorem lift_unique (γ : πpath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : πpath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.lift γ a = Γ.cast rfl (congrArg _ (A.monodromy_eq γ a b Γ h)) := by
  apply A.proj_map_injective
  beta_reduce
  rw [proj_lift, Path.Homotopic.Quotient.map_cast, h, Path.Homotopic.Quotient.cast_cast]
theorem lift_trans (γ : πpath x y) (δ : πpath y w) (a : A.Fiber ι x) :
    A.lift (γ.trans δ) a =
      ((A.lift γ a).trans (A.lift δ (A.monodromy γ a))).cast rfl
        (congrArg _ (A.monodromy_trans γ δ a)) := by
  refine A.lift_unique _ a _ _ ?_
  rw [πpath.map_trans, proj_lift, proj_lift, ← πpath.cast_trans]
theorem lift_refl (x : U (L.poles ι)) (a : A.Fiber ι x) :
    A.lift (.refl x) a = (Path.Homotopic.Quotient.refl a.val).cast rfl (by simp) := by
  refine A.lift_unique _ a a _ ?_
  have e {x y : U (L.poles ι)} (h : y = x) :
      (Path.Homotopic.Quotient.refl x).cast h h = .refl y := by subst x; simp
  rw [e]; simp
theorem lift_symm (γ : πpath x y) (a : A.Fiber ι x) :
    A.lift γ.symm (A.monodromy γ a) = (A.lift γ a).symm.cast rfl (by simp) := by
  refine A.lift_unique _ _ a _ ?_
  rw [πpath.map_symm, proj_lift, πpath.cast_symm]
public def liftPath (γ : Path x y) (a : A.Fiber ι x) :
    Path a.val (A.monodromy (.mk γ) a).val where
  toContinuousMap := (A.isCoveringMap ι).liftPath γ.toContinuousMap a.val
    (γ.source.trans (A.proj_eq a).symm)
  source' := (A.isCoveringMap ι).liftPath_zero ..
  target' := rfl
@[simp] theorem proj_liftPath (γ : Path x y) (a : A.Fiber ι x) (t) :
    A.proj ι (A.liftPath γ a t) = γ t :=
  congrFun ((A.isCoveringMap ι).liftPath_lifts γ.toContinuousMap a.val
    (γ.source.trans (A.proj_eq a).symm)) t
theorem monodromy_lift (γ : Path x y) (a : A.Fiber ι x) :
    ∃ q : Path a.val (A.monodromy (.mk γ) a).val, ∀ t, A.proj ι (q t) = γ t :=
  ⟨_,A.proj_liftPath γ a⟩
theorem lift_mk (γ : Path x y) (a : A.Fiber ι x) :
    A.lift (.mk γ) a = .mk (A.liftPath γ a) := by
  apply A.proj_map_injective
  beta_reduce
  rw [proj_lift]
  apply congrArg Path.Homotopic.Quotient.mk
  ext t : 2
  exact (A.proj_liftPath γ a t).symm
public def proMonodromy (γ : ProPath x y) : A.Fiber ι x ≃ A.Fiber ι y :=
  (A.pathAction ι).proAct γ
@[simp] theorem proMonodromy_trans (γ : ProPath x y) (δ : ProPath y w) (a : A.Fiber ι x) :
    A.proMonodromy (γ.trans δ) a = A.proMonodromy δ (A.proMonodromy γ a) :=
  (A.pathAction ι).proAct_trans γ δ a
@[simp] theorem proMonodromy_refl (x : U (L.poles ι)) :
    A.proMonodromy (.refl x) = .refl _ :=
  (A.pathAction ι).proAct_refl
@[simp] theorem proMonodromy_symm (γ : ProPath x y) :
    A.proMonodromy γ.symm = (A.proMonodromy γ).symm :=
  (A.pathAction ι).proAct_symm γ
theorem proMonodromy_eq_iff (γ : ProPath x y) (a : A.Fiber ι x) (b : A.Fiber ι y) :
    A.proMonodromy γ a = b ↔ ∃ Γ : ProPath a.val b.val,
      Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b) := by
  rw [← (A.projFiber ι y).symm.injective.eq_iff]
  have : Finite (Pfiber (A.proj ι) x) := (A.proj_finCovering ι).finite x
  change ((A.pathActionIso ι).symm.e y) ((A.pathAction ι).proAct _ _) = _ ↔ _
  rw [← (A.pathActionIso ι).symm.proAct]
  exact Covering.proAct_eq_iff (A.isCoveringMap ι) _
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)
public def proLift (γ : ProPath x y) (a : A.Fiber ι x) :
    ProPath a.val (A.proMonodromy γ a).val :=
  ((A.proMonodromy_eq_iff γ a _).mp rfl).choose
theorem proj_proMap_injective {a b : A.Pt ι} :
    Injective ((·.map (A.projC ι)) : ProPath a b → _) :=
  have : Finite (Pfiber (A.proj ι) (A.proj ι a)) := (A.proj_finCovering ι).finite _
  Covering.proMap_injective (A.isCoveringMap ι) _ _
theorem proj_proLift (γ : ProPath x y) (a : A.Fiber ι x) :
    (A.proLift γ a).map (A.projC ι) =
      γ.cast (A.proj_eq a) (A.proj_eq (A.proMonodromy γ a)) :=
  ((A.proMonodromy_eq_iff γ a _).mp rfl).choose_spec
theorem proMonodromy_eq (γ : ProPath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : ProPath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.proMonodromy γ a = b :=
  (A.proMonodromy_eq_iff γ a b).mpr ⟨Γ,h⟩
theorem proLift_unique (γ : ProPath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : ProPath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.proLift γ a = Γ.cast rfl (congrArg _ (A.proMonodromy_eq γ a b Γ h)) := by
  apply A.proj_proMap_injective
  beta_reduce
  rw [proj_proLift, ProPath.map_cast, h, ProPath.cast_cast]
theorem proLift_trans (γ : ProPath x y) (δ : ProPath y w) (a : A.Fiber ι x) :
    A.proLift (γ.trans δ) a =
      ((A.proLift γ a).trans (A.proLift δ (A.proMonodromy γ a))).cast rfl
        (congrArg _ (A.proMonodromy_trans γ δ a)) := by
  refine A.proLift_unique _ a _ _ ?_
  rw [ProPath.map_trans, proj_proLift, proj_proLift, ← ProPath.cast_trans]
theorem proLift_refl (x : U (L.poles ι)) (a : A.Fiber ι x) :
    A.proLift (.refl x) a = (ProPath.refl a.val).cast rfl (by simp) := by
  refine A.proLift_unique _ a a _ ?_
  simp
theorem proLift_symm (γ : ProPath x y) (a : A.Fiber ι x) :
    A.proLift γ.symm (A.proMonodromy γ a) = (A.proLift γ a).symm.cast rfl (by simp) := by
  refine A.proLift_unique _ _ a _ ?_
  rw [ProPath.map_symm, proj_proLift, ProPath.symm_cast]
@[simp] theorem proMonodromy_of (γ : πpath x y) :
    A.proMonodromy (.of γ) = A.monodromy γ :=
  (A.pathAction ι).proAct_of γ
theorem proLift_of (γ : πpath x y) (a : A.Fiber ι x) :
    A.proLift (.of γ) a = (ProPath.of (A.lift γ a)).cast rfl (by simp) := by
  refine A.proLift_unique _ a _ _ ?_
  rw [ProPath.map_of, proj_lift, ProPath.of_cast]
theorem lc_proMonodromy (x y : U (L.poles ι)) (a : A.Fiber ι x) :
    IsLocallyConstant (fun γ : ProPath x y => A.proMonodromy γ a) :=
  (A.pathAction ι).lc a
theorem proLift_continuous {X : Type*} [TopologicalSpace X]
    {γ : X → ProPath x y} (hc : Continuous γ) (a : A.Fiber ι x)
    (b : A.Fiber ι y) (hb : ∀ t, b = A.proMonodromy (γ t) a) :
    Continuous (fun t => (A.proLift (γ t) a).cast rfl (congrArg _ (hb t))) := by
  refine ((ProPath.continuous_map _).isClosedEmbedding
    A.proj_proMap_injective).isEmbedding.continuous_iff.mpr ?_
  simp only [Function.comp_def, ProPath.map_cast, proj_proLift, ProPath.cast_cast]
  exact (ProPath.continuous_cast (A.proj_eq a) (A.proj_eq b)).comp hc
variable {A} {B : Cover L}
public abbrev pullC (f : A →ₐ[L.R] B) (ι : k →+* ℂ) :
    C(B.Pt ι, A.Pt ι) := ⟨_,continuous_pull f ι⟩
theorem monodromy_pull (f : A →ₐ[L.R] B) (γ : πpath x y) (a : B.Fiber ι x) :
    A.monodromy γ (pullFiber f a) = pullFiber f (B.monodromy γ a) := by
  apply A.monodromy_eq γ _ _ ((B.lift γ a).map (pullC f ι))
  erw [← Path.Homotopic.Quotient.map_comp,
    πpath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f), proj_lift,
    Path.Homotopic.Quotient.cast_cast]
  rfl
theorem lift_pull (f : A →ₐ[L.R] B) (γ : πpath x y) (a : B.Fiber ι x) :
    A.lift γ (pullFiber f a) =
      ((B.lift γ a).map (pullC f ι)).cast rfl
        (congrArg Subtype.val (monodromy_pull f γ a)) := by
  refine A.lift_unique γ (pullFiber f a) (pullFiber f _) _ ?_
  erw [← Path.Homotopic.Quotient.map_comp,
    πpath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f), proj_lift,
    Path.Homotopic.Quotient.cast_cast]
  rfl
theorem proMonodromy_pull (f : A →ₐ[L.R] B) (γ : ProPath x y) (a : B.Fiber ι x) :
    A.proMonodromy γ (pullFiber f a) = pullFiber f (B.proMonodromy γ a) := by
  apply A.proMonodromy_eq γ _ _ ((B.proLift γ a).map (pullC f ι))
  erw [← ProPath.map_comp,
    ProPath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f),
    proj_proLift, ProPath.cast_cast]
  rfl
theorem proLift_pull (f : A →ₐ[L.R] B) (γ : ProPath x y) (a : B.Fiber ι x) :
    A.proLift γ (pullFiber f a) =
      ((B.proLift γ a).map (pullC f ι)).cast rfl
        (congrArg Subtype.val (proMonodromy_pull f γ a)) := by
  refine A.proLift_unique γ (pullFiber f a) (pullFiber f _) _ ?_
  erw [← ProPath.map_comp,
    ProPath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f),
    proj_proLift, ProPath.cast_cast]
  rfl
variable (x)
theorem faithfulFiber :
    Injective (fun f : A →ₐ[L.R] B =>
      (pullFiber f : B.Fiber ι x → A.Fiber ι x)) := by
  intro f g h
  apply pull_injective ι
  funext b
  exact congrArg Subtype.val
    ((A.monodromy (direct (B.proj ι b) x)).injective
      ((monodromy_pull f _ ⟨b,rfl⟩).trans ((congrFun h _).trans (monodromy_pull g _ _).symm)))
theorem RET.fullFiber [RET] [IsAlgClosed k] (g : B.Fiber ι x → A.Fiber ι x)
    (h : ∀ (γ : πpath x x) b, A.monodromy γ (g b) = g (B.monodromy γ b)) :
    ∃! f : A →ₐ[L.R] B, pullFiber f = g := by
  obtain ⟨t,ct,ht,et⟩ := Covering.exists_continuous_loops (B.isCoveringMap ι) (A.isCoveringMap ι)
    ((A.projFiber ι x).symm ∘ g ∘ B.projFiber ι x)
    (fun γ b => congrArg (A.projFiber ι x).symm (h γ _))
  obtain ⟨f,rfl,_⟩ := RET.full t ct (fun b => congrArg Subtype.val (ht b))
  have e : pullFiber f = g :=
    funext fun b => Subtype.ext (et ((B.projFiber ι x).symm b))
  exact ⟨f,e,fun _ he => faithfulFiber x (he.trans e.symm)⟩
theorem RET.equivFiber [RET] [IsAlgClosed k] (g : B.Fiber ι x ≃ A.Fiber ι x)
    (h : ∀ (γ : πpath x x) b, A.monodromy γ (g b) = g (B.monodromy γ b)) :
    ∃ f : A ≃ₐ[L.R] B, pullFiber f.toAlgHom = g := by
  obtain ⟨t,ht,et⟩ := Covering.exists_homeo_loops (B.isCoveringMap ι) (A.isCoveringMap ι)
    ((B.projFiber ι x).trans (g.trans (A.projFiber ι x).symm))
    (fun γ b => congrArg (A.projFiber ι x).symm (h γ _))
  obtain ⟨f,hf⟩ := RET.exists_equiv t (fun b => congrArg Subtype.val (ht b))
  exact ⟨f, funext fun b => Subtype.ext ((congrFun hf b.val).trans
    (et ((B.projFiber ι x).symm b)))⟩
variable {x} (A)
theorem exists_monodromy_eq (a : A.Fiber ι x) (b : A.Fiber ι y) :
    (∃ γ : πpath x y, A.monodromy γ a = b) ↔ Joined a.val b.val := by
  simp_rw [← (A.projFiber ι y).symm.injective.eq_iff]
  exact Covering.exists_monodromy_eq (A.isCoveringMap ι)
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)
theorem locallyPath (ι : k →+* ℂ) :
    LocallyPathConnectedSpace (A.Pt ι) :=
  Covering.locallyPath (A.isCoveringMap ι)
theorem connected_iff_monodromy (x : U (L.poles ι)) :
    ConnectedSpace (A.Pt ι) ↔ Nonempty (A.Fiber ι x) ∧
      ∀ a b : A.Fiber ι x, ∃ γ : πpath x x, A.monodromy γ a = b := by
  let m (a : A.Pt ι) := A.monodromy (direct (A.proj ι a) x) ⟨a,rfl⟩
  simp only [exists_monodromy_eq]
  constructor
  · intro h
    have := A.locallyPath ι
    have : PathConnectedSpace (A.Pt ι) := .of_locallyPathConnectedSpace
    exact ⟨h.toNonempty.map m, fun _ _ => PathConnectedSpace.joined _ _⟩
  · rintro ⟨ne,h⟩
    have j a : Joined a (m a).val :=
      (A.exists_monodromy_eq (x := A.proj ι a) ⟨a,rfl⟩ _).mp ⟨direct _ _,rfl⟩
    have : PathConnectedSpace (A.Pt ι) :=
      ⟨ne.map Subtype.val, fun a b => (j a).trans ((h _ _).trans (j b).symm)⟩
    infer_instance
public def directSection (x : U (L.poles ι)) (a : A.Fiber ι x) (t : ℂ) : A.Pt ι :=
  (A.monodromy (direct x (toU _ t)) a).val
theorem tendsto_monodromy (a : A.Fiber ι x) :
    Tendsto (fun y => (A.monodromy (direct x y) a).val) (𝓝 x) (𝓝 a.val) :=
  (A.isCoveringMap ι).tendsto_monodromy_direct ((A.projFiber ι x).symm a)
theorem continuousAt_monodromy (a : A.Fiber ι x)
    (h : segment ℝ (x : ℂ) y ⊆ U (L.poles ι)) :
    ContinuousAt (fun y => (A.monodromy (direct x y) a).val) y := by
  apply (A.tendsto_monodromy (A.monodromy (direct x y) a)).congr'
  filter_upwards [eventually_direct_trans h] with _ he
  rw [← he, monodromy_trans]
@[simp] theorem directSection_coe (a : A.Fiber ι x) (y : U (L.poles ι)) :
    A.directSection x a y = (A.monodromy (direct x y) a).val := by
  rw [directSection, toU_coe]
theorem z_directSection (a : A.Fiber ι x) {t : ℂ} (ht : t ∈ U (L.poles ι)) :
    A.z (A.directSection x a t) = t :=
  (A.monodromy _ a).prop.trans (coe_toU ht)
theorem continuousAt_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) :
    ContinuousAt (A.directSection x a) t := by
  let y : U (L.poles ι) := ⟨t,h (right_mem_segment ..)⟩
  change Tendsto _ (𝓝 t) (𝓝 (A.directSection x a y))
  rw [directSection_coe]
  exact (A.continuousAt_monodromy (y := y) a h).tendsto.comp (tendsto_toU y)
open Analytic
theorem holAt_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) :
    HolAt (A.directSection x a) t :=
  (A.regAt_z_iff (A.continuousAt_directSection a h)).mp <|
    holAt_iff.mpr (analyticAt_id.congr
      (((isOpen_U _).eventually_mem (h (right_mem_segment ..))).mono
        (fun _ hw => (A.z_directSection a hw).symm)))
theorem analytic_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) (s : A) :
    AnalyticAt ℂ (fun w => A.directSection x a w s) t :=
  ((Sol.regAt_apply _ s).comp (A.holAt_directSection a h)).analyticAt
theorem monodromy_analytic (a : A.Fiber ι x) (s : A) :
    AnalyticAt ℂ (fun w => (A.monodromy (direct x (toU _ w)) a).val s) (x : ℂ) :=
  A.analytic_directSection a
    (by rw [segment_same]; exact singleton_subset_iff.mpr x.prop) s
theorem proj_lift_direct (a : A.Fiber ι x) (y : U (L.poles ι)) :
    (A.lift (direct x y) a).map (A.projC ι) = direct _ _ := by
  rw [proj_lift, direct_cast]
  rfl
theorem extend_lift_direct {s : Set ℂ} (cs : Convex ℝ s) (hs : s ⊆ U (L.poles ι))
    (hx : (x : ℂ) ∈ s) (a : A.Fiber ι x)
    (r : Path (A.monodromy (direct x y) a).val (A.monodromy (direct x w) a).val)
    (hr : ∀ u, A.z (r u) ∈ s) :
    A.lift (direct x w) a = (A.lift (direct x y) a).trans (.mk r) := by
  apply A.proj_map_injective
  beta_reduce
  have e : (Path.Homotopic.Quotient.mk r).map (A.projC ι) = direct _ _ :=
    eq_direct (p := r.map (A.projC ι).continuous) cs hs hr
  rw [πpath.map_trans, e, proj_lift_direct, proj_lift_direct]
  apply (direct_trans cs hs _ _ _).symm
  · change A.z a.val ∈ s; rw [a.property]; exact hx
  · simpa using hr 0
  · simpa using hr 1
theorem branch_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) :
    ∀ V ∈ 𝓝 (A.directSection x a t), ∀ᶠ w in 𝓝 t,
      ∃ r : Path (A.directSection x a t) (A.directSection x a w),
        (∀ u, r u ∈ V) ∧
          A.lift (direct x (toU _ w)) a =
            (A.lift (direct x (toU _ t)) a).trans (.mk r) := by
  intro V hV
  have := A.locallyPath ι
  obtain ⟨s,hs,os,cs,hx,ht⟩ :=
    exists_open_convex_of_segment_subset (isOpen_U _) h
  have hn : A.z ⁻¹' s ∈ 𝓝 (A.directSection x a t) := by
    apply (os.preimage (A.continuous_z ι)).mem_nhds
    show A.z _ ∈ s
    rw [z_directSection A a (hs ht)]
    exact ht
  filter_upwards [(A.continuousAt_directSection a h).tendsto.eventually
    (pathComponentIn_mem_nhds (inter_mem hV hn))] with _ hj
  obtain ⟨r,hr⟩ := hj
  exact ⟨r, fun u => (hr u).1, A.extend_lift_direct cs hs hx a r (fun u => (hr u).2)⟩
namespace UnitCover
public def sheet (x : U (L.poles ι)) : (unit L).Fiber ι x :=
  ⟨(L.solEquiv ι).symm x, congrArg Subtype.val ((L.solEquiv ι).apply_symm_apply x)⟩
theorem eq_sheet (a : (unit L).Fiber ι x) : a = sheet x :=
  Subtype.ext ((L.solEquiv ι).injective
    (Subtype.ext (a.property.trans (sheet x).property.symm)))
theorem monodromy_unit (γ : πpath x y) (a : (unit L).Fiber ι x) :
    (unit L).monodromy γ a = sheet y :=
  eq_sheet _
theorem lift_unit (γ : πpath x y) :
    (unit L).lift γ (sheet x) =
      (γ.map ((L.solEquiv ι).symm : C(U (L.poles ι), Sol ι L.R))).cast rfl
        (congrArg Subtype.val (monodromy_unit γ _)) := by
  refine (unit L).lift_unique γ _ (sheet y) _ ?_
  erw [← Path.Homotopic.Quotient.map_comp, πpath.map_congr _
    (f := ((unit L).projC ι).comp ((L.solEquiv ι).symm : C(U (L.poles ι), Sol ι L.R))) (g := .id _)
    ((L.solEquiv ι).apply_symm_apply), πpath.map_id]
  rfl
theorem proMonodromy_unit (γ : ProPath x y) (a : (unit L).Fiber ι x) :
    (unit L).proMonodromy γ a = sheet y :=
  eq_sheet _
theorem proLift_unit (γ : ProPath x y) :
    (unit L).proLift γ (sheet x) =
      (γ.map ((L.solEquiv ι).symm : C(U (L.poles ι), Sol ι L.R))).cast rfl
        (congrArg Subtype.val (proMonodromy_unit γ _)) := by
  refine (unit L).proLift_unique γ _ (sheet y) _ ?_
  erw [← ProPath.map_comp, ProPath.map_congr _
    (f := ((unit L).projC ι).comp ((L.solEquiv ι).symm : C(U (L.poles ι), Sol ι L.R))) (g := .id _)
    ((L.solEquiv ι).apply_symm_apply), ProPath.map_id]
  rfl
end UnitCover
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Sheets ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Series Matrix Function
variable {k : Type} [Field k] {L : Line k}
namespace Cover
public structure FrameSheet (A : Cover L) (a : Sol (RingHom.id k) A) (α : Type)
    [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] where
  E : Cover L
  proj : A →ₐ[L.R] E
  tag {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α) (u : E.Pt ι) : GL (Word α n) (ZMod m)
  bijective {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α) :
    Bijective fun u => (pull proj u, tag b u)
  tag_tr {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α) {u v : E.Pt ι} (p : ProPath u v) :
    tag b v = labelGL (b.proLabel (ZMod m) n (p.map (pullC proj ι))) * tag b u
  tag_conj {ι ι' : k →+* ℂ} (b : PathBasis (A.Pt ι) α) (b' : PathBasis (A.Pt ι') α)
      {σ : Gal(ℂ/ℚ)} {u : E.Pt ι} {u' : E.Pt ι'} (h : Sol.Conj σ u u') :
    tag b' u' = GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) (pull proj u) (a.extend ι') (pull proj u') σ) * tag b u
  split : ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧
    T.deg ≤ A.deg.factorial * m ^ (Nat.card (Word α n) ^ 2 * A.deg)
public class FrameSheets : Prop where
  nonempty {k : Type} [Field k] [NumberField k] {L : Line k} {A : Cover L} {α : Type}
    [Finite α] [DecidableEq α] {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α)
    (a : Sol (RingHom.id k) A) (n m : ℕ) [NeZero m] :
    Nonempty (A.FrameSheet a α n m)
namespace FrameSheet
variable {A : Cover L} {a : Sol (RingHom.id k) A} {α : Type}
  [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]
variable (s : A.FrameSheet a α n m)
  {ι : k →+* ℂ} (b b' : PathBasis (A.Pt ι) α)
public def label (z : ℂ) :
    s.E.Fiber ι z ≃ A.Fiber ι z × GL (Word α n) (ZMod m) :=
  Equiv.ofBijective (fun u => (pullFiber s.proj u, s.tag b u.val)) (by
    constructor
    · intro u v h
      exact Subtype.ext ((s.bijective b).1 (congrArg (fun t => (t.1.val, t.2)) h))
    · rintro ⟨x, g⟩
      obtain ⟨u, h⟩ := (s.bijective b).2 (x.val, g)
      have hx : pull s.proj u = x.val := congrArg Prod.fst h
      have hz : s.E.z u = z := by rw [← z_pull s.proj, hx, x.property]
      have hg : s.tag b u = g := congrArg Prod.snd h
      exact ⟨⟨u, hz⟩, Prod.ext (Subtype.ext hx) hg⟩)
@[simp] theorem label_apply (z) (u : s.E.Fiber ι z) :
    s.label b z u = (pullFiber s.proj u, s.tag b u.val) := rfl
@[simp] theorem pullFiber_label_symm (z) (xg) :
    pullFiber s.proj ((s.label b z).symm xg) = xg.1 :=
  congrArg Prod.fst ((s.label b z).apply_symm_apply xg)
@[simp] theorem tag_label_symm (z) (xg) :
    s.tag b ((s.label b z).symm xg).val = xg.2 :=
  congrArg Prod.snd ((s.label b z).apply_symm_apply xg)
include b in
theorem deg_eq :
    s.E.deg = A.deg * Nat.card (GL (Word α n) (ZMod m)) := by
  have hz := (A.eval_isUnit (a.extend ι)).ne_zero
  have h := Nat.card_congr (s.label b (A.z (a.extend ι)))
  rw [Nat.card_prod, Nat.card_eq_fintype_card, s.E.card_fiber hz,
    Nat.card_eq_fintype_card, A.card_fiber hz] at h
  exact h
theorem tag_proMonodromy {x y : U (L.poles ι)} (p : ProPath x y) (u : s.E.Fiber ι x) :
    s.tag b (s.E.proMonodromy p u).val =
      labelGL (b.proLabel (ZMod m) n (A.proLift p (pullFiber s.proj u))) * s.tag b u.val := by
  rw [s.tag_tr b (s.E.proLift p u), proLift_pull]
  congr 2
  exact Subtype.ext (b.proBetti_cast ..).symm
theorem tag_change [ProGalois] (u : s.E.Pt ι) :
    s.tag b' u =
      b.transportGL (ZMod m) n b' (a.extend ι) (.refl (pull s.proj u)) * s.tag b u := by
  have h := s.tag_conj b b' (.one u)
  rwa [PathBasis.galMatrix_change, PathBasis.map_transportGL] at h
theorem tag_monodromy_same {x y : U (L.poles ι)} (p : πpath x y) (u : s.E.Fiber ι x) :
    s.tag b (s.E.monodromy p u).val =
      b.transportGL (ZMod m) n b (a.extend ι) (A.lift p (pullFiber s.proj u)) * s.tag b u.val := by
  rw [← proMonodromy_of, tag_proMonodromy, proLift_of, PathBasis.transportGL_same_eq]
  congr 2
  apply Subtype.ext
  simp
theorem tag_monodromy [ProGalois]
    {x y : U (L.poles ι)} (p : πpath x y) (u : s.E.Fiber ι x) :
    s.tag b' (s.E.monodromy p u).val =
      b.transportGL (ZMod m) n b' (a.extend ι) (A.lift p (pullFiber s.proj u)) * s.tag b u.val := by
  rw [tag_monodromy_same, s.tag_change b b', ← mul_assoc]
  erw [PathBasis.transportGL_mul, Path.Homotopic.Quotient.refl_trans]
  rfl
end FrameSheet
end Cover
public abbrev Cover.asFinEt (E : Cover L) : FinEt k L.R where
  carrier := E
namespace Cover
variable (E : Cover L)
section
variable {M : Type} [CommRing M] {ι : k →+* M}
public def fiberOfSolEq (x : Sol ι L.R) (z : M) (e : x L.t = z) :
    Sol x.toRingHom E ≃ E.Fiber ι z :=
  (Sol.restrictFiberEquiv E x).symm.trans <| Equiv.subtypeEquiv (.refl _) <|
    fun _ => ⟨fun h => (congrArg (fun v : Sol ι L.R => v L.t) h).trans e,
      fun h => L.sol_ext (h.trans e.symm)⟩
public def fiberOfSol (x : Sol ι L.R) :
    Sol x.toRingHom E ≃ E.Fiber ι (x L.t) :=
  E.fiberOfSolEq x (x L.t) rfl
@[simp] theorem fiberOfSolEq_apply (x : Sol ι L.R) (z e u a) :
    (E.fiberOfSolEq x z e u).val a = u a := rfl
@[simp] theorem fiberOfSolEq_symm_apply (x : Sol ι L.R) (z e u a) :
    (E.fiberOfSolEq x z e).symm u a = u.val a := rfl
@[simp] theorem fiberOfSol_apply (x : Sol ι L.R) (u a) :
    (E.fiberOfSol x u).val a = u a := rfl
@[simp] theorem fiberOfSol_symm_apply (x : Sol ι L.R) (u a) :
    (E.fiberOfSol x).symm u a = u.val a := rfl
end
variable {ι : k →+* ℂ} {x y : Sol ι L.R} {z w : U (L.poles ι)}
theorem fiberOfSolEq_tr (hx : x L.t = z) (hy : y L.t = w)
    (p : ProPath x y) (q : ProPath z w)
    (h : q = (p.map (L.solEquiv ι : C(Sol ι L.R, U (L.poles ι)))).cast
      (Subtype.ext hx.symm) (Subtype.ext hy.symm))
    (u : E.asFinEt.Fiber x) :
    E.fiberOfSolEq y w hy (E.asFinEt.tr p u) =
      E.proMonodromy q (E.fiberOfSolEq x z hx u) := by
  obtain ⟨r, hr⟩ := (E.asFinEt.tr_eq_iff p u _).mp rfl
  refine (E.proMonodromy_eq q _ _ r ?_).symm
  erw [ProPath.map_comp r (E.asFinEt.proj ι) (L.solEquiv ι : C(Sol ι L.R, U (L.poles ι))),
    hr, ProPath.map_cast, h, ProPath.cast_cast]
  rfl
theorem fiberOfSol_tr (p : ProPath x y) (u : E.asFinEt.Fiber x) :
    E.fiberOfSol y (E.asFinEt.tr p u) =
      E.proMonodromy (p.map (L.solEquiv ι : C(Sol ι L.R, U (L.poles ι)))) (E.fiberOfSol x u) :=
  E.fiberOfSolEq_tr (z := L.solEquiv ι x) (w := L.solEquiv ι y) rfl rfl p _ rfl u
theorem card_asFinEt_fiber (x : Sol ι L.R) :
    Nat.card (E.asFinEt.Fiber x) = E.deg := by
  exact (Nat.card_congr (E.fiberOfSol x)).trans (by
    rw [Nat.card_eq_fintype_card, E.card_fiber (L.eval_isUnit x).ne_zero])
end Cover
namespace Line
public structure PathSheet (L : Line k) (a : Sol (RingHom.id k) L.R) (α : Type)
    [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] where
  E : Cover L
  label {ι : k →+* ℂ} (b : PathBasis (Sol ι L.R) α) (x : Sol ι L.R) :
    E.asFinEt.Fiber x ≃ magnusImage (ZMod m) α n
  label_tr {ι : k →+* ℂ} (b : PathBasis (Sol ι L.R) α) {x y : Sol ι L.R}
      (p : ProPath x y) (u : E.asFinEt.Fiber x) :
    label b y (E.asFinEt.tr p u) = b.proLabel (ZMod m) n p * label b x u
  label_conj {ι ι' : k →+* ℂ} (b : PathBasis (Sol ι L.R) α)
      (b' : PathBasis (Sol ι' L.R) α)
      {x : Sol ι L.R} {x' : Sol ι' L.R} {σ : Gal(ℂ/ℚ)}
      {u : E.asFinEt.Fiber x} {u' : E.asFinEt.Fiber x'} (h : Sol.Conj σ u u') :
    (label b' x' u').val.coeff =
      (GeneralLinearGroup.map (ZHat.mod m)
        (b.galMatrix n b' (a.extend ι) x (a.extend ι') x' σ)).val *ᵥ (label b x u).val.coeff
  regular {K : Type} [Field K] [IsAlgClosed K] (ι : k →+* K) : (E.map ι).Regular
  split : ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧
    T.deg ≤ m ^ (Nat.card (Word α n) ^ 2)
public class PathSheets : Prop where
  nonempty {k : Type} [Field k] [NumberField k] {L : Line k} {α : Type}
    [Finite α] [DecidableEq α] {ι : k →+* ℂ} (b : PathBasis (Sol ι L.R) α)
    (a : Sol (RingHom.id k) L.R) (n m : ℕ) [NeZero m] :
    Nonempty (L.PathSheet a α n m)
namespace PathSheet
variable {a : Sol (RingHom.id k) L.R} {α : Type} [Finite α] [DecidableEq α]
  {n m : ℕ} [NeZero m] (s : L.PathSheet a α n m)
  {ι : k →+* ℂ} (b : PathBasis (Sol ι L.R) α) {x y : Sol ι L.R}
include b
theorem deg_eq :
    s.E.deg = Nat.card (magnusImage (ZMod m) α n) :=
  (s.E.card_asFinEt_fiber (a.extend ι)).symm.trans (Nat.card_congr (s.label b _))
theorem deg_dvd : s.E.deg ∣ m ^ Nat.card (Word α n) := by
  rw [s.deg_eq b]
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using
    card_magnusImage_dvd (R := ZMod m) (α := α) (n := n)
theorem exists_tr (u : s.E.asFinEt.Fiber x) (v : s.E.asFinEt.Fiber y) :
    ∃ p, s.E.asFinEt.tr p u = v := by
  obtain ⟨p, hp⟩ := b.proLabel_surjective (x := x) (y := y)
    (s.label b y v * (s.label b x u)⁻¹)
  exact ⟨p, (s.label b y).injective (by rw [s.label_tr, hp]; simp)⟩
theorem tr_eq_tr_iff (p q : ProPath x y) (u : s.E.asFinEt.Fiber x) :
    s.E.asFinEt.tr p u = s.E.asFinEt.tr q u ↔
      b.proBetti (ZMod m) n p = b.proBetti (ZMod m) n q := by
  rw [← (s.label b y).injective.eq_iff, s.label_tr, s.label_tr, mul_left_inj]
  exact Subtype.val_injective.eq_iff.symm
theorem tr_eq_self_iff (p : ProPath x x) (u : s.E.asFinEt.Fiber x) :
    s.E.asFinEt.tr p u = u ↔ b.proBetti (ZMod m) n p = 1 := by
  simpa using s.tr_eq_tr_iff b p (.refl _) u
end PathSheet
end Line
end OAI.NumberTheory.Transcendence.Curves
end
end
end

namespace OAI.MT
public def M16 : Prop := OAI.NumberTheory.Transcendence.LoopD.WorldLaw ∧ OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw
end OAI.MT
namespace OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.MT.M1 → OAI.MT.M9 → OAI.MT.M10 → OAI.MT.M11 → OAI.MT.M12 → OAI.MT.M13 → OAI.MT.M14 → OAI.MT.M15 → OAI.MT.M16
def H2 : Prop := OAI.MT.M1 → OAI.MT.M2 → OAI.MT.M3 → OAI.MT.M4 → OAI.MT.M5 → OAI.MT.M6 → OAI.MT.M7 → OAI.MT.M8 → OAI.MT.M9 → OAI.MT.M10 → OAI.MT.M11 → OAI.MT.M12 → OAI.MT.M13 → OAI.MT.M14 → OAI.MT.M15 → OAI.MT.M16 → ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)
theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15 (h1 hm1 hm9 hm10 hm11 hm12 hm13 hm14 hm15)
end OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
